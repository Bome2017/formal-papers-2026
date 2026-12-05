
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Travis Dillon, "Small lattice polytopes
   have few vertices", arXiv:2606.30856, https://arxiv.org/abs/2606.30856. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30856.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Polyhedron.Basic
import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Irredundant Halfspace Facets and Restricted Vertex Sum

Formalizes the irredundant halfspace facet bijection and Lemma `thm:restricted-sum` from
Section 2.1 of Travis Dillon's note *Small lattice polytopes have few vertices*
(`arXiv:2606.30856`):

- **Irredundant halfspace facet representation (`exists_irredundant_facets`)**: for a
  full-dimensional polytope `P ⊆ V` (`affineDim P = finrank ℝ V`), extracts a minimal finite
  family of supporting affine functionals `g j` (`j ∈ J`) whose zero sets
  `F_j = {x ∈ P | g j x = 0}` biject with `facetsFinset hP`.
- **Non-parallel facet incidence (`exists_isFacet_mem_not_parallel`)**: every vertex of `P` lies in
  at least one facet whose affine span does not contain a translate of a given nonzero vector `w`.
- **Restricted vertex sum (`\label{thm:restricted-sum}`, `sum_vertices_restricted_ge`)**:
  if the first `r` facet normals `h 0, …, h (r - 1)` lie in a proper subspace of `ℝ^d`, then
  `vertexCount P ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ r ≤ i.val), vertexCount (F i)`.

## Main declarations

- `Papers.«arxiv-2606.30856».exists_irredundant_facets`
- `Papers.«arxiv-2606.30856».exists_isFacet_mem_not_parallel`
- `Papers.«arxiv-2606.30856».sum_vertices_restricted_ge`

## Source correspondence

- `main.tex`:
  - Section 2.1 (`\label{thm:restricted-sum}`, lines 107–117): `sum_vertices_restricted_ge`.
-/

@[expose] public section

open Convex Finset Module Set
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2606_30856

/-! ### 1. Irredundant halfspace representation of facets -/

section IrredundantFacets

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private lemma isFace_active_row_irredundant {P : Set V} (g : V →ᴬ[ℝ] ℝ)
    (hle : ∀ x ∈ P, g x ≤ 0) :
    IsFace P {x ∈ P | g x = 0} := by
  rintro ⟨x₀, hx₀P, hgx₀0⟩
  refine ⟨g.contLinear, ?_⟩
  ext x
  simp only [mem_ofPred_eq]
  refine ⟨fun ⟨hxP, hgx0⟩ ↦ ⟨hxP, fun y hyP ↦ ?_⟩, fun ⟨hxP, hmax⟩ ↦ ⟨hxP, ?_⟩⟩
  · have hdiff := g.contLinear_apply_vsub y x
    rw [vsub_eq_sub, vsub_eq_sub, map_sub, hgx0, sub_zero] at hdiff
    linarith [hle y hyP]
  · have hle' := hmax x₀ hx₀P
    have hdiff := g.contLinear_apply_vsub x₀ x
    rw [vsub_eq_sub, vsub_eq_sub, map_sub, hgx₀0, zero_sub] at hdiff
    linarith [hle x hxP]

private lemma isFacet_active_irredundant {n : ℕ} {g : Fin n → (V →ᴬ[ℝ] ℝ)} {P : Set V}
    (hPspan : affineSpan ℝ P = ⊤)
    {J : Finset (Fin n)} {j₀ : Fin n} (hj₀ : j₀ ∈ J)
    (hPJ : P = {x | ∀ j ∈ J, g j x ≤ 0})
    (hp₀ : ∃ p₀ ∈ P, ∀ j ∈ J, g j p₀ < 0)
    (hz_ex : ∃ z : V, (∀ j ∈ J.erase j₀, g j z ≤ 0) ∧ 0 < g j₀ z) :
    IsFacet P {x ∈ P | g j₀ x = 0} := by
  classical
  obtain ⟨p₀, hp₀P, hp₀_lt⟩ := hp₀
  obtain ⟨z, hzerase, hgj₀z_pos⟩ := hz_ex
  have hdenom : 0 < g j₀ z - g j₀ p₀ := by linarith [hp₀_lt j₀ hj₀]
  let t : ℝ := (-g j₀ p₀) / (g j₀ z - g j₀ p₀)
  let y : V := AffineMap.lineMap p₀ z t
  have ht_pos : 0 < t := div_pos (by linarith [hp₀_lt j₀ hj₀]) hdenom
  have ht_lt1 : t < 1 := by dsimp [t]; rw [div_lt_one hdenom]; linarith
  have hgy (j : Fin n) : g j y = (1 - t) * g j p₀ + t * g j z := by
    change (g j).toAffineMap (AffineMap.lineMap p₀ z t) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
    rfl
  have hgy₀ : g j₀ y = 0 := by rw [hgy j₀]; dsimp [t]; field_simp [hdenom.ne']; ring
  have hgy_erase : ∀ j ∈ J.erase j₀, g j y < 0 := fun j hj ↦ by
    rw [hgy j]
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr ht_lt1) (hp₀_lt j (Finset.mem_of_mem_erase hj)),
      mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hzerase j hj)]
  have hyP : y ∈ P := by
    rw [hPJ]
    exact fun j hj ↦ if h : j = j₀ then h ▸ hgy₀.le
      else (hgy_erase j (Finset.mem_erase.mpr ⟨h, hj⟩)).le
  let L : vectorSpan ℝ P →ₗ[ℝ] ℝ := (g j₀).contLinear.toLinearMap.domRestrict (vectorSpan ℝ P)
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have hv : z - p₀ ∈ vectorSpan ℝ P := by
      rw [← direction_affineSpan, hPspan, AffineSubspace.direction_top]
      trivial
    have hev := LinearMap.congr_fun h0 ⟨z - p₀, hv⟩
    have hdiff : (g j₀).contLinear (z - p₀) = g j₀ z - g j₀ p₀ := (g j₀).contLinear_apply_vsub z p₀
    simp only [L, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe,
      LinearMap.zero_apply] at hev
    linarith
  have hspanH :
      vectorSpan ℝ {x ∈ P | g j₀ x = 0} = (LinearMap.ker L).map (vectorSpan ℝ P).subtype := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, haH, b, hbH, rfl⟩
      refine ⟨⟨a - b, vsub_mem_vectorSpan ℝ haH.1 hbH.1⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
      change (g j₀).contLinear (a - b) = 0
      rw [← vsub_eq_sub, (g j₀).contLinear_apply_vsub a b, vsub_eq_sub, haH.2, hbH.2, sub_self]
    · rintro v ⟨⟨v', hv'P⟩, hv'ker, rfl⟩
      change (g j₀).contLinear v' = 0 at hv'ker
      have hev_lt : ∀ᶠ ε : ℝ in nhds (0 : ℝ), ∀ j ∈ J.erase j₀, g j (y + ε • v') < 0 :=
        (Filter.eventually_all_finset (J.erase j₀)).mpr fun j hj ↦
          ContinuousAt.eventually_lt
            (((g j).continuous.comp (continuous_const.add
              (continuous_id.smul continuous_const))).continuousAt (x := (0 : ℝ)))
            continuousAt_const (by change g j (y + (0 : ℝ) • v') < 0; rw [zero_smul, add_zero]
                                   exact hgy_erase j hj)
      obtain ⟨ε, hε_pos, hε_lt⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
        (hev_lt.filter_mono nhdsWithin_le_nhds)).exists
      have hye_eq : g j₀ (y + ε • v') = 0 := by
        have := (g j₀).contLinear_apply_vsub (y + ε • v') y
        simp only [vsub_eq_sub, add_sub_cancel_left, map_smul, hv'ker, smul_zero, hgy₀,
          sub_zero] at this
        exact this.symm
      have hye_H : y + ε • v' ∈ {x ∈ P | g j₀ x = 0} := ⟨by
        rw [hPJ]
        exact fun j hj ↦ if h : j = j₀ then h ▸ hye_eq.le
          else (hε_lt j (Finset.mem_erase.mpr ⟨h, hj⟩)).le, hye_eq⟩
      simpa [add_sub_cancel_left, inv_smul_smul₀ (mem_Ioi.mp hε_pos).ne'] using
        (vectorSpan ℝ {x ∈ P | g j₀ x = 0}).smul_mem ε⁻¹ (vsub_mem_vectorSpan ℝ hye_H ⟨hyP, hgy₀⟩)
  refine ⟨isFace_active_row_irredundant (g j₀) (fun x hx ↦ by rw [hPJ] at hx; exact hx j₀ hj₀),
    ⟨y, hyP, hgy₀⟩, fun hHP ↦ (hp₀_lt j₀ hj₀).ne (hHP ▸ hp₀P).2, ?_⟩
  rw [affineDim_def, affineDim_def, hspanH,
    Submodule.finrank_map_subtype_eq (vectorSpan ℝ P) (LinearMap.ker L)]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hL_ne

/-- Irredundant supporting-halfspace representation of a full-dimensional polytope `P ⊆ V`,
establishing a bijection between active constraints `j ∈ J` and `facetsFinset hP`. -/
theorem exists_irredundant_facets {P : Set V} (hP : IsPolytope P) (hPne : P.Nonempty)
    (hdim : affineDim P = Module.finrank ℝ V) :
    ∃ (n : ℕ) (g : Fin n → (V →ᴬ[ℝ] ℝ)) (J : Finset (Fin n)),
      P = {x | ∀ j ∈ J, g j x ≤ 0} ∧
      (∃ p₀ ∈ P, ∀ j ∈ J, g j p₀ < 0) ∧
      (∀ j₀ ∈ J, ∃ z : V, (∀ j ∈ J.erase j₀, g j z ≤ 0) ∧ 0 < g j₀ z) ∧
      (∀ j ∈ J, {x ∈ P | g j x = 0} ∈ facetsFinset hP) ∧
      (∀ F ∈ facetsFinset hP, ∃ j ∈ J, F = {x ∈ P | g j x = 0}) ∧
      (∀ j₁ ∈ J, ∀ j₂ ∈ J, {x ∈ P | g j₁ x = 0} = {x ∈ P | g j₂ x = 0} → j₁ = j₂) := by
  classical
  obtain ⟨n, g, hPeq⟩ := TauCeti.isConvexPolyhedron_iff.mp
    (isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨hPne, hP⟩).isConvexPolyhedron
  have hPspan : affineSpan ℝ P = ⊤ := by
    have hdir : (affineSpan ℝ P).direction = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      have h1 : (affineDim P : WithBot ℤ) =
          (Module.finrank ℝ (affineSpan ℝ P).direction : WithBot ℤ) := by
        rw [affineDim_def, direction_affineSpan]
      rw [hdim] at h1
      exact (Nat.cast_injective (WithBot.coe_inj.mp h1)).symm
    obtain ⟨x₀, hx₀⟩ := hPne
    rw [eq_top_iff]; intro x _
    have hsub : x -ᵥ x₀ ∈ (affineSpan ℝ P).direction := hdir ▸ trivial
    simpa using AffineSubspace.vadd_mem_of_mem_direction hsub (subset_affineSpan ℝ P hx₀)
  let I : Finset (Fin n) := Finset.univ.filter (fun j ↦ ∃ p ∈ P, g j p < 0)
  have hP_I : P = {x | ∀ j ∈ I, g j x ≤ 0} := by
    ext x; simp only [mem_ofPred_eq]
    refine ⟨fun hxP j _ ↦ by rw [hPeq] at hxP; exact hxP j, fun hI ↦ ?_⟩
    rw [hPeq]; intro j
    exact if hj : j ∈ I then hI j hj else le_of_eq (AffineMap.eqOn_affineSpan
      (f := (g j).toAffineMap) (g := (0 : V →ᵃ[ℝ] ℝ)) (fun p hp ↦
        le_antisymm (by rw [hPeq] at hp; exact hp j) (not_lt.mp fun hlt ↦
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, p, hp, hlt⟩))) (hPspan ▸ trivial))
  let valid := I.powerset.filter (fun J ↦ P = {x | ∀ j ∈ J, g j x ≤ 0})
  obtain ⟨J, hJvalid, hJmin⟩ := Finset.exists_min_image valid Finset.card
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self I, hP_I⟩⟩
  have hJI : J ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hJvalid).1
  have hPJ : P = {x | ∀ j ∈ J, g j x ≤ 0} := (Finset.mem_filter.mp hJvalid).2
  obtain ⟨p₀, hp₀int⟩ := hPne.intrinsicInterior hP.convex
  have hp₀ : ∃ p₀ ∈ P, ∀ j ∈ J, g j p₀ < 0 := ⟨p₀, intrinsicInterior_subset hp₀int, fun j hj ↦
    ((TauCeti.mem_intrinsicInterior_iff_forall_lt g hPeq).mp hp₀int).2 j
      (Finset.mem_filter.mp (hJI hj)).2⟩
  have hz_ex : ∀ j₀ ∈ J, ∃ z : V, (∀ j ∈ J.erase j₀, g j z ≤ 0) ∧ 0 < g j₀ z := by
    intro j₀ hj₀J
    by_contra hall; push Not at hall
    have hv : J.erase j₀ ∈ valid := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset j₀ J).trans hJI),
       Subset.antisymm (fun x hx j hj ↦ by rw [hPJ] at hx; exact hx j (Finset.mem_of_mem_erase hj))
         fun x hxJ ↦ by
           rw [hPJ]; intro j hj
           exact if h : j = j₀ then h ▸ hall x hxJ else hxJ j (Finset.mem_erase.mpr ⟨h, hj⟩)⟩
    linarith [hJmin (J.erase j₀) hv, Finset.card_erase_lt_of_mem hj₀J]
  have hfac_mem : ∀ j ∈ J, {x ∈ P | g j x = 0} ∈ facetsFinset hP := fun j hj ↦
    (mem_facetsFinset_iff hP).mpr (isFacet_active_irredundant hPspan hj hPJ hp₀ (hz_ex j hj))
  have hfac_surj : ∀ F ∈ facetsFinset hP, ∃ j ∈ J, F = {x ∈ P | g j x = 0} := by
    intro F hF
    have hF_fac : IsFacet P F := (mem_facetsFinset_iff hP).mp hF
    obtain ⟨x₀, hx₀intF⟩ := hF_fac.2.1.intrinsicInterior (hF_fac.1.convex hP.convex)
    have hx₀F : x₀ ∈ F := intrinsicInterior_subset hx₀intF
    obtain ⟨j₀, hj₀J, hgj₀x₀⟩ : ∃ j₀ ∈ J, g j₀ x₀ = 0 := by
      by_contra hnone; push Not at hnone
      apply hF_fac.2.2.1
      have hx₀_nhds : ∀ᶠ z in nhds x₀, z ∈ P := by
        have hev : ∀ᶠ z in nhds x₀, ∀ j ∈ J, g j z < 0 :=
          (Filter.eventually_all_finset J).mpr fun j hj ↦
            ContinuousAt.eventually_lt (g j).continuous.continuousAt continuousAt_const
              (lt_of_le_of_ne (by have h := hF_fac.1.subset hx₀F; rw [hPJ] at h; exact h j hj)
                (hnone j hj))
        filter_upwards [hev] with z hz
        rw [hPJ]; exact fun j hj ↦ (hz j hj).le
      obtain ⟨l, hl⟩ := hF_fac.1 ⟨x₀, hx₀F⟩
      have hx₀_max : x₀ ∈ {x ∈ P | ∀ z ∈ P, l z ≤ l x} := hl ▸ hx₀F
      refine Subset.antisymm hF_fac.1.subset fun y hyP ↦ ?_
      rw [hl]; refine ⟨hyP, fun z hzP ↦ (hx₀_max.2 z hzP).trans ?_⟩
      by_cases hyx : y = x₀
      · exact hyx ▸ le_rfl
      · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hx₀_nhds
        let ε : ℝ := δ / (2 * (‖x₀ - y‖ + 1))
        have hε : 0 < ε := div_pos hδ (by positivity)
        have hwP : x₀ + ε • (x₀ - y) ∈ P := hball (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hε.le]
          dsimp [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg (x₀ - y)])
        have hlw := hx₀_max.2 (x₀ + ε • (x₀ - y)) hwP
        simp only [map_add, map_smul, map_sub, smul_eq_mul] at hlw
        nlinarith
    have hsub : F ⊆ {x ∈ P | g j₀ x = 0} := fun y hy ↦ ⟨hF_fac.1.subset hy, by
      simpa using TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior (g := -(g j₀).toAffineMap)
        (fun z hz ↦ by
          simp only [FunLike.coe_neg, Pi.neg_apply, Left.nonneg_neg_iff]
          have hzP := hF_fac.1.subset hz; rw [hPJ] at hzP; exact hzP j₀ hj₀J)
        hx₀intF (by simp [hgj₀x₀]) hy⟩
    have hG_fac : IsFacet P {x ∈ P | g j₀ x = 0} :=
      (mem_facetsFinset_iff hP).mp (hfac_mem j₀ hj₀J)
    refine ⟨j₀, hj₀J, ?_⟩
    by_contra hne
    have hlt := affineDim_lt_of_isFace_ne (hP.of_isFace hG_fac.1).convex
      (hF_fac.1.mono hG_fac.1.subset hsub) hF_fac.2.1 hne
    have hd1 := hF_fac.2.2.2
    have hd2 := hG_fac.2.2.2
    omega
  have hfac_inj : ∀ j₁ ∈ J, ∀ j₂ ∈ J,
      {x ∈ P | g j₁ x = 0} = {x ∈ P | g j₂ x = 0} → j₁ = j₂ := by
    intro j₁ hj₁ j₂ hj₂ heq
    by_contra hne
    obtain ⟨p₁, hp₁P, hp₁_lt⟩ := hp₀
    obtain ⟨z, hzerase, hgj₁z⟩ := hz_ex j₁ hj₁
    have hgj₂z : g j₂ z ≤ 0 := hzerase j₂ (Finset.mem_erase.mpr ⟨Ne.symm hne, hj₂⟩)
    have hdenom : 0 < g j₁ z - g j₁ p₁ := by linarith [hp₁_lt j₁ hj₁]
    let t : ℝ := (-g j₁ p₁) / (g j₁ z - g j₁ p₁)
    let y : V := AffineMap.lineMap p₁ z t
    have ht_pos : 0 < t := div_pos (by linarith [hp₁_lt j₁ hj₁]) hdenom
    have ht_lt1 : t < 1 := by dsimp [t]; rw [div_lt_one hdenom]; linarith
    have hgy (j : Fin n) : g j y = (1 - t) * g j p₁ + t * g j z := by
      change (g j).toAffineMap (AffineMap.lineMap p₁ z t) = _
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]; rfl
    have hyP : y ∈ P := by
      rw [hPJ]; intro j hj
      rw [hgy j]
      by_cases hjj : j = j₁
      · subst hjj
        have hzero : (1 - t) * g j p₁ + t * g j z = 0 := by dsimp [t]; field_simp [hdenom.ne']; ring
        exact hzero.le
      · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ht_lt1).le (hp₁_lt j hj).le,
          mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hzerase j (Finset.mem_erase.mpr ⟨hjj, hj⟩))]
    have hy1 : y ∈ {x ∈ P | g j₁ x = 0} :=
      ⟨hyP, by rw [hgy j₁]; dsimp [t]; field_simp [hdenom.ne']; ring⟩
    rw [heq] at hy1
    have hy2 : g j₂ y < 0 := by
      rw [hgy j₂]
      linarith [mul_neg_of_pos_of_neg (sub_pos.mpr ht_lt1) (hp₁_lt j₂ hj₂),
        mul_nonpos_of_nonneg_of_nonpos ht_pos.le hgj₂z]
    exact hy2.ne hy1.2
  exact ⟨n, g, J, hPJ, hp₀, hz_ex, hfac_mem, hfac_surj, hfac_inj⟩

/-- Every extreme point of a full-dimensional polytope `P ⊆ V` lies in at least one facet whose
`vectorSpan` does not contain a given nonzero vector `w`. -/
theorem exists_isFacet_mem_not_parallel {P : Set V} (hP : IsPolytope P)
    (hdim : affineDim P = Module.finrank ℝ V)
    {v : V} (hv : v ∈ P.extremePoints ℝ) {w : V} (hw : w ≠ 0) :
    ∃ F ∈ facetsFinset hP, v ∈ F ∧ w ∉ vectorSpan ℝ F := by
  have hvP : v ∈ P := extremePoints_subset hv
  obtain ⟨n, g, J, hPJ, _, _, hfac_mem, _, _⟩ :=
    exists_irredundant_facets hP ⟨v, hvP⟩ hdim
  have hex_j : ∃ j ∈ J, g j v = 0 ∧ (g j).contLinear w ≠ 0 := by
    by_contra hall; push Not at hall
    have hev_pos : ∀ᶠ ε : ℝ in nhds (0 : ℝ), ∀ j ∈ J, g j (v + ε • w) ≤ 0 :=
      (Filter.eventually_all_finset J).mpr fun j hj ↦ by
        have hgj_le : g j v ≤ 0 := by rw [hPJ] at hvP; exact hvP j hj
        rcases eq_or_lt_of_le hgj_le with hgj0 | hgj_lt
        · have hlin0 : (g j).contLinear w = 0 := hall j hj hgj0
          refine Filter.Eventually.of_forall fun ε ↦ ?_
          have hdiff := (g j).contLinear_apply_vsub (v + ε • w) v
          simp only [vsub_eq_sub, add_sub_cancel_left, map_smul, hlin0, smul_zero, hgj0,
            sub_zero] at hdiff
          linarith
        · have hopen : IsOpen {ε : ℝ | (g j) (v + ε • w) < 0} :=
            isOpen_lt (by fun_prop) continuous_const
          refine Filter.mem_of_superset (hopen.mem_nhds ?_) fun (_ : ℝ) (hlt : _ < 0) ↦ le_of_lt hlt
          change g j (v + (0 : ℝ) • w) < 0
          rw [zero_smul, add_zero]
          exact hgj_lt
    have hev_neg : ∀ᶠ ε : ℝ in nhds (0 : ℝ), ∀ j ∈ J, g j (v + (-ε) • w) ≤ 0 :=
      (Filter.eventually_all_finset J).mpr fun j hj ↦ by
        have hgj_le : g j v ≤ 0 := by rw [hPJ] at hvP; exact hvP j hj
        rcases eq_or_lt_of_le hgj_le with hgj0 | hgj_lt
        · have hlin0 : (g j).contLinear w = 0 := hall j hj hgj0
          refine Filter.Eventually.of_forall fun ε ↦ ?_
          have hdiff := (g j).contLinear_apply_vsub (v + (-ε) • w) v
          simp only [vsub_eq_sub, add_sub_cancel_left, map_smul, hlin0, smul_zero, hgj0,
            sub_zero] at hdiff
          linarith
        · have hopen : IsOpen {ε : ℝ | (g j) (v + (-ε) • w) < 0} :=
            isOpen_lt (by fun_prop) continuous_const
          refine Filter.mem_of_superset (hopen.mem_nhds ?_) fun (_ : ℝ) (hlt : _ < 0) ↦ le_of_lt hlt
          change g j (v + (-(0 : ℝ)) • w) < 0
          rw [neg_zero, zero_smul, add_zero]
          exact hgj_lt
    obtain ⟨ε, hε_pos, hε_mem⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      ((Filter.Eventually.and hev_pos hev_neg).filter_mono nhdsWithin_le_nhds)).exists
    have hplus : v + ε • w ∈ P := by rw [hPJ]; exact hε_mem.1
    have hminus : v + (-ε) • w ∈ P := by rw [hPJ]; exact hε_mem.2
    have hmid : (1 / 2 : ℝ) • (v + ε • w) + (1 / 2 : ℝ) • (v + (-ε) • w) = v := by
      simp only [smul_add, neg_smul, smul_neg]; module
    have hsame := hv.2 hplus hminus ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), half_pos zero_lt_one,
      half_pos zero_lt_one, add_halves 1, hmid⟩
    have hεw : ε • w = 0 := by simpa using hsame
    rcases smul_eq_zero.mp hεw with h0 | hw0
    · exact (mem_Ioi.mp hε_pos).ne' h0
    · exact hw hw0
  obtain ⟨j₀, hj₀J, hgj₀v, hlin_ne⟩ := hex_j
  refine ⟨{x ∈ P | g j₀ x = 0}, hfac_mem j₀ hj₀J, ⟨hvP, hgj₀v⟩, fun hw_span ↦ hlin_ne ?_⟩
  have hvanish : ∀ u ∈ vectorSpan ℝ {x ∈ P | g j₀ x = 0}, (g j₀).contLinear u = 0 := by
    intro u hu
    rw [vectorSpan_def] at hu
    refine Submodule.span_induction (fun _ hx ↦ ?_) (map_zero _)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [map_smul, hx, smul_zero]) hu
    rcases hx with ⟨a, ha, b, hb, rfl⟩
    change (g j₀).contLinear (a - b) = 0
    rw [← vsub_eq_sub, (g j₀).contLinear_apply_vsub a b, vsub_eq_sub, ha.2, hb.2, sub_self]
  exact hvanish w hw_span

end IrredundantFacets

/-! ### 2. Restricted vertex sum (`thm:restricted-sum`) -/

section RestrictedVertexSum

/-- Lemma `thm:restricted-sum` (`\label{thm:restricted-sum}`): if `F : Fin k → Set (ℝ^d)` enumerates
the facets of a `d`-dimensional polytope `P` (`1 ≤ d`), `h i` is a nonzero normal vector to `F i`,
and `h 0, …, h (r - 1)` lie in a proper subspace of `ℝ^d`, then
`vertexCount P ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ r ≤ i.val), vertexCount (F i)`. -/
theorem sum_vertices_restricted_ge {d k r : ℕ} (hd : 1 ≤ d)
    {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsPolytope P) (hdim : affineDim P = d)
    (F : Fin k → Set (EuclideanSpace ℝ (Fin d)))
    (hF_mem : ∀ i : Fin k, F i ∈ facetsFinset hP)
    (hF_surj : ∀ G ∈ facetsFinset hP, ∃ i : Fin k, F i = G)
    (h : Fin k → EuclideanSpace ℝ (Fin d))
    (hh_ne : ∀ i : Fin k, h i ≠ 0)
    (hh_orth : ∀ (i : Fin k) (u : EuclideanSpace ℝ (Fin d)), u ∈ vectorSpan ℝ (F i) →
      ⟪h i, u⟫_ℝ = 0)
    (hr : r ≤ k)
    (hsub : Submodule.span ℝ (Set.range (fun j : Fin r ↦ h ⟨j.val, by omega⟩)) ≠ ⊤) :
    vertexCount P ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ r ≤ i.val), vertexCount (F i) := by
  classical
  let S₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (Set.range (fun j : Fin r ↦ h ⟨j.val, by omega⟩))
  have horth_ne : S₀ᗮ ≠ ⊥ := by
    intro hbot
    apply hsub
    have hsum := Submodule.finrank_add_finrank_orthogonal S₀
    rw [hbot, finrank_bot, add_zero] at hsum
    exact Submodule.eq_top_of_finrank_eq hsum
  obtain ⟨w, hw_mem, hw_ne⟩ : ∃ w ∈ S₀ᗮ, w ≠ 0 := by
    by_contra hall; push Not at hall
    exact horth_ne (eq_bot_iff.mpr fun x hx ↦ hall x hx)
  have hw_orth_init : ∀ i : Fin k, i.val < r → ⟪h i, w⟫_ℝ = 0 := by
    intro i hi
    have hmem : h i ∈ S₀ := Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩
    exact Submodule.inner_right_of_mem_orthogonal hmem hw_mem
  have hdim_V : affineDim P = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [hdim, finrank_euclideanSpace_fin]
  let vertFin (i : Fin k) : Finset (EuclideanSpace ℝ (Fin d)) :=
    (hP.of_isFace ((mem_facetsFinset_iff hP).mp (hF_mem i)).1).extremePoints_finite.toFinset
  let tailIdx : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ r ≤ i.val)
  have hcov : P.extremePoints ℝ ⊆ (tailIdx.biUnion vertFin : Finset _) := by
    intro v hv
    obtain ⟨G, hG, hvG, hwG⟩ := exists_isFacet_mem_not_parallel hP hdim_V hv hw_ne
    obtain ⟨i, rfl⟩ := hF_surj G hG
    have hinner_ne : ⟪h i, w⟫_ℝ ≠ 0 := fun h0 ↦ by
      apply hwG
      let L : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (ℝ ∙ h i)ᗮ
      have hspan_le : vectorSpan ℝ (F i) ≤ L := fun u hu ↦ by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
        exact hh_orth i u hu
      have hfr_L : Module.finrank ℝ L + 1 = d := by
        dsimp only [L]
        have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ h i)
        rw [finrank_span_singleton (hh_ne i), finrank_euclideanSpace_fin] at hsum
        omega
      have hfr_F : Module.finrank ℝ (vectorSpan ℝ (F i)) = d - 1 := by
        have hfac := ((mem_facetsFinset_iff hP).mp hG).2.2.2
        rw [hdim, affineDim_def] at hfac
        have hfac' : Module.finrank ℝ (vectorSpan ℝ (F i)) + 1 = d :=
          Nat.cast_injective (WithBot.coe_inj.mp (by exact_mod_cast hfac))
        omega
      have hLeq : vectorSpan ℝ (F i) = L := Submodule.eq_of_le_of_finrank_eq hspan_le (by omega)
      rw [hLeq, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
      exact h0
    have hi_ge : r ≤ i.val := by
      by_contra hlt; exact hinner_ne (hw_orth_init i (by omega))
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_ge⟩, ?_⟩
    rw [Set.Finite.mem_toFinset, ((mem_facetsFinset_iff hP).mp hG).1.extremePoints_eq]
    exact ⟨hv, hvG⟩
  calc vertexCount P = (P.extremePoints ℝ).ncard := rfl
    _ ≤ ((tailIdx.biUnion vertFin : Finset _) : Set _).ncard :=
        Set.ncard_le_ncard hcov (Finset.finite_toSet _)
    _ = (tailIdx.biUnion vertFin).card := Set.ncard_coe_finset _
    _ ≤ ∑ i ∈ tailIdx, (vertFin i).card := Finset.card_biUnion_le
    _ = ∑ i ∈ tailIdx, vertexCount (F i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [vertexCount_def, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

end RestrictedVertexSum

end Papers.arxiv_2606_30856
