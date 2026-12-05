module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesa Julin, Giampiero Palatucci, "A
   counterexample to the fractional Michael-Simon inequality", arXiv:2610.27973,
   https://arxiv.org/abs/2610.27973. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27973.AnnularFamily

import PaperLib.Geometry.FractionalPerimeter.MeanCurvature
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Smooth Representative Geometry, Boundary Sphere Decomposition, and Outer Sphere Fixing

This module formalizes under standard Lean axioms the smooth open representative
`openSmoothRep r = int(closure(A(r)))`, its decomposition into at most $N$ smooth concentric
boundary spheres with explicit `surfaceMeasure` and `boundaryOutwardUnitNormal`, and outer-sphere
fixing `ρ_{m-1} = R` for maximizers via dilation homogeneity (see `InnerCurvature` for vanishing
of fractional mean curvature on the internal spheres).

## Main declarations

* `Papers.arxiv_2610_27973.openSmoothRep`,
  `Papers.arxiv_2610_27973.openSmoothRep_ae_eq_annularSet`,
  `Papers.arxiv_2610_27973.isCompactSmoothDomain_closure_openSmoothRep`,
  `Papers.arxiv_2610_27973.isSmoothBoundedDomain_openSmoothRep`: canonical smooth open
  representative of `annularSet r` and equality of classical and fractional perimeters.
* `Papers.arxiv_2610_27973.exists_concentricSpheres_openSmoothRep`,
  `Papers.arxiv_2610_27973.openSmoothRep_maximizer_outerSphere`,
  `Papers.arxiv_2610_27973.exists_concentricSpheres_of_isMaxOn_radialSimplex`: concentric-sphere
  decomposition of `frontier (openSmoothRep r)`, `surfaceMeasure`, and `boundaryOutwardUnitNormal`,
  together with `ρ_{m-1} = R` for maximizers.

## Source correspondence

* `Julin-Palatucci_MS-fractional.tex`:
  * `\label{lemma_max}`, `\label{eq_zero}` (lines 217--342)

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_27973

open Bornology Filter MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace NNReal Pointwise Topology

section MaximizerGeometry

variable {n : ℕ}

private theorem nontrivial_euclid_geom (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ ?_⟩
  have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h
  simp at this

private theorem volume_sphere_eq_zero_geom (hn : 1 ≤ n) (ρ : ℝ) :
    volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ) = 0 := by
  have := nontrivial_euclid_geom hn
  have hae := (volume : Measure (EuclideanSpace ℝ (Fin n))).addHaar_closedBall_ae_eq_ball 0 ρ
  have hsub : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆
      Metric.closedBall 0 ρ \ Metric.ball 0 ρ := fun x hx ↦ ⟨hx.le, not_lt_of_ge hx.ge⟩
  exact measure_mono_null hsub (ae_eq_set.mp hae).1

/-- The canonical open representative `int(closure(A(r)))` of `annularSet r`. -/
def openSmoothRep {N : ℕ} (r : Fin N → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  interior (closure (annularSet (n := n) r))

/-- Unfolding identity for `openSmoothRep`. -/
theorem openSmoothRep_def {N : ℕ} (r : Fin N → ℝ) :
    openSmoothRep (n := n) r = interior (closure (annularSet (n := n) r)) :=
  rfl

/-- `openSmoothRep r` is open. -/
theorem isOpen_openSmoothRep {N : ℕ} (r : Fin N → ℝ) : IsOpen (openSmoothRep (n := n) r) :=
  isOpen_interior

/-- `annularSet r` is contained in `openSmoothRep r`. -/
theorem annularSet_subset_openSmoothRep {N : ℕ} (r : Fin N → ℝ) :
    annularSet (n := n) r ⊆ openSmoothRep (n := n) r :=
  interior_maximal subset_closure (isOpen_annularSet r)

private theorem closure_ball_diff_closedBall_zero (hn : 1 ≤ n) {b : ℝ} (hb : 0 < b) :
    closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) b \ Metric.closedBall 0 0) =
      Metric.closedBall 0 b := by
  let E := EuclideanSpace ℝ (Fin n)
  refine Subset.antisymm
    (closure_minimal (Set.sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall)
    fun x hx ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  rw [mem_closedBall_zero_iff] at hx
  by_cases hx0 : x = 0
  · subst hx0
    let e₀ : E := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he₀ : ‖e₀‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simp [e₀]
    let δ : ℝ := min (ε / 2) (b / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hb)
    refine ⟨δ • e₀, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, he₀, mul_one, Real.norm_of_nonneg hδ.le]
      linarith [min_le_right (ε / 2) (b / 2)]
    · rw [mem_closedBall_zero_iff, norm_smul, he₀, mul_one, Real.norm_of_nonneg hδ.le]
      linarith
    · rw [dist_zero_left, norm_smul, he₀, mul_one, Real.norm_of_nonneg hδ.le]
      linarith [min_le_left (ε / 2) (b / 2)]
  · by_cases hlt : ‖x‖ < b
    · refine ⟨x, ⟨mem_ball_zero_iff.mpr hlt, ?_⟩, by simpa using hε⟩
      rw [mem_closedBall_zero_iff]
      linarith [norm_pos_iff.mpr hx0]
    · have hxb : ‖x‖ = b := le_antisymm hx (not_lt.mp hlt)
      let δ : ℝ := min (ε / 2) (b / 2)
      have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hb)
      have hpos_r : 0 < b - δ := by linarith [min_le_right (ε / 2) (b / 2)]
      let y : E := ((b - δ) / b) • x
      have hy_norm : ‖y‖ = b - δ := by
        dsimp [y]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpos_r.le hb.le), hxb,
          div_mul_cancel₀ _ hb.ne']
      have hxy_norm : ‖x - y‖ = δ := by
        have hsub : x - y = (δ / b) • x := by
          dsimp [y]
          have hcoef : (1 : ℝ) - (b - δ) / b = δ / b := by
            field_simp [hb.ne']
            ring
          rw [← hcoef, sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg hδ.le hb.le), hxb,
          div_mul_cancel₀ _ hb.ne']
      refine ⟨y, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, hy_norm]; linarith
      · rw [mem_closedBall_zero_iff, hy_norm]; linarith
      · rw [dist_eq_norm, hxy_norm]; linarith [min_le_left (ε / 2) (b / 2)]

private theorem closure_shell_eq_Icc_norm (hn : 1 ≤ n) {a b : ℝ} (ha : 0 ≤ a) :
    closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) b \ Metric.closedBall 0 a) =
      if a < b then {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ∈ Icc a b} else ∅ := by
  split_ifs with hab
  · rcases eq_or_lt_of_le ha with rfl | hapos
    · rw [closure_ball_diff_closedBall_zero hn hab]
      ext x
      simp [norm_nonneg]
    · rw [TauCeti.PDE.closure_ball_diff_closedBall 0 hapos hab]
      ext x
      simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt, mem_Icc,
        Set.mem_ofPred_eq, and_comm]
  · have hemp : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) b \ Metric.closedBall 0 a = ∅ := by
      ext x
      simp only [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le,
        mem_empty_iff_false, iff_false, not_and]
      intro hlt hgt
      linarith
    rw [hemp, closure_empty]

private theorem closure_annularSet_diff_subset_spheres (hn : 1 ≤ n) {N : ℕ} {R : ℝ}
    {r : Fin N → ℝ} (hr : r ∈ radialSimplex N R) :
    closure (annularSet (n := n) r) \ annularSet r ⊆
      ⋃ i : Fin N, Metric.sphere 0 (r i) := by
  have hcl : closure (annularSet (n := n) r) =
      ⋃ j : Fin (N / 2),
        closure (Metric.ball 0 (r ⟨2 * j.1 + 1, by omega⟩) \
          Metric.closedBall 0 (r ⟨2 * j.1, by omega⟩)) :=
    closure_iUnion_of_finite _
  intro x ⟨hxcl, hxnot⟩
  rw [hcl, mem_iUnion] at hxcl
  rcases hxcl with ⟨j, hxj⟩
  rw [closure_shell_eq_Icc_norm hn (radialSimplex_nonneg hr ⟨2 * j.1, by omega⟩)] at hxj
  split_ifs at hxj with hab
  · rcases hxj with ⟨hle1, hle2⟩
    by_cases heq1 : ‖x‖ = r ⟨2 * j.1, by omega⟩
    · exact mem_iUnion.mpr ⟨⟨2 * j.1, by omega⟩, by simpa [mem_sphere_zero_iff_norm] using heq1⟩
    · by_cases heq2 : ‖x‖ = r ⟨2 * j.1 + 1, by omega⟩
      · exact mem_iUnion.mpr
          ⟨⟨2 * j.1 + 1, by omega⟩, by simpa [mem_sphere_zero_iff_norm] using heq2⟩
      · exfalso
        exact hxnot (mem_annularSet_iff.mpr
          ⟨j, lt_of_le_of_ne hle1 (Ne.symm heq1), lt_of_le_of_ne hle2 heq2⟩)
  · exact False.elim hxj

/-- `openSmoothRep r` agrees almost everywhere with `annularSet r` (`1 ≤ n`,
`r ∈ radialSimplex N R`). -/
theorem openSmoothRep_ae_eq_annularSet (hn : 1 ≤ n) {N : ℕ} {R : ℝ}
    {r : Fin N → ℝ} (hr : r ∈ radialSimplex N R) :
    openSmoothRep (n := n) r =ᵐ[volume] annularSet (n := n) r := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · have hsub : openSmoothRep (n := n) r \ annularSet r ⊆
        ⋃ i : Fin N, Metric.sphere 0 (r i) :=
      (sdiff_subset_sdiff interior_subset Subset.rfl).trans
        (closure_annularSet_diff_subset_spheres hn hr)
    exact measure_mono_null hsub
      (measure_iUnion_null fun i ↦ volume_sphere_eq_zero_geom hn (r i))
  · rw [sdiff_eq_empty.mpr (annularSet_subset_openSmoothRep r), measure_empty]

/-- Fractional perimeter agrees on `openSmoothRep r` and `annularSet r`. -/
theorem nonlocalInteraction_openSmoothRep_eq (hn : 1 ≤ n) (s : ℝ) {N : ℕ} {R : ℝ}
    {r : Fin N → ℝ} (hr : r ∈ radialSimplex N R) :
    MeasureTheory.nonlocalInteraction s (openSmoothRep (n := n) r) (openSmoothRep r)ᶜ =
      MeasureTheory.nonlocalInteraction s (annularSet (n := n) r) (annularSet r)ᶜ := by
  have hae := openSmoothRep_ae_eq_annularSet (n := n) hn hr
  exact MeasureTheory.nonlocalInteraction_congr_ae s hae hae.compl

/-- Classical perimeter agrees on `openSmoothRep r` and `annularSet r`. -/
theorem perimeter_openSmoothRep_eq (hn : 1 ≤ n) {N : ℕ} {R : ℝ}
    {r : Fin N → ℝ} (hr : r ∈ radialSimplex N R) :
    TauCeti.perimeter volume ⊤ (openSmoothRep (n := n) r) =
      TauCeti.perimeter volume ⊤ (annularSet (n := n) r) :=
  TauCeti.perimeter_congr_ae (ae_restrict_of_ae (openSmoothRep_ae_eq_annularSet hn hr))

/-- For `1 ≤ n` and `r ∈ radialSimplex N R`, `openSmoothRep r ⊆ Metric.ball 0 R`. -/
theorem openSmoothRep_subset_ball (hn : 1 ≤ n) {N : ℕ} {R : ℝ}
    {r : Fin N → ℝ} (hr : r ∈ radialSimplex N R) :
    openSmoothRep (n := n) r ⊆ Metric.ball 0 R := by
  rcases le_or_gt R 0 with hR | hR
  · have hemp : annularSet (n := n) r = ∅ :=
      eq_empty_of_subset (annularSet_subset_ball hr) (Metric.ball_eq_empty.mpr hR)
    simp [openSmoothRep_def, hemp]
  · have hcl : closure (annularSet (n := n) r) ⊆ Metric.closedBall 0 R :=
      closure_minimal ((annularSet_subset_ball hr).trans ball_subset_closedBall)
        isClosed_closedBall
    exact (interior_mono hcl).trans_eq (TauCeti.PDE.interior_closedBall_eq_ball hn 0 hR)

/-- Householder linear isometry exchanging any two vectors of equal norm in
`EuclideanSpace ℝ (Fin n)`. -/
private theorem exists_linearIsometryEquiv_of_norm_eq {x y : EuclideanSpace ℝ (Fin n)}
    (hxy : ‖x‖ = ‖y‖) :
    ∃ L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), L x = y := by
  let E := EuclideanSpace ℝ (Fin n)
  by_cases heq : x = y
  · exact ⟨LinearIsometryEquiv.refl ℝ E, heq⟩
  · let v : E := x - y
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr heq
    have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    let f : E →ₗ[ℝ] E :=
      LinearMap.id - ((2 / ‖v‖ ^ 2) • innerSL ℝ v).toLinearMap.smulRight v
    have hf_apply (z : E) : f z = z - (2 * ⟪v, z⟫_ℝ / ‖v‖ ^ 2) • v := by
      change z - (((2 / ‖v‖ ^ 2) • innerSL ℝ v) z) • v = z - (2 * ⟪v, z⟫_ℝ / ‖v‖ ^ 2) • v
      rw [smul_apply, innerSL_apply_apply, smul_eq_mul]
      congr 2
      ring
    have hf_norm (z : E) : ‖f z‖ = ‖z‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hf_apply,
        norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right, real_inner_comm z v]
      have hv2 : ‖v‖ ^ 2 ≠ 0 := hv_sq.ne'
      field_simp [hv2]
      ring
    have hf_inv (z : E) : f (f z) = z := by
      rw [hf_apply (f z), hf_apply z, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hv2 : ‖v‖ ^ 2 ≠ 0 := hv_sq.ne'
      have hinner : 2 * (⟪v, z⟫_ℝ - 2 * ⟪v, z⟫_ℝ / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 =
          -(2 * ⟪v, z⟫_ℝ / ‖v‖ ^ 2) := by
        field_simp [hv2]
        ring
      rw [hinner, neg_smul, sub_neg_eq_add, sub_add_cancel]
    let L : E ≃ₗᵢ[ℝ] E :=
      { toLinearEquiv := LinearEquiv.ofInvolutive f hf_inv
        norm_map' := hf_norm }
    refine ⟨L, ?_⟩
    change f x = y
    rw [hf_apply]
    have hvx : 2 * ⟪v, x⟫_ℝ = ‖v‖ ^ 2 := by
      dsimp [v]
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, hxy,
        real_inner_comm y x]
      ring
    rw [hvx, div_self hv_sq.ne', one_smul]
    dsimp [v]
    abel

/-- Radial $O(n)$-symmetry of `openSmoothRep r`. -/
theorem openSmoothRep_radial {N : ℕ} (r : Fin N → ℝ) {x y : EuclideanSpace ℝ (Fin n)}
    (hxy : ‖x‖ = ‖y‖) :
    x ∈ openSmoothRep r ↔ y ∈ openSmoothRep r := by
  suffices ∀ u w : EuclideanSpace ℝ (Fin n), ‖u‖ = ‖w‖ →
      u ∈ openSmoothRep r → w ∈ openSmoothRep r from
    ⟨this x y hxy, this y x hxy.symm⟩
  intro u w huw hu
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_of_norm_eq huw
  have himgA : L '' annularSet r = annularSet r := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact (annularSet_radial r (L.norm_map q).symm).mp hq
    · intro hz
      refine ⟨L.symm z, (annularSet_radial r ?_).mpr hz, L.apply_symm_apply z⟩
      simp
  have himg : L '' openSmoothRep r = openSmoothRep r := by
    change L.toHomeomorph '' interior (closure (annularSet r)) = interior (closure (annularSet r))
    rw [L.toHomeomorph.image_interior, L.toHomeomorph.image_closure]
    change interior (closure (L '' annularSet r)) = interior (closure (annularSet r))
    rw [himgA]
  rw [← hL, ← himg]
  exact ⟨u, hu, rfl⟩

/-- Radial Competitor Admissibility Lemma: if `f : ℝ → ℝ` is strictly increasing on `[0, ∞)` with
`f 0 = 0` and `f R = R`, and `Φ : ℝⁿ → ℝⁿ` is surjective with `‖Φ x‖ = f ‖x‖` everywhere, then
`f ∘ r ∈ radialSimplex N R`, `Φ '' annularSet r = annularSet (f ∘ r)`, and
`Φ '' openSmoothRep r =ᵐ[volume] annularSet (f ∘ r)`. -/
theorem radialDiffeomorph_image_openSmoothRep_ae_eq (hn : 1 ≤ n) {N : ℕ} {R : ℝ}
    {r : Fin N → ℝ} (hr : r ∈ radialSimplex N R) {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Ici 0)) (hf0 : f 0 = 0) (hfR : f R = R)
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ_surj : Function.Surjective Φ) (hΦ_norm : ∀ x, ‖Φ x‖ = f ‖x‖) :
    f ∘ r ∈ radialSimplex N R ∧
      Φ '' annularSet (n := n) r = annularSet (f ∘ r) ∧
      Φ '' openSmoothRep (n := n) r =ᵐ[volume] annularSet (f ∘ r) := by
  have hfr : f ∘ r ∈ radialSimplex N R :=
    comp_mem_radialSimplex hr hf0 hfR
      (hf_mono.monotoneOn.mono fun x hx ↦ hx.1)
  have himgA : Φ '' annularSet (n := n) r = annularSet (f ∘ r) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases mem_annularSet_iff.mp hx with ⟨j, hj1, hj2⟩
      refine mem_annularSet_iff.mpr ⟨j, ?_, ?_⟩
      · rw [Function.comp_apply, hΦ_norm]
        exact hf_mono (radialSimplex_nonneg hr _) (norm_nonneg x) hj1
      · rw [Function.comp_apply, hΦ_norm]
        exact hf_mono (norm_nonneg x) (radialSimplex_nonneg hr _) hj2
    · intro hy
      obtain ⟨x, rfl⟩ := hΦ_surj y
      rcases mem_annularSet_iff.mp hy with ⟨j, hj1, hj2⟩
      rw [Function.comp_apply, hΦ_norm] at hj1 hj2
      refine ⟨x, mem_annularSet_iff.mpr ⟨j, ?_, ?_⟩, rfl⟩
      · by_contra hle
        exact not_le_of_gt hj1 (hf_mono.monotoneOn (norm_nonneg x)
          (radialSimplex_nonneg hr _) (not_lt.mp hle))
      · by_contra hle
        exact not_le_of_gt hj2 (hf_mono.monotoneOn (radialSimplex_nonneg hr _)
          (norm_nonneg x) (not_lt.mp hle))
  refine ⟨hfr, himgA, ?_⟩
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · have hsub : (Φ '' openSmoothRep (n := n) r) \ annularSet (f ∘ r) ⊆
        ⋃ i : Fin N, Metric.sphere 0 (f (r i)) := by
      rintro _ ⟨⟨x, hx, rfl⟩, hxnot⟩
      have hxnotA : x ∉ annularSet (n := n) r := fun hA ↦
        hxnot (himgA ▸ ⟨x, hA, rfl⟩)
      have hxsph := closure_annularSet_diff_subset_spheres hn hr ⟨interior_subset hx, hxnotA⟩
      rw [mem_iUnion] at hxsph ⊢
      rcases hxsph with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      rw [mem_sphere_zero_iff_norm, hΦ_norm, mem_sphere_zero_iff_norm.mp hi]
    exact measure_mono_null hsub
      (measure_iUnion_null fun i ↦ volume_sphere_eq_zero_geom hn (f (r i)))
  · have hsub : annularSet (n := n) (f ∘ r) ⊆ Φ '' openSmoothRep r :=
      himgA ▸ image_mono (annularSet_subset_openSmoothRep r)
    rw [sdiff_eq_empty.mpr hsub, measure_empty]

/-! #### Merged radial shell decomposition and boundary sphere geometry -/

private theorem interior_union_of_disjoint_isClosed {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsClosed Ω₁) (h₂ : IsClosed Ω₂) (hdisj : Disjoint Ω₁ Ω₂) :
    interior (Ω₁ ∪ Ω₂) = interior Ω₁ ∪ interior Ω₂ := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (union_subset (interior_mono subset_union_left) (interior_mono subset_union_right))
  rcases (interior_subset hx : x ∈ Ω₁ ∪ Ω₂) with hx₁ | hx₂
  · left
    refine interior_maximal (fun y hy ↦ ?_)
      (isOpen_interior.sdiff h₂) ⟨hx, Disjoint.notMem_of_mem_left hdisj hx₁⟩
    exact (interior_subset hy.1).resolve_right hy.2
  · right
    refine interior_maximal (fun y hy ↦ ?_)
      (isOpen_interior.sdiff h₁) ⟨hx, Disjoint.notMem_of_mem_right hdisj hx₂⟩
    exact (interior_subset hy.1).resolve_left hy.2

private theorem frontier_union_of_disjoint_compactSmooth
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : TauCeti.PDE.IsCompactSmoothDomain Ω₁) (h₂ : TauCeti.PDE.IsCompactSmoothDomain Ω₂)
    (hdisj : Disjoint Ω₁ Ω₂) :
    frontier (Ω₁ ∪ Ω₂) = frontier Ω₁ ∪ frontier Ω₂ := by
  rw [(h₁.union_of_disjoint h₂ hdisj).frontier_eq_diff, h₁.frontier_eq_diff, h₂.frontier_eq_diff,
    interior_union_of_disjoint_isClosed h₁.isClosed h₂.isClosed hdisj]
  ext x
  simp only [Set.mem_sdiff, mem_union]
  constructor
  · rintro ⟨hx₁ | hx₂, hnot⟩
    · exact Or.inl ⟨hx₁, fun hi₁ ↦ hnot (Or.inl hi₁)⟩
    · exact Or.inr ⟨hx₂, fun hi₂ ↦ hnot (Or.inr hi₂)⟩
  · rintro (⟨hx₁, hni₁⟩ | ⟨hx₂, hni₂⟩)
    · refine ⟨Or.inl hx₁, ?_⟩
      rintro (hi₁ | hi₂)
      · exact hni₁ hi₁
      · exact Disjoint.notMem_of_mem_left hdisj hx₁ (interior_subset hi₂)
    · refine ⟨Or.inr hx₂, ?_⟩
      rintro (hi₁ | hi₂)
      · exact Disjoint.notMem_of_mem_right hdisj hx₂ (interior_subset hi₁)
      · exact hni₂ hi₂

private theorem surfaceMeasure_union_of_disjoint_compactSmooth
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : TauCeti.PDE.IsCompactSmoothDomain Ω₁) (h₂ : TauCeti.PDE.IsCompactSmoothDomain Ω₂)
    (hdisj : Disjoint Ω₁ Ω₂) :
    TauCeti.PDE.surfaceMeasure (Ω₁ ∪ Ω₂) =
      TauCeti.PDE.surfaceMeasure Ω₁ + TauCeti.PDE.surfaceMeasure Ω₂ := by
  have hd_fr : Disjoint (frontier Ω₁) (frontier Ω₂) :=
    hdisj.mono h₁.frontier_subset h₂.frontier_subset
  rw [TauCeti.PDE.surfaceMeasure_def, TauCeti.PDE.surfaceMeasure_def,
    TauCeti.PDE.surfaceMeasure_def, frontier_union_of_disjoint_compactSmooth h₁ h₂ hdisj]
  exact Measure.restrict_union hd_fr isClosed_frontier.measurableSet

private theorem hasInwardUnitNormalAt_mono_open_eq {A B U : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsOpen A) (hB : IsOpen B) (hU : IsOpen U) {x₀ ν : EuclideanSpace ℝ (Fin n)}
    (hx₀U : x₀ ∈ U) (heq : U ∩ A = U ∩ B)
    (h : TauCeti.PDE.HasInwardUnitNormalAt A ν x₀) :
    TauCeti.PDE.HasInwardUnitNormalAt B ν x₀ := by
  have hfr_eq : U ∩ frontier A = U ∩ frontier B := by
    ext y
    simp only [mem_inter_iff]
    refine ⟨fun ⟨hyU, hycl, hyni⟩ ↦ ⟨hyU, ?_, ?_⟩, fun ⟨hyU, hycl, hyni⟩ ↦ ⟨hyU, ?_, ?_⟩⟩
    · rw [_root_.mem_closure_iff] at hycl ⊢
      intro W hW hyW
      obtain ⟨z, ⟨hzW, hzU⟩, hzA⟩ := hycl (W ∩ U) (hW.inter hU) ⟨hyW, hyU⟩
      exact ⟨z, hzW, (Set.ext_iff.mp heq z |>.mp ⟨hzU, hzA⟩).2⟩
    · rw [hB.interior_eq]; rw [hA.interior_eq] at hyni
      exact fun hyB ↦ hyni (Set.ext_iff.mp heq y |>.mpr ⟨hyU, hyB⟩).2
    · rw [_root_.mem_closure_iff] at hycl ⊢
      intro W hW hyW
      obtain ⟨z, ⟨hzW, hzU⟩, hzB⟩ := hycl (W ∩ U) (hW.inter hU) ⟨hyW, hyU⟩
      exact ⟨z, hzW, (Set.ext_iff.mp heq z |>.mpr ⟨hzU, hzB⟩).2⟩
    · rw [hA.interior_eq]; rw [hB.interior_eq] at hyni
      exact fun hyA ↦ hyni (Set.ext_iff.mp heq y |>.mp ⟨hyU, hyA⟩).2
  rcases TauCeti.PDE.hasInwardUnitNormalAt_iff.mp h with ⟨hxfr, hν, ⟨ε, hε, hray⟩, htan⟩
  refine TauCeti.PDE.hasInwardUnitNormalAt_iff.mpr ⟨?_, hν, ?_, ?_⟩
  · exact (Set.ext_iff.mp hfr_eq x₀ |>.mp ⟨hx₀U, hxfr⟩).2
  · have hcont : Continuous (fun r : ℝ ↦ x₀ + r • ν) := by fun_prop
    have hev : ∀ᶠ r : ℝ in 𝓝 0, x₀ + r • ν ∈ U :=
      hcont.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa using hx₀U))
    obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨min ε δ, lt_min hε hδ, fun r hr ↦ ?_⟩
    have hrU : x₀ + r • ν ∈ U := hδU
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2.trans_le (min_le_right ε δ))
    have hrA : x₀ + r • ν ∈ A := hray r ⟨hr.1, hr.2.trans_le (min_le_left ε δ)⟩
    exact (Set.ext_iff.mp heq _ |>.mp ⟨hrU, hrA⟩).2
  · intro τ hτ
    obtain ⟨γ, hγ0, hγd, hγfr⟩ := htan τ hτ
    refine ⟨γ, hγ0, hγd, ?_⟩
    have hγU : ∀ᶠ r in 𝓝 (0 : ℝ), γ r ∈ U :=
      hγd.continuousAt.preimage_mem_nhds (hU.mem_nhds (hγ0 ▸ hx₀U))
    filter_upwards [hγU, hγfr] with r hrU hrfr
    exact (Set.ext_iff.mp hfr_eq (γ r) |>.mp ⟨hrU, hrfr⟩).2

private theorem boundaryOutwardUnitNormal_union_left (hn : 2 ≤ n)
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : TauCeti.PDE.IsCompactSmoothDomain Ω₁) (h₂ : TauCeti.PDE.IsCompactSmoothDomain Ω₂)
    (hdisj : Disjoint Ω₁ Ω₂) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω₁) :
    TauCeti.PDE.boundaryOutwardUnitNormal (Ω₁ ∪ Ω₂) x =
      TauCeti.PDE.boundaryOutwardUnitNormal Ω₁ x := by
  have hx1 : x ∈ frontier (interior Ω₁) := h₁.frontier_interior.symm ▸ hx
  have h12 := h₁.union_of_disjoint h₂ hdisj
  have hx12 : x ∈ frontier (interior (Ω₁ ∪ Ω₂)) := by
    rw [h12.frontier_interior, frontier_union_of_disjoint_compactSmooth h₁ h₂ hdisj]
    exact Or.inl hx
  have hxU : x ∈ Ω₂ᶜ := Disjoint.notMem_of_mem_left hdisj (h₁.frontier_subset hx)
  have heq : Ω₂ᶜ ∩ interior Ω₁ = Ω₂ᶜ ∩ interior (Ω₁ ∪ Ω₂) := by
    rw [interior_union_of_disjoint_isClosed h₁.isClosed h₂.isClosed hdisj]
    ext y
    simp only [mem_inter_iff, mem_compl_iff, mem_union]
    exact ⟨fun ⟨hy2, hy1⟩ ↦ ⟨hy2, Or.inl hy1⟩,
      fun ⟨hy2, h⟩ ↦ ⟨hy2, h.resolve_right fun hi2 ↦ hy2 (interior_subset hi2)⟩⟩
  have hin1 := TauCeti.PDE.hasInwardUnitNormalAt_boundaryInwardUnitNormal hn
    h₁.isSmoothBoundedDomain_interior hx1
  have hin12 := hasInwardUnitNormalAt_mono_open_eq isOpen_interior isOpen_interior
    h₂.isClosed.isOpen_compl hxU heq hin1
  have heq_in := (TauCeti.PDE.hasInwardUnitNormalAt_iff_eq_boundaryInwardUnitNormal hn
    h12.isSmoothBoundedDomain_interior hx12).mp hin12
  rw [TauCeti.PDE.boundaryOutwardUnitNormal_def, TauCeti.PDE.boundaryOutwardUnitNormal_def,
    heq_in]

private theorem boundaryOutwardUnitNormal_union_right (hn : 2 ≤ n)
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : TauCeti.PDE.IsCompactSmoothDomain Ω₁) (h₂ : TauCeti.PDE.IsCompactSmoothDomain Ω₂)
    (hdisj : Disjoint Ω₁ Ω₂) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω₂) :
    TauCeti.PDE.boundaryOutwardUnitNormal (Ω₁ ∪ Ω₂) x =
      TauCeti.PDE.boundaryOutwardUnitNormal Ω₂ x := by
  rw [union_comm]
  exact boundaryOutwardUnitNormal_union_left hn h₂ h₁ hdisj.symm hx

private def rawShellIntervals {N : ℕ} (r : Fin N → ℝ) : List (ℝ × ℝ) :=
  (List.finRange (N / 2)).filterMap fun j ↦
    if r ⟨2 * j.1, by omega⟩ < r ⟨2 * j.1 + 1, by omega⟩ then
      some (r ⟨2 * j.1, by omega⟩, r ⟨2 * j.1 + 1, by omega⟩)
    else none

private def mergeStep (p : ℝ × ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [p]
  | q :: qs => if p.2 = q.1 then (p.1, q.2) :: qs else p :: q :: qs

private def mergeIntervals : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | p :: ps => mergeStep p (mergeIntervals ps)

private def shellSet (p : ℝ × ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  if p.1 = 0 then Metric.closedBall 0 p.2 else Metric.closedBall 0 p.2 \ Metric.ball 0 p.1

private def shellUnion : List (ℝ × ℝ) → Set (EuclideanSpace ℝ (Fin n))
  | [] => ∅
  | p :: ps => shellSet p ∪ shellUnion ps

private def sphereSignList : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | p :: ps =>
    (if p.1 = 0 then [(p.2, (1 : ℝ))] else [(p.1, (-1 : ℝ)), (p.2, (1 : ℝ))]) ++
      sphereSignList ps

private theorem shellSet_eq_Icc {p : ℝ × ℝ} (_hp0 : 0 ≤ p.1) :
    shellSet (n := n) p = {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ∈ Icc p.1 p.2} := by
  dsimp [shellSet]
  split_ifs with h0
  · rw [h0]
    ext x
    simp [norm_nonneg]
  · ext x
    simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt, mem_Icc,
      Set.mem_ofPred_eq, and_comm]

private theorem rawShellIntervals_valid (hn : 1 ≤ n) {N : ℕ} {R : ℝ} {r : Fin N → ℝ}
    (hr : r ∈ radialSimplex N R) :
    (∀ p ∈ rawShellIntervals r,
      0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ R ∧ (∃ i : Fin N, p.1 = r i) ∧ (∃ i : Fin N, p.2 = r i)) ∧
    List.Pairwise (fun p q : ℝ × ℝ ↦ p.2 ≤ q.1) (rawShellIntervals r) ∧
    (rawShellIntervals r).length ≤ N / 2 ∧
    closure (annularSet (n := n) r) =
      {x : EuclideanSpace ℝ (Fin n) | ∃ p ∈ rawShellIntervals r, ‖x‖ ∈ Icc p.1 p.2} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [rawShellIntervals, List.mem_filterMap] at hp
    rcases hp with ⟨j, _, hj⟩
    change (if r ⟨2 * j.1, by omega⟩ < r ⟨2 * j.1 + 1, by omega⟩ then
      some (r ⟨2 * j.1, by omega⟩, r ⟨2 * j.1 + 1, by omega⟩) else none) = some p at hj
    split_ifs at hj with hab
    injection hj with hj'
    subst hj'
    exact ⟨radialSimplex_nonneg hr _, hab, radialSimplex_le hr _,
      ⟨⟨2 * j.1, by omega⟩, rfl⟩, ⟨⟨2 * j.1 + 1, by omega⟩, rfl⟩⟩
  · rw [rawShellIntervals, List.pairwise_filterMap]
    refine (List.pairwise_lt_finRange (N / 2)).imp fun {j₁ j₂} hlt p hp q hq ↦ ?_
    split_ifs at hp with h1
    split_ifs at hq with h2
    injection hp with hp'
    injection hq with hq'
    subst hp' hq'
    exact hr.2.1 (Fin.mk_le_mk.mpr (by have : j₁.1 < j₂.1 := hlt; omega))
  · calc
      (rawShellIntervals r).length
        ≤ (List.finRange (N / 2)).length := List.length_filterMap_le _ _
      _ = N / 2 := List.length_finRange
  · have hcl : closure (annularSet (n := n) r) =
        ⋃ j : Fin (N / 2),
          closure (Metric.ball 0 (r ⟨2 * j.1 + 1, by omega⟩) \
            Metric.closedBall 0 (r ⟨2 * j.1, by omega⟩)) :=
      closure_iUnion_of_finite _
    rw [hcl]
    ext x
    simp only [mem_iUnion, Set.mem_ofPred_eq, rawShellIntervals, List.mem_filterMap,
      List.mem_finRange, true_and]
    constructor
    · rintro ⟨j, hxj⟩
      rw [closure_shell_eq_Icc_norm hn (radialSimplex_nonneg hr ⟨2 * j.1, by omega⟩)] at hxj
      split_ifs at hxj with hab
      · refine ⟨(r ⟨2 * j.1, by omega⟩, r ⟨2 * j.1 + 1, by omega⟩), ⟨j, ?_⟩, hxj⟩
        split_ifs with h
        · rfl
        · exact absurd hab h
      · exact False.elim hxj
    · rintro ⟨p, ⟨j, hj⟩, hxp⟩
      split_ifs at hj with hab
      injection hj with hp'
      rw [← hp'] at hxp
      refine ⟨j, ?_⟩
      rw [closure_shell_eq_Icc_norm hn (radialSimplex_nonneg hr ⟨2 * j.1, by omega⟩)]
      split_ifs with h
      · exact hxp
      · exact absurd hab h

private theorem mergeStep_spec {N : ℕ} {R : ℝ} {r : Fin N → ℝ} {p : ℝ × ℝ} {qs : List (ℝ × ℝ)}
    (hp : 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ R ∧ (∃ i : Fin N, p.1 = r i) ∧ (∃ i : Fin N, p.2 = r i))
    (hpq : ∀ q ∈ qs, p.2 ≤ q.1)
    (hqs : (∀ q ∈ qs, 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ R ∧
        (∃ i : Fin N, q.1 = r i) ∧ (∃ i : Fin N, q.2 = r i)) ∧
      List.Pairwise (fun a b : ℝ × ℝ ↦ a.2 < b.1) qs) :
    (∀ q ∈ mergeStep p qs, 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ R ∧
        (∃ i : Fin N, q.1 = r i) ∧ (∃ i : Fin N, q.2 = r i)) ∧
      List.Pairwise (fun a b : ℝ × ℝ ↦ a.2 < b.1) (mergeStep p qs) ∧
      (∀ q ∈ mergeStep p qs, p.1 ≤ q.1) ∧
      (mergeStep p qs).length ≤ qs.length + 1 ∧
      (∀ t : ℝ, (∃ q ∈ mergeStep p qs, t ∈ Icc q.1 q.2) ↔
        t ∈ Icc p.1 p.2 ∨ ∃ q ∈ qs, t ∈ Icc q.1 q.2) := by
  cases qs with
  | nil =>
    refine ⟨by simpa [mergeStep] using hp, List.pairwise_singleton _ _,
      by simp [mergeStep], by simp [mergeStep], fun t ↦ by simp [mergeStep]⟩
  | cons q₀ qs' =>
    have hq₀ := hqs.1 q₀ List.mem_cons_self
    have hpq₀ : p.2 ≤ q₀.1 := hpq q₀ List.mem_cons_self
    have hpw := List.pairwise_cons.mp hqs.2
    dsimp [mergeStep]
    split_ifs with heq
    · refine ⟨fun q hq ↦ ?_, List.pairwise_cons.mpr ⟨fun b hb ↦ hpw.1 b hb, hpw.2⟩,
        fun q hq ↦ ?_, by simp, fun t ↦ ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨hp.1, hp.2.1.trans (heq ▸ hq₀.2.1), hq₀.2.2.1, hp.2.2.2.1, hq₀.2.2.2.2⟩
        · exact hqs.1 q (List.mem_cons_of_mem _ hq')
      · rcases List.mem_cons.mp hq with rfl | hq'
        · exact le_rfl
        · exact (hp.2.1.le.trans hpq₀).trans (hq₀.2.1.le.trans (hpw.1 q hq').le)
      · simp only [List.mem_cons, exists_eq_or_imp, mem_Icc]
        refine ⟨?_, ?_⟩
        · rintro (⟨ht1, ht2⟩ | ⟨q, hq, ht1, ht2⟩)
          · exact (le_total t p.2).elim (fun htp ↦ Or.inl ⟨ht1, htp⟩)
              (fun hpt ↦ Or.inr (Or.inl ⟨heq ▸ hpt, ht2⟩))
          · exact Or.inr (Or.inr ⟨q, hq, ht1, ht2⟩)
        · rintro (⟨ht1, ht2⟩ | ⟨ht1, ht2⟩ | ⟨q, hq, ht1, ht2⟩)
          · exact Or.inl ⟨ht1, ht2.trans (heq ▸ hq₀.2.1.le)⟩
          · exact Or.inl ⟨hp.2.1.le.trans (heq ▸ ht1), ht2⟩
          · exact Or.inr ⟨q, hq, ht1, ht2⟩
    · have hlt : p.2 < q₀.1 := lt_of_le_of_ne hpq₀ heq
      refine ⟨fun q hq ↦ ?_, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hqs.2⟩,
        fun q hq ↦ ?_, by simp, fun t ↦ by simp⟩
      · exact (List.mem_cons.mp hq).elim (fun h ↦ h ▸ hp) (fun h ↦ hqs.1 q h)
      · exact (List.mem_cons.mp hb).elim (fun h ↦ h ▸ hlt)
          (fun h ↦ hlt.trans (hq₀.2.1.trans (hpw.1 b h)))
      · exact (List.mem_cons.mp hq).elim (fun h ↦ h ▸ le_rfl)
          (fun h ↦ hp.2.1.le.trans (hpq q h))

private theorem mergeIntervals_spec {N : ℕ} {R : ℝ} {r : Fin N → ℝ} (ps : List (ℝ × ℝ))
    (hps_mem : ∀ p ∈ ps, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ R ∧
      (∃ i : Fin N, p.1 = r i) ∧ (∃ i : Fin N, p.2 = r i))
    (hps_pw : List.Pairwise (fun a b : ℝ × ℝ ↦ a.2 ≤ b.1) ps) :
    (∀ q ∈ mergeIntervals ps, 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ R ∧
        (∃ i : Fin N, q.1 = r i) ∧ (∃ i : Fin N, q.2 = r i)) ∧
      List.Pairwise (fun a b : ℝ × ℝ ↦ a.2 < b.1) (mergeIntervals ps) ∧
      (∀ t : ℝ, (∀ p ∈ ps, t ≤ p.1) → ∀ q ∈ mergeIntervals ps, t ≤ q.1) ∧
      (mergeIntervals ps).length ≤ ps.length ∧
      (∀ t : ℝ, (∃ q ∈ mergeIntervals ps, t ∈ Icc q.1 q.2) ↔
        ∃ p ∈ ps, t ∈ Icc p.1 p.2) := by
  induction ps with
  | nil =>
    exact ⟨by simp [mergeIntervals], List.Pairwise.nil, by simp [mergeIntervals],
      by simp [mergeIntervals], by simp [mergeIntervals]⟩
  | cons p ps ih =>
    have hpw := List.pairwise_cons.mp hps_pw
    have hp := hps_mem p List.mem_cons_self
    obtain ⟨hmem_ih, hpw_ih, hmin_ih, hlen_ih, heq_ih⟩ :=
      ih (fun q hq ↦ hps_mem q (List.mem_cons_of_mem _ hq)) hpw.2
    obtain ⟨h1, h2, h3, h4, h5⟩ := mergeStep_spec hp (hmin_ih p.2 hpw.1) ⟨hmem_ih, hpw_ih⟩
    refine ⟨h1, h2, fun t ht q hq ↦ (ht p List.mem_cons_self).trans (h3 q hq),
      h4.trans (Nat.succ_le_succ hlen_ih), fun t ↦ ?_⟩
    rw [mergeIntervals, h5 t, heq_ih t]; simp

private theorem shellUnion_eq_setOf {ps : List (ℝ × ℝ)} (hps : ∀ p ∈ ps, 0 ≤ p.1) :
    shellUnion (n := n) ps = {x : EuclideanSpace ℝ (Fin n) | ∃ p ∈ ps, ‖x‖ ∈ Icc p.1 p.2} := by
  induction ps with
  | nil => simp [shellUnion]
  | cons p ps ih =>
    rw [shellUnion, shellSet_eq_Icc (hps p List.mem_cons_self),
      ih fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)]
    ext x; simp

private theorem isCompactSmoothDomain_shellSet {p : ℝ × ℝ} (hp0 : 0 ≤ p.1) (hp : p.1 < p.2) :
    TauCeti.PDE.IsCompactSmoothDomain (shellSet (n := n) p) := by
  dsimp [shellSet]
  split_ifs with h0
  · exact TauCeti.PDE.isCompactSmoothDomain_closedBall 0 (h0 ▸ hp)
  · exact TauCeti.PDE.isCompactSmoothDomain_annulus 0 (lt_of_le_of_ne hp0 (Ne.symm h0)) hp

private theorem frontier_shellSet {p : ℝ × ℝ} (hn : 1 ≤ n) (hp0 : 0 ≤ p.1) (hp : p.1 < p.2) :
    frontier (shellSet (n := n) p) =
      if p.1 = 0 then Metric.sphere 0 p.2 else Metric.sphere 0 p.2 ∪ Metric.sphere 0 p.1 := by
  dsimp [shellSet]
  split_ifs with h0
  · exact TauCeti.PDE.frontier_closedBall_eq_sphere hn 0 (h0 ▸ hp)
  · exact TauCeti.PDE.frontier_annulus 0 (lt_of_le_of_ne hp0 (Ne.symm h0)) hp

private theorem shellSet_disjoint_shellUnion {p : ℝ × ℝ} {ps : List (ℝ × ℝ)}
    (hp0 : 0 ≤ p.1) (hps0 : ∀ q ∈ ps, 0 ≤ q.1) (hlt : ∀ q ∈ ps, p.2 < q.1) :
    Disjoint (shellSet (n := n) p) (shellUnion ps) := by
  rw [shellSet_eq_Icc hp0, shellUnion_eq_setOf hps0, Set.disjoint_left]
  rintro x ⟨_, hx2⟩ ⟨q, hq, hq1, _⟩; linarith [hlt q hq]

private theorem isCompactSmoothDomain_shellUnion {ps : List (ℝ × ℝ)}
    (hps : ∀ p ∈ ps, 0 ≤ p.1 ∧ p.1 < p.2)
    (hpw : List.Pairwise (fun a b : ℝ × ℝ ↦ a.2 < b.1) ps) :
    TauCeti.PDE.IsCompactSmoothDomain (shellUnion (n := n) ps) := by
  induction ps with
  | nil => simp [shellUnion]
  | cons p ps ih =>
    have hpw' := List.pairwise_cons.mp hpw
    have hp := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, 0 ≤ q.1 ∧ q.1 < q.2 := fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)
    exact (isCompactSmoothDomain_shellSet hp.1 hp.2).union_of_disjoint (ih hps' hpw'.2)
      (shellSet_disjoint_shellUnion hp.1 (fun q hq ↦ (hps' q hq).1) hpw'.1)

private theorem frontier_shellUnion (hn : 1 ≤ n) {ps : List (ℝ × ℝ)}
    (hps : ∀ p ∈ ps, 0 ≤ p.1 ∧ p.1 < p.2)
    (hpw : List.Pairwise (fun a b : ℝ × ℝ ↦ a.2 < b.1) ps) :
    frontier (shellUnion (n := n) ps) = ⋃ q ∈ sphereSignList ps, Metric.sphere 0 q.1 := by
  induction ps with
  | nil => simp [shellUnion, sphereSignList]
  | cons p ps ih =>
    have hpw' := List.pairwise_cons.mp hpw
    have hp := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, 0 ≤ q.1 ∧ q.1 < q.2 := fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)
    rw [shellUnion, frontier_union_of_disjoint_compactSmooth
      (isCompactSmoothDomain_shellSet hp.1 hp.2) (isCompactSmoothDomain_shellUnion hps' hpw'.2)
      (shellSet_disjoint_shellUnion hp.1 (fun q hq ↦ (hps' q hq).1) hpw'.1),
      frontier_shellSet hn hp.1 hp.2, ih hps' hpw'.2, sphereSignList]
    ext x
    split_ifs with h0
    · simp
    · simp only [mem_union, mem_iUnion, List.mem_append, List.mem_cons, List.mem_nil_iff,
        or_false, exists_prop]
      constructor
      · rintro ((hx2 | hx1) | ⟨q, hq, hxq⟩)
        · exact ⟨(p.2, 1), Or.inl (Or.inr rfl), hx2⟩
        · exact ⟨(p.1, -1), Or.inl (Or.inl rfl), hx1⟩
        · exact ⟨q, Or.inr hq, hxq⟩
      · rintro ⟨q, ((rfl | rfl) | hq), hxq⟩
        · exact Or.inl (Or.inr hxq)
        · exact Or.inl (Or.inl hxq)
        · exact Or.inr ⟨q, hq, hxq⟩

private theorem surfaceMeasure_shellSet (hn : 2 ≤ n) {p : ℝ × ℝ} (hp0 : 0 ≤ p.1) (hp : p.1 < p.2) :
    TauCeti.PDE.surfaceMeasure (shellSet (n := n) p) =
      if p.1 = 0 then
        (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere 0 p.2)
      else
        (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere 0 p.2) +
        (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere 0 p.1) := by
  dsimp [shellSet]
  split_ifs with h0
  · rw [TauCeti.PDE.surfaceMeasure_def,
      TauCeti.PDE.frontier_closedBall_eq_sphere (by omega) 0 (h0 ▸ hp)]
  · have hdisj : Disjoint (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) p.2)
        (Metric.sphere 0 p.1) :=
      Set.disjoint_left.mpr fun x hx2 hx1 ↦ by
        rw [mem_sphere_zero_iff_norm] at hx2 hx1; linarith
    rw [TauCeti.PDE.surfaceMeasure_def,
      TauCeti.PDE.frontier_annulus 0 (lt_of_le_of_ne hp0 (Ne.symm h0)) hp,
      Measure.restrict_union hdisj isClosed_sphere.measurableSet]

private theorem surfaceMeasure_shellUnion (hn : 2 ≤ n) {ps : List (ℝ × ℝ)}
    (hps : ∀ p ∈ ps, 0 ≤ p.1 ∧ p.1 < p.2)
    (hpw : List.Pairwise (fun a b : ℝ × ℝ ↦ a.2 < b.1) ps) :
    TauCeti.PDE.surfaceMeasure (shellUnion (n := n) ps) =
      ((sphereSignList ps).map fun q : ℝ × ℝ ↦
        (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere 0 q.1)).sum := by
  induction ps with
  | nil => simp [shellUnion, sphereSignList, TauCeti.PDE.surfaceMeasure_def]
  | cons p ps ih =>
    have hpw' := List.pairwise_cons.mp hpw
    have hp := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, 0 ≤ q.1 ∧ q.1 < q.2 := fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)
    rw [shellUnion, surfaceMeasure_union_of_disjoint_compactSmooth
      (isCompactSmoothDomain_shellSet hp.1 hp.2) (isCompactSmoothDomain_shellUnion hps' hpw'.2)
      (shellSet_disjoint_shellUnion hp.1 (fun q hq ↦ (hps' q hq).1) hpw'.1),
      surfaceMeasure_shellSet hn hp.1 hp.2, ih hps' hpw'.2, sphereSignList, List.map_append,
      List.sum_append]
    split_ifs with h0
    · simp
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      abel

private theorem sphereSignList_spec {N : ℕ} {ps : List (ℝ × ℝ)} {R : ℝ} {r : Fin N → ℝ}
    (hps_mem : ∀ p ∈ ps, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ R ∧
      (∃ i : Fin N, p.1 = r i) ∧ (∃ i : Fin N, p.2 = r i))
    (hps_pw : List.Pairwise (fun a b : ℝ × ℝ ↦ a.2 < b.1) ps) :
    (∀ q ∈ sphereSignList ps, 0 < q.1 ∧ q.1 ≤ R ∧ (∃ i : Fin N, q.1 = r i) ∧
        (q.2 = 1 ∨ q.2 = -1)) ∧
      List.Pairwise (fun a b : ℝ × ℝ ↦ a.1 < b.1) (sphereSignList ps) ∧
      (sphereSignList ps).length ≤ 2 * ps.length ∧
      (ps ≠ [] → sphereSignList ps ≠ [] ∧
        (sphereSignList ps).getLast?.map Prod.snd = some 1) := by
  induction ps with
  | nil => simp [sphereSignList]
  | cons p ps ih =>
    have hpw' := List.pairwise_cons.mp hps_pw
    have hp := hps_mem p List.mem_cons_self
    have hps' : ∀ q ∈ ps, 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ R ∧
        (∃ i : Fin N, q.1 = r i) ∧ (∃ i : Fin N, q.2 = r i) :=
      fun q hq ↦ hps_mem q (List.mem_cons_of_mem _ hq)
    obtain ⟨ih_mem, ih_pw, ih_len, ih_last⟩ := ih hps' hpw'.2
    have hhead_gt : ∀ q ∈ sphereSignList ps, p.2 < q.1 := by
      have hgen : ∀ (l : List (ℝ × ℝ)),
          (∀ b ∈ l, p.2 < b.1 ∧ b.1 < b.2) →
          ∀ q ∈ sphereSignList l, p.2 < q.1 := by
        intro l hl q hq
        induction l with
        | nil => simp [sphereSignList] at hq
        | cons b bs ihb =>
          have hb := hl b List.mem_cons_self
          rcases List.mem_append.mp hq with hq | hq
          · split_ifs at hq with h0
            · rw [List.mem_singleton] at hq; subst hq; exact hb.1.trans hb.2
            · rcases List.mem_cons.mp hq with rfl | hq
              · exact hb.1
              · rw [List.mem_singleton] at hq; subst hq; exact hb.1.trans hb.2
          · exact ihb (fun c hc ↦ hl c (List.mem_cons_of_mem _ hc)) hq
      exact hgen ps fun b hb ↦ ⟨hpw'.1 b hb, (hps' b hb).2.1⟩
    refine ⟨fun q hq ↦ ?_, ?_, ?_, fun _ ↦ ?_⟩
    · rcases List.mem_append.mp hq with hq | hq
      · split_ifs at hq with h0
        · rw [List.mem_singleton] at hq; subst hq
          exact ⟨hp.1.trans_lt hp.2.1, hp.2.2.1, hp.2.2.2.2, Or.inl rfl⟩
        · have hp1 : 0 < p.1 := lt_of_le_of_ne hp.1 (Ne.symm h0)
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨hp1, hp.2.1.le.trans hp.2.2.1, hp.2.2.2.1, Or.inr rfl⟩
          · rw [List.mem_singleton] at hq; subst hq
            exact ⟨hp1.trans hp.2.1, hp.2.2.1, hp.2.2.2.2, Or.inl rfl⟩
      · exact ih_mem q hq
    · rw [sphereSignList, List.pairwise_append]
      refine ⟨?_, ih_pw, fun a ha b hb ↦ ?_⟩
      · split_ifs with h0
        · exact List.pairwise_singleton _ _
        · exact List.pairwise_cons.mpr
            ⟨fun b hb ↦ (List.mem_singleton.mp hb) ▸ hp.2.1, List.pairwise_singleton _ _⟩
      · split_ifs at ha with h0
        · exact (List.mem_singleton.mp ha) ▸ hhead_gt b hb
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact hp.2.1.trans (hhead_gt b hb)
          · exact (List.mem_singleton.mp ha) ▸ hhead_gt b hb
    · rw [sphereSignList, List.length_append, List.length_cons]
      have hpre : (if p.1 = 0 then [(p.2, (1 : ℝ))]
          else [(p.1, (-1 : ℝ)), (p.2, (1 : ℝ))]).length ≤ 2 := by split_ifs <;> simp
      omega
    · cases ps with
      | nil =>
        rw [sphereSignList]
        have hnil : sphereSignList [] = [] := rfl
        rw [hnil, List.append_nil]
        split_ifs <;> simp
      | cons b bs =>
        obtain ⟨ih_ne, ih_s⟩ := ih_last (List.cons_ne_nil b bs)
        exact ⟨by rw [sphereSignList]; exact List.append_ne_nil_of_right_ne_nil _ ih_ne,
          by rw [sphereSignList, List.getLast?_append_of_ne_nil _ ih_ne]; exact ih_s⟩

private theorem boundaryOutwardUnitNormal_shellUnion (hn : 2 ≤ n) {ps : List (ℝ × ℝ)}
    (hps : ∀ p ∈ ps, 0 ≤ p.1 ∧ p.1 < p.2)
    (hpw : List.Pairwise (fun a b : ℝ × ℝ ↦ a.2 < b.1) ps)
    {q : ℝ × ℝ} (hq : q ∈ sphereSignList ps)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.sphere 0 q.1) :
    TauCeti.PDE.boundaryOutwardUnitNormal (shellUnion (n := n) ps) x =
      (q.2 * q.1⁻¹) • x := by
  induction ps with
  | nil => simp [sphereSignList] at hq
  | cons p ps ih =>
    have hpw' := List.pairwise_cons.mp hpw
    have hp := hps p List.mem_cons_self
    have hps' : ∀ a ∈ ps, 0 ≤ a.1 ∧ a.1 < a.2 := fun a ha ↦ hps a (List.mem_cons_of_mem _ ha)
    have h1 := isCompactSmoothDomain_shellSet (n := n) hp.1 hp.2
    have h2 := isCompactSmoothDomain_shellUnion (n := n) hps' hpw'.2
    have hdisj := shellSet_disjoint_shellUnion (n := n) hp.1 (fun a ha ↦ (hps' a ha).1) hpw'.1
    rcases List.mem_append.mp hq with hq | hq
    · have hxfr1 : x ∈ frontier (shellSet (n := n) p) := by
        rw [frontier_shellSet (by omega) hp.1 hp.2]
        split_ifs at hq ⊢ with h0
        · rw [List.mem_singleton] at hq; rw [hq] at hx; exact hx
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact Or.inr hx
          · rw [List.mem_singleton] at hq; rw [hq] at hx; exact Or.inl hx
      rw [shellUnion, boundaryOutwardUnitNormal_union_left hn h1 h2 hdisj hxfr1]
      dsimp [shellSet]
      split_ifs at hq ⊢ with h0
      · rw [List.mem_singleton] at hq; subst hq
        simpa using TauCeti.PDE.boundaryOutwardUnitNormal_closedBall hn (h0 ▸ hp.2) hx
      · have hp1 : 0 < p.1 := lt_of_le_of_ne hp.1 (Ne.symm h0)
        rcases List.mem_cons.mp hq with rfl | hq
        · simpa [neg_smul] using TauCeti.PDE.boundaryOutwardUnitNormal_annulus_inner hn hp1 hp.2 hx
        · rw [List.mem_singleton] at hq; subst hq
          simpa using TauCeti.PDE.boundaryOutwardUnitNormal_annulus_outer hn hp1 hp.2 hx
    · have hxfr2 : x ∈ frontier (shellUnion (n := n) ps) := by
        rw [frontier_shellUnion (by omega) hps' hpw'.2]
        exact mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hq, hx⟩⟩
      rw [shellUnion, boundaryOutwardUnitNormal_union_right hn h1 h2 hdisj hxfr2]
      exact ih hps' hpw'.2 hq

private theorem closure_annularSet_eq_shellUnion (hn : 1 ≤ n) {N : ℕ} {R : ℝ}
    {r : Fin N → ℝ} (hr : r ∈ radialSimplex N R) :
    closure (annularSet (n := n) r) =
      shellUnion (n := n) (mergeIntervals (rawShellIntervals r)) := by
  obtain ⟨hmem_raw, hpw_raw, _, hcl_raw⟩ := rawShellIntervals_valid (n := n) hn hr
  obtain ⟨hmem_m, _, _, _, heq_m⟩ := mergeIntervals_spec (rawShellIntervals r) hmem_raw hpw_raw
  rw [hcl_raw, shellUnion_eq_setOf (fun p hp ↦ (hmem_m p hp).1)]
  ext x; exact (heq_m ‖x‖).symm

/-- For `2 ≤ n` and every `r ∈ radialSimplex N R`, `closure (openSmoothRep r)` is a
`TauCeti.PDE.IsCompactSmoothDomain`, `openSmoothRep r` is a `TauCeti.PDE.IsSmoothBoundedDomain`,
and `interior (closure (openSmoothRep r)) = openSmoothRep r`. -/
theorem isCompactSmoothDomain_closure_openSmoothRep (hn : 2 ≤ n) {N : ℕ} {R : ℝ}
    {r : Fin N → ℝ} (hr : r ∈ radialSimplex N R) :
    TauCeti.PDE.IsCompactSmoothDomain (closure (openSmoothRep (n := n) r)) ∧
      TauCeti.PDE.IsSmoothBoundedDomain (openSmoothRep (n := n) r) ∧
      interior (closure (openSmoothRep (n := n) r)) = openSmoothRep (n := n) r := by
  obtain ⟨hmem_raw, hpw_raw, _, _⟩ := rawShellIntervals_valid (n := n) (by omega) hr
  obtain ⟨hmem_m, hpw_m, _, _, _⟩ := mergeIntervals_spec (rawShellIntervals r) hmem_raw hpw_raw
  let U : Set (EuclideanSpace ℝ (Fin n)) := shellUnion (mergeIntervals (rawShellIntervals r))
  have hU_dom : TauCeti.PDE.IsCompactSmoothDomain U :=
    isCompactSmoothDomain_shellUnion (fun p hp ↦ ⟨(hmem_m p hp).1, (hmem_m p hp).2.1⟩) hpw_m
  have hint_U : interior U = openSmoothRep (n := n) r := by
    rw [openSmoothRep_def, closure_annularSet_eq_shellUnion (by omega) hr]
  have hcl_rep : closure (openSmoothRep (n := n) r) = U := by
    rw [← hint_U, hU_dom.closure_interior]
  refine ⟨hcl_rep ▸ hU_dom, hint_U ▸ hU_dom.isSmoothBoundedDomain_interior, ?_⟩
  rw [hcl_rep, hint_U]

/-- Convenience accessor for `TauCeti.PDE.IsSmoothBoundedDomain (openSmoothRep r)`. -/
theorem isSmoothBoundedDomain_openSmoothRep (hn : 2 ≤ n) {N : ℕ} {R : ℝ}
    {r : Fin N → ℝ} (hr : r ∈ radialSimplex N R) :
    TauCeti.PDE.IsSmoothBoundedDomain (openSmoothRep (n := n) r) :=
  (isCompactSmoothDomain_closure_openSmoothRep hn hr).2.1

/-- Smooth concentric-sphere decomposition of `openSmoothRep r` whenever
`(openSmoothRep r).Nonempty` (`2 ≤ n`, `r ∈ radialSimplex N R`): there exist `1 ≤ m ≤ N`,
strictly increasing boundary radii `0 < ρ_0 < ⋯ < ρ_{m-1} ≤ R` (each taken from `r`), and signs
`ε_j ∈ {1, -1}` with `ε_{m-1} = 1`, representing `frontier (openSmoothRep r)`,
`TauCeti.PDE.surfaceMeasure (openSmoothRep r)`, and `TauCeti.PDE.boundaryOutwardUnitNormal`. -/
theorem exists_concentricSpheres_openSmoothRep (hn : 2 ≤ n) {N : ℕ} {R : ℝ}
    {r : Fin N → ℝ} (hr : r ∈ radialSimplex N R)
    (hne : (openSmoothRep (n := n) r).Nonempty) :
    ∃ (m : ℕ) (ρ : Fin m → ℝ) (ε : Fin m → ℝ),
      1 ≤ m ∧ m ≤ N ∧ StrictMono ρ ∧ (∀ j, 0 < ρ j) ∧ (∀ j, ρ j ≤ R) ∧
      (∀ j, ∃ i : Fin N, ρ j = r i) ∧
      (∀ j, ε j = 1 ∨ ε j = -1) ∧
      (∀ hm : 0 < m, ε ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = 1) ∧
      frontier (openSmoothRep (n := n) r) = ⋃ j : Fin m, Metric.sphere 0 (ρ j) ∧
      TauCeti.PDE.surfaceMeasure (openSmoothRep (n := n) r) =
        ∑ j : Fin m, (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (Metric.sphere 0 (ρ j)) ∧
      ∀ j : Fin m, ∀ x ∈ Metric.sphere 0 (ρ j),
        TauCeti.PDE.boundaryOutwardUnitNormal (openSmoothRep (n := n) r) x =
          (ε j * (ρ j)⁻¹) • x := by
  obtain ⟨hmem_raw, hpw_raw, hlen_raw, _⟩ := rawShellIntervals_valid (n := n) (by omega) hr
  obtain ⟨hmem_m, hpw_m, _, hlen_m, _⟩ := mergeIntervals_spec (rawShellIntervals r) hmem_raw hpw_raw
  let ps := mergeIntervals (rawShellIntervals r)
  let qs := sphereSignList ps
  have hps_ne : ps ≠ [] := fun hnil ↦ hne.ne_empty (by
    rw [openSmoothRep_def, closure_annularSet_eq_shellUnion (by omega) hr]
    change interior (shellUnion ps) = ∅
    rw [hnil, shellUnion, interior_empty])
  obtain ⟨hqs_mem, hqs_pw, hqs_len, hqs_last⟩ := sphereSignList_spec hmem_m hpw_m
  obtain ⟨hqs_ne, hqs_last_sign⟩ := hqs_last hps_ne
  let m : ℕ := qs.length
  let ρ : Fin m → ℝ := fun j ↦ (qs.get j).1
  let ε : Fin m → ℝ := fun j ↦ (qs.get j).2
  have hm_pos : 1 ≤ m := List.length_pos_iff.mpr hqs_ne
  have hm_le : m ≤ N := by dsimp [m, qs, ps]; omega
  have hU_dom : TauCeti.PDE.IsCompactSmoothDomain (shellUnion (n := n) ps) :=
    isCompactSmoothDomain_shellUnion (fun p hp ↦ ⟨(hmem_m p hp).1, (hmem_m p hp).2.1⟩) hpw_m
  have hint_U : interior (shellUnion (n := n) ps) = openSmoothRep (n := n) r := by
    rw [openSmoothRep_def, closure_annularSet_eq_shellUnion (by omega) hr]
  refine ⟨m, ρ, ε, hm_pos, hm_le, fun i j hij ↦ (List.pairwise_iff_get.mp hqs_pw) i j hij,
    fun j ↦ (hqs_mem _ (List.get_mem qs j)).1,
    fun j ↦ (hqs_mem _ (List.get_mem qs j)).2.1,
    fun j ↦ (hqs_mem _ (List.get_mem qs j)).2.2.1,
    fun j ↦ (hqs_mem _ (List.get_mem qs j)).2.2.2, ?_, ?_, ?_, ?_⟩
  · intro hm
    have hgetLast? : qs.getLast? = some (qs.get ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) := by
      rw [List.getLast?_eq_some_getLast hqs_ne, List.getLast_eq_getElem hqs_ne]; rfl
    rw [hgetLast?, Option.map_some, Option.some.injEq] at hqs_last_sign
    exact hqs_last_sign
  · rw [← hint_U, hU_dom.frontier_interior,
      frontier_shellUnion (by omega) (fun p hp ↦ ⟨(hmem_m p hp).1, (hmem_m p hp).2.1⟩) hpw_m]
    ext x; simp only [mem_iUnion, ρ]
    exact ⟨fun ⟨q, hq, hx⟩ ↦ let ⟨j, hj⟩ := List.mem_iff_get.mp hq; ⟨j, hj ▸ hx⟩,
      fun ⟨j, hx⟩ ↦ ⟨qs.get j, List.get_mem qs j, hx⟩⟩
  · rw [← hint_U, hU_dom.surfaceMeasure_interior,
      surfaceMeasure_shellUnion hn (fun p hp ↦ ⟨(hmem_m p hp).1, (hmem_m p hp).2.1⟩) hpw_m]
    rw [Fin.sum_univ_def]
    change (List.map (fun q : ℝ × ℝ ↦
        (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.sphere 0 q.1)) qs).sum =
      (List.map (fun j : Fin m ↦
        (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (Metric.sphere 0 (qs.get j).1)) (List.finRange m)).sum
    congr 1
    refine List.ext_get (by simp [m]) fun i hi1 hi2 ↦ ?_
    simp
  · intro j x hx
    rw [← hint_U, TauCeti.PDE.boundaryOutwardUnitNormal_interior]
    exact boundaryOutwardUnitNormal_shellUnion hn
      (fun p hp ↦ ⟨(hmem_m p hp).1, (hmem_m p hp).2.1⟩) hpw_m (List.get_mem qs j) hx

private theorem annularSet_dilation_of_strict_lt {N : ℕ} {R lam : ℝ} (hlam : 1 ≤ lam)
    {r : Fin N → ℝ} (_hr : r ∈ radialSimplex N R)
    (hlt : ∀ x ∈ annularSet (n := n) r, ‖x‖ < R / lam) :
    annularSet (n := n) (fun i ↦ min (lam * r i) R) =
      (lam • ·) '' annularSet (n := n) r := by
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  ext y
  constructor
  · intro hy
    rcases mem_annularSet_iff.mp hy with ⟨j, hy1, hy2⟩
    have hy_lt1 : ‖y‖ < lam * r ⟨2 * j.1 + 1, by omega⟩ := hy2.trans_le (min_le_left _ _)
    have ha_le : lam * r ⟨2 * j.1, by omega⟩ ≤ ‖y‖ := by
      rcases le_or_gt (lam * r ⟨2 * j.1, by omega⟩) R with hle | hgt
      · exact (min_eq_left hle ▸ hy1).le
      · rw [min_eq_right hgt.le] at hy1; linarith [hy2.trans_le (min_le_right _ _)]
    have hy_gt : r ⟨2 * j.1, by omega⟩ < ‖lam⁻¹ • y‖ := by
      have hne : r ⟨2 * j.1, by omega⟩ ≠ ‖lam⁻¹ • y‖ := by
        intro heq
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)] at heq
        have heq' : lam * r ⟨2 * j.1, by omega⟩ = ‖y‖ := by rw [heq]; field_simp [hlam_pos.ne']
        rcases le_or_gt (lam * r ⟨2 * j.1, by omega⟩) R with hle | hgt
        · rw [min_eq_left hle] at hy1; linarith
        · linarith [hy2.trans_le (min_le_right _ _)]
      have hle : r ⟨2 * j.1, by omega⟩ ≤ ‖lam⁻¹ • y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le), inv_mul_eq_div,
          le_div_iff₀ hlam_pos, mul_comm]
        exact ha_le
      exact lt_of_le_of_ne hle hne
    have hy_lt : ‖lam⁻¹ • y‖ < r ⟨2 * j.1 + 1, by omega⟩ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le), inv_mul_eq_div,
        div_lt_iff₀ hlam_pos, mul_comm]
      exact hy_lt1
    exact ⟨lam⁻¹ • y, mem_annularSet_iff.mpr ⟨j, hy_gt, hy_lt⟩, smul_inv_smul₀ hlam_pos.ne' y⟩
  · rintro ⟨x, hx, rfl⟩
    have hxR : ‖x‖ < R / lam := hlt x hx
    rcases mem_annularSet_iff.mp hx with ⟨j, hx1, hx2⟩
    have hnorm : ‖lam • x‖ = lam * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
    have hxR_lt : lam * ‖x‖ < R := (lt_div_iff₀' hlam_pos).mp hxR
    have ha_le : lam * r ⟨2 * j.1, by omega⟩ < R :=
      (mul_lt_mul_of_pos_left hx1 hlam_pos).trans hxR_lt
    refine mem_annularSet_iff.mpr ⟨j, ?_, ?_⟩ <;> rw [hnorm]
    · exact min_lt_iff.mpr (Or.inl (mul_lt_mul_of_pos_left hx1 hlam_pos)) |>.trans_le' (le_refl _)
    · exact lt_min (mul_lt_mul_of_pos_left hx2 hlam_pos) hxR_lt

private theorem not_mem_frontier_of_norm_gt {N : ℕ} {r : Fin N → ℝ} {m : ℕ} {ρ : Fin m → ℝ}
    (hm : 1 ≤ m) (hρ_mono : StrictMono ρ)
    (hfr : frontier (openSmoothRep (n := n) r) = (⋃ j : Fin m, Metric.sphere 0 (ρ j)))
    {y : EuclideanSpace ℝ (Fin n)} (hy : ρ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ < ‖y‖) :
    y ∉ frontier (openSmoothRep (n := n) r) := by
  intro hmem
  rw [hfr, mem_iUnion] at hmem
  rcases hmem with ⟨j, hj⟩
  rw [mem_sphere_zero_iff_norm] at hj
  have hle : ρ j ≤ ρ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ :=
    hρ_mono.monotone (Fin.mk_le_mk.mpr (by omega))
  linarith

private theorem mem_openSmoothRep_of_ray_outside (hn : 1 ≤ n) {N : ℕ} {R : ℝ}
    {r : Fin N → ℝ} (hr : r ∈ radialSimplex N R) {m : ℕ} {ρ : Fin m → ℝ}
    (hm : 1 ≤ m) (hρ_mono : StrictMono ρ)
    (hfr : frontier (openSmoothRep (n := n) r) = (⋃ j : Fin m, Metric.sphere 0 (ρ j)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ openSmoothRep (n := n) r) :
    ‖x‖ < ρ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
  let ρ_max : ℝ := ρ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  have hx_lt : ‖x‖ < ρ_max := by
    by_contra hge
    have hge' : ρ_max ≤ ‖x‖ := not_lt.mp hge
    have hex_big : ∃ y ∈ openSmoothRep (n := n) r, max ρ_max 0 < ‖y‖ := by
      rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
      · have hx0' : x = 0 := norm_eq_zero.mp hx0.symm
        subst hx0'
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (isOpen_openSmoothRep r) 0 hx
        let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
        have he₀ : ‖e₀‖ = 1 := by
          rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
          simp [e₀]
        refine ⟨(δ / 2) • e₀, hδ_sub ?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_smul, he₀, mul_one, Real.norm_of_nonneg (half_pos hδ).le]
          exact half_lt_self hδ
        · rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (half_pos hδ).le]
          have hρ0 : ρ_max ≤ 0 := by simpa using hge'
          rw [max_eq_right hρ0]
          exact half_pos hδ
      · obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp (isOpen_openSmoothRep r) x hx
        let y : EuclideanSpace ℝ (Fin n) := (1 + δ / (2 * ‖x‖)) • x
        have hy_norm : ‖y‖ = ‖x‖ + δ / 2 := by
          dsimp [y]
          rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul]
          have hdiv : δ / (2 * ‖x‖) * ‖x‖ = δ / 2 := by field_simp [hxpos.ne']
          linarith
        have hy_dist : dist y x < δ := by
          have hsub : y - x = (δ / (2 * ‖x‖)) • x := by
            dsimp [y]
            rw [add_smul, one_smul, add_sub_cancel_left]
          rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
          have hdiv : δ / (2 * ‖x‖) * ‖x‖ = δ / 2 := by field_simp [hxpos.ne']
          linarith
        refine ⟨y, hδ_sub hy_dist, ?_⟩
        rw [hy_norm]
        have hx_ge_max : max ρ_max 0 ≤ ‖x‖ := max_le hge' hxpos.le
        linarith
    rcases hex_big with ⟨y, hy, hy_gt⟩
    have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt (le_max_right ρ_max 0) hy_gt
    have hy_gt_ρ : ρ_max < ‖y‖ := lt_of_le_of_lt (le_max_left ρ_max 0) hy_gt
    let T : ℝ := max ‖y‖ (max R 0 + 1)
    have hT_le : ‖y‖ ≤ T := le_max_left _ _
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (t / ‖y‖) • y
    have hγ_norm : ∀ t ≥ 0, ‖γ t‖ = t := fun t ht ↦ by
      dsimp [γ]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht hy_pos.le), div_mul_cancel₀ _ hy_pos.ne']
    have hγ_cont : Continuous γ := by fun_prop
    have hconn : IsConnected (Icc ‖y‖ T) := isConnected_Icc hT_le
    let S : Set (EuclideanSpace ℝ (Fin n)) := openSmoothRep (n := n) r
    have hsub : Icc ‖y‖ T ⊆ γ ⁻¹' S ∪ γ ⁻¹' (closure S)ᶜ := by
      intro t ht
      have ht0 : 0 ≤ t := hy_pos.le.trans ht.1
      have hgt_ρ : ρ_max < ‖γ t‖ := by rw [hγ_norm t ht0]; exact hy_gt_ρ.trans_le ht.1
      have hnot_fr := not_mem_frontier_of_norm_gt hm hρ_mono hfr hgt_ρ
      by_cases hcl : γ t ∈ closure S
      · left
        have hint : γ t ∈ interior S := by
          by_contra hni
          exact hnot_fr ⟨hcl, hni⟩
        rwa [(isOpen_openSmoothRep r).interior_eq] at hint
      · exact Or.inr hcl
    have hpre_conn : IsPreconnected (Icc ‖y‖ T) := hconn.isPreconnected
    have h_either := hpre_conn.subset_or_subset (isOpen_openSmoothRep r |>.preimage hγ_cont)
      (isClosed_closure.isOpen_compl.preimage hγ_cont) ?_ hsub
    · rcases h_either with hleft | hright
      · have hT_mem : T ∈ Icc ‖y‖ T := ⟨hT_le, le_rfl⟩
        have hγT_in : γ T ∈ openSmoothRep (n := n) r := hleft hT_mem
        have hγT_ball := openSmoothRep_subset_ball hn hr hγT_in
        rw [mem_ball_zero_iff, hγ_norm T (hy_pos.le.trans hT_le)] at hγT_ball
        have : R < T := lt_of_le_of_lt (le_max_left R 0)
          (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
        linarith
      · have hy_mem : ‖y‖ ∈ Icc ‖y‖ T := ⟨le_rfl, hT_le⟩
        have hγy_eq : γ ‖y‖ = y := by
          dsimp [γ]
          rw [div_self hy_pos.ne', one_smul]
        have hnotcl := hright hy_mem
        rw [mem_preimage, hγy_eq, mem_compl_iff] at hnotcl
        exact hnotcl (subset_closure hy)
    · exact Set.disjoint_iff.mpr fun t ⟨h1, h2⟩ ↦ h2 (subset_closure h1)
  exact hx_lt

/-- Outer-sphere homogeneity lemma: for `2 ≤ n`, `0 < s < 1`, `2 ≤ N`, `Even N`, and `0 < R`,
if `r ∈ radialSimplex N R` maximizes
`t ↦ (nonlocalInteraction s (annularSet t) (annularSet t)ᶜ).toReal`
on `radialSimplex N R`, then `(openSmoothRep r).Nonempty` and the outermost boundary radius equals
`R` (so `Metric.sphere 0 R ⊆ frontier (openSmoothRep r)`). -/
theorem openSmoothRep_maximizer_outerSphere (hn : 2 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {N : ℕ} (hN : 2 ≤ N) (hEven : Even N)
    {R : ℝ} (hR : 0 < R) {r : Fin N → ℝ} (hr : r ∈ radialSimplex N R)
    (hmax : IsMaxOn
      (fun t : Fin N → ℝ ↦
        (MeasureTheory.nonlocalInteraction s (annularSet (n := n) t) (annularSet t)ᶜ).toReal)
      (radialSimplex N R) r) :
    (openSmoothRep (n := n) r).Nonempty ∧
      ∀ (m : ℕ) (ρ : Fin m → ℝ) (hm : 1 ≤ m), StrictMono ρ → (∀ j, ρ j ≤ R) →
        frontier (openSmoothRep (n := n) r) = (⋃ j : Fin m, Metric.sphere 0 (ρ j)) →
        ρ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = R := by
  obtain ⟨hpos_ball, hge_ball⟩ :=
    ball_energy_le_of_isMaxOn_radialSimplex hn hs0 hs1 hN hEven hR hmax
  have hpos_r : 0 < (MeasureTheory.nonlocalInteraction s (annularSet (n := n) r)
      (annularSet r)ᶜ).toReal := hpos_ball.trans_le hge_ball
  have hne : (openSmoothRep (n := n) r).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hA_empty : annularSet (n := n) r = ∅ :=
      eq_empty_of_subset (annularSet_subset_openSmoothRep r) hemp
    simp [hA_empty] at hpos_r
  refine ⟨hne, fun m ρ hm hρ_mono hρ_le hfr ↦ ?_⟩
  let ρ_max : ℝ := ρ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  have hρ_max_le : ρ_max ≤ R := hρ_le ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  by_contra hneR
  have hρ_max_lt : ρ_max < R := lt_of_le_of_ne hρ_max_le hneR
  have hlt_rep : ∀ x ∈ openSmoothRep (n := n) r, ‖x‖ < ρ_max :=
    fun x hx ↦ mem_openSmoothRep_of_ray_outside (by omega) hr hm hρ_mono hfr hx
  have hρ_max_pos : 0 < ρ_max := by
    rcases hne with ⟨x₀, hx₀⟩
    exact (norm_nonneg x₀).trans_lt (hlt_rep x₀ hx₀)
  let lam : ℝ := (1 + R / ρ_max) / 2
  have h_one_lt_Rdiv : 1 < R / ρ_max := (one_lt_div hρ_max_pos).mpr hρ_max_lt
  have hlam_gt1 : 1 < lam := by dsimp [lam]; linarith
  have hlam_lt_Rdiv : lam < R / ρ_max := by dsimp [lam]; linarith
  have hρ_max_lt_Rdiv : ρ_max < R / lam := by
    rw [lt_div_iff₀ (zero_lt_one.trans hlam_gt1)]
    have := mul_lt_mul_of_pos_left hlam_lt_Rdiv hρ_max_pos
    rw [mul_div_cancel₀ _ hρ_max_pos.ne'] at this
    linarith [mul_comm ρ_max lam]
  have hlt_ann : ∀ x ∈ annularSet (n := n) r, ‖x‖ < R / lam :=
    fun x hx ↦ (hlt_rep x (annularSet_subset_openSmoothRep r hx)).trans hρ_max_lt_Rdiv
  let r' : Fin N → ℝ := fun i ↦ min (lam * r i) R
  have hr'_mem : r' ∈ radialSimplex N R := dilationTrunc_mem_radialSimplex hlam_gt1.le hr
  have himg : annularSet (n := n) r' = (lam • ·) '' annularSet (n := n) r :=
    annularSet_dilation_of_strict_lt hlam_gt1.le hr hlt_ann
  have hinj : Function.Injective (lam • · : EuclideanSpace ℝ (Fin n) → _) :=
    smul_right_injective _ (zero_lt_one.trans hlam_gt1).ne'
  have hsurj : Function.Surjective (lam • · : EuclideanSpace ℝ (Fin n) → _) :=
    fun y ↦ ⟨lam⁻¹ • y, smul_inv_smul₀ (zero_lt_one.trans hlam_gt1).ne' y⟩
  have hcompl : ((lam • ·) '' annularSet (n := n) r)ᶜ =
      (lam • ·) '' (annularSet (n := n) r)ᶜ := by
    ext y
    rcases hsurj y with ⟨x, rfl⟩
    simp only [mem_compl_iff, mem_image]
    constructor
    · intro hx; exact ⟨x, fun h ↦ hx ⟨x, h, rfl⟩, rfl⟩
    · rintro ⟨z, hz, hzx⟩ ⟨w, hw, hwx⟩
      exact hz (hinj (hzx.trans hwx.symm) ▸ hw)
  have hscale :
      MeasureTheory.nonlocalInteraction s (annularSet (n := n) r') (annularSet r')ᶜ =
        ENNReal.ofReal (lam ^ ((n : ℝ) - s)) *
          MeasureTheory.nonlocalInteraction s (annularSet (n := n) r) (annularSet r)ᶜ := by
    rw [himg, hcompl, MeasureTheory.nonlocalInteraction_smul (zero_lt_one.trans hlam_gt1),
      finrank_euclideanSpace_fin]
  have hE_lt_top :
      MeasureTheory.nonlocalInteraction s (annularSet (n := n) r) (annularSet r)ᶜ < ⊤ :=
    (MeasureTheory.tendsto_toReal_nonlocalInteraction_compl_of_tendsto_l1
      (by rw [finrank_euclideanSpace_fin]; exact hn) hs0 hs1
      (measurableSet_annularSet r).nullMeasurableSet
      (fun _ ↦ (measurableSet_annularSet r).nullMeasurableSet)
      (by simp)
      ⟨TauCeti.perimeter volume ⊤ (annularSet r),
        perimeter_annularSet_lt_top (by omega) hEven hR.le hr, fun _ ↦ le_rfl⟩).2.1
  have hscale_real :
      (MeasureTheory.nonlocalInteraction s (annularSet (n := n) r') (annularSet r')ᶜ).toReal =
        lam ^ ((n : ℝ) - s) *
          (MeasureTheory.nonlocalInteraction s (annularSet (n := n) r) (annularSet r)ᶜ).toReal := by
    rw [hscale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)]
  have hexp_pos : 0 < (n : ℝ) - s := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow_gt1 : 1 < lam ^ ((n : ℝ) - s) :=
    Real.one_lt_rpow hlam_gt1 hexp_pos
  have hstrict :
      (MeasureTheory.nonlocalInteraction s (annularSet (n := n) r) (annularSet r)ᶜ).toReal <
        (MeasureTheory.nonlocalInteraction s (annularSet (n := n) r') (annularSet r')ᶜ).toReal := by
    rw [hscale_real]
    exact lt_mul_of_one_lt_left hpos_r hpow_gt1
  exact not_le_of_gt hstrict (hmax hr'_mem)

/-- Full smooth concentric-sphere boundary decomposition for any maximizer `r ∈ radialSimplex N R`
(`2 ≤ n`, `0 < s < 1`, `2 ≤ N`, `Even N`, `0 < R`): in addition to the properties of
`exists_concentricSpheres_openSmoothRep`, the outermost boundary radius satisfies
`ρ ⟨m - 1, ...⟩ = R`, so `Metric.sphere 0 R ⊆ frontier (openSmoothRep r)` and
`frontier (openSmoothRep r) ∩ Metric.ball 0 R =`
`⋃ j : Fin (m - 1), Metric.sphere 0 (ρ ⟨j.1, ...⟩)`. -/
theorem exists_concentricSpheres_of_isMaxOn_radialSimplex (hn : 2 ≤ n) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {N : ℕ} (hN : 2 ≤ N) (hEven : Even N)
    {R : ℝ} (hR : 0 < R) {r : Fin N → ℝ} (hr : r ∈ radialSimplex N R)
    (hmax : IsMaxOn
      (fun t : Fin N → ℝ ↦
        (MeasureTheory.nonlocalInteraction s (annularSet (n := n) t) (annularSet t)ᶜ).toReal)
      (radialSimplex N R) r) :
    ∃ (m : ℕ) (ρ : Fin m → ℝ) (ε : Fin m → ℝ),
      1 ≤ m ∧ m ≤ N ∧ StrictMono ρ ∧ (∀ j, 0 < ρ j) ∧ (∀ j, ρ j ≤ R) ∧
      (∀ hm : 0 < m, ρ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = R) ∧
      (∀ j, ∃ i : Fin N, ρ j = r i) ∧
      (∀ j, ε j = 1 ∨ ε j = -1) ∧
      (∀ hm : 0 < m, ε ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = 1) ∧
      frontier (openSmoothRep (n := n) r) = ⋃ j : Fin m, Metric.sphere 0 (ρ j) ∧
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R ⊆ frontier (openSmoothRep (n := n) r) ∧
      frontier (openSmoothRep (n := n) r) ∩ Metric.ball 0 R =
        ⋃ j : Fin (m - 1), Metric.sphere 0 (ρ ⟨j.1, by omega⟩) ∧
      TauCeti.PDE.surfaceMeasure (openSmoothRep (n := n) r) =
        ∑ j : Fin m, (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))).restrict
          (Metric.sphere 0 (ρ j)) ∧
      ∀ j : Fin m, ∀ x ∈ Metric.sphere 0 (ρ j),
        TauCeti.PDE.boundaryOutwardUnitNormal (openSmoothRep (n := n) r) x =
          (ε j * (ρ j)⁻¹) • x := by
  obtain ⟨hne, houter⟩ := openSmoothRep_maximizer_outerSphere hn hs0 hs1 hN hEven hR hr hmax
  obtain ⟨m, ρ, ε, hm_pos, hm_le, hρ_mono, hρ_pos, hρ_le, hρ_src, hε_sign, hε_last,
    hfr, hsm, hnorm⟩ := exists_concentricSpheres_openSmoothRep hn hr hne
  have hlast_R : ρ ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩ = R :=
    houter m ρ hm_pos hρ_mono hρ_le hfr
  refine ⟨m, ρ, ε, hm_pos, hm_le, hρ_mono, hρ_pos, hρ_le, fun _ ↦ hlast_R, hρ_src,
    hε_sign, hε_last, hfr, ?_, ?_, hsm, hnorm⟩
  · intro x hx
    rw [hfr, mem_iUnion]
    exact ⟨⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩, hlast_R.symm ▸ hx⟩
  · ext x
    simp only [hfr, mem_inter_iff, mem_iUnion, mem_ball_zero_iff, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨⟨j, hj⟩, hxR⟩
      have hj_lt : j.1 < m - 1 := by
        by_contra hge
        have hge' : m - 1 ≤ j.1 := Nat.le_of_not_lt hge
        have hjm : j.1 ≤ m - 1 := Nat.le_pred_of_lt j.isLt
        have hjeq : j = ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩ := Fin.ext (le_antisymm hjm hge')
        rw [hjeq, hlast_R] at hj
        linarith
      exact ⟨⟨j.1, hj_lt⟩, hj⟩
    · rintro ⟨j, hj⟩
      refine ⟨⟨⟨j.1, by omega⟩, hj⟩, ?_⟩
      rw [hj, ← hlast_R]
      exact hρ_mono (Fin.mk_lt_mk.mpr j.2)

end MaximizerGeometry

end arxiv_2610_27973

end Papers

