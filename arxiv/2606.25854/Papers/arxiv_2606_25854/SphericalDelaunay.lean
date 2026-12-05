module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Tinarrage, "Sharp approximate
   Carathéodory theorem and application to iterated Delaunay refinement", arXiv:2606.25854 (v1),
   https://arxiv.org/abs/2606.25854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25854.SphericalGeometry
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Hyperplane Tilting, Facet Coverage, and Spherical Distortion Lemmas

Hyperplane-tilting boundary theorem, radial-projection facet coverage of $S^d$, maximal
geodesic diameter bound $\mathrm{max\,diam}(\mathrm{Del}(X)) \le 2\,\mathrm{cov\,rad}(X)$,
radial-projection Lipschitz distortion Lemma 2, and
spherical chordal convexity Lemma 3 for `arXiv:2606.25854v1`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_25854.exists_delaunayFacet_mem_convexHull_of_mem_diff_interior`,
  `Papers.arxiv_2606_25854.exists_delaunayFacet_radialProjSphere_eq`,
  `Papers.arxiv_2606_25854.exists_delaunayFacet_mem_of_mem`,
  `Papers.arxiv_2606_25854.maxDiameter_sphericalDelaunay_le`:
  boundary facet cover, radial-projection coverage of $S^d$, vertex membership, and maximal
  geodesic diameter bound.
- `Papers.arxiv_2606_25854.norm_radialProj_sub_le_of_le_norm`,
  `Papers.arxiv_2606_25854.exists_sphereDist_eq_sphericalCircumradius_of_card_le`,
  `Papers.arxiv_2606_25854.norm_radialProj_sub_le_of_sphericalCircumradius`:
  Lemma 2 radial-projection Lipschitz bound $1 / \cos(\Delta)$.
- `Papers.arxiv_2606_25854.two_mul_arcsin_half_mul_le`,
  `Papers.arxiv_2606_25854.sphereDist_le_mul_of_norm_sub_le`:
  Lemma 3 chordal-to-geodesic convexity bound $2\arcsin(ct/2) \le c\arcsin(t)$.

## Source correspondence

- `delaunay_refinement.tex` (`arXiv:2606.25854v1`, Section 2):
  `exists_delaunayFacet_radialProjSphere_eq`, `maxDiameter_sphericalDelaunay_le`, and
  `\label{lem:spherical_convexity}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25854

open Set Finset Filter Topology
open scoped RealInnerProductSpace

private theorem mem_convexHull_filter_inner_eq {d : ℕ} {X : Finset (SpherePt d)}
    {y v : EucSpace (d + 1)}
    (hy : y ∈ convexHull ℝ (Subtype.val '' (X : Set (SpherePt d))))
    (hle : ∀ x ∈ X, ⟪v, (x : EucSpace (d + 1))⟫ ≤ ⟪v, y⟫) :
    y ∈ convexHull ℝ (Subtype.val ''
      ((X.filter fun x ↦ ⟪v, (x : EucSpace (d + 1))⟫ = ⟪v, y⟫ : Finset (SpherePt d)) :
        Set (SpherePt d))) := by
  classical
  obtain ⟨ι, hι, z, w, hzX, _, hw_pos, hw_sum, hy_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hy
  have hz_eq : ∀ i : ι, ⟪v, z i⟫ = ⟪v, y⟫ := by
    intro i₀
    have hdiff0 : ∑ i : ι, w i * (⟪v, y⟫ - ⟪v, z i⟫) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul, ← hy_eq,
        inner_sum, inner_smul_right, sub_self]
    have hnonneg : ∀ i : ι, 0 ≤ w i * (⟪v, y⟫ - ⟪v, z i⟫) := by
      intro i
      obtain ⟨x, hx, hzx⟩ := hzX (Set.mem_range_self i)
      exact mul_nonneg (hw_pos i).le (sub_nonneg.mpr (hzx ▸ hle x hx))
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnonneg i).mp hdiff0 i₀
      (Finset.mem_univ i₀)
    linarith [(mul_eq_zero.mp h0).resolve_left (hw_pos i₀).ne']
  have hmem_sum : ∑ i : ι, w i • z i ∈ convexHull ℝ (Subtype.val ''
      ((X.filter fun x ↦ ⟪v, (x : EucSpace (d + 1))⟫ = ⟪v, y⟫ : Finset (SpherePt d)) :
        Set (SpherePt d))) := by
    refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ (hw_pos i).le) hw_sum fun i _ ↦ ?_
    obtain ⟨x, hx, hzx⟩ := hzX (Set.mem_range_self i)
    refine subset_convexHull ℝ _ ⟨x, ?_, hzx⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hx, hzx ▸ hz_eq i⟩)
  rwa [hy_eq] at hmem_sum

/-- Hyperplane-tilting boundary theorem: for every admissible $X \subset S^d$ and every boundary
point $y \in \mathrm{conv}(X) \setminus \mathrm{int}(\mathrm{conv}(X))$, there exists a spherical
Delaunay facet $\sigma$ of $X$ whose Euclidean convex hull contains $y$. -/
theorem exists_delaunayFacet_mem_convexHull_of_mem_diff_interior {d : ℕ}
    {X : Finset (SpherePt d)} (hX : IsAdmissible X) {y : EucSpace (d + 1)}
    (hy : y ∈ convexHull ℝ (Subtype.val '' (X : Set (SpherePt d))))
    (hy_not_int : y ∉ interior (convexHull ℝ (Subtype.val '' (X : Set (SpherePt d))))) :
    ∃ σ : Finset (SpherePt d), IsSphericalDelaunayFacet X σ ∧
      y ∈ convexHull ℝ (Subtype.val '' (σ : Set (SpherePt d))) := by
  classical
  let K : Set (EucSpace (d + 1)) := convexHull ℝ (Subtype.val '' (X : Set (SpherePt d)))
  have h0_int : (0 : EucSpace (d + 1)) ∈ interior K := isAdmissible_iff.mp hX
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
  have hK_span : K ⊆ Submodule.span ℝ (Subtype.val '' (X : Set (SpherePt d))) :=
    convexHull_min Submodule.subset_span (Submodule.span ℝ _).convex
  have hspan_X : Submodule.span ℝ (Subtype.val '' (X : Set (SpherePt d))) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun z ↦ ?_
    by_cases hz : z = 0
    · simp [hz]
    · let s : ℝ := ε / (2 * ‖z‖)
      have hs_pos : 0 < s := div_pos hε_pos (mul_pos zero_lt_two (norm_pos_iff.mpr hz))
      have hsz_K : s • z ∈ K := by
        refine hball ?_
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le]
        have hcalc : s * ‖z‖ = ε / 2 := by
          dsimp [s]
          field_simp [norm_ne_zero_iff.mpr hz]
        linarith
      have hsz_span := hK_span hsz_K
      simpa [inv_smul_smul₀ hs_pos.ne'] using Submodule.smul_mem _ s⁻¹ hsz_span
  obtain ⟨f₀, hf₀_ne, hf₀_le⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point (convex_convexHull ℝ _) hy_not_int ⟨0, h0_int⟩
  let v₀ : EucSpace (d + 1) := (InnerProductSpace.toDual ℝ (EucSpace (d + 1))).symm f₀
  have hf₀_eq (a : EucSpace (d + 1)) : f₀ a = ⟪v₀, a⟫ := by simp [v₀]
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    apply hf₀_ne
    ext a
    simp [hf₀_eq, h0]
  have hv₀_pos : 0 < ⟪v₀, y⟫ := by
    let p : EucSpace (d + 1) := (ε / 2) • (‖v₀‖⁻¹ • v₀)
    have hpK : p ∈ K := by
      refine hball ?_
      rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_smul, norm_inv, norm_norm,
        Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne),
        mul_one]
      linarith
    have hle_p : ⟪v₀, p⟫ ≤ ⟪v₀, y⟫ := by simpa [hf₀_eq] using hf₀_le p hpK
    have hp_val : ⟪v₀, p⟫ = (ε / 2) * ‖v₀‖ := by
      simp only [p, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hv₀_ne]
    linarith [mul_pos (half_pos hε_pos) (norm_pos_iff.mpr hv₀_ne)]
  have hv₀_le : ∀ x ∈ X, ⟪v₀, (x : EucSpace (d + 1))⟫ ≤ ⟪v₀, y⟫ := fun x hx ↦ by
    simpa [hf₀_eq] using hf₀_le _ (subset_convexHull ℝ _ ⟨x, hx, rfl⟩)
  let contactSet : EucSpace (d + 1) → Finset (SpherePt d) :=
    fun v ↦ X.filter fun x ↦ ⟪v, (x : EucSpace (d + 1))⟫ = ⟪v, y⟫
  have htilt : ∀ (k : ℕ) (v : EucSpace (d + 1)),
      0 < ⟪v, y⟫ →
      (∀ x ∈ X, ⟪v, (x : EucSpace (d + 1))⟫ ≤ ⟪v, y⟫) →
      y ∈ convexHull ℝ (Subtype.val '' (contactSet v : Set (SpherePt d))) →
      d + 1 - Module.finrank ℝ
        (Submodule.span ℝ (Subtype.val '' (contactSet v : Set (SpherePt d)))) = k →
      ∃ v_end : EucSpace (d + 1),
        0 < ⟪v_end, y⟫ ∧
        (∀ x ∈ X, ⟪v_end, (x : EucSpace (d + 1))⟫ ≤ ⟪v_end, y⟫) ∧
        y ∈ convexHull ℝ (Subtype.val '' (contactSet v_end : Set (SpherePt d))) ∧
        Submodule.span ℝ (Subtype.val '' (contactSet v_end : Set (SpherePt d))) = ⊤ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro v hv_pos hv_le hy_conv hk
      let W := Submodule.span ℝ (Subtype.val '' (contactSet v : Set (SpherePt d)))
      by_cases hW_top : W = ⊤
      · exact ⟨v, hv_pos, hv_le, hy_conv, hW_top⟩
      · have hW_orth_ne : Wᗮ ≠ ⊥ := fun hbot ↦ hW_top (Submodule.orthogonal_eq_bot_iff.mp hbot)
        obtain ⟨w₀, hw₀W, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_orth_ne
        have hex_x₁ : ∃ x₁ ∈ X, ⟪w₀, (x₁ : EucSpace (d + 1))⟫ ≠ 0 := by
          by_contra! hall0
          have hsub_orth : Submodule.span ℝ (Subtype.val '' (X : Set (SpherePt d))) ≤
              (ℝ ∙ w₀)ᗮ := by
            refine Submodule.span_le.mpr ?_
            rintro _ ⟨x, hx, rfl⟩
            change (x : EucSpace (d + 1)) ∈ (ℝ ∙ w₀)ᗮ
            rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
            exact hall0 x hx
          rw [hspan_X, top_le_iff] at hsub_orth
          have hw₀_self : ⟪w₀, w₀⟫ = 0 := by
            have hmem : w₀ ∈ (ℝ ∙ w₀)ᗮ := hsub_orth.symm ▸ Submodule.mem_top
            exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp hmem
          exact hw₀_ne (inner_self_eq_zero.mp hw₀_self)
        obtain ⟨x₁, hx₁X, hx₁_ne⟩ := hex_x₁
        let w : EucSpace (d + 1) :=
          if 0 < ⟪w₀, (x₁ : EucSpace (d + 1))⟫ then w₀ else -w₀
        have hwW : w ∈ Wᗮ := by
          dsimp [w]
          split_ifs
          · exact hw₀W
          · exact Submodule.neg_mem _ hw₀W
        have hx₁_pos : 0 < ⟪w, (x₁ : EucSpace (d + 1))⟫ := by
          dsimp [w]
          split_ifs with h
          · exact h
          · rw [inner_neg_left]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hx₁_ne)
        have hyW : y ∈ W := convexHull_min Submodule.subset_span W.convex hy_conv
        have hwy : ⟪w, y⟫ = 0 := by rw [real_inner_comm]; exact hwW y hyW
        let X_pos : Finset (SpherePt d) := X.filter fun x ↦ 0 < ⟪w, (x : EucSpace (d + 1))⟫
        have hX_pos_ne : X_pos.Nonempty := ⟨x₁, Finset.mem_filter.mpr ⟨hx₁X, hx₁_pos⟩⟩
        let ratio : SpherePt d → ℝ :=
          fun x ↦ (⟪v, y⟫ - ⟪v, (x : EucSpace (d + 1))⟫) / ⟪w, (x : EucSpace (d + 1))⟫
        obtain ⟨x_star, hx_star_pos, ht_star_eq⟩ := Finset.exists_mem_eq_inf' hX_pos_ne ratio
        let t_star := ratio x_star
        have hratio_pos : ∀ x ∈ X_pos, 0 < ratio x := by
          intro x hx
          obtain ⟨hxX, hwx_pos⟩ := Finset.mem_filter.mp hx
          have hx_not_c : x ∉ contactSet v := by
            intro hxc
            have h0 : ⟪w, (x : EucSpace (d + 1))⟫ = 0 := by
              rw [real_inner_comm]
              exact hwW _ (Submodule.subset_span ⟨x, hxc, rfl⟩)
            linarith
          have hvx_lt : ⟪v, (x : EucSpace (d + 1))⟫ < ⟪v, y⟫ :=
            lt_of_le_of_ne (hv_le x hxX) fun heq ↦ hx_not_c (Finset.mem_filter.mpr ⟨hxX, heq⟩)
          exact div_pos (sub_pos.mpr hvx_lt) hwx_pos
        have ht_star_pos : 0 < t_star := hratio_pos x_star hx_star_pos
        let v' : EucSpace (d + 1) := v + t_star • w
        have hv'y : ⟪v', y⟫ = ⟪v, y⟫ := by
          simp [v', inner_add_left, inner_smul_left, hwy]
        have hv'_pos : 0 < ⟪v', y⟫ := hv'y ▸ hv_pos
        have hv'_le : ∀ x ∈ X, ⟪v', (x : EucSpace (d + 1))⟫ ≤ ⟪v', y⟫ := by
          intro x hx
          rw [hv'y]
          simp only [v', inner_add_left, inner_smul_left, RCLike.conj_to_real]
          rcases lt_or_ge 0 ⟪w, (x : EucSpace (d + 1))⟫ with hwx_pos | hwx_le
          · have hle_inf : t_star ≤ ratio x :=
              ht_star_eq.symm.trans_le (Finset.inf'_le ratio (Finset.mem_filter.mpr ⟨hx, hwx_pos⟩))
            have hmul := (le_div_iff₀ hwx_pos).mp hle_inf
            linarith
          · nlinarith [hv_le x hx, ht_star_pos]
        have hsub_contact : contactSet v ⊆ contactSet v' := by
          intro x hx
          obtain ⟨hxX, hvx_eq⟩ := Finset.mem_filter.mp hx
          have hwx0 : ⟪w, (x : EucSpace (d + 1))⟫ = 0 := by
            rw [real_inner_comm]
            exact hwW _ (Submodule.subset_span ⟨x, hx, rfl⟩)
          refine Finset.mem_filter.mpr ⟨hxX, ?_⟩
          rw [hv'y]
          simp [v', inner_add_left, inner_smul_left, hwx0, hvx_eq]
        have hy_conv' : y ∈ convexHull ℝ (Subtype.val '' (contactSet v' : Set (SpherePt d))) :=
          convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hsub_contact)) hy_conv
        have hx_star_mem' : x_star ∈ contactSet v' := by
          obtain ⟨hx_star_X, hwx_star_pos⟩ := Finset.mem_filter.mp hx_star_pos
          refine Finset.mem_filter.mpr ⟨hx_star_X, ?_⟩
          rw [hv'y]
          simp only [v', inner_add_left, inner_smul_left, RCLike.conj_to_real, t_star, ratio]
          field_simp [hwx_star_pos.ne']
          ring
        have hx_star_not_W : (x_star : EucSpace (d + 1)) ∉ W := by
          intro hxW
          have h0 : ⟪w, (x_star : EucSpace (d + 1))⟫ = 0 := by
            rw [real_inner_comm]; exact hwW _ hxW
          linarith [(Finset.mem_filter.mp hx_star_pos).2]
        let W' := Submodule.span ℝ (Subtype.val '' (contactSet v' : Set (SpherePt d)))
        have hW_lt : W < W' := by
          refine lt_of_le_of_ne
            (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub_contact))) ?_
          intro heq
          exact hx_star_not_W (heq ▸ Submodule.subset_span ⟨x_star, hx_star_mem', rfl⟩)
        have hfr_lt : Module.finrank ℝ W < Module.finrank ℝ W' :=
          Submodule.finrank_lt_finrank_of_lt hW_lt
        have hfr_le : Module.finrank ℝ W' ≤ d + 1 := by
          simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le W'
        have hdec : d + 1 - Module.finrank ℝ W' < d + 1 - Module.finrank ℝ W := by omega
        exact ih (d + 1 - Module.finrank ℝ W') (hk ▸ hdec) v' hv'_pos hv'_le hy_conv' rfl
  obtain ⟨v, hv_pos, hv_le, hy_conv, hspan_v⟩ :=
    htilt _ v₀ hv₀_pos hv₀_le (mem_convexHull_filter_inner_eq hy hv₀_le) rfl
  have hv_ne : v ≠ 0 := by
    intro h0; simp [h0] at hv_pos
  let u : SpherePt d := radialProjSphere v hv_ne
  let c : ℝ := ⟪(u : EucSpace (d + 1)), y⟫
  have hc_pos : 0 < c := by
    simp only [c, u, coe_radialProjSphere, radialProj_apply, inner_smul_left, RCLike.conj_to_real]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hv_ne)) hv_pos
  have hcv_ne : (contactSet v).Nonempty := by
    by_contra h_emp
    rw [Finset.not_nonempty_iff_eq_empty.mp h_emp] at hspan_v
    simp at hspan_v
  obtain ⟨x_ref, hx_ref⟩ := hcv_ne
  have hu_contact : ∀ x ∈ contactSet v, ⟪(u : EucSpace (d + 1)), (x : EucSpace (d + 1))⟫ = c := by
    intro x hx
    simp only [c, u, coe_radialProjSphere, radialProj_apply, inner_smul_left, RCLike.conj_to_real]
    rw [(Finset.mem_filter.mp hx).2]
  have hu_le : ∀ x ∈ X, ⟪(u : EucSpace (d + 1)), (x : EucSpace (d + 1))⟫ ≤ c := by
    intro x hx
    simp only [c, u, coe_radialProjSphere, radialProj_apply, inner_smul_left, RCLike.conj_to_real]
    exact mul_le_mul_of_nonneg_left (hv_le x hx) (inv_nonneg.mpr (norm_nonneg v))
  have hc_le_one : c ≤ 1 := by
    rw [← hu_contact x_ref hx_ref]
    simpa [norm_coe_spherePt] using
      real_inner_le_norm (u : EucSpace (d + 1)) (x_ref : EucSpace (d + 1))
  let r : ℝ := Real.arccos c
  have hr0 : 0 ≤ r := Real.arccos_nonneg c
  have hcos_r : Real.cos r = c := Real.cos_arccos (by linarith) hc_le_one
  have hy_union := hy_conv
  rw [convexHull_eq_union] at hy_union
  simp only [Set.mem_iUnion] at hy_union
  obtain ⟨t₀, ht₀_sub, ht₀_aff, hy_t₀⟩ := hy_union
  let τ₀ : Finset (SpherePt d) := (contactSet v).filter fun x ↦ (x : EucSpace (d + 1)) ∈ t₀
  have hτ₀_img : Subtype.val '' (τ₀ : Set (SpherePt d)) = (t₀ : Set (EucSpace (d + 1))) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    · intro hzt
      obtain ⟨x, hx, rfl⟩ := ht₀_sub hzt
      exact ⟨x, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hx, hzt⟩), rfl⟩
  have hτ₀_aff : AffineIndependent ℝ (fun x : τ₀ ↦ (x.1 : EucSpace (d + 1))) := by
    have h1 : AffineIndepOn ℝ id (t₀ : Set (EucSpace (d + 1))) := ht₀_aff
    rw [← hτ₀_img, ← affineIndepOn_iff_image Subtype.val_injective.injOn] at h1
    exact h1.affineIndependent
  have hτ₀_lin : LinearIndependent ℝ (fun x : τ₀ ↦ (x.1 : EucSpace (d + 1))) := by
    refine (linearIndependent_iff_affineIndependent_of_inner_eq
      (u := (u : EucSpace (d + 1))) hc_pos.ne' ?_).mpr hτ₀_aff
    intro x
    exact hu_contact x.1 (Finset.mem_filter.mp x.2).1
  obtain ⟨σ, hτ₀σ, hσ_cv, hσ_card, hσ_lin⟩ :=
    exists_linearIndependent_superset_card_eq (Finset.filter_subset _ _) hτ₀_lin hspan_v
  have hσX : σ ⊆ X := hσ_cv.trans (Finset.filter_subset _ X)
  have hdist : ∀ x ∈ σ, TauCeti.sphereDist u x = r := by
    intro x hx
    rw [TauCeti.sphereDist_def, hu_contact x (hσ_cv hx)]
  have hdisj : Disjoint (X : Set (SpherePt d)) (TauCeti.sphereBallVolume u r) := by
    rw [Set.disjoint_left]
    intro x hx hball
    rw [TauCeti.mem_sphereBall] at hball
    have hgt : c < ⟪(u : EucSpace (d + 1)), (x : EucSpace (d + 1))⟫ := by
      rw [← hcos_r, real_inner_comm, ← TauCeti.cos_sphereDist x u]
      exact Real.strictAntiOn_cos
        ⟨TauCeti.sphereDist_nonneg x u, TauCeti.sphereDist_le_pi x u⟩
        ⟨hr0, Real.arccos_le_pi c⟩ hball
    linarith [hu_le x hx]
  refine ⟨σ, isSphericalDelaunayFacet_iff.mpr
    ⟨hσX, hσ_card, hσ_lin.affineIndependent, u, r, hr0, hdist, hdisj⟩, ?_⟩
  exact convexHull_mono
    (hτ₀_img ▸ Set.image_mono (Finset.coe_subset.mpr hτ₀σ)) hy_t₀

/-- Radial-projection facet cover: for every admissible $X \subset S^d$ and every
$\tilde{y} \in S^d$, some spherical Delaunay facet $\sigma$ of $X$ contains a nonzero Euclidean
point $y \in \mathrm{conv}(\sigma)$ radially projecting to $\tilde{y}$. -/
theorem exists_delaunayFacet_radialProjSphere_eq {d : ℕ} {X : Finset (SpherePt d)}
    (hX : IsAdmissible X) (y_tilde : SpherePt d) :
    ∃ σ : Finset (SpherePt d), IsSphericalDelaunayFacet X σ ∧
      ∃ y ∈ convexHull ℝ (Subtype.val '' (σ : Set (SpherePt d))),
        ∃ hy : y ≠ 0, radialProjSphere y hy = y_tilde := by
  let K : Set (EucSpace (d + 1)) := convexHull ℝ (Subtype.val '' (X : Set (SpherePt d)))
  have hK_closed : IsClosed K :=
    ((X.finite_toSet.image Subtype.val).isCompact.convexHull).isClosed
  have hK_ball : K ⊆ Metric.closedBall (0 : EucSpace (d + 1)) 1 :=
    convexHull_min (by rintro _ ⟨x, _, rfl⟩; simp) (convex_closedBall 0 1)
  have hcov_lt := isAdmissible_iff_coveringRadius_lt_pi_div_two.mp hX
  let c₀ : ℝ := Real.cos (sphericalCoveringRadius X)
  have hc₀_pos : 0 < c₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [sphericalCoveringRadius_nonneg X, Real.pi_pos], hcov_lt⟩
  let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ t • (y_tilde : EucSpace (d + 1)) ∈ K}
  have hc₀_T : c₀ ∈ T := by
    refine ⟨hc₀_pos.le, closedBall_cos_coveringRadius_subset_convexHull hcov_lt ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hc₀_pos.le,
      norm_coe_spherePt, mul_one]
  have hT_bdd : BddAbove T := ⟨1, fun t ht ↦ by
    have hn : ‖t • (y_tilde : EucSpace (d + 1))‖ ≤ 1 := by
      simpa [Metric.mem_closedBall] using hK_ball ht.2
    simpa [norm_smul, Real.norm_of_nonneg ht.1, norm_coe_spherePt] using hn⟩
  have hT_closed : IsClosed T :=
    isClosed_Ici.inter (hK_closed.preimage (continuous_id.smul continuous_const))
  let t₀ : ℝ := sSup T
  have ht₀_mem : t₀ ∈ T := hT_closed.csSup_mem ⟨c₀, hc₀_T⟩ hT_bdd
  have ht₀_pos : 0 < t₀ := hc₀_pos.trans_le (le_csSup hT_bdd hc₀_T)
  let y : EucSpace (d + 1) := t₀ • (y_tilde : EucSpace (d + 1))
  have hy_not_int : y ∉ interior K := by
    intro hy_int
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy_int)
    have hmem_next : t₀ + δ / 2 ∈ T := by
      refine ⟨by linarith, hδ_ball ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, show (t₀ + δ / 2) • (y_tilde : EucSpace (d + 1)) - y =
        (δ / 2) • (y_tilde : EucSpace (d + 1)) by dsimp [y]; rw [add_smul, add_sub_cancel_left],
        norm_smul, Real.norm_of_nonneg (by positivity), norm_coe_spherePt, mul_one]
      linarith
    linarith [le_csSup hT_bdd hmem_next]
  obtain ⟨σ, hσ, hy_σ⟩ :=
    exists_delaunayFacet_mem_convexHull_of_mem_diff_interior hX ht₀_mem.2 hy_not_int
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hn := congr_arg norm hy0
    simp [y, norm_smul, Real.norm_of_nonneg ht₀_pos.le, ht₀_pos.ne'] at hn
  refine ⟨σ, hσ, y, hy_σ, hy_ne, Subtype.ext ?_⟩
  simp [coe_radialProjSphere, radialProj_apply, y, norm_smul, Real.norm_of_nonneg ht₀_pos.le,
    inv_smul_smul₀ ht₀_pos.ne']

/-- Every point of an admissible set $X \subset S^d$ is a vertex of at least one spherical Delaunay
facet of $X$. -/
theorem exists_delaunayFacet_mem_of_mem {d : ℕ} {X : Finset (SpherePt d)} (hX : IsAdmissible X)
    {x₀ : SpherePt d} (hx₀ : x₀ ∈ X) :
    ∃ σ : Finset (SpherePt d), IsSphericalDelaunayFacet X σ ∧ x₀ ∈ σ := by
  let K : Set (EucSpace (d + 1)) := convexHull ℝ (Subtype.val '' (X : Set (SpherePt d)))
  have hK_ball : K ⊆ Metric.closedBall (0 : EucSpace (d + 1)) 1 :=
    convexHull_min (by rintro _ ⟨x, _, rfl⟩; simp) (convex_closedBall 0 1)
  have hx₀_K : (x₀ : EucSpace (d + 1)) ∈ K := subset_convexHull ℝ _ ⟨x₀, hx₀, rfl⟩
  have hx₀_not_int : (x₀ : EucSpace (d + 1)) ∉ interior K := by
    intro hx_int
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
    have hmem : (1 + δ / 2) • (x₀ : EucSpace (d + 1)) ∈ K := by
      refine hδ_ball ?_
      rw [Metric.mem_ball, dist_eq_norm,
        show (1 + δ / 2) • (x₀ : EucSpace (d + 1)) - (x₀ : EucSpace (d + 1)) =
          (δ / 2) • (x₀ : EucSpace (d + 1)) by rw [add_smul, one_smul, add_sub_cancel_left],
        norm_smul, Real.norm_of_nonneg (by positivity), norm_coe_spherePt, mul_one]
      linarith
    have hn : ‖(1 + δ / 2) • (x₀ : EucSpace (d + 1))‖ ≤ 1 := by
      simpa [Metric.mem_closedBall] using hK_ball hmem
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_coe_spherePt, mul_one] at hn
    linarith
  obtain ⟨σ, hσ, hx₀_σ⟩ :=
    exists_delaunayFacet_mem_convexHull_of_mem_diff_interior hX hx₀_K hx₀_not_int
  obtain ⟨ι, hι, z, w, hzσ, _, hw_pos, hw_sum, hsum_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hx₀_σ
  have hne_ι : Nonempty ι := by by_contra! hemp; simp at hw_sum
  obtain ⟨i₀⟩ := hne_ι
  obtain ⟨v₀, hv₀σ, hzv₀⟩ := hzσ (Set.mem_range_self i₀)
  have hv₀_eq : v₀ = x₀ := by
    by_contra hne
    have hlt_i₀ : ⟪(x₀ : EucSpace (d + 1)), z i₀⟫ < 1 := by
      rw [← hzv₀]
      have hle1 : ⟪(x₀ : EucSpace (d + 1)), (v₀ : EucSpace (d + 1))⟫ ≤ 1 := by
        simpa [norm_coe_spherePt] using
          real_inner_le_norm (x₀ : EucSpace (d + 1)) (v₀ : EucSpace (d + 1))
      refine lt_of_le_of_ne hle1 fun heq1 ↦ hne (Subtype.ext ?_)
      exact ((inner_eq_one_iff_of_norm_eq_one (norm_coe_spherePt x₀)
        (norm_coe_spherePt v₀)).mp heq1).symm
    have hsum_one : ∑ i : ι, w i * (1 - ⟪(x₀ : EucSpace (d + 1)), z i⟫) = 0 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hw_sum, ← inner_smul_right, ← inner_sum,
        hsum_eq, inner_coe_spherePt_self, sub_self]
    have hnonneg : ∀ i : ι, 0 ≤ w i * (1 - ⟪(x₀ : EucSpace (d + 1)), z i⟫) := by
      intro i
      obtain ⟨v, _, hzv⟩ := hzσ (Set.mem_range_self i)
      have hle1 : ⟪(x₀ : EucSpace (d + 1)), z i⟫ ≤ 1 := by
        rw [← hzv]
        simpa [norm_coe_spherePt] using
          real_inner_le_norm (x₀ : EucSpace (d + 1)) (v : EucSpace (d + 1))
      exact mul_nonneg (hw_pos i).le (sub_nonneg.mpr hle1)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnonneg i).mp hsum_one i₀
      (Finset.mem_univ i₀)
    nlinarith [hw_pos i₀]
  exact ⟨σ, hσ, hv₀_eq ▸ hv₀σ⟩

private theorem sphericalSetDiam_nonneg {d : ℕ} (τ : Finset (SpherePt d)) :
    0 ≤ sphericalSetDiam τ := by
  by_cases hτ : τ.Nonempty
  · rw [sphericalSetDiam_of_nonempty hτ]
    obtain ⟨x₀, hx₀⟩ := hτ
    have hbdd : BddAbove ((fun p : SpherePt d × SpherePt d ↦ TauCeti.sphereDist p.1 p.2) ''
        ((τ : Set (SpherePt d)) ×ˢ (τ : Set (SpherePt d)))) :=
      ⟨Real.pi, by rintro _ ⟨p, _, rfl⟩; exact TauCeti.sphereDist_le_pi p.1 p.2⟩
    exact (TauCeti.sphereDist_self x₀).symm.trans_le
      (le_csSup hbdd ⟨(x₀, x₀), ⟨hx₀, hx₀⟩, rfl⟩)
  · rw [sphericalSetDiam_def]; simp [hτ]

private theorem sphericalSetDiam_le_two_mul_of_sphereDist_eq {d : ℕ} {τ : Finset (SpherePt d)}
    {u : SpherePt d} {r : ℝ} (hr0 : 0 ≤ r) (hdist : ∀ v ∈ τ, TauCeti.sphereDist u v = r) :
    sphericalSetDiam τ ≤ 2 * r := by
  by_cases hτ : τ.Nonempty
  · rw [sphericalSetDiam_of_nonempty hτ]
    obtain ⟨x₀, hx₀⟩ := hτ
    refine csSup_le ⟨TauCeti.sphereDist x₀ x₀, (x₀, x₀), ⟨hx₀, hx₀⟩, rfl⟩ ?_
    rintro _ ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
    calc
      TauCeti.sphereDist p q ≤ TauCeti.sphereDist p u + TauCeti.sphereDist u q :=
        sphereDist_triangle p u q
      _ = r + r := by rw [TauCeti.sphereDist_symm p u, hdist p hp, hdist q hq]
      _ = 2 * r := (two_mul r).symm
  · rw [sphericalSetDiam_def]; simp [hτ]; linarith

/-- Nonnegativity and upper bound $\mathrm{max\,diam}(\mathrm{Del}(X)) \le 2\,\mathrm{cov\,rad}(X)$
for every admissible point set $X \subset S^d$. -/
theorem maxDiameter_sphericalDelaunay_le {d : ℕ} {X : Finset (SpherePt d)} (hX : IsAdmissible X) :
    0 ≤ maxDiameter (sphericalDelaunay X) ∧
      maxDiameter (sphericalDelaunay X) ≤ 2 * sphericalCoveringRadius X := by
  rw [maxDiameter_def]
  obtain ⟨σ₀, hσ₀, _⟩ := exists_delaunayFacet_sphericalCircumradius_eq_coveringRadius hX
  have hσ₀_ne : σ₀.Nonempty :=
    Finset.card_pos.mp (by rw [(isSphericalDelaunayFacet_iff.mp hσ₀).2.1]; omega)
  have hσ₀_mem : σ₀ ∈ (sphericalDelaunay X).faces :=
    mem_sphericalDelaunay_iff.mpr ⟨hσ₀_ne, σ₀, hσ₀, Finset.Subset.rfl⟩
  have hub : ∀ τ ∈ (sphericalDelaunay X).faces,
      sphericalSetDiam τ ≤ 2 * sphericalCoveringRadius X := by
    intro τ hτ
    obtain ⟨_, σ, hσ, hτσ⟩ := mem_sphericalDelaunay_iff.mp hτ
    obtain ⟨_, _, _, u, r, hr0, hdist, hdisj⟩ := isSphericalDelaunayFacet_iff.mp hσ
    obtain ⟨_, hr_le, _, _⟩ :=
      sphericalCircumradius_eq_of_isSphericalDelaunayFacet hX hσ hr0 hdist hdisj
    exact (sphericalSetDiam_le_two_mul_of_sphereDist_eq hr0 fun v hv ↦ hdist v (hτσ hv)).trans
      (by linarith)
  refine ⟨?_, ?_⟩
  · exact (sphericalSetDiam_nonneg σ₀).trans
      (le_csSup ⟨2 * sphericalCoveringRadius X, by rintro _ ⟨τ, hτ, rfl⟩; exact hub τ hτ⟩
        ⟨σ₀, hσ₀_mem, rfl⟩)
  · refine csSup_le ⟨sphericalSetDiam σ₀, σ₀, hσ₀_mem, rfl⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    exact hub τ hτ

/-! ### 3. Lemma 2: Radial-projection Lipschitz distortion -/

/-- Radial projection $x \mapsto x / \lVert x \rVert$ is $(1 / c)$-Lipschitz on
$\{z \in \mathbb{R}^{d+1} \mid c \le \lVert z \rVert\}$ for every $c > 0$. -/
theorem norm_radialProj_sub_le_of_le_norm {d : ℕ} {c : ℝ} (hc : 0 < c)
    {x y : EucSpace (d + 1)} (hx : c ≤ ‖x‖) (hy : c ≤ ‖y‖) :
    ‖radialProj x - radialProj y‖ ≤ (1 / c) * ‖x - y‖ := by
  have hx_pos : 0 < ‖x‖ := hc.trans_le hx
  have hy_pos : 0 < ‖y‖ := hc.trans_le hy
  have hxy_pos : 0 < ‖x‖ * ‖y‖ := mul_pos hx_pos hy_pos
  have hc2_le : c ^ 2 ≤ ‖x‖ * ‖y‖ := by nlinarith
  have hrad_sq : ‖radialProj x - radialProj y‖ ^ 2 =
      (2 * ‖x‖ * ‖y‖ - 2 * ⟪x, y⟫) / (‖x‖ * ‖y‖) := by
    rw [radialProj_apply, radialProj_apply, norm_sub_sq_real, norm_smul, norm_smul, norm_inv,
      norm_inv, norm_norm, norm_norm, inv_mul_cancel₀ hx_pos.ne', inv_mul_cancel₀ hy_pos.ne',
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    field_simp [hx_pos.ne', hy_pos.ne']
    ring
  have hnum_le : 2 * ‖x‖ * ‖y‖ - 2 * ⟪x, y⟫ ≤ ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real]
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have hsq_le : ‖radialProj x - radialProj y‖ ^ 2 ≤ ((1 / c) * ‖x - y‖) ^ 2 := calc
    ‖radialProj x - radialProj y‖ ^ 2
        = (2 * ‖x‖ * ‖y‖ - 2 * ⟪x, y⟫) / (‖x‖ * ‖y‖) := hrad_sq
    _ ≤ ‖x - y‖ ^ 2 / (‖x‖ * ‖y‖) := div_le_div_of_nonneg_right hnum_le hxy_pos.le
    _ ≤ ‖x - y‖ ^ 2 / c ^ 2 := div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hc) hc2_le
    _ = ((1 / c) * ‖x - y‖) ^ 2 := by ring
  nlinarith [norm_nonneg (radialProj x - radialProj y),
    show 0 ≤ (1 / c) * ‖x - y‖ by positivity]

/-- Every subset $\sigma \subset S^d$ of cardinality at most $d + 1$ admits a circumscribing
spherical circle attaining `sphericalCircumradius σ` with radius in $[0, \pi / 2]$. -/
theorem exists_sphereDist_eq_sphericalCircumradius_of_card_le {d : ℕ} {σ : Finset (SpherePt d)}
    (hcard : σ.card ≤ d + 1) :
    0 ≤ sphericalCircumradius σ ∧ sphericalCircumradius σ ≤ Real.pi / 2 ∧
      ∃ u : SpherePt d, ∀ v ∈ σ, TauCeti.sphereDist u v = sphericalCircumradius σ := by
  classical
  let A : Set ℝ := {r : ℝ | 0 ≤ r ∧ ∃ u : SpherePt d, ∀ v ∈ σ, TauCeti.sphereDist u v = r}
  by_cases hσ : σ.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hσ
    have hex_le_pi2 : ∃ r ∈ A, r ≤ Real.pi / 2 := by
      let S_fin : Finset (EucSpace (d + 1)) :=
        (σ.erase v₀).image fun v : SpherePt d ↦ (v : EucSpace (d + 1)) - (v₀ : EucSpace (d + 1))
      let W := Submodule.span ℝ (S_fin : Set (EucSpace (d + 1)))
      have hW_lt : Module.finrank ℝ W < d + 1 := by
        have hle1 : Module.finrank ℝ W ≤ S_fin.card := by
          simpa using finrank_span_le_card (R := ℝ) (S_fin : Set (EucSpace (d + 1)))
        have hle2 : S_fin.card ≤ (σ.erase v₀).card := Finset.card_image_le
        have herase : (σ.erase v₀).card < σ.card := Finset.card_erase_lt_of_mem hv₀
        omega
      have hW_ne_top : W ≠ ⊤ := by
        intro htop; rw [htop, finrank_top, finrank_euclideanSpace_fin] at hW_lt; omega
      obtain ⟨w₀, hw₀W, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (fun hbot ↦ hW_ne_top (Submodule.orthogonal_eq_bot_iff.mp hbot))
      let u₀ : SpherePt d := radialProjSphere w₀ hw₀_ne
      let u : SpherePt d :=
        if 0 ≤ ⟪(u₀ : EucSpace (d + 1)), (v₀ : EucSpace (d + 1))⟫ then u₀ else -u₀
      have hu_nonneg : 0 ≤ ⟪(u : EucSpace (d + 1)), (v₀ : EucSpace (d + 1))⟫ := by
        dsimp [u]
        split_ifs with h
        · exact h
        · have hneg : ((-u₀ : SpherePt d) : EucSpace (d + 1)) = -(u₀ : EucSpace (d + 1)) := rfl
          rw [hneg, inner_neg_left]; linarith
      have hu_eq : ∀ v ∈ σ,
          ⟪(u : EucSpace (d + 1)), (v : EucSpace (d + 1))⟫ =
            ⟪(u : EucSpace (d + 1)), (v₀ : EucSpace (d + 1))⟫ := by
        intro v hv
        by_cases hvv₀ : v = v₀
        · subst hvv₀; rfl
        · have hmem_W : (v : EucSpace (d + 1)) - (v₀ : EucSpace (d + 1)) ∈ W :=
            Submodule.subset_span (Finset.mem_coe.mpr
              (Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hvv₀, hv⟩, rfl⟩))
          have horth0 : ⟪w₀, (v : EucSpace (d + 1)) - (v₀ : EucSpace (d + 1))⟫ = 0 := by
            rw [real_inner_comm]; exact hw₀W _ hmem_W
          have hu₀_orth : ⟪(u₀ : EucSpace (d + 1)),
              (v : EucSpace (d + 1)) - (v₀ : EucSpace (d + 1))⟫ = 0 := by
            simp [u₀, coe_radialProjSphere, radialProj_apply, inner_smul_left, horth0]
          have hu_orth : ⟪(u : EucSpace (d + 1)),
              (v : EucSpace (d + 1)) - (v₀ : EucSpace (d + 1))⟫ = 0 := by
            dsimp [u]
            split_ifs
            · exact hu₀_orth
            · have hneg : ((-u₀ : SpherePt d) : EucSpace (d + 1)) =
                  -(u₀ : EucSpace (d + 1)) := rfl
              rw [hneg, inner_neg_left, hu₀_orth, neg_zero]
          rwa [inner_sub_right, sub_eq_zero] at hu_orth
      let r := TauCeti.sphereDist u v₀
      have hr_le : r ≤ Real.pi / 2 := by
        rw [show r = TauCeti.sphereDist u v₀ from rfl, TauCeti.sphereDist_def, ← Real.arccos_zero]
        exact Real.arccos_le_arccos hu_nonneg
      refine ⟨r, ⟨TauCeti.sphereDist_nonneg u v₀, u, fun v hv ↦ ?_⟩, hr_le⟩
      rw [TauCeti.sphereDist_def, hu_eq v hv, ← TauCeti.sphereDist_def]
    obtain ⟨r₁, hr₁A, hr₁_le⟩ := hex_le_pi2
    let C : Set (SpherePt d × ℝ) :=
      {p | p.2 ∈ Set.Icc 0 Real.pi ∧ ∀ v ∈ σ, TauCeti.sphereDist p.1 v = p.2}
    have hC_comp : IsCompact C := by
      have hsub : C ⊆ (Set.univ : Set (SpherePt d)) ×ˢ Set.Icc (0 : ℝ) Real.pi :=
        fun p hp ↦ ⟨mem_univ _, hp.1⟩
      have hclosed : IsClosed C := by
        have heq : C = {p : SpherePt d × ℝ | p.2 ∈ Set.Icc 0 Real.pi} ∩
            ⋂ v ∈ σ, {p : SpherePt d × ℝ | TauCeti.sphereDist p.1 v = p.2} := by
          ext p; simp [C]
        rw [heq]
        exact (isClosed_Icc.preimage continuous_snd).inter (isClosed_biInter fun v _ ↦
          isClosed_eq
            (TauCeti.continuous_sphereDist.comp (continuous_fst.prodMk continuous_const))
            continuous_snd)
      exact (isCompact_univ.prod isCompact_Icc).of_isClosed_subset hclosed hsub
    have hA_eq : A = Prod.snd '' C := by
      ext r
      exact ⟨fun ⟨hr0, u, hd⟩ ↦ ⟨(u, r),
          ⟨⟨hr0, hd v₀ hv₀ ▸ TauCeti.sphereDist_le_pi u v₀⟩, hd⟩, rfl⟩,
        fun ⟨⟨u, _⟩, ⟨⟨hr0, _⟩, hd⟩, heq⟩ ↦ heq ▸ ⟨hr0, u, hd⟩⟩
    have hA_comp : IsCompact A := hA_eq ▸ hC_comp.image continuous_snd
    have hA_bdd : BddBelow A := ⟨0, fun _ h ↦ h.1⟩
    have hΔ_mem : sphericalCircumradius σ ∈ A := by
      rw [sphericalCircumradius_def]
      exact hA_comp.isClosed.csInf_mem ⟨r₁, hr₁A⟩ hA_bdd
    have hΔ_le : sphericalCircumradius σ ≤ Real.pi / 2 := by
      rw [sphericalCircumradius_def]
      exact (csInf_le hA_bdd hr₁A).trans hr₁_le
    exact ⟨hΔ_mem.1, hΔ_le, hΔ_mem.2⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hσ]
    have h0_eq : sphericalCircumradius (∅ : Finset (SpherePt d)) = 0 := by
      rw [sphericalCircumradius_def]
      exact le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨le_rfl, northPole d, by simp⟩)
        (le_csInf ⟨0, le_rfl, northPole d, by simp⟩ fun _ h ↦ h.1)
    rw [h0_eq]
    exact ⟨le_rfl, by linarith [Real.pi_pos], northPole d, by simp⟩

/-- **Lemma 2**: for any $\sigma \subset S^d$ of
cardinality at most $d + 1$ with spherical circumradius $\Delta < \pi / 2$, every
$x, y \in \mathrm{conv}(\sigma)$ satisfies $\lVert x \rVert \ge \cos(\Delta)$,
$\lVert y \rVert \ge \cos(\Delta)$, and
$\lVert x / \lVert x \rVert - y / \lVert y \rVert \rVert \le (1 / \cos \Delta) \lVert x - y \rVert$.
-/
theorem norm_radialProj_sub_le_of_sphericalCircumradius {d : ℕ} {σ : Finset (SpherePt d)}
    (hcard : σ.card ≤ d + 1) (hΔ : sphericalCircumradius σ < Real.pi / 2)
    {x y : EucSpace (d + 1)}
    (hx : x ∈ convexHull ℝ (Subtype.val '' (σ : Set (SpherePt d))))
    (hy : y ∈ convexHull ℝ (Subtype.val '' (σ : Set (SpherePt d)))) :
    Real.cos (sphericalCircumradius σ) ≤ ‖x‖ ∧
      Real.cos (sphericalCircumradius σ) ≤ ‖y‖ ∧
      ‖radialProj x - radialProj y‖ ≤
        (1 / Real.cos (sphericalCircumradius σ)) * ‖x - y‖ := by
  obtain ⟨hΔ0, _, u, hdist⟩ := exists_sphereDist_eq_sphericalCircumradius_of_card_le hcard
  let c := Real.cos (sphericalCircumradius σ)
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΔ⟩
  have hsub : convexHull ℝ (Subtype.val '' (σ : Set (SpherePt d))) ⊆
      {z : EucSpace (d + 1) | c ≤ ⟪(u : EucSpace (d + 1)), z⟫} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      dsimp only [Set.mem_ofPred_eq]
      rw [← TauCeti.cos_sphereDist u v, hdist v hv]
    · intro a ha b hb t₁ t₂ ht₁ ht₂ ht12
      dsimp only [Set.mem_ofPred_eq] at ha hb ⊢
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have h1 : t₁ * c + t₂ * c = c := by linear_combination c * ht12
      nlinarith
  have hx_norm : c ≤ ‖x‖ :=
    (hsub hx).trans (by simpa [norm_coe_spherePt] using real_inner_le_norm (u : EucSpace (d + 1)) x)
  have hy_norm : c ≤ ‖y‖ :=
    (hsub hy).trans (by simpa [norm_coe_spherePt] using real_inner_le_norm (u : EucSpace (d + 1)) y)
  exact ⟨hx_norm, hy_norm, norm_radialProj_sub_le_of_le_norm hc_pos hx_norm hy_norm⟩

/-! ### 4. Lemma 3: Chordal-to-geodesic convexity -/

/-- **Lemma 3**: for all $c \in [0, 2]$ and $t \in [0, 1]$,
$2\arcsin(ct / 2) \le c\arcsin(t)$. -/
theorem two_mul_arcsin_half_mul_le {c t : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    2 * Real.arcsin (c * t / 2) ≤ c * Real.arcsin t := by
  let θ := Real.arcsin t
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr ht0
  have hθ_pi2 : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two t
  have hsin_θ : Real.sin θ = t := Real.sin_arcsin (by linarith) ht1
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2
    ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0, by linarith⟩
    (by linarith) (by positivity) (by ring : (1 - c / 2) + c / 2 = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, hsin_θ] at hconc
  have harg_mem : (c / 2) * θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by nlinarith [Real.pi_pos], by nlinarith⟩
  have harcsin_le : Real.arcsin (c * t / 2) ≤ (c / 2) * θ := by
    rw [Real.arcsin_le_iff_le_sin ⟨by nlinarith, by nlinarith⟩ harg_mem]
    linarith
  linarith

/-- Geodesic distance corollary of Lemma 3 (Section 2.4): if $p, q \in S^d$,
$0 \le r \le \pi / 2$, $0 \le c \le 2$, and $\lVert p - q \rVert \le c \sin r$, then
$d(p, q) \le c r$. -/
theorem sphereDist_le_mul_of_norm_sub_le {d : ℕ} {p q : SpherePt d} {r c : ℝ}
    (hr0 : 0 ≤ r) (hr_pi2 : r ≤ Real.pi / 2) (hc0 : 0 ≤ c) (hc2 : c ≤ 2)
    (hnorm : ‖(p : EucSpace (d + 1)) - (q : EucSpace (d + 1))‖ ≤ c * Real.sin r) :
    TauCeti.sphereDist p q ≤ c * r := by
  rw [TauCeti.norm_sub_eq_two_mul_sin] at hnorm
  have hsin_le : Real.sin (TauCeti.sphereDist p q / 2) ≤ c * Real.sin r / 2 := by linarith
  have hpq_half : TauCeti.sphereDist p q / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [TauCeti.sphereDist_nonneg p q, Real.pi_pos],
      by linarith [TauCeti.sphereDist_le_pi p q]⟩
  have h1 : TauCeti.sphereDist p q ≤ 2 * Real.arcsin (c * Real.sin r / 2) := by
    have ha := Real.arcsin_le_arcsin hsin_le
    rw [Real.arcsin_sin hpq_half.1 hpq_half.2] at ha
    linarith
  have h2 := two_mul_arcsin_half_mul_le hc0 hc2
    (Real.sin_nonneg_of_nonneg_of_le_pi hr0 (by linarith)) (Real.sin_le_one r)
  rw [Real.arcsin_sin (by linarith) hr_pi2] at h2
  exact h1.trans h2


end Papers.arxiv_2606_25854
