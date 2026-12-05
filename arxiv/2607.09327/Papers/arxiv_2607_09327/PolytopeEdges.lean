module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Dementiev, Fedor Pribytkov, Danil
   Sagunov, "Subexponential Algorithm for High Multiplicity Fair Division of Mixed Instances via
   Stereometry", arXiv:2607.09327, https://arxiv.org/abs/2607.09327. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09327.SphericalImage

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polytope Edges, Adjacent Facets, and Alexandrov's Theorem 7 (`thm:spherical`)

This module completes the proof of Alexandrov's spherical image decomposition theorem
(Theorem 7 / `thm:spherical`, `main.tex:910-923`) by proving via 2D orthogonal slope projection
that every edge of a full-dimensional 3D convex polytope lies in exactly two 2D facets and that
its spherical image is the geodesic arc connecting their outward unit normals.

## Main results

- `Papers.arxiv_2607_09327.isEdge_exists_two_facets`: every edge of a full-dimensional 3D
  polytope lies in exactly two facets `F₁, F₂`, and its spherical image `s(u) ∩ s(v) = s((u, v))`
  is `slerpArc n₁ n₂`, with `supportFace P w = segment ℝ u v` on `openSlerpArc n₁ n₂`.
- `Papers.arxiv_2607_09327.thm_spherical`: Theorem 7 (`thm:spherical`, Alexandrov 2005).
- `Papers.arxiv_2607_09327.isEdge_of_subpolytope` and
  `not_isEdge_superpolytope_of_faceDiagonal`: standalone geometric form of Property 5 of Lemma 5
  (`main.tex:836-837`).
-/

public section

namespace Papers.arxiv_2607_09327

open scoped RealInnerProductSpace

public theorem finrank_vectorSpan_segment_le_one (u v : Vec3) :
    Module.finrank ℝ (vectorSpan ℝ (segment ℝ u v)) ≤ 1 := by
  have hsub : vectorSpan ℝ (segment ℝ u v) ≤ Submodule.span ℝ ({v - u} : Set Vec3) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro z ⟨a, ha, b, hb, rfl⟩
    obtain ⟨s₁, t₁, _, _, hst₁, rfl⟩ := ha
    obtain ⟨s₂, t₂, _, _, hst₂, rfl⟩ := hb
    refine Submodule.mem_span_singleton.mpr ⟨t₁ - t₂, ?_⟩
    dsimp only
    rw [vsub_eq_sub, smul_sub]
    have hs : s₁ - s₂ = -(t₁ - t₂) := by linarith
    calc (t₁ - t₂) • v - (t₁ - t₂) • u
        = (-(t₁ - t₂)) • u + (t₁ - t₂) • v := by rw [neg_smul]; abel
      _ = (s₁ - s₂) • u + (t₁ - t₂) • v := by rw [hs]
      _ = (s₁ • u + t₁ • v) - (s₂ • u + t₂ • v) := by simp only [sub_smul]; abel
  refine (Submodule.finrank_mono hsub).trans ?_
  by_cases h0 : v - u = 0
  · rw [h0, Submodule.span_zero_singleton, finrank_bot]; omega
  · rw [finrank_span_singleton h0]

public theorem mem_extremePoints_segment {u v q : Vec3} (hq : q ∈ (segment ℝ u v).extremePoints ℝ) :
    q = u ∨ q = v := by
  by_cases huv : u = v
  · left
    obtain ⟨a, b, _, _, hab, rfl⟩ := hq.1
    rw [huv, ← add_smul, hab, one_smul]
  · obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq.1
    by_cases ha0 : a = 0
    · right; have hb1 : b = 1 := by linarith
      simp [ha0, hb1]
    · by_cases hb0 : b = 0
      · left; have ha1 : a = 1 := by linarith
        simp [hb0, ha1]
      · exfalso
        have hopen : a • u + b • v ∈ openSegment ℝ u v :=
          ⟨a, b, lt_of_le_of_ne ha (Ne.symm ha0), lt_of_le_of_ne hb (Ne.symm hb0), hab, rfl⟩
        have hu_eq : u = a • u + b • v :=
          hq.2 (left_mem_segment ℝ u v) (right_mem_segment ℝ u v) hopen
        have hsub : b • (v - u) = 0 := by
          rw [smul_sub]
          have h1 : (1 - a) • u = b • u := by rw [show 1 - a = b by linarith]
          calc b • v - b • u = b • v - (1 - a) • u := by rw [h1]
            _ = a • u + b • v - u := by rw [sub_smul, one_smul]; abel
            _ = 0 := by rw [← hu_eq, sub_self]
        rcases smul_eq_zero.mp hsub with hb' | hvu
        · exact hb0 hb'
        · exact huv (sub_eq_zero.mp hvu).symm

private lemma exists_orthonormal_pair_orth_to {d e₂ : Vec3} (hd : ‖d‖ = 1) (he₂ : ‖e₂‖ = 1)
    (hde : ⟪d, e₂⟫ = 0) :
    ∃ e₁ : Vec3, ‖e₁‖ = 1 ∧ ⟪e₁, d⟫ = 0 ∧ ⟪e₁, e₂⟫ = 0 ∧
      ∀ x : Vec3, x = ⟪x, e₁⟫ • e₁ + ⟪x, e₂⟫ • e₂ + ⟪x, d⟫ • d := by
  let S : Submodule ℝ Vec3 := Submodule.span ℝ ({d, e₂} : Set Vec3)
  have hS_dim : Module.finrank ℝ S ≤ 2 := by
    have h1 : S = Submodule.span ℝ ({d} : Set Vec3) ⊔ Submodule.span ℝ ({e₂} : Set Vec3) := by
      simp [S, Submodule.span_insert]
    rw [h1]
    have hle := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ ({d} : Set Vec3))
      (Submodule.span ℝ ({e₂} : Set Vec3))
    have hd_ne : d ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have he₂_ne : e₂ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [finrank_span_singleton hd_ne, finrank_span_singleton he₂_ne] at hle
    omega
  have horth_dim : 1 ≤ Module.finrank ℝ Sᗮ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    have h3 : Module.finrank ℝ Vec3 = 3 := by simp
    omega
  have horth_nt : Nontrivial Sᗮ :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by omega : 0 < Module.finrank ℝ Sᗮ)
  obtain ⟨⟨v, hvS⟩, hv_ne⟩ := exists_ne (0 : Sᗮ)
  have hv0 : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
  set e₁ : Vec3 := normalizeVec v
  have he₁_norm : ‖e₁‖ = 1 := mem_unitSphere_iff.mp (normalizeVec_mem_unitSphere hv0)
  have he₁_S : e₁ ∈ Sᗮ := Sᗮ.smul_mem _ hvS
  have he₁d : ⟪e₁, d⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal S e₁).mp he₁_S d (Submodule.subset_span (by simp))
  have he₁e₂ : ⟪e₁, e₂⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal S e₁).mp he₁_S e₂ (Submodule.subset_span (by simp))
  refine ⟨e₁, he₁_norm, he₁d, he₁e₂, fun x ↦ ?_⟩
  have he₂e₁ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact he₁e₂
  have hde₁ : ⟪d, e₁⟫ = 0 := by rw [real_inner_comm]; exact he₁d
  have he₂d : ⟪e₂, d⟫ = 0 := by rw [real_inner_comm]; exact hde
  let b : Fin 3 → Vec3 := ![e₁, e₂, d]
  have hb_orth : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [b, he₁_norm, he₂, hd, he₁e₂, he₁d, hde, he₂e₁, hde₁, he₂d]
  let ob : OrthonormalBasis (Fin 3) ℝ Vec3 :=
    OrthonormalBasis.mkOfOrthogonalEqBot hb_orth (by
      have hli := hb_orth.linearIndependent
      have hspan : Submodule.span ℝ (Set.range b) = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [finrank_span_eq_card hli]
        simp
      rw [hspan]
      exact Submodule.top_orthogonal_eq_bot)
  have hrepr := ob.sum_repr' x
  have h0 : ob 0 = e₁ := by simp [ob, b]
  have h1 : ob 1 = e₂ := by simp [ob, b]
  have h2 : ob 2 = d := by simp [ob, b]
  rw [Fin.sum_univ_three, h0, h1, h2] at hrepr
  rw [real_inner_comm e₁ x, real_inner_comm e₂ x, real_inner_comm d x]
  exact hrepr.symm

/-- Every edge `u v` of a full-dimensional 3D polytope `P` lies in exactly two facets `F₁, F₂`,
whose outward unit normals `n₁, n₂` are distinct and non-antipodal, and the spherical image
`s({u}) ∩ s({v}) = s(openSegment ℝ u v)` is the geodesic arc `slerpArc n₁ n₂`. Moreover, every
interior point `w ∈ openSlerpArc n₁ n₂` satisfies `supportFace P w = segment ℝ u v`. -/
public theorem isEdge_exists_two_facets {P : Set Vec3} (hP : Cslib.Polyhedra.IsPolytope P)
    (hInt : (interior P).Nonempty) {u v : Vec3} (he : IsEdge P u v) :
    ∃ (F₁ F₂ : Set Vec3) (hF₁ : IsFacet P F₁) (hF₂ : IsFacet P F₂),
      let n₁ := facetNormal hP hInt hF₁
      let n₂ := facetNormal hP hInt hF₂
      n₁ ≠ n₂ ∧ n₁ + n₂ ≠ 0 ∧
      segment ℝ u v ⊆ F₁ ∧ segment ℝ u v ⊆ F₂ ∧
      sphericalImage P {u} ∩ sphericalImage P {v} = slerpArc n₁ n₂ ∧
      sphericalImage P (openSegment ℝ u v) = slerpArc n₁ n₂ ∧
      (∀ w ∈ openSlerpArc n₁ n₂, supportFace P w = segment ℝ u v) ∧
      (∀ F : Set Vec3, IsFacet P F → segment ℝ u v ⊆ F → F = F₁ ∨ F = F₂) := by
  obtain ⟨huv, huV, hvV, hsegFace⟩ := isEdge_iff.mp he
  set d : Vec3 := normalizeVec (v - u)
  have hvu_ne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have hd_norm : ‖d‖ = 1 := mem_unitSphere_iff.mp (normalizeVec_mem_unitSphere hvu_ne)
  have hvud : v - u = ‖v - u‖ • d := by
    simp [d, normalizeVec_eq_inv_norm_smul, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hvu_ne)]
  obtain ⟨ℓ₀, hℓ₀⟩ := hsegFace.isExposed hP ⟨u, left_mem_segment ℝ u v⟩
  set w₀ : Vec3 := (InnerProductSpace.toDual ℝ Vec3).symm ℓ₀
  have hw₀_eq : ∀ x : Vec3, ⟪w₀, x⟫ = ℓ₀ x := fun x ↦ by simp [w₀]
  have hseg_w₀ : segment ℝ u v = supportFace P w₀ := by
    rw [hℓ₀]; ext x; simp [mem_supportFace_iff, hw₀_eq]
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    have hEq : segment ℝ u v = P := by
      rw [hseg_w₀, h0]; ext x; simp [mem_supportFace_iff]
    have h3 := finrank_vectorSpan_eq_three_of_interior_nonempty (hEq ▸ hInt)
    have hle1 := finrank_vectorSpan_segment_le_one u v
    omega
  have hw₀_u : u ∈ supportFace P w₀ := hseg_w₀ ▸ left_mem_segment ℝ u v
  have hw₀_v : v ∈ supportFace P w₀ := hseg_w₀ ▸ right_mem_segment ℝ u v
  have hw₀_u_max : ∀ y ∈ P, ⟪w₀, y⟫ ≤ ⟪w₀, u⟫ := (mem_supportFace_iff.mp hw₀_u).2
  have hw₀_v_max : ∀ y ∈ P, ⟪w₀, y⟫ ≤ ⟪w₀, v⟫ := (mem_supportFace_iff.mp hw₀_v).2
  have hw₀_orth_d : ⟪w₀, d⟫ = 0 := by
    have heq : ⟪w₀, v⟫ = ⟪w₀, u⟫ := le_antisymm (hw₀_u_max v hvV.mem) (hw₀_v_max u huV.mem)
    simp only [d, normalizeVec_eq_inv_norm_smul, real_inner_smul_right, inner_sub_right, heq,
      sub_self, mul_zero]
  set e₂ : Vec3 := -(normalizeVec w₀)
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [norm_neg]; exact mem_unitSphere_iff.mp (normalizeVec_mem_unitSphere hw₀_ne)
  have hde₂ : ⟪d, e₂⟫ = 0 := by
    simp only [e₂, normalizeVec_eq_inv_norm_smul, inner_neg_right, real_inner_smul_right]
    rw [real_inner_comm w₀ d, hw₀_orth_d, mul_zero, neg_zero]
  obtain ⟨e₁, he₁_norm, he₁d, he₁e₂, hdecomp⟩ :=
    exists_orthonormal_pair_orth_to hd_norm he₂_norm hde₂
  have he₂e₁ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact he₁e₂
  have he₂d : ⟪e₂, d⟫ = 0 := by rw [real_inner_comm]; exact hde₂
  let V : Finset Vec3 := hP.finite_extremePoints.toFinset
  let V' : Finset Vec3 := (V.erase u).erase v
  have hV_mem : ∀ q, q ∈ V ↔ q ∈ P.extremePoints ℝ := fun q ↦ by simp [V]
  have hη_pos : ∀ q ∈ V', 0 < ⟪q - u, e₂⟫ := by
    intro q hq
    simp only [V', Finset.mem_erase, hV_mem] at hq
    have hqP : q ∈ P := hq.2.2.1
    have hq_not_seg : q ∉ segment ℝ u v := by
      intro hmem
      have hqExt : q ∈ (segment ℝ u v).extremePoints ℝ := by
        rw [hsegFace.extremePoints_eq]; exact ⟨hq.2.2, hmem⟩
      rcases mem_extremePoints_segment hqExt with rfl | rfl
      · exact hq.2.1 rfl
      · exact hq.1 rfl
    have hlt : ⟪w₀, q⟫ < ⟪w₀, u⟫ := by
      refine lt_of_le_of_ne (hw₀_u_max q hqP) fun heq ↦ hq_not_seg ?_
      rw [hseg_w₀, mem_supportFace_iff]
      exact ⟨hqP, fun y hy ↦ (hw₀_u_max y hy).trans_eq heq.symm⟩
    have hinv_pos : 0 < ‖w₀‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw₀_ne)
    have hrew : ⟪q - u, e₂⟫ = -(‖w₀‖⁻¹ * (⟪w₀, q⟫ - ⟪w₀, u⟫)) := by
      simp only [e₂, normalizeVec_eq_inv_norm_smul, inner_neg_right, real_inner_smul_right]
      rw [real_inner_comm w₀ (q - u), inner_sub_right]
    rw [hrew]
    nlinarith
  have hV'_ne : V'.Nonempty := by
    obtain ⟨o, ho⟩ := hInt
    have ho_not_seg : o ∉ segment ℝ u v := by
      intro ho_seg
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ho)
      have ho_eq : ⟪w₀, o⟫ = ⟪w₀, u⟫ := by
        have h1 : o ∈ supportFace P w₀ := hseg_w₀ ▸ ho_seg
        exact le_antisymm (hw₀_u_max o (interior_subset ho))
          ((mem_supportFace_iff.mp h1).2 u huV.mem)
      have hneg : ⟪w₀, e₂⟫ = -‖w₀‖ := by
        simp only [e₂, normalizeVec_eq_inv_norm_smul, inner_neg_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        have hn : ‖w₀‖ ≠ 0 := norm_ne_zero_iff.mpr hw₀_ne
        field_simp
      have ho2 : o - (r / 2) • e₂ ∈ P := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he₂_norm,
          Real.norm_of_nonneg (by linarith), mul_one]
        linarith
      have hle2 := hw₀_u_max (o - (r / 2) • e₂) ho2
      rw [inner_sub_right, real_inner_smul_right, ho_eq, hneg] at hle2
      have : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
      nlinarith
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hVsub : (V : Set Vec3) ⊆ ({u, v} : Set Vec3) := by
      intro q hq
      by_contra hnot
      have hqV' : q ∈ V' := by
        simp only [V', Finset.mem_erase, Finset.mem_coe] at hq ⊢
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
        exact ⟨hnot.2, hnot.1, hq⟩
      rw [hemp] at hqV'
      exact Finset.notMem_empty q hqV'
    have hPsub : P ⊆ segment ℝ u v := by
      rw [hP.eq_convexHull_extremePoints, ← convexHull_pair]
      refine convexHull_mono fun q hq ↦ hVsub ?_
      simpa [V] using hq
    exact ho_not_seg (hPsub (interior_subset ho))
  let slope : Vec3 → ℝ := fun q ↦ ⟪q - u, e₁⟫ / ⟪q - u, e₂⟫
  obtain ⟨q₁, hq₁V', hq₁_min⟩ := V'.exists_min_image slope hV'_ne
  obtain ⟨q₂, hq₂V', hq₂_max⟩ := V'.exists_max_image slope hV'_ne
  set s₁ : ℝ := slope q₁
  set s₂ : ℝ := slope q₂
  have hs₁_lt_s₂ : s₁ < s₂ := by
    refine lt_of_le_of_ne (hq₁_min q₂ hq₂V') fun heq ↦ ?_
    set a : Vec3 := e₁ - s₁ • e₂
    have ha_ne : a ≠ 0 := by
      intro h0
      have : ⟪a, e₁⟫ = 0 := by rw [h0, inner_zero_left]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm, he₂e₁] at this
      norm_num at this
    have hall : ∀ q ∈ P.extremePoints ℝ, ⟪a, q - u⟫ = 0 := by
      intro q hq
      by_cases hqu : q = u
      · rw [hqu]; simp
      · by_cases hqv : q = v
        · rw [hqv, hvud, real_inner_smul_right, inner_sub_left, real_inner_smul_left, he₁d, he₂d]
          ring
        · have hqV' : q ∈ V' := by
            simp only [V', Finset.mem_erase, hV_mem]
            exact ⟨hqv, hqu, hq⟩
          have hs_eq : slope q = s₁ := le_antisymm ((hq₂_max q hqV').trans_eq heq.symm)
            (hq₁_min q hqV')
          have hη : 0 < ⟪q - u, e₂⟫ := hη_pos q hqV'
          have hξ : ⟪q - u, e₁⟫ = s₁ * ⟪q - u, e₂⟫ := (div_eq_iff hη.ne').mp hs_eq
          rw [inner_sub_left, real_inner_smul_left, real_inner_comm (q - u) e₁,
            real_inner_comm (q - u) e₂, hξ]
          ring
    have hP_plane : ∀ x ∈ P, ⟪a, x⟫ = ⟪a, u⟫ := by
      intro x hx
      rw [hP.eq_convexHull_extremePoints] at hx
      have hsub : convexHull ℝ (P.extremePoints ℝ) ⊆ {y : Vec3 | ⟪a, y⟫ = ⟪a, u⟫} := by
        refine convexHull_min ?_ ?_
        · intro q hq
          simp only [Set.mem_ofPred_eq]
          have := hall q hq
          rw [inner_sub_right] at this
          linarith
        · intro y₁ hy₁ y₂ hy₂ c₁ c₂ _ _ hc
          simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hy₁, hy₂]
          calc c₁ * ⟪a, u⟫ + c₂ * ⟪a, u⟫ = (c₁ + c₂) * ⟪a, u⟫ := by ring
            _ = ⟪a, u⟫ := by rw [hc, one_mul]
      exact hsub hx
    obtain ⟨o, ho⟩ := hInt
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ho)
    have ho1 : o + (r / (2 * ‖a‖)) • a ∈ P := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have : r / (2 * ‖a‖) * ‖a‖ = r / 2 := by
        have := norm_ne_zero_iff.mpr ha_ne
        field_simp
      linarith
    have h1 := hP_plane o (interior_subset ho)
    have h2 := hP_plane _ ho1
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h1] at h2
    have hpos : 0 < r / (2 * ‖a‖) * ‖a‖ ^ 2 := by
      have : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
      positivity
    linarith
  set m₁ : Vec3 := -e₁ + s₁ • e₂
  set m₂ : Vec3 := e₁ - s₂ • e₂
  have hm₁_ne : m₁ ≠ 0 := by
    intro h0
    have : ⟪m₁, e₁⟫ = 0 := by rw [h0, inner_zero_left]
    rw [inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      he₁_norm, he₂e₁] at this
    norm_num at this
  have hm₂_ne : m₂ ≠ 0 := by
    intro h0
    have : ⟪m₂, e₁⟫ = 0 := by rw [h0, inner_zero_left]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm, he₂e₁] at this
    norm_num at this
  set n₁ : Vec3 := normalizeVec m₁
  set n₂ : Vec3 := normalizeVec m₂
  have hn₁_unit : n₁ ∈ unitSphere 3 := normalizeVec_mem_unitSphere hm₁_ne
  have hn₂_unit : n₂ ∈ unitSphere 3 := normalizeVec_mem_unitSphere hm₂_ne
  have hm₁_v : ⟪m₁, v⟫ = ⟪m₁, u⟫ := by
    have : ⟪m₁, v - u⟫ = 0 := by
      rw [hvud, real_inner_smul_right, inner_add_left, inner_neg_left, real_inner_smul_left,
        he₁d, he₂d]; ring
    rw [inner_sub_right] at this; linarith
  have hm₂_v : ⟪m₂, v⟫ = ⟪m₂, u⟫ := by
    have : ⟪m₂, v - u⟫ = 0 := by
      rw [hvud, real_inner_smul_right, inner_sub_left, real_inner_smul_left, he₁d, he₂d]; ring
    rw [inner_sub_right] at this; linarith
  have hm₁_le : ∀ x ∈ P, ⟪m₁, x⟫ ≤ ⟪m₁, u⟫ := by
    intro x hx
    rw [hP.eq_convexHull_extremePoints] at hx
    have hsub : convexHull ℝ (P.extremePoints ℝ) ⊆ {y : Vec3 | ⟪m₁, y⟫ ≤ ⟪m₁, u⟫} := by
      refine convexHull_min ?_ ?_
      · intro q hq
        simp only [Set.mem_ofPred_eq]
        by_cases hqu : q = u
        · rw [hqu]
        · by_cases hqv : q = v
          · rw [hqv, hm₁_v]
          · have hqV' : q ∈ V' := by
              simp only [V', Finset.mem_erase, hV_mem]
              exact ⟨hqv, hqu, hq⟩
            have hη : 0 < ⟪q - u, e₂⟫ := hη_pos q hqV'
            have hmul : s₁ * ⟪q - u, e₂⟫ ≤ ⟪q - u, e₁⟫ := (le_div_iff₀ hη).mp (hq₁_min q hqV')
            have : ⟪m₁, q - u⟫ ≤ 0 := by
              rw [inner_add_left, inner_neg_left, real_inner_smul_left,
                real_inner_comm (q - u) e₁, real_inner_comm (q - u) e₂]
              linarith
            rw [inner_sub_right] at this; linarith
      · intro y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hc
        simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        calc c₁ * ⟪m₁, y₁⟫ + c₂ * ⟪m₁, y₂⟫
            ≤ c₁ * ⟪m₁, u⟫ + c₂ * ⟪m₁, u⟫ :=
              add_le_add (mul_le_mul_of_nonneg_left hy₁ hc₁) (mul_le_mul_of_nonneg_left hy₂ hc₂)
          _ = (c₁ + c₂) * ⟪m₁, u⟫ := by ring
          _ = ⟪m₁, u⟫ := by rw [hc, one_mul]
    exact hsub hx
  have hm₂_le : ∀ x ∈ P, ⟪m₂, x⟫ ≤ ⟪m₂, u⟫ := by
    intro x hx
    rw [hP.eq_convexHull_extremePoints] at hx
    have hsub : convexHull ℝ (P.extremePoints ℝ) ⊆ {y : Vec3 | ⟪m₂, y⟫ ≤ ⟪m₂, u⟫} := by
      refine convexHull_min ?_ ?_
      · intro q hq
        simp only [Set.mem_ofPred_eq]
        by_cases hqu : q = u
        · rw [hqu]
        · by_cases hqv : q = v
          · rw [hqv, hm₂_v]
          · have hqV' : q ∈ V' := by
              simp only [V', Finset.mem_erase, hV_mem]
              exact ⟨hqv, hqu, hq⟩
            have hη : 0 < ⟪q - u, e₂⟫ := hη_pos q hqV'
            have hmul : ⟪q - u, e₁⟫ ≤ s₂ * ⟪q - u, e₂⟫ := (div_le_iff₀ hη).mp (hq₂_max q hqV')
            have : ⟪m₂, q - u⟫ ≤ 0 := by
              rw [inner_sub_left, real_inner_smul_left, real_inner_comm (q - u) e₁,
                real_inner_comm (q - u) e₂]
              linarith
            rw [inner_sub_right] at this; linarith
      · intro y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hc
        simp only [Set.mem_ofPred_eq] at hy₁ hy₂ ⊢
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        calc c₁ * ⟪m₂, y₁⟫ + c₂ * ⟪m₂, y₂⟫
            ≤ c₁ * ⟪m₂, u⟫ + c₂ * ⟪m₂, u⟫ :=
              add_le_add (mul_le_mul_of_nonneg_left hy₁ hc₁) (mul_le_mul_of_nonneg_left hy₂ hc₂)
          _ = (c₁ + c₂) * ⟪m₂, u⟫ := by ring
          _ = ⟪m₂, u⟫ := by rw [hc, one_mul]
    exact hsub hx
  have hm₁_q₁ : ⟪m₁, q₁⟫ = ⟪m₁, u⟫ := by
    have hη : 0 < ⟪q₁ - u, e₂⟫ := hη_pos q₁ hq₁V'
    have hξ : ⟪q₁ - u, e₁⟫ = s₁ * ⟪q₁ - u, e₂⟫ := (div_eq_iff hη.ne').mp rfl
    have : ⟪m₁, q₁ - u⟫ = 0 := by
      rw [inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_comm (q₁ - u) e₁,
        real_inner_comm (q₁ - u) e₂, hξ]; ring
    rw [inner_sub_right] at this; linarith
  have hm₂_q₂ : ⟪m₂, q₂⟫ = ⟪m₂, u⟫ := by
    have hη : 0 < ⟪q₂ - u, e₂⟫ := hη_pos q₂ hq₂V'
    have hξ : ⟪q₂ - u, e₁⟫ = s₂ * ⟪q₂ - u, e₂⟫ := (div_eq_iff hη.ne').mp rfl
    have : ⟪m₂, q₂ - u⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_comm (q₂ - u) e₁,
        real_inner_comm (q₂ - u) e₂, hξ]; ring
    rw [inner_sub_right] at this; linarith
  set F₁ : Set Vec3 := supportFace P n₁
  set F₂ : Set Vec3 := supportFace P n₂
  have hF₁_eq : F₁ = supportFace P m₁ :=
    supportFace_smul_pos P (inv_pos.mpr (norm_pos_iff.mpr hm₁_ne))
  have hF₂_eq : F₂ = supportFace P m₂ :=
    supportFace_smul_pos P (inv_pos.mpr (norm_pos_iff.mpr hm₂_ne))
  have hmk_facet : ∀ (m : Vec3) (hm : m ≠ 0) (q : Vec3),
      q ∈ V' → (∀ x ∈ P, ⟪m, x⟫ ≤ ⟪m, u⟫) → ⟪m, v⟫ = ⟪m, u⟫ → ⟪m, q⟫ = ⟪m, u⟫ →
      IsFacet P (supportFace P (normalizeVec m)) := by
    intro m hm q hqV' hmle hmv hmq
    have hFeq : supportFace P (normalizeVec m) = supportFace P m :=
      supportFace_smul_pos P (inv_pos.mpr (norm_pos_iff.mpr hm))
    have huF : u ∈ supportFace P m := mem_supportFace_iff.mpr ⟨huV.mem, hmle⟩
    have hvF : v ∈ supportFace P m :=
      mem_supportFace_iff.mpr ⟨hvV.mem, fun x hx ↦ (hmle x hx).trans_eq hmv.symm⟩
    have hqP : q ∈ P := by
      simp only [V', Finset.mem_erase, hV_mem] at hqV'
      exact hqV'.2.2.1
    have hqF : q ∈ supportFace P m :=
      mem_supportFace_iff.mpr ⟨hqP, fun x hx ↦ (hmle x hx).trans_eq hmq.symm⟩
    rw [isFacet_iff]
    refine ⟨supportFace_isPolytopeFace hP _, ⟨u, hFeq ▸ huF⟩, ?_⟩
    rw [hFeq]
    have hm_orth : m ∈ (vectorSpan ℝ (supportFace P m))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
          obtain ⟨a, ha, b, hb, rfl⟩ := hx
          have ha' := mem_supportFace_iff.mp ha
          have hb' := mem_supportFace_iff.mp hb
          have heq : ⟪m, a⟫ = ⟪m, b⟫ := le_antisymm (hb'.2 a ha'.1) (ha'.2 b hb'.1)
          dsimp only; rw [vsub_eq_sub, real_inner_comm, inner_sub_right]; linarith
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
    have hle2 : Module.finrank ℝ (vectorSpan ℝ (supportFace P m)) ≤ 2 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ (supportFace P m))
      have h3 : Module.finrank ℝ Vec3 = 3 := by simp
      have h1 : 1 ≤ Module.finrank ℝ (vectorSpan ℝ (supportFace P m))ᗮ := by
        have hm_ne' : (⟨m, hm_orth⟩ : (vectorSpan ℝ (supportFace P m))ᗮ) ≠ 0 :=
          fun h0 ↦ hm (congrArg Subtype.val h0)
        have := finrank_span_singleton (K := ℝ) hm_ne'
        have hle := Submodule.finrank_le
          (Submodule.span ℝ {(⟨m, hm_orth⟩ : (vectorSpan ℝ (supportFace P m))ᗮ)})
        omega
      omega
    have hge2 : 2 ≤ Module.finrank ℝ (vectorSpan ℝ (supportFace P m)) := by
      have hvu_mem : v - u ∈ vectorSpan ℝ (supportFace P m) := by
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hvF huF
      have hqu_mem : q - u ∈ vectorSpan ℝ (supportFace P m) := by
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hqF huF
      let pair : Fin 2 → vectorSpan ℝ (supportFace P m) := ![⟨v - u, hvu_mem⟩, ⟨q - u, hqu_mem⟩]
      have hli : LinearIndependent ℝ pair := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have hval : g 0 • (v - u) + g 1 • (q - u) = 0 := by
          have := congrArg Subtype.val hg
          simpa [pair, Fin.sum_univ_two] using this
        have hηq : 0 < ⟪q - u, e₂⟫ := hη_pos q hqV'
        have hinner2 : ⟪g 0 • (v - u) + g 1 • (q - u), e₂⟫ = g 1 * ⟪q - u, e₂⟫ := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hvud,
            real_inner_smul_left, hde₂]
          ring
        have hg1 : g 1 = 0 := by
          rw [hval, inner_zero_left] at hinner2
          exact (mul_eq_zero.mp hinner2.symm).resolve_right hηq.ne'
        have hg0 : g 0 = 0 := by
          rw [hg1, zero_smul, add_zero] at hval
          exact (smul_eq_zero.mp hval).resolve_right hvu_ne
        fin_cases i
        · exact hg0
        · exact hg1
      have hcard := hli.fintype_card_le_finrank
      simpa using hcard
    omega
  have hF₁ : IsFacet P F₁ := hmk_facet m₁ hm₁_ne q₁ hq₁V' hm₁_le hm₁_v hm₁_q₁
  have hF₂ : IsFacet P F₂ := hmk_facet m₂ hm₂_ne q₂ hq₂V' hm₂_le hm₂_v hm₂_q₂
  have hn₁_eq : facetNormal hP hInt hF₁ = n₁ :=
    (eq_facetNormal_of_subset_supportFace hP hInt hF₁ hn₁_unit Set.Subset.rfl).symm
  have hn₂_eq : facetNormal hP hInt hF₂ = n₂ :=
    (eq_facetNormal_of_subset_supportFace hP hInt hF₂ hn₂_unit Set.Subset.rfl).symm
  have hn₁_ne_n₂ : n₁ ≠ n₂ := by
    intro hEq
    have h1 : ⟪n₁, e₁⟫ < 0 := by
      have hm1e : ⟪m₁, e₁⟫ = -1 := by
        rw [inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          he₁_norm, he₂e₁]; ring
      rw [show ⟪n₁, e₁⟫ = ‖m₁‖⁻¹ * ⟪m₁, e₁⟫ by
        simp [n₁, normalizeVec_eq_inv_norm_smul, real_inner_smul_left], hm1e]
      have : 0 < ‖m₁‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hm₁_ne)
      linarith
    have h2 : 0 < ⟪n₂, e₁⟫ := by
      have hm2e : ⟪m₂, e₁⟫ = 1 := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm, he₂e₁]; ring
      rw [show ⟪n₂, e₁⟫ = ‖m₂‖⁻¹ * ⟪m₂, e₁⟫ by
        simp [n₂, normalizeVec_eq_inv_norm_smul, real_inner_smul_left], hm2e]
      have : 0 < ‖m₂‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hm₂_ne)
      linarith
    rw [hEq] at h1
    linarith
  have hu_F₁ : u ∈ F₁ := by rw [hF₁_eq, mem_supportFace_iff]; exact ⟨huV.mem, hm₁_le⟩
  have hu_F₂ : u ∈ F₂ := by rw [hF₂_eq, mem_supportFace_iff]; exact ⟨huV.mem, hm₂_le⟩
  have hv_F₁ : v ∈ F₁ := by
    rw [hF₁_eq, mem_supportFace_iff]
    exact ⟨hvV.mem, fun x hx ↦ (hm₁_le x hx).trans_eq hm₁_v.symm⟩
  have hv_F₂ : v ∈ F₂ := by
    rw [hF₂_eq, mem_supportFace_iff]
    exact ⟨hvV.mem, fun x hx ↦ (hm₂_le x hx).trans_eq hm₂_v.symm⟩
  have hn₁_anti : n₁ + n₂ ≠ 0 := by
    have hconv := isSphericallyConvex_iff.mp (sphericalImage_vertex_sphericallyConvex hInt u)
    have hu₁ : n₁ ∈ sphericalImage P {u} := by
      rw [mem_sphericalImage_singleton_iff, isSupportNormal_iff]
      exact ⟨hn₁_unit, (mem_supportFace_iff.mp hu_F₁).2⟩
    have hu₂ : n₂ ∈ sphericalImage P {u} := by
      rw [mem_sphericalImage_singleton_iff, isSupportNormal_iff]
      exact ⟨hn₂_unit, (mem_supportFace_iff.mp hu_F₂).2⟩
    exact (hconv.2 n₁ hu₁ n₂ hu₂).1
  have hseg_F₁ : segment ℝ u v ⊆ F₁ := hF₁.isPolytopeFace.convex.segment_subset hu_F₁ hv_F₁
  have hseg_F₂ : segment ℝ u v ⊆ F₂ := hF₂.isPolytopeFace.convex.segment_subset hu_F₂ hv_F₂
  have hinter_eq : sphericalImage P {u} ∩ sphericalImage P {v} = slerpArc n₁ n₂ := by
    ext w
    rw [Set.mem_inter_iff, mem_sphericalImage_singleton_iff, mem_sphericalImage_singleton_iff,
      isSupportNormal_iff, isSupportNormal_iff,
      mem_slerpArc_iff_exists_nonneg hn₁_unit hn₂_unit hn₁_anti]
    constructor
    · rintro ⟨⟨hw_unit, hwu⟩, ⟨_, hwv⟩⟩
      refine ⟨hw_unit, ?_⟩
      have hwd : ⟪w, d⟫ = 0 := by
        have heq : ⟪w, v⟫ = ⟪w, u⟫ := le_antisymm (hwu v hvV.mem) (hwv u huV.mem)
        simp only [d, normalizeVec_eq_inv_norm_smul, real_inner_smul_right, inner_sub_right, heq,
          sub_self, mul_zero]
      set α : ℝ := ⟪w, e₁⟫
      set β : ℝ := ⟪w, e₂⟫
      have hw_dec : w = α • e₁ + β • e₂ := by
        have := hdecomp w
        rw [hwd, zero_smul, add_zero] at this
        exact this
      have hq_ineq : ∀ q ∈ V', α * slope q + β ≤ 0 := by
        intro q hqV'
        have hqP : q ∈ P := by
          simp only [V', Finset.mem_erase, hV_mem] at hqV'
          exact hqV'.2.2.1
        have hle : ⟪w, q - u⟫ ≤ 0 := by rw [inner_sub_right]; linarith [hwu q hqP]
        have hη : 0 < ⟪q - u, e₂⟫ := hη_pos q hqV'
        have hexp : ⟪w, q - u⟫ = α * ⟪q - u, e₁⟫ + β * ⟪q - u, e₂⟫ := by
          rw [hw_dec, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_comm (q - u) e₁, real_inner_comm (q - u) e₂]
        have hle' : α * ⟪q - u, e₁⟫ + β * ⟪q - u, e₂⟫ ≤ 0 := by linarith
        have hdiv : (α * ⟪q - u, e₁⟫ + β * ⟪q - u, e₂⟫) / ⟪q - u, e₂⟫ ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hle' hη.le
        have : (α * ⟪q - u, e₁⟫ + β * ⟪q - u, e₂⟫) / ⟪q - u, e₂⟫ = α * slope q + β := by
          simp only [slope]; field_simp
        linarith
      have h1 : α * s₁ + β ≤ 0 := hq_ineq q₁ hq₁V'
      have h2 : α * s₂ + β ≤ 0 := hq_ineq q₂ hq₂V'
      set c₁ : ℝ := -(α * s₂ + β) / (s₂ - s₁)
      set c₂ : ℝ := -(α * s₁ + β) / (s₂ - s₁)
      have hc₁ : 0 ≤ c₁ := div_nonneg (by linarith) (by linarith)
      have hc₂ : 0 ≤ c₂ := div_nonneg (by linarith) (by linarith)
      have hw_comb : w = c₁ • m₁ + c₂ • m₂ := by
        rw [hw_dec]
        simp only [m₁, m₂, smul_add, smul_sub, smul_neg, smul_smul]
        have hA : c₂ - c₁ = α := by simp only [c₁, c₂]; field_simp; ring
        have hB : c₁ * s₁ - c₂ * s₂ = β := by simp only [c₁, c₂]; field_simp; ring
        rw [← hA, ← hB, sub_smul, sub_smul]
        abel
      have hc_pos : 0 < c₁ * ‖m₁‖ + c₂ * ‖m₂‖ := by
        have hm₁p : 0 < ‖m₁‖ := norm_pos_iff.mpr hm₁_ne
        have hm₂p : 0 < ‖m₂‖ := norm_pos_iff.mpr hm₂_ne
        by_contra hle0
        push Not at hle0
        have hc₁0 : c₁ = 0 := by nlinarith
        have hc₂0 : c₂ = 0 := by nlinarith
        rw [hc₁0, hc₂0, zero_smul, zero_smul, add_zero] at hw_comb
        rw [hw_comb, mem_unitSphere_iff, norm_zero] at hw_unit
        norm_num at hw_unit
      refine ⟨c₁ * ‖m₁‖, c₂ * ‖m₂‖, mul_nonneg hc₁ (norm_nonneg _), mul_nonneg hc₂ (norm_nonneg _),
        hc_pos, ?_⟩
      have hrewrite : (c₁ * ‖m₁‖) • n₁ + (c₂ * ‖m₂‖) • n₂ = w := by
        rw [hw_comb]
        simp only [n₁, n₂, normalizeVec_eq_inv_norm_smul, smul_smul, mul_assoc,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hm₁_ne),
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hm₂_ne), mul_one]
      rw [hrewrite, normalizeVec_of_mem_unitSphere hw_unit]
    · rintro ⟨hw_unit, a, b, ha, hb, hab, rfl⟩
      have hconvU := isSphericallyConvex_iff.mp (sphericalImage_vertex_sphericallyConvex hInt u)
      have hconvV := isSphericallyConvex_iff.mp (sphericalImage_vertex_sphericallyConvex hInt v)
      have hu₁ : n₁ ∈ sphericalImage P {u} := by
        rw [mem_sphericalImage_singleton_iff, isSupportNormal_iff]
        exact ⟨hn₁_unit, (mem_supportFace_iff.mp hu_F₁).2⟩
      have hu₂ : n₂ ∈ sphericalImage P {u} := by
        rw [mem_sphericalImage_singleton_iff, isSupportNormal_iff]
        exact ⟨hn₂_unit, (mem_supportFace_iff.mp hu_F₂).2⟩
      have hv₁ : n₁ ∈ sphericalImage P {v} := by
        rw [mem_sphericalImage_singleton_iff, isSupportNormal_iff]
        exact ⟨hn₁_unit, (mem_supportFace_iff.mp hv_F₁).2⟩
      have hv₂ : n₂ ∈ sphericalImage P {v} := by
        rw [mem_sphericalImage_singleton_iff, isSupportNormal_iff]
        exact ⟨hn₂_unit, (mem_supportFace_iff.mp hv_F₂).2⟩
      have hmem_arc : normalizeVec (a • n₁ + b • n₂) ∈ slerpArc n₁ n₂ :=
        (mem_slerpArc_iff_exists_nonneg hn₁_unit hn₂_unit hn₁_anti).mpr
          ⟨hw_unit, a, b, ha, hb, hab, rfl⟩
      have hmem_u := (hconvU.2 n₁ hu₁ n₂ hu₂).2 hmem_arc
      have hmem_v := (hconvV.2 n₁ hv₁ n₂ hv₂).2 hmem_arc
      rw [mem_sphericalImage_singleton_iff, isSupportNormal_iff] at hmem_u hmem_v
      exact ⟨hmem_u, hmem_v⟩
  have hopen_sf : ∀ w ∈ openSlerpArc n₁ n₂, supportFace P w = segment ℝ u v := by
    intro w hw
    rw [mem_openSlerpArc_iff_exists_pos hn₁_unit hn₂_unit hn₁_anti] at hw
    obtain ⟨_, a, b, ha, hb, rfl⟩ := hw
    have hw_ne : a • n₁ + b • n₂ ≠ 0 := by
      have hch := chord_ne_zero_of_nonantipodal hn₁_unit hn₂_unit hn₁_anti (t := b / (a + b))
        (div_nonneg hb.le (by linarith)) ((div_le_one (by linarith)).mpr (by linarith))
      intro h0
      apply hch
      have h1 : (1 - b / (a + b)) • n₁ + (b / (a + b)) • n₂ = (a + b)⁻¹ • (a • n₁ + b • n₂) := by
        have hsub : 1 - b / (a + b) = a / (a + b) := by field_simp; ring
        rw [hsub, smul_add, smul_smul, smul_smul]; simp [div_eq_inv_mul]
      rw [h1, h0, smul_zero]
    rw [supportFace_normalizeVec P hw_ne]
    have ha' : 0 < a * ‖m₁‖⁻¹ := mul_pos ha (inv_pos.mpr (norm_pos_iff.mpr hm₁_ne))
    have hb' : 0 < b * ‖m₂‖⁻¹ := mul_pos hb (inv_pos.mpr (norm_pos_iff.mpr hm₂_ne))
    set α' : ℝ := a * ‖m₁‖⁻¹
    set β' : ℝ := b * ‖m₂‖⁻¹
    have hcomb_eq : a • n₁ + b • n₂ = α' • m₁ + β' • m₂ := by
      simp [α', β', n₁, n₂, normalizeVec_eq_inv_norm_smul, smul_smul]
    rw [hcomb_eq]
    have hFace := supportFace_isPolytopeFace hP (α' • m₁ + β' • m₂)
    have hlin : ∀ z : Vec3, ⟪α' • m₁ + β' • m₂, z⟫ = α' * ⟪m₁, z⟫ + β' * ⟪m₂, z⟫ := fun z ↦ by
      rw [inner_add_left (α' • m₁) (β' • m₂), real_inner_smul_left, real_inner_smul_left]
    have hsub_seg : segment ℝ u v ⊆ supportFace P (α' • m₁ + β' • m₂) := by
      refine hFace.convex.segment_subset ?_ ?_
      · rw [mem_supportFace_iff]
        refine ⟨huV.mem, fun x hx ↦ ?_⟩
        rw [hlin x, hlin u]
        exact add_le_add (mul_le_mul_of_nonneg_left (hm₁_le x hx) ha'.le)
          (mul_le_mul_of_nonneg_left (hm₂_le x hx) hb'.le)
      · rw [mem_supportFace_iff]
        refine ⟨hvV.mem, fun x hx ↦ ?_⟩
        rw [hlin x, hlin v, hm₁_v, hm₂_v]
        exact add_le_add (mul_le_mul_of_nonneg_left (hm₁_le x hx) ha'.le)
          (mul_le_mul_of_nonneg_left (hm₂_le x hx) hb'.le)
    apply Set.Subset.antisymm _ hsub_seg
    rw [hFace.eq_convexHull_extremePoints_inter hP]
    refine convexHull_min ?_ (convex_segment u v)
    intro q ⟨hqV, hqSF⟩
    by_cases hqu : q = u
    · rw [hqu]; exact left_mem_segment ℝ u v
    · by_cases hqv : q = v
      · rw [hqv]; exact right_mem_segment ℝ u v
      · exfalso
        have hqV' : q ∈ V' := by
          simp only [V', Finset.mem_erase, hV_mem]
          exact ⟨hqv, hqu, hqV⟩
        have hle1 : ⟪m₁, q⟫ ≤ ⟪m₁, u⟫ := hm₁_le q hqV.1
        have hle2 : ⟪m₂, q⟫ ≤ ⟪m₂, u⟫ := hm₂_le q hqV.1
        have hge : ⟪α' • m₁ + β' • m₂, u⟫ ≤ ⟪α' • m₁ + β' • m₂, q⟫ :=
          (mem_supportFace_iff.mp hqSF).2 u huV.mem
        rw [hlin u, hlin q] at hge
        have heq1 : ⟪m₁, q⟫ = ⟪m₁, u⟫ := by
          by_contra hne
          have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hle1 hne) ha'
          have hle := mul_le_mul_of_nonneg_left hle2 hb'.le
          linarith
        have heq2 : ⟪m₂, q⟫ = ⟪m₂, u⟫ := by
          by_contra hne
          have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hle2 hne) hb'
          have hle := mul_le_mul_of_nonneg_left hle1 ha'.le
          linarith
        have h1 : ⟪m₁, q - u⟫ = 0 := by rw [inner_sub_right, heq1, sub_self]
        have h2 : ⟪m₂, q - u⟫ = 0 := by rw [inner_sub_right, heq2, sub_self]
        have h1' : -⟪q - u, e₁⟫ + s₁ * ⟪q - u, e₂⟫ = 0 := by
          rw [real_inner_comm e₁ (q - u), real_inner_comm e₂ (q - u), ← inner_neg_left,
            ← real_inner_smul_left, ← inner_add_left]
          exact h1
        have h2' : ⟪q - u, e₁⟫ - s₂ * ⟪q - u, e₂⟫ = 0 := by
          rw [real_inner_comm e₁ (q - u), real_inner_comm e₂ (q - u), ← real_inner_smul_left,
            ← inner_sub_left]
          exact h2
        have hη : 0 < ⟪q - u, e₂⟫ := hη_pos q hqV'
        have hprod : (s₁ - s₂) * ⟪q - u, e₂⟫ = 0 := by linarith
        rcases mul_eq_zero.mp hprod with h | h
        · linarith
        · exact hη.ne' h
  have huniq : ∀ F : Set Vec3, IsFacet P F → segment ℝ u v ⊆ F → F = F₁ ∨ F = F₂ := by
    intro F hF hsub
    set nF := facetNormal hP hInt hF
    have hnF_mem : nF ∈ slerpArc n₁ n₂ := by
      rw [← hinter_eq, Set.mem_inter_iff, mem_sphericalImage_singleton_iff,
        mem_sphericalImage_singleton_iff, isSupportNormal_iff, isSupportNormal_iff]
      have huF : u ∈ supportFace P nF := by
        rw [supportFace_facetNormal]; exact hsub (left_mem_segment ℝ u v)
      have hvF : v ∈ supportFace P nF := by
        rw [supportFace_facetNormal]; exact hsub (right_mem_segment ℝ u v)
      exact ⟨⟨facetNormal_mem_unitSphere hP hInt hF, (mem_supportFace_iff.mp huF).2⟩,
        ⟨facetNormal_mem_unitSphere hP hInt hF, (mem_supportFace_iff.mp hvF).2⟩⟩
    obtain ⟨t, ⟨ht0, ht1⟩, ht_eq⟩ := mem_slerpArc_iff.mp hnF_mem
    by_cases ht0' : t = 0
    · left
      rw [ht0', slerpPoint_zero hn₁_unit] at ht_eq
      dsimp only [nF] at ht_eq
      rw [← supportFace_facetNormal hP hInt hF, ← ht_eq]
    · by_cases ht1' : t = 1
      · right
        rw [ht1', slerpPoint_one hn₂_unit] at ht_eq
        dsimp only [nF] at ht_eq
        rw [← supportFace_facetNormal hP hInt hF, ← ht_eq]
      · exfalso
        have hopen : nF ∈ openSlerpArc n₁ n₂ :=
          mem_openSlerpArc_iff.mpr
            ⟨t, ⟨lt_of_le_of_ne ht0 (Ne.symm ht0'), lt_of_le_of_ne ht1 ht1'⟩, ht_eq⟩
        have hFseg : F = segment ℝ u v := by
          rw [← supportFace_facetNormal hP hInt hF, hopen_sf nF hopen]
        have hle1 := finrank_vectorSpan_segment_le_one u v
        have h2 := hF.finrank_eq_two
        rw [hFseg] at h2
        omega
  refine ⟨F₁, F₂, hF₁, hF₂, ?_⟩
  simp only [hn₁_eq, hn₂_eq]
  exact ⟨hn₁_ne_n₂, hn₁_anti, hseg_F₁, hseg_F₂, hinter_eq,
    (sphericalImage_inter_eq_openSegment huV.mem hvV.mem).symm.trans hinter_eq, hopen_sf, huniq⟩

/-- **Theorem 7 (Alexandrov's Spherical Image Decomposition, `thm:spherical`, `main.tex:910-923`)**:
For any full-dimensional 3D convex polytope `P ⊆ ℝ³`, the vertex spherical images `s(v)`
(`v ∈ P.extremePoints ℝ`) decompose `𝕊²` into spherically convex polygons with pairwise disjoint
interiors, with the edge and facet incidence correspondences of Alexandrov's theorem. -/
public theorem thm_spherical {P : Set Vec3} (hP : Cslib.Polyhedra.IsPolytope P)
    (hInt : (interior P).Nonempty) :
    (⋃ v ∈ P.extremePoints ℝ, sphericalImage P {v}) = unitSphere 3 ∧
    (∀ v ∈ P.extremePoints ℝ, IsSphericallyConvex (sphericalImage P {v})) ∧
    (∀ v₁ ∈ P.extremePoints ℝ, ∀ v₂ ∈ P.extremePoints ℝ, v₁ ≠ v₂ →
      ∀ u ∈ sphericalImage P {v₂}, ∀ δ : ℝ, 0 < δ →
        ¬ (Metric.ball u δ ∩ unitSphere 3 ⊆ sphericalImage P {v₁})) ∧
    (∀ u v : Vec3, IsEdge P u v →
      ∃ (F₁ F₂ : Set Vec3) (hF₁ : IsFacet P F₁) (hF₂ : IsFacet P F₂),
        sphericalImage P {u} ∩ sphericalImage P {v} =
          slerpArc (facetNormal hP hInt hF₁) (facetNormal hP hInt hF₂) ∧
        sphericalImage P (openSegment ℝ u v) =
          slerpArc (facetNormal hP hInt hF₁) (facetNormal hP hInt hF₂)) ∧
    (∀ (F : Set Vec3) (hF : IsFacet P F),
      (⋂ v ∈ P.extremePoints ℝ ∩ F, sphericalImage P {v}) = {facetNormal hP hInt hF}) := by
  refine ⟨sphericalImage_vertices_cover hP (hInt.mono interior_subset),
    fun v _ ↦ sphericalImage_vertex_sphericallyConvex hInt v,
    fun v₁ hv₁ v₂ hv₂ hne u hu₂ δ hδ ↦
      sphericalImage_vertex_disjoint_interiors hne hv₁.1 hv₂.1 hu₂ δ hδ,
    fun u v he ↦ ?_,
    fun F hF ↦ sphericalImage_facet_vertices_inter hP hInt hF⟩
  obtain ⟨F₁, F₂, hF₁, hF₂, _, _, _, _, h1, h2, _, _⟩ := isEdge_exists_two_facets hP hInt he
  exact ⟨F₁, F₂, hF₁, hF₂, h1, h2⟩

/-- Standalone geometric form of Property 5 of Lemma 5 (`main.tex:836-837`):
if `P ⊆ P'` and `u, v` are vertices of `P` forming an edge of `P'`, then `u v` is an edge of `P`.
-/
public theorem isEdge_of_subpolytope {P P' : Set Vec3} (hP : Cslib.Polyhedra.IsPolytope P)
    (hsub : P ⊆ P') {u v : Vec3} (huP : IsVertex P u) (hvP : IsVertex P v)
    (he' : IsEdge P' u v) : IsEdge P u v := by
  obtain ⟨huv, _, _, hface'⟩ := isEdge_iff.mp he'
  rw [isEdge_iff]
  refine ⟨huv, huP, hvP, ?_⟩
  have hseg_sub : segment ℝ u v ⊆ P := hP.convex.segment_subset huP.mem hvP.mem
  exact hface'.mono hsub hseg_sub

/-- Converse direction of Property 5 of Lemma 5 (`main.tex:836-837`): a face diagonal `u v` of `P`
cannot be an edge of any superpolytope `P' ⊇ P`. -/
public theorem not_isEdge_superpolytope_of_faceDiagonal {P P' F : Set Vec3}
    (hP : Cslib.Polyhedra.IsPolytope P) (hsub : P ⊆ P') {u v : Vec3}
    (hdiag : IsFaceDiagonal P u v F) : ¬ IsEdge P' u v := by
  obtain ⟨_, _, huP, hvP, _, _, hnotEdge⟩ := isFaceDiagonal_iff.mp hdiag
  intro he'
  exact hnotEdge (isEdge_of_subpolytope hP hsub huP hvP he')

end Papers.arxiv_2607_09327
