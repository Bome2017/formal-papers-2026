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

public import CslibFrontier.Foundations.Geometry.Polyhedra.Polytope
public import Papers.arxiv_2607_09327.Defs
public import Papers.arxiv_2607_09327.PolytopeEdges
public import Papers.arxiv_2607_09327.SeparatorCurve
public import Papers.arxiv_2607_09327.SphericalImage

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Spherical Jordan Separation, Lemma 9 (`lem:nocross`), and Cube Witness (Section 5)

This module proves spherical Jordan separation for the §5 separator polyline `Γ = gammaCurve C`
(`main.tex:947, 1020`), **Lemma 9 (`lem:nocross`, `main.tex:993-1015`)** and its same-region
corollary, and provides a concrete non-vacuity witness on the 3D unit cube `[0, 1]³`.

## Main results

- `Papers.arxiv_2607_09327.gammaCurve_separates_sphere`: `𝕊² \ Γ` splits into two disjoint
  nonempty open connected regions.
- `Papers.arxiv_2607_09327.lem_nocross`: **Lemma 9 (`lem:nocross`)**, no non-cycle edge of
  `s(P)` crosses `Γ`.
- `Papers.arxiv_2607_09327.lem_nocross_same_region`: non-cycle edges of `P` whose endpoint
  facet normals lie outside `Γ` stay in the same open region of `𝕊² \ Γ`.
- `Papers.arxiv_2607_09327.cube_separatorCycle_witness`: non-vacuity witness of
  `SeparatorCycle` on `[0, 1]³`.
-/

public section

namespace Papers.arxiv_2607_09327

open scoped RealInnerProductSpace

/-- Every finite union of great-circle arcs omits some point of `𝕊²` (proved via the moment curve
`(1, t, t²)`). -/
private lemma exists_unitSphere_notMem_gammaCurve {P : Set Vec3} (C : SeparatorCycle P) :
    ∃ p ∈ unitSphere 3, p ∉ gammaCurve C := by
  have hnormal : ∀ i : Fin C.len, ∃ w : Vec3, w ≠ 0 ∧ ∀ x ∈ gammaArc C i, ⟪w, x⟫ = 0 := by
    intro i
    set S : Submodule ℝ Vec3 :=
      Submodule.span ℝ {gammaVertex C (prevIdx C.len i), gammaVertex C i}
    have hS_le : Module.finrank ℝ S ≤ 2 := by
      classical
      exact (finrank_span_le_card _).trans
        (by rw [Set.toFinset_insert, Set.toFinset_singleton]; exact Finset.card_le_two)
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    have hdim3 : Module.finrank ℝ Vec3 = 3 := finrank_vec3
    have hpos : 0 < Module.finrank ℝ Sᗮ := by omega
    have : Nontrivial Sᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) hpos
    obtain ⟨⟨w, hwS⟩, hwne⟩ := exists_ne (0 : Sᗮ)
    have hw0 : w ≠ 0 := fun h ↦ hwne (Subtype.ext h)
    refine ⟨w, hw0, fun x hx ↦ ?_⟩
    obtain ⟨t, _, rfl⟩ := mem_slerpArc_iff.mp (gammaArc_eq C i ▸ hx)
    have h1 : ⟪w, gammaVertex C (prevIdx C.len i)⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal S w).mp hwS _ (Submodule.subset_span (by simp))
    have h2 : ⟪w, gammaVertex C i⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal S w).mp hwS _ (Submodule.subset_span (by simp))
    simp only [slerpPoint_eq_normalizeVec, normalizeVec_eq_inv_norm_smul, real_inner_smul_right,
      inner_add_right, h1, h2, mul_zero, add_zero]
  choose w hw_ne hw_orth using hnormal
  let poly : Fin C.len → Polynomial ℝ := fun i ↦
    Polynomial.C (w i 0) + Polynomial.C (w i 1) * Polynomial.X +
      Polynomial.C (w i 2) * Polynomial.X ^ 2
  have hpoly_ne : ∀ i : Fin C.len, poly i ≠ 0 := by
    intro i h0
    apply hw_ne i
    ext j
    fin_cases j
    · simpa [poly] using congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) h0
    · simpa [poly] using congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) h0
    · simpa [poly] using congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) h0
  classical
  let bad : Finset ℝ := Finset.univ.biUnion fun i : Fin C.len ↦ (poly i).roots.toFinset
  obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset bad
  set v : Vec3 := !₂[(1 : ℝ), t₀, t₀ ^ 2]
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrArg (fun x : Vec3 ↦ x 0) h0
    simp [v] at this
  refine ⟨normalizeVec v, normalizeVec_mem_unitSphere hv_ne, ?_⟩
  intro hmem
  obtain ⟨i, hi⟩ := mem_gammaCurve_iff.mp hmem
  have h0 : ⟪w i, normalizeVec v⟫ = 0 := hw_orth i _ hi
  simp only [normalizeVec_eq_inv_norm_smul, real_inner_smul_right] at h0
  have hinner0 : ⟪w i, v⟫ = 0 :=
    (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hv_ne))
  have heval : (poly i).eval t₀ = 0 := by
    simp only [poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hinner0
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply,
      conj_trivial] at hinner0
    linarith
  have hroot : t₀ ∈ (poly i).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hpoly_ne i)]
    exact heval
  exact ht₀ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hroot⟩)

/-- **Spherical Jordan Separation (`main.tex:947, 1020`)**: For any separator cycle `C`, the
complement `𝕊² \ Γ` is the disjoint union of two nonempty open connected regions `U₁, U₂ ⊆ 𝕊²`
(open in the subspace topology on `𝕊²`, equivalently `U₁ = V₁ ∩ 𝕊²` and `U₂ = V₂ ∩ 𝕊²` for open
sets `V₁, V₂ ⊆ ℝ³`). -/
public theorem gammaCurve_separates_sphere {P : Set Vec3} (C : SeparatorCycle P) :
    ∃ U₁ U₂ : Set Vec3,
      U₁ ⊆ unitSphere 3 ∧ U₂ ⊆ unitSphere 3 ∧
      U₁.Nonempty ∧ U₂.Nonempty ∧
      Disjoint U₁ U₂ ∧
      U₁ ∪ U₂ = unitSphere 3 \ gammaCurve C ∧
      IsConnected U₁ ∧ IsConnected U₂ ∧
      (∃ V₁ : Set Vec3, IsOpen V₁ ∧ U₁ = V₁ ∩ unitSphere 3) ∧
      (∃ V₂ : Set Vec3, IsOpen V₂ ∧ U₂ = V₂ ∩ unitSphere 3) := by
  obtain ⟨hJ, hsubS⟩ := lem_regular C
  obtain ⟨p, hp_unit, hp_not⟩ := exists_unitSphere_notMem_gammaCurve C
  have : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨finrank_vec3⟩
  set vp : Metric.sphere (0 : Vec3) 1 := ⟨p, hp_unit⟩
  set st := stereographic' (E := Vec3) 2 vp
  set φ : ↥st.source ≃ₜ ℂ :=
    st.toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target vp)).trans
        ((Homeomorph.Set.univ _).trans Complex.orthonormalBasisOneI.repr.symm.toHomeomorph))
  have hmem_src : ∀ x, (hx : x ∈ gammaCurve C) →
      (⟨x, hsubS hx⟩ : Metric.sphere (0 : Vec3) 1) ∈ st.source := by
    intro x hx
    rw [stereographic'_source]
    intro h
    rw [Set.mem_singleton_iff, Subtype.ext_iff] at h
    have hxp : x = p := h
    exact hp_not (hxp ▸ hx)
  let ι : ↥st.source → Vec3 := fun z ↦ (z.1 : Vec3)
  have hι_cont : Continuous ι := continuous_subtype_val.comp continuous_subtype_val
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
  set Γ_src : Set ↥st.source := ι ⁻¹' gammaCurve C
  have hΓ_img : ι '' Γ_src = gammaCurve C := by
    ext x; constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hx; exact ⟨⟨⟨x, hsubS hx⟩, hmem_src x hx⟩, hx, rfl⟩
  have hΓ_src_J : TauCeti.IsJordanCurve Γ_src := by
    have hcomp_src : IsCompact Γ_src :=
      (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal).isCompact_preimage'
        hJ.isCompact (fun x hx ↦ ⟨⟨⟨x, hsubS hx⟩, hmem_src x hx⟩, rfl⟩)
    exact TauCeti.IsJordanCurve.of_image hcomp_src hι_cont.continuousOn hι_inj.injOn
      (hΓ_img.symm ▸ hJ)
  set Γ_C : Set ℂ := φ '' Γ_src
  have hΓ_C_J : TauCeti.IsJordanCurve Γ_C := hΓ_src_J.image_homeomorph φ
  set ins : Set ℂ := TauCeti.filledHull Γ_C \ Γ_C
  set outs : Set ℂ := (TauCeti.filledHull Γ_C)ᶜ
  set U₁ : Set Vec3 := ι '' (φ ⁻¹' ins)
  set V₂ : Set Vec3 := ι '' (φ ⁻¹' outs)
  set U₂ : Set Vec3 := insert p V₂
  have hι_mem_S : ∀ z : ↥st.source, ι z ∈ unitSphere 3 := fun z ↦ z.1.2
  have hι_ne_p : ∀ z : ↥st.source, ι z ≠ p := by
    rintro ⟨z1, hz'⟩ h
    rw [stereographic'_source] at hz'
    exact hz' (Subtype.ext h)
  have hU₁_sub : U₁ ⊆ unitSphere 3 := by rintro _ ⟨z, _, rfl⟩; exact hι_mem_S z
  have hV₂_sub : V₂ ⊆ unitSphere 3 := by rintro _ ⟨z, _, rfl⟩; exact hι_mem_S z
  have hU₂_sub : U₂ ⊆ unitSphere 3 := Set.insert_subset hp_unit hV₂_sub
  have hU₁_ne : U₁.Nonempty := by
    obtain ⟨w, hw⟩ := hΓ_C_J.nonempty_filledHull_sdiff
    exact ⟨ι (φ.symm w), φ.symm w, by rw [Set.mem_preimage, φ.apply_symm_apply]; exact hw, rfl⟩
  have hU₂_ne : U₂.Nonempty := ⟨p, Set.mem_insert p V₂⟩
  have hdisj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hx₂
    rcases Set.mem_insert_iff.mp hx₂ with hp_eq | ⟨z', hz', hzz⟩
    · exact hι_ne_p z hp_eq
    · have := hι_inj hzz; subst this
      exact hz' hz.1
  have hunion : U₁ ∪ U₂ = unitSphere 3 \ gammaCurve C := by
    ext x
    constructor
    · rintro (⟨z, hz, rfl⟩ | (rfl | ⟨z, hz, rfl⟩))
      · refine ⟨hι_mem_S z, fun hmem ↦ hz.2 ⟨z, hmem, rfl⟩⟩
      · exact ⟨hp_unit, hp_not⟩
      · refine ⟨hι_mem_S z, fun hmem ↦ hz (TauCeti.subset_filledHull ⟨z, hmem, rfl⟩)⟩
    · rintro ⟨hxS, hxnot⟩
      by_cases hxp : x = p
      · right; left; exact hxp
      · have hsrc : (⟨x, hxS⟩ : Metric.sphere (0 : Vec3) 1) ∈ st.source := by
          rw [stereographic'_source]; intro h; exact hxp (congrArg Subtype.val h)
        set z : ↥st.source := ⟨⟨x, hxS⟩, hsrc⟩
        have hnotC : φ z ∉ Γ_C := by
          rintro ⟨z', hz', hzz⟩
          have := φ.injective hzz; subst this
          exact hxnot hz'
        by_cases hfh : φ z ∈ TauCeti.filledHull Γ_C
        · left; exact ⟨z, ⟨hfh, hnotC⟩, rfl⟩
        · right; right; exact ⟨z, hfh, rfl⟩
  have hU₁_conn : IsConnected U₁ := by
    have h1 : φ ⁻¹' ins = φ.symm '' ins := by
      ext z
      refine ⟨fun hz ↦ ⟨φ z, hz, φ.symm_apply_apply z⟩, ?_⟩
      rintro ⟨w, hw, rfl⟩
      rw [Set.mem_preimage, φ.apply_symm_apply]
      exact hw
    have hU₁_img : U₁ = ι '' (φ.symm '' ins) := by simp only [U₁, h1]
    rw [hU₁_img]
    exact (hΓ_C_J.isConnected_filledHull_sdiff.image φ.symm φ.symm.continuous.continuousOn).image
      ι hι_cont.continuousOn
  have hV₂_conn : IsConnected V₂ := by
    have h1 : φ ⁻¹' outs = φ.symm '' outs := by
      ext z
      refine ⟨fun hz ↦ ⟨φ z, hz, φ.symm_apply_apply z⟩, ?_⟩
      rintro ⟨w, hw, rfl⟩
      rw [Set.mem_preimage, φ.apply_symm_apply]
      exact hw
    have hV₂_img : V₂ = ι '' (φ.symm '' outs) := by simp only [V₂, h1]
    rw [hV₂_img]
    have hrank : 1 < Module.rank ℝ ℂ := by
      have h2 : Module.finrank ℝ ℂ = 2 := by
        rw [Complex.orthonormalBasisOneI.repr.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
      rw [← Module.finrank_eq_rank, h2]
      norm_num
    have hconn_outs : IsConnected outs :=
      TauCeti.isConnected_compl_filledHull hrank hΓ_C_J.isCompact.isBounded
    exact (hconn_outs.image φ.symm φ.symm.continuous.continuousOn).image ι hι_cont.continuousOn
  have hK_eq : U₁ ∪ gammaCurve C = ι '' (φ.symm '' TauCeti.filledHull Γ_C) := by
    ext x; constructor
    · rintro (⟨z, hz, rfl⟩ | hxΓ)
      · exact ⟨z, ⟨φ z, hz.1, φ.symm_apply_apply z⟩, rfl⟩
      · set z : ↥st.source := ⟨⟨x, hsubS hxΓ⟩, hmem_src x hxΓ⟩
        exact ⟨z, ⟨φ z, TauCeti.subset_filledHull ⟨z, hxΓ, rfl⟩, φ.symm_apply_apply z⟩, rfl⟩
    · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
      by_cases hwC : w ∈ Γ_C
      · right
        obtain ⟨z', hz', rfl⟩ := hwC
        rw [φ.symm_apply_apply]
        exact hz'
      · left
        exact ⟨φ.symm w, by rw [Set.mem_preimage, φ.apply_symm_apply]; exact ⟨hw, hwC⟩, rfl⟩
  have hK_closed : IsClosed (U₁ ∪ gammaCurve C) := by
    rw [hK_eq]
    have hfh_comp : IsCompact (TauCeti.filledHull Γ_C) :=
      Metric.isCompact_of_isClosed_isBounded (hΓ_C_J.isClosed.isClosed_filledHull)
        (TauCeti.isBounded_filledHull.mpr hΓ_C_J.isCompact.isBounded)
    exact ((hfh_comp.image φ.symm.continuous).image hι_cont).isClosed
  have hU₂_open : ∃ V₂' : Set Vec3, IsOpen V₂' ∧ U₂ = V₂' ∩ unitSphere 3 := by
    refine ⟨(U₁ ∪ gammaCurve C)ᶜ, hK_closed.isOpen_compl, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union]
    constructor
    · intro hx₂
      refine ⟨?_, hU₂_sub hx₂⟩
      rintro (hx₁ | hxΓ)
      · exact Set.disjoint_left.mp hdisj hx₁ hx₂
      · have : x ∈ unitSphere 3 \ gammaCurve C := hunion ▸ Or.inr hx₂
        exact this.2 hxΓ
    · rintro ⟨hnot, hxS⟩
      push Not at hnot
      have hx_mem : x ∈ U₁ ∪ U₂ := hunion.symm ▸ ⟨hxS, hnot.2⟩
      exact hx_mem.resolve_left hnot.1
  have hp_cl : p ∈ closure V₂ := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨V₂', hV₂'_open, hU₂_eq⟩ := hU₂_open
    have hpU₂ : p ∈ U₂ := Set.mem_insert p V₂
    have hpV₂' : p ∈ V₂' := (hU₂_eq ▸ hpU₂).1
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV₂'_open p hpV₂'
    set r := min (ε / 2) (δ / 2)
    have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
    have hdim_orth : 0 < Module.finrank ℝ (Submodule.span ℝ {p})ᗮ := by
      classical
      have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {p})
      have h2 : Module.finrank ℝ (Submodule.span ℝ {p}) ≤ 1 :=
        (finrank_span_le_card _).trans (by simp)
      have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
      omega
    have : Nontrivial (Submodule.span ℝ {p})ᗮ :=
      Module.nontrivial_of_finrank_pos (R := ℝ) hdim_orth
    obtain ⟨⟨q, hqS⟩, hqne⟩ := exists_ne (0 : (Submodule.span ℝ {p})ᗮ)
    have hq0 : q ≠ 0 := fun h ↦ hqne (Subtype.ext h)
    set u := normalizeVec q
    have hu_unit : ‖u‖ = 1 := mem_unitSphere_iff.mp (normalizeVec_mem_unitSphere hq0)
    have hpu : ⟪p, u⟫ = 0 := by
      have h1 : ⟪p, q⟫ = 0 :=
        (Submodule.mem_orthogonal _ q).mp hqS p (Submodule.subset_span (Set.mem_singleton p))
      simp only [u, normalizeVec_eq_inv_norm_smul, real_inner_smul_right, h1, mul_zero]
    set t := min (r / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
    set w := normalizeVec (p + t • u)
    have hp_norm : ‖p‖ = 1 := mem_unitSphere_iff.mp hp_unit
    have hnorm_sq : ‖p + t • u‖ ^ 2 = 1 + t ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, hp_norm, hu_unit,
        real_inner_smul_right, hpu]
      ring
    have hnorm_ge : 1 ≤ ‖p + t • u‖ := by
      nlinarith [norm_nonneg (p + t • u)]
    have hpw_ne : p + t • u ≠ 0 := norm_pos_iff.mp (by linarith)
    have hw_unit : w ∈ unitSphere 3 := normalizeVec_mem_unitSphere hpw_ne
    have hw_ne_p : w ≠ p := by
      intro h
      have hu0 : ⟪w, u⟫ = 0 := by rw [h, hpu]
      simp only [w, normalizeVec_eq_inv_norm_smul, real_inner_smul_left, inner_add_left,
        hpu, real_inner_self_eq_norm_sq, hu_unit, one_pow, mul_one, zero_add] at hu0
      have hinv_ne : ‖p + t • u‖⁻¹ ≠ 0 := inv_ne_zero (by linarith)
      exact absurd (mul_eq_zero.mp hu0) (by push Not; exact ⟨hinv_ne, ht_pos.ne'⟩)
    have hdist_le : dist p w ≤ 2 * t := by
      rw [dist_eq_norm]
      have hsub : p - w = (1 - ‖p + t • u‖⁻¹) • p - (‖p + t • u‖⁻¹ * t) • u := by
        simp only [w, normalizeVec_eq_inv_norm_smul, smul_add, smul_smul, sub_smul, one_smul]
        abel
      have h1 : ‖p + t • u‖ - 1 ≤ t := by
        nlinarith [norm_nonneg (p + t • u)]
      have h2 : 0 ≤ 1 - ‖p + t • u‖⁻¹ := by
        have : ‖p + t • u‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hnorm_ge
        linarith
      have h3 : 1 - ‖p + t • u‖⁻¹ ≤ t := by
        have hpos : 0 < ‖p + t • u‖ := by linarith
        rw [show (1 : ℝ) - ‖p + t • u‖⁻¹ = (‖p + t • u‖ - 1) / ‖p + t • u‖ by field_simp]
        exact (div_le_iff₀ hpos).mpr (by nlinarith)
      have h4 : ‖p + t • u‖⁻¹ * t ≤ t := by
        have : ‖p + t • u‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hnorm_ge
        nlinarith
      calc ‖p - w‖ ≤ ‖(1 - ‖p + t • u‖⁻¹) • p‖ + ‖(‖p + t • u‖⁻¹ * t) • u‖ := by
            rw [hsub]; exact norm_sub_le _ _
        _ = (1 - ‖p + t • u‖⁻¹) * 1 + (‖p + t • u‖⁻¹ * t) * 1 := by
            rw [norm_smul, norm_smul, hp_norm, hu_unit, Real.norm_of_nonneg h2,
              Real.norm_of_nonneg (by positivity)]
        _ ≤ 2 * t := by linarith
    have hw_U₂ : w ∈ U₂ := by
      rw [hU₂_eq]
      refine ⟨hball ?_, hw_unit⟩
      rw [Metric.mem_ball, dist_comm]
      have h2t_le : 2 * t ≤ r := by have := min_le_left (r / 2) (1 / 2); linarith
      have hr_lt : r < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      linarith
    have hw_V₂ : w ∈ V₂ := (Set.mem_insert_iff.mp hw_U₂).resolve_left hw_ne_p
    refine ⟨w, hw_V₂, ?_⟩
    have h2t_le : 2 * t ≤ r := by have := min_le_left (r / 2) (1 / 2); linarith
    have hr_lt : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    linarith
  have hU₂_conn : IsConnected U₂ :=
    hV₂_conn.subset_closure (Set.subset_insert p V₂) (Set.insert_subset hp_cl subset_closure)
  have hU₁_open : ∃ V₁' : Set Vec3, IsOpen V₁' ∧ U₁ = V₁' ∩ unitSphere 3 := by
    have hopen_src : IsOpen (φ ⁻¹' ins) :=
      (hΓ_C_J.isClosed.isOpen_filledHull_sdiff).preimage φ.continuous
    have hopen_S : IsOpen ((Subtype.val : ↥st.source → Metric.sphere (0 : Vec3) 1) ''
        (φ ⁻¹' ins)) :=
      st.open_source.isOpenMap_subtype_val _ hopen_src
    rw [isOpen_induced_iff] at hopen_S
    obtain ⟨V₁', hV₁'_open, hV₁'_eq⟩ := hopen_S
    refine ⟨V₁', hV₁'_open, ?_⟩
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hmem : z.1 ∈ (Subtype.val : Metric.sphere (0 : Vec3) 1 → Vec3) ⁻¹' V₁' := by
        rw [hV₁'_eq]; exact ⟨z, hz, rfl⟩
      exact ⟨hmem, hι_mem_S z⟩
    · rintro ⟨hxV, hxS⟩
      have hmem : (⟨x, hxS⟩ : Metric.sphere (0 : Vec3) 1) ∈
          (Subtype.val : ↥st.source → Metric.sphere (0 : Vec3) 1) ''
            (φ ⁻¹' ins) := by
        rw [← hV₁'_eq]; exact hxV
      obtain ⟨z, hz, hzx⟩ := hmem
      exact ⟨z, hz, congrArg Subtype.val hzx⟩
  exact ⟨U₁, U₂, hU₁_sub, hU₂_sub, hU₁_ne, hU₂_ne, hdisj, hunion, hU₁_conn, hU₂_conn,
    hU₁_open, hU₂_open⟩

/-! ### Lemma 9 (`lem:nocross`, `main.tex:993-1015`) -/

/-- **Lemma 9 (`lem:nocross`, `main.tex:993-1015`)**: Let `P ⊆ P'` be full-dimensional 3D convex
polytopes such that every facet of `P'` determines a facet of `P` with the same outward normal and
every vertex of the separator cycle `C` on `P'` is a vertex of `P`. Then for every edge `u w` of
`P` that is not an edge of `C` (with adjacent facet normals `m₁, m₂` of `P`), either the open dual
arc `openSlerpArc m₁ m₂` is completely disjoint from `Γ`, or the entire closed dual arc
`slerpArc m₁ m₂` coincides with a single arc `gammaArc C i` of `Γ` (so `s_P(e')` never crosses
`Γ`). -/
public theorem lem_nocross {P P' : Set Vec3} (hP : Cslib.Polyhedra.IsPolytope P)
    (hInt : (interior P).Nonempty) (C : SeparatorCycle P')
    (hSub : P ⊆ P')
    (hFacets : ∀ F' (hF' : IsFacet P' F'),
      IsFacet P (supportFace P (facetNormal C.isPolytope C.interior_nonempty hF')))
    (hVert : ∀ i : Fin C.len, IsVertex P (C.verts i))
    {u w : Vec3} (he' : IsEdge P u w)
    (hnot_cycle : ∀ i : Fin C.len, ({u, w} : Set Vec3) ≠ {C.verts i, C.verts (nextIdx C.len i)})
    {G₁ G₂ : Set Vec3} (hG₁ : IsFacet P G₁) (hG₂ : IsFacet P G₂) (hGne : G₁ ≠ G₂)
    (hsub1 : segment ℝ u w ⊆ G₁) (hsub2 : segment ℝ u w ⊆ G₂) :
    Disjoint (openSlerpArc (facetNormal hP hInt hG₁) (facetNormal hP hInt hG₂)) (gammaCurve C) ∨
      ∃ i : Fin C.len,
        slerpArc (facetNormal hP hInt hG₁) (facetNormal hP hInt hG₂) = gammaArc C i := by
  obtain ⟨F₁, F₂, hF₁, hF₂, hn_ne, hn_anti, hF1_sub, hF2_sub, hinter, _, hopen_sf, huniq_F⟩ :=
    isEdge_exists_two_facets hP hInt he'
  have hG₁_eq := huniq_F G₁ hG₁ hsub1
  have hG₂_eq := huniq_F G₂ hG₂ hsub2
  set m₁ := facetNormal hP hInt hG₁
  set m₂ := facetNormal hP hInt hG₂
  have hm_arc_eq : slerpArc m₁ m₂ =
      slerpArc (facetNormal hP hInt hF₁) (facetNormal hP hInt hF₂) := by
    rcases hG₁_eq with rfl | rfl <;> rcases hG₂_eq with rfl | rfl
    · exact absurd rfl hGne
    · rfl
    · exact slerpArc_symm _ _
    · exact absurd rfl hGne
  have hm_open_eq : openSlerpArc m₁ m₂ =
      openSlerpArc (facetNormal hP hInt hF₁) (facetNormal hP hInt hF₂) := by
    rcases hG₁_eq with rfl | rfl <;> rcases hG₂_eq with rfl | rfl
    · exact absurd rfl hGne
    · rfl
    · exact openSlerpArc_symm _ _
    · exact absurd rfl hGne
  have hm₁_unit : m₁ ∈ unitSphere 3 := facetNormal_mem_unitSphere hP hInt hG₁
  have hm₂_unit : m₂ ∈ unitSphere 3 := facetNormal_mem_unitSphere hP hInt hG₂
  have hopen_P : ∀ z ∈ openSlerpArc m₁ m₂, supportFace P z = segment ℝ u w := fun z hz ↦
    hopen_sf z (hm_open_eq ▸ hz)
  have hinter_P : sphericalImage P {u} ∩ sphericalImage P {w} = slerpArc m₁ m₂ :=
    hinter.trans hm_arc_eq.symm
  obtain ⟨_, huV, hwV, _⟩ := isEdge_iff.mp he'
  have hgv_not_open : ∀ k : Fin C.len, gammaVertex C k ∉ openSlerpArc m₁ m₂ := by
    intro k hk_open
    have hsf_k : supportFace P (gammaVertex C k) = segment ℝ u w := hopen_P _ hk_open
    rcases C.step_edge_or_diag k with hek | ⟨F', hdk⟩
    · have hvk_sf : C.verts k ∈ supportFace P (gammaVertex C k) := by
        have h' := isSupportNormal_iff.mp
          (mem_sphericalImage_singleton_iff.mp (gammaVertex_mem_sphericalImage_left C k))
        exact mem_supportFace_iff.mpr ⟨(hVert k).mem, fun y hy ↦ h'.2 y (hSub hy)⟩
      have hvnk_sf : C.verts (nextIdx C.len k) ∈ supportFace P (gammaVertex C k) := by
        have h' := isSupportNormal_iff.mp
          (mem_sphericalImage_singleton_iff.mp (gammaVertex_mem_sphericalImage_right C k))
        exact mem_supportFace_iff.mpr ⟨(hVert _).mem, fun y hy ↦ h'.2 y (hSub hy)⟩
      rw [hsf_k] at hvk_sf hvnk_sf
      have hvk_end := vertex_mem_segment_eq_endpoints huV.mem hwV.mem (hVert k) hvk_sf
      have hvnk_end := vertex_mem_segment_eq_endpoints huV.mem hwV.mem (hVert _) hvnk_sf
      have hkne : C.verts k ≠ C.verts (nextIdx C.len k) := fun h ↦
        nextIdx_ne_self (by have := C.three_le_len; omega) k (C.verts_injective h).symm
      apply hnot_cycle k
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hvk_end with h1 | h1 <;> rcases hvnk_end with h2 | h2
      · exact absurd (h1.trans h2.symm) hkne
      · rw [h1, h2]
      · rw [h1, h2]; exact or_comm
      · exact absurd (h1.trans h2.symm) hkne
    · rw [gammaVertex_eq_facetNormal_of_isFaceDiagonal C k hdk] at hsf_k
      have hF_P :
          IsFacet P (supportFace P (facetNormal C.isPolytope C.interior_nonempty hdk.isFacet)) :=
        hFacets F' hdk.isFacet
      have h2 := hF_P.finrank_eq_two
      rw [hsf_k] at h2
      have hle1 := finrank_vectorSpan_segment_le_one_sep u w
      omega
  by_cases hdisj : Disjoint (openSlerpArc m₁ m₂) (gammaCurve C)
  · exact Or.inl hdisj
  · right
    rw [Set.not_disjoint_iff] at hdisj
    obtain ⟨x, hx_open, hxΓ⟩ := hdisj
    obtain ⟨i, hxi⟩ := mem_gammaCurve_iff.mp hxΓ
    have hxi_s : x ∈ sphericalImage P' {C.verts i} := gammaArc_subset_vertex C i hxi
    have hvi_sf : C.verts i ∈ supportFace P x := by
      have h' := isSupportNormal_iff.mp (mem_sphericalImage_singleton_iff.mp hxi_s)
      exact mem_supportFace_iff.mpr ⟨(hVert i).mem, fun y hy ↦ h'.2 y (hSub hy)⟩
    rw [hopen_P x hx_open] at hvi_sf
    have hvi_end := vertex_mem_segment_eq_endpoints huV.mem hwV.mem (hVert i) hvi_sf
    have hx_gopen : x ∈ gammaOpenArc C i := by
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := mem_slerpArc_iff.mp (gammaArc_eq C i ▸ hxi)
      by_cases h0 : t = 0
      · exfalso; rw [h0, slerpPoint_zero (gammaVertex_mem_unitSphere C _)] at hx_open
        exact hgv_not_open (prevIdx C.len i) hx_open
      · by_cases h1 : t = 1
        · exfalso; rw [h1, slerpPoint_one (gammaVertex_mem_unitSphere C _)] at hx_open
          exact hgv_not_open i hx_open
        · exact gammaOpenArc_eq C i ▸ mem_openSlerpArc_iff.mpr
            ⟨t, ⟨lt_of_le_of_ne ht0 (Ne.symm h0), lt_of_le_of_ne ht1 h1⟩, rfl⟩
    have hpi_P' : gammaVertex C (prevIdx C.len i) ∈ sphericalImage P' {C.verts i} := by
      have := gammaVertex_mem_sphericalImage_right C (prevIdx C.len i)
      rwa [nextIdx_prevIdx] at this
    have hqi_P' : gammaVertex C i ∈ sphericalImage P' {C.verts i} :=
      gammaVertex_mem_sphericalImage_left C i
    have hpi_P : gammaVertex C (prevIdx C.len i) ∈ sphericalImage P {C.verts i} := by
      have h' := isSupportNormal_iff.mp (mem_sphericalImage_singleton_iff.mp hpi_P')
      exact mem_sphericalImage_singleton_iff.mpr
        (isSupportNormal_iff.mpr ⟨h'.1, fun y hy ↦ h'.2 y (hSub hy)⟩)
    have hqi_P : gammaVertex C i ∈ sphericalImage P {C.verts i} := by
      have h' := isSupportNormal_iff.mp (mem_sphericalImage_singleton_iff.mp hqi_P')
      exact mem_sphericalImage_singleton_iff.mpr
        (isSupportNormal_iff.mpr ⟨h'.1, fun y hy ↦ h'.2 y (hSub hy)⟩)
    have hboth_in : gammaVertex C (prevIdx C.len i) ∈ slerpArc m₁ m₂ ∧
        gammaVertex C i ∈ slerpArc m₁ m₂ := by
      have hx_s : x ∈ sphericalImage P {u} ∩ sphericalImage P {w} :=
        hinter_P.symm ▸ openSlerpArc_subset_slerpArc m₁ m₂ hx_open
      have hxu := (isSupportNormal_iff.mp (mem_sphericalImage_singleton_iff.mp hx_s.1)).2
      have hxw := (isSupportNormal_iff.mp (mem_sphericalImage_singleton_iff.mp hx_s.2)).2
      have hx_uw : ⟪x, w⟫ = ⟪x, u⟫ :=
        le_antisymm (hxu w hwV.mem) (hxw u huV.mem)
      rcases hvi_end with hvu | hvw
      · rw [hvu] at hpi_P hqi_P
        have ⟨h1, h2⟩ := endpoints_support_of_openSlerpArc_mem hpi_P hqi_P
          (gammaVertex_add_ne_zero C i) (gammaOpenArc_eq C i ▸ hx_gopen) hx_uw hwV.mem
        rw [← hinter_P]
        have hp' := isSupportNormal_iff.mp (mem_sphericalImage_singleton_iff.mp hpi_P)
        have hq' := isSupportNormal_iff.mp (mem_sphericalImage_singleton_iff.mp hqi_P)
        exact ⟨⟨hpi_P, mem_sphericalImage_singleton_iff.mpr
            (isSupportNormal_iff.mpr ⟨hp'.1, fun z hz ↦ (hp'.2 z hz).trans_eq h1.symm⟩)⟩,
          ⟨hqi_P, mem_sphericalImage_singleton_iff.mpr
            (isSupportNormal_iff.mpr ⟨hq'.1, fun z hz ↦ (hq'.2 z hz).trans_eq h2.symm⟩)⟩⟩
      · rw [hvw] at hpi_P hqi_P
        have ⟨h1, h2⟩ := endpoints_support_of_openSlerpArc_mem hpi_P hqi_P
          (gammaVertex_add_ne_zero C i) (gammaOpenArc_eq C i ▸ hx_gopen) hx_uw.symm huV.mem
        rw [← hinter_P]
        have hp' := isSupportNormal_iff.mp (mem_sphericalImage_singleton_iff.mp hpi_P)
        have hq' := isSupportNormal_iff.mp (mem_sphericalImage_singleton_iff.mp hqi_P)
        exact ⟨⟨mem_sphericalImage_singleton_iff.mpr
            (isSupportNormal_iff.mpr ⟨hp'.1, fun z hz ↦ (hp'.2 z hz).trans_eq h1.symm⟩), hpi_P⟩,
          ⟨mem_sphericalImage_singleton_iff.mpr
            (isSupportNormal_iff.mpr ⟨hq'.1, fun z hz ↦ (hq'.2 z hz).trans_eq h2.symm⟩), hqi_P⟩⟩
    have hmem_ends : ∀ k : Fin C.len, gammaVertex C k ∈ slerpArc m₁ m₂ →
        gammaVertex C k = m₁ ∨ gammaVertex C k = m₂ := by
      intro k hk
      obtain ⟨t, ⟨ht0, ht1⟩, ht_eq⟩ := mem_slerpArc_iff.mp hk
      by_cases h0 : t = 0
      · left; rw [← ht_eq, h0, slerpPoint_zero hm₁_unit]
      · by_cases h1 : t = 1
        · right; rw [← ht_eq, h1, slerpPoint_one hm₂_unit]
        · exfalso
          exact hgv_not_open k (mem_openSlerpArc_iff.mpr
            ⟨t, ⟨lt_of_le_of_ne ht0 (Ne.symm h0), lt_of_le_of_ne ht1 h1⟩, ht_eq⟩)
    have hp_end := hmem_ends _ hboth_in.1
    have hq_end := hmem_ends _ hboth_in.2
    have hpq_ne : gammaVertex C (prevIdx C.len i) ≠ gammaVertex C i := fun h ↦
      prevIdx_ne_self (by have := C.three_le_len; omega) i (gammaVertex_injective C h)
    refine ⟨i, ?_⟩
    rcases hp_end with hp1 | hp2 <;> rcases hq_end with hq1 | hq2
    · exact absurd (hp1.trans hq1.symm) hpq_ne
    · rw [gammaArc_eq, hp1, hq2]
    · rw [gammaArc_eq, hp2, hq1, slerpArc_symm]
    · exact absurd (hp2.trans hq2.symm) hpq_ne

/-- Corollary of **Lemma 9 (`lem:nocross`)**: if the two adjacent facet normals `m₁, m₂` of a
non-cycle edge of `P` both lie outside `Γ`, then the entire dual arc `slerpArc m₁ m₂` is disjoint
from `Γ`, so `m₁` and `m₂` lie in the same open region of `𝕊² \ Γ`. -/
public theorem lem_nocross_same_region {P P' : Set Vec3} (hP : Cslib.Polyhedra.IsPolytope P)
    (hInt : (interior P).Nonempty) (C : SeparatorCycle P')
    (hSub : P ⊆ P')
    (hFacets : ∀ F' (hF' : IsFacet P' F'),
      IsFacet P (supportFace P (facetNormal C.isPolytope C.interior_nonempty hF')))
    (hVert : ∀ i : Fin C.len, IsVertex P (C.verts i))
    {u w : Vec3} (he' : IsEdge P u w)
    (hnot_cycle : ∀ i : Fin C.len, ({u, w} : Set Vec3) ≠ {C.verts i, C.verts (nextIdx C.len i)})
    {G₁ G₂ : Set Vec3} (hG₁ : IsFacet P G₁) (hG₂ : IsFacet P G₂) (hGne : G₁ ≠ G₂)
    (hsub1 : segment ℝ u w ⊆ G₁) (hsub2 : segment ℝ u w ⊆ G₂)
    (hm₁_not : facetNormal hP hInt hG₁ ∉ gammaCurve C)
    (hm₂_not : facetNormal hP hInt hG₂ ∉ gammaCurve C)
    {U₁ U₂ : Set Vec3} (hU₁_open : ∃ V₁ : Set Vec3, IsOpen V₁ ∧ U₁ = V₁ ∩ unitSphere 3)
    (hU₂_open : ∃ V₂ : Set Vec3, IsOpen V₂ ∧ U₂ = V₂ ∩ unitSphere 3)
    (hdisjU : Disjoint U₁ U₂) (hunionU : U₁ ∪ U₂ = unitSphere 3 \ gammaCurve C) :
    (facetNormal hP hInt hG₁ ∈ U₁ ∧ facetNormal hP hInt hG₂ ∈ U₁) ∨
      (facetNormal hP hInt hG₁ ∈ U₂ ∧ facetNormal hP hInt hG₂ ∈ U₂) := by
  set m₁ := facetNormal hP hInt hG₁
  set m₂ := facetNormal hP hInt hG₂
  have hm₁_unit : m₁ ∈ unitSphere 3 := facetNormal_mem_unitSphere hP hInt hG₁
  have hm₂_unit : m₂ ∈ unitSphere 3 := facetNormal_mem_unitSphere hP hInt hG₂
  have hopen_disj : Disjoint (openSlerpArc m₁ m₂) (gammaCurve C) := by
    rcases lem_nocross hP hInt C hSub hFacets hVert he' hnot_cycle hG₁ hG₂ hGne hsub1 hsub2 with
      hd | ⟨i, hEq⟩
    · exact hd
    · exfalso
      apply hm₁_not
      rw [mem_gammaCurve_iff]
      refine ⟨i, ?_⟩
      rw [← hEq]
      exact mem_slerpArc_iff.mpr ⟨0, ⟨le_rfl, by norm_num⟩, slerpPoint_zero hm₁_unit⟩
  have harc_disj : Disjoint (slerpArc m₁ m₂) (gammaCurve C) := by
    rw [Set.disjoint_left]
    intro z hz hzΓ
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := mem_slerpArc_iff.mp hz
    by_cases h0 : t = 0
    · rw [h0, slerpPoint_zero hm₁_unit] at hzΓ; exact hm₁_not hzΓ
    · by_cases h1 : t = 1
      · rw [h1, slerpPoint_one hm₂_unit] at hzΓ; exact hm₂_not hzΓ
      · exact Set.disjoint_left.mp hopen_disj
          (mem_openSlerpArc_iff.mpr ⟨t, ⟨lt_of_le_of_ne ht0 (Ne.symm h0),
            lt_of_le_of_ne ht1 h1⟩, rfl⟩) hzΓ
  obtain ⟨F₁, F₂, hF₁, hF₂, _, hantiF, _, _, _, _, _, huniq_F⟩ :=
    isEdge_exists_two_facets hP hInt he'
  have hm_anti : m₁ + m₂ ≠ 0 := by
    rcases huniq_F G₁ hG₁ hsub1 with rfl | rfl <;> rcases huniq_F G₂ hG₂ hsub2 with rfl | rfl
    · exact absurd rfl hGne
    · exact hantiF
    · rwa [add_comm]
    · exact absurd rfl hGne
  have harc_conn : IsPreconnected (slerpArc m₁ m₂) := by
    have hslerp_eq : slerpArc m₁ m₂ = slerpPoint m₁ m₂ '' Set.Icc 0 1 := by
      ext z; exact mem_slerpArc_iff
    rw [hslerp_eq]
    exact (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image (slerpPoint m₁ m₂)
      (continuousOn_slerpPoint hm₁_unit hm₂_unit hm_anti)
  obtain ⟨V₁, hV₁, rfl⟩ := hU₁_open
  obtain ⟨V₂, hV₂, rfl⟩ := hU₂_open
  have harc_sub : slerpArc m₁ m₂ ⊆ V₁ ∪ V₂ := by
    intro z hz
    have hzS : z ∈ unitSphere 3 := slerpArc_subset_unitSphere hm₁_unit hm₂_unit hm_anti hz
    have hz_not : z ∉ gammaCurve C := Set.disjoint_left.mp harc_disj hz
    have hzU : z ∈ (V₁ ∩ unitSphere 3) ∪ (V₂ ∩ unitSphere 3) := hunionU.symm ▸ ⟨hzS, hz_not⟩
    rcases hzU with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have hm₁_arc : m₁ ∈ slerpArc m₁ m₂ :=
    mem_slerpArc_iff.mpr ⟨0, ⟨le_rfl, by norm_num⟩, slerpPoint_zero hm₁_unit⟩
  have hm₂_arc : m₂ ∈ slerpArc m₁ m₂ :=
    mem_slerpArc_iff.mpr ⟨1, ⟨by norm_num, le_rfl⟩, slerpPoint_one hm₂_unit⟩
  have h1_mem : m₁ ∈ (V₁ ∩ unitSphere 3) ∪ (V₂ ∩ unitSphere 3) :=
    hunionU.symm ▸ ⟨hm₁_unit, hm₁_not⟩
  have h2_mem : m₂ ∈ (V₁ ∩ unitSphere 3) ∪ (V₂ ∩ unitSphere 3) :=
    hunionU.symm ▸ ⟨hm₂_unit, hm₂_not⟩
  rcases h1_mem with hm₁1 | hm₁2 <;> rcases h2_mem with hm₂1 | hm₂2
  · exact Or.inl ⟨hm₁1, hm₂1⟩
  · exfalso
    obtain ⟨z, hz_arc, hz1, hz2⟩ := harc_conn V₁ V₂ hV₁ hV₂ harc_sub
      ⟨m₁, hm₁_arc, hm₁1.1⟩ ⟨m₂, hm₂_arc, hm₂2.1⟩
    have hzS := slerpArc_subset_unitSphere hm₁_unit hm₂_unit hm_anti hz_arc
    exact Set.disjoint_left.mp hdisjU ⟨hz1, hzS⟩ ⟨hz2, hzS⟩
  · exfalso
    obtain ⟨z, hz_arc, hz1, hz2⟩ := harc_conn V₁ V₂ hV₁ hV₂ harc_sub
      ⟨m₂, hm₂_arc, hm₂1.1⟩ ⟨m₁, hm₁_arc, hm₁2.1⟩
    have hzS := slerpArc_subset_unitSphere hm₁_unit hm₂_unit hm_anti hz_arc
    exact Set.disjoint_left.mp hdisjU ⟨hz1, hzS⟩ ⟨hz2, hzS⟩
  · exact Or.inr ⟨hm₁2, hm₂2⟩

/-! ### Non-vacuity witness on the 3D unit cube `[0, 1]³` -/

private lemma cube_vertex {c : Fin 3 → ℝ} (hc : ∀ i, c i = 0 ∨ c i = 1) :
    IsVertex (boundingBox ![1, 1, 1]) (!₂[c 0, c 1, c 2]) := by
  have hmem : !₂[c 0, c 1, c 2] ∈ boundingBox ![1, 1, 1] := by
    rw [mem_boundingBox_iff]
    intro i; rcases hc i with h | h <;> fin_cases i <;> (dsimp at h; simp [h])
  rw [isVertex_iff]
  refine ⟨hmem, fun x hx y hy hopen ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hopen
  rw [mem_boundingBox_iff] at hx hy
  ext i
  have hci : a * x i + b * y i = c i := by
    have := congrArg (fun v : Vec3 ↦ v i) hcomb
    fin_cases i <;> simpa using this
  have hxi := hx i
  have hyi := hy i
  rcases hc i with h | h <;> fin_cases i <;>
    (dsimp at h hci hxi hyi ⊢; rw [h] at hci ⊢; push_cast at hxi hyi; nlinarith)

private lemma cube_edge_of_two_coords {u v w : Vec3} {M : ℝ}
    (huv : u ≠ v) (hu : IsVertex (boundingBox ![1, 1, 1]) u)
    (hv : IsVertex (boundingBox ![1, 1, 1]) v)
    (hmax : ∀ x ∈ boundingBox ![1, 1, 1], ⟪w, x⟫ ≤ M)
    (heq_iff : ∀ x ∈ boundingBox ![1, 1, 1], ⟪w, x⟫ = M ↔ x ∈ segment ℝ u v) :
    IsEdge (boundingBox ![1, 1, 1]) u v := by
  rw [isEdge_iff]
  refine ⟨huv, hu, hv, ?_⟩
  have hsf : segment ℝ u v = supportFace (boundingBox ![1, 1, 1]) w := by
    ext x
    simp only [mem_supportFace_iff]
    constructor
    · intro hx
      have hxP : x ∈ boundingBox ![1, 1, 1] :=
        (boundingBox_isPolytope ![1, 1, 1]).convex.segment_subset hu.mem hv.mem hx
      have hxM : ⟪w, x⟫ = M := (heq_iff x hxP).mpr hx
      exact ⟨hxP, fun y hy ↦ (hmax y hy).trans_eq hxM.symm⟩
    · rintro ⟨hxP, hge⟩
      have huM : ⟪w, u⟫ = M := (heq_iff u hu.mem).mpr (left_mem_segment ℝ u v)
      exact (heq_iff x hxP).mp (le_antisymm (hmax x hxP) (huM ▸ hge u hu.mem))
  rw [hsf]
  exact supportFace_isPolytopeFace (boundingBox_isPolytope ![1, 1, 1]) w

/-- Non-vacuity witness for `SeparatorCycle`, `lem_regular`, and `gammaCurve_separates_sphere`:
the top-square 4-cycle on the 3D unit cube `[0, 1]³` (`boundingBox ![1, 1, 1]`) forms a valid
`SeparatorCycle`. -/
public theorem cube_separatorCycle_witness :
    Nonempty (SeparatorCycle (boundingBox ![1, 1, 1])) := by
  have hP := boundingBox_isPolytope ![1, 1, 1]
  have hInt : (interior (boundingBox ![1, 1, 1])).Nonempty := by
    refine ⟨!₂[(1 / 2 : ℝ), 1 / 2, 1 / 2],
      mem_interior.mpr ⟨Metric.ball !₂[1 / 2, 1 / 2, 1 / 2] (1 / 4),
        ?_, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [mem_boundingBox_iff]
    intro i
    have hcoord : |x i - (!₂[(1 / 2 : ℝ), 1 / 2, 1 / 2] : Vec3) i| ≤
        ‖x - !₂[(1 / 2 : ℝ), 1 / 2, 1 / 2]‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - !₂[(1 / 2 : ℝ), 1 / 2, 1 / 2]) i
    have hlt := hcoord.trans_lt hx
    fin_cases i <;>
      (dsimp at hlt ⊢; push_cast; constructor <;> linarith [(abs_lt.mp hlt).1, (abs_lt.mp hlt).2])
  let verts : Fin 4 → Vec3 := ![!₂[0, 0, 1], !₂[1, 0, 1], !₂[1, 1, 1], !₂[0, 1, 1]]
  have hv_vert : ∀ i : Fin 4, IsVertex (boundingBox ![1, 1, 1]) (verts i) := by
    intro i; fin_cases i
    · exact cube_vertex (c := ![0, 0, 1]) (fun j ↦ by fin_cases j <;> simp)
    · exact cube_vertex (c := ![1, 0, 1]) (fun j ↦ by fin_cases j <;> simp)
    · exact cube_vertex (c := ![1, 1, 1]) (fun j ↦ by fin_cases j <;> simp)
    · exact cube_vertex (c := ![0, 1, 1]) (fun j ↦ by fin_cases j <;> simp)
  have hv_inj : Function.Injective verts := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      have h0 := congrArg (fun v : Vec3 ↦ v 0) hij
      have h1 := congrArg (fun v : Vec3 ↦ v 1) hij
      dsimp [verts] at h0 h1
      linarith
  have hsteps : ∀ i : Fin 4, IsEdge (boundingBox ![1, 1, 1]) (verts i) (verts (nextIdx 4 i)) := by
    intro i; fin_cases i
    · change IsEdge (boundingBox ![1, 1, 1]) (verts 0) (verts 1)
      refine cube_edge_of_two_coords (w := !₂[0, -1, 1]) (M := 1)
        (fun h ↦ by have := congrArg (fun v : Vec3 ↦ v 0) h; norm_num [verts] at this)
        (hv_vert 0) (hv_vert 1) ?_ ?_
      · intro x hx
        rw [mem_boundingBox_iff] at hx
        have h1 := hx 1; have h2 := hx 2
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        dsimp at h1 h2 ⊢; simp only [conj_trivial, Nat.cast_one] at h1 h2 ⊢
        linarith
      · intro x hx
        rw [mem_boundingBox_iff] at hx
        have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        dsimp at h0 h1 h2 ⊢
        simp only [conj_trivial, Nat.cast_one] at h0 h1 h2 ⊢
        constructor
        · intro heq
          refine ⟨1 - x 0, x 0, by linarith, h0.1, by ring, ?_⟩
          ext j; fin_cases j <;> simp [verts] <;> linarith
        · rintro ⟨a, b, _, _, hab, hcomb⟩
          have c1 := congrArg (fun v : Vec3 ↦ v 1) hcomb
          have c2 := congrArg (fun v : Vec3 ↦ v 2) hcomb
          simp [verts] at c1 c2; linarith
    · change IsEdge (boundingBox ![1, 1, 1]) (verts 1) (verts 2)
      refine cube_edge_of_two_coords (w := !₂[1, 0, 1]) (M := 2)
        (fun h ↦ by have := congrArg (fun v : Vec3 ↦ v 1) h; norm_num [verts] at this)
        (hv_vert 1) (hv_vert 2) ?_ ?_
      · intro x hx
        rw [mem_boundingBox_iff] at hx
        have h0 := hx 0; have h2 := hx 2
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        dsimp at h0 h2 ⊢; simp only [conj_trivial, Nat.cast_one] at h0 h2 ⊢
        linarith
      · intro x hx
        rw [mem_boundingBox_iff] at hx
        have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        dsimp at h0 h1 h2 ⊢
        simp only [conj_trivial, Nat.cast_one] at h0 h1 h2 ⊢
        constructor
        · intro heq
          refine ⟨1 - x 1, x 1, by linarith, h1.1, by ring, ?_⟩
          ext j; fin_cases j <;> simp [verts] <;> linarith
        · rintro ⟨a, b, _, _, hab, hcomb⟩
          have c0 := congrArg (fun v : Vec3 ↦ v 0) hcomb
          have c2 := congrArg (fun v : Vec3 ↦ v 2) hcomb
          simp [verts] at c0 c2; linarith
    · change IsEdge (boundingBox ![1, 1, 1]) (verts 2) (verts 3)
      refine cube_edge_of_two_coords (w := !₂[0, 1, 1]) (M := 2)
        (fun h ↦ by have := congrArg (fun v : Vec3 ↦ v 0) h; norm_num [verts] at this)
        (hv_vert 2) (hv_vert 3) ?_ ?_
      · intro x hx
        rw [mem_boundingBox_iff] at hx
        have h1 := hx 1; have h2 := hx 2
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        dsimp at h1 h2 ⊢; simp only [conj_trivial, Nat.cast_one] at h1 h2 ⊢
        linarith
      · intro x hx
        rw [mem_boundingBox_iff] at hx
        have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        dsimp at h0 h1 h2 ⊢
        simp only [conj_trivial, Nat.cast_one] at h0 h1 h2 ⊢
        constructor
        · intro heq
          refine ⟨x 0, 1 - x 0, h0.1, by linarith, by ring, ?_⟩
          ext j; fin_cases j <;> simp [verts] <;> linarith
        · rintro ⟨a, b, _, _, hab, hcomb⟩
          have c1 := congrArg (fun v : Vec3 ↦ v 1) hcomb
          have c2 := congrArg (fun v : Vec3 ↦ v 2) hcomb
          simp [verts] at c1 c2; linarith
    · change IsEdge (boundingBox ![1, 1, 1]) (verts 3) (verts 0)
      refine cube_edge_of_two_coords (w := !₂[-1, 0, 1]) (M := 1)
        (fun h ↦ by have := congrArg (fun v : Vec3 ↦ v 1) h; norm_num [verts] at this)
        (hv_vert 3) (hv_vert 0) ?_ ?_
      · intro x hx
        rw [mem_boundingBox_iff] at hx
        have h0 := hx 0; have h2 := hx 2
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        dsimp at h0 h2 ⊢; simp only [conj_trivial, Nat.cast_one] at h0 h2 ⊢
        linarith
      · intro x hx
        rw [mem_boundingBox_iff] at hx
        have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        dsimp at h0 h1 h2 ⊢
        simp only [conj_trivial, Nat.cast_one] at h0 h1 h2 ⊢
        constructor
        · intro heq
          refine ⟨x 1, 1 - x 1, h1.1, by linarith, by ring, ?_⟩
          ext j; fin_cases j <;> simp [verts] <;> linarith
        · rintro ⟨a, b, _, _, hab, hcomb⟩
          have c0 := congrArg (fun v : Vec3 ↦ v 0) hcomb
          have c2 := congrArg (fun v : Vec3 ↦ v 2) hcomb
          simp [verts] at c0 c2; linarith
  exact ⟨{
    isPolytope := hP
    interior_nonempty := hInt
    len := 4
    three_le_len := by omega
    verts := verts
    isVertex := hv_vert
    verts_injective := hv_inj
    step_edge_or_diag := fun i ↦ Or.inl (hsteps i)
    at_most_one_diag_per_facet := fun i _ _ hdi _ ↦
      absurd (hsteps i) (isFaceDiagonal_iff.mp hdi).2.2.2.2.2.2
  }⟩

end Papers.arxiv_2607_09327
