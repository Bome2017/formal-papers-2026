module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaim Goodman-Strauss, Eugene Sargent, "The
   {\em 4DLO} and other tubing models of $S^3$ symmetry", arXiv:2602.06095 (v2),
   https://arxiv.org/abs/2602.06095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06095.RegularPolytopeDuality

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polar Self-Duality of the 24-Cell and Polar Duality of the 16-Cell and Tesseract

This module builds on `Papers.«arxiv-2602.06095».RegularPolytopeDuality` to formalize the
combinatorial self-duality of `polytope24` (`combinatoriallyEquivalent_oneSidedPolar_polytope24`)
and the reciprocal one-sided polar duality between `polytope16Cell` and `polytopeTesseract`
(`oneSidedPolar_polytope16Cell`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.06095».combinatoriallyEquivalent_oneSidedPolar_polytope24`: combinatorial
  isomorphism of `polytope24` with its one-sided polar $\mathrm{polytope24}^\circ$ and with
  `polytope24Dual`.
* `Papers.«arxiv-2602.06095».oneSidedPolar_polytope16Cell`: explicit polar dualities
  $\mathrm{polytope16Cell}^\circ = 2\,\mathrm{polytopeTesseract}$ and
  $\mathrm{polytopeTesseract}^\circ = 2\,\mathrm{polytope16Cell}$.

## Source correspondence

* `4DLO_bridges.tex`, lines 105–120 and 185–190 in
  `arXiv:2602.06095v1`.

-/

public section

open Set Finset
open scoped Quaternion InnerProductSpace Pointwise

namespace Papers.arxiv_2602_06095

/-- **Polar self-duality of the 24-cell**: `polytope24` is combinatorially equivalent to its own
one-sided polar `polytope24°` (equivalently to `polytope24Dual`, with the polar `polytope24°`
realizing `√2 • polytope24Dual`). -/
theorem combinatoriallyEquivalent_oneSidedPolar_polytope24 :
    Convex.CombinatoriallyEquivalent polytope24 (InnerProductSpace.oneSidedPolar polytope24) ∧
      Convex.CombinatoriallyEquivalent polytope24 polytope24Dual := by
  let L := quatLeftMulIsometry dualShift norm_dualShift
  have himg_v24 : (L : ℍ → ℍ) '' (v24 : Set ℍ) = (v24Dual : Set ℍ) := by
    ext y; simp only [Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [L, quatLeftMulIsometry_apply]
      exact mul_mem_v24Dual_of_v24Dual_v24 dualShift_mem_v24Dual hx
    · intro hy; refine ⟨star dualShift * y, mul_mem_v24_of_v24Dual
        (star_mem_v24Dual_iff.mpr dualShift_mem_v24Dual) hy, ?_⟩
      simp only [L, quatLeftMulIsometry_apply]
      rw [← mul_assoc, Quaternion.self_mul_star, normSq_dualShift, Quaternion.coe_one, one_mul]
  have himg_P : (L : ℍ → ℍ) '' polytope24 = polytope24Dual := by
    rw [polytope24_def, polytope24Dual_def, ← himg_v24]
    exact L.toLinearEquiv.toAffineEquiv.toAffineMap.image_convexHull _
  have comb_of_clm : ∀ (M : ℍ ≃L[ℝ] ℍ) (P Q : Set ℍ), (M : ℍ → ℍ) '' P = Q →
      Convex.CombinatoriallyEquivalent P Q := by
    intro M P Q hMPQ
    have hface : ∀ F : Set ℍ, Convex.IsFace P F → Convex.IsFace Q ((M : ℍ → ℍ) '' F) := by
      intro F hF hne
      have hne' : F.Nonempty := by obtain ⟨y, x, hx, _⟩ := hne; exact ⟨x, hx⟩
      obtain ⟨l, hl⟩ := hF hne'
      refine ⟨l.comp M.symm.toContinuousLinearMap, ?_⟩
      ext y; simp only [Set.mem_image, Set.mem_ofPred, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx' : x ∈ P ∧ ∀ z ∈ P, l z ≤ l x := by rwa [hl] at hx
        refine ⟨hMPQ ▸ Set.mem_image_of_mem M hx'.1, fun w hw ↦ ?_⟩
        rw [← hMPQ] at hw; obtain ⟨z, hz, rfl⟩ := hw; simpa using hx'.2 z hz
      · rintro ⟨hy, hmax⟩
        refine ⟨M.symm y, ?_, M.apply_symm_apply y⟩
        rw [hl]
        have hy' : M.symm y ∈ P := by
          rw [← hMPQ] at hy; obtain ⟨z, hz, hzy⟩ := hy; rwa [← hzy, M.symm_apply_apply]
        refine ⟨hy', fun z hz ↦ ?_⟩
        simpa using hmax (M z) (hMPQ ▸ Set.mem_image_of_mem M hz)
    have hface_symm : ∀ G : Set ℍ, Convex.IsFace Q G → Convex.IsFace P ((M.symm : ℍ → ℍ) '' G) := by
      intro G hG hne
      have hne' : G.Nonempty := by obtain ⟨y, x, hx, _⟩ := hne; exact ⟨x, hx⟩
      obtain ⟨l, hl⟩ := hG hne'
      refine ⟨l.comp M.toContinuousLinearMap, ?_⟩
      ext x; simp only [Set.mem_image, Set.mem_ofPred, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe]
      have hMQP : (M.symm : ℍ → ℍ) '' Q = P := by rw [← hMPQ, Set.image_image]; ext z; simp
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' : y ∈ Q ∧ ∀ z ∈ Q, l z ≤ l y := by rwa [hl] at hy
        refine ⟨hMQP ▸ Set.mem_image_of_mem M.symm hy'.1, fun w hw ↦ ?_⟩
        simpa using hy'.2 (M w) (hMPQ ▸ Set.mem_image_of_mem M hw)
      · rintro ⟨hx, hmax⟩
        refine ⟨M x, ?_, M.symm_apply_apply x⟩
        rw [hl]; refine ⟨hMPQ ▸ Set.mem_image_of_mem M hx, fun z hz ↦ ?_⟩
        simpa using hmax (M.symm z) (hMQP ▸ Set.mem_image_of_mem M.symm hz)
    refine ⟨{
      toFun := fun F ↦ ⟨(M : ℍ → ℍ) '' F.1, hface F.1 F.2⟩
      invFun := fun G ↦ ⟨(M.symm : ℍ → ℍ) '' G.1, hface_symm G.1 G.2⟩
      left_inv := fun F ↦ Subtype.ext (by dsimp; rw [Set.image_image]; ext x; simp)
      right_inv := fun G ↦ Subtype.ext (by dsimp; rw [Set.image_image]; ext x; simp)
      map_rel_iff' := fun {F₁ F₂} ↦ by
        change ((M : ℍ → ℍ) '' F₁.1) ⊆ ((M : ℍ → ℍ) '' F₂.1) ↔ F₁.1 ⊆ F₂.1
        exact ⟨fun h x hx ↦ by
          obtain ⟨y, hy, hyx⟩ := h (Set.mem_image_of_mem M hx)
          exact (M.injective hyx) ▸ hy, Set.image_mono⟩
    }⟩
  have h24_dual : Convex.CombinatoriallyEquivalent polytope24 polytope24Dual :=
    comb_of_clm L.toContinuousLinearEquiv polytope24 polytope24Dual himg_P
  let S_clm : ℍ ≃L[ℝ] ℍ :=
    { toLinearEquiv :=
        { toFun := fun x ↦ Real.sqrt 2 • x
          invFun := fun x ↦ (Real.sqrt 2)⁻¹ • x
          map_add' := fun x y ↦ smul_add _ x y
          map_smul' := fun r x ↦ (smul_comm r (Real.sqrt 2) x).symm
          left_inv := fun x ↦ by dsimp; rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
          right_inv := fun x ↦ by dsimp; rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul] }
      continuous_toFun := continuous_const_smul (Real.sqrt 2)
      continuous_invFun := continuous_const_smul (Real.sqrt 2)⁻¹ }
  have himg_pol :
      (S_clm : ℍ → ℍ) '' polytope24Dual = InnerProductSpace.oneSidedPolar polytope24 := by
    rw [oneSidedPolar_polytope24]; ext y
    simp only [Set.mem_image, Set.mem_smul_set]; rfl
  exact ⟨h24_dual.trans (comb_of_clm S_clm _ _ himg_pol), h24_dual⟩

/-- **Explicit one-sided polar of the 16-cell and tesseract**:
`polytope16Cell° = 2 • polytopeTesseract` and `polytopeTesseract° = 2 • polytope16Cell`. -/
theorem oneSidedPolar_polytope16Cell :
    InnerProductSpace.oneSidedPolar polytope16Cell = (2 : ℝ) • polytopeTesseract ∧
      InnerProductSpace.oneSidedPolar polytopeTesseract = (2 : ℝ) • polytope16Cell := by
  have hpol16 : InnerProductSpace.oneSidedPolar polytope16Cell = (2 : ℝ) • polytopeTesseract := by
    refine dualFace_of_polytope_smul (by norm_num : (0 : ℝ) < 2) fun y ↦ ?_
    rw [polytope16Cell_def, polytopeTesseract_def, InnerProductSpace.oneSidedPolar_convexHull]
    constructor
    · intro hy
      rw [InnerProductSpace.mem_oneSidedPolar] at hy
      by_contra hnot
      have hcl : IsClosed (convexHull ℝ (v16 : Set ℍ)) := v16.finite_toSet.isClosed_convexHull ℝ
      obtain ⟨f, u, hsep, hfu⟩ :=
        geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcl hnot
      let w : ℍ := (InnerProductSpace.toDual ℝ ℍ).symm (-f)
      have hw : ∀ z : ℍ, (-f) z = ⟪w, z⟫_ℝ := fun _ ↦ InnerProductSpace.toDual_symm_apply.symm
      have hsep' : ∀ q ∈ v16, ⟪w, q⟫_ℝ < -u := fun q hq ↦ by
        rw [← hw]; exact neg_lt_neg (hfu q (subset_convexHull ℝ _ hq))
      have hfu' : -u < ⟪w, (2 : ℝ)⁻¹ • y⟫_ℝ := by rw [← hw]; exact neg_lt_neg hsep
      let sgnC (i : Fin 4) : ℝ := if 0 ≤ coord4 w i then 1 else -1
      let absC (i : Fin 4) : ℝ := |coord4 w i|
      have hsgnC (i : Fin 4) : sgnC i = 1 ∨ sgnC i = -1 := by dsimp [sgnC]; split_ifs <;> simp
      have hmulC (i : Fin 4) : sgnC i * absC i = coord4 w i := by
        dsimp [sgnC, absC]; split_ifs with h
        · simp [abs_of_nonneg h]
        · simp [abs_of_neg (not_le.mp h)]
      let q₀ : ℍ := (1 / 2 : ℝ) • (∑ i : Fin 4, sgnC i • quatBasis i)
      have hq₀ : q₀ ∈ v16 := by
        have := mem_v16_of_perm_signs (Equiv.refl (Fin 4)) (sgnC 0) (sgnC 1) (sgnC 2) (sgnC 3)
          (hsgnC 0) (hsgnC 1) (hsgnC 2) (hsgnC 3)
        simpa [q₀, Fin.sum_univ_four, add_assoc] using this
      have hsi (i : Fin 4) : sgnC i * ⟪w, quatBasis i⟫_ℝ = absC i := by
        rw [inner_quatBasis_right', ← hmulC i, ← mul_assoc]
        rcases hsgnC i with h | h <;> simp [h]
      have hq₀_val : ⟪w, q₀⟫_ℝ = (1 / 2) * ∑ i : Fin 4, absC i := by
        simp only [q₀, real_inner_smul_right, inner_sum, hsi]
      have hu_gt : (1 / 2) * ∑ i : Fin 4, absC i < -u := hq₀_val ▸ hsep' q₀ hq₀
      have hwy_le : ⟪w, y⟫_ℝ ≤ ∑ i : Fin 4, absC i := by
        have hw_sum : w = ∑ i : Fin 4, absC i • (sgnC i • quatBasis i) := by
          nth_rw 1 [quat_eq_sum_quatBasis w]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, mul_comm, hmulC]
        conv_lhs => rw [hw_sum]
        rw [sum_inner]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [real_inner_smul_left]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (hy (sgnC i • quatBasis i) (mem_v8_of_sign_basis _ (hsgnC i) i))
      rw [real_inner_smul_right] at hfu'
      linarith
    · intro hy
      rw [InnerProductSpace.mem_oneSidedPolar]
      intro v hv
      have hbound : ∀ z ∈ convexHull ℝ (v16 : Set ℍ), ⟪v, z⟫_ℝ ≤ 1 / 2 := by
        refine convexHull_min (fun q hq ↦ ?_)
          (convex_halfSpace_le (innerSL ℝ v).toLinearMap.isLinear _)
        have hq' := (mem_v16_iff q).mp hq
        rcases (mem_v8_iff v).mp hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rcases hq'.1 with h | h <;> simp [Quaternion.inner_def, h]; norm_num
        · rcases hq'.1 with h | h <;> simp [Quaternion.inner_def, h]; norm_num
        · rcases hq'.2.1 with h | h <;> simp [Quaternion.inner_def, qi_def, h]; norm_num
        · rcases hq'.2.1 with h | h <;> simp [Quaternion.inner_def, qi_def, h]; norm_num
        · rcases hq'.2.2.1 with h | h <;> simp [Quaternion.inner_def, qj_def, h]; norm_num
        · rcases hq'.2.2.1 with h | h <;> simp [Quaternion.inner_def, qj_def, h]; norm_num
        · rcases hq'.2.2.2 with h | h <;> simp [Quaternion.inner_def, qk_def, h]; norm_num
        · rcases hq'.2.2.2 with h | h <;> simp [Quaternion.inner_def, qk_def, h]; norm_num
      have hle := hbound _ hy
      rw [real_inner_smul_right] at hle
      linarith
  refine ⟨hpol16, ?_⟩
  have hbidual := Convex.oneSidedPolar_oneSidedPolar_of_polytope_centroid
    isPolytope_polytope16Cell hasCentroidAtOrigin_polytope16Cell
  have hsmul : InnerProductSpace.oneSidedPolar ((2 : ℝ) • polytopeTesseract) =
      (2 : ℝ)⁻¹ • InnerProductSpace.oneSidedPolar polytopeTesseract := by
    ext x
    rw [InnerProductSpace.mem_oneSidedPolar]
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (2 : ℝ)⁻¹ ≠ 0),
      InnerProductSpace.mem_oneSidedPolar]
    constructor
    · intro hx d hd
      have h1 := hx ((2 : ℝ) • d) (Set.smul_mem_smul_set hd)
      rw [real_inner_smul_left] at h1; rw [real_inner_smul_right, inv_inv]; linarith
    · intro hx d hd
      rcases Set.mem_smul_set.mp hd with ⟨d', hd', rfl⟩
      have h1 := hx d' hd'
      rw [real_inner_smul_right, inv_inv] at h1; rw [real_inner_smul_left]; linarith
  have heq : (2 : ℝ)⁻¹ • InnerProductSpace.oneSidedPolar polytopeTesseract = polytope16Cell := by
    rw [← hsmul, ← hpol16, hbidual]
  calc InnerProductSpace.oneSidedPolar polytopeTesseract
      = (2 : ℝ) • ((2 : ℝ)⁻¹ • InnerProductSpace.oneSidedPolar polytopeTesseract) := by
          rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
    _ = (2 : ℝ) • polytope16Cell := by rw [heq]

end Papers.arxiv_2602_06095
