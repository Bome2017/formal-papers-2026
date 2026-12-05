module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaim Goodman-Strauss, Eugene Sargent, "The
   {\\em 4DLO} and other tubing models of $S^3$ symmetry", arXiv:2602.06095 (v2),
   https://arxiv.org/abs/2602.06095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06095.RegularPolytope

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exposed Face Classification of the 24-Cell

This module formalizes the complete classification of exposed faces of the 24-cell (`polytope24`)
and its one-sided polar membership characterizations in $\mathbb{H}$ under standard Lean axioms,
building on `Papers.«arxiv-2602.06095».RegularPolytope`.

## Main declarations

* `Papers.«arxiv-2602.06095».mem_oneSidedPolar_polytope24_iff`,
  `Papers.«arxiv-2602.06095».mem_oneSidedPolar_polytope24Dual_iff`: explicit membership
  characterizations of the one-sided polars of `polytope24` and `polytope24Dual`.
* `Papers.«arxiv-2602.06095».isFace_polytope24_iff`: complete classification of exposed faces of
  `polytope24` into `∅`, vertices, edges, equilateral triangles, octahedral 3-cells, and
  `polytope24`.

## Source correspondence

* `4DLO_bridges.tex`, lines 105–120 and 185–190 in
  `arXiv:2602.06095v2`.

-/

public section

open Set Finset
open scoped Quaternion InnerProductSpace Pointwise

namespace Papers.arxiv_2602_06095

/-! ### Exposed Face Classification, Flag-Transitive Regularity, and Polar Self-Duality -/

/-- Auxiliary coordinate helper for polytope polar duality. -/
theorem dualFace_of_polytope_smul {P Q : Set ℍ} {r : ℝ} (hr : 0 < r)
    (hQ : ∀ y : ℍ, y ∈ InnerProductSpace.oneSidedPolar P ↔ r⁻¹ • y ∈ Q) :
    InnerProductSpace.oneSidedPolar P = r • Q := by
  ext y; rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', hQ]

/-- Auxiliary coordinate definition for polytope polar duality. -/
def coord4 (w : ℍ) : Fin 4 → ℝ := ![w.re, w.imI, w.imJ, w.imK]

/-- Auxiliary coordinate definition for polytope polar duality. -/
def absCoord (w : ℍ) : Fin 4 → ℝ := fun i ↦ |coord4 w i|

/-- Auxiliary coordinate definition for polytope polar duality. -/
noncomputable def signCoord (w : ℍ) : Fin 4 → ℝ :=
  fun i ↦ if 0 ≤ coord4 w i then 1 else -1

/-- Auxiliary coordinate helper for polytope polar duality. -/
theorem signCoord_cases (w : ℍ) (i : Fin 4) : signCoord w i = 1 ∨ signCoord w i = -1 := by
  dsimp [signCoord]; split_ifs <;> simp

/-- Auxiliary coordinate helper for polytope polar duality. -/
theorem mul_abs_signCoord (w : ℍ) (i : Fin 4) :
    signCoord w i * absCoord w i = coord4 w i := by
  dsimp [signCoord, absCoord]; split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (not_le.mp h)]

/-- Auxiliary coordinate helper for polytope polar duality. -/
theorem quat_eq_sum_quatBasis (q : ℍ) : q = ∑ i : Fin 4, coord4 q i • quatBasis i := by
  rw [Fin.sum_univ_four]
  ext <;> simp [coord4, qi_def, qj_def, qk_def]

/-- Auxiliary coordinate helper for polytope polar duality. -/
theorem inner_quatBasis_right' (w : ℍ) (a : Fin 4) : ⟪w, quatBasis a⟫_ℝ = coord4 w a := by
  fin_cases a <;> simp [coord4, Quaternion.inner_def]

private lemma exists_sort_fin4 (f : Fin 4 → ℝ) :
    ∃ π : Equiv.Perm (Fin 4),
      f (π 3) ≤ f (π 2) ∧ f (π 2) ≤ f (π 1) ∧ f (π 1) ≤ f (π 0) := by
  classical
  obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  let S1 : Finset (Fin 4) := Finset.univ.erase i0
  have hS1 : S1.Nonempty := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; decide)
  obtain ⟨i1, hi1_mem, hi1⟩ := Finset.exists_max_image S1 f hS1
  let S2 : Finset (Fin 4) := S1.erase i1
  have hS2 : S2.Nonempty := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hi1_mem, Finset.card_erase_of_mem (Finset.mem_univ _)]; decide)
  obtain ⟨i2, hi2_mem, hi2⟩ := Finset.exists_max_image S2 f hS2
  let S3 : Finset (Fin 4) := S2.erase i2
  have hS3 : S3.card = 1 := by
    rw [Finset.card_erase_of_mem hi2_mem, Finset.card_erase_of_mem hi1_mem,
      Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
  obtain ⟨i3, hi3_eq⟩ := Finset.card_eq_one.mp hS3
  have hi3_mem : i3 ∈ S3 := hi3_eq ▸ Finset.mem_singleton_self i3
  have h01 : i0 ≠ i1 := (Finset.mem_erase.mp hi1_mem).1.symm
  have h02 : i0 ≠ i2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi2_mem).2).1.symm
  have h12 : i1 ≠ i2 := (Finset.mem_erase.mp hi2_mem).1.symm
  have h03 : i0 ≠ i3 :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi3_mem).2).2).1.symm
  have h13 : i1 ≠ i3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi3_mem).2).1.symm
  have h23 : i2 ≠ i3 := (Finset.mem_erase.mp hi3_mem).1.symm
  let g : Fin 4 → Fin 4 := ![i0, i1, i2, i3]
  have hginj : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b
    exacts [rfl, False.elim (h01 hab), False.elim (h02 hab), False.elim (h03 hab),
      False.elim (h01.symm hab), rfl, False.elim (h12 hab), False.elim (h13 hab),
      False.elim (h02.symm hab), False.elim (h12.symm hab), rfl, False.elim (h23 hab),
      False.elim (h03.symm hab), False.elim (h13.symm hab), False.elim (h23.symm hab), rfl]
  let π : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, rfl⟩)
  have hpi (k : Fin 4) : π k = g k := Equiv.ofBijective_apply g _ k
  refine ⟨π, ?_, ?_, ?_⟩
  · rw [hpi 3, hpi 2]; exact hi2 i3 (Finset.mem_erase.mp hi3_mem).2
  · rw [hpi 2, hpi 1]; exact hi1 i2 (Finset.mem_erase.mp hi2_mem).2
  · rw [hpi 1, hpi 0]; exact hi0 i1 (Finset.mem_univ i1)

/-- Auxiliary coordinate helper for polytope polar duality. -/
theorem mem_v16_of_perm_signs (π : Equiv.Perm (Fin 4)) (s0 s1 s2 s3 : ℝ)
    (h0 : s0 = 1 ∨ s0 = -1) (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1)
    (h3 : s3 = 1 ∨ s3 = -1) :
    (1 / 2 : ℝ) • (s0 • quatBasis (π 0) + s1 • quatBasis (π 1) +
      s2 • quatBasis (π 2) + s3 • quatBasis (π 3)) ∈ v16 := by
  let g : Fin 4 → ℝ := fun a ↦ (1 / 2) * ![s0, s1, s2, s3] (π.symm a)
  have hsum : (1 / 2 : ℝ) • (s0 • quatBasis (π 0) + s1 • quatBasis (π 1) +
      s2 • quatBasis (π 2) + s3 • quatBasis (π 3)) = ∑ a : Fin 4, g a • quatBasis a := by
    rw [← Equiv.sum_comp π (fun a ↦ g a • quatBasis a), Fin.sum_univ_four]
    simp [g, smul_add, smul_smul]
  have hcoord (a : Fin 4) : g a = 1 / 2 ∨ g a = -1 / 2 := by
    cases hsym : π.symm a using Fin.cases with
    | zero => rcases h0 with rfl | rfl <;> simp [g, hsym]; norm_num
    | succ i =>
      cases i using Fin.cases with
      | zero => rcases h1 with rfl | rfl <;> simp [g, hsym]; norm_num
      | succ j =>
        cases j using Fin.cases with
        | zero => rcases h2 with rfl | rfl <;> simp [g, hsym]; norm_num
        | succ k =>
          have hk0 : k = 0 := Fin.eq_zero k
          rcases h3 with rfl | rfl <;> simp [g, hsym, hk0]; norm_num
  have hre : (∑ a : Fin 4, g a • quatBasis a).re = g 0 := by
    rw [Fin.sum_univ_four]; simp [qi_def, qj_def, qk_def]
  have hi_eq : (∑ a : Fin 4, g a • quatBasis a).imI = g 1 := by
    rw [Fin.sum_univ_four]; simp [qi_def, qj_def, qk_def]
  have hj_eq : (∑ a : Fin 4, g a • quatBasis a).imJ = g 2 := by
    rw [Fin.sum_univ_four]; simp [qi_def, qj_def, qk_def]
  have hk_eq : (∑ a : Fin 4, g a • quatBasis a).imK = g 3 := by
    rw [Fin.sum_univ_four]; simp [qi_def, qj_def, qk_def]
  rw [hsum, mem_v16_iff, hre, hi_eq, hj_eq, hk_eq]
  exact ⟨hcoord 0, hcoord 1, hcoord 2, hcoord 3⟩

/-- Auxiliary coordinate helper for polytope polar duality. -/
theorem mem_v8_of_sign_basis (s : ℝ) (hs : s = 1 ∨ s = -1) (a : Fin 4) :
    s • quatBasis a ∈ v8 := by
  rcases hs with rfl | rfl
  · simpa using quatBasis_mem_v8 a
  · simpa using neg_quatBasis_mem_v8 a

/-- Auxiliary face/polar characterization for `polytope24`. -/
theorem mem_oneSidedPolar_polytope24_iff {y : ℍ} :
    y ∈ InnerProductSpace.oneSidedPolar polytope24 ↔
      (1 / Real.sqrt 2) • y ∈ polytope24Dual := by
  have hr : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [polytope24_def, polytope24Dual_def, InnerProductSpace.oneSidedPolar_convexHull]
  constructor
  · intro hy
    rw [InnerProductSpace.mem_oneSidedPolar] at hy
    by_contra hnot
    have hcl : IsClosed (convexHull ℝ (v24Dual : Set ℍ)) :=
      v24Dual.finite_toSet.isClosed_convexHull ℝ
    obtain ⟨f, u, hsep, hfu⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcl hnot
    let w : ℍ := (InnerProductSpace.toDual ℝ ℍ).symm (-f)
    have hw : ∀ z : ℍ, (-f) z = ⟪w, z⟫_ℝ := fun _ ↦ InnerProductSpace.toDual_symm_apply.symm
    have hsep' : ∀ c ∈ v24Dual, ⟪w, c⟫_ℝ < -u := fun c hc ↦ by
      rw [← hw]; exact neg_lt_neg (hfu c (subset_convexHull ℝ _ hc))
    have hfu' : -u < ⟪w, (1 / Real.sqrt 2) • y⟫_ℝ := by rw [← hw]; exact neg_lt_neg hsep
    obtain ⟨π, h32, h21, h10⟩ := exists_sort_fin4 (absCoord w)
    have h3nn : 0 ≤ absCoord w (π 3) := abs_nonneg _
    let s := signCoord w
    have hs := signCoord_cases w
    let c₀ : ℍ := (1 / Real.sqrt 2) • (s (π 0) • quatBasis (π 0) + s (π 1) • quatBasis (π 1))
    have hc₀ : c₀ ∈ v24Dual := (mem_v24Dual_iff _).mpr
      ⟨π 0, π 1, π.injective.ne (by decide), s (π 0), s (π 1), hs (π 0), hs (π 1), rfl⟩
    have hsi (i : Fin 4) : s (π i) * ⟪w, quatBasis (π i)⟫_ℝ = absCoord w (π i) := by
      rw [inner_quatBasis_right', ← mul_abs_signCoord w (π i), ← mul_assoc]
      rcases hs (π i) with h | h <;> simp [s, h]
    have hc₀_val : ⟪w, c₀⟫_ℝ = (1 / Real.sqrt 2) * (absCoord w (π 0) + absCoord w (π 1)) := by
      simp only [c₀, real_inner_smul_right, inner_add_right, hsi]
    have hu_gt : (1 / Real.sqrt 2) * (absCoord w (π 0) + absCoord w (π 1)) < -u :=
      hc₀_val ▸ hsep' c₀ hc₀
    let x0 := absCoord w (π 0); let x1 := absCoord w (π 1)
    let x2 := absCoord w (π 2); let x3 := absCoord w (π 3)
    let vA := (1 / 2 : ℝ) • (s (π 0) • quatBasis (π 0) + s (π 1) • quatBasis (π 1) +
      s (π 2) • quatBasis (π 2) + s (π 3) • quatBasis (π 3))
    let vB := (1 / 2 : ℝ) • (s (π 0) • quatBasis (π 0) + s (π 1) • quatBasis (π 1) +
      s (π 2) • quatBasis (π 2) + (-s (π 3)) • quatBasis (π 3))
    let vC := (1 / 2 : ℝ) • (s (π 0) • quatBasis (π 0) + s (π 1) • quatBasis (π 1) +
      (-s (π 2)) • quatBasis (π 2) + (-s (π 3)) • quatBasis (π 3))
    let vD := s (π 0) • quatBasis (π 0)
    have hneg {r : ℝ} (hr1 : r = 1 ∨ r = -1) : -r = 1 ∨ -r = -1 := by
      rcases hr1 with rfl | rfl <;> norm_num
    have hvA : vA ∈ v24 := (mem_v24_iff _).mpr (.inl (mem_v16_of_perm_signs π _ _ _ _
      (hs (π 0)) (hs (π 1)) (hs (π 2)) (hs (π 3))))
    have hvB : vB ∈ v24 := (mem_v24_iff _).mpr (.inl (mem_v16_of_perm_signs π _ _ _ _
      (hs (π 0)) (hs (π 1)) (hs (π 2)) (hneg (hs (π 3)))))
    have hvC : vC ∈ v24 := (mem_v24_iff _).mpr (.inl (mem_v16_of_perm_signs π _ _ _ _
      (hs (π 0)) (hs (π 1)) (hneg (hs (π 2))) (hneg (hs (π 3)))))
    have hvD : vD ∈ v24 := (mem_v24_iff _).mpr (.inr (mem_v8_of_sign_basis _ (hs (π 0)) (π 0)))
    have hw_decomp : w = (2 * x3) • vA + (x2 - x3) • vA + (x2 - x3) • vB +
        (x1 - x2) • vA + (x1 - x2) • vC + (x0 - x1) • vD := by
      have hwπ : w = ∑ i : Fin 4, (absCoord w (π i) * s (π i)) • quatBasis (π i) := by
        nth_rw 1 [quat_eq_sum_quatBasis w, ← Equiv.sum_comp π (fun a ↦ coord4 w a • quatBasis a)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_abs_signCoord w (π i), mul_comm]
      rw [hwπ, Fin.sum_univ_four]
      simp only [vA, vB, vC, vD, x0, x1, x2, x3, smul_add, smul_smul, neg_smul]
      module
    have hwy_le : ⟪w, y⟫_ℝ ≤ x0 + x1 := by
      rw [hw_decomp]
      simp only [inner_add_left, real_inner_smul_left]
      have hyA := hy vA hvA; have hyB := hy vB hvB; have hyC := hy vC hvC; have hyD := hy vD hvD
      have ht0 : 0 ≤ 2 * x3 := by linarith
      have ht1 : 0 ≤ x2 - x3 := sub_nonneg.mpr h32
      have ht2 : 0 ≤ x1 - x2 := sub_nonneg.mpr h21
      have ht3 : 0 ≤ x0 - x1 := sub_nonneg.mpr h10
      nlinarith
    rw [real_inner_smul_right] at hfu'
    have hcontra : (1 / Real.sqrt 2) * ⟪w, y⟫_ℝ ≤ (1 / Real.sqrt 2) * (x0 + x1) :=
      mul_le_mul_of_nonneg_left hwy_le (by positivity)
    linarith
  · intro hy
    rw [InnerProductSpace.mem_oneSidedPolar]
    intro v hv
    have hbound : ∀ z ∈ convexHull ℝ (v24Dual : Set ℍ), ⟪v, z⟫_ℝ ≤ 1 / Real.sqrt 2 :=
      convexHull_min (fun c hc ↦ inner_le_inv_sqrt_two_of_mem_v24_v24Dual hv hc)
        (convex_halfSpace_le (innerSL ℝ v).toLinearMap.isLinear _)
    have hle := hbound _ hy
    rw [real_inner_smul_right] at hle
    exact (mul_le_iff_le_one_right (by positivity : (0 : ℝ) < 1 / Real.sqrt 2)).mp hle

/-- Auxiliary face/polar characterization for `polytope24`. -/
theorem mem_oneSidedPolar_polytope24Dual_iff {y : ℍ} :
    y ∈ InnerProductSpace.oneSidedPolar polytope24Dual ↔
      (1 / Real.sqrt 2) • y ∈ polytope24 := by
  have hr : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hbidual := Convex.oneSidedPolar_oneSidedPolar_of_polytope_centroid
    isPolytope_polytope24 hasCentroidAtOrigin_polytope24
  have hpol : InnerProductSpace.oneSidedPolar polytope24 = Real.sqrt 2 • polytope24Dual :=
    dualFace_of_polytope_smul hr (fun _ ↦ by simpa [one_div] using mem_oneSidedPolar_polytope24_iff)
  have hsmul : InnerProductSpace.oneSidedPolar (Real.sqrt 2 • polytope24Dual) =
      (1 / Real.sqrt 2) • InnerProductSpace.oneSidedPolar polytope24Dual := by
    ext x
    rw [InnerProductSpace.mem_oneSidedPolar, Set.mem_smul_set_iff_inv_smul_mem₀
      (by positivity : (1 / Real.sqrt 2 : ℝ) ≠ 0), InnerProductSpace.mem_oneSidedPolar]
    constructor
    · intro hx d hd
      have h1 := hx (Real.sqrt 2 • d) (Set.smul_mem_smul_set hd)
      rw [real_inner_smul_left] at h1
      rw [real_inner_smul_right, one_div, inv_inv]
      linarith
    · intro hx d hd
      rcases Set.mem_smul_set.mp hd with ⟨d', hd', rfl⟩
      have h1 := hx d' hd'
      rw [real_inner_smul_right, one_div, inv_inv] at h1
      rw [real_inner_smul_left]
      linarith
  have heq : (1 / Real.sqrt 2) • InnerProductSpace.oneSidedPolar polytope24Dual = polytope24 := by
    rw [← hsmul, ← hpol, hbidual]
  have hmem : y ∈ InnerProductSpace.oneSidedPolar polytope24Dual ↔
      (1 / Real.sqrt 2) • y ∈ (1 / Real.sqrt 2) • InnerProductSpace.oneSidedPolar polytope24Dual :=
    (Set.smul_mem_smul_set_iff₀ (by positivity : (1 / Real.sqrt 2 : ℝ) ≠ 0)
      (InnerProductSpace.oneSidedPolar polytope24Dual) y).symm
  exact hmem.trans (by rw [heq])

/-- Auxiliary face classification helper for `polytope24`. -/
theorem face_eq_convexHull_filter_local (S : Finset ℍ) (F : Set ℍ) [DecidablePred (· ∈ F)]
    (hF : Convex.IsFace (convexHull ℝ (S : Set ℍ)) F) :
    F = convexHull ℝ (S.filter (· ∈ F) : Set ℍ) := by
  let P := convexHull ℝ (S : Set ℍ)
  apply Set.Subset.antisymm
  · rcases F.eq_empty_or_nonempty with rfl | hF_ne
    · simp only [Set.mem_empty_iff_false, Finset.filter_false, Finset.coe_empty, convexHull_empty,
        le_rfl]
    · obtain ⟨l, hFl⟩ := hF hF_ne
      intro x hxF
      have hx_pair : x ∈ P ∧ ∀ y ∈ P, l y ≤ l x := by rwa [hFl] at hxF
      obtain ⟨hxP, hx_max⟩ := hx_pair
      rw [Finset.mem_convexHull'] at hxP ⊢
      obtain ⟨w, hw_nonneg, hw_sum, rfl⟩ := hxP
      have h_le : ∀ s ∈ S, w s * l s ≤ w s * l (∑ z ∈ S, w z • z) := fun s hs ↦
        mul_le_mul_of_nonneg_left (hx_max s (subset_convexHull ℝ (S : Set ℍ) hs)) (hw_nonneg s hs)
      have h_sum_eq : ∑ s ∈ S, w s * l s = ∑ s ∈ S, w s * l (∑ z ∈ S, w z • z) := by
        rw [← Finset.sum_mul, hw_sum, one_mul, map_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [l.map_smul, smul_eq_mul]
      have h_eq := (Finset.sum_eq_sum_iff_of_le h_le).mp h_sum_eq
      have h_mem_F : ∀ s ∈ S, w s ≠ 0 → s ∈ F := fun s hsS hws ↦ by
        rw [hFl]; refine ⟨subset_convexHull ℝ (S : Set ℍ) hsS, fun y hy ↦ ?_⟩
        rw [mul_left_cancel₀ hws (h_eq s hsS)]; exact hx_max y hy
      refine ⟨w, fun s hs ↦ hw_nonneg s (Finset.mem_filter.mp hs).1, ?_, ?_⟩
      · rw [← hw_sum]
        exact Finset.sum_subset (Finset.filter_subset _ S) fun s hsS hsF ↦
          by_contra fun hws ↦ hsF (Finset.mem_filter.mpr ⟨hsS, h_mem_F s hsS hws⟩)
      · exact Finset.sum_subset (Finset.filter_subset _ S) fun s hsS hsF ↦
          by_contra fun hws ↦ hsF (Finset.mem_filter.mpr ⟨hsS, h_mem_F s hsS
            (fun h ↦ hws (by rw [h, zero_smul]))⟩)
  · exact convexHull_min (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
      (hF.convex (convex_convexHull ℝ (S : Set ℍ)))

/-- Auxiliary face classification helper for `polytope24`. -/
theorem isFace_polytope24_of_subset {F : Set ℍ} (hF : Convex.IsFace polytope24 F) :
    ∃ K : Finset ℍ, K ⊆ v24 ∧ F = convexHull ℝ (K : Set ℍ) := by
  classical
  refine ⟨v24.filter (· ∈ F), Finset.filter_subset _ _, ?_⟩
  have hF' : Convex.IsFace (convexHull ℝ (v24 : Set ℍ)) F := by rwa [← polytope24_def]
  exact face_eq_convexHull_filter_local v24 F hF'

private lemma isFace_of_linear_eq' {S K : Finset ℍ} (hKS : K ⊆ S) (hK : K.Nonempty)
    (w : ℍ) (m : ℝ) (hle : ∀ v ∈ S, ⟪w, v⟫_ℝ ≤ m)
    (hK_iff : ∀ v ∈ S, v ∈ K ↔ ⟪w, v⟫_ℝ = m) :
    Convex.IsFace (convexHull ℝ (S : Set ℍ)) (convexHull ℝ (K : Set ℍ)) := by
  classical
  intro _
  refine ⟨innerSL ℝ w, ?_⟩
  ext x; simp only [Set.mem_ofPred, innerSL_apply_apply]
  have hm_eq : ∀ y ∈ convexHull ℝ (K : Set ℍ), ⟪w, y⟫_ℝ = m :=
    convexHull_min (t := {y : ℍ | ⟪w, y⟫_ℝ = m})
      (fun v hv ↦ (hK_iff v (hKS hv)).mp hv)
      (fun u hu v hv a b ha hb hab ↦ by
        simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right] at hu hv ⊢
        rw [hu, hv]; linear_combination m * hab)
  have hm_le : ∀ z ∈ convexHull ℝ (S : Set ℍ), ⟪w, z⟫_ℝ ≤ m :=
    convexHull_min (fun v hv ↦ hle v hv) (convex_halfSpace_le (innerSL ℝ w).toLinearMap.isLinear _)
  constructor
  · intro hxK
    refine ⟨convexHull_mono (Finset.coe_subset.mpr hKS) hxK, fun z hz ↦ ?_⟩
    rw [hm_eq x hxK]; exact hm_le z hz
  · rintro ⟨hxS, hmax⟩
    obtain ⟨v₀, hv₀⟩ := hK
    have hv₀S : v₀ ∈ convexHull ℝ (S : Set ℍ) := subset_convexHull ℝ _ (hKS hv₀)
    have hx_m : ⟪w, x⟫_ℝ = m := le_antisymm (hm_le x hxS)
      ((hm_eq v₀ (subset_convexHull ℝ _ hv₀)).symm.trans_le (hmax v₀ hv₀S))
    rw [Finset.mem_convexHull'] at hxS ⊢
    obtain ⟨c, hc_nn, hc_sum, rfl⟩ := hxS
    have h_le : ∀ s ∈ S, c s * ⟪w, s⟫_ℝ ≤ c s * m := fun s hs ↦
      mul_le_mul_of_nonneg_left (hle s hs) (hc_nn s hs)
    have h_eq : ∑ s ∈ S, c s * ⟪w, s⟫_ℝ = ∑ s ∈ S, c s * m := by
      calc ∑ s ∈ S, c s * ⟪w, s⟫_ℝ
          = ⟪w, ∑ s ∈ S, c s • s⟫_ℝ := by simp [inner_sum, real_inner_smul_right]
        _ = m := hx_m
        _ = (∑ s ∈ S, c s) * m := by rw [hc_sum, one_mul]
        _ = ∑ s ∈ S, c s * m := Finset.sum_mul _ _ _
    have h_each := (Finset.sum_eq_sum_iff_of_le h_le).mp h_eq
    refine ⟨c, fun s hs ↦ hc_nn s (hKS hs), ?_, ?_⟩
    · rw [← hc_sum]
      refine Finset.sum_subset hKS fun s hsS hsK ↦ by_contra fun hcs ↦ hsK <|
        (hK_iff s hsS).mpr (mul_left_cancel₀ hcs (h_each s hsS))
    · refine Finset.sum_subset hKS fun s hsS hsK ↦ by_contra fun hcs ↦ hsK <|
        (hK_iff s hsS).mpr (mul_left_cancel₀ (fun h ↦ hcs (by rw [h, zero_smul])) (h_each s hsS))

private lemma inner_le_half_or_eq_of_mem_v24 {p q : ℍ} (hp : p ∈ v24) (hq : q ∈ v24)
    (hpq : p ≠ q) : ⟪p, q⟫_ℝ ≤ 1 / 2 := by
  have hspec := inner_mem_spectrum_of_mem_v24 hp hq
  rcases hspec with h | h | h | h | h
  · linarith
  · linarith
  · linarith
  · linarith
  · exfalso; apply hpq
    have hsub : ‖p - q‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_eq_one_of_mem_v24 hp, norm_eq_one_of_mem_v24 hq, h]; norm_num
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))

/-- Auxiliary face/polar characterization for `polytope24`. -/
theorem isFace_vertex_polytope24 {v : ℍ} (hv : v ∈ v24) :
    Convex.IsFace polytope24 {v} := by
  classical
  rw [polytope24_def, ← convexHull_singleton (𝕜 := ℝ)]
  have h1 := isFace_of_linear_eq' (Finset.singleton_subset_iff.mpr hv)
    ⟨v, Finset.mem_singleton_self v⟩
    v 1 (fun u hu ↦ by
      by_cases huv : u = v
      · subst huv; simp [norm_eq_one_of_mem_v24 hv]
      · linarith [inner_le_half_or_eq_of_mem_v24 hv hu (Ne.symm huv)])
    (fun u hu ↦ ⟨fun huv ↦ by rw [Finset.mem_singleton.mp huv, real_inner_self_eq_norm_sq,
      norm_eq_one_of_mem_v24 hv, one_pow], fun hip ↦ Finset.mem_singleton.mpr (by
      by_contra hne; rw [real_inner_comm] at hip
      linarith [inner_le_half_or_eq_of_mem_v24 hu hv hne])⟩)
  simpa using h1

/-- Auxiliary face/polar characterization for `polytope24`. -/
theorem isFace_edge_polytope24 {p q : ℍ} (he : s(p, q) ∈ edges24) :
    Convex.IsFace polytope24 (convexHull ℝ ({p, q} : Set ℍ)) := by
  classical
  obtain ⟨hp, hq, hip⟩ := mem_edges24_iff.mp he
  have hle : ∀ u ∈ v24, ⟪p + q, u⟫_ℝ ≤ 3 / 2 := fun u hu ↦ by
    rw [inner_add_left]
    by_cases hup : p = u
    · subst hup; rw [real_inner_self_eq_norm_sq, norm_eq_one_of_mem_v24 hp, real_inner_comm]
      linarith
    · by_cases huq : q = u
      · subst huq; rw [real_inner_self_eq_norm_sq, norm_eq_one_of_mem_v24 hq]
        linarith
      · linarith [inner_le_half_or_eq_of_mem_v24 hp hu hup,
          inner_le_half_or_eq_of_mem_v24 hq hu huq]
  have hiff : ∀ u ∈ v24, u ∈ ({p, q} : Finset ℍ) ↔ ⟪p + q, u⟫_ℝ = 3 / 2 := fun u hu ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, inner_add_left]
    constructor
    · rintro (rfl | rfl)
      · rw [real_inner_self_eq_norm_sq, norm_eq_one_of_mem_v24 hp, real_inner_comm, hip]; norm_num
      · rw [real_inner_self_eq_norm_sq, norm_eq_one_of_mem_v24 hq, hip]; norm_num
    · intro hsum
      by_contra hnot; push Not at hnot
      linarith [inner_le_half_or_eq_of_mem_v24 hp hu (Ne.symm hnot.1),
        inner_le_half_or_eq_of_mem_v24 hq hu (Ne.symm hnot.2)]
  have hsub : ({p, q} : Finset ℍ) ⊆ v24 := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl; exacts [hp, hq]
  simpa [polytope24_def] using isFace_of_linear_eq' hsub ⟨p, Finset.mem_insert_self p {q}⟩
    (p + q) (3 / 2) hle hiff

/-- Auxiliary face/polar characterization for `polytope24`. -/
theorem isFace_triangle_polytope24 {T : Finset ℍ} (hT : T ∈ triangles24) :
    Convex.IsFace polytope24 (convexHull ℝ (T : Set ℍ)) := by
  classical
  obtain ⟨hsub, hcard, hpairs⟩ := mem_triangles24_iff.mp hT
  obtain ⟨p, q, r, hpq, hpr, hqr, hT_eq⟩ := Finset.card_eq_three.mp hcard
  have hp : p ∈ v24 := hsub (hT_eq ▸ by simp)
  have hq : q ∈ v24 := hsub (hT_eq ▸ by simp)
  have hr : r ∈ v24 := hsub (hT_eq ▸ by simp)
  have hpq_ip : ⟪p, q⟫_ℝ = 1 / 2 := hpairs p (hT_eq ▸ by simp) q (hT_eq ▸ by simp) hpq
  have hpr_ip : ⟪p, r⟫_ℝ = 1 / 2 := hpairs p (hT_eq ▸ by simp) r (hT_eq ▸ by simp) hpr
  have hqr_ip : ⟪q, r⟫_ℝ = 1 / 2 := hpairs q (hT_eq ▸ by simp) r (hT_eq ▸ by simp) hqr
  have hqp_ip : ⟪q, p⟫_ℝ = 1 / 2 := by rw [real_inner_comm]; exact hpq_ip
  have hrp_ip : ⟪r, p⟫_ℝ = 1 / 2 := by rw [real_inner_comm]; exact hpr_ip
  have hrq_ip : ⟪r, q⟫_ℝ = 1 / 2 := by rw [real_inner_comm]; exact hqr_ip
  have hle : ∀ u ∈ v24, ⟪p + q + r, u⟫_ℝ ≤ 2 := fun u hu ↦ by
    rw [inner_add_left, inner_add_left]
    by_cases h1 : p = u
    · subst h1; rw [real_inner_self_eq_norm_sq, norm_eq_one_of_mem_v24 hp]; linarith
    · by_cases h2 : q = u
      · subst h2; rw [real_inner_self_eq_norm_sq, norm_eq_one_of_mem_v24 hq]; linarith
      · by_cases h3 : r = u
        · subst h3; rw [real_inner_self_eq_norm_sq, norm_eq_one_of_mem_v24 hr]; linarith
        · linarith [inner_le_half_or_eq_of_mem_v24 hp hu h1,
            inner_le_half_or_eq_of_mem_v24 hq hu h2, inner_le_half_or_eq_of_mem_v24 hr hu h3]
  have hiff : ∀ u ∈ v24, u ∈ T ↔ ⟪p + q + r, u⟫_ℝ = 2 := fun u hu ↦ by
    rw [hT_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, inner_add_left]
    constructor
    · rintro (rfl | rfl | rfl)
      · rw [real_inner_self_eq_norm_sq, norm_eq_one_of_mem_v24 hp, hqp_ip, hrp_ip]; norm_num
      · rw [real_inner_self_eq_norm_sq, norm_eq_one_of_mem_v24 hq, hpq_ip, hrq_ip]; norm_num
      · rw [real_inner_self_eq_norm_sq, norm_eq_one_of_mem_v24 hr, hpr_ip, hqr_ip]; norm_num
    · intro hsum; by_contra hnot; push Not at hnot
      linarith [inner_le_half_or_eq_of_mem_v24 hp hu (Ne.symm hnot.1),
        inner_le_half_or_eq_of_mem_v24 hq hu (Ne.symm hnot.2.1),
        inner_le_half_or_eq_of_mem_v24 hr hu (Ne.symm hnot.2.2)]
  rw [polytope24_def]
  exact isFace_of_linear_eq' hsub ⟨p, hT_eq ▸ by simp⟩ (p + q + r) 2 hle hiff

/-- Auxiliary face/polar characterization for `polytope24`. -/
theorem isFace_octahedralCell_polytope24 {C : Finset ℍ} (hC : C ∈ cells24) :
    Convex.IsFace polytope24 (convexHull ℝ (C : Set ℍ)) := by
  obtain ⟨c, hc, rfl⟩ := mem_cells24_iff.mp hC
  have hsub : octahedralCell c ⊆ v24 := fun v hv ↦ (mem_octahedralCell_iff.mp hv).1
  have hne : (octahedralCell c).Nonempty :=
    Finset.card_pos.mp (by rw [card_octahedralCell hc]; decide)
  rw [polytope24_def]
  exact isFace_of_linear_eq' hsub hne c (1 / Real.sqrt 2)
    (fun v hv ↦ by rw [real_inner_comm]; exact inner_le_inv_sqrt_two_of_mem_v24_v24Dual hv hc)
    (fun v hv ↦ by simp [mem_octahedralCell_iff, hv, real_inner_comm])

private lemma octAxis_antipodal_sum (i : Fin 3) :
    octAxis (i, false) + octAxis (i, true) = 1 + qi := by
  classical
  have hip1 (p : Fin 3 × Bool) : ⟪octAxis p, 1 + qi⟫_ℝ = 1 := by
    have hp : octAxis p ∈ octahedralCell dualShift :=
      image_octAxis_eq_octahedralCell_dualShift ▸ Finset.mem_image_of_mem _ (Finset.mem_univ p)
    have hdual := (mem_octahedralCell_iff.mp hp).2
    rw [dualShift_eq_smul, real_inner_smul_right] at hdual
    have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
    exact mul_left_cancel₀ hpos.ne' (hdual.trans (mul_one _).symm)
  let a := octAxis (i, false)
  let b := octAxis (i, true)
  let d : ℍ := 1 + qi
  have haa : ⟪a, a⟫_ℝ = 1 := by dsimp [a]; rw [inner_octAxis]; simp
  have hbb : ⟪b, b⟫_ℝ = 1 := by dsimp [b]; rw [inner_octAxis]; simp
  have hab : ⟪a, b⟫_ℝ = 0 := by simp [a, b, inner_octAxis]
  have hdd : ⟪d, d⟫_ℝ = 2 := by dsimp [d]; rw [Quaternion.inner_def]; simp [qi_def]; norm_num
  have had : ⟪a, d⟫_ℝ = 1 := hip1 (i, false)
  have hbd : ⟪b, d⟫_ℝ = 1 := hip1 (i, true)
  have hsub : ‖a + b - d‖ ^ 2 ≤ 0 := by
    have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hab
    have h1 : ⟪a + b, a + b⟫_ℝ = 2 := by
      rw [inner_add_left, inner_add_right, inner_add_right, haa, hbb, hab, hba]
      linarith
    have h2 : ⟪a + b, d⟫_ℝ = 2 := by
      rw [inner_add_left, had, hbd]
      linarith
    have h3 : ⟪d, a + b⟫_ℝ = 2 := by rw [real_inner_comm, h2]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      h1, h2, h3, hdd]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by nlinarith [norm_nonneg (a + b - d)]) (norm_nonneg _)))

private lemma octAxis_face_classify {S : Finset (Fin 3 × Bool)} (hSne : S.Nonempty)
    (l : ℍ →L[ℝ] ℝ) (m : ℝ)
    (hle : ∀ p : Fin 3 × Bool, l (octAxis p) ≤ m)
    (hS_iff : ∀ p : Fin 3 × Bool, p ∈ S ↔ l (octAxis p) = m) :
    S.card = 1 ∨
      (S.card = 2 ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ⟪octAxis p, octAxis q⟫_ℝ = 1 / 2) ∨
      (S.card = 3 ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ⟪octAxis p, octAxis q⟫_ℝ = 1 / 2) ∨
      S = Finset.univ := by
  by_cases hanti : ∃ i : Fin 3, (i, false) ∈ S ∧ (i, true) ∈ S
  · rcases hanti with ⟨i₀, hf, ht⟩
    have hdiag : l (1 + qi) = 2 * m := by
      rw [← octAxis_antipodal_sum i₀, map_add, (hS_iff _).mp hf, (hS_iff _).mp ht]; ring
    right; right; right
    ext p; simp only [Finset.mem_univ, iff_true, hS_iff]
    have hsum : l (octAxis (p.1, false)) + l (octAxis (p.1, true)) = 2 * m := by
      rw [← map_add, octAxis_antipodal_sum p.1, hdiag]
    have h1 := hle (p.1, false); have h2 := hle (p.1, true)
    rcases p with ⟨j, b⟩; cases b <;> linarith
  · push Not at hanti
    have haxis_inj : Set.InjOn Prod.fst (S : Set (Fin 3 × Bool)) := by
      rintro ⟨i₁, b₁⟩ h₁ ⟨i₂, b₂⟩ h₂ heq
      dsimp at heq; subst heq
      cases b₁ <;> cases b₂
      · rfl
      · exact False.elim (hanti i₁ h₁ h₂)
      · exact False.elim (hanti i₁ h₂ h₁)
      · rfl
    have hpairs : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ⟪octAxis p, octAxis q⟫_ℝ = 1 / 2 := by
      intro p hp q hq hpq
      have h1 : p.1 ≠ q.1 := fun h ↦ hpq (haxis_inj hp hq h)
      simp [inner_octAxis, h1]
    have hcard_le : S.card ≤ 3 := by
      calc S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn haxis_inj).symm
        _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ _
        _ = 3 := by decide
    have hcard_pos : 0 < S.card := hSne.card_pos
    rcases show S.card = 1 ∨ S.card = 2 ∨ S.card = 3 by omega with h1 | h2 | h3
    · exact .inl h1
    · exact .inr (.inl ⟨h2, hpairs⟩)
    · exact .inr (.inr (.inl ⟨h3, hpairs⟩))

private lemma eq_empty_or_singleton_or_edge_or_tri_or_cell_or_top
    {K : Finset ℍ} (hKv : K ⊆ v24)
    (hface : Convex.IsFace polytope24 (convexHull ℝ (K : Set ℍ))) :
    K = ∅ ∨ K.card = 1 ∨
      (∃ p q, s(p, q) ∈ edges24 ∧ (K : Set ℍ) = ({p, q} : Set ℍ)) ∨
      K ∈ triangles24 ∨ K ∈ cells24 ∨ K = v24 := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact .inl rfl
  obtain ⟨l, hl⟩ := hface (Finset.coe_nonempty.mpr hKne).convexHull
  have hK_ext : ∀ v ∈ v24, v ∈ K ↔ v ∈ convexHull ℝ (K : Set ℍ) := fun v hv ↦
    (mem_convexHull_unit_iff (fun _ hw ↦ norm_eq_one_of_mem_v24 hw) hKv hv).symm
  let u : ℍ := (InnerProductSpace.toDual ℝ ℍ).symm l
  have hu : ∀ z : ℍ, l z = ⟪u, z⟫_ℝ := fun _ ↦ InnerProductSpace.toDual_symm_apply.symm
  obtain ⟨v₀, hv₀K⟩ := hKne
  let m : ℝ := l v₀
  have hm_eq : l v₀ = m := rfl
  have hv₀_pair : v₀ ∈ polytope24 ∧ ∀ z ∈ polytope24, l z ≤ l v₀ := by
    have hv₀_in : v₀ ∈ convexHull ℝ (K : Set ℍ) := subset_convexHull ℝ _ hv₀K
    rwa [hl] at hv₀_in
  have hK_max : ∀ v ∈ v24, v ∈ K ↔ ⟪u, v⟫_ℝ = m := fun v hv ↦ by
    rw [hK_ext v hv, hl]
    constructor
    · rintro ⟨_, hmax⟩
      refine le_antisymm ?_ ?_
      · rw [← hu]; exact hv₀_pair.2 v (polytope24_def ▸ subset_convexHull ℝ _ hv)
      · rw [← hu]; exact hmax v₀ (polytope24_def ▸ subset_convexHull ℝ _ (hKv hv₀K))
    · intro heq
      refine ⟨polytope24_def ▸ subset_convexHull ℝ _ hv, fun y hy ↦ ?_⟩
      rw [← hu] at heq; rw [heq]; exact hv₀_pair.2 y hy
  have hm_nonneg : 0 ≤ m := by
    have hne24 : v24.Nonempty := ⟨1, (mem_v24_iff 1).mpr (.inr one_mem_v8)⟩
    have h0 : (0 : ℍ) ∈ polytope24 := by
      have hcent : v24.centroid ℝ id ∈ convexHull ℝ (v24 : Set ℍ) :=
        Finset.centroid_mem_convexHull v24 hne24
      rw [polytope24_def]
      rwa [centroid_eq_smul_sum hne24, sum_v24, smul_zero] at hcent
    simpa [m] using hv₀_pair.2 0 h0
  rcases eq_or_lt_of_le hm_nonneg with hm0 | hm_pos
  · have hu0 : u = 0 := by
      have hle : ∀ v ∈ v24, ⟪u, v⟫_ℝ ≤ 0 := fun v hv ↦ by
        have hlv : l v ≤ m := hv₀_pair.2 v (polytope24_def ▸ subset_convexHull ℝ _ hv)
        rw [← hu]; linarith
      have hall : ∀ v ∈ v24, ⟪u, v⟫_ℝ = 0 := fun v hv ↦
        le_antisymm (hle v hv) (by have := hle (-v) (neg_mem_v24_iff.mpr hv); simpa using this)
      have h1 : u.re = 0 := by
        simpa [Quaternion.inner_def] using hall 1 ((mem_v24_iff 1).mpr (.inr one_mem_v8))
      have hi : u.imI = 0 := by
        simpa [Quaternion.inner_def, qi_def] using
          hall qi ((mem_v24_iff qi).mpr (.inr qi_mem_v8))
      have hj : u.imJ = 0 := by
        simpa [Quaternion.inner_def, qj_def] using
          hall qj ((mem_v24_iff qj).mpr (.inr qj_mem_v8))
      have hk : u.imK = 0 := by
        simpa [Quaternion.inner_def, qk_def] using
          hall qk ((mem_v24_iff qk).mpr (.inr qk_mem_v8))
      ext
      exacts [h1, hi, hj, hk]
    right; right; right; right; right
    ext v
    refine ⟨fun hv ↦ hKv hv, fun hv ↦ (hK_max v hv).mpr (by rw [hu0, inner_zero_left, ← hm0])⟩
  · let z : ℍ := (m⁻¹ / Real.sqrt 2) • u
    have hz_mem : z ∈ polytope24Dual := by
      have hy_pol : (m⁻¹ • u) ∈ InnerProductSpace.oneSidedPolar polytope24 := by
        rw [polytope24_def, InnerProductSpace.oneSidedPolar_convexHull,
          InnerProductSpace.mem_oneSidedPolar]
        intro v hv
        rw [real_inner_smul_right, real_inner_comm]
        exact (inv_mul_le_iff₀ hm_pos).mpr (by
          rw [← hu, mul_one, ← hm_eq]
          exact hv₀_pair.2 v (polytope24_def ▸ subset_convexHull ℝ _ hv))
      have hz' := mem_oneSidedPolar_polytope24_iff.mp hy_pol
      simpa [z, smul_smul, div_eq_mul_inv, mul_comm] using hz'
    have hKz : ∀ v ∈ v24, v ∈ K ↔ ⟪v, z⟫_ℝ = 1 / Real.sqrt 2 := fun v hv ↦ by
      rw [hK_max v hv]; simp only [z, real_inner_smul_right, real_inner_comm]
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      constructor
      · intro heq
        rw [heq, div_eq_mul_inv, mul_comm m⁻¹ _, mul_assoc, inv_mul_cancel₀ hm_pos.ne',
          mul_one, one_div]
      · intro heq
        rw [real_inner_comm] at heq ⊢
        have h1 := congrArg (m * Real.sqrt 2 * ·) heq
        simp only [one_div] at h1
        have h2 : m * Real.sqrt 2 * (m⁻¹ / Real.sqrt 2 * ⟪u, v⟫_ℝ) = ⟪u, v⟫_ℝ := by
          field_simp [hm_pos.ne', hne]
        have h3 : m * Real.sqrt 2 * (Real.sqrt 2)⁻¹ = m := by field_simp [hne]
        linarith
    rw [polytope24Dual_def, Finset.mem_convexHull'] at hz_mem
    obtain ⟨w, hw_nn, hw_sum, hz_eq⟩ := hz_mem
    have hz_sub : ∀ c ∈ v24Dual, w c ≠ 0 → ∀ v ∈ K, ⟪v, c⟫_ℝ = 1 / Real.sqrt 2 := by
      intro c hc hwc v hv
      have hsum_le : ∀ d ∈ v24Dual, w d * ⟪v, d⟫_ℝ ≤ w d * (1 / Real.sqrt 2) := fun d hd ↦
        mul_le_mul_of_nonneg_left (inner_le_inv_sqrt_two_of_mem_v24_v24Dual (hKv hv) hd)
          (hw_nn d hd)
      have hsum_eq : ∑ d ∈ v24Dual, w d * ⟪v, d⟫_ℝ = ∑ d ∈ v24Dual, w d * (1 / Real.sqrt 2) := by
        calc ∑ d ∈ v24Dual, w d * ⟪v, d⟫_ℝ
            = ⟪v, z⟫_ℝ := by rw [← hz_eq, inner_sum]; simp [real_inner_smul_right]
          _ = 1 / Real.sqrt 2 := (hKz v (hKv hv)).mp hv
          _ = (∑ d ∈ v24Dual, w d) * (1 / Real.sqrt 2) := by rw [hw_sum, one_mul]
          _ = ∑ d ∈ v24Dual, w d * (1 / Real.sqrt 2) := Finset.sum_mul _ _ _
      exact mul_left_cancel₀ hwc ((Finset.sum_eq_sum_iff_of_le hsum_le).mp hsum_eq c hc)
    obtain ⟨c₀, hc₀, hwc₀⟩ : ∃ c ∈ v24Dual, w c ≠ 0 := by
      by_contra hnone; push Not at hnone
      have : ∑ c ∈ v24Dual, w c = 0 := Finset.sum_eq_zero fun c hc ↦ hnone c hc
      linarith
    have hK_sub_cell : K ⊆ octahedralCell c₀ := fun v hv ↦
      mem_octahedralCell_iff.mpr ⟨hKv hv, hz_sub c₀ hc₀ hwc₀ v hv⟩
    let r := dualShift * star c₀
    have hr : r ∈ v24 := mul_mem_v24_of_v24Dual dualShift_mem_v24Dual
      (star_mem_v24Dual_iff.mpr hc₀)
    let L := quatLeftMulIsometry r (norm_eq_one_of_mem_v24 hr)
    have hLc₀ : L c₀ = dualShift := by
      rw [quatLeftMulIsometry_apply]
      dsimp [r]; rw [mul_assoc, Quaternion.star_mul_self, normSq_eq_one_of_mem_v24Dual hc₀,
        Quaternion.coe_one, mul_one]
    have hL_cell : (octahedralCell c₀).image L = octahedralCell dualShift := by
      ext v; simp only [Finset.mem_image, mem_octahedralCell_iff]
      constructor
      · rintro ⟨x, ⟨hx, hip⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [quatLeftMulIsometry_apply]; exact mul_mem_v24 hr hx
        · rw [← hLc₀, L.inner_map_map, hip]
      · rintro ⟨hv, hip⟩
        refine ⟨L.symm v, ⟨?_, ?_⟩, L.apply_symm_apply v⟩
        · rw [quatLeftMulIsometry_symm_apply]; exact mul_mem_v24 (star_mem_v24_iff.mpr hr) hv
        · rw [← L.inner_map_map, L.apply_symm_apply, hLc₀, hip]
    let K' := K.image L
    have hK'_sub : K' ⊆ octahedralCell dualShift :=
      hL_cell ▸ Finset.image_subset_image hK_sub_cell
    have hK'_ne : K'.Nonempty := ⟨L v₀, Finset.mem_image_of_mem L hv₀K⟩
    let S : Finset (Fin 3 × Bool) := Finset.univ.filter fun p ↦ octAxis p ∈ K'
    have hS_img : S.image octAxis = K' := by
      ext x; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨p, hp, hpx⟩ ↦ hpx ▸ hp, fun hx ↦ ?_⟩
      have hx_oct : x ∈ Finset.univ.image octAxis :=
        image_octAxis_eq_octahedralCell_dualShift.symm ▸ hK'_sub hx
      rcases Finset.mem_image.mp hx_oct with ⟨p, _, hpx⟩
      exact ⟨p, hpx ▸ hx, hpx⟩
    have hS_ne : S.Nonempty := by
      by_contra hSe
      rw [Finset.not_nonempty_iff_eq_empty] at hSe
      rw [hSe, Finset.image_empty] at hS_img
      exact hK'_ne.ne_empty hS_img.symm
    let l' : ℍ →L[ℝ] ℝ := l.comp L.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hle' : ∀ p : Fin 3 × Bool, l' (octAxis p) ≤ m := fun p ↦ by
      have hp_oct : octAxis p ∈ octahedralCell dualShift :=
        image_octAxis_eq_octahedralCell_dualShift ▸ Finset.mem_image_of_mem _ (Finset.mem_univ p)
      have hp_v24 : L.symm (octAxis p) ∈ v24 := by
        rw [quatLeftMulIsometry_symm_apply]
        exact mul_mem_v24 (star_mem_v24_iff.mpr hr) (mem_octahedralCell_iff.mp hp_oct).1
      exact hv₀_pair.2 _ (polytope24_def ▸ subset_convexHull ℝ _ hp_v24)
    have hS_iff' : ∀ p : Fin 3 × Bool, p ∈ S ↔ l' (octAxis p) = m := fun p ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, K', Finset.mem_image, l',
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv]
      have hp_oct : octAxis p ∈ octahedralCell dualShift :=
        image_octAxis_eq_octahedralCell_dualShift ▸ Finset.mem_image_of_mem _ (Finset.mem_univ p)
      have hp_v24 : L.symm (octAxis p) ∈ v24 := by
        rw [quatLeftMulIsometry_symm_apply]
        exact mul_mem_v24 (star_mem_v24_iff.mpr hr) (mem_octahedralCell_iff.mp hp_oct).1
      have himg : (∃ a ∈ K, L a = octAxis p) ↔ L.symm (octAxis p) ∈ K :=
        ⟨fun ⟨a, ha, hae⟩ ↦ by rw [← hae, L.symm_apply_apply]; exact ha,
         fun hm ↦ ⟨L.symm (octAxis p), hm, L.apply_symm_apply _⟩⟩
      rw [himg, hK_max _ hp_v24, ← hu]
    have hK_card : K.card = S.card := by
      rw [← Finset.card_image_of_injective K L.injective]
      change K'.card = S.card
      rw [← hS_img, Finset.card_image_of_injective S octAxis_injective]
    have hK_from_K' : K = K'.image L.symm := by
      simp only [K', Finset.image_image]; ext x; simp
    rcases octAxis_face_classify hS_ne l' m hle' hS_iff' with
      h1 | ⟨h2, hpairs⟩ | ⟨h3, hpairs⟩ | hfull
    · exact .inr (.inl (hK_card.trans h1))
    · obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp h2
      have haK : L.symm (octAxis a) ∈ K := by
        rw [hK_from_K']; exact Finset.mem_image_of_mem _ (hS_img ▸ Finset.mem_image_of_mem _
          (hSab ▸ Finset.mem_insert_self a {b}))
      have hbK : L.symm (octAxis b) ∈ K := by
        rw [hK_from_K']; exact Finset.mem_image_of_mem _ (hS_img ▸ Finset.mem_image_of_mem _
          (hSab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      have hip : ⟪L.symm (octAxis a), L.symm (octAxis b)⟫_ℝ = 1 / 2 := by
        rw [L.symm.inner_map_map]
        exact hpairs a (hSab ▸ Finset.mem_insert_self a {b}) b
          (hSab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) hab
      right; right; left
      refine ⟨L.symm (octAxis a), L.symm (octAxis b),
        mem_edges24_iff.mpr ⟨hKv haK, hKv hbK, hip⟩, ?_⟩
      have hK_fin : K = ({L.symm (octAxis a), L.symm (octAxis b)} : Finset ℍ) := by
        rw [hK_from_K', ← hS_img, hSab, Finset.image_insert, Finset.image_singleton,
          Finset.image_insert, Finset.image_singleton]
      rw [hK_fin, Finset.coe_pair]
    · right; right; right; left
      refine mem_triangles24_iff.mpr ⟨hKv, hK_card.trans h3, fun x hx y hy hxy ↦ ?_⟩
      rw [hK_from_K', ← hS_img, Finset.image_image, Finset.mem_image] at hx hy
      rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h ↦ hxy (h ▸ rfl)
      change ⟪L.symm (octAxis a), L.symm (octAxis b)⟫_ℝ = 1 / 2
      rw [L.symm.inner_map_map]; exact hpairs a ha b hb hab
    · right; right; right; right; left
      refine mem_cells24_iff.mpr ⟨c₀, hc₀, ?_⟩
      rw [hK_from_K', ← hS_img, hfull, image_octAxis_eq_octahedralCell_dualShift, ← hL_cell,
        Finset.image_image]
      ext x; simp

/-- Complete classification of exposed faces of `polytope24`: a subset `F ⊆ ℍ` is a face of
`polytope24` if and only if it is `∅`, a singleton `{v}` (`v ∈ v24`), a unit edge segment
`convexHull ℝ {p, q}` (`s(p, q) ∈ edges24`), an equilateral triangle `convexHull ℝ (T : Set ℍ)`
(`T ∈ triangles24`), an octahedral 3-cell `convexHull ℝ (C : Set ℍ)` (`C ∈ cells24`), or the full
`polytope24` itself. -/
theorem isFace_polytope24_iff {F : Set ℍ} :
    Convex.IsFace polytope24 F ↔
      F = ∅ ∨
      (∃ v ∈ v24, F = {v}) ∨
      (∃ p q, s(p, q) ∈ edges24 ∧ F = convexHull ℝ ({p, q} : Set ℍ)) ∨
      (∃ T ∈ triangles24, F = convexHull ℝ (T : Set ℍ)) ∨
      (∃ C ∈ cells24, F = convexHull ℝ (C : Set ℍ)) ∨
      F = polytope24 := by
  classical
  constructor
  · intro hF
    obtain ⟨K, hKv, rfl⟩ := isFace_polytope24_of_subset hF
    rcases eq_empty_or_singleton_or_edge_or_tri_or_cell_or_top hKv hF with
      rfl | hcard1 | ⟨p, q, he, hKpq⟩ | hT | hC | rfl
    · exact .inl (by simp)
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard1
      exact .inr (.inl ⟨v, hKv (Finset.mem_singleton_self v), by simp⟩)
    · exact .inr (.inr (.inl ⟨p, q, he, congrArg (convexHull ℝ) hKpq⟩))
    · exact .inr (.inr (.inr (.inl ⟨K, hT, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨K, hC, rfl⟩))))
    · exact .inr (.inr (.inr (.inr (.inr polytope24_def.symm))))
  · rintro (rfl | ⟨v, hv, rfl⟩ | ⟨p, q, he, rfl⟩ | ⟨T, hT, rfl⟩ | ⟨C, hC, rfl⟩ | rfl)
    · exact Convex.isFace_empty polytope24
    · exact isFace_vertex_polytope24 hv
    · exact isFace_edge_polytope24 he
    · exact isFace_triangle_polytope24 hT
    · exact isFace_octahedralCell_polytope24 hC
    · exact Convex.isFace_self polytope24

/-- Auxiliary face/polar characterization for `polytope24`. -/
theorem exists_flag_extension_of_chain {v w : ℍ} {T C : Finset ℍ}
    (hv : v ∈ v24) (hvw : s(v, w) ∈ edges24) (hT : T ∈ triangles24) (hC : C ∈ cells24)
    (hvT : v ∈ T) (hwT : w ∈ T) (hTC : T ⊆ C) :
    Convex.IsFlag polytope24
      {∅, {v}, convexHull ℝ ({v, w} : Set ℍ), convexHull ℝ (T : Set ℍ),
        convexHull ℝ (C : Set ℍ), polytope24} := by
  classical
  have hmem_v : ∀ {K : Finset ℍ}, K ⊆ v24 → ∀ x ∈ v24, x ∈ convexHull ℝ (K : Set ℍ) ↔ x ∈ K :=
    fun hKv x hx ↦ mem_convexHull_unit_iff (fun _ hw ↦ norm_eq_one_of_mem_v24 hw) hKv hx
  have hsub24_C : C ⊆ v24 := by
    obtain ⟨c, _, rfl⟩ := mem_cells24_iff.mp hC
    exact fun x hx ↦ (mem_octahedralCell_iff.mp hx).1
  have hsub24_T : T ⊆ v24 := (mem_triangles24_iff.mp hT).1
  have hw24 : w ∈ v24 := hsub24_T hwT
  have hvw_ne : v ≠ w := fun h ↦ by
    subst h; have hip := (mem_edges24_iff.mp hvw).2.2
    rw [real_inner_self_eq_norm_sq, norm_eq_one_of_mem_v24 hv] at hip; norm_num at hip
  have hF0 : Convex.IsFace polytope24 ∅ := Convex.isFace_empty _
  have hF1 : Convex.IsFace polytope24 {v} := isFace_vertex_polytope24 hv
  have hF2 : Convex.IsFace polytope24 (convexHull ℝ ({v, w} : Set ℍ)) :=
    isFace_edge_polytope24 hvw
  have hF3 : Convex.IsFace polytope24 (convexHull ℝ (T : Set ℍ)) :=
    isFace_triangle_polytope24 hT
  have hF4 : Convex.IsFace polytope24 (convexHull ℝ (C : Set ℍ)) :=
    isFace_octahedralCell_polytope24 hC
  have hF5 : Convex.IsFace polytope24 polytope24 := Convex.isFace_self _
  have s01 : (∅ : Set ℍ) ⊆ {v} := Set.empty_subset _
  have s12 : ({v} : Set ℍ) ⊆ convexHull ℝ ({v, w} : Set ℍ) :=
    Set.singleton_subset_iff.mpr (subset_convexHull ℝ _ (by simp))
  have s23 : convexHull ℝ ({v, w} : Set ℍ) ⊆ convexHull ℝ (T : Set ℍ) :=
    convexHull_mono (by intro x hx; rcases hx with rfl | rfl; exacts [hvT, hwT])
  have s34 : convexHull ℝ (T : Set ℍ) ⊆ convexHull ℝ (C : Set ℍ) :=
    convexHull_mono (Finset.coe_subset.mpr hTC)
  have s45 : convexHull ℝ (C : Set ℍ) ⊆ polytope24 :=
    polytope24_def ▸ convexHull_mono (Finset.coe_subset.mpr hsub24_C)
  have hcard_F {F : Set ℍ} (hF : Convex.IsFace polytope24 F) :
      ∃ n : ℕ, n ∈ ({0, 1, 2, 3, 6, 24} : Set ℕ) ∧ (v24.filter (· ∈ F)).card = n := by
    rcases isFace_polytope24_iff.mp hF with
      rfl | ⟨a, ha, rfl⟩ | ⟨p, q, he, rfl⟩ | ⟨T', hT', rfl⟩ | ⟨C', hC', rfl⟩ | rfl
    · refine ⟨0, by simp, ?_⟩; simp
    · refine ⟨1, by simp, ?_⟩
      have heq : (v24.filter (· ∈ ({a} : Set ℍ))) = ({a} : Finset ℍ) := by
        ext x; simp only [Finset.mem_filter, Set.mem_singleton_iff, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨ha, rfl⟩⟩
      exact Finset.card_eq_one.mpr ⟨a, heq⟩
    · obtain ⟨hp, hq, hip⟩ := mem_edges24_iff.mp he
      have hpq : p ≠ q := fun h ↦ by
        subst h; rw [real_inner_self_eq_norm_sq, norm_eq_one_of_mem_v24 hp] at hip; norm_num at hip
      have hsub : ({p, q} : Finset ℍ) ⊆ v24 := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exacts [hp, hq]
      have heq : (v24.filter (· ∈ convexHull ℝ ({p, q} : Set ℍ))) = {p, q} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx24, hx⟩
          have := (hmem_v hsub x hx24).mp (by simpa using hx)
          simpa using this
        · rintro (rfl | rfl)
          · exact ⟨hp, subset_convexHull ℝ _ (by simp)⟩
          · exact ⟨hq, subset_convexHull ℝ _ (by simp)⟩
      refine ⟨2, by simp, ?_⟩; rw [heq, Finset.card_pair hpq]
    · obtain ⟨hT'sub, hT'card, _⟩ := mem_triangles24_iff.mp hT'
      have heq : (v24.filter (· ∈ convexHull ℝ (T' : Set ℍ))) = T' := by
        ext x; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hx24, hx⟩ ↦ (hmem_v hT'sub x hx24).mp hx,
          fun hx ↦ ⟨hT'sub hx, subset_convexHull ℝ _ hx⟩⟩
      refine ⟨3, by simp, ?_⟩; rw [heq, hT'card]
    · obtain ⟨c, hc, rfl⟩ := mem_cells24_iff.mp hC'
      have hC'sub : octahedralCell c ⊆ v24 := fun x hx ↦ (mem_octahedralCell_iff.mp hx).1
      have heq : (v24.filter (· ∈ convexHull ℝ (octahedralCell c : Set ℍ))) = octahedralCell c := by
        ext x; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hx24, hx⟩ ↦ (hmem_v hC'sub x hx24).mp hx,
          fun hx ↦ ⟨hC'sub hx, subset_convexHull ℝ _ hx⟩⟩
      refine ⟨6, by simp, ?_⟩; rw [heq, card_octahedralCell hc]
    · have heq : (v24.filter (· ∈ polytope24)) = v24 := by
        ext x; simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, polytope24_def ▸ subset_convexHull ℝ _ hx⟩⟩
      refine ⟨24, by simp, ?_⟩; rw [heq, card_v24]
  refine ⟨?_, ?_, ?_⟩
  · rintro F (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hF0, hF1, hF2, hF3, hF4, hF5]
  · rintro A hA B hB _
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hB with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact .inl Subset.rfl
            | exact .inl s01 | exact .inr s01
            | exact .inl (s01.trans s12) | exact .inr (s01.trans s12)
            | exact .inl (s01.trans (s12.trans s23)) | exact .inr (s01.trans (s12.trans s23))
            | exact .inl (s01.trans (s12.trans (s23.trans s34)))
            | exact .inr (s01.trans (s12.trans (s23.trans s34)))
            | exact .inl (s01.trans (s12.trans (s23.trans (s34.trans s45))))
            | exact .inr (s01.trans (s12.trans (s23.trans (s34.trans s45))))
            | exact .inl s12 | exact .inr s12
            | exact .inl (s12.trans s23) | exact .inr (s12.trans s23)
            | exact .inl (s12.trans (s23.trans s34)) | exact .inr (s12.trans (s23.trans s34))
            | exact .inl (s12.trans (s23.trans (s34.trans s45)))
            | exact .inr (s12.trans (s23.trans (s34.trans s45)))
            | exact .inl s23 | exact .inr s23
            | exact .inl (s23.trans s34) | exact .inr (s23.trans s34)
            | exact .inl (s23.trans (s34.trans s45)) | exact .inr (s23.trans (s34.trans s45))
            | exact .inl s34 | exact .inr s34
            | exact .inl (s34.trans s45) | exact .inr (s34.trans s45)
            | exact .inl s45 | exact .inr s45
  · intro ℱ' hℱ'_sub hℱ'_chain hsub
    refine Subset.antisymm hsub fun F hFℱ' ↦ ?_
    obtain ⟨n, hn, hcardF⟩ := hcard_F (hℱ'_sub hFℱ')
    have hV : ∀ A ∈ ℱ', ∀ B ∈ ℱ', A ⊆ B → (v24.filter (· ∈ A)) ⊆ (v24.filter (· ∈ B)) :=
      fun _ _ _ _ hAB x hx ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hx).1, hAB (Finset.mem_filter.mp hx).2⟩
    have h0' : (v24.filter (· ∈ (∅ : Set ℍ))).card = 0 := by simp
    have h1' : (v24.filter (· ∈ ({v} : Set ℍ))).card = 1 := by
      have heq : v24.filter (· ∈ ({v} : Set ℍ)) = {v} := by
        ext x; simp only [Finset.mem_filter, Set.mem_singleton_iff, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨hv, rfl⟩⟩
      rw [heq, Finset.card_singleton]
    have h2' : (v24.filter (· ∈ convexHull ℝ ({v, w} : Set ℍ))).card = 2 := by
      have hsubvw : ({v, w} : Finset ℍ) ⊆ v24 := fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exacts [hv, hw24]
      have heq : v24.filter (· ∈ convexHull ℝ ({v, w} : Set ℍ)) = {v, w} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx24, hx⟩ ↦ by simpa using (hmem_v hsubvw x hx24).mp (by simpa using hx),
          fun h ↦ h.elim (fun h1 ↦ by subst h1; exact ⟨hv, subset_convexHull ℝ _ (by simp)⟩)
            (fun h2 ↦ by subst h2; exact ⟨hw24, subset_convexHull ℝ _ (by simp)⟩)⟩
      rw [heq, Finset.card_pair hvw_ne]
    have h3' : (v24.filter (· ∈ convexHull ℝ (T : Set ℍ))).card = 3 := by
      have heq : v24.filter (· ∈ convexHull ℝ (T : Set ℍ)) = T := by
        ext x; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hx24, hx⟩ ↦ (hmem_v hsub24_T x hx24).mp hx,
          fun hx ↦ ⟨hsub24_T hx, subset_convexHull ℝ _ hx⟩⟩
      rw [heq, (mem_triangles24_iff.mp hT).2.1]
    have h4' : (v24.filter (· ∈ convexHull ℝ (C : Set ℍ))).card = 6 := by
      obtain ⟨c, hc, hCc⟩ := mem_cells24_iff.mp hC
      have heq : v24.filter (· ∈ convexHull ℝ (C : Set ℍ)) = C := by
        ext x; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hx24, hx⟩ ↦ (hmem_v hsub24_C x hx24).mp hx,
          fun hx ↦ ⟨hsub24_C hx, subset_convexHull ℝ _ hx⟩⟩
      rw [heq, ← hCc, card_octahedralCell hc]
    have h5' : (v24.filter (· ∈ polytope24)).card = 24 := by
      have heq : v24.filter (· ∈ polytope24) = v24 := by
        ext x; simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, polytope24_def ▸ subset_convexHull ℝ _ hx⟩⟩
      rw [heq, card_v24]
    have match_eq {A : Set ℍ} (hA : A ∈ ({∅, {v}, convexHull ℝ ({v, w} : Set ℍ),
        convexHull ℝ (T : Set ℍ), convexHull ℝ (C : Set ℍ), polytope24} : Set (Set ℍ)))
        (hcA : (v24.filter (· ∈ A)).card = n) : F = A := by
      have hA_face : Convex.IsFace polytope24 A := by
        rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [hF0, hF1, hF2, hF3, hF4, hF5]
      have hA_in : A ∈ ℱ' := hsub hA
      have heq_f : v24.filter (· ∈ F) = v24.filter (· ∈ A) := by
        by_cases hFA : F = A
        · rw [hFA]
        · rcases hℱ'_chain hFℱ' hA_in hFA with h1 | h2
          · exact Finset.eq_of_subset_of_card_le (hV F hFℱ' A hA_in h1) (by rw [hcardF, hcA])
          · exact (Finset.eq_of_subset_of_card_le (hV A hA_in F hFℱ' h2)
              (by rw [hcardF, hcA])).symm
      have hF_face : Convex.IsFace polytope24 F := hℱ'_sub hFℱ'
      rw [polytope24_def] at hF_face hA_face
      have hF' := face_eq_convexHull_filter_local v24 F hF_face
      have hA' := face_eq_convexHull_filter_local v24 A hA_face
      rw [hF', hA', heq_f]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [match_eq (.inl rfl) (by convert h0')]; simp
    · rw [match_eq (.inr (.inl rfl)) (by convert h1')]; simp
    · rw [match_eq (.inr (.inr (.inl rfl))) (by convert h2')]; simp
    · rw [match_eq (.inr (.inr (.inr (.inl rfl)))) (by convert h3')]; simp
    · rw [match_eq (.inr (.inr (.inr (.inr (.inl rfl))))) (by convert h4')]; simp
    · rw [match_eq (.inr (.inr (.inr (.inr (.inr rfl))))) (by convert h5')]; simp


end Papers.arxiv_2602_06095
