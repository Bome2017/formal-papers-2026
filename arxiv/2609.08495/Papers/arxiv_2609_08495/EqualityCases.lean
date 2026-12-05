module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongmeng Xi, "A very short unified proof of
   Dar's conjecture and Log-Brunn--Minkowski in the plane", arXiv:2609.08495,
   https://arxiv.org/abs/2609.08495. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_08495/README.md.
-/

public import Papers.arxiv_2609_08495.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Equality Cases for the Planar $L_p$-Brunn--Minkowski Inequality (`arXiv:2609.08495`)

This module proves the two sufficient equality conditions for the main inequality in
`arXiv:2609.08495` (Theorem 1.1) using standard Lean axioms only:

1. **Dilate equality case**: If $K$ and $L$ are positive dilates in dilation position, then
   equality holds for every $p \in [-\infty, 0]$ and every $\mu > 0$.
2. **Parallelogram equality case**: When $\mu = 1$ and $|K| = |L|$, if $K$ and $L$ are
   parallelograms with parallel sides in dilation position, then equality holds for every
   $p \in [-\infty, 0]$, proved via $\mathrm{GL}_n(\mathbb{R})$-equivariance and axis-aligned
   rectangles.
3. **Non-vacuity**: Concrete non-dilate parallelograms $[0, 2] \times [0, 1/2]$ and
   $[0, 1] \times [0, 1]$ satisfy all hypotheses of the parallelogram equality case.
-/

public section

noncomputable section

open ConvexBody Filter MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_08495

/-! ### Helper lemmas for `lpMeanVal`, dilates, and support functions -/

/-- Commutativity of the scalar $L_p$-mean. -/
theorem lpMeanVal_comm (p : EReal) (a b : ℝ) : lpMeanVal p a b = lpMeanVal p b a := by
  rw [lpMeanVal_def, lpMeanVal_def]
  cases p with
  | bot => exact min_comm a b
  | top => exact max_comm a b
  | coe q =>
    change (if q = 0 then _ else if a ≤ 0 ∨ b ≤ 0 then 0 else _) =
      (if q = 0 then _ else if b ≤ 0 ∨ a ≤ 0 then 0 else _)
    split_ifs with hq h1 h2 h2
    · rw [mul_comm]
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [add_comm]

/-- Product identity `lpMeanVal p s 1 * lpMeanVal p s⁻¹ 1 = lpPrefactor p s / s` for `s > 0`. -/
theorem lpMeanVal_mul_inv {p : EReal} (hp : p ≤ 0) {s : ℝ} (hs : 0 < s) :
    lpMeanVal p s 1 * lpMeanVal p s⁻¹ 1 = lpPrefactor p s / s := by
  have hscale : lpMeanVal p s⁻¹ 1 * s = lpMeanVal p s 1 := by
    have h := lpMeanVal_mul_right hp (inv_nonneg.mpr hs.le) zero_le_one hs.le
    rw [inv_mul_cancel₀ hs.ne', one_mul, lpMeanVal_comm] at h; exact h.symm
  rw [lpPrefactor_def, sq, eq_div_iff hs.ne', mul_assoc, hscale]

private theorem innerSupportFun_smul_body {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) {c : ℝ} (hc : 0 ≤ c)
    (u : EuclideanSpace ℝ (Fin n)) :
    (c • K).innerSupportFun u = c * K.innerSupportFun u := by
  refine le_antisymm ?_ ?_
  · rw [ConvexBody.innerSupportFun_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (K.inner_le_innerSupportFun u hy) hc
  · obtain ⟨y, hy, hyEq⟩ := K.exists_mem_inner_eq_innerSupportFun u
    rw [← hyEq, ← real_inner_smul_left]
    exact (c • K).inner_le_innerSupportFun u (Set.smul_mem_smul_set hy)

private theorem volumeReal_smul_fin_two (c : ℝ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    volume.real ((c • K : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) =
      c ^ 2 * volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [ConvexBody.coe_smul, Measure.real, Measure.real, Measure.addHaar_smul,
    finrank_euclideanSpace_fin, abs_of_nonneg (sq_nonneg c), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg c)]

private theorem mem_lpMeanSet_iff_forall {n : ℕ} {p : EReal} (hp : p ≤ 0)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K) (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lpMeanSet p K L ↔
      ∀ w : EuclideanSpace ℝ (Fin n),
        ⟪x, w⟫ ≤ lpMeanVal p (K.innerSupportFun w) (L.innerSupportFun w) := by
  rw [mem_lpMeanSet_iff]
  refine ⟨fun hx w ↦ ?_, fun hx v ↦ hx v.1⟩
  by_cases hw : w = 0
  · rw [hw, inner_zero_right, innerSupportFun_zero, innerSupportFun_zero, lpMeanVal_self hp le_rfl]
  · have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ hnorm.ne']⟩
    have hw_eq : w = ‖w‖ • u.1 := by simp [u, smul_smul, mul_inv_cancel₀ hnorm.ne']
    have hKnn : 0 ≤ K.innerSupportFun u.1 := by simpa using K.inner_le_innerSupportFun u.1 h0K
    have hLnn : 0 ≤ L.innerSupportFun u.1 := by simpa using L.inner_le_innerSupportFun u.1 h0L
    rw [hw_eq, real_inner_smul_right, innerSupportFun_smul_of_nonneg K u.1 hnorm.le,
      innerSupportFun_smul_of_nonneg L u.1 hnorm.le, mul_comm ‖w‖ (K.innerSupportFun u.1),
      mul_comm ‖w‖ (L.innerSupportFun u.1), lpMeanVal_mul_right hp hKnn hLnn hnorm.le,
      mul_comm _ ‖w‖]
    exact mul_le_mul_of_nonneg_left (hx u) hnorm.le

private theorem interior_smul_body_nonempty {n : ℕ}
    {L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) {c : ℝ} (hc : 0 < c) :
    (interior ((c • L : ConvexBody _) : Set (EuclideanSpace ℝ (Fin n)))).Nonempty := by
  obtain ⟨y, hy⟩ := hL
  rw [ConvexBody.coe_smul]
  exact ⟨c • y, interior_maximal (Set.image_mono interior_subset)
    (isOpenMap_smul₀ hc.ne' _ isOpen_interior) ⟨y, hy, rfl⟩⟩

/-! ### Dilate equality case -/

/-- The $L_p$-mean body of a positive dilate `c • K` and `K` is `(lpMeanVal p c 1) • K`. -/
theorem lpMeanBody_smul_left_self {n : ℕ} {p : EReal} (hp : p ≤ 0)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
    {c : ℝ} (hc : 0 < c) :
    lpMeanBody p hp (c • K) K
        (by rw [← SetLike.mem_coe, ConvexBody.coe_smul]; exact ⟨0, h0, smul_zero c⟩) h0 =
      lpMeanVal p c 1 • K := by
  have hm : 0 < lpMeanVal p c 1 := lpMeanVal_pos hp hc zero_lt_one
  apply ConvexBody.ext
  rw [coe_lpMeanBody, lpMeanSet_def, ← Convex.wulffShape_innerSupportFun_eq (lpMeanVal p c 1 • K)]
  congr 1; ext v
  have hKnn : 0 ≤ K.innerSupportFun v.1 := by simpa using K.inner_le_innerSupportFun v.1 h0
  rw [innerSupportFun_smul_body K hc.le, innerSupportFun_smul_body K hm.le]
  simpa [one_mul] using lpMeanVal_mul_right hp hc.le zero_le_one hKnn

/-- A positive dilate `c • L` and `L` containing the origin are in dilation position. -/
theorem inDilationPosition_smul_self {n : ℕ} [NeZero n]
    {L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) {c : ℝ} (hc : 0 < c) :
    InDilationPosition (c • L) L := by
  rw [inDilationPosition_iff, relativeInradius_smul_self hL hc,
    relativeOutradius_smul_self hL hc, ConvexBody.coe_smul]
  exact ⟨by rw [← SetLike.mem_coe, ConvexBody.coe_smul]; exact ⟨0, h0L, smul_zero c⟩,
    h0L, Subset.rfl, Subset.rfl⟩

/-- Equality holds in the planar $L_p$-Brunn--Minkowski inequality when $K = c L$ with $c > 0$. -/
theorem main_lp_brunn_minkowski_eq_of_smul {p : EReal} (hp : p ≤ 0) {mu c : ℝ}
    (hmu : 0 < mu) (hc : 0 < c) (L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (h0L : (0 : EuclideanSpace ℝ (Fin 2)) ∈ L) :
    volume.real ((lpMeanBody p hp (c • L) L
        (by rw [← SetLike.mem_coe, ConvexBody.coe_smul]; exact ⟨0, h0L, smul_zero c⟩) h0L :
        ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) =
      min (lpPrefactor p (relativeInradius (c • L) L) *
            ((volume.real ((c • L : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) /
                relativeInradius (c • L) L +
              mu * volume.real (L : Set (EuclideanSpace ℝ (Fin 2)))) /
             (relativeInradius (c • L) L + mu)))
          (lpPrefactor p (relativeOutradius (c • L) L) *
            ((volume.real ((c • L : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) /
                relativeOutradius (c • L) L +
              mu * volume.real (L : Set (EuclideanSpace ℝ (Fin 2)))) /
             (relativeOutradius (c • L) L + mu))) := by
  rw [lpMeanBody_smul_left_self hp L h0L hc, volumeReal_smul_fin_two, ← lpPrefactor_def,
    relativeInradius_smul_self hL hc, relativeOutradius_smul_self hL hc, min_self,
    volumeReal_smul_fin_two]
  have hcm : c + mu ≠ 0 := by linarith
  have hfrac : (c ^ 2 * volume.real (L : Set (EuclideanSpace ℝ (Fin 2))) / c +
      mu * volume.real (L : Set (EuclideanSpace ℝ (Fin 2)))) / (c + mu) =
      volume.real (L : Set (EuclideanSpace ℝ (Fin 2))) := by field_simp [hc.ne', hcm]
  rw [hfrac]

/-- Equality holds in the planar $L_p$-Brunn--Minkowski inequality for any positive dilates
in dilation position. -/
theorem main_lp_brunn_minkowski_eq_of_dilate {p : EReal} (hp : p ≤ 0) {mu : ℝ} (hmu : 0 < mu)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hpos : InDilationPosition K L)
    (hdil : ∃ c : ℝ, 0 < c ∧ ∃ x : EuclideanSpace ℝ (Fin 2), K = x +ᵥ (c • L)) :
    volume.real ((lpMeanBody p hp K L (inDilationPosition_iff.mp hpos).1
        (inDilationPosition_iff.mp hpos).2.1 : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) =
      min (lpPrefactor p (relativeInradius K L) *
            ((volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) / relativeInradius K L +
              mu * volume.real (L : Set (EuclideanSpace ℝ (Fin 2)))) /
             (relativeInradius K L + mu)))
          (lpPrefactor p (relativeOutradius K L) *
            ((volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) / relativeOutradius K L +
              mu * volume.real (L : Set (EuclideanSpace ℝ (Fin 2)))) /
             (relativeOutradius K L + mu))) := by
  obtain ⟨c, hc, x, hKdef⟩ := hdil
  have hr : relativeInradius K L = c := by
    rw [hKdef, relativeInradius_vadd_left, relativeInradius_smul_self hL hc]
  have hR : relativeOutradius K L = c := by
    rw [hKdef, relativeOutradius_vadd_left x (interior_smul_body_nonempty hL hc) hL,
      relativeOutradius_smul_self hL hc]
  have hpos' := inDilationPosition_iff.mp hpos
  have hsub1 := hpos'.2.2.1; rw [hr] at hsub1
  have hsub2 := hpos'.2.2.2; rw [hR] at hsub2
  have hKeq : K = c • L := by
    apply ConvexBody.ext; rw [ConvexBody.coe_smul]; exact Subset.antisymm hsub2 hsub1
  have h0L : (0 : EuclideanSpace ℝ (Fin 2)) ∈ L := hpos'.2.1
  subst hKeq
  exact main_lp_brunn_minkowski_eq_of_smul hp hmu hc L hL h0L

/-! ### Linear equivariance under $\mathrm{GL}_n(\mathbb{R})$ -/

private theorem image_vadd_smul_linearEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    T '' (x +ᵥ (t • S)) = T x +ᵥ (t • (T '' S)) := by
  ext z; constructor
  · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    exact ⟨t • T y, ⟨T y, ⟨y, hy, rfl⟩, rfl⟩, by simp [vadd_eq_add]⟩
  · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x + t • y, ⟨t • y, ⟨y, hy, rfl⟩, rfl⟩, by simp [vadd_eq_add]⟩

/-- Relative inradius is invariant under simultaneous linear isomorphisms. -/
theorem relativeInradius_map_linearEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    relativeInradius (K.map T.toContinuousLinearEquiv.toContinuousLinearMap)
        (L.map T.toContinuousLinearEquiv.toContinuousLinearMap) =
      relativeInradius K L := by
  rw [relativeInradius_def, relativeInradius_def]; congr 1; ext t
  simp only [Set.mem_ofPred_eq, ConvexBody.coe_map]
  change (0 < t ∧ ∃ y, y +ᵥ (t • (T '' (L : Set _))) ⊆ T '' (K : Set _)) ↔ _
  refine and_congr_right fun _ ↦ ⟨fun ⟨y, hy⟩ ↦ ⟨T.symm y, fun z hz ↦ ?_⟩,
    fun ⟨x, hx⟩ ↦ ⟨T x, by rw [← image_vadd_smul_linearEquiv]; exact Set.image_mono hx⟩⟩
  have h1 : T z ∈ T '' (T.symm y +ᵥ (t • (L : Set _))) := ⟨z, hz, rfl⟩
  rw [image_vadd_smul_linearEquiv, T.apply_symm_apply] at h1
  obtain ⟨w, hw, hEq⟩ := hy h1; exact T.injective hEq ▸ hw

/-- Relative outradius is invariant under simultaneous linear isomorphisms. -/
theorem relativeOutradius_map_linearEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    relativeOutradius (K.map T.toContinuousLinearEquiv.toContinuousLinearMap)
        (L.map T.toContinuousLinearEquiv.toContinuousLinearMap) =
      relativeOutradius K L := by
  rw [relativeOutradius_def, relativeOutradius_def]; congr 1; ext t
  simp only [Set.mem_ofPred_eq, ConvexBody.coe_map]
  change (0 < t ∧ ∃ y, T '' (K : Set _) ⊆ y +ᵥ (t • (T '' (L : Set _)))) ↔ _
  refine and_congr_right fun _ ↦ ⟨fun ⟨y, hy⟩ ↦ ⟨T.symm y, fun z hz ↦ ?_⟩,
    fun ⟨x, hx⟩ ↦ ⟨T x, by rw [← image_vadd_smul_linearEquiv]; exact Set.image_mono hx⟩⟩
  have hmem := hy ⟨z, hz, rfl⟩
  rw [← T.apply_symm_apply y, ← image_vadd_smul_linearEquiv] at hmem
  obtain ⟨w, hw, hEq⟩ := hmem; exact T.injective hEq ▸ hw

/-- Dilation position is preserved by linear isomorphisms. -/
theorem inDilationPosition_map_linearEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))} (hpos : InDilationPosition K L) :
    InDilationPosition (K.map T.toContinuousLinearEquiv.toContinuousLinearMap)
      (L.map T.toContinuousLinearEquiv.toContinuousLinearMap) := by
  rw [inDilationPosition_iff] at hpos ⊢
  rw [relativeInradius_map_linearEquiv, relativeOutradius_map_linearEquiv]
  have hcoe : (T.toContinuousLinearEquiv.toContinuousLinearMap :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = T := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← SetLike.mem_coe, ConvexBody.coe_map, hcoe]; exact ⟨0, hpos.1, map_zero T⟩
  · rw [← SetLike.mem_coe, ConvexBody.coe_map, hcoe]; exact ⟨0, hpos.2.1, map_zero T⟩
  · rw [ConvexBody.coe_map, ConvexBody.coe_map, hcoe]
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨relativeInradius K L • y, hpos.2.2.1 ⟨y, hy, rfl⟩, map_smul T _ _⟩
  · rw [ConvexBody.coe_map, ConvexBody.coe_map, hcoe]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzEq⟩ := hpos.2.2.2 hy; dsimp only at hzEq
    exact ⟨T z, ⟨z, hz, rfl⟩, by dsimp only; rw [← map_smul, hzEq]⟩

private theorem innerSupportFun_map_clm {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n)) :
    (K.map f).innerSupportFun w = K.innerSupportFun (ContinuousLinearMap.adjoint f w) := by
  rw [innerSupportFun_def, innerSupportFun_def, ConvexBody.coe_map]; congr 1; ext t; constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, ContinuousLinearMap.adjoint_inner_right f y w⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨f y, ⟨y, hy, rfl⟩, (ContinuousLinearMap.adjoint_inner_right f y w).symm⟩

/-- The $L_p$-mean body is equivariant under linear isomorphisms. -/
theorem lpMeanBody_map_linearEquiv {n : ℕ} {p : EReal} (hp : p ≤ 0)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K) (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) :
    let f := T.toContinuousLinearEquiv.toContinuousLinearMap
    have h0K' : (0 : EuclideanSpace ℝ (Fin n)) ∈ K.map f := by
      rw [← SetLike.mem_coe, ConvexBody.coe_map]; exact ⟨0, h0K, map_zero f⟩
    have h0L' : (0 : EuclideanSpace ℝ (Fin n)) ∈ L.map f := by
      rw [← SetLike.mem_coe, ConvexBody.coe_map]; exact ⟨0, h0L, map_zero f⟩
    (lpMeanBody p hp K L h0K h0L).map f = lpMeanBody p hp (K.map f) (L.map f) h0K' h0L' := by
  intro f h0K' h0L'
  let g := T.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hadj_fg : ∀ w, ContinuousLinearMap.adjoint f (ContinuousLinearMap.adjoint g w) = w := by
    intro w; apply ext_inner_left ℝ; intro u
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (⟪·, w⟫) (T.symm_apply_apply u)
  apply ConvexBody.ext; ext y
  rw [ConvexBody.coe_map, coe_lpMeanBody, coe_lpMeanBody]; constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_lpMeanSet_iff_forall hp h0K' h0L']; intro w
    rw [innerSupportFun_map_clm, innerSupportFun_map_clm,
      ← ContinuousLinearMap.adjoint_inner_right f x w]
    exact (mem_lpMeanSet_iff_forall hp h0K h0L).mp hx (ContinuousLinearMap.adjoint f w)
  · intro hy
    refine ⟨g y, (mem_lpMeanSet_iff_forall hp h0K h0L).mpr fun u ↦ ?_, T.apply_symm_apply y⟩
    have h1 := (mem_lpMeanSet_iff_forall hp h0K' h0L').mp hy (ContinuousLinearMap.adjoint g u)
    rw [innerSupportFun_map_clm, innerSupportFun_map_clm, hadj_fg,
      ContinuousLinearMap.adjoint_inner_right] at h1
    exact h1

/-- Volume scales by `|det T|` under a linear isomorphism. -/
theorem volumeReal_map_linearEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    volume.real ((K.map T.toContinuousLinearEquiv.toContinuousLinearMap : ConvexBody _) :
        Set (EuclideanSpace ℝ (Fin n))) =
      |LinearMap.det T.toLinearMap| * volume.real (K : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [ConvexBody.coe_map, Measure.real, Measure.real]
  have hcoe : (T.toContinuousLinearEquiv.toContinuousLinearMap :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = T.toLinearMap := rfl
  rw [hcoe, Measure.addHaar_image_linearMap volume T.toLinearMap (K : Set _),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

/-! ### Axis-aligned rectangles and the parallelogram equality case -/

private def axisRectSet (a₁ b₁ a₂ b₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc a₁ b₁ ∧ x 1 ∈ Icc a₂ b₂}

private def mkPt (x₀ x₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x₀, x₁]

private theorem mkPt_apply_zero (x₀ x₁ : ℝ) : mkPt x₀ x₁ 0 = x₀ := rfl
private theorem mkPt_apply_one (x₀ x₁ : ℝ) : mkPt x₀ x₁ 1 = x₁ := rfl

private theorem inner_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]

private theorem mul_le_max_of_mem_Icc {a b x w : ℝ} (hx : x ∈ Icc a b) :
    x * w ≤ max (a * w) (b * w) := by
  rcases le_total 0 w with hw | hw
  · exact (mul_le_mul_of_nonneg_right hx.2 hw).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_right hx.1 hw).trans (le_max_left _ _)

private theorem ite_mul_eq_max {a b w : ℝ} (hab : a ≤ b) :
    (if 0 ≤ w then b else a) * w = max (a * w) (b * w) := by
  split_ifs with hv
  · exact (max_eq_right (mul_le_mul_of_nonneg_right hab hv)).symm
  · exact (max_eq_left (mul_le_mul_of_nonpos_right hab (le_of_not_ge hv))).symm

private theorem volumeReal_axisRectSet {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    volume.real (axisRectSet a₁ b₁ a₂ b₂) = (b₁ - a₁) * (b₂ - a₂) := by
  have hpre : axisRectSet a₁ b₁ a₂ b₂ =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' Icc ![a₁, a₂] ![b₁, b₂] := by
    ext x
    simp only [axisRectSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def,
      Fin.forall_fin_two]
    change (a₁ ≤ x 0 ∧ x 0 ≤ b₁) ∧ (a₂ ≤ x 1 ∧ x 1 ≤ b₂) ↔
      (a₁ ≤ x 0 ∧ a₂ ≤ x 1) ∧ (x 0 ≤ b₁ ∧ x 1 ≤ b₂); tauto
  rw [hpre, Measure.real,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).measure_preimage
      measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi_toReal (by intro i; fin_cases i <;> simpa using ‹_›),
    Fin.prod_univ_two]; simp

private theorem interior_axisRectSet_nonempty {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    (interior (axisRectSet a₁ b₁ a₂ b₂)).Nonempty := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Ioo a₁ b₁ ∧ x 1 ∈ Ioo a₂ b₂}
  have hopen : IsOpen S :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hsub : S ⊆ axisRectSet a₁ b₁ a₂ b₂ :=
    fun _ hx ↦ ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩
  refine ⟨mkPt ((a₁ + b₁) / 2) ((a₂ + b₂) / 2), interior_maximal hsub hopen ?_⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [mkPt_apply_zero, mkPt_apply_one] <;> linarith

private theorem axisRect_translate_min_subset {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ}
    (ha : a₁ < b₁) (hb : a₂ < b₂) (hc : c₁ < d₁) (hd : c₂ < d₂) :
    let t := min ((b₁ - a₁) / (d₁ - c₁)) ((b₂ - a₂) / (d₂ - c₂))
    mkPt (a₁ - t * c₁) (a₂ - t * c₂) +ᵥ (t • axisRectSet c₁ d₁ c₂ d₂) ⊆
      axisRectSet a₁ b₁ a₂ b₂ := by
  intro t
  have ht : 0 < t := lt_min (div_pos (sub_pos.mpr ha) (sub_pos.mpr hc))
    (div_pos (sub_pos.mpr hb) (sub_pos.mpr hd))
  have h1 : t * (d₁ - c₁) ≤ b₁ - a₁ :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_pos.mpr hc).le).trans_eq
      (div_mul_cancel₀ _ (sub_pos.mpr hc).ne')
  have h2 : t * (d₂ - c₂) ≤ b₂ - a₂ :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_pos.mpr hd).le).trans_eq
      (div_mul_cancel₀ _ (sub_pos.mpr hd).ne')
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change a₁ ≤ (a₁ - t * c₁) + t * y 0; nlinarith [hy.1.1]
  · change (a₁ - t * c₁) + t * y 0 ≤ b₁; nlinarith [hy.1.2]
  · change a₂ ≤ (a₂ - t * c₂) + t * y 1; nlinarith [hy.2.1]
  · change (a₂ - t * c₂) + t * y 1 ≤ b₂; nlinarith [hy.2.2]

private theorem relativeInradius_axisRect
    {K L : ConvexBody (EuclideanSpace ℝ (Fin 2))} {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ}
    (ha : a₁ < b₁) (hb : a₂ < b₂) (hc : c₁ < d₁) (hd : c₂ < d₂)
    (hK : (K : Set (EuclideanSpace ℝ (Fin 2))) = axisRectSet a₁ b₁ a₂ b₂)
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))) = axisRectSet c₁ d₁ c₂ d₂) :
    relativeInradius K L = min ((b₁ - a₁) / (d₁ - c₁)) ((b₂ - a₂) / (d₂ - c₂)) := by
  set t₀ := min ((b₁ - a₁) / (d₁ - c₁)) ((b₂ - a₂) / (d₂ - c₂))
  have ht₀ : 0 < t₀ := lt_min (div_pos (sub_pos.mpr ha) (sub_pos.mpr hc))
    (div_pos (sub_pos.mpr hb) (sub_pos.mpr hd))
  have hsub := axisRect_translate_min_subset ha hb hc hd
  refine le_antisymm ?_ (le_relativeInradius (hL ▸ interior_axisRectSet_nonempty hc hd) ht₀
    (by rw [hK, hL]; exact hsub))
  rw [relativeInradius_def]
  refine csSup_le ⟨t₀, ht₀, mkPt (a₁ - t₀ * c₁) (a₂ - t₀ * c₂), by rw [hK, hL]; exact hsub⟩ ?_
  rintro t ⟨ht, x, hx⟩; rw [hK, hL] at hx
  have hlo := hx ⟨t • mkPt c₁ c₂, ⟨mkPt c₁ c₂, ⟨⟨le_rfl, hc.le⟩, ⟨le_rfl, hd.le⟩⟩, rfl⟩, rfl⟩
  have hhi := hx ⟨t • mkPt d₁ d₂, ⟨mkPt d₁ d₂, ⟨⟨hc.le, le_rfl⟩, ⟨hd.le, le_rfl⟩⟩, rfl⟩, rfl⟩
  have h0lo : a₁ ≤ x 0 + t * c₁ := hlo.1.1; have h0hi : x 0 + t * d₁ ≤ b₁ := hhi.1.2
  have h1lo : a₂ ≤ x 1 + t * c₂ := hlo.2.1; have h1hi : x 1 + t * d₂ ≤ b₂ := hhi.2.2
  exact le_min ((le_div_iff₀ (sub_pos.mpr hc)).mpr (by linarith))
    ((le_div_iff₀ (sub_pos.mpr hd)).mpr (by linarith))

private theorem relativeOutradius_axisRect
    {K L : ConvexBody (EuclideanSpace ℝ (Fin 2))} {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ}
    (ha : a₁ < b₁) (hb : a₂ < b₂) (hc : c₁ < d₁) (hd : c₂ < d₂)
    (hK : (K : Set (EuclideanSpace ℝ (Fin 2))) = axisRectSet a₁ b₁ a₂ b₂)
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))) = axisRectSet c₁ d₁ c₂ d₂) :
    relativeOutradius K L = max ((b₁ - a₁) / (d₁ - c₁)) ((b₂ - a₂) / (d₂ - c₂)) := by
  rw [relativeOutradius_eq_inv_relativeInradius (hK ▸ interior_axisRectSet_nonempty ha hb)
      (hL ▸ interior_axisRectSet_nonempty hc hd), relativeInradius_axisRect hc hd ha hb hL hK]
  set s₁ := (b₁ - a₁) / (d₁ - c₁); set s₂ := (b₂ - a₂) / (d₂ - c₂)
  have hs₁ : 0 < s₁ := div_pos (sub_pos.mpr ha) (sub_pos.mpr hc)
  have hs₂ : 0 < s₂ := div_pos (sub_pos.mpr hb) (sub_pos.mpr hd)
  rw [show (d₁ - c₁) / (b₁ - a₁) = s₁⁻¹ by simp [s₁],
    show (d₂ - c₂) / (b₂ - a₂) = s₂⁻¹ by simp [s₂]]
  rcases le_total s₁ s₂ with hle | hle
  · rw [max_eq_right hle, min_eq_right (inv_anti₀ hs₁ hle), inv_inv]
  · rw [max_eq_left hle, min_eq_left (inv_anti₀ hs₂ hle), inv_inv]

private theorem innerSupportFun_axisRect
    {L : ConvexBody (EuclideanSpace ℝ (Fin 2))} {c₁ d₁ c₂ d₂ : ℝ} (hc : c₁ ≤ d₁) (hd : c₂ ≤ d₂)
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))) = axisRectSet c₁ d₁ c₂ d₂)
    (v : EuclideanSpace ℝ (Fin 2)) :
    L.innerSupportFun v = max (c₁ * v 0) (d₁ * v 0) + max (c₂ * v 1) (d₂ * v 1) := by
  refine le_antisymm ?_ ?_
  · rw [ConvexBody.innerSupportFun_le_iff]
    intro x hx; rw [← SetLike.mem_coe, hL] at hx; rw [inner_fin_two]
    exact add_le_add (mul_le_max_of_mem_Icc hx.1) (mul_le_max_of_mem_Icc hx.2)
  · let x₀ : ℝ := if 0 ≤ v 0 then d₁ else c₁; let x₁ : ℝ := if 0 ≤ v 1 then d₂ else c₂
    have hmem : mkPt x₀ x₁ ∈ L := by
      rw [← SetLike.mem_coe, hL]
      refine ⟨?_, ?_⟩
      · simp only [mkPt_apply_zero, x₀]; split_ifs <;> exact ⟨by linarith, by linarith⟩
      · simp only [mkPt_apply_one, x₁]; split_ifs <;> exact ⟨by linarith, by linarith⟩
    have hle := L.inner_le_innerSupportFun v hmem
    rw [inner_fin_two, mkPt_apply_zero, mkPt_apply_one, ite_mul_eq_max hc, ite_mul_eq_max hd] at hle
    exact hle

private theorem axisRect_inDilationPosition_bounds
    {K L : ConvexBody (EuclideanSpace ℝ (Fin 2))} {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ}
    (ha : a₁ < b₁) (hb : a₂ < b₂) (hc : c₁ < d₁) (hd : c₂ < d₂)
    (hK : (K : Set (EuclideanSpace ℝ (Fin 2))) = axisRectSet a₁ b₁ a₂ b₂)
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))) = axisRectSet c₁ d₁ c₂ d₂)
    (hpos : InDilationPosition K L) :
    let s₁ := (b₁ - a₁) / (d₁ - c₁)
    let s₂ := (b₂ - a₂) / (d₂ - c₂)
    a₁ = s₁ * c₁ ∧ b₁ = s₁ * d₁ ∧ a₂ = s₂ * c₂ ∧ b₂ = s₂ * d₂ := by
  intro s₁ s₂
  have hpos' := inDilationPosition_iff.mp hpos
  have hsub1 : min s₁ s₂ • axisRectSet c₁ d₁ c₂ d₂ ⊆ axisRectSet a₁ b₁ a₂ b₂ := by
    rw [← hK, ← hL, ← relativeInradius_axisRect ha hb hc hd hK hL]; exact hpos'.2.2.1
  have hsub2 : axisRectSet a₁ b₁ a₂ b₂ ⊆ max s₁ s₂ • axisRectSet c₁ d₁ c₂ d₂ := by
    rw [← hK, ← hL, ← relativeOutradius_axisRect ha hb hc hd hK hL]; exact hpos'.2.2.2
  have hlen1 : s₁ * (d₁ - c₁) = b₁ - a₁ := div_mul_cancel₀ _ (sub_pos.mpr hc).ne'
  have hlen2 : s₂ * (d₂ - c₂) = b₂ - a₂ := div_mul_cancel₀ _ (sub_pos.mpr hd).ne'
  have hlo1 := hsub1 ⟨mkPt c₁ c₂, ⟨⟨le_rfl, hc.le⟩, ⟨le_rfl, hd.le⟩⟩, rfl⟩
  have hhi1 := hsub1 ⟨mkPt d₁ d₂, ⟨⟨hc.le, le_rfl⟩, ⟨hd.le, le_rfl⟩⟩, rfl⟩
  have hmax : ∀ z ∈ axisRectSet a₁ b₁ a₂ b₂,
      max s₁ s₂ * c₁ ≤ z 0 ∧ z 0 ≤ max s₁ s₂ * d₁ ∧
      max s₁ s₂ * c₂ ≤ z 1 ∧ z 1 ≤ max s₁ s₂ * d₂ := fun z hz ↦ by
    obtain ⟨u, hu, huEq⟩ := hsub2 hz
    have hmp : 0 < max s₁ s₂ := lt_max_of_lt_left (div_pos (sub_pos.mpr ha) (sub_pos.mpr hc))
    have h0 : max s₁ s₂ * u 0 = z 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) huEq
    have h1 : max s₁ s₂ * u 1 = z 1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) huEq
    exact ⟨by nlinarith [hu.1.1], by nlinarith [hu.1.2],
      by nlinarith [hu.2.1], by nlinarith [hu.2.2]⟩
  have hlo2 := hmax (mkPt a₁ a₂) ⟨⟨le_rfl, ha.le⟩, ⟨le_rfl, hb.le⟩⟩
  have hhi2 := hmax (mkPt b₁ b₂) ⟨⟨ha.le, le_rfl⟩, ⟨hb.le, le_rfl⟩⟩
  have ha1_le : a₁ ≤ min s₁ s₂ * c₁ := hlo1.1.1; have hb1_ge : min s₁ s₂ * d₁ ≤ b₁ := hhi1.1.2
  have ha2_le : a₂ ≤ min s₁ s₂ * c₂ := hlo1.2.1; have hb2_ge : min s₁ s₂ * d₂ ≤ b₂ := hhi1.2.2
  have ha1_ge : max s₁ s₂ * c₁ ≤ a₁ := hlo2.1; have hb1_le : b₁ ≤ max s₁ s₂ * d₁ := hhi2.2.1
  have ha2_ge : max s₁ s₂ * c₂ ≤ a₂ := hlo2.2.2.1; have hb2_le : b₂ ≤ max s₁ s₂ * d₂ := hhi2.2.2.2
  rcases le_total s₁ s₂ with hle | hle
  · rw [min_eq_left hle] at ha1_le hb1_ge; rw [max_eq_right hle] at ha2_ge hb2_le
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [max_eq_left hle] at ha1_ge hb1_le; rw [min_eq_right hle] at ha2_le hb2_ge
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem lpMeanSet_axisRect {p : EReal} (hp : p ≤ 0)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin 2))} {c₁ d₁ c₂ d₂ s₁ s₂ : ℝ}
    (hc : c₁ < d₁) (hd : c₂ < d₂) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hc0 : c₁ ≤ 0) (hd0 : 0 ≤ d₁) (hc20 : c₂ ≤ 0) (hd20 : 0 ≤ d₂)
    (hK : (K : Set (EuclideanSpace ℝ (Fin 2))) =
      axisRectSet (s₁ * c₁) (s₁ * d₁) (s₂ * c₂) (s₂ * d₂))
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))) = axisRectSet c₁ d₁ c₂ d₂) :
    lpMeanSet p K L =
      axisRectSet (lpMeanVal p s₁ 1 * c₁) (lpMeanVal p s₁ 1 * d₁)
        (lpMeanVal p s₂ 1 * c₂) (lpMeanVal p s₂ 1 * d₂) := by
  have h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K := by
    rw [← SetLike.mem_coe, hK]
    exact ⟨⟨mul_nonpos_of_nonneg_of_nonpos hs₁.le hc0, mul_nonneg hs₁.le hd0⟩,
      ⟨mul_nonpos_of_nonneg_of_nonpos hs₂.le hc20, mul_nonneg hs₂.le hd20⟩⟩
  have h0L : (0 : EuclideanSpace ℝ (Fin 2)) ∈ L := by
    rw [← SetLike.mem_coe, hL]; exact ⟨⟨hc0, hd0⟩, ⟨hc20, hd20⟩⟩
  have hm₁ : 0 < lpMeanVal p s₁ 1 := lpMeanVal_pos hp hs₁ zero_lt_one
  have hm₂ : 0 < lpMeanVal p s₂ 1 := lpMeanVal_pos hp hs₂ zero_lt_one
  have hsuppK : ∀ w : EuclideanSpace ℝ (Fin 2), K.innerSupportFun w =
      s₁ * max (c₁ * w 0) (d₁ * w 0) + s₂ * max (c₂ * w 1) (d₂ * w 1) := fun w ↦ by
    rw [innerSupportFun_axisRect (mul_le_mul_of_nonneg_left hc.le hs₁.le)
      (mul_le_mul_of_nonneg_left hd.le hs₂.le) hK w, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
      mul_max_of_nonneg _ _ hs₁.le, mul_max_of_nonneg _ _ hs₂.le]
  have hsuppL : ∀ w : EuclideanSpace ℝ (Fin 2),
      L.innerSupportFun w = max (c₁ * w 0) (d₁ * w 0) + max (c₂ * w 1) (d₂ * w 1) := fun w ↦
    innerSupportFun_axisRect hc.le hd.le hL w
  have hsc : ∀ {s r : ℝ}, 0 < s → 0 ≤ r → lpMeanVal p (s * r) r = lpMeanVal p s 1 * r :=
    fun hs hr ↦ by simpa [one_mul] using lpMeanVal_mul_right hp hs.le zero_le_one hr
  ext x; rw [mem_lpMeanSet_iff_forall hp h0K h0L]; constructor
  · intro hx
    have hE0 := hx (mkPt 1 0); have hN0 := hx (mkPt (-1) 0)
    have hE1 := hx (mkPt 0 1); have hN1 := hx (mkPt 0 (-1))
    rw [inner_fin_two, hsuppK, hsuppL] at hE0 hN0 hE1 hN1
    simp only [mkPt_apply_zero, mkPt_apply_one, mul_zero, max_self, add_zero, zero_add,
      mul_one, mul_neg_one, max_eq_right hc.le, max_eq_left (neg_le_neg hc.le),
      max_eq_right hd.le, max_eq_left (neg_le_neg hd.le)] at hE0 hN0 hE1 hN1
    rw [hsc hs₁ hd0] at hE0; rw [hsc hs₁ (neg_nonneg.mpr hc0)] at hN0
    rw [hsc hs₂ hd20] at hE1; rw [hsc hs₂ (neg_nonneg.mpr hc20)] at hN1
    exact ⟨⟨by linarith, hE0⟩, ⟨by linarith, hE1⟩⟩
  · intro hx w
    rw [inner_fin_two, hsuppK, hsuppL]
    set u₁ := max (c₁ * w 0) (d₁ * w 0); set u₂ := max (c₂ * w 1) (d₂ * w 1)
    have hu₁ : 0 ≤ u₁ := by
      simpa only [zero_mul] using mul_le_max_of_mem_Icc (x := 0) (w := w 0) ⟨hc0, hd0⟩
    have hu₂ : 0 ≤ u₂ := by
      simpa only [zero_mul] using mul_le_max_of_mem_Icc (x := 0) (w := w 1) ⟨hc20, hd20⟩
    have hx0 : x 0 * w 0 ≤ lpMeanVal p s₁ 1 * u₁ := by
      have h := mul_le_max_of_mem_Icc (w := w 0) hx.1
      rwa [mul_assoc, mul_assoc, ← mul_max_of_nonneg _ _ hm₁.le] at h
    have hx1 : x 1 * w 1 ≤ lpMeanVal p s₂ 1 * u₂ := by
      have h := mul_le_max_of_mem_Icc (w := w 1) hx.2
      rwa [mul_assoc, mul_assoc, ← mul_max_of_nonneg _ _ hm₂.le] at h
    calc x 0 * w 0 + x 1 * w 1
        ≤ lpMeanVal p s₁ 1 * u₁ + lpMeanVal p s₂ 1 * u₂ := add_le_add hx0 hx1
      _ = lpMeanVal p (s₁ * u₁) u₁ + lpMeanVal p (s₂ * u₂) u₂ := by
          rw [← hsc hs₁ hu₁, ← hsc hs₂ hu₂]
      _ ≤ lpMeanVal p (s₁ * u₁ + s₂ * u₂) (u₁ + u₂) :=
          lpMeanVal_superadd hp (mul_nonneg hs₁.le hu₁) (mul_nonneg hs₂.le hu₂) hu₁ hu₂

private theorem main_lp_eq_axisRect {p : EReal} (hp : p ≤ 0)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin 2))} {a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℝ}
    (ha : a₁ < b₁) (hb : a₂ < b₂) (hc : c₁ < d₁) (hd : c₂ < d₂)
    (hK : (K : Set (EuclideanSpace ℝ (Fin 2))) = axisRectSet a₁ b₁ a₂ b₂)
    (hL : (L : Set (EuclideanSpace ℝ (Fin 2))) = axisRectSet c₁ d₁ c₂ d₂)
    (hpos : InDilationPosition K L)
    (hvol : volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) =
      volume.real (L : Set (EuclideanSpace ℝ (Fin 2)))) :
    volume.real ((lpMeanBody p hp K L (inDilationPosition_iff.mp hpos).1
        (inDilationPosition_iff.mp hpos).2.1 : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) =
      min (lpPrefactor p (relativeInradius K L) *
            ((volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) / relativeInradius K L +
              1 * volume.real (L : Set (EuclideanSpace ℝ (Fin 2)))) /
             (relativeInradius K L + 1)))
          (lpPrefactor p (relativeOutradius K L) *
            ((volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) / relativeOutradius K L +
              1 * volume.real (L : Set (EuclideanSpace ℝ (Fin 2)))) /
             (relativeOutradius K L + 1))) := by
  set s₁ := (b₁ - a₁) / (d₁ - c₁); set s₂ := (b₂ - a₂) / (d₂ - c₂)
  have hs₁ : 0 < s₁ := div_pos (sub_pos.mpr ha) (sub_pos.mpr hc)
  have hs₂ : 0 < s₂ := div_pos (sub_pos.mpr hb) (sub_pos.mpr hd)
  obtain ⟨ha1, hb1, ha2, hb2⟩ := axisRect_inDilationPosition_bounds ha hb hc hd hK hL hpos
  have hpos' := inDilationPosition_iff.mp hpos
  have h0L' : (0 : EuclideanSpace ℝ (Fin 2)) ∈ axisRectSet c₁ d₁ c₂ d₂ := hL ▸ hpos'.2.1
  have hK' : (K : Set (EuclideanSpace ℝ (Fin 2))) =
      axisRectSet (s₁ * c₁) (s₁ * d₁) (s₂ * c₂) (s₂ * d₂) := by
    rw [hK]; exact congr (congr (congr (congrArg axisRectSet ha1) hb1) ha2) hb2
  have hvolL : volume.real (L : Set (EuclideanSpace ℝ (Fin 2))) = (d₁ - c₁) * (d₂ - c₂) := by
    rw [hL, volumeReal_axisRectSet hc.le hd.le]
  have hs12 : s₁ * s₂ = 1 := by
    have hmul : (b₁ - a₁) * (b₂ - a₂) = (d₁ - c₁) * (d₂ - c₂) := by
      rw [← volumeReal_axisRectSet ha.le hb.le, ← hK, hvol, hvolL]
    dsimp [s₁, s₂]; field_simp [(sub_pos.mpr hc).ne', (sub_pos.mpr hd).ne']; exact hmul
  have hm₁ : 0 < lpMeanVal p s₁ 1 := lpMeanVal_pos hp hs₁ zero_lt_one
  have hm₂ : 0 < lpMeanVal p s₂ 1 := lpMeanVal_pos hp hs₂ zero_lt_one
  have hLHS : volume.real ((lpMeanBody p hp K L hpos'.1 hpos'.2.1 : ConvexBody _) :
      Set (EuclideanSpace ℝ (Fin 2))) =
      lpMeanVal p s₁ 1 * lpMeanVal p s₂ 1 * volume.real (L : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_lpMeanBody, lpMeanSet_axisRect hp hc hd hs₁ hs₂ h0L'.1.1 h0L'.1.2 h0L'.2.1 h0L'.2.2
      hK' hL, volumeReal_axisRectSet (mul_le_mul_of_nonneg_left hc.le hm₁.le)
      (mul_le_mul_of_nonneg_left hd.le hm₂.le), hvolL]; ring
  have hrhs_at : ∀ t : ℝ, (t = s₁ ∨ t = s₂) →
      lpPrefactor p t * ((volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) / t +
        1 * volume.real (L : Set (EuclideanSpace ℝ (Fin 2)))) / (t + 1)) =
      lpMeanVal p s₁ 1 * lpMeanVal p s₂ 1 * volume.real (L : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro t ht
    have htpos : 0 < t := by rcases ht with rfl | rfl <;> assumption
    have ht1 : t + 1 ≠ 0 := by linarith
    have hsimp : (volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) / t +
        1 * volume.real (L : Set (EuclideanSpace ℝ (Fin 2)))) / (t + 1) =
        volume.real (L : Set (EuclideanSpace ℝ (Fin 2))) / t := by
      rw [hvol]; field_simp [htpos.ne', ht1]; ring
    rw [hsimp, mul_div_assoc', ← div_mul_eq_mul_div]
    rcases ht with rfl | rfl
    · rw [← lpMeanVal_mul_inv hp hs₁, ← eq_inv_of_mul_eq_one_right hs12]
    · rw [← lpMeanVal_mul_inv hp hs₂, ← eq_inv_of_mul_eq_one_left hs12, mul_comm (lpMeanVal p s₂ 1)]
  rw [hLHS, relativeInradius_axisRect ha hb hc hd hK hL,
    relativeOutradius_axisRect ha hb hc hd hK hL,
    hrhs_at (min s₁ s₂) (min_choice s₁ s₂), hrhs_at (max s₁ s₂) (max_choice s₁ s₂), min_self]

/-- Equality holds in the planar $L_p$-Brunn--Minkowski inequality with $\mu = 1$ when
$|K| = |L|$ and $K, L$ are parallelograms with parallel sides in dilation position. -/
theorem main_lp_brunn_minkowski_eq_of_parallelograms {p : EReal} (hp : p ≤ 0)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) (hpos : InDilationPosition K L)
    (hvol : volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) =
      volume.real (L : Set (EuclideanSpace ℝ (Fin 2))))
    (hpara : IsParallelogramWithParallelSides K L) :
    volume.real ((lpMeanBody p hp K L (inDilationPosition_iff.mp hpos).1
        (inDilationPosition_iff.mp hpos).2.1 : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) =
      min (lpPrefactor p (relativeInradius K L) *
            ((volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) / relativeInradius K L +
              1 * volume.real (L : Set (EuclideanSpace ℝ (Fin 2)))) /
             (relativeInradius K L + 1)))
          (lpPrefactor p (relativeOutradius K L) *
            ((volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) / relativeOutradius K L +
              1 * volume.real (L : Set (EuclideanSpace ℝ (Fin 2)))) /
             (relativeOutradius K L + 1))) := by
  obtain ⟨T, ⟨a₁, b₁, a₂, b₂, ha, hb, hTK⟩, ⟨c₁, d₁, c₂, d₂, hc, hd, hTL⟩⟩ :=
    (isParallelogramWithParallelSides_def K L).mp hpara
  let f := T.toContinuousLinearEquiv.toContinuousLinearMap
  have hK' : ((K.map f : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) =
      axisRectSet a₁ b₁ a₂ b₂ := by rw [ConvexBody.coe_map]; exact hTK
  have hL' : ((L.map f : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) =
      axisRectSet c₁ d₁ c₂ d₂ := by rw [ConvexBody.coe_map]; exact hTL
  have hpos' := inDilationPosition_map_linearEquiv T hpos
  have hvol' : volume.real ((K.map f : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) =
      volume.real ((L.map f : ConvexBody _) : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [volumeReal_map_linearEquiv T K, volumeReal_map_linearEquiv T L, hvol]
  have hdet_ne : |LinearMap.det T.toLinearMap| ≠ 0 :=
    abs_ne_zero.mpr (LinearMap.isUnit_det T.toLinearMap
      ⟨⟨T.toLinearMap, T.symm.toLinearMap, by ext x; simp, by ext x; simp⟩, rfl⟩).ne_zero
  have hmain := main_lp_eq_axisRect hp ha hb hc hd hK' hL' hpos' hvol'
  have h0K := (inDilationPosition_iff.mp hpos).1; have h0L := (inDilationPosition_iff.mp hpos).2.1
  have hmapM : lpMeanBody p hp (K.map f) (L.map f) (inDilationPosition_iff.mp hpos').1
      (inDilationPosition_iff.mp hpos').2.1 = (lpMeanBody p hp K L h0K h0L).map f :=
    (lpMeanBody_map_linearEquiv hp T K L h0K h0L).symm
  rw [hmapM, volumeReal_map_linearEquiv T, relativeInradius_map_linearEquiv T,
    relativeOutradius_map_linearEquiv T, volumeReal_map_linearEquiv T K,
    volumeReal_map_linearEquiv T L] at hmain
  have hfactor : ∀ t : ℝ,
      lpPrefactor p t *
        ((|LinearMap.det T.toLinearMap| * volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) / t +
          1 * (|LinearMap.det T.toLinearMap| *
            volume.real (L : Set (EuclideanSpace ℝ (Fin 2))))) / (t + 1)) =
      |LinearMap.det T.toLinearMap| * (lpPrefactor p t *
        ((volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) / t +
          1 * volume.real (L : Set (EuclideanSpace ℝ (Fin 2)))) / (t + 1))) := fun _ ↦ by ring
  rw [hfactor, hfactor, ← mul_min_of_nonneg _ _ (abs_nonneg _)] at hmain
  exact mul_left_cancel₀ hdet_ne hmain

/-! ### Non-vacuity witness for the parallelogram equality case -/

private def mkAxisRectBody {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := axisRectSet a₁ b₁ a₂ b₂
  convex' := fun _ hx _ hy _ _ hu hv huv ↦
    ⟨convex_Icc a₁ b₁ hx.1 hy.1 hu hv huv, convex_Icc a₂ b₂ hx.2 hy.2 hu hv huv⟩
  isCompact' := by
    have hpre : axisRectSet a₁ b₁ a₂ b₂ =
        (EuclideanSpace.equiv (Fin 2) ℝ).symm '' Icc ![a₁, a₂] ![b₁, b₂] := by
      ext x; constructor
      · intro hx
        refine ⟨![x 0, x 1], ⟨fun i ↦ ?_, fun i ↦ ?_⟩, by ext i; fin_cases i <;> rfl⟩
        · fin_cases i <;> first | exact hx.1.1 | exact hx.2.1
        · fin_cases i <;> first | exact hx.1.2 | exact hx.2.2
      · rintro ⟨y, hy, rfl⟩; exact ⟨⟨hy.1 0, hy.2 0⟩, ⟨hy.1 1, hy.2 1⟩⟩
    rw [hpre]; exact isCompact_Icc.image (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
  nonempty' := ⟨mkPt a₁ a₂, ⟨⟨le_rfl, h₁⟩, ⟨le_rfl, h₂⟩⟩⟩

/-- Non-vacuity witness: the rectangles `[0, 2] × [0, 1/2]` and `[0, 1] × [0, 1]` are non-dilate
parallelograms with parallel sides in dilation position of equal area, achieving equality in the
planar $L_p$-Brunn--Minkowski inequality with $\mu = 1$ for every $p \in [-\infty, 0]$. -/
theorem exists_non_dilate_parallelograms_eq :
    ∃ (K L : ConvexBody (EuclideanSpace ℝ (Fin 2))) (hpos : InDilationPosition K L),
      volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) =
        volume.real (L : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsParallelogramWithParallelSides K L ∧
      (¬ ∃ c : ℝ, 0 < c ∧ ∃ x : EuclideanSpace ℝ (Fin 2), K = x +ᵥ (c • L)) ∧
      ∀ (p : EReal) (hp : p ≤ 0),
        volume.real ((lpMeanBody p hp K L (inDilationPosition_iff.mp hpos).1
            (inDilationPosition_iff.mp hpos).2.1 : ConvexBody _) :
            Set (EuclideanSpace ℝ (Fin 2))) =
          min (lpPrefactor p (relativeInradius K L) *
                ((volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) / relativeInradius K L +
                  1 * volume.real (L : Set (EuclideanSpace ℝ (Fin 2)))) /
                 (relativeInradius K L + 1)))
              (lpPrefactor p (relativeOutradius K L) *
                ((volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) / relativeOutradius K L +
                  1 * volume.real (L : Set (EuclideanSpace ℝ (Fin 2)))) /
                 (relativeOutradius K L + 1))) := by
  let K := mkAxisRectBody (a₁ := 0) (b₁ := 2) (a₂ := 0) (b₂ := 1 / 2) (by norm_num) (by norm_num)
  let L := mkAxisRectBody (a₁ := 0) (b₁ := 1) (a₂ := 0) (b₂ := 1) (by norm_num) (by norm_num)
  have hK : (K : Set (EuclideanSpace ℝ (Fin 2))) = axisRectSet 0 2 0 (1 / 2) := rfl
  have hL : (L : Set (EuclideanSpace ℝ (Fin 2))) = axisRectSet 0 1 0 1 := rfl
  have hr : relativeInradius K L = 1 / 2 := by
    rw [relativeInradius_axisRect (by norm_num) (by norm_num) (by norm_num) (by norm_num) hK hL]
    norm_num
  have hR : relativeOutradius K L = 2 := by
    rw [relativeOutradius_axisRect (by norm_num) (by norm_num) (by norm_num) (by norm_num) hK hL]
    norm_num
  have hpos : InDilationPosition K L := by
    rw [inDilationPosition_iff, hr, hR, hK, hL]
    refine ⟨⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩,
      ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨⟨by change (0 : ℝ) ≤ (1 / 2 : ℝ) * y 0; linarith [hy.1.1],
        by change (1 / 2 : ℝ) * y 0 ≤ 2; linarith [hy.1.2]⟩,
        ⟨by change (0 : ℝ) ≤ (1 / 2 : ℝ) * y 1; linarith [hy.2.1],
        by change (1 / 2 : ℝ) * y 1 ≤ 1 / 2; linarith [hy.2.2]⟩⟩
    · intro x hx
      refine ⟨(2⁻¹ : ℝ) • x, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, by simp [smul_smul]⟩
      · change (0 : ℝ) ≤ 2⁻¹ * x 0; linarith [hx.1.1]
      · change 2⁻¹ * x 0 ≤ 1; linarith [hx.1.2]
      · change (0 : ℝ) ≤ 2⁻¹ * x 1; linarith [hx.2.1]
      · change 2⁻¹ * x 1 ≤ 1; linarith [hx.2.2]
  have hvol : volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) =
      volume.real (L : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hK, hL, volumeReal_axisRectSet (by norm_num) (by norm_num),
      volumeReal_axisRectSet (by norm_num) (by norm_num)]; norm_num
  have hpara : IsParallelogramWithParallelSides K L := by
    rw [isParallelogramWithParallelSides_def]
    exact ⟨LinearEquiv.refl ℝ _,
      ⟨0, 2, 0, 1 / 2, by norm_num, by norm_num, by rw [hK]; exact Set.image_id _⟩,
      ⟨0, 1, 0, 1, by norm_num, by norm_num, by rw [hL]; exact Set.image_id _⟩⟩
  have hnotdil : ¬ ∃ c : ℝ, 0 < c ∧ ∃ x : EuclideanSpace ℝ (Fin 2), K = x +ᵥ (c • L) := by
    rintro ⟨c, hc, x, hEq⟩
    have hLint := hL ▸ interior_axisRectSet_nonempty (a₁ := 0) (b₁ := 1) (a₂ := 0) (b₂ := 1)
      (by norm_num) (by norm_num)
    have hr_c : relativeInradius K L = c := by
      rw [hEq, relativeInradius_vadd_left, relativeInradius_smul_self hLint hc]
    have hR_c : relativeOutradius K L = c := by
      rw [hEq, relativeOutradius_vadd_left x (interior_smul_body_nonempty hLint hc) hLint,
        relativeOutradius_smul_self hLint hc]
    linarith
  exact ⟨K, L, hpos, hvol, hpara, hnotdil,
    fun p hp ↦ main_lp_brunn_minkowski_eq_of_parallelograms hp K L hpos hvol hpara⟩

end Papers.arxiv_2609_08495
