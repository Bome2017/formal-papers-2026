module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Fradelizi, Auttawich Manui, Cheikh
   Saliou Ndiaye, Artem Zvavitch, "Volume and Projection Inequalities II: Determinants and
   $L_p$-Sums", arXiv:2608.24081, https://arxiv.org/abs/2608.24081. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24081.LpProjectionStrong
public import Papers.arxiv_2608_24081.PlanarChord

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Affirmative Planar Weak $L_p$ Projection Inequality ($1 \le p \le 2$)

This module formalizes Question B (`ques:ratio-Lp-zonoid_weak`) and proves the affirmative planar
weak $L_p$ projection theorem (`thm:ratio-Lp-zonoidwekk`) for all $1 \le p \le 2$ from
Sections 1.1 and 2.2 of *Volume and Projection Inequalities II: Determinants and $L_p$-Sums*
(`arXiv:2608.24081`), under standard Lean axioms:

1. **Question B (`WeakLpProjectionQuestion`)**: whether every pair of $L_p$-zonoids
   $A, B \subset \mathbb{R}^n$ and unit vector $u \in S^{n - 1}$ satisfies
   $|A| / |P_{u^\perp} A| \le |A \oplus_p B| / |P_{u^\perp}(A \oplus_p B)|$.
2. **Unified planar reduction ($1 \le p \le 2$)**: rotation to $u = e_2$, Hausdorff approximation of
   $B$ by $L_p$-zonotopes (with degenerate zero-projection handling via
   `volume_real_eq_zero_of_projArea_e1_eq_zero`), induction on the number of generating segments,
   and either inclusion invariance (vertical segments) or unit-determinant shear
   $S(x, y) = (x, y - (\beta / \alpha) x)$ reduction to horizontal segment addition.
3. **Horizontal segment step**: at $p = 1$ via `ConvexBody.volume_real_add_smul_symmSegment` and the
   circumscribed box inequality $|K| \le |P_{\mathbb{R}e_1} K| \, |P_{\mathbb{R}e_2} K|$; for
   $1 < p \le 2$ via `horizontal_segment_planar_section`.
4. **Non-vacuity witnesses (`lpProjection_weak_finTwo_witness`)**: explicit non-degenerate
   verifications with positive projection denominators for $p = 1$ and $p = 2$.

## Main declarations

- `Papers.arxiv_2608_24081.WeakLpProjectionQuestion`,
  `Papers.arxiv_2608_24081.weakLpProjectionQuestion_def`,
  `Papers.arxiv_2608_24081.weakLpProjectionQuestion_iff`
- `Papers.arxiv_2608_24081.lpProjection_weak_finTwo`,
  `Papers.arxiv_2608_24081.weakLpProjectionQuestion_finTwo`
- `Papers.arxiv_2608_24081.lpProjection_weak_finTwo_witness`

## Source correspondence

- Section 1.1 (, ,
  , L198–215): `WeakLpProjectionQuestion`,
  `lpProjection_weak_finTwo`, `weakLpProjectionQuestion_finTwo`.
- Section 2.2 (L1168–1203): unified planar proof via rotation, $L_p$-zonotope approximation,
  induction on segments, and unit-determinant shear reduction.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ENNReal Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2608_24081

/-! ### Question B: Weak $L_p$ Projection Problem -/

/-- Formal statement of Question B (`ques:ratio-Lp-zonoid_weak`): for exponent `p` and dimension
`n`, does every pair of $L_p$-zonoids $A, B \subset \mathbb{R}^n$ and unit direction
$u \in S^{n - 1}$ satisfy
$\mathrm{vol}_n(A) / \mathrm{vol}_{n - 1}(P_{u^\perp} A) \le
\mathrm{vol}_n(A \oplus_p B) / \mathrm{vol}_{n - 1}(P_{u^\perp}(A \oplus_p B))$? -/
def WeakLpProjectionQuestion (p : ℝ) (n : ℕ) : Prop :=
  ∀ (A B : ConvexBody (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n))
    (hA : IsLpZonoid p A) (hB : IsLpZonoid p B), ‖u‖ = 1 →
    volume.real (A : Set (EuclideanSpace ℝ (Fin n))) / A.projArea u ≤
      volume.real ((A.lpMinkowskiSum (one_le_ennrealOfReal hA.one_le) B
          hA.zero_mem hB.zero_mem : ConvexBody (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) /
      (A.lpMinkowskiSum (one_le_ennrealOfReal hA.one_le) B
        hA.zero_mem hB.zero_mem).projArea u

/-- Definitional unfolding of `WeakLpProjectionQuestion`. -/
theorem weakLpProjectionQuestion_def (p : ℝ) (n : ℕ) :
    WeakLpProjectionQuestion p n =
      (∀ (A B : ConvexBody (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n))
        (hA : IsLpZonoid p A) (hB : IsLpZonoid p B), ‖u‖ = 1 →
        volume.real (A : Set (EuclideanSpace ℝ (Fin n))) / A.projArea u ≤
          volume.real ((A.lpMinkowskiSum (one_le_ennrealOfReal hA.one_le) B
              hA.zero_mem hB.zero_mem : ConvexBody (EuclideanSpace ℝ (Fin n))) :
            Set (EuclideanSpace ℝ (Fin n))) /
          (A.lpMinkowskiSum (one_le_ennrealOfReal hA.one_le) B
            hA.zero_mem hB.zero_mem).projArea u) := by rfl

/-- Characterization of `WeakLpProjectionQuestion`. -/
@[simp, grind =]
theorem weakLpProjectionQuestion_iff {p : ℝ} {n : ℕ} :
    WeakLpProjectionQuestion p n ↔
      ∀ (A B : ConvexBody (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n))
        (hA : IsLpZonoid p A) (hB : IsLpZonoid p B), ‖u‖ = 1 →
        volume.real (A : Set (EuclideanSpace ℝ (Fin n))) / A.projArea u ≤
          volume.real ((A.lpMinkowskiSum (one_le_ennrealOfReal hA.one_le) B
              hA.zero_mem hB.zero_mem : ConvexBody (EuclideanSpace ℝ (Fin n))) :
            Set (EuclideanSpace ℝ (Fin n))) /
          (A.lpMinkowskiSum (one_le_ennrealOfReal hA.one_le) B
            hA.zero_mem hB.zero_mem).projArea u := Iff.rfl

/-! ### Algebraic properties of `lpMinkowskiSum` and linear invariance -/

private lemma eq_of_innerSupportFun_eq_wk {k : ℕ}
    {K L : ConvexBody (EuclideanSpace ℝ (Fin k))}
    (h : ∀ u : EuclideanSpace ℝ (Fin k), K.innerSupportFun u = L.innerSupportFun u) : K = L := by
  apply ConvexBody.eq_iff_supportFun_eq.mpr; ext φ
  set u : EuclideanSpace ℝ (Fin k) := (InnerProductSpace.toDual ℝ _).symm φ
  have hφ : φ = InnerProductSpace.toDual ℝ _ u :=
    ((InnerProductSpace.toDual ℝ _).apply_symm_apply φ).symm
  rw [hφ, ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ← ConvexBody.innerSupportFun_eq_supportFun_toDual, h u]

private lemma innerSupportFun_lpMinkowskiSum_real {k : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (A B : ConvexBody (EuclideanSpace ℝ (Fin k)))
    (h0A : (0 : EuclideanSpace ℝ (Fin k)) ∈ A) (h0B : (0 : EuclideanSpace ℝ (Fin k)) ∈ B)
    (u : EuclideanSpace ℝ (Fin k)) :
    (A.lpMinkowskiSum (one_le_ennrealOfReal hp) B h0A h0B).innerSupportFun u =
      (A.innerSupportFun u ^ p + B.innerSupportFun u ^ p) ^ (1 / p) := by
  rw [ConvexBody.innerSupportFun_lpMinkowskiSum,
    Convex.lpSupportFun_of_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (zero_lt_one.trans_le hp).le,
    Convex.supportFun_eq_innerSupportFun, Convex.supportFun_eq_innerSupportFun]

private lemma lpMinkowskiSum_congr_right {k : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (A : ConvexBody (EuclideanSpace ℝ (Fin k))) {B₁ B₂ : ConvexBody (EuclideanSpace ℝ (Fin k))}
    (hB : B₁ = B₂) (h0A : (0 : EuclideanSpace ℝ (Fin k)) ∈ A)
    (h0₁ : (0 : EuclideanSpace ℝ (Fin k)) ∈ B₁) (h0₂ : (0 : EuclideanSpace ℝ (Fin k)) ∈ B₂) :
    A.lpMinkowskiSum (one_le_ennrealOfReal hp) B₁ h0A h0₁ =
      A.lpMinkowskiSum (one_le_ennrealOfReal hp) B₂ h0A h0₂ := by
  subst hB; rfl

private lemma lpMinkowskiSum_zero_right {k : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (A : ConvexBody (EuclideanSpace ℝ (Fin k))) (h0A : (0 : EuclideanSpace ℝ (Fin k)) ∈ A) :
    A.lpMinkowskiSum (one_le_ennrealOfReal hp) 0 h0A rfl = A := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine eq_of_innerSupportFun_eq_wk fun u ↦ ?_
  have hAu : 0 ≤ A.innerSupportFun u := by simpa using A.inner_le_innerSupportFun u h0A
  rw [innerSupportFun_lpMinkowskiSum_real hp A 0 h0A rfl u,
    ConvexBody.innerSupportFun_eq_supportFun_toDual (0 : ConvexBody _), ConvexBody.supportFun_zero,
    Real.zero_rpow hp_pos.ne', add_zero, ← Real.rpow_mul hAu,
    mul_one_div_cancel hp_pos.ne', Real.rpow_one]

private lemma lpMinkowskiSum_assoc_wk {k : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (A B C : ConvexBody (EuclideanSpace ℝ (Fin k)))
    (h0A : (0 : EuclideanSpace ℝ (Fin k)) ∈ A) (h0B : (0 : EuclideanSpace ℝ (Fin k)) ∈ B)
    (h0C : (0 : EuclideanSpace ℝ (Fin k)) ∈ C)
    (h0AB : (0 : EuclideanSpace ℝ (Fin k)) ∈
      A.lpMinkowskiSum (one_le_ennrealOfReal hp) B h0A h0B)
    (h0BC : (0 : EuclideanSpace ℝ (Fin k)) ∈
      B.lpMinkowskiSum (one_le_ennrealOfReal hp) C h0B h0C) :
    (A.lpMinkowskiSum (one_le_ennrealOfReal hp) B h0A h0B).lpMinkowskiSum
        (one_le_ennrealOfReal hp) C h0AB h0C =
      A.lpMinkowskiSum (one_le_ennrealOfReal hp)
        (B.lpMinkowskiSum (one_le_ennrealOfReal hp) C h0B h0C) h0A h0BC := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine eq_of_innerSupportFun_eq_wk fun u ↦ ?_
  have ha : 0 ≤ A.innerSupportFun u := by simpa using A.inner_le_innerSupportFun u h0A
  have hb : 0 ≤ B.innerSupportFun u := by simpa using B.inner_le_innerSupportFun u h0B
  have hc : 0 ≤ C.innerSupportFun u := by simpa using C.inner_le_innerSupportFun u h0C
  rw [innerSupportFun_lpMinkowskiSum_real hp _ C h0AB h0C u,
    innerSupportFun_lpMinkowskiSum_real hp A B h0A h0B u,
    innerSupportFun_lpMinkowskiSum_real hp A _ h0A h0BC u,
    innerSupportFun_lpMinkowskiSum_real hp B C h0B h0C u,
    ← Real.rpow_mul (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)),
    ← Real.rpow_mul (add_nonneg (Real.rpow_nonneg hb _) (Real.rpow_nonneg hc _)),
    one_div_mul_cancel hp_pos.ne', Real.rpow_one, Real.rpow_one, add_assoc]

private lemma map_lpMinkowskiSum_wk {k : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (A B : ConvexBody (EuclideanSpace ℝ (Fin k)))
    (h0A : (0 : EuclideanSpace ℝ (Fin k)) ∈ A) (h0B : (0 : EuclideanSpace ℝ (Fin k)) ∈ B) :
    (A.lpMinkowskiSum (one_le_ennrealOfReal hp) B h0A h0B).map T =
      (A.map T).lpMinkowskiSum (one_le_ennrealOfReal hp) (B.map T)
        (zero_mem_map_convexBody T h0A) (zero_mem_map_convexBody T h0B) := by
  apply SetLike.coe_injective
  rw [ConvexBody.coe_map, ConvexBody.coe_lpMinkowskiSum, ConvexBody.coe_lpMinkowskiSum]
  change T.toLinearMap '' Convex.lpMinkowskiSum (ENNReal.ofReal p) (A : Set _) (B : Set _) = _
  have himg : ∀ K : ConvexBody (EuclideanSpace ℝ (Fin k)),
      (T.toLinearMap '' (K : Set _)) = ((K.map T : ConvexBody _) : Set _) := fun K ↦ by
    rw [ConvexBody.coe_map]; rfl
  rw [Convex.image_linearMap_lpMinkowskiSum (one_le_ennrealOfReal hp) T.toLinearMap
    A.isCompact.isBounded h0A B.isCompact.isBounded h0B, himg A, himg B]

private lemma volume_real_map_linearIsometryEquiv {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    volume.real ((K.map Q.toContinuousLinearEquiv.toContinuousLinearMap :
        ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) =
      volume.real (K : Set (EuclideanSpace ℝ (Fin n))) := by
  have himg : (Q.toContinuousLinearEquiv.toContinuousLinearMap '' (K : Set _)) =
      Q.symm ⁻¹' (K : Set _) := by
    ext y; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by
      have : Q x = y := hxy; rwa [← this, LinearIsometryEquiv.symm_apply_apply],
      fun hy ↦ ⟨Q.symm y, hy, Q.apply_symm_apply y⟩⟩
  rw [ConvexBody.coe_map, himg, measureReal_def, measureReal_def,
    Q.symm.measurePreserving.measure_preimage K.isClosed.measurableSet.nullMeasurableSet]

private lemma projArea_map_linearIsometryEquiv {n : ℕ}
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    (K.map Q.toContinuousLinearEquiv.toContinuousLinearMap).projArea (Q u) = K.projArea u := by
  let E := EuclideanSpace ℝ (Fin n)
  let Q_perp : (ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ Q u)ᗮ :=
    { toFun := fun y ↦ ⟨Q y.1, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, Q.inner_map_map]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add Q _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul Q _ _)
      invFun := fun z ↦ ⟨Q.symm z.1, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← Q.inner_map_map u (Q.symm z.1),
          Q.apply_symm_apply]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.2⟩
      left_inv := fun y ↦ Subtype.ext (Q.symm_apply_apply y.1)
      right_inv := fun z ↦ Subtype.ext (Q.apply_symm_apply z.1)
      norm_map' := fun y ↦ Q.norm_map y.1 }
  have hstar : ∀ x : E, (ℝ ∙ Q u)ᗮ.starProjection (Q x) = Q ((ℝ ∙ u)ᗮ.starProjection x) := by
    intro x
    have hz : Q ((ℝ ∙ u)ᗮ.starProjection x) ∈ (ℝ ∙ Q u)ᗮ :=
      (Q_perp ⟨(ℝ ∙ u)ᗮ.starProjection x, Submodule.starProjection_apply_mem _ x⟩).2
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (u := Q x) hz fun w hw ↦ ?_
    rw [← map_sub, show w = Q (Q.symm w) from (Q.apply_symm_apply w).symm, Q.inner_map_map]
    exact (Submodule.mem_orthogonal' _ _).1
      ((ℝ ∙ u)ᗮ.sub_starProjection_mem_orthogonal x) _ (Q_perp.symm ⟨w, hw⟩).2
  have hpre : Q_perp.symm ⁻¹'
      (Subtype.val ⁻¹' ((ℝ ∙ u)ᗮ.starProjection '' (K : Set E)) : Set (ℝ ∙ u)ᗮ) =
      (Subtype.val ⁻¹' ((ℝ ∙ Q u)ᗮ.starProjection ''
        ((K.map Q.toContinuousLinearEquiv.toContinuousLinearMap : ConvexBody E) : Set E)) :
        Set (ℝ ∙ Q u)ᗮ) := by
    ext z; simp only [Set.mem_preimage, Set.mem_image, ConvexBody.coe_map]
    constructor
    · rintro ⟨x, hx, hxz⟩; refine ⟨Q x, ⟨x, hx, rfl⟩, ?_⟩
      have hxz' : (ℝ ∙ u)ᗮ.starProjection x = Q.symm (z : E) := hxz
      rw [hstar x]; have hval := congrArg Q hxz'; rwa [Q.apply_symm_apply] at hval
    · rintro ⟨_, ⟨x, hx, rfl⟩, hxz⟩; refine ⟨x, hx, ?_⟩
      have hxz' : (ℝ ∙ Q u)ᗮ.starProjection (Q x) = (z : E) := hxz
      rw [hstar x] at hxz'; have hval := congrArg Q.symm hxz'; rwa [Q.symm_apply_apply] at hval
  have hcl : IsClosed (Subtype.val ⁻¹' ((ℝ ∙ u)ᗮ.starProjection '' (K : Set E)) :
      Set (ℝ ∙ u)ᗮ) :=
    (K.isCompact.image (ℝ ∙ u)ᗮ.starProjection.continuous).isClosed.preimage
      continuous_subtype_val
  rw [ConvexBody.projArea_def, ConvexBody.projArea_def, Q.norm_map, measureReal_def,
    measureReal_def, ← hpre,
    Q_perp.symm.measurePreserving.measure_preimage hcl.measurableSet.nullMeasurableSet]

/-! ### Planar rotation, shear invariance, and the `p = 1` horizontal segment case -/

private lemma neg_mem_symm {k : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin k))}
    (hsymm : -K = K) {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ K) : -x ∈ K := by
  have : -x ∈ -K := by simpa using hx
  rwa [hsymm] at this

private lemma neg_map_symm {k : ℕ} (T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
    {K : ConvexBody (EuclideanSpace ℝ (Fin k))} (hsymm : -K = K) : -(K.map T) = K.map T := by
  apply SetLike.coe_injective; rw [ConvexBody.coe_neg, ConvexBody.coe_map]
  ext z; simp only [Set.mem_neg, Set.mem_image]
  exact ⟨by rintro ⟨x, hx, hxz⟩; exact ⟨-x, neg_mem_symm hsymm hx, by rw [map_neg, hxz, neg_neg]⟩,
    by rintro ⟨x, hx, rfl⟩; exact ⟨-x, neg_mem_symm hsymm hx, by simp⟩⟩

private lemma innerSupportFun_map_eq {k : ℕ}
    (T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (K : ConvexBody (EuclideanSpace ℝ (Fin k))) (u v : EuclideanSpace ℝ (Fin k))
    (h : ∀ x : EuclideanSpace ℝ (Fin k), ⟪T x, u⟫ = ⟪x, v⟫) :
    (K.map T).innerSupportFun u = K.innerSupportFun v := by
  rw [ConvexBody.innerSupportFun_def, ConvexBody.innerSupportFun_def, ConvexBody.coe_map]
  congr 1; ext r; simp only [Set.mem_image]
  exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (h x).symm⟩,
    by rintro ⟨x, hx, rfl⟩; exact ⟨T x, ⟨x, hx, rfl⟩, h x⟩⟩

private def rotToE1 (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := vec2 (u 1 * x 0 - u 0 * x 1) (u 0 * x 0 + u 1 * x 1)
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

private lemma finTwo_unit_sq_wk {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    u 0 ^ 2 + u 1 ^ 2 = 1 := by
  have hsq := EuclideanSpace.norm_sq_eq u
  rw [hu, one_pow, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs] at hsq
  exact hsq.symm

private lemma rotToE1_norm {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) : ‖rotToE1 u x‖ = ‖x‖ := by
  have hsq : ‖rotToE1 u x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [rotToE1, LinearMap.coe_mk, AddHom.coe_mk, vec2_zero, vec2_one, Real.norm_eq_abs,
      sq_abs]
    calc (u 1 * x 0 - u 0 * x 1) ^ 2 + (u 0 * x 0 + u 1 * x 1) ^ 2
        = (u 0 ^ 2 + u 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by ring
      _ = x 0 ^ 2 + x 1 ^ 2 := by rw [finTwo_unit_sq_wk hu, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def orthMapToE1 {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (⟨rotToE1 u, rotToE1_norm hu⟩ :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearIsometryEquiv rfl

private lemma orthMapToE1_apply_self {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    orthMapToE1 hu u = e₁ := by
  have hu2 := finTwo_unit_sq_wk hu
  ext i; fin_cases i
  · change (rotToE1 u u) 0 = e₁ 0
    simp only [rotToE1, LinearMap.coe_mk, AddHom.coe_mk, vec2_zero, e₁_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte]; ring
  · change (rotToE1 u u) 1 = e₁ 1
    simp only [rotToE1, LinearMap.coe_mk, AddHom.coe_mk, vec2_one, e₁_apply, Fin.isValue,
      ↓reduceIte]; linarith

private def planarShear (c : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ vec2 (x 0) (x 1 - c * x 0)
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp; ring }

private lemma planarShear_apply (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarShear c x = vec2 (x 0) (x 1 - c * x 0) := rfl

private lemma det_planarShear (c : ℝ) : LinearMap.det (planarShear c).toLinearMap = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hm : ∀ i j : Fin 2, LinearMap.toMatrix b b (planarShear c).toLinearMap i j =
      planarShear c (EuclideanSpace.single j (1 : ℝ)) i := fun i j ↦ by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr]; rfl
  rw [hm 0 0, hm 1 1, hm 0 1, hm 1 0, planarShear_apply, planarShear_apply]; simp

private lemma volume_real_map_planarShear (c : ℝ) (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    volume.real ((K.map (planarShear c) : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) =
      volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [ConvexBody.coe_map, measureReal_def, measureReal_def]
  change (volume ((planarShear c).toLinearMap '' (K : Set _))).toReal = _
  rw [Measure.addHaar_image_linearMap, det_planarShear, abs_one, ENNReal.ofReal_one, one_mul]

private lemma projArea_e1_map_planarShear (c : ℝ)
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))} (hK : -K = K) :
    (K.map (planarShear c)).projArea e₁ = K.projArea e₁ := by
  rw [projArea_e1_eq_two_mul_innerSupportFun_e0 _ (neg_map_symm _ hK),
    projArea_e1_eq_two_mul_innerSupportFun_e0 _ hK,
    innerSupportFun_map_eq _ K e₀ e₀ fun x ↦ by simp [planarShear_apply]]

private lemma map_planarShear_symmSegment {α β : ℝ} (hα : α ≠ 0) :
    (ConvexBody.symmSegment (vec2 α β)).map (planarShear (β / α)) =
      ConvexBody.symmSegment (|α| • e₀) := by
  have hshear_v : planarShear (β / α) (vec2 α β) = α • e₀ := by
    ext i; fin_cases i
    · simp [planarShear_apply]
    · simp [planarShear_apply]; field_simp [hα]; ring
  have hseg_abs : ConvexBody.symmSegment (α • e₀) = ConvexBody.symmSegment (|α| • e₀) := by
    rcases le_or_gt 0 α with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_smul, ConvexBody.symmSegment_neg]
  rw [← hseg_abs]; apply SetLike.coe_injective
  rw [ConvexBody.coe_map, ConvexBody.coe_symmSegment, ConvexBody.coe_symmSegment]
  ext z; simp only [Set.mem_image, Set.mem_Icc]
  exact ⟨by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, by rw [map_smul, hshear_v]⟩,
    by rintro ⟨s, hs, rfl⟩; exact ⟨s • vec2 α β, ⟨s, hs, rfl⟩, by rw [map_smul, hshear_v]⟩⟩

private lemma projVol_orthHyperplaneProj_eq_projArea {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    K.projVol (ConvexBody.orthHyperplaneProj hu) = K.projArea u := by
  let P := ConvexBody.orthHyperplaneProj hu
  have hrange : LinearMap.range P.1.toLinearMap = (ℝ ∙ u)ᗮ := le_antisymm
    (by rintro _ ⟨x, rfl⟩; simp [P])
    (fun y hy ↦ ⟨y, by simpa [P] using Submodule.starProjection_eq_self_iff.mpr hy⟩)
  let eW : LinearMap.range P.1.toLinearMap ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ := LinearIsometryEquiv.ofEq _ _ hrange
  have hpre : eW.toMeasurableEquiv ⁻¹'
      (Subtype.val ⁻¹' ((ℝ ∙ u)ᗮ.starProjection '' (K : Set _)) : Set (ℝ ∙ u)ᗮ) =
      (Subtype.val ⁻¹' (P.1 '' (K : Set _)) : Set (LinearMap.range P.1.toLinearMap)) := by
    ext y; simp only [Set.mem_preimage, Set.mem_image, LinearIsometryEquiv.coe_toMeasurableEquiv]
    rfl
  rw [ConvexBody.projVol_def, ConvexBody.projArea_def, hu, one_mul, measureReal_def,
    measureReal_def, ← hpre,
    eW.measurePreserving.measure_preimage_equiv (f := eW.toMeasurableEquiv)]

private lemma smul_symmSegment (δ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    δ • ConvexBody.symmSegment v = ConvexBody.symmSegment (δ • v) := by
  apply SetLike.coe_injective
  rw [ConvexBody.coe_smul, ConvexBody.coe_symmSegment, ConvexBody.coe_symmSegment]
  ext z; simp only [Set.mem_smul_set, Set.mem_image, Set.mem_Icc]
  exact ⟨by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, smul_comm s δ v⟩,
    by rintro ⟨s, hs, rfl⟩; exact ⟨s • v, ⟨s, hs, rfl⟩, smul_comm δ s v⟩⟩

private def swapE0E1 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (⟨{ toFun := fun x ↦ vec2 (x 1) (x 0)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp },
    fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [add_comm])⟩ :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearIsometryEquiv rfl

private lemma projArea_e0_eq_two_mul_innerSupportFun_e1
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (hsymm : -K = K) :
    K.projArea e₀ = 2 * K.innerSupportFun e₁ := by
  have hswap_e0 : swapE0E1 e₀ = e₁ := by ext i; fin_cases i <;> simp [swapE0E1]
  rw [← projArea_map_linearIsometryEquiv swapE0E1 K e₀, hswap_e0,
    projArea_e1_eq_two_mul_innerSupportFun_e0 _ (neg_map_symm _ hsymm),
    innerSupportFun_map_eq _ K e₀ e₁ fun x ↦ by simp [swapE0E1]]

private lemma volume_real_le_projArea_mul
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (hsymm : -K = K) :
    volume.real (K : Set (EuclideanSpace ℝ (Fin 2))) ≤ K.projArea e₁ * K.projArea e₀ := by
  set a : ℝ := K.innerSupportFun e₀
  set b : ℝ := K.innerSupportFun e₁
  have h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K := by
    obtain ⟨x, hx⟩ := K.nonempty
    have h := K.convex hx (neg_mem_symm hsymm hx) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rwa [smul_neg, ← sub_eq_add_neg, sub_self] at h
  have ha : 0 ≤ a := by simpa [a] using K.inner_le_innerSupportFun e₀ h0K
  have hb : 0 ≤ b := by simpa [b] using K.inner_le_innerSupportFun e₁ h0K
  let φ : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmp : MeasurePreserving φ volume volume :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)).symm _
  have hsub : (K : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      φ '' (Set.Icc (-a) a ×ˢ Set.Icc (-b) b) := fun z hz ↦ by
    have hnz := neg_mem_symm hsymm hz
    have h1a : z 0 ≤ a := by simpa [a] using K.inner_le_innerSupportFun e₀ hz
    have h2a : -z 0 ≤ a := by simpa [a] using K.inner_le_innerSupportFun e₀ hnz
    have h1b : z 1 ≤ b := by simpa [b] using K.inner_le_innerSupportFun e₁ hz
    have h2b : -z 1 ≤ b := by simpa [b] using K.inner_le_innerSupportFun e₁ hnz
    exact ⟨(z 0, z 1), ⟨⟨by linarith, h1a⟩, ⟨by linarith, h1b⟩⟩, by ext i; fin_cases i <;> rfl⟩
  have hpre_eq : φ '' (Set.Icc (-a) a ×ˢ Set.Icc (-b) b) =
      φ.symm ⁻¹' (Set.Icc (-a) a ×ˢ Set.Icc (-b) b) := by
    ext z; simp only [Set.mem_image, Set.mem_preimage, Set.mem_prod, Prod.exists]
    exact ⟨by rintro ⟨x, y, hxy, rfl⟩; simpa using hxy,
      fun hz ↦ ⟨(φ.symm z).1, (φ.symm z).2, hz, φ.apply_symm_apply z⟩⟩
  have hbox_meas : MeasurableSet (Set.Icc (-a) a ×ˢ Set.Icc (-b) b) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hbox_lt : volume (φ '' (Set.Icc (-a) a ×ˢ Set.Icc (-b) b)) ≠ ⊤ := by
    rw [hpre_eq, hmp.symm.measure_preimage hbox_meas.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hle := measureReal_mono hsub hbox_lt
  simp_rw [measureReal_def] at hle
  rw [hpre_eq, hmp.symm.measure_preimage hbox_meas.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith),
    ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))] at hle
  rw [measureReal_def, projArea_e1_eq_two_mul_innerSupportFun_e0 K hsymm,
    projArea_e0_eq_two_mul_innerSupportFun_e1 K hsymm]
  dsimp only [a, b] at hle; linarith

private lemma horizontal_segment_planar_section_pOne
    {A : ConvexBody (EuclideanSpace ℝ (Fin 2))} (hA : IsLpZonoid 1 A)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    volume.real (A : Set (EuclideanSpace ℝ (Fin 2))) / A.projArea e₁ ≤
      volume.real ((A.lpMinkowskiSum (one_le_ennrealOfReal le_rfl)
          (ConvexBody.symmSegment (δ • e₀)) hA.zero_mem (zero_mem_symmSegment (δ • e₀)) :
        ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) /
      (A.lpMinkowskiSum (one_le_ennrealOfReal le_rfl) (ConvexBody.symmSegment (δ • e₀))
        hA.zero_mem (zero_mem_symmSegment (δ • e₀))).projArea e₁ := by
  let Aδ := A.lpMinkowskiSum (one_le_ennrealOfReal le_rfl)
    (ConvexBody.symmSegment (δ • e₀)) hA.zero_mem (zero_mem_symmSegment (δ • e₀))
  have hAδ_zonoid : IsLpZonoid 1 Aδ :=
    hA.lpMinkowskiSum le_rfl (isLpZonotope_symmSegment le_rfl (δ • e₀)).isLpZonoid
  have hAδ_eq : Aδ = A + δ • ConvexBody.symmSegment e₀ := by
    have hsum1 : Aδ = A + ConvexBody.symmSegment (δ • e₀) := by
      dsimp only [Aδ]
      convert ConvexBody.lpMinkowskiSum_one A (ConvexBody.symmSegment (δ • e₀))
        hA.zero_mem (zero_mem_symmSegment (δ • e₀))
      exact ENNReal.ofReal_one
    rw [hsum1, smul_symmSegment]
  have hvol_eq : volume.real (Aδ : Set (EuclideanSpace ℝ (Fin 2))) =
      volume.real (A : Set (EuclideanSpace ℝ (Fin 2))) + 2 * δ * A.projArea e₀ := by
    rw [hAδ_eq, ConvexBody.volume_real_add_smul_symmSegment A norm_e₀
      (ConvexBody.orthHyperplaneProj_apply_self norm_e₀) hδ,
      projVol_orthHyperplaneProj_eq_projArea A norm_e₀]
  have hproj_eq : Aδ.projArea e₁ = A.projArea e₁ + 2 * δ := by
    rw [projArea_e1_eq_two_mul_innerSupportFun_e0 Aδ hAδ_zonoid.neg_eq,
      projArea_e1_eq_two_mul_innerSupportFun_e0 A hA.neg_eq,
      innerSupportFun_lpMinkowskiSum_real le_rfl A (ConvexBody.symmSegment (δ • e₀))
        hA.zero_mem (zero_mem_symmSegment _) e₀,
      Real.rpow_one, Real.rpow_one, div_one, Real.rpow_one, ConvexBody.innerSupportFun_symmSegment,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_e₀, one_pow, mul_one,
      abs_of_nonneg hδ]
    ring
  rcases (ConvexBody.projArea_nonneg A e₁).eq_or_lt with hproj0 | hproj_pos
  · rw [volume_real_eq_zero_of_projArea_e1_eq_zero A hproj0.symm, zero_div]
    exact div_nonneg measureReal_nonneg (ConvexBody.projArea_nonneg Aδ e₁)
  · have hprojδ_pos : 0 < Aδ.projArea e₁ := by linarith
    have hbox := volume_real_le_projArea_mul A hA.neg_eq
    change volume.real (A : Set (EuclideanSpace ℝ (Fin 2))) / A.projArea e₁ ≤
      volume.real (Aδ : Set (EuclideanSpace ℝ (Fin 2))) / Aδ.projArea e₁
    rw [div_le_div_iff₀ hproj_pos hprojδ_pos, hvol_eq, hproj_eq]
    nlinarith

/-! ### Unified planar reduction and main theorem (`1 ≤ p ≤ 2`) -/

private lemma horizontal_segment_planar_section_le_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {A : ConvexBody (EuclideanSpace ℝ (Fin 2))} (hA : IsLpZonoid p A) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume.real (A : Set (EuclideanSpace ℝ (Fin 2))) / A.projArea e₁ ≤
      volume.real ((A.lpMinkowskiSum (one_le_ennrealOfReal hp1)
          (ConvexBody.symmSegment (δ • e₀)) hA.zero_mem (zero_mem_symmSegment (δ • e₀)) :
        ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) /
      (A.lpMinkowskiSum (one_le_ennrealOfReal hp1) (ConvexBody.symmSegment (δ • e₀))
        hA.zero_mem (zero_mem_symmSegment (δ • e₀))).projArea e₁ := by
  rcases hp1.eq_or_lt with rfl | hp_gt
  · exact horizontal_segment_planar_section_pOne hA hδ
  · exact horizontal_segment_planar_section hp_gt hp2 hA hδ

private lemma le_lpMinkowskiSum_left {k : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (A B : ConvexBody (EuclideanSpace ℝ (Fin k)))
    (h0A : (0 : EuclideanSpace ℝ (Fin k)) ∈ A) (h0B : (0 : EuclideanSpace ℝ (Fin k)) ∈ B) :
    A ≤ A.lpMinkowskiSum (one_le_ennrealOfReal hp) B h0A h0B := by
  change (A : Set (EuclideanSpace ℝ (Fin k))) ⊆
    ((A.lpMinkowskiSum (one_le_ennrealOfReal hp) B h0A h0B : ConvexBody _) : Set _)
  rw [ConvexBody.coe_lpMinkowskiSum]
  exact Convex.subset_lpMinkowskiSum_left (one_le_ennrealOfReal hp)
    A.isCompact.isBounded h0A B.isCompact.isBounded h0B

private lemma lpProjection_weak_finTwo_symmSegment {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {A : ConvexBody (EuclideanSpace ℝ (Fin 2))} (hA : IsLpZonoid p A)
    (w : EuclideanSpace ℝ (Fin 2)) :
    volume.real (A : Set (EuclideanSpace ℝ (Fin 2))) / A.projArea e₁ ≤
      volume.real ((A.lpMinkowskiSum (one_le_ennrealOfReal hp1)
          (ConvexBody.symmSegment w) hA.zero_mem (zero_mem_symmSegment w) :
        ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) /
      (A.lpMinkowskiSum (one_le_ennrealOfReal hp1) (ConvexBody.symmSegment w)
        hA.zero_mem (zero_mem_symmSegment w)).projArea e₁ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  let Aw := A.lpMinkowskiSum (one_le_ennrealOfReal hp1) (ConvexBody.symmSegment w)
    hA.zero_mem (zero_mem_symmSegment w)
  have hAw_zonoid : IsLpZonoid p Aw :=
    hA.lpMinkowskiSum hp1 (isLpZonotope_symmSegment hp1 w).isLpZonoid
  by_cases hα : w 0 = 0
  · have hvol : volume.real (A : Set (EuclideanSpace ℝ (Fin 2))) ≤
        volume.real (Aw : Set (EuclideanSpace ℝ (Fin 2))) :=
      measureReal_mono (le_lpMinkowskiSum_left hp1 A _ hA.zero_mem (zero_mem_symmSegment w))
        Aw.isCompact.measure_lt_top.ne
    have hproj : Aw.projArea e₁ = A.projArea e₁ := by
      have hAu : 0 ≤ A.innerSupportFun e₀ := by
        simpa using A.inner_le_innerSupportFun e₀ hA.zero_mem
      rw [projArea_e1_eq_two_mul_innerSupportFun_e0 Aw hAw_zonoid.neg_eq,
        projArea_e1_eq_two_mul_innerSupportFun_e0 A hA.neg_eq,
        innerSupportFun_lpMinkowskiSum_real hp1 A (ConvexBody.symmSegment w)
          hA.zero_mem (zero_mem_symmSegment w) e₀,
        ConvexBody.innerSupportFun_symmSegment, inner_e₀, hα, abs_zero,
        Real.zero_rpow hp_pos.ne', add_zero, ← Real.rpow_mul hAu,
        mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    change volume.real (A : Set (EuclideanSpace ℝ (Fin 2))) / A.projArea e₁ ≤
      volume.real (Aw : Set (EuclideanSpace ℝ (Fin 2))) / Aw.projArea e₁
    rw [hproj]
    exact div_le_div_of_nonneg_right hvol (ConvexBody.projArea_nonneg A e₁)
  · set α : ℝ := w 0
    set β : ℝ := w 1
    let S := planarShear (β / α)
    let A' := A.map S
    have hA' : IsLpZonoid p A' := hA.map S
    have hAwS_zonoid : IsLpZonoid p (Aw.map S) := hAw_zonoid.map S
    have hseg_map : (ConvexBody.symmSegment w).map S = ConvexBody.symmSegment (|α| • e₀) := by
      rw [eq_vec2 w]; exact map_planarShear_symmSegment hα
    have hAwS_eq : Aw.map S = A'.lpMinkowskiSum (one_le_ennrealOfReal hp1)
        (ConvexBody.symmSegment (|α| • e₀)) hA'.zero_mem (zero_mem_symmSegment (|α| • e₀)) := by
      dsimp only [Aw, A']
      rw [map_lpMinkowskiSum_wk hp1 S A (ConvexBody.symmSegment w)
        hA.zero_mem (zero_mem_symmSegment w)]
      exact lpMinkowskiSum_congr_right hp1 A' hseg_map hA'.zero_mem _ _
    have hLHS : volume.real (A : Set (EuclideanSpace ℝ (Fin 2))) / A.projArea e₁ =
        volume.real (A' : Set (EuclideanSpace ℝ (Fin 2))) / A'.projArea e₁ := by
      dsimp only [A']
      rw [volume_real_map_planarShear, projArea_e1_map_planarShear (β / α) hA.neg_eq]
    have hRHS : volume.real (Aw : Set (EuclideanSpace ℝ (Fin 2))) / Aw.projArea e₁ =
        volume.real ((A'.lpMinkowskiSum (one_le_ennrealOfReal hp1)
            (ConvexBody.symmSegment (|α| • e₀)) hA'.zero_mem (zero_mem_symmSegment (|α| • e₀)) :
          ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) /
        (A'.lpMinkowskiSum (one_le_ennrealOfReal hp1) (ConvexBody.symmSegment (|α| • e₀))
          hA'.zero_mem (zero_mem_symmSegment (|α| • e₀))).projArea e₁ := by
      rw [← hAwS_eq, volume_real_map_planarShear,
        projArea_e1_map_planarShear (β / α) hAw_zonoid.neg_eq]
    change volume.real (A : Set (EuclideanSpace ℝ (Fin 2))) / A.projArea e₁ ≤
      volume.real (Aw : Set (EuclideanSpace ℝ (Fin 2))) / Aw.projArea e₁
    rw [hLHS, hRHS]
    exact horizontal_segment_planar_section_le_two hp1 hp2 hA' (abs_nonneg α)

private lemma lpProjection_weak_finTwo_lpZonotope {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (N : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin 2))
    (A : ConvexBody (EuclideanSpace ℝ (Fin 2))) (hA : IsLpZonoid p A) :
    volume.real (A : Set (EuclideanSpace ℝ (Fin 2))) / A.projArea e₁ ≤
      volume.real ((A.lpMinkowskiSum (one_le_ennrealOfReal hp1) (lpZonotope hp1 v)
          hA.zero_mem (zero_mem_lpZonotope hp1 v) :
        ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) /
      (A.lpMinkowskiSum (one_le_ennrealOfReal hp1) (lpZonotope hp1 v)
        hA.zero_mem (zero_mem_lpZonotope hp1 v)).projArea e₁ := by
  induction N generalizing A with
  | zero =>
    rw [lpMinkowskiSum_congr_right hp1 A (lpZonotope_zero hp1 v) hA.zero_mem
      (zero_mem_lpZonotope hp1 v) rfl, lpMinkowskiSum_zero_right hp1 A hA.zero_mem]
  | succ m ih =>
    let A₁ := A.lpMinkowskiSum (one_le_ennrealOfReal hp1) (ConvexBody.symmSegment (v 0))
      hA.zero_mem (zero_mem_symmSegment (v 0))
    have hA₁ : IsLpZonoid p A₁ :=
      hA.lpMinkowskiSum hp1 (isLpZonotope_symmSegment hp1 (v 0)).isLpZonoid
    have hstep1 := lpProjection_weak_finTwo_symmSegment hp1 hp2 hA (v 0)
    have hstep2 := ih (Fin.tail v) A₁ hA₁
    have hsum_eq : A₁.lpMinkowskiSum (one_le_ennrealOfReal hp1) (lpZonotope hp1 (Fin.tail v))
        hA₁.zero_mem (zero_mem_lpZonotope hp1 (Fin.tail v)) =
        A.lpMinkowskiSum (one_le_ennrealOfReal hp1) (lpZonotope hp1 v)
          hA.zero_mem (zero_mem_lpZonotope hp1 v) := by
      have h0tail : (0 : EuclideanSpace ℝ (Fin 2)) ∈
          (ConvexBody.symmSegment (v 0)).lpMinkowskiSum (one_le_ennrealOfReal hp1)
            (lpZonotope hp1 (Fin.tail v)) (zero_mem_symmSegment (v 0))
            (zero_mem_lpZonotope hp1 (Fin.tail v)) :=
        lpZonotope_succ hp1 v ▸ zero_mem_lpZonotope hp1 v
      rw [lpMinkowskiSum_congr_right hp1 A (lpZonotope_succ hp1 v) hA.zero_mem
        (zero_mem_lpZonotope hp1 v) h0tail]
      exact lpMinkowskiSum_assoc_wk hp1 A (ConvexBody.symmSegment (v 0))
        (lpZonotope hp1 (Fin.tail v)) hA.zero_mem (zero_mem_symmSegment (v 0))
        (zero_mem_lpZonotope hp1 (Fin.tail v)) hA₁.zero_mem h0tail
    rw [hsum_eq] at hstep2
    exact hstep1.trans hstep2

private lemma lpProjection_weak_finTwo_e1 {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (A B : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hA : IsLpZonoid p A) (hB : IsLpZonoid p B) :
    volume.real (A : Set (EuclideanSpace ℝ (Fin 2))) / A.projArea e₁ ≤
      volume.real ((A.lpMinkowskiSum (one_le_ennrealOfReal hp1) B
          hA.zero_mem hB.zero_mem : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) /
      (A.lpMinkowskiSum (one_le_ennrealOfReal hp1) B
        hA.zero_mem hB.zero_mem).projArea e₁ := by
  let S_lim := A.lpMinkowskiSum (one_le_ennrealOfReal hp1) B hA.zero_mem hB.zero_mem
  rcases (ConvexBody.projArea_nonneg A e₁).eq_or_lt with hproj0 | hproj_pos
  · rw [volume_real_eq_zero_of_projArea_e1_eq_zero A hproj0.symm, zero_div]
    exact div_nonneg measureReal_nonneg (ConvexBody.projArea_nonneg S_lim e₁)
  · obtain ⟨P, hP, hlimP⟩ := mem_closure_iff_seq_limit.mp (isLpZonoid_iff.mp hB)
    let S : ℕ → ConvexBody (EuclideanSpace ℝ (Fin 2)) := fun n ↦
      A.lpMinkowskiSum (one_le_ennrealOfReal hp1) (P n) hA.zero_mem (hP n).zero_mem
    have hlimS : Tendsto S atTop (𝓝 S_lim) := by
      rw [tendsto_iff_dist_tendsto_zero] at hlimP ⊢
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hlimP
      simpa [S, S_lim] using dist_lpMinkowskiSum_le hp1 A A (P n) B
        hA.zero_mem hA.zero_mem (hP n).zero_mem hB.zero_mem
    have hlim_vol : Tendsto (fun n ↦ volume.real (S n : Set (EuclideanSpace ℝ (Fin 2)))) atTop
        (𝓝 (volume.real (S_lim : Set (EuclideanSpace ℝ (Fin 2))))) :=
      ConvexBody.continuous_volume_real.continuousAt.tendsto.comp hlimS
    have hlim_proj : Tendsto (fun n ↦ (S n).projArea e₁) atTop (𝓝 (S_lim.projArea e₁)) :=
      (continuous_projArea_left e₁).continuousAt.tendsto.comp hlimS
    have hS_lim_pos : 0 < S_lim.projArea e₁ := lt_of_lt_of_le hproj_pos
      (ConvexBody.projArea_mono (le_lpMinkowskiSum_left hp1 A B hA.zero_mem hB.zero_mem) e₁)
    refine ge_of_tendsto (hlim_vol.div hlim_proj hS_lim_pos.ne')
      (Eventually.of_forall fun n ↦ ?_)
    rcases isLpZonotope_iff.mp (hP n) with ⟨hp', N, v, hPn⟩
    dsimp only [Pi.div_apply]
    rw [show S n = A.lpMinkowskiSum (one_le_ennrealOfReal hp1) (lpZonotope hp1 v)
        hA.zero_mem (zero_mem_lpZonotope hp1 v) from
      lpMinkowskiSum_congr_right hp1 A hPn hA.zero_mem (hP n).zero_mem (zero_mem_lpZonotope hp1 v)]
    exact lpProjection_weak_finTwo_lpZonotope hp1 hp2 N v A hA

/-- **Affirmative Planar Weak $L_p$ Projection Inequality** (`thm:ratio-Lp-zonoidwekk`): for every
$1 \le p \le 2$, every pair of planar $L_p$-zonoids $A, B \subset \mathbb{R}^2$, and every unit
vector $u \in S^1$,
$\mathrm{vol}_2(A) / |P_{u^\perp} A| \le
\mathrm{vol}_2(A \oplus_p B) / |P_{u^\perp}(A \oplus_p B)|$. -/
theorem lpProjection_weak_finTwo {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (A B : ConvexBody (EuclideanSpace ℝ (Fin 2))) (u : EuclideanSpace ℝ (Fin 2))
    (hA : IsLpZonoid p A) (hB : IsLpZonoid p B) (hu : ‖u‖ = 1) :
    volume.real (A : Set (EuclideanSpace ℝ (Fin 2))) / A.projArea u ≤
      volume.real ((A.lpMinkowskiSum (one_le_ennrealOfReal hA.one_le) B
          hA.zero_mem hB.zero_mem : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) /
      (A.lpMinkowskiSum (one_le_ennrealOfReal hA.one_le) B
        hA.zero_mem hB.zero_mem).projArea u := by
  let Q := orthMapToE1 hu
  let QT := Q.toContinuousLinearEquiv.toContinuousLinearMap
  let A' := A.map QT
  let B' := B.map QT
  have hA' : IsLpZonoid p A' := hA.map QT
  have hB' : IsLpZonoid p B' := hB.map QT
  have hLHS : volume.real (A : Set (EuclideanSpace ℝ (Fin 2))) / A.projArea u =
      volume.real (A' : Set (EuclideanSpace ℝ (Fin 2))) / A'.projArea e₁ := by
    dsimp only [A']
    rw [← volume_real_map_linearIsometryEquiv Q A,
      ← projArea_map_linearIsometryEquiv Q A u, orthMapToE1_apply_self hu]
  have hRHS : volume.real ((A.lpMinkowskiSum (one_le_ennrealOfReal hA.one_le) B
        hA.zero_mem hB.zero_mem : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) /
      (A.lpMinkowskiSum (one_le_ennrealOfReal hA.one_le) B
        hA.zero_mem hB.zero_mem).projArea u =
      volume.real ((A'.lpMinkowskiSum (one_le_ennrealOfReal hp1) B'
        hA'.zero_mem hB'.zero_mem : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) /
      (A'.lpMinkowskiSum (one_le_ennrealOfReal hp1) B'
        hA'.zero_mem hB'.zero_mem).projArea e₁ := by
    rw [← volume_real_map_linearIsometryEquiv Q
        (A.lpMinkowskiSum (one_le_ennrealOfReal hp1) B hA.zero_mem hB.zero_mem),
      ← projArea_map_linearIsometryEquiv Q
        (A.lpMinkowskiSum (one_le_ennrealOfReal hp1) B hA.zero_mem hB.zero_mem) u,
      orthMapToE1_apply_self hu, map_lpMinkowskiSum_wk hp1 QT A B hA.zero_mem hB.zero_mem]
  rw [hLHS, hRHS]
  exact lpProjection_weak_finTwo_e1 hp1 hp2 A' B' hA' hB'

/-- Question B (`ques:ratio-Lp-zonoid_weak`) has an affirmative answer in dimension `n = 2` for
every `1 ≤ p ≤ 2` (`thm:ratio-Lp-zonoidwekk`). -/
theorem weakLpProjectionQuestion_finTwo {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    WeakLpProjectionQuestion p 2 :=
  fun A B u hA hB hu ↦ lpProjection_weak_finTwo hp1 hp2 A B u hA hB hu

/-! ### Non-vacuity witnesses -/

/-- Non-vacuity witnesses for `lpProjection_weak_finTwo` on non-degenerate planar $L_p$-zonoids
with strictly positive areas and projection denominators: the square `[-1, 1]^2` at `p = 1` and
the unit disk `unitBall 2` at `p = 2`. -/
theorem lpProjection_weak_finTwo_witness :
    let A₁ := lpZonotope (le_refl (1 : ℝ)) ![e₀, e₁]
    let B₁ := ConvexBody.symmSegment (e₀ + e₁)
    let A₂ := lpZonotope (by norm_num : (1 : ℝ) ≤ 2) ![e₀, e₁]
    let B₂ := lpZonotope (by norm_num : (1 : ℝ) ≤ 2) ![e₀ + e₁, e₁]
    IsLpZonoid 1 A₁ ∧ IsLpZonoid 1 B₁ ∧
      0 < volume.real (A₁ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      0 < A₁.projArea e₁ ∧
      0 < (A₁.lpMinkowskiSum (one_le_ennrealOfReal le_rfl) B₁
        (zero_mem_lpZonotope _ _) (zero_mem_symmSegment _)).projArea e₁ ∧
      volume.real (A₁ : Set (EuclideanSpace ℝ (Fin 2))) / A₁.projArea e₁ ≤
        volume.real ((A₁.lpMinkowskiSum (one_le_ennrealOfReal le_rfl) B₁
            (zero_mem_lpZonotope _ _) (zero_mem_symmSegment _) :
          ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) /
        (A₁.lpMinkowskiSum (one_le_ennrealOfReal le_rfl) B₁
          (zero_mem_lpZonotope _ _) (zero_mem_symmSegment _)).projArea e₁ ∧
    IsLpZonoid 2 A₂ ∧ IsLpZonoid 2 B₂ ∧
      0 < volume.real (A₂ : Set (EuclideanSpace ℝ (Fin 2))) ∧
      0 < A₂.projArea e₁ ∧
      0 < (A₂.lpMinkowskiSum (one_le_ennrealOfReal (by norm_num : (1 : ℝ) ≤ 2)) B₂
        (zero_mem_lpZonotope _ _) (zero_mem_lpZonotope _ _)).projArea e₁ ∧
      volume.real (A₂ : Set (EuclideanSpace ℝ (Fin 2))) / A₂.projArea e₁ ≤
        volume.real ((A₂.lpMinkowskiSum (one_le_ennrealOfReal (by norm_num : (1 : ℝ) ≤ 2)) B₂
            (zero_mem_lpZonotope _ _) (zero_mem_lpZonotope _ _) :
          ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) /
        (A₂.lpMinkowskiSum (one_le_ennrealOfReal (by norm_num : (1 : ℝ) ≤ 2)) B₂
          (zero_mem_lpZonotope _ _) (zero_mem_lpZonotope _ _)).projArea e₁ := by
  let A₁ := lpZonotope (le_refl (1 : ℝ)) ![e₀, e₁]
  let B₁ := ConvexBody.symmSegment (e₀ + e₁)
  let A₂ := lpZonotope (by norm_num : (1 : ℝ) ≤ 2) ![e₀, e₁]
  let B₂ := lpZonotope (by norm_num : (1 : ℝ) ≤ 2) ![e₀ + e₁, e₁]
  have hA₁ : IsLpZonoid 1 A₁ := (isLpZonotope_lpZonotope _ _).isLpZonoid
  have hB₁ : IsLpZonoid 1 B₁ := (isLpZonotope_symmSegment le_rfl _).isLpZonoid
  have hA₂ : IsLpZonoid 2 A₂ := (isLpZonotope_lpZonotope _ _).isLpZonoid
  have hB₂ : IsLpZonoid 2 B₂ := (isLpZonotope_lpZonotope _ _).isLpZonoid
  have hA₂_eq : A₂ = ConvexBody.unitBall 2 := by
    refine eq_of_innerSupportFun_eq_wk fun u ↦ ?_
    dsimp only [A₂]
    rw [innerSupportFun_lpZonotope, Fin.sum_univ_two, ConvexBody.innerSupportFun_unitBall,
      EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [real_inner_comm, Real.norm_eq_abs, sq_abs, Real.sqrt_eq_rpow]
  have hball_le_A₁ : ConvexBody.unitBall 2 ≤ A₁ := by
    refine ConvexBody.le_iff_forall_innerSupportFun_sphere_le.mpr fun u ↦ ?_
    dsimp only [A₁]
    rw [ConvexBody.innerSupportFun_unitBall, innerSupportFun_lpZonotope, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.rpow_one, div_one]
    rw [real_inner_comm u.1 e₀, real_inner_comm u.1 e₁, inner_e₀, inner_e₁]
    have hnorm : ‖u.1‖ ^ 2 ≤ (|u.1 0| + |u.1 1|) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      nlinarith [sq_abs (u.1 0), sq_abs (u.1 1), abs_nonneg (u.1 0), abs_nonneg (u.1 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hnorm
  have hV_ball : 0 < volume.real (ConvexBody.unitBall 2 : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [ConvexBody.volume_real_unitBall_eq 2]; exact ConvexBody.unitBallVol_pos 2
  have hVA₁ : 0 < volume.real (A₁ : Set (EuclideanSpace ℝ (Fin 2))) :=
    lt_of_lt_of_le hV_ball (measureReal_mono hball_le_A₁ A₁.isCompact.measure_lt_top.ne)
  have hVA₂ : 0 < volume.real (A₂ : Set (EuclideanSpace ℝ (Fin 2))) := by rw [hA₂_eq]; exact hV_ball
  have hPA₁ : 0 < A₁.projArea e₁ := by
    rw [projArea_e1_eq_two_mul_innerSupportFun_e0 A₁ hA₁.neg_eq]
    dsimp only [A₁]; rw [innerSupportFun_lpZonotope, Fin.sum_univ_two]; simp
  have hPA₂ : 0 < A₂.projArea e₁ := by
    rw [projArea_e1_eq_two_mul_innerSupportFun_e0 A₂ hA₂.neg_eq]
    dsimp only [A₂]; rw [innerSupportFun_lpZonotope, Fin.sum_univ_two]; simp
  have hPAB₁ := lt_of_lt_of_le hPA₁ (ConvexBody.projArea_mono
    (le_lpMinkowskiSum_left le_rfl A₁ B₁ (zero_mem_lpZonotope _ _) (zero_mem_symmSegment _)) e₁)
  have hPAB₂ := lt_of_lt_of_le hPA₂ (ConvexBody.projArea_mono
    (le_lpMinkowskiSum_left (by norm_num : (1 : ℝ) ≤ 2) A₂ B₂
      (zero_mem_lpZonotope _ _) (zero_mem_lpZonotope _ _)) e₁)
  exact ⟨hA₁, hB₁, hVA₁, hPA₁, hPAB₁,
    lpProjection_weak_finTwo le_rfl (by norm_num) A₁ B₁ e₁ hA₁ hB₁ norm_e₁,
    hA₂, hB₂, hVA₂, hPA₂, hPAB₂,
    lpProjection_weak_finTwo (by norm_num) le_rfl A₂ B₂ e₁ hA₂ hB₂ norm_e₁⟩

end Papers.arxiv_2608_24081
