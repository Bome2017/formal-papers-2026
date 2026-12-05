module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Grundbacher, Tomasz Kobos,
   "John-type decompositions for affinely-optimal positions of convex bodies", arXiv:2602.14847
   (v1), https://arxiv.org/abs/2602.14847. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14847.Defs
public import Papers.arxiv_2602_14847.SimplexGeometry

import Papers.arxiv_2602_14847.GeneralDecomp
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Optimal Homothetic Containment and Smooth John-Type Decomposition

Formalization of the two decomposition corollaries in Section 3 of
*John-type decompositions for affinely-optimal positions of convex bodies* (`arXiv:2602.14847v1`),
proved under standard Lean axioms from the general Ader-type decomposition theorem and its affine
equivariance:

1. **Optimal containment under homothety**: if a nonempty compact set `K` is contained in a
   nonnegative homothet `v +ᵥ (R • C)` of a convex body `C` and in no smaller nonnegative homothet
   `v' +ᵥ (R' • C)` (`0 ≤ R' < R`), then `0` lies in the convex hull of outer normals of common
   supporting hyperplanes of `K` and `v +ᵥ (R • C)`.
2. **John-type decomposition in the smooth case**: if `K ⊆ L` are convex bodies such that `K` is
   smooth and has maximal volume among all its affine images contained in `L`, then there exist at
   most `dim E ^ 2 + dim E` contact pairs `(y i, a i)` of `K` and `L` and positive weights `lam i`
   forming an operator decomposition of the identity with `∑ i, lam i • a i = 0`, proved via a
   maximal-volume simplex `S ⊆ K` and the general Ader decomposition for `S ⊆ K ⊆ L`.

## Main declarations

- **Common supporting outer normals**: `IsCommonSupportingOuterNormal`,
  `isCommonSupportingOuterNormal_def`, `isCommonSupportingOuterNormal_iff`,
  `IsContactPair.isCommonSupportingOuterNormal`,
  `IsContactPair.isCommonSupportingOuterNormal_of_isClosed`.
- **Optimal homothetic containment**: `cor_optimal_homothety_containment`,
  `homothety_contact_point_not_mem_nonconvex_witness`.
- **Smooth GLMP decomposition via maximal-volume simplex**: `cor_smooth_glmp_ader`,
  `cor_smooth_glmp`.

## Source correspondence

Compiled source (`arXiv:2602.14847v1`):
`John-TypeDecompositionsForAffinely-OptimalPositionsOfConvexBodies.tex`.
- Section 3, Corollary 1 (L936–973): `IsCommonSupportingOuterNormal`,
  `cor_optimal_homothety_containment`, `homothety_contact_point_not_mem_nonconvex_witness`.
- Section 3, Corollary 2 (L990–1077): `cor_smooth_glmp_ader`, `cor_smooth_glmp`.

## Formalization notes

In the proof of Section 3 Corollary 1 at L970, it is written that for `K' = conv(K ∪ (R B + v))`
with `R B + v ⊆ interior(R C + v)`, every contact point `y^i` of `K'` and `R C + v` belongs to `K`.
When `K` is a compact non-convex set, `y^i` can lie in `(convexHull ℝ K) \ K` on a boundary facet
of `R C + v`, as witnessed on `EuclideanSpace ℝ (Fin 2)` by the 4-corner set `K = {-1, 1}^2` inside
`C = Convex.symmUnitCube 2` (`homothety_contact_point_not_mem_nonconvex_witness`). The statement of
Corollary 1 itself holds verbatim without convexity of `K`: since `R B + v` is strictly separated
from `{x | ⟪a^i, x⟫ = ⟪a^i, y^i⟫}` while `y^i ∈ convexHull ℝ (K ∪ (R B + v))`, the linear
functional `⟪a^i, ·⟫` attains the value `⟪a^i, y^i⟫` at some point of the compact set `K`, so the
hyperplane `{x | ⟪a^i, x⟫ = ⟪a^i, y^i⟫}` indeed supports both `K` and `R C + v` (see
`Papers/arxiv-2602.14847/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2602_14847

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal InnerProductSpace Pointwise RealInnerProductSpace

/-! ### Common Supporting Hyperplane Outer Normals -/

section CommonSupportingOuterNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector `a` is an **outer normal of a common supporting hyperplane** of sets `A, B ⊆ E` if
`a ≠ 0` and there exists a scalar level `α : ℝ` attained on both `A` and `B` that upper-bounds
`⟪a, ·⟫` on both `A` and `B`. -/
def IsCommonSupportingOuterNormal (A B : Set E) (a : E) : Prop :=
  a ≠ 0 ∧ ∃ α : ℝ,
    (∃ x ∈ A, ⟪a, x⟫_ℝ = α) ∧ (∀ x ∈ A, ⟪a, x⟫_ℝ ≤ α) ∧
    (∃ y ∈ B, ⟪a, y⟫_ℝ = α) ∧ (∀ y ∈ B, ⟪a, y⟫_ℝ ≤ α)

/-- Definitional unfolding of `IsCommonSupportingOuterNormal`. -/
theorem isCommonSupportingOuterNormal_def (A B : Set E) (a : E) :
    IsCommonSupportingOuterNormal A B a =
      (a ≠ 0 ∧ ∃ α : ℝ,
        (∃ x ∈ A, ⟪a, x⟫_ℝ = α) ∧ (∀ x ∈ A, ⟪a, x⟫_ℝ ≤ α) ∧
        (∃ y ∈ B, ⟪a, y⟫_ℝ = α) ∧ (∀ y ∈ B, ⟪a, y⟫_ℝ ≤ α)) := by
  rfl

/-- Characterization of `IsCommonSupportingOuterNormal`. -/
@[simp]
theorem isCommonSupportingOuterNormal_iff {A B : Set E} {a : E} :
    IsCommonSupportingOuterNormal A B a ↔
      a ≠ 0 ∧ ∃ α : ℝ,
        (∃ x ∈ A, ⟪a, x⟫_ℝ = α) ∧ (∀ x ∈ A, ⟪a, x⟫_ℝ ≤ α) ∧
        (∃ y ∈ B, ⟪a, y⟫_ℝ = α) ∧ (∀ y ∈ B, ⟪a, y⟫_ℝ ≤ α) :=
  Iff.rfl

/-- Any contact pair `(y, a)` of `A` and `B` whose contact point `y` lies in `A` and `B` yields a
common supporting outer normal `a` of `A` and `B` at level `⟪a, y⟫`. -/
theorem IsContactPair.isCommonSupportingOuterNormal {A B : Set E} {y a : E}
    (h : IsContactPair A B y a) (hyA : y ∈ A) (hyB : y ∈ B) :
    IsCommonSupportingOuterNormal A B a :=
  ⟨h.ne_zero, ⟪a, y⟫_ℝ, ⟨y, hyA, rfl⟩, fun _ hx ↦ h.inner_le (Or.inl hx),
    ⟨y, hyB, rfl⟩, fun _ hz ↦ h.inner_le (Or.inr hz)⟩

/-- For closed sets `A` and `B`, any contact pair `(y, a)` of `A` and `B` yields a common
supporting outer normal `a` of `A` and `B`. -/
theorem IsContactPair.isCommonSupportingOuterNormal_of_isClosed {A B : Set E} {y a : E}
    (h : IsContactPair A B y a) (hA : IsClosed A) (hB : IsClosed B) :
    IsCommonSupportingOuterNormal A B a :=
  h.isCommonSupportingOuterNormal
    (hA.closure_eq ▸ frontier_subset_closure h.mem_frontier_left)
    (hB.closure_eq ▸ frontier_subset_closure h.mem_frontier_right)

end CommonSupportingOuterNormal

/-! ### Optimal Containment Under Homothety -/

section OptimalHomothety

private lemma vadd_smul_neg_vadd_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v p₀ : E) (R : ℝ) (C : Set E) :
    (v + R • p₀) +ᵥ (R • ((-p₀) +ᵥ C)) = v +ᵥ (R • C) := by
  ext x; simp only [mem_vadd_set, Set.mem_smul_set, vadd_eq_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    exact ⟨R • z, ⟨z, hz, rfl⟩, by rw [smul_add, smul_neg]; abel⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨R • (-p₀ + z), ⟨-p₀ + z, ⟨z, hz, rfl⟩, rfl⟩, by rw [smul_add, smul_neg]; abel⟩

private lemma homeomorph_addLeft_img {E : Type*} [NormedAddCommGroup E] (v : E) (S : Set E) :
    (Homeomorph.addLeft v) '' S = v +ᵥ S := by
  ext x; exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨w, hw, h⟩, fun ⟨w, hw, h⟩ ↦ ⟨w, hw, h⟩⟩

private lemma interior_vadd_set_eq {E : Type*} [NormedAddCommGroup E] (v : E) (S : Set E) :
    interior (v +ᵥ S) = v +ᵥ interior S := by
  rw [← homeomorph_addLeft_img v S, ← homeomorph_addLeft_img v (interior S),
    (Homeomorph.addLeft v).image_interior S]

private lemma zero_mem_convexHull_pos_weights {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : ℕ} {b : Fin M → E} {mu : Fin M → ℝ} (hM : 0 < M) (hmu : ∀ j, 0 < mu j)
    (hsum : ∑ j, mu j • b j = 0) : (0 : E) ∈ convexHull ℝ (Set.range b) := by
  have hS_pos : 0 < ∑ j, mu j := Finset.sum_pos (fun j _ ↦ hmu j) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  let w : Fin M → ℝ := fun j ↦ mu j / ∑ k, mu k
  have hw_nn : ∀ j ∈ (Finset.univ : Finset (Fin M)), 0 ≤ w j :=
    fun j _ ↦ div_nonneg (hmu j).le hS_pos.le
  have hw_sum : ∑ j ∈ (Finset.univ : Finset (Fin M)), w j = 1 := by
    simp_rw [w, ← Finset.sum_div, div_self hS_pos.ne']
  have hcm := Finset.univ.centerMass_mem_convexHull hw_nn (by linarith)
    (fun j _ ↦ Set.mem_range_self (f := b) j)
  rw [Finset.univ.centerMass_eq_of_sum_1 b hw_sum] at hcm
  have h0 : ∑ j, w j • b j = 0 := by
    rw [show ∑ j, w j • b j = (∑ k, mu k)⁻¹ • ∑ j, mu j • b j from by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [smul_smul]; dsimp only [w]; rw [div_eq_inv_mul, mul_comm], hsum, smul_zero]
  rwa [h0] at hcm

/-- Necessary condition for optimal homothetic containment: if a nonempty compact set `K ⊆ E` is
contained in a nonnegative homothet `v +ᵥ (R • C)` of a convex body `C ⊆ E` and is not contained in
`v' +ᵥ (R' • C)` for any `0 ≤ R' < R` and `v' : E`, then `0` lies in the convex hull of finitely
many outer normals of common supporting hyperplanes of `K` and `v +ᵥ (R • C)`. -/
theorem cor_optimal_homothety_containment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K C : Set E} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hC : Convex.IsConvexBody C)
    {v : E} {R : ℝ} (hR : 0 ≤ R) (hsub : K ⊆ v +ᵥ (R • C))
    (hopt : ∀ R' : ℝ, ∀ v' : E, 0 ≤ R' → R' < R → ¬ K ⊆ v' +ᵥ (R' • C)) :
    ∃ (N : ℕ) (a : Fin N → E), 0 < N ∧
      (∀ i, IsCommonSupportingOuterNormal K (v +ᵥ (R • C)) (a i)) ∧
      (0 : E) ∈ convexHull ℝ (Set.range a) := by
  by_cases hR0 : R = 0
  · subst hR0
    obtain ⟨c₀, hc₀⟩ := hC.nonempty
    have hRC_eq : v +ᵥ ((0 : ℝ) • C) = {v} := by
      ext x; exact ⟨by rintro ⟨_, ⟨_, _, rfl⟩, rfl⟩; simp,
        by rintro rfl; exact ⟨(0 : ℝ) • c₀, ⟨c₀, hc₀, rfl⟩, by simp⟩⟩
    obtain ⟨x₀, hx₀⟩ := hK_ne
    have hvK : v ∈ K := mem_singleton_iff.mp (hRC_eq ▸ hsub hx₀) ▸ hx₀
    obtain ⟨u₀, hu₀⟩ := exists_ne (0 : E)
    let a : Fin 2 → E := ![u₀, -u₀]
    refine ⟨2, a, Nat.zero_lt_two, fun i ↦ ?_, ?_⟩
    · refine ⟨by fin_cases i <;> simp [a, hu₀], ⟪a i, v⟫_ℝ, ⟨v, hvK, rfl⟩, fun x hx ↦ ?_,
        ⟨v, hRC_eq.symm ▸ mem_singleton v, rfl⟩, fun y hy ↦ ?_⟩
      · rw [mem_singleton_iff.mp (by rw [← hRC_eq]; exact hsub hx : x ∈ ({v} : Set E))]
      · rw [mem_singleton_iff.mp (by rwa [← hRC_eq] : y ∈ ({v} : Set E))]
    · rw [show (0 : E) = (1 / 2 : ℝ) • a 0 + (1 / 2 : ℝ) • a 1 by simp [a, smul_neg]]
      exact convex_convexHull ℝ (Set.range a) (subset_convexHull ℝ _ ⟨0, rfl⟩)
        (subset_convexHull ℝ _ ⟨1, rfl⟩) (by norm_num) (by norm_num) (by norm_num)
  · have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    obtain ⟨p₀, _, h0C₀, hC₀⟩ := hC.exists_mem_interior_zero_mem
    let C₀ : Set E := -p₀ +ᵥ C; let v₀ : E := v + R • p₀
    have hv₀_eq : v₀ +ᵥ (R • C₀) = v +ᵥ (R • C) := vadd_smul_neg_vadd_eq v p₀ R C
    have hopt₀ : ∀ R' : ℝ, ∀ v' : E, 0 ≤ R' → R' < R → ¬ K ⊆ v' +ᵥ (R' • C₀) :=
      fun R' v' hR'_nn hR'_lt hsub' ↦ hopt R' (v' - R' • p₀) hR'_nn hR'_lt <|
        (by simpa [sub_add_cancel] using vadd_smul_neg_vadd_eq (v' - R' • p₀) p₀ R' C :
          v' +ᵥ (R' • C₀) = (v' - R' • p₀) +ᵥ (R' • C)) ▸ hsub'
    obtain ⟨δ, hδ, hball_C₀⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0C₀
    let B_shift : Set E := v₀ +ᵥ (R • closedBall (0 : E) (δ / 2))
    let K' : Set E := convexHull ℝ (K ∪ B_shift); let K'₀ : Set E := (-v₀) +ᵥ K'
    have hB_comp : IsCompact B_shift := by
      rw [show B_shift = (Homeomorph.addLeft v₀) '' (R • closedBall (0 : E) (δ / 2)) from
        (homeomorph_addLeft_img _ _).symm]
      exact ((isCompact_closedBall (0 : E) (δ / 2)).smul R).image (Homeomorph.addLeft v₀).continuous
    have hK'_comp : IsCompact K' := (hK_comp.union hB_comp).convexHull
    have hK'_int : v₀ ∈ interior K' := mem_interior_iff_mem_nhds.mpr <|
      Metric.mem_nhds_iff.mpr ⟨R * (δ / 2), mul_pos hR_pos (half_pos hδ), fun w hw ↦
        subset_convexHull ℝ (K ∪ B_shift) (Or.inr ⟨R • (R⁻¹ • (w - v₀)),
          Set.smul_mem_smul_set (by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
            rw [mem_ball, dist_eq_norm] at hw; exact (inv_mul_le_iff₀ hR_pos).mpr hw.le),
          by dsimp only; rw [smul_inv_smul₀ hR_pos.ne', vadd_eq_add, add_sub_cancel]⟩)⟩
    have h0K'₀ : (0 : E) ∈ interior K'₀ := by
      rw [show K'₀ = (-v₀) +ᵥ K' from rfl, interior_vadd_set_eq]; exact ⟨v₀, hK'_int, by simp⟩
    have hK'₀_body : Convex.IsConvexBody K'₀ :=
      (Convex.isConvexBody_iff.mpr ⟨convex_convexHull ℝ _, hK'_comp, ⟨v₀, hK'_int⟩⟩).vadd (-v₀)
    have hK'_sub : K' ⊆ v₀ +ᵥ (R • C₀) := convexHull_min
      (union_subset (hv₀_eq.symm ▸ hsub) (Set.vadd_set_mono (Set.smul_set_mono fun _ hq ↦
        interior_subset (hball_C₀ (closedBall_subset_ball (half_lt_self hδ) hq)))))
      ((hC₀.convex.smul R).vadd v₀)
    have hK'₀_sub : K'₀ ⊆ (0 : E) +ᵥ (R • C₀) := by
      rintro _ ⟨w, hw, rfl⟩; obtain ⟨u, hu, rfl⟩ := hK'_sub hw; exact ⟨u, hu, by simp [vadd_eq_add]⟩
    have hopt_chain : IsAffinelyOptimal K'₀ K'₀ C₀ 0 0 1 R := by
      refine isAffinelyOptimal_iff.mpr ⟨zero_lt_one, hR_pos, by simp, hK'₀_sub,
        fun T c' d' r' R' hr' hR' hsub₁ hsub₂ ↦ ?_⟩
      rw [div_one]; by_contra! hlt
      refine hopt₀ (R' / r') (r'⁻¹ • (d' - c') + v₀) (div_nonneg hR'.le hr'.le) hlt fun x hx ↦ ?_
      have hx_in : c' +ᵥ (r' • ((-v₀) +ᵥ x)) ∈ d' +ᵥ (R' • C₀) := hsub₂ <| hsub₁
        ⟨r' • ((-v₀) +ᵥ x), Set.smul_mem_smul_set ⟨x, subset_convexHull ℝ _ (Or.inl hx), rfl⟩, rfl⟩
      obtain ⟨_, ⟨z, hzC₀, rfl⟩, hz_eq⟩ := hx_in; dsimp only at hz_eq
      refine ⟨(R' / r') • z, Set.smul_mem_smul_set hzC₀, ?_⟩
      have hlin : r' • (x - v₀) = (d' - c') + R' • z := by
        have h1 : c' + r' • (-v₀ + x) = d' + R' • z := by simpa [vadd_eq_add] using hz_eq.symm
        calc r' • (x - v₀) = (c' + r' • (-v₀ + x)) - c' := by
              rw [show x - v₀ = -v₀ + x by abel, add_sub_cancel_left]
          _ = (d' - c') + R' • z := by rw [h1]; abel
      have hinv := congrArg (r'⁻¹ • ·) hlin
      rw [inv_smul_smul₀ hr'.ne', smul_add, smul_smul, ← div_eq_inv_mul] at hinv
      dsimp only; rw [vadd_eq_add]
      calc (r'⁻¹ • (d' - c') + v₀) + (R' / r') • z
          = (r'⁻¹ • (d' - c') + (R' / r') • z) + v₀ := by abel
        _ = x := by rw [← hinv, sub_add_cancel]
    obtain ⟨_, _, M, _, _, z, b, _, mu, _, hM_pos, _, _, hcp_out, _, hmu_pos, _, _, hsum_b, _⟩ :=
      thm_generaldecomp hK'₀_body hK'₀_body hC₀ h0K'₀ h0C₀ hopt_chain
    refine ⟨M, b, hM_pos, fun j ↦ ?_, zero_mem_convexHull_pos_weights hM_pos hmu_pos hsum_b⟩
    have hcp_j : IsContactPair K' (v +ᵥ (R • C)) (v₀ +ᵥ z j) (b j) := by
      have h1 := (isContactPair_vadd_iff v₀ K'₀ ((0 : E) +ᵥ (R • C₀)) (z j) (b j)).mpr (hcp_out j)
      rwa [show v₀ +ᵥ K'₀ = K' by dsimp [K'₀]; rw [vadd_vadd, add_neg_cancel, zero_vadd],
        show v₀ +ᵥ ((0 : E) +ᵥ (R • C₀)) = v +ᵥ (R • C) by rw [zero_vadd, hv₀_eq]] at h1
    let y_j : E := v₀ +ᵥ z j; let α_j : ℝ := ⟪b j, y_j⟫_ℝ
    have hy_K' : y_j ∈ K' := hK'_comp.isClosed.closure_eq ▸
      frontier_subset_closure hcp_j.mem_frontier_left
    have hy_RC : y_j ∈ v +ᵥ (R • C) := ((hC.smul hR_pos.ne').vadd v).isClosed.closure_eq ▸
      frontier_subset_closure hcp_j.mem_frontier_right
    have hle_K : ∀ x ∈ K, ⟪b j, x⟫_ℝ ≤ α_j := fun x hx ↦
      hcp_j.inner_le (Or.inl (subset_convexHull ℝ _ (Or.inl hx)))
    have hle_RC : ∀ y ∈ v +ᵥ (R • C), ⟪b j, y⟫_ℝ ≤ α_j := fun y hy ↦ hcp_j.inner_le (Or.inr hy)
    have hcont_inner : Continuous (fun x : E ↦ ⟪b j, x⟫_ℝ) := continuous_const.inner continuous_id
    obtain ⟨x_max, hx_max_K, hx_max⟩ := hK_comp.exists_isMaxOn hK_ne hcont_inner.continuousOn
    have hx_max_eq : ⟪b j, x_max⟫_ℝ = α_j := by
      apply le_antisymm (hle_K x_max hx_max_K); by_contra! hlt
      have hbj_pos : 0 < ‖b j‖ := norm_pos_iff.mpr hcp_j.ne_zero
      let t_step : ℝ := (δ / 4) / ‖b j‖
      have ht_pos : 0 < t_step := div_pos (by positivity) hbj_pos
      let β : ℝ := max ⟪b j, x_max⟫_ℝ (α_j - R * (t_step * ‖b j‖ ^ 2))
      have hstep_pos : 0 < R * (t_step * ‖b j‖ ^ 2) := by positivity
      have hβ_lt : β < α_j := max_lt hlt (by linarith)
      have hhalf_conv : Convex ℝ {w : E | ⟪b j, w⟫_ℝ ≤ β} := fun p hp q hq a₁ a₂ ha₁ ha₂ ha₁₂ ↦ by
        change ⟪b j, a₁ • p + a₂ • q⟫_ℝ ≤ β
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
        exact (add_le_add (mul_le_mul_of_nonneg_left hp ha₁)
          (mul_le_mul_of_nonneg_left hq ha₂)).trans_eq (by rw [← add_mul, ha₁₂, one_mul])
      have hK'_le_β : K' ⊆ {w : E | ⟪b j, w⟫_ℝ ≤ β} := convexHull_min (by
        rintro w (hwK | ⟨_, ⟨q, hq_ball, rfl⟩, rfl⟩)
        · exact (hx_max hwK).trans (le_max_left _ _)
        · dsimp only
          have hq_step : q + t_step • b j ∈ C₀ := interior_subset <| hball_C₀ <| by
            rw [mem_ball, dist_eq_norm, sub_zero]
            have htn : ‖t_step • b j‖ = δ / 4 := by
              rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
              exact div_mul_cancel₀ _ hbj_pos.ne'
            linarith [mem_closedBall_zero_iff.mp hq_ball, norm_add_le q (t_step • b j)]
          have hw'_le := hle_RC (v₀ +ᵥ (R • (q + t_step • b j)))
            (hv₀_eq ▸ ⟨R • (q + t_step • b j), Set.smul_mem_smul_set hq_step, rfl⟩)
          have hw'_inner : ⟪b j, v₀ +ᵥ (R • (q + t_step • b j))⟫_ℝ =
              ⟪b j, v₀ +ᵥ (R • q)⟫_ℝ + R * (t_step * ‖b j‖ ^ 2) := by
            simp only [vadd_eq_add, smul_add, ← add_assoc, inner_add_right, real_inner_smul_right,
              real_inner_self_eq_norm_sq]
          exact (by linarith : ⟪b j, v₀ +ᵥ (R • q)⟫_ℝ ≤ α_j - R * (t_step * ‖b j‖ ^ 2)).trans
            (le_max_right _ _)) hhalf_conv
      exact (hK'_le_β hy_K').not_gt hβ_lt
    exact ⟨hcp_j.ne_zero, α_j, ⟨x_max, hx_max_K, hx_max_eq⟩, hle_K, ⟨y_j, hy_RC, rfl⟩, hle_RC⟩

/-- Explicit two-dimensional witness on `EuclideanSpace ℝ (Fin 2)` with the four-corner compact
non-convex set `K = {-1, 1}^2` inside `C = Convex.symmUnitCube 2` (`R = 1, v = 0`): `K` satisfies
all hypotheses of `cor_optimal_homothety_containment`, `B = closedBall 0 (1 / 2) ⊆ interior C`, and
`K' = convexHull ℝ (K ∪ B)` equals `C`, yet the contact pair `((0, 1), (0, 1))` of `K'` and `C` has
contact point `(0, 1) ∉ K` while `(0, 1)` is still a common supporting outer normal of `K` and `C`
(attained on `K` at `(1, 1)` and `(-1, 1)`). -/
theorem homothety_contact_point_not_mem_nonconvex_witness :
    let K : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | (x 0 = 1 ∨ x 0 = -1) ∧ (x 1 = 1 ∨ x 1 = -1)}
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Convex.symmUnitCube 2
    let B : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 (1 / 2)
    let K' : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ (K ∪ B)
    IsCompact K ∧ K.Nonempty ∧ ¬ Convex ℝ K ∧ Convex.IsConvexBody C ∧
      B ⊆ interior C ∧
      K ⊆ (0 : EuclideanSpace ℝ (Fin 2)) +ᵥ ((1 : ℝ) • C) ∧
      (∀ R' : ℝ, ∀ v' : EuclideanSpace ℝ (Fin 2),
        0 ≤ R' → R' < 1 → ¬ K ⊆ v' +ᵥ (R' • C)) ∧
      K' = C ∧
      ∃ y a : EuclideanSpace ℝ (Fin 2),
        IsContactPair K' C y a ∧ y ∉ K ∧ IsCommonSupportingOuterNormal K C a := by
  intro K C B K'
  have hC_body : Convex.IsConvexBody C := Convex.isConvexBody_symmUnitCube 2
  let mk2 : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun x₀ x₁ ↦ WithLp.toLp 2 ![x₀, x₁]
  have hmk2_0 (x₀ x₁ : ℝ) : (mk2 x₀ x₁) 0 = x₀ := rfl
  have hmk2_1 (x₀ x₁ : ℝ) : (mk2 x₀ x₁) 1 = x₁ := rfl
  have hp_pp : mk2 1 1 ∈ K := ⟨Or.inl rfl, Or.inl rfl⟩
  have hp_mp : mk2 (-1) 1 ∈ K := ⟨Or.inr rfl, Or.inl rfl⟩
  have hp_pm : mk2 1 (-1) ∈ K := ⟨Or.inl rfl, Or.inr rfl⟩
  have hp_mm : mk2 (-1) (-1) ∈ K := ⟨Or.inr rfl, Or.inr rfl⟩
  have hKC : K ⊆ C := fun x ⟨hx0, hx1⟩ ↦ Convex.mem_symmUnitCube_iff.mpr fun i ↦ by
    fin_cases i
    · rcases hx0 with h | h <;> simp [h]
    · rcases hx1 with h | h <;> simp [h]
  have hK_closed : IsClosed K := by
    have hproj (i : Fin 2) : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
      (EuclideanSpace.proj i).continuous
    exact ((isClosed_eq (hproj 0) continuous_const).union
      (isClosed_eq (hproj 0) continuous_const)).inter
      ((isClosed_eq (hproj 1) continuous_const).union (isClosed_eq (hproj 1) continuous_const))
  have hK_comp : IsCompact K := hC_body.isCompact.of_isClosed_subset hK_closed hKC
  have hK_not_conv : ¬ Convex ℝ K := fun hconv ↦ by
    have hmid := hconv hp_pp hp_mp (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)
    have h0 : ((1 / 2 : ℝ) • mk2 1 1 + (1 / 2 : ℝ) • mk2 (-1) 1) 0 = 0 := by
      change (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (-1) = 0; ring
    rcases hmid.1 with h | h <;> linarith
  have hB_int : B ⊆ interior C :=
    (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1)).trans
      (interior_maximal (ball_subset_closedBall.trans (Convex.closedBall_subset_symmUnitCube 2))
        isOpen_ball)
  have hopt_1 : ∀ R' : ℝ, ∀ v' : EuclideanSpace ℝ (Fin 2),
      0 ≤ R' → R' < 1 → ¬ K ⊆ v' +ᵥ (R' • C) := by
    intro R' v' hR'_nn hR'_lt hsub'
    obtain ⟨_, ⟨z₁, hz₁, rfl⟩, h₁⟩ := hsub' hp_pp
    obtain ⟨_, ⟨z₂, hz₂, rfl⟩, h₂⟩ := hsub' hp_mp
    have eq₁ : v' 0 + R' * z₁ 0 = 1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h₁
    have eq₂ : v' 0 + R' * z₂ 0 = -1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h₂
    have b₁ : R' * z₁ 0 ≤ R' := by
      nlinarith [(abs_le.mp ((Convex.mem_symmUnitCube_iff.mp hz₁) 0)).2]
    have b₂ : -R' ≤ R' * z₂ 0 := by
      nlinarith [(abs_le.mp ((Convex.mem_symmUnitCube_iff.mp hz₂) 0)).1]
    linarith
  have hK'_eq_C : K' = C := by
    refine Subset.antisymm
      (convexHull_min (union_subset hKC (hB_int.trans interior_subset)) hC_body.convex)
      fun x hx ↦ ?_
    rw [Convex.mem_symmUnitCube_iff] at hx
    obtain ⟨hx0_lo, hx0_hi⟩ := abs_le.mp (hx 0); obtain ⟨hx1_lo, hx1_hi⟩ := abs_le.mp (hx 1)
    have hK_K' : K ⊆ K' := fun z hz ↦ subset_convexHull ℝ (K ∪ B) (Or.inl hz)
    have hconv_K' : Convex ℝ K' := convex_convexHull ℝ (K ∪ B)
    have h_vert (s : ℝ) (h₁ : mk2 s 1 ∈ K) (h₂ : mk2 s (-1) ∈ K) : mk2 s (x 1) ∈ K' := by
      rw [show mk2 s (x 1) = ((1 + x 1) / 2) • mk2 s 1 + ((1 - x 1) / 2) • mk2 s (-1) by
        ext i; fin_cases i <;>
          change _ = ((1 + x 1) / 2) * _ + ((1 - x 1) / 2) * _ <;> simp [hmk2_0, hmk2_1] <;> ring]
      exact hconv_K' (hK_K' h₁) (hK_K' h₂) (by linarith) (by linarith) (by ring)
    rw [show x = ((1 + x 0) / 2) • mk2 1 (x 1) + ((1 - x 0) / 2) • mk2 (-1) (x 1) by
      ext i; fin_cases i <;>
        change _ = ((1 + x 0) / 2) * _ + ((1 - x 0) / 2) * _ <;> simp [hmk2_0, hmk2_1] <;> ring]
    exact hconv_K' (h_vert 1 hp_pp hp_pm) (h_vert (-1) hp_mp hp_mm)
      (by linarith) (by linarith) (by ring)
  refine ⟨hK_comp, ⟨mk2 1 1, hp_pp⟩, hK_not_conv, hC_body, hB_int, by simpa using hKC, hopt_1,
    hK'_eq_C, ?_⟩
  let y : EuclideanSpace ℝ (Fin 2) := mk2 0 1
  have hy_inner (z : EuclideanSpace ℝ (Fin 2)) : ⟪y, z⟫_ℝ = z 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [y, hmk2_0, hmk2_1]
  have hy_C : y ∈ C := Convex.mem_symmUnitCube_iff.mpr fun i ↦ by
    fin_cases i <;> simp [y, hmk2_0, hmk2_1]
  have hy_not_int : y ∉ interior C := fun hy_int ↦ by
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy_int
    let z : EuclideanSpace ℝ (Fin 2) := mk2 0 (1 + δ / 2)
    have hz_ball : z ∈ ball y δ := by
      rw [mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [z, y, hmk2_0, hmk2_1, dist_self, sq]
      rw [show dist (1 + δ / 2) 1 = δ / 2 by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)],
        zero_mul, zero_add, Real.sqrt_mul_self (half_pos hδ).le]
      exact half_lt_self hδ
    have hz1 :=
      (abs_le.mp ((Convex.mem_symmUnitCube_iff.mp (interior_subset (hδ_ball hz_ball))) 1)).2
    simp only [z, hmk2_1] at hz1; linarith
  have hy_fr : y ∈ frontier C := ⟨subset_closure hy_C, hy_not_int⟩
  have hy_ne : y ≠ 0 := fun h0 ↦ by
    have : y 1 = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0
    simp [y, hmk2_1] at this
  have hcp : IsContactPair K' C y y := by
    rw [hK'_eq_C, isContactPair_iff]
    refine ⟨⟨hy_fr, hy_fr⟩, hy_ne, fun z hz ↦ ?_⟩
    rcases hz with hz | hz <;>
      · rw [hy_inner, hy_inner]; simp only [y, hmk2_1]
        exact (abs_le.mp ((Convex.mem_symmUnitCube_iff.mp hz) 1)).2
  have hy_not_K : y ∉ K := by rintro ⟨h0 | h0, _⟩ <;> simp [y, hmk2_0] at h0
  have hsupp : IsCommonSupportingOuterNormal K C y :=
    ⟨hy_ne, 1, ⟨mk2 1 1, hp_pp, by rw [hy_inner]; rfl⟩,
      fun _ hz ↦ by
        rw [hy_inner]; exact (abs_le.mp ((Convex.mem_symmUnitCube_iff.mp (hKC hz)) 1)).2,
      ⟨y, hy_C, by rw [hy_inner]; rfl⟩,
      fun _ hz ↦ by rw [hy_inner]; exact (abs_le.mp ((Convex.mem_symmUnitCube_iff.mp hz) 1)).2⟩
  exact ⟨y, y, hcp, hy_not_K, hsupp⟩

end OptimalHomothety

/-! ### Smooth GLMP Decomposition via Maximal-Volume Simplex -/

section SmoothGlmp

private lemma isSmooth_vadd_convexBody {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : Convex.IsConvexBody K) (hK_smooth : hK.toConvexBody.IsSmooth) (v : E) :
    (hK.vadd v).toConvexBody.IsSmooth := by
  have hcoe : ((hK.vadd v).toConvexBody : Set E) = v +ᵥ K := (hK.vadd v).coe_toConvexBody
  have hKcoe : (hK.toConvexBody : Set E) = K := hK.coe_toConvexBody
  have hfr : frontier (v +ᵥ K) = v +ᵥ frontier K := by
    rw [← homeomorph_addLeft_img v K, ← homeomorph_addLeft_img v (frontier K),
      (Homeomorph.addLeft v).image_frontier K]
  have hnormal_iff (x₀ u : E) :
      (hK.vadd v).toConvexBody.IsOuterNormal (v +ᵥ x₀) u ↔
        hK.toConvexBody.IsOuterNormal x₀ u := by
    simp only [ConvexBody.isOuterNormal_iff, hcoe, hKcoe, hfr, vadd_mem_vadd_set_iff]
    refine ⟨fun ⟨hx, hu, hle⟩ ↦ ⟨hx, hu, fun y hy ↦ ?_⟩,
      fun ⟨hx, hu, hle⟩ ↦ ⟨hx, hu, fun y hy ↦ ?_⟩⟩
    · simpa [vadd_eq_add, inner_add_right] using hle (v +ᵥ y) (vadd_mem_vadd_set hy)
    · obtain ⟨y₀, hy₀, rfl⟩ := hy; simpa [vadd_eq_add, inner_add_right] using hle y₀ hy₀
  refine ConvexBody.isSmooth_iff.mpr ⟨hcoe.symm ▸ (hK.vadd v).nonempty_interior, fun x hx ↦ ?_⟩
  rw [hcoe, hfr] at hx; obtain ⟨x₀, hx₀, rfl⟩ := hx
  obtain ⟨u₀, hu₀, huniq⟩ := hK_smooth.existsUnique_isOuterNormal (hKcoe.symm ▸ hx₀)
  exact ⟨u₀, (hnormal_iff x₀ u₀).mpr hu₀, fun u hu ↦ huniq u ((hnormal_iff x₀ u).mp hu)⟩

private lemma affineEquiv_image_eq_vadd_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e : E ≃ᵃ[ℝ] E) (A : Set E) : (e : E → E) '' A = e 0 +ᵥ ((e.linear : E → E) '' A) := by
  have he_apply (x : E) : e x = e 0 + e.linear x := by
    simpa [vadd_eq_add, add_comm] using e.map_vadd 0 x
  ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨e.linear x, ⟨x, hx, rfl⟩, by rw [← hy, he_apply x]⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, by rw [← hy, he_apply x]⟩⟩

private lemma isSmooth_image_affineEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : Convex.IsConvexBody K) (hK_smooth : hK.toConvexBody.IsSmooth)
    (e : E ≃ᵃ[ℝ] E) : (hK.image_affineEquiv e).toConvexBody.IsSmooth := by
  have hlin_body : Convex.IsConvexBody ((e.linear : E → E) '' K) :=
    hK.image_affineEquiv e.linear.toAffineEquiv
  have hmap_smooth := ConvexBody.isSmooth_map_linearEquiv hK_smooth e.linear
  rw [show hK.toConvexBody.map e.linear.toContinuousLinearEquiv.toContinuousLinearMap =
      hlin_body.toConvexBody from SetLike.ext' <| by
    rw [ConvexBody.coe_map, hK.coe_toConvexBody, hlin_body.coe_toConvexBody]; rfl] at hmap_smooth
  have hvadd_smooth := isSmooth_vadd_convexBody hlin_body hmap_smooth (e 0)
  rwa [show (hlin_body.vadd (e 0)).toConvexBody = (hK.image_affineEquiv e).toConvexBody from
    SetLike.ext' <| by
      rw [(hlin_body.vadd (e 0)).coe_toConvexBody, (hK.image_affineEquiv e).coe_toConvexBody,
        affineEquiv_image_eq_vadd_linear e K]] at hvadd_smooth

private lemma zero_mem_interior_regularUnitSimplex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {u : Fin (Module.finrank ℝ E + 1) → E} (hu : IsRegularUnitSimplex u) :
    (0 : E) ∈ interior (convexHull ℝ (Set.range u)) := by
  have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  refine mem_interior_iff_mem_nhds.mpr <| Metric.mem_nhds_iff.mpr
    ⟨(Module.finrank ℝ E : ℝ)⁻¹, inv_pos.mpr hn_pos, fun x hx ↦ ?_⟩
  rw [← Set.smul_mem_smul_set_iff₀ (neg_ne_zero.mpr hn_pos.ne')]
  refine closedBall_subset_regularCircumscribedSimplex hu ?_
  rw [mem_closedBall_zero_iff, norm_smul, norm_neg, Real.norm_of_nonneg hn_pos.le]
  rw [mem_ball, dist_eq_norm, sub_zero] at hx
  exact (mul_le_mul_of_nonneg_left hx.le hn_pos.le).trans_eq (mul_inv_cancel₀ hn_pos.ne')

private lemma isAffinelyOptimal_image_affineEquiv_zero_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K S L : Set E}
    (h : IsAffinelyOptimal K S L 0 0 1 1) (e : E ≃ᵃ[ℝ] E) :
    IsAffinelyOptimal ((e : E → E) '' K) ((e : E → E) '' S) ((e : E → E) '' L) 0 0 1 1 := by
  have himg := h.image_affineEquiv e
  have hshift (c' : E) (r' : ℝ) (A : Set E) :
      c' +ᵥ (r' • ((e : E → E) '' A)) = (c' + r' • e 0) +ᵥ (r' • ((e.linear : E → E) '' A)) := by
    rw [affineEquiv_image_eq_vadd_linear e A]; ext y
    simp only [mem_vadd_set, Set.mem_smul_set, vadd_eq_add]
    exact ⟨by rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
              exact ⟨r' • z, ⟨z, hz, rfl⟩, by rw [smul_add]; abel⟩,
      by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
         exact ⟨r' • (e 0 + z), ⟨e 0 + z, ⟨z, hz, rfl⟩, rfl⟩, by rw [smul_add]; abel⟩⟩
  obtain ⟨_, _, hSK, hKL, _⟩ := isAffinelyOptimal_iff.mp h
  refine isAffinelyOptimal_iff.mpr ⟨zero_lt_one, zero_lt_one,
    by simpa using Set.image_mono (by simpa using hSK : S ⊆ K),
    by simpa using Set.image_mono (by simpa using hKL : K ⊆ L),
    fun T c' d' r' R' hr' hR' hsub₁ hsub₂ ↦ ?_⟩
  rw [hshift c' r' S] at hsub₁; rw [hshift d' R' L] at hsub₂
  exact (isAffinelyOptimal_iff.mp himg).2.2.2.2 T (c' + r' • e 0) (d' + R' • e 0) r' R' hr' hR'
    hsub₁ hsub₂

private lemma volumeReal_image_affineEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃ᵃ[ℝ] E) (S : Set E) :
    volume.real ((e : E → E) '' S) =
      |LinearMap.det (e.linear : E →ₗ[ℝ] E)| * volume.real S := by
  have hlin : e.toAffineMap.linear = (e.linear : E →ₗ[ℝ] E) := by
    ext x
    have h1 : e x = e.toAffineMap.linear x + e 0 := by
      simpa [vadd_eq_add] using e.toAffineMap.map_vadd 0 x
    have h2 : e x = e.linear x + e 0 := by simpa [vadd_eq_add] using e.map_vadd 0 x
    exact add_right_cancel (h1.symm.trans h2)
  have hhaar := Measure.addHaar_image_affineMap (μ := volume) e.toAffineMap S
  have hcoe : (e.toAffineMap : E → E) = e := rfl
  rw [← hcoe, Measure.real, Measure.real, hhaar, hlin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma linear_toAffineEquiv_trans_constVAdd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E ≃ₗ[ℝ] E) (v : E) :
    ((B.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E v)).linear : E →ₗ[ℝ] E) =
      (B : E →ₗ[ℝ] E) := by
  let e : E ≃ᵃ[ℝ] E := B.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E v)
  ext x
  have h1 : e x = e.linear x + e 0 := by simpa [vadd_eq_add] using e.map_vadd 0 x
  rw [show e x = B x + v by simp [e, vadd_eq_add, add_comm], show e 0 = v by simp [e]] at h1
  exact add_right_cancel h1.symm

private lemma isAffinelyOptimal_maximal_simplex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    {K L S : Set E} (hK : Convex.IsConvexBody K) (hKL : K ⊆ L)
    (hmax : ∀ e : E ≃ᵃ[ℝ] E, (e : E → E) '' K ⊆ L → volume.real ((e : E → E) '' K) ≤ volume.real K)
    (hS_simp : Convex.IsSimplex S) (hSK : S ⊆ K)
    (hS_max : ∀ S' : Set E, Convex.IsSimplex S' → S' ⊆ K → volume.real S' ≤ volume.real S) :
    IsAffinelyOptimal K S L 0 0 1 1 := by
  let n := Module.finrank ℝ E
  have hS_vol_pos : 0 < volume.real S :=
    (Convex.isConvexBody_iff.mpr
      ⟨hS_simp.convex, hS_simp.isCompact, hS_simp.nonempty_interior⟩).volumeReal_pos
  rw [isAffinelyOptimal_iff_linearEquiv hS_simp.nonempty_interior]
  refine ⟨zero_lt_one, zero_lt_one, by simpa using hSK, by simpa using hKL,
    fun T c' d' r' R' hr' hR' hsub₁ hsub₂ ↦ ?_⟩
  let B_out : E ≃ₗ[ℝ] E :=
    { toLinearMap := R'⁻¹ • (T : E →ₗ[ℝ] E), invFun := fun y ↦ T.symm (R' • y)
      left_inv := fun x ↦ by simp [smul_inv_smul₀ hR'.ne']
      right_inv := fun y ↦ by simp [smul_inv_smul₀ hR'.ne'] }
  let e_out : E ≃ᵃ[ℝ] E := B_out.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E (-(R'⁻¹ • d')))
  have he_out_sub : (e_out : E → E) '' K ⊆ L := by
    rintro _ ⟨x, hxK, rfl⟩
    obtain ⟨_, ⟨z, hzL, rfl⟩, hTx⟩ := hsub₂ (mem_image_of_mem T hxK); dsimp only at hTx
    have he_x : e_out x = R'⁻¹ • (T x - d') := by
      change -(R'⁻¹ • d') + R'⁻¹ • T x = R'⁻¹ • (T x - d'); rw [smul_sub, sub_eq_add_neg, add_comm]
    rwa [he_x, show T x - d' = R' • z by rw [← hTx, vadd_eq_add, add_sub_cancel_left],
      inv_smul_smul₀ hR'.ne']
  have hdetT_le : |LinearMap.det (T : E →ₗ[ℝ] E)| ≤ R' ^ n := by
    have hle := hmax e_out he_out_sub
    rw [volumeReal_image_affineEquiv, linear_toAffineEquiv_trans_constVAdd,
      show (B_out : E →ₗ[ℝ] E) = R'⁻¹ • (T : E →ₗ[ℝ] E) from rfl, LinearMap.det_smul, abs_mul,
      abs_pow, abs_of_pos (inv_pos.mpr hR'), inv_pow R' n] at hle
    exact (inv_mul_le_one₀ (pow_pos hR' n)).mp
      (le_of_mul_le_mul_right (by linarith) hK.volumeReal_pos)
  let B_in : E ≃ₗ[ℝ] E :=
    { toLinearMap := (T.symm : E →ₗ[ℝ] E) ∘ₗ (r' • (LinearMap.id : E →ₗ[ℝ] E))
      invFun := fun y ↦ r'⁻¹ • T y
      left_inv := fun x ↦ by simp [inv_smul_smul₀ hr'.ne']
      right_inv := fun y ↦ by simp [inv_smul_smul₀ hr'.ne'] }
  let e_in : E ≃ᵃ[ℝ] E := B_in.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E (T.symm c'))
  have he_in_sub : (e_in : E → E) '' S ⊆ K := by
    rintro _ ⟨x, hxS, rfl⟩
    obtain ⟨k, hkK, hTk⟩ := hsub₁ ⟨r' • x, Set.smul_mem_smul_set hxS, rfl⟩
    have he_x : e_in x = T.symm (c' + r' • x) :=
      (map_add T.symm c' (r' • x)).symm
    rwa [he_x, show c' + r' • x = T k by simpa [vadd_eq_add] using hTk.symm, T.symm_apply_apply]
  have hr'n_le : r' ^ n ≤ |LinearMap.det (T : E →ₗ[ℝ] E)| := by
    have hle := hS_max ((e_in : E → E) '' S) (hS_simp.image_affineEquiv e_in) he_in_sub
    rw [volumeReal_image_affineEquiv, linear_toAffineEquiv_trans_constVAdd,
      show (B_in : E →ₗ[ℝ] E) = (T.symm : E →ₗ[ℝ] E) ∘ₗ (r' • (LinearMap.id : E →ₗ[ℝ] E)) from rfl,
      LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one, abs_mul, abs_pow,
      abs_of_pos hr'] at hle
    have h1 : |LinearMap.det (T.symm : E →ₗ[ℝ] E)| * r' ^ n ≤ 1 :=
      le_of_mul_le_mul_right (by simpa [n, one_mul] using hle) hS_vol_pos
    have habs_mul : |LinearMap.det (T.symm : E →ₗ[ℝ] E)| * |LinearMap.det (T : E →ₗ[ℝ] E)| = 1 := by
      rw [← abs_mul, ← LinearMap.det_comp,
        show (T.symm : E →ₗ[ℝ] E) ∘ₗ (T : E →ₗ[ℝ] E) = LinearMap.id by ext x; simp,
        LinearMap.det_id, abs_one]
    nlinarith [abs_nonneg (LinearMap.det (T : E →ₗ[ℝ] E))]
  rw [div_one]; refine (one_le_div hr').mpr ?_
  by_contra! hlt
  exact (hr'n_le.trans hdetT_le).not_gt (pow_lt_pow_left₀ hlt hR'.le Module.finrank_pos.ne')

private lemma regular_position_smooth_decomp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    {K L S : Set E} (hK : Convex.IsConvexBody K) (hL : Convex.IsConvexBody L)
    (hKL : K ⊆ L) (hK_smooth : hK.toConvexBody.IsSmooth)
    (hmax : ∀ e : E ≃ᵃ[ℝ] E, (e : E → E) '' K ⊆ L → volume.real ((e : E → E) '' K) ≤ volume.real K)
    (hS_simp : Convex.IsSimplex S) (hSK : S ⊆ K)
    (hS_max : ∀ S' : Set E, Convex.IsSimplex S' → S' ⊆ K → volume.real S' ≤ volume.real S)
    (e : E ≃ᵃ[ℝ] E) {u : Fin (Module.finrank ℝ E + 1) → E}
    (hu : IsRegularUnitSimplex u) (heS : (e : E → E) '' S = convexHull ℝ (Set.range u)) :
    IsAderDecompAt ((e : E → E) '' S) ((e : E → E) '' K) ((e : E → E) '' L) LinearMap.id ∧
      ∃ (M : ℕ) (z b : Fin M → E) (mu : Fin M → ℝ),
        0 < M ∧ M ≤ Module.finrank ℝ E ^ 2 + Module.finrank ℝ E ∧
        (∀ j, IsContactPair ((e : E → E) '' K) ((e : E → E) '' L) (z j) (b j)) ∧
        (∀ j, 0 < mu j) ∧ (∀ x : E, ∑ j, (mu j * ⟪x, b j⟫_ℝ) • z j = x) ∧
        ∑ j, mu j • b j = 0 := by
  classical
  let n := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let S₁ : Set E := convexHull ℝ (Set.range u)
  let K₁ : Set E := (e : E → E) '' K; let L₁ : Set E := (e : E → E) '' L
  have heS₁ : (e : E → E) '' S = S₁ := heS
  have hS_body : Convex.IsConvexBody S := Convex.isConvexBody_iff.mpr
    ⟨hS_simp.convex, hS_simp.isCompact, hS_simp.nonempty_interior⟩
  have hS₁_body : Convex.IsConvexBody S₁ := heS₁ ▸ hS_body.image_affineEquiv e
  have hK₁_body : Convex.IsConvexBody K₁ := hK.image_affineEquiv e
  have hL₁_body : Convex.IsConvexBody L₁ := hL.image_affineEquiv e
  have hK₁_smooth : hK₁_body.toConvexBody.IsSmooth := isSmooth_image_affineEquiv hK hK_smooth e
  have hS₁K₁ : S₁ ⊆ K₁ := heS₁ ▸ Set.image_mono hSK
  have h0S₁ : (0 : E) ∈ interior S₁ := zero_mem_interior_regularUnitSimplex hu
  have h0L₁ : (0 : E) ∈ interior L₁ := interior_mono (hS₁K₁.trans (Set.image_mono hKL)) h0S₁
  have hopt₁ : IsAffinelyOptimal K₁ S₁ L₁ 0 0 1 1 :=
    heS₁ ▸ isAffinelyOptimal_image_affineEquiv_zero_one
      (isAffinelyOptimal_maximal_simplex hK hKL hmax hS_simp hSK hS_max) e
  have hS₁_max : ∀ S' : Set E, Convex.IsSimplex S' → S' ⊆ K₁ →
      volume.real S' ≤ volume.real S₁ := by
    intro S' hS' hS'K₁
    have hpre_sub : (e.symm : E → E) '' S' ⊆ K := by
      rintro _ ⟨w, hw, rfl⟩; obtain ⟨k, hk, hwk⟩ := hS'K₁ hw; rwa [← hwk, e.symm_apply_apply]
    have hle := hS_max _ (hS'.image_affineEquiv e.symm) hpre_sub
    have himg_S' : (e : E → E) '' ((e.symm : E → E) '' S') = S' :=
      e.toEquiv.image_symm_image S'
    rw [← himg_S', ← heS₁, volumeReal_image_affineEquiv e, volumeReal_image_affineEquiv e]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  obtain ⟨_, N_in, M, y_in, a_in, z_out, b_out, lam_in, mu_out,
      hN_in, hM, hNM, hcp_in, hcp_out, hlam_pos, hmu_pos, hop, hsum_a, hsum_b, _⟩ :=
    thm_generaldecomp hK₁_body hS₁_body hL₁_body h0S₁ h0L₁ hopt₁
  have hcp_in' : ∀ i, IsContactPair K₁ S₁ (y_in i) (a_in i) := fun i ↦ by simpa using hcp_in i
  have hcp_out' : ∀ j, IsContactPair K₁ L₁ (z_out j) (b_out j) := fun j ↦ by simpa using hcp_out j
  choose idx ρ hρ_pos hy_in ha_in using fun i ↦
    contactPair_regularUnitSimplex_of_maximal_smooth hu hK₁_body hK₁_smooth hS₁K₁ hS₁_max
      (hcp_in' i)
  let μ : Fin (n + 1) → ℝ :=
    fun k ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = k), lam_in i * ρ i
  have hμ_sum_pos : 0 < ∑ k, μ k := by
    rw [show ∑ k, μ k = ∑ i, lam_in i * ρ i from
      Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _]
    exact Finset.sum_pos (fun i _ ↦ mul_pos (hlam_pos i) (hρ_pos i)) ⟨⟨0, hN_in⟩, Finset.mem_univ _⟩
  have hμ_vec_zero : ∑ k, μ k • u k = 0 := by
    refine (?_ : ∑ k, μ k • u k = ∑ i, lam_in i • a_in i).trans hsum_a
    have hterm (k : Fin (n + 1)) : μ k • u k =
        ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = k), lam_in i • a_in i := by
      dsimp only [μ]; rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2.symm, ha_in i, mul_smul]
    simp_rw [hterm]; exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  let c₀ : ℝ := (∑ j, μ j) / ((n : ℝ) + 1)
  have hc₀_pos : 0 < c₀ := div_pos hμ_sum_pos hn1_pos
  have hμ_eq (k : Fin (n + 1)) : μ k = c₀ := hu.eq_sum_div_of_sum_smul_eq_zero hμ_vec_zero k
  have hidx_surj : Function.Surjective idx := fun k ↦ by
    by_contra hnone; push Not at hnone
    have h0 : μ k = 0 := by
      dsimp [μ]; rw [show Finset.univ.filter (fun i ↦ idx i = k) = ∅ by ext i; simp [hnone i],
        Finset.sum_empty]
    linarith [hμ_eq k]
  have hN_ge : n + 1 ≤ N_in := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective idx hidx_surj
  have hM_le : M ≤ n ^ 2 + n := by change N_in + M ≤ (n + 1) ^ 2 at hNM; nlinarith
  let s : ℝ := ((n : ℝ) / ((n : ℝ) + 1)) / c₀
  have hs_pos : 0 < s := div_pos (div_pos hn_pos hn1_pos) hc₀_pos
  have hs_c₀ : s * c₀ = (n : ℝ) / ((n : ℝ) + 1) := div_mul_cancel₀ _ hc₀_pos.ne'
  have hscale_op {L_len : ℕ} (wt : Fin L_len → ℝ) (pt nr : Fin L_len → E) (x : E) :
      ∑ i, ((s * wt i) * ⟪x, nr i⟫_ℝ) • pt i = s • ∑ i, (wt i * ⟪x, nr i⟫_ℝ) • pt i := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc s, mul_smul]
  have hop_in_id (x : E) : ∑ i, ((s * lam_in i) * ⟪x, a_in i⟫_ℝ) • y_in i = x := by
    have hraw : ∑ i, (lam_in i * ⟪x, a_in i⟫_ℝ) • y_in i = ∑ k, (c₀ * ⟪x, u k⟫_ℝ) • u k := by
      have hterm (k : Fin (n + 1)) : (c₀ * ⟪x, u k⟫_ℝ) • u k =
          ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = k), (lam_in i * ⟪x, a_in i⟫_ℝ) • y_in i := by
        rw [← hμ_eq k]; dsimp only [μ]; rw [Finset.sum_mul, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← (Finset.mem_filter.mp hi).2, hy_in i, ha_in i, real_inner_smul_right, mul_assoc]
      simp_rw [hterm]
      exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
    rw [hscale_op, hraw, Finset.smul_sum, show ∑ k, s • ((c₀ * ⟪x, u k⟫_ℝ) • u k) =
      ∑ k, (((n : ℝ) / ((n : ℝ) + 1)) * ⟪x, u k⟫_ℝ) • u k from
        Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, ← mul_assoc, hs_c₀]]
    exact hu.sum_inner_smul x
  have hop_out_id (x : E) : ∑ j, ((s * mu_out j) * ⟪x, b_out j⟫_ℝ) • z_out j = x := by
    rw [hscale_op, ← hop x, ← hscale_op, hop_in_id x]
  have hsum_smul {L_len : ℕ} (wt : Fin L_len → ℝ) (nr : Fin L_len → E)
      (h0 : ∑ i, wt i • nr i = 0) : ∑ i, (s * wt i) • nr i = 0 := by
    rw [show ∑ i, (s * wt i) • nr i = s • ∑ i, wt i • nr i from by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_smul s (wt i) (nr i),
      h0, smul_zero]
  have hader : IsAderDecompAt ((e : E → E) '' S) K₁ L₁ LinearMap.id := by
    rw [heS, isAderDecompAt_iff]
    exact ⟨N_in, M, y_in, a_in, z_out, b_out, fun i ↦ s * lam_in i, fun j ↦ s * mu_out j,
      hN_in, hM, hcp_in', hcp_out', fun i ↦ mul_pos hs_pos (hlam_pos i),
      fun j ↦ mul_pos hs_pos (hmu_pos j), hop_in_id, hop_out_id,
      hsum_smul lam_in a_in hsum_a, hsum_smul mu_out b_out hsum_b⟩
  exact ⟨hader, M, z_out, b_out, fun j ↦ s * mu_out j, hM, hM_le, hcp_out',
    fun j ↦ mul_pos hs_pos (hmu_pos j), hop_out_id, hsum_smul mu_out b_out hsum_b⟩

/-- If `K ⊆ L` are convex bodies with `K` smooth and of maximal volume among all its affine images
contained in `L`, then any maximal-volume simplex `S ⊆ K` forms an affinely-optimal containment
chain `S ⊆ K ⊆ L` admitting an Ader decomposition with the identity operator `LinearMap.id`. -/
theorem cor_smooth_glmp_ader {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    {K L : Set E} (hK : Convex.IsConvexBody K) (hL : Convex.IsConvexBody L)
    (hKL : K ⊆ L) (hK_smooth : hK.toConvexBody.IsSmooth)
    (hmax : ∀ e : E ≃ᵃ[ℝ] E, (e : E → E) '' K ⊆ L →
      MeasureTheory.volume.real ((e : E → E) '' K) ≤ MeasureTheory.volume.real K) :
    ∃ S : Set E, Convex.IsSimplex S ∧ S ⊆ K ∧ IsAderDecompAt S K L LinearMap.id := by
  obtain ⟨S, hS_simp, hSK, hS_max⟩ := exists_maximal_volume_isSimplex hK
  obtain ⟨e, u, hu, heS⟩ := exists_affineEquiv_convexHull_regularUnitSimplex hS_simp
  obtain ⟨hader_img, _⟩ :=
    regular_position_smooth_decomp hK hL hKL hK_smooth hmax hS_simp hSK hS_max e hu heS
  have hT_eq : ((e.linear.toAffineEquiv.trans
      (AffineEquiv.constVAdd ℝ E (e 0)) : E ≃ᵃ[ℝ] E) : E → E) = e := by
    ext x; have h1 : e x = e.linear x +ᵥ e 0 := by simpa using e.map_vadd 0 x
    rw [h1]; simp [vadd_eq_add, add_comm]
  have hconj_id : (e.linear : E →ₗ[ℝ] E) ∘ₗ LinearMap.id ∘ₗ (e.linear.symm : E →ₗ[ℝ] E) =
      LinearMap.id := by ext x; simp
  have hlem := lem_aff_decomp K S L 0 0 1 1 e.linear (e 0) LinearMap.id
  dsimp only at hlem
  rw [hT_eq, zero_vadd, one_smul, zero_vadd, one_smul, hconj_id] at hlem
  exact ⟨S, hS_simp, hSK, hlem.mpr hader_img⟩

/-- John-type decomposition in the smooth case: if `K ⊆ L` are convex bodies in a nontrivial
finite-dimensional real inner product space `E` such that `K` is smooth and has maximal volume among
all its affine images contained in `L`, then there exist `1 ≤ N ≤ finrank ℝ E ^ 2 + finrank ℝ E`
contact pairs `(y i, a i)` of `K` and `L` and positive weights `lam i > 0` satisfying
`∑ i, (lam i * ⟪x, a i⟫) • y i = x` for all `x : E` and `∑ i, lam i • a i = 0`. -/
theorem cor_smooth_glmp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    {K L : Set E} (hK : Convex.IsConvexBody K) (hL : Convex.IsConvexBody L)
    (hKL : K ⊆ L) (hK_smooth : hK.toConvexBody.IsSmooth)
    (hmax : ∀ e : E ≃ᵃ[ℝ] E, (e : E → E) '' K ⊆ L →
      MeasureTheory.volume.real ((e : E → E) '' K) ≤ MeasureTheory.volume.real K) :
    ∃ (N : ℕ) (y a : Fin N → E) (lam : Fin N → ℝ),
      0 < N ∧
      N ≤ Module.finrank ℝ E ^ 2 + Module.finrank ℝ E ∧
      (∀ i, IsContactPair K L (y i) (a i)) ∧
      (∀ i, 0 < lam i) ∧
      (∀ x : E, ∑ i, (lam i * ⟪x, a i⟫_ℝ) • y i = x) ∧
      ∑ i, lam i • a i = 0 := by
  obtain ⟨S, hS_simp, hSK, hS_max⟩ := exists_maximal_volume_isSimplex hK
  obtain ⟨e, u, hu, heS⟩ := exists_affineEquiv_convexHull_regularUnitSimplex hS_simp
  obtain ⟨_, M, z, b, mu, hM_pos, hM_le, hcp_out, hmu_pos, hop_out, hsum_b⟩ :=
    regular_position_smooth_decomp hK hL hKL hK_smooth hmax hS_simp hSK hS_max e hu heS
  let adj : E →ₗ[ℝ] E := LinearMap.adjoint (e.symm.linear.symm : E →ₗ[ℝ] E)
  have he_symm_img (A : Set E) : (e.symm : E → E) '' ((e : E → E) '' A) = A := by ext w; simp
  have hcp_pull (j : Fin M) : IsContactPair K L (e.symm (z j)) (adj (b j)) := by
    have h1 := (isContactPair_image_affineEquiv_iff e.symm
      ((e : E → E) '' K) ((e : E → E) '' L) (z j) (b j)).mpr (hcp_out j)
    rwa [he_symm_img K, he_symm_img L] at h1
  have hsum_pull : ∑ j, mu j • adj (b j) = 0 := by
    simp only [← map_smul, ← map_sum, hsum_b, map_zero]
  have hop_pull (x : E) : ∑ j, (mu j * ⟪x, adj (b j)⟫_ℝ) • e.symm (z j) = x := by
    have he_symm_apply (w : E) : e.symm w = e.symm.linear w + e.symm 0 := by
      simpa [vadd_eq_add] using e.symm.map_vadd 0 w
    have hterm (j : Fin M) : (mu j * ⟪x, adj (b j)⟫_ℝ) • e.symm (z j) =
        (mu j * ⟪e.symm.linear.symm x, b j⟫_ℝ) • e.symm.linear (z j) +
          (mu j * ⟪e.symm.linear.symm x, b j⟫_ℝ) • e.symm 0 := by
      rw [LinearMap.adjoint_inner_right _ x (b j), LinearEquiv.coe_coe, he_symm_apply (z j),
        smul_add]
    have hscal_zero : ∑ j, mu j * ⟪e.symm.linear.symm x, b j⟫_ℝ = 0 := by
      rw [show ∑ j, mu j * ⟪e.symm.linear.symm x, b j⟫_ℝ =
          ⟪e.symm.linear.symm x, ∑ j, mu j • b j⟫_ℝ from by
        rw [inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ (real_inner_smul_right _ _ _).symm,
        hsum_b, inner_zero_right]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, hscal_zero, zero_smul, add_zero,
      show ∑ j, (mu j * ⟪e.symm.linear.symm x, b j⟫_ℝ) • e.symm.linear (z j) =
          e.symm.linear (∑ j, (mu j * ⟪e.symm.linear.symm x, b j⟫_ℝ) • z j) from by
        rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ (map_smul e.symm.linear _ (z j)).symm,
      hop_out (e.symm.linear.symm x), e.symm.linear.apply_symm_apply]
  exact ⟨M, fun j ↦ e.symm (z j), fun j ↦ adj (b j), mu, hM_pos, hM_le, hcp_pull, hmu_pos,
    hop_pull, hsum_pull⟩

end SmoothGlmp

end Papers.arxiv_2602_14847
