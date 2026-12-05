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

public import PaperLib.Geometry.Convex.JohnUniqueness
public import PaperLib.Geometry.Convex.Polar
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Core Definitions and Bridges for Affinely-Optimal Containment Chains

Shared mathematical definitions and basic API for the formalization of
*John-type decompositions for affinely-optimal positions of convex bodies*
(`arXiv:2602.14847v1`), built over canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- **Contact pairs**: `IsContactPair`, `isContactPair_def`, `isContactPair_iff`,
  `IsContactPair.symm`, `isContactPair_comm`, `IsContactPair.smul_right`,
  `isContactPair_of_subset`, `isContactPair_vadd_iff`, `isContactPair_smul_pos_iff`,
  `isContactPair_image_affineEquiv_iff`, `isContactPair_closedBall_iff`,
  `isContactPair_closedBall_zero_iff`.
- **Affinely-optimal containment chains & Ader decompositions**: `IsAffinelyOptimal`,
  `isAffinelyOptimal_def`, `isAffinelyOptimal_iff`, `isAffinelyOptimal_iff_linearEquiv`,
  `IsAffinelyOptimal.image_affineEquiv`, `IsAderDecompAt`, `isAderDecompAt_def`,
  `isAderDecompAt_iff`, `sum_mul_inner_eq_of_sum_rankOne_eq`.
- **Relative diameter, inradius & diameter triples**: `diameterWrt`, `diameterWrt_def`,
  `inradiusWrt`, `inradiusWrt_def`, `IsDiameterTriple`, `isDiameterTriple_def`,
  `isDiameterTriple_iff`.
- **Diagonalized & geometric-mean ellipsoids**: `HasEllipsoidCenter`, `hasEllipsoidCenter_def`,
  `hasEllipsoidCenter_iff`, `exists_hasEllipsoidCenter`, `hasEllipsoidCenter_unique`,
  `hasEllipsoidCenter_closedBall`, `diagEllipsoid`, `diagEllipsoid_def`, `mem_diagEllipsoid_iff`,
  `meanEllipsoid`, `meanEllipsoid_def`, `mem_meanEllipsoid_iff`, `meanEllipsoid_zero`,
  `meanEllipsoid_one`, `smul_diagEllipsoid`, `equalAxesSubspace`, `equalAxesSubspace_def`,
  `mem_equalAxesSubspace_iff`, `diagEllipsoid_inter_equalAxesSubspace`,
  `zero_mem_diagEllipsoid`.

## Source correspondence

Compiled source (`arXiv:2602.14847v1`):
`John-TypeDecompositionsForAffinely-OptimalPositionsOfConvexBodies.tex`.
- Contact pairs (L235–238): `IsContactPair`.
- Affinely-optimal containment chains (L277–288): `IsAffinelyOptimal`.
- Ader decompositions (L216–221, L867–870): `IsAderDecompAt`.
- Diameter, inradius & diameter triples (L1091–1113): `diameterWrt`, `inradiusWrt`,
  `IsDiameterTriple`.
- Diagonalized & geometric-mean ellipsoids (L1214–1235): `diagEllipsoid`, `meanEllipsoid`,
  `equalAxesSubspace`.
-/

public section

open Filter InnerProductSpace Metric Module Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2602_14847

/-! ### Contact Pairs -/

section ContactPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A **contact pair** `(y, a)` of sets `A, B ⊆ E` (intended for `A ⊆ B` or `B ⊆ A`): `y` lies
on `frontier A ∩ frontier B`, `a ≠ 0`, and `⟪a, x⟫ ≤ ⟪a, y⟫` for all `x ∈ A ∪ B`. When
`A ⊆ B`, `A ∪ B = B`; when `B ⊆ A`, `A ∪ B = A`. -/
def IsContactPair (A B : Set E) (y a : E) : Prop :=
  y ∈ frontier A ∩ frontier B ∧ a ≠ 0 ∧ ∀ x ∈ A ∪ B, ⟪a, x⟫_ℝ ≤ ⟪a, y⟫_ℝ

/-- Definitional unfolding of `IsContactPair`. -/
theorem isContactPair_def (A B : Set E) (y a : E) :
    IsContactPair A B y a =
      (y ∈ frontier A ∩ frontier B ∧ a ≠ 0 ∧ ∀ x ∈ A ∪ B, ⟪a, x⟫_ℝ ≤ ⟪a, y⟫_ℝ) := by
  rfl

/-- Characterization of `IsContactPair`. -/
@[simp]
theorem isContactPair_iff {A B : Set E} {y a : E} :
    IsContactPair A B y a ↔
      y ∈ frontier A ∩ frontier B ∧ a ≠ 0 ∧ ∀ x ∈ A ∪ B, ⟪a, x⟫_ℝ ≤ ⟪a, y⟫_ℝ :=
  Iff.rfl

theorem IsContactPair.mem_frontier_left {A B : Set E} {y a : E} (h : IsContactPair A B y a) :
    y ∈ frontier A :=
  h.1.1

theorem IsContactPair.mem_frontier_right {A B : Set E} {y a : E} (h : IsContactPair A B y a) :
    y ∈ frontier B :=
  h.1.2

theorem IsContactPair.ne_zero {A B : Set E} {y a : E} (h : IsContactPair A B y a) : a ≠ 0 :=
  h.2.1

theorem IsContactPair.inner_le {A B : Set E} {y a : E} (h : IsContactPair A B y a) {x : E}
    (hx : x ∈ A ∪ B) : ⟪a, x⟫_ℝ ≤ ⟪a, y⟫_ℝ :=
  h.2.2 x hx

/-- Contact pairs are symmetric in the two sets `A` and `B`. -/
theorem IsContactPair.symm {A B : Set E} {y a : E} (h : IsContactPair A B y a) :
    IsContactPair B A y a :=
  ⟨⟨h.1.2, h.1.1⟩, h.2.1, fun x hx ↦ h.2.2 x (Or.symm hx)⟩

/-- Symmetry of `IsContactPair` in `A` and `B`. -/
theorem isContactPair_comm (A B : Set E) (y a : E) :
    IsContactPair A B y a ↔ IsContactPair B A y a :=
  ⟨IsContactPair.symm, IsContactPair.symm⟩

/-- Positive scaling of the normal vector preserves contact pairs. -/
theorem IsContactPair.smul_right {A B : Set E} {y a : E} (h : IsContactPair A B y a)
    {ρ : ℝ} (hρ : 0 < ρ) : IsContactPair A B y (ρ • a) := by
  refine ⟨h.1, smul_ne_zero hρ.ne' h.2.1, fun x hx ↦ ?_⟩
  rw [real_inner_smul_left, real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (h.2.2 x hx) hρ.le

/-- When `A ⊆ B`, supporting `A ∪ B` reduces to supporting the outer body `B`. -/
theorem isContactPair_of_subset {A B : Set E} (hAB : A ⊆ B) (y a : E) :
    IsContactPair A B y a ↔ y ∈ frontier A ∩ frontier B ∧ a ≠ 0 ∧ ∀ x ∈ B, ⟪a, x⟫_ℝ ≤ ⟪a, y⟫_ℝ := by
  simp only [isContactPair_iff, union_eq_right.mpr hAB]

omit [InnerProductSpace ℝ E] in
private theorem frontier_vadd_eq (v : E) (A : Set E) : frontier (v +ᵥ A) = v +ᵥ frontier A := by
  have himg := (Homeomorph.addLeft v).image_frontier A
  have hv (S : Set E) : (Homeomorph.addLeft v) '' S = v +ᵥ S := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  rw [← hv A, ← hv (frontier A), himg]

private theorem frontier_smul_pos_eq {r : ℝ} (hr : 0 < r) (A : Set E) :
    frontier (r • A) = r • frontier A := by
  have himg := (Homeomorph.smulOfNeZero r hr.ne').image_frontier A
  simpa [Set.image_smul] using himg.symm

/-- Translation invariance of contact pairs. -/
theorem isContactPair_vadd_iff (v : E) (A B : Set E) (y a : E) :
    IsContactPair (v +ᵥ A) (v +ᵥ B) (v +ᵥ y) a ↔ IsContactPair A B y a := by
  simp only [isContactPair_iff, mem_inter_iff, frontier_vadd_eq, vadd_mem_vadd_set_iff]
  constructor
  · rintro ⟨hy, ha, hle⟩
    refine ⟨hy, ha, fun x hx ↦ ?_⟩
    have h1 := hle (v +ᵥ x) (by
      rcases hx with hx | hx
      · exact Or.inl (vadd_mem_vadd_set hx)
      · exact Or.inr (vadd_mem_vadd_set hx))
    simpa [vadd_eq_add, inner_add_right] using h1
  · rintro ⟨hy, ha, hle⟩
    refine ⟨hy, ha, fun x hx ↦ ?_⟩
    rcases hx with ⟨x₀, hx₀, rfl⟩ | ⟨x₀, hx₀, rfl⟩
    · simpa [vadd_eq_add, inner_add_right] using hle x₀ (Or.inl hx₀)
    · simpa [vadd_eq_add, inner_add_right] using hle x₀ (Or.inr hx₀)

/-- Positive dilation equivariance of contact pairs. -/
theorem isContactPair_smul_pos_iff {r : ℝ} (hr : 0 < r) (A B : Set E) (y a : E) :
    IsContactPair (r • A) (r • B) (r • y) a ↔ IsContactPair A B y a := by
  simp only [isContactPair_iff, mem_inter_iff, frontier_smul_pos_eq hr]
  rw [Set.smul_mem_smul_set_iff₀ hr.ne', Set.smul_mem_smul_set_iff₀ hr.ne']
  constructor
  · rintro ⟨hy, ha, hle⟩
    refine ⟨hy, ha, fun x hx ↦ ?_⟩
    have h1 := hle (r • x) (by
      rcases hx with hx | hx
      · exact Or.inl (Set.smul_mem_smul_set hx)
      · exact Or.inr (Set.smul_mem_smul_set hx))
    rw [real_inner_smul_right, real_inner_smul_right] at h1
    exact le_of_mul_le_mul_left h1 hr
  · rintro ⟨hy, ha, hle⟩
    refine ⟨hy, ha, fun x hx ↦ ?_⟩
    rcases hx with ⟨x₀, hx₀, rfl⟩ | ⟨x₀, hx₀, rfl⟩
    · rw [real_inner_smul_right, real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (hle x₀ (Or.inl hx₀)) hr.le
    · rw [real_inner_smul_right, real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (hle x₀ (Or.inr hx₀)) hr.le

/-- Affine-equivariance of contact pairs: if `e : E ≃ᵃ[ℝ] E`, `(y, a)` is a contact pair of
`A` and `B` iff `(e y, (e.linear.symm : E →ₗ[ℝ] E).adjoint a)` is a contact pair of `e '' A`
and `e '' B`. -/
theorem isContactPair_image_affineEquiv_iff [FiniteDimensional ℝ E] (e : E ≃ᵃ[ℝ] E)
    (A B : Set E) (y a : E) :
    IsContactPair (e '' A) (e '' B) (e y)
        (LinearMap.adjoint (e.linear.symm : E →ₗ[ℝ] E) a) ↔
      IsContactPair A B y a := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let hHomeo : E ≃ₜ E :=
    { toEquiv := e.toEquiv
      continuous_toFun := e.continuous_of_finiteDimensional
      continuous_invFun := e.symm.continuous_of_finiteDimensional }
  have hfront (S : Set E) : frontier (e '' S) = e '' frontier S :=
    (hHomeo.image_frontier S).symm
  have hadj_ne : LinearMap.adjoint (e.linear.symm : E →ₗ[ℝ] E) a ≠ 0 ↔ a ≠ 0 := by
    refine not_congr ⟨fun ha ↦ ?_, fun ha ↦ by rw [ha, map_zero]⟩
    have hzero : ⟪a, a⟫_ℝ = 0 := by
      have h1 : ⟪LinearMap.adjoint (e.linear.symm : E →ₗ[ℝ] E) a, e.linear a⟫_ℝ = 0 := by
        rw [ha, inner_zero_left]
      rw [LinearMap.adjoint_inner_left] at h1
      simpa using h1
    exact inner_self_eq_zero.mp hzero
  have hadj_inner (x : E) :
      ⟪LinearMap.adjoint (e.linear.symm : E →ₗ[ℝ] E) a, e x⟫_ℝ =
        ⟪a, x⟫_ℝ + ⟪a, e.linear.symm (e 0)⟫_ℝ := by
    have he : e x = e.linear x +ᵥ e 0 := by simpa [vadd_eq_add] using e.map_vadd 0 x
    rw [LinearMap.adjoint_inner_left, he, vadd_eq_add, map_add,
      LinearEquiv.coe_coe, e.linear.symm_apply_apply, inner_add_right]
  simp only [isContactPair_iff, mem_inter_iff, hfront, e.injective.mem_set_image, hadj_ne]
  constructor
  · rintro ⟨hy, ha, hle⟩
    refine ⟨hy, ha, fun x hx ↦ ?_⟩
    have h1 := hle (e x) (by
      rcases hx with hx | hx
      · exact Or.inl (mem_image_of_mem _ hx)
      · exact Or.inr (mem_image_of_mem _ hx))
    rw [hadj_inner, hadj_inner] at h1
    linarith
  · rintro ⟨hy, ha, hle⟩
    refine ⟨hy, ha, fun x hx ↦ ?_⟩
    rcases hx with ⟨x₀, hx₀, rfl⟩ | ⟨x₀, hx₀, rfl⟩
    · rw [hadj_inner, hadj_inner]; linarith [hle x₀ (Or.inl hx₀)]
    · rw [hadj_inner, hadj_inner]; linarith [hle x₀ (Or.inr hx₀)]

/-- Characterization of contact pairs when one body is a centered closed ball `closedBall 0 r`
with `r > 0` satisfying either `closedBall 0 r ⊆ A` or `A ⊆ closedBall 0 r`: any contact normal
is a positive scalar multiple of the contact point. -/
theorem isContactPair_closedBall_zero_iff {r : ℝ} (hr : 0 < r) {A : Set E}
    (hsub : closedBall (0 : E) r ⊆ A ∨ A ⊆ closedBall (0 : E) r) {y a : E} :
    IsContactPair A (closedBall (0 : E) r) y a ↔
      y ∈ frontier A ∧ ‖y‖ = r ∧ (∀ x ∈ A, ⟪y, x⟫_ℝ ≤ ‖y‖ ^ 2) ∧ ∃ ρ : ℝ, 0 < ρ ∧ a = ρ • y := by
  have hfrB : frontier (closedBall (0 : E) r) = sphere (0 : E) r :=
    frontier_closedBall 0 hr.ne'
  constructor
  · intro h
    have hyB : ‖y‖ = r := by
      have := h.mem_frontier_right
      rwa [hfrB, mem_sphere_zero_iff_norm] at this
    have hleB : ∀ x ∈ closedBall (0 : E) r, ⟪a, x⟫_ℝ ≤ ⟪a, y⟫_ℝ := fun x hx ↦ by
      rcases hsub with hBA | hAB
      · exact h.inner_le (Or.inl (hBA hx))
      · exact h.inner_le (Or.inr hx)
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr h.ne_zero
    have hx_ball : (r / ‖a‖) • a ∈ closedBall (0 : E) r := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ ha_pos.ne']
    have hge : r * ‖a‖ ≤ ⟪a, y⟫_ℝ := by
      have h1 := hleB ((r / ‖a‖) • a) hx_ball
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq] at h1
      have hcalc : (r / ‖a‖) * (‖a‖ * ‖a‖) = r * ‖a‖ := by field_simp [ha_pos.ne']
      linarith
    have hcs : ⟪a, y⟫_ℝ ≤ r * ‖a‖ := by
      calc ⟪a, y⟫_ℝ ≤ ‖a‖ * ‖y‖ := real_inner_le_norm a y
        _ = r * ‖a‖ := by rw [hyB, mul_comm]
    have hay : ⟪a, y⟫_ℝ = r * ‖a‖ := le_antisymm hcs hge
    have hdiff : ‖(r / ‖a‖) • a - y‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ ha_pos.ne', hyB, real_inner_smul_left, hay]
      field_simp [ha_pos.ne']
      ring
    have heq : (r / ‖a‖) • a = y := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
    have ha_eq : a = (‖a‖ / r) • y := by
      rw [← heq, smul_smul]
      have h1 : (‖a‖ / r) * (r / ‖a‖) = 1 := by field_simp [hr.ne', ha_pos.ne']
      rw [h1, one_smul]
    have hρ : 0 < ‖a‖ / r := div_pos ha_pos hr
    refine ⟨h.mem_frontier_left, hyB, fun x hx ↦ ?_, ‖a‖ / r, hρ, ha_eq⟩
    have hleA := h.inner_le (Or.inl hx)
    rw [ha_eq, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hleA
    exact le_of_mul_le_mul_left hleA hρ
  · rintro ⟨hyA, hyB, hleA, ρ, hρ, rfl⟩
    refine ⟨⟨hyA, ?_⟩, smul_ne_zero hρ.ne' ?_, fun x hx ↦ ?_⟩
    · rwa [hfrB, mem_sphere_zero_iff_norm]
    · intro hy0
      rw [hy0, norm_zero] at hyB
      linarith
    · rw [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      refine mul_le_mul_of_nonneg_left ?_ hρ.le
      rcases hx with hx | hx
      · exact hleA x hx
      · rw [mem_closedBall_zero_iff] at hx
        calc ⟪y, x⟫_ℝ ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
          _ ≤ ‖y‖ * r := mul_le_mul_of_nonneg_left hx (norm_nonneg y)
          _ = ‖y‖ ^ 2 := by rw [hyB, sq]

/-- Characterization of contact pairs with a translated closed ball `closedBall c r` (`r > 0`)
when either `closedBall c r ⊆ A` or `A ⊆ closedBall c r`: any contact normal is a positive
multiple of `y - c`. -/
theorem isContactPair_closedBall_iff (c : E) {r : ℝ} (hr : 0 < r) {A : Set E}
    (hsub : closedBall c r ⊆ A ∨ A ⊆ closedBall c r) {y a : E} :
    IsContactPair A (closedBall c r) y a ↔
      y ∈ frontier A ∧ ‖y - c‖ = r ∧ (∀ x ∈ A, ⟪y - c, x⟫_ℝ ≤ ⟪y - c, y⟫_ℝ) ∧
        ∃ ρ : ℝ, 0 < ρ ∧ a = ρ • (y - c) := by
  have hball : closedBall c r = c +ᵥ closedBall (0 : E) r := by
    ext x
    simp [mem_closedBall, dist_eq_norm, sub_eq_add_neg]
  have hshift : IsContactPair A (closedBall c r) y a ↔
      IsContactPair ((-c) +ᵥ A) (closedBall (0 : E) r) ((-c) +ᵥ y) a := by
    conv_lhs => rw [hball, show A = c +ᵥ ((-c) +ᵥ A) by rw [vadd_vadd, add_neg_cancel, zero_vadd],
      show y = c +ᵥ ((-c) +ᵥ y) by rw [vadd_vadd, add_neg_cancel, zero_vadd]]
    exact isContactPair_vadd_iff c _ _ _ _
  have hsub' : closedBall (0 : E) r ⊆ (-c) +ᵥ A ∨ (-c) +ᵥ A ⊆ closedBall (0 : E) r := by
    rcases hsub with h | h
    · left
      intro x hx
      rw [mem_vadd_set]
      refine ⟨c + x, h ?_, by simp [vadd_eq_add]⟩
      simpa [mem_closedBall, dist_eq_norm] using hx
    · right
      rintro x ⟨z, hz, rfl⟩
      simpa [mem_closedBall, dist_eq_norm, vadd_eq_add, sub_eq_add_neg, add_comm] using h hz
  rw [hshift, isContactPair_closedBall_zero_iff hr hsub']
  have hy_eq : (-c) +ᵥ y = y - c := by simp [vadd_eq_add, sub_eq_add_neg, add_comm]
  have hmem_fr : (-c) +ᵥ y ∈ frontier ((-c) +ᵥ A) ↔ y ∈ frontier A := by
    rw [frontier_vadd_eq, vadd_mem_vadd_set_iff]
  have hle_equiv : (∀ x ∈ (-c) +ᵥ A, ⟪y - c, x⟫_ℝ ≤ ‖y - c‖ ^ 2) ↔
      ∀ x ∈ A, ⟪y - c, x⟫_ℝ ≤ ⟪y - c, y⟫_ℝ := by
    have h_inner (u : E) : ⟪y - c, u⟫_ℝ = ⟪y - c, u - c⟫_ℝ + ⟪y - c, c⟫_ℝ := by
      rw [← inner_add_right, sub_add_cancel]
    constructor
    · intro h x hx
      have h1 := h ((-c) +ᵥ x) (vadd_mem_vadd_set hx)
      rw [vadd_eq_add, neg_add_eq_sub] at h1
      rw [h_inner x, h_inner y, real_inner_self_eq_norm_sq]
      linarith
    · rintro h _ ⟨x, hx, rfl⟩
      have h1 := h x hx
      dsimp only
      rw [vadd_eq_add, neg_add_eq_sub]
      rw [h_inner x, h_inner y, real_inner_self_eq_norm_sq] at h1
      linarith
  rw [hy_eq] at hmem_fr ⊢
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨hmem_fr.mp h1, h2, hle_equiv.mp h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨hmem_fr.mpr h1, h2, hle_equiv.mpr h3, h4⟩⟩

end ContactPair

/-! ### Affinely-Optimal Containment Chains and Ader Decompositions -/

section AffinelyOptimal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The containment chain `c +ᵥ r • L₁ ⊆ K ⊆ d +ᵥ R • L₂` is **affinely-optimal** if `r, R > 0`,
both inclusions hold, and for every linear operator `T : E →ₗ[ℝ] E`, translation vectors `c', d'`,
and reals `r', R' > 0` with `c' +ᵥ r' • L₁ ⊆ T '' K ⊆ d' +ᵥ R' • L₂`, one has
`R / r ≤ R' / r'`. -/
def IsAffinelyOptimal (K L₁ L₂ : Set E) (c d : E) (r R : ℝ) : Prop :=
  0 < r ∧ 0 < R ∧ c +ᵥ (r • L₁) ⊆ K ∧ K ⊆ d +ᵥ (R • L₂) ∧
    ∀ (T : E →ₗ[ℝ] E) (c' d' : E) (r' R' : ℝ),
      0 < r' → 0 < R' → c' +ᵥ (r' • L₁) ⊆ T '' K → T '' K ⊆ d' +ᵥ (R' • L₂) →
        R / r ≤ R' / r'

/-- Definitional unfolding of `IsAffinelyOptimal`. -/
theorem isAffinelyOptimal_def (K L₁ L₂ : Set E) (c d : E) (r R : ℝ) :
    IsAffinelyOptimal K L₁ L₂ c d r R =
      (0 < r ∧ 0 < R ∧ c +ᵥ (r • L₁) ⊆ K ∧ K ⊆ d +ᵥ (R • L₂) ∧
        ∀ (T : E →ₗ[ℝ] E) (c' d' : E) (r' R' : ℝ),
          0 < r' → 0 < R' → c' +ᵥ (r' • L₁) ⊆ T '' K → T '' K ⊆ d' +ᵥ (R' • L₂) →
            R / r ≤ R' / r') := by
  rfl

/-- Characterization of `IsAffinelyOptimal`. -/
@[simp]
theorem isAffinelyOptimal_iff {K L₁ L₂ : Set E} {c d : E} {r R : ℝ} :
    IsAffinelyOptimal K L₁ L₂ c d r R ↔
      0 < r ∧ 0 < R ∧ c +ᵥ (r • L₁) ⊆ K ∧ K ⊆ d +ᵥ (R • L₂) ∧
        ∀ (T : E →ₗ[ℝ] E) (c' d' : E) (r' R' : ℝ),
          0 < r' → 0 < R' → c' +ᵥ (r' • L₁) ⊆ T '' K → T '' K ⊆ d' +ᵥ (R' • L₂) →
            R / r ≤ R' / r' :=
  Iff.rfl

/-- When `L₁` has nonempty interior in finite dimensions, any linear operator `T` fitting
`c' +ᵥ r' • L₁ ⊆ T '' K` with `r' > 0` is necessarily invertible, so affine optimality may
equivalently be tested over linear equivalences `T : E ≃ₗ[ℝ] E`. -/
theorem isAffinelyOptimal_iff_linearEquiv [FiniteDimensional ℝ E] {K L₁ L₂ : Set E}
    (hL₁ : (interior L₁).Nonempty) {c d : E} {r R : ℝ} :
    IsAffinelyOptimal K L₁ L₂ c d r R ↔
      0 < r ∧ 0 < R ∧ c +ᵥ (r • L₁) ⊆ K ∧ K ⊆ d +ᵥ (R • L₂) ∧
        ∀ (T : E ≃ₗ[ℝ] E) (c' d' : E) (r' R' : ℝ),
          0 < r' → 0 < R' → c' +ᵥ (r' • L₁) ⊆ T '' K → T '' K ⊆ d' +ᵥ (R' • L₂) →
            R / r ≤ R' / r' := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun T ↦ h.2.2.2.2 (T : E →ₗ[ℝ] E)⟩, ?_⟩
  rintro ⟨hr, hR, h₁, h₂, hopt⟩
  refine ⟨hr, hR, h₁, h₂, fun T c' d' r' R' hr' hR' hsub₁ hsub₂ ↦ ?_⟩
  have hint : (interior (c' +ᵥ (r' • L₁))).Nonempty := by
    obtain ⟨x, hx⟩ := hL₁
    refine ⟨c' +ᵥ (r' • x), ?_⟩
    have hEq : c' +ᵥ (r' • L₁) = (Homeomorph.addLeft c') '' (r' • L₁) := by
      ext y
      simp only [mem_vadd_set, mem_image, Homeomorph.coe_addLeft, vadd_eq_add]
    rw [hEq, ← (Homeomorph.addLeft c').image_interior, interior_smul₀ hr'.ne']
    exact ⟨r' • x, Set.smul_mem_smul_set hx, rfl⟩
  have hT_range : LinearMap.range T = ⊤ := by
    by_contra hne
    have hnot : ∃ w : E, w ∉ LinearMap.range T := by
      by_contra hall
      push Not at hall
      exact hne (eq_top_iff.mpr fun x _ ↦ hall x)
    obtain ⟨w, hw⟩ := hnot
    have hw_ne : w ≠ 0 := fun hw0 ↦ hw (hw0 ▸ Submodule.zero_mem _)
    obtain ⟨z, hz⟩ := hint
    have hz_range : z ∈ interior (LinearMap.range T : Set E) :=
      interior_mono (hsub₁.trans (Set.image_subset_range _ _)) hz
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_range
    have ht : 0 < δ / (2 * ‖w‖) := div_pos hδ (mul_pos two_pos (norm_pos_iff.mpr hw_ne))
    have hzw : z + (δ / (2 * ‖w‖)) • w ∈ LinearMap.range T := interior_subset <| hδ_ball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul (δ / (2 * ‖w‖)) w,
        Real.norm_eq_abs, abs_of_nonneg ht.le]
      have hcalc : (δ / (2 * ‖w‖)) * ‖w‖ = δ / 2 := by
        field_simp [(norm_pos_iff.mpr hw_ne).ne']
      rw [hcalc]
      exact half_lt_self hδ)
    have hz_mem : z ∈ LinearMap.range T := interior_subset hz_range
    have hsmul : (δ / (2 * ‖w‖)) • w ∈ LinearMap.range T := by
      simpa using (LinearMap.range T).sub_mem hzw hz_mem
    exact hw (by
      have hinv : (δ / (2 * ‖w‖))⁻¹ * (δ / (2 * ‖w‖)) = 1 := inv_mul_cancel₀ ht.ne'
      rw [← one_smul ℝ w, ← hinv, mul_smul]
      exact (LinearMap.range T).smul_mem _ hsmul)
  have hsurj : Function.Surjective T := LinearMap.range_eq_top.mp hT_range
  let Te : E ≃ₗ[ℝ] E :=
    LinearEquiv.ofBijective T ⟨(LinearMap.injective_iff_surjective (f := T)).mpr hsurj, hsurj⟩
  exact hopt Te c' d' r' R' hr' hR' hsub₁ hsub₂

/-- Affine equivariance of `IsAffinelyOptimal`: applying an affine equivalence `e : E ≃ᵃ[ℝ] E`
to the whole chain `c +ᵥ r • L₁ ⊆ K ⊆ d +ᵥ R • L₂` preserves affine optimality. -/
theorem IsAffinelyOptimal.image_affineEquiv {K L₁ L₂ : Set E} {c d : E} {r R : ℝ}
    (h : IsAffinelyOptimal K L₁ L₂ c d r R) (e : E ≃ᵃ[ℝ] E) :
    IsAffinelyOptimal (e '' K) (e.linear '' L₁) (e.linear '' L₂) (e c) (e d) r R := by
  have he_apply (x : E) : e x = e.linear x + e 0 := by
    simpa [vadd_eq_add] using e.map_vadd 0 x
  have he_vadd (s : Set E) (v : E) (a : ℝ) :
      e '' (v +ᵥ (a • s)) = e v +ᵥ (a • (e.linear '' s)) := by
    ext y
    simp only [mem_image, mem_vadd_set, Set.mem_smul_set, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨a • e.linear x, ⟨e.linear x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      rw [he_apply (v + a • x), he_apply v, map_add, map_smul]
      abel
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨v + a • x, ⟨a • x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      rw [he_apply (v + a • x), he_apply v, map_add, map_smul]
      abel
  refine ⟨h.1, h.2.1, ?_, ?_, fun T c' d' r' R' hr' hR' hsub₁ hsub₂ ↦ ?_⟩
  · rw [← he_vadd L₁ c r]
    exact Set.image_mono h.2.2.1
  · rw [← he_vadd L₂ d R]
    exact Set.image_mono h.2.2.2.1
  · let S : E →ₗ[ℝ] E := (e.linear.symm : E →ₗ[ℝ] E) ∘ₗ T ∘ₗ (e.linear : E →ₗ[ℝ] E)
    let shift : E := -e.linear.symm (T (e 0))
    have himg : S '' K = shift +ᵥ ((e.linear.symm : E →ₗ[ℝ] E) '' (T '' (e '' K))) := by
      ext z
      simp only [S, shift, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, mem_image,
        mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨e.linear.symm (T (e x)), ⟨T (e x), ⟨e x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        rw [he_apply x, map_add T, map_add e.linear.symm]
        abel
      · rintro ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        rw [he_apply x, map_add T, map_add e.linear.symm]
        abel
    have hpre (s : Set E) (v : E) (a : ℝ) :
        (e.linear.symm : E →ₗ[ℝ] E) '' (v +ᵥ (a • (e.linear '' s))) =
          (e.linear.symm v) +ᵥ (a • s) := by
      ext y
      simp only [mem_image, mem_vadd_set, Set.mem_smul_set, vadd_eq_add, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        refine ⟨a • x, ⟨x, hx, rfl⟩, ?_⟩
        rw [map_add, map_smul, e.linear.symm_apply_apply, add_comm]
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨v + a • e.linear x, ⟨a • e.linear x, ⟨e.linear x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        rw [map_add, map_smul, e.linear.symm_apply_apply, add_comm]
    have hS₁ : (shift + e.linear.symm c') +ᵥ (r' • L₁) ⊆ S '' K := by
      rw [himg, ← vadd_vadd, ← hpre L₁ c' r']
      exact Set.vadd_set_mono (Set.image_mono hsub₁)
    have hS₂ : S '' K ⊆ (shift + e.linear.symm d') +ᵥ (R' • L₂) := by
      rw [himg, ← vadd_vadd, ← hpre L₂ d' R']
      exact Set.vadd_set_mono (Set.image_mono hsub₂)
    exact h.2.2.2.2 S _ _ r' R' hr' hR' hS₁ hS₂

/-- An **Ader decomposition** for the containment chain `A ⊆ B ⊆ C` with linear operator
`M : E →ₗ[ℝ] E`: `N, K ≥ 1`, contact pairs `(y i, a i)` of `B` and `A`, contact pairs
`(z j, b j)` of `B` and `C`, and positive weights `λ i, μ j > 0` satisfying
`∑ i, λ i • rankOne (y i) (a i) = M = ∑ j, μ j • rankOne (z j) (b j)` and
`∑ i, λ i • a i = 0 = ∑ j, μ j • b j`. -/
def IsAderDecompAt (A B C : Set E) (M : E →ₗ[ℝ] E) : Prop :=
  ∃ (N K : ℕ) (y a : Fin N → E) (z b : Fin K → E) (lam : Fin N → ℝ) (mu : Fin K → ℝ),
    0 < N ∧ 0 < K ∧
    (∀ i, IsContactPair B A (y i) (a i)) ∧
    (∀ j, IsContactPair B C (z j) (b j)) ∧
    (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
    (∀ x : E, ∑ i, (lam i * ⟪x, a i⟫_ℝ) • y i = M x) ∧
    (∀ x : E, ∑ j, (mu j * ⟪x, b j⟫_ℝ) • z j = M x) ∧
    ∑ i, lam i • a i = 0 ∧ ∑ j, mu j • b j = 0

/-- Definitional unfolding of `IsAderDecompAt`. -/
theorem isAderDecompAt_def (A B C : Set E) (M : E →ₗ[ℝ] E) :
    IsAderDecompAt A B C M =
      ∃ (N K : ℕ) (y a : Fin N → E) (z b : Fin K → E) (lam : Fin N → ℝ) (mu : Fin K → ℝ),
        0 < N ∧ 0 < K ∧
        (∀ i, IsContactPair B A (y i) (a i)) ∧
        (∀ j, IsContactPair B C (z j) (b j)) ∧
        (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
        (∀ x : E, ∑ i, (lam i * ⟪x, a i⟫_ℝ) • y i = M x) ∧
        (∀ x : E, ∑ j, (mu j * ⟪x, b j⟫_ℝ) • z j = M x) ∧
        ∑ i, lam i • a i = 0 ∧ ∑ j, mu j • b j = 0 := by
  rfl

/-- Characterization of `IsAderDecompAt`. -/
theorem isAderDecompAt_iff {A B C : Set E} {M : E →ₗ[ℝ] E} :
    IsAderDecompAt A B C M ↔
      ∃ (N K : ℕ) (y a : Fin N → E) (z b : Fin K → E) (lam : Fin N → ℝ) (mu : Fin K → ℝ),
        0 < N ∧ 0 < K ∧
        (∀ i, IsContactPair B A (y i) (a i)) ∧
        (∀ j, IsContactPair B C (z j) (b j)) ∧
        (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
        (∀ x : E, ∑ i, (lam i * ⟪x, a i⟫_ℝ) • y i = M x) ∧
        (∀ x : E, ∑ j, (mu j * ⟪x, b j⟫_ℝ) • z j = M x) ∧
        ∑ i, lam i • a i = 0 ∧ ∑ j, mu j • b j = 0 :=
  Iff.rfl

/-- Comparing traces in an Ader-type operator identity `∑ i, (λ i * ⟪x, a i⟫) • y i = M x =
∑ j, (μ j * ⟪x, b j⟫) • z j` yields `∑ i, λ i * ⟪y i, a i⟫ = ∑ j, μ j * ⟪z j, b j⟫`. -/
theorem sum_mul_inner_eq_of_sum_rankOne_eq [FiniteDimensional ℝ E] {N K : ℕ}
    {y a : Fin N → E} {z b : Fin K → E} {lam : Fin N → ℝ} {mu : Fin K → ℝ}
    (hEq : ∀ x : E, ∑ i, (lam i * ⟪x, a i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, b j⟫_ℝ) • z j) :
    ∑ i, lam i * ⟪y i, a i⟫_ℝ = ∑ j, mu j * ⟪z j, b j⟫_ℝ := by
  let B := stdOrthonormalBasis ℝ E
  have htrace (M : ℕ) (w u : Fin M → E) (c : Fin M → ℝ) :
      ∑ k, ⟪B k, ∑ i, (c i * ⟪B k, u i⟫_ℝ) • w i⟫_ℝ = ∑ i, c i * ⟪w i, u i⟫_ℝ := by
    simp only [inner_sum, inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : ∑ k, c i * ⟪B k, u i⟫_ℝ * ⟪B k, w i⟫_ℝ =
        c i * ∑ k, ⟪w i, B k⟫_ℝ * ⟪B k, u i⟫_ℝ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_comm (B k) (w i)]
      ring
    rw [hmul, B.sum_inner_mul_inner]
  have h1 := htrace N y a lam
  have h2 := htrace K z b mu
  have h3 : ∑ k, ⟪B k, ∑ i, (lam i * ⟪B k, a i⟫_ℝ) • y i⟫_ℝ =
      ∑ k, ⟪B k, ∑ j, (mu j * ⟪B k, b j⟫_ℝ) • z j⟫_ℝ :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hEq (B k)]
  linarith

end AffinelyOptimal

/-! ### Relative Diameter, Inradius, and Diameter Triples -/

section DiameterInradius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **diameter** `D(K, L)` of `K` with respect to an origin-symmetric convex body `L`:
`D(K, L) = sup { ‖x - y‖_L : x, y ∈ K }`. -/
noncomputable def diameterWrt (K L : Set E) : ℝ :=
  sSup ((fun p : E × E ↦ gauge L (p.1 - p.2)) '' (K ×ˢ K))

/-- Definitional unfolding of `diameterWrt`. -/
theorem diameterWrt_def (K L : Set E) :
    diameterWrt K L = sSup ((fun p : E × E ↦ gauge L (p.1 - p.2)) '' (K ×ˢ K)) := by
  rfl

/-- The **inradius** `r(K, L)` of `K` with respect to `L`:
`r(K, L) = sup { ρ ≥ 0 : ρ • L + c ⊆ K for some c ∈ E }`. -/
noncomputable def inradiusWrt (K L : Set E) : ℝ :=
  sSup {ρ : ℝ | 0 ≤ ρ ∧ ∃ c : E, c +ᵥ (ρ • L) ⊆ K}

/-- Definitional unfolding of `inradiusWrt`. -/
theorem inradiusWrt_def (K L : Set E) :
    inradiusWrt K L = sSup {ρ : ℝ | 0 ≤ ρ ∧ ∃ c : E, c +ᵥ (ρ • L) ⊆ K} := by
  rfl

/-- A **diameter triple** `(y, z, b)` of `K` with respect to `L`: `y, z ∈ K`,
`b ∈ L^∘`, and `⟪y - z, b⟫ = ‖y - z‖_L = D(K, L)`. -/
def IsDiameterTriple (K L : Set E) (y z b : E) : Prop :=
  y ∈ K ∧ z ∈ K ∧ b ∈ InnerProductSpace.oneSidedPolar L ∧
    ⟪y - z, b⟫_ℝ = gauge L (y - z) ∧ gauge L (y - z) = diameterWrt K L

/-- Definitional unfolding of `IsDiameterTriple`. -/
theorem isDiameterTriple_def (K L : Set E) (y z b : E) :
    IsDiameterTriple K L y z b =
      (y ∈ K ∧ z ∈ K ∧ b ∈ InnerProductSpace.oneSidedPolar L ∧
        ⟪y - z, b⟫_ℝ = gauge L (y - z) ∧ gauge L (y - z) = diameterWrt K L) := by
  rfl

/-- Characterization of `IsDiameterTriple`. -/
@[simp]
theorem isDiameterTriple_iff {K L : Set E} {y z b : E} :
    IsDiameterTriple K L y z b ↔
      y ∈ K ∧ z ∈ K ∧ b ∈ InnerProductSpace.oneSidedPolar L ∧
        ⟪y - z, b⟫_ℝ = gauge L (y - z) ∧ gauge L (y - z) = diameterWrt K L :=
  Iff.rfl

end DiameterInradius

/-! ### Diagonalized Ellipsoids, Geometric-Mean Ellipsoids, and Ellipsoid Centers -/

section EllipsoidDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `HasEllipsoidCenter S c` means `S` is an ellipsoid centered at `c`, i.e.,
`S = c +ᵥ (T '' closedBall 0 1)` for some linear equivalence `T : E ≃ₗ[ℝ] E`. -/
def HasEllipsoidCenter (S : Set E) (c : E) : Prop :=
  ∃ T : E ≃ₗ[ℝ] E, S = c +ᵥ (T '' closedBall (0 : E) 1)

/-- Definitional unfolding of `HasEllipsoidCenter`. -/
theorem hasEllipsoidCenter_def (S : Set E) (c : E) :
    HasEllipsoidCenter S c = ∃ T : E ≃ₗ[ℝ] E, S = c +ᵥ (T '' closedBall (0 : E) 1) := by
  rfl

/-- Characterization of `HasEllipsoidCenter`. -/
@[simp]
theorem hasEllipsoidCenter_iff {S : Set E} {c : E} :
    HasEllipsoidCenter S c ↔ ∃ T : E ≃ₗ[ℝ] E, S = c +ᵥ (T '' closedBall (0 : E) 1) :=
  Iff.rfl

/-- Every ellipsoid has a center. -/
theorem exists_hasEllipsoidCenter {S : Set E} (hS : Convex.IsEllipsoid S) :
    ∃ c : E, HasEllipsoidCenter S c := by
  rw [Convex.isEllipsoid_iff_exists_linearEquiv_add] at hS
  obtain ⟨T, c, rfl⟩ := hS
  refine ⟨c, T, ?_⟩
  ext y
  simp [mem_vadd_set, vadd_eq_add, add_comm]

/-- Uniqueness of the center of an ellipsoid. -/
theorem hasEllipsoidCenter_unique {S : Set E} {c₁ c₂ : E}
    (h₁ : HasEllipsoidCenter S c₁) (h₂ : HasEllipsoidCenter S c₂) : c₁ = c₂ := by
  obtain ⟨T₁, rfl⟩ := h₁
  obtain ⟨T₂, hT₂⟩ := h₂
  have h1 : c₁ +ᵥ (T₁ '' closedBall (0 : E) 1) =
      (fun x ↦ T₁ x + c₁) '' closedBall (0 : E) 1 := by
    ext y; simp [mem_vadd_set, vadd_eq_add, add_comm]
  have h2 : c₂ +ᵥ (T₂ '' closedBall (0 : E) 1) =
      (fun x ↦ T₂ x + c₂) '' closedBall (0 : E) 1 := by
    ext y; simp [mem_vadd_set, vadd_eq_add, add_comm]
  rw [h1, h2] at hT₂
  exact Convex.IsEllipsoid.center_unique hT₂

/-- A closed ball of positive radius `r > 0` centered at `c` has ellipsoid center `c`. -/
theorem hasEllipsoidCenter_closedBall (c : E) {r : ℝ} (hr : 0 < r) :
    HasEllipsoidCenter (closedBall c r) c := by
  let T : E ≃ₗ[ℝ] E :=
    { toLinearMap := r • LinearMap.id
      invFun := fun x ↦ r⁻¹ • x
      left_inv := fun x ↦ by simp [smul_smul, hr.ne']
      right_inv := fun x ↦ by simp [smul_smul, hr.ne'] }
  refine ⟨T, ?_⟩
  ext y
  simp only [mem_closedBall, dist_eq_norm, mem_vadd_set, mem_image, vadd_eq_add]
  constructor
  · intro hy
    refine ⟨T (r⁻¹ • (y - c)), ⟨r⁻¹ • (y - c), ?_, rfl⟩, ?_⟩
    · rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        inv_mul_le_one₀ hr]
      exact hy
    · have hTy : T (r⁻¹ • (y - c)) = y - c := by
        change r • (r⁻¹ • (y - c)) = y - c
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      rw [hTy]
      abel
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [sub_zero] at hx
    have hTx : T x = r • x := rfl
    rw [hTx, add_comm c, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hx

/-- Origin-centered ellipsoid diagonalized in an orthonormal basis `v` with semi-axes `α`:
`{x | ∑ i, ⟪x, v i⟫^2 / α i ^ 2 ≤ 1}`. -/
def diagEllipsoid {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E) (α : ι → ℝ) : Set E :=
  {x : E | ∑ i : ι, ⟪x, v i⟫_ℝ ^ 2 / α i ^ 2 ≤ 1}

/-- Definitional unfolding of `diagEllipsoid`. -/
theorem diagEllipsoid_def {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E) (α : ι → ℝ) :
    diagEllipsoid v α = {x : E | ∑ i : ι, ⟪x, v i⟫_ℝ ^ 2 / α i ^ 2 ≤ 1} := by
  rfl

/-- Membership characterization for `diagEllipsoid`. -/
@[simp]
theorem mem_diagEllipsoid_iff {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (α : ι → ℝ) {x : E} :
    x ∈ diagEllipsoid v α ↔ ∑ i : ι, ⟪x, v i⟫_ℝ ^ 2 / α i ^ 2 ≤ 1 :=
  Iff.rfl

/-- The geometric-mean ellipsoid `E_λ` interpolating between `closedBall 0 1` (`λ = 0`) and
`diagEllipsoid v α` (`λ = 1`): `diagEllipsoid v (fun i ↦ α i ^ lam)`. -/
noncomputable def meanEllipsoid {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (α : ι → ℝ) (lam : ℝ) : Set E :=
  diagEllipsoid v (fun i ↦ α i ^ lam)

/-- Definitional unfolding of `meanEllipsoid`. -/
theorem meanEllipsoid_def {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (α : ι → ℝ) (lam : ℝ) :
    meanEllipsoid v α lam = diagEllipsoid v (fun i ↦ α i ^ lam) := by
  rfl

/-- Membership characterization for `meanEllipsoid`. -/
@[simp]
theorem mem_meanEllipsoid_iff {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (α : ι → ℝ) (lam : ℝ) {x : E} :
    x ∈ meanEllipsoid v α lam ↔ ∑ i : ι, ⟪x, v i⟫_ℝ ^ 2 / (α i ^ lam) ^ 2 ≤ 1 := by
  rw [meanEllipsoid_def, mem_diagEllipsoid_iff]

/-- At `λ = 0`, `meanEllipsoid v α 0` equals the Euclidean unit ball `closedBall 0 1`. -/
@[simp]
theorem meanEllipsoid_zero {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (α : ι → ℝ) : meanEllipsoid v α 0 = closedBall (0 : E) 1 := by
  ext x
  simp only [mem_meanEllipsoid_iff, Real.rpow_zero, one_pow, div_one,
    mem_closedBall_zero_iff]
  have hsum : ∑ i : ι, ⟪x, v i⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
    have h := v.sum_sq_norm_inner_right x
    simpa [Real.norm_eq_abs, sq_abs, real_inner_comm] using h
  rw [hsum]
  exact sq_le_one_iff_abs_le_one _ |>.trans (by simp [abs_norm])

/-- At `λ = 1`, `meanEllipsoid v α 1` equals `diagEllipsoid v α`. -/
@[simp]
theorem meanEllipsoid_one {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (α : ι → ℝ) : meanEllipsoid v α 1 = diagEllipsoid v α := by
  simp [meanEllipsoid_def]

/-- Positive scaling of a diagonalized ellipsoid rescales all semi-axes by `r`. -/
theorem smul_diagEllipsoid {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (α : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    r • diagEllipsoid v α = diagEllipsoid v (fun i ↦ r * α i) := by
  ext x
  simp only [Set.mem_smul_set, mem_diagEllipsoid_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    calc ∑ i : ι, ⟪r • y, v i⟫_ℝ ^ 2 / (r * α i) ^ 2
        = ∑ i : ι, ⟪y, v i⟫_ℝ ^ 2 / α i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_smul_left, mul_pow, mul_pow]
          have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
          field_simp
      _ ≤ 1 := hy
  · intro hx
    refine ⟨r⁻¹ • x, ?_, ?_⟩
    · calc ∑ i : ι, ⟪r⁻¹ • x, v i⟫_ℝ ^ 2 / α i ^ 2
          = ∑ i : ι, ⟪x, v i⟫_ℝ ^ 2 / (r * α i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [real_inner_smul_left, mul_pow, mul_pow]
            have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
            field_simp
        _ ≤ 1 := hx
    · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

/-- The linear subspace `𝒱_E = span { v i | α i = 1 }` of unit semi-axes of `diagEllipsoid v α`. -/
def equalAxesSubspace {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (α : ι → ℝ) : Submodule ℝ E :=
  Submodule.span ℝ {x : E | ∃ i : ι, α i = 1 ∧ x = v i}

/-- Definitional unfolding of `equalAxesSubspace`. -/
theorem equalAxesSubspace_def {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (α : ι → ℝ) :
    equalAxesSubspace v α = Submodule.span ℝ {x : E | ∃ i : ι, α i = 1 ∧ x = v i} := by
  rfl

/-- Orthogonal-coordinate characterization of `equalAxesSubspace`: `x ∈ 𝒱_E` iff
`⟪x, v i⟫ = 0` for every index `i` with `α i ≠ 1`. -/
theorem mem_equalAxesSubspace_iff {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (α : ι → ℝ) {x : E} :
    x ∈ equalAxesSubspace v α ↔ ∀ i : ι, α i ≠ 1 → ⟪x, v i⟫_ℝ = 0 := by
  constructor
  · intro hx i hi
    refine Submodule.span_induction (p := fun y _ ↦ ⟪y, v i⟫_ℝ = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, hj, rfl⟩
      have hij : j ≠ i := fun h ↦ hi (h ▸ hj)
      exact v.orthonormal.inner_eq_zero hij
    · simp
    · intro y z _ _ hy hz
      rw [inner_add_left, hy, hz, add_zero]
    · intro c y _ hy
      rw [real_inner_smul_left, hy, mul_zero]
  · intro hx
    have hrepr : x = ∑ i : ι, ⟪v i, x⟫_ℝ • v i := (v.sum_repr' x).symm
    rw [hrepr]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : α i = 1
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · have h0 : ⟪v i, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact hx i hi
      rw [h0, zero_smul]
      exact Submodule.zero_mem _

/-- Every vector in `diagEllipsoid v α` intersecting `equalAxesSubspace v α` lies in the unit
ball of `equalAxesSubspace v α`: `diagEllipsoid v α ∩ 𝒱_E = closedBall 0 1 ∩ 𝒱_E`. -/
theorem diagEllipsoid_inter_equalAxesSubspace {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) (α : ι → ℝ) :
    diagEllipsoid v α ∩ (equalAxesSubspace v α : Set E) =
      closedBall (0 : E) 1 ∩ (equalAxesSubspace v α : Set E) := by
  ext x
  simp only [mem_inter_iff, mem_diagEllipsoid_iff, SetLike.mem_coe, mem_equalAxesSubspace_iff,
    mem_closedBall_zero_iff]
  refine ⟨fun ⟨hx, hxV⟩ ↦ ⟨?_, hxV⟩, fun ⟨hx, hxV⟩ ↦ ⟨?_, hxV⟩⟩
  · have hsum : ∑ i : ι, ⟪x, v i⟫_ℝ ^ 2 = ∑ i : ι, ⟪x, v i⟫_ℝ ^ 2 / α i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : α i = 1
      · simp [hi]
      · simp [hxV i hi]
    have hnorm : ‖x‖ ^ 2 = ∑ i : ι, ⟪x, v i⟫_ℝ ^ 2 := by
      have h := v.sum_sq_norm_inner_right x
      simpa [Real.norm_eq_abs, sq_abs, real_inner_comm] using h.symm
    have hsq : ‖x‖ ^ 2 ≤ 1 := by linarith
    exact (sq_le_one_iff_abs_le_one _).mp hsq |> fun h ↦ by simpa [abs_norm] using h
  · have hsum : ∑ i : ι, ⟪x, v i⟫_ℝ ^ 2 / α i ^ 2 = ∑ i : ι, ⟪x, v i⟫_ℝ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : α i = 1
      · simp [hi]
      · simp [hxV i hi]
    have hnorm : ‖x‖ ^ 2 = ∑ i : ι, ⟪x, v i⟫_ℝ ^ 2 := by
      have h := v.sum_sq_norm_inner_right x
      simpa [Real.norm_eq_abs, sq_abs, real_inner_comm] using h.symm
    rw [hsum, ← hnorm]
    exact (sq_le_one_iff_abs_le_one _).mpr (by simpa [abs_norm] using hx)

/-- Symmetry around `0`: `0 ∈ diagEllipsoid v α`. -/
theorem zero_mem_diagEllipsoid {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (α : ι → ℝ) : (0 : E) ∈ diagEllipsoid v α := by
  simp

end EllipsoidDefs

end Papers.arxiv_2602_14847
