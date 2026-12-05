module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wacharin Wichiramala, Chatchawan Panraksa,
   "Wetzel's 30-60-90 Triangle Covers Unit Arcs", arXiv:2606.14625,
   https://arxiv.org/abs/2606.14625. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14625.SupportExposure
public import Papers.arxiv_2606_14625.PolygonalReduction

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Support-Contact Unimodality, Lambda Normalization, and Role Trichotomy

This module formalizes the normalized horizontal $\Lambda$-position, general positive and negative
support-contact ordering and outer-propagation rules, the $\pm 120^\circ$ and $\pm 150^\circ$
role trichotomy, support-contact unimodality for non-collinear simple polygonal arcs, and existence
of parallel horizontal $\Lambda$-contacts under Euclidean rigid motions.

## Main declarations

- `Papers.arxiv_2606_14625.InNormalizedLambdaPosition`,
  `Papers.arxiv_2606_14625.pos_angle_param_ge_t0`,
  `Papers.arxiv_2606_14625.pos_angles_inner_order`,
  `Papers.arxiv_2606_14625.pos_angles_outer_propagation`,
  `Papers.arxiv_2606_14625.neg_angle_param_le_t0`,
  `Papers.arxiv_2606_14625.neg_angles_inner_order`,
  `Papers.arxiv_2606_14625.neg_angles_outer_propagation`,
  `Papers.arxiv_2606_14625.role_trichotomy`.
- `Papers.arxiv_2606_14625.contactParams`,
  `Papers.arxiv_2606_14625.interior_convexHull_nonempty_of_not_coveredBy`,
  `Papers.arxiv_2606_14625.exists_parallel_lambda_contacts`,
  `Papers.arxiv_2606_14625.exists_parallel_lambda_contacts_of_not_coveredBy`.
- `Papers.arxiv_2606_14625.endpointContacts`,
  `Papers.arxiv_2606_14625.leftContactBranch`,
  `Papers.arxiv_2606_14625.rightContactBranch`,
  `Papers.arxiv_2606_14625.support_exposure_arc_lt_pi`,
  `Papers.arxiv_2606_14625.support_contact_step_structure`,
  `Papers.arxiv_2606_14625.support_contact_no_zigzag`,
  `Papers.arxiv_2606_14625.support_contact_unimodality`.

## Source correspondence

- `arXiv:2606.14625`, Section 2.2 (`subsec:lambda`): parallel-support $\Lambda$-normalization.
- `arXiv:2606.14625`, Section 2.4 (`thm:imported-support-contact`): support-contact unimodality.
- `arXiv:2606.14625`, Appendix B.3 (`cor:role-trichotomy`): role trichotomy, inner order, and
  mixed-pair exclusion.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_14625

open Filter Metric Real Set Topology

private lemma plane_ext_iff (p q : Plane) : p = q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption

/-- Normalized horizontal $\Lambda$-position for a continuous simple curve `γ` on `[0, ℓ]` with
ordered parallel horizontal support contacts `0 ≤ t_neg3 < t_0 < t_3 ≤ ℓ`:
`L_{0°}` is `y = 0` with first and last contacts `γ t_neg3 = (0, 0)` and `γ t_3` (`(γ t_3)₀ > 0`),
and `L_{180°}` is `y = (γ t_0)₁ > 0` touching `γ` at `t_0`. -/
structure InNormalizedLambdaPosition (γ : ℝ → Plane) (ℓ t_neg3 t_0 t_3 : ℝ) : Prop where
  /-- Positive parameter length `0 < ℓ`. -/
  ell_pos : 0 < ℓ
  /-- Continuity of `γ` on `[0, ℓ]`. -/
  continuousOn : ContinuousOn γ (Set.Icc 0 ℓ)
  /-- Simplicity (injectivity) of `γ` on `[0, ℓ]`. -/
  injOn : Set.InjOn γ (Set.Icc 0 ℓ)
  /-- Nonnegativity `0 ≤ t_neg3`. -/
  t_neg3_nonneg : 0 ≤ t_neg3
  /-- Strict parameter order `t_neg3 < t_0`. -/
  t_neg3_lt_t0 : t_neg3 < t_0
  /-- Strict parameter order `t_0 < t_3`. -/
  t0_lt_t3 : t_0 < t_3
  /-- Upper parameter bound `t_3 ≤ ℓ`. -/
  t3_le_ell : t_3 ≤ ℓ
  /-- Lower-left anchor normalization `γ t_neg3 = (0, 0)`. -/
  eval_t_neg3 : γ t_neg3 = !₂[0, 0]
  /-- Lower-right horizontal contact `(γ t_3) 1 = 0`. -/
  eval_t3_y : (γ t_3) 1 = 0
  /-- Positive horizontal separation `0 < (γ t_3) 0`. -/
  eval_t3_x_pos : 0 < (γ t_3) 0
  /-- Strip bounds `0 ≤ (γ t) 1 ≤ (γ t_0) 1` across `[0, ℓ]`. -/
  y_bounds : ∀ t ∈ Set.Icc 0 ℓ, 0 ≤ (γ t) 1 ∧ (γ t) 1 ≤ (γ t_0) 1
  /-- Positive strip height `0 < (γ t_0) 1`. -/
  eval_t0_y_pos : 0 < (γ t_0) 1
  /-- First and last lower-support contact delimiters on `y = 0`. -/
  lower_contact_bounds : ∀ t ∈ Set.Icc 0 ℓ, (γ t) 1 = 0 → t_neg3 ≤ t ∧ t ≤ t_3

private lemma InNormalizedLambdaPosition.mem_Icc_t_neg3 {γ : ℝ → Plane} {ℓ t_neg3 t_0 t_3 : ℝ}
    (h : InNormalizedLambdaPosition γ ℓ t_neg3 t_0 t_3) : t_neg3 ∈ Set.Icc 0 ℓ :=
  ⟨h.t_neg3_nonneg, (h.t_neg3_lt_t0.trans h.t0_lt_t3).le.trans h.t3_le_ell⟩

private lemma InNormalizedLambdaPosition.mem_Icc_t0 {γ : ℝ → Plane} {ℓ t_neg3 t_0 t_3 : ℝ}
    (h : InNormalizedLambdaPosition γ ℓ t_neg3 t_0 t_3) : t_0 ∈ Set.Icc 0 ℓ :=
  ⟨h.t_neg3_nonneg.trans h.t_neg3_lt_t0.le, h.t0_lt_t3.le.trans h.t3_le_ell⟩

private lemma InNormalizedLambdaPosition.mem_Icc_t3 {γ : ℝ → Plane} {ℓ t_neg3 t_0 t_3 : ℝ}
    (h : InNormalizedLambdaPosition γ ℓ t_neg3 t_0 t_3) : t_3 ∈ Set.Icc 0 ℓ :=
  ⟨h.t_neg3_nonneg.trans (h.t_neg3_lt_t0.trans h.t0_lt_t3).le, h.t3_le_ell⟩

private lemma InNormalizedLambdaPosition.isCompact_arc {γ : ℝ → Plane} {ℓ t_neg3 t_0 t_3 : ℝ}
    (h : InNormalizedLambdaPosition γ ℓ t_neg3 t_0 t_3) : IsCompact (γ '' Set.Icc 0 ℓ) :=
  isCompact_Icc.image_of_continuousOn h.continuousOn

private lemma InNormalizedLambdaPosition.nonempty_arc {γ : ℝ → Plane} {ℓ t_neg3 t_0 t_3 : ℝ}
    (h : InNormalizedLambdaPosition γ ℓ t_neg3 t_0 t_3) : (γ '' Set.Icc 0 ℓ).Nonempty :=
  ⟨γ t_0, t_0, h.mem_Icc_t0, rfl⟩

/-- Under `InNormalizedLambdaPosition`, `γ t_neg3` touches `L_0(γ '' [0, ℓ])`. -/
theorem InNormalizedLambdaPosition.touchesSupport_zero_t_neg3 {γ : ℝ → Plane}
    {ℓ t_neg3 t_0 t_3 : ℝ} (h : InNormalizedLambdaPosition γ ℓ t_neg3 t_0 t_3) :
    TouchesSupport (γ '' Set.Icc 0 ℓ) 0 (γ t_neg3) := by
  rw [touchesSupport_iff_forall_le h.isCompact_arc]
  refine ⟨⟨t_neg3, h.mem_Icc_t_neg3, rfl⟩, ?_⟩; rintro _ ⟨t, ht, rfl⟩
  have hy0 : (γ t_neg3) 1 = 0 := by rw [h.eval_t_neg3]; rfl
  simp [supportProj_def, Real.sin_zero, Real.cos_zero, hy0, (h.y_bounds t ht).1]

/-- Under `InNormalizedLambdaPosition`, `γ t_3` touches `L_0(γ '' [0, ℓ])`. -/
theorem InNormalizedLambdaPosition.touchesSupport_zero_t3 {γ : ℝ → Plane} {ℓ t_neg3 t_0 t_3 : ℝ}
    (h : InNormalizedLambdaPosition γ ℓ t_neg3 t_0 t_3) :
    TouchesSupport (γ '' Set.Icc 0 ℓ) 0 (γ t_3) := by
  rw [touchesSupport_iff_forall_le h.isCompact_arc]
  refine ⟨⟨t_3, h.mem_Icc_t3, rfl⟩, ?_⟩; rintro _ ⟨t, ht, rfl⟩
  simp [supportProj_def, Real.sin_zero, Real.cos_zero, h.eval_t3_y, (h.y_bounds t ht).1]

/-- Under `InNormalizedLambdaPosition`, `γ t_0` touches `L_π(γ '' [0, ℓ])`. -/
theorem InNormalizedLambdaPosition.touchesSupport_pi_t0 {γ : ℝ → Plane} {ℓ t_neg3 t_0 t_3 : ℝ}
    (h : InNormalizedLambdaPosition γ ℓ t_neg3 t_0 t_3) :
    TouchesSupport (γ '' Set.Icc 0 ℓ) Real.pi (γ t_0) := by
  rw [touchesSupport_iff_forall_le h.isCompact_arc]
  refine ⟨⟨t_0, h.mem_Icc_t0, rfl⟩, ?_⟩; rintro _ ⟨t, ht, rfl⟩
  simp [supportProj_def, Real.sin_pi, Real.cos_pi, (h.y_bounds t ht).2]

/-- Under `InNormalizedLambdaPosition`, `convexHull ℝ (γ '' [0, ℓ])` has nonempty interior. -/
theorem InNormalizedLambdaPosition.interior_convexHull_nonempty {γ : ℝ → Plane}
    {ℓ t_neg3 t_0 t_3 : ℝ} (h : InNormalizedLambdaPosition γ ℓ t_neg3 t_0 t_3) :
    (interior (convexHull ℝ (γ '' Set.Icc 0 ℓ))).Nonempty := by
  let S := γ '' Set.Icc 0 ℓ
  apply interior_nonempty_of_three_noncollinear (convex_convexHull ℝ S)
    (subset_convexHull ℝ S ⟨t_neg3, h.mem_Icc_t_neg3, rfl⟩)
    (subset_convexHull ℝ S ⟨t_3, h.mem_Icc_t3, rfl⟩)
    (subset_convexHull ℝ S ⟨t_0, h.mem_Icc_t0, rfl⟩)
  have hx0 : (γ t_neg3) 0 = 0 := by rw [h.eval_t_neg3]; rfl
  have hy0 : (γ t_neg3) 1 = 0 := by rw [h.eval_t_neg3]; rfl
  rw [cross2_apply]; simp only [PiLp.sub_apply, hx0, hy0, h.eval_t3_y, sub_zero, zero_mul]
  exact (mul_pos h.eval_t3_x_pos h.eval_t0_y_pos).ne'

private lemma InNormalizedLambdaPosition.isCompact_hull {γ : ℝ → Plane} {ℓ t_neg3 t_0 t_3 : ℝ}
    (h : InNormalizedLambdaPosition γ ℓ t_neg3 t_0 t_3) :
    IsCompact (convexHull ℝ (γ '' Set.Icc 0 ℓ)) := h.isCompact_arc.convexHull

private lemma InNormalizedLambdaPosition.touchesSupport_hull {γ : ℝ → Plane}
    {ℓ t_neg3 t_0 t_3 θ w : ℝ} (h : InNormalizedLambdaPosition γ ℓ t_neg3 t_0 t_3)
    (hw : w ∈ Set.Icc 0 ℓ) (hc : TouchesSupport (γ '' Set.Icc 0 ℓ) θ (γ w)) :
    TouchesSupport (convexHull ℝ (γ '' Set.Icc 0 ℓ)) θ (γ w) :=
  (touchesSupport_convexHull h.isCompact_arc h.nonempty_arc ⟨w, hw, rfl⟩).mpr hc

/-- **Positive Rule I (`cor:role-trichotomy`(i), general angle form)**:
In `InNormalizedLambdaPosition`, every contact parameter `w ∈ [0, ℓ]` at any angle `α ∈ (0, π)`
satisfies `t_0 ≤ w`. -/
theorem pos_angle_param_ge_t0 {γ : ℝ → Plane} {ℓ t_neg3 t_0 t_3 α w : ℝ}
    (hΛ : InNormalizedLambdaPosition γ ℓ t_neg3 t_0 t_3)
    (hα0 : 0 < α) (hαπ : α < Real.pi) (hw : w ∈ Set.Icc 0 ℓ)
    (hcontact : TouchesSupport (γ '' Set.Icc 0 ℓ) α (γ w)) : t_0 ≤ w := by
  by_contra! hw_lt
  have hne_neg3 : w ≠ t_neg3 := by
    rintro rfl
    have hle := (touchesSupport_iff_forall_le hΛ.isCompact_arc).mp hcontact |>.2
      (γ t_3) ⟨t_3, hΛ.mem_Icc_t3, rfl⟩
    have hx0 : (γ w) 0 = 0 := by rw [hΛ.eval_t_neg3]; rfl
    have hy0 : (γ w) 1 = 0 := by rw [hΛ.eval_t_neg3]; rfl
    rw [supportProj_def, supportProj_def, hx0, hy0, hΛ.eval_t3_y] at hle
    nlinarith [Real.sin_pos_of_pos_of_lt_pi hα0 hαπ, hΛ.eval_t3_x_pos]
  have hdir : dirDist (γ t_neg3) 0 < dirDist (γ t_3) 0 := by
    have hx0 : (γ t_neg3) 0 = 0 := by rw [hΛ.eval_t_neg3]; rfl
    simp [dirDist_def, Real.cos_zero, Real.sin_zero, hx0, hΛ.eval_t3_x_pos]
  have hsep := cyclic_exposure_same_face hΛ.isCompact_hull (convex_convexHull ℝ _)
    hΛ.interior_convexHull_nonempty hα0 hαπ (by linarith [Real.pi_pos])
    (hΛ.touchesSupport_hull hΛ.mem_Icc_t_neg3 hΛ.touchesSupport_zero_t_neg3)
    (hΛ.touchesSupport_hull hΛ.mem_Icc_t3 hΛ.touchesSupport_zero_t3)
    hdir (hΛ.touchesSupport_hull hw hcontact)
    (hΛ.touchesSupport_hull hΛ.mem_Icc_t0 hΛ.touchesSupport_pi_t0)
    (hΛ.injOn.ne hΛ.mem_Icc_t_neg3 hw hne_neg3.symm)
    (hΛ.injOn.ne hΛ.mem_Icc_t_neg3 hΛ.mem_Icc_t0 hΛ.t_neg3_lt_t0.ne)
    (hΛ.injOn.ne hΛ.mem_Icc_t3 hw (hw_lt.trans hΛ.t0_lt_t3).ne')
    (hΛ.injOn.ne hw hΛ.mem_Icc_t0 hw_lt.ne)
  rcases lt_or_gt_of_ne hne_neg3 with hlt | hgt
  · exact interleaving_exclusion hΛ.isCompact_hull (convex_convexHull ℝ _)
      hΛ.interior_convexHull_nonempty hΛ.continuousOn hΛ.injOn (subset_convexHull ℝ _)
      hw.1 hlt.le hΛ.mem_Icc_t_neg3.2 hΛ.mem_Icc_t0.1 hΛ.t0_lt_t3.le hΛ.t3_le_ell
      (Set.disjoint_left.mpr fun s hs1 hs2 => by linarith [hs1.2, hs2.1, hΛ.t_neg3_lt_t0])
      ((TauCeti.curveSeparates_swap_left _ _ _ _ _).mp
        ((TauCeti.curveSeparates_swap_right _ _ _ _ _).mp hsep))
  · exact interleaving_exclusion hΛ.isCompact_hull (convex_convexHull ℝ _)
      hΛ.interior_convexHull_nonempty hΛ.continuousOn hΛ.injOn (subset_convexHull ℝ _)
      hΛ.t_neg3_nonneg hgt.le hw.2 hΛ.mem_Icc_t0.1 hΛ.t0_lt_t3.le hΛ.t3_le_ell
      (Set.disjoint_left.mpr fun s hs1 hs2 => by linarith [hs1.2, hs2.1])
      ((TauCeti.curveSeparates_swap_right _ _ _ _ _).mp hsep)

/-- **Positive Rule IIa (`cor:role-trichotomy`(ii), general angle form)**:
In `InNormalizedLambdaPosition`, if `0 < α < β < π` and `w_α, w_β ∈ [0, ℓ]` are inner contacts
(`w_α ≤ t_3`, `w_β ≤ t_3`) at `α` and `β`, then `w_β ≤ w_α`. -/
theorem pos_angles_inner_order {γ : ℝ → Plane} {ℓ t_neg3 t_0 t_3 α β w_α w_β : ℝ}
    (hΛ : InNormalizedLambdaPosition γ ℓ t_neg3 t_0 t_3)
    (hα0 : 0 < α) (hαβ : α < β) (hβπ : β < Real.pi)
    (hwα : w_α ∈ Set.Icc 0 ℓ) (hwβ : w_β ∈ Set.Icc 0 ℓ)
    (hcα : TouchesSupport (γ '' Set.Icc 0 ℓ) α (γ w_α))
    (hcβ : TouchesSupport (γ '' Set.Icc 0 ℓ) β (γ w_β))
    (hinα : w_α ≤ t_3) (hinβ : w_β ≤ t_3) : w_β ≤ w_α := by
  by_contra! hlt
  have hgeα : t_0 ≤ w_α := pos_angle_param_ge_t0 hΛ hα0 (hαβ.trans hβπ) hwα hcα
  have hX₃ := hΛ.touchesSupport_hull hΛ.mem_Icc_t3 hΛ.touchesSupport_zero_t3
  have hXα := hΛ.touchesSupport_hull hwα hcα
  have hXβ := hΛ.touchesSupport_hull hwβ hcβ
  have hX₀ := hΛ.touchesSupport_hull hΛ.mem_Icc_t0 hΛ.touchesSupport_pi_t0
  have hgt0 : t_0 < w_α := lt_of_le_of_ne hgeα (by
    rintro rfl; exact hlt.ne <| hΛ.injOn hΛ.mem_Icc_t0 hwβ
      (touchesSupport_eq_of_lt_pi hΛ.isCompact_hull hαβ hβπ (by linarith) hXα hX₀ hXβ).symm)
  have hlt3 : w_β < t_3 := lt_of_le_of_ne hinβ (by
    rintro rfl; exact hlt.ne <| hΛ.injOn hwα hΛ.mem_Icc_t3
      (touchesSupport_eq_of_lt_pi hΛ.isCompact_hull hα0 hαβ (by linarith) hX₃ hXβ hXα))
  have hsep := cyclic_exposure_order hΛ.isCompact_hull (convex_convexHull ℝ _)
    hΛ.interior_convexHull_nonempty hα0 hαβ hβπ (by linarith [Real.pi_pos]) hX₃ hXα hXβ hX₀
    (hΛ.injOn.ne hΛ.mem_Icc_t3 hwα (hlt.trans hlt3).ne')
    (hΛ.injOn.ne hΛ.mem_Icc_t3 hwβ hlt3.ne')
    (hΛ.injOn.ne hΛ.mem_Icc_t3 hΛ.mem_Icc_t0 hΛ.t0_lt_t3.ne')
    (hΛ.injOn.ne hwα hwβ hlt.ne) (hΛ.injOn.ne hwβ hΛ.mem_Icc_t0 (hgt0.trans hlt).ne')
  have hJ := isJordanCurve_frontier_of_isCompact_convex hΛ.isCompact_hull
    (convex_convexHull ℝ _) hΛ.interior_convexHull_nonempty
  exact interleaving_exclusion hΛ.isCompact_hull (convex_convexHull ℝ _)
    hΛ.interior_convexHull_nonempty hΛ.continuousOn hΛ.injOn (subset_convexHull ℝ _)
    hΛ.mem_Icc_t0.1 hgt0.le hwα.2 hwβ.1 hlt3.le hΛ.t3_le_ell
    (Set.disjoint_left.mpr fun s hs1 hs2 => by linarith [hs1.2, hs2.1])
    ((TauCeti.curveSeparates_swap_left _ _ _ _ _).mp
      ((TauCeti.curveSeparates_swap_right _ _ _ _ _).mp (hJ.curveSeparates_comm.mp hsep)))

/-- **Positive Rule IIb (`cor:role-trichotomy`(iii), general angle form)**:
In `InNormalizedLambdaPosition`, if `0 < α < β < π`, `w_α, w_β ∈ [0, ℓ]` touch `L_α` and `L_β`,
and `t_3 < w_β` (`β` contact strictly on the right tail), then `t_3 ≤ w_α`. -/
theorem pos_angles_outer_propagation {γ : ℝ → Plane} {ℓ t_neg3 t_0 t_3 α β w_α w_β : ℝ}
    (hΛ : InNormalizedLambdaPosition γ ℓ t_neg3 t_0 t_3)
    (hα0 : 0 < α) (hαβ : α < β) (hβπ : β < Real.pi)
    (hwα : w_α ∈ Set.Icc 0 ℓ) (hwβ : w_β ∈ Set.Icc 0 ℓ)
    (hcα : TouchesSupport (γ '' Set.Icc 0 ℓ) α (γ w_α))
    (hcβ : TouchesSupport (γ '' Set.Icc 0 ℓ) β (γ w_β)) (houtβ : t_3 < w_β) : t_3 ≤ w_α := by
  by_contra! hlt3
  have hgeα : t_0 ≤ w_α := pos_angle_param_ge_t0 hΛ hα0 (hαβ.trans hβπ) hwα hcα
  have hX₃ := hΛ.touchesSupport_hull hΛ.mem_Icc_t3 hΛ.touchesSupport_zero_t3
  have hXα := hΛ.touchesSupport_hull hwα hcα
  have hXβ := hΛ.touchesSupport_hull hwβ hcβ
  have hX₀ := hΛ.touchesSupport_hull hΛ.mem_Icc_t0 hΛ.touchesSupport_pi_t0
  have hgt0 : t_0 < w_α := lt_of_le_of_ne hgeα (by
    rintro rfl
    have heq := touchesSupport_eq_of_lt_pi hΛ.isCompact_hull hαβ hβπ (by linarith) hXα hX₀ hXβ
    linarith [hΛ.injOn hΛ.mem_Icc_t0 hwβ heq.symm, hΛ.t0_lt_t3])
  have hsep := cyclic_exposure_order hΛ.isCompact_hull (convex_convexHull ℝ _)
    hΛ.interior_convexHull_nonempty hα0 hαβ hβπ (by linarith [Real.pi_pos]) hX₃ hXα hXβ hX₀
    (hΛ.injOn.ne hΛ.mem_Icc_t3 hwα hlt3.ne') (hΛ.injOn.ne hΛ.mem_Icc_t3 hwβ houtβ.ne)
    (hΛ.injOn.ne hΛ.mem_Icc_t3 hΛ.mem_Icc_t0 hΛ.t0_lt_t3.ne')
    (hΛ.injOn.ne hwα hwβ (hlt3.trans houtβ).ne)
    (hΛ.injOn.ne hwβ hΛ.mem_Icc_t0 (hΛ.t0_lt_t3.trans houtβ).ne')
  have hJ := isJordanCurve_frontier_of_isCompact_convex hΛ.isCompact_hull
    (convex_convexHull ℝ _) hΛ.interior_convexHull_nonempty
  exact interleaving_exclusion hΛ.isCompact_hull (convex_convexHull ℝ _)
    hΛ.interior_convexHull_nonempty hΛ.continuousOn hΛ.injOn (subset_convexHull ℝ _)
    hΛ.mem_Icc_t0.1 hgt0.le hwα.2 hΛ.mem_Icc_t3.1 houtβ.le hwβ.2
    (Set.disjoint_left.mpr fun s hs1 hs2 => by linarith [hs1.2, hs2.1])
    ((TauCeti.curveSeparates_swap_left _ _ _ _ _).mp (hJ.curveSeparates_comm.mp hsep))

private noncomputable def reflectLambdaCurve (γ : ℝ → Plane) (ℓ x₃ : ℝ) (t : ℝ) : Plane :=
  !₂[x₃ - (γ (ℓ - t)) 0, (γ (ℓ - t)) 1]

private lemma InNormalizedLambdaPosition.reflect {γ : ℝ → Plane} {ℓ t_neg3 t_0 t_3 : ℝ}
    (h : InNormalizedLambdaPosition γ ℓ t_neg3 t_0 t_3) :
    InNormalizedLambdaPosition (reflectLambdaCurve γ ℓ ((γ t_3) 0))
      ℓ (ℓ - t_3) (ℓ - t_0) (ℓ - t_neg3) ∧
      ∀ θ w : ℝ, w ∈ Set.Icc 0 ℓ → TouchesSupport (γ '' Set.Icc 0 ℓ) θ (γ w) →
        TouchesSupport (reflectLambdaCurve γ ℓ ((γ t_3) 0) '' Set.Icc 0 ℓ)
          (-θ) (reflectLambdaCurve γ ℓ ((γ t_3) 0) (ℓ - w)) := by
  let x₃ := (γ t_3) 0; let γ' := reflectLambdaCurve γ ℓ x₃
  let φ : Plane → Plane := fun P => !₂[x₃ - P 0, P 1]
  have hφ_cont : Continuous φ := by
    let ψ : Plane ≃ᵢ Plane := rigidMotion !₂[x₃, 0] (-1) 0 (-1) (by norm_num) (by norm_num)
    have hψ : (ψ : Plane → Plane) = φ := funext fun P => by
      rw [rigidMotion_apply, plane_ext_iff]
      change (x₃ + -1 * P 0 - -1 * 0 * P 1 = x₃ - P 0) ∧ (0 + 0 * P 0 + -1 * -1 * P 1 = P 1)
      exact ⟨by ring, by ring⟩
    exact hψ ▸ ψ.continuous
  have hsub_maps : MapsTo (fun t : ℝ => ℓ - t) (Set.Icc 0 ℓ) (Set.Icc 0 ℓ) :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hinv (s : ℝ) : ℓ - (ℓ - s) = s := by ring
  have hx0 : (γ t_neg3) 0 = 0 := by rw [h.eval_t_neg3]; rfl
  have hy0 : (γ t_neg3) 1 = 0 := by rw [h.eval_t_neg3]; rfl
  have hγ'_cont : ContinuousOn γ' (Set.Icc 0 ℓ) := hφ_cont.comp_continuousOn
    (h.continuousOn.comp (continuous_const.sub continuous_id).continuousOn hsub_maps)
  refine ⟨{ ell_pos := h.ell_pos, continuousOn := hγ'_cont
            injOn := fun s hs t ht heq => by
              rw [plane_ext_iff] at heq; dsimp [γ', reflectLambdaCurve] at heq
              linarith [h.injOn (hsub_maps hs) (hsub_maps ht)
                ((plane_ext_iff _ _).mpr ⟨by linarith [heq.1], heq.2⟩)]
            t_neg3_nonneg := by linarith [h.t3_le_ell]
            t_neg3_lt_t0 := by linarith [h.t0_lt_t3]
            t0_lt_t3 := by linarith [h.t_neg3_lt_t0]
            t3_le_ell := by linarith [h.t_neg3_nonneg]
            eval_t_neg3 := by
              rw [plane_ext_iff]; dsimp [γ', reflectLambdaCurve, x₃]
              rw [hinv]; exact ⟨sub_self _, h.eval_t3_y⟩
            eval_t3_y := by dsimp [γ', reflectLambdaCurve]; rwa [hinv]
            eval_t3_x_pos := by
              dsimp [γ', reflectLambdaCurve, x₃]; rw [hinv, hx0, sub_zero]; exact h.eval_t3_x_pos
            y_bounds := fun t ht => by
              dsimp [γ', reflectLambdaCurve]; rw [hinv]; exact h.y_bounds (ℓ - t) (hsub_maps ht)
            eval_t0_y_pos := by dsimp [γ', reflectLambdaCurve]; rw [hinv]; exact h.eval_t0_y_pos
            lower_contact_bounds := fun t ht hy => by
              obtain ⟨h1, h2⟩ := h.lower_contact_bounds (ℓ - t) (hsub_maps ht) hy
              exact ⟨by linarith, by linarith⟩ }, fun θ w hw hc => ?_⟩
  rw [touchesSupport_iff_forall_le h.isCompact_arc] at hc
  rw [touchesSupport_iff_forall_le (isCompact_Icc.image_of_continuousOn hγ'_cont)]
  refine ⟨⟨ℓ - w, hsub_maps hw, rfl⟩, ?_⟩; rintro _ ⟨t, ht, rfl⟩
  have hle := hc.2 (γ (ℓ - t)) ⟨ℓ - t, hsub_maps ht, rfl⟩
  have hproj (s : ℝ) : supportProj (γ' s) (-θ) = -x₃ * Real.sin θ + supportProj (γ (ℓ - s)) θ := by
    rw [supportProj_def, supportProj_def, Real.sin_neg, Real.cos_neg]
    dsimp [γ', reflectLambdaCurve]; ring
  rw [hproj t, hproj (ℓ - w), hinv]; linarith

/-- **Negative Rule I (`cor:role-trichotomy`, reflected (i), general angle form)**:
In `InNormalizedLambdaPosition`, every contact parameter `w ∈ [0, ℓ]` at any angle `α ∈ (-π, 0)`
satisfies `w ≤ t_0`. -/
theorem neg_angle_param_le_t0 {γ : ℝ → Plane} {ℓ t_neg3 t_0 t_3 α w : ℝ}
    (hΛ : InNormalizedLambdaPosition γ ℓ t_neg3 t_0 t_3)
    (hαπ : -Real.pi < α) (hα0 : α < 0) (hw : w ∈ Set.Icc 0 ℓ)
    (hcontact : TouchesSupport (γ '' Set.Icc 0 ℓ) α (γ w)) : w ≤ t_0 := by
  obtain ⟨hΛ', htr⟩ := hΛ.reflect
  linarith [pos_angle_param_ge_t0 hΛ' (by linarith) (by linarith)
    ⟨by linarith [hw.2], by linarith [hw.1]⟩ (htr α w hw hcontact)]

/-- **Negative Rule IIa (`cor:role-trichotomy`, reflected (ii), general angle form)**:
In `InNormalizedLambdaPosition`, if `-π < β < α < 0` and `w_α, w_β ∈ [0, ℓ]` are inner contacts
(`t_neg3 ≤ w_α`, `t_neg3 ≤ w_β`) at `α` and `β`, then `w_α ≤ w_β`. -/
theorem neg_angles_inner_order {γ : ℝ → Plane} {ℓ t_neg3 t_0 t_3 α β w_α w_β : ℝ}
    (hΛ : InNormalizedLambdaPosition γ ℓ t_neg3 t_0 t_3)
    (hβπ : -Real.pi < β) (hβα : β < α) (hα0 : α < 0)
    (hwα : w_α ∈ Set.Icc 0 ℓ) (hwβ : w_β ∈ Set.Icc 0 ℓ)
    (hcα : TouchesSupport (γ '' Set.Icc 0 ℓ) α (γ w_α))
    (hcβ : TouchesSupport (γ '' Set.Icc 0 ℓ) β (γ w_β))
    (hinα : t_neg3 ≤ w_α) (hinβ : t_neg3 ≤ w_β) : w_α ≤ w_β := by
  obtain ⟨hΛ', htr⟩ := hΛ.reflect
  linarith [pos_angles_inner_order hΛ' (α := -α) (β := -β) (by linarith) (by linarith)
    (by linarith) ⟨by linarith [hwα.2], by linarith [hwα.1]⟩
    ⟨by linarith [hwβ.2], by linarith [hwβ.1]⟩
    (htr α w_α hwα hcα) (htr β w_β hwβ hcβ) (by linarith) (by linarith)]

/-- **Negative Rule IIb (`cor:role-trichotomy`, reflected (iii), general angle form)**:
In `InNormalizedLambdaPosition`, if `-π < β < α < 0`, `w_α, w_β ∈ [0, ℓ]` touch `L_α` and `L_β`,
and `w_β < t_neg3` (`β` contact strictly on the left tail), then `w_α ≤ t_neg3`. -/
theorem neg_angles_outer_propagation {γ : ℝ → Plane} {ℓ t_neg3 t_0 t_3 α β w_α w_β : ℝ}
    (hΛ : InNormalizedLambdaPosition γ ℓ t_neg3 t_0 t_3)
    (hβπ : -Real.pi < β) (hβα : β < α) (hα0 : α < 0)
    (hwα : w_α ∈ Set.Icc 0 ℓ) (hwβ : w_β ∈ Set.Icc 0 ℓ)
    (hcα : TouchesSupport (γ '' Set.Icc 0 ℓ) α (γ w_α))
    (hcβ : TouchesSupport (γ '' Set.Icc 0 ℓ) β (γ w_β)) (houtβ : w_β < t_neg3) : w_α ≤ t_neg3 := by
  obtain ⟨hΛ', htr⟩ := hΛ.reflect
  linarith [pos_angles_outer_propagation hΛ' (α := -α) (β := -β) (by linarith) (by linarith)
    (by linarith) ⟨by linarith [hwα.2], by linarith [hwα.1]⟩
    ⟨by linarith [hwβ.2], by linarith [hwβ.1]⟩
    (htr α w_α hwα hcα) (htr β w_β hwβ hcβ) (by linarith)]

/-- **Role Trichotomy, Inner Order, and Mixed-Pair Exclusion (`cor:role-trichotomy`)**:
Specialization of the general positive and negative support-contact ordering rules to the special
angles `deg 120`, `deg 150`, `deg (-120)`, and `deg (-150)` in normalized $\Lambda$-position. -/
theorem role_trichotomy {γ : ℝ → Plane} {ℓ t_neg3 t_0 t_3 : ℝ}
    (hΛ : InNormalizedLambdaPosition γ ℓ t_neg3 t_0 t_3) :
    (∀ w ∈ Set.Icc 0 ℓ,
      (TouchesSupport (γ '' Set.Icc 0 ℓ) (deg 120) (γ w) ∨
        TouchesSupport (γ '' Set.Icc 0 ℓ) (deg 150) (γ w)) → t_0 ≤ w) ∧
    (∀ w120 ∈ Set.Icc 0 ℓ, ∀ w150 ∈ Set.Icc 0 ℓ,
      TouchesSupport (γ '' Set.Icc 0 ℓ) (deg 120) (γ w120) →
      TouchesSupport (γ '' Set.Icc 0 ℓ) (deg 150) (γ w150) →
      (w120 ≤ t_3 → w150 ≤ t_3 → w150 ≤ w120) ∧ (t_3 < w150 → t_3 ≤ w120)) ∧
    (∀ w ∈ Set.Icc 0 ℓ,
      (TouchesSupport (γ '' Set.Icc 0 ℓ) (deg (-120)) (γ w) ∨
        TouchesSupport (γ '' Set.Icc 0 ℓ) (deg (-150)) (γ w)) → w ≤ t_0) ∧
    (∀ w_neg120 ∈ Set.Icc 0 ℓ, ∀ w_neg150 ∈ Set.Icc 0 ℓ,
      TouchesSupport (γ '' Set.Icc 0 ℓ) (deg (-120)) (γ w_neg120) →
      TouchesSupport (γ '' Set.Icc 0 ℓ) (deg (-150)) (γ w_neg150) →
      (t_neg3 ≤ w_neg120 → t_neg3 ≤ w_neg150 → w_neg120 ≤ w_neg150) ∧
        (w_neg150 < t_neg3 → w_neg120 ≤ t_neg3)) := by
  have hpi := Real.pi_pos
  have hd120_pos : 0 < deg 120 := by rw [deg_def]; positivity
  have hd120_150 : deg 120 < deg 150 := by rw [deg_def, deg_def]; linarith
  have hd150_pi : deg 150 < Real.pi := by rw [deg_def]; linarith
  have hdn150_pi : -Real.pi < deg (-150) := by rw [deg_def]; linarith
  have hdn150_120 : deg (-150) < deg (-120) := by rw [deg_def, deg_def]; linarith
  have hdn120_neg : deg (-120) < 0 := by rw [deg_def]; linarith
  refine ⟨fun w hw hc => hc.elim
    (pos_angle_param_ge_t0 hΛ hd120_pos (hd120_150.trans hd150_pi) hw)
    (pos_angle_param_ge_t0 hΛ (hd120_pos.trans hd120_150) hd150_pi hw),
    fun w120 hw120 w150 hw150 hc120 hc150 =>
      ⟨pos_angles_inner_order hΛ hd120_pos hd120_150 hd150_pi hw120 hw150 hc120 hc150,
       pos_angles_outer_propagation hΛ hd120_pos hd120_150 hd150_pi hw120 hw150 hc120 hc150⟩,
    fun w hw hc => hc.elim
      (neg_angle_param_le_t0 hΛ (hdn150_pi.trans hdn150_120) hdn120_neg hw)
      (neg_angle_param_le_t0 hΛ hdn150_pi (hdn150_120.trans hdn120_neg) hw),
    fun wn120 hwn120 wn150 hwn150 hcn120 hcn150 =>
      ⟨neg_angles_inner_order hΛ hdn150_pi hdn150_120 hdn120_neg hwn120 hwn150 hcn120 hcn150,
       neg_angles_outer_propagation hΛ hdn150_pi hdn150_120 hdn120_neg hwn120 hwn150 hcn120 hcn150⟩⟩

/-! ### 2. Non-collinearity of noncovered arcs and parallel horizontal $\Lambda$-normalization -/

/-- Contact parameter set `C_θ = {t ∈ [0, α.len] | α(t) ∈ L_θ(α.arcImage)}` (`subsec:lambda`,
`thm:imported-support-contact`). -/
def contactParams (α : SimplePolygonalArc) (θ : ℝ) : Set ℝ :=
  {t ∈ Set.Icc 0 α.len | TouchesSupport α.arcImage θ (α.toFun t)}

/-- Unfolding formula for `contactParams`. -/
theorem contactParams_def (α : SimplePolygonalArc) (θ : ℝ) :
    contactParams α θ = {t ∈ Set.Icc 0 α.len | TouchesSupport α.arcImage θ (α.toFun t)} := by rfl

@[simp]
theorem mem_contactParams_iff {α : SimplePolygonalArc} {θ t : ℝ} :
    t ∈ contactParams α θ ↔ t ∈ Set.Icc 0 α.len ∧ TouchesSupport α.arcImage θ (α.toFun t) := by rfl

private lemma bddBelow_contactParams (α : SimplePolygonalArc) (θ : ℝ) :
    BddBelow (contactParams α θ) := ⟨0, fun _ h => h.1.1⟩

private lemma bddAbove_contactParams (α : SimplePolygonalArc) (θ : ℝ) :
    BddAbove (contactParams α θ) := ⟨α.len, fun _ h => h.1.2⟩

/-- Every direction `θ` has at least one contact parameter `t ∈ [0, α.len]`. -/
theorem contactParams_nonempty (α : SimplePolygonalArc) (θ : ℝ) :
    (contactParams α θ).Nonempty := by
  obtain ⟨X, hX⟩ := exists_touchesSupport_of_isCompact α.isCompact_arcImage α.arcImage_nonempty θ
  rcases (α.arcImage_def ▸ hX.1 : X ∈ α.toFun '' Set.Icc 0 α.len) with ⟨t, ht, rfl⟩
  exact ⟨t, ht, hX⟩

private lemma continuous_coord (α : SimplePolygonalArc) (i : Fin 2) :
    Continuous fun t : ℝ => (α.toFun t) i :=
  (PiLp.continuous_apply 2 (fun _ => ℝ) i).comp α.continuous_toFun

private lemma isClosed_contactParams_prod (α : SimplePolygonalArc) :
    IsClosed {p : ℝ × ℝ | p.2 ∈ contactParams α p.1} := by
  have heq : {p : ℝ × ℝ | p.2 ∈ contactParams α p.1} = (Prod.snd ⁻¹' Set.Icc 0 α.len) ∩
      ⋂ s ∈ Set.Icc 0 α.len,
        {p : ℝ × ℝ | supportProj (α.toFun s) p.1 ≤ supportProj (α.toFun p.2) p.1} := by
    ext p
    simp only [mem_ofPred_eq, mem_contactParams_iff, mem_inter_iff, mem_preimage, mem_iInter]
    rw [touchesSupport_iff_forall_le α.isCompact_arcImage]
    refine ⟨fun ⟨ht, _, hmax⟩ => ⟨ht, fun s _ => hmax _ (α.toFun_mem_arcImage s)⟩,
      fun ⟨ht, hmax⟩ => ⟨ht, α.toFun_mem_arcImage p.2, fun Y hY => ?_⟩⟩
    rcases (α.arcImage_def ▸ hY : Y ∈ α.toFun '' Set.Icc 0 α.len) with ⟨s, hs, rfl⟩
    exact hmax s hs
  rw [heq]
  refine (isClosed_Icc.preimage continuous_snd).inter (isClosed_biInter fun s _ => ?_)
  have hcL : Continuous fun p : ℝ × ℝ => supportProj (α.toFun s) p.1 := by
    rw [show (fun p : ℝ × ℝ => supportProj (α.toFun s) p.1) =
      fun p => (α.toFun s) 0 * Real.sin p.1 - (α.toFun s) 1 * Real.cos p.1 from
      funext fun p => supportProj_def _ _]
    exact (continuous_const.mul (Real.continuous_sin.comp continuous_fst)).sub
      (continuous_const.mul (Real.continuous_cos.comp continuous_fst))
  have hcR : Continuous fun p : ℝ × ℝ => supportProj (α.toFun p.2) p.1 := by
    rw [show (fun p : ℝ × ℝ => supportProj (α.toFun p.2) p.1) =
      fun p => (α.toFun p.2) 0 * Real.sin p.1 - (α.toFun p.2) 1 * Real.cos p.1 from
      funext fun p => supportProj_def _ _]
    exact (((continuous_coord α 0).comp continuous_snd).mul
      (Real.continuous_sin.comp continuous_fst)).sub
      (((continuous_coord α 1).comp continuous_snd).mul (Real.continuous_cos.comp continuous_fst))
  exact isClosed_le hcL hcR

/-- `contactParams α θ` is closed for every `θ : ℝ`. -/
theorem isClosed_contactParams (α : SimplePolygonalArc) (θ : ℝ) : IsClosed (contactParams α θ) :=
  (isClosed_contactParams_prod α).preimage (continuous_const.prodMk continuous_id)

private lemma sInf_mem_contactParams (α : SimplePolygonalArc) (θ : ℝ) :
    sInf (contactParams α θ) ∈ contactParams α θ :=
  (isClosed_contactParams α θ).csInf_mem (contactParams_nonempty α θ) (bddBelow_contactParams α θ)

private lemma sSup_mem_contactParams (α : SimplePolygonalArc) (θ : ℝ) :
    sSup (contactParams α θ) ∈ contactParams α θ :=
  (isClosed_contactParams α θ).csSup_mem (contactParams_nonempty α θ) (bddAbove_contactParams α θ)

private lemma sInf_le_sSup_contactParams (α : SimplePolygonalArc) (θ : ℝ) :
    sInf (contactParams α θ) ≤ sSup (contactParams α θ) :=
  csInf_le (bddBelow_contactParams α θ) (sSup_mem_contactParams α θ)

/-- `contactParams α` is `2π`-periodic in `θ`. -/
theorem contactParams_add_two_pi (α : SimplePolygonalArc) (θ : ℝ) :
    contactParams α (θ + 2 * Real.pi) = contactParams α θ := by
  ext t; simp [mem_contactParams_iff, touchesSupport_iff_forall_le α.isCompact_arcImage,
    supportProj_def, Real.sin_add_two_pi, Real.cos_add_two_pi]

private lemma disjoint_contactParams_add_pi (α : SimplePolygonalArc)
    (hint : (interior (convexHull ℝ α.arcImage)).Nonempty) (θ : ℝ) :
    Disjoint (contactParams α θ) (contactParams α (θ + Real.pi)) := by
  rw [Set.disjoint_left]; intro t ht1 ht2
  have hmem := α.toFun_mem_arcImage t
  exact Set.disjoint_left.mp
    (disjoint_supportLine_add_pi α.isCompact_arcImage.convexHull hint θ)
    ((touchesSupport_convexHull α.isCompact_arcImage α.arcImage_nonempty hmem).mpr ht1.2)
    ((touchesSupport_convexHull α.isCompact_arcImage α.arcImage_nonempty hmem).mpr ht2.2)

private lemma subset_short_segment_of_collinear (α : SimplePolygonalArc)
    (hcol : ∀ A ∈ α.arcImage, ∀ B ∈ α.arcImage, ∀ C ∈ α.arcImage, cross2 (B - A) (C - A) = 0) :
    ∃ P Q : Plane, dist P Q ≤ α.len ∧ α.arcImage ⊆ segment ℝ P Q := by
  let A := α.toFun 0; let B := α.toFun α.len; let u := B - A
  have hAB : A ≠ B := α.injOn.ne ⟨le_rfl, α.len_pos.le⟩ ⟨α.len_pos.le, le_rfl⟩ α.len_pos.ne
  have hu_pos : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    by_contra! hle
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    exact hAB ((plane_ext_iff A B).mpr ⟨by dsimp [u] at h0; linarith, by dsimp [u] at h1; linarith⟩)
  let φ : ℝ → ℝ := fun t =>
    ((α.toFun t - A) 0 * u 0 + (α.toFun t - A) 1 * u 1) / (u 0 ^ 2 + u 1 ^ 2)
  have hφ_cont : Continuous φ := by
    rw [show φ = fun t => (((α.toFun t) 0 - A 0) * u 0 + ((α.toFun t) 1 - A 1) * u 1) /
      (u 0 ^ 2 + u 1 ^ 2) from rfl]
    exact ((((continuous_coord α 0).sub continuous_const).mul continuous_const).add
      (((continuous_coord α 1).sub continuous_const).mul continuous_const)).div_const _
  have hφ_line : ∀ t ∈ Set.Icc 0 α.len, α.toFun t = A + φ t • u := fun t _ => by
    have hcr := hcol A (α.toFun_mem_arcImage 0) B (α.toFun_mem_arcImage α.len)
      (α.toFun t) (α.toFun_mem_arcImage t)
    rw [cross2_apply] at hcr
    change u 0 * ((α.toFun t) 1 - A 1) - u 1 * ((α.toFun t) 0 - A 0) = 0 at hcr
    rw [plane_ext_iff]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, φ]
    have hsub0 : (α.toFun t - A) 0 = (α.toFun t) 0 - A 0 := rfl
    have hsub1 : (α.toFun t - A) 1 = (α.toFun t) 1 - A 1 := rfl
    rw [hsub0, hsub1]; have hne := hu_pos.ne'
    exact ⟨by field_simp [hne]; linear_combination -u 1 * hcr,
      by field_simp [hne]; linear_combination u 0 * hcr⟩
  obtain ⟨t₁, ht₁, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, le_rfl, α.len_pos.le⟩ hφ_cont.continuousOn
  obtain ⟨t₂, ht₂, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, α.len_pos.le⟩ hφ_cont.continuousOn
  refine ⟨α.toFun t₁, α.toFun t₂, (α.lipschitz_one t₁ t₂).trans (abs_sub_le_iff.mpr
    ⟨by linarith [ht₁.2, ht₂.1], by linarith [ht₂.2, ht₁.1]⟩), ?_⟩
  rw [α.arcImage_def]; rintro _ ⟨t, ht, rfl⟩
  have hle1 : φ t₁ ≤ φ t := hmin ht; have hle2 : φ t ≤ φ t₂ := hmax ht
  rcases eq_or_lt_of_le (hle1.trans hle2) with heq | hlt
  · rw [hφ_line t ht, le_antisymm (hle2.trans heq.symm.le) hle1, ← hφ_line t₁ ht₁]
    exact left_mem_segment ℝ _ _
  · rw [segment_eq_image]; have hd : 0 < φ t₂ - φ t₁ := sub_pos.mpr hlt
    let w := (φ t - φ t₁) / (φ t₂ - φ t₁)
    refine ⟨w, ⟨div_nonneg (sub_nonneg.mpr hle1) hd.le,
      (div_le_one hd).mpr (sub_le_sub_right hle2 _)⟩, ?_⟩
    rw [hφ_line t₁ ht₁, hφ_line t₂ ht₂, hφ_line t ht]
    have hw_comb : (1 - w) * φ t₁ + w * φ t₂ = φ t := by dsimp [w]; field_simp [hd.ne']; ring
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination u i * hw_comb

/-- Any simple polygonal arc of length at most `sideC` that is not covered by `wetzelTriangle`
contains three noncollinear points (`subsec:lambda`). -/
theorem exists_three_noncollinear_of_not_coveredBy (α : SimplePolygonalArc)
    (hlen : α.len ≤ sideC) (hnot : ¬ IsCoveredBy wetzelTriangle α.arcImage) :
    ∃ A ∈ α.arcImage, ∃ B ∈ α.arcImage, ∃ C ∈ α.arcImage, cross2 (B - A) (C - A) ≠ 0 := by
  by_contra! hcol
  obtain ⟨P, Q, hd, hsub⟩ := subset_short_segment_of_collinear α hcol
  exact hnot ((segment_coveredBy_wetzelTriangle P Q (hd.trans hlen)).mono hsub)

/-- Any simple polygonal arc of length at most `sideC` that is not covered by `wetzelTriangle`
is not contained in any line segment (`subsec:lambda`). -/
theorem not_subset_segment_of_not_coveredBy (α : SimplePolygonalArc)
    (hlen : α.len ≤ sideC) (hnot : ¬ IsCoveredBy wetzelTriangle α.arcImage) :
    ¬ ∃ P Q : Plane, α.arcImage ⊆ segment ℝ P Q := by
  rintro ⟨P, Q, hsub⟩
  obtain ⟨A, hA, B, hB, C, hC, hcr⟩ := exists_three_noncollinear_of_not_coveredBy α hlen hnot
  rcases segment_eq_image ℝ P Q ▸ hsub hA with ⟨uA, _, rfl⟩
  rcases segment_eq_image ℝ P Q ▸ hsub hB with ⟨uB, _, rfl⟩
  rcases segment_eq_image ℝ P Q ▸ hsub hC with ⟨uC, _, rfl⟩
  apply hcr; rw [cross2_apply]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Any simple polygonal arc of length at most `sideC` that is not covered by `wetzelTriangle`
has convex hull with nonempty interior (`subsec:lambda`). -/
theorem interior_convexHull_nonempty_of_not_coveredBy (α : SimplePolygonalArc)
    (hlen : α.len ≤ sideC) (hnot : ¬ IsCoveredBy wetzelTriangle α.arcImage) :
    (interior (convexHull ℝ α.arcImage)).Nonempty := by
  obtain ⟨A, hA, B, hB, C, hC, hcr⟩ := exists_three_noncollinear_of_not_coveredBy α hlen hnot
  exact interior_nonempty_of_three_noncollinear (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ hA) (subset_convexHull ℝ _ hB) (subset_convexHull ℝ _ hC) hcr

private lemma isClosed_sInf_le_sSup_add_pi (α : SimplePolygonalArc) :
    IsClosed {θ : ℝ | sInf (contactParams α θ) ≤ sSup (contactParams α (θ + Real.pi))} := by
  apply IsSeqClosed.isClosed; intro θseq θ₀ hmem hθ
  let a : ℕ → ℝ := fun n => sInf (contactParams α (θseq n))
  let b : ℕ → ℝ := fun n => sSup (contactParams α (θseq n + Real.pi))
  have ha_mem (n) : a n ∈ contactParams α (θseq n) := sInf_mem_contactParams α (θseq n)
  have hb_mem (n) : b n ∈ contactParams α (θseq n + Real.pi) :=
    sSup_mem_contactParams α (θseq n + Real.pi)
  obtain ⟨⟨a_s, b_s⟩, _, φ, hφ_mono, hφ_tend⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (x := fun n => (a n, b n)) fun n => ⟨(ha_mem n).1, (hb_mem n).1⟩
  have ha_tend : Tendsto (a ∘ φ) atTop (𝓝 a_s) := (continuous_fst.tendsto _).comp hφ_tend
  have hb_tend : Tendsto (b ∘ φ) atTop (𝓝 b_s) := (continuous_snd.tendsto _).comp hφ_tend
  have hab_le : a_s ≤ b_s :=
    le_of_tendsto_of_tendsto ha_tend hb_tend (Eventually.of_forall fun m => hmem (φ m))
  have hθ_sub : Tendsto (θseq ∘ φ) atTop (𝓝 θ₀) := hθ.comp hφ_mono.tendsto_atTop
  have ha_lim : a_s ∈ contactParams α θ₀ := (isClosed_contactParams_prod α).mem_of_tendsto
    (hθ_sub.prodMk_nhds ha_tend) (Eventually.of_forall fun m => ha_mem (φ m))
  have hb_lim : b_s ∈ contactParams α (θ₀ + Real.pi) :=
    (isClosed_contactParams_prod α).mem_of_tendsto
      ((hθ_sub.add_const Real.pi).prodMk_nhds hb_tend) (Eventually.of_forall fun m => hb_mem (φ m))
  exact (csInf_le (bddBelow_contactParams α θ₀) ha_lim).trans
    (hab_le.trans (le_csSup (bddAbove_contactParams α (θ₀ + Real.pi)) hb_lim))

private lemma exists_straddled_parallel_angle (α : SimplePolygonalArc)
    (hint : (interior (convexHull ℝ α.arcImage)).Nonempty) :
    ∃ θ_star t_0 : ℝ, t_0 ∈ contactParams α (θ_star + Real.pi) ∧
      sInf (contactParams α θ_star) < t_0 ∧ t_0 < sSup (contactParams α θ_star) := by
  let F₁ : Set ℝ := {θ | sInf (contactParams α θ) ≤ sSup (contactParams α (θ + Real.pi))}
  let F₂ : Set ℝ := (· + Real.pi) ⁻¹' F₁
  have hF₁_cl : IsClosed F₁ := isClosed_sInf_le_sSup_add_pi α
  have hF₂_cl : IsClosed F₂ := hF₁_cl.preimage (continuous_id.add continuous_const)
  have hF₂_iff (θ : ℝ) :
      θ ∈ F₂ ↔ sInf (contactParams α (θ + Real.pi)) ≤ sSup (contactParams α θ) := by
    change sInf (contactParams α (θ + Real.pi)) ≤ sSup (contactParams α (θ + Real.pi + Real.pi)) ↔ _
    rw [show θ + Real.pi + Real.pi = θ + 2 * Real.pi by ring, contactParams_add_two_pi]
  have hcov : Set.Icc 0 Real.pi ⊆ F₁ ∪ F₂ := fun θ _ => by
    by_cases h1 : θ ∈ F₁
    · exact Or.inl h1
    · exact Or.inr <| (hF₂_iff θ).mpr <| (sInf_le_sSup_contactParams α (θ + Real.pi)).trans
        ((lt_of_not_ge h1).le.trans (sInf_le_sSup_contactParams α θ))
  have hex_inter : ∃ θ₀ ∈ Set.Icc 0 Real.pi, θ₀ ∈ F₁ ∧ θ₀ ∈ F₂ := by
    by_cases h01 : (0 : ℝ) ∈ F₁
    · have hpi2 : Real.pi ∈ F₂ := by
        rw [hF₂_iff, show Real.pi + Real.pi = 0 + 2 * Real.pi by ring, contactParams_add_two_pi]
        simpa [F₁] using h01
      exact isPreconnected_Icc_aux (0 : ℝ) Real.pi F₁ F₂ Real.pi_pos.le hF₁_cl hF₂_cl hcov
        ⟨⟨le_rfl, Real.pi_pos.le⟩, h01⟩ ⟨⟨Real.pi_pos.le, le_rfl⟩, hpi2⟩
    · have h02 : (0 : ℝ) ∈ F₂ := (hcov ⟨le_rfl, Real.pi_pos.le⟩).resolve_left h01
      have hpi1 : Real.pi ∈ F₁ := by simpa [F₂] using h02
      obtain ⟨θ₀, hI, h2, h1⟩ := isPreconnected_Icc_aux (0 : ℝ) Real.pi F₂ F₁ Real.pi_pos.le
        hF₂_cl hF₁_cl (union_comm F₁ F₂ ▸ hcov)
        ⟨⟨le_rfl, Real.pi_pos.le⟩, h02⟩ ⟨⟨Real.pi_pos.le, le_rfl⟩, hpi1⟩
      exact ⟨θ₀, hI, h1, h2⟩
  obtain ⟨θ₀, _, h1, h2⟩ := hex_inter; rw [hF₂_iff] at h2
  have hdisj := disjoint_contactParams_add_pi α hint θ₀
  have hA_min := sInf_mem_contactParams α θ₀; have hA_max := sSup_mem_contactParams α θ₀
  have hB_min := sInf_mem_contactParams α (θ₀ + Real.pi)
  have hB_max := sSup_mem_contactParams α (θ₀ + Real.pi)
  have hne_min : sInf (contactParams α θ₀) ≠ sInf (contactParams α (θ₀ + Real.pi)) :=
    fun heq => Set.disjoint_left.mp hdisj hA_min (heq ▸ hB_min)
  rcases lt_or_gt_of_ne hne_min with hlt | hgt
  · exact ⟨θ₀, sInf (contactParams α (θ₀ + Real.pi)), hB_min, hlt,
      lt_of_le_of_ne h2 fun heq => Set.disjoint_left.mp hdisj hA_max (heq.symm ▸ hB_min)⟩
  · refine ⟨θ₀ + Real.pi, sInf (contactParams α θ₀), ?_, hgt,
      lt_of_le_of_ne h1 fun heq => Set.disjoint_left.mp hdisj hA_min (heq ▸ hB_max)⟩
    rwa [show θ₀ + Real.pi + Real.pi = θ₀ + 2 * Real.pi by ring, contactParams_add_two_pi]

/-- **Existence of Normalized Parallel $\Lambda$-Contacts (`subsec:lambda`,
`\cite[Lem.~2.1]{panraksa2020}`)**:
Every non-collinear `α : SimplePolygonalArc` (`(interior (convexHull ℝ α.arcImage)).Nonempty`)
admits a Euclidean rigid motion `f : Plane ≃ᵢ Plane` and ordered parameters
`0 ≤ t_neg3 < t_0 < t_3 ≤ α.len` placing `f ∘ α.toFun` in `InNormalizedLambdaPosition`. -/
theorem exists_parallel_lambda_contacts (α : SimplePolygonalArc)
    (hint : (interior (convexHull ℝ α.arcImage)).Nonempty) :
    ∃ (f : Plane ≃ᵢ Plane) (t_neg3 t_0 t_3 : ℝ),
      InNormalizedLambdaPosition (f ∘ α.toFun) α.len t_neg3 t_0 t_3 := by
  obtain ⟨θ_star, t_0, ht0_mem, ht_neg3_lt, ht0_lt⟩ := exists_straddled_parallel_angle α hint
  set t_neg3 := sInf (contactParams α θ_star); set t_3 := sSup (contactParams α θ_star)
  have ht_neg3_mem : t_neg3 ∈ contactParams α θ_star := sInf_mem_contactParams α θ_star
  have ht3_mem : t_3 ∈ contactParams α θ_star := sSup_mem_contactParams α θ_star
  set P_neg3 := α.toFun t_neg3; set P_3 := α.toFun t_3
  set dx₃ := Real.cos θ_star * (P_3 0 - P_neg3 0) + Real.sin θ_star * (P_3 1 - P_neg3 1)
  let σ : ℝ := if 0 < dx₃ then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  let c : ℝ := σ * Real.cos θ_star; let s : ℝ := -Real.sin θ_star
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]; linear_combination Real.cos θ_star ^ 2 * hσ_sq + Real.cos_sq_add_sin_sq θ_star
  let A : Plane := !₂[-(c * P_neg3 0 - σ * s * P_neg3 1), -(s * P_neg3 0 + σ * c * P_neg3 1)]
  let f : Plane ≃ᵢ Plane := rigidMotion A c s σ hcs hσ_sq
  have hf_x (P : Plane) :
      (f P) 0 = σ * (Real.cos θ_star * (P 0 - P_neg3 0) + Real.sin θ_star * (P 1 - P_neg3 1)) := by
    dsimp [f, A, c, s]
    change -(σ * Real.cos θ_star * P_neg3 0 - σ * -Real.sin θ_star * P_neg3 1) +
      σ * Real.cos θ_star * P 0 - σ * -Real.sin θ_star * P 1 = _; ring
  have hf_y (P : Plane) : (f P) 1 = supportProj P_neg3 θ_star - supportProj P θ_star := by
    dsimp [f, A, c, s]; rw [supportProj_def, supportProj_def]
    change -(-Real.sin θ_star * P_neg3 0 + σ * (σ * Real.cos θ_star) * P_neg3 1) +
      -Real.sin θ_star * P 0 + σ * (σ * Real.cos θ_star) * P 1 = _
    linear_combination (P 1 * Real.cos θ_star - P_neg3 1 * Real.cos θ_star) * hσ_sq
  have hdy3 : (f P_3) 1 = 0 := by rw [hf_y, ht_neg3_mem.2.2, ht3_mem.2.2, sub_self]
  have hdx3_ne : dx₃ ≠ 0 := fun h0 => by
    have hpy : (P_3 0 - P_neg3 0) * Real.sin θ_star - (P_3 1 - P_neg3 1) * Real.cos θ_star = 0 := by
      have h := hdy3; rw [hf_y, supportProj_def, supportProj_def] at h; linarith
    have hsq : (P_3 0 - P_neg3 0) ^ 2 + (P_3 1 - P_neg3 1) ^ 2 = 0 := by
      dsimp [dx₃] at h0
      linear_combination -((P_3 0 - P_neg3 0) ^ 2 + (P_3 1 - P_neg3 1) ^ 2) *
        Real.cos_sq_add_sin_sq θ_star + (Real.cos θ_star * (P_3 0 - P_neg3 0) +
        Real.sin θ_star * (P_3 1 - P_neg3 1)) * h0 + ((P_3 0 - P_neg3 0) * Real.sin θ_star -
        (P_3 1 - P_neg3 1) * Real.cos θ_star) * hpy
    exact α.injOn.ne ht3_mem.1 ht_neg3_mem.1 (ht_neg3_lt.trans ht0_lt).ne'
      ((plane_ext_iff P_3 P_neg3).mpr
        ⟨by nlinarith [sq_nonneg (P_3 0 - P_neg3 0), sq_nonneg (P_3 1 - P_neg3 1)],
         by nlinarith [sq_nonneg (P_3 0 - P_neg3 0), sq_nonneg (P_3 1 - P_neg3 1)]⟩)
  refine ⟨f, t_neg3, t_0, t_3,
    { ell_pos := α.len_pos
      continuousOn := f.continuous.comp_continuousOn α.continuous_toFun.continuousOn
      injOn := f.injective.comp_injOn α.injOn
      t_neg3_nonneg := ht_neg3_mem.1.1, t_neg3_lt_t0 := ht_neg3_lt
      t0_lt_t3 := ht0_lt, t3_le_ell := ht3_mem.1.2
      eval_t_neg3 := by
        rw [Function.comp_apply, plane_ext_iff, hf_x, hf_y]; exact ⟨by simp [P_neg3], sub_self _⟩
      eval_t3_y := hdy3
      eval_t3_x_pos := by
        rw [Function.comp_apply, hf_x]; change 0 < σ * dx₃; dsimp [σ]; split_ifs with hpos
        · linarith
        · linarith [lt_of_le_of_ne (le_of_not_gt hpos) hdx3_ne]
      y_bounds := fun t ht => by
        rw [Function.comp_apply, Function.comp_apply, hf_y, hf_y]
        have hle_low := (touchesSupport_iff_forall_le α.isCompact_arcImage).mp ht_neg3_mem.2 |>.2
          (α.toFun t) (α.toFun_mem_arcImage t)
        have hle_up := (touchesSupport_iff_forall_le α.isCompact_arcImage).mp ht0_mem.2 |>.2
          (α.toFun t) (α.toFun_mem_arcImage t)
        have hpi (P : Plane) : supportProj P (θ_star + Real.pi) = -supportProj P θ_star := by
          rw [supportProj_def, supportProj_def, Real.sin_add_pi, Real.cos_add_pi]; ring
        rw [hpi, hpi] at hle_up; exact ⟨by linarith, by linarith⟩
      eval_t0_y_pos := by
        rw [Function.comp_apply, hf_y]
        refine lt_of_le_of_ne (sub_nonneg.mpr <|
          (touchesSupport_iff_forall_le α.isCompact_arcImage).mp ht_neg3_mem.2 |>.2
            (α.toFun t_0) (α.toFun_mem_arcImage t_0)) fun heq => ?_
        have ht0_star : t_0 ∈ contactParams α θ_star := ⟨ht0_mem.1, α.toFun_mem_arcImage t_0, by
          change supportProj (α.toFun t_0) θ_star = supportOffset α.arcImage θ_star
          linarith [show supportProj P_neg3 θ_star = supportOffset α.arcImage θ_star from
            ht_neg3_mem.2.2]⟩
        exact Set.disjoint_left.mp (disjoint_contactParams_add_pi α hint θ_star) ht0_star ht0_mem
      lower_contact_bounds := fun t ht hy => by
        rw [Function.comp_apply, hf_y, sub_eq_zero] at hy
        have ht_mem : t ∈ contactParams α θ_star :=
          ⟨ht, α.toFun_mem_arcImage t, hy.symm.trans ht_neg3_mem.2.2⟩
        exact ⟨csInf_le (bddBelow_contactParams α θ_star) ht_mem,
          le_csSup (bddAbove_contactParams α θ_star) ht_mem⟩ }⟩

/-- Immediate $\Lambda$-normalization corollary for any simple polygonal arc of length at most
`sideC` not covered by `wetzelTriangle` (`subsec:lambda`). -/
theorem exists_parallel_lambda_contacts_of_not_coveredBy (α : SimplePolygonalArc)
    (hlen : α.len ≤ sideC) (hnot : ¬ IsCoveredBy wetzelTriangle α.arcImage) :
    ∃ (f : Plane ≃ᵢ Plane) (t_neg3 t_0 t_3 : ℝ),
      InNormalizedLambdaPosition (f ∘ α.toFun) α.len t_neg3 t_0 t_3 :=
  exists_parallel_lambda_contacts α (interior_convexHull_nonempty_of_not_coveredBy α hlen hnot)

/-! ### 3. Support-contact unimodality (`thm:imported-support-contact`) -/

/-- Endpoint-contact set `T(θ) = {min C_θ, max C_θ}` (`thm:imported-support-contact`). -/
noncomputable def endpointContacts (α : SimplePolygonalArc) (θ : ℝ) : Set ℝ :=
  {sInf (contactParams α θ), sSup (contactParams α θ)}

/-- Unfolding formula for `endpointContacts`. -/
theorem endpointContacts_def (α : SimplePolygonalArc) (θ : ℝ) :
    endpointContacts α θ = {sInf (contactParams α θ), sSup (contactParams α θ)} := by rfl

@[simp]
theorem mem_endpointContacts_iff {α : SimplePolygonalArc} {θ t : ℝ} :
    t ∈ endpointContacts α θ ↔
      t = sInf (contactParams α θ) ∨ t = sSup (contactParams α θ) := by simp [endpointContacts]

/-- Left-hand plateau limit branch `lim_{ϑ → θ⁻} T(ϑ)` (`thm:imported-support-contact`). -/
noncomputable def leftContactBranch (α : SimplePolygonalArc) (θ : ℝ) : ℝ :=
  sInf (⋂ δ > (0 : ℝ), ⋃ ϑ ∈ Set.Ioo (θ - δ) θ, contactParams α ϑ)

/-- Unfolding formula for `leftContactBranch`. -/
theorem leftContactBranch_def (α : SimplePolygonalArc) (θ : ℝ) :
    leftContactBranch α θ =
      sInf (⋂ δ > (0 : ℝ), ⋃ ϑ ∈ Set.Ioo (θ - δ) θ, contactParams α ϑ) := by rfl

/-- Right-hand plateau limit branch `lim_{ϑ → θ⁺} T(ϑ)` (`thm:imported-support-contact`). -/
noncomputable def rightContactBranch (α : SimplePolygonalArc) (θ : ℝ) : ℝ :=
  sSup (⋂ δ > (0 : ℝ), ⋃ ϑ ∈ Set.Ioo θ (θ + δ), contactParams α ϑ)

/-- Unfolding formula for `rightContactBranch`. -/
theorem rightContactBranch_def (α : SimplePolygonalArc) (θ : ℝ) :
    rightContactBranch α θ =
      sSup (⋂ δ > (0 : ℝ), ⋃ ϑ ∈ Set.Ioo θ (θ + δ), contactParams α ϑ) := by rfl

private lemma touchesSupport_between_arc (α : SimplePolygonalArc)
    {θ₁ θ₂ θ₃ : ℝ} (h12 : θ₁ ≤ θ₂) (h23 : θ₂ ≤ θ₃) (hspan : θ₃ - θ₁ < Real.pi)
    {P : Plane} (h1 : TouchesSupport α.arcImage θ₁ P) (h3 : TouchesSupport α.arcImage θ₃ P) :
    TouchesSupport α.arcImage θ₂ P := by
  rcases eq_or_lt_of_le h12 with rfl | hlt1
  · exact h1
  rcases eq_or_lt_of_le h23 with rfl | hlt2
  · exact h3
  rw [touchesSupport_iff_forall_le α.isCompact_arcImage] at h1 h3 ⊢
  refine ⟨h1.1, fun Y hY => ?_⟩
  have hs1 : 0 < Real.sin (θ₃ - θ₂) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < Real.sin (θ₂ - θ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs3 : 0 < Real.sin (θ₃ - θ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hspan
  have hid : Real.sin (θ₃ - θ₂) * (supportProj Y θ₁ - supportProj P θ₁) +
      Real.sin (θ₂ - θ₁) * (supportProj Y θ₃ - supportProj P θ₃) =
      Real.sin (θ₃ - θ₁) * (supportProj Y θ₂ - supportProj P θ₂) := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; simp only [supportProj_def]; ring
  nlinarith [h1.2 Y hY, h3.2 Y hY]

/-- **Closed Exposure Arc of Length `< π` (`thm:imported-support-contact`(2))**:
For every non-collinear `α : SimplePolygonalArc`, parameter `s ∈ [0, α.len]`, and `θ₀ : ℝ` with
`TouchesSupport α.arcImage θ₀ (α.toFun s)`, the exposure set in `[θ₀ - π, θ₀ + π]` is a closed
interval `Set.Icc a b` with `θ₀ - π < a ≤ θ₀ ≤ b < θ₀ + π` and `b - a < π`. -/
theorem support_exposure_arc_lt_pi (α : SimplePolygonalArc)
    (hint : (interior (convexHull ℝ α.arcImage)).Nonempty)
    {s : ℝ} (hs : s ∈ Set.Icc 0 α.len) {θ₀ : ℝ}
    (h0 : TouchesSupport α.arcImage θ₀ (α.toFun s)) :
    ∃ a b : ℝ, θ₀ - Real.pi < a ∧ a ≤ θ₀ ∧ θ₀ ≤ b ∧ b < θ₀ + Real.pi ∧ b - a < Real.pi ∧
      {θ ∈ Set.Icc (θ₀ - Real.pi) (θ₀ + Real.pi) |
        TouchesSupport α.arcImage θ (α.toFun s)} = Set.Icc a b := by
  let A₀ : Set ℝ :=
    {θ ∈ Set.Icc (θ₀ - Real.pi) (θ₀ + Real.pi) | TouchesSupport α.arcImage θ (α.toFun s)}
  have hA₀_eq : A₀ = Set.Icc (θ₀ - Real.pi) (θ₀ + Real.pi) ∩ {θ | s ∈ contactParams α θ} := by
    ext θ; simp [A₀, hs]
  have hA₀_cl : IsClosed A₀ := hA₀_eq ▸ isClosed_Icc.inter
    ((isClosed_contactParams_prod α).preimage (continuous_id.prodMk continuous_const))
  have hθ₀_mem : θ₀ ∈ A₀ := ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, h0⟩
  have hbdd_lo : BddBelow A₀ := ⟨θ₀ - Real.pi, fun _ h => h.1.1⟩
  have hbdd_hi : BddAbove A₀ := ⟨θ₀ + Real.pi, fun _ h => h.1.2⟩
  set a := sInf A₀; set b := sSup A₀
  have ha : a ∈ A₀ := hA₀_cl.csInf_mem ⟨θ₀, hθ₀_mem⟩ hbdd_lo
  have hb : b ∈ A₀ := hA₀_cl.csSup_mem ⟨θ₀, hθ₀_mem⟩ hbdd_hi
  have ha_gt : θ₀ - Real.pi < a := lt_of_le_of_ne ha.1.1 fun heq => by
    have hs_hi : s ∈ contactParams α (θ₀ + Real.pi) := by
      rw [show θ₀ + Real.pi = (θ₀ - Real.pi) + 2 * Real.pi by ring, contactParams_add_two_pi]
      exact ⟨hs, heq ▸ ha.2⟩
    exact Set.disjoint_left.mp (disjoint_contactParams_add_pi α hint θ₀) ⟨hs, h0⟩ hs_hi
  have hb_lt : b < θ₀ + Real.pi := lt_of_le_of_ne hb.1.2 fun heq =>
    Set.disjoint_left.mp (disjoint_contactParams_add_pi α hint θ₀) ⟨hs, h0⟩ ⟨hs, heq ▸ hb.2⟩
  have hIcc_eq : A₀ = Set.Icc a b := by
    refine Subset.antisymm (fun θ hθ => ⟨csInf_le hbdd_lo hθ, le_csSup hbdd_hi hθ⟩) fun θ hθ =>
      ⟨⟨ha.1.1.trans hθ.1, hθ.2.trans hb.1.2⟩, ?_⟩
    rcases le_total θ θ₀ with hle | hge
    · exact touchesSupport_between_arc α hθ.1 hle (by linarith) ha.2 h0
    · exact touchesSupport_between_arc α hge hθ.2 (by linarith) h0 hb.2
  have hspan : b - a < Real.pi := by
    by_contra! hge
    have hmem : a + Real.pi ∈ A₀ := hIcc_eq ▸ ⟨by linarith [Real.pi_pos], by linarith⟩
    exact Set.disjoint_left.mp (disjoint_contactParams_add_pi α hint a) ⟨hs, ha.2⟩ ⟨hs, hmem.2⟩
  exact ⟨a, b, ha_gt, csInf_le hbdd_lo hθ₀_mem, le_csSup hbdd_hi hθ₀_mem, hb_lt, hspan, hIcc_eq⟩

private lemma knots_mem_Icc_of_arc (α : SimplePolygonalArc) :
    ∀ k ∈ α.knots, k ∈ Set.Icc 0 α.len := by
  have hhd_rel {R : ℝ → ℝ → Prop} {ts : List ℝ} {a k : ℝ}
      (hhd : ts.head? = some a) (hpw : ts.Pairwise R) (hk : k ∈ ts) : a = k ∨ R a k := by
    cases ts with
    | nil => simp at hhd
    | cons x rest =>
      obtain rfl : x = a := Option.some.inj hhd
      exact (List.mem_cons.mp hk).imp Eq.symm (List.rel_of_pairwise_cons hpw)
  intro k hk
  have hrev_hd : α.knots.reverse.head? = some α.len := by rw [List.head?_reverse, α.knots_last]
  exact ⟨(hhd_rel α.knots_head α.knots_pairwise_lt hk).elim le_of_eq le_of_lt,
    (hhd_rel hrev_hd (List.pairwise_reverse.mpr α.knots_pairwise_lt)
      (List.mem_reverse.mpr hk)).elim ge_of_eq le_of_lt⟩

private lemma exists_knot_or_interior_seg (α : SimplePolygonalArc) {t : ℝ}
    (ht : t ∈ Set.Icc 0 α.len) :
    t ∈ α.knots ∨ ∃ k₀ ∈ α.knots, ∃ k₁ ∈ α.knots, ∃ u ∈ Set.Ioo (0 : ℝ) 1,
      k₀ < t ∧ t < k₁ ∧ α.toFun t = (1 - u) • α.toFun k₀ + u • α.toFun k₁ := by
  have haux : ∀ {ts : List ℝ} {a b : ℝ},
      ts.head? = some a → ts.getLast? = some b → ts.Pairwise (· < ·) → a < b →
        t ∈ Set.Icc a b → ∃ (i : ℕ) (t0 t1 : ℝ),
          ts[i]? = some t0 ∧ ts[i + 1]? = some t1 ∧ t0 < t1 ∧ t ∈ Set.Icc t0 t1 := by
    intro ts; induction ts with
    | nil => intro _ _ hhd; simp at hhd
    | cons x rest ih =>
      intro a b hhd hlast hpw hab ht'
      simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
      rcases rest with _ | ⟨y, tail⟩
      · simp only [List.getLast?_singleton, Option.some.injEq] at hlast; linarith
      · have hxy : x < y := List.rel_of_pairwise_cons hpw (by simp)
        have hlast' : (y :: tail).getLast? = some b := by simpa using hlast
        by_cases hty : t ≤ y
        · exact ⟨0, x, y, rfl, rfl, hxy, ⟨ht'.1, hty⟩⟩
        · obtain ⟨j, t0, t1, hj0, hj1, hlt, hmem⟩ :=
            ih rfl hlast' hpw.of_cons (lt_of_lt_of_le (lt_of_not_ge hty) ht'.2)
              ⟨le_of_not_ge hty, ht'.2⟩
          exact ⟨j + 1, t0, t1, hj0, hj1, hlt, hmem⟩
  obtain ⟨i, k₀, k₁, hi0, hi1, hklt, ht01⟩ :=
    haux α.knots_head α.knots_last α.knots_pairwise_lt α.len_pos ht
  rcases eq_or_lt_of_le ht01.1 with rfl | hgt
  · exact Or.inl (List.mem_of_getElem? hi0)
  rcases eq_or_lt_of_le ht01.2 with rfl | hlt
  · exact Or.inl (List.mem_of_getElem? hi1)
  right; have hd : 0 < k₁ - k₀ := sub_pos.mpr hklt
  let u := (t - k₀) / (k₁ - k₀)
  have hu : u ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hgt) hd, (div_lt_one hd).mpr (sub_lt_sub_right hlt k₀)⟩
  have ht_eq : (1 - u) * k₀ + u * k₁ = t := by dsimp [u]; field_simp [hd.ne']; ring
  exact ⟨k₀, List.mem_of_getElem? hi0, k₁, List.mem_of_getElem? hi1, u, hu, hgt, hlt,
    ht_eq ▸ (α.affine_on_knots i k₀ k₁ hi0 hi1).2 u ⟨hu.1.le, hu.2.le⟩⟩

private lemma knot_endpoints_of_not_knot_contact (α : SimplePolygonalArc) {θ t : ℝ}
    (ht : t ∈ contactParams α θ) (hnk : t ∉ α.knots) :
    ∃ k₀ ∈ α.knots, ∃ k₁ ∈ α.knots,
      k₀ < t ∧ t < k₁ ∧ k₀ ∈ contactParams α θ ∧ k₁ ∈ contactParams α θ := by
  obtain ⟨k₀, hk₀, k₁, hk₁, u, hu, hgt, hlt, haff⟩ :=
    (exists_knot_or_interior_seg α ht.1).resolve_left hnk
  have hmax := (touchesSupport_iff_forall_le α.isCompact_arcImage).mp ht.2 |>.2
  have hle0 := hmax (α.toFun k₀) (α.toFun_mem_arcImage k₀)
  have hle1 := hmax (α.toFun k₁) (α.toFun_mem_arcImage k₁)
  have hcomb : supportProj (α.toFun t) θ =
      (1 - u) * supportProj (α.toFun k₀) θ + u * supportProj (α.toFun k₁) θ := by
    rw [haff]; simp only [supportProj_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  exact ⟨k₀, hk₀, k₁, hk₁, hgt, hlt,
    ⟨knots_mem_Icc_of_arc α k₀ hk₀, α.toFun_mem_arcImage k₀,
      (by nlinarith [hu.1, hu.2] : supportProj (α.toFun k₀) θ = supportProj (α.toFun t) θ).trans
        ht.2.2⟩,
    ⟨knots_mem_Icc_of_arc α k₁ hk₁, α.toFun_mem_arcImage k₁,
      (by nlinarith [hu.1, hu.2] : supportProj (α.toFun k₁) θ = supportProj (α.toFun t) θ).trans
        ht.2.2⟩⟩

private lemma exists_knot_in_contactParams (α : SimplePolygonalArc) (θ : ℝ) :
    ∃ k ∈ α.knots, k ∈ contactParams α θ := by
  obtain ⟨t, ht⟩ := contactParams_nonempty α θ
  by_cases htk : t ∈ α.knots
  · exact ⟨t, htk, ht⟩
  · obtain ⟨k₀, hk₀, _, _, _, _, hc₀, _⟩ := knot_endpoints_of_not_knot_contact α ht htk
    exact ⟨k₀, hk₀, hc₀⟩

private lemma singleton_contactParams_of_strict_knot (α : SimplePolygonalArc) {θ k : ℝ}
    (hk : k ∈ α.knots) (hstrict : ∀ k' ∈ α.knots, k' ≠ k →
      supportProj (α.toFun k') θ < supportProj (α.toFun k) θ) :
    contactParams α θ = {k} := by
  obtain ⟨ks, hks, hcs⟩ := exists_knot_in_contactParams α θ
  have hk_eq : ks = k := by
    by_contra hne; linarith [hstrict ks hks hne,
      (touchesSupport_iff_forall_le α.isCompact_arcImage).mp hcs.2 |>.2 _ (α.toFun_mem_arcImage k)]
  subst hk_eq
  have hk_only {k' : ℝ} (hk' : k' ∈ α.knots) (hc' : k' ∈ contactParams α θ) : k' = ks := by
    by_contra hne
    have heq : supportProj (α.toFun k') θ = supportProj (α.toFun ks) θ := hc'.2.2.trans hcs.2.2.symm
    linarith [hstrict k' hk' hne]
  refine Subset.antisymm (fun t ht => mem_singleton_iff.mpr ?_) (singleton_subset_iff.mpr hcs)
  by_cases htk : t ∈ α.knots
  · exact hk_only htk ht
  · obtain ⟨k₀, hk₀, k₁, hk₁, hgt, hlt, hc₀, hc₁⟩ := knot_endpoints_of_not_knot_contact α ht htk
    linarith [hk_only hk₀ hc₀, hk_only hk₁ hc₁]

private lemma isOpen_singleton_contactParams (α : SimplePolygonalArc) (k : ℝ) :
    IsOpen {θ : ℝ | contactParams α θ = {k}} := by
  rw [isOpen_iff_forall_mem_open]; intro θ hθ; change contactParams α θ = {k} at hθ
  obtain ⟨ks, hks, hcs⟩ := exists_knot_in_contactParams α θ
  have hk_eq : k = ks := (mem_singleton_iff.mp (hθ ▸ hcs)).symm; subst hk_eq
  let U : Set ℝ := ⋂ k' ∈ α.knots.toFinset.erase k,
    {ϑ : ℝ | supportProj (α.toFun k') ϑ < supportProj (α.toFun k) ϑ}
  have hc_proj (P : Plane) : Continuous fun ϑ : ℝ => supportProj P ϑ := by
    rw [funext (supportProj_def P)]
    exact (continuous_const.mul Real.continuous_sin).sub (continuous_const.mul Real.continuous_cos)
  have hU_open : IsOpen U := Set.Finite.isOpen_biInter (Finset.finite_toSet _) fun _ _ =>
    isOpen_lt (hc_proj _) (hc_proj _)
  refine ⟨U, fun ϑ hϑ => singleton_contactParams_of_strict_knot α hks fun k' hk' hne =>
    Set.mem_iInter₂.mp hϑ k' (Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr hk'⟩),
    hU_open, Set.mem_iInter₂.mpr fun k' hk'_mem => ?_⟩
  obtain ⟨hne, hk'_in⟩ := Finset.mem_erase.mp hk'_mem
  have hle := (touchesSupport_iff_forall_le α.isCompact_arcImage).mp hcs.2 |>.2
    (α.toFun k') (α.toFun_mem_arcImage k')
  refine lt_of_le_of_ne hle fun heq => hne <| mem_singleton_iff.mp <| hθ ▸
    ⟨knots_mem_Icc_of_arc α k' (List.mem_toFinset.mp hk'_in),
      α.toFun_mem_arcImage k', heq.trans hcs.2.2⟩

private lemma contactParams_add_int_two_pi (α : SimplePolygonalArc) (θ : ℝ) (m : ℤ) :
    contactParams α (θ + (m : ℝ) * (2 * Real.pi)) = contactParams α θ := by
  have hnat : ∀ n : ℕ, ∀ ϑ : ℝ,
      contactParams α (ϑ + (n : ℝ) * (2 * Real.pi)) = contactParams α ϑ := by
    intro n; induction n with
    | zero => intro ϑ; simp
    | succ n ih =>
      intro ϑ; rw [show ϑ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
        (ϑ + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi by push_cast; ring,
        contactParams_add_two_pi, ih]
  cases m with
  | ofNat n => simpa using hnat n θ
  | negSucc n =>
    have h := hnat (n + 1) (θ + (Int.negSucc n : ℝ) * (2 * Real.pi))
    have heq : θ + (Int.negSucc n : ℝ) * (2 * Real.pi) +
        ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = θ := by push_cast [Int.negSucc_eq]; ring
    rw [heq] at h; exact h.symm

private lemma finite_supportProj_zero_on_period {d : Plane} (hd : d ≠ 0) (θ₀ : ℝ) :
    {θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi) | supportProj d θ = 0}.Finite := by
  have hd_pos : 0 < d 0 ^ 2 + d 1 ^ 2 := by
    by_contra! hle; refine hd ((plane_ext_iff d 0).mpr ⟨?_, ?_⟩)
    · change d 0 = 0; nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
    · change d 1 = 0; nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
  have hsep {θ₁ θ₂ : ℝ} (h1 : supportProj d θ₁ = 0) (h2 : supportProj d θ₂ = 0) (hlt : θ₁ < θ₂) :
      Real.pi ≤ θ₂ - θ₁ := by
    by_contra! hlt_pi
    have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) hlt_pi
    have hid : (d 0 ^ 2 + d 1 ^ 2) * Real.sin (θ₂ - θ₁) =
        (d 0 * Real.cos θ₁ + d 1 * Real.sin θ₁) * supportProj d θ₂ -
        (d 0 * Real.cos θ₂ + d 1 * Real.sin θ₂) * supportProj d θ₁ := by
      rw [Real.sin_sub, supportProj_def, supportProj_def]; ring
    rw [h1, h2] at hid; nlinarith
  let Z := {θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi) | supportProj d θ = 0}
  have hsub (a : ℝ) : (Z ∩ Set.Ico a (a + Real.pi)).Subsingleton := fun x hx y hy => by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hsep hx.1.2 hy.1.2 hlt, hx.2.1, hy.2.2]
    · linarith [hsep hy.1.2 hx.1.2 hgt, hy.2.1, hx.2.2]
  have hfin2 : (Z ∩ Set.Ico (θ₀ + Real.pi) (θ₀ + 2 * Real.pi)).Finite := by
    simpa [add_assoc, ← two_mul] using (hsub (θ₀ + Real.pi)).finite
  refine (((hsub θ₀).finite.union hfin2).union
    (Set.finite_singleton (θ₀ + 2 * Real.pi))).subset fun θ hθ => ?_
  by_cases h1 : θ < θ₀ + Real.pi
  · exact Or.inl (Or.inl ⟨hθ, hθ.1.1, h1⟩)
  · by_cases h2 : θ < θ₀ + 2 * Real.pi
    · exact Or.inl (Or.inr ⟨hθ, le_of_not_gt h1, h2⟩)
    · exact Or.inr (mem_singleton_iff.mpr (le_antisymm hθ.1.2 (le_of_not_gt h2)))

private lemma finite_non_singleton_period (α : SimplePolygonalArc) (θ₀ : ℝ) :
    {θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi) | ¬ ∃ k ∈ α.knots, contactParams α θ = {k}}.Finite := by
  let U := ⋃ k ∈ α.knots.toFinset, ⋃ k' ∈ α.knots.toFinset.erase k,
    {θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi) | supportProj (α.toFun k' - α.toFun k) θ = 0}
  have hU_fin : U.Finite := (Finset.finite_toSet _).biUnion fun k hk =>
    (Finset.finite_toSet _).biUnion fun k' hk' => by
      obtain ⟨hne, hk'_in⟩ := Finset.mem_erase.mp hk'
      exact finite_supportProj_zero_on_period (sub_ne_zero.mpr <| α.injOn.ne
        (knots_mem_Icc_of_arc α _ (List.mem_toFinset.mp hk'_in))
        (knots_mem_Icc_of_arc α _ (List.mem_toFinset.mp hk)) hne) θ₀
  refine hU_fin.subset fun θ ⟨hIcc, hnot⟩ => ?_
  obtain ⟨k, hk, hkc⟩ := exists_knot_in_contactParams α θ
  have hnot_strict : ¬ ∀ k' ∈ α.knots, k' ≠ k →
      supportProj (α.toFun k') θ < supportProj (α.toFun k) θ :=
    fun hs => hnot ⟨k, hk, singleton_contactParams_of_strict_knot α hk hs⟩
  push Not at hnot_strict; obtain ⟨k', hk', hne, hge⟩ := hnot_strict
  have hle := (touchesSupport_iff_forall_le α.isCompact_arcImage).mp hkc.2 |>.2
    (α.toFun k') (α.toFun_mem_arcImage k')
  refine Set.mem_biUnion (List.mem_toFinset.mpr hk)
    (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr hk'⟩) ⟨hIcc, ?_⟩)
  rw [supportProj_def, PiLp.sub_apply, PiLp.sub_apply]
  linarith [supportProj_def (α.toFun k') θ, supportProj_def (α.toFun k) θ]

private lemma singleton_contactParams_iff_mem_extremePoints (α : SimplePolygonalArc) {k : ℝ}
    (hk_Icc : k ∈ Set.Icc 0 α.len) :
    (∃ θ : ℝ, contactParams α θ = {k}) ↔ α.toFun k ∈ (convexHull ℝ α.arcImage).extremePoints ℝ := by
  have hproj_comb (x y : Plane) (a b θ : ℝ) :
      supportProj (a • x + b • y) θ = a * supportProj x θ + b * supportProj y θ := by
    simp only [supportProj_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  constructor
  · rintro ⟨θ, hθ⟩
    obtain ⟨ks, hks, hcs⟩ := exists_knot_in_contactParams α θ
    have hk_eq : k = ks := (mem_singleton_iff.mp (hθ ▸ hcs)).symm; subst hk_eq
    let C₀ : Set Plane := {Y | Y = α.toFun k ∨ supportProj Y θ < supportProj (α.toFun k) θ}
    have hC₀_conv : Convex ℝ C₀ := fun x hx y hy a b ha hb hab => by
      by_cases heq : a • x + b • y = α.toFun k
      · exact Or.inl heq
      right
      rw [hproj_comb, show supportProj (α.toFun k) θ =
        (a + b) * supportProj (α.toFun k) θ by rw [hab, one_mul]]
      rcases hx with rfl | hx_lt <;> rcases hy with rfl | hy_lt
      · exfalso; apply heq; rw [← add_smul, hab, one_smul]
      · have hb_pos : 0 < b := lt_of_le_of_ne hb fun h0 =>
          heq (by rw [← h0, add_zero] at hab; simp [← h0, hab])
        nlinarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha fun h0 =>
          heq (by rw [← h0, zero_add] at hab; simp [← h0, hab])
        nlinarith
      · rcases eq_or_lt_of_le ha with rfl | ha_pos
        · rw [zero_add] at hab; subst hab; linarith
        · nlinarith
    have hH_sub : convexHull ℝ α.arcImage ⊆ C₀ := by
      rw [α.convexHull_arcImage_eq_knots]; refine convexHull_min (fun P hP => ?_) hC₀_conv
      obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hP
      by_cases hne : k' = k
      · exact Or.inl (congrArg α.toFun hne)
      exact Or.inr <| lt_of_le_of_ne ((touchesSupport_iff_forall_le α.isCompact_arcImage).mp
        hcs.2 |>.2 _ (α.toFun_mem_arcImage k')) fun heq => hne <| mem_singleton_iff.mp <| hθ ▸
          ⟨knots_mem_Icc_of_arc α k' hk', α.toFun_mem_arcImage k', heq.trans hcs.2.2⟩
    refine mem_extremePoints_iff_left.mpr ⟨subset_convexHull ℝ _ (α.toFun_mem_arcImage k),
      fun x hx y hy ⟨a, b, ha, hb, hab, hxy⟩ => ?_⟩
    by_contra hne_x
    have hx_lt : supportProj x θ < supportProj (α.toFun k) θ := (hH_sub hx).resolve_left hne_x
    have hy_le : supportProj y θ ≤ supportProj (α.toFun k) θ :=
      (hH_sub hy).elim (fun h => by rw [h]) le_of_lt
    have hcomb := congrArg (fun P => supportProj P θ) hxy
    rw [hproj_comb, show supportProj (α.toFun k) θ =
      (a + b) * supportProj (α.toFun k) θ by rw [hab, one_mul]] at hcomb
    nlinarith
  · intro hv
    obtain ⟨ks, hks, hks_eq⟩ := List.mem_map.mp <|
      extremePoints_convexHull_subset (α.convexHull_arcImage_eq_knots ▸ hv)
    have hk_eq : k = ks := α.injOn hk_Icc (knots_mem_Icc_of_arc α ks hks) hks_eq.symm; subst hk_eq
    let S' : Finset Plane := (α.knots.toFinset.erase k).image α.toFun
    have hv_not : α.toFun k ∉ convexHull ℝ (S' : Set Plane) := fun hmem => by
      have hH_eq : convexHull ℝ α.arcImage = convexHull ℝ (S' : Set Plane) := by
        rw [α.convexHull_arcImage_eq_knots]
        refine Subset.antisymm (convexHull_min (fun P hP => ?_) (convex_convexHull ℝ _))
          (convexHull_mono fun P hP => ?_)
        · obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hP
          by_cases hne : k' = k
          · exact hne ▸ hmem
          · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨k', Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr hk'⟩, rfl⟩))
        · obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hP)
          exact List.mem_map.mpr ⟨k', List.mem_toFinset.mp (Finset.mem_of_mem_erase hk'), rfl⟩
      obtain ⟨k', hk', hk'_eq⟩ := Finset.mem_image.mp
        (Finset.mem_coe.mp (extremePoints_convexHull_subset (hH_eq ▸ hv)))
      obtain ⟨hne, hk'_in⟩ := Finset.mem_erase.mp hk'
      exact hne (α.injOn (knots_mem_Icc_of_arc α k' (List.mem_toFinset.mp hk'_in)) hk_Icc hk'_eq)
    obtain ⟨φ, u, hφ_lt, hu_lt⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _) (S'.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed hv_not
    let e₀ : Plane := !₂[1, 0]; let e₁ : Plane := !₂[0, 1]
    have hφ_eval (P : Plane) : φ P = P 0 * φ e₀ + P 1 * φ e₁ := by
      conv_lhs =>
        rw [(plane_ext_iff P (P 0 • e₀ + P 1 • e₁)).mpr ⟨by simp [e₀, e₁], by simp [e₀, e₁]⟩]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    let k₁ : ℝ := if k = 0 then α.len else 0
    have hk₁_knots : k₁ ∈ α.knots := by
      dsimp [k₁]; split_ifs
      exacts [List.mem_of_getLast? α.knots_last, List.mem_of_head? α.knots_head]
    have hk₁_ne : k₁ ≠ k := by
      dsimp [k₁]; split_ifs with h0; exacts [(h0 ▸ α.len_pos).ne', Ne.symm h0]
    have h_erase_lt {k' : ℝ} (hk' : k' ∈ α.knots) (hne : k' ≠ k) : φ (α.toFun k') < φ (α.toFun k) :=
      (hφ_lt _ (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨k', Finset.mem_erase.mpr ⟨hne, List.mem_toFinset.mpr hk'⟩, rfl⟩)))).trans hu_lt
    let z : ℂ := ⟨-φ e₁, φ e₀⟩
    have hz_ne : z ≠ 0 := fun hz => by
      have hre : -φ e₁ = 0 := congrArg Complex.re hz; have him : φ e₀ = 0 := congrArg Complex.im hz
      have hlt := h_erase_lt hk₁_knots hk₁_ne
      rw [hφ_eval (α.toFun k₁), hφ_eval (α.toFun k), him, neg_eq_zero.mp hre] at hlt
      norm_num at hlt
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hcos : φ e₁ = -(‖z‖ * Real.cos z.arg) := by
      have h := Complex.norm_mul_cos_arg z; change _ = -φ e₁ at h; linarith
    have hsin : φ e₀ = ‖z‖ * Real.sin z.arg := (Complex.norm_mul_sin_arg z).symm
    refine ⟨z.arg, singleton_contactParams_of_strict_knot α hks fun k' hk' hne => ?_⟩
    have hk'_lt := h_erase_lt hk' hne
    rw [hφ_eval (α.toFun k'), hφ_eval (α.toFun k), hcos, hsin] at hk'_lt
    nlinarith [supportProj_def (α.toFun k') z.arg, supportProj_def (α.toFun k) z.arg]

private lemma exists_one_sided_plateaus (α : SimplePolygonalArc) (θ : ℝ) :
    ∃ δ > (0 : ℝ), ∃ k_L ∈ α.knots, ∃ k_R ∈ α.knots,
      α.toFun k_L ∈ (convexHull ℝ α.arcImage).extremePoints ℝ ∧
      α.toFun k_R ∈ (convexHull ℝ α.arcImage).extremePoints ℝ ∧
      k_L ∈ contactParams α θ ∧ k_R ∈ contactParams α θ ∧
      leftContactBranch α θ = k_L ∧ rightContactBranch α θ = k_R ∧
      (∀ ϑ ∈ Set.Ioo (θ - δ) θ, contactParams α ϑ = {k_L}) ∧
      (∀ ϑ ∈ Set.Ioo θ (θ + δ), contactParams α ϑ = {k_R}) := by
  let B := {ϑ ∈ Set.Icc (θ - 1) (θ + 1) | ¬ ∃ k ∈ α.knots, contactParams α ϑ = {k}}
  have hB_fin : B.Finite := (finite_non_singleton_period α (θ - 1)).subset fun ϑ ⟨hI, hn⟩ =>
    ⟨⟨hI.1, by linarith [hI.2, Real.pi_gt_three]⟩, hn⟩
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.isOpen_iff.mp
    (hB_fin.sdiff : (B \ {θ}).Finite).isClosed.isOpen_compl θ (fun h => h.2 (mem_singleton θ))
  let δ := min δ₀ 1; have hδ_pos : 0 < δ := lt_min hδ₀_pos one_pos
  have h_all (ϑ) (hmem : ϑ ∈ Set.Ioo (θ - δ) θ ∨ ϑ ∈ Set.Ioo θ (θ + δ)) :
      ∃ k ∈ α.knots, contactParams α ϑ = {k} := by
    have hdist : dist ϑ θ < δ₀ := by
      rw [Real.dist_eq, abs_lt]
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [min_le_left δ₀ 1]
    have hIcc : ϑ ∈ Set.Icc (θ - 1) (θ + 1) := by
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [min_le_right δ₀ 1], by linarith [min_le_right δ₀ 1]⟩
    have hne : ϑ ≠ θ := by rcases hmem with ⟨_, h2⟩ | ⟨h1, _⟩; exacts [h2.ne, h1.ne']
    by_contra hnot; exact hball hdist ⟨⟨hIcc, hnot⟩, hne⟩
  have hconst (a b : ℝ) (hab : a < b)
      (hex : ∀ ϑ ∈ Set.Ioo a b, ∃ k ∈ α.knots, contactParams α ϑ = {k}) :
      ∃ k ∈ α.knots, ∀ ϑ ∈ Set.Ioo a b, contactParams α ϑ = {k} := by
    have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    obtain ⟨k₀, hk₀, hc₀⟩ := hex ((a + b) / 2) hmid
    refine ⟨k₀, hk₀, fun ϑ hϑ => ?_⟩; by_contra hne_set
    let U₀ := {x : ℝ | contactParams α x = {k₀}}
    let V₀ := ⋃ k ∈ α.knots.toFinset.erase k₀, {x : ℝ | contactParams α x = {k}}
    have hcov : Set.Ioo a b ⊆ U₀ ∪ V₀ := fun x hx => by
      obtain ⟨kx, hkx, hcx⟩ := hex x hx
      by_cases heq : kx = k₀
      · left; change contactParams α x = {k₀}; rwa [← heq]
      · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨heq, List.mem_toFinset.mpr hkx⟩) hcx)
    obtain ⟨w, _, hwU, hwV⟩ := isPreconnected_Ioo U₀ V₀ (isOpen_singleton_contactParams α k₀)
      (isOpen_biUnion fun k _ => isOpen_singleton_contactParams α k) hcov
      ⟨(a + b) / 2, hmid, hc₀⟩ ⟨ϑ, hϑ, (hcov hϑ).resolve_left hne_set⟩
    obtain ⟨kw, hkw, hcw⟩ := Set.mem_iUnion₂.mp hwV
    exact (Finset.mem_erase.mp hkw).1 (singleton_eq_singleton_iff.mp (hcw.symm.trans hwU))
  obtain ⟨k_L, hk_L, hL⟩ := hconst (θ - δ) θ (by linarith) fun ϑ hϑ => h_all ϑ (Or.inl hϑ)
  obtain ⟨k_R, hk_R, hR⟩ := hconst θ (θ + δ) (by linarith) fun ϑ hϑ => h_all ϑ (Or.inr hϑ)
  have hcl (k : ℝ) : IsClosed {ϑ : ℝ | k ∈ contactParams α ϑ} :=
    (isClosed_contactParams_prod α).preimage (continuous_id.prodMk continuous_const)
  have hk_L_mem : k_L ∈ contactParams α θ := by
    have hs := closure_minimal
      (fun ϑ h => by change k_L ∈ contactParams α ϑ; rw [hL ϑ h]; simp) (hcl k_L)
    rw [closure_Ioo (by linarith)] at hs; exact hs ⟨by linarith, le_rfl⟩
  have hk_R_mem : k_R ∈ contactParams α θ := by
    have hs := closure_minimal
      (fun ϑ h => by change k_R ∈ contactParams α ϑ; rw [hR ϑ h]; simp) (hcl k_R)
    rw [closure_Ioo (by linarith)] at hs; exact hs ⟨le_rfl, by linarith⟩
  have hlim {k : ℝ} {I : ℝ → Set ℝ} (hc : ∀ ϑ ∈ I δ, contactParams α ϑ = {k})
      (hsub : ∀ ε > 0, ∃ ϑ ∈ I ε, ϑ ∈ I δ) :
      (⋂ ε > (0 : ℝ), ⋃ ϑ ∈ I ε, contactParams α ϑ) = {k} := by
    refine Subset.antisymm (fun t ht => ?_)
      (singleton_subset_iff.mpr <| Set.mem_iInter₂.mpr fun ε hε => ?_)
    · obtain ⟨ϑ, hϑ, htϑ⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter₂.mp ht δ hδ_pos)
      rwa [hc ϑ hϑ] at htϑ
    · obtain ⟨ϑ, hϑε, hϑδ⟩ := hsub ε hε; exact Set.mem_biUnion hϑε (by rw [hc ϑ hϑδ]; simp)
  have hL_eq := hlim (I := fun ε => Set.Ioo (θ - ε) θ) hL fun ε hε =>
    ⟨θ - min ε δ / 2, ⟨by linarith [min_le_left ε δ, lt_min hε hδ_pos],
      by linarith [lt_min hε hδ_pos]⟩, ⟨by linarith [min_le_right ε δ, lt_min hε hδ_pos],
      by linarith [lt_min hε hδ_pos]⟩⟩
  have hR_eq := hlim (I := fun ε => Set.Ioo θ (θ + ε)) hR fun ε hε =>
    ⟨θ + min ε δ / 2, ⟨by linarith [lt_min hε hδ_pos],
      by linarith [min_le_left ε δ, lt_min hε hδ_pos]⟩, ⟨by linarith [lt_min hε hδ_pos],
      by linarith [min_le_right ε δ, lt_min hε hδ_pos]⟩⟩
  exact ⟨δ, hδ_pos, k_L, hk_L, k_R, hk_R,
    (singleton_contactParams_iff_mem_extremePoints α (knots_mem_Icc_of_arc α k_L hk_L)).mp
      ⟨θ - δ / 2, hL _ ⟨by linarith, by linarith⟩⟩,
    (singleton_contactParams_iff_mem_extremePoints α (knots_mem_Icc_of_arc α k_R hk_R)).mp
      ⟨θ + δ / 2, hR _ ⟨by linarith, by linarith⟩⟩,
    hk_L_mem, hk_R_mem, by rw [leftContactBranch_def, hL_eq, csInf_singleton],
    by rw [rightContactBranch_def, hR_eq, csSup_singleton], hL, hR⟩

private lemma branches_eq_of_singleton (α : SimplePolygonalArc) {θ k : ℝ}
    (hθ : contactParams α θ = {k}) :
    endpointContacts α θ = {k} ∧ leftContactBranch α θ = k ∧ rightContactBranch α θ = k := by
  obtain ⟨_, _, _, _, _, _, _, _, hk_L, hk_R, hL, hR, _, _⟩ := exists_one_sided_plateaus α θ
  rw [hθ, mem_singleton_iff] at hk_L hk_R
  exact ⟨by rw [endpointContacts_def, hθ, csInf_singleton, csSup_singleton, pair_eq_singleton],
    hL.trans hk_L, hR.trans hk_R⟩

/-- **Step-Function Vertex-Plateau Structure (`thm:imported-support-contact`(1))**:
Over any period `[θ₀, θ₀ + 2π]`, outside a finite set `E` of edge-exposing directions,
`contactParams α θ` and `endpointContacts α θ` equal an open-plateau singleton `{t_v}` where
`α.toFun t_v` is an extreme vertex of `convexHull ℝ α.arcImage`, and every extreme vertex appears as
a singleton plateau on `[θ₀, θ₀ + 2π]`. -/
theorem support_contact_step_structure (α : SimplePolygonalArc) (θ₀ : ℝ) :
    (∃ E : Finset ℝ, (E : Set ℝ) ⊆ Set.Icc θ₀ (θ₀ + 2 * Real.pi) ∧
      ∀ θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi) \ (E : Set ℝ),
        ∃ t_v ∈ α.knots,
          α.toFun t_v ∈ (convexHull ℝ α.arcImage).extremePoints ℝ ∧
          IsOpen {ϑ : ℝ | contactParams α ϑ = {t_v}} ∧
          contactParams α θ = {t_v} ∧ endpointContacts α θ = {t_v} ∧
          leftContactBranch α θ = t_v ∧ rightContactBranch α θ = t_v) ∧
    (∀ v ∈ (convexHull ℝ α.arcImage).extremePoints ℝ,
      ∃ t_v ∈ α.knots, α.toFun t_v = v ∧
        ∃ θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi), contactParams α θ = {t_v}) := by
  refine ⟨?_, fun v hv => ?_⟩
  · have hfin := finite_non_singleton_period α θ₀
    refine ⟨hfin.toFinset, fun θ hθ => (hfin.mem_toFinset.mp hθ).1, fun θ ⟨hI, hnotE⟩ => ?_⟩
    have hex : ∃ k ∈ α.knots, contactParams α θ = {k} := by
      by_contra hn; exact hnotE (hfin.mem_toFinset.mpr ⟨hI, hn⟩)
    obtain ⟨t_v, htv, hctv⟩ := hex; obtain ⟨he, hL, hR⟩ := branches_eq_of_singleton α hctv
    exact ⟨t_v, htv, (singleton_contactParams_iff_mem_extremePoints α
      (knots_mem_Icc_of_arc α t_v htv)).mp ⟨θ, hctv⟩,
      isOpen_singleton_contactParams α t_v, hctv, he, hL, hR⟩
  · obtain ⟨t_v, htv, rfl⟩ := List.mem_map.mp <|
      extremePoints_convexHull_subset (α.convexHull_arcImage_eq_knots ▸ hv)
    obtain ⟨θ_raw, hraw⟩ := (singleton_contactParams_iff_mem_extremePoints α
      (knots_mem_Icc_of_arc α t_v htv)).mpr hv
    let m : ℤ := ⌊(θ_raw - θ₀) / (2 * Real.pi)⌋; let θ := θ_raw - (m : ℝ) * (2 * Real.pi)
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hlo : θ₀ ≤ θ := by
      have := (le_div_iff₀ h2pi).mp (Int.floor_le ((θ_raw - θ₀) / (2 * Real.pi)))
      dsimp [θ]; linarith
    have hhi : θ ≤ θ₀ + 2 * Real.pi := by
      have := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((θ_raw - θ₀) / (2 * Real.pi)))
      dsimp [θ]; linarith
    have heq := contactParams_add_int_two_pi α θ m; dsimp [θ] at heq; rw [sub_add_cancel] at heq
    exact ⟨t_v, htv, rfl, θ, ⟨hlo, hhi⟩, heq.symm.trans hraw⟩

/-- **Vertex-Plateau Zigzag Exclusion (`thm:imported-support-contact`(3), `main.tex:3876--3888`)**:
Anchored at a direction `θ_hat` exposing the minimum hull-vertex parameter `t_hat`
(`contactParams α θ_hat = {t_hat}`), no three singleton plateau directions
`θ_hat < θ₁ < θ₂ < θ₃ < θ_hat + 2π` with `contactParams α θᵢ = {sᵢ}` can satisfy `s₁ > s₂ < s₃`. -/
theorem support_contact_no_zigzag (α : SimplePolygonalArc)
    (hint : (interior (convexHull ℝ α.arcImage)).Nonempty)
    {θ_hat t_hat θ₁ θ₂ θ₃ s₁ s₂ s₃ : ℝ}
    (h_hat : contactParams α θ_hat = {t_hat})
    (hmin : ∀ k : ℝ, (∃ ϑ : ℝ, contactParams α ϑ = {k}) → t_hat ≤ k)
    (h01 : θ_hat < θ₁) (h12 : θ₁ < θ₂) (h23 : θ₂ < θ₃) (h30 : θ₃ < θ_hat + 2 * Real.pi)
    (hc1 : contactParams α θ₁ = {s₁}) (hc2 : contactParams α θ₂ = {s₂})
    (hc3 : contactParams α θ₃ = {s₃}) : ¬ (s₂ < s₁ ∧ s₂ < s₃) := by
  rintro ⟨hlt1, hlt3⟩
  have hmem_hat : t_hat ∈ contactParams α θ_hat := by rw [h_hat]; simp
  have hmem1 : s₁ ∈ contactParams α θ₁ := by rw [hc1]; simp
  have hmem2 : s₂ ∈ contactParams α θ₂ := by rw [hc2]; simp
  have hmem3 : s₃ ∈ contactParams α θ₃ := by rw [hc3]; simp
  have hs2_gt : t_hat < s₂ := by
    refine lt_of_le_of_ne (hmin s₂ ⟨θ₂, hc2⟩) ?_; rintro rfl
    rcases lt_trichotomy (θ₂ - θ_hat) Real.pi with hsp | hpi | hgt
    · have h1_in : t_hat ∈ contactParams α θ₁ :=
        ⟨hmem2.1, touchesSupport_between_arc α h01.le h12.le hsp hmem_hat.2 hmem2.2⟩
      rw [hc1, mem_singleton_iff] at h1_in; linarith
    · exact Set.disjoint_left.mp (disjoint_contactParams_add_pi α hint θ_hat)
        hmem_hat ((show θ₂ = θ_hat + Real.pi by linarith) ▸ hmem2)
    · have hmem_2pi : t_hat ∈ contactParams α (θ_hat + 2 * Real.pi) := by
        rwa [contactParams_add_two_pi]
      have h3_in : t_hat ∈ contactParams α θ₃ :=
        ⟨hmem2.1, touchesSupport_between_arc α h23.le h30.le (by linarith) hmem2.2 hmem_2pi.2⟩
      rw [hc3, mem_singleton_iff] at h3_in; linarith
  let H := convexHull ℝ α.arcImage
  have hconv_touch {ϑ t : ℝ} (hm : t ∈ contactParams α ϑ) : TouchesSupport H ϑ (α.toFun t) :=
    (touchesSupport_convexHull α.isCompact_arcImage α.arcImage_nonempty
      (α.toFun_mem_arcImage t)).mpr hm.2
  have hsep := cyclic_exposure_order α.isCompact_arcImage.convexHull (convex_convexHull ℝ _) hint
    h01 h12 h23 h30 (hconv_touch hmem_hat) (hconv_touch hmem1) (hconv_touch hmem2)
    (hconv_touch hmem3) (α.injOn.ne hmem_hat.1 hmem1.1 (hs2_gt.trans hlt1).ne)
    (α.injOn.ne hmem_hat.1 hmem2.1 hs2_gt.ne)
    (α.injOn.ne hmem_hat.1 hmem3.1 (hs2_gt.trans hlt3).ne)
    (α.injOn.ne hmem1.1 hmem2.1 hlt1.ne') (α.injOn.ne hmem2.1 hmem3.1 hlt3.ne)
  have hsub : α.toFun '' Set.Icc 0 α.len ⊆ H := α.arcImage_def ▸ subset_convexHull ℝ α.arcImage
  rcases le_total s₁ s₃ with h13 | h31
  · exact interleaving_exclusion α.isCompact_arcImage.convexHull (convex_convexHull ℝ _) hint
      α.continuous_toFun.continuousOn α.injOn hsub hmem_hat.1.1 hs2_gt.le hmem2.1.2 hmem1.1.1
      h13 hmem3.1.2 (Set.disjoint_left.mpr fun t htI htJ => by linarith [htI.2, htJ.1]) hsep
  · exact interleaving_exclusion α.isCompact_arcImage.convexHull (convex_convexHull ℝ _) hint
      α.continuous_toFun.continuousOn α.injOn hsub hmem_hat.1.1 hs2_gt.le hmem2.1.2 hmem3.1.1
      h31 hmem1.1.2 (Set.disjoint_left.mpr fun t htI htJ => by linarith [htI.2, htJ.1])
      ((TauCeti.curveSeparates_swap_right _ _ _ _ _).mp hsep)

/-- **Support-Contact Unimodality (`thm:imported-support-contact`,
`\cite[Lemmas~1--3]{wichiramala2019a}`)**:
For every non-collinear `α : SimplePolygonalArc` (`(interior (convexHull ℝ α.arcImage)).Nonempty`):
1. Over any period `[θ₀, θ₀ + 2π]`, `endpointContacts α` is a step function outside finitely many
   directions whose singleton plateau levels are exact parameters of the extreme vertices of
   `convexHull ℝ α.arcImage`.
2. For every `s ∈ [0, α.len]` and `θ₀` exposing `α.toFun s`, the exposure set in `[θ₀ - π, θ₀ + π]`
   is a closed arc `Set.Icc a b` of length `b - a < π`.
3. Choosing `t_hat` as the smallest hull-vertex parameter, there exist `θ_hat : ℝ` with
   `contactParams α θ_hat = {t_hat}` and `θ_peak ∈ [θ_hat, θ_hat + 2π]` such that every one-sided
   endpoint-branch selection `τ : ℝ → ℝ` (`∀ θ, τ θ = leftContactBranch α θ ∨
   τ θ = rightContactBranch α θ`, including `leftContactBranch α` and `rightContactBranch α`) is
   `MonotoneOn` on `[θ_hat, θ_peak]` and `AntitoneOn` on `[θ_peak, θ_hat + 2π]`. -/
theorem support_contact_unimodality (α : SimplePolygonalArc)
    (hint : (interior (convexHull ℝ α.arcImage)).Nonempty) :
    (∀ θ₀ : ℝ, ∃ E : Finset ℝ, (E : Set ℝ) ⊆ Set.Icc θ₀ (θ₀ + 2 * Real.pi) ∧
      ∀ θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi) \ (E : Set ℝ),
        ∃ t_v ∈ α.knots,
          α.toFun t_v ∈ (convexHull ℝ α.arcImage).extremePoints ℝ ∧
          IsOpen {ϑ : ℝ | contactParams α ϑ = {t_v}} ∧
          contactParams α θ = {t_v} ∧ endpointContacts α θ = {t_v} ∧
          leftContactBranch α θ = t_v ∧ rightContactBranch α θ = t_v) ∧
    (∀ s ∈ Set.Icc 0 α.len, ∀ θ₀ : ℝ, TouchesSupport α.arcImage θ₀ (α.toFun s) →
      ∃ a b : ℝ, θ₀ - Real.pi < a ∧ a ≤ θ₀ ∧ θ₀ ≤ b ∧ b < θ₀ + Real.pi ∧ b - a < Real.pi ∧
        {θ ∈ Set.Icc (θ₀ - Real.pi) (θ₀ + Real.pi) |
          TouchesSupport α.arcImage θ (α.toFun s)} = Set.Icc a b) ∧
    (∃ (t_hat θ_hat θ_peak : ℝ),
      t_hat ∈ α.knots ∧
      α.toFun t_hat ∈ (convexHull ℝ α.arcImage).extremePoints ℝ ∧
      (∀ v ∈ (convexHull ℝ α.arcImage).extremePoints ℝ,
        ∀ t_v ∈ Set.Icc 0 α.len, α.toFun t_v = v → t_hat ≤ t_v) ∧
      contactParams α θ_hat = {t_hat} ∧
      θ_peak ∈ Set.Icc θ_hat (θ_hat + 2 * Real.pi) ∧
      ∀ τ : ℝ → ℝ, (∀ θ : ℝ, τ θ = leftContactBranch α θ ∨ τ θ = rightContactBranch α θ) →
        MonotoneOn τ (Set.Icc θ_hat θ_peak) ∧
        AntitoneOn τ (Set.Icc θ_peak (θ_hat + 2 * Real.pi))) := by
  classical
  refine ⟨fun θ₀ => (support_contact_step_structure α θ₀).1,
    fun s hs θ₀ h0 => support_exposure_arc_lt_pi α hint hs h0, ?_⟩
  let H := convexHull ℝ α.arcImage
  let V : Finset ℝ := α.knots.toFinset.filter fun k => α.toFun k ∈ H.extremePoints ℝ
  have hV_mem_iff {k : ℝ} (hk : k ∈ α.knots) : k ∈ V ↔ α.toFun k ∈ H.extremePoints ℝ :=
    Finset.mem_filter.trans (and_iff_right (List.mem_toFinset.mpr hk))
  have hV_of_singleton {ϑ k : ℝ} (hc : contactParams α ϑ = {k}) : k ∈ V := by
    obtain ⟨ks, hks, hcs⟩ := exists_knot_in_contactParams α ϑ
    have hk_eq : k = ks := (mem_singleton_iff.mp (hc ▸ hcs)).symm; subst hk_eq
    exact (hV_mem_iff hks).mpr ((singleton_contactParams_iff_mem_extremePoints α
      (knots_mem_Icc_of_arc α k hks)).mp ⟨ϑ, hc⟩)
  have hV_ne : V.Nonempty := by
    obtain ⟨δ, hδ, k_L, _, _, _, _, _, _, _, _, _, hL, _⟩ := exists_one_sided_plateaus α 0
    exact ⟨k_L, hV_of_singleton (hL (-δ / 2) ⟨by linarith, by linarith⟩)⟩
  let t_hat := V.min' hV_ne; let k_max := V.max' hV_ne
  have ht_hat_knots : t_hat ∈ α.knots :=
    List.mem_toFinset.mp (Finset.mem_of_mem_filter t_hat (Finset.min'_mem V hV_ne))
  have ht_hat_ext : α.toFun t_hat ∈ H.extremePoints ℝ :=
    (Finset.mem_filter.mp (Finset.min'_mem V hV_ne)).2
  have hk_max_ext : α.toFun k_max ∈ H.extremePoints ℝ :=
    (Finset.mem_filter.mp (Finset.max'_mem V hV_ne)).2
  obtain ⟨θ_hat, h_hat⟩ := (singleton_contactParams_iff_mem_extremePoints α
    (knots_mem_Icc_of_arc α t_hat ht_hat_knots)).mpr ht_hat_ext
  obtain ⟨k_max', hk_max'_knots, hk_eq_v, θ_peak, hpeak_Icc, h_peak'⟩ :=
    (support_contact_step_structure α θ_hat).2 (α.toFun k_max) hk_max_ext
  have hk_max_knots : k_max ∈ α.knots :=
    List.mem_toFinset.mp (Finset.mem_of_mem_filter k_max (Finset.max'_mem V hV_ne))
  have h_peak : contactParams α θ_peak = {k_max} :=
    (α.injOn (knots_mem_Icc_of_arc α _ hk_max'_knots)
      (knots_mem_Icc_of_arc α _ hk_max_knots) hk_eq_v) ▸ h_peak'
  have hmin_all : ∀ k : ℝ, (∃ ϑ : ℝ, contactParams α ϑ = {k}) → t_hat ≤ k :=
    fun k ⟨ϑ, hc⟩ => Finset.min'_le V k (hV_of_singleton hc)
  have hmax_all : ∀ k : ℝ, (∃ ϑ : ℝ, contactParams α ϑ = {k}) → k ≤ k_max :=
    fun k ⟨ϑ, hc⟩ => Finset.le_max' V k (hV_of_singleton hc)
  refine ⟨t_hat, θ_hat, θ_peak, ht_hat_knots, ht_hat_ext, fun v hv t_v htv hv_eq => ?_,
    h_hat, hpeak_Icc, fun τ hτ => ?_⟩
  · obtain ⟨ks, hks, hks_eq⟩ := List.mem_map.mp <|
      extremePoints_convexHull_subset (α.convexHull_arcImage_eq_knots ▸ hv)
    have ht_eq : t_v = ks := α.injOn htv (knots_mem_Icc_of_arc α ks hks) (hv_eq.trans hks_eq.symm)
    subst ht_eq; exact Finset.min'_le V t_v ((hV_mem_iff hks).mpr (hv_eq ▸ hv))
  · have hτ_near (z ε : ℝ) (hε : 0 < ε) : ∃ ϑ ∈ Set.Ioo (z - ε) (z + ε),
        contactParams α ϑ = {τ z} := by
      obtain ⟨δ, hδ, k_L, _, k_R, _, _, _, _, _, hL, hR, hcL, hcR⟩ := exists_one_sided_plateaus α z
      let d := min (ε / 2) (δ / 2); have hd : 0 < d := lt_min (half_pos hε) (half_pos hδ)
      rcases hτ z with h_eq | h_eq
      · refine ⟨z - d, ⟨by linarith [min_le_left (ε / 2) (δ / 2)], by linarith⟩, ?_⟩
        rw [h_eq, hL]; exact hcL _ ⟨by linarith [min_le_right (ε / 2) (δ / 2)], by linarith⟩
      · refine ⟨z + d, ⟨by linarith, by linarith [min_le_left (ε / 2) (δ / 2)]⟩, ?_⟩
        rw [h_eq, hR]; exact hcR _ ⟨by linarith, by linarith [min_le_right (ε / 2) (δ / 2)]⟩
    have hτ_bounds (z : ℝ) : t_hat ≤ τ z ∧ τ z ≤ k_max := by
      obtain ⟨ϑ, _, hc⟩ := hτ_near z 1 one_pos; exact ⟨hmin_all _ ⟨ϑ, hc⟩, hmax_all _ ⟨ϑ, hc⟩⟩
    have hτ_of_sing {z k : ℝ} (hc : contactParams α z = {k}) : τ z = k := by
      obtain ⟨_, hL, hR⟩ := branches_eq_of_singleton α hc; rcases hτ z with h | h <;> linarith
    have h_hat_2pi : contactParams α (θ_hat + 2 * Real.pi) = {t_hat} := by
      rwa [contactParams_add_two_pi]
    have h_pair {l x y r : ℝ} (hlx : l < x) (hxy : x < y) (hyr : y < r) :
        ∃ θ₁ θ₂ : ℝ, l < θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < r ∧
          contactParams α θ₁ = {τ x} ∧ contactParams α θ₂ = {τ y} := by
      let ε := min (x - l) (min ((y - x) / 2) (r - y))
      have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
      obtain ⟨θ₁, hθ₁, hc1⟩ := hτ_near x ε hε; obtain ⟨θ₂, hθ₂, hc2⟩ := hτ_near y ε hε
      have h1 : ε ≤ x - l := min_le_left _ _
      have h2 : ε ≤ (y - x) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have h3 : ε ≤ r - y := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨θ₁, θ₂, by linarith [hθ₁.1], by linarith [hθ₁.2, hθ₂.1],
        by linarith [hθ₂.2], hc1, hc2⟩
    constructor <;> intro x hx y hy hxy <;> rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · by_contra! hgt
      have hx_gt : θ_hat < x := lt_of_le_of_ne hx.1 fun heq =>
        by linarith [hτ_of_sing (heq ▸ h_hat), (hτ_bounds y).1]
      have hy_lt : y < θ_peak := lt_of_le_of_ne hy.2 fun heq =>
        by linarith [hτ_of_sing (heq.symm ▸ h_peak), (hτ_bounds x).2]
      have hpeak_lt : θ_peak < θ_hat + 2 * Real.pi := lt_of_le_of_ne hpeak_Icc.2 fun heq => by
        linarith [hτ_of_sing h_peak, hτ_of_sing (heq ▸ h_hat_2pi),
          (hτ_bounds x).2, (hτ_bounds y).1]
      obtain ⟨θ₁, θ₂, h01, h12, h2p, hc1, hc2⟩ := h_pair hx_gt hlt hy_lt
      exact support_contact_no_zigzag α hint h_hat hmin_all h01 h12 h2p hpeak_lt
        hc1 hc2 h_peak ⟨hgt, lt_of_lt_of_le hgt (hτ_bounds x).2⟩
    · exact le_rfl
    · by_contra! hgt
      have hy_lt : y < θ_hat + 2 * Real.pi := lt_of_le_of_ne hy.2 fun heq =>
        by linarith [hτ_of_sing (heq.symm ▸ h_hat_2pi), (hτ_bounds x).1]
      have hx_gt : θ_peak < x := lt_of_le_of_ne hx.1 fun heq =>
        by linarith [hτ_of_sing (heq ▸ h_peak), (hτ_bounds y).2]
      have hpeak_gt : θ_hat < θ_peak := lt_of_le_of_ne hpeak_Icc.1 fun heq => by
        linarith [hτ_of_sing h_peak, hτ_of_sing (heq.symm ▸ h_hat),
          (hτ_bounds y).2, (hτ_bounds x).1]
      obtain ⟨θ₂, θ₃, hp2, h23, h30, hc2, hc3⟩ := h_pair hx_gt hlt hy_lt
      exact support_contact_no_zigzag α hint h_hat hmin_all hpeak_gt hp2 h23 h30
        h_peak hc2 hc3 ⟨lt_of_lt_of_le hgt (hτ_bounds y).2, hgt⟩

end Papers.arxiv_2606_14625
