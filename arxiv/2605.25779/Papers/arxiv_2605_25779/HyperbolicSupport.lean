module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Nasyrov, "Distortion of the triangular
   ratio metric under Moebius transformations", arXiv:2605.25779,
   https://arxiv.org/abs/2605.25779. Original paper copyright (c) 2026 S. Nasyrov, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2605_25779.Defs

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Hyperbolic Metric Principle and Supporting Half-Plane Representation

Formalization of Section 1 of S. Nasyrov, *Distortion of the triangular ratio metric under Moebius
transformations* (`arXiv:2605.25779`): the hyperbolic metric principle for planar domains, the
supporting half-plane representation of the triangular ratio metric on convex planar domains
together with uniqueness of the supporting line at focal-ellipse contact points and the reflection
(angle-bisector) property, and its specialization to the open unit disk. All results are proved
under standard Lean axioms inside `namespace Papers.arxiv_2605_25779`.

## Main declarations

- `Papers.arxiv_2605_25779.theorem_princ`,
  `Papers.arxiv_2605_25779.theorem_princ_simplyConnected`: the hyperbolic metric principle
  (Theorem `\ref{princ}`).
- `Papers.arxiv_2605_25779.contactHalfPlane`: the open half-plane bounded by the supporting line
  normal to `inwardNormalFocalEllipse u v w` at a contact point `w`.
- `Papers.arxiv_2605_25779.halfPlane_tanh_half_eq_triangularRatio`,
  `Papers.arxiv_2605_25779.tanh_half_supportingHalfPlane_le_triangularRatio`: equality between
  $\tanh(\rho_H/2)$ and $s_H$ on open half-planes and monotonicity for supporting half-planes.
- `Papers.arxiv_2605_25779.eq_contactHalfPlane_of_isSupportingHalfPlaneAt`,
  `Papers.arxiv_2605_25779.contactHalfPlane_isSupportingHalfPlaneAt`,
  `Papers.arxiv_2605_25779.existsUnique_supportingHalfPlaneAt_contact`,
  `Papers.arxiv_2605_25779.existsUnique_supportingHalfPlaneAt_maximalFocalEllipse`: existence and
  uniqueness of the supporting half-plane of $D$ and $G$ at a focal-ellipse contact point.
- `Papers.arxiv_2605_25779.triangularRatio_eq_tanh_half_contactHalfPlane`,
  `Papers.arxiv_2605_25779.inwardNormalFocalEllipse_bisects_angle`,
  `Papers.arxiv_2605_25779.same_direction_at_unitDisk_contact`,
  `Papers.arxiv_2605_25779.triangularRatio_convex_eq_sSup_supportingHalfPlane`,
  `Papers.arxiv_2605_25779.theorem_supp`: convex-domain supporting half-plane representation,
  contact equality, and angle-bisector property (Theorem `\ref{supp}`).
- `Papers.arxiv_2605_25779.exists_contact_angle_unitDisk`,
  `Papers.arxiv_2605_25779.tanh_half_supportingHalfPlane_le_triangularRatio_ball`,
  `Papers.arxiv_2605_25779.theorem_supp1`: unit-disk supporting half-plane formula
  (Theorem `\ref{supp1}`).

## Source correspondence

Corresponds to Section 1 (`s-metric_under_moebius_transform_arx1.tex`, lines 94–159,
`arXiv:2605.25779`): Theorems `\label{princ}`, and `\label{supp1}`, including
equation `\eqref{convex}` and parts `(I)` and `(II)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_25779

open Metric Set Topology
open scoped ComplexConjugate RealInnerProductSpace

/-! ### Hyperbolic Metric Principle -/

section HyperbolicPrinciple

/-- Hyperbolic Metric Principle: the hyperbolic distance decreases under domain expansion, and
strictly decreases between distinct points under proper inclusion of hyperbolic domains. -/
theorem theorem_princ {D₁ D₂ : Set ℂ}
    (hD₁ : Complex.IsHyperbolicDomain D₁) (hD₂ : Complex.IsHyperbolicDomain D₂)
    (hsub : D₁ ⊆ D₂) {u v : ℂ} (hu : u ∈ D₁) (hv : v ∈ D₁) :
    Complex.domainHyperbolicDist D₂ u v ≤ Complex.domainHyperbolicDist D₁ u v ∧
      (D₁ ≠ D₂ → u ≠ v →
        Complex.domainHyperbolicDist D₂ u v < Complex.domainHyperbolicDist D₁ u v) :=
  ⟨Complex.domainHyperbolicDist_le_of_subset_domain hD₁ hD₂ hsub u v,
    fun hne huv ↦ Complex.domainHyperbolicDist_lt_of_ssubset hD₁ hD₂
      (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) hu hv huv⟩

/-- Hyperbolic Metric Principle specialized to open simply connected proper planar domains. -/
theorem theorem_princ_simplyConnected {D₁ D₂ : Set ℂ}
    (hD₁o : IsOpen D₁) (hD₁sc : IsSimplyConnected D₁) (hD₁ne : D₁ ≠ Set.univ)
    (hD₂o : IsOpen D₂) (hD₂sc : IsSimplyConnected D₂) (hD₂ne : D₂ ≠ Set.univ)
    (hsub : D₁ ⊆ D₂) {u v : ℂ} (hu : u ∈ D₁) (hv : v ∈ D₁) :
    Complex.domainHyperbolicDist D₂ u v ≤ Complex.domainHyperbolicDist D₁ u v ∧
      (D₁ ≠ D₂ → u ≠ v →
        Complex.domainHyperbolicDist D₂ u v < Complex.domainHyperbolicDist D₁ u v) :=
  theorem_princ
    (Complex.isHyperbolicDomain_of_isSimplyConnected_ne_univ hD₁o hD₁sc hD₁ne)
    (Complex.isHyperbolicDomain_of_isSimplyConnected_ne_univ hD₂o hD₂sc hD₂ne)
    hsub hu hv

end HyperbolicPrinciple

/-! ### Half-Plane Hyperbolic and Triangular Ratio Metrics -/

section HalfPlaneMetric

private theorem inner_eq_re_mul_conj (x y : ℂ) : ⟪x, y⟫ = (x * conj y).re := by
  rw [real_inner_comm, Complex.inner, mul_comm]

private theorem halfPlane_eq_halfSpace {p ν : ℂ} (hν : ν ≠ 0) :
    let e : ℂ := (-‖ν‖⁻¹ : ℝ) • ν
    ‖e‖ = 1 ∧
      (∀ z : ℂ, ⟪p, e⟫ - ⟪z, e⟫ = ‖ν‖⁻¹ * ((z - p) * conj ν).re) ∧
      {z : ℂ | 0 < ((z - p) * conj ν).re} = {z : ℂ | ⟪z, e⟫ < ⟪p, e⟫} := by
  have hν_pos : 0 < ‖ν‖ := norm_pos_iff.mpr hν
  set e : ℂ := (-‖ν‖⁻¹ : ℝ) • ν
  have he_norm : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos hν_pos]
    exact inv_mul_cancel₀ hν_pos.ne'
  have hinner : ∀ z : ℂ, ⟪p, e⟫ - ⟪z, e⟫ = ‖ν‖⁻¹ * ((z - p) * conj ν).re := fun z ↦ by
    have h1 : ⟪p, e⟫ - ⟪z, e⟫ = -⟪z - p, e⟫ := by rw [inner_sub_left]; ring
    rw [h1, ← inner_eq_re_mul_conj (z - p) ν]
    simp only [e, inner_smul_right]
    ring
  refine ⟨he_norm, hinner, ?_⟩
  ext z
  change 0 < ((z - p) * conj ν).re ↔ ⟪z, e⟫ < ⟪p, e⟫
  conv_rhs => rw [← sub_pos, hinner z]
  exact ⟨fun h ↦ mul_pos (inv_pos.mpr hν_pos) h,
    fun h ↦ (mul_pos_iff_of_pos_left (inv_pos.mpr hν_pos)).mp h⟩

/-- On every open half-plane $H = \{z \in \mathbb{C} \mid \mathrm{Re}((z - p)\bar{\nu}) > 0\}$
with $\nu \neq 0$, the pseudo-hyperbolic distance $\tanh(\rho_H(u, v)/2)$ coincides with the
triangular ratio metric $s_H(u, v)$. -/
theorem halfPlane_tanh_half_eq_triangularRatio {p ν : ℂ} (hν : ν ≠ 0) {u v : ℂ}
    (hu : 0 < ((u - p) * conj ν).re) (hv : 0 < ((v - p) * conj ν).re) :
    Real.tanh ((Complex.domainHyperbolicDist
      {z : ℂ | 0 < ((z - p) * conj ν).re} u v).toReal / 2) =
      Metric.triangularRatio {z : ℂ | 0 < ((z - p) * conj ν).re} u v := by
  have hν_pos : 0 < ‖ν‖ := norm_pos_iff.mpr hν
  obtain ⟨he_norm, hinner_e, hset⟩ := halfPlane_eq_halfSpace (p := p) hν
  set e : ℂ := (-‖ν‖⁻¹ : ℝ) • ν
  set c : ℝ := ⟪p, e⟫
  have hu' : ⟪u, e⟫ < c := by
    rw [← sub_pos, hinner_e u]
    exact mul_pos (inv_pos.mpr hν_pos) hu
  have hv' : ⟪v, e⟫ < c := by
    rw [← sub_pos, hinner_e v]
    exact mul_pos (inv_pos.mpr hν_pos) hv
  rw [Complex.tanh_half_domainHyperbolicDist_halfPlane_reflection hν hu hv,
    hset, Metric.triangularRatio_halfSpace he_norm c hu' hv']
  congr 1
  set v' : ℂ := v - ((2 * ((v - p) * conj ν).re / ‖ν‖ ^ 2 : ℝ) : ℂ) * ν
  have hcoef : ((2 * ((v - p) * conj ν).re / ‖ν‖ ^ 2 : ℝ) : ℂ) * ν =
      -((2 * (c - ⟪v, e⟫)) • e) := by
    rw [hinner_e v]
    simp only [e, Complex.real_smul]
    push_cast
    have hνC : (‖ν‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν_pos.ne'
    field_simp [hνC]
  have hdiff : u - v' = (u - v) - (2 * (c - ⟪v, e⟫)) • e := by
    have hv'eq : v' = v + (2 * (c - ⟪v, e⟫)) • e := by simp only [v', hcoef, sub_neg_eq_add]
    rw [hv'eq]
    abel
  have hsq : ‖u - v'‖ ^ 2 = ‖u - v‖ ^ 2 + 4 * (c - ⟪u, e⟫) * (c - ⟪v, e⟫) := by
    rw [hdiff, norm_sub_sq_real, inner_smul_right, norm_smul, he_norm, mul_one,
      Real.norm_eq_abs, sq_abs, inner_sub_left]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- For any supporting half-plane $H$ of an open planar domain $D$ and any $u, v \in D$,
$\tanh(\rho_H(u, v)/2) \le s_D(u, v)$. -/
theorem tanh_half_supportingHalfPlane_le_triangularRatio {D H : Set ℂ}
    (hDo : IsOpen D) (hH : IsSupportingHalfPlane D H) {u v : ℂ} (hu : u ∈ D) (hv : v ∈ D) :
    Real.tanh ((Complex.domainHyperbolicDist H u v).toReal / 2) ≤
      Metric.triangularRatio D u v := by
  have hHo : IsOpen H := hH.isOpen
  rw [isSupportingHalfPlane_def] at hH
  obtain ⟨w, hw⟩ := hH
  rw [isSupportingHalfPlaneAt_def] at hw
  obtain ⟨-, hsub, ν, hν, rfl⟩ := hw
  obtain ⟨he_norm, -, hset⟩ := halfPlane_eq_halfSpace (p := w) hν
  have hbd_H : (frontier {z : ℂ | 0 < ((z - w) * conj ν).re}).Nonempty := by
    rw [hset, Metric.frontier_halfSpace_inner_lt he_norm]
    exact ⟨w, rfl⟩
  rw [halfPlane_tanh_half_eq_triangularRatio hν (hsub hu) (hsub hv)]
  exact Metric.triangularRatio_anti_of_subset hDo hHo hsub hbd_H hu

end HalfPlaneMetric

/-! ### Contact Half-Plane, Uniqueness, and Convex Representation -/

section ContactHalfPlane

/-- The open half-plane at a boundary point $w$ with inward normal given by
`inwardNormalFocalEllipse u v w`. -/
def contactHalfPlane (u v w : ℂ) : Set ℂ :=
  {z : ℂ | 0 < ((z - w) * conj (inwardNormalFocalEllipse u v w)).re}

/-- Definitional unfolding of `contactHalfPlane`. -/
theorem contactHalfPlane_def (u v w : ℂ) :
    contactHalfPlane u v w =
      {z : ℂ | 0 < ((z - w) * conj (inwardNormalFocalEllipse u v w)).re} := by
  unfold contactHalfPlane
  rfl

@[simp]
theorem mem_contactHalfPlane_iff (u v w z : ℂ) :
    z ∈ contactHalfPlane u v w ↔
      0 < ((z - w) * conj (inwardNormalFocalEllipse u v w)).re := by
  rw [contactHalfPlane_def]
  rfl

private theorem exists_norm_add_smul_lt {a h : ℂ} (ha : a ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ‖a + t • h‖ < ‖a‖ + t * (⟪a, h⟫ / ‖a‖ + δ) := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  set c : ℝ := ⟪a, h⟫ / ‖a‖ + δ
  set t₀ : ℝ := min (‖a‖ / (|c| + 1)) (2 * δ * ‖a‖ / (‖h‖ ^ 2 + 1))
  refine ⟨t₀, lt_min (div_pos ha_pos (by positivity)) (div_pos (by positivity) (by positivity)),
    fun t ht_pos ht_lt ↦ ?_⟩
  have hmul1 : t * (|c| + 1) < ‖a‖ :=
    (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le ht_lt (min_le_left _ _))
  have hmul2 : t * (‖h‖ ^ 2 + 1) < 2 * δ * ‖a‖ :=
    (lt_div_iff₀ (by positivity)).mp (lt_of_lt_of_le ht_lt (min_le_right _ _))
  have hrhs_pos : 0 < ‖a‖ + t * c := by nlinarith [neg_le_abs c]
  have hnorm_sq : ‖a + t • h‖ ^ 2 = ‖a‖ ^ 2 + 2 * t * ⟪a, h⟫ + t ^ 2 * ‖h‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
    ring
  have hc_mul : ‖a‖ * c = ⟪a, h⟫ + δ * ‖a‖ := by
    simp only [c]
    field_simp [ha_pos.ne']
  have hrhs_sq : (‖a‖ + t * c) ^ 2 =
      ‖a‖ ^ 2 + 2 * t * ⟪a, h⟫ + 2 * t * δ * ‖a‖ + t ^ 2 * c ^ 2 := by
    calc (‖a‖ + t * c) ^ 2 = ‖a‖ ^ 2 + 2 * t * (‖a‖ * c) + t ^ 2 * c ^ 2 := by ring
      _ = ‖a‖ ^ 2 + 2 * t * (⟪a, h⟫ + δ * ‖a‖) + t ^ 2 * c ^ 2 := by rw [hc_mul]
      _ = ‖a‖ ^ 2 + 2 * t * ⟪a, h⟫ + 2 * t * δ * ‖a‖ + t ^ 2 * c ^ 2 := by ring
  have hsq_lt : ‖a + t • h‖ ^ 2 < (‖a‖ + t * c) ^ 2 := by
    rw [hnorm_sq, hrhs_sq]
    nlinarith [sq_nonneg (t * c)]
  nlinarith [norm_nonneg (a + t • h)]

private theorem inner_inwardNormal_eq_neg_sum {u v w h : ℂ} :
    ⟪h, inwardNormalFocalEllipse u v w⟫ =
      -(⟪w - u, h⟫ / ‖w - u‖ + ⟪w - v, h⟫ / ‖w - v‖) := by
  rw [inwardNormalFocalEllipse_def, inner_add_right]
  have h1 : (u - w) / (‖u - w‖ : ℂ) = (-‖w - u‖⁻¹ : ℝ) • (w - u) := by
    rw [norm_sub_rev u w, Complex.real_smul]; push_cast; ring
  have h2 : (v - w) / (‖v - w‖ : ℂ) = (-‖w - v‖⁻¹ : ℝ) • (w - v) := by
    rw [norm_sub_rev v w, Complex.real_smul]; push_cast; ring
  rw [h1, h2, inner_smul_right, inner_smul_right, real_inner_comm h (w - u),
    real_inner_comm h (w - v)]
  ring

private theorem inwardNormal_inner_formulas {D : Set ℂ} (hDo : IsOpen D) (hDc : Convex ℝ D)
    {u v w : ℂ} (hu : u ∈ D) (hv : v ∈ D) (hw : w ∈ frontier D) :
    let ν₀ := inwardNormalFocalEllipse u v w
    let e₁ := (u - w) / (‖u - w‖ : ℂ)
    let e₂ := (v - w) / (‖v - w‖ : ℂ)
    0 < ‖u - w‖ ∧ 0 < ‖v - w‖ ∧ 0 < ‖ν₀‖ ∧ ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧
      0 < 1 + ⟪e₁, e₂⟫ ∧ ‖ν₀‖ ^ 2 = 2 * (1 + ⟪e₁, e₂⟫) ∧
      ⟪ν₀, u - w⟫ = ‖u - w‖ * (1 + ⟪e₁, e₂⟫) ∧
      ⟪ν₀, v - w⟫ = ‖v - w‖ * (1 + ⟪e₁, e₂⟫) := by
  have hw_not_D : w ∉ D := fun h ↦ hw.2 (hDo.interior_eq.symm ▸ h)
  have huw_pos : 0 < ‖u - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hw_not_D (h ▸ hu))
  have hvw_pos : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hw_not_D (h ▸ hv))
  set ν₀ : ℂ := inwardNormalFocalEllipse u v w
  have hν₀_pos : 0 < ‖ν₀‖ := norm_pos_iff.mpr (inwardNormalFocalEllipse_ne_zero hDo hDc hu hv hw)
  set e₁ : ℂ := (u - w) / (‖u - w‖ : ℂ)
  set e₂ : ℂ := (v - w) / (‖v - w‖ : ℂ)
  have he₁_norm : ‖e₁‖ = 1 := by
    simp only [e₁, norm_div, Complex.norm_real, Real.norm_of_nonneg huw_pos.le]
    exact div_self huw_pos.ne'
  have he₂_norm : ‖e₂‖ = 1 := by
    simp only [e₂, norm_div, Complex.norm_real, Real.norm_of_nonneg hvw_pos.le]
    exact div_self hvw_pos.ne'
  have hν₀_sum : ν₀ = e₁ + e₂ := inwardNormalFocalEllipse_def u v w
  have huw_smul : u - w = ‖u - w‖ • e₁ := by
    rw [Complex.real_smul]
    exact (mul_div_cancel₀ (u - w) (Complex.ofReal_ne_zero.mpr huw_pos.ne')).symm
  have hvw_smul : v - w = ‖v - w‖ • e₂ := by
    rw [Complex.real_smul]
    exact (mul_div_cancel₀ (v - w) (Complex.ofReal_ne_zero.mpr hvw_pos.ne')).symm
  have hν₀_sq : ‖ν₀‖ ^ 2 = 2 * (1 + ⟪e₁, e₂⟫) := by
    rw [hν₀_sum, norm_add_sq_real, he₁_norm, he₂_norm]
    ring
  have hpos_add : 0 < 1 + ⟪e₁, e₂⟫ := by nlinarith [sq_pos_of_pos hν₀_pos]
  have hinner1 : ⟪ν₀, u - w⟫ = ‖u - w‖ * (1 + ⟪e₁, e₂⟫) := by
    conv_lhs => rw [huw_smul]
    rw [inner_smul_right, hν₀_sum, inner_add_left, real_inner_self_eq_norm_sq, he₁_norm,
      real_inner_comm e₂ e₁]
    ring
  have hinner2 : ⟪ν₀, v - w⟫ = ‖v - w‖ * (1 + ⟪e₁, e₂⟫) := by
    conv_lhs => rw [hvw_smul]
    rw [inner_smul_right, hν₀_sum, inner_add_left, real_inner_self_eq_norm_sq, he₂_norm]
    ring
  exact ⟨huw_pos, hvw_pos, hν₀_pos, he₁_norm, he₂_norm, hpos_add, hν₀_sq, hinner1, hinner2⟩

private theorem exists_pos_smul_inwardNormal_of_maximalFocalEllipse {D : Set ℂ}
    (hDo : IsOpen D) (hDc : Convex ℝ D) (hbd : (frontier D).Nonempty)
    {u v w ν : ℂ} (hu : u ∈ D) (hv : v ∈ D)
    (hw : IsFocalEllipseContact D u v w)
    (hsub : maximalFocalEllipse D u v ⊆ {z : ℂ | 0 < ((z - w) * conj ν).re}) :
    ∃ c : ℝ, 0 < c ∧ ν = c • inwardNormalFocalEllipse u v w := by
  obtain ⟨hw_fr, hw_eq⟩ := (isFocalEllipseContact_iff hDo hDc hbd hu hv).mp hw
  have hw_not_D : w ∉ D := fun h ↦ hw_fr.2 (hDo.interior_eq.symm ▸ h)
  have hwu_ne : w - u ≠ 0 := sub_ne_zero.mpr fun h ↦ hw_not_D (h.symm ▸ hu)
  have hwv_ne : w - v ≠ 0 := sub_ne_zero.mpr fun h ↦ hw_not_D (h.symm ▸ hv)
  set ν₀ : ℂ := inwardNormalFocalEllipse u v w
  have hν₀_pos : 0 < ‖ν₀‖ :=
    norm_pos_iff.mpr (inwardNormalFocalEllipse_ne_zero hDo hDc hu hv hw_fr)
  have hdir : ∀ h : ℂ, 0 < ⟪h, ν₀⟫ → 0 < ⟪h, ν⟫ := by
    intro h hh
    set δ : ℝ := ⟪h, ν₀⟫ / 4
    obtain ⟨t₁, ht₁_pos, ht₁⟩ := exists_norm_add_smul_lt (h := h) hwu_ne (by positivity : 0 < δ)
    obtain ⟨t₂, ht₂_pos, ht₂⟩ := exists_norm_add_smul_lt (h := h) hwv_ne (by positivity : 0 < δ)
    set t : ℝ := min t₁ t₂ / 2
    have ht_pos : 0 < t := by positivity
    have hmin_pos : 0 < min t₁ t₂ := lt_min ht₁_pos ht₂_pos
    have ht_lt1 : t < t₁ := by dsimp only [t]; linarith [min_le_left t₁ t₂]
    have ht_lt2 : t < t₂ := by dsimp only [t]; linarith [min_le_right t₁ t₂]
    have hmem_ell : w + t • h ∈ maximalFocalEllipse D u v := by
      rw [mem_maximalFocalEllipse_iff]
      have h1 := ht₁ t ht_pos ht_lt1
      have h2 := ht₂ t ht_pos ht_lt2
      rw [show w + t • h - u = (w - u) + t • h by abel,
        show w + t • h - v = (w - v) + t • h by abel]
      have hsum_dir : ⟪w - u, h⟫ / ‖w - u‖ + ⟪w - v, h⟫ / ‖w - v‖ = -⟪h, ν₀⟫ := by
        linarith [inner_inwardNormal_eq_neg_sum (u := u) (v := v) (w := w) (h := h)]
      have hw_eq' : ‖w - u‖ + ‖w - v‖ = focalRadius D u v := by rwa [norm_sub_rev w u]
      have hcomb : (‖w - u‖ + t * (⟪w - u, h⟫ / ‖w - u‖ + δ)) +
          (‖w - v‖ + t * (⟪w - v, h⟫ / ‖w - v‖ + δ)) =
          focalRadius D u v - t * (⟪h, ν₀⟫ / 2) := by
        calc (‖w - u‖ + t * (⟪w - u, h⟫ / ‖w - u‖ + δ)) +
              (‖w - v‖ + t * (⟪w - v, h⟫ / ‖w - v‖ + δ))
            = (‖w - u‖ + ‖w - v‖) +
                t * ((⟪w - u, h⟫ / ‖w - u‖ + ⟪w - v, h⟫ / ‖w - v‖) + 2 * δ) := by ring
          _ = focalRadius D u v + t * (-⟪h, ν₀⟫ + 2 * (⟪h, ν₀⟫ / 4)) := by
              rw [hw_eq', hsum_dir]
          _ = focalRadius D u v - t * (⟪h, ν₀⟫ / 2) := by ring
      nlinarith
    have hmem_H : 0 < ((w + t • h - w) * conj ν).re := hsub hmem_ell
    have hpos_prod : 0 < t * ⟪h, ν⟫ := by
      rwa [add_sub_cancel_left, Complex.real_smul, mul_assoc, Complex.re_ofReal_mul,
        ← inner_eq_re_mul_conj] at hmem_H
    exact (mul_pos_iff_of_pos_left ht_pos).mp hpos_prod
  have hre_pos : 0 < ⟪ν₀, ν⟫ := hdir ν₀ (by rw [real_inner_self_eq_norm_sq]; positivity)
  have hI_orth : ⟪Complex.I * ν₀, ν₀⟫ = 0 := by
    rw [inner_eq_re_mul_conj, mul_assoc, Complex.mul_conj', Complex.mul_re, Complex.I_re,
      Complex.I_im, ← Complex.ofReal_pow, Complex.ofReal_im]
    ring
  have him_zero : ⟪Complex.I * ν₀, ν⟫ = 0 := by
    by_contra hne
    set ε : ℝ := |⟪Complex.I * ν₀, ν⟫| / (2 * ⟪ν₀, ν⟫)
    have hε_pos : 0 < ε := div_pos (abs_pos.mpr hne) (by linarith)
    have hε_mul : ε * ⟪ν₀, ν⟫ = |⟪Complex.I * ν₀, ν⟫| / 2 := by
      simp only [ε]; field_simp [hre_pos.ne']
    have hpos_plus : 0 < ⟪ε • ν₀ + Complex.I * ν₀, ν⟫ := hdir _ (by
      rw [inner_add_left, inner_smul_left, hI_orth, add_zero, real_inner_self_eq_norm_sq,
        conj_trivial]
      positivity)
    have hpos_minus : 0 < ⟪ε • ν₀ - Complex.I * ν₀, ν⟫ := hdir _ (by
      rw [inner_sub_left, inner_smul_left, hI_orth, sub_zero, real_inner_self_eq_norm_sq,
        conj_trivial]
      positivity)
    rw [inner_add_left, inner_smul_left, conj_trivial, hε_mul] at hpos_plus
    rw [inner_sub_left, inner_smul_left, conj_trivial, hε_mul] at hpos_minus
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_of_neg hlt] at hpos_plus; linarith
    · rw [abs_of_pos hgt] at hpos_minus; linarith
  have hprod_eq : ν * conj ν₀ = (⟪ν₀, ν⟫ : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, real_inner_comm, inner_eq_re_mul_conj]
    · have h1 : (ν * conj ν₀).im = ⟪Complex.I * ν₀, ν⟫ := by
        rw [inner_eq_re_mul_conj]
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.conj_re, Complex.conj_im]
        ring
      simp [h1, him_zero]
  refine ⟨⟪ν₀, ν⟫ / ‖ν₀‖ ^ 2, div_pos hre_pos (sq_pos_of_pos hν₀_pos), ?_⟩
  have hmul : ν * ((‖ν₀‖ : ℂ) ^ 2) = (⟪ν₀, ν⟫ : ℂ) * ν₀ := by
    calc ν * ((‖ν₀‖ : ℂ) ^ 2) = ν * (conj ν₀ * ν₀) := by rw [Complex.conj_mul']
      _ = (ν * conj ν₀) * ν₀ := by ring
      _ = (⟪ν₀, ν⟫ : ℂ) * ν₀ := by rw [hprod_eq]
  have hsqC : ((‖ν₀‖ : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hν₀_pos.ne')
  rw [Complex.real_smul]
  push_cast
  calc ν = ν * ((‖ν₀‖ : ℂ) ^ 2) / ((‖ν₀‖ : ℂ) ^ 2) := (mul_div_cancel_right₀ ν hsqC).symm
    _ = (⟪ν₀, ν⟫ : ℂ) * ν₀ / ((‖ν₀‖ : ℂ) ^ 2) := by rw [hmul]
    _ = (⟪ν₀, ν⟫ : ℂ) / (‖ν₀‖ : ℂ) ^ 2 * ν₀ := by ring

private theorem exists_pos_smul_inwardNormal {D : Set ℂ}
    (hDo : IsOpen D) (hDc : Convex ℝ D) (hbd : (frontier D).Nonempty)
    {u v w ν : ℂ} (hu : u ∈ D) (hv : v ∈ D)
    (hw : IsFocalEllipseContact D u v w)
    (hsub : D ⊆ {z : ℂ | 0 < ((z - w) * conj ν).re}) :
    ∃ c : ℝ, 0 < c ∧ ν = c • inwardNormalFocalEllipse u v w :=
  exists_pos_smul_inwardNormal_of_maximalFocalEllipse hDo hDc hbd hu hv hw
    (fun _ hz ↦ hsub (maximalFocalEllipse_subset hDo hDc hbd hu hv hz))

/-- Any supporting half-plane of an open convex planar domain $D$ at a focal-ellipse contact point
$w$ must coincide with `contactHalfPlane u v w`. -/
theorem eq_contactHalfPlane_of_isSupportingHalfPlaneAt {D H : Set ℂ}
    (hDo : IsOpen D) (hDc : Convex ℝ D) (hbd : (frontier D).Nonempty)
    {u v w : ℂ} (hu : u ∈ D) (hv : v ∈ D)
    (hw : IsFocalEllipseContact D u v w) (hH : IsSupportingHalfPlaneAt D H w) :
    H = contactHalfPlane u v w := by
  rw [isSupportingHalfPlaneAt_def] at hH
  obtain ⟨-, hsub, ν, -, rfl⟩ := hH
  obtain ⟨c, hc_pos, hν_eq⟩ := exists_pos_smul_inwardNormal hDo hDc hbd hu hv hw hsub
  rw [contactHalfPlane_def]
  ext z
  change 0 < ((z - w) * conj ν).re ↔
    0 < ((z - w) * conj (inwardNormalFocalEllipse u v w)).re
  have hval : ((z - w) * conj ν).re =
      c * ((z - w) * conj (inwardNormalFocalEllipse u v w)).re := by
    rw [hν_eq, Complex.real_smul, map_mul, Complex.conj_ofReal]
    rw [show (z - w) * ((c : ℂ) * conj (inwardNormalFocalEllipse u v w)) =
        (c : ℂ) * ((z - w) * conj (inwardNormalFocalEllipse u v w)) by ring]
    simp
  rw [hval]
  exact ⟨fun h ↦ (mul_pos_iff_of_pos_left hc_pos).mp h, fun h ↦ mul_pos hc_pos h⟩

/-- The contact half-plane `contactHalfPlane u v w` is a supporting half-plane of an open convex
planar domain $D$ at every focal-ellipse contact point $w$. -/
theorem contactHalfPlane_isSupportingHalfPlaneAt {D : Set ℂ}
    (hDo : IsOpen D) (hDc : Convex ℝ D) (hbd : (frontier D).Nonempty)
    {u v w : ℂ} (hu : u ∈ D) (hv : v ∈ D)
    (hw : IsFocalEllipseContact D u v w) :
    IsSupportingHalfPlaneAt D (contactHalfPlane u v w) w := by
  obtain ⟨hw_fr, -⟩ := (isFocalEllipseContact_iff hDo hDc hbd hu hv).mp hw
  have hw_not_D : w ∉ D := fun h ↦ hw_fr.2 (hDo.interior_eq.symm ▸ h)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hDc hDo hw_not_D
  set ν : ℂ := ((-f 1 : ℝ) : ℂ) + ((-f Complex.I : ℝ) : ℂ) * Complex.I
  have hf_repr : ∀ z : ℂ, ((z - w) * conj ν).re = f w - f z := fun z ↦ by
    have hzw : z - w = (z - w).re • (1 : ℂ) + (z - w).im • Complex.I := by
      simpa [Complex.real_smul] using (Complex.re_add_im (z - w)).symm
    have hfz : f (z - w) = (z - w).re * f 1 + (z - w).im * f Complex.I := by
      conv_lhs => rw [hzw]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hre : ((z - w) * conj ν).re = -((z - w).re * f 1 + (z - w).im * f Complex.I) := by
      simp only [ν, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre, ← hfz, map_sub]
    ring
  have hν_ne : ν ≠ 0 := by
    intro hzero
    have h2 := hf_repr u
    rw [hzero, map_zero, mul_zero, Complex.zero_re] at h2
    linarith [hf u hu]
  set H : Set ℂ := {z : ℂ | 0 < ((z - w) * conj ν).re}
  have hH_supp : IsSupportingHalfPlaneAt D H w := by
    rw [isSupportingHalfPlaneAt_def]
    refine ⟨hw_fr, fun z hz ↦ ?_, ν, hν_ne, rfl⟩
    change 0 < ((z - w) * conj ν).re
    rw [hf_repr z]
    linarith [hf z hz]
  rwa [← eq_contactHalfPlane_of_isSupportingHalfPlaneAt hDo hDc hbd hu hv hw hH_supp]

/-- At every focal-ellipse contact point $w$ of an open convex planar domain $D$, there is a unique
supporting half-plane of $D$ at $w$, namely `contactHalfPlane u v w`. -/
theorem existsUnique_supportingHalfPlaneAt_contact {D : Set ℂ}
    (hDo : IsOpen D) (hDc : Convex ℝ D) (hbd : (frontier D).Nonempty)
    {u v w : ℂ} (hu : u ∈ D) (hv : v ∈ D)
    (hw : IsFocalEllipseContact D u v w) :
    ∃! H : Set ℂ, IsSupportingHalfPlaneAt D H w :=
  ⟨contactHalfPlane u v w, contactHalfPlane_isSupportingHalfPlaneAt hDo hDc hbd hu hv hw,
    fun _ hH ↦ eq_contactHalfPlane_of_isSupportingHalfPlaneAt hDo hDc hbd hu hv hw hH⟩

private theorem eq_contactHalfPlane_of_isSupportingHalfPlaneAt_maximalFocalEllipse {D H : Set ℂ}
    (hDo : IsOpen D) (hDc : Convex ℝ D) (hbd : (frontier D).Nonempty)
    {u v w : ℂ} (hu : u ∈ D) (hv : v ∈ D)
    (hw : IsFocalEllipseContact D u v w)
    (hH : IsSupportingHalfPlaneAt (maximalFocalEllipse D u v) H w) :
    H = contactHalfPlane u v w := by
  rw [isSupportingHalfPlaneAt_def] at hH
  obtain ⟨-, hsub, ν, -, rfl⟩ := hH
  obtain ⟨c, hc_pos, hν_eq⟩ :=
    exists_pos_smul_inwardNormal_of_maximalFocalEllipse hDo hDc hbd hu hv hw hsub
  rw [contactHalfPlane_def]
  ext z
  change 0 < ((z - w) * conj ν).re ↔
    0 < ((z - w) * conj (inwardNormalFocalEllipse u v w)).re
  have hval : ((z - w) * conj ν).re =
      c * ((z - w) * conj (inwardNormalFocalEllipse u v w)).re := by
    rw [hν_eq, Complex.real_smul, map_mul, Complex.conj_ofReal]
    rw [show (z - w) * ((c : ℂ) * conj (inwardNormalFocalEllipse u v w)) =
        (c : ℂ) * ((z - w) * conj (inwardNormalFocalEllipse u v w)) by ring]
    simp
  rw [hval]
  exact ⟨fun h ↦ (mul_pos_iff_of_pos_left hc_pos).mp h, fun h ↦ mul_pos hc_pos h⟩

private theorem contactHalfPlane_isSupportingHalfPlaneAt_maximalFocalEllipse {D : Set ℂ}
    (hDo : IsOpen D) (hDc : Convex ℝ D) (hbd : (frontier D).Nonempty)
    {u v w : ℂ} (hu : u ∈ D) (hv : v ∈ D)
    (hw : IsFocalEllipseContact D u v w) :
    IsSupportingHalfPlaneAt (maximalFocalEllipse D u v) (contactHalfPlane u v w) w := by
  have hHD := contactHalfPlane_isSupportingHalfPlaneAt hDo hDc hbd hu hv hw
  rw [isSupportingHalfPlaneAt_def] at hHD ⊢
  obtain ⟨-, hsubD, ν, hν_ne, hHeq⟩ := hHD
  rw [isFocalEllipseContact_def] at hw
  exact ⟨hw.1, (maximalFocalEllipse_subset hDo hDc hbd hu hv).trans hsubD, ν, hν_ne, hHeq⟩

/-- At every focal-ellipse contact point $w$, the maximal focal ellipse $G$ has a unique supporting
half-plane at $w$, namely `contactHalfPlane u v w`. -/
theorem existsUnique_supportingHalfPlaneAt_maximalFocalEllipse {D : Set ℂ}
    (hDo : IsOpen D) (hDc : Convex ℝ D) (hbd : (frontier D).Nonempty)
    {u v w : ℂ} (hu : u ∈ D) (hv : v ∈ D)
    (hw : IsFocalEllipseContact D u v w) :
    ∃! H : Set ℂ, IsSupportingHalfPlaneAt (maximalFocalEllipse D u v) H w :=
  ⟨contactHalfPlane u v w,
    contactHalfPlane_isSupportingHalfPlaneAt_maximalFocalEllipse hDo hDc hbd hu hv hw,
    fun _ hH ↦ eq_contactHalfPlane_of_isSupportingHalfPlaneAt_maximalFocalEllipse
      hDo hDc hbd hu hv hw hH⟩

/-- At any focal-ellipse contact point $w$ of an open convex planar domain $D$ and the supporting
half-plane $H$ of $D$ at $w$, the triangular ratio distance $s_D(u, v)$ equals
$\tanh(\rho_H(u, v)/2)$. -/
theorem triangularRatio_eq_tanh_half_contactHalfPlane {D H : Set ℂ}
    (hDo : IsOpen D) (hDc : Convex ℝ D) (hbd : (frontier D).Nonempty)
    {u v w : ℂ} (hu : u ∈ D) (hv : v ∈ D)
    (hw : IsFocalEllipseContact D u v w) (hH : IsSupportingHalfPlaneAt D H w) :
    Metric.triangularRatio D u v =
      Real.tanh ((Complex.domainHyperbolicDist H u v).toReal / 2) := by
  obtain ⟨hw_fr, hw_eq⟩ := (isFocalEllipseContact_iff hDo hDc hbd hu hv).mp hw
  have hHeq : H = contactHalfPlane u v w :=
    eq_contactHalfPlane_of_isSupportingHalfPlaneAt hDo hDc hbd hu hv hw hH
  have hsub : D ⊆ H := hH.subset
  rw [hHeq, contactHalfPlane_def] at hsub ⊢
  obtain ⟨huw_pos, hvw_pos, hν₀_pos, he₁_norm, -, hpos_add, hν₀_sq, -, hinner2⟩ :=
    inwardNormal_inner_formulas hDo hDc hu hv hw_fr
  set ν₀ : ℂ := inwardNormalFocalEllipse u v w
  set e₁ : ℂ := (u - w) / (‖u - w‖ : ℂ)
  set e₂ : ℂ := (v - w) / (‖v - w‖ : ℂ)
  have hν₀_ne : ν₀ ≠ 0 := norm_pos_iff.mp hν₀_pos
  have hν₀_sum : ν₀ = e₁ + e₂ := inwardNormalFocalEllipse_def u v w
  rw [Complex.tanh_half_domainHyperbolicDist_halfPlane_reflection hν₀_ne (hsub hu) (hsub hv),
    Metric.triangularRatio_def, dist_eq_norm]
  have hfr_eq : sInf ((fun z : ℂ ↦ dist u z + dist z v) '' frontier D) =
      focalRadius D u v := by
    rw [focalRadius_def]; simp only [dist_eq_norm]
  rw [hfr_eq, ← hw_eq]
  congr 1
  have hre_v : ((v - w) * conj ν₀).re = ‖v - w‖ * (1 + ⟪e₁, e₂⟫) := by
    rw [← inner_eq_re_mul_conj, real_inner_comm]
    exact hinner2
  have hcoef : 2 * ((v - w) * conj ν₀).re / ‖ν₀‖ ^ 2 = ‖v - w‖ := by
    rw [hre_v, hν₀_sq]; field_simp [hpos_add.ne']
  rw [hcoef]
  have huw_mul : u - w = (‖u - w‖ : ℂ) * e₁ :=
    (mul_div_cancel₀ (u - w) (Complex.ofReal_ne_zero.mpr huw_pos.ne')).symm
  have hvw_mul : v - w = (‖v - w‖ : ℂ) * e₂ :=
    (mul_div_cancel₀ (v - w) (Complex.ofReal_ne_zero.mpr hvw_pos.ne')).symm
  have halg : u - (v - (‖v - w‖ : ℂ) * ν₀) = ((‖u - w‖ + ‖w - v‖ : ℝ) : ℂ) * e₁ := by
    calc u - (v - (‖v - w‖ : ℂ) * ν₀)
        = (u - w) - (v - w) + (‖v - w‖ : ℂ) * (e₁ + e₂) := by rw [hν₀_sum]; ring
      _ = (‖u - w‖ : ℂ) * e₁ - (‖v - w‖ : ℂ) * e₂ + (‖v - w‖ : ℂ) * (e₁ + e₂) := by
            rw [← huw_mul, ← hvw_mul]
      _ = ((‖u - w‖ + ‖w - v‖ : ℝ) : ℂ) * e₁ := by
            rw [norm_sub_rev w v]; push_cast; ring
  rw [halg, norm_mul, he₁_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Optical (reflection) property of the focal ellipse: the inward normal
`inwardNormalFocalEllipse u v w` is the interior bisector of the angle between $u - w$ and $v - w$
(each angle equals half of $\angle(u - w, v - w)$) and forms strictly acute angles with both focal
rays. -/
theorem inwardNormalFocalEllipse_bisects_angle {D : Set ℂ}
    (hDo : IsOpen D) (hDc : Convex ℝ D)
    {u v w : ℂ} (hu : u ∈ D) (hv : v ∈ D) (hw : w ∈ frontier D) :
    InnerProductGeometry.angle (inwardNormalFocalEllipse u v w) (u - w) =
      InnerProductGeometry.angle (u - w) (v - w) / 2 ∧
    InnerProductGeometry.angle (inwardNormalFocalEllipse u v w) (v - w) =
      InnerProductGeometry.angle (u - w) (v - w) / 2 ∧
    0 < ⟪inwardNormalFocalEllipse u v w, u - w⟫ ∧
    0 < ⟪inwardNormalFocalEllipse u v w, v - w⟫ := by
  obtain ⟨huw_pos, hvw_pos, hν₀_pos, -, -, hpos_add, hν₀_sq, hinner1, hinner2⟩ :=
    inwardNormal_inner_formulas hDo hDc hu hv hw
  set ν₀ : ℂ := inwardNormalFocalEllipse u v w
  set e₁ : ℂ := (u - w) / (‖u - w‖ : ℂ)
  set e₂ : ℂ := (v - w) / (‖v - w‖ : ℂ)
  set θ : ℝ := InnerProductGeometry.angle (u - w) (v - w)
  have hθ_nonneg : 0 ≤ θ := InnerProductGeometry.angle_nonneg _ _
  have hθ_le_pi : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
  have hhalf_mem : θ / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have hcos_θ : Real.cos θ = ⟪e₁, e₂⟫ := by
    have huw_smul : u - w = ‖u - w‖ • e₁ := by
      rw [Complex.real_smul]
      exact (mul_div_cancel₀ (u - w) (Complex.ofReal_ne_zero.mpr huw_pos.ne')).symm
    have hvw_smul : v - w = ‖v - w‖ • e₂ := by
      rw [Complex.real_smul]
      exact (mul_div_cancel₀ (v - w) (Complex.ofReal_ne_zero.mpr hvw_pos.ne')).symm
    have hinner_uv : ⟪u - w, v - w⟫ = ‖u - w‖ * ‖v - w‖ * ⟪e₁, e₂⟫ := by
      conv_lhs => rw [huw_smul, hvw_smul]
      rw [inner_smul_left, inner_smul_right, conj_trivial]
      ring
    rw [InnerProductGeometry.cos_angle, hinner_uv]
    field_simp [huw_pos.ne', hvw_pos.ne']
  have hcos_half_nonneg : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hcos_half_sq : Real.cos (θ / 2) ^ 2 = (1 + ⟪e₁, e₂⟫) / 2 := by
    have h2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      simpa [show (2 : ℝ) * (θ / 2) = θ by ring] using Real.cos_two_mul (θ / 2)
    linarith [hcos_θ]
  have hcos_val : (1 + ⟪e₁, e₂⟫) / ‖ν₀‖ = Real.cos (θ / 2) := by
    have hsq : ((1 + ⟪e₁, e₂⟫) / ‖ν₀‖) ^ 2 = Real.cos (θ / 2) ^ 2 := by
      rw [div_pow, hν₀_sq, hcos_half_sq]
      field_simp [hpos_add.ne']
    have hlhs_nonneg : 0 ≤ (1 + ⟪e₁, e₂⟫) / ‖ν₀‖ := by positivity
    nlinarith
  have hangle1 : InnerProductGeometry.angle ν₀ (u - w) = θ / 2 := by
    apply Real.injOn_cos
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hhalf_mem
    rw [InnerProductGeometry.cos_angle, hinner1, ← hcos_val]
    field_simp [hν₀_pos.ne', huw_pos.ne']
  have hangle2 : InnerProductGeometry.angle ν₀ (v - w) = θ / 2 := by
    apply Real.injOn_cos
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hhalf_mem
    rw [InnerProductGeometry.cos_angle, hinner2, ← hcos_val]
    field_simp [hν₀_pos.ne', hvw_pos.ne']
  exact ⟨hangle1, hangle2, by rw [hinner1]; positivity, by rw [hinner2]; positivity⟩

/-- At a unit-disk contact point $e^{i\psi}$ of the maximal focal ellipse with foci $u, v$,
the complex numbers $1 - e^{-i\psi} u$ and $1 - e^{i\psi}\bar{v}$ are positive real multiples of
each other, and their norms add up to the focal radius. -/
theorem same_direction_at_unitDisk_contact {u v : ℂ} {ψ : ℝ}
    (hu : u ∈ ball (0 : ℂ) 1) (hv : v ∈ ball (0 : ℂ) 1)
    (hw : IsFocalEllipseContact (ball (0 : ℂ) 1) u v (Complex.exp (Complex.I * ψ))) :
    (∃ t : ℝ, 0 < t ∧
      1 - Complex.exp (-Complex.I * ψ) * u =
        (t : ℂ) * (1 - Complex.exp (Complex.I * ψ) * conj v)) ∧
    ‖(1 - Complex.exp (-Complex.I * ψ) * u) +
        (1 - Complex.exp (Complex.I * ψ) * conj v)‖ =
      ‖1 - Complex.exp (-Complex.I * ψ) * u‖ +
        ‖1 - Complex.exp (Complex.I * ψ) * conj v‖ ∧
    ‖1 - Complex.exp (-Complex.I * ψ) * u‖ +
        ‖1 - Complex.exp (Complex.I * ψ) * conj v‖ =
      focalRadius (ball (0 : ℂ) 1) u v := by
  have hbd : (frontier (ball (0 : ℂ) 1)).Nonempty :=
    ⟨1, by rw [frontier_ball 0 one_ne_zero]; simp⟩
  set w : ℂ := Complex.exp (Complex.I * ψ)
  have hmul_exp : Complex.exp (-Complex.I * ψ) * w = 1 := by
    simp only [w, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hconj_exp : conj (Complex.exp (-Complex.I * ψ)) = w := by
    simp only [w, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      neg_neg]
  have hnorm_exp : ‖Complex.exp (-Complex.I * ψ)‖ = 1 := by
    rw [show -Complex.I * (ψ : ℂ) = ((-ψ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-ψ)
  have hsub_H : ball (0 : ℂ) 1 ⊆ {z : ℂ | 0 < ((z - w) * conj (-w)).re} := by
    intro z hz
    have hmem := (mem_supportingHalfPlane_iff ψ z).mp (ball_subset_supportingHalfPlane ψ hz)
    have hconj_w : conj w = Complex.exp (-Complex.I * ψ) := by
      simp only [w, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    have hid : (z - w) * conj (-w) = 1 - Complex.exp (-Complex.I * ψ) * z := by
      rw [map_neg, hconj_w]
      calc (z - w) * -Complex.exp (-Complex.I * ψ)
          = Complex.exp (-Complex.I * ψ) * w - Complex.exp (-Complex.I * ψ) * z := by ring
        _ = 1 - Complex.exp (-Complex.I * ψ) * z := by rw [hmul_exp]
    change 0 < ((z - w) * conj (-w)).re
    rwa [hid]
  obtain ⟨c, hc_pos, hc_eq⟩ := exists_pos_smul_inwardNormal isOpen_ball (convex_ball (0 : ℂ) 1)
    hbd hu hv hw hsub_H
  set ζ₁ : ℂ := 1 - Complex.exp (-Complex.I * ψ) * u
  set ζ₂ : ℂ := 1 - Complex.exp (-Complex.I * ψ) * v
  have hζ₁_eq : ζ₁ = Complex.exp (-Complex.I * ψ) * (w - u) := by
    calc ζ₁ = Complex.exp (-Complex.I * ψ) * w - Complex.exp (-Complex.I * ψ) * u := by
            simp only [ζ₁, hmul_exp]
      _ = Complex.exp (-Complex.I * ψ) * (w - u) := by ring
  have hζ₂_eq : ζ₂ = Complex.exp (-Complex.I * ψ) * (w - v) := by
    calc ζ₂ = Complex.exp (-Complex.I * ψ) * w - Complex.exp (-Complex.I * ψ) * v := by
            simp only [ζ₂, hmul_exp]
      _ = Complex.exp (-Complex.I * ψ) * (w - v) := by ring
  have hζ₂_conj : conj ζ₂ = 1 - Complex.exp (Complex.I * ψ) * conj v := by
    simp only [ζ₂, map_sub, map_one, map_mul, hconj_exp, w]
  have hζ₁_norm : ‖ζ₁‖ = ‖u - w‖ := by
    rw [hζ₁_eq, norm_mul, hnorm_exp, one_mul, norm_sub_rev]
  have hζ₂_norm : ‖ζ₂‖ = ‖w - v‖ := by
    rw [hζ₂_eq, norm_mul, hnorm_exp, one_mul]
  have hζ₁_re : 0 < ζ₁.re :=
    (mem_supportingHalfPlane_iff ψ u).mp (ball_subset_supportingHalfPlane ψ hu)
  have hζ₂_re : 0 < ζ₂.re :=
    (mem_supportingHalfPlane_iff ψ v).mp (ball_subset_supportingHalfPlane ψ hv)
  have hζ₁_pos : 0 < ‖ζ₁‖ := lt_of_lt_of_le hζ₁_re (Complex.re_le_norm ζ₁)
  have hζ₂_pos : 0 < ‖ζ₂‖ := lt_of_lt_of_le hζ₂_re (Complex.re_le_norm ζ₂)
  set α₁ : ℂ := ζ₁ / (‖ζ₁‖ : ℂ)
  set α₂ : ℂ := ζ₂ / (‖ζ₂‖ : ℂ)
  have hα₁_norm : ‖α₁‖ = 1 := by
    simp only [α₁, norm_div, Complex.norm_real, Real.norm_of_nonneg hζ₁_pos.le]
    exact div_self hζ₁_pos.ne'
  have hα₂_norm : ‖α₂‖ = 1 := by
    simp only [α₂, norm_div, Complex.norm_real, Real.norm_of_nonneg hζ₂_pos.le]
    exact div_self hζ₂_pos.ne'
  have hα_sum : α₁ + α₂ = ((c⁻¹ : ℝ) : ℂ) := by
    have hc_eq' : w = (c : ℂ) * ((w - u) / (‖u - w‖ : ℂ) + (w - v) / (‖v - w‖ : ℂ)) := by
      rw [inwardNormalFocalEllipse_def, Complex.real_smul] at hc_eq
      calc w = -(-w) := (neg_neg w).symm
        _ = -((c : ℂ) * ((u - w) / (‖u - w‖ : ℂ) + (v - w) / (‖v - w‖ : ℂ))) := by rw [hc_eq]
        _ = (c : ℂ) * ((w - u) / (‖u - w‖ : ℂ) + (w - v) / (‖v - w‖ : ℂ)) := by ring
    have hmul1 : (1 : ℂ) = (c : ℂ) * (α₁ + α₂) := by
      calc (1 : ℂ) = Complex.exp (-Complex.I * ψ) * w := hmul_exp.symm
        _ = (c : ℂ) * (Complex.exp (-Complex.I * ψ) * (w - u) / (‖u - w‖ : ℂ) +
              Complex.exp (-Complex.I * ψ) * (w - v) / (‖v - w‖ : ℂ)) := by
            conv_lhs => rw [hc_eq']
            ring
        _ = (c : ℂ) * (α₁ + α₂) := by
            rw [norm_sub_rev v w, ← hζ₁_norm, ← hζ₂_norm, ← hζ₁_eq, ← hζ₂_eq]
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    push_cast
    exact mul_left_cancel₀ hcC (by rw [← hmul1, mul_inv_cancel₀ hcC])
  have hα_im : α₁.im = -α₂.im := by
    have him := congrArg Complex.im hα_sum
    simp only [Complex.add_im, Complex.ofReal_im] at him
    linarith
  have hα₁_re_pos : 0 < α₁.re := by
    rw [show α₁.re = ζ₁.re / ‖ζ₁‖ by simp only [α₁, Complex.div_ofReal_re]]
    exact div_pos hζ₁_re hζ₁_pos
  have hα₂_re_pos : 0 < α₂.re := by
    rw [show α₂.re = ζ₂.re / ‖ζ₂‖ by simp only [α₂, Complex.div_ofReal_re]]
    exact div_pos hζ₂_re hζ₂_pos
  have hα_re : α₁.re = α₂.re := by
    have hsq1 : α₁.re ^ 2 + α₁.im ^ 2 = 1 := by
      have h1 := congrArg (· ^ 2) hα₁_norm
      rw [Complex.sq_norm, Complex.normSq_apply] at h1
      nlinarith
    have hsq2 : α₂.re ^ 2 + α₂.im ^ 2 = 1 := by
      have h2 := congrArg (· ^ 2) hα₂_norm
      rw [Complex.sq_norm, Complex.normSq_apply] at h2
      nlinarith
    rw [hα_im, neg_sq] at hsq1
    nlinarith
  have hα_eq : α₁ = conj α₂ := by
    apply Complex.ext
    · simpa using hα_re
    · simpa using hα_im
  set t : ℝ := ‖ζ₁‖ / ‖ζ₂‖
  have ht_pos : 0 < t := div_pos hζ₁_pos hζ₂_pos
  have hcol : ζ₁ = (t : ℂ) * conj ζ₂ := by
    have hζ₁_mul : ζ₁ = (‖ζ₁‖ : ℂ) * α₁ :=
      (mul_div_cancel₀ ζ₁ (Complex.ofReal_ne_zero.mpr hζ₁_pos.ne')).symm
    have hconj_α₂ : conj α₂ = conj ζ₂ / (‖ζ₂‖ : ℂ) := by
      simp only [α₂, map_div₀, Complex.conj_ofReal]
    rw [hζ₁_mul, hα_eq, hconj_α₂]
    simp only [t]; push_cast; ring
  have hnorm_sum : ‖ζ₁ + conj ζ₂‖ = ‖ζ₁‖ + ‖conj ζ₂‖ := by
    have hsum : ζ₁ + conj ζ₂ = ((t + 1 : ℝ) : ℂ) * conj ζ₂ := by rw [hcol]; push_cast; ring
    rw [hsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_conj]
    simp only [t]
    field_simp [hζ₂_pos.ne']
  have hrad_eq : ‖ζ₁‖ + ‖conj ζ₂‖ = focalRadius (ball (0 : ℂ) 1) u v := by
    obtain ⟨-, hw_rad⟩ :=
      (isFocalEllipseContact_iff isOpen_ball (convex_ball (0 : ℂ) 1) hbd hu hv).mp hw
    rw [Complex.norm_conj, hζ₁_norm, hζ₂_norm, hw_rad]
  rw [← hζ₂_conj]
  exact ⟨⟨t, ht_pos, hcol⟩, hnorm_sum, hrad_eq⟩

/-- Supporting half-plane representation of the triangular ratio metric on an open convex planar
domain $D$ with nonempty boundary. -/
theorem triangularRatio_convex_eq_sSup_supportingHalfPlane {D : Set ℂ}
    (hDo : IsOpen D) (hDc : Convex ℝ D) (hbd : (frontier D).Nonempty)
    {u v : ℂ} (hu : u ∈ D) (hv : v ∈ D) :
    Metric.triangularRatio D u v =
      sSup {r : ℝ | ∃ H : Set ℂ, IsSupportingHalfPlane D H ∧
        r = Real.tanh ((Complex.domainHyperbolicDist H u v).toReal / 2)} := by
  set S : Set ℝ := {r : ℝ | ∃ H : Set ℂ, IsSupportingHalfPlane D H ∧
    r = Real.tanh ((Complex.domainHyperbolicDist H u v).toReal / 2)}
  obtain ⟨w, hw⟩ := exists_isFocalEllipseContact hDo hDc hbd hu hv
  have hHw : IsSupportingHalfPlaneAt D (contactHalfPlane u v w) w :=
    contactHalfPlane_isSupportingHalfPlaneAt hDo hDc hbd hu hv hw
  have hmem : Metric.triangularRatio D u v ∈ S :=
    ⟨contactHalfPlane u v w, hHw.isSupportingHalfPlane,
      triangularRatio_eq_tanh_half_contactHalfPlane hDo hDc hbd hu hv hw hHw⟩
  have hupper : ∀ r ∈ S, r ≤ Metric.triangularRatio D u v := by
    rintro r ⟨H, hH, rfl⟩
    exact tanh_half_supportingHalfPlane_le_triangularRatio hDo hH hu hv
  exact le_antisymm (le_csSup ⟨Metric.triangularRatio D u v, hupper⟩ hmem)
    (csSup_le ⟨Metric.triangularRatio D u v, hmem⟩ hupper)

/-- Combined convex-domain supporting half-plane theorem: gives the supremum representation over
all supporting half-planes together with uniqueness of the supporting half-plane of both $D$ and the
maximal focal ellipse $G$ at every contact point $w$, attainment of the supremum there, and the
geometric normal characterization (every inward normal $\nu$ to $G$ at $w$ is the interior bisector
of the angle between $\overrightarrow{wu}$ and $\overrightarrow{wv}$). -/
theorem theorem_supp {D : Set ℂ}
    (hDo : IsOpen D) (hDc : Convex ℝ D) (hbd : (frontier D).Nonempty)
    {u v : ℂ} (hu : u ∈ D) (hv : v ∈ D) :
    Metric.triangularRatio D u v =
      sSup {r : ℝ | ∃ H : Set ℂ, IsSupportingHalfPlane D H ∧
        r = Real.tanh ((Complex.domainHyperbolicDist H u v).toReal / 2)} ∧
    (∀ w : ℂ, IsFocalEllipseContact D u v w →
      (∃! H : Set ℂ, IsSupportingHalfPlaneAt D H w) ∧
      (∃! H : Set ℂ, IsSupportingHalfPlaneAt (maximalFocalEllipse D u v) H w) ∧
      (∀ H : Set ℂ, IsSupportingHalfPlaneAt D H w →
        H = contactHalfPlane u v w ∧
        IsSupportingHalfPlaneAt (maximalFocalEllipse D u v) H w ∧
        Metric.triangularRatio D u v =
          Real.tanh ((Complex.domainHyperbolicDist H u v).toReal / 2)) ∧
      (∀ ν : ℂ, ν ≠ 0 →
        maximalFocalEllipse D u v ⊆ {z : ℂ | 0 < ((z - w) * conj ν).re} →
        InnerProductGeometry.angle ν (u - w) =
          InnerProductGeometry.angle (u - w) (v - w) / 2 ∧
        InnerProductGeometry.angle ν (v - w) =
          InnerProductGeometry.angle (u - w) (v - w) / 2 ∧
        0 < ⟪ν, u - w⟫ ∧ 0 < ⟪ν, v - w⟫ ∧
        ∃ c : ℝ, 0 < c ∧ ν = c • inwardNormalFocalEllipse u v w)) := by
  refine ⟨triangularRatio_convex_eq_sSup_supportingHalfPlane hDo hDc hbd hu hv,
    fun w hw ↦ ⟨existsUnique_supportingHalfPlaneAt_contact hDo hDc hbd hu hv hw,
      existsUnique_supportingHalfPlaneAt_maximalFocalEllipse hDo hDc hbd hu hv hw,
      fun H hH ↦ ?_, fun ν _ hsub ↦ ?_⟩⟩
  · have hHeq : H = contactHalfPlane u v w :=
      eq_contactHalfPlane_of_isSupportingHalfPlaneAt hDo hDc hbd hu hv hw hH
    refine ⟨hHeq, ?_, triangularRatio_eq_tanh_half_contactHalfPlane hDo hDc hbd hu hv hw hH⟩
    rw [hHeq]
    exact contactHalfPlane_isSupportingHalfPlaneAt_maximalFocalEllipse hDo hDc hbd hu hv hw
  · obtain ⟨hw_fr, -⟩ := (isFocalEllipseContact_iff hDo hDc hbd hu hv).mp hw
    obtain ⟨c, hc_pos, hν_eq⟩ :=
      exists_pos_smul_inwardNormal_of_maximalFocalEllipse hDo hDc hbd hu hv hw hsub
    obtain ⟨ha1, ha2, hpos1, hpos2⟩ :=
      inwardNormalFocalEllipse_bisects_angle hDo hDc hu hv hw_fr
    refine ⟨?_, ?_, ?_, ?_, c, hc_pos, hν_eq⟩
    · rw [hν_eq, InnerProductGeometry.angle_smul_left_of_pos _ _ hc_pos, ha1]
    · rw [hν_eq, InnerProductGeometry.angle_smul_left_of_pos _ _ hc_pos, ha2]
    · rw [hν_eq, inner_smul_left, conj_trivial]
      exact mul_pos hc_pos hpos1
    · rw [hν_eq, inner_smul_left, conj_trivial]
      exact mul_pos hc_pos hpos2

end ContactHalfPlane

/-! ### Unit Disk Supporting Half-Plane Formula -/

section UnitDiskFormula

/-- Every rotated supporting half-plane $\mathbb{H}_\theta$ gives a lower bound on the unit-disk
triangular ratio metric $s_{\mathbb{U}}(z_1, z_2)$. -/
theorem tanh_half_supportingHalfPlane_le_triangularRatio_ball (θ : ℝ) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) :
    Real.tanh ((Complex.domainHyperbolicDist (supportingHalfPlane θ) z₁ z₂).toReal / 2) ≤
      Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ :=
  tanh_half_supportingHalfPlane_le_triangularRatio isOpen_ball
    (supportingHalfPlane_isSupportingHalfPlaneAt θ).isSupportingHalfPlane hz₁ hz₂

/-- For any two points $z_1, z_2$ in the open unit disk, there exists a contact angle
$\psi \in [0, 2\pi]$ at which the maximal focal ellipse touches the unit circle and the supporting
half-plane $\mathbb{H}_\psi$ attains $s_{\mathbb{U}}(z_1, z_2)$. -/
theorem exists_contact_angle_unitDisk {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) :
    ∃ ψ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      IsFocalEllipseContact (ball (0 : ℂ) 1) z₁ z₂ (Complex.exp (Complex.I * ψ)) ∧
      Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ =
        Real.tanh ((Complex.domainHyperbolicDist (supportingHalfPlane ψ) z₁ z₂).toReal / 2) := by
  have hbd : (frontier (ball (0 : ℂ) 1)).Nonempty :=
    ⟨1, by rw [frontier_ball 0 one_ne_zero]; simp⟩
  obtain ⟨w, hw⟩ := exists_isFocalEllipseContact isOpen_ball (convex_ball (0 : ℂ) 1) hbd hz₁ hz₂
  obtain ⟨hw_fr, -⟩ :=
    (isFocalEllipseContact_iff isOpen_ball (convex_ball (0 : ℂ) 1) hbd hz₁ hz₂).mp hw
  rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hw_fr
  have hexp_arg : Complex.exp (Complex.I * (Complex.arg w : ℂ)) = w := by
    have h1 := Complex.norm_mul_exp_arg_mul_I w
    rw [hw_fr, Complex.ofReal_one, one_mul, mul_comm] at h1
    exact h1
  have hψ_exists : ∃ ψ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * ψ) = w := by
    by_cases hnonneg : 0 ≤ Complex.arg w
    · exact ⟨Complex.arg w, ⟨hnonneg, by linarith [Complex.arg_le_pi w, Real.pi_pos]⟩, hexp_arg⟩
    · refine ⟨Complex.arg w + 2 * Real.pi,
        ⟨by linarith [Complex.neg_pi_lt_arg w, Real.pi_pos], by linarith⟩, ?_⟩
      have hadd : Complex.I * ((Complex.arg w + 2 * Real.pi : ℝ) : ℂ) =
          Complex.I * (Complex.arg w : ℂ) + 2 * Real.pi * Complex.I := by push_cast; ring
      rw [hadd, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hexp_arg]
  obtain ⟨ψ, hψ_mem, hψ_eq⟩ := hψ_exists
  have hwψ : IsFocalEllipseContact (ball (0 : ℂ) 1) z₁ z₂ (Complex.exp (Complex.I * ψ)) := by
    rwa [hψ_eq]
  refine ⟨ψ, hψ_mem, hwψ, ?_⟩
  exact triangularRatio_eq_tanh_half_contactHalfPlane isOpen_ball (convex_ball (0 : ℂ) 1) hbd
    hz₁ hz₂ hwψ (supportingHalfPlane_isSupportingHalfPlaneAt ψ)

/-- Unit-disk supporting half-plane formula: the triangular ratio metric on the open unit disk is
the supremum over $\theta \in [0, 2\pi]$ of $\tanh(\rho_{\mathbb{H}_\theta}(z_1, z_2)/2)$. -/
theorem theorem_supp1 {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) :
    Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ =
      sSup ((fun θ ↦ Real.tanh
        ((Complex.domainHyperbolicDist (supportingHalfPlane θ) z₁ z₂).toReal / 2)) ''
        Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  obtain ⟨ψ, hψ_mem, -, hψ_eq⟩ := exists_contact_angle_unitDisk hz₁ hz₂
  have hmem : Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ ∈
      (fun θ ↦ Real.tanh
        ((Complex.domainHyperbolicDist (supportingHalfPlane θ) z₁ z₂).toReal / 2)) ''
        Set.Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨ψ, hψ_mem, hψ_eq.symm⟩
  have hupper : ∀ r ∈ (fun θ ↦ Real.tanh
      ((Complex.domainHyperbolicDist (supportingHalfPlane θ) z₁ z₂).toReal / 2)) ''
      Set.Icc (0 : ℝ) (2 * Real.pi),
      r ≤ Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ := by
    rintro r ⟨θ, -, rfl⟩
    exact tanh_half_supportingHalfPlane_le_triangularRatio_ball θ hz₁ hz₂
  exact le_antisymm (le_csSup ⟨Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂, hupper⟩ hmem)
    (csSup_le ⟨Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂, hmem⟩ hupper)

end UnitDiskFormula

end Papers.arxiv_2605_25779
