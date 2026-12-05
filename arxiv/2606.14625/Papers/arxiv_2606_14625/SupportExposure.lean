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

public import PaperLib.Topology.JordanCurve.ArcCrossing
public import Mathlib.Analysis.Convex.KreinMilman
public import Papers.arxiv_2606_14625.SupportGeometry
public import TauCeti.Analysis.Convex.Caratheodory
public import TauCeti.Topology.JordanCurve.Basic

/-!
# Normal-Fan Cyclic Exposure Order and Planar Interleaving Exclusion

This module establishes that the topological frontier of any planar compact convex set with
nonempty interior is a Jordan curve, proves the normal-fan counterclockwise signed-area and
four-point cyclic boundary separation theorems for exposed support contacts (including repeated
support faces), and proves the Jordan-curve interleaving exclusion principle forbidding disjoint
subarcs of a simple curve whose endpoint contacts separate on the convex-hull boundary.

## Main declarations

- `Papers.arxiv_2606_14625.cross2`: two-dimensional signed cross product on `Plane`.
- `Papers.arxiv_2606_14625.isJordanCurve_frontier_of_isCompact_convex`,
  `Papers.arxiv_2606_14625.touchesSupport_mem_frontier`,
  `Papers.arxiv_2606_14625.disjoint_supportLine_add_pi`,
  `Papers.arxiv_2606_14625.touchesSupport_eq_of_lt_pi`: boundary and normal-cone geometry of
  planar compact convex bodies.
- `Papers.arxiv_2606_14625.exposed_triple_det_nonneg`,
  `Papers.arxiv_2606_14625.cyclic_exposure_order`,
  `Papers.arxiv_2606_14625.cyclic_exposure_same_face`: counterclockwise signed-area inequality
  and four-point cyclic boundary separation for exposed support contacts.
- `Papers.arxiv_2606_14625.interleaving_subarcs_intersect`,
  `Papers.arxiv_2606_14625.interleaving_exclusion`,
  `Papers.arxiv_2606_14625.interior_nonempty_of_three_noncollinear`: planar alternating-crosscut
  obstruction and interior nonemptiness from three noncollinear points.

## Source correspondence

- `arXiv:2606.14625`, Appendix B.3 (`app:unimodality`, `lem:cyclic-exposure`,
  `lem:cyclic-exposure-same-face`, `lem:interleaving`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_14625

open Real Set Metric

/-- Two-dimensional signed cross product `u₀ v₁ - u₁ v₀` on `Plane`. -/
noncomputable def cross2 (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

@[simp, grind =]
theorem cross2_apply (u v : Plane) :
    cross2 u v = u 0 * v 1 - u 1 * v 0 := by
  rfl

/-! ### 1. Planar Jordan boundary, normal-cone identities, and exposed-triple orientation -/

private lemma plane_ext_iff (p q : Plane) : p = q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption

private noncomputable def planeEquivComplex : Plane ≃ₗᵢ[ℝ] ℂ where
  toFun p := ⟨p 0, p 1⟩
  map_add' p q := Complex.ext (by simp) (by simp)
  map_smul' c p := Complex.ext (by simp) (by simp)
  invFun z := !₂[z.re, z.im]
  left_inv p := by rw [plane_ext_iff]; exact ⟨rfl, rfl⟩
  right_inv z := Complex.ext rfl rfl
  norm_map' p := by
    rw [Complex.norm_def, Complex.normSq_mk, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, sq]

/-- The topological frontier of a compact convex subset `H ⊆ Plane` with nonempty interior is a
Jordan curve. -/
theorem isJordanCurve_frontier_of_isCompact_convex {H : Set Plane}
    (hcomp : IsCompact H) (hconv : Convex ℝ H) (hint : (interior H).Nonempty) :
    TauCeti.IsJordanCurve (frontier H) := by
  let e := planeEquivComplex.toHomeomorph
  have hconv_c : Convex ℝ (e '' H) := hconv.linear_image planeEquivComplex.toLinearMap
  have hint_c : (interior (e '' H)).Nonempty := by
    rw [← e.image_interior H]
    exact hint.image e
  have hbdd_c : Bornology.IsBounded (e '' H) := (hcomp.image e.continuous).isBounded
  have hJ_c : TauCeti.IsJordanCurve (frontier (e '' H)) :=
    TauCeti.isJordanCurve_frontier_of_convex hconv_c hint_c hbdd_c
  rw [← e.image_frontier H] at hJ_c
  exact (TauCeti.isJordanCurve_image_homeomorph_iff e).mp hJ_c

private lemma supportProj_sub_eq (p q : Plane) (θ : ℝ) :
    supportProj (p - q) θ = supportProj p θ - supportProj q θ := by
  simp only [supportProj_def, PiLp.sub_apply]
  ring

private lemma dirDist_sub_eq (p q : Plane) (θ : ℝ) :
    dirDist (p - q) θ = dirDist p θ - dirDist q θ := by
  simp only [dirDist_def, PiLp.sub_apply]
  ring

private lemma supportProj_add_two_pi (p : Plane) (θ : ℝ) :
    supportProj p (θ + 2 * Real.pi) = supportProj p θ := by
  simp [supportProj_def, Real.sin_add_two_pi, Real.cos_add_two_pi]

private lemma supportProj_add_int_mul_two_pi (p : Plane) (θ : ℝ) (k : ℤ) :
    supportProj p (θ + k * (2 * Real.pi)) = supportProj p θ := by
  simp [supportProj_def, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

private lemma supportProj_add_pi (p : Plane) (θ : ℝ) :
    supportProj p (θ + Real.pi) = -supportProj p θ := by
  simp only [supportProj_def, Real.sin_add_pi, Real.cos_add_pi]
  ring

private lemma touchesSupport_add_two_pi_iff {K : Set Plane} (hK : IsCompact K)
    (θ : ℝ) (X : Plane) :
    TouchesSupport K (θ + 2 * Real.pi) X ↔ TouchesSupport K θ X := by
  simp only [touchesSupport_iff_forall_le hK, supportProj_add_two_pi]

private lemma supportProj_lt_of_mem_interior {H : Set Plane} (hcomp : IsCompact H)
    {O : Plane} (hO : O ∈ interior H) (θ : ℝ) :
    supportProj O θ < supportOffset H θ := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hO)
  let Y : Plane := O + (r / 2) • supportNormal θ
  have hY_mem : Y ∈ H := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_supportNormal,
      mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  have hle : supportProj Y θ ≤ supportOffset H θ :=
    subset_supportHalfPlane_of_isCompact hcomp θ hY_mem
  have hY_proj : supportProj Y θ = supportProj O θ + r / 2 := by
    have hn0 : (supportNormal θ) 0 = Real.sin θ := rfl
    have hn1 : (supportNormal θ) 1 = -Real.cos θ := rfl
    simp only [Y, supportProj_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hn0, hn1]
    calc
      (O 0 + r / 2 * Real.sin θ) * Real.sin θ - (O 1 + r / 2 * -Real.cos θ) * Real.cos θ
        = O 0 * Real.sin θ - O 1 * Real.cos θ +
            (r / 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = O 0 * Real.sin θ - O 1 * Real.cos θ + r / 2 := by
            rw [Real.sin_sq_add_cos_sq, mul_one]
  linarith

/-- Every exposed support contact of a compact set `H ⊆ Plane` lies on `frontier H`. -/
theorem touchesSupport_mem_frontier {H : Set Plane} (hcomp : IsCompact H)
    {θ : ℝ} {X : Plane} (hX : TouchesSupport H θ X) :
    X ∈ frontier H := by
  refine ⟨subset_closure hX.1, fun hX_int => ?_⟩
  have hlt := supportProj_lt_of_mem_interior hcomp hX_int θ
  have heq : supportProj X θ = supportOffset H θ := hX.2
  linarith

/-- If `H ⊆ Plane` is compact and has nonempty interior, opposite support lines `L_θ(H)` and
`L_{θ + π}(H)` cannot share a contact point in `H`. -/
theorem disjoint_supportLine_add_pi {H : Set Plane} (hcomp : IsCompact H)
    (hint : (interior H).Nonempty) (θ : ℝ) :
    Disjoint (H ∩ supportLine H θ) (H ∩ supportLine H (θ + Real.pi)) := by
  rw [Set.disjoint_left]
  intro X h1 h2
  obtain ⟨O, hO⟩ := hint
  have hlt1 := supportProj_lt_of_mem_interior hcomp hO θ
  have hlt2 := supportProj_lt_of_mem_interior hcomp hO (θ + Real.pi)
  have heq1 : supportProj X θ = supportOffset H θ := h1.2
  have heq2 : supportProj X (θ + Real.pi) = supportOffset H (θ + Real.pi) := h2.2
  rw [supportProj_add_pi] at hlt2 heq2
  linarith

private lemma sin_sub_mul_cross2 (p q : Plane) (α β : ℝ) :
    Real.sin (β - α) * cross2 p q =
      supportProj p α * supportProj q β - supportProj p β * supportProj q α := by
  rw [Real.sin_sub, cross2_apply, supportProj_def, supportProj_def,
    supportProj_def, supportProj_def]
  ring

private lemma three_angle_supportProj (p : Plane) (α β γ : ℝ) :
    Real.sin (γ - β) * supportProj p α + Real.sin (β - α) * supportProj p γ =
      Real.sin (γ - α) * supportProj p β := by
  have hsub1 : Real.sin (γ - β) = Real.sin γ * Real.cos β - Real.cos γ * Real.sin β :=
    Real.sin_sub γ β
  have hsub2 : Real.sin (β - α) = Real.sin β * Real.cos α - Real.cos β * Real.sin α :=
    Real.sin_sub β α
  have hsub3 : Real.sin (γ - α) = Real.sin γ * Real.cos α - Real.cos γ * Real.sin α :=
    Real.sin_sub γ α
  rw [hsub1, hsub2, hsub3, supportProj_def, supportProj_def, supportProj_def]
  ring

private lemma eq_zero_of_supportProj_eq_zero {d : Plane} {α γ : ℝ}
    (hsin : Real.sin (γ - α) ≠ 0) (hα : supportProj d α = 0) (hγ : supportProj d γ = 0) :
    d = 0 := by
  rw [plane_ext_iff]
  have h1 := sin_sub_mul_cross2 d !₂[0, 1] α γ
  have h2 := sin_sub_mul_cross2 !₂[1, 0] d α γ
  rw [hα, hγ] at h1 h2
  have hc1 : cross2 d !₂[0, 1] = d 0 := by
    change d 0 * 1 - d 1 * 0 = d 0; ring
  have hc2 : cross2 !₂[1, 0] d = d 1 := by
    change 1 * d 1 - 0 * d 0 = d 1; ring
  rw [hc1] at h1
  rw [hc2] at h2
  simp only [zero_mul, mul_zero, sub_zero] at h1 h2
  exact ⟨(mul_eq_zero.mp h1).resolve_left hsin, (mul_eq_zero.mp h2).resolve_left hsin⟩

/-- If a point `P ∈ H` touches two support lines `L_α(H)` and `L_γ(H)` spanning an angle
`0 < γ - α < π`, then `P` is the unique contact point of `H` at every intermediate angle
`β ∈ (α, γ)`. -/
theorem touchesSupport_eq_of_lt_pi {H : Set Plane} (hcomp : IsCompact H)
    {α β γ : ℝ} (hαβ : α < β) (hβγ : β < γ) (hspan : γ - α < Real.pi)
    {P Q : Plane} (hPα : TouchesSupport H α P) (hPγ : TouchesSupport H γ P)
    (hQβ : TouchesSupport H β Q) :
    Q = P := by
  have hs1 : 0 < Real.sin (γ - β) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < Real.sin (β - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs3 : 0 < Real.sin (γ - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hspan
  rw [touchesSupport_iff_forall_le hcomp] at hPα hPγ hQβ
  have hdα : supportProj (Q - P) α ≤ 0 := by
    rw [supportProj_sub_eq]; linarith [hPα.2 Q hQβ.1]
  have hdγ : supportProj (Q - P) γ ≤ 0 := by
    rw [supportProj_sub_eq]; linarith [hPγ.2 Q hQβ.1]
  have hdβ : 0 ≤ supportProj (Q - P) β := by
    rw [supportProj_sub_eq]; linarith [hQβ.2 P hPα.1]
  have hid := three_angle_supportProj (Q - P) α β γ
  have h0α : supportProj (Q - P) α = 0 := by nlinarith
  have h0γ : supportProj (Q - P) γ = 0 := by nlinarith
  exact sub_eq_zero.mp (eq_zero_of_supportProj_eq_zero hs3.ne' h0α h0γ)

private lemma touchesSupport_between_of_lt_pi {K : Set Plane} (hK : IsCompact K)
    {α β γ : ℝ} (hαβ : α ≤ β) (hβγ : β ≤ γ) (hspan : γ - α < Real.pi)
    {P : Plane} (hPα : TouchesSupport K α P) (hPγ : TouchesSupport K γ P) :
    TouchesSupport K β P := by
  rcases eq_or_lt_of_le hαβ with rfl | hlt1
  · exact hPα
  rcases eq_or_lt_of_le hβγ with rfl | hlt2
  · exact hPγ
  rw [touchesSupport_iff_forall_le hK] at hPα hPγ ⊢
  refine ⟨hPα.1, fun Y hYK => ?_⟩
  have hs1 : 0 < Real.sin (γ - β) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs2 : 0 < Real.sin (β - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs3 : 0 < Real.sin (γ - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hspan
  have hid := three_angle_supportProj (Y - P) α β γ
  have hdα : supportProj (Y - P) α ≤ 0 := by rw [supportProj_sub_eq]; linarith [hPα.2 Y hYK]
  have hdγ : supportProj (Y - P) γ ≤ 0 := by rw [supportProj_sub_eq]; linarith [hPγ.2 Y hYK]
  have hdβ : supportProj (Y - P) β ≤ 0 := by nlinarith
  rw [supportProj_sub_eq] at hdβ
  linarith

private lemma exposed_triple_det_nonneg_of_le_pi {H : Set Plane} (hcomp : IsCompact H)
    {θ₁ θ₂ θ₃ : ℝ} (h12 : θ₁ < θ₂) (h23 : θ₂ < θ₃) (hle : θ₃ - θ₁ ≤ Real.pi)
    {X₁ X₂ X₃ : Plane} (hX₁ : TouchesSupport H θ₁ X₁) (hX₂ : TouchesSupport H θ₂ X₂)
    (hX₃ : TouchesSupport H θ₃ X₃) :
    0 ≤ cross2 (X₂ - X₁) (X₃ - X₁) := by
  rw [touchesSupport_iff_forall_le hcomp] at hX₁ hX₂ hX₃
  let u := X₂ - X₁
  let w := X₃ - X₂
  have hcross_eq : cross2 (X₂ - X₁) (X₃ - X₁) = cross2 u w := by
    simp only [u, w, cross2_apply, PiLp.sub_apply]; ring
  rw [hcross_eq]
  have hA₁ : 0 ≤ -supportProj u θ₁ := by
    simp only [u, supportProj_sub_eq]; linarith [hX₁.2 X₂ hX₂.1]
  have hB₂ : 0 ≤ supportProj u θ₂ := by
    simp only [u, supportProj_sub_eq]; linarith [hX₂.2 X₁ hX₁.1]
  have hA₂ : 0 ≤ -supportProj w θ₂ := by
    simp only [w, supportProj_sub_eq]; linarith [hX₂.2 X₃ hX₃.1]
  have hB₃ : 0 ≤ supportProj w θ₃ := by
    simp only [w, supportProj_sub_eq]; linarith [hX₃.2 X₂ hX₂.1]
  have hs12 : 0 < Real.sin (θ₂ - θ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs23 : 0 < Real.sin (θ₃ - θ₂) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs13 : 0 ≤ Real.sin (θ₃ - θ₁) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle
  have hid1 := sin_sub_mul_cross2 u w θ₂ θ₃
  have hid2 := three_angle_supportProj u θ₁ θ₂ θ₃
  have hprod : Real.sin (θ₂ - θ₁) * (Real.sin (θ₃ - θ₂) * cross2 u w) =
      (-supportProj u θ₁) * (-supportProj w θ₂) * Real.sin (θ₃ - θ₂) +
        (-supportProj w θ₂) * supportProj u θ₂ * Real.sin (θ₃ - θ₁) +
        supportProj u θ₂ * supportProj w θ₃ * Real.sin (θ₂ - θ₁) := by
    linear_combination Real.sin (θ₂ - θ₁) * hid1 - supportProj w θ₂ * hid2
  have hrhs : 0 ≤ (-supportProj u θ₁) * (-supportProj w θ₂) * Real.sin (θ₃ - θ₂) +
      (-supportProj w θ₂) * supportProj u θ₂ * Real.sin (θ₃ - θ₁) +
      supportProj u θ₂ * supportProj w θ₃ * Real.sin (θ₂ - θ₁) := by
    positivity
  by_contra! hlt
  linarith [mul_neg_of_pos_of_neg hs12 (mul_neg_of_pos_of_neg hs23 hlt)]

/-- **Counterclockwise Signed Area of Exposed Triples**:
If `X₁, X₂, X₃ ∈ H` touch the oriented support lines of a compact set `H ⊆ Plane` at angles
`θ₁ < θ₂ < θ₃ < θ₁ + 2π`, then the signed area `cross2 (X₂ - X₁) (X₃ - X₁)` is nonnegative. -/
theorem exposed_triple_det_nonneg {H : Set Plane} (hcomp : IsCompact H)
    {θ₁ θ₂ θ₃ : ℝ} (h12 : θ₁ < θ₂) (h23 : θ₂ < θ₃) (h31 : θ₃ < θ₁ + 2 * Real.pi)
    {X₁ X₂ X₃ : Plane} (hX₁ : TouchesSupport H θ₁ X₁) (hX₂ : TouchesSupport H θ₂ X₂)
    (hX₃ : TouchesSupport H θ₃ X₃) :
    0 ≤ cross2 (X₂ - X₁) (X₃ - X₁) := by
  by_cases hle31 : θ₃ - θ₁ ≤ Real.pi
  · exact exposed_triple_det_nonneg_of_le_pi hcomp h12 h23 hle31 hX₁ hX₂ hX₃
  by_cases hle12 : (θ₁ + 2 * Real.pi) - θ₂ ≤ Real.pi
  · have hX₁' : TouchesSupport H (θ₁ + 2 * Real.pi) X₁ :=
      (touchesSupport_add_two_pi_iff hcomp θ₁ X₁).mpr hX₁
    have hcyc := exposed_triple_det_nonneg_of_le_pi hcomp h23 h31 hle12 hX₂ hX₃ hX₁'
    have heq : cross2 (X₃ - X₂) (X₁ - X₂) = cross2 (X₂ - X₁) (X₃ - X₁) := by
      simp only [cross2_apply, PiLp.sub_apply]; ring
    linarith
  by_cases hle23 : (θ₂ + 2 * Real.pi) - θ₃ ≤ Real.pi
  · have hX₁' : TouchesSupport H (θ₁ + 2 * Real.pi) X₁ :=
      (touchesSupport_add_two_pi_iff hcomp θ₁ X₁).mpr hX₁
    have hX₂' : TouchesSupport H (θ₂ + 2 * Real.pi) X₂ :=
      (touchesSupport_add_two_pi_iff hcomp θ₂ X₂).mpr hX₂
    have hcyc := exposed_triple_det_nonneg_of_le_pi hcomp h31 (by linarith) hle23 hX₃ hX₁' hX₂'
    have heq : cross2 (X₁ - X₃) (X₂ - X₃) = cross2 (X₂ - X₁) (X₃ - X₁) := by
      simp only [cross2_apply, PiLp.sub_apply]; ring
    linarith
  push Not at hle31 hle12 hle23
  rw [touchesSupport_iff_forall_le hcomp] at hX₁ hX₂ hX₃
  let u := X₂ - X₁
  let w := X₃ - X₂
  let z := X₁ - X₃
  let Δ := cross2 (X₂ - X₁) (X₃ - X₁)
  have hzu : cross2 z u = Δ := by simp only [Δ, z, u, cross2_apply, PiLp.sub_apply]; ring
  have hwu : cross2 u w = Δ := by simp only [Δ, u, w, cross2_apply, PiLp.sub_apply]; ring
  have hA₁ : 0 ≤ -supportProj u θ₁ := by
    simp only [u, supportProj_sub_eq]; linarith [hX₁.2 X₂ hX₂.1]
  have hB₁ : 0 ≤ supportProj z θ₁ := by
    simp only [z, supportProj_sub_eq]; linarith [hX₁.2 X₃ hX₃.1]
  have hA₂ : 0 ≤ -supportProj w θ₂ := by
    simp only [w, supportProj_sub_eq]; linarith [hX₂.2 X₃ hX₃.1]
  have hB₂ : 0 ≤ supportProj u θ₂ := by
    simp only [u, supportProj_sub_eq]; linarith [hX₂.2 X₁ hX₁.1]
  have hA₃ : 0 ≤ -supportProj z θ₃ := by
    simp only [z, supportProj_sub_eq]; linarith [hX₃.2 X₁ hX₁.1]
  have hB₃ : 0 ≤ supportProj w θ₃ := by
    simp only [w, supportProj_sub_eq]; linarith [hX₃.2 X₂ hX₂.1]
  have hs12 : 0 < Real.sin (θ₂ - θ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs23 : 0 < Real.sin (θ₃ - θ₂) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hz2 : supportProj z θ₂ = -supportProj u θ₂ - supportProj w θ₂ := by
    simp only [z, u, w, supportProj_def, PiLp.sub_apply]; ring
  have hu3 : supportProj u θ₃ = -supportProj w θ₃ - supportProj z θ₃ := by
    simp only [z, u, w, supportProj_def, PiLp.sub_apply]; ring
  have hid12 := sin_sub_mul_cross2 z u θ₁ θ₂
  rw [hzu, hz2] at hid12
  have hid23 := sin_sub_mul_cross2 u w θ₂ θ₃
  rw [hwu, hu3] at hid23
  by_contra! hneg
  have hlt12 : Real.sin (θ₂ - θ₁) * Δ < 0 := mul_neg_of_pos_of_neg hs12 hneg
  have hlt23 : Real.sin (θ₃ - θ₂) * Δ < 0 := mul_neg_of_pos_of_neg hs23 hneg
  have h1 : 0 < (-supportProj u θ₁) * (supportProj u θ₂ - (-supportProj w θ₂)) := by
    nlinarith
  have h2 : 0 < ((-supportProj w θ₂) - supportProj u θ₂) * supportProj w θ₃ := by
    nlinarith
  have hcmp1 : -supportProj w θ₂ < supportProj u θ₂ := by nlinarith
  have hcmp2 : supportProj u θ₂ < -supportProj w θ₂ := by nlinarith
  linarith

/-! ### 2. Cyclic exposure boundary order and interleaving exclusion -/

private lemma cross2_add_left (u₁ u₂ v : Plane) :
    cross2 (u₁ + u₂) v = cross2 u₁ v + cross2 u₂ v := by
  simp only [cross2_apply, PiLp.add_apply]; ring

private lemma cross2_smul_left (c : ℝ) (u v : Plane) :
    cross2 (c • u) v = c * cross2 u v := by
  simp only [cross2_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma cross2_smul_right (c : ℝ) (u v : Plane) :
    cross2 u (c • v) = c * cross2 u v := by
  simp only [cross2_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma cross2_self (u : Plane) : cross2 u u = 0 := by
  simp only [cross2_apply]; ring

private lemma cross2_anticomm (u v : Plane) : cross2 u v = -cross2 v u := by
  simp only [cross2_apply]; ring

private lemma smul_eq_of_cross2_eq_zero {u v : Plane} (hu : u ≠ 0) (hc : cross2 u v = 0) :
    ∃ t : ℝ, v = t • u := by
  have hsq_pos : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    by_contra! hle
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    exact hu ((plane_ext_iff u 0).mpr ⟨h0, h1⟩)
  refine ⟨(v 0 * u 0 + v 1 * u 1) / (u 0 ^ 2 + u 1 ^ 2), ?_⟩
  rw [cross2_apply] at hc
  rw [plane_ext_iff]
  simp only [PiLp.smul_apply, smul_eq_mul]
  have hne : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := hsq_pos.ne'
  constructor
  · field_simp [hne]; linear_combination -u 1 * hc
  · field_simp [hne]; linear_combination u 0 * hc

private lemma cross2_add_right (u v₁ v₂ : Plane) :
    cross2 u (v₁ + v₂) = cross2 u v₁ + cross2 u v₂ := by
  simp only [cross2_apply, PiLp.add_apply]; ring

private lemma openSegment_of_sub_eq_smul_neg {A B C : Plane} {t : ℝ}
    (ht : t < 0) (hsub : C - A = t • (B - A)) :
    A ∈ openSegment ℝ C B := by
  have h1t : 0 < 1 - t := by linarith
  refine ⟨1 / (1 - t), (-t) / (1 - t), div_pos one_pos h1t, div_pos (by linarith) h1t,
    by field_simp [h1t.ne']; ring, ?_⟩
  have hC : C = t • (B - A) + A := sub_eq_iff_eq_add.mp hsub
  rw [hC]
  have hcomb : (1 / (1 - t)) • (t • (B - A) + A) + (-t / (1 - t)) • B =
      (1 / (1 - t) - t / (1 - t)) • A + (t / (1 - t) + (-t / (1 - t))) • B := by module
  rw [hcomb]
  have h1 : 1 / (1 - t) - t / (1 - t) = 1 := by field_simp [h1t.ne']
  have h2 : t / (1 - t) + (-t / (1 - t)) = 0 := by ring
  rw [h1, h2, one_smul, zero_smul, add_zero]

private lemma openSegment_of_sub_eq_smul_Ioo {A B C : Plane} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hsub : C - A = t • (B - A)) :
    C ∈ openSegment ℝ A B := by
  refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
  rw [sub_eq_iff_eq_add.mp hsub]; module

private lemma openSegment_of_sub_eq_smul_gt_one {A B C : Plane} {t : ℝ}
    (ht : 1 < t) (hsub : C - A = t • (B - A)) :
    B ∈ openSegment ℝ A C := by
  have ht_pos : 0 < t := zero_lt_one.trans ht
  refine ⟨(t - 1) / t, 1 / t, div_pos (by linarith) ht_pos, div_pos one_pos ht_pos,
    by field_simp [ht_pos.ne']; ring, ?_⟩
  rw [sub_eq_iff_eq_add.mp hsub]
  have hcomb : ((t - 1) / t) • A + (1 / t) • (t • (B - A) + A) =
      ((t - 1) / t + (1 - t) / t) • A + (t / t) • B := by module
  rw [hcomb]
  have h1 : (t - 1) / t + (1 - t) / t = 0 := by ring
  have h2 : t / t = 1 := div_self ht_pos.ne'
  rw [h1, h2, zero_smul, one_smul, zero_add]

private lemma isClosed_segment_plane (X₁ X₃ : Plane) : IsClosed (segment ℝ X₁ X₃) := by
  rw [segment_eq_image']
  exact (isCompact_Icc.image (by fun_prop)).isClosed

private lemma touchesSupport_endpoints_of_mem_openSegment {H : Set Plane} (hcomp : IsCompact H)
    {θ : ℝ} {X₁ X₃ Y : Plane} (hX₁H : X₁ ∈ H) (hX₃H : X₃ ∈ H)
    (hseg : Y ∈ openSegment ℝ X₁ X₃) (hY : TouchesSupport H θ Y) :
    TouchesSupport H θ X₁ ∧ TouchesSupport H θ X₃ := by
  rcases hseg with ⟨a, b, ha, hb, hab, rfl⟩
  rw [touchesSupport_iff_forall_le hcomp] at hY ⊢
  rw [touchesSupport_iff_forall_le hcomp]
  have hcomb : supportProj (a • X₁ + b • X₃) θ =
      a * supportProj X₁ θ + b * supportProj X₃ θ := by
    simp only [supportProj_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hle1 := hY.2 X₁ hX₁H
  have hle3 := hY.2 X₃ hX₃H
  rw [hcomb] at hle1 hle3
  have heq13 : supportProj X₁ θ = supportProj X₃ θ := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    nlinarith
  exact ⟨⟨hX₁H, fun Z hZ => by
      have h := hY.2 Z hZ; rw [hcomb, ← heq13, ← add_mul, hab, one_mul] at h; exact h⟩,
    ⟨hX₃H, fun Z hZ => by
      have h := hY.2 Z hZ; rw [hcomb, heq13, ← add_mul, hab, one_mul] at h; exact h⟩⟩

private lemma not_mem_openSegment_of_shared_line {H : Set Plane} (hcomp : IsCompact H)
    (hint : (interior H).Nonempty) {α β : ℝ} (hpos : 0 < β - α) (hlt : β - α < 2 * Real.pi)
    {X₁ X₃ Z : Plane} (hne13 : X₁ ≠ X₃) (hX₁ : TouchesSupport H α X₁)
    (hX₃ : TouchesSupport H α X₃) (hZ : TouchesSupport H β Z) :
    Z ∉ openSegment ℝ X₁ X₃ := by
  intro hmem
  obtain ⟨hX₁β, hX₃β⟩ :=
    touchesSupport_endpoints_of_mem_openSegment hcomp hX₁.1 hX₃.1 hmem hZ
  by_cases hpi : β - α = Real.pi
  · have hβ : β = α + Real.pi := by linarith
    rw [hβ] at hX₁β
    exact Set.disjoint_left.mp (disjoint_supportLine_add_pi hcomp hint α) hX₁ hX₁β
  · have hsin : Real.sin (β - α) ≠ 0 := by
      rcases lt_or_gt_of_ne hpi with h1 | h2
      · exact (Real.sin_pos_of_pos_of_lt_pi hpos h1).ne'
      · have hneg : Real.sin (β - α) = -Real.sin (β - α - Real.pi) := by
          conv_lhs => rw [show β - α = (β - α - Real.pi) + Real.pi by ring]
          exact Real.sin_add_pi (β - α - Real.pi)
        rw [hneg, neg_ne_zero]
        exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    have h0α : supportProj (X₃ - X₁) α = 0 := by
      rw [supportProj_sub_eq, hX₃.2, hX₁.2, sub_self]
    have h0β : supportProj (X₃ - X₁) β = 0 := by
      rw [supportProj_sub_eq, hX₃β.2, hX₁β.2, sub_self]
    exact hne13 (sub_eq_zero.mp (eq_zero_of_supportProj_eq_zero hsin h0α h0β)).symm

private lemma continuous_cross2_left (u O : Plane) :
    Continuous fun P : Plane => cross2 u (P - O) := by
  have heq : (fun P : Plane => cross2 u (P - O)) =
      fun P : Plane => u 0 * (P 1 - O 1) - u 1 * (P 0 - O 0) := by
    ext P; simp [cross2_apply]
  rw [heq]
  have h0 : Continuous fun P : Plane => P 0 := PiLp.continuous_apply 2 (fun _ => ℝ) 0
  have h1 : Continuous fun P : Plane => P 1 := PiLp.continuous_apply 2 (fun _ => ℝ) 1
  exact (continuous_const.mul (h1.sub continuous_const)).sub
    (continuous_const.mul (h0.sub continuous_const))

private lemma continuous_cross2_right (u O : Plane) :
    Continuous fun P : Plane => cross2 (P - O) u := by
  have heq : (fun P : Plane => cross2 (P - O) u) = fun P : Plane => -cross2 u (P - O) := by
    ext P; exact cross2_anticomm (P - O) u
  rw [heq]
  exact (continuous_cross2_left u O).neg

private lemma cramer_decomp {O A B : Plane} (hs : cross2 (A - O) (B - O) ≠ 0) (P : Plane) :
    P - O = (cross2 (P - O) (B - O) / cross2 (A - O) (B - O)) • (A - O) +
      (cross2 (A - O) (P - O) / cross2 (A - O) (B - O)) • (B - O) := by
  set s := cross2 (A - O) (B - O)
  have hs_def : s = (A 0 - O 0) * (B 1 - O 1) - (A 1 - O 1) * (B 0 - O 0) := rfl
  rw [plane_ext_iff]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, cross2_apply]
  constructor <;> (field_simp [hs]; rw [hs_def]; ring)

private lemma curveSeparates_of_openSegment_on_supportLine {H : Set Plane}
    (hcomp : IsCompact H) (hconv : Convex ℝ H) (hint : (interior H).Nonempty)
    {α : ℝ} {X₁ X₃ Y Z : Plane} (hne13 : X₁ ≠ X₃)
    (hX₁ : TouchesSupport H α X₁) (hX₃ : TouchesSupport H α X₃)
    (hY_seg : Y ∈ openSegment ℝ X₁ X₃) (hZ_fr : Z ∈ frontier H)
    (hZ_not_seg : Z ∉ openSegment ℝ X₁ X₃) (hZX₁ : Z ≠ X₁) (hZX₃ : Z ≠ X₃) :
    TauCeti.CurveSeparates (frontier H) X₁ X₃ Y Z := by
  obtain ⟨O, hO⟩ := hint
  have hs_ne : cross2 (X₁ - O) (X₃ - O) ≠ 0 := by
    intro hs0
    have hcr0 : cross2 (X₃ - X₁) (O - X₁) = 0 := by
      simp only [cross2_apply, PiLp.sub_apply] at hs0 ⊢; linarith
    obtain ⟨t, ht⟩ := smul_eq_of_cross2_eq_zero (sub_ne_zero.mpr hne13.symm) hcr0
    have hproj : supportProj (O - X₁) α = t * supportProj (X₃ - X₁) α := by
      rw [ht]; simp only [supportProj_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    have h0 : supportProj (X₃ - X₁) α = 0 := by
      rw [supportProj_sub_eq, hX₃.2, hX₁.2, sub_self]
    rw [h0, mul_zero, supportProj_sub_eq] at hproj
    linarith [supportProj_lt_of_mem_interior hcomp hO α,
      show supportProj X₁ α = supportOffset H α from hX₁.2]
  set s := cross2 (X₁ - O) (X₃ - O)
  let c₁ : Plane → ℝ := fun P => cross2 (P - O) (X₃ - O) / s
  let c₃ : Plane → ℝ := fun P => cross2 (X₁ - O) (P - O) / s
  let U : Set Plane := {P | 0 < c₁ P ∧ 0 < c₃ P}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const ((continuous_cross2_right (X₃ - O) O).div_const s)).inter
      (isOpen_lt continuous_const ((continuous_cross2_left (X₁ - O) O).div_const s))
  have hseg_sub_fr : segment ℝ X₁ X₃ ⊆ frontier H := by
    rintro P ⟨a, b, ha, hb, hab, rfl⟩
    refine touchesSupport_mem_frontier hcomp (θ := α) ⟨hconv hX₁.1 hX₃.1 ha hb hab, ?_⟩
    change supportProj (a • X₁ + b • X₃) α = supportOffset H α
    have hcomb : supportProj (a • X₁ + b • X₃) α =
        a * supportProj X₁ α + b * supportProj X₃ α := by
      simp only [supportProj_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hcomb, hX₁.2, hX₃.2, ← add_mul, hab, one_mul]
  have hopen_eq : frontier H ∩ U = openSegment ℝ X₁ X₃ := by
    ext P
    constructor
    · rintro ⟨hP_fr, hc1_pos, hc3_pos⟩
      have hP_H : P ∈ H := hcomp.isClosed.closure_subset hP_fr.1
      set w := c₁ P + c₃ P
      have hw_pos : 0 < w := add_pos hc1_pos hc3_pos
      let Q : Plane := (c₁ P / w) • X₁ + (c₃ P / w) • X₃
      have hQ_open : Q ∈ openSegment ℝ X₁ X₃ :=
        ⟨c₁ P / w, c₃ P / w, div_pos hc1_pos hw_pos, div_pos hc3_pos hw_pos,
          by rw [← add_div, div_self hw_pos.ne'], rfl⟩
      have hQ_fr : Q ∈ frontier H := hseg_sub_fr (openSegment_subset_segment ℝ X₁ X₃ hQ_open)
      have hQ_H : Q ∈ H := hcomp.isClosed.closure_subset hQ_fr.1
      have hP_eq_wQ : P - O = w • (Q - O) := by
        have hc := cramer_decomp hs_ne P
        change P - O = c₁ P • (X₁ - O) + c₃ P • (X₃ - O) at hc
        have hwQ : w • (Q - O) = (w * (c₁ P / w)) • X₁ + (w * (c₃ P / w)) • X₃ - w • O := by
          dsimp [Q]; module
        rw [hc, hwQ, mul_div_cancel₀ _ hw_pos.ne', mul_div_cancel₀ _ hw_pos.ne']
        dsimp [w]; module
      rcases lt_trichotomy w 1 with hw_lt | hw_eq | hw_gt
      · exfalso
        exact hP_fr.2 (hconv.openSegment_interior_self_subset_interior hO hQ_H
          (openSegment_of_sub_eq_smul_Ioo hw_pos hw_lt hP_eq_wQ))
      · rw [hw_eq, one_smul, sub_left_inj] at hP_eq_wQ
        rwa [hP_eq_wQ]
      · exfalso
        exact hQ_fr.2 (hconv.openSegment_interior_self_subset_interior hO hP_H
          (openSegment_of_sub_eq_smul_gt_one hw_gt hP_eq_wQ))
    · intro hP_seg
      refine ⟨hseg_sub_fr (openSegment_subset_segment ℝ X₁ X₃ hP_seg), ?_⟩
      rcases hP_seg with ⟨a, b, ha, hb, hab, rfl⟩
      have ha_eq : (a • X₁ + b • X₃) - O = a • (X₁ - O) + b • (X₃ - O) := by
        calc
          (a • X₁ + b • X₃) - O = (a • X₁ + b • X₃) - (a + b) • O := by rw [hab, one_smul]
          _ = a • (X₁ - O) + b • (X₃ - O) := by module
      have hc1 : c₁ (a • X₁ + b • X₃) = a := by
        dsimp [c₁]
        rw [ha_eq, cross2_add_left, cross2_smul_left, cross2_smul_left, cross2_self,
          mul_zero, add_zero, mul_div_cancel_right₀ _ hs_ne]
      have hc3 : c₃ (a • X₁ + b • X₃) = b := by
        dsimp [c₃]
        rw [ha_eq, cross2_add_right, cross2_smul_right, cross2_smul_right, cross2_self,
          mul_zero, zero_add, mul_div_cancel_right₀ _ hs_ne]
      change 0 < c₁ (a • X₁ + b • X₃) ∧ 0 < c₃ (a • X₁ + b • X₃)
      rw [hc1, hc3]
      exact ⟨ha, hb⟩
  have hY_ne : Y ∉ ({X₁, X₃} : Set Plane) := by
    rcases hY_seg with ⟨a, b, ha, hb, hab, rfl⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    constructor <;> intro heq
    · have hsub : b • (X₃ - X₁) = 0 := by
        calc
          b • (X₃ - X₁) = (a • X₁ + b • X₃) - (a + b) • X₁ := by module
          _ = X₁ - X₁ := by rw [heq, hab, one_smul]
          _ = 0 := sub_self X₁
      exact hne13 (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hb.ne')).symm
    · have hsub : a • (X₁ - X₃) = 0 := by
        calc
          a • (X₁ - X₃) = (a • X₁ + b • X₃) - (a + b) • X₃ := by module
          _ = X₃ - X₃ := by rw [heq, hab, one_smul]
          _ = 0 := sub_self X₃
      exact hne13 (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left ha.ne'))
  refine TauCeti.curveSeparates_of_isClosed_cover
    (isClosed_segment_plane X₁ X₃) (isClosed_frontier.sdiff hU_open) ?_ ?_
    (touchesSupport_mem_frontier hcomp hX₁) (touchesSupport_mem_frontier hcomp hX₃) hne13
    (openSegment_subset_segment ℝ X₁ X₃ hY_seg) hY_ne
    ⟨hZ_fr, fun hZU => hZ_not_seg (hopen_eq ▸ ⟨hZ_fr, hZU⟩)⟩ (by simp [hZX₁, hZX₃])
  · refine Subset.antisymm (union_subset hseg_sub_fr sdiff_subset) (fun P hP => ?_)
    by_cases hPU : P ∈ U
    · exact Or.inl (openSegment_subset_segment ℝ X₁ X₃ (hopen_eq ▸ ⟨hP, hPU⟩))
    · exact Or.inr ⟨hP, hPU⟩
  · intro P ⟨hPA, _, hPnotU⟩
    rw [segment_eq_image_lineMap] at hPA
    rcases hPA with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
    · simp
    rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
    · simp
    exfalso
    apply hPnotU
    have hmem : AffineMap.lineMap X₁ X₃ t ∈ openSegment ℝ X₁ X₃ := by
      rw [openSegment_eq_image_lineMap]
      exact ⟨t, ⟨ht0_pos, ht1_lt⟩, rfl⟩
    exact (hopen_eq ▸ hmem).2

private lemma curveSeparates_of_strict_opposite_cross2 {H : Set Plane}
    (hcomp : IsCompact H) (hconv : Convex ℝ H)
    {X₁ X₂ X₃ X₄ : Plane} (hX₁ : X₁ ∈ frontier H) (hX₂ : X₂ ∈ frontier H)
    (hX₃ : X₃ ∈ frontier H) (hX₄ : X₄ ∈ frontier H)
    (hf2 : cross2 (X₃ - X₁) (X₂ - X₁) < 0) (hf4 : 0 < cross2 (X₃ - X₁) (X₄ - X₁)) :
    TauCeti.CurveSeparates (frontier H) X₁ X₃ X₂ X₄ := by
  have hne13 : X₁ ≠ X₃ := fun heq => by rw [heq] at hf4; simp [cross2_apply] at hf4
  have hH₁ : X₁ ∈ H := hcomp.isClosed.closure_subset hX₁.1
  have hH₂ : X₂ ∈ H := hcomp.isClosed.closure_subset hX₂.1
  have hH₃ : X₃ ∈ H := hcomp.isClosed.closure_subset hX₃.1
  have hH₄ : X₄ ∈ H := hcomp.isClosed.closure_subset hX₄.1
  let M : Plane := (1 / 2 : ℝ) • X₁ + (1 / 2 : ℝ) • X₃
  have hM_sub : M - X₁ = (1 / 2 : ℝ) • (X₃ - X₁) := by dsimp [M]; module
  have hM_int : M ∈ interior H := by
    set s₄ := cross2 (X₃ - X₁) (X₄ - X₁)
    set s₂ := cross2 (X₃ - X₁) (X₂ - X₁)
    let a₄ : Plane → ℝ := fun P => cross2 (P - X₁) (X₄ - X₁) / s₄
    let b₄ : Plane → ℝ := fun P => cross2 (X₃ - X₁) (P - X₁) / s₄
    let a₂ : Plane → ℝ := fun P => cross2 (P - X₁) (X₂ - X₁) / s₂
    let b₂ : Plane → ℝ := fun P => cross2 (X₃ - X₁) (P - X₁) / s₂
    let W : Set Plane := {P | 0 < a₄ P ∧ a₄ P + b₄ P < 1 ∧ 0 < a₂ P ∧ a₂ P + b₂ P < 1}
    have hW_open : IsOpen W := by
      have ha4 : Continuous a₄ := (continuous_cross2_right (X₄ - X₁) X₁).div_const s₄
      have hb4 : Continuous b₄ := (continuous_cross2_left (X₃ - X₁) X₁).div_const s₄
      have ha2 : Continuous a₂ := (continuous_cross2_right (X₂ - X₁) X₁).div_const s₂
      have hb2 : Continuous b₂ := (continuous_cross2_left (X₃ - X₁) X₁).div_const s₂
      exact (isOpen_lt continuous_const ha4).inter <|
        (isOpen_lt (ha4.add hb4) continuous_const).inter <|
        (isOpen_lt continuous_const ha2).inter (isOpen_lt (ha2.add hb2) continuous_const)
    have ha4M : a₄ M = 1 / 2 := by
      dsimp [a₄]; rw [hM_sub, cross2_smul_left, mul_div_cancel_right₀ _ hf4.ne']
    have hb4M : b₄ M = 0 := by
      dsimp [b₄]; rw [hM_sub, cross2_smul_right, cross2_self, mul_zero, zero_div]
    have ha2M : a₂ M = 1 / 2 := by
      dsimp [a₂]; rw [hM_sub, cross2_smul_left, mul_div_cancel_right₀ _ hf2.ne]
    have hb2M : b₂ M = 0 := by
      dsimp [b₂]; rw [hM_sub, cross2_smul_right, cross2_self, mul_zero, zero_div]
    refine mem_interior.mpr ⟨W, fun P ⟨ha4_pos, hsum4, ha2_pos, hsum2⟩ => ?_, hW_open,
      ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
    have hcomb_mem {Y : Plane} (hYH : Y ∈ H) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
        (hab : a + b < 1) (hc : P - X₁ = a • (X₃ - X₁) + b • (Y - X₁)) : P ∈ H := by
      have hpos : 0 < a + b := by linarith
      have h3Y : (a / (a + b)) • X₃ + (b / (a + b)) • Y ∈ H :=
        hconv hH₃ hYH (div_nonneg ha.le hpos.le) (div_nonneg hb hpos.le)
          (by rw [← add_div, div_self hpos.ne'])
      have hP_eq : P = (1 - (a + b)) • X₁ +
          (a + b) • ((a / (a + b)) • X₃ + (b / (a + b)) • Y) := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
          mul_div_cancel₀ _ hpos.ne', sub_eq_iff_eq_add.mp hc]
        module
      rw [hP_eq]
      exact hconv hH₁ h3Y (by linarith) hpos.le (by ring)
    rcases le_total 0 (cross2 (X₃ - X₁) (P - X₁)) with hnonneg | hnonpos
    · exact hcomb_mem hH₄ ha4_pos (div_nonneg hnonneg hf4.le) hsum4 (cramer_decomp hf4.ne' P)
    · exact hcomb_mem hH₂ ha2_pos (div_nonneg_of_nonpos hnonpos hf2.le) hsum2
        (cramer_decomp hf2.ne P)
  let f : Plane → ℝ := fun P => cross2 (X₃ - X₁) (P - X₁)
  have hf_cont : Continuous f := continuous_cross2_left (X₃ - X₁) X₁
  have h2ne1 : X₂ ≠ X₁ := fun h => by rw [h] at hf2; simp [cross2_apply] at hf2
  have h2ne3 : X₂ ≠ X₃ := fun h => by rw [h, cross2_self] at hf2; exact lt_irrefl 0 hf2
  have h4ne1 : X₄ ≠ X₁ := fun h => by rw [h] at hf4; simp [cross2_apply] at hf4
  have h4ne3 : X₄ ≠ X₃ := fun h => by rw [h, cross2_self] at hf4; exact lt_irrefl 0 hf4
  refine TauCeti.curveSeparates_of_isClosed_cover
    (isClosed_frontier.inter (isClosed_le hf_cont continuous_const))
    (isClosed_frontier.inter (isClosed_le continuous_const hf_cont)) ?_ ?_
    hX₁ hX₃ hne13 ⟨hX₂, hf2.le⟩ (by simp [h2ne1, h2ne3]) ⟨hX₄, hf4.le⟩ (by simp [h4ne1, h4ne3])
  · ext P
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => h.elim And.left And.left,
      fun h => (le_total (f P) 0).imp (fun hle => ⟨h, hle⟩) (fun hge => ⟨h, hge⟩)⟩
  · intro Z ⟨⟨hZ_fr, hle⟩, ⟨_, hge⟩⟩
    have hfZ : f Z = 0 := le_antisymm hle hge
    have hZH : Z ∈ H := hcomp.isClosed.closure_subset hZ_fr.1
    obtain ⟨t, ht⟩ := smul_eq_of_cross2_eq_zero (sub_ne_zero.mpr hne13.symm) hfZ
    by_cases ht0 : t = 0
    · left; rw [ht0, zero_smul, sub_eq_zero] at ht; exact ht
    by_cases ht1 : t = 1
    · right; rw [ht1, one_smul, sub_left_inj] at ht; exact ht
    exfalso
    have hZM1 : Z - M = (1 - 2 * t) • (X₁ - M) := by
      rw [sub_eq_iff_eq_add.mp ht]; dsimp [M]; module
    have hZM3 : Z - M = (2 * t - 1) • (X₃ - M) := by
      rw [sub_eq_iff_eq_add.mp ht]; dsimp [M]; module
    rcases lt_trichotomy t (1 / 2) with ht_half | rfl | ht_gt_half
    · rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
      · exact hX₁.2 (hconv.openSegment_interior_self_subset_interior hM_int hZH
          (openSegment_of_sub_eq_smul_gt_one (by linarith) hZM1))
      · exact ht0 rfl
      · exact hZ_fr.2 (hconv.openSegment_interior_self_subset_interior hM_int hH₁
          (openSegment_of_sub_eq_smul_Ioo (by linarith) (by linarith) hZM1))
    · have hZM : Z = M := by rw [sub_eq_iff_eq_add.mp ht]; dsimp [M]; module
      exact hZ_fr.2 (hZM ▸ hM_int)
    · rcases lt_trichotomy t 1 with ht_lt1 | rfl | ht_gt1
      · exact hZ_fr.2 (hconv.openSegment_interior_self_subset_interior hM_int hH₃
          (openSegment_of_sub_eq_smul_Ioo (by linarith) (by linarith) hZM3))
      · exact ht1 rfl
      · exact hX₃.2 (hconv.openSegment_interior_self_subset_interior hM_int hZH
          (openSegment_of_sub_eq_smul_gt_one (by linarith) hZM3))

private lemma openSegment_of_exposed_collinear {H : Set Plane} (hcomp : IsCompact H)
    (hint : (interior H).Nonempty) {θ₁ θ₂ θ₃ θ₄ : ℝ}
    (h12 : θ₁ < θ₂) (h23 : θ₂ < θ₃) (h34 : θ₃ < θ₄) (h41 : θ₄ < θ₁ + 2 * Real.pi)
    {X₁ X₂ X₃ X₄ : Plane} (hX₁ : TouchesSupport H θ₁ X₁) (hX₂ : TouchesSupport H θ₂ X₂)
    (hX₃ : TouchesSupport H θ₃ X₃) (hX₄ : TouchesSupport H θ₄ X₄)
    (hne12 : X₁ ≠ X₂) (hne13 : X₁ ≠ X₃) (hne14 : X₁ ≠ X₄) (hne23 : X₂ ≠ X₃) (hne34 : X₃ ≠ X₄)
    (hcol : cross2 (X₃ - X₁) (X₂ - X₁) = 0) :
    X₂ ∈ openSegment ℝ X₁ X₃ ∧ TouchesSupport H θ₂ X₁ ∧ TouchesSupport H θ₂ X₃ := by
  obtain ⟨t, ht⟩ := smul_eq_of_cross2_eq_zero (sub_ne_zero.mpr hne13.symm) hcol
  have ht0 : t ≠ 0 := fun h0 => by
    rw [h0, zero_smul, sub_eq_zero] at ht; exact hne12 ht.symm
  have ht1 : t ≠ 1 := fun h1 => by
    rw [h1, one_smul, sub_left_inj] at ht; exact hne23 ht
  have ht_in : 0 < t ∧ t < 1 := by
    constructor
    · by_contra! hle
      have hX₁_seg := openSegment_of_sub_eq_smul_neg (lt_of_le_of_ne hle ht0) ht
      obtain ⟨_, hX₃_1⟩ :=
        touchesSupport_endpoints_of_mem_openSegment hcomp hX₂.1 hX₃.1 hX₁_seg hX₁
      rcases lt_trichotomy (θ₃ - θ₁) Real.pi with hlt | heq | hgt
      · exact hne23 (touchesSupport_eq_of_lt_pi hcomp h12 h23 hlt hX₃_1 hX₃ hX₂)
      · have h3 : θ₃ = θ₁ + Real.pi := by linarith
        rw [h3] at hX₃
        exact Set.disjoint_left.mp (disjoint_supportLine_add_pi hcomp hint θ₁) hX₃_1 hX₃
      · have hX₃_2pi := (touchesSupport_add_two_pi_iff hcomp θ₁ X₃).mpr hX₃_1
        exact hne34 (touchesSupport_eq_of_lt_pi hcomp h34 h41 (by linarith) hX₃ hX₃_2pi hX₄).symm
    · by_contra! hge
      have hX₃_seg := openSegment_of_sub_eq_smul_gt_one (lt_of_le_of_ne hge ht1.symm) ht
      obtain ⟨hX₁_3, _⟩ :=
        touchesSupport_endpoints_of_mem_openSegment hcomp hX₁.1 hX₂.1 hX₃_seg hX₃
      rcases lt_trichotomy (θ₃ - θ₁) Real.pi with hlt | heq | hgt
      · exact hne12 (touchesSupport_eq_of_lt_pi hcomp h12 h23 hlt hX₁ hX₁_3 hX₂).symm
      · have h3 : θ₃ = θ₁ + Real.pi := by linarith
        rw [h3] at hX₁_3
        exact Set.disjoint_left.mp (disjoint_supportLine_add_pi hcomp hint θ₁) hX₁ hX₁_3
      · have hX₁_2pi := (touchesSupport_add_two_pi_iff hcomp θ₁ X₁).mpr hX₁
        exact hne14 (touchesSupport_eq_of_lt_pi hcomp h34 h41 (by linarith) hX₁_3 hX₁_2pi hX₄).symm
  have hmem := openSegment_of_sub_eq_smul_Ioo ht_in.1 ht_in.2 ht
  obtain ⟨h1, h3⟩ := touchesSupport_endpoints_of_mem_openSegment hcomp hX₁.1 hX₃.1 hmem hX₂
  exact ⟨hmem, h1, h3⟩

/-- **Cyclic Exposure Order (`lem:cyclic-exposure`)**:
If four pairwise distinct points `X₁, X₂, X₃, X₄ ∈ H` touch the oriented support lines of a compact
convex set `H ⊆ Plane` with nonempty interior at angles `θ₁ < θ₂ < θ₃ < θ₄ < θ₁ + 2π`, then
`{X₁, X₃}` separates `{X₂, X₄}` along `frontier H`. -/
theorem cyclic_exposure_order {H : Set Plane} (hcomp : IsCompact H) (hconv : Convex ℝ H)
    (hint : (interior H).Nonempty) {θ₁ θ₂ θ₃ θ₄ : ℝ}
    (h12 : θ₁ < θ₂) (h23 : θ₂ < θ₃) (h34 : θ₃ < θ₄) (h41 : θ₄ < θ₁ + 2 * Real.pi)
    {X₁ X₂ X₃ X₄ : Plane} (hX₁ : TouchesSupport H θ₁ X₁) (hX₂ : TouchesSupport H θ₂ X₂)
    (hX₃ : TouchesSupport H θ₃ X₃) (hX₄ : TouchesSupport H θ₄ X₄)
    (hne12 : X₁ ≠ X₂) (hne13 : X₁ ≠ X₃) (hne14 : X₁ ≠ X₄)
    (hne23 : X₂ ≠ X₃) (hne34 : X₃ ≠ X₄) :
    TauCeti.CurveSeparates (frontier H) X₁ X₃ X₂ X₄ := by
  have hf2_le : cross2 (X₃ - X₁) (X₂ - X₁) ≤ 0 := by
    have h := exposed_triple_det_nonneg hcomp h12 h23 (by linarith) hX₁ hX₂ hX₃
    linarith [cross2_anticomm (X₃ - X₁) (X₂ - X₁)]
  have hX₁_2pi : TouchesSupport H (θ₁ + 2 * Real.pi) X₁ :=
    (touchesSupport_add_two_pi_iff hcomp θ₁ X₁).mpr hX₁
  have hf4_ge : 0 ≤ cross2 (X₃ - X₁) (X₄ - X₁) := by
    have h := exposed_triple_det_nonneg hcomp h34 h41 (by linarith) hX₃ hX₄ hX₁_2pi
    have heq : cross2 (X₃ - X₁) (X₄ - X₁) = cross2 (X₄ - X₃) (X₁ - X₃) := by
      simp only [cross2_apply, PiLp.sub_apply]; ring
    linarith
  rcases eq_or_lt_of_le hf2_le with hf2_zero | hf2_neg
  · obtain ⟨hX₂_seg, hX₁_2, hX₃_2⟩ := openSegment_of_exposed_collinear hcomp hint
      h12 h23 h34 h41 hX₁ hX₂ hX₃ hX₄ hne12 hne13 hne14 hne23 hne34 hf2_zero
    have hX₄_not : X₄ ∉ openSegment ℝ X₁ X₃ :=
      not_mem_openSegment_of_shared_line hcomp hint (by linarith) (by linarith)
        hne13 hX₁_2 hX₃_2 hX₄
    exact curveSeparates_of_openSegment_on_supportLine hcomp hconv hint hne13 hX₁_2 hX₃_2
      hX₂_seg (touchesSupport_mem_frontier hcomp hX₄) hX₄_not hne14.symm hne34.symm
  rcases eq_or_lt_of_le hf4_ge with hf4_zero | hf4_pos
  · have hX₂_2pi : TouchesSupport H (θ₂ + 2 * Real.pi) X₂ :=
      (touchesSupport_add_two_pi_iff hcomp θ₂ X₂).mpr hX₂
    have hcol4 : cross2 (X₁ - X₃) (X₄ - X₃) = 0 := by
      have heq : cross2 (X₁ - X₃) (X₄ - X₃) = -cross2 (X₃ - X₁) (X₄ - X₁) := by
        simp only [cross2_apply, PiLp.sub_apply]; ring
      linarith
    obtain ⟨hX₄_seg, hX₃_4, hX₁_4⟩ := openSegment_of_exposed_collinear hcomp hint
      h34 h41 (by linarith) (by linarith) hX₃ hX₄ hX₁_2pi hX₂_2pi
      hne34 hne13.symm hne23.symm hne14.symm hne12 hcol4
    have hX₂_not : X₂ ∉ openSegment ℝ X₃ X₁ :=
      not_mem_openSegment_of_shared_line hcomp hint (by linarith) (by linarith)
        hne13.symm hX₃_4 hX₁_4 hX₂_2pi
    have hsep := curveSeparates_of_openSegment_on_supportLine hcomp hconv hint hne13.symm
      hX₃_4 hX₁_4 hX₄_seg (touchesSupport_mem_frontier hcomp hX₂) hX₂_not hne23 hne12.symm
    exact (TauCeti.curveSeparates_swap_left _ _ _ _ _).mp
      ((TauCeti.curveSeparates_swap_right _ _ _ _ _).mp hsep)
  exact curveSeparates_of_strict_opposite_cross2 hcomp hconv
    (touchesSupport_mem_frontier hcomp hX₁) (touchesSupport_mem_frontier hcomp hX₂)
    (touchesSupport_mem_frontier hcomp hX₃) (touchesSupport_mem_frontier hcomp hX₄)
    hf2_neg hf4_pos

private lemma same_face_diff_eq {H : Set Plane} {θ : ℝ} {P Q : Plane}
    (hP : TouchesSupport H θ P) (hQ : TouchesSupport H θ Q) :
    Q - P = (dirDist Q θ - dirDist P θ) • unitDir θ := by
  have hproj : supportProj (Q - P) θ = 0 := by
    rw [supportProj_sub_eq, hQ.2, hP.2, sub_self]
  have hd : dirDist Q θ - dirDist P θ = dirDist (Q - P) θ := (dirDist_sub_eq Q P θ).symm
  rw [hd, plane_ext_iff]
  have hu0 : (unitDir θ) 0 = Real.cos θ := rfl
  have hu1 : (unitDir θ) 1 = Real.sin θ := rfl
  simp only [dirDist_def, supportProj_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    hu0, hu1] at hproj ⊢
  have hcs := Real.sin_sq_add_cos_sq θ
  exact ⟨by linear_combination Real.sin θ * hproj - (Q 0 - P 0) * hcs,
    by linear_combination -Real.cos θ * hproj - (Q 1 - P 1) * hcs⟩

/-- **Cyclic Exposure with a Repeated Support Face (`lem:cyclic-exposure-same-face`)**:
If `X₁, X₂ ∈ H ∩ L_{θ₁}(H)` satisfy `dirDist X₁ θ₁ < dirDist X₂ θ₁` (`X₁` strictly precedes `X₂`
in counterclockwise boundary order on `L_{θ₁}(H)`), and `X₃, X₄` are distinct from `X₁, X₂` and
each other and exposed at `θ₁ < θ₃ < θ₄ < θ₁ + 2π`, then `{X₁, X₃}` separates `{X₂, X₄}` along
`frontier H`. -/
theorem cyclic_exposure_same_face {H : Set Plane} (hcomp : IsCompact H) (hconv : Convex ℝ H)
    (hint : (interior H).Nonempty) {θ₁ θ₃ θ₄ : ℝ}
    (h13 : θ₁ < θ₃) (h34 : θ₃ < θ₄) (h41 : θ₄ < θ₁ + 2 * Real.pi)
    {X₁ X₂ X₃ X₄ : Plane} (hX₁ : TouchesSupport H θ₁ X₁) (hX₂ : TouchesSupport H θ₁ X₂)
    (hdir : dirDist X₁ θ₁ < dirDist X₂ θ₁)
    (hX₃ : TouchesSupport H θ₃ X₃) (hX₄ : TouchesSupport H θ₄ X₄)
    (hne13 : X₁ ≠ X₃) (hne14 : X₁ ≠ X₄) (hne23 : X₂ ≠ X₃) (hne34 : X₃ ≠ X₄) :
    TauCeti.CurveSeparates (frontier H) X₁ X₃ X₂ X₄ := by
  set d := dirDist X₂ θ₁ - dirDist X₁ θ₁
  have hd_pos : 0 < d := sub_pos.mpr hdir
  have hdiff12 : X₂ - X₁ = d • unitDir θ₁ := same_face_diff_eq hX₁ hX₂
  have hf2_eq : cross2 (X₃ - X₁) (X₂ - X₁) = d * supportProj (X₃ - X₁) θ₁ := by
    have hu0 : (unitDir θ₁) 0 = Real.cos θ₁ := rfl
    have hu1 : (unitDir θ₁) 1 = Real.sin θ₁ := rfl
    rw [hdiff12]
    simp only [cross2_apply, supportProj_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      hu0, hu1]
    ring
  have hproj3_le : supportProj (X₃ - X₁) θ₁ ≤ 0 := by
    rw [supportProj_sub_eq]
    linarith [(touchesSupport_iff_forall_le hcomp).mp hX₁ |>.2 X₃ hX₃.1]
  have hf2_le : cross2 (X₃ - X₁) (X₂ - X₁) ≤ 0 := by
    rw [hf2_eq]; exact mul_nonpos_of_nonneg_of_nonpos hd_pos.le hproj3_le
  have hX₁_2pi : TouchesSupport H (θ₁ + 2 * Real.pi) X₁ :=
    (touchesSupport_add_two_pi_iff hcomp θ₁ X₁).mpr hX₁
  have hf4_ge : 0 ≤ cross2 (X₃ - X₁) (X₄ - X₁) := by
    have h := exposed_triple_det_nonneg hcomp h34 h41 (by linarith) hX₃ hX₄ hX₁_2pi
    have heq : cross2 (X₃ - X₁) (X₄ - X₁) = cross2 (X₄ - X₃) (X₁ - X₃) := by
      simp only [cross2_apply, PiLp.sub_apply]; ring
    linarith
  have hproj_unitDir (β : ℝ) : supportProj (unitDir θ₁) β = Real.sin (β - θ₁) := by
    have hu0 : (unitDir θ₁) 0 = Real.cos θ₁ := rfl
    have hu1 : (unitDir θ₁) 1 = Real.sin θ₁ := rfl
    rw [supportProj_def, hu0, hu1, Real.sin_sub]; ring
  rcases eq_or_lt_of_le hf2_le with hf2_zero | hf2_neg
  · have hproj3_zero : supportProj (X₃ - X₁) θ₁ = 0 :=
      (mul_eq_zero.mp (hf2_eq.symm.trans hf2_zero)).resolve_left hd_pos.ne'
    have hX₃_1 : TouchesSupport H θ₁ X₃ := by
      refine ⟨hX₃.1, ?_⟩
      change supportProj X₃ θ₁ = supportOffset H θ₁
      rw [supportProj_sub_eq] at hproj3_zero
      linarith [show supportProj X₁ θ₁ = supportOffset H θ₁ from hX₁.2]
    have hlt_pi : θ₃ - θ₁ < Real.pi := by
      rcases lt_trichotomy (θ₃ - θ₁) Real.pi with hlt | heq | hgt
      · exact hlt
      · exfalso
        have h3 : θ₃ = θ₁ + Real.pi := by linarith
        rw [h3] at hX₃
        exact Set.disjoint_left.mp (disjoint_supportLine_add_pi hcomp hint θ₁) hX₃_1 hX₃
      · exfalso
        have hX₃_2pi := (touchesSupport_add_two_pi_iff hcomp θ₁ X₃).mpr hX₃_1
        exact hne34 (touchesSupport_eq_of_lt_pi hcomp h34 h41 (by linarith) hX₃ hX₃_2pi hX₄).symm
    set c := dirDist X₃ θ₁ - dirDist X₁ θ₁
    have hdiff13 : X₃ - X₁ = c • unitDir θ₁ := same_face_diff_eq hX₁ hX₃_1
    have hdiff23 : X₃ - X₂ = (c - d) • unitDir θ₁ := by
      calc
        X₃ - X₂ = (X₃ - X₁) - (X₂ - X₁) := by abel
        _ = c • unitDir θ₁ - d • unitDir θ₁ := by rw [hdiff13, hdiff12]
        _ = (c - d) • unitDir θ₁ := (sub_smul c d (unitDir θ₁)).symm
    have hc_gt_d : d < c := by
      have hge0 : 0 ≤ supportProj (X₃ - X₂) θ₃ := by
        rw [supportProj_sub_eq]
        linarith [(touchesSupport_iff_forall_le hcomp).mp hX₃ |>.2 X₂ hX₂.1]
      have hproj_smul : supportProj ((c - d) • unitDir θ₁) θ₃ =
          (c - d) * supportProj (unitDir θ₁) θ₃ := by
        simp only [supportProj_def, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hdiff23, hproj_smul, hproj_unitDir] at hge0
      have hs : 0 < Real.sin (θ₃ - θ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt_pi
      refine lt_of_le_of_ne (by nlinarith) (fun heq => hne23 ?_)
      rw [heq, sub_self, zero_smul] at hdiff23
      exact (sub_eq_zero.mp hdiff23).symm
    have hc_pos : 0 < c := hd_pos.trans hc_gt_d
    have hsub123 : X₂ - X₁ = (d / c) • (X₃ - X₁) := by
      rw [hdiff12, hdiff13, smul_smul, div_mul_cancel₀ _ hc_pos.ne']
    have hX₂_seg := openSegment_of_sub_eq_smul_Ioo (div_pos hd_pos hc_pos)
      ((div_lt_one hc_pos).mpr hc_gt_d) hsub123
    have hX₄_not : X₄ ∉ openSegment ℝ X₁ X₃ :=
      not_mem_openSegment_of_shared_line hcomp hint (by linarith) (by linarith)
        hne13 hX₁ hX₃_1 hX₄
    exact curveSeparates_of_openSegment_on_supportLine hcomp hconv hint hne13 hX₁ hX₃_1
      hX₂_seg (touchesSupport_mem_frontier hcomp hX₄) hX₄_not hne14.symm hne34.symm
  rcases eq_or_lt_of_le hf4_ge with hf4_zero | hf4_pos
  · obtain ⟨t, ht⟩ := smul_eq_of_cross2_eq_zero (sub_ne_zero.mpr hne13.symm) hf4_zero.symm
    have ht0 : t ≠ 0 := fun h0 => by
      rw [h0, zero_smul, sub_eq_zero] at ht; exact hne14 ht.symm
    have ht1 : t ≠ 1 := fun h1 => by
      rw [h1, one_smul, sub_left_inj] at ht; exact hne34 ht.symm
    have ht_in : 0 < t ∧ t < 1 := by
      constructor
      · by_contra! hle
        have hX₁_seg := openSegment_of_sub_eq_smul_neg (lt_of_le_of_ne hle ht0) ht
        obtain ⟨_, hX₃_1⟩ :=
          touchesSupport_endpoints_of_mem_openSegment hcomp hX₄.1 hX₃.1 hX₁_seg hX₁
        have hproj0 : supportProj (X₃ - X₁) θ₁ = 0 := by
          rw [supportProj_sub_eq, hX₃_1.2, hX₁.2, sub_self]
        rw [hf2_eq, hproj0, mul_zero] at hf2_neg
        exact lt_irrefl 0 hf2_neg
      · by_contra! hge
        have hX₃_seg := openSegment_of_sub_eq_smul_gt_one (lt_of_le_of_ne hge ht1.symm) ht
        obtain ⟨hX₁_3, _⟩ :=
          touchesSupport_endpoints_of_mem_openSegment hcomp hX₁.1 hX₄.1 hX₃_seg hX₃
        rcases lt_trichotomy (θ₃ - θ₁) Real.pi with hlt | heq | hgt
        · have hle0 : supportProj (X₂ - X₁) θ₃ ≤ 0 := by
            rw [supportProj_sub_eq]
            linarith [(touchesSupport_iff_forall_le hcomp).mp hX₁_3 |>.2 X₂ hX₂.1]
          have hproj_smul : supportProj (d • unitDir θ₁) θ₃ =
              d * supportProj (unitDir θ₁) θ₃ := by
            simp only [supportProj_def, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hdiff12, hproj_smul, hproj_unitDir] at hle0
          have hs : 0 < Real.sin (θ₃ - θ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hlt
          nlinarith
        · have h3 : θ₃ = θ₁ + Real.pi := by linarith
          rw [h3] at hX₁_3
          exact Set.disjoint_left.mp (disjoint_supportLine_add_pi hcomp hint θ₁) hX₁ hX₁_3
        · exact hne14 (touchesSupport_eq_of_lt_pi hcomp h34 h41 (by linarith)
            hX₁_3 hX₁_2pi hX₄).symm
    have hX₄_seg := openSegment_of_sub_eq_smul_Ioo ht_in.1 ht_in.2 ht
    obtain ⟨hX₁_4, hX₃_4⟩ :=
      touchesSupport_endpoints_of_mem_openSegment hcomp hX₁.1 hX₃.1 hX₄_seg hX₄
    have hX₂_not : X₂ ∉ openSegment ℝ X₁ X₃ := by
      rintro ⟨a, b, _, _, hab, hX₂_eq⟩
      have hsub : X₂ - X₁ = b • (X₃ - X₁) := by
        calc
          X₂ - X₁ = (a • X₁ + b • X₃) - (a + b) • X₁ := by rw [hX₂_eq, hab, one_smul]
          _ = b • (X₃ - X₁) := by module
      rw [hsub, cross2_smul_right, cross2_self, mul_zero] at hf2_neg
      exact lt_irrefl 0 hf2_neg
    have hne12 : X₁ ≠ X₂ := fun heq => by rw [heq] at hdir; exact lt_irrefl _ hdir
    exact (TauCeti.curveSeparates_swap_right _ _ _ _ _).mp
      (curveSeparates_of_openSegment_on_supportLine hcomp hconv hint hne13 hX₁_4 hX₃_4
        hX₄_seg (touchesSupport_mem_frontier hcomp hX₂) hX₂_not hne12.symm hne23)
  exact curveSeparates_of_strict_opposite_cross2 hcomp hconv
    (touchesSupport_mem_frontier hcomp hX₁) (touchesSupport_mem_frontier hcomp hX₂)
    (touchesSupport_mem_frontier hcomp hX₃) (touchesSupport_mem_frontier hcomp hX₄)
    hf2_neg hf4_pos

/-- **Interleaving Subarc Intersection (`lem:interleaving`, intersection form)**:
If `H ⊆ Plane` is compact, convex, with nonempty interior, `γ : ℝ → Plane` is continuous on
`[0, ℓ]` with `γ '' [0, ℓ] ⊆ H`, and `[a₁, a₂], [b₁, b₂] ⊆ [0, ℓ]` satisfy
`TauCeti.CurveSeparates (frontier H) (γ a₁) (γ a₂) (γ b₁) (γ b₂)`, then the subarcs `γ '' [a₁, a₂]`
and `γ '' [b₁, b₂]` intersect. -/
theorem interleaving_subarcs_intersect {H : Set Plane} (hcomp : IsCompact H)
    (hconv : Convex ℝ H) (hint : (interior H).Nonempty)
    {γ : ℝ → Plane} {ℓ : ℝ} (hγ_cont : ContinuousOn γ (Set.Icc 0 ℓ))
    (hγ_sub : γ '' Set.Icc 0 ℓ ⊆ H)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ ℓ)
    (hb₁ : 0 ≤ b₁) (hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ ≤ ℓ)
    (hsep : TauCeti.CurveSeparates (frontier H) (γ a₁) (γ a₂) (γ b₁) (γ b₂)) :
    ∃ s ∈ Set.Icc a₁ a₂, ∃ t ∈ Set.Icc b₁ b₂, γ s = γ t := by
  let e := planeEquivComplex.toHomeomorph
  have hconv_c : Convex ℝ (e '' H) := hconv.linear_image planeEquivComplex.toLinearMap
  have hint_c : (interior (e '' H)).Nonempty := by
    rw [← e.image_interior H]; exact hint.image e
  have hbdd_c : Bornology.IsBounded (e '' H) := (hcomp.image e.continuous).isBounded
  have hJ_c : TauCeti.IsJordanCurve (frontier (e '' H)) :=
    TauCeti.isJordanCurve_frontier_of_convex hconv_c hint_c hbdd_c
  have hsep_c : TauCeti.CurveSeparates (frontier (e '' H))
      (e (γ a₁)) (e (γ a₂)) (e (γ b₁)) (e (γ b₂)) := by
    rw [← e.image_frontier H]
    exact hsep.image_homeomorph e
  have hfill : e '' H ⊆ TauCeti.filledHull (frontier (e '' H)) :=
    TauCeti.subset_filledHull_of_frontier_subset hbdd_c Subset.rfl
  let paramA : unitInterval → ℝ := fun u => (1 - (u : ℝ)) * a₁ + (u : ℝ) * a₂
  let paramB : unitInterval → ℝ := fun u => (1 - (u : ℝ)) * b₁ + (u : ℝ) * b₂
  have hparamA_mem : ∀ u : unitInterval, paramA u ∈ Set.Icc a₁ a₂ := fun u =>
    ⟨by nlinarith [u.2.1, u.2.2], by nlinarith [u.2.1, u.2.2]⟩
  have hparamB_mem : ∀ u : unitInterval, paramB u ∈ Set.Icc b₁ b₂ := fun u =>
    ⟨by nlinarith [u.2.1, u.2.2], by nlinarith [u.2.1, u.2.2]⟩
  have hcontA : Continuous fun u : unitInterval => e (γ (paramA u)) :=
    e.continuous.comp <| hγ_cont.comp_continuous
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const))
      fun u => ⟨ha₁.trans (hparamA_mem u).1, (hparamA_mem u).2.trans ha₂⟩
  have hcontB : Continuous fun u : unitInterval => e (γ (paramB u)) :=
    e.continuous.comp <| hγ_cont.comp_continuous
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const))
      fun u => ⟨hb₁.trans (hparamB_mem u).1, (hparamB_mem u).2.trans hb₂⟩
  let pathA : Path (e (γ a₁)) (e (γ a₂)) :=
    { toFun := fun u => e (γ (paramA u))
      continuous_toFun := hcontA
      source' := by dsimp [paramA]; norm_num
      target' := by dsimp [paramA]; norm_num }
  let pathB : Path (e (γ b₁)) (e (γ b₂)) :=
    { toFun := fun u => e (γ (paramB u))
      continuous_toFun := hcontB
      source' := by dsimp [paramB]; norm_num
      target' := by dsimp [paramB]; norm_num }
  obtain ⟨u, v, huv⟩ := hJ_c.exists_eq_of_curveSeparates_of_subset_filledHull hsep_c
    (γ := pathA) (δ := pathB)
    (by rintro _ ⟨u, rfl⟩; exact hfill ⟨γ (paramA u), hγ_sub ⟨paramA u,
      ⟨ha₁.trans (hparamA_mem u).1, (hparamA_mem u).2.trans ha₂⟩, rfl⟩, rfl⟩)
    (by rintro _ ⟨v, rfl⟩; exact hfill ⟨γ (paramB v), hγ_sub ⟨paramB v,
      ⟨hb₁.trans (hparamB_mem v).1, (hparamB_mem v).2.trans hb₂⟩, rfl⟩, rfl⟩)
  exact ⟨paramA u, hparamA_mem u, paramB v, hparamB_mem v, e.injective huv⟩

/-- **Interleaving Exclusion (`lem:interleaving`)**:
For any continuous injective curve `γ` on `[0, ℓ]` inside a compact convex body `H ⊆ Plane` with
nonempty interior, the endpoints of two disjoint parameter subintervals `[a₁, a₂]` and `[b₁, b₂]`
cannot alternate (`TauCeti.CurveSeparates`) along `frontier H`. -/
theorem interleaving_exclusion {H : Set Plane} (hcomp : IsCompact H)
    (hconv : Convex ℝ H) (hint : (interior H).Nonempty)
    {γ : ℝ → Plane} {ℓ : ℝ} (hγ_cont : ContinuousOn γ (Set.Icc 0 ℓ))
    (hγ_inj : Set.InjOn γ (Set.Icc 0 ℓ)) (hγ_sub : γ '' Set.Icc 0 ℓ ⊆ H)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ ℓ)
    (hb₁ : 0 ≤ b₁) (hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ ≤ ℓ)
    (hdisj : Disjoint (Set.Icc a₁ a₂) (Set.Icc b₁ b₂)) :
    ¬ TauCeti.CurveSeparates (frontier H) (γ a₁) (γ a₂) (γ b₁) (γ b₂) := by
  intro hsep
  obtain ⟨s, hs, t, ht, hst⟩ :=
    interleaving_subarcs_intersect hcomp hconv hint hγ_cont hγ_sub ha₁ ha₁₂ ha₂ hb₁ hb₁₂ hb₂ hsep
  have hst_eq : s = t :=
    hγ_inj ⟨ha₁.trans hs.1, hs.2.trans ha₂⟩ ⟨hb₁.trans ht.1, ht.2.trans hb₂⟩ hst
  exact Set.disjoint_left.mp hdisj hs (hst_eq ▸ ht)

/-- Any convex subset `H ⊆ Plane` containing three noncollinear points
(`cross2 (B - A) (C - A) ≠ 0`) has nonempty interior. -/
theorem interior_nonempty_of_three_noncollinear {H : Set Plane} (hconv : Convex ℝ H)
    {A B C : Plane} (hA : A ∈ H) (hB : B ∈ H) (hC : C ∈ H)
    (hcr : cross2 (B - A) (C - A) ≠ 0) :
    (interior H).Nonempty := by
  set s := cross2 (B - A) (C - A)
  let c₁ : Plane → ℝ := fun P => cross2 (P - A) (C - A) / s
  let c₂ : Plane → ℝ := fun P => cross2 (B - A) (P - A) / s
  let O : Plane := (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
  have hOA : O - A = (1 / 3 : ℝ) • (B - A) + (1 / 3 : ℝ) • (C - A) := by dsimp [O]; module
  have hc1O : c₁ O = 1 / 3 := by
    dsimp [c₁]
    rw [hOA, cross2_add_left, cross2_smul_left, cross2_smul_left, cross2_self,
      mul_zero, add_zero, mul_div_cancel_right₀ _ hcr]
  have hc2O : c₂ O = 1 / 3 := by
    dsimp [c₂]
    rw [hOA, cross2_add_right, cross2_smul_right, cross2_smul_right, cross2_self,
      mul_zero, zero_add, mul_div_cancel_right₀ _ hcr]
  let U : Set Plane := {P | 0 < c₁ P ∧ 0 < c₂ P ∧ c₁ P + c₂ P < 1}
  have hU_open : IsOpen U := by
    have hc1 : Continuous c₁ := (continuous_cross2_right (C - A) A).div_const s
    have hc2 : Continuous c₂ := (continuous_cross2_left (B - A) A).div_const s
    exact (isOpen_lt continuous_const hc1).inter <|
      (isOpen_lt continuous_const hc2).inter (isOpen_lt (hc1.add hc2) continuous_const)
  refine ⟨O, mem_interior.mpr ⟨U, fun P ⟨h1, h2, h12⟩ => ?_, hU_open,
    ⟨by linarith, by linarith, by linarith⟩⟩⟩
  have hpos : 0 < c₁ P + c₂ P := add_pos h1 h2
  have hBC : (c₁ P / (c₁ P + c₂ P)) • B + (c₂ P / (c₁ P + c₂ P)) • C ∈ H :=
    hconv hB hC (div_nonneg h1.le hpos.le) (div_nonneg h2.le hpos.le)
      (by rw [← add_div, div_self hpos.ne'])
  have hc := cramer_decomp hcr P
  change P - A = c₁ P • (B - A) + c₂ P • (C - A) at hc
  set α := c₁ P
  set β := c₂ P
  have hP_eq : P = (1 - (α + β)) • A +
      (α + β) • ((α / (α + β)) • B + (β / (α + β)) • C) := by
    have hP_add : P = α • (B - A) + β • (C - A) + A := sub_eq_iff_eq_add.mp hc
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
      mul_div_cancel₀ _ hpos.ne', hP_add]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hP_eq]
  exact hconv hA hBC (by linarith) hpos.le (by ring)

end Papers.arxiv_2606_14625
