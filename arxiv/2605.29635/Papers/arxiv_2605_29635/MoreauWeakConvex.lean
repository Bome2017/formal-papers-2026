module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luxuan Li, Chunfeng Cui, Xiao Wang, "MoSSP:
   A Momentum-Based Single-Loop Stochastic Penalty Method for Nonconvex Constrained
   DC-Regularized Optimization", arXiv:2605.29635, https://arxiv.org/abs/2605.29635. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29635.Defs
public import PaperLib.Analysis.GradientFlow.HilbertSubdifferential

import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# DC Criticality and Weakly Convex Moreau Calculus (`arXiv:2605.29635`)

This module formalizes the DC criticality hierarchy and the extended-real weakly convex and convex
Moreau envelope / proximal operator calculus from Appendix B.1–B.2 of Luxuan Li, Chunfeng Cui, and
Xiao Wang, *"MoSSP: A Momentum-Based Single-Loop Stochastic Penalty Method for Nonconvex Constrained
DC-Regularized Optimization"* (`arXiv:2605.29635`), under standard Lean axioms.

## Main declarations

- Criticality helpers: `isDCCriticalPoint_iff_nonempty_inter`,
  `isDCCriticalPoint_of_isDCEpsCriticalPoint_zero`,
  `isDCCriticalPoint_iff_isDCEpsCriticalPoint_zero`,
  `IsDCEpsCriticalPoint.isDCNearlyEpsCriticalPoint`, `isDCNearlyEpsCriticalPoint_zero_iff`.
- Weakly convex Moreau & subdifferential API: `isWeaklyConvexEReal_zero_iff`,
  `isWeaklyConvexEReal_iff_geodesicallyConvex`,
  `generalSubdiff_eq_strongSubdifferential_of_isWeaklyConvexEReal`,
  `generalSubdiff_eq_subdifferential_of_convex`,
  `existsUnique_mem_moreauYosidaResolvent_of_isWeaklyConvexEReal`,
  `proxOp_mem_resolvent_of_isWeaklyConvexEReal`, `moreauEnv_eq_shifted_of_isWeaklyConvexEReal`,
  `proxOp_eq_shifted_of_isWeaklyConvexEReal`, `global_bound`, `global_bound_toReal`,
  `hasGradientAt_moreauEnv_of_isWeaklyConvexEReal`, `gradient_moreauEnv_of_isWeaklyConvexEReal`,
  `contDiff_one_moreauEnv_of_isWeaklyConvexEReal`,
  `lipschitzWith_proxOp_of_isWeaklyConvexEReal`,
  `smul_sub_proxOp_mem_generalSubdiff_of_isWeaklyConvexEReal`,
  `eq_proxOp_add_smul_iff_mem_generalSubdiff_of_isWeaklyConvexEReal`, and convex `g` variants.

## Source correspondence

- `\label{app:moreau_properties}` (`sections/appendices/preliminaries.tex:18-28`).
- `\label{app:dc_criticality}` (`sections/appendices/preliminaries.tex:29-68`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_29635

open Filter MeasureTheory Set Topology VariationalAnalysis
open scoped RealInnerProductSpace NNReal ENNReal Gradient Pointwise

/-! ### Criticality Helpers (`app:dc_criticality`) -/

section Criticality

variable {n : ℕ} {φ g : PrimalSpace n → EReal} {xBar : PrimalSpace n} {ε : ℝ}

/-- Exact DC criticality `0 ∈ ∂φ(x̄) - ∂g(x̄)` is equivalent to `(∂φ(x̄) ∩ ∂g(x̄)).Nonempty`. -/
theorem isDCCriticalPoint_iff_nonempty_inter :
    IsDCCriticalPoint φ g xBar ↔ (generalSubdiff φ xBar ∩ generalSubdiff g xBar).Nonempty := by
  rw [isDCCriticalPoint_def, Set.mem_sub]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨a, ha, (sub_eq_zero.mp hab) ▸ hb⟩
  · rintro ⟨a, ha, hb⟩
    exact ⟨a, ha, a, hb, sub_self a⟩

/-- When `ε = 0`, `IsDCEpsCriticalPoint φ g 0 xBar` implies exact DC criticality. -/
theorem isDCCriticalPoint_of_isDCEpsCriticalPoint_zero
    (h : IsDCEpsCriticalPoint φ g 0 xBar) :
    IsDCCriticalPoint φ g xBar := by
  rw [isDCEpsCriticalPoint_def] at h
  rcases h with ⟨yBar, hyBar⟩
  rw [isDCEpsCriticalPointWith_def] at hyBar
  rcases hyBar with ⟨uBar, huBar, hmax⟩
  have hu0 : uBar = 0 :=
    norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hmax) (norm_nonneg _))
  have hyx : yBar = xBar := (sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm ((le_max_right _ _).trans hmax) (norm_nonneg _)))).symm
  rw [isDCCriticalPoint_def, ← hu0]
  rwa [hyx] at huBar

/-- Exact DC criticality is equivalent to `0`-criticality `IsDCEpsCriticalPoint φ g 0 xBar`. -/
theorem isDCCriticalPoint_iff_isDCEpsCriticalPoint_zero :
    IsDCCriticalPoint φ g xBar ↔ IsDCEpsCriticalPoint φ g 0 xBar := by
  refine ⟨fun h ↦ ?_, isDCCriticalPoint_of_isDCEpsCriticalPoint_zero⟩
  rw [isDCCriticalPoint_def] at h
  rw [isDCEpsCriticalPoint_def]
  exact ⟨xBar, (isDCEpsCriticalPointWith_def _ _ _ _ _).mpr ⟨0, h, by simp⟩⟩

/-- Every `ε`-critical point is a nearly `ε`-critical point (taking `y₁ = x̄`). -/
theorem IsDCEpsCriticalPoint.isDCNearlyEpsCriticalPoint
    (h : IsDCEpsCriticalPoint φ g ε xBar) :
    IsDCNearlyEpsCriticalPoint φ g ε xBar := by
  rw [isDCEpsCriticalPoint_def] at h
  rcases h with ⟨yBar, hyBar⟩
  rw [isDCEpsCriticalPointWith_def] at hyBar
  rcases hyBar with ⟨uBar, huBar, hmax⟩
  rw [isDCNearlyEpsCriticalPoint_def]
  refine ⟨xBar, yBar, uBar, huBar, ?_⟩
  simpa [sub_self, norm_zero, max_eq_right (norm_nonneg _)] using hmax

/-- Nearly `0`-criticality is equivalent to exact DC criticality. -/
theorem isDCNearlyEpsCriticalPoint_zero_iff :
    IsDCNearlyEpsCriticalPoint φ g 0 xBar ↔ IsDCCriticalPoint φ g xBar := by
  constructor
  · intro h
    rw [isDCNearlyEpsCriticalPoint_def] at h
    rcases h with ⟨y₁, y₂, uBar, huBar, hmax⟩
    have hu0 : uBar = 0 :=
      norm_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hmax) (norm_nonneg _))
    have hy1 : y₁ = xBar := (sub_eq_zero.mp <| norm_eq_zero.mp <| le_antisymm
      ((le_max_left _ _).trans ((le_max_right _ _).trans hmax)) (norm_nonneg _)).symm
    have hy2 : y₂ = xBar := (sub_eq_zero.mp <| norm_eq_zero.mp <| le_antisymm
      ((le_max_right _ _).trans ((le_max_right _ _).trans hmax)) (norm_nonneg _)).symm
    rw [isDCCriticalPoint_def, ← hu0]
    rwa [hy1, hy2] at huBar
  · intro h
    exact (isDCCriticalPoint_iff_isDCEpsCriticalPoint_zero.mp h).isDCNearlyEpsCriticalPoint

end Criticality

/-! ### Extended-Real Weakly Convex Moreau Envelope & Subdifferential API -/

section WeakConvexERealMoreau

variable {n : ℕ}

private lemma ereal_sub_neg_coe (a : EReal) (r : ℝ) :
    a - ((-r : ℝ) : EReal) = a + (r : EReal) := by
  induction a using EReal.rec with
  | bot => simp
  | top => simp
  | coe s => rw [← EReal.coe_sub, ← EReal.coe_add, sub_neg_eq_add]

private lemma isProper_add_quad {φ : PrimalSpace n → EReal} (hφ : TauCeti.IsProper φ) (c : ℝ) :
    TauCeti.IsProper (fun y ↦ φ y + ((c * ‖y‖ ^ 2 : ℝ) : EReal)) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · rcases eq_or_ne (φ y) ⊤ with hyt | hyt
    · rw [hyt, EReal.top_add_coe]; exact top_ne_bot
    · rw [← EReal.coe_toReal hyt (hφ.ne_bot y), ← EReal.coe_add]; exact EReal.coe_ne_bot _
  · obtain ⟨x₀, hx₀⟩ := hφ.exists_ne_top
    refine ⟨x₀, ?_⟩
    rw [← EReal.coe_toReal hx₀ (hφ.ne_bot x₀), ← EReal.coe_add]
    exact EReal.coe_ne_top _

private lemma lowerSemicontinuous_add_quad {φ : PrimalSpace n → EReal}
    (hlsc : LowerSemicontinuous φ) (c : ℝ) :
    LowerSemicontinuous (fun y ↦ φ y + ((c * ‖y‖ ^ 2 : ℝ) : EReal)) := by
  have hcont : Continuous (fun y : PrimalSpace n ↦ ((c * ‖y‖ ^ 2 : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp (continuous_const.mul (continuous_norm.pow 2))
  exact hlsc.add' hcont.lowerSemicontinuous fun _ ↦
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))

private lemma shifted_convex_data {m_φ : ℝ} {φ : PrimalSpace n → EReal}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ) (hwc : IsWeaklyConvexEReal m_φ φ) :
    let ψ : PrimalSpace n → EReal := fun y ↦ φ y + ((m_φ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)
    TauCeti.IsProper ψ ∧ Convex ℝ {p : PrimalSpace n × ℝ | ψ p.1 ≤ p.2} ∧ LowerSemicontinuous ψ :=
  ⟨isProper_add_quad hφ (m_φ / 2),
    by simpa only [VariationalAnalysis.epigraph_def] using (isWeaklyConvexEReal_def m_φ φ).mp hwc,
    lowerSemicontinuous_add_quad hlsc (m_φ / 2)⟩

private lemma epigraph_add_quad_eq {φ : PrimalSpace n → EReal} (m_φ : ℝ) :
    {p : PrimalSpace n × ℝ |
        φ p.1 - (((-m_φ) / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal)} =
      VariationalAnalysis.epigraph fun y ↦ φ y + ((m_φ / 2 * ‖y‖ ^ 2 : ℝ) : EReal) := by
  ext ⟨y, t⟩
  rw [VariationalAnalysis.mem_epigraph_iff]
  have hid : (-m_φ) / 2 * ‖y‖ ^ 2 = -(m_φ / 2 * ‖y‖ ^ 2) := by ring
  change φ y - (((-m_φ) / 2 * ‖y‖ ^ 2 : ℝ) : EReal) ≤ (t : EReal) ↔ _
  rw [hid, ereal_sub_neg_coe]

/-- `0`-weak convexity of an extended-real functional is convexity of its epigraph. -/
theorem isWeaklyConvexEReal_zero_iff (g : PrimalSpace n → EReal) :
    IsWeaklyConvexEReal 0 g ↔ Convex ℝ (VariationalAnalysis.epigraph g) := by
  rw [isWeaklyConvexEReal_def]
  simp [zero_div, zero_mul, EReal.coe_zero, add_zero]

/-- Characterization of `IsWeaklyConvexEReal` in terms of `TauCeti.GeodesicallyConvex`. -/
theorem isWeaklyConvexEReal_iff_geodesicallyConvex {m_φ : ℝ} {φ : PrimalSpace n → EReal}
    (hbot : ∀ z, φ z ≠ ⊥) :
    IsWeaklyConvexEReal m_φ φ ↔ TauCeti.GeodesicallyConvex (-m_φ) φ := by
  rw [isWeaklyConvexEReal_def, TauCeti.geodesicallyConvex_iff_convex_epigraph_sub hbot,
    epigraph_add_quad_eq]

/-- For an `m_φ`-weakly convex extended-real function `φ`, the general (limiting) subdifferential
coincides with `TauCeti.strongSubdifferential (-m_φ) φ`. -/
theorem generalSubdiff_eq_strongSubdifferential_of_isWeaklyConvexEReal {m_φ : ℝ}
    {φ : PrimalSpace n → EReal} (hwc : IsWeaklyConvexEReal m_φ φ) (x : PrimalSpace n) :
    generalSubdiff φ x = TauCeti.strongSubdifferential (-m_φ) φ x := by
  let ψ : PrimalSpace n → EReal := fun y ↦ φ y + ((m_φ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)
  have hconv_ψ : Convex ℝ {p : PrimalSpace n × ℝ | ψ p.1 ≤ (p.2 : EReal)} := by
    simpa only [ψ, VariationalAnalysis.epigraph_def] using (isWeaklyConvexEReal_def m_φ φ).mp hwc
  have hq_diff : ContDiffAt ℝ 1 (fun y : PrimalSpace n ↦ m_φ / 2 * ‖y‖ ^ 2) x :=
    (contDiff_const.mul (contDiff_norm_sq (𝕜 := ℝ))).contDiffAt
  have hq_has : HasFDerivAt (fun y : PrimalSpace n ↦ m_φ / 2 * ‖y‖ ^ 2)
      (innerSL ℝ (m_φ • x)) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (m_φ / 2)
    convert h using 1
    ext v
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, real_inner_smul_left]
    ring
  ext v
  rw [mem_generalSubdiff_iff, mem_innerLimitingSubdiff_iff]
  have hshift :
      innerSL ℝ v ∈ limitingSubdiff φ x ↔ innerSL ℝ (v + m_φ • x) ∈ limitingSubdiff ψ x := by
    have heq := VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
      (φ := φ) (x := x) (ξ := innerSL ℝ (v + m_φ • x)) hq_diff
    rw [hq_has.fderiv, show innerSL ℝ (v + m_φ • x) - innerSL ℝ (m_φ • x) = innerSL ℝ v by
      rw [map_add, add_sub_cancel_right]] at heq
    exact heq.symm
  have hdual : innerSL ℝ (v + m_φ • x) ∈ limitingSubdiff ψ x ↔
      v + m_φ • x ∈ TauCeti.subdifferential (innerₗ (PrimalSpace n)) ψ x := by
    have hto : innerSL ℝ (v + m_φ • x) =
        InnerProductSpace.toDual ℝ (PrimalSpace n) (v + m_φ • x) := by ext w; rfl
    rw [hto]
    exact VariationalAnalysis.toDual_mem_limitingSubdiff_iff_mem_subdifferential hconv_ψ
  have hstrong : v ∈ TauCeti.strongSubdifferential (-m_φ) φ x ↔
      v + m_φ • x ∈ TauCeti.subdifferential (innerₗ (PrimalSpace n)) ψ x := by
    rw [TauCeti.mem_strongSubdifferential_iff_mem_subdifferential_sub]
    have hv : v - (-m_φ) • x = v + m_φ • x := by rw [neg_smul, sub_neg_eq_add]
    have hψ : (fun z : PrimalSpace n ↦ φ z - (((-m_φ) / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) = ψ := by
      funext z
      rw [show (-m_φ) / 2 * ‖z‖ ^ 2 = -(m_φ / 2 * ‖z‖ ^ 2) by ring, ereal_sub_neg_coe]
    rw [hv, hψ]
  exact hshift.trans (hdual.trans hstrong.symm)

/-- For a convex extended-real function `g`, `generalSubdiff g x` equals the convex
subdifferential `TauCeti.subdifferential (innerₗ _) g x`. -/
theorem generalSubdiff_eq_subdifferential_of_convex {g : PrimalSpace n → EReal}
    (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g)) (x : PrimalSpace n) :
    generalSubdiff g x = TauCeti.subdifferential (innerₗ (PrimalSpace n)) g x := by
  rw [generalSubdiff_eq_strongSubdifferential_of_isWeaklyConvexEReal
    ((isWeaklyConvexEReal_zero_iff g).mpr hg_conv) x, neg_zero, TauCeti.strongSubdifferential_zero]

private lemma penalized_eq_shifted_weak_ereal {m_φ μ : ℝ} {φ : PrimalSpace n → EReal}
    (hφ : TauCeti.IsProper φ) (hμ : 0 < μ) (hmμ : m_φ * μ < 1) (z y : PrimalSpace n) :
    φ y + (edist z y ^ 2 / (2 * (μ.toNNReal : ℝ≥0∞)) : ℝ≥0∞) =
      (φ y + ((m_φ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) +
        (edist ((1 - m_φ * μ)⁻¹ • z) y ^ 2 /
          (2 * ((Real.toNNReal (μ / (1 - m_φ * μ)) : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞) -
        ((m_φ / (2 * (1 - m_φ * μ)) * ‖z‖ ^ 2 : ℝ) : EReal) := by
  set α : ℝ := 1 - m_φ * μ
  have hα : 0 < α := sub_pos.mpr hmμ
  set τ : ℝ≥0 := μ.toNNReal
  have hτ : 0 < τ := Real.toNNReal_pos.mpr hμ
  have hτ_coe : (τ : ℝ) = μ := Real.coe_toNNReal μ hμ.le
  set σ : ℝ≥0 := Real.toNNReal (μ / α)
  have hσ : 0 < σ := Real.toNNReal_pos.mpr (div_pos hμ hα)
  have hσ_coe : (σ : ℝ) = μ / α := Real.coe_toNNReal _ (div_pos hμ hα).le
  set z' : PrimalSpace n := α⁻¹ • z
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hσ, dist_eq_norm, dist_eq_norm, hτ_coe, hσ_coe]
  have halg : ‖z - y‖ ^ 2 / (2 * μ) =
      m_φ / 2 * ‖y‖ ^ 2 + ‖z' - y‖ ^ 2 / (2 * (μ / α)) - m_φ / (2 * α) * ‖z‖ ^ 2 := by
    have hsum_eq : -(m_φ / 2) + (2 * μ)⁻¹ = α / (2 * μ) := by
      dsimp [α]; field_simp [hμ.ne']; ring
    have hcs := TauCeti.mul_norm_sq_add_mul_norm_sub_sq (a := -(m_φ / 2)) (b := (2 * μ)⁻¹)
      (hsum_eq ▸ div_ne_zero hα.ne' (by positivity)) z y
    have h1 : (2 * μ)⁻¹ / (-(m_φ / 2) + (2 * μ)⁻¹) = α⁻¹ := by
      rw [hsum_eq]; field_simp [hμ.ne', hα.ne']
    have h2 : -(m_φ / 2) * (2 * μ)⁻¹ / (-(m_φ / 2) + (2 * μ)⁻¹) = -(m_φ / (2 * α)) := by
      rw [hsum_eq]; field_simp [hμ.ne', hα.ne']
    have h3 : -(m_φ / 2) + (2 * μ)⁻¹ = (2 * (μ / α))⁻¹ := by
      rw [hsum_eq]; field_simp [hμ.ne', hα.ne']
    rw [h1, h2, h3, norm_sub_rev y z'] at hcs
    linarith [show (2 * (μ / α))⁻¹ * ‖z' - y‖ ^ 2 = ‖z' - y‖ ^ 2 / (2 * (μ / α)) by ring,
      show (2 * μ)⁻¹ * ‖z - y‖ ^ 2 = ‖z - y‖ ^ 2 / (2 * μ) by ring]
  rcases eq_or_ne (φ y) ⊤ with hyt | hyt
  · simp only [hyt, EReal.top_add_coe, EReal.top_sub_coe]
  · rw [← EReal.coe_toReal hyt (hφ.ne_bot y), ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    linarith

/-- Unique existence of the proximal resolvent for proper lsc `m_φ`-weakly convex `φ` when
`0 < μ` and `m_φ * μ < 1`. -/
theorem existsUnique_mem_moreauYosidaResolvent_of_isWeaklyConvexEReal {m_φ μ : ℝ}
    {φ : PrimalSpace n → EReal} (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hwc : IsWeaklyConvexEReal m_φ φ) (hμ : 0 < μ) (hmμ : m_φ * μ < 1) (z : PrimalSpace n) :
    ∃! p : PrimalSpace n, p ∈ TauCeti.moreauYosidaResolvent φ μ.toNNReal z := by
  have hgc := (isWeaklyConvexEReal_iff_geodesicallyConvex hφ.ne_bot).mp hwc
  have hlamτ : 0 < 1 + (-m_φ) * (μ.toNNReal : ℝ) := by
    rw [Real.coe_toNNReal μ hμ.le]; linarith
  exact TauCeti.existsUnique_mem_moreauYosidaResolvent_of_geodesicallyConvex
    hφ hlsc hgc (Real.toNNReal_pos.mpr hμ) hlamτ z

/-- `proxOp μ φ z` belongs to `TauCeti.moreauYosidaResolvent φ μ.toNNReal z`. -/
theorem proxOp_mem_resolvent_of_isWeaklyConvexEReal {m_φ μ : ℝ}
    {φ : PrimalSpace n → EReal} (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hwc : IsWeaklyConvexEReal m_φ φ) (hμ : 0 < μ) (hmμ : m_φ * μ < 1) (z : PrimalSpace n) :
    proxOp μ φ z ∈ TauCeti.moreauYosidaResolvent φ μ.toNNReal z := by
  rw [proxOp_def]
  exact TauCeti.proximalMap_mem_of_nonempty
    (existsUnique_mem_moreauYosidaResolvent_of_isWeaklyConvexEReal hφ hlsc hwc hμ hmμ z).exists

private lemma moreauYosida_eq_shifted_weak_ereal {m_φ μ : ℝ} {φ : PrimalSpace n → EReal}
    (hφ : TauCeti.IsProper φ) (hμ : 0 < μ) (hmμ : m_φ * μ < 1) (z : PrimalSpace n) :
    TauCeti.moreauYosida φ μ.toNNReal z =
      TauCeti.moreauYosida (fun y ↦ φ y + ((m_φ / 2 * ‖y‖ ^ 2 : ℝ) : EReal))
        (Real.toNNReal (μ / (1 - m_φ * μ))) ((1 - m_φ * μ)⁻¹ • z) -
        ((m_φ / (2 * (1 - m_φ * μ)) * ‖z‖ ^ 2 : ℝ) : EReal) := by
  let ψ : PrimalSpace n → EReal := fun y ↦ φ y + ((m_φ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)
  set σ : ℝ≥0 := Real.toNNReal (μ / (1 - m_φ * μ))
  set z' : PrimalSpace n := (1 - m_φ * μ)⁻¹ • z
  set c : ℝ := m_φ / (2 * (1 - m_φ * μ)) * ‖z‖ ^ 2
  rw [TauCeti.moreauYosida_eq_iInf, TauCeti.moreauYosida_eq_iInf]
  refine le_antisymm ?_ (le_iInf fun y ↦ ?_)
  · have hle : (⨅ w : PrimalSpace n, φ w + (edist z w ^ 2 / (2 * (μ.toNNReal : ℝ≥0∞)) : ℝ≥0∞)) +
        (c : EReal) ≤
        ⨅ w : PrimalSpace n, ψ w + (edist z' w ^ 2 / (2 * (σ : ℝ≥0∞)) : ℝ≥0∞) := by
      refine le_iInf fun y ↦ ?_
      have hi := iInf_le (fun w : PrimalSpace n ↦
        φ w + (edist z w ^ 2 / (2 * (μ.toNNReal : ℝ≥0∞)) : ℝ≥0∞)) y
      rw [penalized_eq_shifted_weak_ereal hφ hμ hmμ z y] at hi
      exact (add_le_add_left hi (c : EReal)).trans_eq EReal.sub_add_cancel
    have hsub := EReal.sub_le_sub hle (le_refl (c : EReal))
    rwa [show ∀ a : EReal, a + (c : EReal) - (c : EReal) = a from fun a ↦ by
      rw [sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel,
        EReal.coe_zero, add_zero]] at hsub
  · rw [penalized_eq_shifted_weak_ereal hφ hμ hmμ z y]
    exact EReal.sub_le_sub
      (iInf_le (fun w : PrimalSpace n ↦ ψ w + (edist z' w ^ 2 / (2 * (σ : ℝ≥0∞)) : ℝ≥0∞)) y)
      le_rfl

/-- Shifted identity for `moreauEnv μ φ z` of an `m_φ`-weakly convex extended-real function. -/
theorem moreauEnv_eq_shifted_of_isWeaklyConvexEReal {m_φ μ : ℝ} {φ : PrimalSpace n → EReal}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hwc : IsWeaklyConvexEReal m_φ φ) (hμ : 0 < μ) (hmμ : m_φ * μ < 1) (z : PrimalSpace n) :
    moreauEnv μ φ z =
      TauCeti.moreauEnvelope (fun y ↦ φ y + ((m_φ / 2 * ‖y‖ ^ 2 : ℝ) : EReal))
        (Real.toNNReal (μ / (1 - m_φ * μ))) ((1 - m_φ * μ)⁻¹ • z) -
        m_φ / (2 * (1 - m_φ * μ)) * ‖z‖ ^ 2 := by
  obtain ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := shifted_convex_data hφ hlsc hwc
  have hσ : 0 < Real.toNNReal (μ / (1 - m_φ * μ)) :=
    Real.toNNReal_pos.mpr (div_pos hμ (sub_pos.mpr hmμ))
  rw [moreauEnv_def, TauCeti.moreauEnvelope_def, moreauYosida_eq_shifted_weak_ereal hφ hμ hmμ z,
    ← TauCeti.coe_moreauEnvelope_eq_moreauYosida hψ_prop hψ_conv hψ_lsc hσ _,
    ← EReal.coe_sub, EReal.toReal_coe]

/-- Shifted identity for `proxOp μ φ z` of an `m_φ`-weakly convex extended-real function. -/
theorem proxOp_eq_shifted_of_isWeaklyConvexEReal {m_φ μ : ℝ} {φ : PrimalSpace n → EReal}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hwc : IsWeaklyConvexEReal m_φ φ) (hμ : 0 < μ) (hmμ : m_φ * μ < 1) (z : PrimalSpace n) :
    proxOp μ φ z =
      TauCeti.proximalMap (fun y ↦ φ y + ((m_φ / 2 * ‖y‖ ^ 2 : ℝ) : EReal))
        (Real.toNNReal (μ / (1 - m_φ * μ))) ((1 - m_φ * μ)⁻¹ • z) := by
  obtain ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := shifted_convex_data hφ hlsc hwc
  set σ : ℝ≥0 := Real.toNNReal (μ / (1 - m_φ * μ))
  set z' : PrimalSpace n := (1 - m_φ * μ)⁻¹ • z
  have hσ : 0 < σ := Real.toNNReal_pos.mpr (div_pos hμ (sub_pos.mpr hmμ))
  have hres : TauCeti.moreauYosidaResolvent φ μ.toNNReal z =
      TauCeti.moreauYosidaResolvent (fun y ↦ φ y + ((m_φ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) σ z' := by
    ext p
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn,
      TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
    refine forall_congr' fun y ↦ ?_
    rw [penalized_eq_shifted_weak_ereal hφ hμ hmμ z p,
      penalized_eq_shifted_weak_ereal hφ hμ hmμ z y]
    set c : EReal := ((m_φ / (2 * (1 - m_φ * μ)) * ‖z‖ ^ 2 : ℝ) : EReal)
    exact ⟨fun h ↦ by
        have h' := add_le_add_left h c; rwa [EReal.sub_add_cancel, EReal.sub_add_cancel] at h',
      fun h ↦ EReal.sub_le_sub h le_rfl⟩
  have huniq := existsUnique_mem_moreauYosidaResolvent_of_isWeaklyConvexEReal hφ hlsc hwc hμ hmμ z
  refine huniq.unique (proxOp_mem_resolvent_of_isWeaklyConvexEReal hφ hlsc hwc hμ hmμ z) ?_
  rw [hres]
  exact TauCeti.proximalMap_mem_moreauYosidaResolvent hψ_prop hψ_conv hψ_lsc hσ z'

/-- Real coercion of `moreauEnv μ φ z` equals `TauCeti.moreauYosida φ μ.toNNReal z`. -/
theorem coe_moreauEnv_eq_moreauYosida_of_isWeaklyConvexEReal {m_φ μ : ℝ}
    {φ : PrimalSpace n → EReal} (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hwc : IsWeaklyConvexEReal m_φ φ) (hμ : 0 < μ) (hmμ : m_φ * μ < 1) (z : PrimalSpace n) :
    ((moreauEnv μ φ z : ℝ) : EReal) = TauCeti.moreauYosida φ μ.toNNReal z := by
  obtain ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := shifted_convex_data hφ hlsc hwc
  have hσ : 0 < Real.toNNReal (μ / (1 - m_φ * μ)) :=
    Real.toNNReal_pos.mpr (div_pos hμ (sub_pos.mpr hmμ))
  rw [moreauEnv_eq_shifted_of_isWeaklyConvexEReal hφ hlsc hwc hμ hmμ z, EReal.coe_sub,
    TauCeti.coe_moreauEnvelope_eq_moreauYosida hψ_prop hψ_conv hψ_lsc hσ _,
    moreauYosida_eq_shifted_weak_ereal hφ hμ hmμ z]

/-- The proximal point `proxOp μ φ z` lies in the effective domain of `φ`. -/
theorem apply_proxOp_ne_top_of_isWeaklyConvexEReal {m_φ μ : ℝ} {φ : PrimalSpace n → EReal}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hwc : IsWeaklyConvexEReal m_φ φ) (hμ : 0 < μ) (hmμ : m_φ * μ < 1) (z : PrimalSpace n) :
    φ (proxOp μ φ z) ≠ ⊤ :=
  TauCeti.apply_ne_top_of_mem_moreauYosidaResolvent
    (proxOp_mem_resolvent_of_isWeaklyConvexEReal hφ hlsc hwc hμ hmμ z)
    (TauCeti.moreauYosida_ne_top_of_isProper hφ (Real.toNNReal_pos.mpr hμ) z)

/-- Attainment identity for `moreauEnv μ φ z` at `proxOp μ φ z`. -/
theorem moreauEnv_eq_toReal_add_div_of_isWeaklyConvexEReal {m_φ μ : ℝ}
    {φ : PrimalSpace n → EReal} (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hwc : IsWeaklyConvexEReal m_φ φ) (hμ : 0 < μ) (hmμ : m_φ * μ < 1) (z : PrimalSpace n) :
    moreauEnv μ φ z = (φ (proxOp μ φ z)).toReal + ‖z - proxOp μ φ z‖ ^ 2 / (2 * μ) := by
  have hp := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.mp
    (proxOp_mem_resolvent_of_isWeaklyConvexEReal hφ hlsc hwc hμ hmμ z)).2
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (Real.toNNReal_pos.mpr hμ), dist_eq_norm,
    Real.coe_toNNReal μ hμ.le,
    ← EReal.coe_toReal (apply_proxOp_ne_top_of_isWeaklyConvexEReal hφ hlsc hwc hμ hmμ z)
      (hφ.ne_bot _), ← EReal.coe_add,
    ← coe_moreauEnv_eq_moreauYosida_of_isWeaklyConvexEReal hφ hlsc hwc hμ hmμ z,
    EReal.coe_eq_coe_iff] at hp
  exact hp.symm

/-- Real quadratic upper bound for `moreauEnv μ φ z` at any `x ∈ dom φ`. -/
theorem moreauEnv_le_toReal_add_div_of_isWeaklyConvexEReal {m_φ μ : ℝ}
    {φ : PrimalSpace n → EReal} (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hwc : IsWeaklyConvexEReal m_φ φ) (hμ : 0 < μ) (hmμ : m_φ * μ < 1)
    (z : PrimalSpace n) {x : PrimalSpace n} (hx : φ x ≠ ⊤) :
    moreauEnv μ φ z ≤ (φ x).toReal + ‖z - x‖ ^ 2 / (2 * μ) := by
  have hle := TauCeti.moreauYosida_le φ μ.toNNReal (edist_ne_top z x)
  rwa [← coe_moreauEnv_eq_moreauYosida_of_isWeaklyConvexEReal hφ hlsc hwc hμ hmμ z,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (Real.toNNReal_pos.mpr hμ), dist_eq_norm,
    Real.coe_toNNReal μ hμ.le, ← EReal.coe_toReal hx (hφ.ne_bot x), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hle

/-- Global minimization sandwich:
`inf φ ≤ φ (prox_{μ φ}(z)) ≤ 𝓜_{μ φ}(z) ≤ φ(z)` for every `z`. -/
theorem global_bound {m_φ μ : ℝ} {φ : PrimalSpace n → EReal}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hwc : IsWeaklyConvexEReal m_φ φ) (hμ : 0 < μ) (hmμ : m_φ * μ < 1) (z : PrimalSpace n) :
    sInf (Set.range φ) ≤ φ (proxOp μ φ z) ∧
      φ (proxOp μ φ z) ≤ ((moreauEnv μ φ z : ℝ) : EReal) ∧
      ((moreauEnv μ φ z : ℝ) : EReal) ≤ φ z := by
  refine ⟨sInf_le (Set.mem_range_self _), ?_, ?_⟩
  · have hnn : 0 ≤ ‖z - proxOp μ φ z‖ ^ 2 / (2 * μ) := by positivity
    rw [← EReal.coe_toReal (apply_proxOp_ne_top_of_isWeaklyConvexEReal hφ hlsc hwc hμ hmμ z)
      (hφ.ne_bot _), EReal.coe_le_coe_iff,
      moreauEnv_eq_toReal_add_div_of_isWeaklyConvexEReal hφ hlsc hwc hμ hmμ z]
    linarith
  · rw [coe_moreauEnv_eq_moreauYosida_of_isWeaklyConvexEReal hφ hlsc hwc hμ hmμ z]
    exact TauCeti.moreauYosida_le_self φ μ.toNNReal z

/-- Real-valued global bound `φ(prox_{μ φ}(z)) ≤ 𝓜_{μ φ}(z) ≤ φ(z)` when `z ∈ dom φ`. -/
theorem global_bound_toReal {m_φ μ : ℝ} {φ : PrimalSpace n → EReal}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hwc : IsWeaklyConvexEReal m_φ φ) (hμ : 0 < μ) (hmμ : m_φ * μ < 1)
    {z : PrimalSpace n} (hz : φ z ≠ ⊤) :
    (φ (proxOp μ φ z)).toReal ≤ moreauEnv μ φ z ∧ moreauEnv μ φ z ≤ (φ z).toReal := by
  have hb := global_bound hφ hlsc hwc hμ hmμ z
  have h1 := hb.2.1; have h2 := hb.2.2
  rw [← EReal.coe_toReal (apply_proxOp_ne_top_of_isWeaklyConvexEReal hφ hlsc hwc hμ hmμ z)
    (hφ.ne_bot _), EReal.coe_le_coe_iff] at h1
  rw [← EReal.coe_toReal hz (hφ.ne_bot z), EReal.coe_le_coe_iff] at h2
  exact ⟨h1, h2⟩

/-- `proxOp μ φ` is `(1 - m_φ * μ)⁻¹`-Lipschitz continuous on `PrimalSpace n`. -/
theorem lipschitzWith_proxOp_of_isWeaklyConvexEReal {m_φ μ : ℝ} {φ : PrimalSpace n → EReal}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hwc : IsWeaklyConvexEReal m_φ φ) (hμ : 0 < μ) (hmμ : m_φ * μ < 1) :
    LipschitzWith (Real.toNNReal (1 - m_φ * μ)⁻¹) (proxOp μ φ) := by
  obtain ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := shifted_convex_data hφ hlsc hwc
  set α : ℝ := 1 - m_φ * μ
  have hα : 0 < α := sub_pos.mpr hmμ
  have hσ : 0 < Real.toNNReal (μ / α) := Real.toNNReal_pos.mpr (div_pos hμ hα)
  have hprox_lip := TauCeti.lipschitzWith_proximalMap hψ_prop hψ_conv hψ_lsc hσ
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hα.le),
    proxOp_eq_shifted_of_isWeaklyConvexEReal hφ hlsc hwc hμ hmμ z₁,
    proxOp_eq_shifted_of_isWeaklyConvexEReal hφ hlsc hwc hμ hmμ z₂]
  have h1 := hprox_lip.dist_le_mul (α⁻¹ • z₁) (α⁻¹ • z₂)
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hα.le)] using h1

/-- Fréchet gradient of `moreauEnv μ φ` for proper lsc `m_φ`-weakly convex `φ`. -/
theorem hasGradientAt_moreauEnv_of_isWeaklyConvexEReal {m_φ μ : ℝ} {φ : PrimalSpace n → EReal}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hwc : IsWeaklyConvexEReal m_φ φ) (hμ : 0 < μ) (hmμ : m_φ * μ < 1) (z : PrimalSpace n) :
    HasGradientAt (moreauEnv μ φ) (μ⁻¹ • (z - proxOp μ φ z)) z := by
  obtain ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := shifted_convex_data hφ hlsc hwc
  set α : ℝ := 1 - m_φ * μ; have hα : 0 < α := sub_pos.mpr hmμ
  set σ : ℝ≥0 := Real.toNNReal (μ / α)
  have hσ : 0 < σ := Real.toNNReal_pos.mpr (div_pos hμ hα)
  have hσ_coe : (σ : ℝ) = μ / α := Real.coe_toNNReal _ (div_pos hμ hα).le
  have hcomp := (TauCeti.hasGradientAt_moreauEnvelope hψ_prop hψ_conv hψ_lsc hσ
    (α⁻¹ • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul α⁻¹)
  have hquad : HasFDerivAt (fun y : PrimalSpace n ↦ m_φ / (2 * α) * ‖y‖ ^ 2)
      (InnerProductSpace.toDual ℝ (PrimalSpace n) ((m_φ / α) • z)) z := by
    have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (m_φ / (2 * α))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    field_simp [hα.ne']
  rw [show moreauEnv μ φ =
      (TauCeti.moreauEnvelope (fun y ↦ φ y + ((m_φ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) σ ∘ (α⁻¹ • ·)) -
        (fun y ↦ m_φ / (2 * α) * ‖y‖ ^ 2) from
      funext fun y ↦ moreauEnv_eq_shifted_of_isWeaklyConvexEReal hφ hlsc hwc hμ hmμ y,
    hasGradientAt_iff_hasFDerivAt]
  convert hcomp.sub hquad using 1
  rw [proxOp_eq_shifted_of_isWeaklyConvexEReal hφ hlsc hwc hμ hmμ z]
  set p := TauCeti.proximalMap (fun y ↦ φ y + ((m_φ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) σ (α⁻¹ • z)
  ext d
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    real_inner_smul_right, inner_sub_left]
  have hα_ne : α ≠ 0 := hα.ne'; have hμ_ne : μ ≠ 0 := hμ.ne'; rw [hσ_coe]
  have hc1 : (μ / α)⁻¹ * (α⁻¹ * α⁻¹) - m_φ / α = μ⁻¹ := by
    have : α + m_φ * μ = 1 := by simp only [α]; ring
    field_simp; linarith
  have hc2 : (μ / α)⁻¹ * α⁻¹ = μ⁻¹ := by field_simp
  linear_combination -⟪z, d⟫ * hc1 + ⟪p, d⟫ * hc2

/-- Gradient formula `∇ (moreauEnv μ φ) z = μ⁻¹ • (z - proxOp μ φ z)`. -/
theorem gradient_moreauEnv_of_isWeaklyConvexEReal {m_φ μ : ℝ} {φ : PrimalSpace n → EReal}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hwc : IsWeaklyConvexEReal m_φ φ) (hμ : 0 < μ) (hmμ : m_φ * μ < 1) (z : PrimalSpace n) :
    ∇ (moreauEnv μ φ) z = μ⁻¹ • (z - proxOp μ φ z) :=
  (hasGradientAt_moreauEnv_of_isWeaklyConvexEReal hφ hlsc hwc hμ hmμ z).gradient

/-- `moreauEnv μ φ` is continuously differentiable (`C¹`) on `PrimalSpace n`. -/
theorem contDiff_one_moreauEnv_of_isWeaklyConvexEReal {m_φ μ : ℝ} {φ : PrimalSpace n → EReal}
    (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hwc : IsWeaklyConvexEReal m_φ φ) (hμ : 0 < μ) (hmμ : m_φ * μ < 1) :
    ContDiff ℝ 1 (moreauEnv μ φ) := by
  refine contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun z ↦ InnerProductSpace.toDual ℝ (PrimalSpace n) (μ⁻¹ • (z - proxOp μ φ z)), ?_, ?_⟩
  · have hprox_cont := (lipschitzWith_proxOp_of_isWeaklyConvexEReal hφ hlsc hwc hμ hmμ).continuous
    exact (InnerProductSpace.toDual ℝ (PrimalSpace n)).continuous.comp
      ((continuous_id.sub hprox_cont).const_smul μ⁻¹)
  · intro z
    exact (hasGradientAt_moreauEnv_of_isWeaklyConvexEReal hφ hlsc hwc hμ hmμ z).hasFDerivAt

/-- Proximal optimality inclusion `μ⁻¹ • (z - proxOp μ φ z) ∈ ∂φ(proxOp μ φ z)`. -/
theorem smul_sub_proxOp_mem_generalSubdiff_of_isWeaklyConvexEReal {m_φ μ : ℝ}
    {φ : PrimalSpace n → EReal} (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hwc : IsWeaklyConvexEReal m_φ φ) (hμ : 0 < μ) (hmμ : m_φ * μ < 1) (z : PrimalSpace n) :
    μ⁻¹ • (z - proxOp μ φ z) ∈ generalSubdiff φ (proxOp μ φ z) := by
  rw [generalSubdiff_eq_strongSubdifferential_of_isWeaklyConvexEReal hwc]
  have hgc := (isWeaklyConvexEReal_iff_geodesicallyConvex hφ.ne_bot).mp hwc
  have hlamτ : 0 < 1 + (-m_φ) * (μ.toNNReal : ℝ) := by
    rw [Real.coe_toNNReal μ hμ.le]; linarith
  have hres := TauCeti.smul_sub_mem_strongSubdifferential_of_mem_moreauYosidaResolvent
    hφ hgc (Real.toNNReal_pos.mpr hμ) hlamτ
    (proxOp_mem_resolvent_of_isWeaklyConvexEReal hφ hlsc hwc hμ hmμ z)
  rwa [Real.coe_toNNReal μ hμ.le] at hres

/-- Proximal-subdifferential fixed-point equivalence:
`v ∈ ∂φ(x) ↔ x = prox_{μ φ}(x + μ v)`. -/
theorem eq_proxOp_add_smul_iff_mem_generalSubdiff_of_isWeaklyConvexEReal {m_φ μ : ℝ}
    {φ : PrimalSpace n → EReal} (hφ : TauCeti.IsProper φ) (hlsc : LowerSemicontinuous φ)
    (hwc : IsWeaklyConvexEReal m_φ φ) (hμ : 0 < μ) (hmμ : m_φ * μ < 1)
    {x v : PrimalSpace n} :
    v ∈ generalSubdiff φ x ↔ x = proxOp μ φ (x + μ • v) := by
  obtain ⟨hψ_prop, hψ_conv, hψ_lsc⟩ := shifted_convex_data hφ hlsc hwc
  set α : ℝ := 1 - m_φ * μ; have hα : 0 < α := sub_pos.mpr hmμ
  set σ : ℝ≥0 := Real.toNNReal (μ / α)
  have hσ : 0 < σ := Real.toNNReal_pos.mpr (div_pos hμ hα)
  have hσ_coe : (σ : ℝ) = μ / α := Real.coe_toNNReal _ (div_pos hμ hα).le
  have hsub1 : v ∈ generalSubdiff φ x ↔
      v + m_φ • x ∈ TauCeti.subdifferential (innerₗ (PrimalSpace n))
        (fun y ↦ φ y + ((m_φ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) x := by
    rw [generalSubdiff_eq_strongSubdifferential_of_isWeaklyConvexEReal hwc,
      TauCeti.mem_strongSubdifferential_iff_mem_subdifferential_sub]
    have hv : v - (-m_φ) • x = v + m_φ • x := by rw [neg_smul, sub_neg_eq_add]
    have hψ : (fun z : PrimalSpace n ↦ φ z - (((-m_φ) / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) =
        fun y ↦ φ y + ((m_φ / 2 * ‖y‖ ^ 2 : ℝ) : EReal) := by
      funext z; rw [show (-m_φ) / 2 * ‖z‖ ^ 2 = -(m_φ / 2 * ‖z‖ ^ 2) by ring, ereal_sub_neg_coe]
    rw [hv, hψ]
  have hvec : (σ : ℝ)⁻¹ • (α⁻¹ • (x + μ • v) - x) = v + m_φ • x := by
    have hμ_ne : μ ≠ 0 := hμ.ne'; have hα_ne : α ≠ 0 := hα.ne'; rw [hσ_coe]
    have hσ_inv : (μ / α)⁻¹ = α * μ⁻¹ := by field_simp
    have h1 : α * μ⁻¹ * α⁻¹ = μ⁻¹ := by field_simp
    have h2 : α * μ⁻¹ = μ⁻¹ - m_φ := by dsimp [α]; field_simp
    rw [hσ_inv, smul_sub, smul_smul, h1, smul_add, smul_smul, inv_mul_cancel₀ hμ_ne, one_smul,
      h2, sub_smul]
    abel
  rw [hsub1, ← hvec, ← TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hψ_prop hψ_conv hσ,
    ← TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hψ_prop hψ_conv hψ_lsc hσ,
    ← proxOp_eq_shifted_of_isWeaklyConvexEReal hφ hlsc hwc hμ hmμ (x + μ • v)]

end WeakConvexERealMoreau

section ConvexMoreau

variable {n : ℕ} {g : PrimalSpace n → EReal} {μ : ℝ}

/-- For proper lsc convex `g`, `moreauEnv μ g` is convex on `PrimalSpace n`. -/
theorem moreauEnv_convexOn_of_convex (hg_prop : TauCeti.IsProper g)
    (hg_lsc : LowerSemicontinuous g) (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) :
    ConvexOn ℝ Set.univ (moreauEnv μ g) := by
  have hepi : Convex ℝ {p : PrimalSpace n × ℝ | g p.1 ≤ p.2} := by
    simpa only [VariationalAnalysis.epigraph_def] using hg_conv
  have h := TauCeti.convexOn_moreauEnvelope hg_prop hepi hg_lsc (Real.toNNReal_pos.mpr hμ)
  simpa only [show moreauEnv μ g = TauCeti.moreauEnvelope g μ.toNNReal from
    funext (moreauEnv_def μ g)] using h

/-- For proper lsc convex `g`, `proxOp μ g` is `1`-Lipschitz continuous. -/
theorem lipschitzWith_proxOp_of_convex (hg_prop : TauCeti.IsProper g)
    (hg_lsc : LowerSemicontinuous g) (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) :
    LipschitzWith 1 (proxOp μ g) := by
  have h := lipschitzWith_proxOp_of_isWeaklyConvexEReal hg_prop hg_lsc
    ((isWeaklyConvexEReal_zero_iff g).mpr hg_conv) hμ (by simp : (0 : ℝ) * μ < 1)
  simpa using h

/-- For proper lsc convex `g`, `proxOp μ g z` lies in `dom g`. -/
theorem apply_proxOp_ne_top_of_convex (hg_prop : TauCeti.IsProper g)
    (hg_lsc : LowerSemicontinuous g) (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) (z : PrimalSpace n) : g (proxOp μ g z) ≠ ⊤ :=
  apply_proxOp_ne_top_of_isWeaklyConvexEReal hg_prop hg_lsc
    ((isWeaklyConvexEReal_zero_iff g).mpr hg_conv) hμ (by simp : (0 : ℝ) * μ < 1) z

/-- Attainment identity for `moreauEnv μ g` when `g` is proper lsc convex. -/
theorem moreauEnv_eq_toReal_add_div_of_convex (hg_prop : TauCeti.IsProper g)
    (hg_lsc : LowerSemicontinuous g) (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) (z : PrimalSpace n) :
    moreauEnv μ g z = (g (proxOp μ g z)).toReal + ‖z - proxOp μ g z‖ ^ 2 / (2 * μ) :=
  moreauEnv_eq_toReal_add_div_of_isWeaklyConvexEReal hg_prop hg_lsc
    ((isWeaklyConvexEReal_zero_iff g).mpr hg_conv) hμ (by simp : (0 : ℝ) * μ < 1) z

/-- Real quadratic upper bound for `moreauEnv μ g` when `g` is proper lsc convex. -/
theorem moreauEnv_le_toReal_add_div_of_convex (hg_prop : TauCeti.IsProper g)
    (hg_lsc : LowerSemicontinuous g) (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) (z : PrimalSpace n) {x : PrimalSpace n} (hx : g x ≠ ⊤) :
    moreauEnv μ g z ≤ (g x).toReal + ‖z - x‖ ^ 2 / (2 * μ) :=
  moreauEnv_le_toReal_add_div_of_isWeaklyConvexEReal hg_prop hg_lsc
    ((isWeaklyConvexEReal_zero_iff g).mpr hg_conv) hμ (by simp : (0 : ℝ) * μ < 1) z hx

/-- Fréchet gradient of `moreauEnv μ g` for proper lsc convex `g`. -/
theorem hasGradientAt_moreauEnv_of_convex (hg_prop : TauCeti.IsProper g)
    (hg_lsc : LowerSemicontinuous g) (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) (z : PrimalSpace n) :
    HasGradientAt (moreauEnv μ g) (μ⁻¹ • (z - proxOp μ g z)) z :=
  hasGradientAt_moreauEnv_of_isWeaklyConvexEReal hg_prop hg_lsc
    ((isWeaklyConvexEReal_zero_iff g).mpr hg_conv) hμ (by simp : (0 : ℝ) * μ < 1) z

/-- Gradient formula `∇ (moreauEnv μ g) z = μ⁻¹ • (z - proxOp μ g z)` for convex `g`. -/
theorem gradient_moreauEnv_of_convex (hg_prop : TauCeti.IsProper g)
    (hg_lsc : LowerSemicontinuous g) (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) (z : PrimalSpace n) :
    ∇ (moreauEnv μ g) z = μ⁻¹ • (z - proxOp μ g z) :=
  (hasGradientAt_moreauEnv_of_convex hg_prop hg_lsc hg_conv hμ z).gradient

/-- `moreauEnv μ g` is `C¹` on `PrimalSpace n` when `g` is proper lsc convex. -/
theorem contDiff_one_moreauEnv_of_convex (hg_prop : TauCeti.IsProper g)
    (hg_lsc : LowerSemicontinuous g) (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) : ContDiff ℝ 1 (moreauEnv μ g) :=
  contDiff_one_moreauEnv_of_isWeaklyConvexEReal hg_prop hg_lsc
    ((isWeaklyConvexEReal_zero_iff g).mpr hg_conv) hμ (by simp : (0 : ℝ) * μ < 1)

/-- Proximal optimality inclusion `μ⁻¹ • (z - proxOp μ g z) ∈ ∂g(proxOp μ g z)` for convex `g`. -/
theorem smul_sub_proxOp_mem_generalSubdiff_of_convex (hg_prop : TauCeti.IsProper g)
    (hg_lsc : LowerSemicontinuous g) (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) (z : PrimalSpace n) :
    μ⁻¹ • (z - proxOp μ g z) ∈ generalSubdiff g (proxOp μ g z) :=
  smul_sub_proxOp_mem_generalSubdiff_of_isWeaklyConvexEReal hg_prop hg_lsc
    ((isWeaklyConvexEReal_zero_iff g).mpr hg_conv) hμ (by simp : (0 : ℝ) * μ < 1) z

/-- Proximal fixed-point characterization `v ∈ ∂g(x) ↔ x = prox_{μ g}(x + μ v)` for convex `g`. -/
theorem eq_proxOp_add_smul_iff_mem_generalSubdiff_of_convex (hg_prop : TauCeti.IsProper g)
    (hg_lsc : LowerSemicontinuous g) (hg_conv : Convex ℝ (VariationalAnalysis.epigraph g))
    (hμ : 0 < μ) {x v : PrimalSpace n} :
    v ∈ generalSubdiff g x ↔ x = proxOp μ g (x + μ • v) :=
  eq_proxOp_add_smul_iff_mem_generalSubdiff_of_isWeaklyConvexEReal hg_prop hg_lsc
    ((isWeaklyConvexEReal_zero_iff g).mpr hg_conv) hμ (by simp : (0 : ℝ) * μ < 1)

end ConvexMoreau

end Papers.arxiv_2605_29635

end
