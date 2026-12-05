module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina Palaisti, "Local Nonconvexity
   Indices for \(C^{1,1}\) Functions via Generalized Hessians", arXiv:2605.08491,
   https://arxiv.org/abs/2605.08491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2605_08491.SpectralIndex

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Calculus.Gradient

/-!
# Generalized Hessian Sets and Interval-Valued Local Nonconvexity Indices

Formalization of Sections 3 and 4 (Definitions 3.1, 4.1, 4.4 and Propositions 3.2, 4.2) of
Marina Palaisti, *Local Nonconvexity Indices for \(C^{1,1}\) Functions via Generalized Hessians*
(`arXiv:2605.08491`).

## Main declarations

* `IsC11On`: local `C^{1,1}` predicate on `EuclideanSpace ℝ (Fin d)`, with `isC11On_def`,
  `isC11On_iff`, `IsC11On.contDiffOn`, `IsC11On.locallyLipschitzOn_gradient`, `IsC11On.mono`,
  `IsC11On.add`, `IsC11On.neg`, `IsC11On.sub`, `IsC11On.smul`, `ContDiffOn.isC11On`, and
  `IsC11On.add_half_mul_norm_sq`.
* `limitingHessian`, `generalizedHessian`: limiting and Clarke generalized Hessian sets, with
  `limitingHessian_def`, `generalizedHessian_def`, `mem_limitingHessian_iff`,
  `limitingHessian_subset_generalizedHessian`, `convex_generalizedHessian`,
  `isClosed_generalizedHessian`, `limitingHessian_congr`, `generalizedHessian_congr`,
  `limitingHessian_eq_image_bouligandJacobian`, `isHermitian_of_mem_limitingHessian`,
  `isSymm_of_mem_limitingHessian`, `isHermitian_of_mem_generalizedHessian`,
  `isSymm_of_mem_generalizedHessian`, `generalizedHessian_eq_convexHull`,
  `generalizedHessian_eq_image_clarkeJacobian`, and `hessianMatrix_mem_generalizedHessian`.
* Basic properties (Proposition 3.2): `nonempty_limitingHessian`, `nonempty_generalizedHessian`,
  `isCompact_limitingHessian`, `isCompact_generalizedHessian`,
  `generalizedHessian_eq_singleton_of_contDiffAt`, `orthMap`, `orthMap_def`, `orthMap_apply`,
  `IsC11On.comp_orthMap`, `hessianMatrix_comp_orthMap`, `limitingHessian_comp_orthMap`, and
  `generalizedHessian_comp_orthMap`.
* Interval-valued local index: `lowerLoc`, `upperLoc`, `locInterval`, `lowerLoc_def`,
  `upperLoc_def`, `locInterval_def`, `mem_locInterval_iff`, `nonneg_lowerLoc`, `nonneg_upperLoc`,
  `nonempty_locInterval`, `isCompact_locInterval`, `bddBelow_locInterval`,
  `bddAbove_locInterval`, `lowerLoc_mem_locInterval`, `upperLoc_mem_locInterval`,
  `lowerLoc_le_upperLoc`, `lowerLoc_le_of_mem`, `le_upperLoc_of_mem`, and `locInterval_eq_Icc`.
* Normalized local indices: `lowerNloc`, `upperNloc`, `lowerConv`, `upperConv`, `lowerNloc_def`,
  `upperNloc_def`, `lowerConv_def`, `upperConv_def`, `lowerNloc_eq_zero_of_subset_singleton`,
  `upperNloc_eq_zero_of_subset_singleton`, `lowerNloc_nonneg`, `upperNloc_nonneg`,
  `lowerNloc_le_one`, `upperNloc_le_one`, `lowerNloc_le_upperNloc`, `lowerConv_nonneg`,
  `upperConv_nonneg`, `lowerConv_le_one`, `upperConv_le_one`, and `lowerConv_le_upperConv`.

## Source correspondence

Corresponds to Sections 3 and 4 of `arXiv:2605.08491`:
* `\label{def:hessian-set}`: `limitingHessian`, `generalizedHessian`,
  `generalizedHessian_eq_image_clarkeJacobian`.
* `\label{prop:hessian-basic}`: `nonempty_generalizedHessian`, `isCompact_generalizedHessian`,
  `convex_generalizedHessian`, `generalizedHessian_eq_singleton_of_contDiffAt`,
  `generalizedHessian_comp_orthMap`.
* `\label{def:interval-index}`: `lowerLoc`, `upperLoc`, `locInterval`.
* `\label{prop:interval}`: `locInterval_eq_Icc`.
* `\label{def:normalized}`: `lowerNloc`, `upperNloc`, `lowerConv`, `upperConv`.
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix InnerProductSpace NNReal

namespace Papers.arxiv_2605_08491

/-! ### Local `C^{1,1}` Predicate and Calculus -/

/-- A real-valued function `h` on `G ⊆ EuclideanSpace ℝ (Fin d)` is of class `C^{1,1}_{loc}` on
`G` when `h` is `C¹` on `G` and `gradient h` is locally Lipschitz on `G`. -/
def IsC11On {d : ℕ} (G : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiffOn ℝ 1 h G ∧ LocallyLipschitzOn G (gradient h)

/-- Definitional unfolding of `IsC11On`. -/
theorem isC11On_def {d : ℕ} (G : Set (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsC11On G h ↔ ContDiffOn ℝ 1 h G ∧ LocallyLipschitzOn G (gradient h) := Iff.rfl

/-- Logical characterization of `IsC11On`. -/
@[simp, grind =]
theorem isC11On_iff {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsC11On G h ↔ ContDiffOn ℝ 1 h G ∧ LocallyLipschitzOn G (gradient h) := Iff.rfl

/-- First-order continuous differentiability extracted from `IsC11On`. -/
theorem IsC11On.contDiffOn {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h) : ContDiffOn ℝ 1 h G := hh.1

/-- Local Lipschitz continuity of `gradient h` extracted from `IsC11On`. -/
theorem IsC11On.locallyLipschitzOn_gradient {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h) :
    LocallyLipschitzOn G (gradient h) := hh.2

/-- Restriction of `IsC11On` to a subset. -/
theorem IsC11On.mono {d : ℕ} {G₁ G₂ : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G₂ h) (hG : G₁ ⊆ G₂) : IsC11On G₁ h :=
  ⟨hh.contDiffOn.mono hG, hh.locallyLipschitzOn_gradient.mono hG⟩

private lemma differentiableAt_of_contDiffOn {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsOpen G) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiffOn ℝ 1 h G)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) : DifferentiableAt ℝ h x :=
  ((hh x hx).differentiableWithinAt one_ne_zero).differentiableAt (hG.mem_nhds hx)

/-- Sum of two `C^{1,1}_{loc}` functions on an open set `G` is `C^{1,1}_{loc}` on `G`. -/
theorem IsC11On.add {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    {h₁ h₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hh₁ : IsC11On G h₁) (hh₂ : IsC11On G h₂)
    (hG : IsOpen G) : IsC11On G (fun x ↦ h₁ x + h₂ x) := by
  refine ⟨hh₁.contDiffOn.add hh₂.contDiffOn, fun x hx ↦ ?_⟩
  obtain ⟨K₁, t₁, ht₁, hKt₁⟩ := hh₁.locallyLipschitzOn_gradient hx
  obtain ⟨K₂, t₂, ht₂, hKt₂⟩ := hh₂.locallyLipschitzOn_gradient hx
  let t := t₁ ∩ t₂ ∩ G
  have hadd : LipschitzOnWith (K₁ + K₂) (fun y ↦ gradient h₁ y + gradient h₂ y) t :=
    (hKt₁.mono (inter_subset_left.trans inter_subset_left)).add
      (hKt₂.mono (inter_subset_left.trans inter_subset_right))
  refine ⟨K₁ + K₂, t, inter_mem (inter_mem ht₁ ht₂) self_mem_nhdsWithin, fun y hy z hz ↦ ?_⟩
  have hy' : gradient (fun w ↦ h₁ w + h₂ w) y = gradient h₁ y + gradient h₂ y :=
    TauCeti.gradient_add (differentiableAt_of_contDiffOn hG hh₁.contDiffOn hy.2)
      (differentiableAt_of_contDiffOn hG hh₂.contDiffOn hy.2)
  have hz' : gradient (fun w ↦ h₁ w + h₂ w) z = gradient h₁ z + gradient h₂ z :=
    TauCeti.gradient_add (differentiableAt_of_contDiffOn hG hh₁.contDiffOn hz.2)
      (differentiableAt_of_contDiffOn hG hh₂.contDiffOn hz.2)
  rw [hy', hz']; exact hadd hy hz

/-- Negation of a `C^{1,1}_{loc}` function on `G` is `C^{1,1}_{loc}` on `G`. -/
theorem IsC11On.neg {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h) : IsC11On G (fun x ↦ -h x) := by
  refine ⟨hh.contDiffOn.neg, fun x hx ↦ ?_⟩
  obtain ⟨K, t, ht, hKt⟩ := hh.locallyLipschitzOn_gradient.neg hx
  refine ⟨K, t, ht, fun y hy z hz ↦ ?_⟩
  have hy' : gradient (fun w ↦ -h w) y = -gradient h y := TauCeti.gradient_neg
  have hz' : gradient (fun w ↦ -h w) z = -gradient h z := TauCeti.gradient_neg
  rw [hy', hz']; exact hKt hy hz

/-- Difference of two `C^{1,1}_{loc}` functions on an open set `G` is `C^{1,1}_{loc}` on `G`. -/
theorem IsC11On.sub {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    {h₁ h₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hh₁ : IsC11On G h₁) (hh₂ : IsC11On G h₂)
    (hG : IsOpen G) : IsC11On G (fun x ↦ h₁ x - h₂ x) := by
  simpa only [sub_eq_add_neg] using hh₁.add hh₂.neg hG

/-- Constant scalar multiple of a `C^{1,1}_{loc}` function on `G` is `C^{1,1}_{loc}` on `G`. -/
theorem IsC11On.smul {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (c : ℝ) (hh : IsC11On G h) :
    IsC11On G (fun x ↦ c * h x) := by
  refine ⟨hh.contDiffOn.const_smul c, fun x hx ↦ ?_⟩
  obtain ⟨K, t, ht, hKt⟩ := hh.locallyLipschitzOn_gradient hx
  refine ⟨‖c‖₊ * K, t, ht, fun y hy z hz ↦ ?_⟩
  have hy' : gradient (fun w ↦ c * h w) y = c • gradient h y :=
    TauCeti.gradient_const_smul (f := h) (x := y) c
  have hz' : gradient (fun w ↦ c * h w) z = c • gradient h z :=
    TauCeti.gradient_const_smul (f := h) (x := z) c
  rw [hy', hz']; exact (lipschitzWith_smul c).comp_lipschitzOnWith hKt hy hz

/-- Every `C²` function on an open set `G` is `C^{1,1}_{loc}` on `G`. -/
theorem ContDiffOn.isC11On {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiffOn ℝ 2 h G) (hG : IsOpen G) :
    IsC11On G h := by
  refine ⟨hh.of_le (by norm_num), fun x hx ↦ ?_⟩
  have hgrad : ContDiffOn ℝ 1 (gradient h) G :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp_contDiffOn
      (hh.fderiv_of_isOpen hG (by norm_num))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hG x hx
  obtain ⟨K, t, ht, hKt⟩ :=
    ((hgrad.mono hball).locallyLipschitzOn (convex_ball x r)) (Metric.mem_ball_self hr)
  rw [(Metric.isOpen_ball).nhdsWithin_eq (Metric.mem_ball_self hr)] at ht
  exact ⟨K, t ∩ G, inter_mem (nhdsWithin_le_nhds ht) self_mem_nhdsWithin,
    hKt.mono inter_subset_left⟩

/-- Adding a quadratic shift `(ρ / 2) * ‖y‖ ^ 2` preserves `IsC11On` on an open set `G`. -/
theorem IsC11On.add_half_mul_norm_sq {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h) (hG : IsOpen G) (ρ : ℝ) :
    IsC11On G (fun y ↦ h y + (ρ / 2) * ‖y‖ ^ 2) :=
  hh.add (ContDiffOn.isC11On ((contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn) hG) hG

/-! ### Generalized Hessian Sets -/

/-- Limiting Hessian set `\LimHess(h; x)` of limits of `hessianMatrix h (u k)` along sequences
`u k → x` of differentiability points of `gradient h`. -/
def limitingHessian {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {Q | ∃ u : ℕ → EuclideanSpace ℝ (Fin d), Tendsto u atTop (𝓝 x) ∧
    (∀ k, DifferentiableAt ℝ (gradient h) (u k)) ∧
    Tendsto (fun k ↦ hessianMatrix h (u k)) atTop (𝓝 Q)}

/-- Generalized Hessian set `\Hess(h; x) = \cl \co \LimHess(h; x)`. -/
def generalizedHessian {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  closure (convexHull ℝ (limitingHessian h x))

/-- Definitional unfolding of `limitingHessian`. -/
theorem limitingHessian_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    limitingHessian h x =
      {Q | ∃ u : ℕ → EuclideanSpace ℝ (Fin d), Tendsto u atTop (𝓝 x) ∧
        (∀ k, DifferentiableAt ℝ (gradient h) (u k)) ∧
        Tendsto (fun k ↦ hessianMatrix h (u k)) atTop (𝓝 Q)} := rfl

/-- Definitional unfolding of `generalizedHessian`. -/
theorem generalizedHessian_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    generalizedHessian h x = closure (convexHull ℝ (limitingHessian h x)) := rfl

/-- Membership characterization of `limitingHessian`. -/
@[simp, grind =]
theorem mem_limitingHessian_iff {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {Q : Matrix (Fin d) (Fin d) ℝ} :
    Q ∈ limitingHessian h x ↔
      ∃ u : ℕ → EuclideanSpace ℝ (Fin d), Tendsto u atTop (𝓝 x) ∧
        (∀ k, DifferentiableAt ℝ (gradient h) (u k)) ∧
        Tendsto (fun k ↦ hessianMatrix h (u k)) atTop (𝓝 Q) := Iff.rfl

/-- Every limiting Hessian belongs to the generalized Hessian set. -/
theorem limitingHessian_subset_generalizedHessian {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : limitingHessian h x ⊆ generalizedHessian h x :=
  (subset_convexHull ℝ (limitingHessian h x)).trans subset_closure

/-- The generalized Hessian set `generalizedHessian h x` is always convex. -/
theorem convex_generalizedHessian {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Convex ℝ (generalizedHessian h x) :=
  (convex_convexHull ℝ (limitingHessian h x)).closure

/-- The generalized Hessian set `generalizedHessian h x` is always closed. -/
theorem isClosed_generalizedHessian {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : IsClosed (generalizedHessian h x) := isClosed_closure

/-- Matrix representation of `limitingHessian h x` as the image of
`bouligandJacobian (gradient h) x` under `VariationalAnalysis.euclideanCLMToMatrix d d`. -/
theorem limitingHessian_eq_image_bouligandJacobian {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    limitingHessian h x =
      (VariationalAnalysis.euclideanCLMToMatrix d d) ''
        VariationalAnalysis.bouligandJacobian (gradient h) x := by
  let e := (VariationalAnalysis.euclideanCLMToMatrix d d).toContinuousLinearEquiv
  ext Q
  rw [mem_limitingHessian_iff, Set.mem_image]
  constructor
  · rintro ⟨u, hux, hud, huf⟩
    refine ⟨e.symm Q, VariationalAnalysis.mem_bouligandJacobian_iff.mpr ⟨u, hux, hud, ?_⟩,
      e.apply_symm_apply Q⟩
    exact ((e.symm.continuous.tendsto Q).comp huf).congr fun k ↦
      e.symm_apply_apply (fderiv ℝ (gradient h) (u k))
  · rintro ⟨M, hM, rfl⟩
    obtain ⟨u, hux, hud, huf⟩ := VariationalAnalysis.mem_bouligandJacobian_iff.mp hM
    exact ⟨u, hux, hud, (e.continuous.tendsto M).comp huf⟩

/-- Locality of `limitingHessian` under eventual equality near `x`. -/
theorem limitingHessian_congr {d : ℕ} {h₁ h₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h : h₁ =ᶠ[𝓝 x] h₂) :
    limitingHessian h₁ x = limitingHessian h₂ x := by
  rw [limitingHessian_eq_image_bouligandJacobian, limitingHessian_eq_image_bouligandJacobian,
    VariationalAnalysis.bouligandJacobian_congr h.gradient]

/-- Locality of `generalizedHessian` under eventual equality near `x`. -/
theorem generalizedHessian_congr {d : ℕ} {h₁ h₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h : h₁ =ᶠ[𝓝 x] h₂) :
    generalizedHessian h₁ x = generalizedHessian h₂ x := by
  rw [generalizedHessian_def, generalizedHessian_def, limitingHessian_congr h]

private lemma exists_lipschitzOnWith_gradient {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsOpen G) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith K (gradient h) U := by
  obtain ⟨K, U, hU, hlip⟩ := hh.locallyLipschitzOn_gradient hx
  rw [hG.nhdsWithin_eq hx] at hU; exact ⟨K, U, hU, hlip⟩

private lemma convexHull_limitingHessian_eq_image_clarkeJacobian {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    convexHull ℝ (limitingHessian h x) =
      (VariationalAnalysis.euclideanCLMToMatrix d d) ''
        VariationalAnalysis.clarkeJacobian (gradient h) x := by
  rw [limitingHessian_eq_image_bouligandJacobian, VariationalAnalysis.clarkeJacobian_def]
  exact ((VariationalAnalysis.euclideanCLMToMatrix d d).toLinearMap.image_convexHull _).symm

/-- For a `C^{1,1}_{loc}` function on an open set `G`, `generalizedHessian h x` equals the convex
hull of `limitingHessian h x`. -/
theorem generalizedHessian_eq_convexHull {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsOpen G) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    generalizedHessian h x = convexHull ℝ (limitingHessian h x) := by
  obtain ⟨K, U, hU, hlip⟩ := exists_lipschitzOnWith_gradient hG hh hx
  have hcmp : IsCompact (convexHull ℝ (limitingHessian h x)) := by
    rw [convexHull_limitingHessian_eq_image_clarkeJacobian]
    exact (VariationalAnalysis.isCompact_clarkeJacobian hU hlip).image
      (VariationalAnalysis.euclideanCLMToMatrix d d).toContinuousLinearEquiv.continuous
  exact hcmp.isClosed.closure_eq

/-- Matrix representation of `generalizedHessian h x` via `VariationalAnalysis.clarkeJacobian`. -/
theorem generalizedHessian_eq_image_clarkeJacobian {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsOpen G) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) :
    generalizedHessian h x =
      (VariationalAnalysis.euclideanCLMToMatrix d d) ''
        VariationalAnalysis.clarkeJacobian (gradient h) x := by
  rw [generalizedHessian_eq_convexHull hG hh hx, convexHull_limitingHessian_eq_image_clarkeJacobian]

/-- Every limiting Hessian of a `C^{1,1}_{loc}` function on an open set `G` at `x ∈ G` is Hermitian.
-/
theorem isHermitian_of_mem_limitingHessian {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsOpen G) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ limitingHessian h x) : Q.IsHermitian := by
  obtain ⟨u, hux, hud, huf⟩ := mem_limitingHessian_iff.mp hQ
  have hherm : ∀ᶠ k in atTop, (hessianMatrix h (u k)).IsHermitian := by
    refine (hux.eventually (hG.mem_nhds hx)).mono fun k hk ↦ isHermitian_hessianMatrix ?_ (hud k)
    exact Filter.eventually_of_mem (hG.mem_nhds hk) fun y hy ↦
      differentiableAt_of_contDiffOn hG hh.contDiffOn hy
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial]
  exact tendsto_nhds_unique
    ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp huf j) i).congr'
      (hherm.mono fun k hk ↦ congr_fun (congr_fun hk i) j))
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp huf i) j)

/-- Every limiting Hessian of a `C^{1,1}_{loc}` function on an open set `G` at `x ∈ G` is
symmetric. -/
theorem isSymm_of_mem_limitingHessian {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ G) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ limitingHessian h x) : Q.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_of_mem_limitingHessian hG hh hx hQ)

/-- Every generalized Hessian of a `C^{1,1}_{loc}` function on an open set `G` at `x ∈ G` is
Hermitian. -/
theorem isHermitian_of_mem_generalizedHessian {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsOpen G) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ generalizedHessian h x) : Q.IsHermitian := by
  rw [generalizedHessian_eq_convexHull hG hh hx] at hQ
  have hS_conv : Convex ℝ {M : Matrix (Fin d) (Fin d) ℝ | M.IsHermitian} :=
    fun A hA B hB a b _ _ _ ↦ (hA.smul (IsSelfAdjoint.all a)).add (hB.smul (IsSelfAdjoint.all b))
  exact convexHull_min (fun _ hQ' ↦ isHermitian_of_mem_limitingHessian hG hh hx hQ') hS_conv hQ

/-- Every generalized Hessian of a `C^{1,1}_{loc}` function on an open set `G` at `x ∈ G` is
symmetric. -/
theorem isSymm_of_mem_generalizedHessian {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    (hG : IsOpen G) {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ G) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ generalizedHessian h x) : Q.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (isHermitian_of_mem_generalizedHessian hG hh hx hQ)

/-- If `gradient h` is differentiable at `x`, then `hessianMatrix h x ∈ generalizedHessian h x`. -/
theorem hessianMatrix_mem_generalizedHessian {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : DifferentiableAt ℝ (gradient h) x) :
    hessianMatrix h x ∈ generalizedHessian h x :=
  limitingHessian_subset_generalizedHessian h x
    ⟨_, tendsto_const_nhds, fun _ ↦ hx, tendsto_const_nhds⟩

/-! ### Basic Properties of the Generalized Hessian Set -/

/-- Nonemptiness of `limitingHessian h x` for `C^{1,1}_{loc}` functions on open sets. -/
theorem nonempty_limitingHessian {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ G) : (limitingHessian h x).Nonempty := by
  obtain ⟨K, U, hU, hlip⟩ := exists_lipschitzOnWith_gradient hG hh hx
  rw [limitingHessian_eq_image_bouligandJacobian]
  exact (VariationalAnalysis.nonempty_bouligandJacobian hU hlip).image _

/-- Nonemptiness of `generalizedHessian h x` for `C^{1,1}_{loc}` functions on open sets. -/
theorem nonempty_generalizedHessian {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ G) : (generalizedHessian h x).Nonempty :=
  (nonempty_limitingHessian hG hh hx).mono (limitingHessian_subset_generalizedHessian h x)

/-- Compactness of `limitingHessian h x` for `C^{1,1}_{loc}` functions on open sets. -/
theorem isCompact_limitingHessian {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ G) : IsCompact (limitingHessian h x) := by
  obtain ⟨K, U, hU, hlip⟩ := exists_lipschitzOnWith_gradient hG hh hx
  rw [limitingHessian_eq_image_bouligandJacobian]
  exact (VariationalAnalysis.isCompact_bouligandJacobian hU hlip).image
    (VariationalAnalysis.euclideanCLMToMatrix d d).toContinuousLinearEquiv.continuous

/-- Compactness of `generalizedHessian h x` for `C^{1,1}_{loc}` functions on open sets. -/
theorem isCompact_generalizedHessian {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ G) : IsCompact (generalizedHessian h x) := by
  obtain ⟨K, U, hU, hlip⟩ := exists_lipschitzOnWith_gradient hG hh hx
  rw [generalizedHessian_eq_image_clarkeJacobian hG hh hx]
  exact (VariationalAnalysis.isCompact_clarkeJacobian hU hlip).image
    (VariationalAnalysis.euclideanCLMToMatrix d d).toContinuousLinearEquiv.continuous

/-- At a `C²` point `x`, `generalizedHessian h x` collapses to `{hessianMatrix h x}`. -/
theorem generalizedHessian_eq_singleton_of_contDiffAt {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hh : ContDiffAt ℝ 2 h x) :
    generalizedHessian h x = {hessianMatrix h x} := by
  have hg : ContDiffAt ℝ 1 (gradient h) x := hh.gradient_right (m := 1) le_rfl
  obtain ⟨K, U, hU, hlip⟩ := hg.exists_lipschitzOnWith
  have hcmp : IsCompact (convexHull ℝ (limitingHessian h x)) := by
    rw [convexHull_limitingHessian_eq_image_clarkeJacobian]
    exact (VariationalAnalysis.isCompact_clarkeJacobian hU hlip).image
      (VariationalAnalysis.euclideanCLMToMatrix d d).toContinuousLinearEquiv.continuous
  rw [generalizedHessian_def, hcmp.isClosed.closure_eq,
    convexHull_limitingHessian_eq_image_clarkeJacobian, hg.clarkeJacobian_eq_singleton,
    Set.image_singleton, hessianMatrix_def]

private lemma orth_mul_transpose {d : ℕ} (U : Matrix.orthogonalGroup (Fin d) ℝ) :
    (U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

private lemma orth_transpose_mul {d : ℕ} (U : Matrix.orthogonalGroup (Fin d) ℝ) :
    (U : Matrix (Fin d) (Fin d) ℝ)ᵀ * (U : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2

/-- Linear isometry equivalence on `EuclideanSpace ℝ (Fin d)` induced by an orthogonal matrix
`U : Matrix.orthogonalGroup (Fin d) ℝ`. -/
noncomputable def orthMap {d : ℕ} (U : Matrix.orthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearMap := Matrix.toEuclideanLin (U : Matrix (Fin d) (Fin d) ℝ)
  invFun := Matrix.toEuclideanLin (U : Matrix (Fin d) (Fin d) ℝ)ᵀ
  left_inv x := by
    change Matrix.toLpLin 2 2 _ (Matrix.toLpLin 2 2 _ x) = x
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, orth_transpose_mul,
      Matrix.toLpLin_one, LinearMap.id_apply]
  right_inv x := by
    change Matrix.toLpLin 2 2 _ (Matrix.toLpLin 2 2 _ x) = x
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, orth_mul_transpose,
      Matrix.toLpLin_one, LinearMap.id_apply]
  norm_map' x := by
    let Um : Matrix (Fin d) (Fin d) ℝ := U
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    change ⟪Matrix.toLpLin 2 2 Um x, Matrix.toLpLin 2 2 Um x⟫_ℝ = ⟪x, x⟫_ℝ
    simp only [Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hdot : (Um *ᵥ x.ofLp) ⬝ᵥ (Um *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp := by
      calc (Um *ᵥ x.ofLp) ⬝ᵥ (Um *ᵥ x.ofLp)
          = ((Um *ᵥ x.ofLp) ᵥ* Um) ⬝ᵥ x.ofLp := by rw [← Matrix.dotProduct_mulVec]
        _ = (Umᵀ *ᵥ (Um *ᵥ x.ofLp)) ⬝ᵥ x.ofLp := by rw [Matrix.mulVec_transpose]
        _ = ((Umᵀ * Um) *ᵥ x.ofLp) ⬝ᵥ x.ofLp := by rw [Matrix.mulVec_mulVec]
        _ = (1 *ᵥ x.ofLp) ⬝ᵥ x.ofLp := by rw [orth_transpose_mul U]
        _ = x.ofLp ⬝ᵥ x.ofLp := by rw [Matrix.one_mulVec]
    simpa [dotProduct, mul_comm] using hdot

/-- Definitional unfolding of `orthMap`. -/
theorem orthMap_def {d : ℕ} (U : Matrix.orthogonalGroup (Fin d) ℝ) :
    ⇑(orthMap U) = Matrix.toEuclideanLin (U : Matrix (Fin d) (Fin d) ℝ) := rfl

/-- Pointwise evaluation of `orthMap U`. -/
@[simp]
theorem orthMap_apply {d : ℕ} (U : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    orthMap U x = Matrix.toEuclideanLin (U : Matrix (Fin d) (Fin d) ℝ) x := rfl

private lemma orthMap_symm_apply {d : ℕ} (U : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (orthMap U).symm x = Matrix.toEuclideanLin (U : Matrix (Fin d) (Fin d) ℝ)ᵀ x := rfl

/-- Composition with `orthMap U` preserves `IsC11On` on the preimage domain. -/
theorem IsC11On.comp_orthMap {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h)
    (U : Matrix.orthogonalGroup (Fin d) ℝ) :
    IsC11On ((orthMap U) ⁻¹' G) (fun w ↦ h (orthMap U w)) := by
  refine ⟨hh.contDiffOn.comp (orthMap U).toContinuousLinearEquiv.contDiff.contDiffOn
      (Set.mapsTo_preimage (orthMap U) G), fun w hw ↦ ?_⟩
  obtain ⟨K, t, ht, hKt⟩ := hh.locallyLipschitzOn_gradient hw
  refine ⟨K, (orthMap U) ⁻¹' t, (orthMap U).continuous.continuousWithinAt.tendsto_nhdsWithin
      (Set.mapsTo_preimage (orthMap U) G) ht, ?_⟩
  have hcomp : LipschitzOnWith (1 * (K * 1))
      (fun z ↦ (orthMap U).symm (gradient h (orthMap U z))) ((orthMap U) ⁻¹' t) :=
    (orthMap U).symm.lipschitzWith.comp_lipschitzOnWith
      (hKt.comp (orthMap U).lipschitzWith.lipschitzOnWith (Set.mapsTo_preimage (orthMap U) t))
  rw [one_mul, mul_one] at hcomp
  intro y hy z hz
  have hy' : gradient (fun w ↦ h (orthMap U w)) y = (orthMap U).symm (gradient h (orthMap U y)) :=
    TauCeti.gradient_comp_linearIsometryEquiv_right (orthMap U) h y
  have hz' : gradient (fun w ↦ h (orthMap U w)) z = (orthMap U).symm (gradient h (orthMap U z)) :=
    TauCeti.gradient_comp_linearIsometryEquiv_right (orthMap U) h z
  rw [hy', hz']
  exact hcomp hy hz

private lemma differentiableAt_gradient_comp_orthMap_iff {d : ℕ}
    (U : Matrix.orthogonalGroup (Fin d) ℝ) (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (gradient (fun w ↦ h (orthMap U w))) z ↔
      DifferentiableAt ℝ (gradient h) (orthMap U z) := by
  let e := orthMap U
  have h1 : gradient (fun w ↦ h (e w)) = fun w ↦ e.symm (gradient h (e w)) :=
    funext (TauCeti.gradient_comp_linearIsometryEquiv_right e h)
  have h2 : gradient h = fun y ↦ e (gradient (fun w ↦ h (e w)) (e.symm y)) := by
    ext y; rw [h1, e.apply_symm_apply, e.apply_symm_apply]
  constructor
  · intro hz
    rw [h2]
    have hz' : DifferentiableAt ℝ (gradient (fun w ↦ h (e w))) (e.symm (e z)) := by
      simpa only [e.symm_apply_apply] using hz
    exact e.toContinuousLinearEquiv.differentiableAt.comp (e z)
      (hz'.comp (e z) e.symm.toContinuousLinearEquiv.differentiableAt)
  · intro hz
    rw [h1]
    exact e.symm.toContinuousLinearEquiv.differentiableAt.comp _
      (hz.comp z e.toContinuousLinearEquiv.differentiableAt)

/-- Orthogonal transformation law for the classical Hessian matrix:
`D²(h ∘ U)(z) = Uᵀ D²h(Uz) U`. -/
theorem hessianMatrix_comp_orthMap {d : ℕ} (U : Matrix.orthogonalGroup (Fin d) ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix (fun w ↦ h (orthMap U w)) z =
      (U : Matrix (Fin d) (Fin d) ℝ)ᵀ * hessianMatrix h (orthMap U z) *
        (U : Matrix (Fin d) (Fin d) ℝ) := by
  let e := orthMap U
  let eCLM := e.toContinuousLinearEquiv.toContinuousLinearMap
  let eSymmCLM := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgrad : gradient (fun w ↦ h (e w)) = fun w ↦ eSymmCLM (gradient h (e w)) :=
    funext (TauCeti.gradient_comp_linearIsometryEquiv_right e h)
  have hfderiv : fderiv ℝ (gradient (fun w ↦ h (e w))) z =
      eSymmCLM.comp ((fderiv ℝ (gradient h) (e z)).comp eCLM) := by
    by_cases hdiff : DifferentiableAt ℝ (gradient h) (e z)
    · rw [hgrad]
      exact (e.symm.toContinuousLinearEquiv.hasFDerivAt.comp z
        (hdiff.hasFDerivAt.comp z e.toContinuousLinearEquiv.hasFDerivAt)).fderiv
    · have hdiff' : ¬ DifferentiableAt ℝ (gradient (fun w ↦ h (e w))) z := by
        rwa [differentiableAt_gradient_comp_orthMap_iff]
      rw [fderiv_zero_of_not_differentiableAt hdiff', fderiv_zero_of_not_differentiableAt hdiff]
      simp
  rw [hessianMatrix_def, hessianMatrix_def, hfderiv]
  apply (VariationalAnalysis.euclideanCLMToMatrix d d).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  ext1 v
  refine WithLp.ofLp_injective 2 ?_
  let A := VariationalAnalysis.euclideanCLMToMatrix d d (fderiv ℝ (gradient h) (orthMap U z))
  have hMv : (fderiv ℝ (gradient h) (orthMap U z) (orthMap U v)).ofLp =
      A *ᵥ (orthMap U v).ofLp := by
    conv_lhs => rw [← (VariationalAnalysis.euclideanCLMToMatrix d d).symm_apply_apply
      (fderiv ℝ (gradient h) (orthMap U z))]
    exact VariationalAnalysis.ofLp_euclideanCLMToMatrix_symm_apply A (orthMap U v)
  rw [VariationalAnalysis.ofLp_euclideanCLMToMatrix_symm_apply]
  change ((orthMap U).symm (fderiv ℝ (gradient h) (orthMap U z) (orthMap U v))).ofLp = _
  rw [orthMap_symm_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, hMv, orthMap_apply,
    Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

private noncomputable def orthConjEquiv {d : ℕ} (U : Matrix.orthogonalGroup (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ ≃L[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun Q := (U : Matrix (Fin d) (Fin d) ℝ)ᵀ * Q * (U : Matrix (Fin d) (Fin d) ℝ)
  invFun Q := (U : Matrix (Fin d) (Fin d) ℝ) * Q * (U : Matrix (Fin d) (Fin d) ℝ)ᵀ
  left_inv Q := by
    simp only [← Matrix.mul_assoc, orth_mul_transpose, Matrix.one_mul]
    rw [Matrix.mul_assoc, orth_mul_transpose, Matrix.mul_one]
  right_inv Q := by
    simp only [← Matrix.mul_assoc, orth_transpose_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc, orth_transpose_mul, Matrix.mul_one]
  map_add' Q₁ Q₂ := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' r Q := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Orthogonal transformation law for `limitingHessian`:
`\LimHess(h ∘ U; z) = \{Uᵀ Q U \mid Q \in \LimHess(h; Uz)\}`. -/
theorem limitingHessian_comp_orthMap {d : ℕ} (U : Matrix.orthogonalGroup (Fin d) ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    limitingHessian (fun w ↦ h (orthMap U w)) z =
      (fun Q ↦ (U : Matrix (Fin d) (Fin d) ℝ)ᵀ * Q * (U : Matrix (Fin d) (Fin d) ℝ)) ''
        limitingHessian h (orthMap U z) := by
  let Φ := orthConjEquiv U
  change limitingHessian (fun w ↦ h (orthMap U w)) z = Φ '' limitingHessian h (orthMap U z)
  ext Q
  rw [mem_limitingHessian_iff, Set.mem_image]
  constructor
  · rintro ⟨u, huz, hud, huf⟩
    refine ⟨Φ.symm Q, mem_limitingHessian_iff.mpr ⟨fun k ↦ orthMap U (u k),
      (orthMap U).continuous.tendsto z |>.comp huz, fun k ↦ ?_, ?_⟩, Φ.apply_symm_apply Q⟩
    · exact (differentiableAt_gradient_comp_orthMap_iff U h (u k)).mp (hud k)
    · refine ((Φ.symm.continuous.tendsto Q).comp huf).congr fun k ↦ ?_
      change Φ.symm (hessianMatrix (fun w ↦ h (orthMap U w)) (u k)) =
        hessianMatrix h (orthMap U (u k))
      rw [hessianMatrix_comp_orthMap]; exact Φ.symm_apply_apply _
  · rintro ⟨Q₀, hQ₀, rfl⟩
    obtain ⟨v, hvz, hvd, hvf⟩ := mem_limitingHessian_iff.mp hQ₀
    refine ⟨fun k ↦ (orthMap U).symm (v k), ?_, fun k ↦ ?_, ?_⟩
    · have ht : Tendsto (fun k ↦ (orthMap U).symm (v k)) atTop
          (𝓝 ((orthMap U).symm (orthMap U z))) :=
        (orthMap U).symm.continuous.tendsto (orthMap U z) |>.comp hvz
      simpa only [(orthMap U).symm_apply_apply] using ht
    · rw [differentiableAt_gradient_comp_orthMap_iff, (orthMap U).apply_symm_apply]; exact hvd k
    · exact ((Φ.continuous.tendsto Q₀).comp hvf).congr fun k ↦ by
        rw [hessianMatrix_comp_orthMap, (orthMap U).apply_symm_apply]; rfl

/-- Orthogonal transformation law for `generalizedHessian`:
`\Hess(h ∘ U; z) = \{Uᵀ Q U \mid Q \in \Hess(h; Uz)\}`. -/
theorem generalizedHessian_comp_orthMap {d : ℕ} (U : Matrix.orthogonalGroup (Fin d) ℝ)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    generalizedHessian (fun w ↦ h (orthMap U w)) z =
      (fun Q ↦ (U : Matrix (Fin d) (Fin d) ℝ)ᵀ * Q * (U : Matrix (Fin d) (Fin d) ℝ)) ''
        generalizedHessian h (orthMap U z) := by
  let Φ := orthConjEquiv U
  change generalizedHessian (fun w ↦ h (orthMap U w)) z =
    Φ '' generalizedHessian h (orthMap U z)
  rw [generalizedHessian_def, generalizedHessian_def, limitingHessian_comp_orthMap]
  change closure (convexHull ℝ (Φ.toLinearMap '' limitingHessian h (orthMap U z))) =
    Φ '' closure (convexHull ℝ (limitingHessian h (orthMap U z)))
  rw [← Φ.toLinearMap.image_convexHull]
  exact (Φ.toHomeomorph.image_closure _).symm

/-! ### Interval-Valued Local Nonconvexity Index -/

/-- Lower endpoint `\underline{\LOC}(h; x) = \inf_{Q \in \Hess(h; x)} \ell(Q)` of the local
nonconvexity interval. -/
noncomputable def lowerLoc {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := sInf (spectralNonconvexity '' generalizedHessian h x)

/-- Upper endpoint `\overline{\LOC}(h; x) = \sup_{Q \in \Hess(h; x)} \ell(Q)` of the local
nonconvexity interval. -/
noncomputable def upperLoc {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := sSup (spectralNonconvexity '' generalizedHessian h x)

/-- Local nonconvexity interval `\mathcal{I}_h(x) = \{\ell(Q) \mid Q \in \Hess(h; x)\}`. -/
noncomputable def locInterval {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set ℝ := spectralNonconvexity '' generalizedHessian h x

/-- Definitional unfolding of `lowerLoc`. -/
theorem lowerLoc_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lowerLoc h x = sInf (spectralNonconvexity '' generalizedHessian h x) := rfl

/-- Definitional unfolding of `upperLoc`. -/
theorem upperLoc_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    upperLoc h x = sSup (spectralNonconvexity '' generalizedHessian h x) := rfl

/-- Definitional unfolding of `locInterval`. -/
theorem locInterval_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    locInterval h x = spectralNonconvexity '' generalizedHessian h x := rfl

/-- Membership characterization of `locInterval`. -/
@[simp, grind =]
theorem mem_locInterval_iff {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    r ∈ locInterval h x ↔ ∃ Q ∈ generalizedHessian h x, spectralNonconvexity Q = r := Iff.rfl

/-- Nonnegativity of `lowerLoc h x`. -/
theorem nonneg_lowerLoc {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ lowerLoc h x := by
  rw [lowerLoc_def]
  exact Real.sInf_nonneg fun r hr ↦ by
    rcases hr with ⟨Q, _, rfl⟩; exact spectralNonconvexity_nonneg Q

/-- Nonnegativity of `upperLoc h x`. -/
theorem nonneg_upperLoc {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ upperLoc h x := by
  rw [upperLoc_def]
  exact Real.sSup_nonneg fun r hr ↦ by
    rcases hr with ⟨Q, _, rfl⟩; exact spectralNonconvexity_nonneg Q

/-- Nonemptiness of `locInterval h x` for `C^{1,1}_{loc}` functions on open sets. -/
theorem nonempty_locInterval {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ G) : (locInterval h x).Nonempty :=
  (nonempty_generalizedHessian hG hh hx).image spectralNonconvexity

/-- Compactness of `locInterval h x` for `C^{1,1}_{loc}` functions on open sets. -/
theorem isCompact_locInterval {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ G) : IsCompact (locInterval h x) :=
  (isCompact_generalizedHessian hG hh hx).image_of_continuousOn
    (continuousOn_spectralNonconvexity.mono
      fun _ hQ ↦ isHermitian_of_mem_generalizedHessian hG hh hx hQ)

/-- Lower boundedness of `locInterval h x` for `C^{1,1}_{loc}` functions on open sets. -/
theorem bddBelow_locInterval {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ G) : BddBelow (locInterval h x) :=
  (isCompact_locInterval hG hh hx).bddBelow

/-- Upper boundedness of `locInterval h x` for `C^{1,1}_{loc}` functions on open sets. -/
theorem bddAbove_locInterval {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ G) : BddAbove (locInterval h x) :=
  (isCompact_locInterval hG hh hx).bddAbove

/-- Attainment of the lower endpoint `lowerLoc h x ∈ locInterval h x`. -/
theorem lowerLoc_mem_locInterval {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ G) : lowerLoc h x ∈ locInterval h x :=
  (isCompact_locInterval hG hh hx).sInf_mem (nonempty_locInterval hG hh hx)

/-- Attainment of the upper endpoint `upperLoc h x ∈ locInterval h x`. -/
theorem upperLoc_mem_locInterval {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ G) : upperLoc h x ∈ locInterval h x :=
  (isCompact_locInterval hG hh hx).sSup_mem (nonempty_locInterval hG hh hx)

/-- Endpoint ordering `lowerLoc h x ≤ upperLoc h x`. -/
theorem lowerLoc_le_upperLoc {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ G) : lowerLoc h x ≤ upperLoc h x :=
  csInf_le (bddBelow_locInterval hG hh hx) (upperLoc_mem_locInterval hG hh hx)

/-- Lower bound `lowerLoc h x ≤ spectralNonconvexity Q` for every `Q ∈ generalizedHessian h x`. -/
theorem lowerLoc_le_of_mem {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ G) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ generalizedHessian h x) :
    lowerLoc h x ≤ spectralNonconvexity Q :=
  csInf_le (bddBelow_locInterval hG hh hx) ⟨Q, hQ, rfl⟩

/-- Upper bound `spectralNonconvexity Q ≤ upperLoc h x` for every `Q ∈ generalizedHessian h x`. -/
theorem le_upperLoc_of_mem {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ G) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ generalizedHessian h x) :
    spectralNonconvexity Q ≤ upperLoc h x :=
  le_csSup (bddAbove_locInterval hG hh hx) ⟨Q, hQ, rfl⟩

/-- Interval structure of the local nonconvexity index:
`\mathcal{I}_h(x) = [\underline{\LOC}(h; x), \overline{\LOC}(h; x)]`. -/
theorem locInterval_eq_Icc {d : ℕ} {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsOpen G)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : IsC11On G h) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ G) : locInterval h x = Set.Icc (lowerLoc h x) (upperLoc h x) := by
  have hcont : ContinuousOn (spectralNonconvexity (d := d)) (generalizedHessian h x) :=
    continuousOn_spectralNonconvexity.mono
      fun _ hQ ↦ isHermitian_of_mem_generalizedHessian hG hh hx hQ
  have hconn : IsConnected (locInterval h x) :=
    ((convex_generalizedHessian h x).isConnected (nonempty_generalizedHessian hG hh hx)).image
      spectralNonconvexity hcont
  exact eq_Icc_of_connected_compact hconn (isCompact_locInterval hG hh hx)

/-! ### Normalized Local Indices -/

/-- Normalized lower local nonconvexity index `\underline{\NLOC}(h; x)`. -/
noncomputable def lowerNloc {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if (generalizedHessian h x \ {0}).Nonempty then
    sInf ((fun Q ↦ spectralNonconvexity Q / Q.traceNorm) '' (generalizedHessian h x \ {0}))
  else 0

/-- Normalized upper local nonconvexity index `\overline{\NLOC}(h; x)`. -/
noncomputable def upperNloc {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if (generalizedHessian h x \ {0}).Nonempty then
    sSup ((fun Q ↦ spectralNonconvexity Q / Q.traceNorm) '' (generalizedHessian h x \ {0}))
  else 0

/-- Normalized lower local convexity index `\underline{\CONV}(h; x) = 1 - \overline{\NLOC}(h; x)`.
-/
noncomputable def lowerConv {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := 1 - upperNloc h x

/-- Normalized upper local convexity index `\overline{\CONV}(h; x) = 1 - \underline{\NLOC}(h; x)`.
-/
noncomputable def upperConv {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := 1 - lowerNloc h x

/-- Definitional unfolding of `lowerNloc`. -/
theorem lowerNloc_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lowerNloc h x = (by
      classical
      exact if (generalizedHessian h x \ {0}).Nonempty then
        sInf ((fun Q ↦ spectralNonconvexity Q / Q.traceNorm) '' (generalizedHessian h x \ {0}))
      else 0) := rfl

/-- Definitional unfolding of `upperNloc`. -/
theorem upperNloc_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    upperNloc h x = (by
      classical
      exact if (generalizedHessian h x \ {0}).Nonempty then
        sSup ((fun Q ↦ spectralNonconvexity Q / Q.traceNorm) '' (generalizedHessian h x \ {0}))
      else 0) := rfl

/-- Definitional unfolding of `lowerConv`. -/
theorem lowerConv_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : lowerConv h x = 1 - upperNloc h x := rfl

/-- Definitional unfolding of `upperConv`. -/
theorem upperConv_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : upperConv h x = 1 - lowerNloc h x := rfl

/-- At a flat generalized Hessian `generalizedHessian h x ⊆ {0}`, `lowerNloc h x = 0`. -/
theorem lowerNloc_eq_zero_of_subset_singleton {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hsub : generalizedHessian h x ⊆ {0}) :
    lowerNloc h x = 0 := by
  classical
  rw [lowerNloc_def]
  exact ite_eq_right_iff.mpr fun hne ↦ absurd hne (by
    rw [Set.sdiff_eq_empty.mpr hsub]; exact Set.not_nonempty_empty)

/-- At a flat generalized Hessian `generalizedHessian h x ⊆ {0}`, `upperNloc h x = 0`. -/
theorem upperNloc_eq_zero_of_subset_singleton {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hsub : generalizedHessian h x ⊆ {0}) :
    upperNloc h x = 0 := by
  classical
  rw [upperNloc_def]
  exact ite_eq_right_iff.mpr fun hne ↦ absurd hne (by
    rw [Set.sdiff_eq_empty.mpr hsub]; exact Set.not_nonempty_empty)

private lemma normalized_mem_Icc {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ≠ 0) :
    spectralNonconvexity Q / Q.traceNorm ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (spectralNonconvexity_nonneg Q) (Matrix.traceNorm_nonneg Q),
    (div_le_one (Matrix.traceNorm_pos_iff_ne_zero.mpr hQ)).mpr
      (spectralNonconvexity_le_traceNorm Q)⟩

private lemma bddBelow_normalizedImage {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    BddBelow
      ((fun Q ↦ spectralNonconvexity Q / Q.traceNorm) '' (generalizedHessian h x \ {0})) := by
  refine ⟨0, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩
  exact (normalized_mem_Icc (by simpa using hQ.2 : Q ≠ 0)).1

private lemma bddAbove_normalizedImage {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    BddAbove
      ((fun Q ↦ spectralNonconvexity Q / Q.traceNorm) '' (generalizedHessian h x \ {0})) := by
  refine ⟨1, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩
  exact (normalized_mem_Icc (by simpa using hQ.2 : Q ≠ 0)).2

/-- Nonnegativity of `lowerNloc h x`. -/
theorem lowerNloc_nonneg {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ lowerNloc h x := by
  classical
  rw [lowerNloc_def]; split_ifs
  · exact Real.sInf_nonneg fun r hr ↦ by
      rcases hr with ⟨Q, hQ, rfl⟩; exact (normalized_mem_Icc (by simpa using hQ.2 : Q ≠ 0)).1
  · exact le_rfl

/-- Nonnegativity of `upperNloc h x`. -/
theorem upperNloc_nonneg {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ upperNloc h x := by
  classical
  rw [upperNloc_def]; split_ifs
  · exact Real.sSup_nonneg fun r hr ↦ by
      rcases hr with ⟨Q, hQ, rfl⟩; exact (normalized_mem_Icc (by simpa using hQ.2 : Q ≠ 0)).1
  · exact le_rfl

/-- Upper bound `lowerNloc h x ≤ 1`. -/
theorem lowerNloc_le_one {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : lowerNloc h x ≤ 1 := by
  classical
  rw [lowerNloc_def]; split_ifs with hne
  · obtain ⟨Q, hQ⟩ := hne
    exact (csInf_le (bddBelow_normalizedImage h x) ⟨Q, hQ, rfl⟩).trans
      (normalized_mem_Icc (by simpa using hQ.2 : Q ≠ 0)).2
  · exact zero_le_one

/-- Upper bound `upperNloc h x ≤ 1`. -/
theorem upperNloc_le_one {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : upperNloc h x ≤ 1 := by
  classical
  rw [upperNloc_def]; split_ifs with hne
  · refine csSup_le (hne.image _) ?_; rintro _ ⟨Q, hQ, rfl⟩
    exact (normalized_mem_Icc (by simpa using hQ.2 : Q ≠ 0)).2
  · exact zero_le_one

/-- Endpoint ordering `lowerNloc h x ≤ upperNloc h x`. -/
theorem lowerNloc_le_upperNloc {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : lowerNloc h x ≤ upperNloc h x := by
  classical
  rw [lowerNloc_def, upperNloc_def]; split_ifs with hne
  · exact csInf_le_csSup (hne.image _)
      (bddBelow_normalizedImage h x) (bddAbove_normalizedImage h x)
  · exact le_rfl

/-- Nonnegativity of `lowerConv h x`. -/
theorem lowerConv_nonneg {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ lowerConv h x := by
  rw [lowerConv_def]; linarith [upperNloc_le_one h x]

/-- Nonnegativity of `upperConv h x`. -/
theorem upperConv_nonneg {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ upperConv h x := by
  rw [upperConv_def]; linarith [lowerNloc_le_one h x]

/-- Upper bound `lowerConv h x ≤ 1`. -/
theorem lowerConv_le_one {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : lowerConv h x ≤ 1 := by
  rw [lowerConv_def]; linarith [upperNloc_nonneg h x]

/-- Upper bound `upperConv h x ≤ 1`. -/
theorem upperConv_le_one {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : upperConv h x ≤ 1 := by
  rw [upperConv_def]; linarith [lowerNloc_nonneg h x]

/-- Endpoint ordering `lowerConv h x ≤ upperConv h x`. -/
theorem lowerConv_le_upperConv {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : lowerConv h x ≤ upperConv h x := by
  rw [lowerConv_def, upperConv_def]; linarith [lowerNloc_le_upperNloc h x]

end Papers.arxiv_2605_08491
