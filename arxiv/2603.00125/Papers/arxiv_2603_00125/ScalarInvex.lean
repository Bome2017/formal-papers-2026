module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Rinne, Yury Nikulin, Marko M. Mäkelä,
   "KKT conditions for optimization with generalized invex fuzzy functions", arXiv:2603.00125v1,
   https://arxiv.org/abs/2603.00125v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2603_00125.Defs

import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Nonsmooth Clarke Preliminaries and Scalar Invexity Theory (`arXiv:2603.00125v1`, Sections 2–3)

Pointwise and global Lipschitz characterizations, Rademacher almost-everywhere differentiability,
Clarke generalized directional derivative and subdifferential bridges (including the
finite-dimensional gradient convex-hull characterization), convex-implies-LLC and convex
subdifferential agreement and optimality, open-set locality, Clarke directional-derivative
characterizations of scalar generalized invexity, Reiland's epigraphical cone characterization of
global minimizers, and the Craven–Glover smooth reduction on `EuclideanSpace ℝ (Fin n)`. Smooth
nonconvex examples and the generalized invexity hierarchy are in
`Papers.arxiv_2603_00125.ScalarInvexExamples`.

## Main declarations

- **Clarke preliminaries**: `isLocallyLipschitzAt_iff_exists_pos_ball`,
  `isLLCOn_univ_iff_locallyLipschitz`, `IsLLCOn.locallyLipschitzOn`, `IsLC.isLLCOn`,
  `isLC_iff_exists_lipschitzWith`, `IsVectorLC.isVectorLLCOn`,
  `isLLCOn_of_convexOn_open`, `isLLCOn_of_convexOn_univ`,
  `ae_differentiableAt_of_isLLCOn_open`,
  `clarkeDirDeriv_ne_top_and_ne_bot_of_isLocallyLipschitzAt`,
  `clarkeDirDeriv_eq_iInf_sSup`, `toReal_clarkeDirDeriv_eq_iInf_sSup_of_isLLCOn_univ`,
  `IsLocallyLipschitzAt.exists_pos_toReal_clarkeDirDeriv_eq_iInf_sSup`,
  `mem_clarkeGradSubdiff_iff_forall_inner_le_toReal`,
  `IsLocallyLipschitzAt.exists_mem_clarkeGradSubdiff_inner_eq_toReal`,
  `clarkeGradSubdiff_eq_convexHull_gradient_limits`, `convexGradSubdiff`,
  `convexGradSubdiff_subset_clarkeGradSubdiff`,
  `clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn`,
  `clarkeGradSubdiff_eq_convexGradSubdiff_iff_convexOn`,
  `zero_mem_clarkeGradSubdiff_of_isLocalMinOn_open`,
  `zero_mem_convexGradSubdiff_iff_forall_le`,
  `zero_mem_clarkeGradSubdiff_iff_forall_le_of_convexOn`,
  `clarkeDirDeriv_eq_of_eqOn_open`, `clarkeGradSubdiff_eq_of_eqOn_open`.
- **Scalar invexity & Reiland cone theorem**: `isInvexAtWRT_iff_clarkeDirDeriv`,
  `isStrictlyInvexAtWRT_iff_clarkeDirDeriv`, `isPseudoinvexAtWRT_iff_clarkeDirDeriv`,
  `isQuasiinvexAtWRT_iff_clarkeDirDeriv`, `isInvexOn_of_convexOn_univ`,
  `clarkeGradSubdiff_eq_singleton_of_hasStrictFDerivAt`,
  `isLocallyLipschitzAt_of_hasStrictFDerivAt`, `convex_reilandCone`,
  `isInvexOn_iff_stationary_isMinOn`, `isClosed_reilandCone_of_subdiff_singleton`,
  `isClosed_reilandCone_of_hasStrictFDerivAt`,
  `isInvexOn_iff_stationary_isMinOn_of_hasStrictFDerivAt`.

## Source correspondence

Anchored to `paper1__1___1_.tex` (`arXiv:2603.00125v1`):

- `\label{def:LLC}` (L57–64), `\label{def:LC}` (L66–76): `isLocallyLipschitzAt_iff_exists_pos_ball`,
  `isLLCOn_univ_iff_locallyLipschitz`, `IsLLCOn.locallyLipschitzOn`, `IsLC.isLLCOn`,
  `isLC_iff_exists_lipschitzWith`, `IsVectorLC.isVectorLLCOn`.
- `\label{def:GDD}` (L80–92), `\label{def:ClarkeSubdiff}` (L94–105), Remark &
  `\label{eq:ClarkeSubdiffConv}` (L107–116):
  `clarkeDirDeriv_ne_top_and_ne_bot_of_isLocallyLipschitzAt`, `clarkeDirDeriv_eq_iInf_sSup`,
  `toReal_clarkeDirDeriv_eq_iInf_sSup_of_isLLCOn_univ`,
  `IsLocallyLipschitzAt.exists_pos_toReal_clarkeDirDeriv_eq_iInf_sSup`,
  `mem_clarkeGradSubdiff_iff_forall_inner_le_toReal`,
  `IsLocallyLipschitzAt.exists_mem_clarkeGradSubdiff_inner_eq_toReal`,
  `ae_differentiableAt_of_isLLCOn_open`, `clarkeGradSubdiff_eq_convexHull_gradient_limits`.
- L118–142: `isLLCOn_of_convexOn_open`,
  `isLLCOn_of_convexOn_univ`, `convexGradSubdiff`,
  `convexGradSubdiff_subset_clarkeGradSubdiff`,
  `clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn`,
  `clarkeGradSubdiff_eq_convexGradSubdiff_iff_convexOn`,
  `zero_mem_clarkeGradSubdiff_of_isLocalMinOn_open`,
  `zero_mem_convexGradSubdiff_iff_forall_le`,
  `zero_mem_clarkeGradSubdiff_iff_forall_le_of_convexOn`,
  `clarkeDirDeriv_eq_of_eqOn_open`, `clarkeGradSubdiff_eq_of_eqOn_open`.
- `\label{def:Invex}` & L161–168: `isInvexAtWRT_iff_clarkeDirDeriv`,
  `isStrictlyInvexAtWRT_iff_clarkeDirDeriv`, `isInvexOn_of_convexOn_univ`,
  `clarkeGradSubdiff_eq_singleton_of_hasStrictFDerivAt`.
- `\label{thm:InvexGlobMin}` & `\label{remst}` (L307–321): `convex_reilandCone`,
  `isInvexOn_iff_stationary_isMinOn`, `isClosed_reilandCone_of_subdiff_singleton`,
  `isClosed_reilandCone_of_hasStrictFDerivAt`,
  `isInvexOn_iff_stationary_isMinOn_of_hasStrictFDerivAt`.
- `\label{def:PInvex}` (L331) & `\label{def:QInvex}` (L343):
  `isPseudoinvexAtWRT_iff_clarkeDirDeriv`, `isQuasiinvexAtWRT_iff_clarkeDirDeriv`.

## Formalization Notes

- L168: the text writes `η(x; u) = u - x` to recover convexity; the inequality
  `f(x) - f(u) ≥ ξᵀ (x - u)` requires `η(x; u) = x - u` (`isInvexOn_of_convexOn_univ`,
  `not_isInvexAtWRT_sq_revSub`).
- `\label{def:GDD}` (L87–88): for `f` merely LLC at `x*` and unbounded away from `x*`, the supremum
  over `‖y - x*‖ ≤ δ` for large `δ` is `+∞` in `EReal` (`clarkeDirDeriv_eq_iInf_sSup`), whereas
  `Real.sSup` defaults to `0` on unbounded sets; over `ℝ`, the unrestricted `δ > 0` inf-sup holds
  when `f` is LLC on `ℝⁿ` (`toReal_clarkeDirDeriv_eq_iInf_sSup_of_isLLCOn_univ`) or on `0 < δ ≤ δ₀`
  (`IsLocallyLipschitzAt.exists_pos_toReal_clarkeDirDeriv_eq_iInf_sSup`).
-/

public section

namespace Papers.arxiv_2603_00125

open Filter Set VariationalAnalysis
open scoped Topology NNReal Pointwise InnerProductSpace

/-! ### 1. Lipschitz Continuity and Clarke Calculus Preliminaries -/

section ClarkePreliminaries

variable {n p : ℕ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
  {f g : EuclideanSpace ℝ (Fin n) → ℝ} {x u ξ d : EuclideanSpace ℝ (Fin n)}

/-- Positive-constant open-ball characterization of `IsLocallyLipschitzAt` on `ℝⁿ`. -/
theorem isLocallyLipschitzAt_iff_exists_pos_ball :
    IsLocallyLipschitzAt f x ↔
      ∃ L > 0, ∃ δ > 0, ∀ y ∈ Metric.ball x δ, ∀ z ∈ Metric.ball x δ,
        |f y - f z| ≤ L * ‖y - z‖ := by
  refine ⟨fun ⟨K, hK, U, hU, hlip⟩ ↦ ?_, fun ⟨L, hL, δ, hδ, hlip⟩ ↦
    ⟨L, hL.le, Metric.ball x δ, Metric.ball_mem_nhds x hδ, hlip⟩⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  exact ⟨K + 1, by linarith, δ, hδ, fun y hy z hz ↦
    (hlip y (hball hy) z (hball hz)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩

/-- Global LLC on `Set.univ` coincides with `LocallyLipschitz`. -/
theorem isLLCOn_univ_iff_locallyLipschitz :
    IsLLCOn Set.univ f ↔ LocallyLipschitz f := by
  rw [isLLCOn_iff, locallyLipschitz_iff_forall_isLocallyLipschitzAt]; simp

/-- Every function satisfying `IsLLCOn X₀ f` satisfies `LocallyLipschitzOn X₀ f`. -/
theorem IsLLCOn.locallyLipschitzOn (hf : IsLLCOn X₀ f) : LocallyLipschitzOn X₀ f := by
  intro x hx
  obtain ⟨K, hK, U, hU, hlip⟩ := isLLCOn_iff.1 hf x hx
  refine ⟨K.toNNReal, U, nhdsWithin_le_nhds hU,
    lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ ?_⟩
  rw [Real.coe_toNNReal K hK, Real.dist_eq, dist_eq_norm]
  exact hlip y hy z hz

/-- Every globally Lipschitz (`IsLC`) function is locally Lipschitz on any subset `X₀`. -/
theorem IsLC.isLLCOn (hf : IsLC f) : IsLLCOn X₀ f := by
  obtain ⟨L, hL, hlip⟩ := isLC_iff.1 hf
  exact isLLCOn_iff.2 fun _ _ ↦ ⟨L, hL.le, Set.univ, univ_mem, fun y _ z _ ↦ hlip y z⟩

/-- Equivalence between `IsLC f` and `LipschitzWith K f` for a strictly positive `K : NNReal`. -/
theorem isLC_iff_exists_lipschitzWith :
    IsLC f ↔ ∃ K : NNReal, 0 < K ∧ LipschitzWith K f := by
  rw [isLC_iff]
  refine ⟨fun ⟨L, hL, hlip⟩ ↦ ⟨Real.toNNReal L, Real.toNNReal_pos.2 hL,
      LipschitzWith.of_dist_le_mul fun y z ↦ ?_⟩,
    fun ⟨K, hK, hlip⟩ ↦ ⟨(K : ℝ), NNReal.coe_pos.2 hK, fun y z ↦ ?_⟩⟩
  · rw [Real.coe_toNNReal L hL.le, Real.dist_eq, dist_eq_norm]; exact hlip y z
  · have h := hlip.dist_le_mul y z; rwa [Real.dist_eq, dist_eq_norm] at h

/-- Every componentwise globally Lipschitz vector function is componentwise LLC on `X₀`. -/
theorem IsVectorLC.isVectorLLCOn {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ}
    (hF : IsVectorLC F) : IsVectorLLCOn X₀ F :=
  isVectorLLCOn_iff.2 fun i ↦ ((isVectorLC_iff.1 hF) i).isLLCOn

/-- Every real-valued function convex on an open set `X₀ ⊆ ℝⁿ` is locally Lipschitz (`IsLLCOn`) on
`X₀`. -/
theorem isLLCOn_of_convexOn_open (hopen : IsOpen X₀) (hf : ConvexOn ℝ X₀ f) : IsLLCOn X₀ f := by
  refine isLLCOn_iff.2 fun x hx ↦ ?_
  obtain ⟨K, t, ht, hlip⟩ := hf.locallyLipschitzOn hopen hx
  refine ⟨(K : ℝ), K.coe_nonneg, t, (nhdsWithin_eq_nhds.2 (hopen.mem_nhds hx)) ▸ ht,
    fun y hy z hz ↦ ?_⟩
  simpa [Real.dist_eq, dist_eq_norm] using hlip.dist_le_mul y hy z hz

/-- Every convex function `f : ℝⁿ → ℝ` on `Set.univ` is locally Lipschitz (`IsLLCOn`) on any subset
`X₀ ⊆ ℝⁿ`. -/
theorem isLLCOn_of_convexOn_univ (hf : ConvexOn ℝ Set.univ f) : IsLLCOn X₀ f :=
  isLLCOn_iff.2 fun x _ ↦ isLLCOn_iff.1 (isLLCOn_of_convexOn_open isOpen_univ hf) x trivial

/-- **Rademacher's theorem** on open `X₀ ⊆ ℝⁿ`: every `IsLLCOn X₀ f` function is Fréchet
differentiable almost everywhere on `X₀` with respect to Lebesgue measure. -/
theorem ae_differentiableAt_of_isLLCOn_open (hopen : IsOpen X₀) (hf : IsLLCOn X₀ f) :
    ∀ᵐ y ∂MeasureTheory.volume, y ∈ X₀ → DifferentiableAt ℝ f y :=
  hf.locallyLipschitzOn.ae_differentiableAt_of_mem hopen

/-- Under `IsLocallyLipschitzAt f x`, `clarkeDirDeriv f x d` is neither `⊤` nor `⊥`. -/
theorem clarkeDirDeriv_ne_top_and_ne_bot_of_isLocallyLipschitzAt
    (hf : IsLocallyLipschitzAt f x) (d : EuclideanSpace ℝ (Fin n)) :
    clarkeDirDeriv f x d ≠ ⊤ ∧ clarkeDirDeriv f x d ≠ ⊥ :=
  let ⟨_, hK⟩ := hf; ⟨hK.clarkeDirDeriv_ne_top d, hK.clarkeDirDeriv_ne_bot d⟩

private lemma hasBasis_nhds_prod_nhdsGT_clarke (x : EuclideanSpace ℝ (Fin n)) :
    (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)).HasBasis (0 < ·)
      (fun δ : ℝ ↦ {p : EuclideanSpace ℝ (Fin n) × ℝ |
        ‖p.1 - x‖ ≤ δ ∧ 0 < p.2 ∧ p.2 < δ}) := by
  rw [Filter.hasBasis_iff]
  refine fun S ↦ ⟨fun hS ↦ ?_, fun ⟨δ, hδ, hsub⟩ ↦ ?_⟩
  · obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.1 hS
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.mem_nhdsWithin_iff.1 hV
    refine ⟨min (r₁ / 2) r₂, lt_min (half_pos hr₁) hr₂, fun p ⟨hp₁, hp₂, hp₃⟩ ↦ hUV ⟨?_, ?_⟩⟩
    · exact hb₁ (Metric.mem_ball.2 <| by
        rw [dist_eq_norm]; exact (hp₁.trans (min_le_left _ _)).trans_lt (half_lt_self hr₁))
    · exact hb₂ ⟨Metric.mem_ball.2 <| by
        rw [Real.dist_eq, sub_zero, abs_of_pos hp₂]; exact hp₃.trans_le (min_le_right _ _), hp₂⟩
  · refine Filter.mem_of_superset
      (Filter.prod_mem_prod (Metric.ball_mem_nhds x hδ) (Ioo_mem_nhdsGT hδ))
      (fun p ⟨hp₁, hp₂, hp₃⟩ ↦ hsub ⟨?_, hp₂, hp₃⟩)
    rw [Metric.mem_ball, dist_eq_norm] at hp₁; exact hp₁.le

private lemma coe_csSup_eq_sSup_image_coe {A : Set ℝ} (hne : A.Nonempty) (hbdd : BddAbove A) :
    ((sSup A : ℝ) : EReal) = sSup ((fun r : ℝ ↦ (r : EReal)) '' A) := by
  refine le_antisymm ?_ (sSup_le fun _ ⟨a, ha, h⟩ ↦ h ▸ EReal.coe_le_coe_iff.2 (le_csSup hbdd ha))
  set z : EReal := sSup ((fun r : ℝ ↦ (r : EReal)) '' A)
  obtain ⟨a₀, ha₀⟩ := hne; obtain ⟨M, hM⟩ := hbdd
  have hz_bot : z ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot a₀)
    (le_sSup (mem_image_of_mem _ ha₀))
  have hz_top : z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top M) <|
    sSup_le fun _ ⟨a, ha, h⟩ ↦ h ▸ EReal.coe_le_coe_iff.2 (hM ha)
  rw [← EReal.coe_toReal hz_top hz_bot, EReal.coe_le_coe_iff]
  exact csSup_le ⟨a₀, ha₀⟩ fun a ha ↦ EReal.coe_le_coe_iff.1 <| by
    rw [EReal.coe_toReal hz_top hz_bot]; exact le_sSup (mem_image_of_mem _ ha)

private lemma coe_ciInf_eq_iInf_coe {ι : Type*} [Nonempty ι] {φ : ι → ℝ}
    (hbdd : BddBelow (Set.range φ)) :
    ((⨅ i, φ i : ℝ) : EReal) = ⨅ i, (φ i : EReal) := by
  refine le_antisymm (le_iInf fun i ↦ EReal.coe_le_coe_iff.2 (ciInf_le hbdd i)) ?_
  set z : EReal := ⨅ i, (φ i : EReal)
  obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨m, hm⟩ := hbdd
  have hz_top : z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top (φ i₀)) (iInf_le _ i₀)
  have hz_bot : z ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) <|
    le_iInf fun i ↦ EReal.coe_le_coe_iff.2 (hm ⟨i, rfl⟩)
  rw [← EReal.coe_toReal hz_top hz_bot, EReal.coe_le_coe_iff]
  exact le_ciInf fun i ↦ EReal.coe_le_coe_iff.1 <| by
    rw [EReal.coe_toReal hz_top hz_bot]; exact iInf_le _ i

/-- Exact `inf_{δ > 0} sup_{‖y - x‖ ≤ δ, 0 < t < δ}` representation of `clarkeDirDeriv` in `EReal`.
-/
theorem clarkeDirDeriv_eq_iInf_sSup
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x d : EuclideanSpace ℝ (Fin n)) :
    clarkeDirDeriv f x d =
      ⨅ δ : {δ : ℝ // 0 < δ},
        sSup ((fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          (((f (p.1 + p.2 • d) - f p.1) / p.2 : ℝ) : EReal)) ''
          {p | ‖p.1 - x‖ ≤ δ.1 ∧ 0 < p.2 ∧ p.2 < δ.1}) := by
  rw [clarkeDirDeriv_def, (hasBasis_nhds_prod_nhdsGT_clarke x).limsup_eq_iInf_iSup]
  simp only [sSup_image]
  exact le_antisymm (le_iInf fun δ ↦ iInf₂_le δ.1 δ.2)
    (le_iInf₂ fun δ hδ ↦ iInf_le _ (⟨δ, hδ⟩ : {δ : ℝ // 0 < δ}))

private lemma toReal_clarkeDirDeriv_eq_ciInf_aux {P : ℝ → Prop} [Nonempty {δ : ℝ // P δ}]
    (hP_pos : ∀ δ : {δ : ℝ // P δ}, 0 < δ.1) (hf : IsLocallyLipschitzAt f x)
    (hbddA : ∀ δ : {δ : ℝ // P δ},
      BddAbove ((fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (f (p.1 + p.2 • d) - f p.1) / p.2) ''
        {p | ‖p.1 - x‖ ≤ δ.1 ∧ 0 < p.2 ∧ p.2 < δ.1}))
    (heq : clarkeDirDeriv f x d =
      ⨅ δ : {δ : ℝ // P δ}, sSup ((fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (((f (p.1 + p.2 • d) - f p.1) / p.2 : ℝ) : EReal)) ''
        {p | ‖p.1 - x‖ ≤ δ.1 ∧ 0 < p.2 ∧ p.2 < δ.1})) :
    (clarkeDirDeriv f x d).toReal =
      ⨅ δ : {δ : ℝ // P δ}, sSup ((fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (f (p.1 + p.2 • d) - f p.1) / p.2) '' {p | ‖p.1 - x‖ ≤ δ.1 ∧ 0 < p.2 ∧ p.2 < δ.1}) := by
  obtain ⟨K₀, hK₀⟩ := hf
  let S : ℝ → Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    fun δ ↦ {p | ‖p.1 - x‖ ≤ δ ∧ 0 < p.2 ∧ p.2 < δ}
  let q : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ (f (p.1 + p.2 • d) - f p.1) / p.2
  have hne : ∀ δ : {δ : ℝ // P δ}, (q '' S δ.1).Nonempty := fun δ ↦
    ⟨q (x, δ.1 / 2), (x, δ.1 / 2),
      ⟨by simp [(hP_pos δ).le], half_pos (hP_pos δ), half_lt_self (hP_pos δ)⟩, rfl⟩
  have hcoe_sup : ∀ δ : {δ : ℝ // P δ},
      ((sSup (q '' S δ.1) : ℝ) : EReal) = sSup ((fun p ↦ ((q p : ℝ) : EReal)) '' S δ.1) :=
    fun δ ↦ by rw [coe_csSup_eq_sSup_image_coe (hne δ) (hbddA δ), ← Set.image_comp]; rfl
  have hbddB : BddBelow (Set.range fun δ : {δ : ℝ // P δ} ↦ sSup (q '' S δ.1)) := by
    refine ⟨(clarkeDirDeriv f x d).toReal, ?_⟩
    rintro _ ⟨δ, rfl⟩
    rw [← EReal.coe_le_coe_iff, hK₀.coe_toReal_clarkeDirDeriv d, hcoe_sup δ, heq]
    exact iInf_le _ δ
  change (clarkeDirDeriv f x d).toReal = ⨅ δ : {δ : ℝ // P δ}, sSup (q '' S δ.1)
  rw [← EReal.coe_eq_coe_iff, hK₀.coe_toReal_clarkeDirDeriv d, coe_ciInf_eq_iInf_coe hbddB, heq]
  exact iInf_congr fun δ ↦ (hcoe_sup δ).symm

/-- Exact real `inf_{δ > 0} sup_{‖y - x‖ ≤ δ, 0 < t < δ}` formula for
`(clarkeDirDeriv f x d).toReal` when `f` is locally Lipschitz on `ℝⁿ`. -/
theorem toReal_clarkeDirDeriv_eq_iInf_sSup_of_isLLCOn_univ
    (hf : IsLLCOn Set.univ f) (x d : EuclideanSpace ℝ (Fin n)) :
    (clarkeDirDeriv f x d).toReal =
      ⨅ δ : {δ : ℝ // 0 < δ}, sSup ((fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (f (p.1 + p.2 • d) - f p.1) / p.2) '' {p | ‖p.1 - x‖ ≤ δ.1 ∧ 0 < p.2 ∧ p.2 < δ.1}) := by
  have : Nonempty {δ : ℝ // 0 < δ} := ⟨⟨1, zero_lt_one⟩⟩
  have hlip : LocallyLipschitz f := isLLCOn_univ_iff_locallyLipschitz.1 hf
  refine toReal_clarkeDirDeriv_eq_ciInf_aux (fun δ ↦ δ.2) (isLLCOn_iff.1 hf x trivial)
    (fun δ ↦ ?_) (clarkeDirDeriv_eq_iInf_sSup f x d)
  let R : ℝ := δ.1 + δ.1 * ‖d‖
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall x R) hlip.locallyLipschitzOn
  refine ⟨(K : ℝ) * ‖d‖, ?_⟩
  rintro _ ⟨p, ⟨hp₁, hp₂, hp₃⟩, rfl⟩
  have hy : p.1 ∈ Metric.closedBall x R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hp₁.trans (le_add_of_nonneg_right (mul_nonneg δ.2.le (norm_nonneg d)))
  have hyt : p.1 + p.2 • d ∈ Metric.closedBall x R := by
    rw [Metric.mem_closedBall, dist_eq_norm, show p.1 + p.2 • d - x = (p.1 - x) + p.2 • d by abel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hp₂.le]
    exact add_le_add hp₁ (mul_le_mul_of_nonneg_right hp₃.le (norm_nonneg d))
  refine (le_abs_self _).trans ?_
  rw [abs_div, abs_of_pos hp₂, div_le_iff₀ hp₂]
  have hdist := hK.dist_le_mul (p.1 + p.2 • d) hyt p.1 hy
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hp₂.le] at hdist
  linarith

/-- Under pointwise `IsLocallyLipschitzAt f x`, there exists `δ₀ > 0` such that
`(clarkeDirDeriv f x d).toReal` equals the real `inf_{0 < δ ≤ δ₀} sup` difference-quotient
formula. -/
theorem IsLocallyLipschitzAt.exists_pos_toReal_clarkeDirDeriv_eq_iInf_sSup
    (hf : IsLocallyLipschitzAt f x) (d : EuclideanSpace ℝ (Fin n)) :
    ∃ δ₀ > 0, (clarkeDirDeriv f x d).toReal =
      ⨅ δ : {δ : ℝ // 0 < δ ∧ δ ≤ δ₀}, sSup ((fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (f (p.1 + p.2 • d) - f p.1) / p.2) '' {p | ‖p.1 - x‖ ≤ δ.1 ∧ 0 < p.2 ∧ p.2 < δ.1}) := by
  obtain ⟨L, _, r₀, hr₀, hball⟩ := isLocallyLipschitzAt_iff_exists_pos_ball.1 hf
  let δ₀ : ℝ := r₀ / (2 * (‖d‖ + 1))
  have hδ₀ : 0 < δ₀ := div_pos hr₀ (by positivity)
  have : Nonempty {δ : ℝ // 0 < δ ∧ δ ≤ δ₀} := ⟨⟨δ₀, hδ₀, le_rfl⟩⟩
  refine ⟨δ₀, hδ₀, toReal_clarkeDirDeriv_eq_ciInf_aux (fun δ ↦ δ.2.1) hf (fun δ ↦ ?_) ?_⟩
  · refine ⟨L * ‖d‖, ?_⟩
    rintro _ ⟨p, ⟨hp₁, hp₂, hp₃⟩, rfl⟩
    have hδ_lt : δ.1 * (‖d‖ + 1) ≤ r₀ / 2 :=
      (mul_le_mul_of_nonneg_right δ.2.2 (by positivity : 0 ≤ ‖d‖ + 1)).trans_eq
        (by dsimp [δ₀]; field_simp)
    have h1 : δ.1 ≤ δ.1 * (‖d‖ + 1) := by nlinarith [δ.2.1, norm_nonneg d]
    have hy : p.1 ∈ Metric.ball x r₀ := by
      rw [Metric.mem_ball, dist_eq_norm]; linarith [half_lt_self hr₀]
    have hyt : p.1 + p.2 • d ∈ Metric.ball x r₀ := by
      rw [Metric.mem_ball, dist_eq_norm, show p.1 + p.2 • d - x = (p.1 - x) + p.2 • d by abel]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, Real.norm_of_nonneg hp₂.le]
      nlinarith [mul_le_mul_of_nonneg_right hp₃.le (norm_nonneg d), δ.2.1, half_lt_self hr₀]
    refine (le_abs_self _).trans ?_
    rw [abs_div, abs_of_pos hp₂, div_le_iff₀ hp₂]
    have hlip := hball _ hyt _ hy
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hp₂.le] at hlip; linarith
  · rw [clarkeDirDeriv_eq_iInf_sSup]
    refine le_antisymm
      (le_iInf fun δ ↦ iInf_le _ (⟨δ.1, δ.2.1⟩ : {δ : ℝ // 0 < δ})) (le_iInf fun δ ↦ ?_)
    let δ' : {δ : ℝ // 0 < δ ∧ δ ≤ δ₀} := ⟨min δ.1 δ₀, lt_min δ.2 hδ₀, min_le_right _ _⟩
    refine (iInf_le _ δ').trans (sSup_le_sSup (Set.image_mono fun p ⟨h1, h2, h3⟩ ↦ ?_))
    exact ⟨h1.trans (min_le_left _ _), h2, h3.trans_le (min_le_left _ _)⟩

/-- Real inner-product characterization of `clarkeGradSubdiff` under `IsLocallyLipschitzAt f x`. -/
theorem mem_clarkeGradSubdiff_iff_forall_inner_le_toReal (hf : IsLocallyLipschitzAt f x) :
    ξ ∈ clarkeGradSubdiff f x ↔ ∀ d, ⟪ξ, d⟫_ℝ ≤ (clarkeDirDeriv f x d).toReal := by
  obtain ⟨K, hK⟩ := hf
  rw [mem_clarkeGradSubdiff_iff_forall_inner_le]
  refine forall_congr' fun d ↦ ?_
  conv_lhs => rw [← hK.coe_toReal_clarkeDirDeriv d, EReal.coe_le_coe_iff]

/-- Attained real support maximum `(clarkeDirDeriv f x d).toReal = ⟪ξ, d⟫_ℝ` for some
`ξ ∈ clarkeGradSubdiff f x` under `IsLocallyLipschitzAt f x`. -/
theorem IsLocallyLipschitzAt.exists_mem_clarkeGradSubdiff_inner_eq_toReal
    (hf : IsLocallyLipschitzAt f x) (d : EuclideanSpace ℝ (Fin n)) :
    ∃ ξ ∈ clarkeGradSubdiff f x, ⟪ξ, d⟫_ℝ = (clarkeDirDeriv f x d).toReal := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨ξ, hξ, heq⟩ := hK.exists_mem_clarkeGradSubdiff_inner_eq d
  exact ⟨ξ, hξ, by rw [← heq, EReal.toReal_coe]⟩

/-- Finite-dimensional gradient convex-hull representation: under
`IsLocallyLipschitzAt f x`, `clarkeGradSubdiff f x` equals the convex hull of all limits of
`gradient f (u k)` along sequences `u k → x` at which `f` is Fréchet differentiable. -/
theorem clarkeGradSubdiff_eq_convexHull_gradient_limits (hf : IsLocallyLipschitzAt f x) :
    clarkeGradSubdiff f x =
      convexHull ℝ {g : EuclideanSpace ℝ (Fin n) |
        ∃ u : ℕ → EuclideanSpace ℝ (Fin n),
          Tendsto u atTop (𝓝 x) ∧ (∀ k, DifferentiableAt ℝ f (u k)) ∧
            Tendsto (fun k ↦ gradient f (u k)) atTop (𝓝 g)} := by
  let D := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
  have hpre : clarkeGradSubdiff f x = D.symm '' clarkeSubdiff f x := by
    ext g; rw [mem_clarkeGradSubdiff_iff]
    refine ⟨fun hg ↦ ⟨innerSL ℝ g, hg, ?_⟩, ?_⟩
    · have hDg : D g = innerSL ℝ g := rfl
      rw [← hDg, D.symm_apply_apply]
    · rintro ⟨M, hM, rfl⟩
      have hDM : innerSL ℝ (D.symm M) = D (D.symm M) := rfl
      rwa [hDM, D.apply_symm_apply]
  have hboul : D.symm '' bouligandJacobian f x =
      {g : EuclideanSpace ℝ (Fin n) |
        ∃ u : ℕ → EuclideanSpace ℝ (Fin n),
          Tendsto u atTop (𝓝 x) ∧ (∀ k, DifferentiableAt ℝ f (u k)) ∧
            Tendsto (fun k ↦ gradient f (u k)) atTop (𝓝 g)} := by
    ext g; constructor
    · rintro ⟨M, ⟨u, hux, hud, huf⟩, rfl⟩
      exact ⟨u, hux, hud, (D.symm.continuous.tendsto M).comp huf⟩
    · rintro ⟨u, hux, hud, hug⟩
      refine ⟨D g, ⟨u, hux, hud, ?_⟩, D.symm_apply_apply g⟩
      convert (D.continuous.tendsto g).comp hug using 1
      exact funext fun k ↦ (D.apply_symm_apply (fderiv ℝ f (u k))).symm
  have himg : ⇑D.symm '' convexHull ℝ (bouligandJacobian f x) =
      convexHull ℝ (⇑D.symm '' bouligandJacobian f x) :=
    D.symm.toLinearMap.image_convexHull (bouligandJacobian f x)
  rw [hpre, ← clarkeJacobian_eq_clarkeSubdiff hf, clarkeJacobian_def, himg, hboul]

/-- Euclidean convex subdifferential `∂_conv f(x) = {ξ ∈ ℝⁿ | ∀ y, f x + ⟪ξ, y - x⟫_ℝ ≤ f y}`. -/
def convexGradSubdiff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {ξ | ∀ y : EuclideanSpace ℝ (Fin n), f x + ⟪ξ, y - x⟫_ℝ ≤ f y}

/-- Definitional unfolding of `convexGradSubdiff`. -/
theorem convexGradSubdiff_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    convexGradSubdiff f x =
      {ξ | ∀ y : EuclideanSpace ℝ (Fin n), f x + ⟪ξ, y - x⟫_ℝ ≤ f y} := by rfl

/-- Membership characterization for `convexGradSubdiff`. -/
@[simp, grind =]
theorem mem_convexGradSubdiff_iff :
    ξ ∈ convexGradSubdiff f x ↔
      ∀ y : EuclideanSpace ℝ (Fin n), f x + ⟪ξ, y - x⟫_ℝ ≤ f y := by rfl

/-- For every function `f : ℝⁿ → ℝ`, `convexGradSubdiff f x ⊆ clarkeGradSubdiff f x`. -/
theorem convexGradSubdiff_subset_clarkeGradSubdiff
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    convexGradSubdiff f x ⊆ clarkeGradSubdiff f x := by
  intro ξ hξ
  rw [mem_clarkeGradSubdiff_iff]
  refine frechetSubdiff_coe_subset_clarkeSubdiff f x (subdifferential_subset_frechetSubdiff ?_)
  rw [TauCeti.mem_subdifferential_coe_iff]; exact hξ

/-- Agreement of the Clarke and convex subdifferentials for any convex function `f : ℝⁿ → ℝ`. -/
theorem clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn
    (hf : ConvexOn ℝ Set.univ f) :
    clarkeGradSubdiff f x = convexGradSubdiff f x :=
  VariationalAnalysis.clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hf
    (isLLCOn_iff.1 (isLLCOn_of_convexOn_univ (X₀ := Set.univ) hf) x trivial).continuousAt

/-- For an LLC function `f` on `ℝⁿ`, `clarkeGradSubdiff f x = convexGradSubdiff f x` at all `x` if
and only if `f` is convex on `ℝⁿ`. -/
theorem clarkeGradSubdiff_eq_convexGradSubdiff_iff_convexOn (hf : IsLLCOn Set.univ f) :
    (∀ x, clarkeGradSubdiff f x = convexGradSubdiff f x) ↔ ConvexOn ℝ Set.univ f := by
  have hllc := isLLCOn_iff.1 hf
  refine ⟨fun heq ↦ ⟨convex_univ, fun y _ z _ a b ha hb hab ↦ ?_⟩, fun hconv x ↦
    clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hconv⟩
  set x : EuclideanSpace ℝ (Fin n) := a • y + b • z
  obtain ⟨ξ, hξ⟩ := (hllc x trivial).nonempty_clarkeGradSubdiff
  rw [heq x, mem_convexGradSubdiff_iff] at hξ
  have hcomb : a • (y - x) + b • (z - x) = 0 := by
    dsimp [x]
    calc a • (y - (a • y + b • z)) + b • (z - (a • y + b • z))
        = (a • y + b • z) - (a + b) • (a • y + b • z) := by rw [smul_sub, smul_sub, add_smul]; abel
      _ = 0 := by rw [hab, one_smul, sub_self]
  have hinner : a * ⟪ξ, y - x⟫_ℝ + b * ⟪ξ, z - x⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  have hfx : a * f x + b * f x = f x := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hξ y) ha, mul_le_mul_of_nonneg_left (hξ z) hb]

/-- Necessary Clarke stationarity `0 ∈ clarkeGradSubdiff f x` at a local minimizer on open `X₀`. -/
theorem zero_mem_clarkeGradSubdiff_of_isLocalMinOn_open
    (hmin : IsLocalMinOn f X₀ x) (hopen : IsOpen X₀) (hx : x ∈ X₀) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ clarkeGradSubdiff f x :=
  zero_mem_clarkeGradSubdiff_of_isLocalMin (hmin.isLocalMin (hopen.mem_nhds hx))

/-- Convex subdifferential characterization of global minimizers:
`0 ∈ ∂_conv f(x) ↔ ∀ y, f x ≤ f y`. -/
theorem zero_mem_convexGradSubdiff_iff_forall_le :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ convexGradSubdiff f x ↔ ∀ y, f x ≤ f y := by
  simp

/-- Necessary and sufficient Clarke stationarity `0 ∈ clarkeGradSubdiff f x ↔ ∀ y, f x ≤ f y` for
any convex function `f : ℝⁿ → ℝ`. -/
theorem zero_mem_clarkeGradSubdiff_iff_forall_le_of_convexOn
    (hf : ConvexOn ℝ Set.univ f) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ clarkeGradSubdiff f x ↔ ∀ y, f x ≤ f y := by
  rw [clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hf,
    zero_mem_convexGradSubdiff_iff_forall_le]

/-- Locality of `clarkeDirDeriv` on an open set `X₀` under `EqOn f g X₀`. -/
theorem clarkeDirDeriv_eq_of_eqOn_open
    (hopen : IsOpen X₀) (hu : u ∈ X₀) (hfg : EqOn f g X₀) :
    clarkeDirDeriv f u = clarkeDirDeriv g u := by
  ext d; rw [clarkeDirDeriv_def, clarkeDirDeriv_def]; refine Filter.limsup_congr ?_
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1 + p.2 • d) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have hlim : Tendsto (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1 + p.2 • d)
      (𝓝 (u, (0 : ℝ))) (𝓝 u) := by simpa using hcont.tendsto (u, (0 : ℝ))
  have hev₁ : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝 u ×ˢ 𝓝[>] (0 : ℝ),
      p.1 + p.2 • d ∈ X₀ :=
    (hlim.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)).eventually
      (hopen.mem_nhds hu)
  have hev₂ : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × ℝ in 𝓝 u ×ˢ 𝓝[>] (0 : ℝ), p.1 ∈ X₀ :=
    Filter.mem_of_superset (Filter.prod_mem_prod (hopen.mem_nhds hu) univ_mem) fun _ hp ↦ hp.1
  filter_upwards [hev₁, hev₂] with p hp₁ hp₂; rw [hfg hp₁, hfg hp₂]

/-- Locality of `clarkeGradSubdiff` on an open set `X₀` under `EqOn f g X₀`. -/
theorem clarkeGradSubdiff_eq_of_eqOn_open
    (hopen : IsOpen X₀) (hu : u ∈ X₀) (hfg : EqOn f g X₀) :
    clarkeGradSubdiff f u = clarkeGradSubdiff g u := by
  ext ξ
  simp only [mem_clarkeGradSubdiff_iff_forall_inner_le, clarkeDirDeriv_eq_of_eqOn_open hopen hu hfg]

end ClarkePreliminaries

/-! ### 2. Scalar Invexity Bridges, Reiland's Cone Theorem, and Craven–Glover Reduction -/

section InvexAndReilandCone

variable {n : ℕ} {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
  {f : EuclideanSpace ℝ (Fin n) → ℝ} {x u g : EuclideanSpace ℝ (Fin n)}
  {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- Equivalence between `IsInvexAtWRT X f u η` and `(clarkeDirDeriv f u (η x u)).toReal ≤ f x - f u`
for all `x ∈ X`. -/
theorem isInvexAtWRT_iff_clarkeDirDeriv :
    IsInvexAtWRT X f u η ↔
      IsLocallyLipschitzAt f u ∧
        ∀ x ∈ X, (clarkeDirDeriv f u (η x u)).toReal ≤ f x - f u := by
  rw [isInvexAtWRT_iff]
  refine and_congr_right fun hf ↦ ⟨fun h x hx ↦ ?_, fun h x hx ξ hξ ↦ ?_⟩
  · obtain ⟨ξ, hξ, heq⟩ :=
      IsLocallyLipschitzAt.exists_mem_clarkeGradSubdiff_inner_eq_toReal hf (η x u)
    exact heq ▸ h x hx ξ hξ
  · exact ((mem_clarkeGradSubdiff_iff_forall_inner_le_toReal hf).1 hξ (η x u)).trans (h x hx)

/-- Equivalence between `IsStrictlyInvexAtWRT X f u η` and the strict Clarke directional derivative
inequality `(clarkeDirDeriv f u (η x u)).toReal < f x - f u` for `x ≠ u`. -/
theorem isStrictlyInvexAtWRT_iff_clarkeDirDeriv :
    IsStrictlyInvexAtWRT X f u η ↔
      IsLocallyLipschitzAt f u ∧
        ∀ x ∈ X, x ≠ u → (clarkeDirDeriv f u (η x u)).toReal < f x - f u := by
  rw [isStrictlyInvexAtWRT_iff]
  refine and_congr_right fun hf ↦ ⟨fun h x hx hxu ↦ ?_, fun h x hx hxu ξ hξ ↦ ?_⟩
  · obtain ⟨ξ, hξ, heq⟩ :=
      IsLocallyLipschitzAt.exists_mem_clarkeGradSubdiff_inner_eq_toReal hf (η x u)
    exact heq ▸ h x hx hxu ξ hξ
  · exact ((mem_clarkeGradSubdiff_iff_forall_inner_le_toReal hf).1 hξ (η x u)).trans_lt
      (h x hx hxu)

/-- Directional-derivative characterization of `IsPseudoinvexAtWRT`. -/
theorem isPseudoinvexAtWRT_iff_clarkeDirDeriv :
    IsPseudoinvexAtWRT X f u η ↔
      IsLocallyLipschitzAt f u ∧
        ∀ x ∈ X, 0 ≤ (clarkeDirDeriv f u (η x u)).toReal → f u ≤ f x := by
  rw [isPseudoinvexAtWRT_iff]
  refine and_congr_right fun hf ↦ ⟨fun h x hx hdir ↦ ?_, fun h x hx ξ hξ hinner ↦ ?_⟩
  · obtain ⟨ξ, hξ, heq⟩ :=
      IsLocallyLipschitzAt.exists_mem_clarkeGradSubdiff_inner_eq_toReal hf (η x u)
    exact h x hx ξ hξ (heq.symm ▸ hdir)
  · exact h x hx (hinner.trans
      ((mem_clarkeGradSubdiff_iff_forall_inner_le_toReal hf).1 hξ (η x u)))

/-- Directional-derivative characterization of `IsQuasiinvexAtWRT`. -/
theorem isQuasiinvexAtWRT_iff_clarkeDirDeriv :
    IsQuasiinvexAtWRT X f u η ↔
      IsLocallyLipschitzAt f u ∧
        ∀ x ∈ X, f x ≤ f u → (clarkeDirDeriv f u (η x u)).toReal ≤ 0 := by
  rw [isQuasiinvexAtWRT_iff]
  refine and_congr_right fun hf ↦ ⟨fun h x hx hle ↦ ?_, fun h x hx ξ hξ hle ↦ ?_⟩
  · obtain ⟨ξ, hξ, heq⟩ :=
      IsLocallyLipschitzAt.exists_mem_clarkeGradSubdiff_inner_eq_toReal hf (η x u)
    exact heq ▸ h x hx ξ hξ hle
  · exact ((mem_clarkeGradSubdiff_iff_forall_inner_le_toReal hf).1 hξ (η x u)).trans (h x hx hle)

/-- Every convex function `f : ℝⁿ → ℝ` is invex on any subset `X₀ ⊆ ℝⁿ` via `η x u = x - u`. -/
theorem isInvexOn_of_convexOn_univ (hf : ConvexOn ℝ Set.univ f) :
    IsInvexOn X₀ f := by
  have hllc : IsLLCOn X₀ f := isLLCOn_of_convexOn_univ hf
  refine isInvexOn_iff.2 ⟨hllc, fun x u ↦ x - u, fun u hu ↦ isInvexAtWRT_iff.2
    ⟨isLLCOn_iff.1 hllc u hu, fun x _ ξ hξ ↦ ?_⟩⟩
  rw [clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hf, mem_convexGradSubdiff_iff] at hξ
  linarith [hξ x]

/-- Smooth singleton reduction: `HasStrictFDerivAt f (innerSL ℝ g) u` implies
`clarkeGradSubdiff f u = {g}`. -/
theorem clarkeGradSubdiff_eq_singleton_of_hasStrictFDerivAt
    (hf : HasStrictFDerivAt f (innerSL ℝ g) u) :
    clarkeGradSubdiff f u = {g} :=
  hf.clarkeGradSubdiff_eq_singleton

/-- Strict Fréchet differentiability of `f` at `u` implies `IsLocallyLipschitzAt f u`. -/
theorem isLocallyLipschitzAt_of_hasStrictFDerivAt
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hf : HasStrictFDerivAt f L u) :
    IsLocallyLipschitzAt f u := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hf.isLittleO.bound zero_lt_one)
  refine ⟨‖L‖ + 1, by positivity, Metric.ball u r, Metric.ball_mem_nhds u hr, fun y hy z hz ↦ ?_⟩
  have hmem : (y, z) ∈ Metric.ball (u, u) r := by
    rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (Metric.mem_ball.1 hy) (Metric.mem_ball.1 hz)
  have hbd : |f y - f z - L (y - z)| ≤ ‖y - z‖ := by
    simpa [one_mul, Real.norm_eq_abs] using hball hmem
  have htri : |f y - f z| ≤ |f y - f z - L (y - z)| + |L (y - z)| := by
    simpa [sub_add_cancel] using abs_add_le (f y - f z - L (y - z)) (L (y - z))
  have hop : |L (y - z)| ≤ ‖L‖ * ‖y - z‖ := by simpa [Real.norm_eq_abs] using L.le_opNorm (y - z)
  linarith

/-- Reiland's epigraphical cone `reilandCone f x u` is convex for any `f`, `x`, and `u`. -/
theorem convex_reilandCone (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x u : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (reilandCone f x u) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rcases mem_reilandCone_iff.1 hz₁ with ⟨lam₁, hlam₁, ξ₁, hξ₁, rfl⟩
  rcases mem_reilandCone_iff.1 hz₂ with ⟨lam₂, hlam₂, ξ₂, hξ₂, rfl⟩
  rw [mem_reilandCone_iff]
  let lam : ℝ := a * lam₁ + b * lam₂
  have hlam : 0 ≤ lam := add_nonneg (mul_nonneg ha hlam₁) (mul_nonneg hb hlam₂)
  rcases eq_or_lt_of_le hlam with h0 | hpos
  · have ha₁ : a * lam₁ = 0 :=
      le_antisymm (by linarith [mul_nonneg hb hlam₂, h0.symm]) (mul_nonneg ha hlam₁)
    have hb₂ : b * lam₂ = 0 :=
      le_antisymm (by linarith [mul_nonneg ha hlam₁, h0.symm]) (mul_nonneg hb hlam₂)
    refine ⟨0, le_rfl, ξ₁, hξ₁, Prod.ext ?_ ?_⟩
    · simp [smul_smul, ha₁, hb₂]
    · dsimp; rw [← mul_assoc, ← mul_assoc, ha₁, hb₂]; ring
  · let w₁ : ℝ := a * lam₁ / lam
    let w₂ : ℝ := b * lam₂ / lam
    have hw₁ : 0 ≤ w₁ := div_nonneg (mul_nonneg ha hlam₁) hpos.le
    have hw₂ : 0 ≤ w₂ := div_nonneg (mul_nonneg hb hlam₂) hpos.le
    have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂, lam]; rw [← add_div, div_self hpos.ne']
    refine ⟨lam, hpos.le, w₁ • ξ₁ + w₂ • ξ₂,
      convex_clarkeGradSubdiff f u hξ₁ hξ₂ hw₁ hw₂ hw_sum, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_add, smul_smul]
      rw [mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']
    · dsimp [lam]; ring

/-- Reiland's characterization of nonsmooth invexity: for LLC `f` on `X₀` such that
`reilandCone f x u` is closed for all `x, u ∈ X₀`, `f` is invex on `X₀` if and only if every
Clarke stationary point `u ∈ X₀` (`0 ∈ ∂_C f(u)`) is a global minimizer of `f` on `X₀`. -/
theorem isInvexOn_iff_stationary_isMinOn
    (hf : IsLLCOn X₀ f) (hClosed : ∀ x ∈ X₀, ∀ u ∈ X₀, IsClosed (reilandCone f x u)) :
    IsInvexOn X₀ f ↔
      ∀ u ∈ X₀, (0 : EuclideanSpace ℝ (Fin n)) ∈ clarkeGradSubdiff f u → IsMinOn f X₀ u := by
  have hf' := isLLCOn_iff.1 hf
  constructor
  · intro hinv u hu h0 x hx
    rcases isInvexOn_iff.1 hinv with ⟨_, η, hη⟩
    have hineq := (isInvexAtWRT_iff.1 (hη u hu)).2 x hx 0 h0
    rw [inner_zero_left] at hineq; change f u ≤ f x; linarith
  · intro hstat
    have hex : ∀ x u : EuclideanSpace ℝ (Fin n), ∃ v : EuclideanSpace ℝ (Fin n),
        x ∈ X₀ → u ∈ X₀ → ∀ ξ ∈ clarkeGradSubdiff f u, ⟪ξ, v⟫_ℝ ≤ f x - f u := by
      intro x u
      by_cases hmem : x ∈ X₀ ∧ u ∈ X₀
      · rcases hmem with ⟨hx, hu⟩
        have hp₀ : ((0 : EuclideanSpace ℝ (Fin n)), (-1 : ℝ)) ∉ reilandCone f x u := by
          intro hp; rcases mem_reilandCone_iff.1 hp with ⟨lam, hlam, ξ, hξ, heq⟩
          have hfst : lam • ξ = 0 := (Prod.mk.inj heq).1.symm
          have hsnd : lam * (f x - f u) = -1 := (Prod.mk.inj heq).2.symm
          have hlam_ne : lam ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hsnd; norm_num at hsnd
          have hlam_pos : 0 < lam := lt_of_le_of_ne hlam hlam_ne.symm
          have hξ0 : ξ = 0 := (smul_eq_zero.1 hfst).resolve_left hlam_ne
          have hmin : f u ≤ f x := hstat u hu (hξ0 ▸ hξ) hx
          nlinarith
        obtain ⟨L, α, hL_pt, hL_cone⟩ :=
          geometric_hahn_banach_point_closed (convex_reilandCone f x u) (hClosed x hx u hu) hp₀
        obtain ⟨ξ₀, hξ₀⟩ := (hf' u hu).nonempty_clarkeGradSubdiff
        have h0_mem : (0 : EuclideanSpace ℝ (Fin n) × ℝ) ∈ reilandCone f x u :=
          mem_reilandCone_iff.2 ⟨0, le_rfl, ξ₀, hξ₀, by ext <;> simp⟩
        have hα_neg : α < 0 := by simpa using hL_cone _ h0_mem
        have hL_nonneg : ∀ z ∈ reilandCone f x u, 0 ≤ L z := by
          intro z hz; by_contra! hneg
          rcases mem_reilandCone_iff.1 hz with ⟨lam, hlam, ξ, hξ, rfl⟩
          let t : ℝ := α / L (lam • ξ, lam * (f x - f u)) + 1
          have ht_pos : 0 < t := add_pos (div_pos_of_neg_of_neg hα_neg hneg) zero_lt_one
          have htz_mem : t • (lam • ξ, lam * (f x - f u)) ∈ reilandCone f x u :=
            mem_reilandCone_iff.2 ⟨t * lam, mul_nonneg ht_pos.le hlam, ξ, hξ,
              by simp [smul_smul, mul_assoc]⟩
          have hlt := hL_cone _ htz_mem; rw [L.map_smul, smul_eq_mul] at hlt
          have hcalc : t * L (lam • ξ, lam * (f x - f u)) =
              α + L (lam • ξ, lam * (f x - f u)) := by
            dsimp [t]; rw [add_mul, one_mul, div_mul_cancel₀ _ hneg.ne]
          linarith
        let c : ℝ := L (0, 1)
        have hc_pos : 0 < c := by
          have h1 : L ((0 : EuclideanSpace ℝ (Fin n)), (-1 : ℝ)) = -c := by
            dsimp [c]
            rw [show ((0 : EuclideanSpace ℝ (Fin n)), (-1 : ℝ)) =
              -((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) by ext <;> simp, L.map_neg]
          linarith
        let L₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
          L.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
        let w₀ : EuclideanSpace ℝ (Fin n) :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L₁
        refine ⟨(-c⁻¹) • w₀, fun _ _ ξ hξ ↦ ?_⟩
        have hmem_cone : (ξ, f x - f u) ∈ reilandCone f x u :=
          mem_reilandCone_iff.2 ⟨1, zero_le_one, ξ, hξ, by simp⟩
        have hdecomp : (ξ, f x - f u) =
            (ξ, (0 : ℝ)) + (f x - f u) • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) := by
          ext <;> simp
        have hineq := hL_nonneg _ hmem_cone
        rw [hdecomp, L.map_add, L.map_smul, smul_eq_mul] at hineq
        have hw₀ : L (ξ, 0) = ⟪ξ, w₀⟫_ℝ := by
          change L₁ ξ = ⟪ξ, w₀⟫_ℝ; rw [real_inner_comm]
          exact (DFunLike.congr_fun
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply L₁) ξ).symm
        rw [hw₀] at hineq; rw [real_inner_smul_right]
        have hmul := mul_le_mul_of_nonneg_left hineq (inv_pos.2 hc_pos).le
        have hcancel : c⁻¹ * ((f x - f u) * c) = f x - f u := by
          rw [mul_comm (f x - f u) c, inv_mul_cancel_left₀ hc_pos.ne']
        linarith
      · exact ⟨0, fun hx hu ↦ False.elim (hmem ⟨hx, hu⟩)⟩
    choose η hη using hex
    exact isInvexOn_iff.2 ⟨hf, η, fun u hu ↦ isInvexAtWRT_iff.2
      ⟨hf' u hu, fun x hx ξ hξ ↦ hη x u hx hu ξ hξ⟩⟩

/-- Singleton Clarke subdifferential `clarkeGradSubdiff f u = {g}` implies `reilandCone f x u` is
closed unconditionally. -/
theorem isClosed_reilandCone_of_subdiff_singleton
    (hsub : clarkeGradSubdiff f u = {g}) :
    IsClosed (reilandCone f x u) := by
  let d : ℝ := f x - f u
  let denom : ℝ := ‖g‖ ^ 2 + d ^ 2
  by_cases hdenom : denom = 0
  · have hg0 : g = 0 := norm_eq_zero.1 <| sq_eq_zero_iff.1 <|
      le_antisymm (by dsimp [denom] at hdenom; nlinarith [sq_nonneg d]) (sq_nonneg _)
    have hd0 : d = 0 := sq_eq_zero_iff.1 <|
      le_antisymm (by dsimp [denom] at hdenom; nlinarith [sq_nonneg ‖g‖]) (sq_nonneg _)
    have heq : reilandCone f x u = {(0, 0)} := by
      ext z; simp only [mem_reilandCone_iff, hsub, mem_singleton_iff]
      refine ⟨?_, fun hz ↦ ⟨0, le_rfl, g, rfl, by simp [hz]⟩⟩
      rintro ⟨lam, _, ξ, hξg, rfl⟩
      rw [hξg]; change (lam • g, lam * d) = (0, 0); simp [hg0, hd0]
    rw [heq]; exact isClosed_singleton
  · let φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦ (⟪z.1, g⟫_ℝ + z.2 * d) / denom
    have hφ_cont : Continuous φ :=
      ((continuous_fst.inner continuous_const).add
        (continuous_snd.mul continuous_const)).div_const denom
    have heq : reilandCone f x u = {z | 0 ≤ φ z} ∩ {z | z = (φ z • g, φ z * d)} := by
      ext z
      simp only [mem_reilandCone_iff, hsub, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq]
      refine ⟨?_, fun ⟨hφ_nonneg, hz_eq⟩ ↦ ⟨φ z, hφ_nonneg, g, rfl, hz_eq⟩⟩
      rintro ⟨lam, hlam, ξ, hξg, rfl⟩; rw [hξg]
      have hφ_val : φ (lam • g, lam * d) = lam := by
        dsimp [φ, denom]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
          show lam * ‖g‖ ^ 2 + lam * d * d = lam * (‖g‖ ^ 2 + d ^ 2) by ring]
        exact mul_div_cancel_right₀ lam hdenom
      rw [hφ_val]; exact ⟨hlam, rfl⟩
    rw [heq]
    exact (isClosed_le continuous_const hφ_cont).inter
      (isClosed_eq continuous_id
        ((hφ_cont.smul continuous_const).prodMk (hφ_cont.mul continuous_const)))

/-- If `f` has strict Fréchet derivative `innerSL ℝ g` at `u`, then `reilandCone f x u` is closed.
-/
theorem isClosed_reilandCone_of_hasStrictFDerivAt
    (hf : HasStrictFDerivAt f (innerSL ℝ g) u) :
    IsClosed (reilandCone f x u) :=
  isClosed_reilandCone_of_subdiff_singleton hf.clarkeGradSubdiff_eq_singleton

/-- Craven–Glover smooth reduction: if `f` has strict gradient `grad u` at every `u ∈ X₀`, then
`IsInvexOn X₀ f` holds iff every stationary point (`grad u = 0`) is a global minimizer on `X₀`. -/
theorem isInvexOn_iff_stationary_isMinOn_of_hasStrictFDerivAt
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hstrict : ∀ u ∈ X₀, HasStrictFDerivAt f (innerSL ℝ (grad u)) u) :
    IsInvexOn X₀ f ↔ ∀ u ∈ X₀, grad u = 0 → IsMinOn f X₀ u := by
  have hllc : IsLLCOn X₀ f := isLLCOn_iff.2 fun u hu ↦
    isLocallyLipschitzAt_of_hasStrictFDerivAt (hstrict u hu)
  have hcl : ∀ x ∈ X₀, ∀ u ∈ X₀, IsClosed (reilandCone f x u) := fun _ _ u hu ↦
    isClosed_reilandCone_of_hasStrictFDerivAt (hstrict u hu)
  rw [isInvexOn_iff_stationary_isMinOn hllc hcl]
  refine forall₂_congr fun u hu ↦ ?_
  rw [(hstrict u hu).clarkeGradSubdiff_eq_singleton, Set.mem_singleton_iff, eq_comm]

end InvexAndReilandCone

end Papers.arxiv_2603_00125
