module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Uderzo, "On Lipschitzian properties of
   multifunctions defined implicitly by "split" feasibility problems", arXiv:2603.29703,
   https://arxiv.org/abs/2603.29703. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.Optimization.VariationalAnalysis.MinimalTime
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Analysis.GradientFlow.Slope

import PaperLib.Analysis.Convex.CompositionSubdiff
import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Optimization.VariationalAnalysis.ConvexErrorBound
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Tools from Convex Analysis

This module develops the convex-analytic infrastructure on general real normed and Banach spaces
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Convex normal cones and enlargements**: closedness, convexity, membership of `0`,
   triviality at interior points of `VariationalAnalysis.dualNormalCone`, and convexity and
   distance-radius identities for `Metric.cthickening`.
2. **Moreau–Rockafellar subdifferential and calculus rules**: `convexSubdiff` via
   `TauCeti.subdifferential`, extended-real and real-valued sum rules under continuity at the
   reference point, and chain rules for precomposition with continuous linear maps.
3. **Subdifferential of the distance function**: exact characterizations of the convex
   subdifferential of `x ↦ Metric.infDist x Ω` both on `Ω` and outside `Ω`, together with the
   unified closed-ball inclusion.
4. **Descending slope representation and global convex error bound**: exact equality between
   `TauCeti.descendingSlope φ x₀` and `Metric.infEDist 0 (convexSubdiff φ x₀)` for extended-real
   convex functions, the subdifferential slope modulus `subdiffSlopeModulus`, and the global
   convex error bound on Banach spaces.
5. **Convexity of set-valued distance functions**: `IsConvexMultifunction`, convexity of the
   effective domain, convexity of the extended-real epigraph of `(x, y) ↦ infEDist y (F x)`, and
   `ConvexOn` for `Metric.infDist` on the domain product and globally.

## Main declarations

* Normal cones and thickenings: `isClosed_dualNormalCone`, `convex_dualNormalCone`,
  `zero_mem_dualNormalCone`, `dualNormalCone_eq_singleton_zero_of_mem_interior`,
  `convex_cthickening_of_convex`, `self_mem_cthickening_infDist`,
  `cthickening_infDist_eq_self_of_mem`.
* Convex subdifferential and calculus: `convexSubdiff`, `convexSubdiff_def`,
  `mem_convexSubdiff_iff`, `mem_convexSubdiff_coe_iff`, `convexSubdiff_add_eq`,
  `convexSubdiff_add_coe_eq`, `convexSubdiff_comp_continuousLinearMap_eq`,
  `convexSubdiff_coe_comp_continuousLinearMap_eq`.
* Distance subdifferential: `convexSubdiff_infDist_of_mem`, `convexSubdiff_infDist_of_notMem`,
  `convexSubdiff_infDist_eq`, `convexSubdiff_infDist_subset_closedBall`.
* Descending slope and error bound: `descendingSlope_eq_infEDist_convexSubdiff`,
  `descendingSlope_coe_eq_infEDist_convexSubdiff`, `subdiffSlopeModulus`,
  `subdiffSlopeModulus_def`, `subdiffSlopeModulus_eq_sInf_infEDist`,
  `subdiffSlopeModulus_ne_top`, `convex_global_error_bound`,
  `infEDist_sublevel_le_of_pos_le_subdiff`.
* Convex multifunctions: `IsConvexMultifunction`, `isConvexMultifunction_def`,
  `isConvexMultifunction_iff`, `IsConvexMultifunction.convex_dom`,
  `convex_epigraph_infEDist_of_isConvexMultifunction`,
  `convexOn_infDist_of_isConvexMultifunction`,
  `convexOn_infDist_univ_of_isConvexMultifunction`.

## Source correspondence

Anchored to `Reich80b.tex` (Section 2,
`Tools from convex analysis`, lines 796–902):

* Normal cone properties (lines 802–810): `isClosed_dualNormalCone`, `convex_dualNormalCone`,
  `zero_mem_dualNormalCone`, `dualNormalCone_eq_singleton_zero_of_mem_interior`,
  `convex_cthickening_of_convex`, `self_mem_cthickening_infDist`,
  `cthickening_infDist_eq_self_of_mem`.
* Subdifferential and calculus (`\eqref{eq:subdsumr}`, `\eqref{eq:subdchainr}`, lines 811–840):
  `convexSubdiff`, `convexSubdiff_add_eq`, `convexSubdiff_add_coe_eq`,
  `convexSubdiff_comp_continuousLinearMap_eq`, `convexSubdiff_coe_comp_continuousLinearMap_eq`.
* Distance subdifferential (`\eqref{eq:subddist}`, lines 841–856):
  `convexSubdiff_infDist_of_mem`, `convexSubdiff_infDist_of_notMem`, `convexSubdiff_infDist_eq`,
  `convexSubdiff_infDist_subset_closedBall`.
* Strong slope and global convex error bound (`\eqref{eq:stslsubdifest}`, lines 858–886):
  `descendingSlope_eq_infEDist_convexSubdiff`, `descendingSlope_coe_eq_infEDist_convexSubdiff`,
  `subdiffSlopeModulus`, `convex_global_error_bound`, `infEDist_sublevel_le_of_pos_le_subdiff`.
* Convex multifunctions (`\label{lem:convmfunct}`, lines 888–898):
  `IsConvexMultifunction`, `IsConvexMultifunction.convex_dom`,
  `convex_epigraph_infEDist_of_isConvexMultifunction`, `convexOn_infDist_of_isConvexMultifunction`,
  `convexOn_infDist_univ_of_isConvexMultifunction`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2603_29703

section NormalConeAndThickening

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The convex normal cone `VariationalAnalysis.dualNormalCone Ω x₀` is norm-closed in
`StrongDual ℝ X`. -/
theorem isClosed_dualNormalCone (Ω : Set X) (x₀ : X) :
    IsClosed (VariationalAnalysis.dualNormalCone Ω x₀) :=
  VariationalAnalysis.isClosed_dualNormalCone Ω x₀

/-- The convex normal cone `VariationalAnalysis.dualNormalCone Ω x₀` is convex in
`StrongDual ℝ X`. -/
theorem convex_dualNormalCone (Ω : Set X) (x₀ : X) :
    Convex ℝ (VariationalAnalysis.dualNormalCone Ω x₀) :=
  VariationalAnalysis.convex_dualNormalCone Ω x₀

/-- Whenever `x₀ ∈ Ω`, the zero functional belongs to `VariationalAnalysis.dualNormalCone Ω x₀`. -/
theorem zero_mem_dualNormalCone {Ω : Set X} {x₀ : X} (hx₀ : x₀ ∈ Ω) :
    (0 : StrongDual ℝ X) ∈ VariationalAnalysis.dualNormalCone Ω x₀ :=
  VariationalAnalysis.zero_mem_dualNormalCone_iff.2 hx₀

/-- Whenever `x₀` lies in the topological interior of `Ω`, the convex normal cone at `x₀`
reduces to `{0}`. -/
theorem dualNormalCone_eq_singleton_zero_of_mem_interior {Ω : Set X} {x₀ : X}
    (hx₀ : x₀ ∈ interior Ω) :
    VariationalAnalysis.dualNormalCone Ω x₀ = {0} := by
  ext xStar
  rw [Set.mem_singleton_iff]
  refine ⟨fun hxStar ↦ ContinuousLinearMap.ext fun v ↦ ?_, ?_⟩
  · by_cases hv : v = 0
    · simp [hv]
    · obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx₀)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
      let t : ℝ := r / (2 * ‖v‖)
      have ht_pos : 0 < t := div_pos hr_pos (by positivity)
      have htnorm : ‖t • v‖ < r := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        exact (by simp only [t]; field_simp [hv_pos.ne'] : t * ‖v‖ = r / 2).trans_lt
          (half_lt_self hr_pos)
      have hmem1 : x₀ + t • v ∈ Ω := hr_ball (by simpa [Metric.mem_ball, dist_eq_norm] using htnorm)
      have hmem2 : x₀ - t • v ∈ Ω := hr_ball (by
        simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, norm_neg] using htnorm)
      have h1 := (VariationalAnalysis.mem_dualNormalCone_iff.1 hxStar).2 (x₀ + t • v) hmem1
      have h2 := (VariationalAnalysis.mem_dualNormalCone_iff.1 hxStar).2 (x₀ - t • v) hmem2
      rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h1
      rw [sub_sub_cancel_left, map_neg, map_smul, smul_eq_mul] at h2
      have hmul : t * xStar v = 0 := by linarith
      exact (mul_eq_zero.1 hmul).resolve_left ht_pos.ne'
  · rintro rfl
    exact zero_mem_dualNormalCone (interior_subset hx₀)

/-- Any closed `r`-thickening (`0 ≤ r`) of a nonempty convex set `Ω` in a real normed space is
convex. -/
theorem convex_cthickening_of_convex {Ω : Set X} (hne : Ω.Nonempty) (hcv : Convex ℝ Ω) {r : ℝ}
    (hr : 0 ≤ r) : Convex ℝ (Metric.cthickening r Ω) := by
  intro x hx y hy a b ha hb hab
  rw [TauCeti.mem_cthickening_iff_infDist_le hne hr] at hx hy ⊢
  have hconv := (VariationalAnalysis.convexOn_infDist hne hcv).2
    (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hconv
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

omit [NormedSpace ℝ X] in
/-- Every point `x` belongs to the closed thickening of a nonempty set `Ω` at radius
`Metric.infDist x Ω`. -/
theorem self_mem_cthickening_infDist {Ω : Set X} (hne : Ω.Nonempty) (x : X) :
    x ∈ Metric.cthickening (Metric.infDist x Ω) Ω :=
  (TauCeti.mem_cthickening_iff_infDist_le hne Metric.infDist_nonneg).2 le_rfl

omit [NormedSpace ℝ X] in
/-- For a closed set `Ω` and `x ∈ Ω`, the closed thickening at radius `Metric.infDist x Ω`
equals `Ω`. -/
theorem cthickening_infDist_eq_self_of_mem {Ω : Set X} (hcl : IsClosed Ω) {x : X} (hx : x ∈ Ω) :
    Metric.cthickening (Metric.infDist x Ω) Ω = Ω := by
  rw [Metric.infDist_zero_of_mem hx, Metric.cthickening_zero, hcl.closure_eq]

end NormalConeAndThickening

section SubdifferentialCalculus

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The Moreau–Rockafellar convex subdifferential of an extended-real functional `φ : X → EReal`
at `x₀ : X`, instantiated in `StrongDual ℝ X` via `TauCeti.subdifferential`. -/
@[expose] def convexSubdiff (φ : X → EReal) (x₀ : X) : Set (StrongDual ℝ X) :=
  TauCeti.subdifferential (topDualPairing ℝ X).flip φ x₀

/-- Definitional unfolding of `convexSubdiff`. -/
theorem convexSubdiff_def (φ : X → EReal) (x₀ : X) :
    convexSubdiff φ x₀ = TauCeti.subdifferential (topDualPairing ℝ X).flip φ x₀ := rfl

/-- Characterization of membership in the convex subdifferential `convexSubdiff φ x₀`. -/
@[simp]
theorem mem_convexSubdiff_iff {φ : X → EReal} {x₀ : X} {xStar : StrongDual ℝ X} :
    xStar ∈ convexSubdiff φ x₀ ↔
      φ x₀ ≠ ⊥ ∧ φ x₀ ≠ ⊤ ∧ ∀ x : X, φ x₀ + (xStar (x - x₀) : EReal) ≤ φ x := by
  rw [convexSubdiff_def, TauCeti.mem_subdifferential_iff]
  rfl

/-- Characterization of membership in the convex subdifferential for a real-valued functional
coerced into `EReal`. -/
theorem mem_convexSubdiff_coe_iff {φ : X → ℝ} {x₀ : X} {xStar : StrongDual ℝ X} :
    xStar ∈ convexSubdiff (fun x ↦ (φ x : EReal)) x₀ ↔ ∀ x : X, xStar (x - x₀) ≤ φ x - φ x₀ := by
  rw [convexSubdiff_def, TauCeti.mem_subdifferential_coe_iff]
  simp only [LinearMap.flip_apply, topDualPairing_apply, le_sub_iff_add_le']

omit [NormedSpace ℝ X] in
private lemma eventually_le_of_continuousAt_ne_top {f : X → EReal} {x₀ : X} (hbot : f x₀ ≠ ⊥)
    (htop : f x₀ ≠ ⊤) (hcont : ContinuousAt f x₀) :
    ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, f w ≤ (M : EReal) := by
  set c := (f x₀).toReal
  refine ⟨c + 1, ?_⟩
  have hlt : f x₀ < ((c + 1 : ℝ) : EReal) := by
    rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff]
    exact lt_add_one c
  exact (hcont.eventually (gt_mem_nhds hlt)).mono fun _ hw ↦ hw.le

/-- **Moreau–Rockafellar sum rule** for extended-real convex functionals on real normed spaces:
when both functions have convex epigraphs, never take `⊥`, are finite at `x₀`, and at least one
is continuous at `x₀`, the subdifferential of the sum equals the Minkowski sum of the
subdifferentials. -/
theorem convexSubdiff_add_eq {φ ϑ : X → EReal} {x₀ : X}
    (hφ_conv : Convex ℝ {p : X × ℝ | φ p.1 ≤ p.2})
    (hϑ_conv : Convex ℝ {p : X × ℝ | ϑ p.1 ≤ p.2})
    (hφ_bot : ∀ x, φ x ≠ ⊥) (hϑ_bot : ∀ x, ϑ x ≠ ⊥) (hφ_top : φ x₀ ≠ ⊤) (hϑ_top : ϑ x₀ ≠ ⊤)
    (hcont : ContinuousAt φ x₀ ∨ ContinuousAt ϑ x₀) :
    convexSubdiff (fun x ↦ φ x + ϑ x) x₀ = convexSubdiff φ x₀ + convexSubdiff ϑ x₀ := by
  rcases hcont with hφ_cont | hϑ_cont
  · obtain ⟨M, hM⟩ := eventually_le_of_continuousAt_ne_top (hφ_bot x₀) hφ_top hφ_cont
    have h := TauCeti.subdifferential_add_eq hϑ_conv hφ_conv hϑ_bot hφ_bot
      ⟨x₀, hϑ_top, hφ_top, M, hM⟩ x₀
    have hfun : (fun x ↦ φ x + ϑ x) = ϑ + φ := funext fun x ↦ add_comm _ _
    simp only [convexSubdiff_def]
    rw [hfun, h, add_comm]
  · obtain ⟨M, hM⟩ := eventually_le_of_continuousAt_ne_top (hϑ_bot x₀) hϑ_top hϑ_cont
    exact TauCeti.subdifferential_add_eq hφ_conv hϑ_conv hφ_bot hϑ_bot
      ⟨x₀, hφ_top, hϑ_top, M, hM⟩ x₀

/-- Real-valued convenience form of the Moreau–Rockafellar sum rule when one of two globally
convex real functions is continuous at `x₀`. -/
theorem convexSubdiff_add_coe_eq {φ ϑ : X → ℝ} {x₀ : X}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hϑ_conv : ConvexOn ℝ Set.univ ϑ)
    (hcont : ContinuousAt φ x₀ ∨ ContinuousAt ϑ x₀) :
    convexSubdiff (fun x ↦ ((φ x + ϑ x : ℝ) : EReal)) x₀ =
      convexSubdiff (fun x ↦ (φ x : EReal)) x₀ + convexSubdiff (fun x ↦ (ϑ x : EReal)) x₀ := by
  have hfun : (fun x ↦ ((φ x + ϑ x : ℝ) : EReal)) = fun x ↦ (φ x : EReal) + (ϑ x : EReal) :=
    funext fun x ↦ EReal.coe_add _ _
  have hφ_epi : Convex ℝ {p : X × ℝ | (φ p.1 : EReal) ≤ p.2} := by
    simpa using TauCeti.convexOn_iff_convex_epigraph_ite.1 hφ_conv
  have hϑ_epi : Convex ℝ {p : X × ℝ | (ϑ p.1 : EReal) ≤ p.2} := by
    simpa using TauCeti.convexOn_iff_convex_epigraph_ite.1 hϑ_conv
  rw [hfun]
  rcases hcont with hφ_cont | hϑ_cont
  · have hsum : (fun x ↦ (φ x : EReal) + (ϑ x : EReal)) =
        fun x ↦ (ϑ x : EReal) + (φ x : EReal) := funext fun x ↦ add_comm _ _
    rw [convexSubdiff_def, convexSubdiff_def, convexSubdiff_def, hsum, add_comm]
    exact TauCeti.subdifferential_add_coe_of_continuousAt hϑ_epi (fun _ ↦ EReal.coe_ne_bot _)
      (EReal.coe_ne_top _) hφ_conv hφ_cont x₀
  · exact TauCeti.subdifferential_add_coe_of_continuousAt hφ_epi (fun _ ↦ EReal.coe_ne_bot _)
      (EReal.coe_ne_top _) hϑ_conv hϑ_cont x₀

/-- **Moreau–Rockafellar chain rule** for precomposition with a continuous linear operator
`Λ : X →L[ℝ] Y` when `φ : Y → EReal` is convex, never takes `⊥`, is finite at `Λ x₀`, and is
continuous at `Λ x₀`. -/
theorem convexSubdiff_comp_continuousLinearMap_eq (Λ : X →L[ℝ] Y) {φ : Y → EReal} {x₀ : X}
    (hφ_conv : Convex ℝ {q : Y × ℝ | φ q.1 ≤ q.2}) (hφ_bot : ∀ y, φ y ≠ ⊥)
    (hφ_top : φ (Λ x₀) ≠ ⊤) (hcont : ContinuousAt φ (Λ x₀)) :
    convexSubdiff (fun x ↦ φ (Λ x)) x₀ =
      ContinuousLinearMap.precomp ℝ Λ '' convexSubdiff φ (Λ x₀) := by
  obtain ⟨M, hM⟩ := eventually_le_of_continuousAt_ne_top (hφ_bot (Λ x₀)) hφ_top hcont
  have hf_conv : Convex ℝ {p : X × ℝ | (0 : EReal) ≤ p.2} := by
    have hset : {p : X × ℝ | (0 : EReal) ≤ p.2} = Set.univ ×ˢ Set.Ici (0 : ℝ) := by
      ext p; simp
    rw [hset]
    exact convex_univ.prod (convex_Ici 0)
  have hsub0 : TauCeti.subdifferential (topDualPairing ℝ X).flip (fun _ ↦ (0 : EReal)) x₀ =
      {(0 : StrongDual ℝ X)} := by
    ext xStar
    rw [TauCeti.mem_subdifferential_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, _, h⟩ ↦ ContinuousLinearMap.ext fun v ↦ ?_, ?_⟩
    · have h1 := h (x₀ + v)
      have h2 := h (x₀ - v)
      rw [add_sub_cancel_left] at h1
      rw [sub_sub_cancel_left] at h2
      change (0 : EReal) + ((xStar v : ℝ) : EReal) ≤ (0 : EReal) at h1
      change (0 : EReal) + ((xStar (-v) : ℝ) : EReal) ≤ (0 : EReal) at h2
      rw [zero_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h1 h2
      rw [map_neg] at h2
      simp only [zero_apply]
      linarith
    · rintro rfl
      exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun x ↦ by simp⟩
  have hmain := TauCeti.subdifferential_add_comp_eq Λ hf_conv hφ_conv
    (fun _ ↦ EReal.zero_ne_bot) hφ_bot ⟨x₀, EReal.zero_ne_top, hφ_top, M, hM⟩ x₀
  simp only [zero_add] at hmain
  rw [convexSubdiff_def, hmain, hsub0]
  simp only [Set.singleton_add, zero_add, Set.image_id']
  rfl

/-- Real-valued convenience form of the Moreau–Rockafellar chain rule for `φ ∘ Λ` when `φ` is
globally convex on `Y` and continuous at `Λ x₀`. -/
theorem convexSubdiff_coe_comp_continuousLinearMap_eq (Λ : X →L[ℝ] Y) {φ : Y → ℝ} {x₀ : X}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hcont : ContinuousAt φ (Λ x₀)) :
    convexSubdiff (fun x ↦ (φ (Λ x) : EReal)) x₀ =
      ContinuousLinearMap.precomp ℝ Λ '' convexSubdiff (fun y ↦ (φ y : EReal)) (Λ x₀) := by
  have hφ_epi : Convex ℝ {q : Y × ℝ | (φ q.1 : EReal) ≤ q.2} := by
    simpa using TauCeti.convexOn_iff_convex_epigraph_ite.1 hφ_conv
  exact convexSubdiff_comp_continuousLinearMap_eq Λ hφ_epi (fun _ ↦ EReal.coe_ne_bot _)
    (EReal.coe_ne_top _) (continuous_coe_real_ereal.continuousAt.comp hcont)

end SubdifferentialCalculus

section DistanceSubdifferential

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- At any point `x₀ ∈ Ω`, the convex subdifferential of `x ↦ Metric.infDist x Ω` equals
`VariationalAnalysis.dualNormalCone Ω x₀ ∩ Metric.closedBall 0 1`. -/
theorem convexSubdiff_infDist_of_mem {Ω : Set X} {x₀ : X} (hx₀ : x₀ ∈ Ω) :
    convexSubdiff (fun x ↦ (Metric.infDist x Ω : EReal)) x₀ =
      VariationalAnalysis.dualNormalCone Ω x₀ ∩ Metric.closedBall 0 1 := by
  ext xStar
  rw [mem_convexSubdiff_coe_iff, Set.mem_inter_iff, VariationalAnalysis.mem_dualNormalCone_iff,
    Metric.mem_closedBall, dist_zero_right]
  simp_rw [Metric.infDist_zero_of_mem hx₀, sub_zero]
  refine ⟨fun h ↦ ⟨⟨hx₀, fun y hy ↦ ?_⟩, ?_⟩, fun ⟨hN, hnorm⟩ x ↦ ?_⟩
  · have hy' := h y
    rwa [Metric.infDist_zero_of_mem hy] at hy'
  · refine ContinuousLinearMap.opNorm_le_bound xStar zero_le_one fun v ↦ ?_
    rw [one_mul, Real.norm_eq_abs, abs_le]
    have h1 : xStar v ≤ ‖v‖ := by
      have hv := h (x₀ + v)
      rw [add_sub_cancel_left] at hv
      have hdist : Metric.infDist (x₀ + v) Ω ≤ ‖v‖ := by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := x₀ + v) hx₀
      exact hv.trans hdist
    have h2 : -‖v‖ ≤ xStar v := by
      have hv := h (x₀ - v)
      rw [sub_sub_cancel_left, map_neg] at hv
      have hdist : Metric.infDist (x₀ - v) Ω ≤ ‖v‖ := by
        simpa [dist_eq_norm, norm_neg] using Metric.infDist_le_dist_of_mem (x := x₀ - v) hx₀
      linarith
    exact ⟨h2, h1⟩
  · refine (Metric.le_infDist ⟨x₀, hx₀⟩).2 fun z hz ↦ ?_
    have hsplit : xStar (x - x₀) = xStar (x - z) + xStar (z - x₀) := by
      rw [← map_add]; congr 1; abel
    have hxz : xStar (x - z) ≤ dist x z := by
      rw [dist_eq_norm]
      calc xStar (x - z) ≤ |xStar (x - z)| := le_abs_self _
        _ = ‖xStar (x - z)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖xStar‖ * ‖x - z‖ := xStar.le_opNorm _
        _ ≤ 1 * ‖x - z‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
        _ = ‖x - z‖ := one_mul _
    linarith [hN.2 z hz]

/-- Outside a nonempty closed set `Ω`, the convex subdifferential of `x ↦ Metric.infDist x Ω`
equals `VariationalAnalysis.dualNormalCone (Metric.cthickening (Metric.infDist x₀ Ω) Ω) x₀ ∩
Metric.sphere 0 1`. -/
theorem convexSubdiff_infDist_of_notMem {Ω : Set X} (hne : Ω.Nonempty) (hcl : IsClosed Ω)
    {x₀ : X} (hx₀ : x₀ ∉ Ω) :
    convexSubdiff (fun x ↦ (Metric.infDist x Ω : EReal)) x₀ =
      VariationalAnalysis.dualNormalCone (Metric.cthickening (Metric.infDist x₀ Ω) Ω) x₀ ∩
        Metric.sphere 0 1 := by
  set d := Metric.infDist x₀ Ω
  have hd_pos : 0 < d := (hcl.notMem_iff_infDist_pos hne).1 hx₀
  ext xStar
  rw [mem_convexSubdiff_coe_iff, Set.mem_inter_iff, VariationalAnalysis.mem_dualNormalCone_iff,
    Metric.mem_sphere, dist_zero_right]
  constructor
  · intro hxStar
    refine ⟨⟨self_mem_cthickening_infDist hne x₀, fun y hy ↦ ?_⟩, ?_⟩
    · have hy_le : Metric.infDist y Ω ≤ d :=
        (TauCeti.mem_cthickening_iff_infDist_le hne hd_pos.le).1 hy
      linarith [hxStar y]
    · have hle1 : ‖xStar‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound xStar zero_le_one fun v ↦ ?_
        rw [one_mul, Real.norm_eq_abs, abs_le]
        have hpos : xStar v ≤ ‖v‖ := by
          have h1 := hxStar (x₀ + v)
          rw [add_sub_cancel_left] at h1
          have htri := Metric.infDist_le_infDist_add_dist (x := x₀ + v) (y := x₀) (s := Ω)
          rw [dist_eq_norm, add_sub_cancel_left] at htri
          linarith
        have hneg : -‖v‖ ≤ xStar v := by
          have h2 := hxStar (x₀ - v)
          rw [sub_sub_cancel_left, map_neg] at h2
          have htri := Metric.infDist_le_infDist_add_dist (x := x₀ - v) (y := x₀) (s := Ω)
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg] at htri
          linarith
        exact ⟨hneg, hpos⟩
      have hge1 : 1 ≤ ‖xStar‖ := by
        have hmul : d ≤ ‖xStar‖ * d := by
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          let δ : ℝ := ε / (‖xStar‖ + 1)
          have hδ_pos : 0 < δ := div_pos hε (by positivity)
          obtain ⟨z, hz, hdz⟩ := (Metric.infDist_lt_iff hne).1 (lt_add_of_pos_right d hδ_pos)
          have hz_ineq := hxStar z
          rw [Metric.infDist_zero_of_mem hz, zero_sub] at hz_ineq
          have hbound : d ≤ ‖xStar‖ * (d + δ) := calc
            d ≤ -xStar (z - x₀) := by linarith
            _ = xStar (x₀ - z) := by rw [← map_neg, neg_sub]
            _ ≤ |xStar (x₀ - z)| := le_abs_self _
            _ = ‖xStar (x₀ - z)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖xStar‖ * ‖x₀ - z‖ := xStar.le_opNorm _
            _ = ‖xStar‖ * dist x₀ z := by rw [dist_eq_norm]
            _ ≤ ‖xStar‖ * (d + δ) := mul_le_mul_of_nonneg_left hdz.le (norm_nonneg _)
          have hδ_mul : ‖xStar‖ * δ < ε := by
            have h1 : ‖xStar‖ < ‖xStar‖ + 1 := lt_add_one _
            calc ‖xStar‖ * δ = (‖xStar‖ / (‖xStar‖ + 1)) * ε := by simp only [δ]; ring
              _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).2 h1) hε
              _ = ε := one_mul ε
          linarith
        exact le_of_mul_le_mul_right (by simpa using hmul) hd_pos
      exact le_antisymm hle1 hge1
  · rintro ⟨⟨_, hN⟩, hnorm⟩ x
    have hz_bound : ∀ z ∈ Ω, xStar (z - x₀) ≤ -d := by
      intro z hz
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let δ : ℝ := min (1 / 2) (ε / (2 * d))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
      have hlt_norm : 1 - δ < ‖xStar‖ := by rw [hnorm]; linarith
      obtain ⟨v, hv_norm, hrv⟩ := xStar.exists_lt_apply_of_lt_opNorm hlt_norm
      let w : X := if 0 ≤ xStar v then v else -v
      have hw_norm : ‖w‖ < 1 := by
        dsimp only [w]
        split_ifs <;> simp [hv_norm]
      have hw_gt : 1 - δ < xStar w := by
        dsimp only [w]
        split_ifs with hv0
        · rwa [Real.norm_of_nonneg hv0] at hrv
        · have hv_neg : xStar v ≤ 0 := (not_le.1 hv0).le
          rw [map_neg]
          rwa [Real.norm_of_nonpos hv_neg] at hrv
      let u : X := d • w
      have hu_norm : ‖u‖ ≤ d := by
        rw [norm_smul, Real.norm_of_nonneg hd_pos.le]
        exact mul_le_of_le_one_right hd_pos.le hw_norm.le
      have hmem_ct : z + u ∈ Metric.cthickening d Ω :=
        Metric.mem_cthickening_of_dist_le (z + u) z d Ω hz
          (by simpa [dist_eq_norm] using hu_norm)
      have hNzu := hN (z + u) hmem_ct
      have hsplit : (z + u) - x₀ = (z - x₀) + u := by abel
      rw [hsplit, map_add] at hNzu
      have hxu : d * (1 - δ) ≤ xStar u := by
        dsimp only [u]
        rw [map_smul, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left hw_gt.le hd_pos.le
      have hdδ : d * δ ≤ ε / 2 := by
        have hδ_le : δ ≤ ε / (2 * d) := min_le_right _ _
        calc d * δ ≤ d * (ε / (2 * d)) := mul_le_mul_of_nonneg_left hδ_le hd_pos.le
          _ = ε / 2 := by field_simp [hd_pos.ne']
      linarith
    rw [le_sub_iff_add_le]
    refine (Metric.le_infDist hne).2 fun z hz ↦ ?_
    have hsplit : xStar (x - x₀) = xStar (x - z) + xStar (z - x₀) := by
      rw [← map_add]; congr 1; abel
    have hxz : xStar (x - z) ≤ dist x z := by
      rw [dist_eq_norm]
      calc xStar (x - z) ≤ |xStar (x - z)| := le_abs_self _
        _ = ‖xStar (x - z)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖xStar‖ * ‖x - z‖ := xStar.le_opNorm _
        _ = ‖x - z‖ := by rw [hnorm, one_mul]
    linarith [hz_bound z hz]

/-- Exact formula for the convex subdifferential of `x ↦ Metric.infDist x Ω` at `x₀`, splitting
into the interior/boundary case `x₀ ∈ Ω` and the exterior case `x₀ ∉ Ω`. -/
theorem convexSubdiff_infDist_eq {Ω : Set X} (hne : Ω.Nonempty) (hcl : IsClosed Ω) (x₀ : X)
    [Decidable (x₀ ∈ Ω)] :
    convexSubdiff (fun x ↦ (Metric.infDist x Ω : EReal)) x₀ =
      if x₀ ∈ Ω then VariationalAnalysis.dualNormalCone Ω x₀ ∩ Metric.closedBall 0 1
      else VariationalAnalysis.dualNormalCone (Metric.cthickening (Metric.infDist x₀ Ω) Ω) x₀ ∩
        Metric.sphere 0 1 := by
  split_ifs with hx₀
  · exact convexSubdiff_infDist_of_mem hx₀
  · exact convexSubdiff_infDist_of_notMem hne hcl hx₀

/-- Unified closed-ball inclusion for the convex subdifferential of `x ↦ Metric.infDist x Ω`
at any point `x₀` of a real normed space. -/
theorem convexSubdiff_infDist_subset_closedBall {Ω : Set X} (hne : Ω.Nonempty) (hcl : IsClosed Ω)
    (x₀ : X) :
    convexSubdiff (fun x ↦ (Metric.infDist x Ω : EReal)) x₀ ⊆
      VariationalAnalysis.dualNormalCone (Metric.cthickening (Metric.infDist x₀ Ω) Ω) x₀ ∩
        Metric.closedBall 0 1 := by
  by_cases hx₀ : x₀ ∈ Ω
  · rw [convexSubdiff_infDist_of_mem hx₀, cthickening_infDist_eq_self_of_mem hcl hx₀]
  · rw [convexSubdiff_infDist_of_notMem hne hcl hx₀]
    exact Set.inter_subset_inter_right _ Metric.sphere_subset_closedBall

end DistanceSubdifferential

section DescendingSlopeAndErrorBound

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma tendsto_lineSegment_nhdsWithin_ne {x s : X} (hxs : s ≠ x) :
    Tendsto (fun t : ℝ ↦ (1 - t) • x + t • s) (𝓝[Ioo 0 1] 0) (𝓝[≠] x) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : Continuous (fun t : ℝ ↦ (1 - t) • x + t • s) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Set.mem_compl_singleton_iff]
    intro heq
    have hzero : (1 - t) • x + t • s - x = 0 := sub_eq_zero.2 heq
    have hdiff : (1 - t) • x + t • s - x = t • (s - x) := by module
    rw [hdiff, smul_eq_zero] at hzero
    rcases hzero with rfl | hsub0
    · exact ht.1.ne' rfl
    · exact hxs (sub_eq_zero.1 hsub0)

private lemma eq_bot_of_forall_le_coe {z : EReal} (h : ∀ r : ℝ, z ≤ (r : EReal)) : z = ⊥ := by
  induction z using EReal.rec with
  | bot => rfl
  | coe a =>
    exfalso
    have hlt := EReal.coe_le_coe_iff.1 (h (a - 1))
    linarith
  | top =>
    exfalso
    exact (EReal.coe_lt_top (0 : ℝ)).not_ge (h 0)

private lemma forall_ne_bot_of_descendingSlope_ne_top {φ : X → EReal}
    (hφ_conv : Convex ℝ {p : X × ℝ | φ p.1 ≤ p.2}) {x₀ : X} (hx₀_bot : φ x₀ ≠ ⊥)
    (hx₀_top : φ x₀ ≠ ⊤) (hfin : TauCeti.descendingSlope φ x₀ ≠ ⊤) :
    ∀ x : X, φ x ≠ ⊥ := by
  intro y hy
  have hx_ne : y ≠ x₀ := fun h ↦ hx₀_bot (h ▸ hy)
  set r₀ := (φ x₀).toReal
  have hr₀ : φ x₀ = (r₀ : EReal) := (EReal.coe_toReal hx₀_top hx₀_bot).symm
  have hneBot : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by simp [closure_Ioo zero_ne_one])
  have htop_le : ⊤ ≤ TauCeti.descendingSlope φ x₀ := by
    refine TauCeti.le_descendingSlope_of_tendsto (tendsto_lineSegment_nhdsWithin_ne hx_ne)
      tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2.le
    have hxt_bot : φ ((1 - t) • x₀ + t • y) = ⊥ := by
      refine eq_bot_of_forall_le_coe fun R ↦ ?_
      let M : ℝ := (R - (1 - t) * r₀) / t
      have hp1 : ((x₀, r₀) : X × ℝ) ∈ {p : X × ℝ | φ p.1 ≤ p.2} := hr₀.le
      have hp2 : ((y, M) : X × ℝ) ∈ {p : X × ℝ | φ p.1 ≤ p.2} := by
        simp [hy]
      have hcomb := hφ_conv hp1 hp2 ht1 ht0.le (sub_add_cancel 1 t)
      have hsnd : (1 - t) * r₀ + t * M = R := by
        dsimp only [M]
        field_simp [ht0.ne']
        ring
      simpa [hsnd] using hcomb
    have hsub_top : (φ x₀ - φ ((1 - t) • x₀ + t • y)).toENNReal = ⊤ := by
      rw [hr₀, hxt_bot, EReal.sub_bot (EReal.coe_ne_bot _), EReal.toENNReal_top]
    rw [hsub_top, ENNReal.top_div_of_ne_top (edist_ne_top _ _)]
  exact hfin (top_le_iff.1 htop_le)

private lemma norm_le_of_mem_convexSubdiff_mul_norm {σ : ℝ} (hσ : 0 < σ) {x₀ : X}
    {uStar : StrongDual ℝ X}
    (hu : uStar ∈ convexSubdiff (fun z ↦ ((σ * ‖z - x₀‖ : ℝ) : EReal)) x₀) :
    ‖uStar‖ ≤ σ := by
  rw [mem_convexSubdiff_coe_iff] at hu
  have hv_mem : σ⁻¹ • uStar ∈
      TauCeti.subdifferential (topDualPairing ℝ X).flip (fun w : X ↦ (‖w‖ : EReal)) 0 := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro w
    simp only [LinearMap.flip_apply, topDualPairing_apply, sub_zero, norm_zero, zero_add,
      smul_apply, smul_eq_mul]
    have hw := hu (x₀ + w)
    simp only [add_sub_cancel_left, sub_self, norm_zero, mul_zero, sub_zero] at hw
    have hmul := mul_le_mul_of_nonneg_left hw (inv_nonneg.2 hσ.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul] at hmul
  rw [TauCeti.subdifferential_norm_zero, Metric.mem_closedBall, dist_zero_right,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hσ.le), inv_mul_le_iff₀ hσ, mul_one] at hv_mem
  exact hv_mem

/-- **Descending slope representation via convex subdifferential**: for any extended-real
function `φ : X → EReal` with convex real epigraph that is finite at `x₀`, the descending slope
of `φ` at `x₀` equals the distance from `0` to `convexSubdiff φ x₀` in `StrongDual ℝ X`. -/
theorem descendingSlope_eq_infEDist_convexSubdiff {φ : X → EReal}
    (hφ_conv : Convex ℝ {p : X × ℝ | φ p.1 ≤ p.2}) {x₀ : X}
    (hx₀_bot : φ x₀ ≠ ⊥) (hx₀_top : φ x₀ ≠ ⊤) :
    TauCeti.descendingSlope φ x₀ = Metric.infEDist (0 : StrongDual ℝ X) (convexSubdiff φ x₀) := by
  refine le_antisymm ?_ ?_
  · rw [Metric.le_infEDist]
    intro xStar hxStar
    rw [edist_dist, dist_zero_left]
    refine TauCeti.descendingSlope_le_of_eventually_le ?_
    filter_upwards with y
    have hy_bot : φ y ≠ ⊥ := by
      intro hy
      have hsub := (mem_convexSubdiff_iff.1 hxStar).2.2 y
      rw [hy, le_bot_iff, EReal.add_eq_bot_iff] at hsub
      exact hsub.elim hx₀_bot (EReal.coe_ne_bot _)
    rcases eq_or_ne (φ y) ⊤ with hy_top | hy_top
    · rw [hy_top, EReal.sub_top, EReal.toENNReal_bot]
      exact bot_le
    · set rx := (φ x₀).toReal
      set ry := (φ y).toReal
      have hrx : φ x₀ = (rx : EReal) := (EReal.coe_toReal hx₀_top hx₀_bot).symm
      have hry : φ y = (ry : EReal) := (EReal.coe_toReal hy_top hy_bot).symm
      have hsub := (mem_convexSubdiff_iff.1 hxStar).2.2 y
      rw [hrx, hry, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
      have hle : rx - ry ≤ ‖xStar‖ * ‖x₀ - y‖ := calc
        rx - ry ≤ -xStar (y - x₀) := by linarith
        _ = xStar (x₀ - y) := by rw [← map_neg, neg_sub]
        _ ≤ |xStar (x₀ - y)| := le_abs_self _
        _ = ‖xStar (x₀ - y)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖xStar‖ * ‖x₀ - y‖ := xStar.le_opNorm _
      rw [hrx, hry, ← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist, dist_eq_norm,
        ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hle
  · rcases eq_or_ne (TauCeti.descendingSlope φ x₀) ⊤ with htop | hfin
    · rw [htop]
      exact le_top
    · have hφ_bot : ∀ x : X, φ x ≠ ⊥ :=
        forall_ne_bot_of_descendingSlope_ne_top hφ_conv hx₀_bot hx₀_top hfin
      set s := (TauCeti.descendingSlope φ x₀).toReal
      have hs_eq : TauCeti.descendingSlope φ x₀ = ENNReal.ofReal s :=
        (ENNReal.ofReal_toReal hfin).symm
      rw [hs_eq]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      set σ : ℝ := s + ε
      have hσ_pos : 0 < σ := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (NNReal.coe_pos.2 hε)
      have hs_lt : TauCeti.descendingSlope φ x₀ < ENNReal.ofReal σ := by
        rw [hs_eq, ENNReal.ofReal_lt_ofReal_iff hσ_pos]
        exact lt_add_of_pos_right s (NNReal.coe_pos.2 hε)
      have hloc : ∀ᶠ x in 𝓝[≠] x₀, (φ x₀ - φ x).toENNReal / edist x₀ x < ENNReal.ofReal σ := by
        rw [TauCeti.descendingSlope_def] at hs_lt
        exact eventually_lt_of_limsup_lt hs_lt
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhdsWithin_iff.1 hloc
      have hball_ineq : ∀ x ∈ Metric.ball x₀ r,
          φ x₀ ≤ φ x + ((σ * ‖x - x₀‖ : ℝ) : EReal) := by
        intro x hx
        by_cases hxeq : x = x₀
        · subst hxeq; simp
        · rcases eq_or_ne (φ x) ⊤ with hx_top | hx_top
          · rw [hx_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
            exact le_top
          · have hquot : (φ x₀ - φ x).toENNReal / edist x₀ x < ENNReal.ofReal σ :=
              hr_ball ⟨hx, hxeq⟩
            have hed0 : edist x₀ x ≠ 0 := (edist_pos.2 (Ne.symm hxeq)).ne'
            have hedt : edist x₀ x ≠ ⊤ := edist_ne_top x₀ x
            rw [ENNReal.div_lt_iff (Or.inl hed0) (Or.inl hedt), edist_dist, dist_eq_norm,
              ← ENNReal.ofReal_mul hσ_pos.le, norm_sub_rev] at hquot
            set rx := (φ x₀).toReal
            set ry := (φ x).toReal
            have hrx : φ x₀ = (rx : EReal) := (EReal.coe_toReal hx₀_top hx₀_bot).symm
            have hry : φ x = (ry : EReal) := (EReal.coe_toReal hx_top (hφ_bot x)).symm
            rw [hrx, hry, ← EReal.coe_sub, EReal.real_coe_toENNReal,
              ENNReal.ofReal_lt_ofReal_iff (mul_pos hσ_pos (norm_pos_iff.2 (sub_ne_zero.2 hxeq)))]
              at hquot
            rw [hrx, hry, ← EReal.coe_add, EReal.coe_le_coe_iff]
            linarith
      have hglob_ineq : ∀ x : X, φ x₀ ≤ φ x + ((σ * ‖x - x₀‖ : ℝ) : EReal) := by
        intro x
        by_cases hx : x ∈ Metric.ball x₀ r
        · exact hball_ineq x hx
        · rcases eq_or_ne (φ x) ⊤ with hx_top | hx_top
          · rw [hx_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
            exact le_top
          · have hx_ge : r ≤ dist x x₀ := not_lt.1 (by simpa [Metric.mem_ball] using hx)
            have hxnorm_pos : 0 < ‖x - x₀‖ := by
              rw [← dist_eq_norm]; exact hr_pos.trans_le hx_ge
            let t : ℝ := r / (2 * ‖x - x₀‖)
            have ht_pos : 0 < t := div_pos hr_pos (by positivity)
            have ht_le_half : t ≤ 1 / 2 := by
              dsimp only [t]
              rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
              rw [dist_eq_norm] at hx_ge
              linarith
            have ht_lt1 : t < 1 := ht_le_half.trans_lt (by norm_num)
            let xt : X := (1 - t) • x₀ + t • x
            have hxt_ball : xt ∈ Metric.ball x₀ r := by
              rw [Metric.mem_ball, dist_eq_norm,
                show xt - x₀ = t • (x - x₀) by simp only [xt]; module,
                norm_smul, Real.norm_of_nonneg ht_pos.le]
              exact (by simp only [t]; field_simp [hxnorm_pos.ne'] : t * ‖x - x₀‖ = r / 2).trans_lt
                (half_lt_self hr_pos)
            have hconv_xt := TauCeti.le_coe_of_convex_epigraph hφ_conv hx₀_top hx_top
              (sub_nonneg.2 ht_lt1.le) ht_pos.le (sub_add_cancel 1 t)
            have hxt_top : φ xt ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hconv_xt
            have hxt_ineq := hball_ineq xt hxt_ball
            have hxt_norm : ‖xt - x₀‖ = t * ‖x - x₀‖ := by
              rw [show xt - x₀ = t • (x - x₀) by simp only [xt]; module, norm_smul,
                Real.norm_of_nonneg ht_pos.le]
            set rx := (φ x₀).toReal
            set ry := (φ x).toReal
            set rt := (φ xt).toReal
            have hrx : φ x₀ = (rx : EReal) := (EReal.coe_toReal hx₀_top hx₀_bot).symm
            have hry : φ x = (ry : EReal) := (EReal.coe_toReal hx_top (hφ_bot x)).symm
            have hrt : φ xt = (rt : EReal) := (EReal.coe_toReal hxt_top (hφ_bot xt)).symm
            have hrt_le : rt ≤ (1 - t) * rx + t * ry := by
              rw [hrt, EReal.coe_le_coe_iff] at hconv_xt
              exact hconv_xt
            have hrx_le : rx ≤ rt + σ * (t * ‖x - x₀‖) := by
              rw [hrx, hrt, hxt_norm, ← EReal.coe_add, EReal.coe_le_coe_iff] at hxt_ineq
              exact hxt_ineq
            have hmul : t * rx ≤ t * (ry + σ * ‖x - x₀‖) := by linarith
            rw [hrx, hry, ← EReal.coe_add, EReal.coe_le_coe_iff]
            exact le_of_mul_le_mul_left hmul ht_pos
      let u : X → ℝ := fun z ↦ σ * ‖z - x₀‖
      have hu_conv : ConvexOn ℝ Set.univ u := by
        refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
        simp only [u, smul_eq_mul]
        have hsub : a • z₁ + b • z₂ - x₀ = a • (z₁ - x₀) + b • (z₂ - x₀) := by
          calc a • z₁ + b • z₂ - x₀ = a • z₁ + b • z₂ - (a + b) • x₀ := by rw [hab, one_smul]
            _ = a • (z₁ - x₀) + b • (z₂ - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
        rw [hsub]
        have htri : ‖a • (z₁ - x₀) + b • (z₂ - x₀)‖ ≤ a * ‖z₁ - x₀‖ + b * ‖z₂ - x₀‖ :=
          (norm_add_le _ _).trans <| by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        nlinarith [mul_le_mul_of_nonneg_left htri hσ_pos.le]
      have hu_cont : ContinuousAt u x₀ :=
        (continuous_const.mul (continuous_id.sub continuous_const).norm).continuousAt
      have h0_mem : (0 : StrongDual ℝ X) ∈
          TauCeti.subdifferential (topDualPairing ℝ X).flip
            (fun z ↦ φ z + (u z : EReal)) x₀ := by
        rw [TauCeti.mem_subdifferential_iff]
        refine ⟨?_, ?_, fun x ↦ ?_⟩
        · simp [u, hx₀_bot]
        · simp [u, hx₀_top]
        · simpa [u] using hglob_ineq x
      rw [TauCeti.subdifferential_add_coe_of_continuousAt hφ_conv hφ_bot hx₀_top hu_conv hu_cont x₀,
        Set.mem_add] at h0_mem
      obtain ⟨xStar, hxStar, uStar, huStar, hsum⟩ := h0_mem
      have hx_eq : xStar = -uStar := eq_neg_of_add_eq_zero_left hsum
      have hx_norm : ‖xStar‖ ≤ σ := by
        rw [hx_eq, norm_neg]
        exact norm_le_of_mem_convexSubdiff_mul_norm hσ_pos huStar
      have hed_le : Metric.infEDist (0 : StrongDual ℝ X) (convexSubdiff φ x₀) ≤ ENNReal.ofReal σ :=
        (Metric.infEDist_le_edist_of_mem hxStar).trans <| by
          rw [edist_dist, dist_zero_left]
          exact ENNReal.ofReal_le_ofReal hx_norm
      have hσ_eq : ENNReal.ofReal σ = ENNReal.ofReal s + (ε : ℝ≥0∞) := by
        rw [show σ = s + (ε : ℝ) from rfl,
          ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
      exact hed_le.trans_eq hσ_eq

/-- Real-valued corollary of the descending slope representation for a globally convex
functional `φ : X → ℝ`. -/
theorem descendingSlope_coe_eq_infEDist_convexSubdiff {φ : X → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (x₀ : X) :
    TauCeti.descendingSlope (fun x ↦ (φ x : EReal)) x₀ =
      Metric.infEDist (0 : StrongDual ℝ X) (convexSubdiff (fun x ↦ (φ x : EReal)) x₀) := by
  have hφ_epi : Convex ℝ {p : X × ℝ | (φ p.1 : EReal) ≤ p.2} := by
    simpa using TauCeti.convexOn_iff_convex_epigraph_ite.1 hφ_conv
  exact descendingSlope_eq_infEDist_convexSubdiff hφ_epi
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _)

/-- The subdifferential slope modulus of `φ : X → ℝ` on its strict positivity locus `{x | 0 < φ x}`:
`inf { ‖x*‖ₑ | x ∈ [φ > 0], x* ∈ ∂φ(x) }`. -/
@[expose] noncomputable def subdiffSlopeModulus (φ : X → ℝ) : ℝ≥0∞ :=
  sInf {s : ℝ≥0∞ | ∃ x : X, 0 < φ x ∧ ∃ xStar ∈ convexSubdiff (fun z ↦ (φ z : EReal)) x,
    s = ‖xStar‖ₑ}

/-- Definitional unfolding of `subdiffSlopeModulus`. -/
theorem subdiffSlopeModulus_def (φ : X → ℝ) :
    subdiffSlopeModulus φ =
      sInf {s : ℝ≥0∞ | ∃ x : X, 0 < φ x ∧ ∃ xStar ∈ convexSubdiff (fun z ↦ (φ z : EReal)) x,
        s = ‖xStar‖ₑ} := rfl

/-- Reformulation of `subdiffSlopeModulus φ` as the infimum over `{x | 0 < φ x}` of the dual
distance from `0` to `convexSubdiff (fun z ↦ (φ z : EReal)) x`. -/
theorem subdiffSlopeModulus_eq_sInf_infEDist (φ : X → ℝ) :
    subdiffSlopeModulus φ =
      sInf ((fun x ↦ Metric.infEDist (0 : StrongDual ℝ X)
        (convexSubdiff (fun z ↦ (φ z : EReal)) x)) '' {x : X | 0 < φ x}) := by
  rw [subdiffSlopeModulus_def]
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro _ ⟨x, hx, rfl⟩
    rw [Metric.le_infEDist]
    intro xStar hxStar
    exact sInf_le ⟨x, hx, xStar, hxStar, by rw [edist_zero_left]; rfl⟩
  · rintro _ ⟨x, hx, xStar, hxStar, rfl⟩
    exact (sInf_le (Set.mem_image_of_mem _ hx)).trans
      ((Metric.infEDist_le_edist_of_mem hxStar).trans_eq (edist_zero_left xStar))

/-- For a continuous convex function `φ : X → ℝ` whose strict positivity set `{x | 0 < φ x}`
is nonempty, `subdiffSlopeModulus φ ≠ ⊤`. -/
theorem subdiffSlopeModulus_ne_top {φ : X → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_cont : Continuous φ) (hne : {x : X | 0 < φ x}.Nonempty) :
    subdiffSlopeModulus φ ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hloc : LocallyLipschitz φ :=
    locallyLipschitzOn_univ.1 ((hφ_conv.locallyLipschitzOn_iff_continuousOn isOpen_univ).2
      hφ_cont.continuousOn)
  obtain ⟨K, s, hs, hK⟩ := hloc x₀
  have hsl : TauCeti.descendingSlope (fun z ↦ (φ z : EReal)) x₀ ≤ K :=
    hK.descendingSlope_le hs
  rw [descendingSlope_coe_eq_infEDist_convexSubdiff hφ_conv x₀] at hsl
  have hle : subdiffSlopeModulus φ ≤ K := by
    rw [subdiffSlopeModulus_eq_sInf_infEDist]
    exact (sInf_le (Set.mem_image_of_mem _ hx₀)).trans hsl
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top hle

/-- **Global convex error bound on Banach spaces**: for a continuous convex function `φ : X → ℝ`
on a Banach space `X` with `{x | 0 < φ x}` nonempty and `0 < subdiffSlopeModulus φ`, the sublevel
set `{x | φ x ≤ 0}` is nonempty and `Metric.infEDist x {z | φ z ≤ 0} ≤ ENNReal.ofReal (φ x) /
subdiffSlopeModulus φ` for every `x` with `0 < φ x`. -/
theorem convex_global_error_bound [CompleteSpace X] {φ : X → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ)
    (hne : {x : X | 0 < φ x}.Nonempty) (hτ : 0 < subdiffSlopeModulus φ) :
    {x : X | φ x ≤ 0}.Nonempty ∧
      ∀ x : X, 0 < φ x →
        Metric.infEDist x {z : X | φ z ≤ 0} ≤ ENNReal.ofReal (φ x) / subdiffSlopeModulus φ := by
  have htop : subdiffSlopeModulus φ ≠ ⊤ := subdiffSlopeModulus_ne_top hφ_conv hφ_cont hne
  set μ : ℝ := (subdiffSlopeModulus φ).toReal
  have hμ_pos : 0 < μ := ENNReal.toReal_pos hτ.ne' htop
  have hμ_coe : ENNReal.ofReal μ = subdiffSlopeModulus φ := ENNReal.ofReal_toReal htop
  have hslope : ∀ x : X, 0 < φ x →
      ENNReal.ofReal μ ≤ TauCeti.descendingSlope (fun z ↦ (φ z : EReal)) x := by
    intro x hx
    rw [hμ_coe, descendingSlope_coe_eq_infEDist_convexSubdiff hφ_conv x,
      subdiffSlopeModulus_eq_sInf_infEDist]
    exact sInf_le ⟨x, hx, rfl⟩
  have herr := VariationalAnalysis.hasGlobalLinearErrorBound_of_le_descendingSlope_of_lsc
    hφ_cont.lowerSemicontinuous hμ_pos hslope
  refine ⟨herr.nonempty_sublevel, fun x hx ↦ ?_⟩
  have hmul := herr.mul_infDist_le x
  rw [sub_zero, max_eq_left hx.le] at hmul
  have hdiv : Metric.infDist x {z : X | φ z ≤ 0} ≤ φ x / μ :=
    (le_div_iff₀' hμ_pos).2 hmul
  have hed : Metric.infEDist x {z : X | φ z ≤ 0} =
      ENNReal.ofReal (Metric.infDist x {z : X | φ z ≤ 0}) :=
    (ENNReal.ofReal_toReal (Metric.infEDist_ne_top herr.nonempty_sublevel)).symm
  rw [hed, ← hμ_coe, ← ENNReal.ofReal_div_of_pos hμ_pos]
  exact ENNReal.ofReal_le_ofReal hdiv

/-- Global convex error bound corollary valid for all `x : X` (including when `{x | 0 < φ x}` is
empty) under a uniform positive lower bound `τ ≤ ‖xStar‖ₑ` on subgradients over `{x | 0 < φ x}`. -/
theorem infEDist_sublevel_le_of_pos_le_subdiff [CompleteSpace X] {φ : X → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ) {τ : ℝ≥0∞} (hτ : 0 < τ)
    (hle : ∀ x : X, 0 < φ x →
      ∀ xStar ∈ convexSubdiff (fun z ↦ (φ z : EReal)) x, τ ≤ ‖xStar‖ₑ) (x : X) :
    Metric.infEDist x {z : X | φ z ≤ 0} ≤ ENNReal.ofReal (φ x) / τ := by
  rcases le_or_gt (φ x) 0 with hx_le | hx_pos
  · rw [Metric.infEDist_zero_of_mem hx_le]
    exact bot_le
  · have hτ_le : τ ≤ subdiffSlopeModulus φ := by
      rw [subdiffSlopeModulus_def]
      refine le_sInf ?_
      rintro _ ⟨z, hz, xStar, hxStar, rfl⟩
      exact hle z hz xStar hxStar
    have hmod_pos : 0 < subdiffSlopeModulus φ := hτ.trans_le hτ_le
    have hbound := (convex_global_error_bound hφ_conv hφ_cont ⟨x, hx_pos⟩ hmod_pos).2 x hx_pos
    exact hbound.trans (ENNReal.div_le_div_left hτ_le _)

end DescendingSlopeAndErrorBound

section ConvexMultifunctions

/-- A set-valued map `F : X → Set Y` is convex if its graph `SetValuedMap.graph F` is a convex
subset of `X × Y`. -/
@[expose] def IsConvexMultifunction {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] (F : X → Set Y) : Prop :=
  Convex ℝ (SetValuedMap.graph F)

/-- Definitional unfolding of `IsConvexMultifunction`. -/
theorem isConvexMultifunction_def {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y]
    [Module ℝ Y] (F : X → Set Y) :
    IsConvexMultifunction F = Convex ℝ (SetValuedMap.graph F) := rfl

/-- Characterization of `IsConvexMultifunction` via convexity of the graph. -/
@[simp]
theorem isConvexMultifunction_iff {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y]
    [Module ℝ Y] {F : X → Set Y} :
    IsConvexMultifunction F ↔ Convex ℝ (SetValuedMap.graph F) := Iff.rfl

/-- The effective domain `SetValuedMap.dom F` of a convex multifunction `F : X → Set Y` is a
convex subset of `X`. -/
theorem IsConvexMultifunction.convex_dom {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] {F : X → Set Y} (hF : IsConvexMultifunction F) :
    Convex ℝ (SetValuedMap.dom F) := by
  rw [SetValuedMap.dom_eq_fst_image_graph]
  exact (isConvexMultifunction_iff.1 hF).linear_image (LinearMap.fst ℝ X Y)

/-- For a convex multifunction `F : X → Set Y` between real normed spaces, the extended-real
distance function `(x, y) ↦ (Metric.infEDist y (F x)).toEReal` has a convex real epigraph in
`(X × Y) × ℝ`. -/
theorem convex_epigraph_infEDist_of_isConvexMultifunction {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Set Y} (hF : IsConvexMultifunction F) :
    Convex ℝ {q : (X × Y) × ℝ | (Metric.infEDist q.1.2 (F q.1.1)).toEReal ≤ (q.2 : EReal)} := by
  rintro ⟨⟨x₁, y₁⟩, r₁⟩ hq₁ ⟨⟨x₂, y₂⟩, r₂⟩ hq₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hq₁ hq₂ ⊢
  have hne_of_le : ∀ {x : X} {y : Y} {r : ℝ},
      ((Metric.infEDist y (F x) : ℝ≥0∞) : EReal) ≤ (r : EReal) → (F x).Nonempty := by
    intro x y r hr
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Metric.infEDist_empty, EReal.coe_ennreal_top] at hr
    exact (EReal.coe_lt_top r).not_ge hr
  have hne₁ : (F x₁).Nonempty := hne_of_le hq₁
  have hne₂ : (F x₂).Nonempty := hne_of_le hq₂
  have toReal_le_of_epigraph : ∀ {x : X} {y : Y} {r : ℝ}, (F x).Nonempty →
      ((Metric.infEDist y (F x) : ℝ≥0∞) : EReal) ≤ (r : EReal) → Metric.infDist y (F x) ≤ r := by
    intro x y r hne hr
    have hnet : Metric.infEDist y (F x) ≠ ⊤ := Metric.infEDist_ne_top hne
    have hcoe : ((Metric.infEDist y (F x) : ℝ≥0∞) : EReal) = (Metric.infDist y (F x) : EReal) := by
      rw [Metric.infDist, EReal.coe_ennreal_toReal hnet]
    rw [hcoe, EReal.coe_le_coe_iff] at hr
    exact hr
  have hr₁ : Metric.infDist y₁ (F x₁) ≤ r₁ := toReal_le_of_epigraph hne₁ hq₁
  have hr₂ : Metric.infDist y₂ (F x₂) ≤ r₂ := toReal_le_of_epigraph hne₂ hq₂
  obtain ⟨z₁₀, hz₁₀⟩ := hne₁
  obtain ⟨z₂₀, hz₂₀⟩ := hne₂
  have hcomb_ne : (F (a • x₁ + b • x₂)).Nonempty := by
    have hp₁ : (x₁, z₁₀) ∈ SetValuedMap.graph F := hz₁₀
    have hp₂ : (x₂, z₂₀) ∈ SetValuedMap.graph F := hz₂₀
    have hmem := (isConvexMultifunction_iff.1 hF) hp₁ hp₂ ha hb hab
    exact ⟨a • z₁₀ + b • z₂₀, hmem⟩
  have hdist_le : Metric.infDist (a • y₁ + b • y₂) (F (a • x₁ + b • x₂)) ≤
      a * Metric.infDist y₁ (F x₁) + b * Metric.infDist y₂ (F x₂) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨z₁, hz₁, hdz₁⟩ :=
      (Metric.infDist_lt_iff ⟨z₁₀, hz₁₀⟩).1 (lt_add_of_pos_right _ (half_pos hε))
    obtain ⟨z₂, hz₂, hdz₂⟩ :=
      (Metric.infDist_lt_iff ⟨z₂₀, hz₂₀⟩).1 (lt_add_of_pos_right _ (half_pos hε))
    have hmem : a • z₁ + b • z₂ ∈ F (a • x₁ + b • x₂) := by
      have hp₁ : (x₁, z₁) ∈ SetValuedMap.graph F := hz₁
      have hp₂ : (x₂, z₂) ∈ SetValuedMap.graph F := hz₂
      exact (isConvexMultifunction_iff.1 hF) hp₁ hp₂ ha hb hab
    have hle := Metric.infDist_le_dist_of_mem (x := a • y₁ + b • y₂) hmem
    have hsub : a • y₁ + b • y₂ - (a • z₁ + b • z₂) = a • (y₁ - z₁) + b • (y₂ - z₂) := by
      simp only [smul_sub]; abel
    have hdist : dist (a • y₁ + b • y₂) (a • z₁ + b • z₂) ≤ a * dist y₁ z₁ + b * dist y₂ z₂ := by
      rw [dist_eq_norm, hsub, dist_eq_norm, dist_eq_norm]
      calc ‖a • (y₁ - z₁) + b • (y₂ - z₂)‖
          ≤ ‖a • (y₁ - z₁)‖ + ‖b • (y₂ - z₂)‖ := norm_add_le _ _
        _ = a * ‖y₁ - z₁‖ + b * ‖y₂ - z₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have ha_le : a * dist y₁ z₁ ≤ a * (Metric.infDist y₁ (F x₁) + ε / 2) :=
      mul_le_mul_of_nonneg_left hdz₁.le ha
    have hb_le : b * dist y₂ z₂ ≤ b * (Metric.infDist y₂ (F x₂) + ε / 2) :=
      mul_le_mul_of_nonneg_left hdz₂.le hb
    have heps : a * (ε / 2) + b * (ε / 2) = ε / 2 := by rw [← add_mul, hab, one_mul]
    linarith
  have hnet : Metric.infEDist (a • y₁ + b • y₂) (F (a • x₁ + b • x₂)) ≠ ⊤ :=
    Metric.infEDist_ne_top hcomb_ne
  have hcoe : ((Metric.infEDist (a • y₁ + b • y₂) (F (a • x₁ + b • x₂)) : ℝ≥0∞) : EReal) =
      (Metric.infDist (a • y₁ + b • y₂) (F (a • x₁ + b • x₂)) : EReal) := by
    rw [Metric.infDist, EReal.coe_ennreal_toReal hnet]
  change ((Metric.infEDist (a • y₁ + b • y₂) (F (a • x₁ + b • x₂)) : ℝ≥0∞) : EReal) ≤
    ((a * r₁ + b * r₂ : ℝ) : EReal)
  rw [hcoe, EReal.coe_le_coe_iff]
  nlinarith [mul_le_mul_of_nonneg_left hr₁ ha, mul_le_mul_of_nonneg_left hr₂ hb]

/-- For a convex multifunction `F : X → Set Y`, the real-valued distance function
`(x, y) ↦ Metric.infDist y (F x)` is convex on `SetValuedMap.dom F ×ˢ Set.univ`. -/
theorem convexOn_infDist_of_isConvexMultifunction {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Set Y} (hF : IsConvexMultifunction F) :
    ConvexOn ℝ (SetValuedMap.dom F ×ˢ Set.univ) (fun p : X × Y ↦ Metric.infDist p.2 (F p.1)) := by
  refine ⟨hF.convex_dom.prod convex_univ, fun ⟨x₁, y₁⟩ hx₁ ⟨x₂, y₂⟩ hx₂ a b ha hb hab ↦ ?_⟩
  have hne₁ : (F x₁).Nonempty := hx₁.1
  have hne₂ : (F x₂).Nonempty := hx₂.1
  have hne_comb : (F (a • x₁ + b • x₂)).Nonempty :=
    hF.convex_dom hne₁ hne₂ ha hb hab
  have hmem_epi : ∀ {x : X} {y : Y}, (F x).Nonempty →
      ((x, y), Metric.infDist y (F x)) ∈
        {q : (X × Y) × ℝ | (Metric.infEDist q.1.2 (F q.1.1)).toEReal ≤ (q.2 : EReal)} := by
    intro x y hne
    simp only [Set.mem_ofPred_eq]
    rw [Metric.infDist, EReal.coe_ennreal_toReal (Metric.infEDist_ne_top hne)]
  have hcomb := (convex_epigraph_infEDist_of_isConvexMultifunction hF)
    (hmem_epi (y := y₁) hne₁) (hmem_epi (y := y₂) hne₂) ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul] at hcomb
  change ((Metric.infEDist (a • y₁ + b • y₂) (F (a • x₁ + b • x₂)) : ℝ≥0∞) : EReal) ≤ _ at hcomb
  rw [← EReal.coe_ennreal_toReal (Metric.infEDist_ne_top hne_comb), ← Metric.infDist,
    EReal.coe_le_coe_iff] at hcomb
  exact hcomb

/-- When a convex multifunction `F : X → Set Y` takes nonempty values everywhere, the distance
function `(x, y) ↦ Metric.infDist y (F x)` is convex on all of `X × Y`. -/
theorem convexOn_infDist_univ_of_isConvexMultifunction {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Set Y} (hF : IsConvexMultifunction F) (hne : ∀ x : X, (F x).Nonempty) :
    ConvexOn ℝ Set.univ (fun p : X × Y ↦ Metric.infDist p.2 (F p.1)) := by
  have hconv := convexOn_infDist_of_isConvexMultifunction hF
  rwa [SetValuedMap.dom_eq_univ_of_nonempty hne, Set.univ_prod_univ] at hconv

end ConvexMultifunctions

end Papers.arxiv_2603_29703
end
