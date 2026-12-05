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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2603_29703.ConvexTools
public import Papers.arxiv_2603_29703.Preliminaries

import PaperLib.Optimization.VariationalAnalysis.ConvexErrorBound
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Global Dual Regularity and Lipschitz Upper Semicontinuity for Split Feasibility Problems

Formalization of Section 3.5 of Amos Uderzo, "On Lipschitzian properties of multifunctions
defined implicitly by 'split' feasibility problems" (`arXiv:2603.29703`), in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Global Dual Regularity Condition (GDRC)**: `tauAQGlobal`, `tauCGlobal`, `gdrcModulus`,
  `IsGloballyDualRegularAt`, together with `_def`, `_iff`, and projection lemmas.
- **Global convex error bound**: `gdrcModulus_le_subdiffSlopeModulus`,
  `meritFun_eq_zero_of_gdrcModulus_eq_top`, `solMap_eq_univ_of_gdrcModulus_eq_top`,
  `solMap_global_errorBound_of_gdrc`, and `solMap_global_infDist_errorBound_of_gdrc`.
- **Lipschitz upper semicontinuity theorem**: `solMap_isLipUscAt_of_gdrc` and the global
  variant `solMap_isLipUscAt_of_gdrc_global` without a reference graph point.
- **Non-degenerate intended-domain witnesses**: positive witness (`posWitnessC`, `posWitnessQ`,
  `posWitnessA`) on `P = ℝ`, `X = EuclideanSpace ℝ (Fin 2)`, `Y = ℝ` explicitly verifying all
  hypotheses and computing exact moduli; negative sharpness witness (`negWitnessC`, `negWitnessQ`,
  `negWitnessA`) where `C, Q` are Lipschitz u.s.c. and `A` is uniformly calm while `(GDRC)` and
  Lipschitz u.s.c. of `solMap` both fail.

## Source correspondence

Anchored to `Reich80b.tex` (Section 3.5, lines 1905–2044):

- Global dual regularity moduli (`\eqref{eq:deftauAQinf}`, `\eqref{eq:deftauCinf}`, `(\GDRC)`):
  `tauAQGlobal`, `tauCGlobal`, `gdrcModulus`, `IsGloballyDualRegularAt`.
- Subdifferential slope domination and global error bound (`\eqref{in:erboLipusc}`):
  `gdrcModulus_le_subdiffSlopeModulus`, `solMap_global_errorBound_of_gdrc`,
  `solMap_global_infDist_errorBound_of_gdrc`.
- Lipschitz upper semicontinuity theorem (`\label{thm:SolvLipusc}`, `\eqref{in:LipuscSolvest}`):
  `solMap_isLipUscAt_of_gdrc`, `solMap_isLipUscAt_of_gdrc_global`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2603_29703

/-! ### Global Dual Regularity Condition (GDRC) quantities and API -/

section GlobalDualRegularity

variable {P X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Global image-feasibility dual regularity modulus $\tau_{A,Q}(\bar p)$ of a parameterized SFP
at `p₀ : P` in `ℝ≥0∞`. -/
def tauAQGlobal (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y) (p₀ : P) : ℝ≥0∞ :=
  sInf {s : ℝ≥0∞ | ∃ x : X, 0 < meritAQ Q A p₀ x ∧
    ∃ yStar ∈ VariationalAnalysis.dualNormalCone
        (Metric.cthickening (meritAQ Q A p₀ x) (Q p₀)) (A p₀ x) ∩ Metric.sphere 0 1,
    ∃ zStar ∈ VariationalAnalysis.dualNormalCone
        (Metric.cthickening (meritC C p₀ x) (C p₀)) x ∩ Metric.closedBall 0 1,
      s = ‖ContinuousLinearMap.precomp ℝ (A p₀) yStar + zStar‖ₑ}

/-- Definitional unfolding of `tauAQGlobal`. -/
theorem tauAQGlobal_def (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y) (p₀ : P) :
    tauAQGlobal C Q A p₀ = sInf {s : ℝ≥0∞ | ∃ x : X, 0 < meritAQ Q A p₀ x ∧
      ∃ yStar ∈ VariationalAnalysis.dualNormalCone
          (Metric.cthickening (meritAQ Q A p₀ x) (Q p₀)) (A p₀ x) ∩ Metric.sphere 0 1,
      ∃ zStar ∈ VariationalAnalysis.dualNormalCone
          (Metric.cthickening (meritC C p₀ x) (C p₀)) x ∩ Metric.closedBall 0 1,
        s = ‖ContinuousLinearMap.precomp ℝ (A p₀) yStar + zStar‖ₑ} := rfl

/-- Lower-bound characterization of `tauAQGlobal`. -/
theorem le_tauAQGlobal_iff {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P}
    {b : ℝ≥0∞} :
    b ≤ tauAQGlobal C Q A p₀ ↔
      ∀ x : X, 0 < meritAQ Q A p₀ x →
      ∀ yStar ∈ VariationalAnalysis.dualNormalCone
          (Metric.cthickening (meritAQ Q A p₀ x) (Q p₀)) (A p₀ x) ∩ Metric.sphere 0 1,
      ∀ zStar ∈ VariationalAnalysis.dualNormalCone
          (Metric.cthickening (meritC C p₀ x) (C p₀)) x ∩ Metric.closedBall 0 1,
        b ≤ ‖ContinuousLinearMap.precomp ℝ (A p₀) yStar + zStar‖ₑ := by
  rw [tauAQGlobal_def, le_sInf_iff]
  exact ⟨fun h x hx yStar hy zStar hz ↦ h _ ⟨x, hx, yStar, hy, zStar, hz, rfl⟩,
    fun h _ ⟨x, hx, yStar, hy, zStar, hz, hs⟩ ↦ hs ▸ h x hx yStar hy zStar hz⟩

/-- Upper bound on `tauAQGlobal` from any admissible dual multiplier pair. -/
theorem tauAQGlobal_le_of_mem {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P}
    {x : X} (hx : 0 < meritAQ Q A p₀ x)
    {yStar : StrongDual ℝ Y}
    (hy : yStar ∈ VariationalAnalysis.dualNormalCone
        (Metric.cthickening (meritAQ Q A p₀ x) (Q p₀)) (A p₀ x) ∩ Metric.sphere 0 1)
    {zStar : StrongDual ℝ X}
    (hz : zStar ∈ VariationalAnalysis.dualNormalCone
        (Metric.cthickening (meritC C p₀ x) (C p₀)) x ∩ Metric.closedBall 0 1) :
    tauAQGlobal C Q A p₀ ≤ ‖ContinuousLinearMap.precomp ℝ (A p₀) yStar + zStar‖ₑ :=
  sInf_le ⟨x, hx, yStar, hy, zStar, hz, rfl⟩

/-- Global domain-feasibility dual regularity modulus $\tau_C(\bar p)$ of a parameterized SFP
at `p₀ : P` in `ℝ≥0∞`. -/
def tauCGlobal (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y) (p₀ : P) : ℝ≥0∞ :=
  sInf {s : ℝ≥0∞ | ∃ x : X, meritAQ Q A p₀ x = 0 ∧ 0 < meritC C p₀ x ∧
    ∃ yStar ∈ VariationalAnalysis.dualNormalCone (Q p₀) (A p₀ x) ∩ Metric.closedBall 0 1,
    ∃ zStar ∈ VariationalAnalysis.dualNormalCone
        (Metric.cthickening (meritC C p₀ x) (C p₀)) x ∩ Metric.sphere 0 1,
      s = ‖ContinuousLinearMap.precomp ℝ (A p₀) yStar + zStar‖ₑ}

/-- Definitional unfolding of `tauCGlobal`. -/
theorem tauCGlobal_def (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y) (p₀ : P) :
    tauCGlobal C Q A p₀ = sInf {s : ℝ≥0∞ | ∃ x : X, meritAQ Q A p₀ x = 0 ∧ 0 < meritC C p₀ x ∧
      ∃ yStar ∈ VariationalAnalysis.dualNormalCone (Q p₀) (A p₀ x) ∩ Metric.closedBall 0 1,
      ∃ zStar ∈ VariationalAnalysis.dualNormalCone
          (Metric.cthickening (meritC C p₀ x) (C p₀)) x ∩ Metric.sphere 0 1,
        s = ‖ContinuousLinearMap.precomp ℝ (A p₀) yStar + zStar‖ₑ} := rfl

/-- Lower-bound characterization of `tauCGlobal`. -/
theorem le_tauCGlobal_iff {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P}
    {b : ℝ≥0∞} :
    b ≤ tauCGlobal C Q A p₀ ↔
      ∀ x : X, meritAQ Q A p₀ x = 0 → 0 < meritC C p₀ x →
      ∀ yStar ∈ VariationalAnalysis.dualNormalCone (Q p₀) (A p₀ x) ∩ Metric.closedBall 0 1,
      ∀ zStar ∈ VariationalAnalysis.dualNormalCone
          (Metric.cthickening (meritC C p₀ x) (C p₀)) x ∩ Metric.sphere 0 1,
        b ≤ ‖ContinuousLinearMap.precomp ℝ (A p₀) yStar + zStar‖ₑ := by
  rw [tauCGlobal_def, le_sInf_iff]
  exact ⟨fun h x hxAQ hxC yStar hy zStar hz ↦ h _ ⟨x, hxAQ, hxC, yStar, hy, zStar, hz, rfl⟩,
    fun h _ ⟨x, hxAQ, hxC, yStar, hy, zStar, hz, hs⟩ ↦ hs ▸ h x hxAQ hxC yStar hy zStar hz⟩

/-- Upper bound on `tauCGlobal` from any admissible dual multiplier pair. -/
theorem tauCGlobal_le_of_mem {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P}
    {x : X} (hxAQ : meritAQ Q A p₀ x = 0) (hxC : 0 < meritC C p₀ x)
    {yStar : StrongDual ℝ Y}
    (hy : yStar ∈ VariationalAnalysis.dualNormalCone (Q p₀) (A p₀ x) ∩ Metric.closedBall 0 1)
    {zStar : StrongDual ℝ X}
    (hz : zStar ∈ VariationalAnalysis.dualNormalCone
        (Metric.cthickening (meritC C p₀ x) (C p₀)) x ∩ Metric.sphere 0 1) :
    tauCGlobal C Q A p₀ ≤ ‖ContinuousLinearMap.precomp ℝ (A p₀) yStar + zStar‖ₑ :=
  sInf_le ⟨x, hxAQ, hxC, yStar, hy, zStar, hz, rfl⟩

/-- Combined Global Dual Regularity Condition modulus $\tau(\bar p) = \min\{\tau_{A,Q}(\bar p),
\tau_C(\bar p)\}$ in `ℝ≥0∞`. -/
def gdrcModulus (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y) (p₀ : P) : ℝ≥0∞ :=
  min (tauAQGlobal C Q A p₀) (tauCGlobal C Q A p₀)

/-- Definitional unfolding of `gdrcModulus`. -/
theorem gdrcModulus_def (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y) (p₀ : P) :
    gdrcModulus C Q A p₀ = min (tauAQGlobal C Q A p₀) (tauCGlobal C Q A p₀) := rfl

/-- Projection from `gdrcModulus` to `tauAQGlobal`. -/
theorem gdrcModulus_le_tauAQGlobal (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y) (p₀ : P) :
    gdrcModulus C Q A p₀ ≤ tauAQGlobal C Q A p₀ := min_le_left _ _

/-- Projection from `gdrcModulus` to `tauCGlobal`. -/
theorem gdrcModulus_le_tauCGlobal (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y) (p₀ : P) :
    gdrcModulus C Q A p₀ ≤ tauCGlobal C Q A p₀ := min_le_right _ _

/-- Lower-bound characterization of `gdrcModulus`. -/
theorem le_gdrcModulus_iff {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P}
    {b : ℝ≥0∞} :
    b ≤ gdrcModulus C Q A p₀ ↔ b ≤ tauAQGlobal C Q A p₀ ∧ b ≤ tauCGlobal C Q A p₀ := by
  rw [gdrcModulus_def, le_min_iff]

/-- The Global Dual Regularity Condition (GDRC) at `p₀ : P`: `0 < gdrcModulus C Q A p₀`. -/
def IsGloballyDualRegularAt (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y) (p₀ : P) : Prop :=
  0 < gdrcModulus C Q A p₀

/-- Definitional unfolding of `IsGloballyDualRegularAt`. -/
theorem isGloballyDualRegularAt_def (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p₀ : P) :
    IsGloballyDualRegularAt C Q A p₀ = (0 < gdrcModulus C Q A p₀) := rfl

/-- Logical characterization of `IsGloballyDualRegularAt`. -/
@[simp, grind =]
theorem isGloballyDualRegularAt_iff {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y}
    {p₀ : P} :
    IsGloballyDualRegularAt C Q A p₀ ↔ 0 < gdrcModulus C Q A p₀ := Iff.rfl

/-- Characterization of `IsGloballyDualRegularAt` as positivity of both `tauAQGlobal` and
`tauCGlobal`. -/
theorem isGloballyDualRegularAt_iff_tauAQGlobal_and_tauCGlobal {C : P → Set X} {Q : P → Set Y}
    {A : P → X →L[ℝ] Y} {p₀ : P} :
    IsGloballyDualRegularAt C Q A p₀ ↔
      0 < tauAQGlobal C Q A p₀ ∧ 0 < tauCGlobal C Q A p₀ := by
  rw [isGloballyDualRegularAt_iff, gdrcModulus_def, lt_min_iff]

/-- Positivity of `gdrcModulus` extracted from `IsGloballyDualRegularAt`. -/
theorem IsGloballyDualRegularAt.pos {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P}
    (h : IsGloballyDualRegularAt C Q A p₀) : 0 < gdrcModulus C Q A p₀ := h

/-- Projection lemma: `IsGloballyDualRegularAt` implies `0 < tauAQGlobal`. -/
theorem IsGloballyDualRegularAt.tauAQGlobal_pos {C : P → Set X} {Q : P → Set Y}
    {A : P → X →L[ℝ] Y} {p₀ : P} (h : IsGloballyDualRegularAt C Q A p₀) :
    0 < tauAQGlobal C Q A p₀ := h.pos.trans_le (gdrcModulus_le_tauAQGlobal C Q A p₀)

/-- Projection lemma: `IsGloballyDualRegularAt` implies `0 < tauCGlobal`. -/
theorem IsGloballyDualRegularAt.tauCGlobal_pos {C : P → Set X} {Q : P → Set Y}
    {A : P → X →L[ℝ] Y} {p₀ : P} (h : IsGloballyDualRegularAt C Q A p₀) :
    0 < tauCGlobal C Q A p₀ := h.pos.trans_le (gdrcModulus_le_tauCGlobal C Q A p₀)

end GlobalDualRegularity

/-! ### Subdifferential domination and global convex error bound -/

section GlobalErrorBound

variable {P X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma gdrcModulus_le_norm_mem_convexSubdiff {C : P → Set X} {Q : P → Set Y}
    {A : P → X →L[ℝ] Y} {p₀ : P}
    (hC_ne : (C p₀).Nonempty) (hC_cl : IsClosed (C p₀)) (hC_conv : Convex ℝ (C p₀))
    (hQ_ne : (Q p₀).Nonempty) (hQ_cl : IsClosed (Q p₀)) (hQ_conv : Convex ℝ (Q p₀))
    {x : X} (hx : 0 < meritFun C Q A p₀ x)
    {xStar : StrongDual ℝ X}
    (hxStar : xStar ∈ convexSubdiff (fun z ↦ (meritFun C Q A p₀ z : EReal)) x) :
    gdrcModulus C Q A p₀ ≤ ‖xStar‖ₑ := by
  let φ₁ : X → ℝ := fun z ↦ Metric.infDist (A p₀ z) (Q p₀)
  let φ₂ : X → ℝ := fun z ↦ Metric.infDist z (C p₀)
  have hQ_conv_dist : ConvexOn ℝ Set.univ (fun y ↦ Metric.infDist y (Q p₀)) :=
    VariationalAnalysis.convexOn_infDist hQ_ne hQ_conv
  have hφ₁_conv : ConvexOn ℝ Set.univ φ₁ :=
    ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ by
      simpa [φ₁, map_add, map_smul] using hQ_conv_dist.2
        (Set.mem_univ (A p₀ x₁)) (Set.mem_univ (A p₀ x₂)) ha hb hab⟩
  have hφ₂_conv : ConvexOn ℝ Set.univ φ₂ := VariationalAnalysis.convexOn_infDist hC_ne hC_conv
  have hφ₂_cont : ContinuousAt φ₂ x :=
    (Metric.lipschitz_infDist_pt (C p₀)).continuous.continuousAt
  have hfun : (fun z ↦ (meritFun C Q A p₀ z : EReal)) =
      fun z ↦ ((φ₁ z + φ₂ z : ℝ) : EReal) := by
    funext z; simp only [meritFun_def, φ₁, φ₂]
  rw [hfun, convexSubdiff_add_coe_eq hφ₁_conv hφ₂_conv (Or.inr hφ₂_cont)] at hxStar
  rcases Set.mem_add.1 hxStar with ⟨uStar, huStar, zStar, hzStar, rfl⟩
  have hcomp : convexSubdiff (fun z ↦ (φ₁ z : EReal)) x =
      ContinuousLinearMap.precomp ℝ (A p₀) ''
        convexSubdiff (fun y ↦ (Metric.infDist y (Q p₀) : EReal)) (A p₀ x) :=
    convexSubdiff_coe_comp_continuousLinearMap_eq (A p₀) hQ_conv_dist
      (Metric.lipschitz_infDist_pt (Q p₀)).continuous.continuousAt
  rw [hcomp] at huStar
  rcases huStar with ⟨yStar, hyStar, rfl⟩
  have hz_sub : zStar ∈ VariationalAnalysis.dualNormalCone
      (Metric.cthickening (meritC C p₀ x) (C p₀)) x ∩ Metric.closedBall 0 1 := by
    rw [meritC_def]
    exact convexSubdiff_infDist_subset_closedBall hC_ne hC_cl x hzStar
  rw [meritFun_eq_meritAQ_add_meritC] at hx
  rcases lt_or_eq_of_le (meritAQ_nonneg (Q := Q) (A := A) (p := p₀) (x := x)) with
      hAQ_pos | hAQ_zero
  · have hnotMem : A p₀ x ∉ Q p₀ := by
      rw [← meritAQ_eq_zero_iff hQ_ne hQ_cl]; exact hAQ_pos.ne'
    have hy_sub : yStar ∈ VariationalAnalysis.dualNormalCone
        (Metric.cthickening (meritAQ Q A p₀ x) (Q p₀)) (A p₀ x) ∩ Metric.sphere 0 1 := by
      rw [meritAQ_def, ← convexSubdiff_infDist_of_notMem hQ_ne hQ_cl hnotMem]
      exact hyStar
    exact (gdrcModulus_le_tauAQGlobal C Q A p₀).trans (tauAQGlobal_le_of_mem hAQ_pos hy_sub hz_sub)
  · have hAQ_eq : meritAQ Q A p₀ x = 0 := hAQ_zero.symm
    have hC_pos : 0 < meritC C p₀ x := by linarith
    have hmemQ : A p₀ x ∈ Q p₀ := (meritAQ_eq_zero_iff hQ_ne hQ_cl).1 hAQ_eq
    have hnotMemC : x ∉ C p₀ := by
      rw [← meritC_eq_zero_iff hC_ne hC_cl]; exact hC_pos.ne'
    have hy_sub : yStar ∈ VariationalAnalysis.dualNormalCone (Q p₀) (A p₀ x) ∩
        Metric.closedBall 0 1 := by
      rw [← convexSubdiff_infDist_of_mem hmemQ]; exact hyStar
    have hz_mem : zStar ∈ VariationalAnalysis.dualNormalCone
        (Metric.cthickening (meritC C p₀ x) (C p₀)) x ∩ Metric.sphere 0 1 := by
      rw [meritC_def, ← convexSubdiff_infDist_of_notMem hC_ne hC_cl hnotMemC]
      exact hzStar
    exact (gdrcModulus_le_tauCGlobal C Q A p₀).trans
      (tauCGlobal_le_of_mem hAQ_eq hC_pos hy_sub hz_mem)

/-- Under nonempty closed convex data at `p₀`, the global dual regularity modulus dominates
the subdifferential slope modulus of `meritFun C Q A p₀` from below. -/
theorem gdrcModulus_le_subdiffSlopeModulus (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p₀ : P)
    (hC_ne : (C p₀).Nonempty) (hC_cl : IsClosed (C p₀)) (hC_conv : Convex ℝ (C p₀))
    (hQ_ne : (Q p₀).Nonempty) (hQ_cl : IsClosed (Q p₀)) (hQ_conv : Convex ℝ (Q p₀)) :
    gdrcModulus C Q A p₀ ≤ subdiffSlopeModulus (meritFun C Q A p₀) := by
  rw [subdiffSlopeModulus_def]
  refine le_sInf ?_
  rintro _ ⟨x, hx, xStar, hxStar, rfl⟩
  exact gdrcModulus_le_norm_mem_convexSubdiff hC_ne hC_cl hC_conv hQ_ne hQ_cl hQ_conv hx hxStar

/-- When `gdrcModulus C Q A p₀ = ⊤` under nonempty closed convex data at `p₀`, the merit
function `meritFun C Q A p₀` vanishes identically on `X`. -/
theorem meritFun_eq_zero_of_gdrcModulus_eq_top {C : P → Set X} {Q : P → Set Y}
    {A : P → X →L[ℝ] Y} {p₀ : P}
    (hC_ne : (C p₀).Nonempty) (hC_cl : IsClosed (C p₀)) (hC_conv : Convex ℝ (C p₀))
    (hQ_ne : (Q p₀).Nonempty) (hQ_cl : IsClosed (Q p₀)) (hQ_conv : Convex ℝ (Q p₀))
    (htop : gdrcModulus C Q A p₀ = ⊤) (x : X) :
    meritFun C Q A p₀ x = 0 := by
  by_contra hne0
  have hx_pos : 0 < meritFun C Q A p₀ x := lt_of_le_of_ne meritFun_nonneg (Ne.symm hne0)
  have hsub_ne_top : subdiffSlopeModulus (meritFun C Q A p₀) ≠ ⊤ :=
    subdiffSlopeModulus_ne_top (convexOn_meritFun_right hC_ne hC_conv hQ_ne hQ_conv)
      (continuous_meritFun_right C Q A p₀) ⟨x, hx_pos⟩
  have hle := gdrcModulus_le_subdiffSlopeModulus C Q A p₀
    hC_ne hC_cl hC_conv hQ_ne hQ_cl hQ_conv
  rw [htop, top_le_iff] at hle
  exact hsub_ne_top hle

/-- When `gdrcModulus C Q A p₀ = ⊤` under nonempty closed convex data at `p₀`, the solution set
`solMap C Q A p₀` equals `Set.univ`. -/
theorem solMap_eq_univ_of_gdrcModulus_eq_top {C : P → Set X} {Q : P → Set Y}
    {A : P → X →L[ℝ] Y} {p₀ : P}
    (hC_ne : (C p₀).Nonempty) (hC_cl : IsClosed (C p₀)) (hC_conv : Convex ℝ (C p₀))
    (hQ_ne : (Q p₀).Nonempty) (hQ_cl : IsClosed (Q p₀)) (hQ_conv : Convex ℝ (Q p₀))
    (htop : gdrcModulus C Q A p₀ = ⊤) :
    solMap C Q A p₀ = Set.univ := by
  rw [solMap_eq_level_meritFun hC_ne hC_cl hQ_ne hQ_cl]
  ext x
  simp [meritFun_eq_zero_of_gdrcModulus_eq_top hC_ne hC_cl hC_conv hQ_ne hQ_cl hQ_conv htop x]

/-- Global convex error bound for the split feasibility solution set in a Banach space under
positive `gdrcModulus`: `solMap C Q A p₀` is nonempty and every `x : X` satisfies the extended
distance bound `Metric.infEDist x (solMap C Q A p₀) ≤ ENNReal.ofReal (meritFun C Q A p₀ x) /
gdrcModulus C Q A p₀`. -/
theorem solMap_global_errorBound_of_gdrc [CompleteSpace X]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P}
    (hC_ne : (C p₀).Nonempty) (hC_cl : IsClosed (C p₀)) (hC_conv : Convex ℝ (C p₀))
    (hQ_ne : (Q p₀).Nonempty) (hQ_cl : IsClosed (Q p₀)) (hQ_conv : Convex ℝ (Q p₀))
    (hgdrc : 0 < gdrcModulus C Q A p₀) :
    (solMap C Q A p₀).Nonempty ∧
      ∀ x : X, Metric.infEDist x (solMap C Q A p₀) ≤
        ENNReal.ofReal (meritFun C Q A p₀ x) / gdrcModulus C Q A p₀ := by
  have hsub_eq : solMap C Q A p₀ = {z : X | meritFun C Q A p₀ z ≤ 0} :=
    solMap_eq_sublevel_meritFun hC_ne hC_cl hQ_ne hQ_cl
  have hconv : ConvexOn ℝ Set.univ (meritFun C Q A p₀) :=
    convexOn_meritFun_right hC_ne hC_conv hQ_ne hQ_conv
  have hcont : Continuous (meritFun C Q A p₀) := continuous_meritFun_right C Q A p₀
  have hne : (solMap C Q A p₀).Nonempty := by
    by_cases hpos : {z : X | 0 < meritFun C Q A p₀ z}.Nonempty
    · have hmod_pos : 0 < subdiffSlopeModulus (meritFun C Q A p₀) :=
        hgdrc.trans_le (gdrcModulus_le_subdiffSlopeModulus C Q A p₀
          hC_ne hC_cl hC_conv hQ_ne hQ_cl hQ_conv)
      rw [hsub_eq]
      exact (convex_global_error_bound hconv hcont hpos hmod_pos).1
    · refine ⟨0, ?_⟩
      rw [hsub_eq, Set.mem_ofPred_eq]
      by_contra hlt
      push Not at hlt
      exact hpos ⟨0, hlt⟩
  refine ⟨hne, fun x ↦ ?_⟩
  rw [hsub_eq]
  exact infEDist_sublevel_le_of_pos_le_subdiff hconv hcont hgdrc
    (fun z hz zStar hzStar ↦
      gdrcModulus_le_norm_mem_convexSubdiff hC_ne hC_cl hC_conv hQ_ne hQ_cl hQ_conv hz hzStar) x

/-- Real-valued `Metric.infDist` version of the global convex error bound for `solMap C Q A p₀`
in a Banach space under positive `gdrcModulus`. -/
theorem solMap_global_infDist_errorBound_of_gdrc [CompleteSpace X]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P}
    (hC_ne : (C p₀).Nonempty) (hC_cl : IsClosed (C p₀)) (hC_conv : Convex ℝ (C p₀))
    (hQ_ne : (Q p₀).Nonempty) (hQ_cl : IsClosed (Q p₀)) (hQ_conv : Convex ℝ (Q p₀))
    (hgdrc : 0 < gdrcModulus C Q A p₀) :
    (solMap C Q A p₀).Nonempty ∧
      ∀ x : X, Metric.infDist x (solMap C Q A p₀) ≤
        meritFun C Q A p₀ x / (gdrcModulus C Q A p₀).toReal := by
  obtain ⟨hne, hED⟩ :=
    solMap_global_errorBound_of_gdrc hC_ne hC_cl hC_conv hQ_ne hQ_cl hQ_conv hgdrc
  refine ⟨hne, fun x ↦ ?_⟩
  by_cases htop : gdrcModulus C Q A p₀ = ⊤
  · have huniv :=
      solMap_eq_univ_of_gdrcModulus_eq_top hC_ne hC_cl hC_conv hQ_ne hQ_cl hQ_conv htop
    have hzero :=
      meritFun_eq_zero_of_gdrcModulus_eq_top hC_ne hC_cl hC_conv hQ_ne hQ_cl hQ_conv htop x
    rw [huniv, hzero, zero_div, Metric.infDist_zero_of_mem (Set.mem_univ x)]
  · have hτ_pos : 0 < (gdrcModulus C Q A p₀).toReal := ENNReal.toReal_pos hgdrc.ne' htop
    have hEDx := hED x
    have hed_eq : Metric.infEDist x (solMap C Q A p₀) =
        ENNReal.ofReal (Metric.infDist x (solMap C Q A p₀)) :=
      (ENNReal.ofReal_toReal (Metric.infEDist_ne_top hne)).symm
    rw [hed_eq, ← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_div_of_pos hτ_pos] at hEDx
    exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg meritFun_nonneg hτ_pos.le)).1 hEDx

end GlobalErrorBound

/-! ### Lipschitz upper semicontinuity under GDRC -/

section SolMapLipUsc

private lemma solMap_isLipUscAtWith_of_bounds {P X Y : Type*} [MetricSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P}
    (hC_ne : (C p₀).Nonempty) (hQ_ne : (Q p₀).Nonempty)
    (hne : (solMap C Q A p₀).Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (hinf : ∀ x : X, Metric.infDist x (solMap C Q A p₀) ≤ meritFun C Q A p₀ x / τ)
    {ℓC γA ℓQ : ℝ} (hC_with : IsLipUscAtWith C p₀ ℓC)
    (hA_with : IsUnifCalmAtWith (fun p x ↦ A p x) p₀ γA)
    (hQ_with : IsLipUscAtWith Q p₀ ℓQ) :
    IsLipUscAtWith (solMap C Q A) p₀ ((ℓC + γA + ℓQ) / τ) := by
  rcases hC_with with ⟨hℓC, δC, hδC, hC_sub⟩
  rcases hA_with with ⟨hγA, δA, hδA, hA_calm⟩
  rcases hQ_with with ⟨hℓQ, δQ, hδQ, hQ_sub⟩
  have hL_pos : 0 < (ℓC + γA + ℓQ) / τ := div_pos (by linarith) hτ
  refine ⟨hL_pos, min δC (min δQ δA), by positivity, fun p hp x hx ↦ ?_⟩
  have hpC : p ∈ Metric.closedBall p₀ δC :=
    Metric.closedBall_subset_closedBall (min_le_left _ _) hp
  have hpQ : p ∈ Metric.closedBall p₀ δQ :=
    Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _)) hp
  have hpA : p ∈ Metric.closedBall p₀ δA :=
    Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _)) hp
  rw [mem_solMap_iff] at hx
  have hdC : Metric.infDist x (C p₀) ≤ ℓC * dist p p₀ :=
    (TauCeti.mem_cthickening_iff_infDist_le hC_ne (mul_nonneg hℓC.le dist_nonneg)).1
      (hC_sub p hpC hx.1)
  have hdQ : Metric.infDist (A p x) (Q p₀) ≤ ℓQ * dist p p₀ :=
    (TauCeti.mem_cthickening_iff_infDist_le hQ_ne (mul_nonneg hℓQ.le dist_nonneg)).1
      (hQ_sub p hpQ hx.2)
  have hdA : dist (A p x) (A p₀ x) ≤ γA * dist p p₀ := hA_calm p hpA x
  have htri : Metric.infDist (A p₀ x) (Q p₀) ≤
      Metric.infDist (A p x) (Q p₀) + dist (A p₀ x) (A p x) :=
    Metric.infDist_le_infDist_add_dist
  rw [dist_comm (A p₀ x) (A p x)] at htri
  have hmerit : meritFun C Q A p₀ x ≤ (ℓC + γA + ℓQ) * dist p p₀ := by
    rw [meritFun_def]
    linarith
  have hsol_dist : Metric.infDist x (solMap C Q A p₀) ≤ ((ℓC + γA + ℓQ) / τ) * dist p p₀ :=
    (hinf x).trans ((div_le_div_of_nonneg_right hmerit hτ.le).trans_eq (by ring))
  exact (TauCeti.mem_cthickening_iff_infDist_le hne
    (mul_nonneg hL_pos.le dist_nonneg)).2 hsol_dist

private lemma solMap_isLipUscAt_of_errorBound {P X Y : Type*} [MetricSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P}
    (hC_ne : (C p₀).Nonempty) (hC_cl : IsClosed (C p₀)) (hC_conv : Convex ℝ (C p₀))
    (hQ_ne : (Q p₀).Nonempty) (hQ_cl : IsClosed (Q p₀)) (hQ_conv : Convex ℝ (Q p₀))
    (hne : (solMap C Q A p₀).Nonempty)
    (hC_usc : IsLipUscAt C p₀) (hQ_usc : IsLipUscAt Q p₀)
    (hA_ucalm : IsUnifCalmAt (fun p x ↦ A p x) p₀)
    (hgdrc : IsGloballyDualRegularAt C Q A p₀) :
    IsLipUscAt (solMap C Q A) p₀ ∧
      exactLipUscBound (solMap C Q A) p₀ ≤
        (exactLipUscBound C p₀ + exactUnifCalmBound (fun p x ↦ A p x) p₀ +
          exactLipUscBound Q p₀) / gdrcModulus C Q A p₀ := by
  by_cases htop : gdrcModulus C Q A p₀ = ⊤
  · have huniv :=
      solMap_eq_univ_of_gdrcModulus_eq_top hC_ne hC_cl hC_conv hQ_ne hQ_cl hQ_conv htop
    have hwith : ∀ ℓ : ℝ, 0 < ℓ → IsLipUscAtWith (solMap C Q A) p₀ ℓ := fun ℓ hℓ ↦
      ⟨hℓ, 1, zero_lt_one, fun p _ x _ ↦ by
        rw [huniv]
        exact Metric.self_subset_cthickening Set.univ (Set.mem_univ x)⟩
    refine ⟨⟨1, hwith 1 zero_lt_one⟩, ?_⟩
    rw [htop, ENNReal.div_top]
    exact exactLipUscBound_le_of_forall_gt fun γ hγ ↦ hwith γ (ENNReal.ofReal_pos.1 hγ)
  · have hτ_pos : 0 < (gdrcModulus C Q A p₀).toReal :=
      ENNReal.toReal_pos hgdrc.pos.ne' htop
    have hinf := (solMap_global_infDist_errorBound_of_gdrc
      hC_ne hC_cl hC_conv hQ_ne hQ_cl hQ_conv hgdrc.pos).2
    rcases hC_usc with ⟨ℓC, hC_with⟩
    rcases hQ_usc with ⟨ℓQ, hQ_with⟩
    rcases hA_ucalm with ⟨γA, hA_with⟩
    have his : IsLipUscAt (solMap C Q A) p₀ :=
      ⟨(ℓC + γA + ℓQ) / (gdrcModulus C Q A p₀).toReal,
        solMap_isLipUscAtWith_of_bounds hC_ne hQ_ne hne hτ_pos hinf hC_with hA_with hQ_with⟩
    refine ⟨his, ?_⟩
    have hC_ne_top : exactLipUscBound C p₀ ≠ ⊤ :=
      isLipUscAt_iff_exactLipUscBound_ne_top.1 ⟨ℓC, hC_with⟩
    have hQ_ne_top : exactLipUscBound Q p₀ ≠ ⊤ :=
      isLipUscAt_iff_exactLipUscBound_ne_top.1 ⟨ℓQ, hQ_with⟩
    have hA_ne_top : exactUnifCalmBound (fun p x ↦ A p x) p₀ ≠ ⊤ :=
      isUnifCalmAt_iff_exactUnifCalmBound_ne_top.1 ⟨γA, hA_with⟩
    set L_C : ℝ := (exactLipUscBound C p₀).toReal
    set L_A : ℝ := (exactUnifCalmBound (fun p x ↦ A p x) p₀).toReal
    set L_Q : ℝ := (exactLipUscBound Q p₀).toReal
    set τ : ℝ := (gdrcModulus C Q A p₀).toReal
    have hrhs_eq :
        (exactLipUscBound C p₀ + exactUnifCalmBound (fun p x ↦ A p x) p₀ +
          exactLipUscBound Q p₀) / gdrcModulus C Q A p₀ =
          ENNReal.ofReal ((L_C + L_A + L_Q) / τ) := by
      rw [← ENNReal.ofReal_toReal hC_ne_top, ← ENNReal.ofReal_toReal hA_ne_top,
        ← ENNReal.ofReal_toReal hQ_ne_top, ← ENNReal.ofReal_toReal htop,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_div_of_pos hτ_pos]
    rw [hrhs_eq]
    refine exactLipUscBound_le_of_forall_gt fun γ hγ ↦ ?_
    have hγ_pos : 0 < γ := ENNReal.ofReal_pos.1 (bot_le.trans_lt hγ)
    have hlt_real : (L_C + L_A + L_Q) / τ < γ :=
      (ENNReal.ofReal_lt_ofReal_iff hγ_pos).1 hγ
    have hlt_mul : L_C + L_A + L_Q < τ * γ := by
      linarith [(div_lt_iff₀ hτ_pos).1 hlt_real]
    set ε : ℝ := (τ * γ - (L_C + L_A + L_Q)) / 3
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    have hC_lt : exactLipUscBound C p₀ < ENNReal.ofReal (L_C + ε) := by
      rw [← ENNReal.ofReal_toReal hC_ne_top,
        ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε_pos)]
      exact lt_add_of_pos_right L_C hε_pos
    have hA_lt : exactUnifCalmBound (fun p x ↦ A p x) p₀ < ENNReal.ofReal (L_A + ε) := by
      rw [← ENNReal.ofReal_toReal hA_ne_top,
        ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε_pos)]
      exact lt_add_of_pos_right L_A hε_pos
    have hQ_lt : exactLipUscBound Q p₀ < ENNReal.ofReal (L_Q + ε) := by
      rw [← ENNReal.ofReal_toReal hQ_ne_top,
        ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε_pos)]
      exact lt_add_of_pos_right L_Q hε_pos
    have hwith := solMap_isLipUscAtWith_of_bounds hC_ne hQ_ne hne hτ_pos hinf
      (isLipUscAtWith_of_exactLipUscBound_lt hC_lt)
      (isUnifCalmAtWith_of_exactUnifCalmBound_lt hA_lt)
      (isLipUscAtWith_of_exactLipUscBound_lt hQ_lt)
    have hcalc : ((L_C + ε) + (L_A + ε) + (L_Q + ε)) / τ = γ := by
      dsimp only [ε]
      field_simp [hτ_pos.ne']
      ring
    rwa [hcalc] at hwith

/-- Global Lipschitz upper semicontinuity of the SFP solution map `solMap C Q A` at `p₀` under
Lipschitz upper semicontinuity of `C` and `Q`, uniform calmness of `A`, and the Global Dual
Regularity Condition (`IsGloballyDualRegularAt`), together with the exact modulus bound,
without assuming a reference solution `(p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A)`. -/
theorem solMap_isLipUscAt_of_gdrc_global {P X Y : Type*} [MetricSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hC_usc : IsLipUscAt C p₀) (hQ_usc : IsLipUscAt Q p₀)
    (hA_ucalm : IsUnifCalmAt (fun p x ↦ A p x) p₀)
    (hgdrc : IsGloballyDualRegularAt C Q A p₀) :
    IsLipUscAt (solMap C Q A) p₀ ∧
      exactLipUscBound (solMap C Q A) p₀ ≤
        (exactLipUscBound C p₀ + exactUnifCalmBound (fun p x ↦ A p x) p₀ +
          exactLipUscBound Q p₀) / gdrcModulus C Q A p₀ := by
  have hC0 := hC p₀
  have hQ0 := hQ p₀
  have hne : (solMap C Q A p₀).Nonempty :=
    (solMap_global_errorBound_of_gdrc hC0.1 hC0.2.1 hC0.2.2 hQ0.1 hQ0.2.1 hQ0.2.2 hgdrc.pos).1
  exact solMap_isLipUscAt_of_errorBound hC0.1 hC0.2.1 hC0.2.2 hQ0.1 hQ0.2.1 hQ0.2.2 hne
    hC_usc hQ_usc hA_ucalm hgdrc

/-- Lipschitz upper semicontinuity of the SFP solution map `solMap C Q A` at `p₀` with
reference point `(p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A)` under Lipschitz upper
semicontinuity of `C` and `Q`, uniform calmness of `A`, and `IsGloballyDualRegularAt`, together
with the exact modulus bound. -/
theorem solMap_isLipUscAt_of_gdrc {P X Y : Type*} [MetricSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hsol : (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A))
    (hC_usc : IsLipUscAt C p₀) (hQ_usc : IsLipUscAt Q p₀)
    (hA_ucalm : IsUnifCalmAt (fun p x ↦ A p x) p₀)
    (hgdrc : IsGloballyDualRegularAt C Q A p₀) :
    IsLipUscAt (solMap C Q A) p₀ ∧
      exactLipUscBound (solMap C Q A) p₀ ≤
        (exactLipUscBound C p₀ + exactUnifCalmBound (fun p x ↦ A p x) p₀ +
          exactLipUscBound Q p₀) / gdrcModulus C Q A p₀ :=
  solMap_isLipUscAt_of_errorBound (hC p₀).1 (hC p₀).2.1 (hC p₀).2.2
    (hQ p₀).1 (hQ p₀).2.1 (hQ p₀).2.2 ⟨x₀, SetValuedMap.mem_graph_iff.mp hsol⟩
    hC_usc hQ_usc hA_ucalm hgdrc

end SolMapLipUsc

/-! ### Non-degenerate intended-domain witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma realDual_norm_eq_abs_one (yStar : StrongDual ℝ ℝ) : ‖yStar‖ = |yStar 1| := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound yStar (abs_nonneg _) fun t ↦ ?_
    have hy : yStar t = t * yStar 1 := by
      simpa [smul_eq_mul] using yStar.map_smul t (1 : ℝ)
    rw [hy, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
  · simpa [Real.norm_eq_abs] using yStar.le_opNorm (1 : ℝ)

private def e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
private def e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

private lemma norm_e0 : ‖e0‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e0]

private lemma finTwo_decomp (x : EuclideanSpace ℝ (Fin 2)) : x = x 0 • e0 + x 1 • e1 := by
  ext i; fin_cases i <;> simp [e0, e1]

private lemma finTwoDual_apply (f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : f x = x 0 * f e0 + x 1 * f e1 := by
  conv_lhs => rw [finTwo_decomp x]
  simp [map_add, map_smul, smul_eq_mul]

private lemma finTwoDual_norm_eq_sqrt (f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :
    ‖f‖ = Real.sqrt (f e0 ^ 2 + f e1 ^ 2) := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound f (Real.sqrt_nonneg _) fun x ↦ ?_
    rw [finTwoDual_apply, Real.norm_eq_abs]
    have hcs : (x 0 * f e0 + x 1 * f e1) ^ 2 ≤
        (Real.sqrt (f e0 ^ 2 + f e1 ^ 2) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 0 * f e1 - x 1 * f e0)]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 (by simpa [sq_abs] using hcs)
  · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![f e0, f e1]
    have hv_norm : ‖v‖ = Real.sqrt (f e0 ^ 2 + f e1 ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [v]
    have hfv : f v = f e0 ^ 2 + f e1 ^ 2 := by
      rw [finTwoDual_apply]; simp [v, sq]
    by_cases hv0 : ‖v‖ = 0
    · rw [hv_norm] at hv0; rw [hv0]; exact norm_nonneg f
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      have hsq : ‖v‖ * ‖v‖ = f v := by
        rw [hv_norm, ← sq, Real.sq_sqrt (by positivity), hfv]
      have hle : f v ≤ ‖f‖ * ‖v‖ := (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using f.le_opNorm v)
      rw [← hv_norm]
      exact le_of_mul_le_mul_right (by linarith) hv_pos

private lemma mem_cthickening_Ici_iff {a r y : ℝ} (hr : 0 ≤ r) :
    y ∈ Metric.cthickening r (Set.Ici a) ↔ a - r ≤ y := by
  rw [TauCeti.mem_cthickening_iff_infDist_le Set.nonempty_Ici hr]
  constructor
  · intro hinf
    have hle : a - y ≤ Metric.infDist y (Set.Ici a) := by
      refine (Metric.le_infDist Set.nonempty_Ici).2 fun w hw ↦ ?_
      rw [Real.dist_eq, abs_sub_comm]
      exact (show a - y ≤ w - y by linarith [Set.mem_Ici.1 hw]).trans (le_abs_self _)
    linarith
  · intro hay
    have hmem : max y a ∈ Set.Ici a := le_max_right y a
    refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
    rw [Real.dist_eq, abs_le]
    constructor <;> rcases le_total y a with h | h <;> simp [h] <;> linarith

private lemma mem_cthickening_snd_le_iff {a r : ℝ} (hr : 0 ≤ r)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ Metric.cthickening r {u : EuclideanSpace ℝ (Fin 2) | u 1 ≤ a} ↔ x 1 ≤ a + r := by
  have hne : {u : EuclideanSpace ℝ (Fin 2) | u 1 ≤ a}.Nonempty :=
    ⟨WithLp.toLp 2 ![0, a], by simp⟩
  rw [TauCeti.mem_cthickening_iff_infDist_le hne hr]
  constructor
  · intro hinf
    have hle : x 1 - a ≤ Metric.infDist x {u : EuclideanSpace ℝ (Fin 2) | u 1 ≤ a} := by
      refine (Metric.le_infDist hne).2 fun w (hw : w 1 ≤ a) ↦ ?_
      have h1 : |x 1 - w 1| ≤ dist x w := by
        rw [dist_eq_norm, ← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (x - w) 1
      exact (by linarith : x 1 - a ≤ x 1 - w 1).trans ((le_abs_self _).trans h1)
    linarith
  · intro hx
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, min (x 1) a]
    have hw : w ∈ {u : EuclideanSpace ℝ (Fin 2) | u 1 ≤ a} := by simp [w]
    refine (Metric.infDist_le_dist_of_mem hw).trans ?_
    have hdist : dist x w = x 1 - min (x 1) a := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [w]
    rw [hdist]
    rcases le_total (x 1) a with h | h <;> simp [h] <;> linarith

private lemma real_mul_lt_sqrt_witness {ℓ p : ℝ} (hℓ : 0 < ℓ) (hp_pos : 0 < p)
    (hp_le : p ≤ 1 / (4 * ℓ ^ 2)) : ℓ * p < Real.sqrt p := by
  have hsqrt_le : Real.sqrt p ≤ 1 / (2 * ℓ) := (Real.sqrt_le_sqrt hp_le).trans_eq
    ((congrArg Real.sqrt (show 1 / (4 * ℓ ^ 2) = (1 / (2 * ℓ)) ^ 2 by ring)).trans
      (Real.sqrt_sq (by positivity)))
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  calc ℓ * p = ℓ * (Real.sqrt p * Real.sqrt p) := by rw [Real.mul_self_sqrt hp_pos.le]
    _ ≤ (ℓ * (1 / (2 * ℓ))) * Real.sqrt p := by rw [← mul_assoc]; gcongr
    _ = (1 / 2) * Real.sqrt p := by field_simp [hℓ.ne']
    _ < Real.sqrt p := by linarith

/-! #### Positive intended-domain witness -/

/-- Domain constraint multifunction for the positive witness on `EuclideanSpace ℝ (Fin 2)`. -/
def posWitnessC (p : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 ≤ p}

/-- Definitional unfolding of `posWitnessC`. -/
theorem posWitnessC_def (p : ℝ) :
    posWitnessC p = {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ p} := rfl

/-- Membership characterization for `posWitnessC`. -/
@[simp, grind =]
theorem mem_posWitnessC_iff {p : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ posWitnessC p ↔ x 1 ≤ p := Iff.rfl

/-- Target constraint multifunction for the positive witness on `ℝ`. -/
def posWitnessQ (p : ℝ) : Set ℝ := Set.Ici p

/-- Definitional unfolding of `posWitnessQ`. -/
theorem posWitnessQ_def (p : ℝ) : posWitnessQ p = Set.Ici p := rfl

/-- Membership characterization for `posWitnessQ`. -/
@[simp, grind =]
theorem mem_posWitnessQ_iff {p y : ℝ} : y ∈ posWitnessQ p ↔ p ≤ y := Iff.rfl

/-- Bounded linear operator family `x ↦ x 0 + x 1` for the positive witness on
`EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ`. -/
def posWitnessA (_ : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2)

/-- Definitional unfolding of `posWitnessA`. -/
theorem posWitnessA_def (p : ℝ) :
    posWitnessA p = EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2) := rfl

/-- Pointwise evaluation of `posWitnessA`. -/
@[simp, grind =]
theorem posWitnessA_apply (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    posWitnessA p x = x 0 + x 1 := rfl

/-- Standing convexity, closedness, and nonemptiness assumptions for the positive witness. -/
theorem posWitness_a1 :
    (∀ p : ℝ, (posWitnessC p).Nonempty ∧ IsClosed (posWitnessC p) ∧ Convex ℝ (posWitnessC p)) ∧
    (∀ p : ℝ, (posWitnessQ p).Nonempty ∧ IsClosed (posWitnessQ p) ∧ Convex ℝ (posWitnessQ p)) := by
  refine ⟨fun p ↦ ⟨⟨WithLp.toLp 2 ![0, p], by simp⟩, ?_, ?_⟩,
    fun p ↦ ⟨Set.nonempty_Ici, isClosed_Ici, convex_Ici p⟩⟩
  · exact isClosed_Iic.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous
  · exact (convex_Iic p).linear_preimage (EuclideanSpace.proj (1 : Fin 2)).toLinearMap

/-- The origin belongs to the graph of the positive witness solution map at `p₀ = 0`. -/
theorem posWitness_mem_graph :
    (0, (0 : EuclideanSpace ℝ (Fin 2))) ∈
      SetValuedMap.graph (solMap posWitnessC posWitnessQ posWitnessA) := by
  simp [SetValuedMap.mem_graph_iff]

/-- Lipschitz upper semicontinuity of `posWitnessC` at `0` with exact bound `1`. -/
theorem posWitnessC_isLipUscAt :
    IsLipUscAt posWitnessC 0 ∧ exactLipUscBound posWitnessC 0 = 1 := by
  have h1 : IsLipUscAtWith posWitnessC 0 1 := by
    refine ⟨zero_lt_one, 1, zero_lt_one, fun p _ x hx ↦ ?_⟩
    rw [one_mul, Real.dist_eq, sub_zero, posWitnessC_def,
      mem_cthickening_snd_le_iff (abs_nonneg p)]
    exact (mem_posWitnessC_iff.1 hx).trans ((le_abs_self p).trans_eq (zero_add |p|).symm)
  refine ⟨⟨1, h1⟩, le_antisymm ?_ ?_⟩
  · simpa using exactLipUscBound_le_of_isLipUscAtWith h1
  · refine le_sInf ?_
    rintro _ ⟨ℓ, ⟨hℓ, δ, hδ, husc⟩, rfl⟩
    have hp_pos : 0 < min δ 1 := lt_min hδ zero_lt_one
    have hp_mem : min δ 1 ∈ Metric.closedBall (0 : ℝ) δ := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos hp_pos]
      exact min_le_left _ _
    have hct := husc (min δ 1) hp_mem
      (by simp : WithLp.toLp 2 ![0, min δ 1] ∈ posWitnessC (min δ 1))
    rw [posWitnessC_def, mem_cthickening_snd_le_iff (mul_nonneg hℓ.le dist_nonneg),
      zero_add, dist_zero_right, Real.norm_eq_abs, abs_of_pos hp_pos] at hct
    have hmul : (1 : ℝ) * min δ 1 ≤ ℓ * min δ 1 := by
      simpa only [one_mul, Matrix.cons_val_one, Matrix.cons_val_zero] using hct
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_right hmul hp_pos)

/-- Lipschitz upper semicontinuity of `posWitnessQ` at `0` with exact bound `1`. -/
theorem posWitnessQ_isLipUscAt :
    IsLipUscAt posWitnessQ 0 ∧ exactLipUscBound posWitnessQ 0 = 1 := by
  have h1 : IsLipUscAtWith posWitnessQ 0 1 := by
    refine ⟨zero_lt_one, 1, zero_lt_one, fun p _ y hy ↦ ?_⟩
    rw [one_mul, Real.dist_eq, sub_zero, posWitnessQ_def, mem_cthickening_Ici_iff (abs_nonneg p)]
    linarith [mem_posWitnessQ_iff.1 hy, neg_abs_le p]
  refine ⟨⟨1, h1⟩, le_antisymm ?_ ?_⟩
  · simpa using exactLipUscBound_le_of_isLipUscAtWith h1
  · refine le_sInf ?_
    rintro _ ⟨ℓ, ⟨hℓ, δ, hδ, husc⟩, rfl⟩
    have hp_pos : 0 < min δ 1 := lt_min hδ zero_lt_one
    have hp_mem : -min δ 1 ∈ Metric.closedBall (0 : ℝ) δ := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos hp_pos]
      exact min_le_left _ _
    have hct := husc (-min δ 1) hp_mem (by simp : -min δ 1 ∈ posWitnessQ (-min δ 1))
    rw [posWitnessQ_def, mem_cthickening_Ici_iff (mul_nonneg hℓ.le dist_nonneg),
      zero_sub, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos hp_pos, neg_le_neg_iff]
      at hct
    have hmul : (1 : ℝ) * min δ 1 ≤ ℓ * min δ 1 := by simpa only [one_mul] using hct
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_right hmul hp_pos)

/-- Uniform calmness of `posWitnessA` at `0` with exact bound `0`. -/
theorem posWitnessA_isUnifCalmAt :
    IsUnifCalmAt (fun p x ↦ posWitnessA p x) 0 ∧
      exactUnifCalmBound (fun p x ↦ posWitnessA p x) 0 = 0 := by
  have hwith : ∀ ℓ : ℝ, 0 < ℓ → IsUnifCalmAtWith (fun p x ↦ posWitnessA p x) 0 ℓ := fun ℓ hℓ ↦
    ⟨hℓ, 1, zero_lt_one, fun p _ x ↦ by
      simp only [posWitnessA_apply, dist_self]
      exact mul_nonneg hℓ.le dist_nonneg⟩
  refine ⟨⟨1, hwith 1 zero_lt_one⟩, le_antisymm ?_ bot_le⟩
  exact exactUnifCalmBound_le_of_forall_gt fun γ hγ ↦ hwith γ (ENNReal.ofReal_pos.1 hγ)

/-- Exact computation `tauAQGlobal posWitnessC posWitnessQ posWitnessA 0 = 1`. -/
theorem posWitness_tauAQGlobal_eq :
    tauAQGlobal posWitnessC posWitnessQ posWitnessA 0 = 1 := by
  refine le_antisymm ?_ ?_
  · have hAQ : 0 < meritAQ posWitnessQ posWitnessA 0 (WithLp.toLp 2 ![-1, 0]) := by
      rw [meritAQ_def, posWitnessQ_def]
      refine (isClosed_Ici.notMem_iff_infDist_pos Set.nonempty_Ici).1 ?_
      simp
    have hAQ_val : meritAQ posWitnessQ posWitnessA 0 (WithLp.toLp 2 ![-1, 0]) = 1 := by
      rw [meritAQ_def, posWitnessQ_def]
      refine le_antisymm ?_ ?_
      · exact (Metric.infDist_le_dist_of_mem (Set.mem_Ici.2 le_rfl : (0 : ℝ) ∈ Set.Ici 0)).trans
          (by simp)
      · refine (Metric.le_infDist Set.nonempty_Ici).2 fun w (hw : 0 ≤ w) ↦ ?_
        rw [Real.dist_eq, posWitnessA_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
        exact (by linarith : (1 : ℝ) ≤ w - (-1)).trans (by rw [abs_sub_comm]; exact le_abs_self _)
    have hy : (-ContinuousLinearMap.id ℝ ℝ) ∈ VariationalAnalysis.dualNormalCone
        (Metric.cthickening (meritAQ posWitnessQ posWitnessA 0 (WithLp.toLp 2 ![-1, 0]))
          (posWitnessQ 0))
        (posWitnessA 0 (WithLp.toLp 2 ![-1, 0])) ∩ Metric.sphere 0 1 := by
      rw [hAQ_val, posWitnessQ_def, Set.mem_inter_iff, VariationalAnalysis.mem_dualNormalCone_iff,
        Metric.mem_sphere, dist_zero_right, norm_neg, ContinuousLinearMap.norm_id]
      refine ⟨⟨(mem_cthickening_Ici_iff zero_le_one).2 (by simp), fun y hy ↦ ?_⟩, rfl⟩
      rw [mem_cthickening_Ici_iff zero_le_one] at hy
      simp only [posWitnessA_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero,
        neg_apply, ContinuousLinearMap.id_apply] at hy ⊢
      linarith
    have hC_val : meritC posWitnessC 0 (WithLp.toLp 2 ![-1, 0]) = 0 := by
      rw [meritC_def, Metric.infDist_zero_of_mem (by simp)]
    have hz : EuclideanSpace.proj (1 : Fin 2) ∈ VariationalAnalysis.dualNormalCone
        (Metric.cthickening (meritC posWitnessC 0 (WithLp.toLp 2 ![-1, 0])) (posWitnessC 0))
        (WithLp.toLp 2 ![-1, 0]) ∩ Metric.closedBall 0 1 := by
      rw [hC_val, posWitnessC_def, Set.mem_inter_iff, VariationalAnalysis.mem_dualNormalCone_iff,
        Metric.mem_closedBall, dist_zero_right, mem_cthickening_snd_le_iff le_rfl]
      refine ⟨⟨by simp, fun u hu ↦ ?_⟩, ?_⟩
      · rw [mem_cthickening_snd_le_iff le_rfl] at hu
        simp only [PiLp.proj_apply, PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
        linarith
      · rw [finTwoDual_norm_eq_sqrt]; simp [e0, e1]
    have hsum : ContinuousLinearMap.precomp ℝ (posWitnessA 0) (-ContinuousLinearMap.id ℝ ℝ) +
        EuclideanSpace.proj (1 : Fin 2) = -EuclideanSpace.proj (0 : Fin 2) := by
      ext u; simp [posWitnessA_apply]
    have hnorm1 : ‖ContinuousLinearMap.precomp ℝ (posWitnessA 0) (-ContinuousLinearMap.id ℝ ℝ) +
        EuclideanSpace.proj (1 : Fin 2)‖ₑ = 1 := by
      rw [hsum, ← ofReal_norm, norm_neg, finTwoDual_norm_eq_sqrt]
      simp [e0, e1]
    exact (tauAQGlobal_le_of_mem hAQ hy hz).trans_eq hnorm1
  · rw [le_tauAQGlobal_iff]
    intro x hx yStar hy zStar hz
    have hy1 : yStar 1 = -1 := by
      have hy_cone := (VariationalAnalysis.mem_dualNormalCone_iff.1 hy.1).2
      have hmem1 : posWitnessA 0 x + 1 ∈
          Metric.cthickening (meritAQ posWitnessQ posWitnessA 0 x) (posWitnessQ 0) := by
        rw [posWitnessQ_def, mem_cthickening_Ici_iff meritAQ_nonneg]
        have hx_mem := (VariationalAnalysis.mem_dualNormalCone_iff.1 hy.1).1
        rw [posWitnessQ_def, mem_cthickening_Ici_iff meritAQ_nonneg] at hx_mem
        linarith
      have hy_le := hy_cone (posWitnessA 0 x + 1) hmem1
      rw [add_sub_cancel_left] at hy_le
      have hy_abs : |yStar 1| = 1 := by
        rw [← realDual_norm_eq_abs_one, ← dist_zero_right yStar]
        exact Metric.mem_sphere.1 hy.2
      rw [abs_of_nonpos hy_le] at hy_abs
      linarith
    have hz0 : zStar e0 = 0 := by
      have hz_cone := (VariationalAnalysis.mem_dualNormalCone_iff.1 hz.1).2
      have hx_mem := (VariationalAnalysis.mem_dualNormalCone_iff.1 hz.1).1
      rw [posWitnessC_def, mem_cthickening_snd_le_iff meritC_nonneg] at hx_mem
      have hplus : x + e0 ∈
          Metric.cthickening (meritC posWitnessC 0 x) (posWitnessC 0) := by
        rw [posWitnessC_def, mem_cthickening_snd_le_iff meritC_nonneg]
        simpa [e0] using hx_mem
      have hminus : x - e0 ∈
          Metric.cthickening (meritC posWitnessC 0 x) (posWitnessC 0) := by
        rw [posWitnessC_def, mem_cthickening_snd_le_iff meritC_nonneg]
        simpa [e0] using hx_mem
      have h1 := hz_cone (x + e0) hplus
      have h2 := hz_cone (x - e0) hminus
      rw [add_sub_cancel_left] at h1
      rw [sub_sub_cancel_left, map_neg] at h2
      linarith
    have heval : (ContinuousLinearMap.precomp ℝ (posWitnessA 0) yStar + zStar) e0 = -1 := by
      change yStar (posWitnessA 0 e0) + zStar e0 = -1
      have hAe0 : posWitnessA 0 e0 = 1 := by simp [e0]
      rw [hAe0, hy1, hz0, add_zero]
    have hnorm : (1 : ℝ) ≤ ‖ContinuousLinearMap.precomp ℝ (posWitnessA 0) yStar + zStar‖ := by
      calc (1 : ℝ) = ‖(-1 : ℝ)‖ := by norm_num
        _ = ‖(ContinuousLinearMap.precomp ℝ (posWitnessA 0) yStar + zStar) e0‖ := by rw [heval]
        _ ≤ ‖ContinuousLinearMap.precomp ℝ (posWitnessA 0) yStar + zStar‖ * ‖e0‖ :=
          ContinuousLinearMap.le_opNorm _ e0
        _ = ‖ContinuousLinearMap.precomp ℝ (posWitnessA 0) yStar + zStar‖ := by
          rw [norm_e0, mul_one]
    rw [← ENNReal.ofReal_one, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hnorm

/-- Exact computation `tauCGlobal posWitnessC posWitnessQ posWitnessA 0 = ENNReal.ofReal
(1 / Real.sqrt 2)`. -/
theorem posWitness_tauCGlobal_eq :
    tauCGlobal posWitnessC posWitnessQ posWitnessA 0 = ENNReal.ofReal (1 / Real.sqrt 2) := by
  refine le_antisymm ?_ ?_
  · let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
    have hxAQ : meritAQ posWitnessQ posWitnessA 0 x = 0 := by
      rw [meritAQ_def, Metric.infDist_zero_of_mem]
      simp [x, posWitnessQ_def]
    have hxC_val : meritC posWitnessC 0 x = 1 := by
      rw [meritC_def, posWitnessC_def]
      refine le_antisymm ?_ ?_
      · exact (Metric.infDist_le_dist_of_mem (by simp : WithLp.toLp 2 ![-1, 0] ∈
          {u : EuclideanSpace ℝ (Fin 2) | u 1 ≤ 0})).trans_eq
          (by rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [x])
      · refine (Metric.le_infDist ⟨0, by simp⟩).2 fun w (hw : w 1 ≤ 0) ↦ ?_
        have h1 : |x 1 - w 1| ≤ dist x w := by
          rw [dist_eq_norm, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (x - w) 1
        have hx1 : x 1 = 1 := by simp [x]
        exact (by linarith : (1 : ℝ) ≤ x 1 - w 1).trans ((le_abs_self _).trans h1)
    have hxC : 0 < meritC posWitnessC 0 x := by rw [hxC_val]; exact zero_lt_one
    let yStar : StrongDual ℝ ℝ := (-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    have hy : yStar ∈ VariationalAnalysis.dualNormalCone (posWitnessQ 0) (posWitnessA 0 x) ∩
        Metric.closedBall 0 1 := by
      rw [posWitnessQ_def, Set.mem_inter_iff, VariationalAnalysis.mem_dualNormalCone_iff,
        Metric.mem_closedBall, dist_zero_right]
      have hAx : posWitnessA 0 x = 0 := by simp [x]
      refine ⟨⟨by simp [hAx], fun y hy ↦ ?_⟩, ?_⟩
      · simp only [yStar, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hAx, sub_zero]
        nlinarith [Set.mem_Ici.1 hy]
      · rw [realDual_norm_eq_abs_one]
        simp only [yStar, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
        norm_num
    let zStar : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (1 : Fin 2)
    have hz : zStar ∈ VariationalAnalysis.dualNormalCone
        (Metric.cthickening (meritC posWitnessC 0 x) (posWitnessC 0)) x ∩ Metric.sphere 0 1 := by
      rw [hxC_val, posWitnessC_def, Set.mem_inter_iff, VariationalAnalysis.mem_dualNormalCone_iff,
        Metric.mem_sphere, dist_zero_right, mem_cthickening_snd_le_iff zero_le_one]
      refine ⟨⟨by simp [x], fun u hu ↦ ?_⟩, ?_⟩
      · rw [mem_cthickening_snd_le_iff zero_le_one] at hu
        simp only [zStar, PiLp.proj_apply, PiLp.sub_apply]
        have hx1 : x 1 = 1 := by simp [x]
        linarith
      · rw [finTwoDual_norm_eq_sqrt]; simp [zStar, e0, e1]
    have hnorm : ‖ContinuousLinearMap.precomp ℝ (posWitnessA 0) yStar + zStar‖ₑ =
        ENNReal.ofReal (1 / Real.sqrt 2) := by
      rw [← ofReal_norm, finTwoDual_norm_eq_sqrt]
      congr 1
      have h0 : (ContinuousLinearMap.precomp ℝ (posWitnessA 0) yStar + zStar) e0 = -1 / 2 := by
        change yStar (posWitnessA 0 e0) + zStar e0 = -1 / 2
        have hAe0 : posWitnessA 0 e0 = 1 := by simp [e0]
        have hz0 : zStar e0 = 0 := by simp [zStar, e0]
        rw [hAe0, hz0]
        simp [yStar]
      have h1 : (ContinuousLinearMap.precomp ℝ (posWitnessA 0) yStar + zStar) e1 = 1 / 2 := by
        change yStar (posWitnessA 0 e1) + zStar e1 = 1 / 2
        have hAe1 : posWitnessA 0 e1 = 1 := by simp [e1]
        have hz1 : zStar e1 = 1 := by simp [zStar, e1]
        rw [hAe1, hz1]
        simp [yStar]; norm_num
      rw [h0, h1, show (-1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2 = (1 / Real.sqrt 2) ^ 2 by
          rw [div_pow (1 : ℝ) (Real.sqrt 2), Real.sq_sqrt zero_le_two]; norm_num,
        Real.sqrt_sq (by positivity)]
    exact (tauCGlobal_le_of_mem hxAQ hxC hy hz).trans_eq hnorm
  · rw [le_tauCGlobal_iff]
    intro x hxAQ hxC yStar hy zStar hz
    have hy_nonpos : yStar 1 ≤ 0 := by
      have hy_cone := (VariationalAnalysis.mem_dualNormalCone_iff.1 hy.1).2
      have hx_mem := (VariationalAnalysis.mem_dualNormalCone_iff.1 hy.1).1
      have hmem1 : posWitnessA 0 x + 1 ∈ posWitnessQ 0 := by
        rw [posWitnessQ_def, Set.mem_Ici] at hx_mem ⊢
        linarith
      have h1 := hy_cone (posWitnessA 0 x + 1) hmem1
      rwa [add_sub_cancel_left] at h1
    have hz_cone := (VariationalAnalysis.mem_dualNormalCone_iff.1 hz.1).2
    have hx_mem := (VariationalAnalysis.mem_dualNormalCone_iff.1 hz.1).1
    rw [posWitnessC_def, mem_cthickening_snd_le_iff meritC_nonneg] at hx_mem
    have hz0 : zStar e0 = 0 := by
      have hplus : x + e0 ∈
          Metric.cthickening (meritC posWitnessC 0 x) (posWitnessC 0) := by
        rw [posWitnessC_def, mem_cthickening_snd_le_iff meritC_nonneg]
        simpa [e0] using hx_mem
      have hminus : x - e0 ∈
          Metric.cthickening (meritC posWitnessC 0 x) (posWitnessC 0) := by
        rw [posWitnessC_def, mem_cthickening_snd_le_iff meritC_nonneg]
        simpa [e0] using hx_mem
      have h1 := hz_cone (x + e0) hplus
      have h2 := hz_cone (x - e0) hminus
      rw [add_sub_cancel_left] at h1
      rw [sub_sub_cancel_left, map_neg] at h2
      linarith
    have hz1 : zStar e1 = 1 := by
      have hminus : x - e1 ∈
          Metric.cthickening (meritC posWitnessC 0 x) (posWitnessC 0) := by
        rw [posWitnessC_def, mem_cthickening_snd_le_iff meritC_nonneg]
        simp only [PiLp.sub_apply]
        have he11 : e1 1 = 1 := by simp [e1]
        linarith
      have h2 := hz_cone (x - e1) hminus
      rw [sub_sub_cancel_left, map_neg] at h2
      have hz_norm : ‖zStar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz.2
      rw [finTwoDual_norm_eq_sqrt, hz0, zero_pow two_ne_zero, zero_add,
        Real.sqrt_sq_eq_abs] at hz_norm
      rw [abs_of_nonneg (by linarith)] at hz_norm
      exact hz_norm
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have hw_norm : ‖w‖ = Real.sqrt 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [w]; norm_num
    have hw_eval : (ContinuousLinearMap.precomp ℝ (posWitnessA 0) yStar + zStar) w = -1 := by
      have hAw : posWitnessA 0 w = 0 := by simp [w]
      have hzw : zStar w = -1 := by
        rw [finTwoDual_apply, hz0, hz1]
        simp [w]
      simp [hAw, hzw]
    have hnorm : 1 / Real.sqrt 2 ≤
        ‖ContinuousLinearMap.precomp ℝ (posWitnessA 0) yStar + zStar‖ := by
      have hle := (ContinuousLinearMap.precomp ℝ (posWitnessA 0) yStar + zStar).le_opNorm w
      rw [hw_eval, hw_norm, norm_neg, norm_one] at hle
      exact (div_le_iff₀ (Real.sqrt_pos.2 zero_lt_two)).2 hle
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hnorm

/-- Exact value of the combined GDRC modulus for the positive witness at `p₀ = 0`:
`gdrcModulus posWitnessC posWitnessQ posWitnessA 0 = ENNReal.ofReal (1 / Real.sqrt 2)`. -/
theorem posWitness_gdrcModulus_eq :
    gdrcModulus posWitnessC posWitnessQ posWitnessA 0 = ENNReal.ofReal (1 / Real.sqrt 2) := by
  rw [gdrcModulus_def, posWitness_tauAQGlobal_eq, posWitness_tauCGlobal_eq]
  have hle : ENNReal.ofReal (1 / Real.sqrt 2) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_one (Real.sqrt_pos.2 zero_lt_two)]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact min_eq_right hle

/-- Positivity of the GDRC modulus for the positive witness at `p₀ = 0`. -/
theorem posWitness_isGloballyDualRegularAt :
    IsGloballyDualRegularAt posWitnessC posWitnessQ posWitnessA 0 := by
  rw [isGloballyDualRegularAt_iff, posWitness_gdrcModulus_eq, ENNReal.ofReal_pos]
  positivity

/-- Application of the Lipschitz upper semicontinuity theorem to the positive witness on
`EuclideanSpace ℝ (Fin 2)`, explicitly verifying joint hypothesis satisfiability and the bound
`exactLipUscBound ≤ ENNReal.ofReal (2 * Real.sqrt 2)`. -/
theorem posWitness_solMap_isLipUscAt_and_bound :
    IsLipUscAt (solMap posWitnessC posWitnessQ posWitnessA) 0 ∧
      exactLipUscBound (solMap posWitnessC posWitnessQ posWitnessA) 0 ≤
        ENNReal.ofReal (2 * Real.sqrt 2) := by
  have ha1 := posWitness_a1
  have hres := solMap_isLipUscAt_of_gdrc ha1.1 ha1.2 posWitness_mem_graph
    posWitnessC_isLipUscAt.1 posWitnessQ_isLipUscAt.1 posWitnessA_isUnifCalmAt.1
    posWitness_isGloballyDualRegularAt
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  rw [posWitnessC_isLipUscAt.2, posWitnessA_isUnifCalmAt.2, posWitnessQ_isLipUscAt.2,
    posWitness_gdrcModulus_eq, add_zero, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one zero_le_one,
    ← ENNReal.ofReal_div_of_pos (div_pos zero_lt_one (Real.sqrt_pos.2 zero_lt_two))]
  congr 1
  field_simp
  norm_num

/-- Direct computation of the exact Lipschitz upper semicontinuity bound `1` for the positive
witness solution map at `0`. -/
theorem posWitness_solMap_exactLipUscBound_eq :
    exactLipUscBound (solMap posWitnessC posWitnessQ posWitnessA) 0 = 1 := by
  have h1 : IsLipUscAtWith (solMap posWitnessC posWitnessQ posWitnessA) 0 1 := by
    refine ⟨zero_lt_one, 1, zero_lt_one, fun p _ x hx ↦ ?_⟩
    rw [mem_solMap_iff, mem_posWitnessC_iff, mem_posWitnessQ_iff, posWitnessA_apply] at hx
    have hne : (solMap posWitnessC posWitnessQ posWitnessA 0).Nonempty := ⟨0, by simp⟩
    rw [one_mul, Real.dist_eq, sub_zero,
      TauCeti.mem_cthickening_iff_infDist_le hne (abs_nonneg p)]
    by_cases hp : 0 ≤ p
    · by_cases hx1 : x 1 ≤ 0
      · have hx0 : x ∈ solMap posWitnessC posWitnessQ posWitnessA 0 := by
          simp only [mem_solMap_iff, mem_posWitnessC_iff, mem_posWitnessQ_iff, posWitnessA_apply]
          exact ⟨hx1, by linarith⟩
        rw [Metric.infDist_zero_of_mem hx0]
        exact abs_nonneg p
      · push Not at hx1
        let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, 0]
        have hu : u ∈ solMap posWitnessC posWitnessQ posWitnessA 0 := by
          simp only [u, mem_solMap_iff, mem_posWitnessC_iff, mem_posWitnessQ_iff, posWitnessA_apply]
          exact ⟨by simp, by simp; linarith⟩
        refine (Metric.infDist_le_dist_of_mem hu).trans ?_
        have hd : dist x u = |x 1| := by
          rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp [u, Real.sqrt_sq_eq_abs]
        rw [hd, abs_of_pos hx1, abs_of_nonneg hp]
        exact hx.1
    · push Not at hp
      by_cases hsum : 0 ≤ x 0 + x 1
      · have hx0 : x ∈ solMap posWitnessC posWitnessQ posWitnessA 0 := by
          simp only [mem_solMap_iff, mem_posWitnessC_iff, mem_posWitnessQ_iff, posWitnessA_apply]
          exact ⟨hx.1.trans hp.le, hsum⟩
        rw [Metric.infDist_zero_of_mem hx0]
        exact abs_nonneg p
      · push Not at hsum
        let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-x 1, x 1]
        have hu : u ∈ solMap posWitnessC posWitnessQ posWitnessA 0 := by
          simp only [u, mem_solMap_iff, mem_posWitnessC_iff, mem_posWitnessQ_iff, posWitnessA_apply]
          exact ⟨by simp; linarith, by simp⟩
        refine (Metric.infDist_le_dist_of_mem hu).trans ?_
        have hd : dist x u = |x 0 + x 1| := by
          rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp [u, sub_neg_eq_add, Real.sqrt_sq_eq_abs]
        rw [hd, abs_of_neg hsum, abs_of_neg hp]
        linarith
  refine le_antisymm ?_ ?_
  · simpa using exactLipUscBound_le_of_isLipUscAtWith h1
  · refine le_sInf ?_
    rintro _ ⟨ℓ, ⟨hℓ, δ, hδ, husc⟩, rfl⟩
    have hp_pos : 0 < min δ 1 := lt_min hδ zero_lt_one
    have hp_mem : min δ 1 ∈ Metric.closedBall (0 : ℝ) δ := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos hp_pos]
      exact min_le_left _ _
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, min δ 1]
    have hx_mem : x ∈ solMap posWitnessC posWitnessQ posWitnessA (min δ 1) := by
      simp [x]
    have hct := husc (min δ 1) hp_mem hx_mem
    have hne : (solMap posWitnessC posWitnessQ posWitnessA 0).Nonempty := ⟨0, by simp⟩
    rw [TauCeti.mem_cthickening_iff_infDist_le hne (mul_nonneg hℓ.le dist_nonneg)] at hct
    have hinf : min δ 1 ≤ Metric.infDist x (solMap posWitnessC posWitnessQ posWitnessA 0) := by
      refine (Metric.le_infDist hne).2 fun u hu ↦ ?_
      rw [mem_solMap_iff, mem_posWitnessC_iff] at hu
      have h1 : |x 1 - u 1| ≤ dist x u := by
        rw [dist_eq_norm, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (x - u) 1
      have hx1 : x 1 = min δ 1 := by simp [x]
      exact (by linarith [hu] : min δ 1 ≤ x 1 - u 1).trans ((le_abs_self _).trans h1)
    have hle : min δ 1 ≤ ℓ * min δ 1 := by
      have h := hinf.trans hct
      simpa [dist_zero_right, Real.norm_eq_abs, abs_of_pos hp_pos] using h
    have hmul : (1 : ℝ) * min δ 1 ≤ ℓ * min δ 1 := by simpa only [one_mul] using hle
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_right hmul hp_pos)

/-! #### Negative sharpness witness -/

/-- Domain constraint multifunction for the negative sharpness witness: closed unit disk centered
at `(p, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def negWitnessC (p : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (WithLp.toLp 2 ![p, 1]) 1

/-- Definitional unfolding of `negWitnessC`. -/
theorem negWitnessC_def (p : ℝ) :
    negWitnessC p = Metric.closedBall (WithLp.toLp 2 ![p, 1]) 1 := rfl

/-- Target constraint multifunction for the negative sharpness witness: `Set.Iic p`. -/
def negWitnessQ (p : ℝ) : Set ℝ := Set.Iic p

/-- Definitional unfolding of `negWitnessQ`. -/
theorem negWitnessQ_def (p : ℝ) : negWitnessQ p = Set.Iic p := rfl

/-- Bounded linear operator family `x ↦ x 1` for the negative sharpness witness on
`EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ`. -/
def negWitnessA (_ : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)

/-- Definitional unfolding of `negWitnessA`. -/
theorem negWitnessA_def (p : ℝ) : negWitnessA p = EuclideanSpace.proj (1 : Fin 2) := rfl

/-- Pointwise evaluation of `negWitnessA`. -/
@[simp, grind =]
theorem negWitnessA_apply (p : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : negWitnessA p x = x 1 := rfl

/-- Standing convexity, closedness, and nonemptiness assumptions for the negative witness. -/
theorem negWitness_a1 :
    (∀ p : ℝ, (negWitnessC p).Nonempty ∧ IsClosed (negWitnessC p) ∧ Convex ℝ (negWitnessC p)) ∧
    (∀ p : ℝ, (negWitnessQ p).Nonempty ∧ IsClosed (negWitnessQ p) ∧ Convex ℝ (negWitnessQ p)) := by
  refine ⟨fun p ↦ ⟨Metric.nonempty_closedBall.2 zero_le_one, Metric.isClosed_closedBall,
      convex_closedBall _ _⟩,
    fun p ↦ ⟨Set.nonempty_Iic, isClosed_Iic, convex_Iic p⟩⟩

/-- The origin belongs to the graph of the negative witness solution map at `p₀ = 0`. -/
theorem negWitness_mem_graph :
    (0, (0 : EuclideanSpace ℝ (Fin 2))) ∈
      SetValuedMap.graph (solMap negWitnessC negWitnessQ negWitnessA) := by
  rw [SetValuedMap.mem_graph_iff, mem_solMap_iff, negWitnessC_def, negWitnessQ_def,
    Metric.mem_closedBall, dist_zero_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp

/-- Lipschitz upper semicontinuity of `negWitnessC` at `0`. -/
theorem negWitnessC_isLipUscAt : IsLipUscAt negWitnessC 0 := by
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun p _ x hx ↦ ?_⟩
  rw [one_mul, Real.dist_eq, sub_zero, negWitnessC_def,
    TauCeti.mem_cthickening_iff_infDist_le (Metric.nonempty_closedBall.2 zero_le_one)
      (abs_nonneg p)]
  let x' : EuclideanSpace ℝ (Fin 2) := x - WithLp.toLp 2 ![p, 0]
  have hx' : x' ∈ Metric.closedBall (WithLp.toLp 2 ![0, 1]) 1 := by
    rw [negWitnessC_def, Metric.mem_closedBall, dist_eq_norm] at hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine le_trans (le_of_eq (congrArg norm ?_)) hx
    ext i; fin_cases i <;> simp [x', sub_eq_add_neg, add_assoc]
  refine (Metric.infDist_le_dist_of_mem hx').trans_eq ?_
  rw [dist_eq_norm, show x - x' = WithLp.toLp 2 ![p, 0] by simp [x'],
    EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.sqrt_sq_eq_abs]

/-- Lipschitz upper semicontinuity of `negWitnessQ` at `0`. -/
theorem negWitnessQ_isLipUscAt : IsLipUscAt negWitnessQ 0 := by
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun p _ y hy ↦ ?_⟩
  rw [one_mul, Real.dist_eq, sub_zero, negWitnessQ_def,
    TauCeti.mem_cthickening_iff_infDist_le Set.nonempty_Iic (abs_nonneg p)]
  have hmem : min y 0 ∈ Set.Iic (0 : ℝ) := min_le_right y 0
  refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
  rw [Real.dist_eq, abs_le]
  have hyp : y ≤ p := hy
  constructor <;> rcases le_total y 0 with h | h <;> simp [h] <;>
    linarith [le_abs_self p, neg_abs_le p]

/-- Uniform calmness of `negWitnessA` at `0`. -/
theorem negWitnessA_isUnifCalmAt : IsUnifCalmAt (fun p x ↦ negWitnessA p x) 0 :=
  ⟨1, zero_lt_one, 1, zero_lt_one, fun p _ x ↦ by
    simp only [negWitnessA_apply, dist_self]
    exact mul_nonneg zero_le_one dist_nonneg⟩

/-- Exact characterization `solMap negWitnessC negWitnessQ negWitnessA 0 = {0}`. -/
theorem negWitness_solMap_zero_eq :
    solMap negWitnessC negWitnessQ negWitnessA 0 = {0} := by
  ext x
  rw [mem_solMap_iff, negWitnessC_def, negWitnessQ_def, negWitnessA_apply,
    Metric.mem_closedBall, dist_eq_norm, Set.mem_singleton_iff, Set.mem_Iic]
  constructor
  · rintro ⟨hxC, hxQ⟩
    have hsq : ‖x - WithLp.toLp 2 ![(0 : ℝ), 1]‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (x - WithLp.toLp 2 ![(0 : ℝ), 1])]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
      Real.norm_eq_abs, sq_abs] at hsq
    have h1_ge : 1 ≤ (x 1 - 1) ^ 2 := by nlinarith
    have hx0 : x 0 = 0 := sq_eq_zero_iff.1 (by linarith [sq_nonneg (x 0)])
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    ext i; fin_cases i <;> simp [hx0, hx1]
  · rintro rfl
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- Failure of Lipschitz upper semicontinuity of `solMap negWitnessC negWitnessQ negWitnessA`
at `0`. -/
theorem negWitness_not_isLipUscAt :
    ¬ IsLipUscAt (solMap negWitnessC negWitnessQ negWitnessA) 0 := by
  rintro ⟨ℓ, hℓ, δ, hδ, husc⟩
  set p : ℝ := min (min δ 1) (1 / (4 * ℓ ^ 2))
  have hp_pos : 0 < p := lt_min (lt_min hδ zero_lt_one) (by positivity)
  have hp_le1 : p ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hp_mem : p ∈ Metric.closedBall (0 : ℝ) δ := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos hp_pos]
    exact (min_le_left _ _).trans (min_le_left _ _)
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p + Real.sqrt p, p]
  have hx_C : x ∈ negWitnessC p := by
    rw [negWitnessC_def, Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖x - WithLp.toLp 2 ![p, 1]‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [x, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        add_sub_cancel_left, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hp_pos.le]
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using hsq)
  have hx_sol : x ∈ solMap negWitnessC negWitnessQ negWitnessA p :=
    ⟨hx_C, by simp [x, negWitnessQ_def]⟩
  have hct := husc p hp_mem hx_sol
  rw [negWitness_solMap_zero_eq, Metric.cthickening_singleton _ (mul_nonneg hℓ.le dist_nonneg),
    Metric.mem_closedBall, dist_zero_right, dist_zero_right, Real.norm_eq_abs,
    abs_of_pos hp_pos] at hct
  have hx_ge : Real.sqrt p < ‖x‖ := by
    have h0 : |x 0| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x 0
    have hx0 : x 0 = p + Real.sqrt p := by simp [x]
    rw [hx0, abs_of_pos (by positivity)] at h0
    linarith
  exact (real_mul_lt_sqrt_witness hℓ hp_pos (min_le_right _ _)).not_ge (hx_ge.le.trans hct)

/-- Direct proof that `tauCGlobal negWitnessC negWitnessQ negWitnessA 0 = 0`, showing why
`(GDRC)` fails on the negative sharpness witness. -/
theorem negWitness_tauCGlobal_eq_zero :
    tauCGlobal negWitnessC negWitnessQ negWitnessA 0 = 0 := by
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  set t : ℝ := min (1 / 2) ((ε : ℝ) / 3)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]
  set R : ℝ := Real.sqrt (t ^ 2 + 1)
  have hR_gt : 1 < R := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith [sq_pos_of_pos ht_pos])
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt
  have hxc_norm : ‖x - c₀‖ = R := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [x, c₀, R]
  have hxAQ : meritAQ negWitnessQ negWitnessA 0 x = 0 := by
    rw [meritAQ_def, Metric.infDist_zero_of_mem]
    simp [x, negWitnessQ_def]
  have hxC_val : meritC negWitnessC 0 x = R - 1 := by
    rw [meritC_def, negWitnessC_def]
    refine le_antisymm ?_ ?_
    · let y : EuclideanSpace ℝ (Fin 2) := c₀ + R⁻¹ • (x - c₀)
      have hy_mem : y ∈ Metric.closedBall c₀ 1 := by
        rw [Metric.mem_closedBall, dist_eq_norm,
          show y - c₀ = R⁻¹ • (x - c₀) by simp only [y]; abel,
          norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR_pos.le), hxc_norm,
          inv_mul_cancel₀ hR_pos.ne']
      refine (Metric.infDist_le_dist_of_mem hy_mem).trans_eq ?_
      rw [dist_eq_norm, show x - y = (1 - R⁻¹) • (x - c₀) by
          simp only [y, sub_smul, one_smul]; abel,
        norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (inv_le_one_of_one_le₀ hR_gt.le)), hxc_norm,
        sub_mul, one_mul, inv_mul_cancel₀ hR_pos.ne']
    · refine (Metric.le_infDist (Metric.nonempty_closedBall.2 zero_le_one)).2 fun w hw ↦ ?_
      rw [Metric.mem_closedBall] at hw
      have htri := dist_triangle x w c₀
      rw [dist_eq_norm, hxc_norm] at htri
      linarith
  have hxC : 0 < meritC negWitnessC 0 x := by rw [hxC_val]; linarith
  let yStar : StrongDual ℝ ℝ := ContinuousLinearMap.id ℝ ℝ
  have hy : yStar ∈ VariationalAnalysis.dualNormalCone (negWitnessQ 0) (negWitnessA 0 x) ∩
      Metric.closedBall 0 1 := by
    rw [negWitnessQ_def, Set.mem_inter_iff, VariationalAnalysis.mem_dualNormalCone_iff,
      Metric.mem_closedBall, dist_zero_right, ContinuousLinearMap.norm_id]
    refine ⟨⟨by simp [x], fun y hy ↦ ?_⟩, le_rfl⟩
    simp only [yStar, ContinuousLinearMap.id_apply, negWitnessA_apply]
    have hx1 : x 1 = 0 := by simp [x]
    rw [hx1, sub_zero]
    exact Set.mem_Iic.1 hy
  let zStar : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (R⁻¹ • (x - c₀))
  have hz : zStar ∈ VariationalAnalysis.dualNormalCone
      (Metric.cthickening (meritC negWitnessC 0 x) (negWitnessC 0)) x ∩ Metric.sphere 0 1 := by
    rw [Set.mem_inter_iff, VariationalAnalysis.mem_dualNormalCone_iff,
      Metric.mem_sphere, dist_zero_right]
    refine ⟨⟨self_mem_cthickening_infDist (Metric.nonempty_closedBall.2 zero_le_one) x,
        fun u hu ↦ ?_⟩, ?_⟩
    · have hu_dist : Metric.infDist u (negWitnessC 0) ≤ R - 1 := by
        rw [← hxC_val, ← meritC_def]
        exact (TauCeti.mem_cthickening_iff_infDist_le (Metric.nonempty_closedBall.2 zero_le_one)
          meritC_nonneg).1 hu
      have hu_ball : ‖u - c₀‖ ≤ R := by
        refine le_of_forall_pos_le_add fun η hη ↦ ?_
        have hne : (negWitnessC 0).Nonempty :=
          Metric.nonempty_closedBall.2 (zero_le_one : (0 : ℝ) ≤ 1)
        obtain ⟨w, hw, huw⟩ :=
          (Metric.infDist_lt_iff hne).1 (hu_dist.trans_lt (lt_add_of_pos_right _ hη))
        rw [negWitnessC_def, Metric.mem_closedBall] at hw
        have htri := dist_triangle u w c₀
        rw [dist_eq_norm] at htri
        linarith
      have hinner : ⟪x - c₀, u - x⟫_ℝ ≤ 0 := by
        have hsplit : ⟪x - c₀, u - x⟫_ℝ = ⟪x - c₀, u - c₀⟫_ℝ - ⟪x - c₀, x - c₀⟫_ℝ := by
          rw [← inner_sub_right, show (u - c₀) - (x - c₀) = u - x by abel]
        have hcs : ⟪x - c₀, u - c₀⟫_ℝ ≤ R * R :=
          (real_inner_le_norm (x - c₀) (u - c₀)).trans (by rw [hxc_norm]; gcongr)
        have hself : ⟪x - c₀, x - c₀⟫_ℝ = R ^ 2 := by
          rw [real_inner_self_eq_norm_sq, hxc_norm]
        linarith [show R ^ 2 = R * R by ring]
      simp only [zStar, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hR_pos.le) hinner
    · simp only [zStar, LinearIsometryEquiv.norm_map, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hR_pos.le), hxc_norm, inv_mul_cancel₀ hR_pos.ne']
  have hR_sub : R - 1 ≤ t ^ 2 / 2 := by
    have hsq : R ^ 2 ≤ (1 + t ^ 2 / 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; ring_nf; linarith [sq_nonneg (t ^ 2)]
    linarith [(sq_le_sq₀ (zero_le_one.trans hR_gt.le) (by positivity)).1 hsq]
  have hnorm_le : ‖ContinuousLinearMap.precomp ℝ (negWitnessA 0) yStar + zStar‖ ≤ 2 * t := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    have hz_eval : zStar u = (t / R) * u 0 - (1 / R) * u 1 := by
      simp only [zStar, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      have hx0 : x 0 = t := by simp [x]
      have hx1 : x 1 = 0 := by simp [x]
      have hc0 : c₀ 0 = 0 := by simp [c₀]
      have hc1 : c₀ 1 = 1 := by simp [c₀]
      rw [hx0, hx1, hc0, hc1]
      ring
    have hf_eval : (ContinuousLinearMap.precomp ℝ (negWitnessA 0) yStar + zStar) u =
        (t / R) * u 0 + (1 - 1 / R) * u 1 := by
      change yStar (negWitnessA 0 u) + zStar u = _
      simp only [negWitnessA_apply, yStar, ContinuousLinearMap.id_apply, hz_eval]
      ring
    rw [hf_eval, Real.norm_eq_abs]
    have hu0 : |u 0| ≤ ‖u‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le u 0
    have hu1 : |u 1| ≤ ‖u‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le u 1
    have h1 : |t / R| ≤ t := by
      rw [abs_of_nonneg (div_nonneg ht_pos.le hR_pos.le)]
      exact div_le_self ht_pos.le hR_gt.le
    have h2 : |1 - 1 / R| ≤ t := by
      have hnonneg : 0 ≤ 1 - 1 / R := sub_nonneg.2 (div_le_one_of_le₀ hR_gt.le hR_pos.le)
      rw [abs_of_nonneg hnonneg, show 1 - 1 / R = (R - 1) / R by field_simp [hR_pos.ne']]
      have hdiv : (R - 1) / R ≤ t ^ 2 / 2 :=
        (div_le_self (by linarith) hR_gt.le).trans hR_sub
      have ht_sq : t ^ 2 / 2 ≤ t := by nlinarith
      exact hdiv.trans ht_sq
    calc |(t / R) * u 0 + (1 - 1 / R) * u 1|
        ≤ |(t / R) * u 0| + |(1 - 1 / R) * u 1| := abs_add_le _ _
      _ = |t / R| * |u 0| + |1 - 1 / R| * |u 1| := by rw [abs_mul, abs_mul]
      _ ≤ t * ‖u‖ + t * ‖u‖ := add_le_add (mul_le_mul h1 hu0 (abs_nonneg _) ht_pos.le)
          (mul_le_mul h2 hu1 (abs_nonneg _) ht_pos.le)
      _ = (2 * t) * ‖u‖ := by ring
  have h2t_le : 2 * t ≤ (ε : ℝ) := by
    have ht_le : t ≤ (ε : ℝ) / 3 := min_le_right _ _
    linarith [NNReal.coe_pos.2 hε]
  exact (tauCGlobal_le_of_mem hxAQ hxC hy hz).trans (by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hnorm_le.trans h2t_le))

/-- Failure of `(GDRC)` at `0` on the negative sharpness witness. -/
theorem negWitness_not_isGloballyDualRegularAt :
    ¬ IsGloballyDualRegularAt negWitnessC negWitnessQ negWitnessA 0 := by
  rw [isGloballyDualRegularAt_iff, gdrcModulus_def, negWitness_tauCGlobal_eq_zero, min_zero]
  exact lt_irrefl 0

/-- Sharpness summary: on `P = ℝ`, `X = EuclideanSpace ℝ (Fin 2)`, `Y = ℝ`, there exists an
SFP family satisfying `(a₀)–(a₂)`, `(0, 0) ∈ SetValuedMap.graph (solMap C Q A)`,
`IsLipUscAt C 0`, `IsLipUscAt Q 0`, and `IsUnifCalmAt A 0`, where `(GDRC)` fails and
`solMap C Q A` fails `IsLipUscAt` at `0`. -/
theorem exists_isLipUscAt_not_gdrc_not_solMap_isLipUscAt :
    ∃ (C : ℝ → Set (EuclideanSpace ℝ (Fin 2))) (Q : ℝ → Set ℝ)
      (A : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
      (∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p)) ∧
      (∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p)) ∧
      ((0, (0 : EuclideanSpace ℝ (Fin 2))) ∈ SetValuedMap.graph (solMap C Q A)) ∧
      IsLipUscAt C 0 ∧ IsLipUscAt Q 0 ∧ IsUnifCalmAt (fun p x ↦ A p x) 0 ∧
      ¬ IsGloballyDualRegularAt C Q A 0 ∧ ¬ IsLipUscAt (solMap C Q A) 0 :=
  ⟨negWitnessC, negWitnessQ, negWitnessA, negWitness_a1.1, negWitness_a1.2,
    negWitness_mem_graph, negWitnessC_isLipUscAt, negWitnessQ_isLipUscAt,
    negWitnessA_isUnifCalmAt, negWitness_not_isGloballyDualRegularAt,
    negWitness_not_isLipUscAt⟩

end Witnesses

end Papers.arxiv_2603_29703
end
