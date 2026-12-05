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

public import PaperLib.Optimization.VariationalAnalysis.ConvexErrorBound
public import Papers.arxiv_2603_29703.ConvexTools
public import Papers.arxiv_2603_29703.Preliminaries

import Mathlib.Analysis.Convex.Basic
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Dual Regularity Condition, Local Solvability, Error Bounds, and Subtransversality

Formalization of Section 3.1 of Amos Uderzo, "On Lipschitzian properties of multifunctions
defined implicitly by 'split' feasibility problems" (`arXiv:2603.29703`), in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Dual Regularity Condition (DRC)**: `tauAQ`, `tauC`, `drcModulus`, `IsDualRegularAtWith`,
   `IsDualRegularAt`, and the slope comparison `drcModulus_le_partialSlopeModulus`.
2. **Local solvability and error bound**: `solMap_errorBound_of_drc`,
   `solMap_infDist_errorBound_of_drc`, and `solMap_errorBound_of_isDualRegularAt`.
3. **Sequential approximation corollary (repaired) and counterexample**:
   `exists_tendsto_solMap_tail_of_drc` and `exists_counterexample_corollary_3_1_1`.
4. **Hilbert-space specialization**: `tauAQHilbert`, `tauCHilbert`, `tauAQ_eq_tauAQHilbert`,
   and `tauC_eq_tauCHilbert`.
5. **1D examples**: `ex31_nonexistence`, `ex32_no_errorBound`, and `ex33_drc_errorBound`.
6. **Subtransversality and metric subregularity alternative**: `IsSubregularAt`,
   `isSubregularAt_iff_areSubtransversalAt_graph`, `solMap_errorBound_of_subtransversal`,
   `solMap_infDist_errorBound_of_subtransversal`, and `subtransversal_const_counterexample`.

## Main declarations

- `tauAQ`, `tauC`, `drcModulus`, `IsDualRegularAtWith`, `IsDualRegularAt`,
  `drcModulus_le_partialSlopeModulus`.
- `solMap_errorBound_of_drc`, `solMap_infDist_errorBound_of_drc`,
  `solMap_errorBound_of_isDualRegularAt`.
- `exists_tendsto_solMap_tail_of_drc`, `exists_counterexample_corollary_3_1_1`.
- `tauAQHilbert`, `tauCHilbert`, `tauAQ_eq_tauAQHilbert`, `tauC_eq_tauCHilbert`.
- `ex31_nonexistence`, `ex32_no_errorBound`, `ex33_drc_errorBound`.
- `IsSubregularAt`, `isSubregularAt_iff_areSubtransversalAt_graph`,
  `solMap_errorBound_of_subtransversal`, `solMap_infDist_errorBound_of_subtransversal`,
  `subtransversal_const_counterexample`.

## Source correspondence

Anchored to `Reich80b.tex` (Section 3.1, lines 907–1352):

- DRC moduli & condition (`\eqref{eq:deftauAQ}`, `\eqref{eq:deftauC}`, `(\DRC)`):
  `tauAQ`, `tauC`, `drcModulus`, `IsDualRegularAtWith`, `IsDualRegularAt`,
  `drcModulus_le_partialSlopeModulus`.
- Theorem 3.1: `solMap_errorBound_of_drc`,
  `solMap_infDist_errorBound_of_drc`, `solMap_errorBound_of_isDualRegularAt`.
- Corollary 3.1.1 (lines 1063–1086): `exists_tendsto_solMap_tail_of_drc`,
  `exists_counterexample_corollary_3_1_1`.
- Remark 3.1 (lines 1088–1117): `tauAQHilbert`, `tauCHilbert`,
  `tauAQ_eq_tauAQHilbert`, `tauC_eq_tauCHilbert`.
- Examples 3.1–3.3 (`\label{ex:31}`, lines 1125–1292):
  `ex31_nonexistence`, `ex32_no_errorBound`, `ex33_drc_errorBound`.
- Subtransversality & metric subregularity (lines 1294–1351): `IsSubregularAt`,
  `isSubregularAt_iff_areSubtransversalAt_graph`, `solMap_errorBound_of_subtransversal`,
  `solMap_infDist_errorBound_of_subtransversal`, `subtransversal_const_counterexample`.

## Formalization Notes

- **Corollary 3.1.1** (`Reich80b.tex`, lines 1063–1086, `arXiv:2603.29703`): the proof applies
  the local error bound of Theorem 3.1 to all terms of a sequence `p_n → \bar p`, rather than
  only for sufficiently large indices `n ≥ N`. For early indices outside `B[\bar p; \zeta]`,
  `\Sigma(p_n)` may be empty (`exists_counterexample_corollary_3_1_1`). The repaired conclusion
  guarantees a convergent selection along a tail `n ≥ N` (`exists_tendsto_solMap_tail_of_drc`).
- **Subtransversality error-bound constant** (`Reich80b.tex`, lines 1339–1342,
  `arXiv:2603.29703`): dividing `\alpha\,\mathrm{dist}(x; \Omega_1 \cap \Omega_2) \le
  \max\{\mathrm{dist}(x; \Omega_1), \mathrm{dist}(x; \Omega_2)\}` by `\alpha \in (0, 1)` gives
  the factor `\alpha^{-1}` rather than `\alpha`. Hence the valid error-bound constant is
  `\alpha^{-1}\max\{1, \kappa\}` (`solMap_errorBound_of_subtransversal`), whereas
  `\alpha\max\{1, \kappa\}` can fail (`subtransversal_const_counterexample`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2603_29703

private lemma real_le_of_forall_pos_le_add {a b : ℝ} (h : ∀ ε > 0, a ≤ b + ε) : a ≤ b := by
  by_contra hlt; push Not at hlt; linarith [h ((a - b) / 2) (by linarith)]

private lemma infDist_Ici_real (a x : ℝ) : Metric.infDist x (Set.Ici a) = max (a - x) 0 := by
  rcases le_or_gt a x with hax | hxa
  · rw [Metric.infDist_zero_of_mem hax, max_eq_right (sub_nonpos.mpr hax)]
  · rw [max_eq_left (sub_nonneg.mpr hxa.le)]
    refine le_antisymm ((Metric.infDist_le_dist_of_mem (le_rfl : a ∈ Set.Ici a)).trans_eq ?_)
      ((Metric.le_infDist ⟨a, le_rfl⟩).mpr fun y hy ↦ ?_)
    · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxa), neg_sub]
    · have hay : a ≤ y := hy
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hxa.trans_le hay)), neg_sub]
      linarith

private lemma infDist_Iic_real (a x : ℝ) : Metric.infDist x (Set.Iic a) = max (x - a) 0 := by
  rcases le_or_gt x a with hxa | hax
  · rw [Metric.infDist_zero_of_mem hxa, max_eq_right (sub_nonpos.mpr hxa)]
  · rw [max_eq_left (sub_nonneg.mpr hax.le)]
    refine le_antisymm ((Metric.infDist_le_dist_of_mem (le_rfl : a ∈ Set.Iic a)).trans_eq ?_)
      ((Metric.le_infDist ⟨a, le_rfl⟩).mpr fun y hy ↦ ?_)
    · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hax)]
    · have hya : y ≤ a := hy
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hya.trans_lt hax))]
      linarith

/-! ### Dual Regularity Condition (DRC) quantities and slope comparison -/

section DualRegularityDefs

variable {P X Y : Type*} [MetricSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Dual regularity quantity $\tau_{A,Q}(\delta)$ on the image-infeasibility locus
$[\nu_{A,Q} > 0] \cap (B(p_0; \delta) \times B(x_0; \delta))$. -/
def tauAQ (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) : ℝ≥0∞ :=
  sInf {s : ℝ≥0∞ | ∃ p ∈ Metric.ball p₀ δ, ∃ x ∈ Metric.ball x₀ δ, 0 < meritAQ Q A p x ∧
    ∃ yStar ∈ VariationalAnalysis.dualNormalCone (Metric.cthickening (meritAQ Q A p x) (Q p))
      (A p x) ∩ Metric.sphere 0 1,
    ∃ zStar ∈ VariationalAnalysis.dualNormalCone (Metric.cthickening (meritC C p x) (C p))
      x ∩ Metric.closedBall 0 1,
    s = ‖ContinuousLinearMap.precomp ℝ (A p) yStar + zStar‖ₑ}

/-- Definitional unfolding of `tauAQ`. -/
theorem tauAQ_def (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) :
    tauAQ C Q A p₀ x₀ δ =
      sInf {s : ℝ≥0∞ | ∃ p ∈ Metric.ball p₀ δ, ∃ x ∈ Metric.ball x₀ δ, 0 < meritAQ Q A p x ∧
        ∃ yStar ∈ VariationalAnalysis.dualNormalCone (Metric.cthickening (meritAQ Q A p x) (Q p))
          (A p x) ∩ Metric.sphere 0 1,
        ∃ zStar ∈ VariationalAnalysis.dualNormalCone (Metric.cthickening (meritC C p x) (C p))
          x ∩ Metric.closedBall 0 1,
        s = ‖ContinuousLinearMap.precomp ℝ (A p) yStar + zStar‖ₑ} := rfl

/-- Universal lower-bound characterization for `tauAQ`. -/
theorem le_tauAQ_iff {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y}
    {p₀ : P} {x₀ : X} {δ : ℝ} {b : ℝ≥0∞} :
    b ≤ tauAQ C Q A p₀ x₀ δ ↔
      ∀ p ∈ Metric.ball p₀ δ, ∀ x ∈ Metric.ball x₀ δ, 0 < meritAQ Q A p x →
      ∀ yStar ∈ VariationalAnalysis.dualNormalCone (Metric.cthickening (meritAQ Q A p x) (Q p))
        (A p x) ∩ Metric.sphere 0 1,
      ∀ zStar ∈ VariationalAnalysis.dualNormalCone (Metric.cthickening (meritC C p x) (C p))
        x ∩ Metric.closedBall 0 1,
      b ≤ ‖ContinuousLinearMap.precomp ℝ (A p) yStar + zStar‖ₑ := by
  rw [tauAQ_def, le_sInf_iff]
  exact ⟨fun h p hp x hx hAQ yStar hyStar zStar hzStar ↦
      h _ ⟨p, hp, x, hx, hAQ, yStar, hyStar, zStar, hzStar, rfl⟩,
    fun h _ ⟨p, hp, x, hx, hAQ, yStar, hyStar, zStar, hzStar, hs⟩ ↦
      hs ▸ h p hp x hx hAQ yStar hyStar zStar hzStar⟩

/-- Membership projection bound for `tauAQ`. -/
theorem tauAQ_le_of_mem {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y}
    {p₀ : P} {x₀ : X} {δ : ℝ} {p : P} {x : X}
    (hp : p ∈ Metric.ball p₀ δ) (hx : x ∈ Metric.ball x₀ δ) (hAQ : 0 < meritAQ Q A p x)
    {yStar : StrongDual ℝ Y}
    (hyStar : yStar ∈ VariationalAnalysis.dualNormalCone
      (Metric.cthickening (meritAQ Q A p x) (Q p)) (A p x) ∩ Metric.sphere 0 1)
    {zStar : StrongDual ℝ X}
    (hzStar : zStar ∈ VariationalAnalysis.dualNormalCone
      (Metric.cthickening (meritC C p x) (C p)) x ∩ Metric.closedBall 0 1) :
    tauAQ C Q A p₀ x₀ δ ≤ ‖ContinuousLinearMap.precomp ℝ (A p) yStar + zStar‖ₑ :=
  le_tauAQ_iff.mp le_rfl p hp x hx hAQ yStar hyStar zStar hzStar

/-- Antitonicity of `tauAQ` with respect to the neighborhood radius `δ`. -/
theorem tauAQ_antitone {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y}
    {p₀ : P} {x₀ : X} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    tauAQ C Q A p₀ x₀ δ₂ ≤ tauAQ C Q A p₀ x₀ δ₁ :=
  le_tauAQ_iff.mpr fun _ hp _ hx hAQ _ hyStar _ hzStar ↦
    tauAQ_le_of_mem (Metric.ball_subset_ball hδ hp) (Metric.ball_subset_ball hδ hx)
      hAQ hyStar hzStar

/-- Dual regularity quantity $\tau_C(\delta)$ on the domain-infeasibility locus
$[\nu_{A,Q} = 0] \cap [\nu_C > 0] \cap (B(p_0; \delta) \times B(x_0; \delta))$. -/
def tauC (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) : ℝ≥0∞ :=
  sInf {s : ℝ≥0∞ | ∃ p ∈ Metric.ball p₀ δ, ∃ x ∈ Metric.ball x₀ δ,
    meritAQ Q A p x = 0 ∧ 0 < meritC C p x ∧
    ∃ yStar ∈ VariationalAnalysis.dualNormalCone (Q p) (A p x) ∩ Metric.closedBall 0 1,
    ∃ zStar ∈ VariationalAnalysis.dualNormalCone (Metric.cthickening (meritC C p x) (C p))
      x ∩ Metric.sphere 0 1,
    s = ‖ContinuousLinearMap.precomp ℝ (A p) yStar + zStar‖ₑ}

/-- Definitional unfolding of `tauC`. -/
theorem tauC_def (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) :
    tauC C Q A p₀ x₀ δ =
      sInf {s : ℝ≥0∞ | ∃ p ∈ Metric.ball p₀ δ, ∃ x ∈ Metric.ball x₀ δ,
        meritAQ Q A p x = 0 ∧ 0 < meritC C p x ∧
        ∃ yStar ∈ VariationalAnalysis.dualNormalCone (Q p) (A p x) ∩ Metric.closedBall 0 1,
        ∃ zStar ∈ VariationalAnalysis.dualNormalCone (Metric.cthickening (meritC C p x) (C p))
          x ∩ Metric.sphere 0 1,
        s = ‖ContinuousLinearMap.precomp ℝ (A p) yStar + zStar‖ₑ} := rfl

/-- Universal lower-bound characterization for `tauC`. -/
theorem le_tauC_iff {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y}
    {p₀ : P} {x₀ : X} {δ : ℝ} {b : ℝ≥0∞} :
    b ≤ tauC C Q A p₀ x₀ δ ↔
      ∀ p ∈ Metric.ball p₀ δ, ∀ x ∈ Metric.ball x₀ δ,
      meritAQ Q A p x = 0 → 0 < meritC C p x →
      ∀ yStar ∈ VariationalAnalysis.dualNormalCone (Q p) (A p x) ∩ Metric.closedBall 0 1,
      ∀ zStar ∈ VariationalAnalysis.dualNormalCone (Metric.cthickening (meritC C p x) (C p))
        x ∩ Metric.sphere 0 1,
      b ≤ ‖ContinuousLinearMap.precomp ℝ (A p) yStar + zStar‖ₑ := by
  rw [tauC_def, le_sInf_iff]
  exact ⟨fun h p hp x hx hAQ hC yStar hyStar zStar hzStar ↦
      h _ ⟨p, hp, x, hx, hAQ, hC, yStar, hyStar, zStar, hzStar, rfl⟩,
    fun h _ ⟨p, hp, x, hx, hAQ, hC, yStar, hyStar, zStar, hzStar, hs⟩ ↦
      hs ▸ h p hp x hx hAQ hC yStar hyStar zStar hzStar⟩

/-- Membership projection bound for `tauC`. -/
theorem tauC_le_of_mem {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y}
    {p₀ : P} {x₀ : X} {δ : ℝ} {p : P} {x : X}
    (hp : p ∈ Metric.ball p₀ δ) (hx : x ∈ Metric.ball x₀ δ)
    (hAQ : meritAQ Q A p x = 0) (hC : 0 < meritC C p x)
    {yStar : StrongDual ℝ Y}
    (hyStar : yStar ∈ VariationalAnalysis.dualNormalCone (Q p) (A p x) ∩ Metric.closedBall 0 1)
    {zStar : StrongDual ℝ X}
    (hzStar : zStar ∈ VariationalAnalysis.dualNormalCone
      (Metric.cthickening (meritC C p x) (C p)) x ∩ Metric.sphere 0 1) :
    tauC C Q A p₀ x₀ δ ≤ ‖ContinuousLinearMap.precomp ℝ (A p) yStar + zStar‖ₑ :=
  le_tauC_iff.mp le_rfl p hp x hx hAQ hC yStar hyStar zStar hzStar

/-- Antitonicity of `tauC` with respect to the neighborhood radius `δ`. -/
theorem tauC_antitone {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y}
    {p₀ : P} {x₀ : X} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    tauC C Q A p₀ x₀ δ₂ ≤ tauC C Q A p₀ x₀ δ₁ :=
  le_tauC_iff.mpr fun _ hp _ hx hAQ hC _ hyStar _ hzStar ↦
    tauC_le_of_mem (Metric.ball_subset_ball hδ hp) (Metric.ball_subset_ball hδ hx)
      hAQ hC hyStar hzStar

private lemma tauC_eq_top_of_eq_univ (C : P → Set X) (hC : ∀ p, C p = Set.univ)
    (Q : P → Set Y) (A : P → X →L[ℝ] Y) (p₀ : P) (x₀ : X) (δ : ℝ) :
    tauC C Q A p₀ x₀ δ = ⊤ := by
  rw [tauC_def, show {s : ℝ≥0∞ | ∃ p ∈ Metric.ball p₀ δ, ∃ x ∈ Metric.ball x₀ δ,
      meritAQ Q A p x = 0 ∧ 0 < meritC C p x ∧
      ∃ yStar ∈ VariationalAnalysis.dualNormalCone (Q p) (A p x) ∩ Metric.closedBall 0 1,
      ∃ zStar ∈ VariationalAnalysis.dualNormalCone (Metric.cthickening (meritC C p x) (C p))
        x ∩ Metric.sphere 0 1,
      s = ‖ContinuousLinearMap.precomp ℝ (A p) yStar + zStar‖ₑ} = ∅ from
    Set.eq_empty_of_forall_notMem fun _ ⟨p, _, x, _, _, hCpos, _⟩ ↦ by
      simp [hC, meritC_def, Metric.infDist_zero_of_mem] at hCpos, sInf_empty]

/-- Combined dual regularity modulus $\tau(\delta) = \min\{\tau_{A,Q}(\delta), \tau_C(\delta)\}$. -/
def drcModulus (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) : ℝ≥0∞ :=
  min (tauAQ C Q A p₀ x₀ δ) (tauC C Q A p₀ x₀ δ)

/-- Definitional unfolding of `drcModulus`. -/
theorem drcModulus_def (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) :
    drcModulus C Q A p₀ x₀ δ = min (tauAQ C Q A p₀ x₀ δ) (tauC C Q A p₀ x₀ δ) := rfl

/-- Projection `drcModulus C Q A p₀ x₀ δ ≤ tauAQ C Q A p₀ x₀ δ`. -/
theorem drcModulus_le_tauAQ (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) : drcModulus C Q A p₀ x₀ δ ≤ tauAQ C Q A p₀ x₀ δ :=
  min_le_left _ _

/-- Projection `drcModulus C Q A p₀ x₀ δ ≤ tauC C Q A p₀ x₀ δ`. -/
theorem drcModulus_le_tauC (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) : drcModulus C Q A p₀ x₀ δ ≤ tauC C Q A p₀ x₀ δ :=
  min_le_right _ _

/-- Lower-bound characterization for `drcModulus`. -/
theorem le_drcModulus_iff {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y}
    {p₀ : P} {x₀ : X} {δ : ℝ} {b : ℝ≥0∞} :
    b ≤ drcModulus C Q A p₀ x₀ δ ↔ b ≤ tauAQ C Q A p₀ x₀ δ ∧ b ≤ tauC C Q A p₀ x₀ δ :=
  le_min_iff

/-- Antitonicity of `drcModulus` with respect to the neighborhood radius `δ`. -/
theorem drcModulus_antitone {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y}
    {p₀ : P} {x₀ : X} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    drcModulus C Q A p₀ x₀ δ₂ ≤ drcModulus C Q A p₀ x₀ δ₁ :=
  min_le_min (tauAQ_antitone hδ) (tauC_antitone hδ)

/-- Dual regularity condition at `(p₀, x₀)` with explicit radius `δ > 0`. -/
def IsDualRegularAtWith (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) : Prop :=
  (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A) ∧ 0 < δ ∧ 0 < drcModulus C Q A p₀ x₀ δ

/-- Definitional unfolding of `IsDualRegularAtWith`. -/
theorem isDualRegularAtWith_def (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) :
    IsDualRegularAtWith C Q A p₀ x₀ δ =
      ((p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A) ∧
        0 < δ ∧ 0 < drcModulus C Q A p₀ x₀ δ) := rfl

/-- Logical characterization of `IsDualRegularAtWith`. -/
@[simp, grind =]
theorem isDualRegularAtWith_iff {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y}
    {p₀ : P} {x₀ : X} {δ : ℝ} :
    IsDualRegularAtWith C Q A p₀ x₀ δ ↔
      (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A) ∧
        0 < δ ∧ 0 < drcModulus C Q A p₀ x₀ δ := Iff.rfl

/-- Graph membership from `IsDualRegularAtWith`. -/
theorem IsDualRegularAtWith.mem_graph {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y}
    {p₀ : P} {x₀ : X} {δ : ℝ} (h : IsDualRegularAtWith C Q A p₀ x₀ δ) :
    (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A) := h.1

/-- Radius positivity from `IsDualRegularAtWith`. -/
theorem IsDualRegularAtWith.pos {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y}
    {p₀ : P} {x₀ : X} {δ : ℝ} (h : IsDualRegularAtWith C Q A p₀ x₀ δ) : 0 < δ := h.2.1

/-- Positivity of `drcModulus` from `IsDualRegularAtWith`. -/
theorem IsDualRegularAtWith.drcModulus_pos {C : P → Set X} {Q : P → Set Y}
    {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X} {δ : ℝ}
    (h : IsDualRegularAtWith C Q A p₀ x₀ δ) : 0 < drcModulus C Q A p₀ x₀ δ := h.2.2

/-- Shrinking a positive radius preserves `IsDualRegularAtWith`. -/
theorem IsDualRegularAtWith.mono_le {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y}
    {p₀ : P} {x₀ : X} {δ₁ δ₂ : ℝ} (h : IsDualRegularAtWith C Q A p₀ x₀ δ₂)
    (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) : IsDualRegularAtWith C Q A p₀ x₀ δ₁ :=
  ⟨h.1, hδ₁, h.2.2.trans_le (drcModulus_antitone hle)⟩

/-- Dual regularity condition near `(p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A)`. -/
def IsDualRegularAt (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) : Prop :=
  ∃ δ, IsDualRegularAtWith C Q A p₀ x₀ δ

/-- Definitional unfolding of `IsDualRegularAt`. -/
theorem isDualRegularAt_def (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) :
    IsDualRegularAt C Q A p₀ x₀ = ∃ δ, IsDualRegularAtWith C Q A p₀ x₀ δ := rfl

/-- Logical characterization of `IsDualRegularAt`. -/
@[simp, grind =]
theorem isDualRegularAt_iff {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y}
    {p₀ : P} {x₀ : X} :
    IsDualRegularAt C Q A p₀ x₀ ↔ ∃ δ, IsDualRegularAtWith C Q A p₀ x₀ δ := Iff.rfl

/-- Witnessing `IsDualRegularAt` from `IsDualRegularAtWith`. -/
theorem IsDualRegularAtWith.isDualRegularAt {C : P → Set X} {Q : P → Set Y}
    {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X} {δ : ℝ}
    (h : IsDualRegularAtWith C Q A p₀ x₀ δ) : IsDualRegularAt C Q A p₀ x₀ := ⟨δ, h⟩

/-- Graph membership from `IsDualRegularAt`. -/
theorem IsDualRegularAt.mem_graph {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y}
    {p₀ : P} {x₀ : X} (h : IsDualRegularAt C Q A p₀ x₀) :
    (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A) :=
  let ⟨_, hδ⟩ := h; hδ.1

private lemma convexOn_infDist_comp_clm {S : Set Y} (hSne : S.Nonempty) (hSconv : Convex ℝ S)
    (Λ : X →L[ℝ] Y) : ConvexOn ℝ Set.univ (fun x : X ↦ Metric.infDist (Λ x) S) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simpa only [map_add, map_smul] using
    (VariationalAnalysis.convexOn_infDist hSne hSconv).2
      (Set.mem_univ (Λ x₁)) (Set.mem_univ (Λ x₂)) ha hb hab

/-- Under convexity, closedness, and nonemptiness of `C` and `Q`, the dual regularity modulus
`drcModulus` bounds the partial strong slope modulus `partialSlopeModulus (meritFun C Q A)` from
below. -/
theorem drcModulus_le_partialSlopeModulus (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ)
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p)) :
    drcModulus C Q A p₀ x₀ δ ≤ partialSlopeModulus (meritFun C Q A) p₀ x₀ δ := by
  rw [le_partialSlopeModulus_iff]
  intro p hp x hx hpos
  rw [partialStrongSlope_def]
  have hconv_merit : ConvexOn ℝ Set.univ (meritFun C Q A p) :=
    convexOn_meritFun_right (hC p).1 (hC p).2.2 (hQ p).1 (hQ p).2.2
  rw [descendingSlope_coe_eq_infEDist_convexSubdiff hconv_merit x, Metric.le_infEDist]
  intro xStar hxStar
  rw [edist_zero_left]
  have hmerit_eq : (fun z : X ↦ (meritFun C Q A p z : EReal)) =
      fun z : X ↦ ((Metric.infDist (A p z) (Q p) + Metric.infDist z (C p) : ℝ) : EReal) := by
    ext z; rw [meritFun_def]
  have hAQ_conv : ConvexOn ℝ Set.univ (fun z : X ↦ Metric.infDist (A p z) (Q p)) :=
    convexOn_infDist_comp_clm (hQ p).1 (hQ p).2.2 (A p)
  have hC_conv : ConvexOn ℝ Set.univ (fun z : X ↦ Metric.infDist z (C p)) :=
    VariationalAnalysis.convexOn_infDist (hC p).1 (hC p).2.2
  have hC_cont : ContinuousAt (fun z : X ↦ Metric.infDist z (C p)) x :=
    (Metric.lipschitz_infDist_pt (C p)).continuous.continuousAt
  rw [hmerit_eq, convexSubdiff_add_coe_eq hAQ_conv hC_conv (Or.inr hC_cont), Set.mem_add] at hxStar
  rcases hxStar with ⟨uStar, huStar, zStar, hzStar, rfl⟩
  have hQ_conv_Y : ConvexOn ℝ Set.univ (fun y : Y ↦ Metric.infDist y (Q p)) :=
    VariationalAnalysis.convexOn_infDist (hQ p).1 (hQ p).2.2
  have hQ_cont_Y : ContinuousAt (fun y : Y ↦ Metric.infDist y (Q p)) (A p x) :=
    (Metric.lipschitz_infDist_pt (Q p)).continuous.continuousAt
  rw [convexSubdiff_coe_comp_continuousLinearMap_eq (A p) hQ_conv_Y hQ_cont_Y, Set.mem_image]
    at huStar
  rcases huStar with ⟨yStar, hyStar, rfl⟩
  rcases lt_or_ge 0 (meritAQ Q A p x) with hAQ_pos | hAQ_nonpos
  · have hnotQ : A p x ∉ Q p := ((hQ p).2.1.notMem_iff_infDist_pos (hQ p).1).mpr hAQ_pos
    rw [convexSubdiff_infDist_of_notMem (hQ p).1 (hQ p).2.1 hnotQ] at hyStar
    have hz_mem := convexSubdiff_infDist_subset_closedBall (hC p).1 (hC p).2.1 x hzStar
    exact (drcModulus_le_tauAQ C Q A p₀ x₀ δ).trans
      (tauAQ_le_of_mem hp hx hAQ_pos hyStar hz_mem)
  · have hAQ_zero : meritAQ Q A p x = 0 := le_antisymm hAQ_nonpos meritAQ_nonneg
    have hC_pos : 0 < meritC C p x := by
      rw [meritFun_eq_meritAQ_add_meritC, hAQ_zero, zero_add] at hpos
      exact hpos
    have hmemQ : A p x ∈ Q p := (meritAQ_eq_zero_iff (hQ p).1 (hQ p).2.1).mp hAQ_zero
    have hnotC : x ∉ C p := ((hC p).2.1.notMem_iff_infDist_pos (hC p).1).mpr hC_pos
    rw [convexSubdiff_infDist_of_mem hmemQ] at hyStar
    rw [convexSubdiff_infDist_of_notMem (hC p).1 (hC p).2.1 hnotC] at hzStar
    exact (drcModulus_le_tauC C Q A p₀ x₀ δ).trans
      (tauC_le_of_mem hp hx hAQ_zero hC_pos hyStar hzStar)

end DualRegularityDefs

private lemma cthickening_meritC_eq_univ {P X : Type*} [NormedAddCommGroup X]
    {C : P → Set X} (hC : ∀ p, C p = Set.univ) (p : P) (x : X) :
    Metric.cthickening (meritC C p x) (C p) = Set.univ := by
  rw [meritC_def, hC p, Metric.infDist_zero_of_mem (Set.mem_univ _),
    Metric.cthickening_zero, isClosed_univ.closure_eq]

private lemma eq_zero_of_mem_dualNormalCone_cthickening_univ {P X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {C : P → Set X} {p : P} {x : X}
    {zStar : StrongDual ℝ X}
    (hzStar : zStar ∈ VariationalAnalysis.dualNormalCone
      (Metric.cthickening (meritC C p x) (C p)) x ∩ Metric.closedBall 0 1)
    (hC : ∀ q, C q = Set.univ) : zStar = 0 := by
  rw [cthickening_meritC_eq_univ hC p x,
    dualNormalCone_eq_singleton_zero_of_mem_interior (by simp : x ∈ interior (Set.univ : Set X)),
    Set.mem_inter_iff, Set.mem_singleton_iff] at hzStar
  exact hzStar.1

private lemma zero_mem_dualNormalCone_cthickening_univ {P X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (C : P → Set X) (hC : ∀ q, C q = Set.univ)
    (p : P) (x : X) :
    (0 : StrongDual ℝ X) ∈ VariationalAnalysis.dualNormalCone
      (Metric.cthickening (meritC C p x) (C p)) x ∩ Metric.closedBall 0 1 := by
  refine ⟨VariationalAnalysis.zero_mem_dualNormalCone_iff.mpr ?_,
    Metric.mem_closedBall_self zero_le_one⟩
  rw [cthickening_meritC_eq_univ hC p x]
  exact Set.mem_univ _

/-! ### Local solvability, error bounds, and sequential convergence -/

section MainErrorBounds

variable {P X Y : Type*} [MetricSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Local solvability and extended-real error bound under DRC**: on a Banach space `X`, under
nonempty closed convex values `(C, Q)`, lower semicontinuity of `C` and `Q`, continuity of
`p ↦ A p x₀` at `p₀`, and `0 < drcModulus C Q A p₀ x₀ δ`, the solution map `solMap C Q A` has
nonempty localized fibers and satisfies the uniform error bound with constant
`(drcModulus C Q A p₀ x₀ δ)⁻¹`. -/
theorem solMap_errorBound_of_drc [CompleteSpace X]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X} {δ : ℝ}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hsol : (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A))
    (hC_lsc : IsLscMultiAt C p₀ x₀) (hQ_lsc : IsLscMultiAt Q p₀ (A p₀ x₀))
    (hA_cont : ContinuousAt (fun p ↦ A p x₀) p₀)
    (hδ : 0 < δ) (hτ : 0 < drcModulus C Q A p₀ x₀ δ) :
    ∃ η > 0, ∃ ζ > 0,
      (∀ p ∈ Metric.closedBall p₀ ζ, (solMap C Q A p ∩ Metric.closedBall x₀ η).Nonempty) ∧
      (∀ p ∈ Metric.closedBall p₀ ζ, ∀ x ∈ Metric.closedBall x₀ η,
        Metric.infEDist x (solMap C Q A p) ≤
          (drcModulus C Q A p₀ x₀ δ)⁻¹ * ENNReal.ofReal (meritFun C Q A p x)) := by
  have hzero : meritFun C Q A p₀ x₀ = 0 :=
    (meritFun_eq_zero_iff_mem_solMap (hC p₀).1 (hC p₀).2.1 (hQ p₀).1 (hQ p₀).2.1).mpr
      (SetValuedMap.mem_graph_iff.mp hsol)
  have husc : UpperSemicontinuousAt (fun p ↦ meritFun C Q A p x₀) p₀ :=
    (continuousAt_meritFun_left hsol hC_lsc hQ_lsc hA_cont).upperSemicontinuousAt
  have hlsc : ∃ r > 0, ∀ p ∈ Metric.ball p₀ r, LowerSemicontinuous (meritFun C Q A p) :=
    ⟨1, zero_lt_one, fun p _ ↦ (continuous_meritFun_right C Q A p).lowerSemicontinuous⟩
  have hle_slope := drcModulus_le_partialSlopeModulus C Q A p₀ x₀ δ hC hQ
  obtain ⟨η, hη, ζ, hζ, hne, hbound⟩ := basic_lemma (meritFun C Q A) p₀ x₀
    (fun _ _ ↦ meritFun_nonneg) hzero husc hlsc hδ (hτ.trans_le hle_slope)
  refine ⟨η, hη, ζ, hζ, fun p hp ↦ ?_, fun p hp x hx ↦ ?_⟩
  · rw [solMap_eq_sublevel_meritFun (hC p).1 (hC p).2.1 (hQ p).1 (hQ p).2.1]
    exact hne p hp
  · rw [solMap_eq_sublevel_meritFun (hC p).1 (hC p).2.1 (hQ p).1 (hQ p).2.1]
    exact (hbound p hp x hx).trans (mul_le_mul_of_nonneg_right (ENNReal.inv_le_inv.mpr hle_slope)
      bot_le)

/-- Real-valued `Metric.infDist` error bound under DRC, valid uniformly including when
`drcModulus C Q A p₀ x₀ δ = ⊤`. -/
theorem solMap_infDist_errorBound_of_drc [CompleteSpace X]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X} {δ : ℝ}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hsol : (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A))
    (hC_lsc : IsLscMultiAt C p₀ x₀) (hQ_lsc : IsLscMultiAt Q p₀ (A p₀ x₀))
    (hA_cont : ContinuousAt (fun p ↦ A p x₀) p₀)
    (hδ : 0 < δ) (hτ : 0 < drcModulus C Q A p₀ x₀ δ) :
    ∃ η > 0, ∃ ζ > 0,
      (∀ p ∈ Metric.closedBall p₀ ζ, (solMap C Q A p ∩ Metric.closedBall x₀ η).Nonempty) ∧
      (∀ p ∈ Metric.closedBall p₀ ζ, ∀ x ∈ Metric.closedBall x₀ η,
        Metric.infDist x (solMap C Q A p) ≤
          (drcModulus C Q A p₀ x₀ δ)⁻¹.toReal * meritFun C Q A p x) := by
  obtain ⟨η, hη, ζ, hζ, hne, hbound⟩ :=
    solMap_errorBound_of_drc hC hQ hsol hC_lsc hQ_lsc hA_cont hδ hτ
  refine ⟨η, hη, ζ, hζ, hne, fun p hp x hx ↦ ?_⟩
  have hinv_ne : (drcModulus C Q A p₀ x₀ δ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hτ.ne'
  have hrhs_ne : (drcModulus C Q A p₀ x₀ δ)⁻¹ * ENNReal.ofReal (meritFun C Q A p x) ≠ ⊤ :=
    ENNReal.mul_ne_top hinv_ne ENNReal.ofReal_ne_top
  calc Metric.infDist x (solMap C Q A p)
      = (Metric.infEDist x (solMap C Q A p)).toReal := rfl
    _ ≤ ((drcModulus C Q A p₀ x₀ δ)⁻¹ * ENNReal.ofReal (meritFun C Q A p x)).toReal :=
        ENNReal.toReal_mono hrhs_ne (hbound p hp x hx)
    _ = (drcModulus C Q A p₀ x₀ δ)⁻¹.toReal * meritFun C Q A p x := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal meritFun_nonneg]

/-- Existential DRC formulation of local solvability and the real-valued error bound. -/
theorem solMap_errorBound_of_isDualRegularAt [CompleteSpace X]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hC_lsc : IsLscMultiAt C p₀ x₀) (hQ_lsc : IsLscMultiAt Q p₀ (A p₀ x₀))
    (hA_cont : ContinuousAt (fun p ↦ A p x₀) p₀)
    (hdrc : IsDualRegularAt C Q A p₀ x₀) :
    ∃ δ > 0, ∃ η > 0, ∃ ζ > 0,
      (∀ p ∈ Metric.closedBall p₀ ζ, (solMap C Q A p ∩ Metric.closedBall x₀ η).Nonempty) ∧
      (∀ p ∈ Metric.closedBall p₀ ζ, ∀ x ∈ Metric.closedBall x₀ η,
        Metric.infDist x (solMap C Q A p) ≤
          (drcModulus C Q A p₀ x₀ δ)⁻¹.toReal * meritFun C Q A p x) := by
  rcases hdrc with ⟨δ, hsol, hδ, hτ⟩
  obtain ⟨η, hη, ζ, hζ, hne, hbound⟩ :=
    solMap_infDist_errorBound_of_drc hC hQ hsol hC_lsc hQ_lsc hA_cont hδ hτ
  exact ⟨δ, hδ, η, hη, ζ, hζ, hne, hbound⟩

/-- Repaired sequential approximation corollary: for any sequence `pseq n → p₀`, there exists a
tail index `N` and a sequence `xseq n → x₀` with `xseq n ∈ solMap C Q A (pseq n)` for all
`n ≥ N`. -/
theorem exists_tendsto_solMap_tail_of_drc [CompleteSpace X]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X} {δ : ℝ}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hsol : (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A))
    (hC_lsc : IsLscMultiAt C p₀ x₀) (hQ_lsc : IsLscMultiAt Q p₀ (A p₀ x₀))
    (hA_cont : ContinuousAt (fun p ↦ A p x₀) p₀)
    (hδ : 0 < δ) (hτ : 0 < drcModulus C Q A p₀ x₀ δ)
    {pseq : ℕ → P} (hp : Tendsto pseq atTop (𝓝 p₀)) :
    ∃ N : ℕ, ∃ xseq : ℕ → X,
      (∀ n ≥ N, xseq n ∈ solMap C Q A (pseq n)) ∧ Tendsto xseq atTop (𝓝 x₀) := by
  classical
  obtain ⟨η, hη, ζ, hζ, hne, hbound⟩ :=
    solMap_infDist_errorBound_of_drc hC hQ hsol hC_lsc hQ_lsc hA_cont hδ hτ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hp (Metric.closedBall_mem_nhds p₀ hζ))
  let μ : ℝ := (drcModulus C Q A p₀ x₀ δ)⁻¹.toReal
  have hchoice : ∀ n : ℕ, ∃ x : X, (n ≥ N → x ∈ solMap C Q A (pseq n)) ∧
      dist x x₀ ≤ μ * meritFun C Q A (pseq n) x₀ + 1 / (n + 1 : ℝ) := by
    intro n
    by_cases hn : n ≥ N
    · have hpn := hN n hn
      obtain ⟨y₀, hy₀, _⟩ := hne (pseq n) hpn
      have hinf_le := hbound (pseq n) hpn x₀ (Metric.mem_closedBall_self hη.le)
      have hpos : 0 < (1 : ℝ) / (n + 1 : ℝ) := by positivity
      obtain ⟨x, hx_mem, hx_lt⟩ := (Metric.infDist_lt_iff ⟨y₀, hy₀⟩).mp
        (lt_add_of_pos_right (Metric.infDist x₀ (solMap C Q A (pseq n))) hpos)
      refine ⟨x, fun _ ↦ hx_mem, ?_⟩
      rw [dist_comm]
      exact hx_lt.le.trans (add_le_add hinf_le le_rfl)
    · refine ⟨x₀, fun h ↦ absurd h hn, ?_⟩
      rw [dist_self]
      have hμ : 0 ≤ μ := ENNReal.toReal_nonneg
      have hν : 0 ≤ meritFun C Q A (pseq n) x₀ := meritFun_nonneg
      positivity
  choose xseq hxseq_mem hxseq_dist using hchoice
  refine ⟨N, xseq, hxseq_mem, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hmerit0 : meritFun C Q A p₀ x₀ = 0 :=
    (meritFun_eq_zero_iff_mem_solMap (hC p₀).1 (hC p₀).2.1 (hQ p₀).1 (hQ p₀).2.1).mpr
      (SetValuedMap.mem_graph_iff.mp hsol)
  have hcont_merit : Tendsto (fun n ↦ meritFun C Q A (pseq n) x₀) atTop (𝓝 0) := by
    rw [← hmerit0]
    exact (continuousAt_meritFun_left hsol hC_lsc hQ_lsc hA_cont).tendsto.comp hp
  have hinv_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hrhs_tend : Tendsto (fun n : ℕ ↦ μ * meritFun C Q A (pseq n) x₀ + 1 / (n + 1 : ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (tendsto_const_nhds.mul hcont_merit).add hinv_tend
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tend
    (fun _ ↦ dist_nonneg) hxseq_dist

/-- Counterexample showing that a convergent parameter sequence `pseq n → p₀` under all
solvability and DRC hypotheses can still have `solMap C Q A (pseq 0) = ∅`, so an everywhere-defined
selection `∀ n, xseq n ∈ solMap C Q A (pseq n)` need not exist. -/
theorem exists_counterexample_corollary_3_1_1 :
    ∃ (C : ℝ → Set ℝ) (Q : ℝ → Set ℝ) (A : ℝ → ℝ →L[ℝ] ℝ)
      (p₀ x₀ δ : ℝ) (pseq : ℕ → ℝ),
      (∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p)) ∧
      (∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p)) ∧
      (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A) ∧
      IsLscMultiAt C p₀ x₀ ∧
      IsLscMultiAt Q p₀ (A p₀ x₀) ∧
      ContinuousAt (fun p ↦ A p x₀) p₀ ∧
      0 < δ ∧
      0 < drcModulus C Q A p₀ x₀ δ ∧
      Tendsto pseq atTop (𝓝 p₀) ∧
      solMap C Q A (pseq 0) = ∅ ∧
      ¬ ∃ xseq : ℕ → ℝ, (∀ n, xseq n ∈ solMap C Q A (pseq n)) ∧ Tendsto xseq atTop (𝓝 x₀) := by
  let C : ℝ → Set ℝ := fun _ ↦ Set.univ
  let Q : ℝ → Set ℝ := fun p ↦ Set.Ici |p|
  let A : ℝ → ℝ →L[ℝ] ℝ := fun p ↦ (1 - p) • ContinuousLinearMap.id ℝ ℝ
  let pseq : ℕ → ℝ := fun n ↦ if n = 0 then (1 : ℝ) else 1 / (n + 1 : ℝ)
  refine ⟨C, Q, A, 0, 0, 1 / 2, pseq, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro _; exact ⟨⟨0, Set.mem_univ _⟩, isClosed_univ, convex_univ⟩
  · intro p; exact ⟨⟨|p|, le_rfl⟩, isClosed_Ici, convex_Ici |p|⟩
  · simp [C, Q, A]
  · refine ⟨Set.mem_univ _, fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ ↦ ⟨0, Set.mem_univ _, by
      simpa using hε⟩⟩⟩
  · refine ⟨by simp [Q, A], fun ε hε ↦ ⟨ε / 2, half_pos hε, fun p hp ↦ ⟨|p|, le_rfl, ?_⟩⟩⟩
    rw [Metric.mem_ball, show A 0 0 = 0 by simp [A], dist_zero_right, Real.norm_eq_abs, abs_abs]
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hp
    linarith
  · have hconst : (fun p : ℝ ↦ A p 0) = fun _ ↦ (0 : ℝ) := funext fun p ↦ by simp [A]
    rw [hconst]
    exact continuousAt_const
  · have hAQ : ENNReal.ofReal (1 / 2) ≤ tauAQ C Q A 0 0 (1 / 2) := by
      rw [le_tauAQ_iff]
      intro p hp x hx _ yStar hyStar zStar hzStar
      have hz0 := eq_zero_of_mem_dualNormalCone_cthickening_univ hzStar fun _ ↦ rfl
      have hy_norm : ‖yStar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hyStar.2
      have hpre : ContinuousLinearMap.precomp ℝ (A p) yStar = (1 - p) • yStar :=
        ContinuousLinearMap.ext fun v ↦ by simp [A]
      have hp_abs : |p| < 1 / 2 := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hp
      have h1p : 1 / 2 ≤ |1 - p| := by
        have hlt : 1 / 2 < 1 - p := by linarith [(abs_lt.mp hp_abs).2]
        exact hlt.le.trans (le_abs_self _)
      rw [hz0, add_zero, hpre]
      have hnorm : 1 / 2 ≤ ‖(1 - p) • yStar‖ := by
        rw [norm_smul, Real.norm_eq_abs, hy_norm, mul_one]
        exact h1p
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hnorm
    have hC_top := tauC_eq_top_of_eq_univ C (fun _ ↦ rfl) Q A 0 0 (1 / 2)
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
    exact hpos.trans_le (le_drcModulus_iff.mpr ⟨hAQ, hC_top ▸ le_top⟩)
  · have hev : ∀ᶠ n in atTop, pseq n = (1 : ℝ) / ((n : ℝ) + 1) :=
      eventually_atTop.mpr ⟨1, fun n hn ↦ by simp [pseq, Nat.ne_of_gt hn]⟩
    exact tendsto_one_div_add_atTop_nhds_zero_nat.congr' (hev.mono fun _ h ↦ h.symm)
  · ext x
    rw [mem_solMap_iff]
    simp [C, Q, A, pseq]
  · rintro ⟨xseq, hxseq, -⟩
    have hx0 := hxseq 0
    rw [mem_solMap_iff] at hx0
    simp [C, Q, A, pseq] at hx0
    linarith

end MainErrorBounds

/-! ### Hilbert-space representation of DRC quantities -/

section HilbertRemark

variable {P X Y : Type*} [MetricSpace P]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Hilbert-space representation of `tauAQ` using `Optimization.metricProj`,
`Optimization.normalCone`, and `ContinuousLinearMap.adjoint`. -/
def tauAQHilbert (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) : ℝ≥0∞ :=
  sInf {s : ℝ≥0∞ | ∃ p ∈ Metric.ball p₀ δ, ∃ x ∈ Metric.ball x₀ δ, 0 < meritAQ Q A p x ∧
    ∃ z ∈ Optimization.normalCone (Metric.cthickening (meritC C p x) (C p)) x ∩
      Metric.closedBall 0 1,
    let u : Y := ‖A p x - Optimization.metricProj (Q p) (A p x)‖⁻¹ •
      (A p x - Optimization.metricProj (Q p) (A p x))
    s = ‖ContinuousLinearMap.adjoint (A p) u + z‖ₑ}

/-- Definitional unfolding of `tauAQHilbert`. -/
theorem tauAQHilbert_def (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) :
    tauAQHilbert C Q A p₀ x₀ δ =
      sInf {s : ℝ≥0∞ | ∃ p ∈ Metric.ball p₀ δ, ∃ x ∈ Metric.ball x₀ δ, 0 < meritAQ Q A p x ∧
        ∃ z ∈ Optimization.normalCone (Metric.cthickening (meritC C p x) (C p)) x ∩
          Metric.closedBall 0 1,
        let u : Y := ‖A p x - Optimization.metricProj (Q p) (A p x)‖⁻¹ •
          (A p x - Optimization.metricProj (Q p) (A p x))
        s = ‖ContinuousLinearMap.adjoint (A p) u + z‖ₑ} := rfl

/-- Hilbert-space representation of `tauC` using `Optimization.metricProj`,
`Optimization.normalCone`, and `ContinuousLinearMap.adjoint`. -/
def tauCHilbert (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) : ℝ≥0∞ :=
  sInf {s : ℝ≥0∞ | ∃ p ∈ Metric.ball p₀ δ, ∃ x ∈ Metric.ball x₀ δ,
    meritAQ Q A p x = 0 ∧ 0 < meritC C p x ∧
    ∃ y ∈ Optimization.normalCone (Q p) (A p x) ∩ Metric.closedBall 0 1,
    let w : X := ‖x - Optimization.metricProj (C p) x‖⁻¹ •
      (x - Optimization.metricProj (C p) x)
    s = ‖ContinuousLinearMap.adjoint (A p) y + w‖ₑ}

/-- Definitional unfolding of `tauCHilbert`. -/
theorem tauCHilbert_def (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ) :
    tauCHilbert C Q A p₀ x₀ δ =
      sInf {s : ℝ≥0∞ | ∃ p ∈ Metric.ball p₀ δ, ∃ x ∈ Metric.ball x₀ δ,
        meritAQ Q A p x = 0 ∧ 0 < meritC C p x ∧
        ∃ y ∈ Optimization.normalCone (Q p) (A p x) ∩ Metric.closedBall 0 1,
        let w : X := ‖x - Optimization.metricProj (C p) x‖⁻¹ •
          (x - Optimization.metricProj (C p) x)
        s = ‖ContinuousLinearMap.adjoint (A p) y + w‖ₑ} := rfl

private lemma mem_dualNormalCone_inter_closedBall_iff_toDual {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : Set H} {x : H} {vStar : StrongDual ℝ H} :
    vStar ∈ VariationalAnalysis.dualNormalCone S x ∩ Metric.closedBall 0 1 ↔
      (InnerProductSpace.toDual ℝ H).symm vStar ∈
        Optimization.normalCone S x ∩ Metric.closedBall 0 1 := by
  rw [Set.mem_inter_iff, Set.mem_inter_iff, VariationalAnalysis.mem_dualNormalCone_iff,
    Optimization.mem_normalCone_iff, Metric.mem_closedBall, Metric.mem_closedBall,
    dist_zero_right, dist_zero_right]
  have hnorm : ‖(InnerProductSpace.toDual ℝ H).symm vStar‖ = ‖vStar‖ :=
    (InnerProductSpace.toDual ℝ H).symm.norm_map vStar
  simp only [hnorm]
  refine and_congr_left' (and_congr_right' (forall₂_congr fun y _ ↦ ?_))
  have heval : vStar (y - x) = ⟪(InnerProductSpace.toDual ℝ H).symm vStar, y - x⟫_ℝ := by
    rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [heval]

private lemma mem_dualNormalCone_cthickening_inter_sphere_iff_eq_toDual {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : Set H} (hSne : S.Nonempty) (hScl : IsClosed S) (hSconv : Convex ℝ S)
    {x : H} (hx : 0 < Metric.infDist x S) {vStar : StrongDual ℝ H} :
    vStar ∈ VariationalAnalysis.dualNormalCone (Metric.cthickening (Metric.infDist x S) S) x ∩
      Metric.sphere 0 1 ↔
      vStar = InnerProductSpace.toDual ℝ H
        (‖x - Optimization.metricProj S x‖⁻¹ • (x - Optimization.metricProj S x)) := by
  have hxnot : x ∉ S := (hScl.notMem_iff_infDist_pos hSne).mpr hx
  rw [← convexSubdiff_infDist_of_notMem hSne hScl hxnot, mem_convexSubdiff_coe_iff]
  have hsub_iff : (∀ z : H, vStar (z - x) ≤ Metric.infDist z S - Metric.infDist x S) ↔
      (InnerProductSpace.toDual ℝ H).symm vStar ∈
        TauCeti.subdifferential (innerₗ H) (fun z ↦ (Metric.infDist z S : EReal)) x := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    refine forall_congr' fun z ↦ ?_
    simp only [innerₗ_apply_apply]
    have heval : vStar (z - x) = ⟪z - x, (InnerProductSpace.toDual ℝ H).symm vStar⟫_ℝ := by
      rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply,
        LinearIsometryEquiv.apply_symm_apply]
    rw [heval]
    exact le_sub_iff_add_le'
  rw [hsub_iff, VariationalAnalysis.subdifferential_innerₗ_infDist_of_notMem hSne hScl hSconv hxnot,
    Set.mem_singleton_iff]
  have hsphere := VariationalAnalysis.sub_metricProj_div_mem_normalCone_inter_sphere
    hSne hScl hSconv hxnot
  have hnorm1 : ‖(Metric.infDist x S)⁻¹ • (x - Optimization.metricProj S x)‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hsphere.2
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le)] at hnorm1
  have hdist_eq : Metric.infDist x S = ‖x - Optimization.metricProj S x‖ := by
    have hmul := congrArg (Metric.infDist x S * ·) hnorm1
    rw [← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul, mul_one] at hmul
    exact hmul.symm
  rw [hdist_eq]
  exact ⟨fun h ↦ by rw [← h, LinearIsometryEquiv.apply_symm_apply],
    fun h ↦ by rw [h, LinearIsometryEquiv.symm_apply_apply]⟩

private lemma precomp_toDual_eq_toDual_adjoint (Λ : X →L[ℝ] Y) (u : Y) :
    ContinuousLinearMap.precomp ℝ Λ (InnerProductSpace.toDual ℝ Y u) =
      InnerProductSpace.toDual ℝ X (ContinuousLinearMap.adjoint Λ u) := by
  ext x
  simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, InnerProductSpace.toDual_apply_apply]
  exact (ContinuousLinearMap.adjoint_inner_left Λ x u).symm

/-- Equality between the general Banach-space quantity `tauAQ` and its Hilbert-space formulation
`tauAQHilbert` under `(a₁)` for `Q`. -/
theorem tauAQ_eq_tauAQHilbert (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ)
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p)) :
    tauAQ C Q A p₀ x₀ δ = tauAQHilbert C Q A p₀ x₀ δ := by
  rw [tauAQ_def, tauAQHilbert_def]
  congr 1; ext s
  refine exists_congr fun p ↦ and_congr_right fun _ ↦
    exists_congr fun x ↦ and_congr_right fun _ ↦ and_congr_right fun hAQ ↦ ?_
  dsimp only
  constructor
  · rintro ⟨yStar, hyStar, zStar, hzStar, rfl⟩
    simp only [meritAQ_def] at hyStar
    rw [mem_dualNormalCone_cthickening_inter_sphere_iff_eq_toDual (hQ p).1 (hQ p).2.1
      (hQ p).2.2 hAQ] at hyStar
    rw [mem_dualNormalCone_inter_closedBall_iff_toDual] at hzStar
    refine ⟨(InnerProductSpace.toDual ℝ X).symm zStar, hzStar, ?_⟩
    rw [hyStar, precomp_toDual_eq_toDual_adjoint,
      ← (InnerProductSpace.toDual ℝ X).apply_symm_apply zStar, ← map_add]
    simp only [← ofReal_norm, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.symm_apply_apply]
  · rintro ⟨z, hz, rfl⟩
    let u : Y := ‖A p x - Optimization.metricProj (Q p) (A p x)‖⁻¹ •
      (A p x - Optimization.metricProj (Q p) (A p x))
    refine ⟨InnerProductSpace.toDual ℝ Y u, ?_, InnerProductSpace.toDual ℝ X z, ?_, ?_⟩
    · rw [meritAQ_def]
      exact (mem_dualNormalCone_cthickening_inter_sphere_iff_eq_toDual (hQ p).1 (hQ p).2.1
        (hQ p).2.2 hAQ).mpr rfl
    · exact mem_dualNormalCone_inter_closedBall_iff_toDual.mpr (by simpa using hz)
    · rw [precomp_toDual_eq_toDual_adjoint, ← map_add]
      simp only [← ofReal_norm, LinearIsometryEquiv.norm_map, u]

/-- Equality between the general Banach-space quantity `tauC` and its Hilbert-space formulation
`tauCHilbert` under `(a₁)` for `C`. -/
theorem tauC_eq_tauCHilbert (C : P → Set X) (Q : P → Set Y) (A : P → X →L[ℝ] Y)
    (p₀ : P) (x₀ : X) (δ : ℝ)
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p)) :
    tauC C Q A p₀ x₀ δ = tauCHilbert C Q A p₀ x₀ δ := by
  rw [tauC_def, tauCHilbert_def]
  congr 1; ext s
  refine exists_congr fun p ↦ and_congr_right fun _ ↦
    exists_congr fun x ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun hC_pos ↦ ?_
  dsimp only
  constructor
  · rintro ⟨yStar, hyStar, zStar, hzStar, rfl⟩
    rw [mem_dualNormalCone_inter_closedBall_iff_toDual] at hyStar
    simp only [meritC_def] at hzStar
    rw [mem_dualNormalCone_cthickening_inter_sphere_iff_eq_toDual (hC p).1 (hC p).2.1
      (hC p).2.2 hC_pos] at hzStar
    refine ⟨(InnerProductSpace.toDual ℝ Y).symm yStar, hyStar, ?_⟩
    rw [hzStar, ← (InnerProductSpace.toDual ℝ Y).apply_symm_apply yStar,
      precomp_toDual_eq_toDual_adjoint, ← map_add]
    simp only [← ofReal_norm, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.symm_apply_apply]
  · rintro ⟨y, hy, rfl⟩
    let w : X := ‖x - Optimization.metricProj (C p) x‖⁻¹ •
      (x - Optimization.metricProj (C p) x)
    refine ⟨InnerProductSpace.toDual ℝ Y y, ?_, InnerProductSpace.toDual ℝ X w, ?_, ?_⟩
    · exact mem_dualNormalCone_inter_closedBall_iff_toDual.mpr (by simpa using hy)
    · rw [meritC_def]
      exact (mem_dualNormalCone_cthickening_inter_sphere_iff_eq_toDual (hC p).1 (hC p).2.1
        (hC p).2.2 hC_pos).mpr rfl
    · rw [precomp_toDual_eq_toDual_adjoint, ← map_add]
      simp only [← ofReal_norm, LinearIsometryEquiv.norm_map, w]

end HilbertRemark

/-! ### 1D examples illustrating the role of DRC -/

section OneDimExamples

private lemma neg_id_mem_dualNormalCone_Ici_sphere (a : ℝ) :
    (-ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) ∈
      VariationalAnalysis.dualNormalCone (Set.Ici a) a ∩ Metric.sphere 0 1 := by
  refine ⟨⟨le_rfl, fun y hy ↦ ?_⟩, ?_⟩
  · simp only [neg_apply, ContinuousLinearMap.id_apply]
    linarith [show a ≤ y from hy]
  · rw [Metric.mem_sphere, dist_zero_right, norm_neg, ContinuousLinearMap.norm_id]

private lemma smul_id_mem_dualNormalCone_Iic_closedBall {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (a : ℝ) :
    (c • ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) ∈
      VariationalAnalysis.dualNormalCone (Set.Iic a) a ∩ Metric.closedBall 0 1 := by
  refine ⟨⟨le_rfl, fun y hy ↦ ?_⟩, ?_⟩
  · simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hc0 (sub_nonpos.mpr hy)
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, ContinuousLinearMap.norm_id, mul_one,
      Real.norm_of_nonneg hc0]
    exact hc1

private lemma cthickening_Ici_of_nonneg {a r : ℝ} (hr : 0 ≤ r) :
    Metric.cthickening r (Set.Ici a) = Set.Ici (a - r) := by
  ext y
  rw [TauCeti.mem_cthickening_iff_infDist_le ⟨a, le_rfl⟩ hr, infDist_Ici_real]
  simp only [Set.mem_Ici, max_le_iff, sub_le_iff_le_add]
  exact ⟨fun ⟨h, _⟩ ↦ by linarith, fun h ↦ ⟨by linarith, hr⟩⟩

private lemma cthickening_Iic_of_nonneg {a r : ℝ} (hr : 0 ≤ r) :
    Metric.cthickening r (Set.Iic a) = Set.Iic (a + r) := by
  ext y
  rw [TauCeti.mem_cthickening_iff_infDist_le ⟨a, le_rfl⟩ hr, infDist_Iic_real]
  simp only [Set.mem_Iic, max_le_iff, sub_le_iff_le_add]
  exact ⟨fun ⟨h, _⟩ ↦ by linarith, fun h ↦ ⟨by linarith, hr⟩⟩

/-- Failure of local solvability near `(0, 0)` when DRC fails (`tauAQ = 0`, `solMap p = ∅` for
all `p > 0`). -/
theorem ex31_nonexistence :
    let C : Set.Ici (0 : ℝ) → Set ℝ := fun p ↦ Set.Iic (-(p : ℝ))
    let Q : Set.Ici (0 : ℝ) → Set ℝ := fun p ↦ Set.Ici (p : ℝ)
    let A : Set.Ici (0 : ℝ) → ℝ →L[ℝ] ℝ :=
      fun p ↦ ((p : ℝ) + 1 / 2) • ContinuousLinearMap.id ℝ ℝ
    let p₀ : Set.Ici (0 : ℝ) := ⟨0, le_rfl⟩
    (∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p)) ∧
    (∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p)) ∧
    (p₀, (0 : ℝ)) ∈ SetValuedMap.graph (solMap C Q A) ∧
    IsLscMultiAt C p₀ 0 ∧
    IsLscMultiAt Q p₀ (A p₀ 0) ∧
    ContinuousAt (fun p ↦ A p 0) p₀ ∧
    (∀ p : Set.Ici (0 : ℝ), 0 < (p : ℝ) → solMap C Q A p = ∅) ∧
    (∀ δ > 0, drcModulus C Q A p₀ 0 δ = 0) := by
  intro C Q A p₀
  refine ⟨fun p ↦ ⟨⟨-(p : ℝ), le_rfl⟩, isClosed_Iic, convex_Iic _⟩,
    fun p ↦ ⟨⟨(p : ℝ), le_rfl⟩, isClosed_Ici, convex_Ici _⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [C, Q, A, p₀]
  · refine ⟨by simp [C, p₀], fun ε hε ↦ ⟨ε / 2, half_pos hε, fun p hp ↦ ⟨-(p : ℝ),
      le_rfl, ?_⟩⟩⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_nonneg p.2]
    rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq,
      show (p₀ : ℝ) = 0 from rfl, sub_zero, abs_of_nonneg p.2] at hp
    linarith
  · refine ⟨by simp [Q, A, p₀], fun ε hε ↦ ⟨ε / 2, half_pos hε, fun p hp ↦ ⟨(p : ℝ),
      le_rfl, ?_⟩⟩⟩
    rw [Metric.mem_ball, show A p₀ 0 = 0 by simp [A], dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg p.2]
    rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq,
      show (p₀ : ℝ) = 0 from rfl, sub_zero, abs_of_nonneg p.2] at hp
    linarith
  · have hconst : (fun p : Set.Ici (0 : ℝ) ↦ A p 0) = fun _ ↦ (0 : ℝ) :=
      funext fun p ↦ by simp [A]
    rw [hconst]
    exact continuousAt_const
  · intro p hp
    ext x
    simp only [mem_solMap_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxC hxQ
    have hx_le : x ≤ -(p : ℝ) := hxC
    have hx_ge : (p : ℝ) ≤ ((p : ℝ) + 1 / 2) * x := by simpa [A, Q] using hxQ
    nlinarith [show (0 : ℝ) < p from hp]
  · intro δ hδ
    set pVal : ℝ := min (δ / 2) (1 / 4)
    have hpVal_pos : 0 < pVal := lt_min (half_pos hδ) (by norm_num)
    let p : Set.Ici (0 : ℝ) := ⟨pVal, hpVal_pos.le⟩
    have hp_ball : p ∈ Metric.ball p₀ δ := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hpVal_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hx_ball : (-pVal) ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos hpVal_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hAx_lt : A p (-pVal) < pVal := by
      rw [show A p (-pVal) = ((p : ℝ) + 1 / 2) * (-pVal) by simp [A]]
      nlinarith
    have hAQ_pos : 0 < meritAQ Q A p (-pVal) := by
      rw [meritAQ_def, infDist_Ici_real]
      exact lt_max_of_lt_left (sub_pos.mpr hAx_lt)
    have hAQ_eq : (p : ℝ) - meritAQ Q A p (-pVal) = A p (-pVal) := by
      rw [meritAQ_def, infDist_Ici_real, max_eq_left (sub_nonneg.mpr hAx_lt.le)]
      ring
    have hyStar : (-ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) ∈
        VariationalAnalysis.dualNormalCone (Metric.cthickening (meritAQ Q A p (-pVal)) (Q p))
          (A p (-pVal)) ∩ Metric.sphere 0 1 := by
      rw [show Q p = Set.Ici (p : ℝ) from rfl, cthickening_Ici_of_nonneg meritAQ_nonneg, hAQ_eq]
      exact neg_id_mem_dualNormalCone_Ici_sphere (A p (-pVal))
    have hc_eq : meritC C p (-pVal) = 0 := by
      rw [meritC_def, Metric.infDist_zero_of_mem (by simp [C, p])]
    have hzStar : (((p : ℝ) + 1 / 2) • ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) ∈
        VariationalAnalysis.dualNormalCone (Metric.cthickening (meritC C p (-pVal)) (C p))
          (-pVal) ∩ Metric.closedBall 0 1 := by
      rw [hc_eq, show C p = Set.Iic (-(p : ℝ)) from rfl, cthickening_Iic_of_nonneg le_rfl,
        add_zero]
      exact smul_id_mem_dualNormalCone_Iic_closedBall (by positivity)
        (by have : pVal ≤ 1 / 4 := min_le_right _ _; dsimp only [p]; linarith) (-pVal)
    have hsum0 : ContinuousLinearMap.precomp ℝ (A p)
        (-ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) +
        (((p : ℝ) + 1 / 2) • ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) = 0 :=
      ContinuousLinearMap.ext fun v ↦ by simp [A]
    have htauAQ0 : tauAQ C Q A p₀ 0 δ = 0 := by
      rw [← nonpos_iff_eq_zero]
      refine (tauAQ_le_of_mem hp_ball hx_ball hAQ_pos hyStar hzStar).trans_eq ?_
      rw [hsum0, eNorm_zero]
    rw [drcModulus_def, htauAQ0, min_eq_left zero_le]

/-- Failure of the error bound despite solvability near `0` when DRC fails (`tauAQ = 0`,
`tauC = ⊤`). -/
theorem ex32_no_errorBound :
    let C : Set.Ici (0 : ℝ) → Set ℝ := fun _ ↦ Set.univ
    let Q : Set.Ici (0 : ℝ) → Set ℝ := fun p ↦ Set.Ici ((p : ℝ) ^ 2)
    let A : Set.Ici (0 : ℝ) → ℝ →L[ℝ] ℝ := fun p ↦ (p : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let p₀ : Set.Ici (0 : ℝ) := ⟨0, le_rfl⟩
    (∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p)) ∧
    (∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p)) ∧
    (p₀, (0 : ℝ)) ∈ SetValuedMap.graph (solMap C Q A) ∧
    IsLscMultiAt C p₀ 0 ∧
    IsLscMultiAt Q p₀ (A p₀ 0) ∧
    ContinuousAt (fun p ↦ A p 0) p₀ ∧
    (∀ η > 0, ∀ ζ > 0, ∀ σ > 0, ∃ p ∈ Metric.closedBall p₀ ζ,
      σ * meritFun C Q A p 0 < Metric.infDist 0 (solMap C Q A p)) ∧
    (∀ δ > 0, tauC C Q A p₀ 0 δ = ⊤ ∧ tauAQ C Q A p₀ 0 δ = 0) := by
  intro C Q A p₀
  refine ⟨fun _ ↦ ⟨⟨0, Set.mem_univ _⟩, isClosed_univ, convex_univ⟩,
    fun p ↦ ⟨⟨(p : ℝ) ^ 2, le_rfl⟩, isClosed_Ici, convex_Ici _⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [C, Q, A, p₀]
  · refine ⟨Set.mem_univ _, fun ε hε ↦ ⟨1, zero_lt_one, fun _ _ ↦ ⟨0, Set.mem_univ _, by
      simpa using hε⟩⟩⟩
  · refine ⟨by simp [Q, A, p₀], fun ε hε ↦ ⟨min (ε / 2) 1, by positivity, fun p hp ↦
      ⟨(p : ℝ) ^ 2, le_rfl, ?_⟩⟩⟩
    rw [Metric.mem_ball, show A p₀ 0 = 0 by simp [A], dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
    rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq,
      show (p₀ : ℝ) = 0 from rfl, sub_zero, abs_of_nonneg p.2] at hp
    have hp1 : (p : ℝ) ≤ 1 := hp.trans (min_le_right _ _)
    have hp2 : (p : ℝ) ≤ ε / 2 := hp.trans (min_le_left _ _)
    nlinarith [show (0 : ℝ) ≤ p from p.2]
  · have hconst : (fun p : Set.Ici (0 : ℝ) ↦ A p 0) = fun _ ↦ (0 : ℝ) :=
      funext fun p ↦ by simp [A]
    rw [hconst]
    exact continuousAt_const
  · intro η _ ζ hζ σ hσ
    set pVal : ℝ := min (ζ / 2) (1 / (2 * σ))
    have hpVal_pos : 0 < pVal := lt_min (half_pos hζ) (by positivity)
    let p : Set.Ici (0 : ℝ) := ⟨pVal, hpVal_pos.le⟩
    refine ⟨p, ?_, ?_⟩
    · rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hpVal_pos]
      exact (min_le_left _ _).trans (half_lt_self hζ).le
    · have hsol_eq : solMap C Q A p = Set.Ici pVal := by
        ext x
        simp only [mem_solMap_iff, C, Set.mem_univ, true_and, Q, Set.mem_Ici, A,
          smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
      have hinf : Metric.infDist 0 (solMap C Q A p) = pVal := by
        rw [hsol_eq, infDist_Ici_real, sub_zero, max_eq_left hpVal_pos.le]
      have hmerit : meritFun C Q A p 0 = pVal ^ 2 := by
        rw [meritFun_def, show C p = Set.univ from rfl,
          Metric.infDist_zero_of_mem (Set.mem_univ _), add_zero,
          show Q p = Set.Ici (pVal ^ 2) from rfl, show A p 0 = 0 by simp [A],
          infDist_Ici_real, sub_zero, max_eq_left (sq_nonneg _)]
      rw [hinf, hmerit]
      have hsp : σ * pVal ≤ 1 / 2 := by
        have hle : pVal ≤ 1 / (2 * σ) := min_le_right _ _
        calc σ * pVal ≤ σ * (1 / (2 * σ)) := mul_le_mul_of_nonneg_left hle hσ.le
          _ = 1 / 2 := by field_simp [hσ.ne']
      nlinarith
  · intro δ hδ
    refine ⟨tauC_eq_top_of_eq_univ C (fun _ ↦ rfl) Q A p₀ 0 δ, ?_⟩
    rw [← nonpos_iff_eq_zero]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    set pVal : ℝ := min (δ / 2) (ε : ℝ)
    have hpVal_pos : 0 < pVal := lt_min (half_pos hδ) (NNReal.coe_pos.mpr hε)
    let p : Set.Ici (0 : ℝ) := ⟨pVal, hpVal_pos.le⟩
    have hp_ball : p ∈ Metric.ball p₀ δ := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hpVal_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hx_ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ
    have hAQ_eq : meritAQ Q A p 0 = pVal ^ 2 := by
      rw [meritAQ_def, show A p 0 = 0 by simp [A], show Q p = Set.Ici (pVal ^ 2) from rfl,
        infDist_Ici_real, sub_zero, max_eq_left (sq_nonneg _)]
    have hAQ_pos : 0 < meritAQ Q A p 0 := by rw [hAQ_eq]; positivity
    have hyStar : (-ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) ∈
        VariationalAnalysis.dualNormalCone (Metric.cthickening (meritAQ Q A p 0) (Q p))
          (A p 0) ∩ Metric.sphere 0 1 := by
      rw [hAQ_eq, show Q p = Set.Ici (pVal ^ 2) from rfl,
        cthickening_Ici_of_nonneg (sq_nonneg _), sub_self, show A p 0 = 0 by simp [A]]
      exact neg_id_mem_dualNormalCone_Ici_sphere 0
    have hzStar := zero_mem_dualNormalCone_cthickening_univ C (fun _ ↦ rfl) p 0
    refine (tauAQ_le_of_mem hp_ball hx_ball hAQ_pos hyStar hzStar).trans ?_
    have hpre : ContinuousLinearMap.precomp ℝ (A p)
        (-ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) + 0 =
        (-pVal) • ContinuousLinearMap.id ℝ ℝ :=
      ContinuousLinearMap.ext fun v ↦ by simp [A, p]
    rw [hpre, ← ofReal_norm, norm_smul, ContinuousLinearMap.norm_id, mul_one,
      Real.norm_eq_abs, abs_neg, abs_of_pos hpVal_pos, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

/-- Positive example satisfying DRC (`tauAQ = 1`, `tauC = ⊤`, `drcModulus = 1`) and the global
linear error bound with constant `1`. -/
theorem ex33_drc_errorBound :
    let C : Set.Ici (0 : ℝ) → Set ℝ := fun _ ↦ Set.univ
    let Q : Set.Ici (0 : ℝ) → Set ℝ := fun p ↦ Set.Ici (p : ℝ)
    let A : Set.Ici (0 : ℝ) → ℝ →L[ℝ] ℝ :=
      fun p ↦ ((p : ℝ) + 1) • ContinuousLinearMap.id ℝ ℝ
    let p₀ : Set.Ici (0 : ℝ) := ⟨0, le_rfl⟩
    (∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p)) ∧
    (∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p)) ∧
    (∀ p x, Metric.infDist x (solMap C Q A p) ≤ meritFun C Q A p x) ∧
    (∀ δ > 0, tauAQ C Q A p₀ 0 δ = 1 ∧ tauC C Q A p₀ 0 δ = ⊤ ∧
      drcModulus C Q A p₀ 0 δ = 1) := by
  intro C Q A p₀
  refine ⟨fun _ ↦ ⟨⟨0, Set.mem_univ _⟩, isClosed_univ, convex_univ⟩,
    fun p ↦ ⟨⟨(p : ℝ), le_rfl⟩, isClosed_Ici, convex_Ici _⟩, ?_, ?_⟩
  · intro p x
    have hsol_eq : solMap C Q A p = Set.Ici ((p : ℝ) / ((p : ℝ) + 1)) := by
      ext z
      simp only [mem_solMap_iff, C, Set.mem_univ, true_and, Q, Set.mem_Ici, A,
        smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      have hp1 : 0 < (p : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ p from p.2]
      exact (div_le_iff₀' hp1).symm
    have hmerit_eq : meritFun C Q A p x = max ((p : ℝ) - ((p : ℝ) + 1) * x) 0 := by
      rw [meritFun_def, show C p = Set.univ from rfl,
        Metric.infDist_zero_of_mem (Set.mem_univ _), add_zero,
        show Q p = Set.Ici (p : ℝ) from rfl, show A p x = ((p : ℝ) + 1) * x by simp [A],
        infDist_Ici_real]
    rw [hsol_eq, infDist_Ici_real, hmerit_eq]
    have hp1 : 0 < (p : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ p from p.2]
    rcases le_or_gt ((p : ℝ) / ((p : ℝ) + 1)) x with hle | hlt
    · rw [max_eq_right (sub_nonpos.mpr hle)]
      exact le_max_right _ _
    · have h1 : (p : ℝ) / ((p : ℝ) + 1) - x ≤ (p : ℝ) - ((p : ℝ) + 1) * x := by
        have hdiff : ((p : ℝ) - ((p : ℝ) + 1) * x) - ((p : ℝ) / ((p : ℝ) + 1) - x) =
            (p : ℝ) * ((p : ℝ) / ((p : ℝ) + 1) - x) := by
          field_simp [hp1.ne']
          ring
        nlinarith [show (0 : ℝ) ≤ p from p.2, sub_pos.mpr hlt]
      exact max_le (h1.trans (le_max_left _ _)) (le_max_right _ _)
  · intro δ hδ
    have hC_top := tauC_eq_top_of_eq_univ C (fun _ ↦ rfl) Q A p₀ 0 δ
    have htauAQ_ge : 1 ≤ tauAQ C Q A p₀ 0 δ := by
      rw [le_tauAQ_iff]
      intro p _ x _ _ yStar hyStar zStar hzStar
      have hz0 := eq_zero_of_mem_dualNormalCone_cthickening_univ hzStar fun _ ↦ rfl
      have hy_norm : ‖yStar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hyStar.2
      have hpre : ContinuousLinearMap.precomp ℝ (A p) yStar = ((p : ℝ) + 1) • yStar :=
        ContinuousLinearMap.ext fun v ↦ by simp [A]
      rw [hz0, add_zero, hpre, ← ofReal_norm, norm_smul, hy_norm, mul_one,
        Real.norm_of_nonneg (by linarith [show (0 : ℝ) ≤ p from p.2]), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [show (0 : ℝ) ≤ p from p.2])
    have htauAQ_le : tauAQ C Q A p₀ 0 δ ≤ 1 := by
      let x : ℝ := -min (δ / 2) 1
      have hx_neg : x < 0 := by dsimp only [x]; linarith [lt_min (half_pos hδ) zero_lt_one]
      have hx_ball : x ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, show x = -min (δ / 2) 1 from rfl,
          abs_neg, abs_of_pos (lt_min (half_pos hδ) zero_lt_one)]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hAx : A p₀ x = x := by simp [A, p₀]
      have hAQ_eq : meritAQ Q A p₀ x = -x := by
        rw [meritAQ_def, hAx, show Q p₀ = Set.Ici (0 : ℝ) from rfl, infDist_Ici_real, zero_sub,
          max_eq_left (neg_nonneg.mpr hx_neg.le)]
      have hAQ_pos : 0 < meritAQ Q A p₀ x := by rw [hAQ_eq]; linarith
      have hyStar : (-ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) ∈
          VariationalAnalysis.dualNormalCone (Metric.cthickening (meritAQ Q A p₀ x) (Q p₀))
            (A p₀ x) ∩ Metric.sphere 0 1 := by
        rw [hAQ_eq, show Q p₀ = Set.Ici (0 : ℝ) from rfl,
          cthickening_Ici_of_nonneg (neg_nonneg.mpr hx_neg.le), zero_sub, neg_neg, hAx]
        exact neg_id_mem_dualNormalCone_Ici_sphere x
      have hzStar := zero_mem_dualNormalCone_cthickening_univ C (fun _ ↦ rfl) p₀ x
      refine (tauAQ_le_of_mem (Metric.mem_ball_self hδ) hx_ball hAQ_pos hyStar hzStar).trans_eq ?_
      have hpre : ContinuousLinearMap.precomp ℝ (A p₀)
          (-ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) + 0 =
          -ContinuousLinearMap.id ℝ ℝ :=
        ContinuousLinearMap.ext fun v ↦ by simp [A, p₀]
      rw [hpre, eNorm_neg, ← ofReal_norm, ContinuousLinearMap.norm_id, ENNReal.ofReal_one]
    have htauAQ : tauAQ C Q A p₀ 0 δ = 1 := le_antisymm htauAQ_le htauAQ_ge
    refine ⟨htauAQ, hC_top, ?_⟩
    rw [drcModulus_def, htauAQ, hC_top, min_eq_left le_top]

end OneDimExamples

/-! ### Subtransversality and metric subregularity alternative -/

section SubtransversalityAlternative

/-- Metric subregularity of a set-valued map `F : X → Set Y` at `(x₀, y₀) ∈ graph F`, using
`Metric.infEDist` so empty values `F x = ∅` carry infinite distance `+∞`. -/
def IsSubregularAt {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (F : X → Set Y) (x₀ : X) (y₀ : Y) : Prop :=
  (x₀, y₀) ∈ SetValuedMap.graph F ∧
    ∃ κ > 0, ∃ δ > 0, ∀ x ∈ Metric.closedBall x₀ δ,
      Metric.infEDist x {z | y₀ ∈ F z} ≤ ENNReal.ofReal κ * Metric.infEDist y₀ (F x)

/-- Definitional unfolding of `IsSubregularAt`. -/
theorem isSubregularAt_def {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (F : X → Set Y) (x₀ : X) (y₀ : Y) :
    IsSubregularAt F x₀ y₀ =
      ((x₀, y₀) ∈ SetValuedMap.graph F ∧
        ∃ κ > 0, ∃ δ > 0, ∀ x ∈ Metric.closedBall x₀ δ,
          Metric.infEDist x {z | y₀ ∈ F z} ≤ ENNReal.ofReal κ * Metric.infEDist y₀ (F x)) := rfl

/-- Logical characterization of `IsSubregularAt`. -/
@[simp, grind =]
theorem isSubregularAt_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {F : X → Set Y} {x₀ : X} {y₀ : Y} :
    IsSubregularAt F x₀ y₀ ↔
      (x₀, y₀) ∈ SetValuedMap.graph F ∧
        ∃ κ > 0, ∃ δ > 0, ∀ x ∈ Metric.closedBall x₀ δ,
          Metric.infEDist x {z | y₀ ∈ F z} ≤ ENNReal.ofReal κ * Metric.infEDist y₀ (F x) := Iff.rfl

/-- Graph membership from `IsSubregularAt`. -/
theorem IsSubregularAt.mem_graph {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {F : X → Set Y} {x₀ : X} {y₀ : Y} (h : IsSubregularAt F x₀ y₀) :
    (x₀, y₀) ∈ SetValuedMap.graph F := h.1

/-- Real `Metric.infDist` characterization of `IsSubregularAt` when `F` has nonempty values on a
neighborhood of `x₀`. -/
theorem isSubregularAt_iff_infDist {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {F : X → Set Y} {x₀ : X} {y₀ : Y}
    (hne : ∃ r > 0, ∀ x ∈ Metric.closedBall x₀ r, (F x).Nonempty) :
    IsSubregularAt F x₀ y₀ ↔
      (x₀, y₀) ∈ SetValuedMap.graph F ∧
        ∃ κ > 0, ∃ δ > 0, ∀ x ∈ Metric.closedBall x₀ δ,
          Metric.infDist x {z | y₀ ∈ F z} ≤ κ * Metric.infDist y₀ (F x) := by
  rcases hne with ⟨r, hr, hFne⟩
  constructor
  · rintro ⟨hgph, κ, hκ, δ, hδ, hsub⟩
    refine ⟨hgph, κ, hκ, min δ r, lt_min hδ hr, fun x hx ↦ ?_⟩
    have hFx_ne : (F x).Nonempty :=
      hFne x (Metric.closedBall_subset_closedBall (min_le_right _ _) hx)
    have hineq := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Metric.infEDist_ne_top hFx_ne))
      (hsub x (Metric.closedBall_subset_closedBall (min_le_left _ _) hx))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ.le] at hineq
  · rintro ⟨hgph, κ, hκ, δ, hδ, hsub⟩
    refine ⟨hgph, κ, hκ, min δ r, lt_min hδ hr, fun x hx ↦ ?_⟩
    have hpre_ne : ({z : X | y₀ ∈ F z}).Nonempty := ⟨x₀, SetValuedMap.mem_graph_iff.mp hgph⟩
    have hFx_ne : (F x).Nonempty :=
      hFne x (Metric.closedBall_subset_closedBall (min_le_right _ _) hx)
    have hineq := hsub x (Metric.closedBall_subset_closedBall (min_le_left _ _) hx)
    change (Metric.infEDist x {z | y₀ ∈ F z}).toReal ≤
      κ * (Metric.infEDist y₀ (F x)).toReal at hineq
    rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hpre_ne),
      ← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hFx_ne),
      ← ENNReal.ofReal_mul hκ.le]
    exact ENNReal.ofReal_le_ofReal hineq

private lemma infDist_univ_prod_singleton {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (x : X) (y y₀ : Y) :
    Metric.infDist (x, y) (Set.univ ×ˢ ({y₀} : Set Y)) = dist y y₀ := by
  refine le_antisymm ?_ ((Metric.le_infDist
    ⟨(x, y₀), Set.mem_prod.mpr ⟨Set.mem_univ x, Set.mem_singleton y₀⟩⟩).mpr ?_)
  · have hmem : (x, y₀) ∈ Set.univ ×ˢ ({y₀} : Set Y) :=
      Set.mem_prod.mpr ⟨Set.mem_univ x, Set.mem_singleton y₀⟩
    refine (Metric.infDist_le_dist_of_mem hmem).trans_eq ?_
    simp [Prod.dist_eq, dist_self]
  · rintro ⟨u, v⟩ ⟨_, rfl⟩
    rw [Prod.dist_eq]
    exact le_max_right _ _

private lemma infDist_graph_inter_univ_prod_singleton {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {F : X → Set Y} {y₀ : Y} (hne : ({z : X | y₀ ∈ F z}).Nonempty) (x : X) (y : Y) :
    Metric.infDist (x, y) (SetValuedMap.graph F ∩ (Set.univ ×ˢ {y₀})) =
      max (Metric.infDist x {z | y₀ ∈ F z}) (dist y y₀) := by
  have hinter_ne : (SetValuedMap.graph F ∩ (Set.univ ×ˢ {y₀})).Nonempty :=
    let ⟨z, hz⟩ := hne; ⟨(z, y₀), ⟨hz, Set.mem_univ z, rfl⟩⟩
  refine le_antisymm (real_le_of_forall_pos_le_add fun ε hε ↦ ?_)
    ((Metric.le_infDist hinter_ne).mpr ?_)
  · obtain ⟨u, hu, hdu⟩ := (Metric.infDist_lt_iff hne).mp
      (lt_add_of_pos_right (Metric.infDist x {z | y₀ ∈ F z}) hε)
    have humem : (u, y₀) ∈ SetValuedMap.graph F ∩ (Set.univ ×ˢ {y₀}) :=
      ⟨hu, Set.mem_univ u, rfl⟩
    refine (Metric.infDist_le_dist_of_mem humem).trans ?_
    rw [Prod.dist_eq]
    exact max_le (hdu.le.trans (add_le_add_left
      (le_max_left (Metric.infDist x {z | y₀ ∈ F z}) (dist y y₀)) ε))
      ((le_max_right _ _).trans (le_add_of_nonneg_right hε.le))
  · rintro ⟨u, v⟩ ⟨huF, _, rfl⟩
    rw [Prod.dist_eq]
    exact max_le (le_trans (Metric.infDist_le_dist_of_mem huF) (le_max_left _ _)) (le_max_right _ _)

/-- Equivalence between metric subregularity of `F` at `(x₀, y₀) ∈ graph F` and local
subtransversality of `SetValuedMap.graph F` and `Set.univ ×ˢ {y₀}` at `(x₀, y₀)`. -/
theorem isSubregularAt_iff_areSubtransversalAt_graph {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {F : X → Set Y} {x₀ : X} {y₀ : Y} (hgph : (x₀, y₀) ∈ SetValuedMap.graph F) :
    IsSubregularAt F x₀ y₀ ↔
      VariationalAnalysis.AreSubtransversalAt (SetValuedMap.graph F) (Set.univ ×ˢ {y₀})
        (x₀, y₀) := by
  have hx₀F : y₀ ∈ F x₀ := SetValuedMap.mem_graph_iff.mp hgph
  have hpre_ne : ({z : X | y₀ ∈ F z}).Nonempty := ⟨x₀, hx₀F⟩
  have hS₁_ne : (SetValuedMap.graph F).Nonempty := ⟨(x₀, y₀), hgph⟩
  rw [isSubregularAt_iff, VariationalAnalysis.areSubtransversalAt_iff]
  constructor
  · rintro ⟨_, κ, hκ, δ, hδ, hsub⟩
    refine ⟨1 + κ, by positivity, δ / 2, half_pos hδ, fun ⟨x, y⟩ hxy ↦ ?_⟩
    rw [infDist_graph_inter_univ_prod_singleton hpre_ne, infDist_univ_prod_singleton]
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hxy
    refine real_le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨⟨u, v⟩, huv, hduv⟩ := (Metric.infDist_lt_iff hS₁_ne).mp
      (lt_add_of_pos_right (Metric.infDist (x, y) (SetValuedMap.graph F))
        (div_pos hε (by positivity : 0 < 1 + κ)))
    have hpt : max (Metric.infDist x {z | y₀ ∈ F z}) (dist y y₀) ≤
        (1 + κ) * (dist (x, y) (u, v) + dist y y₀) := by
      rcases lt_or_ge (δ / 2) (dist (x, y) (u, v)) with hfar | hnear
      · have hdist0 : dist (x, y) (x₀, y₀) ≤ δ / 2 := by
          rw [Prod.dist_eq, max_le_iff]; exact hxy
        have hle0 : max (Metric.infDist x {z | y₀ ∈ F z}) (dist y y₀) ≤ δ / 2 := by
          rw [← infDist_graph_inter_univ_prod_singleton hpre_ne]
          have hmem0 : (x₀, y₀) ∈ SetValuedMap.graph F ∩ (Set.univ ×ˢ {y₀}) :=
            ⟨hgph, Set.mem_univ x₀, Set.mem_singleton y₀⟩
          exact (Metric.infDist_le_dist_of_mem hmem0).trans hdist0
        have h1k : (1 : ℝ) ≤ 1 + κ := le_add_of_nonneg_right hκ.le
        calc max (Metric.infDist x {z | y₀ ∈ F z}) (dist y y₀)
            ≤ dist (x, y) (u, v) := hle0.trans hfar.le
          _ ≤ 1 * (dist (x, y) (u, v) + dist y y₀) := by linarith [dist_nonneg (x := y) (y := y₀)]
          _ ≤ (1 + κ) * (dist (x, y) (u, v) + dist y y₀) :=
              mul_le_mul_of_nonneg_right h1k (add_nonneg dist_nonneg dist_nonneg)
      · have hxu : dist x u ≤ δ / 2 := by
          rw [Prod.dist_eq] at hnear
          exact (le_max_left _ _).trans hnear
        have hu_ball : u ∈ Metric.closedBall x₀ δ := by
          rw [Metric.mem_closedBall]
          calc dist u x₀ ≤ dist u x + dist x x₀ := dist_triangle u x x₀
            _ ≤ δ / 2 + δ / 2 := by rw [dist_comm u x]; exact add_le_add hxu hxy.1
            _ = δ := add_halves δ
        have hFu_ne : (F u).Nonempty := ⟨v, huv⟩
        have hsub_real := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Metric.infEDist_ne_top hFu_ne))
          (hsub u hu_ball)
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ.le] at hsub_real
        change Metric.infDist u {z | y₀ ∈ F z} ≤ κ * Metric.infDist y₀ (F u) at hsub_real
        have hvu : v ∈ F u := huv
        have hinf_y₀ : Metric.infDist y₀ (F u) ≤ dist y y₀ + dist y v :=
          (Metric.infDist_le_dist_of_mem hvu).trans (by
            rw [dist_comm y y₀]; exact dist_triangle y₀ y v)
        have hinf_x : Metric.infDist x {z | y₀ ∈ F z} ≤
            dist x u + κ * (dist y y₀ + dist y v) := by
          have htri := Metric.infDist_le_infDist_add_dist (x := x) (y := u) (s := {z | y₀ ∈ F z})
          linarith [htri, hsub_real, mul_le_mul_of_nonneg_left hinf_y₀ hκ.le]
        have hdxu : dist x u ≤ dist (x, y) (u, v) := by rw [Prod.dist_eq]; exact le_max_left _ _
        have hdyv : dist y v ≤ dist (x, y) (u, v) := by rw [Prod.dist_eq]; exact le_max_right _ _
        have hsum_le : dist x u + κ * (dist y y₀ + dist y v) ≤
            (1 + κ) * (dist (x, y) (u, v) + dist y y₀) := by
          linarith [hdxu, mul_le_mul_of_nonneg_left hdyv hκ.le,
            dist_nonneg (x := y) (y := y₀)]
        have hy_le : dist y y₀ ≤ (1 + κ) * (dist (x, y) (u, v) + dist y y₀) :=
          (le_add_of_nonneg_left (dist_nonneg (x := (x, y)) (y := (u, v)))).trans
            (le_mul_of_one_le_left (add_nonneg dist_nonneg dist_nonneg)
              (le_add_of_nonneg_right hκ.le))
        exact max_le (hinf_x.trans hsum_le) hy_le
    have heps : (1 + κ) * (ε / (1 + κ)) = ε := mul_div_cancel₀ ε (by positivity)
    calc max (Metric.infDist x {z | y₀ ∈ F z}) (dist y y₀)
        ≤ (1 + κ) * (dist (x, y) (u, v) + dist y y₀) := hpt
      _ ≤ (1 + κ) * (Metric.infDist (x, y) (SetValuedMap.graph F) + dist y y₀ +
            ε / (1 + κ)) :=
          mul_le_mul_of_nonneg_left (by linarith [hduv]) (by positivity)
      _ = (1 + κ) * (Metric.infDist (x, y) (SetValuedMap.graph F) + dist y y₀) + ε := by
          rw [mul_add, heps]
  · rintro ⟨κ, hκ, δ, hδ, hbound⟩
    refine ⟨hgph, κ, hκ, δ, hδ, fun x hx ↦ ?_⟩
    rcases (F x).eq_empty_or_nonempty with hemp | hFx_ne
    · rw [hemp, Metric.infEDist_empty,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hκ).ne']
      exact le_top
    · have hxy : (x, y₀) ∈ Metric.closedBall (x₀, y₀) δ := by
        rw [Metric.mem_closedBall, Prod.dist_eq, dist_self]
        exact max_le (Metric.mem_closedBall.mp hx) hδ.le
      have hb := hbound (x, y₀) hxy
      rw [infDist_graph_inter_univ_prod_singleton hpre_ne, infDist_univ_prod_singleton, dist_self,
        add_zero, max_eq_left Metric.infDist_nonneg] at hb
      have hgraph_le : Metric.infDist (x, y₀) (SetValuedMap.graph F) ≤ Metric.infDist y₀ (F x) := by
        refine (Metric.le_infDist hFx_ne).mpr fun v hv ↦ ?_
        have hmem : (x, v) ∈ SetValuedMap.graph F := hv
        exact (Metric.infDist_le_dist_of_mem hmem).trans_eq (by simp [Prod.dist_eq, dist_self])
      have hreal : Metric.infDist x {z | y₀ ∈ F z} ≤ κ * Metric.infDist y₀ (F x) :=
        hb.trans (mul_le_mul_of_nonneg_left hgraph_le hκ.le)
      change Metric.infEDist x {z | y₀ ∈ F z} ≤ ENNReal.ofReal κ * Metric.infEDist y₀ (F x)
      rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hpre_ne),
        ← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hFx_ne),
        ← ENNReal.ofReal_mul hκ.le]
      exact ENNReal.ofReal_le_ofReal hreal

private lemma infDist_zero_image_sub_eq {Y : Type*} [NormedAddCommGroup Y]
    (y : Y) (S : Set Y) :
    Metric.infDist (0 : Y) ((fun q ↦ y - q) '' S) = Metric.infDist y S := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · refine le_antisymm ((Metric.le_infDist hSne).mpr fun q hq ↦ ?_)
      ((Metric.le_infDist (hSne.image _)).mpr ?_)
    · exact (Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem _ hq)).trans_eq
        (by simp [dist_eq_norm, norm_sub_rev])
    · rintro _ ⟨q, hq, rfl⟩
      exact (Metric.infDist_le_dist_of_mem hq).trans_eq (by simp [dist_eq_norm, norm_sub_rev])

/-- **Subtransversality error bound**: under uniform subtransversality of `C p` and
`(A p) ⁻¹' Q p` with constant `α > 0` and uniform metric subregularity of `x ↦ A p x - Q p` with
any constant `κ : ℝ`, `solMap C Q A p` satisfies the error bound with the corrected factor
`α⁻¹ * max 1 κ`. -/
theorem solMap_errorBound_of_subtransversal {P X Y : Type*} [MetricSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    {α κ ζ η δ : ℝ} (hζ : 0 < ζ) (hη : 0 < η) (hδ : 0 < δ) (hα : 0 < α)
    (hne : ∀ p ∈ Metric.closedBall p₀ ζ, (solMap C Q A p ∩ Metric.closedBall x₀ η).Nonempty)
    (hsubtrans : ∀ p ∈ Metric.closedBall p₀ ζ, ∀ x ∈ Metric.closedBall x₀ δ,
      α * Metric.infDist x (C p ∩ (A p) ⁻¹' Q p) ≤
        max (Metric.infDist x (C p)) (Metric.infDist x ((A p) ⁻¹' Q p)))
    (hsubreg : ∀ p ∈ Metric.closedBall p₀ ζ, ∀ x ∈ Metric.closedBall x₀ δ,
      Metric.infDist x ((A p) ⁻¹' Q p) ≤ κ * Metric.infDist 0 ((fun q ↦ A p x - q) '' Q p)) :
    ∃ η' > 0, ∃ ζ' > 0,
      (∀ p ∈ Metric.closedBall p₀ ζ', (solMap C Q A p ∩ Metric.closedBall x₀ η).Nonempty) ∧
      (∀ p ∈ Metric.closedBall p₀ ζ', ∀ x ∈ Metric.closedBall x₀ η',
        Metric.infEDist x (solMap C Q A p) ≤
          ENNReal.ofReal (α⁻¹ * max 1 κ) * ENNReal.ofReal (meritFun C Q A p x)) := by
  refine ⟨min η δ, lt_min hη hδ, ζ, hζ, hne, fun p hp x hx ↦ ?_⟩
  have hsol_ne : (solMap C Q A p).Nonempty := (hne p hp).mono Set.inter_subset_left
  have hxδ : x ∈ Metric.closedBall x₀ δ :=
    Metric.closedBall_subset_closedBall (min_le_right _ _) hx
  have h1 := hsubtrans p hp x hxδ
  rw [← solMap_eq_inter_preimage] at h1
  have h2 := hsubreg p hp x hxδ
  rw [infDist_zero_image_sub_eq] at h2
  have hmax : max (Metric.infDist x (C p)) (Metric.infDist x ((A p) ⁻¹' Q p)) ≤
      Metric.infDist x (C p) + Metric.infDist x ((A p) ⁻¹' Q p) :=
    max_le (le_add_of_nonneg_right Metric.infDist_nonneg)
      (le_add_of_nonneg_left Metric.infDist_nonneg)
  have hcomb : Metric.infDist x (C p) + κ * Metric.infDist (A p x) (Q p) ≤
      max 1 κ * meritFun C Q A p x := by
    rw [meritFun_def]
    have hm1 : Metric.infDist x (C p) ≤ max 1 κ * Metric.infDist x (C p) :=
      le_mul_of_one_le_left Metric.infDist_nonneg (le_max_left 1 κ)
    have hm2 : κ * Metric.infDist (A p x) (Q p) ≤ max 1 κ * Metric.infDist (A p x) (Q p) :=
      mul_le_mul_of_nonneg_right (le_max_right 1 κ) Metric.infDist_nonneg
    linarith
  have hreal : Metric.infDist x (solMap C Q A p) ≤ (α⁻¹ * max 1 κ) * meritFun C Q A p x := by
    have hmul := (h1.trans hmax).trans ((add_le_add le_rfl h2).trans hcomb)
    calc Metric.infDist x (solMap C Q A p)
        = α⁻¹ * (α * Metric.infDist x (solMap C Q A p)) := by field_simp [hα.ne']
      _ ≤ α⁻¹ * (max 1 κ * meritFun C Q A p x) := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr
          hα.le)
      _ = (α⁻¹ * max 1 κ) * meritFun C Q A p x := by ring
  have hconst_nn : 0 ≤ α⁻¹ * max 1 κ :=
    mul_nonneg (inv_nonneg.mpr hα.le) (zero_le_one.trans (le_max_left 1 κ))
  rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hsol_ne), ← ENNReal.ofReal_mul hconst_nn]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Real-valued `Metric.infDist` version of `solMap_errorBound_of_subtransversal`, valid for any
`κ : ℝ`. -/
theorem solMap_infDist_errorBound_of_subtransversal {P X Y : Type*} [MetricSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    {α κ ζ η δ : ℝ} (hζ : 0 < ζ) (hη : 0 < η) (hδ : 0 < δ) (hα : 0 < α)
    (hne : ∀ p ∈ Metric.closedBall p₀ ζ, (solMap C Q A p ∩ Metric.closedBall x₀ η).Nonempty)
    (hsubtrans : ∀ p ∈ Metric.closedBall p₀ ζ, ∀ x ∈ Metric.closedBall x₀ δ,
      α * Metric.infDist x (C p ∩ (A p) ⁻¹' Q p) ≤
        max (Metric.infDist x (C p)) (Metric.infDist x ((A p) ⁻¹' Q p)))
    (hsubreg : ∀ p ∈ Metric.closedBall p₀ ζ, ∀ x ∈ Metric.closedBall x₀ δ,
      Metric.infDist x ((A p) ⁻¹' Q p) ≤ κ * Metric.infDist 0 ((fun q ↦ A p x - q) '' Q p)) :
    ∃ η' > 0, ∃ ζ' > 0,
      (∀ p ∈ Metric.closedBall p₀ ζ', (solMap C Q A p ∩ Metric.closedBall x₀ η).Nonempty) ∧
      (∀ p ∈ Metric.closedBall p₀ ζ', ∀ x ∈ Metric.closedBall x₀ η',
        Metric.infDist x (solMap C Q A p) ≤ (α⁻¹ * max 1 κ) * meritFun C Q A p x) := by
  obtain ⟨η', hη', ζ', hζ', hne', hbound⟩ :=
    solMap_errorBound_of_subtransversal hζ hη hδ hα hne hsubtrans hsubreg
  refine ⟨η', hη', ζ', hζ', hne', fun p hp x hx ↦ ?_⟩
  have hrhs_ne : ENNReal.ofReal (α⁻¹ * max 1 κ) * ENNReal.ofReal (meritFun C Q A p x) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hle := ENNReal.toReal_mono hrhs_ne (hbound p hp x hx)
  have hconst_nn : 0 ≤ α⁻¹ * max 1 κ :=
    mul_nonneg (inv_nonneg.mpr hα.le) (le_trans zero_le_one (le_max_left 1 κ))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hconst_nn,
    ENNReal.toReal_ofReal meritFun_nonneg] at hle
  exact hle

/-- Counterexample showing that the factor `α * max 1 κ` fails even on every neighborhood of
`(0, 0)` when `α = 1 / 2`, `κ = 1 / 2`, `C p = Set.Ici 0`, `Q p = Set.univ`, and `A = id`. -/
theorem subtransversal_const_counterexample :
    let C : ℝ → Set ℝ := fun _ ↦ Set.Ici 0
    let Q : ℝ → Set ℝ := fun _ ↦ Set.univ
    let A : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    let α : ℝ := 1 / 2
    let κ : ℝ := 1 / 2
    (∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p)) ∧
    (∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p)) ∧
    ((0 : ℝ), (0 : ℝ)) ∈ SetValuedMap.graph (solMap C Q A) ∧
    (∀ p ∈ Metric.closedBall (0 : ℝ) 1,
      (solMap C Q A p ∩ Metric.closedBall (0 : ℝ) 1).Nonempty) ∧
    (∀ p ∈ Metric.closedBall (0 : ℝ) 1, ∀ x ∈ Metric.closedBall (0 : ℝ) 1,
      α * Metric.infDist x (C p ∩ (A p) ⁻¹' Q p) ≤
        max (Metric.infDist x (C p)) (Metric.infDist x ((A p) ⁻¹' Q p))) ∧
    (∀ p ∈ Metric.closedBall (0 : ℝ) 1, ∀ x ∈ Metric.closedBall (0 : ℝ) 1,
      Metric.infDist x ((A p) ⁻¹' Q p) ≤ κ * Metric.infDist 0 ((fun q ↦ A p x - q) '' Q p)) ∧
    (∀ ζ' > 0, ∀ η' > 0, ∃ p ∈ Metric.closedBall (0 : ℝ) ζ', ∃ x ∈ Metric.closedBall (0 : ℝ) η',
      (α * max 1 κ) * meritFun C Q A p x < Metric.infDist x (solMap C Q A p)) := by
  intro C Q A α κ
  refine ⟨fun _ ↦ ⟨⟨0, le_rfl⟩, isClosed_Ici, convex_Ici 0⟩,
    fun _ ↦ ⟨⟨0, Set.mem_univ _⟩, isClosed_univ, convex_univ⟩,
    by simp [C, Q, A],
    fun _ _ ↦ ⟨0, by simp [C, Q, A], Metric.mem_closedBall_self zero_le_one⟩, ?_, ?_, ?_⟩
  · intro p _ x _
    have hpre : (A p) ⁻¹' Q p = Set.univ := by simp [Q]
    rw [hpre, Set.inter_univ, Metric.infDist_zero_of_mem (Set.mem_univ x),
      max_eq_left (Metric.infDist_nonneg (x := x) (s := C p))]
    dsimp only [α]
    nlinarith [Metric.infDist_nonneg (x := x) (s := C p)]
  · intro p _ x _
    have hpre : (A p) ⁻¹' Q p = Set.univ := by simp [Q]
    rw [hpre, Metric.infDist_zero_of_mem (Set.mem_univ x)]
    exact mul_nonneg (by norm_num [κ]) Metric.infDist_nonneg
  · intro ζ' hζ' η' hη'
    let x : ℝ := -min (η' / 2) 1
    have hx_neg : x < 0 := by dsimp only [x]; linarith [lt_min (half_pos hη') zero_lt_one]
    refine ⟨0, Metric.mem_closedBall_self hζ'.le, x, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
        show x = -min (η' / 2) 1 from rfl, abs_neg,
        abs_of_pos (lt_min (half_pos hη') zero_lt_one)]
      exact (min_le_left _ _).trans (half_lt_self hη').le
    · have hsol : solMap C Q A 0 = Set.Ici (0 : ℝ) := by ext z; simp [C, Q]
      have hinf : Metric.infDist x (solMap C Q A 0) = -x := by
        rw [hsol, infDist_Ici_real, zero_sub, max_eq_left (neg_nonneg.mpr hx_neg.le)]
      have hmerit : meritFun C Q A 0 x = -x := by
        rw [meritFun_def, show Q 0 = Set.univ from rfl,
          Metric.infDist_zero_of_mem (Set.mem_univ _), zero_add,
          show C 0 = Set.Ici (0 : ℝ) from rfl, infDist_Ici_real, zero_sub,
          max_eq_left (neg_nonneg.mpr hx_neg.le)]
      rw [hinf, hmerit]
      have hmax : max (1 : ℝ) κ = 1 := max_eq_left (by norm_num [κ])
      rw [hmax]
      dsimp only [α]
      linarith

end SubtransversalityAlternative

end Papers.arxiv_2603_29703
end
