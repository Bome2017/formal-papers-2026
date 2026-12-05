module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Geissler, Shreya Jha, Ricardo
   Baptista, Benjamin Peherstorfer, "One-Step Generative Surrogate Models via Block-Triangular
   Joint Drifting", arXiv:2609.26435 (v1), https://arxiv.org/abs/2609.26435v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26435.Loss

/-!
# Analytical Properties of the Projected Drifting Field

Regularity preservation under second-block orthogonal projection, single-successor Dirac collapse
for naive conditional drifting, and fixed-point preservation for `arXiv:2609.26435v1`.

## Main declarations

- `Papers.arxiv_2609_26435.dirac_ne_of_not_isDirac`: single-successor empirical point-mass
  targets `δ_{X^{(i)}(t+1)}` cannot represent non-Dirac conditional transition laws.
- `Papers.arxiv_2609_26435.norm_projectedDriftField_sub_le`,
  `Papers.arxiv_2609_26435.lipschitzWith_projectedDriftField_of_lipschitzWith`,
  `Papers.arxiv_2609_26435.norm_projectedDriftField_le_of_norm_driftField_le`,
  `Papers.arxiv_2609_26435.norm_projectedDriftField_affine_growth`: contraction, Lipschitz
  constant preservation, and linear/affine growth preservation under `blockSecondProj n`.
- `Papers.arxiv_2609_26435.projectedDriftField_eq_zero_of_driftField_eq_zero`,
  `Papers.arxiv_2609_26435.projectedDriftField_eq_zero_ae_of_driftField_eq_zero_ae`,
  `Papers.arxiv_2609_26435.map_vanillaDriftUpdate_projectedDriftField_eq_self`,
  `Papers.arxiv_2609_26435.timeAveragedProjectedLoss_eq_zero_of_driftField_eq_zero`: preservation
  of fixed-point zeros and zero time-averaged projected drifting loss under projection.

## Source correspondence

- `maintext.tex` (`arXiv:2609.26435v1`):
  - Section 2.4 (lines 110–117): `dirac_ne_of_not_isDirac`.
  - Section 3.3 & Section 3.5 (lines 325–336): `norm_projectedDriftField_sub_le`,
    `lipschitzWith_projectedDriftField_of_lipschitzWith`,
    `norm_projectedDriftField_le_of_norm_driftField_le`,
    `norm_projectedDriftField_affine_growth`, `projectedDriftField_eq_zero_of_driftField_eq_zero`,
    `projectedDriftField_eq_zero_ae_of_driftField_eq_zero_ae`,
    `map_vanillaDriftUpdate_projectedDriftField_eq_self`,
    `timeAveragedProjectedLoss_eq_zero_of_driftField_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_26435

/-! ### Empirical point-mass collapse for naive conditional drifting -/

/-- A single-successor empirical Dirac target `δ_{x_next}` cannot equal any non-Dirac conditional
transition distribution `ν` (Section 2.4 of `arXiv:2609.26435v1`). -/
theorem dirac_ne_of_not_isDirac {E : Type*} [MeasurableSpace E] {ν : Measure E}
    (hν : ¬ ∃ y : E, ν = Measure.dirac y) (x_next : E) :
    Measure.dirac x_next ≠ ν :=
  fun h ↦ hν ⟨x_next, h.symm⟩

/-! ### Projection contraction, Lipschitz continuity, and growth bounds -/

/-- Pointwise norm bound: projecting `driftField ε p_t q y` onto the second block never increases
its Euclidean norm. -/
theorem norm_projectedDriftField_le_norm_driftField {n : ℕ} (ε : ℝ≥0)
    (p_t q : TauCeti.WassersteinSpace 2 (Joint n)) (y : Joint n) :
    ‖projectedDriftField ε p_t q y‖ ≤ ‖driftField ε p_t q y‖ := by
  rw [projectedDriftField_def]
  exact norm_blockSecondProj_le n (driftField ε p_t q y)

/-- **Contraction under second-block projection** (`maintext.tex`, Section 3.5, line 327):
`‖P V^ε_{p_t, q}(y) - P V^ε_{p_t, q}(y')‖₂ ≤ ‖V^ε_{p_t, q}(y) - V^ε_{p_t, q}(y')‖₂`
for all `y, y' ∈ ℝ^{2n}`. -/
theorem norm_projectedDriftField_sub_le {n : ℕ} (ε : ℝ≥0)
    (p_t q : TauCeti.WassersteinSpace 2 (Joint n)) (y y' : Joint n) :
    ‖projectedDriftField ε p_t q y - projectedDriftField ε p_t q y'‖ ≤
      ‖driftField ε p_t q y - driftField ε p_t q y'‖ := by
  rw [projectedDriftField_def, projectedDriftField_def, ← ContinuousLinearMap.map_sub]
  exact norm_blockSecondProj_le n (driftField ε p_t q y - driftField ε p_t q y')

/-- **Lipschitz preservation under second-block projection**: if `driftField ε p_t q` is
`K`-Lipschitz, then `projectedDriftField ε p_t q` is also `K`-Lipschitz with the same constant. -/
theorem lipschitzWith_projectedDriftField_of_lipschitzWith {n : ℕ} {ε : ℝ≥0}
    {p_t q : TauCeti.WassersteinSpace 2 (Joint n)} {K : ℝ≥0}
    (hLip : LipschitzWith K (driftField ε p_t q)) :
    LipschitzWith K (projectedDriftField ε p_t q) := by
  have hcomp : projectedDriftField ε p_t q = blockSecondProj n ∘ driftField ε p_t q :=
    funext fun y ↦ projectedDriftField_def ε p_t q y
  rw [hcomp]
  simpa only [one_mul] using (lipschitzWith_blockSecondProj n).comp hLip

/-- **Pointwise bound preservation**: any upper bound on `‖driftField ε p_t q y‖` transfers
unchanged to `‖projectedDriftField ε p_t q y‖`. -/
theorem norm_projectedDriftField_le_of_norm_driftField_le {n : ℕ} {ε : ℝ≥0}
    {p_t q : TauCeti.WassersteinSpace 2 (Joint n)} {B : Joint n → ℝ}
    (hB : ∀ y, ‖driftField ε p_t q y‖ ≤ B y) (y : Joint n) :
    ‖projectedDriftField ε p_t q y‖ ≤ B y :=
  (norm_projectedDriftField_le_norm_driftField ε p_t q y).trans (hB y)

/-- **Affine growth preservation**: if `‖driftField ε p_t q y‖ ≤ C * (1 + ‖y‖)` for all `y`, then
`projectedDriftField ε p_t q` satisfies the exact same affine growth bound. -/
theorem norm_projectedDriftField_affine_growth {n : ℕ} {ε : ℝ≥0}
    {p_t q : TauCeti.WassersteinSpace 2 (Joint n)} {C : ℝ}
    (hG : ∀ y, ‖driftField ε p_t q y‖ ≤ C * (1 + ‖y‖)) (y : Joint n) :
    ‖projectedDriftField ε p_t q y‖ ≤ C * (1 + ‖y‖) :=
  norm_projectedDriftField_le_of_norm_driftField_le hG y

/-! ### Fixed-point preservation under second-block projection -/

/-- If `driftField ε p_t q` vanishes everywhere, then `projectedDriftField ε p_t q` vanishes
everywhere. -/
theorem projectedDriftField_eq_zero_of_driftField_eq_zero {n : ℕ} {ε : ℝ≥0}
    {p_t q : TauCeti.WassersteinSpace 2 (Joint n)}
    (hV : ∀ y, driftField ε p_t q y = 0) :
    projectedDriftField ε p_t q = 0 := by
  ext y
  rw [projectedDriftField_def, hV y, map_zero, Pi.zero_apply]

/-- If `driftField ε p_t q` vanishes `q`-almost everywhere, then `projectedDriftField ε p_t q`
vanishes `q`-almost everywhere. -/
theorem projectedDriftField_eq_zero_ae_of_driftField_eq_zero_ae {n : ℕ} {ε : ℝ≥0}
    {p_t q : TauCeti.WassersteinSpace 2 (Joint n)}
    (hV : ∀ᵐ y ∂measureOf q, driftField ε p_t q y = 0) :
    ∀ᵐ y ∂measureOf q, projectedDriftField ε p_t q y = 0 := by
  filter_upwards [hV] with y hy
  rw [projectedDriftField_def, hy, map_zero]

/-- **Fixed-point invariance under projected drifting transport**: whenever `driftField ε p_t q`
vanishes everywhere (in particular at the target equilibrium `q = p_t` when `V^ε_{p_t, p_t} ≡ 0`),
`q` is invariant under the projected drifting update `T_{h, P V^ε_{p_t, q}}`. -/
theorem map_vanillaDriftUpdate_projectedDriftField_eq_self {n : ℕ} {ε : ℝ≥0}
    {p_t q : TauCeti.WassersteinSpace 2 (Joint n)} (h : ℝ)
    (hV : ∀ y, driftField ε p_t q y = 0) :
    (measureOf q).map (vanillaDriftUpdate h (projectedDriftField ε p_t q)) = measureOf q := by
  refine map_vanillaDriftUpdate_eq_self (measureOf q) h fun y ↦ ?_
  rw [projectedDriftField_eq_zero_of_driftField_eq_zero hV, Pi.zero_apply]

/-- Almost-everywhere fixed-point invariance under projected drifting transport. -/
theorem map_vanillaDriftUpdate_projectedDriftField_eq_self_ae {n : ℕ} {ε : ℝ≥0}
    {p_t q : TauCeti.WassersteinSpace 2 (Joint n)} (h : ℝ)
    (hV : ∀ᵐ y ∂measureOf q, driftField ε p_t q y = 0) :
    (measureOf q).map (vanillaDriftUpdate h (projectedDriftField ε p_t q)) = measureOf q :=
  map_vanillaDriftUpdate_eq_self_ae h (projectedDriftField_eq_zero_ae_of_driftField_eq_zero_ae hV)

/-- If the unprojected drifting field vanishes at every step `t < T` and `g_θ = g_j`, then the
time-averaged projected drifting loss vanishes. -/
theorem timeAveragedProjectedLoss_eq_zero_of_driftField_eq_zero
    {Z : Type*} [MeasurableSpace Z] {n T : ℕ}
    (μ : ℕ → Measure (State n)) (π : Measure Z) (h : ℝ) (ε : ℝ≥0)
    (p_t q_j : ℕ → TauCeti.WassersteinSpace 2 (Joint n))
    {g_θ g_j : State n → Z → ℕ → State n}
    (hg : g_θ = g_j)
    (hV : ∀ t < T, ∀ y, driftField ε (p_t t) (q_j t) y = 0) :
    timeAveragedProjectedLoss T μ π h (fun t ↦ driftField ε (p_t t) (q_j t))
      (blockTriangularMap g_θ) (blockTriangularMap g_j) = 0 :=
  timeAveragedProjectedLoss_eq_zero_of_eq_drift_zero μ π h ε p_t q_j hg
    fun t ht ↦ projectedDriftField_eq_zero_of_driftField_eq_zero (hV t ht)

end Papers.arxiv_2609_26435

end
