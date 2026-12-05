module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Constantin, Nicolas Gindrier, Otmar
   Scherzer, "Pressure beneath a periodic travelling water-wave in constant-vorticity flow over
   a flat bed", arXiv:2602.21077 (v3), https://arxiv.org/abs/2602.21077. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_21077.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2602_21077.DynamicPressureIrrotAndNoReversal
import Papers.arxiv_2602_21077.DynamicPressureReversal
import Papers.arxiv_2602_21077.HyperbolicHelpers

/-!
# Total Hydrodynamic Pressure Extrema and Monotonicity

Formalization of Section 4 (`\label{hydp}` and Figure `\ref{fig:hydrodyn}`) of Constantin,
Gindrier, and Scherzer (`arXiv:2602.21077v3`, `cgs-revised.tex`), analyzing the total hydrodynamic
pressure `P(x, y) = P_atm - ρ g d y + ε ρ g d p̂(x, y)` beneath a principal-period linearized
travelling water wave with constant vorticity over a flat bed.

## Main declarations

- `curriedPartialX_hydrodynamicPressure`, `curriedPartialY_hydrodynamicPressure`,
  `curriedPartialY_hydrodynamicPressure_neg_of_small_eps`,
  `hydrodynamicPressure_vertical_strictAntiOn`: exact partial derivatives of `hydrodynamicPressure`
  and strict decrease with height `y ∈ [-1, 0]` (increase with depth) for small wave steepness `ε`.
- `hydrodynamicPressure_horizontal_extrema_of_strictMonoOn`,
  `hydrodynamicPressure_horizontal_extrema_of_strictAntiOn`: unique horizontal crest/trough
  extrema on `[-1/4, 1/4]` from fixed-depth horizontal strict monotonicity.
- `hydrodynamicPressure_irrotational_horizontal_strictMonoOn`,
  `hydrodynamicPressure_posVorticity_noReversal_horizontal_strictMonoOn`,
  `hydrodynamicPressure_negVorticity_posSpeed_horizontal_strictMonoOn`,
  `hydrodynamicPressure_negVorticity_nonnegSpeed_horizontal_strictMonoOn`,
  `hydrodynamicPressure_noReversal_global_extrema_unique`,
  `hydrodynamicPressure_noReversal_global_extrema_unique_of_small_eps`: fixed-depth horizontal
  monotonicity and unique global extrema at `(1/4, -1)` and `(-1/4, 0)` on `periodicityBox` in
  the absence of flow reversal (Figure `\ref{fig:hydrodyn}`, Left).
- `hydrodynamicPressure_bed`, `hydrodynamicPressure_reversal_bed_strictAntiOn`,
  `hydrodynamicPressure_reversal_above_horizontal_strictMonoOn`,
  `hydrodynamicPressure_at_zeroHorizontalGradRoot`,
  `hydrodynamicPressure_reversal_below_horizontal_strictAntiOn`,
  `hydrodynamicPressure_reversal_global_extrema_unique`,
  `hydrodynamicPressure_reversal_global_extrema_unique_of_small_eps`: flat-bed formula, sign flip
  of `P_x` across the root level `y = y₊ ∈ (-1, 0)` of `\eqref{y+}`, and unique global extrema
  at `(-1/4, -1)` and `(-1/4, 0)` on `periodicityBox` in the flow-reversal regime
  (Figure `\ref{fig:hydrodyn}`, Right).

## Source correspondence

- `\label{hydp}`: `curriedPartialX_hydrodynamicPressure`, `curriedPartialY_hydrodynamicPressure`,
  `curriedPartialY_hydrodynamicPressure_neg_of_small_eps`,
  `hydrodynamicPressure_vertical_strictAntiOn`, `hydrodynamicPressure_bed`,
  `hydrodynamicPressure_at_zeroHorizontalGradRoot`.
- `\ref{fig:hydrodyn}` (Left): `hydrodynamicPressure_irrotational_horizontal_strictMonoOn`,
  `hydrodynamicPressure_posVorticity_noReversal_horizontal_strictMonoOn`,
  `hydrodynamicPressure_negVorticity_posSpeed_horizontal_strictMonoOn`,
  `hydrodynamicPressure_negVorticity_nonnegSpeed_horizontal_strictMonoOn`,
  `hydrodynamicPressure_noReversal_global_extrema_unique`.
- `\ref{fig:hydrodyn}` (Right): `hydrodynamicPressure_reversal_bed_strictAntiOn`,
  `hydrodynamicPressure_reversal_above_horizontal_strictMonoOn`,
  `hydrodynamicPressure_reversal_below_horizontal_strictAntiOn`,
  `hydrodynamicPressure_reversal_global_extrema_unique`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2602_21077

/-! ### Partial derivatives and vertical monotonicity (`P_y < 0`) -/

private lemma hasDerivAt_principalDynPressure_x_eq (δ ω cHat γ₁ x y : ℝ) :
    HasDerivAt (fun x' ↦ principalDynPressure δ ω cHat γ₁ x' y)
      (curriedPartialX (principalDynPressure δ ω cHat γ₁) x y) x := by
  set C : ℝ := -δ * γ₁ * ((cHat - ω * (1 + y)) * Real.cosh (2 * Real.pi * δ * (y + 1)) +
    (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ * (y + 1)))
  have hfun : (fun x' ↦ principalDynPressure δ ω cHat γ₁ x' y) =
      fun x' ↦ C * Real.sin (2 * Real.pi * x') := by
    ext x'; simp only [principalDynPressure_apply, C]
  rw [hfun, curriedPartialX_principalDynPressure]
  have harg : HasDerivAt (fun x' : ℝ ↦ 2 * Real.pi * x') (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have hd : HasDerivAt (fun x' : ℝ ↦ C * Real.sin (2 * Real.pi * x'))
      (C * (Real.cos (2 * Real.pi * x) * (2 * Real.pi))) x :=
    ((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x harg).const_mul C
  convert hd using 1
  simp only [C]; ring

private lemma hasDerivAt_hydrodynamicPressure_x
    (P_atm ρ g d ε δ ω cHat γ₁ x y : ℝ) :
    HasDerivAt (fun x' ↦ hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ x' y)
      (ε * ρ * g * d * curriedPartialX (principalDynPressure δ ω cHat γ₁) x y) x := by
  have hfun : (fun x' ↦ hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ x' y) =
      fun x' ↦ (P_atm - ρ * g * d * y) +
        (ε * ρ * g * d) * principalDynPressure δ ω cHat γ₁ x' y := by
    ext x'; exact hydrodynamicPressure_apply P_atm ρ g d ε δ ω cHat γ₁ x' y
  rw [hfun]
  simpa using ((hasDerivAt_principalDynPressure_x_eq δ ω cHat γ₁ x y).const_mul
    (ε * ρ * g * d)).const_add (P_atm - ρ * g * d * y)

/-- Exact horizontal partial derivative `∂_x P(x, y) = ε ρ g d ∂_x p̂(x, y)` of the total
hydrodynamic pressure (`\eqref{hydp}`). -/
theorem curriedPartialX_hydrodynamicPressure
    (P_atm ρ g d ε δ ω cHat γ₁ x y : ℝ) :
    curriedPartialX (hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁) x y =
      ε * ρ * g * d * curriedPartialX (principalDynPressure δ ω cHat γ₁) x y :=
  curriedPartialX_eq_of_hasDerivAt
    (hasDerivAt_hydrodynamicPressure_x P_atm ρ g d ε δ ω cHat γ₁ x y)

private lemma hasDerivAt_principalDynPressure_y_eq (δ ω cHat γ₁ x y : ℝ) :
    HasDerivAt (fun y' ↦ principalDynPressure δ ω cHat γ₁ x y')
      (curriedPartialY (principalDynPressure δ ω cHat γ₁) x y) y := by
  by_cases hδ : δ = 0
  · subst hδ
    have hfun : (fun y' ↦ principalDynPressure 0 ω cHat γ₁ x y') = fun _ ↦ 0 := by
      ext y'; simp only [principalDynPressure_apply]; ring
    rw [hfun, curriedPartialY_principalDynPressure]
    simpa using hasDerivAt_const y (0 : ℝ)
  · rw [curriedPartialY_principalDynPressure]
    exact hasDerivAt_principalDynPressure_y hδ ω cHat γ₁ x y

private lemma hasDerivAt_hydrodynamicPressure_y
    (P_atm ρ g d ε δ ω cHat γ₁ x y : ℝ) :
    HasDerivAt (fun y' ↦ hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ x y')
      (-ρ * g * d +
        ε * ρ * g * d * curriedPartialY (principalDynPressure δ ω cHat γ₁) x y) y := by
  have hfun : (fun y' ↦ hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ x y') =
      fun y' ↦ (P_atm - ρ * g * d * y') +
        (ε * ρ * g * d) * principalDynPressure δ ω cHat γ₁ x y' := by
    ext y'; exact hydrodynamicPressure_apply P_atm ρ g d ε δ ω cHat γ₁ x y'
  rw [hfun]
  have hlin : HasDerivAt (fun y' : ℝ ↦ P_atm - ρ * g * d * y') (-ρ * g * d) y := by
    have h1 : HasDerivAt (fun y' : ℝ ↦ ρ * g * d * y') (ρ * g * d) y := by
      simpa using (hasDerivAt_id y).const_mul (ρ * g * d)
    convert (hasDerivAt_const y P_atm).sub h1 using 1; ring
  exact hlin.add ((hasDerivAt_principalDynPressure_y_eq δ ω cHat γ₁ x y).const_mul (ε * ρ * g * d))

/-- Exact vertical partial derivative `∂_y P(x, y) = -ρ g d + ε ρ g d ∂_y p̂(x, y)` of the total
hydrodynamic pressure (`\eqref{hydp}`). -/
theorem curriedPartialY_hydrodynamicPressure
    (P_atm ρ g d ε δ ω cHat γ₁ x y : ℝ) :
    curriedPartialY (hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁) x y =
      -ρ * g * d + ε * ρ * g * d * curriedPartialY (principalDynPressure δ ω cHat γ₁) x y :=
  curriedPartialY_eq_of_hasDerivAt
    (hasDerivAt_hydrodynamicPressure_y P_atm ρ g d ε δ ω cHat γ₁ x y)

private lemma abs_curriedPartialY_principalDynPressure_le {δ : ℝ} (hδ : 0 < δ)
    (ω cHat γ₁ x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 0) :
    |curriedPartialY (principalDynPressure δ ω cHat γ₁) x y| ≤
      2 * Real.pi * δ ^ 2 * |γ₁| * (|cHat| + 2 * |ω|) * Real.sinh (2 * Real.pi * δ) := by
  rw [curriedPartialY_principalDynPressure]
  have h2pi : 0 < 2 * Real.pi * δ ^ 2 := by positivity
  have hpre : |-2 * Real.pi * δ ^ 2 * γ₁| = 2 * Real.pi * δ ^ 2 * |γ₁| := by
    rw [show -2 * Real.pi * δ ^ 2 * γ₁ = -(2 * Real.pi * δ ^ 2) * γ₁ by ring,
      abs_mul, abs_neg, abs_of_pos h2pi]
  have hshear : |cHat - ω * (1 + y)| ≤ |cHat| + 2 * |ω| := by
    have hy1 : |1 + y| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    calc
      |cHat - ω * (1 + y)| ≤ |cHat| + |ω * (1 + y)| := abs_sub _ _
      _ = |cHat| + |ω| * |1 + y| := by rw [abs_mul]
      _ ≤ |cHat| + |ω| * 1 := by nlinarith [abs_nonneg ω]
      _ ≤ |cHat| + 2 * |ω| := by linarith [abs_nonneg ω]
  have harg_nonneg : 0 ≤ 2 * Real.pi * δ * (y + 1) := by
    have : 0 ≤ y + 1 := by linarith [hy.1]
    positivity
  have harg_le : 2 * Real.pi * δ * (y + 1) ≤ 2 * Real.pi * δ := by
    nlinarith [Real.pi_pos, hy.2]
  have hsinh_nonneg : 0 ≤ Real.sinh (2 * Real.pi * δ * (y + 1)) :=
    Real.sinh_nonneg_iff.mpr harg_nonneg
  have hsinh_le : |Real.sinh (2 * Real.pi * δ * (y + 1))| ≤ Real.sinh (2 * Real.pi * δ) := by
    rw [abs_of_nonneg hsinh_nonneg]
    exact Real.sinh_le_sinh.mpr harg_le
  have hsin_le : |Real.sin (2 * Real.pi * x)| ≤ 1 := Real.abs_sin_le_one _
  calc
    |-2 * Real.pi * δ ^ 2 * γ₁ * (cHat - ω * (1 + y)) *
        Real.sinh (2 * Real.pi * δ * (y + 1)) * Real.sin (2 * Real.pi * x)|
      = |-2 * Real.pi * δ ^ 2 * γ₁| * |cHat - ω * (1 + y)| *
          |Real.sinh (2 * Real.pi * δ * (y + 1))| * |Real.sin (2 * Real.pi * x)| := by
          simp only [abs_mul]
    _ ≤ (2 * Real.pi * δ ^ 2 * |γ₁|) * (|cHat| + 2 * |ω|) *
          Real.sinh (2 * Real.pi * δ) * 1 := by
          rw [hpre]
          gcongr
    _ = 2 * Real.pi * δ ^ 2 * |γ₁| * (|cHat| + 2 * |ω|) * Real.sinh (2 * Real.pi * δ) := by ring

/-- For sufficiently small wave steepness `ε > 0`, `∂_y P(x, y) < 0` everywhere in `ℝ × [-1, 0]`
(`\eqref{hydp}`). -/
theorem curriedPartialY_hydrodynamicPressure_neg_of_small_eps
    (P_atm : ℝ) {ρ g d ε δ : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hd : 0 < d) (hε : 0 < ε) (hδ : 0 < δ)
    (ω cHat γ₁ : ℝ)
    (hsmall : ε * (2 * Real.pi * δ ^ 2 * |γ₁| * (|cHat| + 2 * |ω|) *
      Real.sinh (2 * Real.pi * δ)) < 1)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 0) :
    curriedPartialY (hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁) x y < 0 := by
  rw [curriedPartialY_hydrodynamicPressure]
  have hbound := abs_curriedPartialY_principalDynPressure_le hδ ω cHat γ₁ x hy
  have hpy_le : curriedPartialY (principalDynPressure δ ω cHat γ₁) x y ≤
      2 * Real.pi * δ ^ 2 * |γ₁| * (|cHat| + 2 * |ω|) * Real.sinh (2 * Real.pi * δ) :=
    le_trans (le_abs_self _) hbound
  have heps_lt : ε * curriedPartialY (principalDynPressure δ ω cHat γ₁) x y < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpy_le (le_of_lt hε)) hsmall
  have heq : -ρ * g * d + ε * ρ * g * d * curriedPartialY (principalDynPressure δ ω cHat γ₁) x y =
      (ρ * g * d) * (ε * curriedPartialY (principalDynPressure δ ω cHat γ₁) x y - 1) := by ring
  rw [heq]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr heps_lt)

/-- Under the small-steepness condition `∂_y P < 0`, at every horizontal position `x`, the
hydrodynamic pressure `y ↦ P(x, y)` is strictly decreasing on `[-1, 0]` (i.e., strictly increases
with depth `-y`). -/
theorem hydrodynamicPressure_vertical_strictAntiOn
    (P_atm : ℝ) {ρ g d ε δ : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hd : 0 < d) (hε : 0 < ε) (hδ : 0 < δ)
    (ω cHat γ₁ : ℝ)
    (hsmall : ε * (2 * Real.pi * δ ^ 2 * |γ₁| * (|cHat| + 2 * |ω|) *
      Real.sinh (2 * Real.pi * δ)) < 1)
    (x : ℝ) :
    StrictAntiOn (fun y ↦ hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ x y)
      (Set.Icc (-1) 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (-1) 0) ?_ ?_
  · intro y _
    exact (hasDerivAt_hydrodynamicPressure_y P_atm ρ g d ε δ ω cHat γ₁ x y
      ).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    rw [← curriedPartialY_apply]
    exact curriedPartialY_hydrodynamicPressure_neg_of_small_eps P_atm hρ hg hd hε hδ ω cHat γ₁
      hsmall x ⟨le_of_lt hy.1, le_of_lt hy.2⟩

/-! ### Fixed-depth monotonicity and extrema without flow reversal -/

private lemma hydrodynamicPressure_horizontal_strictMonoOn_of_pos
    (P_atm : ℝ) {ρ g d ε : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hd : 0 < d) (hε : 0 < ε)
    (δ ω cHat γ₁ y : ℝ)
    (hpx : ∀ x ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4),
      0 < curriedPartialX (principalDynPressure δ ω cHat γ₁) x y) :
    StrictMonoOn (fun x ↦ hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ x y)
      (Set.Icc (-1 / 4) (1 / 4)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1 / 4) (1 / 4)) ?_ ?_
  · intro x _
    exact (hasDerivAt_hydrodynamicPressure_x P_atm ρ g d ε δ ω cHat γ₁ x y
      ).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [← curriedPartialX_apply, curriedPartialX_hydrodynamicPressure]
    exact mul_pos (by positivity) (hpx x hx)

/-- Whenever `x ↦ P(x, y)` is strictly increasing on `[-1/4, 1/4]`, it attains its unique
maximum on `[-1/4, 1/4]` at the crest line `x = 1/4` and its unique minimum at `x = -1/4`. -/
theorem hydrodynamicPressure_horizontal_extrema_of_strictMonoOn
    (P_atm ρ g d ε δ ω cHat γ₁ y : ℝ)
    (hmono : StrictMonoOn (fun x ↦ hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ x y)
      (Set.Icc (-1 / 4) (1 / 4)))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)) :
    (hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ x y ≤
        hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ (1 / 4) y ∧
      (hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ x y =
        hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ (1 / 4) y ↔ x = 1 / 4)) ∧
    (hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ (-1 / 4) y ≤
        hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ x y ∧
      (hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ x y =
        hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ (-1 / 4) y ↔ x = -1 / 4)) := by
  have hlo : (-1 / 4 : ℝ) ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := ⟨le_rfl, by norm_num⟩
  have hhi : (1 / 4 : ℝ) ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := ⟨by norm_num, le_rfl⟩
  refine ⟨⟨hmono.monotoneOn hx hhi hx.2,
      ⟨fun h ↦ hmono.injOn hx hhi h, fun h ↦ by rw [h]⟩⟩,
    ⟨hmono.monotoneOn hlo hx hx.1,
      ⟨fun h ↦ hmono.injOn hx hlo h, fun h ↦ by rw [h]⟩⟩⟩

/-- Whenever `x ↦ P(x, y)` is strictly decreasing on `[-1/4, 1/4]`, it attains its unique
minimum on `[-1/4, 1/4]` at the crest line `x = 1/4` and its unique maximum at `x = -1/4`. -/
theorem hydrodynamicPressure_horizontal_extrema_of_strictAntiOn
    (P_atm ρ g d ε δ ω cHat γ₁ y : ℝ)
    (hanti : StrictAntiOn (fun x ↦ hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ x y)
      (Set.Icc (-1 / 4) (1 / 4)))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)) :
    (hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ (1 / 4) y ≤
        hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ x y ∧
      (hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ x y =
        hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ (1 / 4) y ↔ x = 1 / 4)) ∧
    (hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ x y ≤
        hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ (-1 / 4) y ∧
      (hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ x y =
        hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ (-1 / 4) y ↔ x = -1 / 4)) := by
  have hlo : (-1 / 4 : ℝ) ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := ⟨le_rfl, by norm_num⟩
  have hhi : (1 / 4 : ℝ) ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := ⟨by norm_num, le_rfl⟩
  refine ⟨⟨hanti.antitoneOn hx hhi hx.2,
      ⟨fun h ↦ hanti.injOn hx hhi h, fun h ↦ by rw [h]⟩⟩,
    ⟨hanti.antitoneOn hlo hx hx.1,
      ⟨fun h ↦ hanti.injOn hx hlo h, fun h ↦ by rw [h]⟩⟩⟩

/-- In irrotational flow (`ω = 0`, `ĉ = ĉ_+`), at every fixed depth `y ∈ [-1, 0]`, the
hydrodynamic pressure is strictly increasing in `x` on `[-1/4, 1/4]`. -/
theorem hydrodynamicPressure_irrotational_horizontal_strictMonoOn
    (P_atm : ℝ) {ρ g d ε δ γ₁ y : ℝ}
    (hρ : 0 < ρ) (hg : 0 < g) (hd : 0 < d) (hε : 0 < ε) (hδ : 0 < δ)
    (hA : 0 < principalAmplitude δ 0 (nondimSpeedPlus δ 0) γ₁)
    (hy : y ∈ Set.Icc (-1 : ℝ) 0) :
    StrictMonoOn
      (fun x ↦ hydrodynamicPressure P_atm ρ g d ε δ 0 (nondimSpeedPlus δ 0) γ₁ x y)
      (Set.Icc (-1 / 4) (1 / 4)) :=
  hydrodynamicPressure_horizontal_strictMonoOn_of_pos P_atm hρ hg hd hε δ 0
    (nondimSpeedPlus δ 0) γ₁ y
    (fun x hx ↦ (irrotational_partialX_signs hδ hA).1 (x, y) ⟨hx, hy⟩)

/-- For positive vorticity without flow reversal (`ω > 0`, `ĉ = ĉ_+`), at every fixed depth
`y ∈ [-1, 0]`, the hydrodynamic pressure is strictly increasing in `x` on `[-1/4, 1/4]`. -/
theorem hydrodynamicPressure_posVorticity_noReversal_horizontal_strictMonoOn
    (P_atm : ℝ) {ρ g d ε δ ω γ₁ y : ℝ}
    (hρ : 0 < ρ) (hg : 0 < g) (hd : 0 < d) (hε : 0 < ε) (hδ : 0 < δ) (hω : 0 < ω)
    (hA : 0 < principalAmplitude δ ω (nondimSpeedPlus δ ω) γ₁)
    (hy : y ∈ Set.Icc (-1 : ℝ) 0) :
    StrictMonoOn
      (fun x ↦ hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedPlus δ ω) γ₁ x y)
      (Set.Icc (-1 / 4) (1 / 4)) :=
  hydrodynamicPressure_horizontal_strictMonoOn_of_pos P_atm hρ hg hd hε δ ω
    (nondimSpeedPlus δ ω) γ₁ y
    (fun x hx ↦ (posVorticity_noReversal_partialX_signs hδ hω hA).1 (x, y) ⟨hx, hy⟩)

/-- For negative vorticity (`ω < 0`) with strictly positive speed `ĉ = ĉ_+ > 0`, at every fixed
depth `y ∈ [-1, 0]`, the hydrodynamic pressure is strictly increasing in `x` on `[-1/4, 1/4]`. -/
theorem hydrodynamicPressure_negVorticity_posSpeed_horizontal_strictMonoOn
    (P_atm : ℝ) {ρ g d ε δ ω γ₁ y : ℝ}
    (hρ : 0 < ρ) (hg : 0 < g) (hd : 0 < d) (hε : 0 < ε) (hδ : 0 < δ) (hω : ω < 0)
    (hc : 0 < nondimSpeedPlus δ ω)
    (hA : 0 < principalAmplitude δ ω (nondimSpeedPlus δ ω) γ₁)
    (hy : y ∈ Set.Icc (-1 : ℝ) 0) :
    StrictMonoOn
      (fun x ↦ hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedPlus δ ω) γ₁ x y)
      (Set.Icc (-1 / 4) (1 / 4)) :=
  hydrodynamicPressure_horizontal_strictMonoOn_of_pos P_atm hρ hg hd hε δ ω
    (nondimSpeedPlus δ ω) γ₁ y
    (fun x hx ↦ (negVorticity_partialX_signs_of_pos hδ hω hc hA).1 (x, y) ⟨hx, hy⟩)

/-- For negative vorticity (`ω < 0`) with `0 ≤ ĉ = ĉ_+`, at every depth `y ∈ (-1, 0]` strictly
above the bed, the hydrodynamic pressure is strictly increasing in `x` on `[-1/4, 1/4]`. -/
theorem hydrodynamicPressure_negVorticity_nonnegSpeed_horizontal_strictMonoOn
    (P_atm : ℝ) {ρ g d ε δ ω γ₁ y : ℝ}
    (hρ : 0 < ρ) (hg : 0 < g) (hd : 0 < d) (hε : 0 < ε) (hδ : 0 < δ) (hω : ω < 0)
    (hc : 0 ≤ nondimSpeedPlus δ ω)
    (hA : 0 < principalAmplitude δ ω (nondimSpeedPlus δ ω) γ₁)
    (hy : y ∈ Set.Ioc (-1 : ℝ) 0) :
    StrictMonoOn
      (fun x ↦ hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedPlus δ ω) γ₁ x y)
      (Set.Icc (-1 / 4) (1 / 4)) := by
  refine hydrodynamicPressure_horizontal_strictMonoOn_of_pos P_atm hρ hg hd hε δ ω
    (nondimSpeedPlus δ ω) γ₁ y (fun x hx ↦ ?_)
  rcases eq_or_lt_of_le hc with hc0 | hcpos
  · have hA0 : 0 < principalAmplitude δ ω 0 γ₁ := by rwa [← hc0] at hA
    rw [← hc0]
    exact (negVorticity_partialX_signs_of_zero hδ hω hA0).1 (x, y) ⟨hx, hy⟩
  · exact (negVorticity_partialX_signs_of_pos hδ hω hcpos hA).1 (x, y) ⟨hx, ⟨le_of_lt hy.1, hy.2⟩⟩

/-- Global extrema of `hydrodynamicPressure` on `periodicityBox` without flow reversal
(Figure `\ref{fig:hydrodyn}`, Left): when `P` is strictly increasing in `x` at every depth
`y ∈ [-1, 0]` and strictly decreasing in `y` on `[-1, 0]`, its global maximum on `periodicityBox`
is uniquely attained at `(1/4, -1)` (bed below crest) and its global minimum is uniquely attained at
`(-1/4, 0)` (surface at trough). -/
theorem hydrodynamicPressure_noReversal_global_extrema_unique
    (P_atm ρ g d ε δ ω cHat γ₁ : ℝ)
    (hPx : ∀ y ∈ Set.Icc (-1 : ℝ) 0,
      StrictMonoOn (fun x ↦ hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ x y)
        (Set.Icc (-1 / 4) (1 / 4)))
    (hPy : ∀ x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4),
      StrictAntiOn (fun y ↦ hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ x y)
        (Set.Icc (-1) 0))
    {q : ℝ × ℝ} (hq : q ∈ periodicityBox) :
    (hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ q.1 q.2 ≤
        hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ (1 / 4) (-1) ∧
      (hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ q.1 q.2 =
        hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ (1 / 4) (-1) ↔ q = (1 / 4, -1))) ∧
    (hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ (-1 / 4) 0 ≤
        hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ q.1 q.2 ∧
      (hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ q.1 q.2 =
        hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ (-1 / 4) 0 ↔ q = (-1 / 4, 0))) := by
  rcases q with ⟨x, y⟩
  rw [mem_periodicityBox] at hq
  rcases hq with ⟨hx1, hx2, hy1, hy2⟩
  set P := hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁
  have hx_mem : x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := ⟨hx1, hx2⟩
  have hy_mem : y ∈ Set.Icc (-1 : ℝ) 0 := ⟨hy1, hy2⟩
  have hlo_x : (-1 / 4 : ℝ) ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := ⟨le_rfl, by norm_num⟩
  have hhi_x : (1 / 4 : ℝ) ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := ⟨by norm_num, le_rfl⟩
  have hlo_y : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 := ⟨le_rfl, by norm_num⟩
  have hhi_y : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  refine ⟨?_, ?_⟩
  · have h1 : P x y ≤ P (1 / 4) y := (hPx y hy_mem).monotoneOn hx_mem hhi_x hx2
    have h2 : P (1 / 4) y ≤ P (1 / 4) (-1) := (hPy (1 / 4) hhi_x).antitoneOn hlo_y hy_mem hy1
    refine ⟨le_trans h1 h2, ⟨fun heq ↦ ?_, fun hq_eq ↦ by rw [hq_eq]⟩⟩
    exact Prod.ext ((hPx y hy_mem).injOn hx_mem hhi_x (le_antisymm h1 (by linarith)))
      ((hPy (1 / 4) hhi_x).injOn hy_mem hlo_y (le_antisymm h2 (by linarith)))
  · have h1 : P (-1 / 4) 0 ≤ P (-1 / 4) y := (hPy (-1 / 4) hlo_x).antitoneOn hy_mem hhi_y hy2
    have h2 : P (-1 / 4) y ≤ P x y := (hPx y hy_mem).monotoneOn hlo_x hx_mem hx1
    refine ⟨le_trans h1 h2, ⟨fun heq ↦ ?_, fun hq_eq ↦ by rw [hq_eq]⟩⟩
    exact Prod.ext ((hPx y hy_mem).injOn hx_mem hlo_x (le_antisymm h2 (by linarith)).symm)
      ((hPy (-1 / 4) hlo_x).injOn hy_mem hhi_y (le_antisymm h1 (by linarith)).symm)

/-- Small-steepness specialization of `hydrodynamicPressure_noReversal_global_extrema_unique`,
deducing `P_y < 0` on `[-1, 0]` from `hsmall`. -/
theorem hydrodynamicPressure_noReversal_global_extrema_unique_of_small_eps
    (P_atm : ℝ) {ρ g d ε δ ω cHat γ₁ : ℝ}
    (hρ : 0 < ρ) (hg : 0 < g) (hd : 0 < d) (hε : 0 < ε) (hδ : 0 < δ)
    (hPx : ∀ y ∈ Set.Icc (-1 : ℝ) 0,
      StrictMonoOn (fun x ↦ hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ x y)
        (Set.Icc (-1 / 4) (1 / 4)))
    (hsmall : ε * (2 * Real.pi * δ ^ 2 * |γ₁| * (|cHat| + 2 * |ω|) *
      Real.sinh (2 * Real.pi * δ)) < 1)
    {q : ℝ × ℝ} (hq : q ∈ periodicityBox) :
    (hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ q.1 q.2 ≤
        hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ (1 / 4) (-1) ∧
      (hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ q.1 q.2 =
        hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ (1 / 4) (-1) ↔ q = (1 / 4, -1))) ∧
    (hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ (-1 / 4) 0 ≤
        hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ q.1 q.2 ∧
      (hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ q.1 q.2 =
        hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ (-1 / 4) 0 ↔ q = (-1 / 4, 0))) :=
  hydrodynamicPressure_noReversal_global_extrema_unique P_atm ρ g d ε δ ω cHat γ₁ hPx
    (fun x _ ↦ hydrodynamicPressure_vertical_strictAntiOn P_atm hρ hg hd hε hδ ω cHat γ₁ hsmall x)
    hq

/-! ### Flow-reversal regime: flat-bed formula, sign flip across `y₊`, and global extrema -/

/-- Exact evaluation of `hydrodynamicPressure` along the flat bed `y = -1` (`\eqref{hydp}`). -/
theorem hydrodynamicPressure_bed (P_atm ρ g d ε δ ω cHat γ₁ x : ℝ) :
    hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ x (-1) =
      P_atm + ρ * g * d - ε * g * ρ * d * δ * γ₁ * cHat * Real.sin (2 * Real.pi * x) := by
  simp only [hydrodynamicPressure_apply, principalDynPressure_apply]
  norm_num; ring

/-- Exact evaluation of `hydrodynamicPressure` at the root depth `y = y₊` of
`zeroHorizontalGradFunc δ ω cHat y₊ = 0`: `P(x, y₊) = P_atm - ρ g d y₊` is constant in `x`. -/
theorem hydrodynamicPressure_at_zeroHorizontalGradRoot
    (P_atm ρ g d ε δ ω cHat γ₁ x y_plus : ℝ)
    (hy_root : zeroHorizontalGradFunc δ ω cHat y_plus = 0) :
    hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁ x y_plus = P_atm - ρ * g * d * y_plus := by
  simp only [hydrodynamicPressure_apply, principalDynPressure_apply]
  rw [zeroHorizontalGradFunc_apply, Real.tanh_eq_sinh_div_cosh] at hy_root
  have hC : Real.cosh (2 * Real.pi * δ * (y_plus + 1)) ≠ 0 := (cosh_pos _).ne'
  have hzero : (cHat - ω * (1 + y_plus)) * Real.cosh (2 * Real.pi * δ * (y_plus + 1)) +
      (ω / (2 * Real.pi * δ)) * Real.sinh (2 * Real.pi * δ * (y_plus + 1)) = 0 := by
    have h1 : 1 + y_plus = y_plus + 1 := by ring
    rw [h1] at hy_root ⊢
    field_simp [hC] at hy_root ⊢
    linarith
  rw [hzero]; ring

/-- In the flow-reversal regime (`ω > 0`, `stationaryVorticitySq δ < ω ^ 2`, `ĉ = ĉ_-`, `A > 0`),
for every depth `y ∈ (y₊, 0]` above `y₊`, `x ↦ P(x, y)` is strictly increasing on `[-1/4, 1/4]`. -/
theorem hydrodynamicPressure_reversal_above_horizontal_strictMonoOn
    (P_atm : ℝ) {ρ g d ε δ ω γ₁ y_plus y : ℝ}
    (hρ : 0 < ρ) (hg : 0 < g) (hd : 0 < d) (hε : 0 < ε) (hδ : 0 < δ) (hω : 0 < ω)
    (hA : 0 < principalAmplitude δ ω (nondimSpeedMinus δ ω) γ₁)
    (hy_mem : y_plus ∈ Set.Icc (-1 : ℝ) 0)
    (hy_root : zeroHorizontalGradFunc δ ω (nondimSpeedMinus δ ω) y_plus = 0)
    (hy : y ∈ Set.Ioc y_plus 0) :
    StrictMonoOn
      (fun x ↦ hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedMinus δ ω) γ₁ x y)
      (Set.Icc (-1 / 4) (1 / 4)) :=
  hydrodynamicPressure_horizontal_strictMonoOn_of_pos P_atm hρ hg hd hε δ ω
    (nondimSpeedMinus δ ω) γ₁ y
    (fun _ hx ↦ curriedPartialX_principalDynPressure_pos_above hδ hω
      (reversal_gamma_pos hδ hA) hy_mem hy_root hx hy)

/-- In the flow-reversal regime (`ω > 0`, `stationaryVorticitySq δ < ω ^ 2`, `ĉ = ĉ_-`, `A > 0`),
for every depth `y ∈ [-1, y₊)` below `y₊`, `x ↦ P(x, y)` is strictly decreasing on `[-1/4, 1/4]`. -/
theorem hydrodynamicPressure_reversal_below_horizontal_strictAntiOn
    (P_atm : ℝ) {ρ g d ε δ ω γ₁ y_plus y : ℝ}
    (hρ : 0 < ρ) (hg : 0 < g) (hd : 0 < d) (hε : 0 < ε) (hδ : 0 < δ) (hω : 0 < ω)
    (hA : 0 < principalAmplitude δ ω (nondimSpeedMinus δ ω) γ₁)
    (hy_mem : y_plus ∈ Set.Icc (-1 : ℝ) 0)
    (hy_root : zeroHorizontalGradFunc δ ω (nondimSpeedMinus δ ω) y_plus = 0)
    (hy : y ∈ Set.Ico (-1 : ℝ) y_plus) :
    StrictAntiOn
      (fun x ↦ hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedMinus δ ω) γ₁ x y)
      (Set.Icc (-1 / 4) (1 / 4)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (-1 / 4) (1 / 4)) ?_ ?_
  · intro x _
    exact (hasDerivAt_hydrodynamicPressure_x P_atm ρ g d ε δ ω (nondimSpeedMinus δ ω) γ₁ x y
      ).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [← curriedPartialX_apply, curriedPartialX_hydrodynamicPressure]
    exact mul_neg_of_pos_of_neg (by positivity)
      (curriedPartialX_principalDynPressure_neg_below hδ hω (reversal_gamma_pos hδ hA)
        hy_mem hy_root hx hy)

/-- Along the flat bed `y = -1` in the flow-reversal regime, `x ↦ P(x, -1)` is strictly decreasing
on `[-1/4, 1/4]`. -/
theorem hydrodynamicPressure_reversal_bed_strictAntiOn
    (P_atm : ℝ) {ρ g d ε δ ω γ₁ : ℝ}
    (hρ : 0 < ρ) (hg : 0 < g) (hd : 0 < d) (hε : 0 < ε) (hδ : 0 < δ) (hω : 0 < ω)
    (hstat : stationaryVorticitySq δ < ω ^ 2)
    (hA : 0 < principalAmplitude δ ω (nondimSpeedMinus δ ω) γ₁) :
    StrictAntiOn
      (fun x ↦ hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedMinus δ ω) γ₁ x (-1))
      (Set.Icc (-1 / 4) (1 / 4)) := by
  obtain ⟨y_plus, ⟨hy_mem, hy_root⟩, _⟩ := existsUnique_zeroHorizontalGradFunc_eq_zero hδ hω hstat
  have hy₀_mem := criticalLevel_mem_Ioo hδ hω hstat
  have hy_gt := (zeroHorizontalGradFunc_root_mem_Ioo hδ hω hstat hy_mem hy_root).1
  exact hydrodynamicPressure_reversal_below_horizontal_strictAntiOn P_atm hρ hg hd hε hδ hω hA
    hy_mem hy_root ⟨le_rfl, lt_trans hy₀_mem.1 hy_gt⟩

/-- Global extrema of `hydrodynamicPressure` on `periodicityBox` in the flow-reversal regime
(Figure `\ref{fig:hydrodyn}`, Right): when `P` is strictly decreasing in `y` on `[-1, 0]`, its
global maximum on `periodicityBox` is uniquely attained at `(-1/4, -1)` (bed below trough) and its
global minimum is uniquely attained at `(-1/4, 0)` (surface at trough). -/
theorem hydrodynamicPressure_reversal_global_extrema_unique
    (P_atm : ℝ) {ρ g d ε δ ω γ₁ y_plus : ℝ}
    (hρ : 0 < ρ) (hg : 0 < g) (hd : 0 < d) (hε : 0 < ε) (hδ : 0 < δ) (hω : 0 < ω)
    (hstat : stationaryVorticitySq δ < ω ^ 2)
    (hA : 0 < principalAmplitude δ ω (nondimSpeedMinus δ ω) γ₁)
    (hy_mem : y_plus ∈ Set.Icc (-1 : ℝ) 0)
    (hy_root : zeroHorizontalGradFunc δ ω (nondimSpeedMinus δ ω) y_plus = 0)
    (hPy : ∀ x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4),
      StrictAntiOn
        (fun y ↦ hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedMinus δ ω) γ₁ x y)
        (Set.Icc (-1) 0))
    {q : ℝ × ℝ} (hq : q ∈ periodicityBox) :
    (hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedMinus δ ω) γ₁ q.1 q.2 ≤
        hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4) (-1) ∧
      (hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedMinus δ ω) γ₁ q.1 q.2 =
        hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4) (-1) ↔
        q = (-1 / 4, -1))) ∧
    (hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4) 0 ≤
        hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedMinus δ ω) γ₁ q.1 q.2 ∧
      (hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedMinus δ ω) γ₁ q.1 q.2 =
        hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4) 0 ↔
        q = (-1 / 4, 0))) := by
  rcases q with ⟨x, y⟩
  rw [mem_periodicityBox] at hq
  rcases hq with ⟨hx1, hx2, hy1, hy2⟩
  set cHat := nondimSpeedMinus δ ω
  set P := hydrodynamicPressure P_atm ρ g d ε δ ω cHat γ₁
  have hx_mem : x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := ⟨hx1, hx2⟩
  have hy_mem_box : y ∈ Set.Icc (-1 : ℝ) 0 := ⟨hy1, hy2⟩
  have hlo_x : (-1 / 4 : ℝ) ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := ⟨le_rfl, by norm_num⟩
  have hhi_x : (1 / 4 : ℝ) ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := ⟨by norm_num, le_rfl⟩
  have hlo_y : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 := ⟨le_rfl, by norm_num⟩
  have hhi_y : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  have hy_ioo := zeroHorizontalGradFunc_root_mem_Ioo hδ hω hstat hy_mem hy_root
  have hy_gt_neg1 : -1 < y_plus := lt_trans (criticalLevel_mem_Ioo hδ hω hstat).1 hy_ioo.1
  have hy_lt_zero : y_plus < 0 := hy_ioo.2
  have hbed_anti : StrictAntiOn (fun x' ↦ P x' (-1)) (Set.Icc (-1 / 4) (1 / 4)) :=
    hydrodynamicPressure_reversal_below_horizontal_strictAntiOn P_atm hρ hg hd hε hδ hω hA
      hy_mem hy_root ⟨le_rfl, hy_gt_neg1⟩
  have htop_mono : StrictMonoOn (fun x' ↦ P x' 0) (Set.Icc (-1 / 4) (1 / 4)) :=
    hydrodynamicPressure_reversal_above_horizontal_strictMonoOn P_atm hρ hg hd hε hδ hω hA
      hy_mem hy_root ⟨hy_lt_zero, le_rfl⟩
  refine ⟨?_, ?_⟩
  · by_cases hy_lt : y < y_plus
    · have hanti_y := hydrodynamicPressure_reversal_below_horizontal_strictAntiOn P_atm hρ hg hd
        hε hδ hω hA hy_mem hy_root ⟨hy1, hy_lt⟩
      have h1 : P x y ≤ P (-1 / 4) y := hanti_y.antitoneOn hlo_x hx_mem hx1
      have h2 : P (-1 / 4) y ≤ P (-1 / 4) (-1) :=
        (hPy (-1 / 4) hlo_x).antitoneOn hlo_y hy_mem_box hy1
      refine ⟨le_trans h1 h2, ⟨fun heq ↦ ?_, fun hq_eq ↦ by rw [hq_eq]⟩⟩
      exact Prod.ext (hanti_y.injOn hx_mem hlo_x (le_antisymm h1 (by linarith)))
        ((hPy (-1 / 4) hlo_x).injOn hy_mem_box hlo_y (le_antisymm h2 (by linarith)))
    · push Not at hy_lt
      have h1 : P x y ≤ P (1 / 4) y := by
        rcases eq_or_lt_of_le hy_lt with hy_eq | hy_gt
        · dsimp only [P]
          rw [← hy_eq,
            hydrodynamicPressure_at_zeroHorizontalGradRoot P_atm ρ g d ε δ ω cHat γ₁ x y_plus
              hy_root,
            hydrodynamicPressure_at_zeroHorizontalGradRoot P_atm ρ g d ε δ ω cHat γ₁ (1 / 4) y_plus
              hy_root]
        · exact (hydrodynamicPressure_reversal_above_horizontal_strictMonoOn P_atm hρ hg hd hε hδ
            hω hA hy_mem hy_root ⟨hy_gt, hy2⟩).monotoneOn hx_mem hhi_x hx2
      have h2 : P (1 / 4) y < P (1 / 4) (-1) :=
        hPy (1 / 4) hhi_x hlo_y hy_mem_box (lt_of_lt_of_le hy_gt_neg1 hy_lt)
      have h3 : P (1 / 4) (-1) < P (-1 / 4) (-1) := hbed_anti hlo_x hhi_x (by norm_num)
      have hstrict : P x y < P (-1 / 4) (-1) := by linarith
      refine ⟨le_of_lt hstrict, ⟨fun heq ↦ False.elim (ne_of_lt hstrict heq), fun hq_eq ↦ ?_⟩⟩
      rcases Prod.mk.inj hq_eq with ⟨_, hy_eq⟩; linarith
  · by_cases hy_gt : y_plus < y
    · have hmono_y := hydrodynamicPressure_reversal_above_horizontal_strictMonoOn P_atm hρ hg hd
        hε hδ hω hA hy_mem hy_root ⟨hy_gt, hy2⟩
      have h1 : P (-1 / 4) 0 ≤ P (-1 / 4) y := (hPy (-1 / 4) hlo_x).antitoneOn hy_mem_box hhi_y hy2
      have h2 : P (-1 / 4) y ≤ P x y := hmono_y.monotoneOn hlo_x hx_mem hx1
      refine ⟨le_trans h1 h2, ⟨fun heq ↦ ?_, fun hq_eq ↦ by rw [hq_eq]⟩⟩
      exact Prod.ext (hmono_y.injOn hx_mem hlo_x (le_antisymm h2 (by linarith)).symm)
        ((hPy (-1 / 4) hlo_x).injOn hy_mem_box hhi_y (le_antisymm h1 (by linarith)).symm)
    · push Not at hy_gt
      have h1 : P (-1 / 4) 0 < P (1 / 4) 0 := htop_mono hlo_x hhi_x (by norm_num)
      have h2 : P (1 / 4) 0 < P (1 / 4) y :=
        hPy (1 / 4) hhi_x hy_mem_box hhi_y (lt_of_le_of_lt hy_gt hy_lt_zero)
      have h3 : P (1 / 4) y ≤ P x y := by
        rcases eq_or_lt_of_le hy_gt with hy_eq | hy_lt
        · dsimp only [P]
          rw [hy_eq,
            hydrodynamicPressure_at_zeroHorizontalGradRoot P_atm ρ g d ε δ ω cHat γ₁ (1 / 4)
              y_plus hy_root,
            hydrodynamicPressure_at_zeroHorizontalGradRoot P_atm ρ g d ε δ ω cHat γ₁ x
              y_plus hy_root]
        · exact (hydrodynamicPressure_reversal_below_horizontal_strictAntiOn P_atm hρ hg hd hε hδ
            hω hA hy_mem hy_root ⟨hy1, hy_lt⟩).antitoneOn hx_mem hhi_x hx2
      have hstrict : P (-1 / 4) 0 < P x y := by linarith
      refine ⟨le_of_lt hstrict, ⟨fun heq ↦ False.elim (ne_of_lt hstrict heq.symm), fun hq_eq ↦ ?_⟩⟩
      rcases Prod.mk.inj hq_eq with ⟨_, hy_eq⟩; linarith

/-- Global extrema on `periodicityBox` in the flow-reversal regime for small `ε`: unique global
maximum at `(-1/4, -1)` (bed below trough) and unique global minimum at `(-1/4, 0)` (surface at
trough). -/
theorem hydrodynamicPressure_reversal_global_extrema_unique_of_small_eps
    (P_atm : ℝ) {ρ g d ε δ ω γ₁ y_plus : ℝ}
    (hρ : 0 < ρ) (hg : 0 < g) (hd : 0 < d) (hε : 0 < ε) (hδ : 0 < δ) (hω : 0 < ω)
    (hstat : stationaryVorticitySq δ < ω ^ 2)
    (hA : 0 < principalAmplitude δ ω (nondimSpeedMinus δ ω) γ₁)
    (hy_mem : y_plus ∈ Set.Icc (-1 : ℝ) 0)
    (hy_root : zeroHorizontalGradFunc δ ω (nondimSpeedMinus δ ω) y_plus = 0)
    (hsmall : ε * (2 * Real.pi * δ ^ 2 * |γ₁| * (|nondimSpeedMinus δ ω| + 2 * |ω|) *
      Real.sinh (2 * Real.pi * δ)) < 1)
    {q : ℝ × ℝ} (hq : q ∈ periodicityBox) :
    (hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedMinus δ ω) γ₁ q.1 q.2 ≤
        hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4) (-1) ∧
      (hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedMinus δ ω) γ₁ q.1 q.2 =
        hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4) (-1) ↔
        q = (-1 / 4, -1))) ∧
    (hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4) 0 ≤
        hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedMinus δ ω) γ₁ q.1 q.2 ∧
      (hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedMinus δ ω) γ₁ q.1 q.2 =
        hydrodynamicPressure P_atm ρ g d ε δ ω (nondimSpeedMinus δ ω) γ₁ (-1 / 4) 0 ↔
        q = (-1 / 4, 0))) :=
  hydrodynamicPressure_reversal_global_extrema_unique P_atm hρ hg hd hε hδ hω hstat hA hy_mem
    hy_root
    (fun x _ ↦ hydrodynamicPressure_vertical_strictAntiOn P_atm hρ hg hd hε hδ ω
      (nondimSpeedMinus δ ω) γ₁ hsmall x)
    hq

end Papers.arxiv_2602_21077
