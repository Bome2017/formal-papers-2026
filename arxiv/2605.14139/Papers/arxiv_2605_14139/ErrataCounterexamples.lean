module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abu Safyan Ali, Elisa Calzola, Giacomo
   Dimarco, Lorenzo Pareschi, Thomas Rey, "How opinions shape epidemics: a graphon-based kinetic
   approach", arXiv:2605.14139 (v1), https://arxiv.org/abs/2605.14139. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2605_14139.OpinionDynamics

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compiled-Source Counterexamples for `arXiv:2605.14139v1`

Formal Lean 4 counterexamples on genuine analytical carriers witnessing mathematical discrepancies
in `arXiv:2605.14139v1` (documented in `README.md#formalization-notes`), proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2605_14139.counterexampleP`, `counterexampleD`, `counterexampleD_margin`,
  `erratum_prop_bounds_counterexample`: continuous piecewise-linear witness showing that defining
  `\lambda^*` via a minimum rather than a supremum fails to preserve `[-1, 1]`.
- `Papers.arxiv_2605_14139.smoothSymmP`, `smoothPolyD`, `smoothPolyD_ratio_eq_and_ge`,
  `smoothPolyD_margin`, `erratum_prop_bounds_smooth_symm_counterexample`: smooth (`C^\infty`)
  symmetric-kernel and even-polynomial-diffusion counterexample attaining both `\lambda_{\min} =
  1 / 4` (at `x = y = 0`) and `d = 7 / 9` (at `w = 1 / 2`) with both noise bounds satisfied, yet
  producing post-interaction opinion `13 / 12 > 1`.
- `Papers.arxiv_2605_14139.sqrtDiffusion`, `erratum_sqrt_diffusion_no_min`: non-existence of a
  minimum element of `{(1 - |w|) / D(x, w) : D(x, w) \neq 0}` for `D(x, w) = \sqrt{1 - w^2}`.
- `Papers.arxiv_2605_14139.symmWeakCollisionMoment`, `erratum_weekform_first_moment_vanishes`,
  `erratum_weekform_vs_fp_counterexample`: discrepancy between the two-agent symmetrized weak
  collision bracket and the grazing-limit Fokker--Planck first moment across compartments.
- `Papers.arxiv_2605_14139.erratum_epidemicStep_sign_counterexample`: failure of total SEIR mass
  conservation when the susceptible operator-splitting equation uses `+\mathcal K` instead of
  `-\mathcal K`, yielding total rate `2 \mathcal K > 0` on positive incidence data.

## Source correspondence

1. **Bounds-preservation proposition (`arXiv:2605.14139v1`, Section 2.4, `\eqref{prop_1}`--
   `\eqref{prop_2}`, lines 612--630)**: `erratum_prop_bounds_counterexample` and
   `erratum_prop_bounds_smooth_symm_counterexample`.
2. **Non-existence of the minimum in `\eqref{prop_2}` (`arXiv:2605.14139v1`, Section 2.4,
   line 624) for `D(x, w) = \sqrt{1 - w^2}`**: `erratum_sqrt_diffusion_no_min`.
3. **Symmetrized weak collision operator (`arXiv:2605.14139v1`, Section 2.4, `\eqref{weekform}`)
   vs. grazing-limit Fokker--Planck operator (`\eqref{eq:FP_operator}`)**:
   `erratum_weekform_first_moment_vanishes` and `erratum_weekform_vs_fp_counterexample`.
4. **Susceptible incidence sign in the operator-splitting epidemic step (`arXiv:2605.14139v1`,
   Section 4, `\eqref{eq:epidemic_step}`, line 1210, vs. Section 2.3, `\eqref{eq:SEIR}`, line
   521)**: `erratum_epidemicStep_sign_counterexample`.
-/

public section

namespace Papers.arxiv_2605_14139

open Set MeasureTheory
open scoped Interval

/-! ### Counterexample 1: Minimum-Based Bounds-Preservation Condition -/

/-- Continuous interaction kernel `P(w, w_*, x, y) = (3 + w_*) / 4` taking values in
`[1 / 2, 1] ⊆ (0, 1]` on `[-1, 1]^2 × [0, 1]^2`, attaining its minimum `1 / 2` at `w_* = -1` and
its maximum `1` at `w_* = 1`. -/
noncomputable def counterexampleP (_ wStar _ _ : ℝ) : ℝ := (3 + wStar) / 4

/-- Defining formula for `counterexampleP`. -/
@[simp]
theorem counterexampleP_def (w wStar x y : ℝ) :
    counterexampleP w wStar x y = (3 + wStar) / 4 := by
  rfl

/-- Continuous boundary-vanishing diffusion coefficient `D(x, w) = 1 - |w|` on `[0, 1] × [-1, 1]`,
vanishing at `w = ±1` with uniform diffusion margin `1`. -/
def counterexampleD (_ w : ℝ) : ℝ := 1 - |w|

/-- Defining formula for `counterexampleD`. -/
@[simp]
theorem counterexampleD_def (x w : ℝ) :
    counterexampleD x w = 1 - |w| := by
  rfl

/-- The diffusion coefficient `counterexampleD` vanishes at `w = ±1` and has uniform diffusion
margin `diffusionMarginInf counterexampleD = 1`. -/
theorem counterexampleD_margin :
    (∀ x : ℝ, counterexampleD x 1 = 0 ∧ counterexampleD x (-1) = 0) ∧
      diffusionMarginInf counterexampleD = 1 := by
  refine ⟨fun x ↦ ⟨by simp only [counterexampleD_def]; norm_num,
    by simp only [counterexampleD_def]; norm_num⟩, ?_⟩
  rw [diffusionMarginInf_def]
  set S : Set ℝ := {r | ∃ x ∈ Icc (0 : ℝ) 1, ∃ w ∈ Icc (-1 : ℝ) 1,
    counterexampleD x w ≠ 0 ∧ r = (1 - |w|) / |counterexampleD x w|}
  have h1_mem : (1 : ℝ) ∈ S := by
    refine ⟨0, ⟨by norm_num, by norm_num⟩, 0, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · simp only [counterexampleD_def]
      norm_num
    · simp only [counterexampleD_def]
      norm_num
  have h_eq_one : ∀ r ∈ S, r = 1 := by
    rintro r ⟨x, _, w, hw, hDw, rfl⟩
    rw [counterexampleD_def] at hDw ⊢
    have hw_abs : |w| ≤ 1 := abs_le.mpr hw
    have h_pos : 0 < 1 - |w| := lt_of_le_of_ne (sub_nonneg.mpr hw_abs) hDw.symm
    rw [abs_of_pos h_pos, div_self h_pos.ne']
  exact le_antisymm
    (csInf_le ⟨1, fun r hr ↦ (h_eq_one r hr).ge⟩ h1_mem)
    (le_csInf ⟨1, h1_mem⟩ fun r hr ↦ (h_eq_one r hr).ge)

/-- Counterexample to the minimum-based bounds-preservation condition: with `counterexampleP` and
`counterexampleD`, every stated hypothesis holds (`D(x, ±1) = 0`, `0 < P ≤ 1`, `0 < α ≤ 1 / 2`,
minimum `λ_min = 1 / 4` attained on `[-1, 1]^2 × [0, 1]^2`, `d = 1`, and
`|ζJH|, |ζHJ| ≤ (1 - 1 / 4) * d`), yet both post-interaction opinions equal `5 / 4` and escape
`[-1, 1]`. -/
theorem erratum_prop_bounds_counterexample :
    ∃ α w wStar x y ζHJ ζJH : ℝ,
      (∀ x' ∈ Icc (0 : ℝ) 1, counterexampleD x' 1 = 0 ∧ counterexampleD x' (-1) = 0) ∧
      (w ∈ Icc (-1 : ℝ) 1 ∧ wStar ∈ Icc (-1 : ℝ) 1 ∧
        x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1) ∧
      (∀ u ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1,
        ∀ x' ∈ Icc (0 : ℝ) 1, ∀ y' ∈ Icc (0 : ℝ) 1,
        0 < counterexampleP u v x' y' ∧ counterexampleP u v x' y' ≤ 1) ∧
      (0 < α ∧ α ≤ 1 / 2) ∧
      ((∀ u ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1,
        ∀ x' ∈ Icc (0 : ℝ) 1, ∀ y' ∈ Icc (0 : ℝ) 1,
        (1 / 4 : ℝ) ≤ α * counterexampleP u v x' y') ∧
        (∀ u ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (0 : ℝ) 1, ∀ y' ∈ Icc (0 : ℝ) 1,
        α * counterexampleP u (-1) x' y' = 1 / 4)) ∧
      diffusionMarginInf counterexampleD = 1 ∧
      (|ζJH| ≤ (1 - 1 / 4) * diffusionMarginInf counterexampleD ∧
        |ζHJ| ≤ (1 - 1 / 4) * diffusionMarginInf counterexampleD) ∧
      (opinionPost1 α counterexampleP counterexampleD w wStar x y ζHJ = 5 / 4 ∧
        1 < opinionPost1 α counterexampleP counterexampleD w wStar x y ζHJ) ∧
      (opinionPost2 α counterexampleP counterexampleD wStar w y x ζJH = 5 / 4 ∧
        1 < opinionPost2 α counterexampleP counterexampleD wStar w y x ζJH) := by
  refine ⟨1 / 2, 0, 1, 0, 0, 3 / 4, 3 / 4, ?_⟩
  refine ⟨fun x' _ ↦ counterexampleD_margin.1 x',
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
    ?_, ⟨by norm_num, by norm_num⟩, ?_, counterexampleD_margin.2, ?_, ?_, ?_⟩
  · intro u _ v hv x' _ y' _
    simp only [counterexampleP_def]
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  · refine ⟨fun u _ v hv x' _ y' _ ↦ ?_, fun u _ x' _ y' _ ↦ ?_⟩
    · simp only [counterexampleP_def]
      linarith [hv.1]
    · simp only [counterexampleP_def]
      norm_num
  · rw [counterexampleD_margin.2]
    exact ⟨by norm_num, by norm_num⟩
  · have h1 : opinionPost1 (1 / 2) counterexampleP counterexampleD 0 1 0 0 (3 / 4) = 5 / 4 := by
      rw [opinionPost1_def, counterexampleP_def, counterexampleD_def]
      norm_num
    exact ⟨h1, by linarith⟩
  · have h2 : opinionPost2 (1 / 2) counterexampleP counterexampleD 1 0 0 0 (3 / 4) = 5 / 4 := by
      rw [opinionPost2_def, counterexampleP_def, counterexampleD_def]
      norm_num
    exact ⟨h2, by linarith⟩

/-! ### Counterexample 1b: Smooth Symmetric Kernel and Attained Polynomial Margin -/

/-- Smooth symmetric interaction kernel `P(w, w_*, x, y) = (1 + x * y) / 2` taking values in
`[1 / 2, 1] ⊆ (0, 1]` on `[-1, 1]^2 × [0, 1]^2`, with minimum `1 / 2` attained at `x = y = 0`. -/
noncomputable def smoothSymmP (_ _ x y : ℝ) : ℝ := (1 + x * y) / 2

/-- Defining formula for `smoothSymmP`. -/
@[simp]
theorem smoothSymmP_def (w wStar x y : ℝ) :
    smoothSymmP w wStar x y = (1 + x * y) / 2 := by
  rfl

/-- Symmetry `smoothSymmP w wStar x y = smoothSymmP wStar w y x`. -/
theorem smoothSymmP_symm (w wStar x y : ℝ) :
    smoothSymmP w wStar x y = smoothSymmP wStar w y x := by
  simp only [smoothSymmP_def, mul_comm]

/-- Smooth even polynomial diffusion coefficient
`D(x, w) = (1 - w ^ 2) * (1 - (4 / 7) * w ^ 2)` vanishing at `w = ±1` and strictly positive on
`(-1, 1)`. -/
noncomputable def smoothPolyD (_ w : ℝ) : ℝ := (1 - w ^ 2) * (1 - (4 / 7 : ℝ) * w ^ 2)

/-- Defining formula for `smoothPolyD`. -/
@[simp]
theorem smoothPolyD_def (x w : ℝ) :
    smoothPolyD x w = (1 - w ^ 2) * (1 - (4 / 7 : ℝ) * w ^ 2) := by
  rfl

/-- On `[-1, 1]` wherever `smoothPolyD x w ≠ 0`, `smoothPolyD x w` is strictly positive, the ratio
`(1 - |w|) / smoothPolyD x w` simplifies to `1 / ((1 + |w|) * (1 - (4 / 7) * w ^ 2)) ≥ 7 / 9`, and
the lower bound `7 / 9` is attained at `w = 1 / 2`. -/
theorem smoothPolyD_ratio_eq_and_ge :
    (∀ x : ℝ, ∀ w ∈ Icc (-1 : ℝ) 1, smoothPolyD x w ≠ 0 →
      0 < smoothPolyD x w ∧
      (1 - |w|) / smoothPolyD x w = 1 / ((1 + |w|) * (1 - (4 / 7 : ℝ) * w ^ 2)) ∧
      (7 / 9 : ℝ) ≤ (1 - |w|) / smoothPolyD x w) ∧
    (∀ x : ℝ, smoothPolyD x (1 / 2) ≠ 0 ∧
      (1 - |(1 / 2 : ℝ)|) / smoothPolyD x (1 / 2) = 7 / 9) := by
  refine ⟨fun x w hw hDw ↦ ?_, fun x ↦ ?_⟩
  · have hw_sq : w ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
    have h_fac2 : 0 < 1 - (4 / 7 : ℝ) * w ^ 2 := by linarith
    have h_fac1_ne : 1 - w ^ 2 ≠ 0 := fun h0 ↦ hDw (by rw [smoothPolyD_def, h0, zero_mul])
    have h_fac1_pos : 0 < 1 - w ^ 2 :=
      lt_of_le_of_ne (sub_nonneg.mpr hw_sq) h_fac1_ne.symm
    have hD_pos : 0 < smoothPolyD x w := by
      rw [smoothPolyD_def]
      exact mul_pos h_fac1_pos h_fac2
    have h_abs_fac : 1 - w ^ 2 = (1 - |w|) * (1 + |w|) := by
      rw [← sq_abs w]
      ring
    have h_one_add : 0 < 1 + |w| := by positivity
    have h_num_pos : 0 < 1 - |w| := by nlinarith
    have h_ratio : (1 - |w|) / smoothPolyD x w =
        1 / ((1 + |w|) * (1 - (4 / 7 : ℝ) * w ^ 2)) := by
      rw [smoothPolyD_def, h_abs_fac]
      field_simp [h_num_pos.ne', h_one_add.ne', h_fac2.ne']
    have h_denom_pos : 0 < (1 + |w|) * (1 - (4 / 7 : ℝ) * w ^ 2) := mul_pos h_one_add h_fac2
    have h_denom_le : (1 + |w|) * (1 - (4 / 7 : ℝ) * w ^ 2) ≤ 9 / 7 := by
      have h_diff : 9 / 7 - (1 + |w|) * (1 - (4 / 7 : ℝ) * |w| ^ 2) =
          (2 * |w| - 1) ^ 2 * (|w| + 2) / 7 := by ring
      have h_nonneg : 0 ≤ (2 * |w| - 1) ^ 2 * (|w| + 2) / 7 := by positivity
      rw [sq_abs] at h_diff
      linarith
    have h_ge : (7 / 9 : ℝ) ≤ (1 - |w|) / smoothPolyD x w := by
      rw [h_ratio, le_div_iff₀ h_denom_pos]
      linarith
    exact ⟨hD_pos, h_ratio, h_ge⟩
  · rw [smoothPolyD_def]
    norm_num

/-- The smooth even polynomial diffusion `smoothPolyD` vanishes at `w = ±1`, is strictly positive
on `(-1, 1)`, and has attained diffusion margin `diffusionMarginInf smoothPolyD = 7 / 9`. -/
theorem smoothPolyD_margin :
    (∀ x : ℝ, smoothPolyD x 1 = 0 ∧ smoothPolyD x (-1) = 0) ∧
    (∀ x : ℝ, ∀ w ∈ Ioo (-1 : ℝ) 1, 0 < smoothPolyD x w) ∧
    diffusionMarginInf smoothPolyD = 7 / 9 := by
  refine ⟨fun x ↦ ⟨by rw [smoothPolyD_def]; norm_num, by rw [smoothPolyD_def]; norm_num⟩,
    fun x w hw ↦ ?_, ?_⟩
  · rw [smoothPolyD_def]
    have hw_sq : w ^ 2 < 1 := by nlinarith [hw.1, hw.2]
    exact mul_pos (by linarith) (by linarith)
  · rw [diffusionMarginInf_def]
    set S : Set ℝ := {r | ∃ x ∈ Icc (0 : ℝ) 1, ∃ w ∈ Icc (-1 : ℝ) 1,
      smoothPolyD x w ≠ 0 ∧ r = (1 - |w|) / |smoothPolyD x w|}
    have h_att := smoothPolyD_ratio_eq_and_ge.2 0
    have h_pos_half : 0 < smoothPolyD 0 (1 / 2) := by
      rw [smoothPolyD_def]
      norm_num
    have h_mem : (7 / 9 : ℝ) ∈ S := by
      refine ⟨0, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, h_att.1, ?_⟩
      rw [abs_of_pos h_pos_half, h_att.2]
    have h_lb : ∀ r ∈ S, (7 / 9 : ℝ) ≤ r := by
      rintro r ⟨x, _, w, hw, hDw, rfl⟩
      obtain ⟨hD_pos, _, h_ge⟩ := smoothPolyD_ratio_eq_and_ge.1 x w hw hDw
      rwa [abs_of_pos hD_pos]
    exact le_antisymm (csInf_le ⟨7 / 9, h_lb⟩ h_mem) (le_csInf ⟨7 / 9, h_mem⟩ h_lb)

/-- Smooth symmetric counterexample to the minimum-based bounds-preservation condition:
`smoothSymmP` and `smoothPolyD` are `C^∞`, `smoothSymmP` is symmetric with values in
`[1 / 2, 1] ⊆ (0, 1]` on `[-1, 1]^2 × [0, 1]^2`, `smoothPolyD` is even, vanishes at `w = ±1`, and
is strictly positive on `(-1, 1)`, the minimum `λ_min = 1 / 4` is attained at `x = y = 0` and the
minimum ratio `d = 7 / 9` is attained at `w = 1 / 2`, and with `α = 1 / 2`, `w = 0`, `wStar = 1`,
`x = 1`, `y = 1`, `ζHJ = 7 / 12`, `ζJH = 0`, both `|ζJH| ≤ (1 - 1 / 4) * (7 / 9)` and
`|ζHJ| ≤ (1 - 1 / 4) * (7 / 9)` hold, yet
`opinionPost1 (1 / 2) smoothSymmP smoothPolyD 0 1 1 1 (7 / 12) = 13 / 12 > 1`. -/
theorem erratum_prop_bounds_smooth_symm_counterexample :
    let α : ℝ := 1 / 2
    let S_ratio : Set ℝ := {r | ∃ x' ∈ Icc (0 : ℝ) 1, ∃ w' ∈ Icc (-1 : ℝ) 1,
      smoothPolyD x' w' ≠ 0 ∧ r = (1 - |w'|) / smoothPolyD x' w'}
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ smoothSymmP p.1.1 p.1.2 p.2.1 p.2.2) ∧
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ smoothPolyD p.1 p.2) ∧
    (∀ u v x' y' : ℝ, smoothSymmP u v x' y' = smoothSymmP v u y' x') ∧
    (∀ x' : ℝ, smoothPolyD x' 1 = 0 ∧ smoothPolyD x' (-1) = 0 ∧
      (∀ u : ℝ, smoothPolyD x' (-u) = smoothPolyD x' u) ∧
      (∀ u ∈ Ioo (-1 : ℝ) 1, 0 < smoothPolyD x' u)) ∧
    (∀ u ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1,
      ∀ x' ∈ Icc (0 : ℝ) 1, ∀ y' ∈ Icc (0 : ℝ) 1,
      (1 / 2 : ℝ) ≤ smoothSymmP u v x' y' ∧ smoothSymmP u v x' y' ≤ 1 ∧
      (1 / 4 : ℝ) ≤ α * smoothSymmP u v x' y') ∧
    α * smoothSymmP 0 1 0 0 = 1 / 4 ∧
    ((7 / 9 : ℝ) ∈ S_ratio ∧ (∀ r ∈ S_ratio, (7 / 9 : ℝ) ≤ r) ∧
      diffusionMarginInf smoothPolyD = 7 / 9) ∧
    (|(0 : ℝ)| ≤ (1 - 1 / 4) * (7 / 9) ∧ |(7 / 12 : ℝ)| ≤ (1 - 1 / 4) * (7 / 9) ∧
      opinionPost1 α smoothSymmP smoothPolyD 0 1 1 1 (7 / 12) = 13 / 12 ∧
      1 < opinionPost1 α smoothSymmP smoothPolyD 0 1 1 1 (7 / 12)) := by
  intro α S_ratio
  refine ⟨?_, ?_, smoothSymmP_symm, ?_, ?_, ?_, ?_, ?_⟩
  · change ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (1 + p.2.1 * p.2.2) / 2)
    fun_prop
  · change ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ (1 - p.2 ^ 2) * (1 - (4 / 7 : ℝ) * p.2 ^ 2))
    fun_prop
  · intro x'
    refine ⟨(smoothPolyD_margin.1 x').1, (smoothPolyD_margin.1 x').2, fun u ↦ ?_,
      smoothPolyD_margin.2.1 x'⟩
    simp only [smoothPolyD_def, even_two.neg_pow]
  · intro u _ v _ x' hx' y' hy'
    simp only [smoothSymmP_def, α]
    have hxy0 : 0 ≤ x' * y' := mul_nonneg hx'.1 hy'.1
    have hxy1 : x' * y' ≤ 1 := by nlinarith [hx'.1, hx'.2, hy'.1, hy'.2]
    exact ⟨by linarith, by linarith, by linarith⟩
  · simp only [smoothSymmP_def, α]
    norm_num
  · refine ⟨⟨0, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩,
      (smoothPolyD_ratio_eq_and_ge.2 0).1, (smoothPolyD_ratio_eq_and_ge.2 0).2.symm⟩,
      ?_, smoothPolyD_margin.2.2⟩
    rintro r ⟨x', _, w', hw', hDw', rfl⟩
    exact (smoothPolyD_ratio_eq_and_ge.1 x' w' hw' hDw').2.2
  · have hpost : opinionPost1 α smoothSymmP smoothPolyD 0 1 1 1 (7 / 12) = 13 / 12 := by
      rw [opinionPost1_def, smoothSymmP_def, smoothPolyD_def]
      norm_num [α]
    rw [hpost]
    norm_num

/-! ### Counterexample 2: Non-Existence of Minimum Margin for `D(x, w) = √(1 - w^2)` -/

/-- Boundary-vanishing square-root diffusion coefficient `D(x, w) = √(1 - w ^ 2)` on
`[0, 1] × [-1, 1]`. -/
noncomputable def sqrtDiffusion (_ w : ℝ) : ℝ := √(1 - w ^ 2)

/-- Defining formula for `sqrtDiffusion`. -/
@[simp]
theorem sqrtDiffusion_def (x w : ℝ) : sqrtDiffusion x w = √(1 - w ^ 2) := by
  rfl

/-- For `sqrtDiffusion x w = √(1 - w ^ 2)`, the boundary condition `D(x, ±1) = 0` holds and every
element of the ratio set `S = {(1 - |w|) / D(x, w) : x ∈ [0, 1], w ∈ [-1, 1], D(x, w) ≠ 0}` is
strictly positive, yet `sInf S = 0` (and `diffusionMarginInf sqrtDiffusion = 0`), so `S` has no
minimum element. -/
theorem erratum_sqrt_diffusion_no_min :
    let S : Set ℝ := {r | ∃ x' ∈ Icc (0 : ℝ) 1, ∃ w' ∈ Icc (-1 : ℝ) 1,
      sqrtDiffusion x' w' ≠ 0 ∧ r = (1 - |w'|) / sqrtDiffusion x' w'}
    (∀ x : ℝ, sqrtDiffusion x 1 = 0 ∧ sqrtDiffusion x (-1) = 0) ∧
    (∀ r ∈ S, 0 < r) ∧
    sInf S = 0 ∧
    (¬ ∃ r₀ ∈ S, ∀ r ∈ S, r₀ ≤ r) ∧
    diffusionMarginInf sqrtDiffusion = 0 := by
  intro S
  have h_bnd : ∀ x : ℝ, sqrtDiffusion x 1 = 0 ∧ sqrtDiffusion x (-1) = 0 := by
    intro x
    simp only [sqrtDiffusion_def]
    norm_num
  have h_pos : ∀ r ∈ S, 0 < r := by
    rintro r ⟨x', _, w', hw', hDw', rfl⟩
    rw [sqrtDiffusion_def] at hDw' ⊢
    have h_sq_le : w' ^ 2 ≤ 1 := by nlinarith [hw'.1, hw'.2]
    have h_nonneg : 0 ≤ 1 - w' ^ 2 := sub_nonneg.mpr h_sq_le
    have h_sq_pos : 0 < 1 - w' ^ 2 := by
      by_contra hle
      have h0 : 1 - w' ^ 2 = 0 := le_antisymm (not_lt.mp hle) h_nonneg
      exact hDw' (by rw [h0, Real.sqrt_zero])
    have h_fac : (1 - |w'|) * (1 + |w'|) = 1 - w' ^ 2 := by
      rw [← sq_abs w']
      ring
    have h_one_add : 0 < 1 + |w'| := by positivity
    have h_num_pos : 0 < 1 - |w'| := by nlinarith
    exact div_pos h_num_pos (Real.sqrt_pos.mpr h_sq_pos)
  have h_small : ∀ ε : ℝ, 0 < ε → ∃ r ∈ S, r < ε := by
    intro ε hε
    set δ : ℝ := min (1 / 2) (ε ^ 2 / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_eps : δ ≤ ε ^ 2 / 4 := min_le_right _ _
    set w' : ℝ := 1 - δ
    have hw'_mem : w' ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hw'_nonneg : 0 ≤ w' := by linarith
    have h_num : 1 - |w'| = δ := by
      rw [abs_of_nonneg hw'_nonneg]
      ring
    have h_sq : 1 - w' ^ 2 = δ * (2 - δ) := by
      simp only [w']
      ring
    have h_le_sq : δ ≤ 1 - w' ^ 2 := by
      rw [h_sq]
      nlinarith
    have hsqrt_δ_pos : 0 < √δ := Real.sqrt_pos.mpr hδ_pos
    have hsqrt_le : √δ ≤ sqrtDiffusion 0 w' := by
      rw [sqrtDiffusion_def]
      exact Real.sqrt_le_sqrt h_le_sq
    have hD_pos : 0 < sqrtDiffusion 0 w' := lt_of_lt_of_le hsqrt_δ_pos hsqrt_le
    refine ⟨(1 - |w'|) / sqrtDiffusion 0 w',
      ⟨0, ⟨by norm_num, by norm_num⟩, w', hw'_mem, hD_pos.ne', rfl⟩, ?_⟩
    rw [h_num]
    have h_div_le : δ / sqrtDiffusion 0 w' ≤ δ / √δ :=
      div_le_div_of_nonneg_left hδ_pos.le hsqrt_δ_pos hsqrt_le
    have h_div_sqrt : δ / √δ = √δ := by
      rw [div_eq_iff hsqrt_δ_pos.ne', Real.mul_self_sqrt hδ_pos.le]
    have h_sqrt_lt : √δ < ε := by
      rw [Real.sqrt_lt' hε]
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      linarith
    linarith
  have hS_ne : S.Nonempty := by
    refine ⟨(1 - |0|) / sqrtDiffusion 0 0, 0, ⟨by norm_num, by norm_num⟩,
      0, ⟨by norm_num, by norm_num⟩, ?_, rfl⟩
    simp [sqrtDiffusion_def]
  have hS_bdd : BddBelow S := ⟨0, fun r hr ↦ (h_pos r hr).le⟩
  have hsInf_nonneg : 0 ≤ sInf S := le_csInf hS_ne fun r hr ↦ (h_pos r hr).le
  have hsInf_nonpos : sInf S ≤ 0 := by
    by_contra hgt
    obtain ⟨r, hrS, hr_lt⟩ := h_small (sInf S) (not_le.mp hgt)
    exact (csInf_le hS_bdd hrS).not_gt hr_lt
  have hsInf_eq : sInf S = 0 := le_antisymm hsInf_nonpos hsInf_nonneg
  have h_no_min : ¬ ∃ r₀ ∈ S, ∀ r ∈ S, r₀ ≤ r := by
    rintro ⟨r₀, hr₀S, hr₀_min⟩
    obtain ⟨r, hrS, hr_lt⟩ := h_small r₀ (h_pos r₀ hr₀S)
    exact (hr₀_min r hrS).not_gt hr_lt
  have h_margin : diffusionMarginInf sqrtDiffusion = 0 := by
    rw [diffusionMarginInf_def]
    have h_set : {r | ∃ x ∈ Icc (0 : ℝ) 1, ∃ w ∈ Icc (-1 : ℝ) 1,
        sqrtDiffusion x w ≠ 0 ∧ r = (1 - |w|) / |sqrtDiffusion x w|} = S := by
      ext r
      refine ⟨?_, ?_⟩
      · rintro ⟨x, hx, w, hw, hD, rfl⟩
        have hD_nonneg : 0 ≤ sqrtDiffusion x w := by
          rw [sqrtDiffusion_def]
          exact Real.sqrt_nonneg _
        refine ⟨x, hx, w, hw, hD, ?_⟩
        rw [abs_of_nonneg hD_nonneg]
      · rintro ⟨x, hx, w, hw, hD, rfl⟩
        have hD_nonneg : 0 ≤ sqrtDiffusion x w := by
          rw [sqrtDiffusion_def]
          exact Real.sqrt_nonneg _
        refine ⟨x, hx, w, hw, hD, ?_⟩
        rw [abs_of_nonneg hD_nonneg]
    rw [h_set, hsInf_eq]
  exact ⟨h_bnd, h_pos, hsInf_eq, h_no_min, h_margin⟩

/-! ### Counterexample 3: Symmetrized Weak Collision Operator vs. Grazing-Limit Fokker--Planck -/

/-- Deterministic zero-noise evaluation of the symmetrized weak collision operator applied to
test observable `φ` against joint compartment densities `fJ` and `fH` on `[0, 1] × [-1, 1]`. -/
noncomputable def symmWeakCollisionMoment (B : ℝ → ℝ → ℝ) (α : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ) (fJ fH : ℝ → ℝ → ℝ)
    (φ : ℝ → ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1,
    ∫ w in Icc (-1 : ℝ) 1, ∫ wStar in Icc (-1 : ℝ) 1,
      B x y * (φ x (opinionPost1 α P D w wStar x y 0) +
        φ y (opinionPost2 α P D w wStar x y 0) - φ x w - φ y wStar) *
        fJ x w * fH y wStar

/-- Defining formula for `symmWeakCollisionMoment`. -/
@[simp]
theorem symmWeakCollisionMoment_def (B : ℝ → ℝ → ℝ) (α : ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → ℝ) (D : ℝ → ℝ → ℝ) (fJ fH : ℝ → ℝ → ℝ)
    (φ : ℝ → ℝ → ℝ) :
    symmWeakCollisionMoment B α P D fJ fH φ =
      (1 / 2 : ℝ) * ∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1,
        ∫ w in Icc (-1 : ℝ) 1, ∫ wStar in Icc (-1 : ℝ) 1,
          B x y * (φ x (opinionPost1 α P D w wStar x y 0) +
            φ y (opinionPost2 α P D w wStar x y 0) - φ x w - φ y wStar) *
            fJ x w * fH y wStar := by
  rfl

/-- For `B ≡ 1`, `P ≡ 1`, and `φ(x, w) = w`, the symmetrized weak collision first-moment integral
vanishes identically for arbitrary compartment densities `fJ` and `fH`. -/
theorem erratum_weekform_first_moment_vanishes (α : ℝ) (D fJ fH : ℝ → ℝ → ℝ) :
    symmWeakCollisionMoment (fun _ _ ↦ 1) α (fun _ _ _ _ ↦ 1) D fJ fH
      (fun _ w ↦ w) = 0 := by
  rw [symmWeakCollisionMoment_def]
  have h_inner : ∀ x y w wStar : ℝ,
      (1 : ℝ) * (opinionPost1 α (fun _ _ _ _ ↦ 1) D w wStar x y 0 +
        opinionPost2 α (fun _ _ _ _ ↦ 1) D w wStar x y 0 - w - wStar) *
        fJ x w * fH y wStar = 0 := by
    intro x y w wStar
    have hsum := opinionPost_sum_eq α (fun _ _ _ _ ↦ (1 : ℝ)) D w wStar x y rfl
    rw [hsum]
    ring
  simp_rw [h_inner, integral_zero, mul_zero]

private lemma integral_Icc_of_hasDerivAt {a b : ℝ} (hab : a ≤ b) (F f : ℝ → ℝ)
    (hderiv : ∀ x, HasDerivAt F (f x) x) (hf : Continuous f) :
    ∫ x in Icc a b, f x = F b - F a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    (hf.intervalIntegrable a b)

/-- Explicit witness comparing the symmetrized weak collision moment against the grazing-limit
Fokker--Planck first moment (`integral_mul_opinionFPOp_eq`): for `B ≡ 1`, `P ≡ 1`,
`D(x, w) = 1 - w^2`, `α = 1 / 4`, `σ = 1 / 10`, `fJ(x, w) = (3 / 4)(1 - w^2)` (mass `1`,
mean `0`, satisfying zero-flux boundary conditions at `w = ±1`), and `fH(x, w) = (1 + w) / 2`
(mass `1`, mean `1 / 3`), as well as for `fJ_const ≡ 1 / 2` (mass `1`, mean `0`), the symmetrized
weak collision first moment is `0`, whereas the grazing-limit Fokker--Planck first-moment integral
equals `α * ρJ * ρH * (mH - mJ) = 1 / 12 ≠ 0`. -/
theorem erratum_weekform_vs_fp_counterexample :
    let B : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let P : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ ↦ 1
    let D : ℝ → ℝ → ℝ := fun _ w ↦ 1 - w ^ 2
    let α : ℝ := 1 / 4
    let σ : ℝ := 1 / 10
    let fJ_const : ℝ → ℝ → ℝ := fun _ _ ↦ 1 / 2
    let fJ : ℝ → ℝ → ℝ := fun _ w ↦ (3 / 4 : ℝ) * (1 - w ^ 2)
    let fH : ℝ → ℝ → ℝ := fun _ w ↦ (1 + w) / 2
    (∫ x in Icc (0 : ℝ) 1, ∫ w in Icc (-1 : ℝ) 1, fJ_const x w = 1) ∧
    (∫ x in Icc (0 : ℝ) 1, ∫ w in Icc (-1 : ℝ) 1, w * fJ_const x w = 0) ∧
    (∫ x in Icc (0 : ℝ) 1, ∫ w in Icc (-1 : ℝ) 1, fJ x w = 1) ∧
    (∫ x in Icc (0 : ℝ) 1, ∫ w in Icc (-1 : ℝ) 1, w * fJ x w = 0) ∧
    (∫ x in Icc (0 : ℝ) 1, ∫ w in Icc (-1 : ℝ) 1, fH x w = 1) ∧
    (∫ x in Icc (0 : ℝ) 1, ∫ w in Icc (-1 : ℝ) 1, w * fH x w = 1 / 3) ∧
    symmWeakCollisionMoment B α P D fJ_const fH (fun _ w ↦ w) = 0 ∧
    symmWeakCollisionMoment B α P D fJ fH (fun _ w ↦ w) = 0 ∧
    (∀ x : ℝ,
      ∫ w in (-1 : ℝ)..1,
        w * opinionFPOp α σ (fpDrift B P fH x) (fun _ ↦ fpDiff B fH x) (D x) (fJ x) w =
        α * 1 * 1 * (1 / 3 - 0)) ∧
    α * (1 : ℝ) * 1 * (1 / 3 - 0) ≠ 0 := by
  intro B P D α σ fJ_const fJ fH
  have h_le01 : (0 : ℝ) ≤ 1 := by norm_num
  have h_le11 : (-1 : ℝ) ≤ 1 := by norm_num
  have h_const_x : ∀ c : ℝ, ∫ _ in Icc (0 : ℝ) 1, c = c := by
    intro c
    have h := integral_Icc_of_hasDerivAt h_le01 (fun x : ℝ ↦ c * x) (fun _ ↦ c)
      (fun x ↦ by simpa using (hasDerivAt_id x).const_mul c) continuous_const
    linarith
  have h_rho_Jc : ∫ x in Icc (0 : ℝ) 1, ∫ w in Icc (-1 : ℝ) 1, fJ_const x w = 1 := by
    have hw : ∫ _ in Icc (-1 : ℝ) 1, (1 / 2 : ℝ) = 1 := by
      have h := integral_Icc_of_hasDerivAt h_le11 (fun w : ℝ ↦ (1 / 2 : ℝ) * w)
        (fun _ ↦ (1 / 2 : ℝ)) (fun w ↦ by simpa using (hasDerivAt_id w).const_mul (1 / 2 : ℝ))
        continuous_const
      linarith
    simp_rw [fJ_const, hw, h_const_x]
  have h_mean_Jc : ∫ x in Icc (0 : ℝ) 1, ∫ w in Icc (-1 : ℝ) 1, w * fJ_const x w = 0 := by
    have hw : ∫ w in Icc (-1 : ℝ) 1, w * (1 / 2 : ℝ) = 0 := by
      have h := integral_Icc_of_hasDerivAt h_le11 (fun w : ℝ ↦ w ^ 2 / 4)
        (fun w ↦ w * (1 / 2 : ℝ)) (fun w ↦ by
          refine (((hasDerivAt_id w).pow 2).div_const 4).congr_deriv ?_
          simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
          ring) (by fun_prop)
      linarith
    simp_rw [fJ_const, hw, h_const_x]
  have h_rho_J : ∫ x in Icc (0 : ℝ) 1, ∫ w in Icc (-1 : ℝ) 1, fJ x w = 1 := by
    have hw : ∫ w in Icc (-1 : ℝ) 1, (3 / 4 : ℝ) * (1 - w ^ 2) = 1 := by
      have h := integral_Icc_of_hasDerivAt h_le11
        (fun w : ℝ ↦ (3 / 4 : ℝ) * (w - w ^ 3 / 3))
        (fun w ↦ (3 / 4 : ℝ) * (1 - w ^ 2)) (fun w ↦ by
          have hd := ((hasDerivAt_id w).sub (((hasDerivAt_id w).pow 3).div_const 3)).const_mul
            (3 / 4 : ℝ)
          refine hd.congr_deriv ?_
          simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub]
          ring) (by fun_prop)
      linarith
    simp_rw [fJ, hw, h_const_x]
  have h_mean_J : ∫ x in Icc (0 : ℝ) 1, ∫ w in Icc (-1 : ℝ) 1, w * fJ x w = 0 := by
    have hw : ∫ w in Icc (-1 : ℝ) 1, w * ((3 / 4 : ℝ) * (1 - w ^ 2)) = 0 := by
      have h := integral_Icc_of_hasDerivAt h_le11
        (fun w : ℝ ↦ (3 / 4 : ℝ) * (w ^ 2 / 2 - w ^ 4 / 4))
        (fun w ↦ w * ((3 / 4 : ℝ) * (1 - w ^ 2))) (fun w ↦ by
          have hd := ((((hasDerivAt_id w).pow 2).div_const 2).sub
            (((hasDerivAt_id w).pow 4).div_const 4)).const_mul (3 / 4 : ℝ)
          refine hd.congr_deriv ?_
          simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
          ring) (by fun_prop)
      linarith
    simp_rw [fJ, hw, h_const_x]
  have h_rho_H_w : ∫ w in Icc (-1 : ℝ) 1, (1 + w) / 2 = 1 := by
    have h := integral_Icc_of_hasDerivAt h_le11 (fun w : ℝ ↦ (w + w ^ 2 / 2) / 2)
      (fun w ↦ (1 + w) / 2) (fun w ↦ by
        have hd := ((hasDerivAt_id w).add (((hasDerivAt_id w).pow 2).div_const 2)).div_const 2
        refine hd.congr_deriv ?_
        simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
        ring) (by fun_prop)
    linarith
  have h_rho_H : ∫ x in Icc (0 : ℝ) 1, ∫ w in Icc (-1 : ℝ) 1, fH x w = 1 := by
    simp_rw [fH, h_rho_H_w, h_const_x]
  have h_mean_H_w : ∫ w in Icc (-1 : ℝ) 1, w * ((1 + w) / 2) = 1 / 3 := by
    have h := integral_Icc_of_hasDerivAt h_le11 (fun w : ℝ ↦ (w ^ 2 / 2 + w ^ 3 / 3) / 2)
      (fun w ↦ w * ((1 + w) / 2)) (fun w ↦ by
        have hd := ((((hasDerivAt_id w).pow 2).div_const 2).add
          (((hasDerivAt_id w).pow 3).div_const 3)).div_const 2
        refine hd.congr_deriv ?_
        simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
        ring) (by fun_prop)
    linarith
  have h_mean_H : ∫ x in Icc (0 : ℝ) 1, ∫ w in Icc (-1 : ℝ) 1, w * fH x w = 1 / 3 := by
    simp_rw [fH, h_mean_H_w, h_const_x]
  have h_wf_Jc : symmWeakCollisionMoment B α P D fJ_const fH (fun _ w ↦ w) = 0 :=
    erratum_weekform_first_moment_vanishes α D fJ_const fH
  have h_wf_J : symmWeakCollisionMoment B α P D fJ fH (fun _ w ↦ w) = 0 :=
    erratum_weekform_first_moment_vanishes α D fJ fH
  have h_fp : ∀ x : ℝ,
      ∫ w in (-1 : ℝ)..1,
        w * opinionFPOp α σ (fpDrift B P fH x) (fun _ ↦ fpDiff B fH x) (D x) (fJ x) w =
        α * 1 * 1 * (1 / 3 - 0) := by
    intro x
    have h_drift_eq : fpDrift B P fH x = fun w : ℝ ↦ 1 / 3 - w := by
      ext w
      rw [fpDrift_def]
      have h_inner_w : ∫ wStar in Icc (-1 : ℝ) 1,
          B x 0 * P w wStar x 0 * (wStar - w) * fH 0 wStar = 1 / 3 - w := by
        have h := integral_Icc_of_hasDerivAt h_le11
          (fun u : ℝ ↦ (u ^ 3 / 3 + (1 - w) * u ^ 2 / 2 - w * u) / 2)
          (fun u ↦ (u - w) * ((1 + u) / 2)) (fun u ↦ by
            have h1 := ((hasDerivAt_id u).fun_pow 3).div_const 3
            have h2 := (((hasDerivAt_id u).fun_pow 2).const_mul (1 - w)).div_const 2
            have h3 := (hasDerivAt_id u).const_mul w
            have hd := ((h1.fun_add h2).fun_sub h3).div_const 2
            refine hd.congr_deriv ?_
            simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
            ring) (by fun_prop)
        have h_simp : (fun wStar : ℝ ↦ B x 0 * P w wStar x 0 * (wStar - w) * fH 0 wStar) =
            fun u : ℝ ↦ (u - w) * ((1 + u) / 2) := by
          ext u
          simp only [B, P, fH]
          ring
        rw [h_simp]
        linarith
      have h_y : ∀ y : ℝ, ∫ wStar in Icc (-1 : ℝ) 1,
          B x y * P w wStar x y * (wStar - w) * fH y wStar = 1 / 3 - w := by
        intro y
        simpa [B, P, fH] using h_inner_w
      simp_rw [h_y, h_const_x]
    have h_diff_eq : fpDiff B fH x = 1 := by
      rw [fpDiff_def]
      have h_y : ∀ y : ℝ, ∫ wStar in Icc (-1 : ℝ) 1, B x y * fH y wStar = 1 := by
        intro y
        simpa [B, fH] using h_rho_H_w
      simp_rw [h_y, h_const_x]
    rw [h_drift_eq, h_diff_eq]
    set drift : ℝ → ℝ := fun w ↦ 1 / 3 - w
    set diff : ℝ → ℝ := fun _ ↦ 1
    have hg_eq : (fun u : ℝ ↦ diff u * D x u ^ 2 * fJ x u) =
        fun u : ℝ ↦ (3 / 4 : ℝ) * (1 - u ^ 2) ^ 3 := by
      ext u
      simp only [diff, D, fJ]
      ring
    have hg_deriv : ∀ u : ℝ,
        HasDerivAt (fun t ↦ diff t * D x t ^ 2 * fJ x t)
          (-(9 / 2 : ℝ) * u * (1 - u ^ 2) ^ 2) u := by
      intro u
      rw [hg_eq]
      have h_sub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * u) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id u).fun_pow 2)
      refine ((h_sub.fun_pow 3).const_mul (3 / 4 : ℝ)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub]
      ring
    have hFlux_eq : opinionFPFlux α σ drift diff (D x) (fJ x) =
        fun u : ℝ ↦ -(1 / 4 : ℝ) * ((1 / 3 - u) * ((3 / 4 : ℝ) * (1 - u ^ 2))) +
          ((1 / 10 : ℝ) ^ 2 / 2) * (-(9 / 2 : ℝ) * u * (1 - u ^ 2) ^ 2) := by
      ext u
      simp only [opinionFPFlux_def, (hg_deriv u).deriv, α, σ, drift, D, fJ]
    have hFluxCont : ContinuousOn
        (opinionFPFlux α σ drift diff (D x) (fJ x)) (Icc (-1 : ℝ) 1) := by
      rw [hFlux_eq]
      fun_prop
    have hFluxDiff : DifferentiableOn ℝ
        (opinionFPFlux α σ drift diff (D x) (fJ x)) (Ioo (-1 : ℝ) 1) := by
      rw [hFlux_eq]
      fun_prop
    have hOpInt : IntervalIntegrable
        (opinionFPOp α σ drift diff (D x) (fJ x)) volume (-1 : ℝ) 1 := by
      have h_poly : Continuous (fun u : ℝ ↦
          -(1 / 4 : ℝ) * ((-1) * ((3 / 4 : ℝ) * (1 - u ^ 2)) +
            (1 / 3 - u) * ((3 / 4 : ℝ) * (-2 * u))) +
          ((1 / 10 : ℝ) ^ 2 / 2) * (-(9 / 2 : ℝ) * (1 - u ^ 2) ^ 2 +
            (-(9 / 2 : ℝ) * u) * (2 * (1 - u ^ 2) * (-2 * u)))) := by
        fun_prop
      have hOp_cont : Continuous (opinionFPOp α σ drift diff (D x) (fJ x)) := by
        refine h_poly.congr fun u ↦ ?_
        symm
        rw [opinionFPOp_def, hFlux_eq]
        apply HasDerivAt.deriv
        have h_sub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * u) u := by
          simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id u).fun_pow 2)
        have h_d : HasDerivAt (fun t : ℝ ↦ 1 / 3 - t) (-1) u := by
          simpa using (hasDerivAt_const u (1 / 3 : ℝ)).fun_sub (hasDerivAt_id u)
        have h_f : HasDerivAt (fun t : ℝ ↦ (3 / 4 : ℝ) * (1 - t ^ 2))
            ((3 / 4 : ℝ) * (-2 * u)) u := h_sub.const_mul (3 / 4 : ℝ)
        have h_t1 : HasDerivAt
            (fun t : ℝ ↦ -(1 / 4 : ℝ) * ((1 / 3 - t) * ((3 / 4 : ℝ) * (1 - t ^ 2))))
            (-(1 / 4 : ℝ) * ((-1) * ((3 / 4 : ℝ) * (1 - u ^ 2)) +
              (1 / 3 - u) * ((3 / 4 : ℝ) * (-2 * u)))) u :=
          (h_d.fun_mul h_f).const_mul (-(1 / 4 : ℝ))
        have h_u : HasDerivAt (fun t : ℝ ↦ -(9 / 2 : ℝ) * t) (-(9 / 2 : ℝ)) u := by
          simpa using (hasDerivAt_id u).const_mul (-(9 / 2 : ℝ))
        have h_sq : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ 2)
            (2 * (1 - u ^ 2) * (-2 * u)) u := by
          refine (h_sub.fun_pow 2).congr_deriv ?_
          simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
        have h_t2 : HasDerivAt
            (fun t : ℝ ↦ ((1 / 10 : ℝ) ^ 2 / 2) * (-(9 / 2 : ℝ) * t * (1 - t ^ 2) ^ 2))
            (((1 / 10 : ℝ) ^ 2 / 2) * (-(9 / 2 : ℝ) * (1 - u ^ 2) ^ 2 +
              (-(9 / 2 : ℝ) * u) * (2 * (1 - u ^ 2) * (-2 * u)))) u :=
          (h_u.fun_mul h_sq).const_mul ((1 / 10 : ℝ) ^ 2 / 2)
        exact h_t1.fun_add h_t2
      exact hOp_cont.intervalIntegrable (-1) 1
    have hDiffCont : ContinuousOn (fun u ↦ diff u * D x u ^ 2 * fJ x u) (Icc (-1 : ℝ) 1) := by
      rw [hg_eq]
      fun_prop
    have hDiffDiff :
        DifferentiableOn ℝ (fun u ↦ diff u * D x u ^ 2 * fJ x u) (Ioo (-1 : ℝ) 1) := by
      rw [hg_eq]
      fun_prop
    have hDiffDerivInt :
        IntervalIntegrable (deriv (fun u ↦ diff u * D x u ^ 2 * fJ x u)) volume (-1 : ℝ) 1 := by
      have h_eq : deriv (fun u ↦ diff u * D x u ^ 2 * fJ x u) =
          fun u ↦ -(9 / 2 : ℝ) * u * (1 - u ^ 2) ^ 2 := by
        ext u
        exact (hg_deriv u).deriv
      rw [h_eq]
      have h_cont : Continuous fun u : ℝ ↦ -(9 / 2 : ℝ) * u * (1 - u ^ 2) ^ 2 := by fun_prop
      exact h_cont.intervalIntegrable (-1) 1
    have hDriftInt : IntervalIntegrable (fun w ↦ drift w * fJ x w) volume (-1 : ℝ) 1 :=
      (by fun_prop : Continuous fun w : ℝ ↦ drift w * fJ x w).intervalIntegrable (-1) 1
    have hFluxNeg : opinionFPFlux α σ drift diff (D x) (fJ x) (-1) = 0 := by
      rw [hFlux_eq]
      norm_num
    have hFluxPos : opinionFPFlux α σ drift diff (D x) (fJ x) 1 = 0 := by
      rw [hFlux_eq]
      norm_num
    have hDNeg : D x (-1) = 0 := by
      simp only [D]
      norm_num
    have hDPos : D x 1 = 0 := by
      simp only [D]
      norm_num
    have h_ibp := integral_mul_opinionFPOp_eq α σ drift diff (D x) (fJ x)
      hFluxCont hFluxDiff hOpInt hDiffCont hDiffDiff hDiffDerivInt hDriftInt
      hFluxNeg hFluxPos hDNeg hDPos
    rw [h_ibp]
    have h_drift_val : ∫ w in (-1 : ℝ)..1, drift w * fJ x w = 1 / 3 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (-1 : ℝ)) (b := 1)
        (f := fun w : ℝ ↦ (w - w ^ 3 / 3) / 4 - (3 / 4 : ℝ) * (w ^ 2 / 2 - w ^ 4 / 4))
        (f' := fun w : ℝ ↦ drift w * fJ x w)
        (fun w _ ↦ by
          have h1 :=
            ((hasDerivAt_id w).fun_sub (((hasDerivAt_id w).fun_pow 3).div_const 3)).div_const 4
          have h2 := ((((hasDerivAt_id w).fun_pow 2).div_const 2).fun_sub
            (((hasDerivAt_id w).fun_pow 4).div_const 4)).const_mul (3 / 4 : ℝ)
          refine (h1.fun_sub h2).congr_deriv ?_
          simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, drift, fJ]
          ring)
        hDriftInt
      linarith
    rw [h_drift_val]
    norm_num [α]
  refine ⟨h_rho_Jc, h_mean_Jc, h_rho_J, h_mean_J, h_rho_H, h_mean_H, h_wf_Jc, h_wf_J, h_fp, ?_⟩
  norm_num [α]

/-! ### Counterexample 4: Susceptible Incidence Sign in the Epidemiological Splitting Step -/

/-- If the susceptible equation in the four-compartment epidemiological splitting system uses
`+K_inc` instead of `-K_inc`, the sum of the four compartmental rates
`(K_inc) + (K_inc - σE * fE) + (σE * fE - γ * fI) + (γ * fI)` equals `2 * K_inc`, which is
strictly positive whenever `K_inc > 0`, whereas with `-K_inc` on the susceptible compartment the
four rates sum identically to `0`. Instantiated at `β = 2 / 5`, `fS = 1 / 2`, `fI = 1 / 2`,
`σE = 1 / 2`, `γ = 1 / 12`, `fE = 1 / 2`, both the pointwise incidence factor `β * fS * fI` and
the nonlocal integral incidence rate on `[0, 1] × [-1, 1]` yield `2 * K_inc > 0`. -/
theorem erratum_epidemicStep_sign_counterexample :
    (∀ K_inc σE γ fE fI : ℝ,
      (K_inc) + (K_inc - σE * fE) + (σE * fE - γ * fI) + (γ * fI) = 2 * K_inc ∧
      (-K_inc) + (K_inc - σE * fE) + (σE * fE - γ * fI) + (γ * fI) = 0 ∧
      (0 < K_inc →
        0 < (K_inc) + (K_inc - σE * fE) + (σE * fE - γ * fI) + (γ * fI))) ∧
    (let β : ℝ := 2 / 5
     let fS : ℝ := 1 / 2
     let fE : ℝ := 1 / 2
     let fI : ℝ := 1 / 2
     let σE : ℝ := 1 / 2
     let γ : ℝ := 1 / 12
     let K_pt : ℝ := β * fS * fI
     let K_int : ℝ := fS * ∫ _ in Icc (0 : ℝ) 1, ∫ wStar in Icc (-1 : ℝ) 1,
       (β / 4) * (1 - 0) * (1 - wStar) * fI
     0 < K_pt ∧
     (K_pt) + (K_pt - σE * fE) + (σE * fE - γ * fI) + (γ * fI) = 2 * K_pt ∧
     0 < 2 * K_pt ∧
     K_int = 1 / 20 ∧
     (K_int) + (K_int - σE * fE) + (σE * fE - γ * fI) + (γ * fI) = 2 * K_int ∧
     0 < 2 * K_int) := by
  have h_gen : ∀ K_inc σE γ fE fI : ℝ,
      (K_inc) + (K_inc - σE * fE) + (σE * fE - γ * fI) + (γ * fI) = 2 * K_inc ∧
      (-K_inc) + (K_inc - σE * fE) + (σE * fE - γ * fI) + (γ * fI) = 0 ∧
      (0 < K_inc →
        0 < (K_inc) + (K_inc - σE * fE) + (σE * fE - γ * fI) + (γ * fI)) := by
    intro K_inc σE γ fE fI
    exact ⟨by ring, by ring, fun hpos ↦ by linarith⟩
  refine ⟨h_gen, ?_⟩
  dsimp only
  have h_wStar : ∫ wStar in Icc (-1 : ℝ) 1,
      ((2 / 5 : ℝ) / 4) * (1 - 0) * (1 - wStar) * (1 / 2 : ℝ) = 1 / 10 := by
    have h := integral_Icc_of_hasDerivAt (by norm_num : (-1 : ℝ) ≤ 1)
      (fun u : ℝ ↦ (u - u ^ 2 / 2) / 20)
      (fun u : ℝ ↦ ((2 / 5 : ℝ) / 4) * (1 - 0) * (1 - u) * (1 / 2 : ℝ))
      (fun u ↦ by
        have hd := ((hasDerivAt_id u).sub (((hasDerivAt_id u).pow 2).div_const 2)).div_const 20
        refine hd.congr_deriv ?_
        simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
        ring)
      (by fun_prop)
    linarith
  have h_x : ∫ _ in Icc (0 : ℝ) 1, (1 / 10 : ℝ) = 1 / 10 := by
    have h := integral_Icc_of_hasDerivAt (by norm_num : (0 : ℝ) ≤ 1)
      (fun x : ℝ ↦ (1 / 10 : ℝ) * x) (fun _ ↦ (1 / 10 : ℝ))
      (fun x ↦ by simpa using (hasDerivAt_id x).const_mul (1 / 10 : ℝ)) continuous_const
    linarith
  have h_Kint : (1 / 2 : ℝ) * (∫ _ in Icc (0 : ℝ) 1, ∫ wStar in Icc (-1 : ℝ) 1,
      ((2 / 5 : ℝ) / 4) * (1 - 0) * (1 - wStar) * (1 / 2 : ℝ)) = 1 / 20 := by
    rw [h_wStar, h_x]
    norm_num
  rw [h_Kint]
  norm_num

end Papers.arxiv_2605_14139
