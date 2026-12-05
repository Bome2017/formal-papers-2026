module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleonora Agostinelli, Keith L. Chambers,
   Helen M. Byrne, Mohit P. Dalwadi, "A multiscale discrete-to-continuum framework for
   structured population models", arXiv:2603.15217 (v3), https://arxiv.org/abs/2603.15217.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2603_15217.InnerBoundaryLayers
public import Papers.arxiv_2603_15217.OuterAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 5.1: Early-Stage Atherosclerosis Continuum Model, Wavefronts & Inner PDEs

Formalization of Subsection 5.1 ("Continuum approximation" in `\label{sec:example}`) of
Agostinelli, Chambers, Byrne, and Dalwadi (`arXiv:2603.15217v3`), specializing the Section 4
multiscale framework to the lipid-structured macrophage model of early atherosclerosis:

1. **Continuum transition rates, stagnation point, and characteristic wavefronts**: defines
   `atheroKPlus`, `atheroKMinus`, `atheroStagnation` (`\label{eq:example stag point location}`),
   `atheroLeftWavefront`, and `atheroRightWavefront`, bridges discrete `linearKPlus` /
   `linearKMinus` to continuum rates via `gridCoord` (`linearKPlus_eq_atheroKPlus`,
   `linearKMinus_eq_atheroKMinus`), connects `atheroStagnation` to Section 4's
   `existsUnique_stagnationPoint` (`atheroStagnation_unique`), verifies `IsCharacteristicCurve`
   and `IsWavefrontCharacteristic` for both wavefronts and the stationary stagnation curve
   (`isCharacteristicCurve_atheroLeftWavefront`, `isCharacteristicCurve_atheroRightWavefront`,
   `isCharacteristicCurve_atheroStagnation`, `isWavefrontCharacteristic_atheroLeftWavefront`,
   `isWavefrontCharacteristic_atheroRightWavefront`), and proves strict region ordering
   `0 ≤ ℓ(t) < c < r(t) ≤ 1` (`athero_region_ordering`) and long-time wavefront coalescence
   (`tendsto_atheroWavefronts`).
2. **Exact regional outer solution and effective boundary conditions**: defines `atheroOuterTimeSol`
   across regions O1 (`0 < s < ℓ(t)`), O2 (`ℓ(t) < s < r(t)`), and O3 (`r(t) < s < 1`), verifies
   `IsOuterAdvectionSol` in each region (`atheroOuterTimeSol_solves_O1`,
   `atheroOuterTimeSol_solves_O2`, `atheroOuterTimeSol_solves_O3`,
   `isOuterAdvectionSol_atheroOuterTimeSol_O1`, `isOuterAdvectionSol_atheroOuterTimeSol_O2`,
   `isOuterAdvectionSol_atheroOuterTimeSol_O3`), matches effective boundary values via
   `leftBoundaryValue` and `rightBoundaryValue` (`leftBoundaryValue_athero`,
   `rightBoundaryValue_athero`, `atheroOuterTimeSol_bc_left`, `atheroOuterTimeSol_bc_right`),
   establishes the one-sided boundary limits `\label{eq:BCs for example}`
   (`tendsto_atheroOuterTimeSol_bc_left`, `tendsto_atheroOuterTimeSol_bc_right`), and proves the
   uniform initial condition (`atheroOuterTimeSol_init`) and pre-coalescence continuity across the
   stagnation point (`atheroOuterTimeSol_continuousAt_stagnation`).
3. **Wavefront and coalesced stagnation inner PDE specializations**: specializes
   `charDiffusionCoeff`, `charVelDeriv`, and `IsWavefrontInnerSol` to the atherosclerosis rates
   (`charDiffusionCoeff_athero`, `charDiffusionCoeff_athero_stagnation`, `charVelDeriv_athero`,
   `charVelDeriv_athero_neg`, `isWavefrontInnerSol_athero_iff`,
   `isWavefrontInnerSol_athero_stagnation_iff`), proves strict focusing `charVelDeriv < 0` when
   `0 < kf + kb`, and characterizes long-time wavefront coalescence into the steady-state region
   IN4 around `s_c = kf / (kf + kb)` (`athero_wavefronts_coalesce_inner`).

## Main declarations

* Rates, stagnation point, and wavefronts: `atheroKPlus`, `atheroKMinus`, `atheroStagnation`,
  `atheroLeftWavefront`, `atheroRightWavefront`, `linearKPlus_eq_atheroKPlus`,
  `linearKMinus_eq_atheroKMinus`, `atheroKMinus_stagnation_eq`, `atheroStagnation_unique`,
  `isCharacteristicCurve_atheroStagnation`, `atheroLeftWavefront_solves`,
  `isCharacteristicCurve_atheroLeftWavefront`, `isWavefrontCharacteristic_atheroLeftWavefront`,
  `atheroRightWavefront_solves`, `isCharacteristicCurve_atheroRightWavefront`,
  `isWavefrontCharacteristic_atheroRightWavefront`, `athero_region_ordering`,
  `tendsto_atheroWavefronts`.
* Regional outer solution and inner PDEs: `atheroOuterTimeSol`, `atheroOuterTimeSol_solves_O1`,
  `atheroOuterTimeSol_solves_O2`, `atheroOuterTimeSol_solves_O3`,
  `isOuterAdvectionSol_atheroOuterTimeSol_O1`, `isOuterAdvectionSol_atheroOuterTimeSol_O2`,
  `isOuterAdvectionSol_atheroOuterTimeSol_O3`, `leftBoundaryValue_athero`,
  `rightBoundaryValue_athero`, `atheroOuterTimeSol_bc_left`, `atheroOuterTimeSol_bc_right`,
  `tendsto_atheroOuterTimeSol_bc_left`, `tendsto_atheroOuterTimeSol_bc_right`,
  `atheroOuterTimeSol_init`, `atheroOuterTimeSol_continuousAt_stagnation`,
  `charDiffusionCoeff_athero`, `charDiffusionCoeff_athero_stagnation`, `charVelDeriv_athero`,
  `charVelDeriv_athero_neg`, `isWavefrontInnerSol_athero_iff`,
  `isWavefrontInnerSol_athero_stagnation_iff`, `athero_wavefronts_coalesce_inner`.

## Source correspondence

* `main.tex` (`arXiv:2603.15217v3`, Section 5.1,
  `\label{sec:example}`):
  - `\label{eq:example functional forms no discrete variable}`,
    `\label{eq:example stag point location}`: `atheroKPlus`, `atheroKMinus`,
    `linearKPlus_eq_atheroKPlus`, `linearKMinus_eq_atheroKMinus`, `atheroStagnation`,
    `atheroKMinus_stagnation_eq`, `atheroStagnation_unique`,
    `isCharacteristicCurve_atheroStagnation`, `atheroLeftWavefront`, `atheroRightWavefront`,
    `atheroLeftWavefront_solves`, `atheroRightWavefront_solves`,
    `isCharacteristicCurve_atheroLeftWavefront`, `isCharacteristicCurve_atheroRightWavefront`,
    `isWavefrontCharacteristic_atheroLeftWavefront`,
    `isWavefrontCharacteristic_atheroRightWavefront`, `athero_region_ordering`,
    `tendsto_atheroWavefronts`.
  - `\label{eq:outer PDE example}`, `\label{eq:BCs for example}`: `atheroOuterTimeSol`,
    `atheroOuterTimeSol_solves_O1`, `atheroOuterTimeSol_solves_O2`,
    `atheroOuterTimeSol_solves_O3`, `isOuterAdvectionSol_atheroOuterTimeSol_O1`,
    `isOuterAdvectionSol_atheroOuterTimeSol_O2`, `isOuterAdvectionSol_atheroOuterTimeSol_O3`,
    `leftBoundaryValue_athero`, `rightBoundaryValue_athero`, `atheroOuterTimeSol_bc_left`,
    `atheroOuterTimeSol_bc_right`, `tendsto_atheroOuterTimeSol_bc_left`,
    `tendsto_atheroOuterTimeSol_bc_right`, `atheroOuterTimeSol_init`,
    `atheroOuterTimeSol_continuousAt_stagnation`.
  - Wavefront inner PDE around `ℓ(t)` / `r(t)` and steady-state coalescence into IN4:
    `charDiffusionCoeff_athero`, `charDiffusionCoeff_athero_stagnation`, `charVelDeriv_athero`,
    `charVelDeriv_athero_neg`, `isWavefrontInnerSol_athero_iff`,
    `isWavefrontInnerSol_athero_stagnation_iff`, `athero_wavefronts_coalesce_inner`.
-/

public section

namespace Papers.arxiv_2603_15217

open Filter Metric Real Set
open scoped Nat Topology

noncomputable section

/-! ## 1. Continuum Transition Rates, Stagnation Point, and Characteristic Wavefronts -/

section RatesAndWavefronts

/-- Continuum lipid uptake rate `k^+(s) = kf * (1 - s)`. -/
def atheroKPlus (kf s : ℝ) : ℝ := kf * (1 - s)

/-- Definitional expansion of `atheroKPlus`. -/
theorem atheroKPlus_def (kf s : ℝ) : atheroKPlus kf s = kf * (1 - s) := by rfl

/-- Evaluation of `atheroKPlus`. -/
@[simp, grind =]
theorem atheroKPlus_apply (kf s : ℝ) : atheroKPlus kf s = kf * (1 - s) := by rfl

/-- Continuum cholesterol offloading rate `k^-(s) = kb * s`. -/
def atheroKMinus (kb s : ℝ) : ℝ := kb * s

/-- Definitional expansion of `atheroKMinus`. -/
theorem atheroKMinus_def (kb s : ℝ) : atheroKMinus kb s = kb * s := by rfl

/-- Evaluation of `atheroKMinus`. -/
@[simp, grind =]
theorem atheroKMinus_apply (kb s : ℝ) : atheroKMinus kb s = kb * s := by rfl

/-- Discrete linear forward transition rate `linearKPlus kf N n t` equals `atheroKPlus kf` sampled
at `gridCoord N n`. -/
theorem linearKPlus_eq_atheroKPlus (kf : ℝ) (N n : ℕ) (t : ℝ) :
    linearKPlus kf N n t = atheroKPlus kf (gridCoord N n) := by
  simp only [linearKPlus_apply, atheroKPlus_apply, gridCoord_def, div_eq_mul_inv]

/-- Discrete linear backward transition rate `linearKMinus kb N n t` equals `atheroKMinus kb`
sampled at `gridCoord N n`. -/
theorem linearKMinus_eq_atheroKMinus (kb : ℝ) (N n : ℕ) (t : ℝ) :
    linearKMinus kb N n t = atheroKMinus kb (gridCoord N n) := by
  simp only [linearKMinus_apply, atheroKMinus_apply, gridCoord_def, div_eq_mul_inv]

/-- Interior stagnation coordinate `s_c = kf / (kf + kb)`
(`\label{eq:example stag point location}`). -/
def atheroStagnation (kf kb : ℝ) : ℝ := kf / (kf + kb)

/-- Definitional expansion of `atheroStagnation`. -/
theorem atheroStagnation_def (kf kb : ℝ) : atheroStagnation kf kb = kf / (kf + kb) := by rfl

/-- Evaluation of `atheroStagnation`. -/
@[simp, grind =]
theorem atheroStagnation_apply (kf kb : ℝ) : atheroStagnation kf kb = kf / (kf + kb) := by rfl

/-- At `atheroStagnation kf kb`, the backward rate equals the forward rate for `kf + kb ≠ 0`. -/
theorem atheroKMinus_stagnation_eq {kf kb : ℝ} (h : kf + kb ≠ 0) :
    atheroKMinus kb (atheroStagnation kf kb) = atheroKPlus kf (atheroStagnation kf kb) := by
  simp only [atheroKMinus_apply, atheroKPlus_apply, atheroStagnation_apply]; field_simp; ring

/-- `atheroStagnation kf kb` is the unique interior stagnation point in `(0, 1)` guaranteed by
Section 4's `existsUnique_stagnationPoint` whenever `kf > 0` and `kb > 0`. -/
theorem atheroStagnation_unique {kf kb : ℝ} (hkf : 0 < kf) (hkb : 0 < kb) :
    atheroStagnation kf kb ∈ Ioo (0 : ℝ) 1 ∧
      ∀ s ∈ Ioo (0 : ℝ) 1,
        (atheroKMinus kb s = atheroKPlus kf s ↔ s = atheroStagnation kf kb) := by
  have hsum : 0 < kf + kb := add_pos hkf hkb
  have hex := existsUnique_stagnationPoint
    (kPlus := atheroKPlus kf) (kMinus := atheroKMinus kb)
    (Continuous.continuousOn (by change Continuous fun s ↦ kf * (1 - s); fun_prop))
    (Continuous.continuousOn (by change Continuous fun s ↦ kb * s; fun_prop))
    (fun x _ y _ hxy ↦ by simp only [atheroKPlus_apply]; nlinarith)
    (fun x _ y _ hxy ↦ by simp only [atheroKMinus_apply]; nlinarith)
    (by simp [hkf]) (by simp) (by simp) (by simp [hkb])
  have hmem : atheroStagnation kf kb ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hkf hsum, (div_lt_one hsum).mpr (lt_add_of_pos_right kf hkb)⟩
  refine ⟨hmem, fun s hs ↦ ⟨fun heq ↦ ?_, fun hs_eq ↦ ?_⟩⟩
  · exact hex.unique ⟨hs, heq⟩ ⟨hmem, atheroKMinus_stagnation_eq hsum.ne'⟩
  · rw [hs_eq]; exact atheroKMinus_stagnation_eq hsum.ne'

/-- The constant trajectory `fun _ ↦ atheroStagnation kf kb` satisfies Section 4's
`IsCharacteristicCurve` predicate on any time set `I` whenever `kf + kb ≠ 0`. -/
theorem isCharacteristicCurve_atheroStagnation {kf kb : ℝ} (h : kf + kb ≠ 0) (I : Set ℝ) :
    IsCharacteristicCurve (fun s _ ↦ atheroKPlus kf s) (fun s _ ↦ atheroKMinus kb s)
      I (fun _ ↦ atheroStagnation kf kb) := by
  rw [isCharacteristicCurve_iff]
  intro t _
  rw [sub_eq_zero.mpr (atheroKMinus_stagnation_eq h).symm]
  exact hasDerivAt_const t (atheroStagnation kf kb)

/-- Left characteristic wavefront `ℓ(t) = (kf / (kf + kb)) * (1 - exp (-(kf + kb) * t))`. -/
def atheroLeftWavefront (kf kb t : ℝ) : ℝ :=
  (kf / (kf + kb)) * (1 - Real.exp (-(kf + kb) * t))

/-- Definitional expansion of `atheroLeftWavefront`. -/
theorem atheroLeftWavefront_def (kf kb t : ℝ) : atheroLeftWavefront kf kb t =
    (kf / (kf + kb)) * (1 - Real.exp (-(kf + kb) * t)) := by rfl

/-- Evaluation of `atheroLeftWavefront`. -/
@[simp, grind =]
theorem atheroLeftWavefront_apply (kf kb t : ℝ) : atheroLeftWavefront kf kb t =
    (kf / (kf + kb)) * (1 - Real.exp (-(kf + kb) * t)) := by rfl

/-- Right characteristic wavefront `r(t) = (kf + kb * exp (-(kf + kb) * t)) / (kf + kb)`. -/
def atheroRightWavefront (kf kb t : ℝ) : ℝ :=
  (kf + kb * Real.exp (-(kf + kb) * t)) / (kf + kb)

/-- Definitional expansion of `atheroRightWavefront`. -/
theorem atheroRightWavefront_def (kf kb t : ℝ) : atheroRightWavefront kf kb t =
    (kf + kb * Real.exp (-(kf + kb) * t)) / (kf + kb) := by rfl

/-- Evaluation of `atheroRightWavefront`. -/
@[simp, grind =]
theorem atheroRightWavefront_apply (kf kb t : ℝ) : atheroRightWavefront kf kb t =
    (kf + kb * Real.exp (-(kf + kb) * t)) / (kf + kb) := by rfl

private lemma continuous_atheroLeftWavefront (kf kb : ℝ) :
    Continuous (atheroLeftWavefront kf kb) := by
  change Continuous fun t ↦ (kf / (kf + kb)) * (1 - Real.exp (-(kf + kb) * t)); fun_prop

private lemma continuous_atheroRightWavefront (kf kb : ℝ) :
    Continuous (atheroRightWavefront kf kb) := by
  change Continuous fun t ↦ (kf + kb * Real.exp (-(kf + kb) * t)) / (kf + kb); fun_prop

/-- The left wavefront `atheroLeftWavefront kf kb` satisfies `ℓ(0) = 0` and
`ℓ'(t) = k^+(ℓ(t)) - k^-(ℓ(t))` when `kf + kb ≠ 0`. -/
theorem atheroLeftWavefront_solves {kf kb : ℝ} (h : kf + kb ≠ 0) :
    atheroLeftWavefront kf kb 0 = 0 ∧ ∀ t : ℝ, HasDerivAt (atheroLeftWavefront kf kb)
      (atheroKPlus kf (atheroLeftWavefront kf kb t) -
        atheroKMinus kb (atheroLeftWavefront kf kb t)) t := by
  refine ⟨by simp, fun t ↦ ?_⟩
  have harg : HasDerivAt (fun τ : ℝ ↦ -(kf + kb) * τ) (-(kf + kb)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(kf + kb))
  refine ((harg.exp.const_sub 1).const_mul (kf / (kf + kb))).congr_deriv ?_
  simp only [atheroKPlus_apply, atheroKMinus_apply, atheroLeftWavefront_apply]; field_simp; ring

/-- `atheroLeftWavefront kf kb` satisfies Section 4's `IsCharacteristicCurve` predicate on any
time set `I` whenever `kf + kb ≠ 0`. -/
theorem isCharacteristicCurve_atheroLeftWavefront {kf kb : ℝ} (h : kf + kb ≠ 0) (I : Set ℝ) :
    IsCharacteristicCurve (fun s _ ↦ atheroKPlus kf s) (fun s _ ↦ atheroKMinus kb s)
      I (atheroLeftWavefront kf kb) := by
  rw [isCharacteristicCurve_iff]
  intro t _
  exact (atheroLeftWavefront_solves h).2 t

/-- `atheroLeftWavefront kf kb` satisfies Section 4's `IsWavefrontCharacteristic` predicate starting
from `s₀ = 0` on `[0, T]` whenever `kf + kb ≠ 0`. -/
theorem isWavefrontCharacteristic_atheroLeftWavefront {kf kb : ℝ} (h : kf + kb ≠ 0) (T : ℝ) :
    IsWavefrontCharacteristic (fun s _ ↦ atheroKPlus kf s) (fun s _ ↦ atheroKMinus kb s)
      0 T (atheroLeftWavefront kf kb) := by
  rw [isWavefrontCharacteristic_iff]
  exact ⟨(continuous_atheroLeftWavefront kf kb).continuousOn,
    (atheroLeftWavefront_solves h).1, fun t _ ↦ (atheroLeftWavefront_solves h).2 t⟩

/-- The right wavefront `atheroRightWavefront kf kb` satisfies `r(0) = 1` and
`r'(t) = k^+(r(t)) - k^-(r(t))` when `kf + kb ≠ 0`. -/
theorem atheroRightWavefront_solves {kf kb : ℝ} (h : kf + kb ≠ 0) :
    atheroRightWavefront kf kb 0 = 1 ∧ ∀ t : ℝ, HasDerivAt (atheroRightWavefront kf kb)
      (atheroKPlus kf (atheroRightWavefront kf kb t) -
        atheroKMinus kb (atheroRightWavefront kf kb t)) t := by
  refine ⟨by simp [div_self h], fun t ↦ ?_⟩
  have harg : HasDerivAt (fun τ : ℝ ↦ -(kf + kb) * τ) (-(kf + kb)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(kf + kb))
  refine (((harg.exp.const_mul kb).const_add kf).div_const (kf + kb)).congr_deriv ?_
  simp only [atheroKPlus_apply, atheroKMinus_apply, atheroRightWavefront_apply]; field_simp; ring

/-- `atheroRightWavefront kf kb` satisfies Section 4's `IsCharacteristicCurve` predicate on any
time set `I` whenever `kf + kb ≠ 0`. -/
theorem isCharacteristicCurve_atheroRightWavefront {kf kb : ℝ} (h : kf + kb ≠ 0) (I : Set ℝ) :
    IsCharacteristicCurve (fun s _ ↦ atheroKPlus kf s) (fun s _ ↦ atheroKMinus kb s)
      I (atheroRightWavefront kf kb) := by
  rw [isCharacteristicCurve_iff]
  intro t _
  exact (atheroRightWavefront_solves h).2 t

/-- `atheroRightWavefront kf kb` satisfies Section 4's `IsWavefrontCharacteristic` predicate
starting from `s₀ = 1` on `[0, T]` whenever `kf + kb ≠ 0`. -/
theorem isWavefrontCharacteristic_atheroRightWavefront {kf kb : ℝ} (h : kf + kb ≠ 0) (T : ℝ) :
    IsWavefrontCharacteristic (fun s _ ↦ atheroKPlus kf s) (fun s _ ↦ atheroKMinus kb s)
      1 T (atheroRightWavefront kf kb) := by
  rw [isWavefrontCharacteristic_iff]
  exact ⟨(continuous_atheroRightWavefront kf kb).continuousOn,
    (atheroRightWavefront_solves h).1, fun t _ ↦ (atheroRightWavefront_solves h).2 t⟩

/-- Strict spatial ordering `0 ≤ ℓ(t) < c < r(t) ≤ 1` for `kf > 0`, `kb > 0`, and `t ≥ 0`. -/
theorem athero_region_ordering {kf kb t : ℝ} (hkf : 0 < kf) (hkb : 0 < kb) (ht : 0 ≤ t) :
    0 ≤ atheroLeftWavefront kf kb t ∧ atheroLeftWavefront kf kb t < atheroStagnation kf kb ∧
      atheroStagnation kf kb < atheroRightWavefront kf kb t ∧
      atheroRightWavefront kf kb t ≤ 1 := by
  have hsum : 0 < kf + kb := add_pos hkf hkb
  have hexp_pos : 0 < Real.exp (-(kf + kb) * t) := Real.exp_pos _
  have hexp_le : Real.exp (-(kf + kb) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsum.le) ht)
  have hc_pos : 0 < kf / (kf + kb) := div_pos hkf hsum
  simp only [atheroLeftWavefront_apply, atheroStagnation_apply, atheroRightWavefront_apply]
  refine ⟨mul_nonneg hc_pos.le (sub_nonneg.mpr hexp_le), ?_, ?_, ?_⟩
  · conv_rhs => rw [← mul_one (kf / (kf + kb))]
    exact mul_lt_mul_of_pos_left (sub_lt_self 1 hexp_pos) hc_pos
  · exact div_lt_div_of_pos_right (lt_add_of_pos_right kf (mul_pos hkb hexp_pos)) hsum
  · rw [div_le_one hsum]; nlinarith

/-- Long-time coalescence of `atheroLeftWavefront` and `atheroRightWavefront` at
`atheroStagnation kf kb` as `t → ∞` whenever `kf + kb > 0`. -/
theorem tendsto_atheroWavefronts {kf kb : ℝ} (h : 0 < kf + kb) :
    Tendsto (atheroLeftWavefront kf kb) atTop (𝓝 (atheroStagnation kf kb)) ∧
      Tendsto (atheroRightWavefront kf kb) atTop (𝓝 (atheroStagnation kf kb)) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(kf + kb) * t)) atTop (𝓝 0) :=
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop h))).congr
      (fun t ↦ by dsimp; ring_nf)
  have hl := (tendsto_const_nhds (x := (1 : ℝ)).sub hexp).const_mul (kf / (kf + kb))
  have hr := (tendsto_const_nhds (x := kf).add (hexp.const_mul kb)).div_const (kf + kb)
  rw [sub_zero, mul_one] at hl; rw [mul_zero, add_zero] at hr; exact ⟨hl, hr⟩

end RatesAndWavefronts

/-! ## 2. Piecewise Time-Dependent Outer Solution and Inner PDE Specializations -/

section OuterAndInnerSolutions

/-- Piecewise exact outer solution `u(s, t)` across the three characteristic regions O1–O3. -/
def atheroOuterTimeSol (kf kb γ s t : ℝ) : ℝ :=
  if s < atheroLeftWavefront kf kb t then
    (1 / (2 * kf)) * (1 - ((kf + kb) / kf) * s) ^ (-1 + γ / (kf + kb))
  else if s ≤ atheroRightWavefront kf kb t then Real.exp ((kf + kb - γ) * t) else 0

/-- Definitional expansion of `atheroOuterTimeSol`. -/
theorem atheroOuterTimeSol_def (kf kb γ s t : ℝ) : atheroOuterTimeSol kf kb γ s t =
    if s < atheroLeftWavefront kf kb t then
      (1 / (2 * kf)) * (1 - ((kf + kb) / kf) * s) ^ (-1 + γ / (kf + kb))
    else if s ≤ atheroRightWavefront kf kb t then Real.exp ((kf + kb - γ) * t) else 0 := by rfl

/-- Evaluation of `atheroOuterTimeSol`. -/
@[simp, grind =]
theorem atheroOuterTimeSol_apply (kf kb γ s t : ℝ) : atheroOuterTimeSol kf kb γ s t =
    if s < atheroLeftWavefront kf kb t then
      (1 / (2 * kf)) * (1 - ((kf + kb) / kf) * s) ^ (-1 + γ / (kf + kb))
    else if s ≤ atheroRightWavefront kf kb t then Real.exp ((kf + kb - γ) * t) else 0 := by rfl

private lemma hasDerivAt_atheroFlux_power {kf kb γ s : ℝ} (hkf : 0 < kf) (hkb : 0 < kb)
    (hs : s < atheroStagnation kf kb) :
    HasDerivAt (fun x : ℝ ↦ (atheroKMinus kb x - atheroKPlus kf x) *
        ((1 / (2 * kf)) * (1 - ((kf + kb) / kf) * x) ^ (-1 + γ / (kf + kb))))
      (γ * ((1 / (2 * kf)) * (1 - ((kf + kb) / kf) * s) ^ (-1 + γ / (kf + kb)))) s := by
  have hsum : 0 < kf + kb := add_pos hkf hkb; let g : ℝ → ℝ := fun x ↦ 1 - ((kf + kb) / kf) * x
  have hgs : 0 < g s := by
    simp only [atheroStagnation_apply] at hs
    have hs' : s * (kf + kb) < kf := (lt_div_iff₀ hsum).mp hs
    rw [sub_pos, div_mul_eq_mul_div, div_lt_one hkf]; linarith
  have hg_deriv : HasDerivAt g (-((kf + kb) / kf)) s := by
    simpa [g] using ((hasDerivAt_id s).const_mul ((kf + kb) / kf)).const_sub 1
  have hev : (fun x : ℝ ↦ (atheroKMinus kb x - atheroKPlus kf x) *
      ((1 / (2 * kf)) * g x ^ (-1 + γ / (kf + kb)))) =ᶠ[𝓝 s]
      fun x : ℝ ↦ -(1 / 2 : ℝ) * g x ^ (γ / (kf + kb)) := by
    filter_upwards [hg_deriv.continuousAt.eventually (lt_mem_nhds hgs)] with x hgx
    rw [Real.rpow_add hgx (-1) (γ / (kf + kb)), Real.rpow_neg_one (g x),
      show atheroKMinus kb x - atheroKPlus kf x = -kf * g x by
        simp only [atheroKMinus_apply, atheroKPlus_apply, g]; field_simp [hkf.ne']; ring]
    have hgx_ne : g x ≠ 0 := hgx.ne'; field_simp [hkf.ne', hgx_ne]
  refine ((hg_deriv.rpow_const (Or.inl hgs.ne')).const_mul (-(1 / 2 : ℝ))).congr_of_eventuallyEq
    hev |>.congr_deriv ?_
  have hcoeff : -(1 / 2 : ℝ) * (-((kf + kb) / kf) * (γ / (kf + kb))) = γ * (1 / (2 * kf)) := by
    field_simp [hkf.ne', hsum.ne']
  rw [show γ / (kf + kb) - 1 = -1 + γ / (kf + kb) by ring]
  linear_combination (g s ^ (-1 + γ / (kf + kb))) * hcoeff

/-- Verification of the continuum advection-removal PDE in region O1 (`0 < s < ℓ(t)`). -/
theorem atheroOuterTimeSol_solves_O1 {kf kb γ s t : ℝ} (hkf : 0 < kf) (hkb : 0 < kb)
    (hs : s ∈ Ioo (0 : ℝ) (atheroLeftWavefront kf kb t)) :
    HasDerivAt (fun τ ↦ atheroOuterTimeSol kf kb γ s τ) 0 t ∧
      HasDerivAt (fun x ↦ (atheroKMinus kb x - atheroKPlus kf x) *
        atheroOuterTimeSol kf kb γ x t) (γ * atheroOuterTimeSol kf kb γ s t) s ∧
      deriv (fun τ ↦ atheroOuterTimeSol kf kb γ s τ) t =
        deriv (fun x ↦ (atheroKMinus kb x - atheroKPlus kf x) *
          atheroOuterTimeSol kf kb γ x t) s - γ * atheroOuterTimeSol kf kb γ s t := by
  have hsum : 0 < kf + kb := add_pos hkf hkb
  have hexp_lt : Real.exp (-(kf + kb) * t) < 1 := by
    have hmul : 0 < (kf / (kf + kb)) * (1 - Real.exp (-(kf + kb) * t)) := by
      simpa [atheroLeftWavefront_apply] using hs.1.trans hs.2
    linarith [pos_of_mul_pos_right hmul (div_pos hkf hsum).le]
  have ht_pos : 0 < t := by nlinarith [Real.exp_lt_one_iff.mp hexp_lt]
  have hlt_stag : s < atheroStagnation kf kb :=
    hs.2.trans (athero_region_ordering hkf hkb ht_pos.le).2.1
  let val : ℝ := (1 / (2 * kf)) * (1 - ((kf + kb) / kf) * s) ^ (-1 + γ / (kf + kb))
  have htime : HasDerivAt (fun τ ↦ atheroOuterTimeSol kf kb γ s τ) 0 t := by
    refine (hasDerivAt_const t val).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_atheroLeftWavefront kf kb).continuousAt.eventually
      (lt_mem_nhds hs.2)] with τ hτ; rw [atheroOuterTimeSol_apply, ite_eq_left hτ]
  have hspace_ev : (fun x : ℝ ↦ (atheroKMinus kb x - atheroKPlus kf x) *
      atheroOuterTimeSol kf kb γ x t) =ᶠ[𝓝 s] fun x : ℝ ↦ (atheroKMinus kb x - atheroKPlus kf x) *
        ((1 / (2 * kf)) * (1 - ((kf + kb) / kf) * x) ^ (-1 + γ / (kf + kb))) := by
    filter_upwards [Iio_mem_nhds hs.2] with x hx
    rw [atheroOuterTimeSol_apply, ite_eq_left (mem_Iio.mp hx)]
  have hspace : HasDerivAt (fun x ↦ (atheroKMinus kb x - atheroKPlus kf x) *
      atheroOuterTimeSol kf kb γ x t) (γ * atheroOuterTimeSol kf kb γ s t) s := by
    rw [show atheroOuterTimeSol kf kb γ s t = val by
      rw [atheroOuterTimeSol_apply, ite_eq_left hs.2]]
    exact (hasDerivAt_atheroFlux_power (γ := γ) hkf hkb hlt_stag).congr_of_eventuallyEq hspace_ev
  exact ⟨htime, hspace, by rw [htime.deriv, hspace.deriv, sub_self]⟩

/-- Verification of the continuum advection-removal PDE in region O2 (`ℓ(t) < s < r(t)`). -/
theorem atheroOuterTimeSol_solves_O2 {kf kb γ s t : ℝ}
    (hs : s ∈ Ioo (atheroLeftWavefront kf kb t) (atheroRightWavefront kf kb t)) :
    HasDerivAt (fun τ ↦ atheroOuterTimeSol kf kb γ s τ)
        ((kf + kb - γ) * atheroOuterTimeSol kf kb γ s t) t ∧
      HasDerivAt (fun x ↦ (atheroKMinus kb x - atheroKPlus kf x) *
        atheroOuterTimeSol kf kb γ x t) ((kf + kb) * atheroOuterTimeSol kf kb γ s t) s ∧
      deriv (fun τ ↦ atheroOuterTimeSol kf kb γ s τ) t =
        deriv (fun x ↦ (atheroKMinus kb x - atheroKPlus kf x) *
          atheroOuterTimeSol kf kb γ x t) s - γ * atheroOuterTimeSol kf kb γ s t := by
  have hval_eq : atheroOuterTimeSol kf kb γ s t = Real.exp ((kf + kb - γ) * t) := by
    rw [atheroOuterTimeSol_apply, ite_eq_right (not_lt.mpr hs.1.le), ite_eq_left hs.2.le]
  have htime : HasDerivAt (fun τ ↦ atheroOuterTimeSol kf kb γ s τ)
      ((kf + kb - γ) * atheroOuterTimeSol kf kb γ s t) t := by
    rw [hval_eq, mul_comm]
    refine ((by simpa using (hasDerivAt_id t).const_mul (kf + kb - γ) :
      HasDerivAt (fun τ : ℝ ↦ (kf + kb - γ) * τ) (kf + kb - γ) t)).exp.congr_of_eventuallyEq ?_
    filter_upwards [((continuous_atheroLeftWavefront kf kb).continuousAt.eventually
      (gt_mem_nhds hs.1)).and ((continuous_atheroRightWavefront kf kb).continuousAt.eventually
      (lt_mem_nhds hs.2))] with τ ⟨hτ1, hτ2⟩
    rw [atheroOuterTimeSol_apply, ite_eq_right (not_lt.mpr hτ1.le), ite_eq_left hτ2.le]
  have hspace_ev : (fun x : ℝ ↦ (atheroKMinus kb x - atheroKPlus kf x) *
      atheroOuterTimeSol kf kb γ x t) =ᶠ[𝓝 s]
      fun x : ℝ ↦ (kb * x - kf * (1 - x)) * Real.exp ((kf + kb - γ) * t) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
    rw [atheroOuterTimeSol_apply, ite_eq_right (not_lt.mpr hx.1.le), ite_eq_left hx.2.le]
    simp [atheroKMinus_apply, atheroKPlus_apply]
  have h1 : HasDerivAt (fun x : ℝ ↦ kb * x) kb s := by simpa using (hasDerivAt_id s).const_mul kb
  have h2 : HasDerivAt (fun x : ℝ ↦ kf * (1 - x)) (-kf) s := by
    simpa using ((hasDerivAt_id s).const_sub 1).const_mul kf
  have hspace : HasDerivAt (fun x ↦ (atheroKMinus kb x - atheroKPlus kf x) *
      atheroOuterTimeSol kf kb γ x t) ((kf + kb) * atheroOuterTimeSol kf kb γ s t) s := by
    rw [hval_eq]
    exact (((h1.sub h2).congr_deriv (by ring)).mul_const
      (Real.exp ((kf + kb - γ) * t))).congr_of_eventuallyEq hspace_ev
  exact ⟨htime, hspace, by rw [htime.deriv, hspace.deriv]; ring⟩

/-- Verification of the continuum advection-removal PDE in region O3 (`r(t) < s < 1`). -/
theorem atheroOuterTimeSol_solves_O3 {kf kb γ s t : ℝ} (hkf : 0 < kf) (hkb : 0 < kb)
    (hs : s ∈ Ioo (atheroRightWavefront kf kb t) 1) :
    HasDerivAt (fun τ ↦ atheroOuterTimeSol kf kb γ s τ) 0 t ∧
      HasDerivAt (fun x ↦ (atheroKMinus kb x - atheroKPlus kf x) *
        atheroOuterTimeSol kf kb γ x t) 0 s ∧
      deriv (fun τ ↦ atheroOuterTimeSol kf kb γ s τ) t =
        deriv (fun x ↦ (atheroKMinus kb x - atheroKPlus kf x) *
          atheroOuterTimeSol kf kb γ x t) s - γ * atheroOuterTimeSol kf kb γ s t := by
  have hsum : 0 < kf + kb := add_pos hkf hkb
  have hexp_lt : Real.exp (-(kf + kb) * t) < 1 := by
    have hdiv : (kf + kb * Real.exp (-(kf + kb) * t)) / (kf + kb) < 1 := by
      simpa [atheroRightWavefront_apply] using hs.1.trans hs.2
    rw [div_lt_one hsum] at hdiv; nlinarith
  have ht_pos : 0 < t := by nlinarith [Real.exp_lt_one_iff.mp hexp_lt]
  have hlr : atheroLeftWavefront kf kb t < atheroRightWavefront kf kb t :=
    (athero_region_ordering hkf hkb ht_pos.le).2.1.trans
      (athero_region_ordering hkf hkb ht_pos.le).2.2.1
  have htime : HasDerivAt (fun τ ↦ atheroOuterTimeSol kf kb γ s τ) 0 t := by
    refine (hasDerivAt_const t 0).congr_of_eventuallyEq ?_
    filter_upwards [((continuous_atheroLeftWavefront kf kb).continuousAt.eventually
      (gt_mem_nhds (hlr.trans hs.1))).and
      ((continuous_atheroRightWavefront kf kb).continuousAt.eventually
      (gt_mem_nhds hs.1))] with τ ⟨hτ1, hτ2⟩
    rw [atheroOuterTimeSol_apply, ite_eq_right (not_lt.mpr hτ1.le), ite_eq_right (not_le.mpr hτ2)]
  have hspace : HasDerivAt (fun x ↦ (atheroKMinus kb x - atheroKPlus kf x) *
      atheroOuterTimeSol kf kb γ x t) 0 s := by
    refine (hasDerivAt_const s 0).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs.1] with x hx
    have hx' : atheroRightWavefront kf kb t < x := mem_Ioi.mp hx
    rw [atheroOuterTimeSol_apply, ite_eq_right (not_lt.mpr (hlr.trans hx').le),
      ite_eq_right (not_le.mpr hx'), mul_zero]
  have hval_eq : atheroOuterTimeSol kf kb γ s t = 0 := by
    rw [atheroOuterTimeSol_apply, ite_eq_right (not_lt.mpr (hlr.trans hs.1).le),
      ite_eq_right (not_le.mpr hs.1)]
  exact ⟨htime, hspace, by rw [htime.deriv, hspace.deriv, hval_eq, mul_zero, sub_zero]⟩

/-- `atheroOuterTimeSol` satisfies Section 4's `IsOuterAdvectionSol` predicate on region O1 at time
`t`. -/
theorem isOuterAdvectionSol_atheroOuterTimeSol_O1 {kf kb : ℝ} (γ t : ℝ)
    (hkf : 0 < kf) (hkb : 0 < kb) :
    IsOuterAdvectionSol (fun s _ ↦ atheroKPlus kf s) (fun s _ ↦ atheroKMinus kb s)
      (fun _ _ ↦ γ) {t} (Ioo (0 : ℝ) (atheroLeftWavefront kf kb t))
      (atheroOuterTimeSol kf kb γ) := by
  rw [isOuterAdvectionSol_iff]
  intro s hs τ hτ; rw [mem_singleton_iff.mp hτ]
  obtain ⟨h1, h2, h3⟩ := atheroOuterTimeSol_solves_O1 (γ := γ) hkf hkb hs
  exact ⟨h1.differentiableAt, h2.differentiableAt, h3⟩

/-- `atheroOuterTimeSol` satisfies Section 4's `IsOuterAdvectionSol` predicate on region O2 at time
`t`. -/
theorem isOuterAdvectionSol_atheroOuterTimeSol_O2 (kf kb γ t : ℝ) :
    IsOuterAdvectionSol (fun s _ ↦ atheroKPlus kf s) (fun s _ ↦ atheroKMinus kb s)
      (fun _ _ ↦ γ) {t}
      (Ioo (atheroLeftWavefront kf kb t) (atheroRightWavefront kf kb t))
      (atheroOuterTimeSol kf kb γ) := by
  rw [isOuterAdvectionSol_iff]
  intro s hs τ hτ; rw [mem_singleton_iff.mp hτ]
  obtain ⟨h1, h2, h3⟩ := atheroOuterTimeSol_solves_O2 (γ := γ) hs
  exact ⟨h1.differentiableAt, h2.differentiableAt, h3⟩

/-- `atheroOuterTimeSol` satisfies Section 4's `IsOuterAdvectionSol` predicate on region O3 at time
`t`. -/
theorem isOuterAdvectionSol_atheroOuterTimeSol_O3 {kf kb : ℝ} (γ t : ℝ)
    (hkf : 0 < kf) (hkb : 0 < kb) :
    IsOuterAdvectionSol (fun s _ ↦ atheroKPlus kf s) (fun s _ ↦ atheroKMinus kb s)
      (fun _ _ ↦ γ) {t} (Ioo (atheroRightWavefront kf kb t) 1)
      (atheroOuterTimeSol kf kb γ) := by
  rw [isOuterAdvectionSol_iff]
  intro s hs τ hτ; rw [mem_singleton_iff.mp hτ]
  obtain ⟨h1, h2, h3⟩ := atheroOuterTimeSol_solves_O3 (γ := γ) hkf hkb hs
  exact ⟨h1.differentiableAt, h2.differentiableAt, h3⟩

/-- Effective left Dirichlet boundary value from Section 4's `leftBoundaryValue` equals
`1 / (2 * kf)` for the atherosclerosis recruitment and uptake rates (`kf ≠ 0`). -/
theorem leftBoundaryValue_athero {kf : ℝ} (hkf : kf ≠ 0) (t : ℝ) :
    leftBoundaryValue linearRecruitLeft (fun _ ↦ atheroKPlus kf 0) t = 1 / (2 * kf) := by
  simp only [leftBoundaryValue_apply, linearRecruitLeft_apply, atheroKPlus_apply, sub_zero,
    mul_one]; field_simp [hkf]

/-- Effective right Dirichlet boundary value from Section 4's `rightBoundaryValue` vanishes for the
atherosclerosis right-endpoint recruitment rate `g(t) = 0`. -/
theorem rightBoundaryValue_athero (kb t : ℝ) :
    rightBoundaryValue linearRecruitRight (fun _ ↦ atheroKMinus kb 1) t = 0 := by
  simp [rightBoundaryValue_apply]

/-- Effective left boundary condition `atheroOuterTimeSol kf kb γ 0 t = 1 / (2 * kf)`. -/
theorem atheroOuterTimeSol_bc_left {kf kb γ t : ℝ} (hkf : 0 < kf) (hkb : 0 < kb) (ht : 0 < t) :
    atheroOuterTimeSol kf kb γ 0 t = 1 / (2 * kf) := by
  have hsum : 0 < kf + kb := add_pos hkf hkb
  have hexp_lt : Real.exp (-(kf + kb) * t) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hsum) ht)
  rw [atheroOuterTimeSol_apply, ite_eq_left (by
    rw [atheroLeftWavefront_apply]; exact mul_pos (div_pos hkf hsum) (sub_pos.mpr hexp_lt))]; simp

/-- Effective right boundary condition `atheroOuterTimeSol kf kb γ 1 t = 0`. -/
theorem atheroOuterTimeSol_bc_right {kf kb γ t : ℝ} (hkf : 0 < kf) (hkb : 0 < kb) (ht : 0 < t) :
    atheroOuterTimeSol kf kb γ 1 t = 0 := by
  have hsum : 0 < kf + kb := add_pos hkf hkb
  have hexp_lt : Real.exp (-(kf + kb) * t) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hsum) ht)
  have hright_lt : atheroRightWavefront kf kb t < 1 := by
    rw [atheroRightWavefront_apply, div_lt_one hsum]; nlinarith
  have hlr : atheroLeftWavefront kf kb t < atheroRightWavefront kf kb t :=
    (athero_region_ordering hkf hkb ht.le).2.1.trans (athero_region_ordering hkf hkb ht.le).2.2.1
  rw [atheroOuterTimeSol_apply, ite_eq_right (not_lt.mpr (hlr.trans hright_lt).le),
    ite_eq_right (not_le.mpr hright_lt)]

/-- One-sided limit left boundary condition
`lim_{s → 0⁺} atheroOuterTimeSol kf kb γ s t = 1 / (2 * kf)` (`\label{eq:BCs for example}`). -/
theorem tendsto_atheroOuterTimeSol_bc_left {kf kb γ t : ℝ}
    (hkf : 0 < kf) (hkb : 0 < kb) (ht : 0 < t) :
    Tendsto (fun s ↦ atheroOuterTimeSol kf kb γ s t) (𝓝[>] 0) (𝓝 (1 / (2 * kf))) := by
  have hsum : 0 < kf + kb := add_pos hkf hkb
  have hexp_lt : Real.exp (-(kf + kb) * t) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hsum) ht)
  have hleft_pos : 0 < atheroLeftWavefront kf kb t := by
    rw [atheroLeftWavefront_apply]
    exact mul_pos (div_pos hkf hsum) (sub_pos.mpr hexp_lt)
  have hg_deriv : HasDerivAt (fun s : ℝ ↦ 1 - ((kf + kb) / kf) * s)
      (-((kf + kb) / kf)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul ((kf + kb) / kf)).const_sub 1
  have hcont : ContinuousAt
      (fun s : ℝ ↦ (1 / (2 * kf)) * (1 - ((kf + kb) / kf) * s) ^ (-1 + γ / (kf + kb))) 0 :=
    ((hg_deriv.rpow_const (Or.inl (by simp))).const_mul (1 / (2 * kf))).continuousAt
  have hlim : Tendsto
      (fun s : ℝ ↦ (1 / (2 * kf)) * (1 - ((kf + kb) / kf) * s) ^ (-1 + γ / (kf + kb)))
      (𝓝 0) (𝓝 (1 / (2 * kf))) := by
    simpa using hcont.tendsto
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hleft_pos)] with s hs
  rw [atheroOuterTimeSol_apply, ite_eq_left (mem_Iio.mp hs)]

/-- One-sided limit right boundary condition
`lim_{s → 1⁻} atheroOuterTimeSol kf kb γ s t = 0` (`\label{eq:BCs for example}`). -/
theorem tendsto_atheroOuterTimeSol_bc_right {kf kb γ t : ℝ}
    (hkf : 0 < kf) (hkb : 0 < kb) (ht : 0 < t) :
    Tendsto (fun s ↦ atheroOuterTimeSol kf kb γ s t) (𝓝[<] 1) (𝓝 0) := by
  have hsum : 0 < kf + kb := add_pos hkf hkb
  have hexp_lt : Real.exp (-(kf + kb) * t) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hsum) ht)
  have hright_lt : atheroRightWavefront kf kb t < 1 := by
    rw [atheroRightWavefront_apply, div_lt_one hsum]; nlinarith
  have hlr : atheroLeftWavefront kf kb t < atheroRightWavefront kf kb t :=
    (athero_region_ordering hkf hkb ht.le).2.1.trans
      (athero_region_ordering hkf hkb ht.le).2.2.1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hright_lt)] with s hs
  have hs' : atheroRightWavefront kf kb t < s := mem_Ioi.mp hs
  rw [atheroOuterTimeSol_apply, ite_eq_right (not_lt.mpr (hlr.trans hs').le),
    ite_eq_right (not_le.mpr hs')]

/-- Uniform initial condition `atheroOuterTimeSol kf kb γ s 0 = 1` across `s ∈ (0, 1)`. -/
theorem atheroOuterTimeSol_init {kf kb γ s : ℝ} (hkf : 0 < kf) (hkb : 0 < kb)
    (hs : s ∈ Ioo (0 : ℝ) 1) : atheroOuterTimeSol kf kb γ s 0 = 1 := by
  have hsum_ne : kf + kb ≠ 0 := (add_pos hkf hkb).ne'
  rw [atheroOuterTimeSol_apply, (atheroLeftWavefront_solves hsum_ne).1,
    (atheroRightWavefront_solves hsum_ne).1, ite_eq_right (not_lt.mpr hs.1.le),
    ite_eq_left hs.2.le]; simp

/-- Pre-coalescence continuity of `s ↦ atheroOuterTimeSol kf kb γ s t` at
`atheroStagnation kf kb`. -/
theorem atheroOuterTimeSol_continuousAt_stagnation {kf kb γ t : ℝ}
    (hkf : 0 < kf) (hkb : 0 < kb) (ht : 0 < t) :
    ContinuousAt (fun s ↦ atheroOuterTimeSol kf kb γ s t) (atheroStagnation kf kb) := by
  obtain ⟨_, hlc, hcr, _⟩ := athero_region_ordering hkf hkb ht.le
  have hev : (fun _ : ℝ ↦ Real.exp ((kf + kb - γ) * t)) =ᶠ[𝓝 (atheroStagnation kf kb)]
      fun s ↦ atheroOuterTimeSol kf kb γ s t := by
    filter_upwards [Ioo_mem_nhds hlc hcr] with s hs
    rw [atheroOuterTimeSol_apply, ite_eq_right (not_lt.mpr hs.1.le), ite_eq_left hs.2.le]
  exact continuousAt_const.congr hev

/-- Specialization of `charDiffusionCoeff` to the atherosclerosis transition rates along any
characteristic curve `sCurve`. -/
theorem charDiffusionCoeff_athero (kf kb : ℝ) (sCurve : ℝ → ℝ) (t : ℝ) :
    charDiffusionCoeff (fun s _ ↦ atheroKPlus kf s) (fun s _ ↦ atheroKMinus kb s) sCurve t =
      (kf * (1 - sCurve t) + kb * sCurve t) / 2 := by
  simp [charDiffusionCoeff_apply]

/-- At the stationary stagnation curve `fun _ ↦ atheroStagnation kf kb`, the characteristic
diffusion coefficient equals `kf * kb / (kf + kb)` whenever `kf + kb ≠ 0`. -/
theorem charDiffusionCoeff_athero_stagnation {kf kb : ℝ} (h : kf + kb ≠ 0) (t : ℝ) :
    charDiffusionCoeff (fun s _ ↦ atheroKPlus kf s) (fun s _ ↦ atheroKMinus kb s)
        (fun _ ↦ atheroStagnation kf kb) t =
      kf * kb / (kf + kb) := by
  simp only [charDiffusionCoeff_athero, atheroStagnation_apply]
  field_simp
  ring

/-- Specialization of `charVelDeriv` to the atherosclerosis transition rates:
`K'_c(t) = -(kf + kb)` along every curve `sCurve` and time `t`. -/
theorem charVelDeriv_athero (kf kb : ℝ) (sCurve : ℝ → ℝ) (t : ℝ) :
    charVelDeriv (fun s _ ↦ atheroKPlus kf s) (fun s _ ↦ atheroKMinus kb s) sCurve t =
      -(kf + kb) := by
  rw [charVelDeriv_apply]
  have h1 : HasDerivAt (fun y : ℝ ↦ atheroKPlus kf y) (-kf) (sCurve t) := by
    simpa [atheroKPlus_apply] using ((hasDerivAt_id (sCurve t)).const_sub 1).const_mul kf
  have h2 : HasDerivAt (fun y : ℝ ↦ atheroKMinus kb y) kb (sCurve t) := by
    simpa [atheroKMinus_apply] using (hasDerivAt_id (sCurve t)).const_mul kb
  exact ((h1.sub h2).congr_deriv (by ring)).deriv

/-- Strict focusing sign `charVelDeriv < 0` for the atherosclerosis transition rates whenever
`0 < kf + kb`. -/
theorem charVelDeriv_athero_neg {kf kb : ℝ} (h : 0 < kf + kb) (sCurve : ℝ → ℝ) (t : ℝ) :
    charVelDeriv (fun s _ ↦ atheroKPlus kf s) (fun s _ ↦ atheroKMinus kb s) sCurve t < 0 := by
  rw [charVelDeriv_athero]
  linarith

/-- Specialization of Section 4's `IsWavefrontInnerSol` to the atherosclerosis rates along any
wavefront curve `sCurve`. -/
theorem isWavefrontInnerSol_athero_iff (kf kb γ : ℝ) (sCurve : ℝ → ℝ) (I Ξ : Set ℝ)
    (uFront : ℝ → ℝ → ℝ) :
    IsWavefrontInnerSol (fun s _ ↦ atheroKPlus kf s) (fun s _ ↦ atheroKMinus kb s)
        (fun _ _ ↦ γ) sCurve I Ξ uFront ↔
      ∀ ξ ∈ Ξ, ∀ t ∈ I,
        DifferentiableAt ℝ (uFront ξ) t ∧
        DifferentiableAt ℝ (fun z ↦ uFront z t) ξ ∧
        DifferentiableAt ℝ (deriv (fun z ↦ uFront z t)) ξ ∧
        deriv (uFront ξ) t =
          ((kf * (1 - sCurve t) + kb * sCurve t) / 2) * deriv^[2] (fun z ↦ uFront z t) ξ +
            (kf + kb) * (ξ * deriv (fun z ↦ uFront z t) ξ + uFront ξ t) -
            γ * uFront ξ t := by
  have hdkP : ∀ x : ℝ, deriv (fun y ↦ kf * (1 - y)) x = -kf := fun x ↦
    (((hasDerivAt_id x).const_sub 1).const_mul kf).deriv.trans (by ring)
  have hdkM : ∀ x : ℝ, deriv (fun y ↦ kb * y) x = kb := fun x ↦
    ((hasDerivAt_id x).const_mul kb).deriv.trans (by ring)
  simp only [isWavefrontInnerSol_iff, atheroKPlus_apply, atheroKMinus_apply]
  refine forall₂_congr fun ξ _ ↦ forall₂_congr fun t _ ↦ ?_
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [hdkP (sCurve t), hdkM (sCurve t)]
  constructor <;> intro h <;> linarith

/-- Specialization of Section 4's `IsWavefrontInnerSol` to the atherosclerosis rates at the
coalesced steady-state stagnation point `fun _ ↦ atheroStagnation kf kb` (region IN4). -/
theorem isWavefrontInnerSol_athero_stagnation_iff (kf kb γ : ℝ) (I Ξ : Set ℝ)
    (uc : ℝ → ℝ → ℝ) :
    IsWavefrontInnerSol (fun s _ ↦ atheroKPlus kf s) (fun s _ ↦ atheroKMinus kb s)
        (fun _ _ ↦ γ) (fun _ ↦ atheroStagnation kf kb) I Ξ uc ↔
      ∀ ξ ∈ Ξ, ∀ t ∈ I,
        DifferentiableAt ℝ (uc ξ) t ∧
        DifferentiableAt ℝ (fun z ↦ uc z t) ξ ∧
        DifferentiableAt ℝ (deriv (fun z ↦ uc z t)) ξ ∧
        deriv (uc ξ) t =
          ((kf * (1 - atheroStagnation kf kb) + kb * atheroStagnation kf kb) / 2) *
            deriv^[2] (fun z ↦ uc z t) ξ +
            (kf + kb) * ξ * deriv (fun z ↦ uc z t) ξ + (kf + kb - γ) * uc ξ t := by
  rw [isWavefrontInnerSol_athero_iff]
  refine forall₂_congr fun ξ _ ↦ forall₂_congr fun t _ ↦ ?_
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- Long-time coalescence of the left and right wavefront inner PDEs into the steady-state
stagnation inner layer (region IN4) around `atheroStagnation kf kb` when `0 < kf + kb`. -/
theorem athero_wavefronts_coalesce_inner {kf kb : ℝ} (h : 0 < kf + kb) :
    Tendsto (charDiffusionCoeff (fun s _ ↦ atheroKPlus kf s)
        (fun s _ ↦ atheroKMinus kb s) (atheroLeftWavefront kf kb))
      atTop (𝓝 (kf * kb / (kf + kb))) ∧
    Tendsto (charDiffusionCoeff (fun s _ ↦ atheroKPlus kf s)
        (fun s _ ↦ atheroKMinus kb s) (atheroRightWavefront kf kb))
      atTop (𝓝 (kf * kb / (kf + kb))) ∧
    ∀ t : ℝ,
      charVelDeriv (fun s _ ↦ atheroKPlus kf s) (fun s _ ↦ atheroKMinus kb s)
        (atheroLeftWavefront kf kb) t = -(kf + kb) ∧
      charVelDeriv (fun s _ ↦ atheroKPlus kf s) (fun s _ ↦ atheroKMinus kb s)
        (atheroRightWavefront kf kb) t = -(kf + kb) := by
  have hcoal := (wavefront_coalesces_at_stagnation_steady_state
    (atheroKPlus kf) (atheroKMinus kb) (fun _ ↦ (0 : ℝ))
    (atheroStagnation kf kb) (atheroKMinus_stagnation_eq h.ne').symm).2.1
  have hkP_cont : ContinuousAt (atheroKPlus kf) (atheroStagnation kf kb) := by
    change ContinuousAt (fun s ↦ kf * (1 - s)) _; fun_prop
  have hkM_cont : ContinuousAt (atheroKMinus kb) (atheroStagnation kf kb) := by
    change ContinuousAt (fun s ↦ kb * s) _; fun_prop
  have hK'_cont : ContinuousAt
      (deriv (fun s ↦ atheroKPlus kf s - atheroKMinus kb s))
      (atheroStagnation kf kb) := by
    have hconst : deriv (fun s ↦ atheroKPlus kf s - atheroKMinus kb s) =
        fun _ ↦ -(kf + kb) := by
      ext s
      simpa [charVelDeriv_apply] using charVelDeriv_athero kf kb (fun _ ↦ s) 0
    rw [hconst]
    exact continuousAt_const
  have hlim_eq : (atheroKPlus kf (atheroStagnation kf kb) +
      atheroKMinus kb (atheroStagnation kf kb)) / 2 = kf * kb / (kf + kb) := by
    simpa [charDiffusionCoeff_apply] using charDiffusionCoeff_athero_stagnation h.ne' 0
  obtain ⟨hL, hR⟩ := tendsto_atheroWavefronts h
  have hDL := (hcoal (atheroLeftWavefront kf kb) hL hkP_cont hkM_cont hK'_cont
    continuousAt_const).1
  have hDR := (hcoal (atheroRightWavefront kf kb) hR hkP_cont hkM_cont hK'_cont
    continuousAt_const).1
  rw [hlim_eq] at hDL hDR
  exact ⟨hDL, hDR, fun t ↦
    ⟨charVelDeriv_athero kf kb _ t, charVelDeriv_athero kf kb _ t⟩⟩

end OuterAndInnerSolutions

end

end Papers.arxiv_2603_15217
