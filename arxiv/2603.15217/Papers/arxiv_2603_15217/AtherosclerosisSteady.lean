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

public import Papers.arxiv_2603_15217.AtherosclerosisModel
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Subsections 5.2–5.3 (Part I): Continuum Outer and Inner Steady States

Formalization of the continuum steady-state outer and inner solutions and the steady-state inner
Fokker–Planck ODE analysis from Subsections 5.2 ("Numerical validation") and 5.3 ("Comparison of
discrete and continuum models") in `\label{sec:example}` of Agostinelli, Chambers, Byrne, and
Dalwadi (`arXiv:2603.15217v3`):

1. **Outer steady-state macrophage distribution (`\label{eq:analytical sol outer}`)**: defines
   `atheroOuterSteady` across regions O1 (`[0, s_c)`) and O3 (`(s_c, 1]`), proves that
   `atheroOuterTimeSol` converges pointwise as `t → ∞` to `atheroOuterSteady` on `[0, 1] \ {s_c}`
   (`tendsto_atheroOuterTimeSol_atTop`), verifies the steady outer ODE on `(0, s_c)` and `(s_c, 1)`
   (`atheroOuterSteady_solves_left`, `atheroOuterSteady_solves_right`), verifies boundary conditions
   (`atheroOuterSteady_zero`, `atheroOuterSteady_one`), proves divergence `u^*_outer(s) → +∞` as
   `s → s_c^-` when `γ < kf + kb` (Subsection 5.2, `tendsto_atheroOuterSteady_atTop_of_lt`), and
   proves constancy `1 / (2 * kf)` on `[0, s_c)` when `γ = kf + kb`
   (`atheroOuterSteady_of_gamma_eq`).
2. **Inner stagnation-layer steady state, Fokker–Planck ODE, and composite profile
   (`\label{eq:inner ODE steady state specific case}`–`\label{eq:analytical solution inner}`)**:
   defines `atheroInnerScale`, `atheroInnerSteady`, and `atheroCompositeSteady`; computes the first
   three derivatives of `atheroInnerSteady`; proves that `atheroInnerSteady` smoothly
   (`ContDiff ℝ ∞`) solves `\label{eq:inner ODE steady state specific case}` in the inner
   coordinate `sTilde` (`\tilde s`) together with both matching conditions `1 / (2 * kf)` at `-∞`
   and `0` at `+∞` (`\label{eq:inner BCs specific case}`, `atheroInnerSteady_solves_ode`); proves
   that the stationary profile satisfies Section 4's `IsWavefrontInnerSol` and
   `IsCharacteristicInnerSol` in the coalesced steady-state region IN4 around
   `s_c = kf / (kf + kb)` (`isWavefrontInnerSol_atheroInnerSteady`,
   `isCharacteristicInnerSol_atheroInnerSteady`); and proves equivalence with
   `atheroCompositeSteady` (`atheroCompositeSteady_eq_inner`).

## Main declarations

* Outer steady state: `atheroOuterSteady`, `atheroOuterSteady_def`, `atheroOuterSteady_apply`,
  `tendsto_atheroOuterTimeSol_atTop`, `atheroOuterSteady_solves_left`,
  `atheroOuterSteady_solves_right`, `atheroOuterSteady_zero`, `atheroOuterSteady_one`,
  `tendsto_atheroOuterSteady_atTop_of_lt`, `atheroOuterSteady_of_gamma_eq`.
* Inner and composite steady states: `atheroInnerScale`, `atheroInnerScale_def`,
  `atheroInnerScale_pos`, `atheroInnerScale_sq`, `atheroInnerSteady`, `atheroInnerSteady_def`,
  `atheroInnerSteady_apply`, `deriv_atheroInnerSteady`, `deriv2_atheroInnerSteady`,
  `deriv3_atheroInnerSteady`, `atheroInnerSteady_solves_ode`,
  `isWavefrontInnerSol_atheroInnerSteady`, `isCharacteristicInnerSol_atheroInnerSteady`,
  `atheroCompositeSteady`, `atheroCompositeSteady_def`, `atheroCompositeSteady_apply`,
  `atheroCompositeSteady_eq_inner`.

## Source correspondence

* `main.tex` (`arXiv:2603.15217v3`, Subsections 5.2 and 5.3):
  - Subsection 5.2 (divergence of `u^*_outer(s)` as `s → s_c^-` when `kf + kb > γ`) and Subsection
    5.3 (`\label{eq:parameters for discrete vs continuum}`, `\label{eq:analytical sol outer}`,
    regions O1 and O3): `atheroOuterSteady`, `tendsto_atheroOuterTimeSol_atTop`,
    `atheroOuterSteady_solves_left`, `atheroOuterSteady_solves_right`, `atheroOuterSteady_zero`,
    `atheroOuterSteady_one`, `tendsto_atheroOuterSteady_atTop_of_lt`,
    `atheroOuterSteady_of_gamma_eq`.
  - Subsection 5.3 (`\label{eq:inner ODE steady state specific case}`,
    `\label{eq:inner BCs specific case}`, `\label{eq:analytical sol inner tilde \cvar}`,
    `\label{eq:analytical solution inner}`): `atheroInnerScale`, `atheroInnerSteady`,
    `atheroInnerSteady_solves_ode`, `isWavefrontInnerSol_atheroInnerSteady`,
    `isCharacteristicInnerSol_atheroInnerSteady`, `atheroCompositeSteady`,
    `atheroCompositeSteady_eq_inner`.
-/

public section

namespace Papers.arxiv_2603_15217

open Filter Metric Real Set
open scoped Nat Topology

noncomputable section

/-! ## 1. Outer Steady-State Macrophage Distribution -/

section OuterSteadyState

/-- Outer steady-state macrophage distribution `u^*_outer(s)`. -/
def atheroOuterSteady (kf kb γ s : ℝ) : ℝ :=
  if s < atheroStagnation kf kb then
    (1 / (2 * kf)) * (1 - ((kf + kb) / kf) * s) ^ (-1 + γ / (kf + kb))
  else 0

/-- Definitional expansion of `atheroOuterSteady`. -/
theorem atheroOuterSteady_def (kf kb γ s : ℝ) : atheroOuterSteady kf kb γ s =
    if s < atheroStagnation kf kb then
      (1 / (2 * kf)) * (1 - ((kf + kb) / kf) * s) ^ (-1 + γ / (kf + kb)) else 0 := by rfl

/-- Evaluation of `atheroOuterSteady`. -/
@[simp, grind =]
theorem atheroOuterSteady_apply (kf kb γ s : ℝ) : atheroOuterSteady kf kb γ s =
    if s < atheroStagnation kf kb then
      (1 / (2 * kf)) * (1 - ((kf + kb) / kf) * s) ^ (-1 + γ / (kf + kb)) else 0 := by rfl

/-- Long-time convergence `lim_{t → ∞} u(s, t) = u^*_outer(s)` of `atheroOuterTimeSol` to
`atheroOuterSteady` at every non-stagnation coordinate `s ≠ atheroStagnation kf kb` when
`kf + kb > 0`. -/
theorem tendsto_atheroOuterTimeSol_atTop {kf kb γ s : ℝ} (hsum : 0 < kf + kb)
    (hs : s ≠ atheroStagnation kf kb) :
    Tendsto (atheroOuterTimeSol kf kb γ s) atTop (𝓝 (atheroOuterSteady kf kb γ s)) := by
  obtain ⟨hl, hr⟩ := tendsto_atheroWavefronts hsum
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hl.eventually (lt_mem_nhds hlt)] with t ht
    rw [atheroOuterTimeSol_apply, ite_eq_left ht, atheroOuterSteady_apply, ite_eq_left hlt]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hl.eventually (gt_mem_nhds hgt), hr.eventually (gt_mem_nhds hgt)] with t htl htr
    rw [atheroOuterTimeSol_apply, ite_eq_right (not_lt.mpr htl.le),
      ite_eq_right (not_le.mpr htr), atheroOuterSteady_apply, ite_eq_right (not_lt.mpr hgt.le)]

/-- `atheroOuterSteady kf kb γ` solves the steady outer ODE on `(0, atheroStagnation kf kb)`. -/
theorem atheroOuterSteady_solves_left {kf kb γ s : ℝ} (hkf : 0 < kf) (hkb : 0 < kb)
    (hs : s ∈ Ioo (0 : ℝ) (atheroStagnation kf kb)) :
    HasDerivAt (fun x ↦ (atheroKMinus kb x - atheroKPlus kf x) *
      atheroOuterSteady kf kb γ x) (γ * atheroOuterSteady kf kb γ s) s := by
  have hsum : 0 < kf + kb := add_pos hkf hkb
  obtain ⟨hpos_c, _⟩ := (atheroStagnation_unique hkf hkb).1
  obtain ⟨hl, _⟩ := tendsto_atheroWavefronts hsum
  obtain ⟨t, ht⟩ := (hl.eventually (lt_mem_nhds hs.2)).exists
  have hO1 := (atheroOuterTimeSol_solves_O1 (γ := γ) hkf hkb ⟨hs.1, ht⟩).2.1
  have hev : (fun x : ℝ ↦ (atheroKMinus kb x - atheroKPlus kf x) *
      atheroOuterTimeSol kf kb γ x t) =ᶠ[𝓝 s]
      fun x : ℝ ↦ (atheroKMinus kb x - atheroKPlus kf x) * atheroOuterSteady kf kb γ x := by
    filter_upwards [Iio_mem_nhds ht, Iio_mem_nhds hs.2] with x hx1 hx2
    rw [atheroOuterTimeSol_apply, ite_eq_left (mem_Iio.mp hx1),
      atheroOuterSteady_apply, ite_eq_left (mem_Iio.mp hx2)]
  have hval : atheroOuterTimeSol kf kb γ s t = atheroOuterSteady kf kb γ s := by
    rw [atheroOuterTimeSol_apply, ite_eq_left ht, atheroOuterSteady_apply, ite_eq_left hs.2]
  rw [hval] at hO1
  exact hO1.congr_of_eventuallyEq hev.symm

/-- `atheroOuterSteady kf kb γ` solves the steady outer ODE on `(atheroStagnation kf kb, 1)`. -/
theorem atheroOuterSteady_solves_right {kf kb γ s : ℝ}
    (hs : s ∈ Ioo (atheroStagnation kf kb) 1) :
    HasDerivAt (fun x ↦ (atheroKMinus kb x - atheroKPlus kf x) *
      atheroOuterSteady kf kb γ x) (γ * atheroOuterSteady kf kb γ s) s := by
  have hev : (fun x : ℝ ↦ (atheroKMinus kb x - atheroKPlus kf x) *
      atheroOuterSteady kf kb γ x) =ᶠ[𝓝 s] fun _ ↦ 0 := by
    filter_upwards [Ioi_mem_nhds hs.1] with x hx
    rw [atheroOuterSteady_apply, ite_eq_right (not_lt.mpr (mem_Ioi.mp hx).le), mul_zero]
  rw [show atheroOuterSteady kf kb γ s = 0 by
    rw [atheroOuterSteady_apply, ite_eq_right (not_lt.mpr hs.1.le)], mul_zero]
  exact (hasDerivAt_const s 0).congr_of_eventuallyEq hev

/-- Left endpoint value `atheroOuterSteady kf kb γ 0 = 1 / (2 * kf)`. -/
theorem atheroOuterSteady_zero {kf kb γ : ℝ} (hkf : 0 < kf) (hkb : 0 < kb) :
    atheroOuterSteady kf kb γ 0 = 1 / (2 * kf) := by
  have hc_pos : 0 < atheroStagnation kf kb := (atheroStagnation_unique hkf hkb).1.1
  rw [atheroOuterSteady_apply, ite_eq_left hc_pos]; simp

/-- Right endpoint value `atheroOuterSteady kf kb γ 1 = 0`. -/
theorem atheroOuterSteady_one {kf kb γ : ℝ} (hkf : 0 < kf) (hkb : 0 < kb) :
    atheroOuterSteady kf kb γ 1 = 0 := by
  have hc_lt : atheroStagnation kf kb < 1 := (atheroStagnation_unique hkf hkb).1.2
  rw [atheroOuterSteady_apply, ite_eq_right (not_lt.mpr hc_lt.le)]

/-- When `γ = kf + kb`, `atheroOuterSteady kf kb γ s = 1 / (2 * kf)` on `[0, s_c)`. -/
theorem atheroOuterSteady_of_gamma_eq {kf kb γ s : ℝ} (hkf : 0 < kf) (hkb : 0 < kb)
    (hγ : γ = kf + kb) (hs : s < atheroStagnation kf kb) :
    atheroOuterSteady kf kb γ s = 1 / (2 * kf) := by
  rw [atheroOuterSteady_apply, ite_eq_left hs, hγ, div_self (add_pos hkf hkb).ne']; simp

/-- Divergence of the outer steady-state solution `u^*_outer(s) → +∞` as `s → s_c^-` when
`0 < kf`, `0 < kb`, and `γ < kf + kb` (Subsection 5.2, `main.tex`). -/
theorem tendsto_atheroOuterSteady_atTop_of_lt {kf kb γ : ℝ} (hkf : 0 < kf) (hkb : 0 < kb)
    (hγ : γ < kf + kb) :
    Tendsto (atheroOuterSteady kf kb γ) (𝓝[<] atheroStagnation kf kb) atTop := by
  have hsum : 0 < kf + kb := add_pos hkf hkb
  let g : ℝ → ℝ := fun s ↦ 1 - ((kf + kb) / kf) * s
  have hg0 : g (atheroStagnation kf kb) = 0 := by
    simp only [g, atheroStagnation_apply]
    field_simp [hkf.ne', hsum.ne']
    ring
  have hg_nhds : Tendsto g (𝓝[<] atheroStagnation kf kb) (𝓝 0) := by
    have hg_cont : ContinuousAt g (atheroStagnation kf kb) := by
      change ContinuousAt (fun s ↦ 1 - ((kf + kb) / kf) * s) _
      fun_prop
    rw [← hg0]
    exact hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hg_pos : ∀ s ∈ Iio (atheroStagnation kf kb), 0 < g s := fun s hs ↦ by
    simp only [mem_Iio, atheroStagnation_apply] at hs
    have hs' : s * (kf + kb) < kf := (lt_div_iff₀ hsum).mp hs
    rw [show g s = 1 - ((kf + kb) / kf) * s by rfl, sub_pos, div_mul_eq_mul_div,
      div_lt_one hkf]
    linarith
  have hg_gt : Tendsto g (𝓝[<] atheroStagnation kf kb) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hg_nhds, eventually_nhdsWithin_of_forall hg_pos⟩
  have hexp_neg : -1 + γ / (kf + kb) < 0 := by
    rw [neg_add_lt_iff_lt_add, add_zero, div_lt_one hsum]
    exact hγ
  have hrpow : Tendsto (fun s ↦ (1 / (2 * kf)) * g s ^ (-1 + γ / (kf + kb)))
      (𝓝[<] atheroStagnation kf kb) atTop :=
    ((tendsto_rpow_neg_nhdsGT_zero hexp_neg).comp hg_gt).const_mul_atTop (by positivity)
  refine hrpow.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [atheroOuterSteady_apply, ite_eq_left (mem_Iio.mp hs)]

end OuterSteadyState

/-! ## 2. Inner Stagnation Steady State, Fokker–Planck ODE, and Composite Equivalence -/

section InnerSteadyAndComposite

/-- Inner Gaussian/error-function scaling factor
`sqrt ((kf + kb) / (kf * (1 - c) + kb * c))` at `c = atheroStagnation kf kb`. -/
def atheroInnerScale (kf kb : ℝ) : ℝ :=
  Real.sqrt ((kf + kb) / (kf * (1 - atheroStagnation kf kb) + kb * atheroStagnation kf kb))

/-- Definitional expansion of `atheroInnerScale`. -/
theorem atheroInnerScale_def (kf kb : ℝ) : atheroInnerScale kf kb =
    Real.sqrt ((kf + kb) /
      (kf * (1 - atheroStagnation kf kb) + kb * atheroStagnation kf kb)) := by rfl

private lemma athero_diff_pos {kf kb : ℝ} (hkf : 0 < kf) (hkb : 0 < kb) :
    0 < kf * (1 - atheroStagnation kf kb) + kb * atheroStagnation kf kb := by
  have hsum : 0 < kf + kb := add_pos hkf hkb
  have heq : kf * (1 - atheroStagnation kf kb) + kb * atheroStagnation kf kb =
      2 * kf * kb / (kf + kb) := by simp only [atheroStagnation_apply]; field_simp; ring
  rw [heq]; positivity

/-- Positivity of `atheroInnerScale kf kb` for `kf > 0` and `kb > 0`. -/
theorem atheroInnerScale_pos {kf kb : ℝ} (hkf : 0 < kf) (hkb : 0 < kb) :
    0 < atheroInnerScale kf kb := by
  rw [atheroInnerScale_def]
  exact Real.sqrt_pos.mpr (div_pos (add_pos hkf hkb) (athero_diff_pos hkf hkb))

/-- Exact square identity `(kf * (1 - c) + kb * c) * atheroInnerScale kf kb ^ 2 = kf + kb` for
`kf > 0`, `kb > 0`. -/
theorem atheroInnerScale_sq {kf kb : ℝ} (hkf : 0 < kf) (hkb : 0 < kb) :
    let c := atheroStagnation kf kb
    (kf * (1 - c) + kb * c) * atheroInnerScale kf kb ^ 2 = kf + kb := by
  intro c; have hdiff := athero_diff_pos hkf hkb
  rw [atheroInnerScale_def, Real.sq_sqrt (div_pos (add_pos hkf hkb) hdiff).le,
    mul_div_cancel₀ _ hdiff.ne']

/-- Inner stagnation-layer steady-state distribution
`(1 / (4 * kf)) * erfc (sTilde * sqrt ((kf + kb) / (kf * (1 - c) + kb * c)))`. -/
def atheroInnerSteady (kf kb sTilde : ℝ) : ℝ :=
  (1 / (4 * kf)) * TauCeti.Real.erfc
    (sTilde * Real.sqrt ((kf + kb) /
      (kf * (1 - atheroStagnation kf kb) + kb * atheroStagnation kf kb)))

/-- Definitional expansion of `atheroInnerSteady`. -/
theorem atheroInnerSteady_def (kf kb sTilde : ℝ) : atheroInnerSteady kf kb sTilde =
    (1 / (4 * kf)) * TauCeti.Real.erfc (sTilde * Real.sqrt ((kf + kb) /
      (kf * (1 - atheroStagnation kf kb) + kb * atheroStagnation kf kb))) := by rfl

/-- Evaluation of `atheroInnerSteady`. -/
@[simp, grind =]
theorem atheroInnerSteady_apply (kf kb sTilde : ℝ) : atheroInnerSteady kf kb sTilde =
    (1 / (4 * kf)) * TauCeti.Real.erfc (sTilde * Real.sqrt ((kf + kb) /
      (kf * (1 - atheroStagnation kf kb) + kb * atheroStagnation kf kb))) := by rfl

/-- First derivative formula for `atheroInnerSteady kf kb`. -/
theorem deriv_atheroInnerSteady (kf kb : ℝ) :
    let α := atheroInnerScale kf kb
    deriv (atheroInnerSteady kf kb) =
      fun z : ℝ ↦ -(1 / (2 * kf * √π)) * α * Real.exp (-α ^ 2 * z ^ 2) := by
  intro α; ext z
  have hfn : atheroInnerSteady kf kb = fun x : ℝ ↦ (1 / (4 * kf)) * TauCeti.Real.erfc (x * α) := by
    ext x; rw [atheroInnerSteady_apply]; dsimp only [α]; rw [atheroInnerScale_def]
  rw [hfn]
  have harg : HasDerivAt (fun x : ℝ ↦ x * α) α z := by simpa using (hasDerivAt_id z).mul_const α
  refine (((TauCeti.Real.hasDerivAt_erfc (z * α)).comp z harg).const_mul (1 / (4 * kf))).deriv.trans
    ?_
  rw [show -(z * α) ^ 2 = -α ^ 2 * z ^ 2 by ring]; ring

/-- Second derivative formula for `atheroInnerSteady kf kb`. -/
theorem deriv2_atheroInnerSteady (kf kb : ℝ) :
    let α := atheroInnerScale kf kb
    deriv^[2] (atheroInnerSteady kf kb) =
      fun z : ℝ ↦ (1 / (kf * √π)) * α ^ 3 * z * Real.exp (-α ^ 2 * z ^ 2) := by
  intro α; ext z; change deriv (deriv (atheroInnerSteady kf kb)) z = _
  rw [deriv_atheroInnerSteady kf kb]
  have harg : HasDerivAt (fun x : ℝ ↦ -α ^ 2 * x ^ 2) (-α ^ 2 * (2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).const_mul (-α ^ 2)
  refine (harg.exp.const_mul (-(1 / (2 * kf * √π)) * α)).deriv.trans ?_; ring

/-- Third derivative formula for `atheroInnerSteady kf kb`. -/
theorem deriv3_atheroInnerSteady (kf kb : ℝ) :
    let α := atheroInnerScale kf kb
    deriv^[3] (atheroInnerSteady kf kb) = fun z : ℝ ↦
      (1 / (kf * √π)) * α ^ 3 * (1 - 2 * α ^ 2 * z ^ 2) * Real.exp (-α ^ 2 * z ^ 2) := by
  intro α; ext z; change deriv (deriv^[2] (atheroInnerSteady kf kb)) z = _
  rw [deriv2_atheroInnerSteady kf kb]
  have hlin : HasDerivAt (fun x : ℝ ↦ (1 / (kf * √π)) * α ^ 3 * x)
      ((1 / (kf * √π)) * α ^ 3) z := by
    simpa using (hasDerivAt_id z).const_mul ((1 / (kf * √π)) * α ^ 3)
  have harg : HasDerivAt (fun x : ℝ ↦ -α ^ 2 * x ^ 2) (-α ^ 2 * (2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).const_mul (-α ^ 2)
  refine (hlin.mul harg.exp).deriv.trans ?_; ring

open scoped ContDiff in
/-- Smoothness (`ContDiff ℝ ∞`), steady-state inner Fokker–Planck ODE verification
(`\label{eq:inner ODE steady state specific case}`), and bilateral matching conditions
(`\label{eq:inner BCs specific case}`) for `atheroInnerSteady kf kb` when `γ = kf + kb`,
`kf > 0`, and `kb > 0`. -/
theorem atheroInnerSteady_solves_ode {kf kb γ : ℝ}
    (hkf : 0 < kf) (hkb : 0 < kb) (hγ : γ = kf + kb) :
    let c := atheroStagnation kf kb
    ContDiff ℝ ∞ (atheroInnerSteady kf kb) ∧ (∀ sTilde : ℝ,
        (1 / 2) * (kf * (1 - c) + kb * c) * deriv^[2] (atheroInnerSteady kf kb) sTilde +
          (kf + kb) * sTilde * deriv (atheroInnerSteady kf kb) sTilde +
          (kf + kb - γ) * atheroInnerSteady kf kb sTilde = 0) ∧
      Tendsto (atheroInnerSteady kf kb) atBot (𝓝 (1 / (2 * kf))) ∧
      Tendsto (atheroInnerSteady kf kb) atTop (𝓝 0) := by
  intro c; set α := atheroInnerScale kf kb; have hα_pos : 0 < α := atheroInnerScale_pos hkf hkb
  have hfn : atheroInnerSteady kf kb = fun x : ℝ ↦ (1 / (4 * kf)) * TauCeti.Real.erfc (x * α) := by
    ext x; rw [atheroInnerSteady_apply]; dsimp only [α]; rw [atheroInnerScale_def]
  have hsmooth : ContDiff ℝ ∞ (atheroInnerSteady kf kb) := by
    rw [contDiff_infty]; intro n; cases n with
    | zero =>
      rw [Nat.cast_zero, contDiff_zero, hfn]
      fun_prop
    | succ k =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun z ↦ ?_, ⟨fun h ↦ absurd h (by simp), ?_⟩⟩
      · rw [hfn]
        exact (((TauCeti.Real.hasDerivAt_erfc (z * α)).comp z
          (by simpa using (hasDerivAt_id z).mul_const α)).const_mul
          (1 / (4 * kf))).differentiableAt
      · rw [deriv_atheroInnerSteady kf kb]
        exact (contDiff_const (c := -(1 / (2 * kf * √π)) * α)).mul
          ((contDiff_const (c := -α ^ 2)).mul ((contDiff_id (𝕜 := ℝ)).pow 2)).exp
  refine ⟨hsmooth, fun sTilde ↦ ?_, ?_, ?_⟩
  · have hsq : (kf * (1 - c) + kb * c) * α ^ 2 = kf + kb := atheroInnerScale_sq hkf hkb
    rw [deriv_atheroInnerSteady kf kb, deriv2_atheroInnerSteady kf kb, hγ, sub_self, zero_mul,
      add_zero]
    linear_combination ((1 / (2 * kf * √π)) * α * sTilde * Real.exp (-α ^ 2 * sTilde ^ 2)) * hsq
  · have hbot := (TauCeti.Real.tendsto_erfc_atBot.comp
      (tendsto_id.atBot_mul_const hα_pos)).const_mul (1 / (4 * kf))
    rw [show (1 / (4 * kf)) * 2 = 1 / (2 * kf) by ring] at hbot
    exact hbot.congr (fun z ↦ (congrFun hfn z).symm)
  · have htop := (TauCeti.Real.tendsto_erfc_atTop.comp
      (tendsto_id.atTop_mul_const hα_pos)).const_mul (1 / (4 * kf))
    rw [mul_zero] at htop; exact htop.congr (fun z ↦ (congrFun hfn z).symm)

/-- At steady-state coalescence (`sCurve = fun _ ↦ atheroStagnation kf kb`, region IN4), the
stationary profile `(ξ, t) ↦ atheroInnerSteady kf kb ξ` satisfies Section 4's
`IsWavefrontInnerSol` predicate when `γ = kf + kb`, `kf > 0`, `kb > 0`. -/
theorem isWavefrontInnerSol_atheroInnerSteady {kf kb γ : ℝ}
    (hkf : 0 < kf) (hkb : 0 < kb) (hγ : γ = kf + kb) :
    IsWavefrontInnerSol (fun s _ ↦ atheroKPlus kf s) (fun s _ ↦ atheroKMinus kb s)
      (fun _ _ ↦ γ) (fun _ ↦ atheroStagnation kf kb) univ univ
      (fun ξ _ ↦ atheroInnerSteady kf kb ξ) := by
  obtain ⟨hsmooth, hode, _, _⟩ := atheroInnerSteady_solves_ode hkf hkb hγ
  have hcd2 : ContDiff ℝ 2 (atheroInnerSteady kf kb) := hsmooth.of_le (by simp)
  have hd1 : Differentiable ℝ (atheroInnerSteady kf kb) := hcd2.differentiable (by decide)
  have hd2 : Differentiable ℝ (deriv (atheroInnerSteady kf kb)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hcd2).2.2.differentiable one_ne_zero
  rw [isWavefrontInnerSol_athero_stagnation_iff]
  intro ξ _ t _
  refine ⟨differentiableAt_const _, hd1 ξ, hd2 ξ, ?_⟩
  rw [deriv_const]
  linear_combination -(hode ξ)

/-- Stationary inner profile `(ξ, t) ↦ atheroInnerSteady kf kb ξ` viewed via Section 4's
`IsCharacteristicInnerSol` predicate in region IN4 around `s_c = kf / (kf + kb)`. -/
theorem isCharacteristicInnerSol_atheroInnerSteady {kf kb γ : ℝ}
    (hkf : 0 < kf) (hkb : 0 < kb) (hγ : γ = kf + kb) :
    IsCharacteristicInnerSol (fun s _ ↦ atheroKPlus kf s) (fun s _ ↦ atheroKMinus kb s)
      (fun _ _ ↦ γ) (fun _ ↦ atheroStagnation kf kb) univ univ
      (fun ξ _ ↦ atheroInnerSteady kf kb ξ) :=
  isWavefrontInnerSol_atheroInnerSteady hkf hkb hγ

/-- Composite steady-state continuum distribution
`u^*(s) = (1 / (4 * kf)) * erfc ((s - c) * (1 + kb / kf) * sqrt ((N / 2) * (kf / kb)))`. -/
def atheroCompositeSteady (kf kb : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  (1 / (4 * kf)) * TauCeti.Real.erfc
    ((s - atheroStagnation kf kb) * (1 + kb / kf) * Real.sqrt ((N : ℝ) / 2 * (kf / kb)))

/-- Definitional expansion of `atheroCompositeSteady`. -/
theorem atheroCompositeSteady_def (kf kb : ℝ) (N : ℕ) (s : ℝ) :
    atheroCompositeSteady kf kb N s = (1 / (4 * kf)) * TauCeti.Real.erfc
      ((s - atheroStagnation kf kb) * (1 + kb / kf) * Real.sqrt ((N : ℝ) / 2 * (kf / kb))) := by
  rfl

/-- Evaluation of `atheroCompositeSteady`. -/
@[simp, grind =]
theorem atheroCompositeSteady_apply (kf kb : ℝ) (N : ℕ) (s : ℝ) :
    atheroCompositeSteady kf kb N s = (1 / (4 * kf)) * TauCeti.Real.erfc
      ((s - atheroStagnation kf kb) * (1 + kb / kf) * Real.sqrt ((N : ℝ) / 2 * (kf / kb))) := by
  rfl

/-- Equivalence of `atheroInnerSteady` under inner rescaling with `atheroCompositeSteady`. -/
theorem atheroCompositeSteady_eq_inner {kf kb : ℝ} (hkf : 0 < kf) (hkb : 0 < kb)
    {N : ℕ} (hN : 1 ≤ N) (s : ℝ) :
    atheroInnerSteady kf kb ((s - atheroStagnation kf kb) / Real.sqrt (N : ℝ)⁻¹) =
      atheroCompositeSteady kf kb N s := by
  have hsum : 0 < kf + kb := add_pos hkf hkb
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [atheroInnerSteady_apply, atheroCompositeSteady_apply]; congr 2
  have hinner : (kf + kb) /
      (kf * (1 - atheroStagnation kf kb) + kb * atheroStagnation kf kb) =
      (kf + kb) ^ 2 / (2 * kf * kb) := by
    simp only [atheroStagnation_apply]; field_simp [hkf.ne', hkb.ne', hsum.ne']; ring
  rw [hinner, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hsum.le, Real.sqrt_inv, div_inv_eq_mul]
  have h2 : Real.sqrt (kf / (2 * kb)) * Real.sqrt (2 * kf * kb) = kf := by
    rw [← Real.sqrt_mul (by positivity),
      show (kf / (2 * kb)) * (2 * kf * kb) = kf ^ 2 by field_simp [hkb.ne'], Real.sqrt_sq hkf.le]
  have hsqrt_ne : Real.sqrt (2 * kf * kb) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hcoeff : (kf + kb) / Real.sqrt (2 * kf * kb) =
      (1 + kb / kf) * Real.sqrt (kf / (2 * kb)) := by
    rw [eq_comm, ← mul_left_inj' hsqrt_ne, mul_assoc, h2, div_mul_cancel₀ _ hsqrt_ne]
    field_simp [hkf.ne']
  rw [hcoeff, show (N : ℝ) / 2 * (kf / kb) = (N : ℝ) * (kf / (2 * kb)) by ring,
    Real.sqrt_mul hN_pos.le]; ring

end InnerSteadyAndComposite

end

end Papers.arxiv_2603_15217
