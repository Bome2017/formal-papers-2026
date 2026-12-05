module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Borsotti, "The entry-exit function
   and nilpotent corrections in multidimensional slow-fast systems", arXiv:2610.15670,
   https://arxiv.org/abs/2610.15670. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Normed.Algebra.NilpotentExponential

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Core definitions, nilpotent expansion, and slow-fast ODE bridge

This module sets up the core definitions and structural lemmas for the entry-exit analysis of
multidimensional slow-fast systems with a nilpotent fast linearization, formalized in Lean with
standard axioms.

## Main declarations

* `phiInt`, `psiInt`: the spectral balance integral `Φ(y, ε; y₀)` and passage-time integral
  `Ψ(y, ε; y₀)`, with interval additivity, Fundamental Theorem of Calculus derivatives, strict
  monotonicity of `psiInt`, monotonicity and sign properties of `phiInt` around a general
  turning point `μ`, and existence-uniqueness of the zero-balance exit point `y_E`.
* `nilpotentOrder`: the nilpotent order `d = max {0 ≤ k < m | N^k x₀ ≠ 0}`, bounded below the
  nilpotency class `m ≤ n`, together with dimension-one collapse and existence of `d = 0` and
  `d > 0` initial conditions.
* `nilpotentExpAction`: the action of `exp(t • N)` on `EuclideanSpace ℝ (Fin n)`, its flow
  identity, derivative, nonvanishing, and finite polynomial expansions up to `nilpotencyClass N`
  and `nilpotentOrder N x₀`.
* `nilpotentFastProfile`, `IsSlowFastNilpotentODESol`,
  `isSlowFastNilpotentODESol_eq_nilpotentFastProfile`, `existsUnique_isSlowFastNilpotentODESol`:
  the slow-fast profile `x(y)` along `y(t)`, the ODE predicate, and the exact equivalence between
  slow-fast ODE solutions and the profile on `[0, T]`.
* `SingleNilpotentSystem`: canonical bundle of hypotheses for a single-branch nilpotent
  slow-fast entry-exit system.

## Source correspondence

Corresponds to Sections 1 and 2 of Jacopo Borsotti,
*The entry-exit function and nilpotent corrections in multidimensional slow-fast systems*,
`arXiv:2610.15670`:
* `IsSlowFastNilpotentODESol` models `\eqref{eq:system_nilpotent}`.
* `nilpotentFastProfile` models `\eqref{eq:x(y)}`.
* `phiInt` and `psiInt` model the definitions of `\Phi(y, \varepsilon; y_0)` and
  `\Psi(y, \varepsilon; y_0)` in Section 2.
* `nilpotentExpAction_eq_sum_nilpotencyClass` and `nilpotentExpAction_eq_sum_nilpotentOrder`
  model `\eqref{eq:expansion}`.
* `nilpotentOrder` models `\eqref{eq:d}`.
* `SingleNilpotentSystem` packages the standing hypotheses of Sections 1–2, while the general
  `μ` lemmas for `phiInt` also cover the turning points `μ_j` of Section 3.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2610_15670

/-! ## Spectral and passage-time integrals -/

section Integrals

/-- The spectral balance integral `∫ s in y₀..y, lam s ε / g s ε`. -/
noncomputable def phiInt (lam g : ℝ → ℝ → ℝ) (y₀ y ε : ℝ) : ℝ :=
  ∫ s in y₀..y, lam s ε / g s ε

/-- The slow passage-time integral `∫ s in y₀..y, (g s ε)⁻¹`. -/
noncomputable def psiInt (g : ℝ → ℝ → ℝ) (y₀ y ε : ℝ) : ℝ :=
  ∫ s in y₀..y, (g s ε)⁻¹

/-- Definitional unfolding of `phiInt`. -/
theorem phiInt_def (lam g : ℝ → ℝ → ℝ) (y₀ y ε : ℝ) :
    phiInt lam g y₀ y ε = ∫ s in y₀..y, lam s ε / g s ε := by
  rfl

/-- Definitional unfolding of `psiInt`. -/
theorem psiInt_def (g : ℝ → ℝ → ℝ) (y₀ y ε : ℝ) :
    psiInt g y₀ y ε = ∫ s in y₀..y, (g s ε)⁻¹ := by
  rfl

/-- The spectral integral over an empty interval `[y₀, y₀]` vanishes. -/
@[simp, grind =]
theorem phiInt_self (lam g : ℝ → ℝ → ℝ) (y₀ ε : ℝ) : phiInt lam g y₀ y₀ ε = 0 := by
  rw [phiInt_def, intervalIntegral.integral_same]

/-- The passage-time integral over an empty interval `[y₀, y₀]` vanishes. -/
@[simp, grind =]
theorem psiInt_self (g : ℝ → ℝ → ℝ) (y₀ ε : ℝ) : psiInt g y₀ y₀ ε = 0 := by
  rw [psiInt_def, intervalIntegral.integral_same]

private theorem intervalIntegrable_div_of_continuousOn {lam g : ℝ → ℝ → ℝ} {a b u v ε : ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hlam : ContinuousOn (fun s ↦ lam s ε) (Icc a b))
    (hg : ContinuousOn (fun s ↦ g s ε) (Icc a b)) (hg₀ : ∀ s ∈ Icc a b, g s ε ≠ 0) :
    IntervalIntegrable (fun s ↦ lam s ε / g s ε) volume u v :=
  ((hlam.div hg hg₀).mono (uIcc_subset_Icc hu hv)).intervalIntegrable

private theorem intervalIntegrable_inv_of_continuousOn {g : ℝ → ℝ → ℝ} {a b u v ε : ℝ}
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hg : ContinuousOn (fun s ↦ g s ε) (Icc a b))
    (hg₀ : ∀ s ∈ Icc a b, g s ε ≠ 0) :
    IntervalIntegrable (fun s ↦ (g s ε)⁻¹) volume u v :=
  ((hg.inv₀ hg₀).mono (uIcc_subset_Icc hu hv)).intervalIntegrable

/-- Interval additivity of `phiInt` on `[a, b]` where `lam (·, ε)` and `g (·, ε)` are continuous
and `g (·, ε)` is nonzero. -/
theorem phiInt_add {lam g : ℝ → ℝ → ℝ} {a b y₀ y₁ y₂ ε : ℝ} (hy₀ : y₀ ∈ Icc a b)
    (hy₁ : y₁ ∈ Icc a b) (hy₂ : y₂ ∈ Icc a b)
    (hlam : ContinuousOn (fun s ↦ lam s ε) (Icc a b))
    (hg : ContinuousOn (fun s ↦ g s ε) (Icc a b)) (hg₀ : ∀ s ∈ Icc a b, g s ε ≠ 0) :
    phiInt lam g y₀ y₁ ε + phiInt lam g y₁ y₂ ε = phiInt lam g y₀ y₂ ε := by
  simp only [phiInt_def]
  exact intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_div_of_continuousOn hy₀ hy₁ hlam hg hg₀)
    (intervalIntegrable_div_of_continuousOn hy₁ hy₂ hlam hg hg₀)

/-- Interval additivity of `psiInt` on `[a, b]` where `g (·, ε)` is continuous and nonzero. -/
theorem psiInt_add {g : ℝ → ℝ → ℝ} {a b y₀ y₁ y₂ ε : ℝ} (hy₀ : y₀ ∈ Icc a b)
    (hy₁ : y₁ ∈ Icc a b) (hy₂ : y₂ ∈ Icc a b)
    (hg : ContinuousOn (fun s ↦ g s ε) (Icc a b)) (hg₀ : ∀ s ∈ Icc a b, g s ε ≠ 0) :
    psiInt g y₀ y₁ ε + psiInt g y₁ y₂ ε = psiInt g y₀ y₂ ε := by
  simp only [psiInt_def]
  exact intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_of_continuousOn hy₀ hy₁ hg hg₀)
    (intervalIntegrable_inv_of_continuousOn hy₁ hy₂ hg hg₀)

/-- Derivative of `phiInt` with respect to the upper limit within `[a, b]`. -/
theorem hasDerivWithinAt_phiInt {lam g : ℝ → ℝ → ℝ} {a b y₀ y ε : ℝ} (hy₀ : y₀ ∈ Icc a b)
    (hy : y ∈ Icc a b) (hlam : ContinuousOn (fun s ↦ lam s ε) (Icc a b))
    (hg : ContinuousOn (fun s ↦ g s ε) (Icc a b)) (hg₀ : ∀ s ∈ Icc a b, g s ε ≠ 0) :
    HasDerivWithinAt (fun u ↦ phiInt lam g y₀ u ε) (lam y ε / g y ε) (Icc a b) y := by
  have hcont : ContinuousOn (fun s ↦ lam s ε / g s ε) (Icc a b) := hlam.div hg hg₀
  have hmeas : StronglyMeasurableAtFilter (fun s ↦ lam s ε / g s ε) (𝓝[Icc a b] y) :=
    hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc y
  have : Fact (y ∈ Icc a b) := ⟨hy⟩
  simpa only [phiInt_def] using intervalIntegral.integral_hasDerivWithinAt_right
    (intervalIntegrable_div_of_continuousOn hy₀ hy hlam hg hg₀) hmeas (hcont y hy)

/-- Derivative of `phiInt` with respect to the upper limit at an interior point of `[a, b]`. -/
theorem hasDerivAt_phiInt {lam g : ℝ → ℝ → ℝ} {a b y₀ y ε : ℝ} (hy₀ : y₀ ∈ Icc a b)
    (hy : y ∈ Ioo a b) (hlam : ContinuousOn (fun s ↦ lam s ε) (Icc a b))
    (hg : ContinuousOn (fun s ↦ g s ε) (Icc a b)) (hg₀ : ∀ s ∈ Icc a b, g s ε ≠ 0) :
    HasDerivAt (fun u ↦ phiInt lam g y₀ u ε) (lam y ε / g y ε) y :=
  (hasDerivWithinAt_phiInt hy₀ (Ioo_subset_Icc_self hy) hlam hg hg₀).hasDerivAt
    (Icc_mem_nhds hy.1 hy.2)

/-- Derivative of `psiInt` with respect to the upper limit within `[a, b]`. -/
theorem hasDerivWithinAt_psiInt {g : ℝ → ℝ → ℝ} {a b y₀ y ε : ℝ} (hy₀ : y₀ ∈ Icc a b)
    (hy : y ∈ Icc a b) (hg : ContinuousOn (fun s ↦ g s ε) (Icc a b))
    (hg₀ : ∀ s ∈ Icc a b, g s ε ≠ 0) :
    HasDerivWithinAt (fun u ↦ psiInt g y₀ u ε) (g y ε)⁻¹ (Icc a b) y := by
  have hcont : ContinuousOn (fun s ↦ (g s ε)⁻¹) (Icc a b) := hg.inv₀ hg₀
  have hmeas : StronglyMeasurableAtFilter (fun s ↦ (g s ε)⁻¹) (𝓝[Icc a b] y) :=
    hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc y
  have : Fact (y ∈ Icc a b) := ⟨hy⟩
  simpa only [psiInt_def] using intervalIntegral.integral_hasDerivWithinAt_right
    (intervalIntegrable_inv_of_continuousOn hy₀ hy hg hg₀) hmeas (hcont y hy)

/-- Derivative of `psiInt` with respect to the upper limit at an interior point of `[a, b]`. -/
theorem hasDerivAt_psiInt {g : ℝ → ℝ → ℝ} {a b y₀ y ε : ℝ} (hy₀ : y₀ ∈ Icc a b)
    (hy : y ∈ Ioo a b) (hg : ContinuousOn (fun s ↦ g s ε) (Icc a b))
    (hg₀ : ∀ s ∈ Icc a b, g s ε ≠ 0) :
    HasDerivAt (fun u ↦ psiInt g y₀ u ε) (g y ε)⁻¹ y :=
  (hasDerivWithinAt_psiInt hy₀ (Ioo_subset_Icc_self hy) hg hg₀).hasDerivAt
    (Icc_mem_nhds hy.1 hy.2)

/-- When `g (·, ε)` is continuous and strictly positive on `[y₀, Y]`, `psiInt g y₀ · ε` is
strictly increasing on `[y₀, Y]`. -/
theorem psiInt_strictMonoOn {g : ℝ → ℝ → ℝ} {y₀ Y ε : ℝ}
    (hg : ContinuousOn (fun s ↦ g s ε) (Icc y₀ Y))
    (hg_pos : ∀ s ∈ Icc y₀ Y, 0 < g s ε) :
    StrictMonoOn (fun y ↦ psiInt g y₀ y ε) (Icc y₀ Y) := by
  by_cases hy₀Y : y₀ ≤ Y
  · have hg₀ : ∀ s ∈ Icc y₀ Y, g s ε ≠ 0 := fun s hs ↦ (hg_pos s hs).ne'
    have hy₀_mem : y₀ ∈ Icc y₀ Y := left_mem_Icc.mpr hy₀Y
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc y₀ Y)
      (fun y hy ↦ (hasDerivWithinAt_psiInt hy₀_mem hy hg hg₀).continuousWithinAt)
      (fun y hy ↦ ?_) (fun y hy ↦ inv_pos.mpr (hg_pos y (interior_subset hy)))
    rw [interior_Icc] at hy
    exact (hasDerivAt_psiInt hy₀_mem hy hg hg₀).hasDerivWithinAt
  · intro x hx
    exact False.elim (hy₀Y (hx.1.trans hx.2))

/-- When `g (·, ε)` is continuous and strictly positive on `[y₀, Y]`, `psiInt g y₀ y ε` is
strictly positive on `(y₀, Y]`. -/
theorem psiInt_pos {g : ℝ → ℝ → ℝ} {y₀ Y ε : ℝ}
    (hg : ContinuousOn (fun s ↦ g s ε) (Icc y₀ Y))
    (hg_pos : ∀ s ∈ Icc y₀ Y, 0 < g s ε) {y : ℝ} (hy : y ∈ Ioc y₀ Y) :
    0 < psiInt g y₀ y ε := by
  have hmono := psiInt_strictMonoOn hg hg_pos
  have hy₀Y : y₀ ≤ Y := hy.1.le.trans hy.2
  simpa only [psiInt_self] using
    hmono (left_mem_Icc.mpr hy₀Y) (Ioc_subset_Icc_self hy) hy.1

/-- When `g (·, ε)` is continuous and strictly positive on `[y₀, Y]`, `psiInt g y₀ y ε` is
nonnegative on `[y₀, Y]`. -/
theorem psiInt_nonneg {g : ℝ → ℝ → ℝ} {y₀ Y ε : ℝ}
    (hg : ContinuousOn (fun s ↦ g s ε) (Icc y₀ Y))
    (hg_pos : ∀ s ∈ Icc y₀ Y, 0 < g s ε) {y : ℝ} (hy : y ∈ Icc y₀ Y) :
    0 ≤ psiInt g y₀ y ε := by
  rcases eq_or_lt_of_le hy.1 with rfl | hy'
  · simp
  · exact (psiInt_pos hg hg_pos ⟨hy', hy.2⟩).le

private theorem neg_of_sign_eq_sign_sub {lam μ s : ℝ}
    (hsign : Real.sign lam = Real.sign (s - μ)) (hs : s < μ) : lam < 0 := by
  have h1 : Real.sign lam = -1 := hsign.trans (Real.sign_of_neg (sub_neg.mpr hs))
  rcases lt_trichotomy lam 0 with h | rfl | h
  · exact h
  · rw [Real.sign_zero] at h1
    exact absurd h1 (by norm_num)
  · rw [Real.sign_of_pos h] at h1
    exact absurd h1 (by norm_num)

private theorem pos_of_sign_eq_sign_sub {lam μ s : ℝ}
    (hsign : Real.sign lam = Real.sign (s - μ)) (hs : μ < s) : 0 < lam := by
  have h1 : Real.sign lam = 1 := hsign.trans (Real.sign_of_pos (sub_pos.mpr hs))
  rcases lt_trichotomy lam 0 with h | rfl | h
  · rw [Real.sign_of_neg h] at h1
    exact absurd h1 (by norm_num)
  · rw [Real.sign_zero] at h1
    exact absurd h1 (by norm_num)
  · exact h

/-- When `lam (·, 0)` has the same sign as `· - μ` on `[y₀, Y]` and `g (·, 0) > 0`, `phiInt`
at `ε = 0` is strictly antitone on `[y₀, min μ Y]` (in particular when `y₀ < μ`). -/
theorem phiInt_strictAntiOn_of_sign {lam g : ℝ → ℝ → ℝ} {y₀ μ Y : ℝ}
    (hlam : ContinuousOn (fun s ↦ lam s 0) (Icc y₀ Y))
    (hg : ContinuousOn (fun s ↦ g s 0) (Icc y₀ Y))
    (hg_pos : ∀ s ∈ Icc y₀ Y, 0 < g s 0)
    (hsign : ∀ s ∈ Icc y₀ Y, Real.sign (lam s 0) = Real.sign (s - μ)) :
    StrictAntiOn (fun y ↦ phiInt lam g y₀ y 0) (Icc y₀ (min μ Y)) := by
  by_cases hy₀Y : y₀ ≤ Y
  · have hg₀ : ∀ s ∈ Icc y₀ Y, g s 0 ≠ 0 := fun s hs ↦ (hg_pos s hs).ne'
    have hsub : Icc y₀ (min μ Y) ⊆ Icc y₀ Y := Icc_subset_Icc_right (min_le_right μ Y)
    have hy₀_mem : y₀ ∈ Icc y₀ Y := left_mem_Icc.mpr hy₀Y
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc y₀ (min μ Y))
      (f' := fun s ↦ lam s 0 / g s 0)
      (fun y hy ↦ (hasDerivWithinAt_phiInt hy₀_mem (hsub hy) hlam hg hg₀).continuousWithinAt.mono
        hsub)
      (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · rw [interior_Icc] at hy
      exact (hasDerivAt_phiInt hy₀_mem (Ioo_subset_Ioo_right (min_le_right μ Y) hy)
        hlam hg hg₀).hasDerivWithinAt
    · rw [interior_Icc] at hy
      have hy_mem : y ∈ Icc y₀ Y := hsub (Ioo_subset_Icc_self hy)
      have hyμ : y < μ := hy.2.trans_le (min_le_left μ Y)
      exact div_neg_of_neg_of_pos (neg_of_sign_eq_sign_sub (hsign y hy_mem) hyμ)
        (hg_pos y hy_mem)
  · intro x hx
    exact False.elim (hy₀Y (hx.1.trans (hx.2.trans (min_le_right μ Y))))

/-- Under the sign hypothesis around `μ`, `phiInt` at `ε = 0` is strictly negative on
`(y₀, min μ Y]`. -/
theorem phiInt_neg_of_sign {lam g : ℝ → ℝ → ℝ} {y₀ μ Y : ℝ}
    (hlam : ContinuousOn (fun s ↦ lam s 0) (Icc y₀ Y))
    (hg : ContinuousOn (fun s ↦ g s 0) (Icc y₀ Y))
    (hg_pos : ∀ s ∈ Icc y₀ Y, 0 < g s 0)
    (hsign : ∀ s ∈ Icc y₀ Y, Real.sign (lam s 0) = Real.sign (s - μ))
    {y : ℝ} (hy : y ∈ Ioc y₀ (min μ Y)) :
    phiInt lam g y₀ y 0 < 0 := by
  have hanti := phiInt_strictAntiOn_of_sign hlam hg hg_pos hsign
  have hy₀m : y₀ ≤ min μ Y := hy.1.le.trans hy.2
  simpa only [phiInt_self] using
    hanti (left_mem_Icc.mpr hy₀m) (Ioc_subset_Icc_self hy) hy.1

/-- Under the sign hypothesis around `μ`, `phiInt` at `ε = 0` is strictly increasing on
`[μ, Y]`. -/
theorem phiInt_strictMonoOn_of_sign {lam g : ℝ → ℝ → ℝ} {y₀ μ Y : ℝ} (hy₀μ : y₀ < μ)
    (hlam : ContinuousOn (fun s ↦ lam s 0) (Icc y₀ Y))
    (hg : ContinuousOn (fun s ↦ g s 0) (Icc y₀ Y))
    (hg_pos : ∀ s ∈ Icc y₀ Y, 0 < g s 0)
    (hsign : ∀ s ∈ Icc y₀ Y, Real.sign (lam s 0) = Real.sign (s - μ)) :
    StrictMonoOn (fun y ↦ phiInt lam g y₀ y 0) (Icc μ Y) := by
  by_cases hμY : μ ≤ Y
  · have hg₀ : ∀ s ∈ Icc y₀ Y, g s 0 ≠ 0 := fun s hs ↦ (hg_pos s hs).ne'
    have hsub : Icc μ Y ⊆ Icc y₀ Y := Icc_subset_Icc_left hy₀μ.le
    have hy₀_mem : y₀ ∈ Icc y₀ Y := left_mem_Icc.mpr (hy₀μ.le.trans hμY)
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc μ Y)
      (f' := fun s ↦ lam s 0 / g s 0)
      (fun y hy ↦ (hasDerivWithinAt_phiInt hy₀_mem (hsub hy) hlam hg hg₀).continuousWithinAt.mono
        hsub)
      (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · rw [interior_Icc] at hy
      exact (hasDerivAt_phiInt hy₀_mem (Ioo_subset_Ioo_left hy₀μ.le hy)
        hlam hg hg₀).hasDerivWithinAt
    · rw [interior_Icc] at hy
      have hy_mem : y ∈ Icc y₀ Y := hsub (Ioo_subset_Icc_self hy)
      exact div_pos (pos_of_sign_eq_sign_sub (hsign y hy_mem) hy.1) (hg_pos y hy_mem)
  · intro x hx
    exact False.elim (hμY (hx.1.trans hx.2))

/-- Any root `y_E ∈ (y₀, Y)` of `phiInt lam g y₀ · 0 = 0` must lie in `(μ, Y)` and satisfy
`0 < lam y_E 0`. -/
theorem phiInt_eq_zero_mem_Ioo_of_sign {lam g : ℝ → ℝ → ℝ} {y₀ μ Y y_E : ℝ}
    (hlam : ContinuousOn (fun s ↦ lam s 0) (Icc y₀ Y))
    (hg : ContinuousOn (fun s ↦ g s 0) (Icc y₀ Y))
    (hg_pos : ∀ s ∈ Icc y₀ Y, 0 < g s 0)
    (hsign : ∀ s ∈ Icc y₀ Y, Real.sign (lam s 0) = Real.sign (s - μ))
    (hy_E : y_E ∈ Ioo y₀ Y) (hzero : phiInt lam g y₀ y_E 0 = 0) :
    y_E ∈ Ioo μ Y ∧ 0 < lam y_E 0 := by
  have hgt : μ < y_E := by
    by_contra hle
    rw [not_lt] at hle
    have hmem : y_E ∈ Ioc y₀ (min μ Y) := ⟨hy_E.1, le_min hle hy_E.2.le⟩
    exact (phiInt_neg_of_sign hlam hg hg_pos hsign hmem).ne hzero
  refine ⟨⟨hgt, hy_E.2⟩, pos_of_sign_eq_sign_sub (hsign y_E (Ioo_subset_Icc_self hy_E)) hgt⟩

/-- If `y₀ < μ < Y`, `lam (·, 0)` matches `sign (· - μ)` on `[y₀, Y]`, `g (·, 0) > 0`, and
`phiInt lam g y₀ Y 0 > 0`, then there exists a unique exit point `y_E ∈ (y₀, Y)` with
`phiInt lam g y₀ y_E 0 = 0` (and in fact `y_E ∈ (μ, Y)`). -/
theorem existsUnique_phiInt_eq_zero_of_sign {lam g : ℝ → ℝ → ℝ} {y₀ μ Y : ℝ}
    (hy₀μ : y₀ < μ) (hμY : μ < Y)
    (hlam : ContinuousOn (fun s ↦ lam s 0) (Icc y₀ Y))
    (hg : ContinuousOn (fun s ↦ g s 0) (Icc y₀ Y))
    (hg_pos : ∀ s ∈ Icc y₀ Y, 0 < g s 0)
    (hsign : ∀ s ∈ Icc y₀ Y, Real.sign (lam s 0) = Real.sign (s - μ))
    (hY : 0 < phiInt lam g y₀ Y 0) :
    ∃! y_E, y_E ∈ Ioo y₀ Y ∧ phiInt lam g y₀ y_E 0 = 0 := by
  have hg₀ : ∀ s ∈ Icc y₀ Y, g s 0 ≠ 0 := fun s hs ↦ (hg_pos s hs).ne'
  have hy₀_mem : y₀ ∈ Icc y₀ Y := left_mem_Icc.mpr (hy₀μ.le.trans hμY.le)
  have hcont : ContinuousOn (fun y ↦ phiInt lam g y₀ y 0) (Icc μ Y) :=
    (fun y hy ↦ (hasDerivWithinAt_phiInt hy₀_mem (Icc_subset_Icc_left hy₀μ.le hy)
      hlam hg hg₀).continuousWithinAt.mono (Icc_subset_Icc_left hy₀μ.le))
  have hμ_neg : phiInt lam g y₀ μ 0 < 0 :=
    phiInt_neg_of_sign hlam hg hg_pos hsign ⟨hy₀μ, le_min le_rfl hμY.le⟩
  have h0_mem : (0 : ℝ) ∈ Icc (phiInt lam g y₀ μ 0) (phiInt lam g y₀ Y 0) :=
    ⟨hμ_neg.le, hY.le⟩
  obtain ⟨y_E, hy_E_mem, hy_E_eq⟩ := intermediate_value_Icc hμY.le hcont h0_mem
  have hy_E_ne_μ : y_E ≠ μ := fun h ↦ by subst h; exact hμ_neg.ne hy_E_eq
  have hy_E_ne_Y : y_E ≠ Y := fun h ↦ by subst h; exact hY.ne.symm hy_E_eq
  have hy_E_Ioo : y_E ∈ Ioo y₀ Y :=
    ⟨hy₀μ.trans_le hy_E_mem.1, lt_of_le_of_ne hy_E_mem.2 hy_E_ne_Y⟩
  refine ⟨y_E, ⟨hy_E_Ioo, hy_E_eq⟩, ?_⟩
  rintro y' ⟨hy'_Ioo, hy'_eq⟩
  have hmono := phiInt_strictMonoOn_of_sign hy₀μ hlam hg hg_pos hsign
  have hy'_gt := (phiInt_eq_zero_mem_Ioo_of_sign hlam hg hg_pos hsign hy'_Ioo hy'_eq).1
  exact hmono.injOn ⟨hy'_gt.1.le, hy'_gt.2.le⟩ hy_E_mem (hy'_eq.trans hy_E_eq.symm)

end Integrals

/-! ## Nilpotent order and polynomial expansion of `exp (t • N)` -/

section Nilpotent

/-- The nilpotent order `d(N, x₀) = max {0 ≤ k < m | N^k x₀ ≠ 0}` of a vector `x₀` with
respect to a matrix `N` of nilpotency class `m`. -/
noncomputable def nilpotentOrder {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ :=
  (Finset.range (nilpotencyClass N)).sup fun k ↦
    if Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀ ≠ 0 then k else 0

/-- Definitional unfolding of `nilpotentOrder`. -/
theorem nilpotentOrder_def {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    nilpotentOrder N x₀ = (Finset.range (nilpotencyClass N)).sup fun k ↦
      if Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀ ≠ 0 then k else 0 := by
  rfl

private theorem pos_dim_of_ne_zero {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ≠ 0) :
    0 < n := by
  by_contra h
  have hn : n = 0 := Nat.eq_zero_of_not_pos h
  subst hn
  exact hx₀ (Subsingleton.elim _ _)

/-- For a nilpotent matrix `N` and nonzero `x₀`, `nilpotentOrder N x₀ < nilpotencyClass N`. -/
theorem nilpotentOrder_lt_nilpotencyClass {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hN : IsNilpotent N) (hx₀ : x₀ ≠ 0) :
    nilpotentOrder N x₀ < nilpotencyClass N := by
  have hpos_dim : 0 < n := pos_dim_of_ne_zero hx₀
  have : NeZero n := ⟨hpos_dim.ne'⟩
  have hm : 0 < nilpotencyClass N := pos_nilpotencyClass_iff.mpr hN
  rw [nilpotentOrder_def, Finset.sup_lt_iff hm]
  intro k hk
  split_ifs
  · exact Finset.mem_range.mp hk
  · exact hm

/-- For nonzero `x₀`, `N ^ (nilpotentOrder N x₀)` does not annihilate `x₀`. -/
theorem pow_toEuclideanCLM_nilpotentOrder_ne_zero {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ≠ 0) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ nilpotentOrder N x₀) x₀ ≠ 0 := by
  by_cases hd : nilpotentOrder N x₀ = 0
  · simpa [hd] using hx₀
  · have hne : (Finset.range (nilpotencyClass N)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [nilpotentOrder_def, hempty, Finset.sup_empty, bot_eq_zero] at hd
      exact hd rfl
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup _ hne
      (fun k ↦ if Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀ ≠ 0 then k else 0)
    rw [← nilpotentOrder_def] at hk
    split_ifs at hk with h
    · rwa [hk]
    · exact absurd hk hd

/-- Every power of a nilpotent matrix strictly above `nilpotentOrder N x₀` annihilates `x₀`. -/
theorem pow_toEuclideanCLM_eq_zero_of_lt {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hN : IsNilpotent N) {k : ℕ}
    (hk : nilpotentOrder N x₀ < k) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀ = 0 := by
  by_cases hk_lt : k < nilpotencyClass N
  · by_contra hne
    have hle : k ≤ nilpotentOrder N x₀ := by
      have hk_mem : k ∈ Finset.range (nilpotencyClass N) := Finset.mem_range.mpr hk_lt
      have hsup := Finset.le_sup (f := fun j ↦
        if Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ j) x₀ ≠ 0 then j else 0) hk_mem
      rw [ite_eq_left hne] at hsup
      exact hsup
    exact (not_le_of_gt hk) hle
  · have hpow : N ^ k = 0 := pow_eq_zero_of_le (not_lt.mp hk_lt) (pow_nilpotencyClass hN)
    simp [hpow]

/-- `nilpotentOrder N x₀` equals the supremum of `{k < nilpotencyClass N | N^k x₀ ≠ 0}`. -/
theorem nilpotentOrder_eq_sSup {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    nilpotentOrder N x₀ =
      sSup {k : ℕ | k < nilpotencyClass N ∧ Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀ ≠ 0} := by
  let S : Set ℕ := {k : ℕ | k < nilpotencyClass N ∧ Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀ ≠ 0}
  have hbdd : BddAbove S := ⟨nilpotencyClass N, fun k hk ↦ hk.1.le⟩
  change nilpotentOrder N x₀ = sSup S
  by_cases hS : S.Nonempty
  · apply le_antisymm
    · rw [nilpotentOrder_def]
      refine Finset.sup_le fun k hk ↦ ?_
      split_ifs with hne
      · exact le_csSup hbdd ⟨Finset.mem_range.mp hk, hne⟩
      · exact Nat.zero_le _
    · have hs_mem : sSup S ∈ S := Nat.sSup_mem hS hbdd
      have hsup := Finset.le_sup (f := fun k ↦
        if Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀ ≠ 0 then k else 0)
        (Finset.mem_range.mpr hs_mem.1)
      rw [ite_eq_left hs_mem.2] at hsup
      exact hsup
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    rw [hS, csSup_empty, bot_eq_zero, nilpotentOrder_def]
    apply Nat.le_zero.mp
    refine Finset.sup_le fun k hk ↦ ?_
    split_ifs with hne
    · have hkS : k ∈ S := ⟨Finset.mem_range.mp hk, hne⟩
      rw [hS] at hkS
      exact False.elim (Set.notMem_empty k hkS)
    · exact le_rfl

/-- A nilpotent `n × n` real matrix satisfies `N ^ n = 0`, so `nilpotencyClass N ≤ n`. -/
theorem nilpotencyClass_le_dim {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : IsNilpotent N) :
    nilpotencyClass N ≤ n := by
  have hchar_nil : IsNilpotent (N.charpoly - Polynomial.X ^ Fintype.card (Fin n)) :=
    Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hN
  have hchar : N.charpoly = Polynomial.X ^ n := by
    simpa [Fintype.card_fin, sub_eq_zero] using IsNilpotent.eq_zero hchar_nil
  have hpow : N ^ n = 0 := by
    simpa only [hchar, map_pow, Polynomial.aeval_X] using Matrix.aeval_self_charpoly N
  exact TauCeti.nilpotencyClass_le_of_pow_eq_zero hpow

/-- Every nilpotent `1 × 1` real matrix is zero. -/
theorem eq_zero_of_isNilpotent_fin_one {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hn : n = 1) (hN : IsNilpotent N) : N = 0 := by
  subst hn
  have hle : nilpotencyClass N ≤ 1 := nilpotencyClass_le_dim hN
  have hpos : 0 < nilpotencyClass N := pos_nilpotencyClass_iff.mpr hN
  exact eq_zero_of_nilpotencyClass_eq_one (le_antisymm hle hpos)

/-- Every nilpotent `1 × 1` real matrix has nilpotency class `1`. -/
theorem nilpotencyClass_eq_one_of_fin_one {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hn : n = 1) (hN : IsNilpotent N) : nilpotencyClass N = 1 := by
  subst hn
  have hle : nilpotencyClass N ≤ 1 := nilpotencyClass_le_dim hN
  have hpos : 0 < nilpotencyClass N := pos_nilpotencyClass_iff.mpr hN
  exact le_antisymm hle hpos

/-- Every nilpotent `1 × 1` real matrix gives nilpotent order `0` on every vector. -/
theorem nilpotentOrder_eq_zero_of_fin_one {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hn : n = 1) (hN : IsNilpotent N) (x₀ : EuclideanSpace ℝ (Fin n)) :
    nilpotentOrder N x₀ = 0 := by
  have hm : nilpotencyClass N = 1 := nilpotencyClass_eq_one_of_fin_one hn hN
  simp [nilpotentOrder_def, hm]

/-- In positive dimension, every nilpotent matrix admits a nonzero vector `x₀` in `ker N`, hence
with `nilpotentOrder N x₀ = 0`. -/
theorem exists_nilpotentOrder_eq_zero_of_isNilpotent {n : ℕ} (hn : 0 < n)
    {N : Matrix (Fin n) (Fin n) ℝ} (hN : IsNilpotent N) :
    ∃ x₀ : EuclideanSpace ℝ (Fin n), x₀ ≠ 0 ∧ nilpotentOrder N x₀ = 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  let m := nilpotencyClass N
  have hm : 0 < m := pos_nilpotencyClass_iff.mpr hN
  have hpred : N ^ (m - 1) ≠ 0 := pow_pred_nilpotencyClass hN
  have hclm_ne : Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ (m - 1)) ≠ 0 := by
    intro heq
    apply hpred
    exact (EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)))
      (heq.trans (map_zero _).symm)
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin n),
      Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ (m - 1)) v ≠ 0 := by
    by_contra h
    push Not at h
    exact hclm_ne (ContinuousLinearMap.ext h)
  let x₀ := Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ (m - 1)) v
  refine ⟨x₀, hv, ?_⟩
  rw [nilpotentOrder_def]
  apply Nat.le_zero.mp
  refine Finset.sup_le fun k _ ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  · have hzero : Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀ = 0 := by
      have hmul : N ^ k * N ^ (m - 1) = 0 := by
        rw [← pow_add]
        exact pow_eq_zero_of_le (by omega) (pow_nilpotencyClass hN)
      have hcomp : Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ (m - 1)) v) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k * N ^ (m - 1)) v := by
        rw [map_mul, mul_apply_eq_comp]
      change Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ (m - 1)) v) = 0
      rw [hcomp, hmul, map_zero, zero_apply]
    rw [ite_eq_right (not_not.mpr hzero)]

/-- Every nonzero nilpotent matrix admits a nonzero vector `x₀` with `0 < nilpotentOrder N x₀`. -/
theorem exists_nilpotentOrder_pos_of_ne_zero {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : IsNilpotent N) (hN_ne : N ≠ 0) :
    ∃ x₀ : EuclideanSpace ℝ (Fin n), x₀ ≠ 0 ∧ 0 < nilpotentOrder N x₀ := by
  have hpos_dim : 0 < n := by
    by_contra h
    have hn : n = 0 := Nat.eq_zero_of_not_pos h
    subst hn
    exact hN_ne (Subsingleton.elim _ _)
  have : NeZero n := ⟨hpos_dim.ne'⟩
  have hclm_ne : Matrix.toEuclideanCLM (𝕜 := ℝ) N ≠ 0 := by
    intro heq
    apply hN_ne
    exact (EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)))
      (heq.trans (map_zero _).symm)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : EuclideanSpace ℝ (Fin n),
      Matrix.toEuclideanCLM (𝕜 := ℝ) N x₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hclm_ne (ContinuousLinearMap.ext h)
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    apply hx₀
    simp [h0]
  have hm_pos : 0 < nilpotencyClass N := pos_nilpotencyClass_iff.mpr hN
  have hm_ne_one : nilpotencyClass N ≠ 1 := by
    intro h1
    exact hN_ne (eq_zero_of_nilpotencyClass_eq_one h1)
  have hm_gt_one : 1 < nilpotencyClass N := by omega
  refine ⟨x₀, hx₀_ne, ?_⟩
  have hmem : (1 : ℕ) ∈ Finset.range (nilpotencyClass N) := Finset.mem_range.mpr hm_gt_one
  have hle := Finset.le_sup (f := fun k ↦
    if Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀ ≠ 0 then k else 0) hmem
  rw [pow_one, ite_eq_left hx₀] at hle
  exact hle

/-- The action of the matrix exponential `exp (t • N)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def nilpotentExpAction {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • N)) x₀

/-- Definitional unfolding of `nilpotentExpAction`. -/
theorem nilpotentExpAction_def {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    nilpotentExpAction N t x₀ = Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • N)) x₀ := by
  rfl

/-- At `t = 0`, `nilpotentExpAction` acts as the identity. -/
@[simp, grind =]
theorem nilpotentExpAction_zero {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    nilpotentExpAction N 0 x₀ = x₀ := by
  simp [nilpotentExpAction_def, NormedSpace.exp_zero]

/-- One-parameter flow property of `nilpotentExpAction`. -/
theorem nilpotentExpAction_add {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) (t s : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    nilpotentExpAction N (t + s) x₀ = nilpotentExpAction N t (nilpotentExpAction N s x₀) := by
  simp only [nilpotentExpAction_def, add_smul]
  have hcomm : Commute (t • N) (s • N) := ((Commute.refl N).smul_left t).smul_right s
  rw [Matrix.exp_add_of_commute (t • N) (s • N) hcomm, map_mul, mul_apply_eq_comp]

private theorem ratCast_smul_matrix {n : ℕ} (q : ℚ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (q : ℝ) • A = q • A := by
  simpa using (ratCast_smul_eq (E := Matrix (Fin n) (Fin n) ℝ) ℚ ℝ q A).symm

private theorem toEuclideanCLM_exp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp A) =
      NormedSpace.exp (Matrix.toEuclideanCLM (𝕜 := ℝ) A) := by
  let E := EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)
  let Φ := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
  have hsum_clm : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ • (Φ A) ^ k)
      (NormedSpace.exp (Φ A)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := E) (Φ A)
  have hsum_mat : HasSum (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • A ^ k)
      (Φ.symm (NormedSpace.exp (Φ A))) := by
    have h := hsum_clm.map Φ.symm.toAddMonoidHom Matrix.continuous_toEuclideanCLM_symm
    refine h.congr_fun fun k ↦ ?_
    symm
    change Φ.symm ((k.factorial : ℝ)⁻¹ • (Φ A) ^ k) = (k.factorial : ℚ)⁻¹ • A ^ k
    rw [map_smul, ← map_pow, StarAlgEquiv.symm_apply_apply,
      ← ratCast_smul_matrix (k.factorial : ℚ)⁻¹ (A ^ k)]
    simp
  have hexp : NormedSpace.exp A = Φ.symm (NormedSpace.exp (Φ A)) := by
    rw [NormedSpace.exp_eq_tsum_rat (𝔸 := Matrix (Fin n) (Fin n) ℝ)]
    exact hsum_mat.tsum_eq
  rw [hexp, StarAlgEquiv.apply_symm_apply]

private theorem hasDerivAt_toEuclideanCLM_exp_smul_right {n : ℕ}
    (N : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (u • N)))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • N)) *
        Matrix.toEuclideanCLM (𝕜 := ℝ) N) t := by
  have h := _root_.hasDerivAt_exp_smul_const (Matrix.toEuclideanCLM (𝕜 := ℝ) N) t
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
  · simp [toEuclideanCLM_exp, map_smul]
  · simp [toEuclideanCLM_exp, map_smul]

private theorem hasDerivAt_toEuclideanCLM_exp_smul_left {n : ℕ}
    (N : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (u • N)))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) N *
        Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • N))) t := by
  have h := _root_.hasDerivAt_exp_smul_const' (Matrix.toEuclideanCLM (𝕜 := ℝ) N) t
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
  · simp [toEuclideanCLM_exp, map_smul]
  · simp [toEuclideanCLM_exp, map_smul]

/-- Derivative of `t ↦ nilpotentExpAction N t x₀`. -/
theorem hasDerivAt_nilpotentExpAction {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun u ↦ nilpotentExpAction N u x₀)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) N (nilpotentExpAction N t x₀)) t := by
  have h := (hasDerivAt_toEuclideanCLM_exp_smul_left N t).clm_apply (hasDerivAt_const t x₀)
  simpa [nilpotentExpAction_def, mul_apply_eq_comp] using h

/-- Finite polynomial expansion of `nilpotentExpAction N t x₀` truncated at `nilpotencyClass N`. -/
theorem nilpotentExpAction_eq_sum_nilpotencyClass {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : IsNilpotent N) (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    nilpotentExpAction N t x₀ = ∑ k ∈ Finset.range (nilpotencyClass N),
      (t ^ k / (k.factorial : ℝ)) • Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀ := by
  rw [nilpotentExpAction_def, IsNilpotent.normedSpace_exp_eq_exp (hN.smul t)]
  have hpow : (t • N) ^ nilpotencyClass N = 0 := by
    rw [smul_pow, pow_nilpotencyClass hN, smul_zero]
  rw [IsNilpotent.exp_eq_sum hpow, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_pow, ← ratCast_smul_matrix (k.factorial : ℚ)⁻¹ (t ^ k • N ^ k),
    map_smul, map_smul, smul_apply, smul_apply, smul_smul]
  congr 1
  simp [div_eq_mul_inv, mul_comm]

/-- Finite polynomial expansion of `nilpotentExpAction N t x₀` truncated at
`nilpotentOrder N x₀ + 1`. -/
theorem nilpotentExpAction_eq_sum_nilpotentOrder {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : IsNilpotent N) (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    nilpotentExpAction N t x₀ = ∑ k ∈ Finset.range (nilpotentOrder N x₀ + 1),
      (t ^ k / (k.factorial : ℝ)) • Matrix.toEuclideanCLM (𝕜 := ℝ) (N ^ k) x₀ := by
  rw [nilpotentExpAction_eq_sum_nilpotencyClass hN t x₀]
  by_cases hx₀ : x₀ = 0
  · simp [hx₀]
  · have hlt : nilpotentOrder N x₀ < nilpotencyClass N :=
      nilpotentOrder_lt_nilpotencyClass hN hx₀
    symm
    refine Finset.sum_subset (Finset.range_mono hlt) fun k _ hk_not ↦ ?_
    have hk_gt : nilpotentOrder N x₀ < k := by
      have hk_le : ¬ k < nilpotentOrder N x₀ + 1 := by
        simpa [Finset.mem_range] using hk_not
      omega
    rw [pow_toEuclideanCLM_eq_zero_of_lt hN hk_gt, smul_zero]

/-- `nilpotentExpAction N t x₀` is nonzero whenever `x₀ ≠ 0`. -/
theorem nilpotentExpAction_ne_zero {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ≠ 0) :
    nilpotentExpAction N t x₀ ≠ 0 := by
  intro h0
  have hback : nilpotentExpAction N (-t) (nilpotentExpAction N t x₀) = x₀ := by
    rw [← nilpotentExpAction_add, neg_add_cancel, nilpotentExpAction_zero]
  rw [h0, nilpotentExpAction_def, map_zero] at hback
  exact hx₀ hback.symm

end Nilpotent

/-! ## Slow-fast profile and ODE-profile equivalence -/

section ODEBridge

/-- The explicit slow-fast profile `x(y)` along `y` with initial value `x₀` at `y₀`. -/
noncomputable def nilpotentFastProfile {n : ℕ} (lam g : ℝ → ℝ → ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) (y₀ y ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  Real.exp (phiInt lam g y₀ y ε / ε) • nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀

/-- Definitional unfolding of `nilpotentFastProfile`. -/
theorem nilpotentFastProfile_def {n : ℕ} (lam g : ℝ → ℝ → ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) (y₀ y ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    nilpotentFastProfile lam g N y₀ y ε x₀ =
      Real.exp (phiInt lam g y₀ y ε / ε) • nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀ := by
  rfl

/-- At the initial coordinate `y = y₀`, the slow-fast profile returns `x₀`. -/
@[simp, grind =]
theorem nilpotentFastProfile_self {n : ℕ} (lam g : ℝ → ℝ → ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) (y₀ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    nilpotentFastProfile lam g N y₀ y₀ ε x₀ = x₀ := by
  simp [nilpotentFastProfile_def]

/-- The slow-fast profile is nonzero whenever `x₀ ≠ 0`. -/
theorem nilpotentFastProfile_ne_zero {n : ℕ} (lam g : ℝ → ℝ → ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) (y₀ y ε : ℝ) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ≠ 0) :
    nilpotentFastProfile lam g N y₀ y ε x₀ ≠ 0 :=
  smul_ne_zero (Real.exp_ne_zero _) (nilpotentExpAction_ne_zero N _ hx₀)

/-- Derivative of `y ↦ nilpotentFastProfile lam g N y₀ y ε x₀` within `[a, b]`. -/
theorem hasDerivWithinAt_nilpotentFastProfile {n : ℕ} (lam g : ℝ → ℝ → ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) {a b y₀ y ε : ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (hy₀ : y₀ ∈ Icc a b) (hy : y ∈ Icc a b)
    (hlam : ContinuousOn (fun s ↦ lam s ε) (Icc a b))
    (hg : ContinuousOn (fun s ↦ g s ε) (Icc a b)) (hg₀ : ∀ s ∈ Icc a b, g s ε ≠ 0) :
    HasDerivWithinAt (fun u ↦ nilpotentFastProfile lam g N y₀ u ε x₀)
      ((ε * g y ε)⁻¹ • (lam y ε • nilpotentFastProfile lam g N y₀ y ε x₀ +
        Matrix.toEuclideanCLM (𝕜 := ℝ) N (nilpotentFastProfile lam g N y₀ y ε x₀)))
      (Icc a b) y := by
  have hΦ : HasDerivWithinAt (fun u ↦ Real.exp (phiInt lam g y₀ u ε / ε))
      (Real.exp (phiInt lam g y₀ y ε / ε) * (lam y ε / g y ε / ε)) (Icc a b) y :=
    (Real.hasDerivAt_exp _).comp_hasDerivWithinAt y
      ((hasDerivWithinAt_phiInt hy₀ hy hlam hg hg₀).div_const ε)
  have hΨ : HasDerivWithinAt (fun u ↦ nilpotentExpAction N (psiInt g y₀ u ε / ε) x₀)
      (((g y ε)⁻¹ / ε) • Matrix.toEuclideanCLM (𝕜 := ℝ) N
        (nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀)) (Icc a b) y :=
    ((hasDerivAt_nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀).scomp_hasDerivWithinAt y
      ((hasDerivWithinAt_psiInt hy₀ hy hg hg₀).div_const ε) :
      HasDerivWithinAt ((fun u ↦ nilpotentExpAction N u x₀) ∘ fun u ↦ psiInt g y₀ u ε / ε)
        _ (Icc a b) y)
  have hsmul : HasDerivWithinAt (fun u ↦ nilpotentFastProfile lam g N y₀ u ε x₀)
      (Real.exp (phiInt lam g y₀ y ε / ε) • ((g y ε)⁻¹ / ε) •
          Matrix.toEuclideanCLM (𝕜 := ℝ) N (nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀) +
        (Real.exp (phiInt lam g y₀ y ε / ε) * (lam y ε / g y ε / ε)) •
          nilpotentExpAction N (psiInt g y₀ y ε / ε) x₀) (Icc a b) y :=
    hΦ.fun_smul hΨ
  refine hsmul.congr_deriv ?_
  simp only [nilpotentFastProfile_def, map_smul]
  by_cases hε : ε = 0
  · simp [hε]
  · have hg_ne : g y ε ≠ 0 := hg₀ y hy
    simp only [smul_smul, smul_add]
    rw [add_comm]
    congr 1
    · congr 1
      field_simp
    · congr 1
      field_simp

/-- Predicate expressing that `(x, y)` solves the multidimensional slow-fast ODE system on
`[0, T]` with initial condition `(x₀, y₀)`. -/
def IsSlowFastNilpotentODESol {n : ℕ} (lam g : ℝ → ℝ → ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (ε T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (y : ℝ → ℝ) : Prop :=
  0 ≤ T ∧ x 0 = x₀ ∧ y 0 = y₀ ∧
    ∀ t ∈ Icc 0 T,
      HasDerivWithinAt x (lam (y t) ε • x t + Matrix.toEuclideanCLM (𝕜 := ℝ) N (x t))
        (Icc 0 T) t ∧
      HasDerivWithinAt y (ε * g (y t) ε) (Icc 0 T) t

/-- Definitional unfolding of `IsSlowFastNilpotentODESol`. -/
theorem isSlowFastNilpotentODESol_def {n : ℕ} (lam g : ℝ → ℝ → ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (ε T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (y : ℝ → ℝ) :
    IsSlowFastNilpotentODESol lam g N ε T x₀ y₀ x y =
      (0 ≤ T ∧ x 0 = x₀ ∧ y 0 = y₀ ∧
        ∀ t ∈ Icc 0 T,
          HasDerivWithinAt x (lam (y t) ε • x t + Matrix.toEuclideanCLM (𝕜 := ℝ) N (x t))
            (Icc 0 T) t ∧
          HasDerivWithinAt y (ε * g (y t) ε) (Icc 0 T) t) := by
  rfl

/-- Characterization of `IsSlowFastNilpotentODESol`. -/
theorem isSlowFastNilpotentODESol_iff {n : ℕ} (lam g : ℝ → ℝ → ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (ε T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (y₀ : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (y : ℝ → ℝ) :
    IsSlowFastNilpotentODESol lam g N ε T x₀ y₀ x y ↔
      0 ≤ T ∧ x 0 = x₀ ∧ y 0 = y₀ ∧
        ∀ t ∈ Icc 0 T,
          HasDerivWithinAt x (lam (y t) ε • x t + Matrix.toEuclideanCLM (𝕜 := ℝ) N (x t))
            (Icc 0 T) t ∧
          HasDerivWithinAt y (ε * g (y t) ε) (Icc 0 T) t := by
  exact Iff.rfl

private theorem eq_at_zero_of_hasDerivWithinAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (hT : 0 ≤ T) {f : ℝ → E}
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f 0 (Icc 0 T) t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    f t = f 0 := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0]
  · have hdiff : DifferentiableOn ℝ f (Icc 0 T) := fun s hs ↦ (hf s hs).differentiableWithinAt
    have hfderiv : ∀ s ∈ Icc 0 T, fderivWithin ℝ f (Icc 0 T) s = 0 := fun s hs ↦ by
      rw [(hf s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hT_pos s hs)]
      simp
    exact (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero hdiff hfderiv ht (left_mem_Icc.mpr hT)

/-- Every solution `(x, y)` of the slow-fast ODE staying in `[y₀, Y]` satisfies
`psiInt g y₀ (y t) ε / ε = t` and `x t = nilpotentFastProfile lam g N y₀ (y t) ε x₀` on
`[0, T]`. -/
theorem isSlowFastNilpotentODESol_eq_nilpotentFastProfile {n : ℕ}
    {lam g : ℝ → ℝ → ℝ} {N : Matrix (Fin n) (Fin n) ℝ} {ε T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {y₀ Y : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {y : ℝ → ℝ}
    (hε : 0 < ε) (hy₀Y : y₀ ≤ Y)
    (hlam : ContinuousOn (fun s ↦ lam s ε) (Icc y₀ Y))
    (hg : ContinuousOn (fun s ↦ g s ε) (Icc y₀ Y))
    (hg_pos : ∀ s ∈ Icc y₀ Y, 0 < g s ε)
    (hsol : IsSlowFastNilpotentODESol lam g N ε T x₀ y₀ x y)
    (hy_mem : ∀ t ∈ Icc 0 T, y t ∈ Icc y₀ Y) :
    ∀ t ∈ Icc 0 T,
      psiInt g y₀ (y t) ε / ε = t ∧ x t = nilpotentFastProfile lam g N y₀ (y t) ε x₀ := by
  rcases (isSlowFastNilpotentODESol_iff ..).mp hsol with ⟨hT, hx0, hy0, hderiv⟩
  have hg₀ : ∀ s ∈ Icc y₀ Y, g s ε ≠ 0 := fun s hs ↦ (hg_pos s hs).ne'
  have hy₀_mem : y₀ ∈ Icc y₀ Y := left_mem_Icc.mpr hy₀Y
  have hmaps : MapsTo y (Icc 0 T) (Icc y₀ Y) := hy_mem
  have hpsi_eq : ∀ t ∈ Icc 0 T, psiInt g y₀ (y t) ε / ε = t := by
    let h : ℝ → ℝ := fun t ↦ psiInt g y₀ (y t) ε / ε - t
    have hh_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt h 0 (Icc 0 T) t := by
      intro t ht
      have hy_deriv : HasDerivWithinAt y (ε * g (y t) ε) (Icc 0 T) t := (hderiv t ht).2
      have hcomp := (hasDerivWithinAt_psiInt hy₀_mem (hy_mem t ht) hg hg₀).comp t hy_deriv hmaps
      have hdiv : HasDerivWithinAt (fun u ↦ psiInt g y₀ (y u) ε / ε) 1 (Icc 0 T) t := by
        refine (hcomp.div_const ε).congr_deriv ?_
        have hg_ne : g (y t) ε ≠ 0 := hg₀ (y t) (hy_mem t ht)
        have hε_ne : ε ≠ 0 := hε.ne'
        field_simp
      change HasDerivWithinAt (fun u ↦ psiInt g y₀ (y u) ε / ε - u) 0 (Icc 0 T) t
      exact (hdiv.fun_sub (hasDerivWithinAt_id t (Icc 0 T))).congr_deriv (by simp)
    intro t ht
    have heq := eq_at_zero_of_hasDerivWithinAt_zero hT hh_deriv ht
    have h0 : h 0 = 0 := by simp [h, hy0]
    exact sub_eq_zero.mp (heq.trans h0)
  have hx_eq : ∀ t ∈ Icc 0 T, x t = nilpotentFastProfile lam g N y₀ (y t) ε x₀ := by
    let z : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
      Real.exp (-phiInt lam g y₀ (y t) ε / ε) • nilpotentExpAction N (-t) (x t)
    have hz_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt z 0 (Icc 0 T) t := by
      intro t ht
      have hx_deriv := (hderiv t ht).1
      have hy_deriv := (hderiv t ht).2
      have hg_ne : g (y t) ε ≠ 0 := hg₀ (y t) (hy_mem t ht)
      have hε_ne : ε ≠ 0 := hε.ne'
      have hphi_comp := (hasDerivWithinAt_phiInt hy₀_mem (hy_mem t ht) hlam hg hg₀).comp t
        hy_deriv hmaps
      have harg : HasDerivWithinAt (fun u ↦ -phiInt lam g y₀ (y u) ε / ε)
          (-lam (y t) ε) (Icc 0 T) t := by
        refine (hphi_comp.fun_neg.div_const ε).congr_deriv ?_
        field_simp
      have hexp_deriv : HasDerivWithinAt (fun u ↦ Real.exp (-phiInt lam g y₀ (y u) ε / ε))
          (Real.exp (-phiInt lam g y₀ (y t) ε / ε) * (-lam (y t) ε)) (Icc 0 T) t :=
        (Real.hasDerivAt_exp _).comp_hasDerivWithinAt t harg
      have hflow_deriv : HasDerivWithinAt
          (fun u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((-u) • N)))
          (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((-t) • N)) *
            Matrix.toEuclideanCLM (𝕜 := ℝ) N)) (Icc 0 T) t := by
        have h1 := ((hasDerivAt_toEuclideanCLM_exp_smul_right N (-t)).scomp t
          (hasDerivAt_neg t)).hasDerivWithinAt (s := Icc 0 T)
        refine h1.congr_deriv ?_
        simp
      have hact_deriv : HasDerivWithinAt (fun u ↦ nilpotentExpAction N (-u) (x u))
          (lam (y t) ε • nilpotentExpAction N (-t) (x t)) (Icc 0 T) t := by
        refine (hflow_deriv.clm_apply hx_deriv).congr_deriv ?_
        simp only [nilpotentExpAction_def, neg_apply, mul_apply_eq_comp, map_add, map_smul]
        abel
      refine (hexp_deriv.smul hact_deriv).congr_deriv ?_
      simp [smul_smul]
    intro t ht
    have hz_const : z t = z 0 := eq_at_zero_of_hasDerivWithinAt_zero hT hz_deriv ht
    have hz0 : z 0 = x₀ := by simp [z, hx0, hy0]
    have hzx : z t = x₀ := hz_const.trans hz0
    have hinv : Real.exp (phiInt lam g y₀ (y t) ε / ε) • nilpotentExpAction N t (z t) = x t := by
      dsimp only [z]
      rw [nilpotentExpAction_def, map_smul, ← nilpotentExpAction_def, ← nilpotentExpAction_add,
        add_neg_cancel, nilpotentExpAction_zero, smul_smul, ← Real.exp_add, neg_div,
        add_neg_cancel, Real.exp_zero, one_smul]
    rw [← hinv, hzx, nilpotentFastProfile_def, hpsi_eq t ht]
  intro t ht
  exact ⟨hpsi_eq t ht, hx_eq t ht⟩

/-- Given `0 < ε`, `y₀ < Y`, continuous `lam (·, ε)` and `g (·, ε)` with `g (·, ε) > 0` on
`[y₀, Y]`, there exists a solution `(x, y)` on `[0, T]` with `T = psiInt g y₀ Y ε / ε` reaching
`y T = Y`, strictly monotone with image `[y₀, Y]` and given by `nilpotentFastProfile`; moreover,
it is unique on `[0, T]` among all solutions remaining in `[y₀, Y]`. -/
theorem existsUnique_isSlowFastNilpotentODESol {n : ℕ} (lam g : ℝ → ℝ → ℝ)
    (N : Matrix (Fin n) (Fin n) ℝ) {ε y₀ Y : ℝ} (x₀ : EuclideanSpace ℝ (Fin n))
    (hε : 0 < ε) (hy₀Y : y₀ < Y)
    (hlam : ContinuousOn (fun s ↦ lam s ε) (Icc y₀ Y))
    (hg : ContinuousOn (fun s ↦ g s ε) (Icc y₀ Y))
    (hg_pos : ∀ s ∈ Icc y₀ Y, 0 < g s ε) :
    let T := psiInt g y₀ Y ε / ε
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ∃ y : ℝ → ℝ,
      IsSlowFastNilpotentODESol lam g N ε T x₀ y₀ x y ∧
      y T = Y ∧
      StrictMonoOn y (Icc 0 T) ∧
      InjOn y (Icc 0 T) ∧
      y '' Icc 0 T = Icc y₀ Y ∧
      (∀ t ∈ Icc 0 T, x t = nilpotentFastProfile lam g N y₀ (y t) ε x₀) ∧
      (∀ x' y', IsSlowFastNilpotentODESol lam g N ε T x₀ y₀ x' y' →
        (∀ t ∈ Icc 0 T, y' t ∈ Icc y₀ Y) →
        EqOn x' x (Icc 0 T) ∧ EqOn y' y (Icc 0 T)) := by
  intro T
  have hg₀ : ∀ s ∈ Icc y₀ Y, g s ε ≠ 0 := fun s hs ↦ (hg_pos s hs).ne'
  have hy₀_mem : y₀ ∈ Icc y₀ Y := left_mem_Icc.mpr hy₀Y.le
  let Ψ : ℝ → ℝ := fun u ↦ psiInt g y₀ u ε / ε
  have hΨ_deriv : ∀ u ∈ Icc y₀ Y, HasDerivWithinAt Ψ (ε * g u ε)⁻¹ (Icc y₀ Y) u := by
    intro u hu
    convert (hasDerivWithinAt_psiInt hy₀_mem hu hg hg₀).div_const ε using 1
    field_simp
  have hΨ_cont : ContinuousOn Ψ (Icc y₀ Y) :=
    fun u hu ↦ (hΨ_deriv u hu).continuousWithinAt
  have hΨ_mono : StrictMonoOn Ψ (Icc y₀ Y) := fun a ha b hb hlt ↦
    div_lt_div_of_pos_right (psiInt_strictMonoOn hg hg_pos ha hb hlt) hε
  have hΨ0 : Ψ y₀ = 0 := by simp [Ψ]
  have hΨT : Ψ Y = T := rfl
  have hT_pos : 0 < T := div_pos (psiInt_pos hg hg_pos ⟨hy₀Y, le_rfl⟩) hε
  have himage : Ψ '' Icc y₀ Y = Icc 0 T := by
    simpa [hΨ0, hΨT] using hΨ_cont.image_Icc_of_monotoneOn hy₀Y.le hΨ_mono.monotoneOn
  let e : Icc y₀ Y ≃o Icc 0 T :=
    (hΨ_mono.orderIso Ψ (Icc y₀ Y)).trans (Set.orderIsoOfEq _ _ himage)
  have he_coe : ∀ u : Icc y₀ Y, (e u : ℝ) = Ψ u := fun _ ↦ rfl
  have he_cont : Continuous e := by
    refine continuous_induced_rng.2 ?_
    exact hΨ_cont.comp_continuous continuous_subtype_val fun u ↦ u.2
  have he_symm_cont : Continuous e.symm :=
    he_cont.continuous_symm_of_equiv_compact_to_t2
  let y : ℝ → ℝ := fun t ↦ if ht : t ∈ Icc 0 T then (e.symm ⟨t, ht⟩ : ℝ) else 0
  let x : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ nilpotentFastProfile lam g N y₀ (y t) ε x₀
  have hy_mem : ∀ t ∈ Icc 0 T, y t ∈ Icc y₀ Y := fun t ht ↦ by
    simp only [y, dite_eq_left ht]
    exact (e.symm ⟨t, ht⟩).2
  have hy_left : ∀ t ∈ Icc 0 T, Ψ (y t) = t := fun t ht ↦ by
    simp only [y, dite_eq_left ht, ← he_coe, OrderIso.apply_symm_apply]
  have hy_right : ∀ u ∈ Icc y₀ Y, y (Ψ u) = u := fun u hu ↦ by
    have hΨu : Ψ u ∈ Icc 0 T := by
      rw [← himage]
      exact mem_image_of_mem Ψ hu
    simp only [y, dite_eq_left hΨu]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨u, hu⟩)
  have hy_strictMono : StrictMonoOn y (Icc 0 T) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    simp only [y, dite_eq_left ht₁, dite_eq_left ht₂]
    exact e.symm.strictMono (Subtype.mk_lt_mk.mpr hlt)
  have hy_inj : InjOn y (Icc 0 T) := hy_strictMono.injOn
  have hy0 : y 0 = y₀ := by
    rw [← hΨ0]
    exact hy_right y₀ hy₀_mem
  have hyT : y T = Y := by
    rw [← hΨT]
    exact hy_right Y (right_mem_Icc.mpr hy₀Y.le)
  have hy_image : y '' Icc 0 T = Icc y₀ Y := by
    refine Subset.antisymm (fun u ⟨t, ht, htu⟩ ↦ htu ▸ hy_mem t ht) fun u hu ↦ ?_
    refine ⟨Ψ u, ?_, hy_right u hu⟩
    rw [← himage]
    exact mem_image_of_mem Ψ hu
  have hy_cont : ContinuousOn y (Icc 0 T) := by
    have hcomp : Continuous (fun t : Icc 0 T ↦ (e.symm t : ℝ)) :=
      continuous_subtype_val.comp he_symm_cont
    exact continuousOn_iff_continuous_domRestrict.mpr
      (hcomp.congr fun t ↦ by simp only [Set.domRestrict_apply, y, dite_eq_left t.2])
  have hy_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (ε * g (y t) ε) (Icc 0 T) t := by
    intro t ht
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hsl : Tendsto (slope Ψ (y t)) (𝓝[Icc y₀ Y \ {y t}] (y t))
        (𝓝 (ε * g (y t) ε)⁻¹) :=
      hasDerivWithinAt_iff_tendsto_slope.mp (hΨ_deriv (y t) (hy_mem t ht))
    have hmaps_sdiff : MapsTo y (Icc 0 T \ {t}) (Icc y₀ Y \ {y t}) := by
      intro t' ht'
      refine ⟨hy_mem t' ht'.1, fun heq ↦ ht'.2 (hy_inj ht'.1 ht heq)⟩
    have hy_tend : Tendsto y (𝓝[Icc 0 T \ {t}] t) (𝓝[Icc y₀ Y \ {y t}] (y t)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(hy_cont t ht).mono_left (nhdsWithin_mono t sdiff_subset),
          eventually_mem_nhdsWithin.mono hmaps_sdiff⟩
    have hinv_tend : Tendsto (fun t' ↦ (slope Ψ (y t) (y t'))⁻¹) (𝓝[Icc 0 T \ {t}] t)
        (𝓝 ((ε * g (y t) ε)⁻¹)⁻¹) :=
      (hsl.comp hy_tend).inv₀ (inv_ne_zero (mul_ne_zero hε.ne' (hg₀ (y t) (hy_mem t ht))))
    rw [inv_inv] at hinv_tend
    refine hinv_tend.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t' ht'
    simp only [slope_def_field, hy_left t' ht'.1, hy_left t ht, inv_div]
  have hx_deriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt x (lam (y t) ε • x t + Matrix.toEuclideanCLM (𝕜 := ℝ) N (x t))
        (Icc 0 T) t := by
    intro t ht
    have hprof := hasDerivWithinAt_nilpotentFastProfile lam g N x₀ hy₀_mem
      (hy_mem t ht) hlam hg hg₀
    have hscomp := hprof.scomp t (hy_deriv t ht) hy_mem
    refine hscomp.congr_deriv ?_
    have hmul_ne : ε * g (y t) ε ≠ 0 := mul_ne_zero hε.ne' (hg₀ (y t) (hy_mem t ht))
    change (ε * g (y t) ε) • ((ε * g (y t) ε)⁻¹ •
      (lam (y t) ε • x t + Matrix.toEuclideanCLM (𝕜 := ℝ) N (x t))) =
      lam (y t) ε • x t + Matrix.toEuclideanCLM (𝕜 := ℝ) N (x t)
    rw [smul_smul, mul_inv_cancel₀ hmul_ne, one_smul]
  have hsol : IsSlowFastNilpotentODESol lam g N ε T x₀ y₀ x y :=
    (isSlowFastNilpotentODESol_iff ..).mpr
      ⟨hT_pos.le, by simp [x, hy0], hy0, fun t ht ↦ ⟨hx_deriv t ht, hy_deriv t ht⟩⟩
  refine ⟨x, y, hsol, hyT, hy_strictMono, hy_inj, hy_image, fun _ _ ↦ rfl, ?_⟩
  intro x' y' hsol' hy'_mem
  have hbridge := isSlowFastNilpotentODESol_eq_nilpotentFastProfile
    hε hy₀Y.le hlam hg hg_pos hsol' hy'_mem
  have hy'_eq : EqOn y' y (Icc 0 T) := by
    intro t ht
    have h1 : Ψ (y' t) = t := (hbridge t ht).1
    have h2 : Ψ (y t) = t := hy_left t ht
    exact hΨ_mono.injOn (hy'_mem t ht) (hy_mem t ht) (h1.trans h2.symm)
  have hx'_eq : EqOn x' x (Icc 0 T) := by
    intro t ht
    rw [(hbridge t ht).2, hy'_eq ht]
  exact ⟨hx'_eq, hy'_eq⟩

end ODEBridge

/-! ## Canonical hypothesis bundle for single-branch nilpotent systems -/

section Bundle

/-- Canonical data and standing hypotheses for a single-branch multidimensional slow-fast system
with nilpotent fast linearization. -/
@[ext]
structure SingleNilpotentSystem (n : ℕ) where
  /-- The spectral growth function `λ(y, ε)`. -/
  lam : ℝ → ℝ → ℝ
  /-- The slow speed function `g(y, ε)`. -/
  g : ℝ → ℝ → ℝ
  /-- The nilpotent coupling matrix `N` in the fast linearization. -/
  N : Matrix (Fin n) (Fin n) ℝ
  /-- The entry coordinate `y₀ < 0`. -/
  y₀ : ℝ
  /-- The upper bound `Y > 0` of the spatial domain `[y₀, Y]`. -/
  Y : ℝ
  /-- The initial fast state `x₀`. -/
  x₀ : EuclideanSpace ℝ (Fin n)
  /-- Open neighborhood of `[y₀, Y] × {0}` on which `lam` and `g` are `C¹`. -/
  U : Set (ℝ × ℝ)
  /-- `U` is open in `ℝ × ℝ`. -/
  isOpen_U : IsOpen U
  /-- The slice `[y₀, Y] × {0}` lies in `U`. -/
  Icc_prod_zero_subset_U : Icc y₀ Y ×ˢ {(0 : ℝ)} ⊆ U
  /-- `lam` is `C¹` on `U`. -/
  contDiffOn_lam : ContDiffOn ℝ 1 (Function.uncurry lam) U
  /-- `g` is `C¹` on `U`. -/
  contDiffOn_g : ContDiffOn ℝ 1 (Function.uncurry g) U
  /-- The entry point satisfies `y₀ < 0`. -/
  y₀_lt_zero : y₀ < 0
  /-- The upper endpoint satisfies `0 < Y`. -/
  zero_lt_Y : 0 < Y
  /-- The slow speed `g(y, 0)` is strictly positive on `[y₀, Y]`. -/
  g_pos : ∀ y ∈ Icc y₀ Y, 0 < g y 0
  /-- `λ(y, 0)` changes sign strictly at `y = 0`. -/
  sign_lam : ∀ y ∈ Icc y₀ Y, Real.sign (lam y 0) = Real.sign y
  /-- `N` is a nilpotent matrix. -/
  isNilpotent_N : IsNilpotent N
  /-- The initial fast vector `x₀` is nonzero. -/
  x₀_ne_zero : x₀ ≠ 0
  /-- The net spectral integral over `[y₀, Y]` at `ε = 0` is strictly positive. -/
  phiInt_pos_Y : 0 < phiInt lam g y₀ Y 0

namespace SingleNilpotentSystem

/-- Strict ordering `y₀ < Y` of the spatial interval endpoints. -/
theorem y₀_lt_Y {n : ℕ} (sys : SingleNilpotentSystem n) : sys.y₀ < sys.Y :=
  sys.y₀_lt_zero.trans sys.zero_lt_Y

/-- The fast dimension `n` is strictly positive. -/
theorem dim_pos {n : ℕ} (sys : SingleNilpotentSystem n) : 0 < n :=
  pos_dim_of_ne_zero sys.x₀_ne_zero

/-- When `sys.N ≠ 0`, its nilpotency class is strictly greater than `1`. -/
theorem nilpotencyClass_gt_one_of_ne_zero {n : ℕ} (sys : SingleNilpotentSystem n)
    (hN : sys.N ≠ 0) : 1 < nilpotencyClass sys.N := by
  have : NeZero n := ⟨sys.dim_pos.ne'⟩
  have hpos : 0 < nilpotencyClass sys.N := pos_nilpotencyClass_iff.mpr sys.isNilpotent_N
  have hne : nilpotencyClass sys.N ≠ 1 := fun h1 ↦ hN (eq_zero_of_nilpotencyClass_eq_one h1)
  omega

/-- The nilpotency class of `sys.N` is bounded above by the dimension `n`. -/
theorem nilpotencyClass_le_dim {n : ℕ} (sys : SingleNilpotentSystem n) :
    nilpotencyClass sys.N ≤ n :=
  Papers.arxiv_2610_15670.nilpotencyClass_le_dim sys.isNilpotent_N

/-- Continuity of `y ↦ sys.lam y 0` on `[sys.y₀, sys.Y]`. -/
theorem continuousOn_lam_zero {n : ℕ} (sys : SingleNilpotentSystem n) :
    ContinuousOn (fun y ↦ sys.lam y 0) (Icc sys.y₀ sys.Y) :=
  sys.contDiffOn_lam.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn
    fun _ hy ↦ sys.Icc_prod_zero_subset_U ⟨hy, mem_singleton 0⟩

/-- Continuity of `y ↦ sys.g y 0` on `[sys.y₀, sys.Y]`. -/
theorem continuousOn_g_zero {n : ℕ} (sys : SingleNilpotentSystem n) :
    ContinuousOn (fun y ↦ sys.g y 0) (Icc sys.y₀ sys.Y) :=
  sys.contDiffOn_g.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn
    fun _ hy ↦ sys.Icc_prod_zero_subset_U ⟨hy, mem_singleton 0⟩

/-- Unique existence of the `ε = 0` exit point `y_E ∈ (sys.y₀, sys.Y)` for a
`SingleNilpotentSystem`. -/
theorem existsUnique_exitPoint {n : ℕ} (sys : SingleNilpotentSystem n) :
    ∃! y_E, y_E ∈ Ioo sys.y₀ sys.Y ∧ phiInt sys.lam sys.g sys.y₀ y_E 0 = 0 :=
  existsUnique_phiInt_eq_zero_of_sign sys.y₀_lt_zero sys.zero_lt_Y
    sys.continuousOn_lam_zero sys.continuousOn_g_zero sys.g_pos
    (fun y hy ↦ by simpa only [sub_zero] using sys.sign_lam y hy) sys.phiInt_pos_Y

/-- The nilpotent order of `sys.x₀` under `sys.N` is strictly below `nilpotencyClass sys.N`. -/
theorem nilpotentOrder_lt_nilpotencyClass {n : ℕ} (sys : SingleNilpotentSystem n) :
    nilpotentOrder sys.N sys.x₀ < nilpotencyClass sys.N :=
  Papers.arxiv_2610_15670.nilpotentOrder_lt_nilpotencyClass sys.isNilpotent_N sys.x₀_ne_zero

/-- Any zero-balance exit point `y_E ∈ (sys.y₀, sys.Y)` of `sys` lies in `(0, sys.Y)` and has
`0 < sys.lam y_E 0`. -/
theorem exitPoint_mem_Ioo_zero {n : ℕ} (sys : SingleNilpotentSystem n) {y_E : ℝ}
    (hy_E : y_E ∈ Ioo sys.y₀ sys.Y) (hzero : phiInt sys.lam sys.g sys.y₀ y_E 0 = 0) :
    y_E ∈ Ioo 0 sys.Y ∧ 0 < sys.lam y_E 0 :=
  phiInt_eq_zero_mem_Ioo_of_sign sys.continuousOn_lam_zero sys.continuousOn_g_zero sys.g_pos
    (fun y hy ↦ by simpa only [sub_zero] using sys.sign_lam y hy) hy_E hzero

end SingleNilpotentSystem

end Bundle

end Papers.arxiv_2610_15670
