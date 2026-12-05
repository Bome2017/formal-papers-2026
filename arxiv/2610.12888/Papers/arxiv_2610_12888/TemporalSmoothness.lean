module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Sun, "Numerical Smoothness and Error
   Analysis for Evolution Equations", arXiv:2610.12888v1, https://arxiv.org/abs/2610.12888v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AutonomousJet
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Temporal Smoothness Indicator and Local Smoothness Analysis

Formalization of Chapter 2, Section 2.1 of Tong Sun, *Numerical Smoothness and Error Analysis
for Evolution Equations* (`arXiv:2610.12888`).

## Main declarations

* `autonomousJet_one_real` .. `autonomousJet_five_real` and `iteratedDeriv_one_eq_of_autonomous`
  .. `iteratedDeriv_five_eq_of_autonomous`: the first five scalar chain-rule equations `(B)`.
* `temporalSmoothnessStep`, `temporalSmoothnessIndicator`, and
  `temporalSmoothnessStep_eq_iteratedDeriv`: the `k`-th order temporal smoothness indicator.
* `odeLowerJetForcingVec`, `iteratedDeriv_autonomous_succ_linear`, `odeLowerJetForcing`,
  `odeLowerJetForcing_indep`, and `iteratedDeriv_autonomous_succ_poly_linear`: linear
  inhomogeneous structure of higher-order ODE derivatives with lower-order forcing independent
  of the highest active derivative.
* `eq_integratingFactor_of_hasDerivAt`, `abs_le_nonstiff_growth_bound`,
  `iteratedDeriv_nonstiff_integratingFactor`, and `iteratedDeriv_nonstiff_growth_bound`:
  integrating-factor representation and non-stiff local growth bound on `[tₙ, tₙ₁]`.
* `iteratedDeriv_linear_stiff_ode`, `iteratedDeriv_five_linear_stiff`,
  `iteratedDeriv_linear_stiff_integratingFactor`, `intervalIntegral_exp_neg_mul_sub`,
  `abs_iteratedDeriv_linear_stiff_le`, and `abs_iteratedDeriv_linear_stiff_le_sSup`:
  higher-order equations, integrating-factor formula, kernel integral, and negative-feedback
  weighted-average smoothness bound for the linear stiff ODE `u' = λ * (a(t) - u)`.

## Source correspondence

* `chapter02.tex`, Section 2.1, lines 9–118 (`\ref{defDeriv}`,
  `\ref{formulaDeriv}` `(B)`, `\ref{defTemporalSI}`, non-stiff analysis, linear stiff ODE).

-/

namespace Papers.arxiv_2610_12888

public section
noncomputable section

open scoped ContDiff

/-! ### 1. Successive Derivative Recurrence (B) -/

private lemma fderiv_real_apply (g : ℝ → ℝ) (x y : ℝ) : fderiv ℝ g x y = deriv g x * y := by
  have h : y = y • (1 : ℝ) := by simp
  calc fderiv ℝ g x y = fderiv ℝ g x (y • (1 : ℝ)) := by rw [← h]
    _ = y • fderiv ℝ g x (1 : ℝ) := (fderiv ℝ g x).map_smul y 1
    _ = deriv g x * y := by rw [smul_eq_mul, mul_comm]; rfl

private lemma hasDerivAt_iteratedDeriv_of_lt {f : ℝ → ℝ} {m : ℕ∞ω} (r : ℕ)
    (hf : ContDiff ℝ m f) (hm : (r : ℕ∞ω) < m) (x : ℝ) :
    HasDerivAt (iteratedDeriv r f) (iteratedDeriv (r + 1) f x) x := by
  rw [iteratedDeriv_succ]; exact (hf.differentiable_iteratedDeriv r hm x).hasDerivAt

private lemma hasDerivAt_autonomousJet_real {f : ℝ → ℝ} {m : ℕ∞ω} (n : ℕ)
    (hf : ContDiff ℝ m f) (hm : (n : ℕ∞ω) ≤ m) (x : ℝ) :
    HasDerivAt (ODE.autonomousJet f n) (deriv (ODE.autonomousJet f n) x) x :=
  (ODE.differentiable_autonomousJet (hf.of_le hm) x).hasDerivAt

private lemma deriv_autonomousJet_mul_self (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    deriv (ODE.autonomousJet f n) x * f x = ODE.autonomousJet f (n + 1) x := by
  rw [ODE.autonomousJet_succ, fderiv_real_apply]

private lemma contDiffOn_iteratedDeriv_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E} {s : Set ℝ} (hs : IsOpen s) :
    ∀ {n j : ℕ}, j ≤ n → ContDiffOn ℝ (n : ℕ∞ω) u s →
      ContDiffOn ℝ ((n - j : ℕ) : ℕ∞ω) (iteratedDeriv j u) s
  | _, 0, _, hu => by simpa using hu
  | n, j + 1, hj, hu => by
    have hprev := contDiffOn_iteratedDeriv_of_isOpen hs (Nat.le_of_succ_le hj) hu
    have hsucc : ContDiffOn ℝ (((n - (j + 1) : ℕ) : ℕ∞ω) + 1) (iteratedDeriv j u) s := by
      convert hprev using 2; norm_cast; omega
    simpa [iteratedDeriv_succ] using ((contDiffOn_succ_iff_deriv_of_isOpen hs).mp hsucc).2.2

/-- Pointwise first-order scalar jet equation `J₁(f)(x₀) = f(x₀)`. -/
theorem autonomousJet_one_real (f : ℝ → ℝ) (x₀ : ℝ) : ODE.autonomousJet f 1 x₀ = f x₀ :=
  ODE.autonomousJet_one f x₀

/-- Pointwise second-order scalar jet equation `J₂(f)(x₀) = f'(x₀) * J₁(f)(x₀)`. -/
private lemma autonomousJet_two_real (f : ℝ → ℝ) (x₀ : ℝ) :
    ODE.autonomousJet f 2 x₀ = deriv f x₀ * ODE.autonomousJet f 1 x₀ := by
  rw [ODE.autonomousJet_two, fderiv_real_apply, ODE.autonomousJet_one]

/-- Pointwise third-order scalar jet equation in `(B)`. -/
theorem autonomousJet_three_real {f : ℝ → ℝ} {m : ℕ∞ω} (hf : ContDiff ℝ m f)
    (hm : (2 : ℕ∞ω) ≤ m) (x₀ : ℝ) :
    ODE.autonomousJet f 3 x₀ =
      iteratedDeriv 2 f x₀ * ODE.autonomousJet f 1 x₀ ^ 2 +
        deriv f x₀ * ODE.autonomousJet f 2 x₀ := by
  have hfun : ODE.autonomousJet f 2 = fun y ↦ deriv f y * f y :=
    funext fun y ↦ by rw [autonomousJet_two_real, ODE.autonomousJet_one]
  have hd1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x₀) x₀ := by
    rw [← iteratedDeriv_one]
    exact hasDerivAt_iteratedDeriv_of_lt 1 hf (lt_of_lt_of_le (by norm_cast) hm) x₀
  have hd0 := (hf.differentiable (by intro h; simp [h] at hm) x₀).hasDerivAt
  have hmul : HasDerivAt (ODE.autonomousJet f 2)
      (iteratedDeriv 2 f x₀ * f x₀ + deriv f x₀ * deriv f x₀) x₀ := by
    rw [hfun]; exact hd1.mul hd0
  rw [← deriv_autonomousJet_mul_self f 2 x₀, hmul.deriv, ODE.autonomousJet_one,
    autonomousJet_two_real, ODE.autonomousJet_one]; ring

/-- Pointwise fourth-order scalar jet equation in `(B)`. -/
theorem autonomousJet_four_real {f : ℝ → ℝ} {m : ℕ∞ω} (hf : ContDiff ℝ m f)
    (hm : (3 : ℕ∞ω) ≤ m) (x₀ : ℝ) :
    ODE.autonomousJet f 4 x₀ =
      iteratedDeriv 3 f x₀ * ODE.autonomousJet f 1 x₀ ^ 3 +
        3 * iteratedDeriv 2 f x₀ * ODE.autonomousJet f 1 x₀ * ODE.autonomousJet f 2 x₀ +
        deriv f x₀ * ODE.autonomousJet f 3 x₀ := by
  have hm2 : (2 : ℕ∞ω) ≤ m := le_trans (by norm_cast) hm
  have hfun : ODE.autonomousJet f 3 = fun y ↦
      iteratedDeriv 2 f y * ODE.autonomousJet f 1 y ^ 2 + deriv f y * ODE.autonomousJet f 2 y :=
    funext (autonomousJet_three_real hf hm2)
  have hf1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x₀) x₀ := by
    rw [← iteratedDeriv_one]
    exact hasDerivAt_iteratedDeriv_of_lt 1 hf (lt_of_lt_of_le (by norm_cast) hm) x₀
  have hsum : HasDerivAt (fun y ↦
      iteratedDeriv 2 f y * ODE.autonomousJet f 1 y ^ 2 + deriv f y * ODE.autonomousJet f 2 y)
      ((iteratedDeriv 3 f x₀ * ODE.autonomousJet f 1 x₀ ^ 2 +
        iteratedDeriv 2 f x₀ * (2 * ODE.autonomousJet f 1 x₀ ^ 1 *
          deriv (ODE.autonomousJet f 1) x₀)) +
        (iteratedDeriv 2 f x₀ * ODE.autonomousJet f 2 x₀ +
          deriv f x₀ * deriv (ODE.autonomousJet f 2) x₀)) x₀ :=
    ((hasDerivAt_iteratedDeriv_of_lt 2 hf (lt_of_lt_of_le (by norm_cast) hm) x₀).mul
      ((hasDerivAt_autonomousJet_real 1 hf (le_trans (by norm_cast) hm) x₀).pow 2)).add
      (hf1.mul (hasDerivAt_autonomousJet_real 2 hf hm2 x₀))
  rw [← hfun] at hsum
  rw [← deriv_autonomousJet_mul_self f 3 x₀, hsum.deriv]
  linear_combination (iteratedDeriv 3 f x₀ * ODE.autonomousJet f 1 x₀ ^ 2 +
      iteratedDeriv 2 f x₀ * ODE.autonomousJet f 2 x₀) * (ODE.autonomousJet_one f x₀).symm +
    (2 * iteratedDeriv 2 f x₀ * ODE.autonomousJet f 1 x₀) * deriv_autonomousJet_mul_self f 1 x₀ +
    deriv f x₀ * deriv_autonomousJet_mul_self f 2 x₀

/-- Pointwise fifth-order scalar jet equation in `(B)`. -/
theorem autonomousJet_five_real {f : ℝ → ℝ} {m : ℕ∞ω} (hf : ContDiff ℝ m f)
    (hm : (4 : ℕ∞ω) ≤ m) (x₀ : ℝ) :
    ODE.autonomousJet f 5 x₀ =
      iteratedDeriv 4 f x₀ * ODE.autonomousJet f 1 x₀ ^ 4 +
        6 * iteratedDeriv 3 f x₀ * ODE.autonomousJet f 1 x₀ ^ 2 * ODE.autonomousJet f 2 x₀ +
        3 * iteratedDeriv 2 f x₀ * ODE.autonomousJet f 2 x₀ ^ 2 +
        4 * iteratedDeriv 2 f x₀ * ODE.autonomousJet f 1 x₀ * ODE.autonomousJet f 3 x₀ +
        deriv f x₀ * ODE.autonomousJet f 4 x₀ := by
  have hm3 : (3 : ℕ∞ω) ≤ m := le_trans (by norm_cast) hm
  have hfun : ODE.autonomousJet f 4 = fun y ↦
      iteratedDeriv 3 f y * ODE.autonomousJet f 1 y ^ 3 +
        3 * iteratedDeriv 2 f y * (ODE.autonomousJet f 1 y * ODE.autonomousJet f 2 y) +
        deriv f y * ODE.autonomousJet f 3 y := by
    ext y; rw [autonomousJet_four_real hf hm3 y]; ring
  have hf1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x₀) x₀ := by
    rw [← iteratedDeriv_one]
    exact hasDerivAt_iteratedDeriv_of_lt 1 hf (lt_of_lt_of_le (by norm_cast) hm) x₀
  have hsum : HasDerivAt (fun y ↦
      iteratedDeriv 3 f y * ODE.autonomousJet f 1 y ^ 3 +
        3 * iteratedDeriv 2 f y * (ODE.autonomousJet f 1 y * ODE.autonomousJet f 2 y) +
        deriv f y * ODE.autonomousJet f 3 y)
      ((iteratedDeriv 4 f x₀ * ODE.autonomousJet f 1 x₀ ^ 3 +
          iteratedDeriv 3 f x₀ * (3 * ODE.autonomousJet f 1 x₀ ^ 2 *
            deriv (ODE.autonomousJet f 1) x₀)) +
        (3 * iteratedDeriv 3 f x₀ * (ODE.autonomousJet f 1 x₀ * ODE.autonomousJet f 2 x₀) +
          3 * iteratedDeriv 2 f x₀ * (deriv (ODE.autonomousJet f 1) x₀ *
            ODE.autonomousJet f 2 x₀ + ODE.autonomousJet f 1 x₀ *
            deriv (ODE.autonomousJet f 2) x₀)) +
        (iteratedDeriv 2 f x₀ * ODE.autonomousJet f 3 x₀ +
          deriv f x₀ * deriv (ODE.autonomousJet f 3) x₀)) x₀ :=
    (((hasDerivAt_iteratedDeriv_of_lt 3 hf (lt_of_lt_of_le (by norm_cast) hm) x₀).mul
      ((hasDerivAt_autonomousJet_real 1 hf (le_trans (by norm_cast) hm) x₀).pow 3)).add
      (((hasDerivAt_iteratedDeriv_of_lt 2 hf
          (lt_of_lt_of_le (by norm_cast) hm) x₀).const_mul 3).mul
        ((hasDerivAt_autonomousJet_real 1 hf (le_trans (by norm_cast) hm) x₀).mul
          (hasDerivAt_autonomousJet_real 2 hf (le_trans (by norm_cast) hm) x₀)))).add
      (hf1.mul (hasDerivAt_autonomousJet_real 3 hf hm3 x₀))
  rw [← hfun] at hsum
  rw [← deriv_autonomousJet_mul_self f 4 x₀, hsum.deriv]
  linear_combination (iteratedDeriv 4 f x₀ * ODE.autonomousJet f 1 x₀ ^ 3 +
      3 * iteratedDeriv 3 f x₀ * ODE.autonomousJet f 1 x₀ * ODE.autonomousJet f 2 x₀ +
      iteratedDeriv 2 f x₀ * ODE.autonomousJet f 3 x₀) * (ODE.autonomousJet_one f x₀).symm +
    (3 * iteratedDeriv 3 f x₀ * ODE.autonomousJet f 1 x₀ ^ 2 +
      3 * iteratedDeriv 2 f x₀ * ODE.autonomousJet f 2 x₀) * deriv_autonomousJet_mul_self f 1 x₀ +
    (3 * iteratedDeriv 2 f x₀ * ODE.autonomousJet f 1 x₀) * deriv_autonomousJet_mul_self f 2 x₀ +
    deriv f x₀ * deriv_autonomousJet_mul_self f 3 x₀

/-- First equation of `(B)` along a scalar ODE solution: `u'(t) = f(u(t))`. -/
theorem iteratedDeriv_one_eq_of_autonomous {f u : ℝ → ℝ} {t : ℝ}
    (hu : HasDerivAt u (f (u t)) t) : iteratedDeriv 1 u t = f (u t) := by
  rw [iteratedDeriv_one, hu.deriv]

/-- Second equation of `(B)` along a scalar ODE solution: `u''(t) = f'(u(t)) * u'(t)`. -/
theorem iteratedDeriv_two_eq_of_autonomous {f u : ℝ → ℝ} {s : Set ℝ} {m : ℕ∞ω} {t : ℝ}
    (hs : IsOpen s) (hu : ∀ τ ∈ s, HasDerivAt u (f (u τ)) τ)
    (hf : ContDiff ℝ m f) (hm : (1 : ℕ∞ω) ≤ m) (ht : t ∈ s) :
    iteratedDeriv 2 u t = deriv f (u t) * iteratedDeriv 1 u t := by
  rw [ODE.iteratedDeriv_eq_autonomousJet_on hs hu hf (by simpa using hm) ht,
    ODE.iteratedDeriv_eq_autonomousJet_on hs hu hf (by simp) ht, autonomousJet_two_real]

/-- Third equation of `(B)` along a scalar ODE solution. -/
theorem iteratedDeriv_three_eq_of_autonomous {f u : ℝ → ℝ} {s : Set ℝ} {m : ℕ∞ω} {t : ℝ}
    (hs : IsOpen s) (hu : ∀ τ ∈ s, HasDerivAt u (f (u τ)) τ)
    (hf : ContDiff ℝ m f) (hm : (2 : ℕ∞ω) ≤ m) (ht : t ∈ s) :
    iteratedDeriv 3 u t =
      iteratedDeriv 2 f (u t) * iteratedDeriv 1 u t ^ 2 +
        deriv f (u t) * iteratedDeriv 2 u t := by
  rw [ODE.iteratedDeriv_eq_autonomousJet_on hs hu hf (by simpa using hm) ht,
    ODE.iteratedDeriv_eq_autonomousJet_on hs hu hf (by simp) ht,
    ODE.iteratedDeriv_eq_autonomousJet_on hs hu hf (by simpa using le_trans (by norm_cast) hm) ht,
    autonomousJet_three_real hf hm]

/-- Fourth equation of `(B)` along a scalar ODE solution. -/
theorem iteratedDeriv_four_eq_of_autonomous {f u : ℝ → ℝ} {s : Set ℝ} {m : ℕ∞ω} {t : ℝ}
    (hs : IsOpen s) (hu : ∀ τ ∈ s, HasDerivAt u (f (u τ)) τ)
    (hf : ContDiff ℝ m f) (hm : (3 : ℕ∞ω) ≤ m) (ht : t ∈ s) :
    iteratedDeriv 4 u t =
      iteratedDeriv 3 f (u t) * iteratedDeriv 1 u t ^ 3 +
        3 * iteratedDeriv 2 f (u t) * iteratedDeriv 1 u t * iteratedDeriv 2 u t +
        deriv f (u t) * iteratedDeriv 3 u t := by
  have hm1 : (1 : ℕ∞ω) ≤ m := le_trans (by norm_cast) hm
  have hm2 : (2 : ℕ∞ω) ≤ m := le_trans (by norm_cast) hm
  rw [ODE.iteratedDeriv_eq_autonomousJet_on hs hu hf (by simpa using hm) ht,
    ODE.iteratedDeriv_eq_autonomousJet_on hs hu hf (by simp) ht,
    ODE.iteratedDeriv_eq_autonomousJet_on hs hu hf (by simpa using hm1) ht,
    ODE.iteratedDeriv_eq_autonomousJet_on hs hu hf (by simpa using hm2) ht,
    autonomousJet_four_real hf hm]

/-- Fifth equation of `(B)` along a scalar ODE solution. -/
theorem iteratedDeriv_five_eq_of_autonomous {f u : ℝ → ℝ} {s : Set ℝ} {m : ℕ∞ω} {t : ℝ}
    (hs : IsOpen s) (hu : ∀ τ ∈ s, HasDerivAt u (f (u τ)) τ)
    (hf : ContDiff ℝ m f) (hm : (4 : ℕ∞ω) ≤ m) (ht : t ∈ s) :
    iteratedDeriv 5 u t =
      iteratedDeriv 4 f (u t) * iteratedDeriv 1 u t ^ 4 +
        6 * iteratedDeriv 3 f (u t) * iteratedDeriv 1 u t ^ 2 * iteratedDeriv 2 u t +
        3 * iteratedDeriv 2 f (u t) * iteratedDeriv 2 u t ^ 2 +
        4 * iteratedDeriv 2 f (u t) * iteratedDeriv 1 u t * iteratedDeriv 3 u t +
        deriv f (u t) * iteratedDeriv 4 u t := by
  have hm1 : (1 : ℕ∞ω) ≤ m := le_trans (by norm_cast) hm
  have hm2 : (2 : ℕ∞ω) ≤ m := le_trans (by norm_cast) hm
  have hm3 : (3 : ℕ∞ω) ≤ m := le_trans (by norm_cast) hm
  rw [ODE.iteratedDeriv_eq_autonomousJet_on hs hu hf (by simpa using hm) ht,
    ODE.iteratedDeriv_eq_autonomousJet_on hs hu hf (by simp) ht,
    ODE.iteratedDeriv_eq_autonomousJet_on hs hu hf (by simpa using hm1) ht,
    ODE.iteratedDeriv_eq_autonomousJet_on hs hu hf (by simpa using hm2) ht,
    ODE.iteratedDeriv_eq_autonomousJet_on hs hu hf (by simpa using hm3) ht,
    autonomousJet_five_real hf hm]

/-! ### 2. Temporal Smoothness Indicator -/

section TemporalSmoothnessIndicator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single-step temporal smoothness indicator `Tₙ` of order `k` at `uₙ` (`\ref{defTemporalSI}`).
-/
@[expose] def temporalSmoothnessStep (f : E → E) (k : ℕ) (uₙ : E) : Fin (k + 2) → E :=
  fun j ↦ ODE.autonomousJet f j.1 uₙ

/-- Defining formula for `temporalSmoothnessStep`. -/
theorem temporalSmoothnessStep_def (f : E → E) (k : ℕ) (uₙ : E) :
    temporalSmoothnessStep f k uₙ = fun j ↦ ODE.autonomousJet f j.1 uₙ := rfl

/-- Component evaluation of `temporalSmoothnessStep`. -/
@[simp] theorem temporalSmoothnessStep_apply (f : E → E) (k : ℕ) (uₙ : E) (j : Fin (k + 2)) :
    temporalSmoothnessStep f k uₙ j = ODE.autonomousJet f j.1 uₙ := rfl

/-- The `0`-th component of `temporalSmoothnessStep f k uₙ` is `uₙ`. -/
theorem temporalSmoothnessStep_zero (f : E → E) (k : ℕ) (uₙ : E) :
    temporalSmoothnessStep f k uₙ 0 = uₙ := by simp

/-- Full temporal smoothness indicator `T^k` of order `k` along `uSeq : Fin K → E`. -/
@[expose] def temporalSmoothnessIndicator (f : E → E) (k K : ℕ) (uSeq : Fin K → E) :
    Fin K → Fin (k + 2) → E := fun n ↦ temporalSmoothnessStep f k (uSeq n)

/-- Defining formula for `temporalSmoothnessIndicator`. -/
theorem temporalSmoothnessIndicator_def (f : E → E) (k K : ℕ) (uSeq : Fin K → E) :
    temporalSmoothnessIndicator f k K uSeq = fun n ↦ temporalSmoothnessStep f k (uSeq n) := rfl

/-- Step evaluation of `temporalSmoothnessIndicator`. -/
@[simp] theorem temporalSmoothnessIndicator_apply (f : E → E) (k K : ℕ) (uSeq : Fin K → E)
    (n : Fin K) :
    temporalSmoothnessIndicator f k K uSeq n = temporalSmoothnessStep f k (uSeq n) := rfl

/-- Exact agreement between `temporalSmoothnessStep f k uₙ` and iterated derivatives of the
local exact ODE solution `uTilde` starting at `uTilde tₙ = uₙ`. -/
theorem temporalSmoothnessStep_eq_iteratedDeriv {f : E → E} {uTilde : ℝ → E} {s : Set ℝ}
    {m : ℕ∞ω} {k : ℕ} {tₙ : ℝ} {uₙ : E} (hs : IsOpen s) (htₙ : tₙ ∈ s)
    (hu : ∀ τ ∈ s, HasDerivAt uTilde (f (uTilde τ)) τ) (hinit : uTilde tₙ = uₙ)
    (hf : ContDiff ℝ m f) (hm : (k : ℕ∞ω) ≤ m) (j : Fin (k + 2)) :
    temporalSmoothnessStep f k uₙ j = iteratedDeriv j.1 uTilde tₙ := by
  have hj : ((j.1 - 1 : ℕ) : ℕ∞ω) ≤ m := le_trans (Nat.cast_le.mpr (by omega)) hm
  rw [temporalSmoothnessStep_apply, ← hinit,
    ODE.iteratedDeriv_eq_autonomousJet_on hs hu hf hj htₙ]

/-- Agreement of `temporalSmoothnessIndicator` with exact iterated derivatives along local
solutions at grid points `tSeq n`. -/
theorem temporalSmoothnessIndicator_eq_iteratedDeriv {f : E → E} {K k : ℕ}
    {uSeq : Fin K → E} {tSeq : Fin K → ℝ} {uTildeSeq : Fin K → ℝ → E}
    {sSeq : Fin K → Set ℝ} {m : ℕ∞ω} (hs : ∀ n, IsOpen (sSeq n)) (ht : ∀ n, tSeq n ∈ sSeq n)
    (hu : ∀ n, ∀ τ ∈ sSeq n, HasDerivAt (uTildeSeq n) (f (uTildeSeq n τ)) τ)
    (hinit : ∀ n, uTildeSeq n (tSeq n) = uSeq n) (hf : ContDiff ℝ m f) (hm : (k : ℕ∞ω) ≤ m)
    (n : Fin K) (j : Fin (k + 2)) :
    temporalSmoothnessIndicator f k K uSeq n j = iteratedDeriv j.1 (uTildeSeq n) (tSeq n) :=
  temporalSmoothnessStep_eq_iteratedDeriv (hs n) (ht n) (hu n) (hinit n) hf hm j

end TemporalSmoothnessIndicator

/-! ### 3. Linear Inhomogeneous Higher-Order ODE Structure -/

section LinearInhomogeneousBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Inductive lower-order forcing vector field `A_k` for `J_{k+1}(v) = A_k + Dv(J_k(v))`
in a general Banach space `E`. -/
@[expose] def odeLowerJetForcingVec (v : E → E) : ℕ → E → E
  | 0 => fun _ ↦ 0
  | 1 => fun _ ↦ 0
  | k + 2 => fun x ↦ fderiv ℝ (odeLowerJetForcingVec v (k + 1)) x (v x) +
      fderiv ℝ (fderiv ℝ v) x (v x) (ODE.autonomousJet v (k + 1) x)

/-- Exact linear decomposition `J_{k+1}(v)(x) = A_k(x) + Dv(x)(J_k(v)(x))` for `k ≥ 1`. -/
theorem autonomousJet_succ_linear {v : E → E} {m : ℕ∞ω} {k : ℕ} (hk : 1 ≤ k)
    (hv : ContDiff ℝ m v) (hm : (k : ℕ∞ω) ≤ m) (x : E) :
    ODE.autonomousJet v (k + 1) x =
      odeLowerJetForcingVec v k x + fderiv ℝ v x (ODE.autonomousJet v k x) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk; revert hm
  induction r generalizing x with
  | zero =>
    intro _; change ODE.autonomousJet v 2 x = 0 + fderiv ℝ v x (ODE.autonomousJet v 1 x)
    rw [zero_add, ODE.autonomousJet_two, ODE.autonomousJet_one]
  | succ r ih =>
    intro hm
    have hm_prev : ((r + 1 : ℕ) : ℕ∞ω) ≤ m := le_trans (Nat.cast_le.mpr (by omega)) hm
    have hfun : ∀ y, ODE.autonomousJet v (r + 1 + 1) y =
        odeLowerJetForcingVec v (r + 1) y + fderiv ℝ v y (ODE.autonomousJet v (r + 1) y) :=
      fun y ↦ ih y hm_prev
    have hfv : ContDiff ℝ 1 (fderiv ℝ v) := by
      have h' : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞ω) v :=
        hv.of_le (le_trans (Nat.cast_le.mpr (by omega)) hm)
      simpa using h'.fderiv_right le_rfl
    have hclm := ((hfv.differentiable one_ne_zero) x).hasFDerivAt.clm_apply
      (ODE.differentiable_autonomousJet (hv.of_le hm_prev) x).hasFDerivAt
    have hA_diff : DifferentiableAt ℝ (odeLowerJetForcingVec v (r + 1)) x := by
      have hA_eq : odeLowerJetForcingVec v (r + 1) = fun y ↦ ODE.autonomousJet v (r + 1 + 1) y -
          fderiv ℝ v y (ODE.autonomousJet v (r + 1) y) :=
        funext fun y ↦ eq_sub_of_add_eq (hfun y).symm
      rw [hA_eq]
      exact (ODE.differentiable_autonomousJet (hv.of_le hm) x).sub hclm.differentiableAt
    have hLHS :=
      (hA_diff.hasFDerivAt.add hclm).congr_of_eventuallyEq (Filter.Eventually.of_forall hfun)
    rw [show r + 1 + 1 + 1 = (r + 1 + 1) + 1 by omega, ODE.autonomousJet_succ, hLHS.fderiv]
    simp only [odeLowerJetForcingVec, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ← ODE.autonomousJet_succ]; abel

/-- General Banach-space inductive theorem: along `u'(t) = v(u(t))` on open `s`, for `k ≥ 1`,
`HasDerivAt (iteratedDeriv k u) (A_k(u t) + Dv(u t)(iteratedDeriv k u t)) t`. -/
theorem iteratedDeriv_autonomous_succ_linear {v : E → E} {u : ℝ → E} {s : Set ℝ} {m : ℕ∞ω}
    {k : ℕ} (hk : 1 ≤ k) (hs : IsOpen s) (hu : ∀ τ ∈ s, HasDerivAt u (v (u τ)) τ)
    (hv : ContDiff ℝ m v) (hm : (k : ℕ∞ω) ≤ m) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (iteratedDeriv k u)
      (odeLowerJetForcingVec v k (u t) + fderiv ℝ v (u t) (iteratedDeriv k u t)) t := by
  have hu_k : ContDiffOn ℝ (1 : ℕ∞ω) (iteratedDeriv k u) s := by
    simpa [Nat.add_sub_cancel_left] using contDiffOn_iteratedDeriv_of_isOpen hs (n := k + 1)
      (j := k) (Nat.le_succ k) (ODE.contDiffOn_of_hasDerivAt_autonomous hs hu (hv.of_le hm))
  have hderiv : HasDerivAt (iteratedDeriv k u) (iteratedDeriv (k + 1) u t) t := by
    rw [iteratedDeriv_succ]
    exact ((hu_k.differentiableOn one_ne_zero).differentiableAt (hs.mem_nhds ht)).hasDerivAt
  have hk_jet := ODE.iteratedDeriv_eq_autonomousJet_on (n := k) hs hu hv
    (le_trans (Nat.cast_le.mpr (Nat.sub_le k 1)) hm) ht
  have hk1_jet := ODE.iteratedDeriv_eq_autonomousJet_on (n := k + 1) hs hu hv
    (by simpa using hm) ht
  rwa [hk1_jet, autonomousJet_succ_linear hk hv hm (u t), ← hk_jet] at hderiv

end LinearInhomogeneousBanach

section ScalarLowerForcingPolynomial

private def diffOrderList : List ℕ → List (List ℕ)
  | [] => []
  | a :: as => ((a + 1) :: as) :: (diffOrderList as).map (fun as' ↦ a :: as')

private def odeLowerForcingTerms : ℕ → List (List ℕ × List ℕ)
  | 0 => [] | 1 => []
  | k + 2 => ([2], [1, k + 1]) :: ((odeLowerForcingTerms (k + 1)).flatMap fun p ↦
      ((diffOrderList p.1).map fun ms' ↦ (ms', 1 :: p.2)) ++
        ((diffOrderList p.2).map fun js' ↦ (p.1, js')))

/-- Inductive lower-order forcing polynomial `odeLowerJetForcing k df z`, combining products of
`df r` (`2 ≤ r ≤ k`) and lower derivatives `z j` (`1 ≤ j < k`). -/
def odeLowerJetForcing (k : ℕ) (df z : ℕ → ℝ) : ℝ :=
  ((odeLowerForcingTerms k).map fun p ↦ (p.1.map df).prod * (p.2.map z).prod).sum

/-- At order `k = 0`, the lower-order forcing polynomial vanishes: `A₀ = 0`. -/
theorem odeLowerJetForcing_zero (df z : ℕ → ℝ) : odeLowerJetForcing 0 df z = 0 := by
  unfold odeLowerJetForcing odeLowerForcingTerms; rfl

/-- At order `k = 1`, the lower-order forcing polynomial vanishes: `A₁ = 0`. -/
theorem odeLowerJetForcing_one (df z : ℕ → ℝ) : odeLowerJetForcing 1 df z = 0 := by
  unfold odeLowerJetForcing odeLowerForcingTerms; rfl

/-- At order `k = 2`, `odeLowerJetForcing 2 df z = df 2 * (z 1)^2`. -/
theorem odeLowerJetForcing_two (df z : ℕ → ℝ) : odeLowerJetForcing 2 df z = df 2 * z 1 ^ 2 := by
  have h1 : odeLowerForcingTerms 1 = [] := rfl
  unfold odeLowerJetForcing odeLowerForcingTerms; rw [h1]
  simp only [List.flatMap_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    List.sum_cons, List.sum_nil, mul_one, add_zero]; ring

private lemma diffOrderList_bounds (lo hi : ℕ) {xs : List ℕ} (hxs : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) :
    ∀ xs' ∈ diffOrderList xs, ∀ x ∈ xs', lo ≤ x ∧ x ≤ hi + 1 := by
  induction xs with
  | nil => simp [diffOrderList]
  | cons a as ih =>
    intro xs' hxs' x hx
    simp only [diffOrderList, List.mem_cons, List.mem_map] at hxs'
    rcases hxs' with rfl | ⟨as', has', rfl⟩ <;> simp only [List.mem_cons] at hx
    · rcases hx with hxa | hx
      · have := hxs a List.mem_cons_self; omega
      · have := hxs x (List.mem_cons_of_mem a hx); omega
    · rcases hx with hxa | hx
      · have := hxs a List.mem_cons_self; omega
      · exact ih (fun y hy ↦ hxs y (List.mem_cons_of_mem a hy)) as' has' x hx

private lemma odeLowerForcingTerms_bounds (k : ℕ) :
    ∀ p ∈ odeLowerForcingTerms k,
      (∀ r ∈ p.1, 2 ≤ r ∧ r ≤ k) ∧ (∀ j ∈ p.2, 1 ≤ j ∧ j < k) := by
  induction k with
  | zero => simp [odeLowerForcingTerms]
  | succ k ih =>
    cases k with
    | zero => simp [odeLowerForcingTerms]
    | succ k =>
      intro p hp
      simp only [odeLowerForcingTerms, List.mem_cons, List.mem_flatMap, List.mem_append,
        List.mem_map] at hp
      rcases hp with rfl | ⟨q, hq, hpq⟩
      · refine ⟨fun r hr ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega,
          fun j hj ↦ ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> omega
      · have hq_b := ih q hq
        rcases hpq with ⟨ms', hms', rfl⟩ | ⟨js', hjs', rfl⟩
        · refine ⟨diffOrderList_bounds 2 (k + 1) hq_b.1 ms' hms', fun j hj ↦ ?_⟩
          simp only [List.mem_cons] at hj; rcases hj with rfl | hj
          · omega
          · have := hq_b.2 j hj; omega
        · refine ⟨fun r hr ↦ by have := hq_b.1 r hr; omega, fun j hj ↦ ?_⟩
          have := diffOrderList_bounds 1 k (fun i hi ↦ by have := hq_b.2 i hi; omega)
            js' hjs' j hj
          omega

/-- Genuine lower-order independence: `odeLowerJetForcing k df z` depends ONLY on `df r` for
`2 ≤ r ≤ k` and `z j` for `1 ≤ j < k` (completely independent of `z k`). -/
theorem odeLowerJetForcing_indep {k : ℕ} {df₁ df₂ z₁ z₂ : ℕ → ℝ}
    (hdf : ∀ r, 2 ≤ r → r ≤ k → df₁ r = df₂ r) (hz : ∀ j, 1 ≤ j → j < k → z₁ j = z₂ j) :
    odeLowerJetForcing k df₁ z₁ = odeLowerJetForcing k df₂ z₂ := by
  simp only [odeLowerJetForcing]; congr 1; apply List.map_congr_left; intro p hp
  have hb := odeLowerForcingTerms_bounds k p hp
  rw [List.map_congr_left fun r hr ↦ hdf r (hb.1 r hr).1 (hb.1 r hr).2,
    List.map_congr_left fun j hj ↦ hz j (hb.2 j hj).1 (hb.2 j hj).2]

private lemma list_mul_sum (a : ℝ) : ∀ l : List ℝ, a * l.sum = (l.map (a * ·)).sum
  | [] => by simp | b :: bs => by simp [mul_add, list_mul_sum a bs]

private lemma list_sum_mul (l : List ℝ) (a : ℝ) : l.sum * a = (l.map (· * a)).sum := by
  induction l with | nil => simp | cons b bs ih => simp [add_mul, ih]

private lemma hasDerivAt_prod_diffOrderList_mul {g : ℕ → ℝ → ℝ} {g' : ℕ → ℝ} {c x : ℝ}
    (xs : List ℕ) (hd : ∀ a ∈ xs, HasDerivAt (g a) (g' a) x)
    (hc : ∀ a ∈ xs, g' a * c = g (a + 1) x) :
    ∃ D : ℝ, HasDerivAt (fun y ↦ (xs.map fun a ↦ g a y).prod) D x ∧
      D * c = ((diffOrderList xs).map fun xs' ↦ (xs'.map fun a ↦ g a x).prod).sum := by
  induction xs with
  | nil => exact ⟨0, hasDerivAt_const x (1 : ℝ), by simp [diffOrderList]⟩
  | cons a as ih =>
    obtain ⟨D_as, hD_as, hsum_as⟩ := ih
      (fun b hb ↦ hd b (List.mem_cons_of_mem a hb))
      (fun b hb ↦ hc b (List.mem_cons_of_mem a hb))
    refine ⟨g' a * (as.map fun b ↦ g b x).prod + g a x * D_as,
      ((hd a List.mem_cons_self).mul hD_as).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl), ?_⟩
    calc (g' a * (as.map fun b ↦ g b x).prod + g a x * D_as) * c
        = (g' a * c) * (as.map fun b ↦ g b x).prod + g a x * (D_as * c) := by ring
      _ = ((diffOrderList (a :: as)).map fun xs' ↦ (xs'.map fun b ↦ g b x).prod).sum := by
          rw [hc a List.mem_cons_self, hsum_as]
          simp only [diffOrderList, List.map_cons, List.prod_cons, List.sum_cons,
            List.map_map, Function.comp_def, list_mul_sum]

private lemma hasDerivAt_forcingTerms_sum {f : ℝ → ℝ} {m : ℕ∞ω} {k : ℕ} {x : ℝ}
    (hf : ContDiff ℝ m f) (hm : ((k + 1 : ℕ) : ℕ∞ω) ≤ m) :
    ∀ ts : List (List ℕ × List ℕ),
      (∀ p ∈ ts, (∀ r ∈ p.1, 2 ≤ r ∧ r ≤ k) ∧ (∀ j ∈ p.2, 1 ≤ j ∧ j < k)) →
      ∃ D : ℝ, HasDerivAt (fun y ↦ (ts.map fun p ↦ (p.1.map fun r ↦ iteratedDeriv r f y).prod *
        (p.2.map fun j ↦ ODE.autonomousJet f j y).prod).sum) D x ∧
        D * f x = ((ts.flatMap fun p ↦ ((diffOrderList p.1).map fun ms' ↦ (ms', 1 :: p.2)) ++
          ((diffOrderList p.2).map fun js' ↦ (p.1, js'))).map fun p ↦
          (p.1.map fun r ↦ iteratedDeriv r f x).prod *
            (p.2.map fun j ↦ ODE.autonomousJet f j x).prod).sum := by
  intro ts hts
  induction ts with
  | nil => exact ⟨0, by simpa using hasDerivAt_const x (0 : ℝ), by simp⟩
  | cons p ps ih =>
    have hp := hts p List.mem_cons_self
    obtain ⟨D_ps, hD_ps, hsum_ps⟩ := ih fun q hq ↦ hts q (List.mem_cons_of_mem p hq)
    obtain ⟨D1, hD1, hsum1⟩ := hasDerivAt_prod_diffOrderList_mul (c := 1)
      (g := fun r y ↦ iteratedDeriv r f y) (g' := fun r ↦ iteratedDeriv (r + 1) f x) p.1
      (fun r hr ↦ hasDerivAt_iteratedDeriv_of_lt r hf
        (lt_of_lt_of_le (by norm_cast; have := (hp.1 r hr).2; omega) hm) x) (fun _ _ ↦ mul_one _)
    obtain ⟨D2, hD2, hsum2⟩ := hasDerivAt_prod_diffOrderList_mul (c := f x)
      (g := fun j y ↦ ODE.autonomousJet f j y) (g' := fun j ↦ deriv (ODE.autonomousJet f j) x) p.2
      (fun j hj ↦ hasDerivAt_autonomousJet_real j hf
        (le_trans (by norm_cast; have := (hp.2 j hj).2; omega) hm) x)
      (fun j _ ↦ deriv_autonomousJet_mul_self f j x)
    let P1 := (p.1.map fun r ↦ iteratedDeriv r f x).prod
    let P2 := (p.2.map fun j ↦ ODE.autonomousJet f j x).prod
    refine ⟨D1 * P2 + P1 * D2 + D_ps,
      ((hD1.mul hD2).add hD_ps).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl), ?_⟩
    have h1' : (D1 * P2) * f x = (((diffOrderList p.1).map fun ms' ↦ (ms', 1 :: p.2)).map
        fun q ↦ (q.1.map fun r ↦ iteratedDeriv r f x).prod *
          (q.2.map fun j ↦ ODE.autonomousJet f j x).prod).sum := by
      calc (D1 * P2) * f x = (D1 * 1) * (f x * P2) := by ring
        _ = ((diffOrderList p.1).map fun ms' ↦ (ms'.map fun r ↦ iteratedDeriv r f x).prod).sum *
              ((1 :: p.2).map fun j ↦ ODE.autonomousJet f j x).prod := by
            rw [hsum1, List.map_cons, List.prod_cons, ODE.autonomousJet_one]
        _ = _ := by rw [list_sum_mul]; simp only [List.map_map, Function.comp_def]
    have h2' : (P1 * D2) * f x = (((diffOrderList p.2).map fun js' ↦ (p.1, js')).map
        fun q ↦ (q.1.map fun r ↦ iteratedDeriv r f x).prod *
          (q.2.map fun j ↦ ODE.autonomousJet f j x).prod).sum := by
      rw [mul_assoc, hsum2, list_mul_sum]; simp only [List.map_map, Function.comp_def, P1]
    calc (D1 * P2 + P1 * D2 + D_ps) * f x = (D1 * P2) * f x + (P1 * D2) * f x + D_ps * f x := by
          ring
      _ = _ := by rw [h1', h2', hsum_ps]; simp [List.flatMap_cons, List.map_append,
          List.sum_append, add_assoc]

/-- Pointwise scalar jet decomposition into `odeLowerJetForcing` and `f'(x) * J_k(f)(x)`. -/
theorem autonomousJet_succ_poly_linear {f : ℝ → ℝ} {m : ℕ∞ω} {k : ℕ} (hk : 1 ≤ k)
    (hf : ContDiff ℝ m f) (hm : (k : ℕ∞ω) ≤ m) (x : ℝ) :
    ODE.autonomousJet f (k + 1) x =
      odeLowerJetForcing k (fun r ↦ iteratedDeriv r f x) (fun j ↦ ODE.autonomousJet f j x) +
        deriv f x * ODE.autonomousJet f k x := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk; revert hm
  induction r generalizing x with
  | zero => intro _; rw [zero_add, odeLowerJetForcing_one, zero_add, autonomousJet_two_real]
  | succ r ih =>
    intro hm
    have hm_prev : ((r + 1 : ℕ) : ℕ∞ω) ≤ m := le_trans (Nat.cast_le.mpr (by omega)) hm
    have hfun : ∀ y, ODE.autonomousJet f (r + 1 + 1) y = odeLowerJetForcing (r + 1)
        (fun q ↦ iteratedDeriv q f y) (fun j ↦ ODE.autonomousJet f j y) +
        deriv f y * ODE.autonomousJet f (r + 1) y := fun y ↦ ih y hm_prev
    obtain ⟨D_A, hD_A, hsum_A⟩ := hasDerivAt_forcingTerms_sum hf hm
      (odeLowerForcingTerms (r + 1)) (odeLowerForcingTerms_bounds (r + 1))
    have hf1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
      rw [← iteratedDeriv_one]
      exact hasDerivAt_iteratedDeriv_of_lt 1 hf (lt_of_lt_of_le (by norm_cast; omega) hm) x
    have htot :=
      (hD_A.add (hf1.mul (hasDerivAt_autonomousJet_real (r + 1) hf hm_prev x)))
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall hfun)
    rw [show r + 1 + 1 + 1 = (r + 1 + 1) + 1 by omega,
      ← deriv_autonomousJet_mul_self f (r + 1 + 1) x, htot.deriv]
    have hcross : iteratedDeriv 2 f x * ODE.autonomousJet f (r + 1) x * f x =
        iteratedDeriv 2 f x * (ODE.autonomousJet f 1 x * ODE.autonomousJet f (r + 1) x) := by
      rw [ODE.autonomousJet_one]; ring
    have hmain : deriv f x * deriv (ODE.autonomousJet f (r + 1)) x * f x =
        deriv f x * ODE.autonomousJet f (r + 1 + 1) x := by
      rw [mul_assoc, deriv_autonomousJet_mul_self f (r + 1) x]
    calc (D_A + (iteratedDeriv 2 f x * ODE.autonomousJet f (r + 1) x +
          deriv f x * deriv (ODE.autonomousJet f (r + 1)) x)) * f x
        = iteratedDeriv 2 f x * ODE.autonomousJet f (r + 1) x * f x + D_A * f x +
            deriv f x * deriv (ODE.autonomousJet f (r + 1)) x * f x := by ring
      _ = _ := by rw [hcross, hsum_A, hmain]; simp [odeLowerJetForcing, odeLowerForcingTerms,
          add_assoc]

/-- Equivalence on `ℝ` between `odeLowerJetForcingVec` and `odeLowerJetForcing`. -/
theorem odeLowerJetForcingVec_eq_odeLowerJetForcing {f : ℝ → ℝ} {m : ℕ∞ω} {k : ℕ}
    (hk : 1 ≤ k) (hf : ContDiff ℝ m f) (hm : (k : ℕ∞ω) ≤ m) (x : ℝ) :
    odeLowerJetForcingVec f k x =
      odeLowerJetForcing k (fun r ↦ iteratedDeriv r f x) (fun j ↦ ODE.autonomousJet f j x) := by
  have h1 := autonomousJet_succ_linear hk hf hm x
  have h2 := autonomousJet_succ_poly_linear hk hf hm x
  rw [fderiv_real_apply] at h1; linarith

/-- Scalar linear inhomogeneous ODE along `u'(t) = f(u(t))`:
`HasDerivAt (iteratedDeriv k u) (A_k t + deriv f (u t) * iteratedDeriv k u t) t`, where
`A_k t` is genuinely independent of `iteratedDeriv k u t`. -/
theorem iteratedDeriv_autonomous_succ_poly_linear {f u : ℝ → ℝ} {s : Set ℝ} {m : ℕ∞ω}
    {k : ℕ} (hk : 1 ≤ k) (hs : IsOpen s) (hu : ∀ τ ∈ s, HasDerivAt u (f (u τ)) τ)
    (hf : ContDiff ℝ m f) (hm : (k : ℕ∞ω) ≤ m) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (iteratedDeriv k u)
      (odeLowerJetForcing k (fun r ↦ iteratedDeriv r f (u t)) (fun j ↦ iteratedDeriv j u t) +
        deriv f (u t) * iteratedDeriv k u t) t := by
  have hvec := iteratedDeriv_autonomous_succ_linear hk hs hu hf hm ht
  rw [fderiv_real_apply, odeLowerJetForcingVec_eq_odeLowerJetForcing hk hf hm (u t)] at hvec
  have heq : odeLowerJetForcing k (fun r ↦ iteratedDeriv r f (u t))
        (fun j ↦ ODE.autonomousJet f j (u t)) =
      odeLowerJetForcing k (fun r ↦ iteratedDeriv r f (u t)) (fun j ↦ iteratedDeriv j u t) :=
    odeLowerJetForcing_indep (fun _ _ _ ↦ rfl) fun j _ hjk ↦
      (ODE.iteratedDeriv_eq_autonomousJet_on (n := j) hs hu hf
        (le_trans (Nat.cast_le.mpr (by omega)) hm) ht).symm
  rwa [heq] at hvec

end ScalarLowerForcingPolynomial

/-! ### 4. Integrating Factor and Non-Stiff Local Growth Bound -/

section IntegratingFactorAndGrowth

/-- Integrating-factor representation for `z'(t) = A(t) + c(t) * z(t)` on `[tₙ, tₙ₁]`
with `HasDerivWithinAt`. -/
theorem eq_integratingFactor_of_hasDerivWithinAt {A c z : ℝ → ℝ} {tₙ tₙ₁ t : ℝ}
    (ht : t ∈ Set.Icc tₙ tₙ₁) (hA : ContinuousOn A (Set.Icc tₙ tₙ₁))
    (hc : ContinuousOn c (Set.Icc tₙ tₙ₁))
    (hz : ∀ s ∈ Set.Icc tₙ tₙ₁, HasDerivWithinAt z (A s + c s * z s) (Set.Icc tₙ tₙ₁) s) :
    z t = z tₙ * Real.exp (∫ s in tₙ..t, c s) +
      ∫ s in tₙ..t, A s * Real.exp (∫ ξ in s..t, c ξ) := by
  rcases eq_or_lt_of_le ht.1 with rfl | _
  · simp
  have ht_sub : Set.Icc tₙ t ⊆ Set.Icc tₙ tₙ₁ := Set.Icc_subset_Icc_right ht.2
  have hc_sub : ContinuousOn c (Set.Icc tₙ t) := hc.mono ht_sub
  have hc_int : ∀ a b, a ∈ Set.Icc tₙ t → b ∈ Set.Icc tₙ t →
      IntervalIntegrable c MeasureTheory.volume a b := fun a b ha hb ↦ by
    rcases le_total a b with hab | hab
    · exact (hc_sub.mono (Set.Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab
    · exact ((hc_sub.mono (Set.Icc_subset_Icc hb.1 ha.2)).intervalIntegrable_of_Icc hab).symm
  let Φ : ℝ → ℝ := fun x ↦ ∫ ξ in tₙ..x, c ξ
  have hΦ_cont : ContinuousOn Φ (Set.Icc tₙ t) := by
    rw [← Set.uIcc_of_le ht.1]
    exact intervalIntegral.continuousOn_primitive_interval
      (by rw [Set.uIcc_of_le ht.1]; exact hc_sub.integrableOn_Icc)
  have hz_cont : ContinuousOn z (Set.Icc tₙ t) :=
    fun s hs ↦ (hz s (ht_sub hs)).continuousWithinAt.mono ht_sub
  have hprod_cont : ContinuousOn (fun x ↦ z x * Real.exp (-Φ x)) (Set.Icc tₙ t) :=
    hz_cont.mul (Real.continuous_exp.comp_continuousOn hΦ_cont.neg)
  have hint_integrand :
      IntervalIntegrable (fun s ↦ A s * Real.exp (-Φ s)) MeasureTheory.volume tₙ t :=
    ((hA.mono ht_sub).mul (Real.continuous_exp.comp_continuousOn
      hΦ_cont.neg)).intervalIntegrable_of_Icc ht.1
  have hderiv_Ioo : ∀ s ∈ Set.Ioo tₙ t,
      HasDerivAt (fun x ↦ z x * Real.exp (-Φ x)) (A s * Real.exp (-Φ s)) s := by
    intro s hs
    have hs_nhds : Set.Icc tₙ tₙ₁ ∈ nhds s :=
      Icc_mem_nhds (lt_of_le_of_lt le_rfl hs.1) (lt_of_lt_of_le hs.2 ht.2)
    have hzs := (hz s (ht_sub (Set.Ioo_subset_Icc_self hs))).hasDerivAt hs_nhds
    have hΦ_s : HasDerivAt Φ (c s) s :=
      intervalIntegral.integral_hasDerivAt_right
        (hc_int tₙ s ⟨le_rfl, ht.1⟩ (Set.Ioo_subset_Icc_self hs))
        ((hc.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s
          ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩) (hc.continuousAt hs_nhds)
    have hexp_s : HasDerivAt (fun x ↦ Real.exp (-Φ x)) (-c s * Real.exp (-Φ s)) s := by
      convert hΦ_s.neg.exp using 1; dsimp; ring
    convert hzs.mul hexp_s using 1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    ht.1 hprod_cont hderiv_Ioo hint_integrand
  have hΦ_tn : Φ tₙ = 0 := intervalIntegral.integral_same
  rw [hΦ_tn, neg_zero, Real.exp_zero, mul_one] at hftc
  have hzt : z t = z tₙ * Real.exp (Φ t) +
      (∫ s in tₙ..t, A s * Real.exp (-Φ s)) * Real.exp (Φ t) := by
    have h1 := congrArg (· * Real.exp (Φ t)) hftc
    rw [sub_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h1
    linarith
  rw [hzt, ← intervalIntegral.integral_mul_const]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs_Icc : s ∈ Set.Icc tₙ t := by simpa [Set.uIcc_of_le ht.1] using hs
  have h_adj := intervalIntegral.integral_add_adjacent_intervals
    (hc_int tₙ s ⟨le_rfl, ht.1⟩ hs_Icc) (hc_int s t hs_Icc ⟨ht.1, le_rfl⟩)
  rw [mul_assoc, ← Real.exp_add]; congr 2; linarith

/-- Integrating-factor representation for `z'(t) = A(t) + c(t) * z(t)` on `[tₙ, tₙ₁]`
with `HasDerivAt`. -/
theorem eq_integratingFactor_of_hasDerivAt {A c z : ℝ → ℝ} {tₙ tₙ₁ t : ℝ}
    (ht : t ∈ Set.Icc tₙ tₙ₁) (hA : ContinuousOn A (Set.Icc tₙ tₙ₁))
    (hc : ContinuousOn c (Set.Icc tₙ tₙ₁))
    (hz : ∀ s ∈ Set.Icc tₙ tₙ₁, HasDerivAt z (A s + c s * z s) s) :
    z t = z tₙ * Real.exp (∫ s in tₙ..t, c s) +
      ∫ s in tₙ..t, A s * Real.exp (∫ ξ in s..t, c ξ) :=
  eq_integratingFactor_of_hasDerivWithinAt ht hA hc fun s hs ↦ (hz s hs).hasDerivWithinAt

/-- Non-stiff local growth bound on `[tₙ, tₙ₁]` (`chapter02.tex:71`):
`|z t| ≤ |z tₙ| * exp (M_c * (t - tₙ)) + M_A * (t - tₙ) * exp (M_c * (t - tₙ))`. -/
theorem abs_le_nonstiff_growth_bound {A c z : ℝ → ℝ} {tₙ tₙ₁ t M_c M_A : ℝ}
    (ht : t ∈ Set.Icc tₙ tₙ₁) (hA : ContinuousOn A (Set.Icc tₙ tₙ₁))
    (hc : ContinuousOn c (Set.Icc tₙ tₙ₁))
    (hz : ∀ s ∈ Set.Icc tₙ tₙ₁, HasDerivAt z (A s + c s * z s) s)
    (hMc : ∀ ξ ∈ Set.Icc tₙ tₙ₁, |c ξ| ≤ M_c) (hMA : ∀ s ∈ Set.Icc tₙ tₙ₁, |A s| ≤ M_A) :
    |z t| ≤ |z tₙ| * Real.exp (M_c * (t - tₙ)) + M_A * (t - tₙ) * Real.exp (M_c * (t - tₙ)) := by
  have hMc_nonneg : 0 ≤ M_c := le_trans (abs_nonneg (c tₙ)) (hMc tₙ ⟨le_rfl, le_trans ht.1 ht.2⟩)
  rw [eq_integratingFactor_of_hasDerivAt ht hA hc hz]
  have hc_sub : ∀ a b, a ∈ Set.Icc tₙ t → b ∈ Set.Icc tₙ t → a ≤ b →
      ∫ ξ in a..b, c ξ ≤ M_c * (b - a) := fun a b ha hb hab ↦ by
    have hsub : Set.Icc a b ⊆ Set.Icc tₙ tₙ₁ := Set.Icc_subset_Icc ha.1 (le_trans hb.2 ht.2)
    have hmono := intervalIntegral.integral_mono_on hab
      ((hc.mono hsub).intervalIntegrable_of_Icc hab)
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      fun ξ hξ ↦ le_trans (le_abs_self (c ξ)) (hMc ξ (hsub hξ))
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
  have hterm1 : |z tₙ * Real.exp (∫ s in tₙ..t, c s)| ≤ |z tₙ| * Real.exp (M_c * (t - tₙ)) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (hc_sub tₙ t ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1)) (abs_nonneg _)
  have hcont_exp : ContinuousOn (fun s ↦ Real.exp (∫ ξ in s..t, c ξ)) (Set.Icc tₙ t) := by
    have hc_t := hc.mono (Set.Icc_subset_Icc_right ht.2)
    have hprim : ContinuousOn (fun s ↦ ∫ ξ in tₙ..s, c ξ) (Set.Icc tₙ t) := by
      rw [← Set.uIcc_of_le ht.1]
      exact intervalIntegral.continuousOn_primitive_interval
        (by rw [Set.uIcc_of_le ht.1]; exact hc_t.integrableOn_Icc)
    refine Real.continuous_exp.comp_continuousOn
      (((continuousOn_const (c := ∫ ξ in tₙ..t, c ξ)).sub hprim).congr fun s hs ↦ ?_)
    have h1 : IntervalIntegrable c MeasureTheory.volume tₙ s :=
      (hc.mono (Set.Icc_subset_Icc_right (le_trans hs.2 ht.2))).intervalIntegrable_of_Icc hs.1
    have h2 : IntervalIntegrable c MeasureTheory.volume s t :=
      (hc.mono (Set.Icc_subset_Icc hs.1 ht.2)).intervalIntegrable_of_Icc hs.2
    rw [Pi.sub_apply]
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hnorm_le : |∫ s in tₙ..t, A s * Real.exp (∫ ξ in s..t, c ξ)| ≤
      ∫ s in tₙ..t, |A s * Real.exp (∫ ξ in s..t, c ξ)| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := fun s ↦ A s * Real.exp (∫ ξ in s..t, c ξ)) ht.1
  have hint_abs : IntervalIntegrable (fun s ↦ |A s * Real.exp (∫ ξ in s..t, c ξ)|)
      MeasureTheory.volume tₙ t :=
    (((hA.mono (Set.Icc_subset_Icc_right ht.2)).mul
      hcont_exp).abs).intervalIntegrable_of_Icc ht.1
  have hmono : ∫ s in tₙ..t, |A s * Real.exp (∫ ξ in s..t, c ξ)| ≤
      ∫ _ in tₙ..t, M_A * Real.exp (M_c * (t - tₙ)) := by
    refine intervalIntegral.integral_mono_on ht.1 hint_abs
      (intervalIntegrable_const (μ := MeasureTheory.volume)) fun s hs ↦ ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hMA_s := hMA s (Set.Icc_subset_Icc_right ht.2 hs)
    have hexp_s : Real.exp (∫ ξ in s..t, c ξ) ≤ Real.exp (M_c * (t - tₙ)) :=
      Real.exp_le_exp.mpr <| le_trans (hc_sub s t hs ⟨ht.1, le_rfl⟩ hs.2)
        (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hMc_nonneg)
    exact mul_le_mul hMA_s hexp_s (Real.exp_pos _).le (le_trans (abs_nonneg _) hMA_s)
  have hterm2_int : ∫ s in tₙ..t, |A s * Real.exp (∫ ξ in s..t, c ξ)| ≤
      M_A * (t - tₙ) * Real.exp (M_c * (t - tₙ)) := by
    refine le_trans hmono ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]; exact le_of_eq (by ring)
  exact le_trans (abs_add_le _ _) (add_le_add hterm1 (le_trans hnorm_le hterm2_int))

private lemma continuousOn_list_prod {s : Set ℝ} {g : ℕ → ℝ → ℝ} (xs : List ℕ)
    (hg : ∀ a ∈ xs, ContinuousOn (g a) s) :
    ContinuousOn (fun y ↦ (xs.map fun a ↦ g a y).prod) s := by
  induction xs with
  | nil => simpa using continuousOn_const
  | cons a as ih => exact ((hg a List.mem_cons_self).mul
      (ih fun b hb ↦ hg b (List.mem_cons_of_mem a hb))).congr fun _ _ ↦ rfl

private lemma continuousOn_odeLowerJetForcing {f u : ℝ → ℝ} {s : Set ℝ} {m : ℕ∞ω}
    {k : ℕ} {tₙ tₙ₁ : ℝ} (hs : IsOpen s) (hIcc : Set.Icc tₙ tₙ₁ ⊆ s)
    (hu : ∀ τ ∈ s, HasDerivAt u (f (u τ)) τ) (hf : ContDiff ℝ m f) (hm : (k : ℕ∞ω) ≤ m) :
    ContinuousOn (fun τ ↦ odeLowerJetForcing k (fun r ↦ iteratedDeriv r f (u τ))
      (fun j ↦ iteratedDeriv j u τ)) (Set.Icc tₙ tₙ₁) := by
  have hu_cont := ODE.contDiffOn_of_hasDerivAt_autonomous hs hu (hf.of_le hm)
  have hu_cont_j : ∀ j ≤ k, ContinuousOn (iteratedDeriv j u) (Set.Icc tₙ tₙ₁) := fun j hj ↦
    (contDiffOn_iteratedDeriv_of_isOpen hs (by omega) hu_cont).continuousOn.mono hIcc
  have hf_cont_r : ∀ r ≤ k, ContinuousOn (fun τ ↦ iteratedDeriv r f (u τ)) (Set.Icc tₙ tₙ₁) :=
    fun r hr ↦ (hf.continuous_iteratedDeriv r
      (le_trans (Nat.cast_le.mpr hr) hm)).comp_continuousOn (hu_cont_j 0 (Nat.zero_le k))
  unfold odeLowerJetForcing
  suffices h : ∀ ts : List (List ℕ × List ℕ),
      (∀ p ∈ ts, (∀ r ∈ p.1, 2 ≤ r ∧ r ≤ k) ∧ (∀ j ∈ p.2, 1 ≤ j ∧ j < k)) →
      ContinuousOn (fun τ ↦ (ts.map fun p ↦ (p.1.map fun r ↦ iteratedDeriv r f (u τ)).prod *
        (p.2.map fun j ↦ iteratedDeriv j u τ).prod).sum) (Set.Icc tₙ tₙ₁) from
    h (odeLowerForcingTerms k) (odeLowerForcingTerms_bounds k)
  intro ts hts
  induction ts with
  | nil => simpa using continuousOn_const
  | cons p ps ih =>
    have hp := hts p List.mem_cons_self
    have h1 := continuousOn_list_prod p.1 fun r hr ↦ hf_cont_r r (hp.1 r hr).2
    have h2 := continuousOn_list_prod p.2 fun j hj ↦ hu_cont_j j (Nat.le_of_lt (hp.2 j hj).2)
    exact ((h1.mul h2).add (ih fun q hq ↦ hts q (List.mem_cons_of_mem p hq))).congr fun _ _ ↦ rfl

private lemma continuousOn_deriv_comp_ode {f u : ℝ → ℝ} {s : Set ℝ} {m : ℕ∞ω}
    {k : ℕ} {tₙ tₙ₁ : ℝ} (hk : 1 ≤ k) (hs : IsOpen s) (hIcc : Set.Icc tₙ tₙ₁ ⊆ s)
    (hu : ∀ τ ∈ s, HasDerivAt u (f (u τ)) τ) (hf : ContDiff ℝ m f) (hm : (k : ℕ∞ω) ≤ m) :
    ContinuousOn (fun τ ↦ deriv f (u τ)) (Set.Icc tₙ tₙ₁) := by
  have hu_cont := ODE.contDiffOn_of_hasDerivAt_autonomous hs hu (hf.of_le hm)
  have hdf : Continuous (deriv f) := by
    rw [← iteratedDeriv_one]
    exact hf.continuous_iteratedDeriv 1 (le_trans (Nat.cast_le.mpr hk) hm)
  exact hdf.comp_continuousOn (hu_cont.continuousOn.mono hIcc)

/-- Integrating-factor representation specialized to `iteratedDeriv k u` along `u' = f(u)`. -/
theorem iteratedDeriv_nonstiff_integratingFactor {f u : ℝ → ℝ} {s : Set ℝ} {m : ℕ∞ω}
    {k : ℕ} {tₙ tₙ₁ t : ℝ} (hk : 1 ≤ k) (hs : IsOpen s) (hIcc : Set.Icc tₙ tₙ₁ ⊆ s)
    (hu : ∀ τ ∈ s, HasDerivAt u (f (u τ)) τ) (hf : ContDiff ℝ m f) (hm : (k : ℕ∞ω) ≤ m)
    (ht : t ∈ Set.Icc tₙ tₙ₁) :
    iteratedDeriv k u t =
      iteratedDeriv k u tₙ * Real.exp (∫ τ in tₙ..t, deriv f (u τ)) +
        ∫ τ in tₙ..t,
          odeLowerJetForcing k (fun r ↦ iteratedDeriv r f (u τ)) (fun j ↦ iteratedDeriv j u τ) *
            Real.exp (∫ ξ in τ..t, deriv f (u ξ)) :=
  eq_integratingFactor_of_hasDerivAt ht (continuousOn_odeLowerJetForcing hs hIcc hu hf hm)
    (continuousOn_deriv_comp_ode hk hs hIcc hu hf hm)
    fun τ hτ ↦ iteratedDeriv_autonomous_succ_poly_linear hk hs hu hf hm (t := τ) (hIcc hτ)

/-- Non-stiff local growth bound specialized to `iteratedDeriv k u` along `u' = f(u)`. -/
theorem iteratedDeriv_nonstiff_growth_bound {f u : ℝ → ℝ} {s : Set ℝ} {m : ℕ∞ω}
    {k : ℕ} {tₙ tₙ₁ t M_c M_A : ℝ} (hk : 1 ≤ k) (hs : IsOpen s) (hIcc : Set.Icc tₙ tₙ₁ ⊆ s)
    (hu : ∀ τ ∈ s, HasDerivAt u (f (u τ)) τ) (hf : ContDiff ℝ m f) (hm : (k : ℕ∞ω) ≤ m)
    (ht : t ∈ Set.Icc tₙ tₙ₁) (hMc : ∀ ξ ∈ Set.Icc tₙ tₙ₁, |deriv f (u ξ)| ≤ M_c)
    (hMA : ∀ τ ∈ Set.Icc tₙ tₙ₁, |odeLowerJetForcing k (fun r ↦ iteratedDeriv r f (u τ))
      (fun j ↦ iteratedDeriv j u τ)| ≤ M_A) :
    |iteratedDeriv k u t| ≤ |iteratedDeriv k u tₙ| * Real.exp (M_c * (t - tₙ)) +
      M_A * (t - tₙ) * Real.exp (M_c * (t - tₙ)) :=
  abs_le_nonstiff_growth_bound ht (continuousOn_odeLowerJetForcing hs hIcc hu hf hm)
    (continuousOn_deriv_comp_ode hk hs hIcc hu hf hm)
    (fun τ hτ ↦ iteratedDeriv_autonomous_succ_poly_linear hk hs hu hf hm (t := τ) (hIcc hτ))
    hMc hMA

end IntegratingFactorAndGrowth

/-! ### 5. Linear Stiff ODE `u' = λ * (a(t) - u)` and Negative-Feedback Smoothness -/

section LinearStiffODE

/-- Inductive higher-order ODEs for `u' = λ * (a(t) - u)`. -/
theorem iteratedDeriv_linear_stiff_ode {a uTilde : ℝ → ℝ} {s : Set ℝ} {m : ℕ∞ω} {k : ℕ}
    {lam : ℝ} (hs : IsOpen s) (hu : ∀ τ ∈ s, HasDerivAt uTilde (lam * (a τ - uTilde τ)) τ)
    (ha : ContDiff ℝ m a) (hm : (k : ℕ∞ω) ≤ m) :
    ∀ j ≤ k, ∀ t ∈ s,
      HasDerivAt (iteratedDeriv j uTilde)
        (lam * (iteratedDeriv j a t - iteratedDeriv j uTilde t)) t := by
  intro j hj
  induction j with
  | zero => intro t ht; simpa using hu t ht
  | succ j ih =>
    intro t ht
    have hih := ih (Nat.le_of_succ_le hj)
    have heq : iteratedDeriv (j + 1) uTilde =ᶠ[nhds t]
        fun τ ↦ lam * (iteratedDeriv j a τ - iteratedDeriv j uTilde τ) := by
      filter_upwards [hs.mem_nhds ht] with τ hτ; rw [iteratedDeriv_succ, (hih τ hτ).deriv]
    have hlt : (j : ℕ∞ω) < (k : ℕ∞ω) := by exact_mod_cast Nat.lt_of_succ_le hj
    have ha_j := hasDerivAt_iteratedDeriv_of_lt j ha (lt_of_lt_of_le hlt hm) t
    have hu_j : HasDerivAt (iteratedDeriv j uTilde) (iteratedDeriv (j + 1) uTilde t) t := by
      rw [iteratedDeriv_succ]; exact (hih t ht).differentiableAt.hasDerivAt
    exact ((ha_j.sub hu_j).const_mul lam).congr_of_eventuallyEq heq

private lemma iteratedDeriv_succ_linear_stiff_eq {a uTilde : ℝ → ℝ} {s : Set ℝ} {m : ℕ∞ω}
    {j : ℕ} {lam t : ℝ} (hs : IsOpen s)
    (hu : ∀ τ ∈ s, HasDerivAt uTilde (lam * (a τ - uTilde τ)) τ)
    (ha : ContDiff ℝ m a) (hm : (j : ℕ∞ω) ≤ m) (ht : t ∈ s) :
    iteratedDeriv (j + 1) uTilde t = lam * (iteratedDeriv j a t - iteratedDeriv j uTilde t) := by
  rw [iteratedDeriv_succ]; exact (iteratedDeriv_linear_stiff_ode hs hu ha hm j le_rfl t ht).deriv

/-- Explicit 5th derivative expansion (`chapter02.tex:88`) for `u' = λ * (a(t) - u)`. -/
theorem iteratedDeriv_five_linear_stiff {a uTilde : ℝ → ℝ} {s : Set ℝ} {m : ℕ∞ω}
    {lam t : ℝ} (hs : IsOpen s) (hu : ∀ τ ∈ s, HasDerivAt uTilde (lam * (a τ - uTilde τ)) τ)
    (ha : ContDiff ℝ m a) (hm : (4 : ℕ∞ω) ≤ m) (ht : t ∈ s) :
    iteratedDeriv 5 uTilde t =
      lam * iteratedDeriv 4 a t - lam ^ 2 * iteratedDeriv 3 a t +
        lam ^ 3 * iteratedDeriv 2 a t - lam ^ 4 * iteratedDeriv 1 a t +
        lam ^ 5 * a t - lam ^ 5 * uTilde t := by
  have h1 : iteratedDeriv 1 uTilde t = lam * (a t - uTilde t) := by
    simpa using iteratedDeriv_succ_linear_stiff_eq hs hu ha (j := 0) (by simp) ht
  have h2 := iteratedDeriv_succ_linear_stiff_eq hs hu ha (j := 1) (le_trans (by norm_cast) hm) ht
  have h3 := iteratedDeriv_succ_linear_stiff_eq hs hu ha (j := 2) (le_trans (by norm_cast) hm) ht
  have h4 := iteratedDeriv_succ_linear_stiff_eq hs hu ha (j := 3) (le_trans (by norm_cast) hm) ht
  have h5 := iteratedDeriv_succ_linear_stiff_eq hs hu ha (j := 4) hm ht
  rw [h5, h4, h3, h2, h1]; ring

/-- Exact integrating-factor representation (`chapter02.tex:92-105`) for `iteratedDeriv k uTilde`
of the linear stiff ODE `u' = λ * (a(t) - u)`. -/
theorem iteratedDeriv_linear_stiff_integratingFactor {a uTilde : ℝ → ℝ} {s : Set ℝ} {m : ℕ∞ω}
    {k : ℕ} {lam tₙ tₙ₁ t : ℝ} (hs : IsOpen s) (hIcc : Set.Icc tₙ tₙ₁ ⊆ s)
    (hu : ∀ τ ∈ s, HasDerivAt uTilde (lam * (a τ - uTilde τ)) τ) (ha : ContDiff ℝ m a)
    (hm : (k : ℕ∞ω) ≤ m) (ht : t ∈ Set.Icc tₙ tₙ₁) :
    iteratedDeriv k uTilde t =
      iteratedDeriv k uTilde tₙ * Real.exp (-lam * (t - tₙ)) +
        lam * ∫ τ in tₙ..t, iteratedDeriv k a τ * Real.exp (-lam * (t - τ)) := by
  have hA : ContinuousOn (fun τ ↦ lam * iteratedDeriv k a τ) (Set.Icc tₙ tₙ₁) :=
    (continuous_const.mul (ha.continuous_iteratedDeriv k hm)).continuousOn
  have hz : ∀ τ ∈ Set.Icc tₙ tₙ₁,
      HasDerivAt (iteratedDeriv k uTilde)
        (lam * iteratedDeriv k a τ + (-lam) * iteratedDeriv k uTilde τ) τ := fun τ hτ ↦ by
    have h := iteratedDeriv_linear_stiff_ode hs hu ha hm k le_rfl τ (hIcc hτ)
    rwa [show lam * (iteratedDeriv k a τ - iteratedDeriv k uTilde τ) =
      lam * iteratedDeriv k a τ + (-lam) * iteratedDeriv k uTilde τ by ring] at h
  have heq := eq_integratingFactor_of_hasDerivAt ht hA continuousOn_const hz
  have hconst : ∀ a b : ℝ, ∫ _ in a..b, -lam = -lam * (b - a) := fun a b ↦ by
    simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [heq]; simp only [hconst]; rw [← intervalIntegral.integral_const_mul]
  congr 1; exact intervalIntegral.integral_congr fun τ _ ↦ by ring

/-- Kernel integral for the linear stiff ODE (`chapter02.tex:109`):
`∫ τ in tₙ..t, exp (-λ * (t - τ)) = (1 - exp (-λ * (t - tₙ))) / λ` for `λ ≠ 0`. -/
theorem intervalIntegral_exp_neg_mul_sub {lam tₙ t : ℝ} (hlam : lam ≠ 0) :
    ∫ τ in tₙ..t, Real.exp (-lam * (t - τ)) = (1 - Real.exp (-lam * (t - tₙ))) / lam := by
  have hderiv : ∀ τ ∈ Set.uIcc tₙ t,
      HasDerivAt (fun x ↦ Real.exp (-lam * (t - x)) / lam) (Real.exp (-lam * (t - τ))) τ := by
    intro τ _
    have hlin : HasDerivAt (fun x ↦ -lam * (t - x)) lam τ := by
      simpa using ((hasDerivAt_id τ).const_sub t).const_mul (-lam)
    convert hlin.exp.div_const lam using 1; field_simp [hlam]
  have hint : IntervalIntegrable (fun τ ↦ Real.exp (-lam * (t - τ))) MeasureTheory.volume tₙ t :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_self, mul_zero,
    Real.exp_zero, sub_div]

/-- Parametric negative-feedback weighted-average smoothness bound (`chapter02.tex:113`)
for `u' = λ * (a(t) - u)` with `0 < λ`. -/
theorem abs_iteratedDeriv_linear_stiff_le {a uTilde : ℝ → ℝ} {s : Set ℝ} {m : ℕ∞ω}
    {k : ℕ} {lam tₙ tₙ₁ t M_k : ℝ} (hlam : 0 < lam) (hs : IsOpen s) (hIcc : Set.Icc tₙ tₙ₁ ⊆ s)
    (hu : ∀ τ ∈ s, HasDerivAt uTilde (lam * (a τ - uTilde τ)) τ) (ha : ContDiff ℝ m a)
    (hm : (k : ℕ∞ω) ≤ m) (ht : t ∈ Set.Icc tₙ tₙ₁)
    (hM : ∀ τ ∈ Set.Icc tₙ tₙ₁, |iteratedDeriv k a τ| ≤ M_k) :
    |iteratedDeriv k uTilde t| ≤
      Real.exp (-lam * (t - tₙ)) * |iteratedDeriv k uTilde tₙ| +
        (1 - Real.exp (-lam * (t - tₙ))) * M_k := by
  rw [iteratedDeriv_linear_stiff_integratingFactor hs hIcc hu ha hm ht]
  have hterm1 : |iteratedDeriv k uTilde tₙ * Real.exp (-lam * (t - tₙ))| =
      Real.exp (-lam * (t - tₙ)) * |iteratedDeriv k uTilde tₙ| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  have hint_abs :
      IntervalIntegrable (fun τ ↦ |iteratedDeriv k a τ * Real.exp (-lam * (t - τ))|)
        MeasureTheory.volume tₙ t :=
    (((ha.continuous_iteratedDeriv k hm).mul
      (by fun_prop)).abs).continuousOn.intervalIntegrable_of_Icc ht.1
  have hint_rhs : IntervalIntegrable (fun τ ↦ M_k * Real.exp (-lam * (t - τ)))
      MeasureTheory.volume tₙ t :=
    (continuous_const.mul (by fun_prop)).continuousOn.intervalIntegrable_of_Icc ht.1
  have hnorm_le : |∫ τ in tₙ..t, iteratedDeriv k a τ * Real.exp (-lam * (t - τ))| ≤
      ∫ τ in tₙ..t, |iteratedDeriv k a τ * Real.exp (-lam * (t - τ))| := by
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := fun τ ↦ iteratedDeriv k a τ * Real.exp (-lam * (t - τ))) ht.1
  have hmono : ∫ τ in tₙ..t, |iteratedDeriv k a τ * Real.exp (-lam * (t - τ))| ≤
      ∫ τ in tₙ..t, M_k * Real.exp (-lam * (t - τ)) := by
    refine intervalIntegral.integral_mono_on ht.1 hint_abs hint_rhs fun τ hτ ↦ ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hM τ (Set.Icc_subset_Icc_right ht.2 hτ)) (Real.exp_pos _).le
  have hterm2 : |lam * ∫ τ in tₙ..t, iteratedDeriv k a τ * Real.exp (-lam * (t - τ))| ≤
      (1 - Real.exp (-lam * (t - tₙ))) * M_k := by
    rw [abs_mul, abs_of_pos hlam]
    calc lam * |∫ τ in tₙ..t, iteratedDeriv k a τ * Real.exp (-lam * (t - τ))|
        ≤ lam * ∫ τ in tₙ..t, M_k * Real.exp (-lam * (t - τ)) :=
          mul_le_mul_of_nonneg_left (le_trans hnorm_le hmono) hlam.le
      _ = lam * (M_k * ∫ τ in tₙ..t, Real.exp (-lam * (t - τ))) := by
          rw [intervalIntegral.integral_const_mul]
      _ = (1 - Real.exp (-lam * (t - tₙ))) * M_k := by
          rw [intervalIntegral_exp_neg_mul_sub hlam.ne']; field_simp [hlam.ne']
  exact le_trans (abs_add_le _ _) (by rw [hterm1]; exact add_le_add le_rfl hterm2)

/-- Negative-feedback weighted-average smoothness bound (`chapter02.tex:113`) using
`M_k := sSup ((fun τ ↦ |iteratedDeriv k a τ|) '' Set.Icc tₙ tₙ₁)`. -/
theorem abs_iteratedDeriv_linear_stiff_le_sSup {a uTilde : ℝ → ℝ} {s : Set ℝ} {m : ℕ∞ω}
    {k : ℕ} {lam tₙ tₙ₁ t : ℝ} (hlam : 0 < lam) (hs : IsOpen s) (hIcc : Set.Icc tₙ tₙ₁ ⊆ s)
    (hu : ∀ τ ∈ s, HasDerivAt uTilde (lam * (a τ - uTilde τ)) τ) (ha : ContDiff ℝ m a)
    (hm : (k : ℕ∞ω) ≤ m) (ht : t ∈ Set.Icc tₙ tₙ₁) :
    |iteratedDeriv k uTilde t| ≤
      Real.exp (-lam * (t - tₙ)) * |iteratedDeriv k uTilde tₙ| +
        (1 - Real.exp (-lam * (t - tₙ))) *
          sSup ((fun τ ↦ |iteratedDeriv k a τ|) '' Set.Icc tₙ tₙ₁) := by
  have hbdd : BddAbove ((fun τ ↦ |iteratedDeriv k a τ|) '' Set.Icc tₙ tₙ₁) :=
    (isCompact_Icc.image (ha.continuous_iteratedDeriv k hm).abs).bddAbove
  exact abs_iteratedDeriv_linear_stiff_le hlam hs hIcc hu ha hm ht
    fun τ hτ ↦ le_csSup hbdd (Set.mem_image_of_mem _ hτ)

end LinearStiffODE

end
end

end Papers.arxiv_2610_12888
