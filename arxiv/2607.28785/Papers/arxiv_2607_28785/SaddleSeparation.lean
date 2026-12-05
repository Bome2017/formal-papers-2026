module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Gabrielov, Dm. Novikov, T. Novikov, B.
   Shapiro, "From 12 to 6: Sharpening the Three-Charge Bound in Maxwell's Problem",
   arXiv:2607.28785, https://arxiv.org/abs/2607.28785. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28785.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.NhdsWithin

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Topology.Algebra.Order.Field

/-!
# Separated One-Form, Saddle Points, and Quadrant Separation

This module formalizes the separated logarithmic one-form `η₂ = P(f) df + S(g) dg`, its
real-analytic primitive `Φ(f, g) = u(f) + s(g)` on each open quadrant `I × J`, the unique
nondegenerate saddle point `(f₀, g₀)` in each quadrant, the boundary asymptotics of `u` and `s`,
the scaling law of the saddle value under `ζ₂ ↦ λ ζ₂`, and the topological separation of the
super-level and sub-level sets `{Φ > c₀}` and `{Φ < c₀}`.

## Main declarations

* `PForm`, `SForm`, `uFunc`, `sFunc`, `Phi`, `PhiForm`: separated one-form components and
  real-analytic primitive `Φ(f, g) = u(f) + s(g)`.
* `saddleF`, `saddleG`, `saddleVal`: explicit quadratic roots `f₀` of `π(f) = 0` and `g₀` of
  `σ(g) = 0` in each open quadrant and the critical value `c₀ = Φ(f₀, g₀)`.
* `analyticOnNhd_uFunc`, `analyticOnNhd_sFunc`, `analyticOnNhd_PhiForm`: real-analyticity on
  open quadrants.
* `deriv_uFunc_eq`, `deriv_sFunc_eq`, `hasFDerivAt_PhiForm`, `fderiv_PhiForm_eq_zero_iff`,
  `second_deriv_uFunc_saddleF_pos`, `second_deriv_sFunc_saddleG_neg`,
  `hasFDerivAt_fderiv_PhiForm_saddle`: first- and second-derivative identities, unique 2D critical
  point in each quadrant, and nondegenerate saddle Hessian with signature `(+, -)`.
* `strictAntiOn_uFunc`, `strictMonoOn_uFunc`, `strictMonoOn_sFunc`, `strictAntiOn_sFunc`,
  `tendsto_uFunc_zero`, `tendsto_uFunc_infty`, `tendsto_sFunc_zero`, `tendsto_sFunc_infty`:
  one-well and one-hill monotonicity and boundary limits.
* `leftAbove`, `rightAbove`, `belowSaddle`, `aboveSaddle`, `isPathConnected_leftAbove`,
  `isPathConnected_rightAbove`, `isPathConnected_belowSaddle`, `isPathConnected_aboveSaddle`,
  `connected_subset_leftAbove_or_rightAbove`, `connected_subset_belowSaddle_or_aboveSaddle`:
  openness, nonemptiness, path-connectedness via 3-segment affine paths, and connected-subset
  separation.
* `saddleVal_scale_zeta2`: scaling identity `saddleVal (ζ₂ ↦ λ ζ₂) = saddleVal + log λ / (α + 1)`.

## Source correspondence

* Section `\label{sec:saddle}` (`\eqref{eq:eta2-separated}`--`\eqref{eq:Hessian}`,
  `Lemma \ref{lem:saddle}`): `PForm`, `SForm`, `uFunc`, `sFunc`, `Phi`, `PhiForm`, `saddleF`,
  `saddleG`, `saddleVal`, `hasFDerivAt_PhiForm`, `fderiv_PhiForm_eq_zero_iff`,
  `hasFDerivAt_fderiv_PhiForm_saddle`, and all analyticity, monotonicity, and limit results.
* Section `\label{sec:saddle}` (`\eqref{eq:c0H}`--`\eqref{eq:beta-def}`,
  `Lemma \ref{lem:separation}`): `leftAbove`, `rightAbove`, `belowSaddle`, `aboveSaddle`, and
  their openness, path-connectedness, and separation theorems.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_28785

/-! ### 1. Separated one-form, primitive, and explicit saddle roots -/

/-- Separated `f`-component `P(f) = -(α + 1)⁻¹ f⁻¹ + ξ₃'(f) / ξ₃(f)` of `η₂`. -/
noncomputable def PForm (θ : ChargeParams ℝ) (f : ℝ) : ℝ :=
  -(θ.alpha + 1)⁻¹ * f⁻¹ +
    (2 * ((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta2 ^ 2 * f +
      2 * (θ.a * (θ.a - 1) + θ.b ^ 2) * θ.zeta1 * θ.zeta2) / xi3Eval θ f

theorem PForm_def (θ : ChargeParams ℝ) (f : ℝ) :
    PForm θ f =
      -(θ.alpha + 1)⁻¹ * f⁻¹ +
        (2 * ((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta2 ^ 2 * f +
          2 * (θ.a * (θ.a - 1) + θ.b ^ 2) * θ.zeta1 * θ.zeta2) / xi3Eval θ f := rfl

/-- Separated `g`-component `S(g) = (α + 1)⁻¹ g⁻¹ - ξ₂'(g) / ξ₂(g)` of `η₂`. -/
noncomputable def SForm (θ : ChargeParams ℝ) (g : ℝ) : ℝ :=
  (θ.alpha + 1)⁻¹ * g⁻¹ -
    (2 * ((θ.a - 1) ^ 2 + θ.b ^ 2) * g - 2 * (θ.a - 1) * θ.zeta1) / xi2Eval θ g

theorem SForm_def (θ : ChargeParams ℝ) (g : ℝ) :
    SForm θ g =
      (θ.alpha + 1)⁻¹ * g⁻¹ -
        (2 * ((θ.a - 1) ^ 2 + θ.b ^ 2) * g - 2 * (θ.a - 1) * θ.zeta1) / xi2Eval θ g := rfl

/-- One-well primitive `u(f) = -(α + 1)⁻¹ log |f| + log ξ₃(f)` of `P(f) df`. -/
noncomputable def uFunc (θ : ChargeParams ℝ) (f : ℝ) : ℝ :=
  -(θ.alpha + 1)⁻¹ * Real.log |f| + Real.log (xi3Eval θ f)

theorem uFunc_def (θ : ChargeParams ℝ) (f : ℝ) :
    uFunc θ f = -(θ.alpha + 1)⁻¹ * Real.log |f| + Real.log (xi3Eval θ f) := rfl

/-- One-hill primitive `s(g) = (α + 1)⁻¹ log |g| - log ξ₂(g)` of `S(g) dg`. -/
noncomputable def sFunc (θ : ChargeParams ℝ) (g : ℝ) : ℝ :=
  (θ.alpha + 1)⁻¹ * Real.log |g| - Real.log (xi2Eval θ g)

theorem sFunc_def (θ : ChargeParams ℝ) (g : ℝ) :
    sFunc θ g = (θ.alpha + 1)⁻¹ * Real.log |g| - Real.log (xi2Eval θ g) := rfl

/-- Separated primitive `Φ(f, g) = u(f) + s(g)` of `η₂` on each open quadrant. -/
noncomputable def Phi (θ : ChargeParams ℝ) (f g : ℝ) : ℝ :=
  uFunc θ f + sFunc θ g

@[simp, grind =]
theorem Phi_def (θ : ChargeParams ℝ) (f g : ℝ) :
    Phi θ f g = uFunc θ f + sFunc θ g := rfl

/-- Uncurried primitive `Φ(z.1, z.2)` on `ℝ × ℝ`. -/
noncomputable def PhiForm (θ : ChargeParams ℝ) (z : ℝ × ℝ) : ℝ :=
  Phi θ z.1 z.2

@[simp, grind =]
theorem PhiForm_def (θ : ChargeParams ℝ) (z : ℝ × ℝ) :
    PhiForm θ z = Phi θ z.1 z.2 := rfl

private noncomputable def quadRoot (A B C : ℝ) (s : Bool) : ℝ :=
  (if s then -B + Real.sqrt (B ^ 2 + 4 * A * C) else -B - Real.sqrt (B ^ 2 + 4 * A * C)) /
    (2 * A)

private theorem quadRoot_pos {A B C : ℝ} (hA : 0 < A) (hC : 0 < C) :
    0 < quadRoot A B C true := by
  have hsqrt : |B| < Real.sqrt (B ^ 2 + 4 * A * C) := by
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_lt_sqrt (sq_nonneg B) (by nlinarith)
  exact div_pos (by dsimp [quadRoot]; linarith [le_abs_self B]) (by positivity)

private theorem quadRoot_neg {A B C : ℝ} (hA : 0 < A) (hC : 0 < C) :
    quadRoot A B C false < 0 := by
  have hsqrt : |B| < Real.sqrt (B ^ 2 + 4 * A * C) := by
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_lt_sqrt (sq_nonneg B) (by nlinarith)
  exact div_neg_of_neg_of_pos (by dsimp [quadRoot]; linarith [neg_le_abs B]) (by positivity)

private theorem quadRoot_mem_quadrantInterval {A B C : ℝ} (hA : 0 < A) (hC : 0 < C)
    (s : Bool) : quadRoot A B C s ∈ quadrantInterval s := by
  cases s
  · exact mem_quadrantInterval_false.mpr (quadRoot_neg hA hC)
  · exact mem_quadrantInterval_true.mpr (quadRoot_pos hA hC)

private theorem quad_eq_mul_roots {A B C : ℝ} (hA : 0 < A) (hC : 0 < C) (x : ℝ) :
    A * x ^ 2 + B * x - C = A * (x - quadRoot A B C true) * (x - quadRoot A B C false) := by
  set d := Real.sqrt (B ^ 2 + 4 * A * C)
  have hsq : d ^ 2 = B ^ 2 + 4 * A * C := Real.sq_sqrt (by positivity)
  change A * x ^ 2 + B * x - C = A * (x - (-B + d) / (2 * A)) * (x - (-B - d) / (2 * A))
  have hA_ne : A ≠ 0 := hA.ne'
  have hid : (A * x * 2 - (-B + d)) * (A * x * 2 - (-B - d)) =
      4 * A * (A * x ^ 2 + B * x) + B ^ 2 - d ^ 2 := by ring
  field_simp
  rw [hid, hsq]
  ring

/-- Unique root `f₀` of `π(f) = 0` in `quadrantInterval s₁`. -/
noncomputable def saddleF (θ : ChargeParams ℝ) (s₁ : Bool) : ℝ :=
  let A := (2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta2 ^ 2
  let B := θ.alpha * (2 * (θ.a * (θ.a - 1) + θ.b ^ 2) * θ.zeta1 * θ.zeta2)
  let C := (θ.a ^ 2 + θ.b ^ 2) * θ.zeta1 ^ 2
  let disc := Real.sqrt (B ^ 2 + 4 * A * C)
  (if s₁ then -B + disc else -B - disc) / (2 * A)

theorem saddleF_def (θ : ChargeParams ℝ) (s₁ : Bool) :
    saddleF θ s₁ =
      let A := (2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta2 ^ 2
      let B := θ.alpha * (2 * (θ.a * (θ.a - 1) + θ.b ^ 2) * θ.zeta1 * θ.zeta2)
      let C := (θ.a ^ 2 + θ.b ^ 2) * θ.zeta1 ^ 2
      let disc := Real.sqrt (B ^ 2 + 4 * A * C)
      (if s₁ then -B + disc else -B - disc) / (2 * A) := rfl

/-- Unique root `g₀` of `σ(g) = 0` in `quadrantInterval s₂`. -/
noncomputable def saddleG (θ : ChargeParams ℝ) (s₂ : Bool) : ℝ :=
  let A := (2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2)
  let B := θ.alpha * (-2 * (θ.a - 1) * θ.zeta1)
  let C := θ.zeta1 ^ 2
  let disc := Real.sqrt (B ^ 2 + 4 * A * C)
  (if s₂ then -B + disc else -B - disc) / (2 * A)

theorem saddleG_def (θ : ChargeParams ℝ) (s₂ : Bool) :
    saddleG θ s₂ =
      let A := (2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2)
      let B := θ.alpha * (-2 * (θ.a - 1) * θ.zeta1)
      let C := θ.zeta1 ^ 2
      let disc := Real.sqrt (B ^ 2 + 4 * A * C)
      (if s₂ then -B + disc else -B - disc) / (2 * A) := rfl

/-- Critical value `c₀ = Φ(f₀, g₀)` at the unique saddle point in `quadrant s₁ s₂`. -/
noncomputable def saddleVal (θ : ChargeParams ℝ) (s₁ s₂ : Bool) : ℝ :=
  Phi θ (saddleF θ s₁) (saddleG θ s₂)

@[simp, grind =]
theorem saddleVal_def (θ : ChargeParams ℝ) (s₁ s₂ : Bool) :
    saddleVal θ s₁ s₂ = Phi θ (saddleF θ s₁) (saddleG θ s₂) := rfl

private theorem piLead_pos {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) :
    0 < (2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta2 ^ 2 := by
  have := sq_pos_of_ne_zero hθ.1; have := sq_pos_of_ne_zero hθ.2.2.1.ne'; have := hθ.2.2.2
  positivity

private theorem piConst_pos {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) :
    0 < (θ.a ^ 2 + θ.b ^ 2) * θ.zeta1 ^ 2 := by
  have := sq_pos_of_ne_zero hθ.1; have := sq_pos_of_ne_zero hθ.2.1.ne'; positivity

private theorem sigmaLead_pos {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) :
    0 < (2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2) := by
  have := sq_pos_of_ne_zero hθ.1; have := hθ.2.2.2; positivity

private theorem sigmaConst_pos {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) :
    0 < θ.zeta1 ^ 2 := sq_pos_of_ne_zero hθ.2.1.ne'

/-- For admissible parameters, `saddleF θ s₁` lies in `quadrantInterval s₁`. -/
theorem saddleF_mem_quadrantInterval {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ : Bool) :
    saddleF θ s₁ ∈ quadrantInterval s₁ :=
  quadRoot_mem_quadrantInterval (piLead_pos hθ) (piConst_pos hθ) s₁

/-- For admissible parameters, `saddleG θ s₂` lies in `quadrantInterval s₂`. -/
theorem saddleG_mem_quadrantInterval {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₂ : Bool) :
    saddleG θ s₂ ∈ quadrantInterval s₂ :=
  quadRoot_mem_quadrantInterval (sigmaLead_pos hθ) (sigmaConst_pos hθ) s₂

private theorem piEval_eq_mul_roots {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (f : ℝ) :
    piEval θ f = ((2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta2 ^ 2) *
      (f - saddleF θ true) * (f - saddleF θ false) :=
  quad_eq_mul_roots (piLead_pos hθ) (piConst_pos hθ) f

private theorem sigmaEval_eq_mul_roots {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (g : ℝ) :
    sigmaEval θ g = ((2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2)) *
      (g - saddleG θ true) * (g - saddleG θ false) :=
  quad_eq_mul_roots (sigmaLead_pos hθ) (sigmaConst_pos hθ) g

/-- `saddleF θ s₁` is a root of `piEval θ`. -/
@[grind =]
theorem piEval_saddleF {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ : Bool) :
    piEval θ (saddleF θ s₁) = 0 := by
  rw [piEval_eq_mul_roots hθ]; cases s₁ <;> simp

/-- `saddleG θ s₂` is a root of `sigmaEval θ`. -/
@[grind =]
theorem sigmaEval_saddleG {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₂ : Bool) :
    sigmaEval θ (saddleG θ s₂) = 0 := by
  rw [sigmaEval_eq_mul_roots hθ]; cases s₂ <;> simp

/-- Clearing denominators in `PForm θ f` for `f ≠ 0`. -/
theorem PForm_eq_piEval {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (f : ℝ) (hf : f ≠ 0) :
    PForm θ f = piEval θ f / ((θ.alpha + 1) * f * xi3Eval θ f) := by
  have hα : θ.alpha + 1 ≠ 0 := by linarith [hθ.2.2.2]
  have hξ : xi3Eval θ f ≠ 0 := (xi3Eval_pos hθ f).ne'
  have hpi : piEval θ f =
      (2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta2 ^ 2 * f ^ 2 +
        θ.alpha * (2 * (θ.a * (θ.a - 1) + θ.b ^ 2) * θ.zeta1 * θ.zeta2) * f -
        (θ.a ^ 2 + θ.b ^ 2) * θ.zeta1 ^ 2 := rfl
  rw [PForm_def, hpi]
  field_simp
  rw [xi3Eval_def]
  ring

/-- Clearing denominators in `SForm θ g` for `g ≠ 0`. -/
theorem SForm_eq_sigmaEval {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (g : ℝ) (hg : g ≠ 0) :
    SForm θ g = -sigmaEval θ g / ((θ.alpha + 1) * g * xi2Eval θ g) := by
  have hα : θ.alpha + 1 ≠ 0 := by linarith [hθ.2.2.2]
  have hξ : xi2Eval θ g ≠ 0 := (xi2Eval_pos hθ g).ne'
  have hsig : sigmaEval θ g =
      (2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2) * g ^ 2 +
        θ.alpha * (-2 * (θ.a - 1) * θ.zeta1) * g - θ.zeta1 ^ 2 := rfl
  rw [SForm_def, hsig]
  field_simp
  rw [xi2Eval_def]
  ring

/-- `saddleF θ s₁` is a zero of `PForm θ`. -/
@[grind =]
theorem PForm_saddleF {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ : Bool) :
    PForm θ (saddleF θ s₁) = 0 := by
  have hf : saddleF θ s₁ ≠ 0 :=
    ne_zero_of_mem_quadrantInterval (saddleF_mem_quadrantInterval hθ s₁)
  rw [PForm_eq_piEval hθ _ hf, piEval_saddleF hθ s₁, zero_div]

/-- `saddleG θ s₂` is a zero of `SForm θ`. -/
@[grind =]
theorem SForm_saddleG {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₂ : Bool) :
    SForm θ (saddleG θ s₂) = 0 := by
  have hg : saddleG θ s₂ ≠ 0 :=
    ne_zero_of_mem_quadrantInterval (saddleG_mem_quadrantInterval hθ s₂)
  rw [SForm_eq_sigmaEval hθ _ hg, sigmaEval_saddleG hθ s₂, neg_zero, zero_div]

/-! ### 2. Analyticity, derivatives, monotonicity, and boundary limits -/

private theorem analyticAt_xi3Eval (θ : ChargeParams ℝ) (f : ℝ) :
    AnalyticAt ℝ (xi3Eval θ) f := by
  have h : xi3Eval θ = fun t : ℝ ↦
      ((θ.a - 1) * θ.zeta2 * t + θ.a * θ.zeta1) ^ 2 +
        θ.b ^ 2 * (θ.zeta2 * t + θ.zeta1) ^ 2 := funext (xi3Eval_def θ)
  rw [h]; fun_prop

private theorem analyticAt_xi2Eval (θ : ChargeParams ℝ) (g : ℝ) :
    AnalyticAt ℝ (xi2Eval θ) g := by
  have h : xi2Eval θ = fun t : ℝ ↦ ((θ.a - 1) * t - θ.zeta1) ^ 2 + θ.b ^ 2 * t ^ 2 :=
    funext (xi2Eval_def θ)
  rw [h]; fun_prop

private theorem analyticAt_log_abs {s : Bool} {x : ℝ} (hx : x ∈ quadrantInterval s) :
    AnalyticAt ℝ (fun t : ℝ ↦ Real.log |t|) x := by
  cases s
  · rw [mem_quadrantInterval_false] at hx
    have hlog := AnalyticAt.comp (analyticAt_log (neg_pos.mpr hx)) analyticAt_id.neg
    refine AnalyticAt.congr hlog (Filter.Eventually.mono (Iio_mem_nhds hx) fun t ht ↦ ?_)
    simp [abs_of_neg ht]
  · rw [mem_quadrantInterval_true] at hx
    refine AnalyticAt.congr (analyticAt_log hx)
      (Filter.Eventually.mono (Ioi_mem_nhds hx) fun t ht ↦ ?_)
    simp [abs_of_pos ht]

/-- `uFunc θ` is real-analytic on each open half-line `quadrantInterval s₁`. -/
theorem analyticOnNhd_uFunc {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ : Bool) :
    AnalyticOnNhd ℝ (uFunc θ) (quadrantInterval s₁) := fun f hf ↦
  AnalyticAt.add
    (AnalyticAt.mul analyticAt_const (analyticAt_log_abs hf))
    (AnalyticAt.log (analyticAt_xi3Eval θ f) (xi3Eval_pos hθ f))

/-- `sFunc θ` is real-analytic on each open half-line `quadrantInterval s₂`. -/
theorem analyticOnNhd_sFunc {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₂ : Bool) :
    AnalyticOnNhd ℝ (sFunc θ) (quadrantInterval s₂) := fun g hg ↦
  AnalyticAt.sub
    (AnalyticAt.mul analyticAt_const (analyticAt_log_abs hg))
    (AnalyticAt.log (analyticAt_xi2Eval θ g) (xi2Eval_pos hθ g))

/-- `PhiForm θ` is real-analytic on each open quadrant `quadrant s₁ s₂`. -/
theorem analyticOnNhd_PhiForm {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    AnalyticOnNhd ℝ (PhiForm θ) (quadrant s₁ s₂) := fun z hz ↦
  AnalyticAt.add
    (AnalyticAt.comp (analyticOnNhd_uFunc hθ s₁ z.1 hz.1) analyticAt_fst)
    (AnalyticAt.comp (analyticOnNhd_sFunc hθ s₂ z.2 hz.2) analyticAt_snd)

private theorem hasDerivAt_log_abs {s : Bool} {x : ℝ} (hx : x ∈ quadrantInterval s) :
    HasDerivAt (fun t : ℝ ↦ Real.log |t|) x⁻¹ x := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  cases s
  · rw [mem_quadrantInterval_false] at hx
    have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := hid.neg
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (-t)) x⁻¹ x :=
      (hneg.log (neg_ne_zero.mpr hx.ne)).congr_deriv (by ring)
    refine hlog.congr_of_eventuallyEq
      (Filter.Eventually.mono (Iio_mem_nhds hx) fun t ht ↦ ?_)
    simp [abs_of_neg ht]
  · rw [mem_quadrantInterval_true] at hx
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log t) x⁻¹ x :=
      (hid.log hx.ne').congr_deriv (by ring)
    refine hlog.congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hx) fun t ht ↦ ?_)
    simp [abs_of_pos ht]

private theorem hasDerivAt_xi3Eval (θ : ChargeParams ℝ) (f : ℝ) :
    HasDerivAt (xi3Eval θ)
      (2 * ((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta2 ^ 2 * f +
        2 * (θ.a * (θ.a - 1) + θ.b ^ 2) * θ.zeta1 * θ.zeta2) f := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 f := hasDerivAt_id f
  have h1 : HasDerivAt (fun t : ℝ ↦ ((θ.a - 1) * θ.zeta2 * t + θ.a * θ.zeta1) ^ 2) _ f :=
    ((hid.const_mul ((θ.a - 1) * θ.zeta2)).add_const (θ.a * θ.zeta1)).pow 2
  have h2 : HasDerivAt (fun t : ℝ ↦ θ.b ^ 2 * (θ.zeta2 * t + θ.zeta1) ^ 2) _ f :=
    (((hid.const_mul θ.zeta2).add_const θ.zeta1).pow 2).const_mul (θ.b ^ 2)
  exact (h1.add h2).congr_deriv (by ring)

private theorem hasDerivAt_xi2Eval (θ : ChargeParams ℝ) (g : ℝ) :
    HasDerivAt (xi2Eval θ)
      (2 * ((θ.a - 1) ^ 2 + θ.b ^ 2) * g - 2 * (θ.a - 1) * θ.zeta1) g := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 g := hasDerivAt_id g
  have h1 : HasDerivAt (fun t : ℝ ↦ ((θ.a - 1) * t - θ.zeta1) ^ 2) _ g :=
    ((hid.const_mul (θ.a - 1)).sub_const θ.zeta1).pow 2
  have h2 : HasDerivAt (fun t : ℝ ↦ θ.b ^ 2 * t ^ 2) _ g :=
    (hid.pow 2).const_mul (θ.b ^ 2)
  exact (h1.add h2).congr_deriv (by ring)

private theorem hasDerivAt_uFunc {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) {s₁ : Bool} {f : ℝ}
    (hf : f ∈ quadrantInterval s₁) : HasDerivAt (uFunc θ) (PForm θ f) f := by
  have h1 := (hasDerivAt_log_abs hf).const_mul (-(θ.alpha + 1)⁻¹)
  have h2 := (hasDerivAt_xi3Eval θ f).log (xi3Eval_pos hθ f).ne'
  change HasDerivAt (fun t ↦ -(θ.alpha + 1)⁻¹ * Real.log |t| + Real.log (xi3Eval θ t))
    (PForm θ f) f
  exact h1.add h2

private theorem hasDerivAt_sFunc {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) {s₂ : Bool} {g : ℝ}
    (hg : g ∈ quadrantInterval s₂) : HasDerivAt (sFunc θ) (SForm θ g) g := by
  have h1 := (hasDerivAt_log_abs hg).const_mul ((θ.alpha + 1)⁻¹)
  have h2 := (hasDerivAt_xi2Eval θ g).log (xi2Eval_pos hθ g).ne'
  change HasDerivAt (fun t ↦ (θ.alpha + 1)⁻¹ * Real.log |t| - Real.log (xi2Eval θ t))
    (SForm θ g) g
  exact h1.sub h2

/-- On `quadrantInterval s₁`, the derivative of `uFunc θ` equals `PForm θ`. -/
theorem deriv_uFunc_eq {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ : Bool) :
    ∀ f ∈ quadrantInterval s₁, deriv (uFunc θ) f = PForm θ f :=
  fun _ hf ↦ (hasDerivAt_uFunc hθ hf).deriv

/-- On `quadrantInterval s₂`, the derivative of `sFunc θ` equals `SForm θ`. -/
theorem deriv_sFunc_eq {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₂ : Bool) :
    ∀ g ∈ quadrantInterval s₂, deriv (sFunc θ) g = SForm θ g :=
  fun _ hg ↦ (hasDerivAt_sFunc hθ hg).deriv

/-- `PForm θ f < 0` to the left of `saddleF θ s₁` in `quadrantInterval s₁`. -/
theorem PForm_neg_of_lt {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ : Bool) :
    ∀ f ∈ quadrantInterval s₁, f < saddleF θ s₁ → PForm θ f < 0 := by
  intro f hf hlt
  rw [PForm_eq_piEval hθ f (ne_zero_of_mem_quadrantInterval hf), piEval_eq_mul_roots hθ f]
  have hA := piLead_pos hθ
  have hα : 0 < θ.alpha + 1 := by linarith [hθ.2.2.2]
  have hξ : 0 < xi3Eval θ f := xi3Eval_pos hθ f
  cases s₁
  · rw [mem_quadrantInterval_false] at hf
    have hp := mem_quadrantInterval_true.mp (saddleF_mem_quadrantInterval hθ true)
    exact div_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hA (by linarith)) (by linarith))
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα hf) hξ)
  · rw [mem_quadrantInterval_true] at hf
    have hn := mem_quadrantInterval_false.mp (saddleF_mem_quadrantInterval hθ false)
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hA (by linarith)) (by linarith))
      (mul_pos (mul_pos hα hf) hξ)

/-- `0 < PForm θ f` to the right of `saddleF θ s₁` in `quadrantInterval s₁`. -/
theorem PForm_pos_of_gt {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ : Bool) :
    ∀ f ∈ quadrantInterval s₁, saddleF θ s₁ < f → 0 < PForm θ f := by
  intro f hf hgt
  rw [PForm_eq_piEval hθ f (ne_zero_of_mem_quadrantInterval hf), piEval_eq_mul_roots hθ f]
  have hA := piLead_pos hθ
  have hα : 0 < θ.alpha + 1 := by linarith [hθ.2.2.2]
  have hξ : 0 < xi3Eval θ f := xi3Eval_pos hθ f
  cases s₁
  · rw [mem_quadrantInterval_false] at hf
    have hp := mem_quadrantInterval_true.mp (saddleF_mem_quadrantInterval hθ true)
    exact div_pos_of_neg_of_neg
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hA (by linarith)) (by linarith))
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα hf) hξ)
  · rw [mem_quadrantInterval_true] at hf
    have hn := mem_quadrantInterval_false.mp (saddleF_mem_quadrantInterval hθ false)
    exact div_pos (mul_pos (mul_pos hA (by linarith)) (by linarith))
      (mul_pos (mul_pos hα hf) hξ)

/-- `0 < SForm θ g` to the left of `saddleG θ s₂` in `quadrantInterval s₂`. -/
theorem SForm_pos_of_lt {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₂ : Bool) :
    ∀ g ∈ quadrantInterval s₂, g < saddleG θ s₂ → 0 < SForm θ g := by
  intro g hg hlt
  rw [SForm_eq_sigmaEval hθ g (ne_zero_of_mem_quadrantInterval hg), sigmaEval_eq_mul_roots hθ g]
  have hA := sigmaLead_pos hθ
  have hα : 0 < θ.alpha + 1 := by linarith [hθ.2.2.2]
  have hξ : 0 < xi2Eval θ g := xi2Eval_pos hθ g
  cases s₂
  · rw [mem_quadrantInterval_false] at hg
    have hp := mem_quadrantInterval_true.mp (saddleG_mem_quadrantInterval hθ true)
    refine div_pos_of_neg_of_neg (neg_lt_zero.mpr ?_)
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα hg) hξ)
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hA (by linarith)) (by linarith)
  · rw [mem_quadrantInterval_true] at hg
    have hn := mem_quadrantInterval_false.mp (saddleG_mem_quadrantInterval hθ false)
    exact div_pos
      (neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hA (by linarith)) (by linarith)))
      (mul_pos (mul_pos hα hg) hξ)

/-- `SForm θ g < 0` to the right of `saddleG θ s₂` in `quadrantInterval s₂`. -/
theorem SForm_neg_of_gt {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₂ : Bool) :
    ∀ g ∈ quadrantInterval s₂, saddleG θ s₂ < g → SForm θ g < 0 := by
  intro g hg hgt
  rw [SForm_eq_sigmaEval hθ g (ne_zero_of_mem_quadrantInterval hg), sigmaEval_eq_mul_roots hθ g]
  have hA := sigmaLead_pos hθ
  have hα : 0 < θ.alpha + 1 := by linarith [hθ.2.2.2]
  have hξ : 0 < xi2Eval θ g := xi2Eval_pos hθ g
  cases s₂
  · rw [mem_quadrantInterval_false] at hg
    have hp := mem_quadrantInterval_true.mp (saddleG_mem_quadrantInterval hθ true)
    exact div_neg_of_pos_of_neg
      (neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hA (by linarith)) (by linarith)))
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα hg) hξ)
  · rw [mem_quadrantInterval_true] at hg
    have hn := mem_quadrantInterval_false.mp (saddleG_mem_quadrantInterval hθ false)
    exact div_neg_of_neg_of_pos
      (neg_lt_zero.mpr (mul_pos (mul_pos hA (by linarith)) (by linarith)))
      (mul_pos (mul_pos hα hg) hξ)

private theorem convex_quadrantInterval (s : Bool) : Convex ℝ (quadrantInterval s) := by
  cases s
  · change Convex ℝ (Set.Iio (0 : ℝ))
    exact convex_Iio 0
  · change Convex ℝ (Set.Ioi (0 : ℝ))
    exact convex_Ioi 0

/-- `uFunc θ` is strictly decreasing on `quadrantInterval s₁ ∩ (-∞, saddleF θ s₁]`. -/
theorem strictAntiOn_uFunc {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ : Bool) :
    StrictAntiOn (uFunc θ) (quadrantInterval s₁ ∩ Set.Iic (saddleF θ s₁)) := by
  refine strictAntiOn_of_deriv_neg
    ((convex_quadrantInterval s₁).inter (convex_Iic _))
    ((analyticOnNhd_uFunc hθ s₁).continuousOn.mono Set.inter_subset_left) fun f hf ↦ ?_
  rw [interior_inter, (isOpen_quadrantInterval s₁).interior_eq, interior_Iic] at hf
  rw [deriv_uFunc_eq hθ s₁ f hf.1]
  exact PForm_neg_of_lt hθ s₁ f hf.1 hf.2

/-- `uFunc θ` is strictly increasing on `quadrantInterval s₁ ∩ [saddleF θ s₁, ∞)`. -/
theorem strictMonoOn_uFunc {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ : Bool) :
    StrictMonoOn (uFunc θ) (quadrantInterval s₁ ∩ Set.Ici (saddleF θ s₁)) := by
  refine strictMonoOn_of_deriv_pos
    ((convex_quadrantInterval s₁).inter (convex_Ici _))
    ((analyticOnNhd_uFunc hθ s₁).continuousOn.mono Set.inter_subset_left) fun f hf ↦ ?_
  rw [interior_inter, (isOpen_quadrantInterval s₁).interior_eq, interior_Ici] at hf
  rw [deriv_uFunc_eq hθ s₁ f hf.1]
  exact PForm_pos_of_gt hθ s₁ f hf.1 hf.2

/-- `sFunc θ` is strictly increasing on `quadrantInterval s₂ ∩ (-∞, saddleG θ s₂]`. -/
theorem strictMonoOn_sFunc {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₂ : Bool) :
    StrictMonoOn (sFunc θ) (quadrantInterval s₂ ∩ Set.Iic (saddleG θ s₂)) := by
  refine strictMonoOn_of_deriv_pos
    ((convex_quadrantInterval s₂).inter (convex_Iic _))
    ((analyticOnNhd_sFunc hθ s₂).continuousOn.mono Set.inter_subset_left) fun g hg ↦ ?_
  rw [interior_inter, (isOpen_quadrantInterval s₂).interior_eq, interior_Iic] at hg
  rw [deriv_sFunc_eq hθ s₂ g hg.1]
  exact SForm_pos_of_lt hθ s₂ g hg.1 hg.2

/-- `sFunc θ` is strictly decreasing on `quadrantInterval s₂ ∩ [saddleG θ s₂, ∞)`. -/
theorem strictAntiOn_sFunc {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₂ : Bool) :
    StrictAntiOn (sFunc θ) (quadrantInterval s₂ ∩ Set.Ici (saddleG θ s₂)) := by
  refine strictAntiOn_of_deriv_neg
    ((convex_quadrantInterval s₂).inter (convex_Ici _))
    ((analyticOnNhd_sFunc hθ s₂).continuousOn.mono Set.inter_subset_left) fun g hg ↦ ?_
  rw [interior_inter, (isOpen_quadrantInterval s₂).interior_eq, interior_Ici] at hg
  rw [deriv_sFunc_eq hθ s₂ g hg.1]
  exact SForm_neg_of_gt hθ s₂ g hg.1 hg.2

/-- Global minimum of `uFunc θ` on `quadrantInterval s₁` at `saddleF θ s₁`. -/
theorem uFunc_saddleF_le {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ : Bool)
    {f : ℝ} (hf : f ∈ quadrantInterval s₁) :
    uFunc θ (saddleF θ s₁) ≤ uFunc θ f := by
  have hs := saddleF_mem_quadrantInterval hθ s₁
  rcases le_total f (saddleF θ s₁) with hle | hge
  · exact (strictAntiOn_uFunc hθ s₁).antitoneOn ⟨hf, hle⟩ ⟨hs, le_rfl⟩ hle
  · exact (strictMonoOn_uFunc hθ s₁).monotoneOn ⟨hs, le_rfl⟩ ⟨hf, hge⟩ hge

/-- Global maximum of `sFunc θ` on `quadrantInterval s₂` at `saddleG θ s₂`. -/
theorem sFunc_le_saddleG {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₂ : Bool)
    {g : ℝ} (hg : g ∈ quadrantInterval s₂) :
    sFunc θ g ≤ sFunc θ (saddleG θ s₂) := by
  have hs := saddleG_mem_quadrantInterval hθ s₂
  rcases le_total g (saddleG θ s₂) with hle | hge
  · exact (strictMonoOn_sFunc hθ s₂).monotoneOn ⟨hg, hle⟩ ⟨hs, le_rfl⟩ hle
  · exact (strictAntiOn_sFunc hθ s₂).antitoneOn ⟨hs, le_rfl⟩ ⟨hg, hge⟩ hge

/-- Fréchet derivative `dΦ(f, g) = P(f) df + S(g) dg` on `quadrant s₁ s₂`. -/
theorem hasFDerivAt_PhiForm {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) {s₁ s₂ : Bool}
    {z : ℝ × ℝ} (hz : z ∈ quadrant s₁ s₂) :
    HasFDerivAt (PhiForm θ)
      (PForm θ z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        SForm θ z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have hu := (hasDerivAt_uFunc hθ hz.1).comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have hs := (hasDerivAt_sFunc hθ hz.2).comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  exact ((hu.add hs).congr_fderiv (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp))

/-- Unique 2D critical point of `PhiForm θ` in each open quadrant `quadrant s₁ s₂`:
`fderiv ℝ (PhiForm θ) z = 0 ↔ z = (saddleF θ s₁, saddleG θ s₂)`. -/
theorem fderiv_PhiForm_eq_zero_iff {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) {s₁ s₂ : Bool}
    {z : ℝ × ℝ} (hz : z ∈ quadrant s₁ s₂) :
    fderiv ℝ (PhiForm θ) z = 0 ↔ z = (saddleF θ s₁, saddleG θ s₂) := by
  rw [(hasFDerivAt_PhiForm hθ hz).fderiv]
  constructor
  · intro h0
    have h1 : PForm θ z.1 = 0 := by
      simpa using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, 0)) h0
    have h2 : SForm θ z.2 = 0 := by
      simpa using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1)) h0
    have hf : z.1 = saddleF θ s₁ := by
      rcases lt_trichotomy z.1 (saddleF θ s₁) with hlt | heq | hgt
      · exact absurd h1 (PForm_neg_of_lt hθ s₁ z.1 hz.1 hlt).ne
      · exact heq
      · exact absurd h1 (PForm_pos_of_gt hθ s₁ z.1 hz.1 hgt).ne'
    have hg : z.2 = saddleG θ s₂ := by
      rcases lt_trichotomy z.2 (saddleG θ s₂) with hlt | heq | hgt
      · exact absurd h2 (SForm_pos_of_lt hθ s₂ z.2 hz.2 hlt).ne'
      · exact heq
      · exact absurd h2 (SForm_neg_of_gt hθ s₂ z.2 hz.2 hgt).ne
    exact Prod.ext hf hg
  · intro heq
    rw [heq]
    simp [PForm_saddleF hθ s₁, SForm_saddleG hθ s₂]

/-- Positive second derivative `u''(f₀) > 0` at the saddle coordinate `f₀ = saddleF θ s₁`. -/
theorem second_deriv_uFunc_saddleF_pos {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ : Bool) :
    0 < deriv (deriv (uFunc θ)) (saddleF θ s₁) := by
  set f₀ := saddleF θ s₁
  have hf₀ : f₀ ∈ quadrantInterval s₁ := saddleF_mem_quadrantInterval hθ s₁
  have hnhds : quadrantInterval s₁ ∈ nhds f₀ := (isOpen_quadrantInterval s₁).mem_nhds hf₀
  have h1 : deriv (uFunc θ) =ᶠ[nhds f₀] PForm θ :=
    Filter.eventuallyEq_of_mem hnhds (deriv_uFunc_eq hθ s₁)
  set denom : ℝ → ℝ := fun f ↦ (θ.alpha + 1) * f * xi3Eval θ f
  have h2 : PForm θ =ᶠ[nhds f₀] fun f ↦ piEval θ f / denom f :=
    Filter.eventuallyEq_of_mem hnhds fun f hf ↦
      PForm_eq_piEval hθ f (ne_zero_of_mem_quadrantInterval hf)
  rw [h1.deriv_eq, h2.deriv_eq]
  set A := (2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta2 ^ 2
  set B := θ.alpha * (2 * (θ.a * (θ.a - 1) + θ.b ^ 2) * θ.zeta1 * θ.zeta2)
  set C := (θ.a ^ 2 + θ.b ^ 2) * θ.zeta1 ^ 2
  have hpi : HasDerivAt (piEval θ) (2 * A * f₀ + B) f₀ := by
    have hid : HasDerivAt (fun f : ℝ ↦ f) 1 f₀ := hasDerivAt_id f₀
    exact ((((hid.pow 2).const_mul A).add (hid.const_mul B)).sub_const C).congr_deriv (by ring)
  have hden_diff : DifferentiableAt ℝ denom f₀ :=
    ((differentiableAt_id (𝕜 := ℝ) (x := f₀)).const_mul (θ.alpha + 1)).mul
      (hasDerivAt_xi3Eval θ f₀).differentiableAt
  have hα : 0 < θ.alpha + 1 := by linarith [hθ.2.2.2]
  have hξ : 0 < xi3Eval θ f₀ := xi3Eval_pos hθ f₀
  have hden_ne : denom f₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hα.ne' (ne_zero_of_mem_quadrantInterval hf₀)) hξ.ne'
  change 0 < deriv (piEval θ / denom) f₀
  rw [(hpi.div hden_diff.hasDerivAt hden_ne).deriv, piEval_saddleF hθ s₁]
  have hdiv : ((2 * A * f₀ + B) * denom f₀ - 0 * deriv denom f₀) / denom f₀ ^ 2 =
      (2 * A * f₀ + B) / denom f₀ := by field_simp; ring
  rw [hdiv]
  have hA := piLead_pos hθ; have hC := piConst_pos hθ
  set disc := Real.sqrt (B ^ 2 + 4 * A * C)
  have hdisc : 0 < disc := Real.sqrt_pos.mpr (by positivity)
  have hA_ne : A ≠ 0 := hA.ne'
  cases s₁
  · have hlin : 2 * A * f₀ + B = -disc := by
      change 2 * A * ((-B - disc) / (2 * A)) + B = -disc; field_simp; ring
    have hden_neg : denom f₀ < 0 := by
      rw [mem_quadrantInterval_false] at hf₀
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα hf₀) hξ
    rw [hlin]; exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hdisc) hden_neg
  · have hlin : 2 * A * f₀ + B = disc := by
      change 2 * A * ((-B + disc) / (2 * A)) + B = disc; field_simp; ring
    have hden_pos : 0 < denom f₀ := by
      rw [mem_quadrantInterval_true] at hf₀
      exact mul_pos (mul_pos hα hf₀) hξ
    rw [hlin]; exact div_pos hdisc hden_pos

/-- Negative second derivative `s''(g₀) < 0` at the saddle coordinate `g₀ = saddleG θ s₂`. -/
theorem second_deriv_sFunc_saddleG_neg {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₂ : Bool) :
    deriv (deriv (sFunc θ)) (saddleG θ s₂) < 0 := by
  set g₀ := saddleG θ s₂
  have hg₀ : g₀ ∈ quadrantInterval s₂ := saddleG_mem_quadrantInterval hθ s₂
  have hnhds : quadrantInterval s₂ ∈ nhds g₀ := (isOpen_quadrantInterval s₂).mem_nhds hg₀
  have h1 : deriv (sFunc θ) =ᶠ[nhds g₀] SForm θ :=
    Filter.eventuallyEq_of_mem hnhds (deriv_sFunc_eq hθ s₂)
  set denom : ℝ → ℝ := fun g ↦ (θ.alpha + 1) * g * xi2Eval θ g
  have h2 : SForm θ =ᶠ[nhds g₀] fun g ↦ -sigmaEval θ g / denom g :=
    Filter.eventuallyEq_of_mem hnhds fun g hg ↦
      SForm_eq_sigmaEval hθ g (ne_zero_of_mem_quadrantInterval hg)
  rw [h1.deriv_eq, h2.deriv_eq]
  set A := (2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2)
  set B := θ.alpha * (-2 * (θ.a - 1) * θ.zeta1)
  set C := θ.zeta1 ^ 2
  have hsig : HasDerivAt (fun g : ℝ ↦ -sigmaEval θ g) (-(2 * A * g₀ + B)) g₀ := by
    have hid : HasDerivAt (fun g : ℝ ↦ g) 1 g₀ := hasDerivAt_id g₀
    exact ((((hid.pow 2).const_mul A).add (hid.const_mul B)).sub_const C |>.neg).congr_deriv
      (by ring)
  have hden_diff : DifferentiableAt ℝ denom g₀ :=
    ((differentiableAt_id (𝕜 := ℝ) (x := g₀)).const_mul (θ.alpha + 1)).mul
      (hasDerivAt_xi2Eval θ g₀).differentiableAt
  have hα : 0 < θ.alpha + 1 := by linarith [hθ.2.2.2]
  have hξ : 0 < xi2Eval θ g₀ := xi2Eval_pos hθ g₀
  have hden_ne : denom g₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hα.ne' (ne_zero_of_mem_quadrantInterval hg₀)) hξ.ne'
  change deriv ((fun g : ℝ ↦ -sigmaEval θ g) / denom) g₀ < 0
  rw [(hsig.div hden_diff.hasDerivAt hden_ne).deriv, sigmaEval_saddleG hθ s₂]
  have hdiv : (-(2 * A * g₀ + B) * denom g₀ - -0 * deriv denom g₀) / denom g₀ ^ 2 =
      -(2 * A * g₀ + B) / denom g₀ := by field_simp; ring
  rw [hdiv]
  have hA := sigmaLead_pos hθ; have hC := sigmaConst_pos hθ
  set disc := Real.sqrt (B ^ 2 + 4 * A * C)
  have hdisc : 0 < disc := Real.sqrt_pos.mpr (by positivity)
  have hA_ne : A ≠ 0 := hA.ne'
  cases s₂
  · have hlin : 2 * A * g₀ + B = -disc := by
      change 2 * A * ((-B - disc) / (2 * A)) + B = -disc; field_simp; ring
    have hden_neg : denom g₀ < 0 := by
      rw [mem_quadrantInterval_false] at hg₀
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα hg₀) hξ
    rw [hlin, neg_neg]; exact div_neg_of_pos_of_neg hdisc hden_neg
  · have hlin : 2 * A * g₀ + B = disc := by
      change 2 * A * ((-B + disc) / (2 * A)) + B = disc; field_simp; ring
    have hden_pos : 0 < denom g₀ := by
      rw [mem_quadrantInterval_true] at hg₀
      exact mul_pos (mul_pos hα hg₀) hξ
    rw [hlin]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hdisc) hden_pos

/-- Diagonal nondegenerate saddle Hessian of `PhiForm θ` at `p = (saddleF θ s₁, saddleG θ s₂)`:
the second Fréchet derivative `fderiv ℝ (fderiv ℝ (PhiForm θ)) p` is invertible and maps tangent
directions `(v₁, v₂)` to `u''(f₀) v₁ df + s''(g₀) v₂ dg` with signature `(+, -)`. -/
theorem hasFDerivAt_fderiv_PhiForm_saddle {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    (s₁ s₂ : Bool) :
    let p : ℝ × ℝ := (saddleF θ s₁, saddleG θ s₂)
    let u2 : ℝ := deriv (deriv (uFunc θ)) (saddleF θ s₁)
    let s2 : ℝ := deriv (deriv (sFunc θ)) (saddleG θ s₂)
    let H : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
      (u2 • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        (s2 • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
    HasFDerivAt (fderiv ℝ (PhiForm θ)) H p ∧
      Function.Bijective (fderiv ℝ (fderiv ℝ (PhiForm θ)) p) ∧
      0 < u2 ∧ s2 < 0 := by
  let p : ℝ × ℝ := (saddleF θ s₁, saddleG θ s₂)
  let u2 : ℝ := deriv (deriv (uFunc θ)) (saddleF θ s₁)
  let s2 : ℝ := deriv (deriv (sFunc θ)) (saddleG θ s₂)
  let H : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℝ) :=
    (u2 • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (s2 • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hf₀ := saddleF_mem_quadrantInterval hθ s₁
  have hg₀ := saddleG_mem_quadrantInterval hθ s₂
  have hp_mem : p ∈ quadrant s₁ s₂ := ⟨hf₀, hg₀⟩
  have hu' : HasDerivAt (deriv (uFunc θ)) u2 (saddleF θ s₁) :=
    (analyticOnNhd_uFunc hθ s₁ _ hf₀).deriv.differentiableAt.hasDerivAt
  have hs' : HasDerivAt (deriv (sFunc θ)) s2 (saddleG θ s₂) :=
    (analyticOnNhd_sFunc hθ s₂ _ hg₀).deriv.differentiableAt.hasDerivAt
  have hu_f : HasFDerivAt (fun w : ℝ × ℝ ↦ deriv (uFunc θ) w.1)
      (u2 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hu'.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp [smul_eq_mul])
  have hs_f : HasFDerivAt (fun w : ℝ × ℝ ↦ deriv (sFunc θ) w.2)
      (s2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hs'.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp [smul_eq_mul])
  have hsum : HasFDerivAt (fun w : ℝ × ℝ ↦
      deriv (uFunc θ) w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv (sFunc θ) w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) H p :=
    (hu_f.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
      (hs_f.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hev : fderiv ℝ (PhiForm θ) =ᶠ[nhds p] fun w : ℝ × ℝ ↦
      deriv (uFunc θ) w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv (sFunc θ) w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    filter_upwards [(isOpen_quadrant s₁ s₂).mem_nhds hp_mem] with w hw
    rw [(hasFDerivAt_PhiForm hθ hw).fderiv, deriv_uFunc_eq hθ s₁ w.1 hw.1,
      deriv_sFunc_eq hθ s₂ w.2 hw.2]
  have hd_H : HasFDerivAt (fderiv ℝ (PhiForm θ)) H p := hsum.congr_of_eventuallyEq hev
  have hu2_pos : 0 < u2 := second_deriv_uFunc_saddleF_pos hθ s₁
  have hs2_neg : s2 < 0 := second_deriv_sFunc_saddleG_neg hθ s₂
  refine ⟨hd_H, ?_, hu2_pos, hs2_neg⟩
  rw [hd_H.fderiv]
  refine ⟨fun v₁ v₂ hv ↦ ?_, fun L ↦ ?_⟩
  · have hfst : (H v₁) (1, 0) = (H v₂) (1, 0) :=
      congrArg (fun M : (ℝ × ℝ) →L[ℝ] ℝ ↦ M (1, 0)) hv
    have hsnd : (H v₁) (0, 1) = (H v₂) (0, 1) :=
      congrArg (fun M : (ℝ × ℝ) →L[ℝ] ℝ ↦ M (0, 1)) hv
    simp only [H, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at hfst hsnd
    exact Prod.ext (mul_right_cancel₀ hu2_pos.ne' (by linarith))
      (mul_right_cancel₀ hs2_neg.ne (by linarith))
  · refine ⟨(L (1, 0) / u2, L (0, 1) / s2), ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_⟩
    have hL : L (x, y) = x * L (1, 0) + y * L (0, 1) := by
      have hxy : (x, y) = x • (1, 0) + y • (0, 1) := by ext <;> simp
      conv_lhs => rw [hxy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [H, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, hL]
    field_simp [hu2_pos.ne', hs2_neg.ne]

private theorem tendsto_log_abs_nhdsNE_zero :
    Filter.Tendsto (fun x : ℝ ↦ Real.log |x|) (nhdsWithin 0 {0}ᶜ) Filter.atBot := by
  simpa [Real.log_abs] using Real.tendsto_log_nhdsNE_zero

private theorem tendsto_abs_atTop :
    Filter.Tendsto (abs : ℝ → ℝ) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun x hx ↦ hx.trans (le_abs_self x)⟩

private theorem tendsto_abs_atBot :
    Filter.Tendsto (abs : ℝ → ℝ) Filter.atBot Filter.atTop :=
  Filter.tendsto_atBot_atTop.mpr fun b ↦
    ⟨-b, fun x hx ↦ (by linarith : b ≤ -x).trans (neg_le_abs x)⟩

private theorem uFunc_log_lower {θ : ChargeParams ℝ} {c f : ℝ} (hc : 0 < c) (hf : f ≠ 0)
    (hle : c * (1 + f ^ 2) ≤ xi3Eval θ f) :
    (2 - (θ.alpha + 1)⁻¹) * Real.log |f| + Real.log c ≤ uFunc θ f := by
  have habs : 0 < |f| := abs_pos.mpr hf
  have hcf : c * |f| ^ 2 ≤ xi3Eval θ f := by
    have : c * f ^ 2 ≤ c * (1 + f ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    rw [sq_abs]; linarith
  have hlog := Real.log_le_log (by positivity) hcf
  rw [Real.log_mul hc.ne' (pow_ne_zero 2 habs.ne'), Real.log_pow] at hlog
  simp only [Nat.cast_ofNat] at hlog
  rw [uFunc_def]; linarith

private theorem sFunc_log_upper {θ : ChargeParams ℝ} {c g : ℝ} (hc : 0 < c) (hg : g ≠ 0)
    (hle : c * (1 + g ^ 2) ≤ xi2Eval θ g) :
    sFunc θ g ≤ ((θ.alpha + 1)⁻¹ - 2) * Real.log |g| - Real.log c := by
  have habs : 0 < |g| := abs_pos.mpr hg
  have hcg : c * |g| ^ 2 ≤ xi2Eval θ g := by
    have : c * g ^ 2 ≤ c * (1 + g ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    rw [sq_abs]; linarith
  have hlog := Real.log_le_log (by positivity) hcg
  rw [Real.log_mul hc.ne' (pow_ne_zero 2 habs.ne'), Real.log_pow] at hlog
  simp only [Nat.cast_ofNat] at hlog
  rw [sFunc_def]; linarith

private theorem uFunc_tendsto_zero {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) :
    Filter.Tendsto (uFunc θ) (nhdsWithin 0 {0}ᶜ) Filter.atTop := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_le_xi3Eval hθ
  have hneg : -(θ.alpha + 1)⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr (by linarith [hθ.2.2.2]))
  have h1 : Filter.Tendsto (fun f : ℝ ↦ -(θ.alpha + 1)⁻¹ * Real.log |f|)
      (nhdsWithin 0 {0}ᶜ) Filter.atTop := by
    simpa [mul_comm] using tendsto_log_abs_nhdsNE_zero.atBot_mul_const_of_neg hneg
  refine Filter.tendsto_atTop_mono (fun f ↦ ?_)
    (Filter.tendsto_atTop_add_const_right (nhdsWithin (0 : ℝ) {0}ᶜ) (Real.log c) h1)
  have hcf : c ≤ xi3Eval θ f := by
    have : c * 1 ≤ c * (1 + f ^ 2) := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg f]) hc.le
    linarith [hle f]
  rw [uFunc_def]; linarith [Real.log_le_log hc hcf]

/-- `uFunc θ f → +∞` as `f → 0` within `quadrantInterval s₁`. -/
theorem tendsto_uFunc_zero {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ : Bool) :
    Filter.Tendsto (uFunc θ) (nhdsWithin 0 (quadrantInterval s₁)) Filter.atTop :=
  (uFunc_tendsto_zero hθ).mono_left
    (nhdsWithin_mono 0 fun _ hf ↦ ne_zero_of_mem_quadrantInterval hf)

private theorem tendsto_uFunc_atTop {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) :
    Filter.Tendsto (uFunc θ) Filter.atTop Filter.atTop := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_le_xi3Eval hθ
  have hk : 0 < 2 - (θ.alpha + 1)⁻¹ := by
    have := inv_lt_one_of_one_lt₀ (by linarith [hθ.2.2.2] : 1 < θ.alpha + 1); linarith
  refine Filter.tendsto_atTop_mono' Filter.atTop
    (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun f hf ↦ uFunc_log_lower hc hf.ne' (hle f))
    (Filter.tendsto_atTop_add_const_right Filter.atTop (Real.log c)
      ((Real.tendsto_log_atTop.comp tendsto_abs_atTop).const_mul_atTop hk))

private theorem tendsto_uFunc_atBot {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) :
    Filter.Tendsto (uFunc θ) Filter.atBot Filter.atTop := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_le_xi3Eval hθ
  have hk : 0 < 2 - (θ.alpha + 1)⁻¹ := by
    have := inv_lt_one_of_one_lt₀ (by linarith [hθ.2.2.2] : 1 < θ.alpha + 1); linarith
  refine Filter.tendsto_atTop_mono' Filter.atBot
    (Filter.eventually_lt_atBot (0 : ℝ) |>.mono fun f hf ↦ uFunc_log_lower hc hf.ne (hle f))
    (Filter.tendsto_atTop_add_const_right Filter.atBot (Real.log c)
      ((Real.tendsto_log_atTop.comp tendsto_abs_atBot).const_mul_atTop hk))

/-- `uFunc θ f → +∞` at the infinite end of `quadrantInterval s₁`. -/
theorem tendsto_uFunc_infty {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ : Bool) :
    Filter.Tendsto (uFunc θ) (if s₁ then Filter.atTop else Filter.atBot) Filter.atTop := by
  cases s₁
  · simpa using tendsto_uFunc_atBot hθ
  · simpa using tendsto_uFunc_atTop hθ

/-- `sFunc θ g → -∞` as `g → 0` within `quadrantInterval s₂`. -/
theorem tendsto_sFunc_zero {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₂ : Bool) :
    Filter.Tendsto (sFunc θ) (nhdsWithin 0 (quadrantInterval s₂)) Filter.atBot := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_le_xi2Eval hθ
  have hpos : 0 < (θ.alpha + 1)⁻¹ := inv_pos.mpr (by linarith [hθ.2.2.2])
  have h1 : Filter.Tendsto (fun g : ℝ ↦ (θ.alpha + 1)⁻¹ * Real.log |g|)
      (nhdsWithin 0 {0}ᶜ) Filter.atBot := by
    simpa [mul_comm] using tendsto_log_abs_nhdsNE_zero.atBot_mul_const hpos
  have h3 : Filter.Tendsto (sFunc θ) (nhdsWithin 0 {0}ᶜ) Filter.atBot := by
    refine Filter.tendsto_atBot_mono (fun g ↦ ?_)
      (Filter.tendsto_atBot_add_const_right (nhdsWithin (0 : ℝ) {0}ᶜ) (-Real.log c) h1)
    have hcg : c ≤ xi2Eval θ g := by
      have : c * 1 ≤ c * (1 + g ^ 2) := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg g]) hc.le
      linarith [hle g]
    rw [sFunc_def]; linarith [Real.log_le_log hc hcg]
  exact h3.mono_left (nhdsWithin_mono 0 fun _ hg ↦ ne_zero_of_mem_quadrantInterval hg)

private theorem tendsto_sFunc_atTop {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) :
    Filter.Tendsto (sFunc θ) Filter.atTop Filter.atBot := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_le_xi2Eval hθ
  have hk : (θ.alpha + 1)⁻¹ - 2 < 0 := by
    have := inv_lt_one_of_one_lt₀ (by linarith [hθ.2.2.2] : 1 < θ.alpha + 1); linarith
  refine Filter.tendsto_atBot_mono' Filter.atTop
    (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun g hg ↦ by
      simpa [sub_eq_add_neg] using sFunc_log_upper hc hg.ne' (hle g))
    (Filter.tendsto_atBot_add_const_right Filter.atTop (-Real.log c)
      ((Real.tendsto_log_atTop.comp tendsto_abs_atTop).const_mul_atTop_of_neg hk))

private theorem tendsto_sFunc_atBot {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) :
    Filter.Tendsto (sFunc θ) Filter.atBot Filter.atBot := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_le_xi2Eval hθ
  have hk : (θ.alpha + 1)⁻¹ - 2 < 0 := by
    have := inv_lt_one_of_one_lt₀ (by linarith [hθ.2.2.2] : 1 < θ.alpha + 1); linarith
  refine Filter.tendsto_atBot_mono' Filter.atBot
    (Filter.eventually_lt_atBot (0 : ℝ) |>.mono fun g hg ↦ by
      simpa [sub_eq_add_neg] using sFunc_log_upper hc hg.ne (hle g))
    (Filter.tendsto_atBot_add_const_right Filter.atBot (-Real.log c)
      ((Real.tendsto_log_atTop.comp tendsto_abs_atBot).const_mul_atTop_of_neg hk))

/-- `sFunc θ g → -∞` at the infinite end of `quadrantInterval s₂`. -/
theorem tendsto_sFunc_infty {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₂ : Bool) :
    Filter.Tendsto (sFunc θ) (if s₂ then Filter.atTop else Filter.atBot) Filter.atBot := by
  cases s₂
  · simpa using tendsto_sFunc_atBot hθ
  · simpa using tendsto_sFunc_atTop hθ

private theorem exists_atBot_of_tendsto {F : ℝ → ℝ}
    (hF : Filter.Tendsto F Filter.atBot Filter.atTop) (b M : ℝ) :
    ∃ x ∈ quadrantInterval false, x < b ∧ M < F x := by
  obtain ⟨x, hx1, hx2, hx3⟩ := ((Filter.eventually_lt_atBot 0).and
    ((Filter.eventually_lt_atBot b).and (hF.eventually (Filter.eventually_gt_atTop M)))).exists
  exact ⟨x, mem_quadrantInterval_false.mpr hx1, hx2, hx3⟩

private theorem exists_atTop_of_tendsto {F : ℝ → ℝ}
    (hF : Filter.Tendsto F Filter.atTop Filter.atTop) (b M : ℝ) :
    ∃ x ∈ quadrantInterval true, b < x ∧ M < F x := by
  obtain ⟨x, hx1, hx2, hx3⟩ := ((Filter.eventually_gt_atTop 0).and
    ((Filter.eventually_gt_atTop b).and (hF.eventually (Filter.eventually_gt_atTop M)))).exists
  exact ⟨x, mem_quadrantInterval_true.mpr hx1, hx2, hx3⟩

private theorem exists_Ioi_of_tendsto {F : ℝ → ℝ}
    (hF : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    {b : ℝ} (hb : 0 < b) (M : ℝ) : ∃ x ∈ quadrantInterval true, x < b ∧ M < F x := by
  have h1 : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), x ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  have h2 : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), x < b := nhdsWithin_le_nhds (Iio_mem_nhds hb)
  have h3 : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0), M < F x :=
    hF.eventually (Filter.eventually_gt_atTop M)
  obtain ⟨x, hx1, hx2, hx3⟩ := (h1.and (h2.and h3)).exists
  exact ⟨x, mem_quadrantInterval_true.mpr hx1, hx2, hx3⟩

private theorem exists_Iio_of_tendsto {F : ℝ → ℝ}
    (hF : Filter.Tendsto F (nhdsWithin 0 (Set.Iio 0)) Filter.atTop)
    {b : ℝ} (hb : b < 0) (M : ℝ) : ∃ x ∈ quadrantInterval false, b < x ∧ M < F x := by
  have h1 : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Iio 0), x ∈ Set.Iio (0 : ℝ) := self_mem_nhdsWithin
  have h2 : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Iio 0), b < x := nhdsWithin_le_nhds (Ioi_mem_nhds hb)
  have h3 : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Iio 0), M < F x :=
    hF.eventually (Filter.eventually_gt_atTop M)
  obtain ⟨x, hx1, hx2, hx3⟩ := (h1.and (h2.and h3)).exists
  exact ⟨x, mem_quadrantInterval_false.mpr hx1, hx2, hx3⟩

/-- For any `M : ℝ`, `uFunc θ` exceeds `M` at some `f ∈ quadrantInterval s₁` with
`f < saddleF θ s₁`. -/
theorem exists_lt_saddleF_gt {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ : Bool) :
    ∀ M : ℝ, ∃ f ∈ quadrantInterval s₁, f < saddleF θ s₁ ∧ M < uFunc θ f := fun M ↦ by
  have hs := saddleF_mem_quadrantInterval hθ s₁
  cases s₁
  · exact exists_atBot_of_tendsto (tendsto_uFunc_atBot hθ) _ M
  · exact exists_Ioi_of_tendsto (tendsto_uFunc_zero hθ true) (mem_quadrantInterval_true.mp hs) M

/-- For any `M : ℝ`, `uFunc θ` exceeds `M` at some `f ∈ quadrantInterval s₁` with
`saddleF θ s₁ < f`. -/
theorem exists_gt_saddleF_gt {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ : Bool) :
    ∀ M : ℝ, ∃ f ∈ quadrantInterval s₁, saddleF θ s₁ < f ∧ M < uFunc θ f := fun M ↦ by
  have hs := saddleF_mem_quadrantInterval hθ s₁
  cases s₁
  · exact exists_Iio_of_tendsto (tendsto_uFunc_zero hθ false) (mem_quadrantInterval_false.mp hs) M
  · exact exists_atTop_of_tendsto (tendsto_uFunc_atTop hθ) _ M

/-- For any `M : ℝ`, `sFunc θ` drops below `M` at some `g ∈ quadrantInterval s₂` with
`g < saddleG θ s₂`. -/
theorem exists_lt_saddleG_lt {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₂ : Bool) :
    ∀ M : ℝ, ∃ g ∈ quadrantInterval s₂, g < saddleG θ s₂ ∧ sFunc θ g < M := fun M ↦ by
  have hs := saddleG_mem_quadrantInterval hθ s₂
  cases s₂
  · obtain ⟨g, hg1, hg2, hg3⟩ := exists_atBot_of_tendsto
      (Filter.tendsto_neg_atBot_atTop.comp (tendsto_sFunc_atBot hθ)) (saddleG θ false) (-M)
    exact ⟨g, hg1, hg2, by dsimp at hg3; linarith⟩
  · obtain ⟨g, hg1, hg2, hg3⟩ := exists_Ioi_of_tendsto
      (Filter.tendsto_neg_atBot_atTop.comp (tendsto_sFunc_zero hθ true))
      (mem_quadrantInterval_true.mp hs) (-M)
    exact ⟨g, hg1, hg2, by dsimp at hg3; linarith⟩

/-- For any `M : ℝ`, `sFunc θ` drops below `M` at some `g ∈ quadrantInterval s₂` with
`saddleG θ s₂ < g`. -/
theorem exists_gt_saddleG_lt {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₂ : Bool) :
    ∀ M : ℝ, ∃ g ∈ quadrantInterval s₂, saddleG θ s₂ < g ∧ sFunc θ g < M := fun M ↦ by
  have hs := saddleG_mem_quadrantInterval hθ s₂
  cases s₂
  · obtain ⟨g, hg1, hg2, hg3⟩ := exists_Iio_of_tendsto
      (Filter.tendsto_neg_atBot_atTop.comp (tendsto_sFunc_zero hθ false))
      (mem_quadrantInterval_false.mp hs) (-M)
    exact ⟨g, hg1, hg2, by dsimp at hg3; linarith⟩
  · obtain ⟨g, hg1, hg2, hg3⟩ := exists_atTop_of_tendsto
      (Filter.tendsto_neg_atBot_atTop.comp (tendsto_sFunc_atTop hθ)) (saddleG θ true) (-M)
    exact ⟨g, hg1, hg2, by dsimp at hg3; linarith⟩

/-! ### 3. Scaling identity for `saddleVal` -/

private theorem saddleF_scale_zeta2 {θ : ChargeParams ℝ} {lam : ℝ} (hlam : 0 < lam) (s₁ : Bool) :
    saddleF ⟨θ.a, θ.b, θ.zeta1, lam * θ.zeta2, θ.alpha⟩ s₁ = saddleF θ s₁ / lam := by
  set A := (2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2) * θ.zeta2 ^ 2
  set B := θ.alpha * (2 * (θ.a * (θ.a - 1) + θ.b ^ 2) * θ.zeta1 * θ.zeta2)
  set C := (θ.a ^ 2 + θ.b ^ 2) * θ.zeta1 ^ 2
  have hdisc_eq :
      (θ.alpha * (2 * (θ.a * (θ.a - 1) + θ.b ^ 2) * θ.zeta1 * (lam * θ.zeta2))) ^ 2 +
        4 * ((2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2) * (lam * θ.zeta2) ^ 2) *
          ((θ.a ^ 2 + θ.b ^ 2) * θ.zeta1 ^ 2) = lam ^ 2 * (B ^ 2 + 4 * A * C) := by
    dsimp [A, B, C]; ring
  have hsqrt_eq : Real.sqrt
      ((θ.alpha * (2 * (θ.a * (θ.a - 1) + θ.b ^ 2) * θ.zeta1 * (lam * θ.zeta2))) ^ 2 +
        4 * ((2 * θ.alpha + 1) * ((θ.a - 1) ^ 2 + θ.b ^ 2) * (lam * θ.zeta2) ^ 2) *
          ((θ.a ^ 2 + θ.b ^ 2) * θ.zeta1 ^ 2)) = lam * Real.sqrt (B ^ 2 + 4 * A * C) := by
    rw [hdisc_eq, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]
  dsimp [saddleF]; rw [hsqrt_eq]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  cases s₁ <;> dsimp [A, B, C] <;> field_simp

private theorem xi3Eval_scale_zeta2 (θ : ChargeParams ℝ) {lam : ℝ} (hlam : lam ≠ 0) (f : ℝ) :
    xi3Eval ⟨θ.a, θ.b, θ.zeta1, lam * θ.zeta2, θ.alpha⟩ (f / lam) = xi3Eval θ f := by
  rw [xi3Eval_def, xi3Eval_def]; field_simp

/-- Scaling identity for `saddleVal` under rescaling `ζ₂ ↦ lam * ζ₂` (`lam > 0`):
`saddleVal (ζ₂ ↦ lam * ζ₂) = saddleVal + log lam / (α + 1)`. -/
theorem saddleVal_scale_zeta2 {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    {lam : ℝ} (hlam : 0 < lam) (s₁ s₂ : Bool) :
    saddleVal ⟨θ.a, θ.b, θ.zeta1, lam * θ.zeta2, θ.alpha⟩ s₁ s₂ =
      saddleVal θ s₁ s₂ + Real.log lam / (θ.alpha + 1) := by
  let θ' : ChargeParams ℝ := ⟨θ.a, θ.b, θ.zeta1, lam * θ.zeta2, θ.alpha⟩
  have hf_ne := ne_zero_of_mem_quadrantInterval (saddleF_mem_quadrantInterval hθ s₁)
  have hlog : Real.log |saddleF θ s₁ / lam| = Real.log |saddleF θ s₁| - Real.log lam := by
    rw [abs_div, abs_of_pos hlam, Real.log_div (abs_ne_zero.mpr hf_ne) hlam.ne']
  have hu : uFunc θ' (saddleF θ' s₁) =
      uFunc θ (saddleF θ s₁) + Real.log lam / (θ.alpha + 1) := by
    rw [saddleF_scale_zeta2 hlam s₁, uFunc_def, uFunc_def,
      xi3Eval_scale_zeta2 θ hlam.ne' (saddleF θ s₁), hlog]
    ring
  rw [saddleVal_def, Phi_def, saddleVal_def, Phi_def, hu]
  change _ + sFunc θ (saddleG θ s₂) = _; ring

/-! ### 4. Topological separation of `{Φ > c₀}` and `{Φ < c₀}` -/

/-- Left connected component `L = {(f, g) ∈ quadrant s₁ s₂ | f < f₀ ∧ c₀ < Φ(f, g)}` of
`{Φ > c₀}`. -/
def leftAbove (θ : ChargeParams ℝ) (s₁ s₂ : Bool) : Set (ℝ × ℝ) :=
  {z ∈ quadrant s₁ s₂ | z.1 < saddleF θ s₁ ∧ saddleVal θ s₁ s₂ < PhiForm θ z}

/-- Right connected component `R = {(f, g) ∈ quadrant s₁ s₂ | f₀ < f ∧ c₀ < Φ(f, g)}` of
`{Φ > c₀}`. -/
def rightAbove (θ : ChargeParams ℝ) (s₁ s₂ : Bool) : Set (ℝ × ℝ) :=
  {z ∈ quadrant s₁ s₂ | saddleF θ s₁ < z.1 ∧ saddleVal θ s₁ s₂ < PhiForm θ z}

/-- Lower connected component `{(f, g) ∈ quadrant s₁ s₂ | g < g₀ ∧ Φ(f, g) < c₀}` of
`{Φ < c₀}`. -/
def belowSaddle (θ : ChargeParams ℝ) (s₁ s₂ : Bool) : Set (ℝ × ℝ) :=
  {z ∈ quadrant s₁ s₂ | z.2 < saddleG θ s₂ ∧ PhiForm θ z < saddleVal θ s₁ s₂}

/-- Upper connected component `{(f, g) ∈ quadrant s₁ s₂ | g₀ < g ∧ Φ(f, g) < c₀}` of
`{Φ < c₀}`. -/
def aboveSaddle (θ : ChargeParams ℝ) (s₁ s₂ : Bool) : Set (ℝ × ℝ) :=
  {z ∈ quadrant s₁ s₂ | saddleG θ s₂ < z.2 ∧ PhiForm θ z < saddleVal θ s₁ s₂}

@[simp, grind =]
theorem mem_leftAbove_iff (θ : ChargeParams ℝ) (s₁ s₂ : Bool) (z : ℝ × ℝ) :
    z ∈ leftAbove θ s₁ s₂ ↔
      z ∈ quadrant s₁ s₂ ∧ z.1 < saddleF θ s₁ ∧ saddleVal θ s₁ s₂ < PhiForm θ z := Iff.rfl

@[simp, grind =]
theorem mem_rightAbove_iff (θ : ChargeParams ℝ) (s₁ s₂ : Bool) (z : ℝ × ℝ) :
    z ∈ rightAbove θ s₁ s₂ ↔
      z ∈ quadrant s₁ s₂ ∧ saddleF θ s₁ < z.1 ∧ saddleVal θ s₁ s₂ < PhiForm θ z := Iff.rfl

@[simp, grind =]
theorem mem_belowSaddle_iff (θ : ChargeParams ℝ) (s₁ s₂ : Bool) (z : ℝ × ℝ) :
    z ∈ belowSaddle θ s₁ s₂ ↔
      z ∈ quadrant s₁ s₂ ∧ z.2 < saddleG θ s₂ ∧ PhiForm θ z < saddleVal θ s₁ s₂ := Iff.rfl

@[simp, grind =]
theorem mem_aboveSaddle_iff (θ : ChargeParams ℝ) (s₁ s₂ : Bool) (z : ℝ × ℝ) :
    z ∈ aboveSaddle θ s₁ s₂ ↔
      z ∈ quadrant s₁ s₂ ∧ saddleG θ s₂ < z.2 ∧ PhiForm θ z < saddleVal θ s₁ s₂ := Iff.rfl

private theorem isOpen_quadrant_gt {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool)
    (c : ℝ) : IsOpen {z ∈ quadrant s₁ s₂ | c < PhiForm θ z} :=
  (analyticOnNhd_PhiForm hθ s₁ s₂).continuousOn.isOpen_inter_preimage
    (isOpen_quadrant s₁ s₂) isOpen_Ioi

private theorem isOpen_quadrant_lt {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool)
    (c : ℝ) : IsOpen {z ∈ quadrant s₁ s₂ | PhiForm θ z < c} :=
  (analyticOnNhd_PhiForm hθ s₁ s₂).continuousOn.isOpen_inter_preimage
    (isOpen_quadrant s₁ s₂) isOpen_Iio

/-- `leftAbove θ s₁ s₂` is open in `ℝ × ℝ`. -/
theorem isOpen_leftAbove {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    IsOpen (leftAbove θ s₁ s₂) := by
  have heq : leftAbove θ s₁ s₂ =
      {z ∈ quadrant s₁ s₂ | saddleVal θ s₁ s₂ < PhiForm θ z} ∩
        {z : ℝ × ℝ | z.1 < saddleF θ s₁} := by
    ext z; simp only [mem_leftAbove_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  exact heq ▸ (isOpen_quadrant_gt hθ s₁ s₂ _).inter (isOpen_lt continuous_fst continuous_const)

/-- `rightAbove θ s₁ s₂` is open in `ℝ × ℝ`. -/
theorem isOpen_rightAbove {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    IsOpen (rightAbove θ s₁ s₂) := by
  have heq : rightAbove θ s₁ s₂ =
      {z ∈ quadrant s₁ s₂ | saddleVal θ s₁ s₂ < PhiForm θ z} ∩
        {z : ℝ × ℝ | saddleF θ s₁ < z.1} := by
    ext z; simp only [mem_rightAbove_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  exact heq ▸ (isOpen_quadrant_gt hθ s₁ s₂ _).inter (isOpen_lt continuous_const continuous_fst)

/-- `belowSaddle θ s₁ s₂` is open in `ℝ × ℝ`. -/
theorem isOpen_belowSaddle {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    IsOpen (belowSaddle θ s₁ s₂) := by
  have heq : belowSaddle θ s₁ s₂ =
      {z ∈ quadrant s₁ s₂ | PhiForm θ z < saddleVal θ s₁ s₂} ∩
        {z : ℝ × ℝ | z.2 < saddleG θ s₂} := by
    ext z; simp only [mem_belowSaddle_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  exact heq ▸ (isOpen_quadrant_lt hθ s₁ s₂ _).inter (isOpen_lt continuous_snd continuous_const)

/-- `aboveSaddle θ s₁ s₂` is open in `ℝ × ℝ`. -/
theorem isOpen_aboveSaddle {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    IsOpen (aboveSaddle θ s₁ s₂) := by
  have heq : aboveSaddle θ s₁ s₂ =
      {z ∈ quadrant s₁ s₂ | PhiForm θ z < saddleVal θ s₁ s₂} ∩
        {z : ℝ × ℝ | saddleG θ s₂ < z.2} := by
    ext z; simp only [mem_aboveSaddle_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  exact heq ▸ (isOpen_quadrant_lt hθ s₁ s₂ _).inter (isOpen_lt continuous_const continuous_snd)

/-- `leftAbove θ s₁ s₂` is nonempty. -/
theorem nonempty_leftAbove {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    (leftAbove θ s₁ s₂).Nonempty := by
  obtain ⟨f, hf1, hf2, hf3⟩ := exists_lt_saddleF_gt hθ s₁ (uFunc θ (saddleF θ s₁))
  exact ⟨(f, saddleG θ s₂), ⟨hf1, saddleG_mem_quadrantInterval hθ s₂⟩, hf2,
    by simp only [PhiForm_def, Phi_def, saddleVal_def]; linarith⟩

/-- `rightAbove θ s₁ s₂` is nonempty. -/
theorem nonempty_rightAbove {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    (rightAbove θ s₁ s₂).Nonempty := by
  obtain ⟨f, hf1, hf2, hf3⟩ := exists_gt_saddleF_gt hθ s₁ (uFunc θ (saddleF θ s₁))
  exact ⟨(f, saddleG θ s₂), ⟨hf1, saddleG_mem_quadrantInterval hθ s₂⟩, hf2,
    by simp only [PhiForm_def, Phi_def, saddleVal_def]; linarith⟩

/-- `belowSaddle θ s₁ s₂` is nonempty. -/
theorem nonempty_belowSaddle {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    (belowSaddle θ s₁ s₂).Nonempty := by
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_lt_saddleG_lt hθ s₂ (sFunc θ (saddleG θ s₂))
  exact ⟨(saddleF θ s₁, g), ⟨saddleF_mem_quadrantInterval hθ s₁, hg1⟩, hg2,
    by simp only [PhiForm_def, Phi_def, saddleVal_def]; linarith⟩

/-- `aboveSaddle θ s₁ s₂` is nonempty. -/
theorem nonempty_aboveSaddle {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    (aboveSaddle θ s₁ s₂).Nonempty := by
  obtain ⟨g, hg1, hg2, hg3⟩ := exists_gt_saddleG_lt hθ s₂ (sFunc θ (saddleG θ s₂))
  exact ⟨(saddleF θ s₁, g), ⟨saddleF_mem_quadrantInterval hθ s₁, hg1⟩, hg2,
    by simp only [PhiForm_def, Phi_def, saddleVal_def]; linarith⟩

private def affinePath (p q : ℝ × ℝ) : Path p q where
  toFun t := ((1 - (t : ℝ)) * p.1 + (t : ℝ) * q.1, (1 - (t : ℝ)) * p.2 + (t : ℝ) * q.2)
  continuous_toFun := by fun_prop
  source' := by ext <;> simp
  target' := by ext <;> simp

private theorem affine_mem_quadrantInterval {s : Bool} {x y : ℝ}
    (hx : x ∈ quadrantInterval s) (hy : y ∈ quadrantInterval s) (t : unitInterval) :
    (1 - (t : ℝ)) * x + (t : ℝ) * y ∈ quadrantInterval s :=
  convex_quadrantInterval s hx hy (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)

private theorem affine_between {x y : ℝ} (t : unitInterval) :
    min x y ≤ (1 - (t : ℝ)) * x + (t : ℝ) * y ∧
      (1 - (t : ℝ)) * x + (t : ℝ) * y ≤ max x y := by
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  refine ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (min_le_left x y) ht1
    have h2 := mul_le_mul_of_nonneg_left (min_le_right x y) ht0
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (le_max_left x y) ht1
    have h2 := mul_le_mul_of_nonneg_left (le_max_right x y) ht0
    linarith

private theorem sFunc_min_le_of_between {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₂ : Bool)
    {g₁ g₂ g : ℝ} (hg₁ : g₁ ∈ quadrantInterval s₂) (hg₂ : g₂ ∈ quadrantInterval s₂)
    (hg : g ∈ quadrantInterval s₂) (hmin : min g₁ g₂ ≤ g) (hmax : g ≤ max g₁ g₂) :
    min (sFunc θ g₁) (sFunc θ g₂) ≤ sFunc θ g := by
  rcases le_total g (saddleG θ s₂) with hle | hge
  · rcases le_total g₁ g₂ with h12 | h21
    · rw [min_eq_left h12] at hmin
      exact (min_le_left _ _).trans
        ((strictMonoOn_sFunc hθ s₂).monotoneOn ⟨hg₁, hmin.trans hle⟩ ⟨hg, hle⟩ hmin)
    · rw [min_eq_right h21] at hmin
      exact (min_le_right _ _).trans
        ((strictMonoOn_sFunc hθ s₂).monotoneOn ⟨hg₂, hmin.trans hle⟩ ⟨hg, hle⟩ hmin)
  · rcases le_total g₁ g₂ with h12 | h21
    · rw [max_eq_right h12] at hmax
      exact (min_le_right _ _).trans
        ((strictAntiOn_sFunc hθ s₂).antitoneOn ⟨hg, hge⟩ ⟨hg₂, hge.trans hmax⟩ hmax)
    · rw [max_eq_left h21] at hmax
      exact (min_le_left _ _).trans
        ((strictAntiOn_sFunc hθ s₂).antitoneOn ⟨hg, hge⟩ ⟨hg₁, hge.trans hmax⟩ hmax)

private theorem uFunc_le_max_of_between {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ : Bool)
    {f₁ f₂ f : ℝ} (hf₁ : f₁ ∈ quadrantInterval s₁) (hf₂ : f₂ ∈ quadrantInterval s₁)
    (hf : f ∈ quadrantInterval s₁) (hmin : min f₁ f₂ ≤ f) (hmax : f ≤ max f₁ f₂) :
    uFunc θ f ≤ max (uFunc θ f₁) (uFunc θ f₂) := by
  rcases le_total f (saddleF θ s₁) with hle | hge
  · rcases le_total f₁ f₂ with h12 | h21
    · rw [min_eq_left h12] at hmin
      exact ((strictAntiOn_uFunc hθ s₁).antitoneOn ⟨hf₁, hmin.trans hle⟩ ⟨hf, hle⟩ hmin).trans
        (le_max_left _ _)
    · rw [min_eq_right h21] at hmin
      exact ((strictAntiOn_uFunc hθ s₁).antitoneOn ⟨hf₂, hmin.trans hle⟩ ⟨hf, hle⟩ hmin).trans
        (le_max_right _ _)
  · rcases le_total f₁ f₂ with h12 | h21
    · rw [max_eq_right h12] at hmax
      exact ((strictMonoOn_uFunc hθ s₁).monotoneOn ⟨hf, hge⟩ ⟨hf₂, hge.trans hmax⟩ hmax).trans
        (le_max_right _ _)
    · rw [max_eq_left h21] at hmax
      exact ((strictMonoOn_uFunc hθ s₁).monotoneOn ⟨hf, hge⟩ ⟨hf₁, hge.trans hmax⟩ hmax).trans
        (le_max_left _ _)

private theorem joinedIn_three_segments {F : Set (ℝ × ℝ)} {p a b q : ℝ × ℝ}
    (h1 : ∀ t : unitInterval, affinePath p a t ∈ F)
    (h2 : ∀ t : unitInterval, affinePath a b t ∈ F)
    (h3 : ∀ t : unitInterval, affinePath b q t ∈ F) :
    JoinedIn F p q := by
  refine ⟨((affinePath p a).trans (affinePath a b)).trans (affinePath b q), fun t ↦ ?_⟩
  have hmem := Set.mem_range_self t
    (f := ((affinePath p a).trans (affinePath a b)).trans (affinePath b q))
  rw [Path.trans_range, Path.trans_range] at hmem
  rcases hmem with (⟨u, hu⟩ | ⟨u, hu⟩) | ⟨u, hu⟩
  · exact hu ▸ h1 u
  · exact hu ▸ h2 u
  · exact hu ▸ h3 u

private theorem joinedIn_horiz_above {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool)
    {C : Set (ℝ × ℝ)} {b : Bool}
    (hC : ∀ z : ℝ × ℝ, z ∈ C ↔
      z ∈ quadrant s₁ s₂ ∧ (if b then saddleF θ s₁ < z.1 else z.1 < saddleF θ s₁) ∧
        saddleVal θ s₁ s₂ < PhiForm θ z)
    {p q : ℝ × ℝ} (hp : p ∈ C) (hq : q ∈ C) : JoinedIn C p q := by
  rcases p with ⟨f₁, g₁⟩; rcases q with ⟨f₂, g₂⟩
  obtain ⟨⟨hf₁, hg₁⟩, hb₁, hpv⟩ := (hC (f₁, g₁)).mp hp
  obtain ⟨⟨hf₂, hg₂⟩, hb₂, hqv⟩ := (hC (f₂, g₂)).mp hq
  simp only [PhiForm_def, Phi_def] at hpv hqv
  obtain ⟨f_star, hf_star, hbf, huf⟩ : ∃ f_star ∈ quadrantInterval s₁,
      (if b then saddleF θ s₁ < f_star else f_star < saddleF θ s₁) ∧
      saddleVal θ s₁ s₂ - min (sFunc θ g₁) (sFunc θ g₂) < uFunc θ f_star := by
    cases b
    · simpa using exists_lt_saddleF_gt hθ s₁ (saddleVal θ s₁ s₂ - min (sFunc θ g₁) (sFunc θ g₂))
    · simpa using exists_gt_saddleF_gt hθ s₁ (saddleVal θ s₁ s₂ - min (sFunc θ g₁) (sFunc θ g₂))
  have hseg (x : ℝ) (hx : x ∈ quadrantInterval s₁)
      (hbx : if b then saddleF θ s₁ < x else x < saddleF θ s₁)
      (g : ℝ) (hg : g ∈ quadrantInterval s₂) (hx_v : saddleVal θ s₁ s₂ < uFunc θ x + sFunc θ g)
      (hs_v : saddleVal θ s₁ s₂ < uFunc θ f_star + sFunc θ g) (t : unitInterval) :
      affinePath (x, g) (f_star, g) t ∈ C := by
    have hg_eq : (affinePath (x, g) (f_star, g) t).2 = g := by dsimp [affinePath]; ring
    have hq_t : affinePath (x, g) (f_star, g) t ∈ quadrant s₁ s₂ :=
      ⟨affine_mem_quadrantInterval hx hf_star t, by rw [hg_eq]; exact hg⟩
    have hbet : min x f_star ≤ (affinePath (x, g) (f_star, g) t).1 ∧
        (affinePath (x, g) (f_star, g) t).1 ≤ max x f_star := by
      simpa [affinePath] using affine_between (x := x) (y := f_star) t
    have hb_t : if b then saddleF θ s₁ < (affinePath (x, g) (f_star, g) t).1 else
        (affinePath (x, g) (f_star, g) t).1 < saddleF θ s₁ := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hbx hbf ⊢
        exact lt_of_le_of_lt hbet.2 (max_lt hbx hbf)
      · simp only [↓reduceIte] at hbx hbf ⊢
        exact lt_of_lt_of_le (lt_min hbx hbf) hbet.1
    have hu_ge : min (uFunc θ x) (uFunc θ f_star) ≤
        uFunc θ (affinePath (x, g) (f_star, g) t).1 := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hbx hbf
        rcases le_total x f_star with hle | hge
        · rw [max_eq_right hle] at hbet
          exact (min_le_right _ _).trans ((strictAntiOn_uFunc hθ s₁).antitoneOn
            ⟨hq_t.1, hbet.2.trans hbf.le⟩ ⟨hf_star, hbf.le⟩ hbet.2)
        · rw [max_eq_left hge] at hbet
          exact (min_le_left _ _).trans ((strictAntiOn_uFunc hθ s₁).antitoneOn
            ⟨hq_t.1, hbet.2.trans hbx.le⟩ ⟨hx, hbx.le⟩ hbet.2)
      · simp only [↓reduceIte] at hbx hbf
        rcases le_total x f_star with hle | hge
        · rw [min_eq_left hle] at hbet
          exact (min_le_left _ _).trans ((strictMonoOn_uFunc hθ s₁).monotoneOn
            ⟨hx, hbx.le⟩ ⟨hq_t.1, hbx.le.trans hbet.1⟩ hbet.1)
        · rw [min_eq_right hge] at hbet
          exact (min_le_right _ _).trans ((strictMonoOn_uFunc hθ s₁).monotoneOn
            ⟨hf_star, hbf.le⟩ ⟨hq_t.1, hbf.le.trans hbet.1⟩ hbet.1)
    refine (hC _).mpr ⟨hq_t, hb_t, ?_⟩
    simp only [PhiForm_def, Phi_def]; rw [hg_eq]
    rcases min_cases (uFunc θ x) (uFunc θ f_star) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hv1 : saddleVal θ s₁ s₂ < uFunc θ f_star + sFunc θ g₁ := by
    linarith [min_le_left (sFunc θ g₁) (sFunc θ g₂)]
  have hv2 : saddleVal θ s₁ s₂ < uFunc θ f_star + sFunc θ g₂ := by
    linarith [min_le_right (sFunc θ g₁) (sFunc θ g₂)]
  refine joinedIn_three_segments (a := (f_star, g₁)) (b := (f_star, g₂))
    (hseg f₁ hf₁ hb₁ g₁ hg₁ hpv hv1) (fun t ↦ ?_)
    (fun t ↦ ?_)
  · have hf_eq : (affinePath (f_star, g₁) (f_star, g₂) t).1 = f_star := by
      dsimp [affinePath]; ring
    have hg_t : (affinePath (f_star, g₁) (f_star, g₂) t).2 ∈ quadrantInterval s₂ := by
      simpa [affinePath] using affine_mem_quadrantInterval hg₁ hg₂ t
    have hbet : min g₁ g₂ ≤ (affinePath (f_star, g₁) (f_star, g₂) t).2 ∧
        (affinePath (f_star, g₁) (f_star, g₂) t).2 ≤ max g₁ g₂ := by
      simpa [affinePath] using affine_between (x := g₁) (y := g₂) t
    have hs_ge := sFunc_min_le_of_between hθ s₂ hg₁ hg₂ hg_t hbet.1 hbet.2
    refine (hC _).mpr ⟨⟨by rw [hf_eq]; exact hf_star, hg_t⟩, by rw [hf_eq]; exact hbf, ?_⟩
    simp only [PhiForm_def, Phi_def]; rw [hf_eq]; linarith
  · have hrev : affinePath (f_star, g₂) (f₂, g₂) t =
        affinePath (f₂, g₂) (f_star, g₂) (unitInterval.symm t) := by
      ext <;> simp [affinePath, unitInterval.coe_symm_eq] <;> ring
    rw [hrev]
    exact hseg f₂ hf₂ hb₂ g₂ hg₂ hqv hv2 (unitInterval.symm t)

private theorem joinedIn_vert_below {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool)
    {C : Set (ℝ × ℝ)} {b : Bool}
    (hC : ∀ z : ℝ × ℝ, z ∈ C ↔
      z ∈ quadrant s₁ s₂ ∧ (if b then saddleG θ s₂ < z.2 else z.2 < saddleG θ s₂) ∧
        PhiForm θ z < saddleVal θ s₁ s₂)
    {p q : ℝ × ℝ} (hp : p ∈ C) (hq : q ∈ C) : JoinedIn C p q := by
  rcases p with ⟨f₁, g₁⟩; rcases q with ⟨f₂, g₂⟩
  obtain ⟨⟨hf₁, hg₁⟩, hb₁, hpv⟩ := (hC (f₁, g₁)).mp hp
  obtain ⟨⟨hf₂, hg₂⟩, hb₂, hqv⟩ := (hC (f₂, g₂)).mp hq
  simp only [PhiForm_def, Phi_def] at hpv hqv
  obtain ⟨g_star, hg_star, hbg, hsg⟩ : ∃ g_star ∈ quadrantInterval s₂,
      (if b then saddleG θ s₂ < g_star else g_star < saddleG θ s₂) ∧
      sFunc θ g_star < saddleVal θ s₁ s₂ - max (uFunc θ f₁) (uFunc θ f₂) := by
    cases b
    · simpa using exists_lt_saddleG_lt hθ s₂ (saddleVal θ s₁ s₂ - max (uFunc θ f₁) (uFunc θ f₂))
    · simpa using exists_gt_saddleG_lt hθ s₂ (saddleVal θ s₁ s₂ - max (uFunc θ f₁) (uFunc θ f₂))
  have hseg (f : ℝ) (hf : f ∈ quadrantInterval s₁) (y : ℝ) (hy : y ∈ quadrantInterval s₂)
      (hby : if b then saddleG θ s₂ < y else y < saddleG θ s₂)
      (hy_v : uFunc θ f + sFunc θ y < saddleVal θ s₁ s₂)
      (hs_v : uFunc θ f + sFunc θ g_star < saddleVal θ s₁ s₂) (t : unitInterval) :
      affinePath (f, y) (f, g_star) t ∈ C := by
    have hf_eq : (affinePath (f, y) (f, g_star) t).1 = f := by dsimp [affinePath]; ring
    have hq_t : affinePath (f, y) (f, g_star) t ∈ quadrant s₁ s₂ :=
      ⟨by rw [hf_eq]; exact hf, affine_mem_quadrantInterval hy hg_star t⟩
    have hbet : min y g_star ≤ (affinePath (f, y) (f, g_star) t).2 ∧
        (affinePath (f, y) (f, g_star) t).2 ≤ max y g_star := by
      simpa [affinePath] using affine_between (x := y) (y := g_star) t
    have hb_t : if b then saddleG θ s₂ < (affinePath (f, y) (f, g_star) t).2 else
        (affinePath (f, y) (f, g_star) t).2 < saddleG θ s₂ := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hby hbg ⊢
        exact lt_of_le_of_lt hbet.2 (max_lt hby hbg)
      · simp only [↓reduceIte] at hby hbg ⊢
        exact lt_of_lt_of_le (lt_min hby hbg) hbet.1
    have hs_le : sFunc θ (affinePath (f, y) (f, g_star) t).2 ≤
        max (sFunc θ y) (sFunc θ g_star) := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hby hbg
        rcases le_total y g_star with hle | hge
        · rw [max_eq_right hle] at hbet
          exact ((strictMonoOn_sFunc hθ s₂).monotoneOn
            ⟨hq_t.2, hbet.2.trans hbg.le⟩ ⟨hg_star, hbg.le⟩ hbet.2).trans (le_max_right _ _)
        · rw [max_eq_left hge] at hbet
          exact ((strictMonoOn_sFunc hθ s₂).monotoneOn
            ⟨hq_t.2, hbet.2.trans hby.le⟩ ⟨hy, hby.le⟩ hbet.2).trans (le_max_left _ _)
      · simp only [↓reduceIte] at hby hbg
        rcases le_total y g_star with hle | hge
        · rw [min_eq_left hle] at hbet
          exact ((strictAntiOn_sFunc hθ s₂).antitoneOn
            ⟨hy, hby.le⟩ ⟨hq_t.2, hby.le.trans hbet.1⟩ hbet.1).trans (le_max_left _ _)
        · rw [min_eq_right hge] at hbet
          exact ((strictAntiOn_sFunc hθ s₂).antitoneOn
            ⟨hg_star, hbg.le⟩ ⟨hq_t.2, hbg.le.trans hbet.1⟩ hbet.1).trans (le_max_right _ _)
    refine (hC _).mpr ⟨hq_t, hb_t, ?_⟩
    simp only [PhiForm_def, Phi_def]; rw [hf_eq]
    rcases max_cases (sFunc θ y) (sFunc θ g_star) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hv1 : uFunc θ f₁ + sFunc θ g_star < saddleVal θ s₁ s₂ := by
    linarith [le_max_left (uFunc θ f₁) (uFunc θ f₂)]
  have hv2 : uFunc θ f₂ + sFunc θ g_star < saddleVal θ s₁ s₂ := by
    linarith [le_max_right (uFunc θ f₁) (uFunc θ f₂)]
  refine joinedIn_three_segments (a := (f₁, g_star)) (b := (f₂, g_star))
    (hseg f₁ hf₁ g₁ hg₁ hb₁ hpv hv1) (fun t ↦ ?_) (fun t ↦ ?_)
  · have hg_eq : (affinePath (f₁, g_star) (f₂, g_star) t).2 = g_star := by
      dsimp [affinePath]; ring
    have hf_t : (affinePath (f₁, g_star) (f₂, g_star) t).1 ∈ quadrantInterval s₁ := by
      simpa [affinePath] using affine_mem_quadrantInterval hf₁ hf₂ t
    have hbet : min f₁ f₂ ≤ (affinePath (f₁, g_star) (f₂, g_star) t).1 ∧
        (affinePath (f₁, g_star) (f₂, g_star) t).1 ≤ max f₁ f₂ := by
      simpa [affinePath] using affine_between (x := f₁) (y := f₂) t
    have hu_le := uFunc_le_max_of_between hθ s₁ hf₁ hf₂ hf_t hbet.1 hbet.2
    refine (hC _).mpr ⟨⟨hf_t, by rw [hg_eq]; exact hg_star⟩, by rw [hg_eq]; exact hbg, ?_⟩
    simp only [PhiForm_def, Phi_def]; rw [hg_eq]; linarith
  · have hrev : affinePath (f₂, g_star) (f₂, g₂) t =
        affinePath (f₂, g₂) (f₂, g_star) (unitInterval.symm t) := by
      ext <;> simp [affinePath, unitInterval.coe_symm_eq] <;> ring
    rw [hrev]
    exact hseg f₂ hf₂ g₂ hg₂ hb₂ hqv hv2 (unitInterval.symm t)

private theorem isPathConnected_of_joined {S : Set (ℝ × ℝ)} (hne : S.Nonempty)
    (hj : ∀ p ∈ S, ∀ q ∈ S, JoinedIn S p q) : IsPathConnected S :=
  ⟨hne.some, hne.some_mem, fun _ hq ↦ hj _ hne.some_mem _ hq⟩

/-- `leftAbove θ s₁ s₂` is path-connected via explicit 3-segment affine paths. -/
theorem isPathConnected_leftAbove {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    IsPathConnected (leftAbove θ s₁ s₂) :=
  isPathConnected_of_joined (nonempty_leftAbove hθ s₁ s₂) fun _ hp _ hq ↦
    joinedIn_horiz_above hθ s₁ s₂ (b := false) (fun z ↦ by simp) hp hq

/-- `rightAbove θ s₁ s₂` is path-connected via explicit 3-segment affine paths. -/
theorem isPathConnected_rightAbove {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    IsPathConnected (rightAbove θ s₁ s₂) :=
  isPathConnected_of_joined (nonempty_rightAbove hθ s₁ s₂) fun _ hp _ hq ↦
    joinedIn_horiz_above hθ s₁ s₂ (b := true) (fun z ↦ by simp) hp hq

/-- `belowSaddle θ s₁ s₂` is path-connected via explicit 3-segment affine paths. -/
theorem isPathConnected_belowSaddle {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    IsPathConnected (belowSaddle θ s₁ s₂) :=
  isPathConnected_of_joined (nonempty_belowSaddle hθ s₁ s₂) fun _ hp _ hq ↦
    joinedIn_vert_below hθ s₁ s₂ (b := false) (fun z ↦ by simp) hp hq

/-- `aboveSaddle θ s₁ s₂` is path-connected via explicit 3-segment affine paths. -/
theorem isPathConnected_aboveSaddle {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    IsPathConnected (aboveSaddle θ s₁ s₂) :=
  isPathConnected_of_joined (nonempty_aboveSaddle hθ s₁ s₂) fun _ hp _ hq ↦
    joinedIn_vert_below hθ s₁ s₂ (b := true) (fun z ↦ by simp) hp hq

/-- `leftAbove θ s₁ s₂` is connected. -/
theorem isConnected_leftAbove {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    IsConnected (leftAbove θ s₁ s₂) := (isPathConnected_leftAbove hθ s₁ s₂).isConnected

/-- `rightAbove θ s₁ s₂` is connected. -/
theorem isConnected_rightAbove {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    IsConnected (rightAbove θ s₁ s₂) := (isPathConnected_rightAbove hθ s₁ s₂).isConnected

/-- `belowSaddle θ s₁ s₂` is connected. -/
theorem isConnected_belowSaddle {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    IsConnected (belowSaddle θ s₁ s₂) := (isPathConnected_belowSaddle hθ s₁ s₂).isConnected

/-- `aboveSaddle θ s₁ s₂` is connected. -/
theorem isConnected_aboveSaddle {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    IsConnected (aboveSaddle θ s₁ s₂) := (isPathConnected_aboveSaddle hθ s₁ s₂).isConnected

/-- `leftAbove θ s₁ s₂` and `rightAbove θ s₁ s₂` are disjoint. -/
theorem disjoint_leftAbove_rightAbove (θ : ChargeParams ℝ) (s₁ s₂ : Bool) :
    Disjoint (leftAbove θ s₁ s₂) (rightAbove θ s₁ s₂) :=
  Set.disjoint_left.mpr fun _ hzL hzR ↦ by linarith [hzL.2.1, hzR.2.1]

/-- `belowSaddle θ s₁ s₂` and `aboveSaddle θ s₁ s₂` are disjoint. -/
theorem disjoint_belowSaddle_aboveSaddle (θ : ChargeParams ℝ) (s₁ s₂ : Bool) :
    Disjoint (belowSaddle θ s₁ s₂) (aboveSaddle θ s₁ s₂) :=
  Set.disjoint_left.mpr fun _ hzB hzA ↦ by linarith [hzB.2.1, hzA.2.1]

/-- Decomposition `{z ∈ quadrant s₁ s₂ | c₀ < Φ(z)} = leftAbove ∪ rightAbove`. -/
theorem aboveSaddleVal_eq_union {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    {z ∈ quadrant s₁ s₂ | saddleVal θ s₁ s₂ < PhiForm θ z} =
      leftAbove θ s₁ s₂ ∪ rightAbove θ s₁ s₂ := by
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, mem_leftAbove_iff, mem_rightAbove_iff]
  refine ⟨fun ⟨hz, hval⟩ ↦ ?_, ?_⟩
  · rcases lt_trichotomy z.1 (saddleF θ s₁) with hlt | heq | hgt
    · exact Or.inl ⟨hz, hlt, hval⟩
    · have hs := sFunc_le_saddleG hθ s₂ hz.2
      simp only [PhiForm_def, Phi_def, saddleVal_def] at hval
      exact False.elim (by rw [heq] at hval; linarith)
    · exact Or.inr ⟨hz, hgt, hval⟩
  · rintro (⟨hz, _, hval⟩ | ⟨hz, _, hval⟩) <;> exact ⟨hz, hval⟩

/-- Decomposition `{z ∈ quadrant s₁ s₂ | Φ(z) < c₀} = belowSaddle ∪ aboveSaddle`. -/
theorem belowSaddleVal_eq_union {θ : ChargeParams ℝ} (hθ : IsAdmissible θ) (s₁ s₂ : Bool) :
    {z ∈ quadrant s₁ s₂ | PhiForm θ z < saddleVal θ s₁ s₂} =
      belowSaddle θ s₁ s₂ ∪ aboveSaddle θ s₁ s₂ := by
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, mem_belowSaddle_iff, mem_aboveSaddle_iff]
  refine ⟨fun ⟨hz, hval⟩ ↦ ?_, ?_⟩
  · rcases lt_trichotomy z.2 (saddleG θ s₂) with hlt | heq | hgt
    · exact Or.inl ⟨hz, hlt, hval⟩
    · have hu := uFunc_saddleF_le hθ s₁ hz.1
      simp only [PhiForm_def, Phi_def, saddleVal_def] at hval
      exact False.elim (by rw [heq] at hval; linarith)
    · exact Or.inr ⟨hz, hgt, hval⟩
  · rintro (⟨hz, _, hval⟩ | ⟨hz, _, hval⟩) <;> exact ⟨hz, hval⟩

private theorem connected_subset_of_disjoint_open_union {S U V : Set (ℝ × ℝ)}
    (hS : IsConnected S) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hsub : S ⊆ U ∪ V) : S ⊆ U ∨ S ⊆ V := by
  by_cases hne : (S ∩ U).Nonempty
  · exact Or.inl (hS.isPreconnected.subset_left_of_subset_union hU hV hUV hsub hne)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact Or.inr fun z hz ↦ (hsub hz).resolve_left
      fun hzU ↦ Set.eq_empty_iff_forall_notMem.mp hne z ⟨hz, hzU⟩

/-- Any connected subset of `{z ∈ quadrant s₁ s₂ | c₀ < Φ(z)}` lies wholly in `leftAbove` or
wholly in `rightAbove`. -/
theorem connected_subset_leftAbove_or_rightAbove {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    (s₁ s₂ : Bool) {S : Set (ℝ × ℝ)} (hS : IsConnected S)
    (hsub : S ⊆ {z ∈ quadrant s₁ s₂ | saddleVal θ s₁ s₂ < PhiForm θ z}) :
    S ⊆ leftAbove θ s₁ s₂ ∨ S ⊆ rightAbove θ s₁ s₂ :=
  connected_subset_of_disjoint_open_union hS (isOpen_leftAbove hθ s₁ s₂)
    (isOpen_rightAbove hθ s₁ s₂) (disjoint_leftAbove_rightAbove θ s₁ s₂)
    (aboveSaddleVal_eq_union hθ s₁ s₂ ▸ hsub)

/-- Any connected subset of `{z ∈ quadrant s₁ s₂ | Φ(z) < c₀}` lies wholly in `belowSaddle` or
wholly in `aboveSaddle`. -/
theorem connected_subset_belowSaddle_or_aboveSaddle {θ : ChargeParams ℝ} (hθ : IsAdmissible θ)
    (s₁ s₂ : Bool) {S : Set (ℝ × ℝ)} (hS : IsConnected S)
    (hsub : S ⊆ {z ∈ quadrant s₁ s₂ | PhiForm θ z < saddleVal θ s₁ s₂}) :
    S ⊆ belowSaddle θ s₁ s₂ ∨ S ⊆ aboveSaddle θ s₁ s₂ :=
  connected_subset_of_disjoint_open_union hS (isOpen_belowSaddle hθ s₁ s₂)
    (isOpen_aboveSaddle hθ s₁ s₂) (disjoint_belowSaddle_aboveSaddle θ s₁ s₂)
    (belowSaddleVal_eq_union hθ s₁ s₂ ▸ hsub)

end Papers.arxiv_2607_28785

end
