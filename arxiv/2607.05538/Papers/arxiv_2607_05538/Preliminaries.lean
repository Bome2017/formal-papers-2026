module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos S. P. Salazar, "Riccati Reductions
   for Modified Bessel Ratios: Bernstein Positivity, Exact Certificates, and Transfer
   Obstructions", arXiv:2607.05538, https://arxiv.org/abs/2607.05538. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompletelyMonotone.HausdorffMoment
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Turan
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.List.TFAE
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.TFAE
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.CompletelyMonotone.Composition

/-!
# Preliminaries and Riccati Normal Forms

This module formalizes the preliminary analytical vocabulary, one-point refutation lemmas,
modified Bessel ratios, and quadratic Riccati normal forms for modified Bessel functions of the
first and second kinds (`I_ν` and `K_ν`) on `(0, ∞)`:

1. Hausdorff backwards finite differences `backDiff` (`Δ c_n = c_n - c_{n + 1}`), their iterated
   bridge to `fwdDiff 1`, equivalence with `TauCeti.IsCompletelyMonotoneSeq`, strict sequence
   complete monotonicity `IsStrictlyCompletelyMonotoneSeq`, and geometric sequence witnesses
   `n ↦ t ^ n` for `t ∈ (0, 1)`.
2. Closure properties of Bernstein functions under composition and the sharp exponent range
   `0 ≤ α ≤ 1` characterizing when `x ↦ x ^ α` is a Bernstein function.
3. One-point refutation criteria for completely monotone functions via positive first derivative or
   negative second derivative, together with monotonicity and rational-enclosure positivity bounds
   for the quadratic obstruction `quadObstruction A B C r = A - B * r - C * r ^ 2`.
4. Modified Bessel logarithmic derivatives and ratios (`besselILogDeriv`, `besselIShiftRatio`,
   `besselKScaledLogDeriv`) and the Riccati normal forms for `besselSqrtLog ν u = log (√u I_ν(u))`
   and `besselKQuotient ν u = K_ν'(u) / K_ν(u) ^ 2`.

## Main declarations

* `Papers.arxiv_2607_05538.backDiff`,
  `Papers.arxiv_2607_05538.backDiff_iterate_eq_neg_one_pow_mul_fwdDiff`,
  `Papers.arxiv_2607_05538.isCompletelyMonotoneSeq_iff_backDiff`,
  `Papers.arxiv_2607_05538.IsStrictlyCompletelyMonotoneSeq`,
  `Papers.arxiv_2607_05538.isStrictlyCompletelyMonotoneSeq_pow`,
  `Papers.arxiv_2607_05538.isStrictlyCompletelyMonotoneSeq_witness_half_pow`,
  `Papers.arxiv_2607_05538.IsBernsteinOnIoi`: backwards finite differences, strictly completely
  monotone sequences, and open-half-line Bernstein functions.
* `Papers.arxiv_2607_05538.isBernsteinFunction_comp`,
  `Papers.arxiv_2607_05538.isCompletelyMonotoneOnIoi_deriv_comp`,
  `Papers.arxiv_2607_05538.isCompletelyMonotoneOnIoi_deriv_comp_of_pos`,
  `Papers.arxiv_2607_05538.isBernsteinFunction_rpow_iff`,
  `Papers.arxiv_2607_05538.isBernsteinOnIoi_rpow_iff`,
  `Papers.arxiv_2607_05538.isBernsteinFunction_witness_sqrt`: Bernstein composition closure and
  bidirectional fractional-power characterizations.
* `Papers.arxiv_2607_05538.antitoneOn_Ioi_of_isCompletelyMonotoneOnIoi`,
  `Papers.arxiv_2607_05538.convexOn_Ioi_of_isCompletelyMonotoneOnIoi`,
  `Papers.arxiv_2607_05538.not_isCompletelyMonotoneOnIoi_of_deriv_pos`,
  `Papers.arxiv_2607_05538.not_isCompletelyMonotoneOnIoi_of_deriv2_neg`,
  `Papers.arxiv_2607_05538.not_completelyMonotoneOn_Ioo_of_deriv2_neg`,
  `Papers.arxiv_2607_05538.quadObstruction`,
  `Papers.arxiv_2607_05538.antitoneOn_quadObstruction`,
  `Papers.arxiv_2607_05538.quadObstruction_ge_and_pos`,
  `Papers.arxiv_2607_05538.quadObstruction_gt_of_pos`,
  `Papers.arxiv_2607_05538.quadObstruction_ratCast_gt_of_pos`: one-point complete-monotonicity
  obstructions and quadratic enclosure lemmas.
* `Papers.arxiv_2607_05538.besselILogDeriv`, `Papers.arxiv_2607_05538.besselIShiftRatio`,
  `Papers.arxiv_2607_05538.besselKScaledLogDeriv`, `Papers.arxiv_2607_05538.besselSqrtLog`,
  `Papers.arxiv_2607_05538.besselKQuotient`, `Papers.arxiv_2607_05538.besselKRiccatiNum`:
  modified Bessel ratios, auxiliary functions, and Riccati numerators.
* `Papers.arxiv_2607_05538.hasDerivAt_besselILogDeriv`,
  `Papers.arxiv_2607_05538.deriv2_besselSqrtLog_eq_riccati`,
  `Papers.arxiv_2607_05538.deriv2_besselSqrtLog_eq_shiftRatio`,
  `Papers.arxiv_2607_05538.deriv2_besselSqrtLog_neg_tfae`,
  `Papers.arxiv_2607_05538.continuousAt_deriv2_besselSqrtLog`,
  `Papers.arxiv_2607_05538.hasDerivAt_besselKQuotient`,
  `Papers.arxiv_2607_05538.deriv_besselKQuotient`,
  `Papers.arxiv_2607_05538.deriv_besselKQuotient_pos_iff`,
  `Papers.arxiv_2607_05538.deriv_besselKQuotient_neg_iff`,
  `Papers.arxiv_2607_05538.deriv_besselKQuotient_eq_zero_iff`: Riccati normal forms and sign
  characterizations for `log (√u I_ν(u))` and `K_ν'(u) / K_ν(u) ^ 2`.

## Source correspondence

* `paper_v008.tex` (`\label{sec:prelim}`):
  - `\label{def:classes}`: `TauCeti.IsCompletelyMonotoneOnIoi`, `TauCeti.IsBernsteinFunction`,
    `IsBernsteinOnIoi`, `isBernsteinOnIoi_iff`, `isBernsteinOnIoi_of_isBernsteinFunction`,
    `IsBernsteinOnIoi.congr`, `TauCeti.IsCompletelyMonotoneSeq`, `backDiff`, `backDiff_def`,
    `backDiff_apply`, `backDiff_iterate_eq_neg_one_pow_mul_fwdDiff`,
    `isCompletelyMonotoneSeq_iff_backDiff`, `IsStrictlyCompletelyMonotoneSeq`,
    `isStrictlyCompletelyMonotoneSeq_def`, `isStrictlyCompletelyMonotoneSeq_iff`,
    `isStrictlyCompletelyMonotoneSeq_iff_backDiff`,
    `IsStrictlyCompletelyMonotoneSeq.isCompletelyMonotoneSeq`, `backDiff_iterate_pow`,
    `isStrictlyCompletelyMonotoneSeq_pow`, `isStrictlyCompletelyMonotoneSeq_witness_half_pow`.
  - `\label{prop:closure}`: `isBernsteinFunction_comp`, `isCompletelyMonotoneOnIoi_deriv_comp`,
    `isCompletelyMonotoneOnIoi_deriv_comp_of_pos`, `isBernsteinFunction_rpow_iff`,
    `isBernsteinOnIoi_rpow_iff`, `isBernsteinFunction_witness_sqrt`.
  - `\label{lem:one-point}`: `antitoneOn_Ioi_of_isCompletelyMonotoneOnIoi`,
    `convexOn_Ioi_of_isCompletelyMonotoneOnIoi`, `not_isCompletelyMonotoneOnIoi_of_deriv_pos`,
    `not_isCompletelyMonotoneOnIoi_of_deriv2_neg`, `not_completelyMonotoneOn_Ioo_of_deriv2_neg`,
    `quadObstruction`, `quadObstruction_def`, `quadObstruction_apply`, `antitoneOn_quadObstruction`,
    `quadObstruction_ge_and_pos`, `quadObstruction_gt_of_pos`, `quadObstruction_ratCast_gt_of_pos`,
    `not_quadObstruction_gt_at_zero_coeffs`.
  - Subsection 2.1 (`\label{eq:I-series}`, `\label{eq:ode}`, `\label{eq:recurrence}` and Bessel
    ratios): `Real.hasSum_besselI`, `Real.sq_mul_deriv_deriv_besselI_sub`,
    `Real.sq_mul_deriv_deriv_besselK_sub`, `Real.deriv_besselI`, `besselILogDeriv`,
    `besselILogDeriv_def`, `besselIShiftRatio`, `besselIShiftRatio_def`, `besselKScaledLogDeriv`,
    `besselKScaledLogDeriv_def`, `besselIShiftRatio_eq_besselIRatio`, `besselIShiftRatio_pos`,
    `besselILogDeriv_eq_besselIShiftRatio_add`, `besselILogDeriv_zero_left`, `besselILogDeriv_pos`,
    `besselKScaledLogDeriv_eq_neg_besselKLogDeriv`, `besselKScaledLogDeriv_neg_left`.
  - `\label{lem:riccati-I}` (`\label{eq:riccati-r}`, `\label{eq:riccati-q}`): `besselSqrtLog`,
    `besselSqrtLog_def`, `hasDerivAt_besselILogDeriv`, `deriv_besselILogDeriv`,
    `hasDerivAt_besselSqrtLog`, `deriv_besselSqrtLog`, `hasDerivAt_deriv_besselSqrtLog`,
    `deriv2_besselSqrtLog_eq_riccati`, `deriv2_besselSqrtLog_eq_quadObstruction`,
    `deriv2_besselSqrtLog_eq_shiftRatio`, `deriv2_besselSqrtLog_lt_zero_iff_riccati`,
    `deriv2_besselSqrtLog_lt_zero_iff_shiftRatio`, `deriv2_besselSqrtLog_neg_tfae`,
    `continuousAt_besselIShiftRatio`, `continuousAt_besselILogDeriv`,
    `continuousAt_deriv2_besselSqrtLog`.
  - `\label{lem:riccati-K}` (`\label{eq:K-quotient-derivative}`): `besselKQuotient`,
    `besselKQuotient_def`, `besselKQuotient_neg_left`, `besselKRiccatiNum`,
    `besselKRiccatiNum_def`, `besselKRiccatiNum_neg_left`,
    `besselKRiccatiNum_eq_besselKLogDeriv`, `hasDerivAt_besselKQuotient`,
    `deriv_besselKQuotient`, `deriv_besselKQuotient_pos_iff`, `deriv_besselKQuotient_neg_iff`,
    `deriv_besselKQuotient_eq_zero_iff`.

## Formalization notes

* In `\label{lem:one-point}`(ii), under the stated hypotheses `B, C ≥ 0`, `0 < r < ρ`, and
  `h(ρ) > 0` for `h(r) = A - B r - C r ^ 2`, nonincreasingness on `[0, ∞)` yields the nonstrict
  inequality `h(r) ≥ h(ρ) > 0` (`quadObstruction_ge_and_pos`). At the degenerate boundary
  `B = C = 0` (`not_quadObstruction_gt_at_zero_coeffs`), `h` is constant so `h(r) = h(ρ)`; the
  strict inequality `h(r) > h(ρ) > 0` holds whenever `0 < B ∨ 0 < C` (`quadObstruction_gt_of_pos`).
-/

public section

noncomputable section

open Filter Set
open scoped Topology ContDiff fwdDiff

namespace Papers.arxiv_2607_05538

/-! ### 1. Completely monotone and Bernstein classes, and Hausdorff sequence differences -/

/-- The Hausdorff backwards finite-difference operator `Δ c_n = c_n - c_{n + 1}` on real
sequences `c : ℕ → ℝ`. -/
def backDiff (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  c n - c (n + 1)

/-- Function-level unfolding of `backDiff`. -/
theorem backDiff_def (c : ℕ → ℝ) : backDiff c = fun n ↦ c n - c (n + 1) := by rfl

/-- Pointwise evaluation `backDiff c n = c n - c (n + 1)`. -/
@[simp, grind =]
theorem backDiff_apply (c : ℕ → ℝ) (n : ℕ) : backDiff c n = c n - c (n + 1) := by rfl

/-- The `k`-th iterate of the backwards difference `backDiff` equals `(-1) ^ k` times the `k`-th
iterate of the unit-step forward difference `fwdDiff 1`. -/
theorem backDiff_iterate_eq_neg_one_pow_mul_fwdDiff (c : ℕ → ℝ) (k n : ℕ) :
    (backDiff^[k] c) n = (-1 : ℝ) ^ k * ((fwdDiff 1)^[k] c) n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', backDiff_apply, fwdDiff,
      ih n, ih (n + 1), pow_succ]
    ring

/-- A real sequence `c : ℕ → ℝ` is completely monotone if and only if all iterated backwards
differences `(backDiff^[k] c) n` are nonnegative. -/
theorem isCompletelyMonotoneSeq_iff_backDiff {c : ℕ → ℝ} :
    TauCeti.IsCompletelyMonotoneSeq c ↔ ∀ k n : ℕ, 0 ≤ (backDiff^[k] c) n := by
  rw [TauCeti.isCompletelyMonotoneSeq_iff]
  simp only [backDiff_iterate_eq_neg_one_pow_mul_fwdDiff]

/-- A real sequence `c : ℕ → ℝ` is strictly completely monotone if all its signed iterated
unit-step forward differences `(-1) ^ k * ((fwdDiff 1)^[k] c) n` are strictly positive. -/
def IsStrictlyCompletelyMonotoneSeq (c : ℕ → ℝ) : Prop :=
  ∀ k n : ℕ, 0 < (-1 : ℝ) ^ k * ((fwdDiff 1)^[k] c) n

/-- Propositional unfolding of `IsStrictlyCompletelyMonotoneSeq`. -/
theorem isStrictlyCompletelyMonotoneSeq_def (c : ℕ → ℝ) :
    IsStrictlyCompletelyMonotoneSeq c =
      ∀ k n : ℕ, 0 < (-1 : ℝ) ^ k * ((fwdDiff 1)^[k] c) n := by rfl

/-- Characterization of `IsStrictlyCompletelyMonotoneSeq` via strict positivity of alternating
iterated forward differences. -/
@[simp, grind =]
theorem isStrictlyCompletelyMonotoneSeq_iff {c : ℕ → ℝ} :
    IsStrictlyCompletelyMonotoneSeq c ↔
      ∀ k n : ℕ, 0 < (-1 : ℝ) ^ k * ((fwdDiff 1)^[k] c) n := by rfl

/-- Characterization of `IsStrictlyCompletelyMonotoneSeq` via strict positivity of all iterated
backwards differences `(backDiff^[k] c) n`. -/
theorem isStrictlyCompletelyMonotoneSeq_iff_backDiff {c : ℕ → ℝ} :
    IsStrictlyCompletelyMonotoneSeq c ↔ ∀ k n : ℕ, 0 < (backDiff^[k] c) n := by
  simp only [isStrictlyCompletelyMonotoneSeq_iff, backDiff_iterate_eq_neg_one_pow_mul_fwdDiff]

/-- Every strictly completely monotone sequence is completely monotone. -/
theorem IsStrictlyCompletelyMonotoneSeq.isCompletelyMonotoneSeq {c : ℕ → ℝ}
    (hc : IsStrictlyCompletelyMonotoneSeq c) : TauCeti.IsCompletelyMonotoneSeq c :=
  TauCeti.isCompletelyMonotoneSeq_iff.mpr fun k n ↦
    (isStrictlyCompletelyMonotoneSeq_iff.mp hc k n).le

/-- Every term of a strictly completely monotone sequence is strictly positive. -/
theorem IsStrictlyCompletelyMonotoneSeq.pos {c : ℕ → ℝ}
    (hc : IsStrictlyCompletelyMonotoneSeq c) (n : ℕ) : 0 < c n := by
  simpa using isStrictlyCompletelyMonotoneSeq_iff.mp hc 0 n

/-- The `k`-th backwards difference of the geometric sequence `m ↦ t ^ m` at index `n` equals
`(1 - t) ^ k * t ^ n`. -/
theorem backDiff_iterate_pow (t : ℝ) (k n : ℕ) :
    (backDiff^[k] (fun m : ℕ ↦ t ^ m)) n = (1 - t) ^ k * t ^ n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', backDiff_apply, ih n, ih (n + 1), pow_succ, pow_succ]
    ring

/-- For `t ∈ (0, 1)`, the geometric sequence `n ↦ t ^ n` is strictly completely monotone. -/
theorem isStrictlyCompletelyMonotoneSeq_pow {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    IsStrictlyCompletelyMonotoneSeq (fun n : ℕ ↦ t ^ n) := by
  rw [isStrictlyCompletelyMonotoneSeq_iff_backDiff]
  intro k n
  rw [backDiff_iterate_pow]
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  positivity

/-- Unconditional concrete witness inhabiting `IsStrictlyCompletelyMonotoneSeq` at `t = 1 / 2`:
the dyadic geometric sequence `n ↦ (1 / 2) ^ n` is strictly completely monotone. -/
theorem isStrictlyCompletelyMonotoneSeq_witness_half_pow :
    IsStrictlyCompletelyMonotoneSeq (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
  isStrictlyCompletelyMonotoneSeq_pow (by norm_num) (by norm_num)

/-- Open-half-line Bernstein function (`\label{def:classes}`(ii)): `g` is `C^∞` and nonnegative on
`(0, ∞)` with completely monotone derivative on `(0, ∞)`. -/
def IsBernsteinOnIoi (g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ g (Ioi 0) ∧ (∀ x : ℝ, 0 < x → 0 ≤ g x) ∧
    TauCeti.IsCompletelyMonotoneOnIoi (deriv g)

/-- Unfolding equivalence for `IsBernsteinOnIoi`. -/
@[simp, grind =]
theorem isBernsteinOnIoi_iff {g : ℝ → ℝ} :
    IsBernsteinOnIoi g ↔
      ContDiffOn ℝ ∞ g (Ioi 0) ∧ (∀ x : ℝ, 0 < x → 0 ≤ g x) ∧
        TauCeti.IsCompletelyMonotoneOnIoi (deriv g) := by rfl

/-- Every closed-half-line Bernstein function `TauCeti.IsBernsteinFunction g` restricts to an
open-half-line Bernstein function `IsBernsteinOnIoi g`. -/
theorem isBernsteinOnIoi_of_isBernsteinFunction {g : ℝ → ℝ} (hg : TauCeti.IsBernsteinFunction g) :
    IsBernsteinOnIoi g :=
  ⟨hg.contDiffOn, fun _ hx ↦ hg.nonneg hx.le, hg.deriv_isCompletelyMonotoneOnIoi⟩

/-- `IsBernsteinOnIoi` depends only on the values of the function on `(0, ∞)`. -/
theorem IsBernsteinOnIoi.congr {f g : ℝ → ℝ} (hf : IsBernsteinOnIoi f)
    (h : EqOn g f (Ioi 0)) : IsBernsteinOnIoi g := by
  have hd : EqOn (deriv g) (deriv f) (Ioi 0) :=
    fun x hx ↦ (h.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx)).deriv_eq
  refine ⟨hf.1.congr fun x hx ↦ h hx, fun x hx ↦ ?_, hf.2.2.congr hd⟩
  rw [h hx]
  exact hf.2.1 x hx

/-! ### 2. Closure properties of Bernstein functions -/

/-- Composition closure of Bernstein functions (`\label{prop:closure}`(i)): if `f` and `g` are
Bernstein functions, then `f ∘ g` is a Bernstein function. -/
theorem isBernsteinFunction_comp {f g : ℝ → ℝ}
    (hf : TauCeti.IsBernsteinFunction f) (hg : TauCeti.IsBernsteinFunction g) :
    TauCeti.IsBernsteinFunction (f ∘ g) :=
  hf.comp hg

/-- If `f` and `g` are Bernstein functions, then the derivative of `f ∘ g` is completely monotone
on `(0, ∞)`. -/
theorem isCompletelyMonotoneOnIoi_deriv_comp {f g : ℝ → ℝ}
    (hf : TauCeti.IsBernsteinFunction f) (hg : TauCeti.IsBernsteinFunction g) :
    TauCeti.IsCompletelyMonotoneOnIoi (deriv (f ∘ g)) :=
  (isBernsteinFunction_comp hf hg).deriv_isCompletelyMonotoneOnIoi

/-- Open-half-line derivative composition closure: if `f` is differentiable on `(0, ∞)` with
completely monotone derivative on `(0, ∞)`, and `g` is a Bernstein function taking strictly
positive values on `(0, ∞)`, then `deriv (f ∘ g)` is completely monotone on `(0, ∞)`. -/
theorem isCompletelyMonotoneOnIoi_deriv_comp_of_pos {f g : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ioi 0)) (hfd : TauCeti.IsCompletelyMonotoneOnIoi (deriv f))
    (hg : TauCeti.IsBernsteinFunction g) (hg_pos : ∀ x > 0, 0 < g x) :
    TauCeti.IsCompletelyMonotoneOnIoi (deriv (f ∘ g)) := by
  refine (hfd.comp_isBernsteinFunction_mul hg.deriv_isCompletelyMonotoneOnIoi hg hg_pos).congr
    fun x hx ↦ ?_
  have hdf : HasDerivAt f (deriv f (g x)) (g x) :=
    (hf.differentiableAt (isOpen_Ioi.mem_nhds (hg_pos x hx))).hasDerivAt
  have hdg : HasDerivAt g (deriv g x) x :=
    (hg.differentiableOn.differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt
  exact (hdf.comp x hdg).deriv

/-- The real power `x ↦ x ^ α` is a Bernstein function if and only if `0 ≤ α ≤ 1`. -/
theorem isBernsteinFunction_rpow_iff {α : ℝ} :
    TauCeti.IsBernsteinFunction (fun x : ℝ ↦ x ^ α) ↔ 0 ≤ α ∧ α ≤ 1 := by
  refine ⟨fun hf ↦ ?_, fun ⟨h0, h1⟩ ↦ TauCeti.isBernsteinFunction_rpow h0 h1⟩
  have hd_eq : ∀ x : ℝ, 0 < x → deriv (fun t : ℝ ↦ t ^ α) x = α * x ^ (α - 1) := fun x hx ↦
    (Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.ne')).deriv
  have hα0 : 0 ≤ α := by
    have h1 := hf.deriv_nonneg one_pos
    rwa [hd_eq 1 one_pos, Real.one_rpow, mul_one] at h1
  have hα1 : α ≤ 1 := by
    have hev : deriv (fun t : ℝ ↦ t ^ α) =ᶠ[𝓝 1] fun x ↦ α * x ^ (α - 1) := by
      filter_upwards [eventually_gt_nhds one_pos] with x hx using hd_eq x hx
    have hd2_at : HasDerivAt (deriv fun t : ℝ ↦ t ^ α) (α * ((α - 1) * (1 : ℝ) ^ (α - 1 - 1))) 1 :=
      ((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl one_ne_zero)).const_mul
        α).congr_of_eventuallyEq hev
    have h2 := hf.deriv_isCompletelyMonotoneOnIoi.deriv_nonpos one_pos
    rw [hd2_at.deriv, Real.one_rpow, mul_one] at h2
    by_contra! hgt
    nlinarith
  exact ⟨hα0, hα1⟩

/-- Open-half-line power characterization (`\label{prop:closure}`(ii)): `x ↦ x ^ α` belongs to
`IsBernsteinOnIoi` if and only if `0 ≤ α ≤ 1`. -/
theorem isBernsteinOnIoi_rpow_iff {α : ℝ} :
    IsBernsteinOnIoi (fun x : ℝ ↦ x ^ α) ↔ 0 ≤ α ∧ α ≤ 1 := by
  refine ⟨fun hf ↦ ?_,
    fun ⟨h0, h1⟩ ↦ isBernsteinOnIoi_of_isBernsteinFunction (TauCeti.isBernsteinFunction_rpow h0 h1)⟩
  have hd_eq : ∀ x : ℝ, 0 < x → deriv (fun t : ℝ ↦ t ^ α) x = α * x ^ (α - 1) := fun x hx ↦
    (Real.hasDerivAt_rpow_const (p := α) (Or.inl hx.ne')).deriv
  have hα0 : 0 ≤ α := by
    have h1 := hf.2.2.nonneg one_pos
    rwa [hd_eq 1 one_pos, Real.one_rpow, mul_one] at h1
  have hα1 : α ≤ 1 := by
    have hev : deriv (fun t : ℝ ↦ t ^ α) =ᶠ[𝓝 1] fun x ↦ α * x ^ (α - 1) := by
      filter_upwards [eventually_gt_nhds one_pos] with x hx using hd_eq x hx
    have hd2_at : HasDerivAt (deriv fun t : ℝ ↦ t ^ α)
        (α * ((α - 1) * (1 : ℝ) ^ (α - 1 - 1))) 1 :=
      ((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl one_ne_zero)).const_mul
        α).congr_of_eventuallyEq hev
    have h2 := hf.2.2.deriv_nonpos one_pos
    rw [hd2_at.deriv, Real.one_rpow, mul_one] at h2
    by_contra! hgt
    nlinarith
  exact ⟨hα0, hα1⟩

/-- Concrete witness at `α = 1 / 2`: `x ↦ x ^ (1 / 2)` is a Bernstein function on both `[0, ∞)`
and `(0, ∞)`. -/
theorem isBernsteinFunction_witness_sqrt :
    TauCeti.IsBernsteinFunction (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) ∧
      IsBernsteinOnIoi (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) := by
  have hbf : TauCeti.IsBernsteinFunction (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) :=
    isBernsteinFunction_rpow_iff.mpr ⟨by norm_num, by norm_num⟩
  exact ⟨hbf, isBernsteinOnIoi_of_isBernsteinFunction hbf⟩

/-! ### 3. One-point complete-monotonicity obstructions and quadratic enclosures -/

/-- Every function `F : ℝ → ℝ` that is completely monotone on `(0, ∞)` is nonincreasing on
`(0, ∞)` (`\label{lem:one-point}`(i)). -/
theorem antitoneOn_Ioi_of_isCompletelyMonotoneOnIoi {F : ℝ → ℝ}
    (hF : TauCeti.IsCompletelyMonotoneOnIoi F) : AntitoneOn F (Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hF.contDiffOn.continuousOn
    ((hF.contDiffOn.differentiableOn (by simp)).mono interior_subset) fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  exact hF.deriv_nonpos hx

/-- Every function `F : ℝ → ℝ` that is completely monotone on `(0, ∞)` is convex on `(0, ∞)`
(`\label{lem:one-point}`(i)). -/
theorem convexOn_Ioi_of_isCompletelyMonotoneOnIoi {F : ℝ → ℝ}
    (hF : TauCeti.IsCompletelyMonotoneOnIoi F) : ConvexOn ℝ (Ioi 0) F :=
  hF.convexOn

/-- One-point first-derivative obstruction: if `0 < deriv F x` at some `x > 0`, then `F` is not
completely monotone on `(0, ∞)`. -/
theorem not_isCompletelyMonotoneOnIoi_of_deriv_pos {F : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hd : 0 < deriv F x) : ¬ TauCeti.IsCompletelyMonotoneOnIoi F :=
  fun hF ↦ not_le_of_gt hd (hF.deriv_nonpos hx)

/-- One-point second-derivative obstruction: if `deriv (deriv F) x < 0` at some `x > 0`, then `F`
is not completely monotone on `(0, ∞)`. -/
theorem not_isCompletelyMonotoneOnIoi_of_deriv2_neg {F : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hd2 : deriv (deriv F) x < 0) : ¬ TauCeti.IsCompletelyMonotoneOnIoi F := by
  intro hF
  have h2 := hF.neg_one_pow_mul_iteratedDeriv_nonneg 2 hx
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
  linarith

/-- Local one-point second-derivative obstruction on `(0, ε)`: if `deriv (deriv F) x < 0` at some
`x ∈ (0, ε)`, then `F` is not completely monotone on `(0, ε)`. -/
theorem not_completelyMonotoneOn_Ioo_of_deriv2_neg {F : ℝ → ℝ} {ε x : ℝ}
    (hx : x ∈ Ioo 0 ε) (hd2 : deriv (deriv F) x < 0) :
    ¬ TauCeti.CompletelyMonotoneOn F (Ioo 0 ε) := by
  intro hF
  have h2 := ((TauCeti.CompletelyMonotoneOn.iff_neg_one_pow_mul_iteratedDerivWithin_nonneg
    (uniqueDiffOn_Ioo 0 ε)).mp hF).2 2 x hx
  rw [iteratedDerivWithin_of_isOpen isOpen_Ioo hx, iteratedDeriv_succ, iteratedDeriv_one] at h2
  linarith

/-- The quadratic Riccati obstruction polynomial `quadObstruction A B C r = A - B * r - C * r ^ 2`.
-/
def quadObstruction (A B C r : ℝ) : ℝ :=
  A - B * r - C * r ^ 2

/-- Function-level unfolding of `quadObstruction A B C`. -/
theorem quadObstruction_def (A B C : ℝ) :
    quadObstruction A B C = fun r ↦ A - B * r - C * r ^ 2 := by rfl

/-- Pointwise evaluation `quadObstruction A B C r = A - B * r - C * r ^ 2`. -/
@[simp, grind =]
theorem quadObstruction_apply (A B C r : ℝ) :
    quadObstruction A B C r = A - B * r - C * r ^ 2 := by rfl

/-- For `B, C ≥ 0` and any `A : ℝ`, `quadObstruction A B C` is nonincreasing on `[0, ∞)`. -/
theorem antitoneOn_quadObstruction (A : ℝ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    AntitoneOn (quadObstruction A B C) (Ici 0) := by
  intro r (hr : 0 ≤ r) s (hs : 0 ≤ s) hrs
  simp only [quadObstruction_apply]
  have h1 : 0 ≤ B * (s - r) := mul_nonneg hB (sub_nonneg.mpr hrs)
  have h2 : 0 ≤ C * ((s - r) * (s + r)) :=
    mul_nonneg hC (mul_nonneg (sub_nonneg.mpr hrs) (add_nonneg hs hr))
  linarith

/-- For `B, C ≥ 0`, `0 < r < ρ`, and `0 < quadObstruction A B C ρ`, the quadratic obstruction
satisfies `quadObstruction A B C ρ ≤ quadObstruction A B C r` and `0 < quadObstruction A B C r`. -/
theorem quadObstruction_ge_and_pos {A B C r ρ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hr : 0 < r) (hrρ : r < ρ) (hρ : 0 < quadObstruction A B C ρ) :
    quadObstruction A B C ρ ≤ quadObstruction A B C r ∧ 0 < quadObstruction A B C r := by
  have hle : quadObstruction A B C ρ ≤ quadObstruction A B C r :=
    antitoneOn_quadObstruction A hB hC hr.le (hr.trans hrρ).le hrρ.le
  exact ⟨hle, hρ.trans_le hle⟩

/-- Sharp strict quadratic enclosure: when `B, C ≥ 0`, `0 < B ∨ 0 < C`, `0 < r < ρ`, and
`0 < quadObstruction A B C ρ`, one has `quadObstruction A B C ρ < quadObstruction A B C r` together
with `0 < quadObstruction A B C ρ`. -/
theorem quadObstruction_gt_of_pos {A B C r ρ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hBC : 0 < B ∨ 0 < C) (hr : 0 < r) (hrρ : r < ρ) (hρ : 0 < quadObstruction A B C ρ) :
    quadObstruction A B C ρ < quadObstruction A B C r ∧ 0 < quadObstruction A B C ρ := by
  refine ⟨?_, hρ⟩
  simp only [quadObstruction_apply]
  have hsub : 0 < ρ - r := sub_pos.mpr hrρ
  have hsum : 0 < ρ + r := add_pos (hr.trans hrρ) hr
  rcases hBC with hB' | hC'
  · have h1 : 0 < B * (ρ - r) := mul_pos hB' hsub
    have h2 : 0 ≤ C * ((ρ - r) * (ρ + r)) := mul_nonneg hC (mul_pos hsub hsum).le
    linarith
  · have h1 : 0 ≤ B * (ρ - r) := mul_nonneg hB hsub.le
    have h2 : 0 < C * ((ρ - r) * (ρ + r)) := mul_pos hC' (mul_pos hsub hsum)
    linarith

/-- Rational specialization of `\label{lem:one-point}`(ii): if `A, B, C, ρ : ℚ` satisfy `0 ≤ B, C`,
`0 < B ∨ 0 < C`, and the single rational inequality `0 < A - B * ρ - C * ρ ^ 2`, then for every
real `r ∈ (0, ρ)`, `0 < (A - B * ρ - C * ρ ^ 2 : ℚ)` and
`((A - B * ρ - C * ρ ^ 2 : ℚ) : ℝ) < quadObstruction A B C r`. -/
theorem quadObstruction_ratCast_gt_of_pos {A B C ρ : ℚ} {r : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hBC : 0 < B ∨ 0 < C) (hr : 0 < r) (hrρ : r < (ρ : ℝ))
    (hρ : 0 < A - B * ρ - C * ρ ^ 2) :
    ((A - B * ρ - C * ρ ^ 2 : ℚ) : ℝ) < quadObstruction A B C r ∧
      0 < quadObstruction (A : ℝ) (B : ℝ) (C : ℝ) (ρ : ℝ) := by
  have hB' : (0 : ℝ) ≤ (B : ℝ) := Rat.cast_nonneg.mpr hB
  have hC' : (0 : ℝ) ≤ (C : ℝ) := Rat.cast_nonneg.mpr hC
  have hBC' : (0 : ℝ) < (B : ℝ) ∨ (0 : ℝ) < (C : ℝ) :=
    hBC.imp Rat.cast_pos.mpr Rat.cast_pos.mpr
  have heval : quadObstruction (A : ℝ) (B : ℝ) (C : ℝ) (ρ : ℝ) =
      ((A - B * ρ - C * ρ ^ 2 : ℚ) : ℝ) := by
    rw [quadObstruction_apply]
    push_cast
    ring
  have hρ' : 0 < quadObstruction (A : ℝ) (B : ℝ) (C : ℝ) (ρ : ℝ) := by
    rw [heval]
    exact Rat.cast_pos.mpr hρ
  have hgt := quadObstruction_gt_of_pos hB' hC' hBC' hr hrρ hρ'
  exact ⟨heval ▸ hgt.1, hgt.2⟩

/-- Boundary witness at `B = C = 0`: `A = 1, B = 0, C = 0, r = 1 / 2, ρ = 1` satisfy `0 ≤ B, C`,
`0 < r < ρ`, and `0 < quadObstruction A B C ρ`, while strict inequality
`quadObstruction A B C ρ < quadObstruction A B C r` fails because `quadObstruction 1 0 0` is
constant. -/
theorem not_quadObstruction_gt_at_zero_coeffs :
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ 0 < quadObstruction 1 0 0 1 ∧
      ¬ quadObstruction 1 0 0 1 < quadObstruction 1 0 0 (1 / 2) := by
  simp only [quadObstruction_apply]
  norm_num

/-! ### 4. Modified Bessel ratios and auxiliary functions -/

/-- Logarithmic derivative `r_ν(u) = I_ν'(u) / I_ν(u)` of the modified Bessel function of the
first kind. -/
def besselILogDeriv (ν u : ℝ) : ℝ :=
  deriv (Real.besselI ν) u / Real.besselI ν u

/-- Unfolds `besselILogDeriv ν u` to `deriv (Real.besselI ν) u / Real.besselI ν u`. -/
theorem besselILogDeriv_def (ν u : ℝ) :
    besselILogDeriv ν u = deriv (Real.besselI ν) u / Real.besselI ν u := by rfl

/-- Contiguous ratio `q_ν(u) = I_{ν + 1}(u) / I_ν(u)` of modified Bessel functions of the first
kind. -/
def besselIShiftRatio (ν u : ℝ) : ℝ :=
  Real.besselI (ν + 1) u / Real.besselI ν u

/-- Unfolds `besselIShiftRatio ν u` to `Real.besselI (ν + 1) u / Real.besselI ν u`. -/
theorem besselIShiftRatio_def (ν u : ℝ) :
    besselIShiftRatio ν u = Real.besselI (ν + 1) u / Real.besselI ν u := by rfl

/-- Origin totalization `besselIShiftRatio ν 0 = 0`. -/
@[simp, grind =]
theorem besselIShiftRatio_zero_right (ν : ℝ) : besselIShiftRatio ν 0 = 0 := by
  rw [besselIShiftRatio_def, Real.besselI_zero, Real.besselI_zero]
  by_cases h1 : ν + 1 = 0
  · have h0 : ν ≠ 0 := by linarith
    simp [h1, h0]
  · simp [h1]

/-- Scaled logarithmic derivative `y_ν(u) = u K_ν'(u) / K_ν(u)` of Macdonald's modified Bessel
function of the second kind. -/
def besselKScaledLogDeriv (ν u : ℝ) : ℝ :=
  u * deriv (Real.besselK ν) u / Real.besselK ν u

/-- Unfolds `besselKScaledLogDeriv ν u` to `u * deriv (Real.besselK ν) u / Real.besselK ν u`. -/
theorem besselKScaledLogDeriv_def (ν u : ℝ) :
    besselKScaledLogDeriv ν u = u * deriv (Real.besselK ν) u / Real.besselK ν u := by rfl

/-- Logarithmic square-root Bessel function `g_ν(u) = log (√u I_ν(u))`. -/
def besselSqrtLog (ν u : ℝ) : ℝ :=
  Real.log (Real.sqrt u * Real.besselI ν u)

/-- Unfolds `besselSqrtLog ν u` to `Real.log (Real.sqrt u * Real.besselI ν u)`. -/
theorem besselSqrtLog_def (ν u : ℝ) :
    besselSqrtLog ν u = Real.log (Real.sqrt u * Real.besselI ν u) := by rfl

/-- Origin totalization `besselSqrtLog ν 0 = 0`. -/
@[simp, grind =]
theorem besselSqrtLog_zero_right (ν : ℝ) : besselSqrtLog ν 0 = 0 := by
  simp [besselSqrtLog_def]

/-- Second-kind Bessel derivative quotient `K_ν'(u) / K_ν(u) ^ 2`. -/
def besselKQuotient (ν u : ℝ) : ℝ :=
  deriv (Real.besselK ν) u / Real.besselK ν u ^ 2

/-- Unfolds `besselKQuotient ν u` to `deriv (Real.besselK ν) u / Real.besselK ν u ^ 2`. -/
theorem besselKQuotient_def (ν u : ℝ) :
    besselKQuotient ν u = deriv (Real.besselK ν) u / Real.besselK ν u ^ 2 := by rfl

/-- Origin totalization `besselKQuotient ν 0 = 0`. -/
@[simp, grind =]
theorem besselKQuotient_zero_right (ν : ℝ) : besselKQuotient ν 0 = 0 := by
  simp [besselKQuotient_def]

/-- Quadratic Riccati numerator `F_ν(u) = u ^ 2 + ν ^ 2 - y_ν(u) - 2 y_ν(u) ^ 2` governing the
derivative of `besselKQuotient ν`. -/
def besselKRiccatiNum (ν u : ℝ) : ℝ :=
  u ^ 2 + ν ^ 2 - besselKScaledLogDeriv ν u - 2 * besselKScaledLogDeriv ν u ^ 2

/-- Unfolds `besselKRiccatiNum ν u` to its quadratic expression in `besselKScaledLogDeriv ν u`. -/
theorem besselKRiccatiNum_def (ν u : ℝ) :
    besselKRiccatiNum ν u =
      u ^ 2 + ν ^ 2 - besselKScaledLogDeriv ν u - 2 * besselKScaledLogDeriv ν u ^ 2 := by rfl

/-- On `(0, ∞)`, `besselIShiftRatio ν u` agrees with `Real.besselIRatio ν u`. -/
theorem besselIShiftRatio_eq_besselIRatio (ν : ℝ) {u : ℝ} (hu : 0 < u) :
    besselIShiftRatio ν u = Real.besselIRatio ν u := by
  rw [besselIShiftRatio_def, Real.besselIRatio_eq_div ν hu]

/-- For `-1 < ν` and `0 < u`, the Bessel ratio `besselIShiftRatio ν u` is strictly positive. -/
theorem besselIShiftRatio_pos {ν u : ℝ} (hν : -1 < ν) (hu : 0 < u) :
    0 < besselIShiftRatio ν u := by
  rw [besselIShiftRatio_eq_besselIRatio ν hu]
  exact Real.besselIRatio_pos hν hu

/-- Contiguous relation `r_ν(u) = q_ν(u) + ν / u` between `besselILogDeriv` and
`besselIShiftRatio` for `-1 < ν` and `0 < u`. -/
theorem besselILogDeriv_eq_besselIShiftRatio_add {ν u : ℝ} (hν : -1 < ν) (hu : 0 < u) :
    besselILogDeriv ν u = besselIShiftRatio ν u + ν / u := by
  have hI : Real.besselI ν u ≠ 0 := (Real.besselI_pos hν hu).ne'
  rw [besselILogDeriv_def, besselIShiftRatio_def, Real.deriv_besselI ν hu.ne']
  field_simp [hI]

/-- At order `ν = 0` and `0 < u`, `besselILogDeriv 0 u = besselIShiftRatio 0 u`. -/
@[simp]
theorem besselILogDeriv_zero_left {u : ℝ} (hu : 0 < u) :
    besselILogDeriv 0 u = besselIShiftRatio 0 u := by
  simpa using besselILogDeriv_eq_besselIShiftRatio_add (ν := 0) neg_one_lt_zero hu

/-- For `0 ≤ ν` and `0 < u`, the logarithmic derivative `besselILogDeriv ν u` is strictly
positive. -/
theorem besselILogDeriv_pos {ν u : ℝ} (hν : 0 ≤ ν) (hu : 0 < u) :
    0 < besselILogDeriv ν u := by
  have hν1 : -1 < ν := by linarith
  rw [besselILogDeriv_eq_besselIShiftRatio_add hν1 hu]
  have hq : 0 < besselIShiftRatio ν u := besselIShiftRatio_pos hν1 hu
  have hdiv : 0 ≤ ν / u := div_nonneg hν hu.le
  linarith

/-- Sign relation `besselKScaledLogDeriv ν u = -Real.besselKLogDeriv ν u`. -/
theorem besselKScaledLogDeriv_eq_neg_besselKLogDeriv (ν u : ℝ) :
    besselKScaledLogDeriv ν u = -Real.besselKLogDeriv ν u := by
  rw [besselKScaledLogDeriv_def, Real.besselKLogDeriv_def]
  ring

/-- Origin evaluation `besselKScaledLogDeriv ν 0 = 0`. -/
@[simp, grind =]
theorem besselKScaledLogDeriv_zero_right (ν : ℝ) : besselKScaledLogDeriv ν 0 = 0 := by
  simp [besselKScaledLogDeriv_eq_neg_besselKLogDeriv]

/-- Order symmetry `y_{-ν}(u) = y_ν(u)` for `besselKScaledLogDeriv`. -/
@[simp, grind =]
theorem besselKScaledLogDeriv_neg_left (ν u : ℝ) :
    besselKScaledLogDeriv (-ν) u = besselKScaledLogDeriv ν u := by
  rw [besselKScaledLogDeriv_eq_neg_besselKLogDeriv, Real.besselKLogDeriv_neg_left,
    ← besselKScaledLogDeriv_eq_neg_besselKLogDeriv]

/-- Absolute-value order symmetry `y_{|ν|}(u) = y_ν(u)` for `besselKScaledLogDeriv`. -/
@[simp, grind =]
theorem besselKScaledLogDeriv_abs_left (ν u : ℝ) :
    besselKScaledLogDeriv |ν| u = besselKScaledLogDeriv ν u := by
  rcases le_or_gt 0 ν with hν | hν
  · rw [abs_of_nonneg hν]
  · rw [abs_of_neg hν, besselKScaledLogDeriv_neg_left]

/-- Order symmetry `besselKQuotient (-ν) u = besselKQuotient ν u`. -/
@[simp, grind =]
theorem besselKQuotient_neg_left (ν u : ℝ) :
    besselKQuotient (-ν) u = besselKQuotient ν u := by
  have hfun : Real.besselK (-ν) = Real.besselK ν := funext fun x ↦ Real.besselK_neg_left ν x
  rw [besselKQuotient_def, besselKQuotient_def, hfun]

/-- Absolute-value order symmetry `besselKQuotient |ν| u = besselKQuotient ν u`. -/
@[simp, grind =]
theorem besselKQuotient_abs_left (ν u : ℝ) :
    besselKQuotient |ν| u = besselKQuotient ν u := by
  rcases le_or_gt 0 ν with hν | hν
  · rw [abs_of_nonneg hν]
  · rw [abs_of_neg hν, besselKQuotient_neg_left]

/-- Order symmetry `F_{-ν}(u) = F_ν(u)` for `besselKRiccatiNum`. -/
@[simp, grind =]
theorem besselKRiccatiNum_neg_left (ν u : ℝ) :
    besselKRiccatiNum (-ν) u = besselKRiccatiNum ν u := by
  rw [besselKRiccatiNum_def, besselKRiccatiNum_def, besselKScaledLogDeriv_neg_left, neg_sq]

/-- Absolute-value order symmetry `F_{|ν|}(u) = F_ν(u)` for `besselKRiccatiNum`. -/
@[simp, grind =]
theorem besselKRiccatiNum_abs_left (ν u : ℝ) :
    besselKRiccatiNum |ν| u = besselKRiccatiNum ν u := by
  rcases le_or_gt 0 ν with hν | hν
  · rw [abs_of_nonneg hν]
  · rw [abs_of_neg hν, besselKRiccatiNum_neg_left]

/-- Origin evaluation `besselKRiccatiNum ν 0 = ν ^ 2`. -/
@[simp, grind =]
theorem besselKRiccatiNum_zero_right (ν : ℝ) : besselKRiccatiNum ν 0 = ν ^ 2 := by
  simp [besselKRiccatiNum_def]

/-- Expression of `besselKRiccatiNum ν u` in terms of the positive scaled logarithmic derivative
`Real.besselKLogDeriv ν u = -y_ν(u)`. -/
theorem besselKRiccatiNum_eq_besselKLogDeriv (ν u : ℝ) :
    besselKRiccatiNum ν u =
      u ^ 2 + ν ^ 2 + Real.besselKLogDeriv ν u - 2 * Real.besselKLogDeriv ν u ^ 2 := by
  rw [besselKRiccatiNum_def, besselKScaledLogDeriv_eq_neg_besselKLogDeriv]
  ring

/-! ### 5. Riccati normal forms for `I_ν` and `K_ν` -/

/-- Riccati differential equation for `besselILogDeriv ν` on `(0, ∞)` when `-1 < ν`:
`r_ν'(u) = 1 + ν ^ 2 / u ^ 2 - r_ν(u) / u - r_ν(u) ^ 2`. -/
theorem hasDerivAt_besselILogDeriv {ν u : ℝ} (hν : -1 < ν) (hu : 0 < u) :
    HasDerivAt (besselILogDeriv ν)
      (1 + ν ^ 2 / u ^ 2 - besselILogDeriv ν u / u - besselILogDeriv ν u ^ 2) u := by
  have hI_pos : 0 < Real.besselI ν u := Real.besselI_pos hν hu
  have hd1 : HasDerivAt (Real.besselI ν) (deriv (Real.besselI ν) u) u :=
    (Real.hasDerivAt_besselI ν hu.ne').congr_deriv (Real.deriv_besselI ν hu.ne').symm
  have hev : deriv (Real.besselI ν) =ᶠ[𝓝 u]
      fun y ↦ (Real.besselI (ν - 1) y + Real.besselI (ν + 1) y) / 2 := by
    filter_upwards [eventually_ne_nhds hu.ne'] with y hy using Real.deriv_besselI_eq_add_div ν hy
  have hd2' := (((Real.hasDerivAt_besselI (ν - 1) hu.ne').add
    (Real.hasDerivAt_besselI (ν + 1) hu.ne')).div_const 2).congr_of_eventuallyEq hev
  have hd2 : HasDerivAt (deriv (Real.besselI ν)) (deriv (deriv (Real.besselI ν)) u) u :=
    hd2'.congr_deriv hd2'.deriv.symm
  have hode := Real.sq_mul_deriv_deriv_besselI_sub ν hu.ne'
  refine ((hd2.div hd1 hI_pos.ne').congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (besselILogDeriv_def ν y).symm)).congr_deriv ?_
  rw [besselILogDeriv_def]
  field_simp [hu.ne', hI_pos.ne']
  linear_combination Real.besselI ν u * hode

/-- Derivative formula `deriv (besselILogDeriv ν) u = 1 + ν ^ 2 / u ^ 2 - r_ν(u) / u - r_ν(u) ^ 2`
for `-1 < ν` and `0 < u`. -/
theorem deriv_besselILogDeriv {ν u : ℝ} (hν : -1 < ν) (hu : 0 < u) :
    deriv (besselILogDeriv ν) u =
      1 + ν ^ 2 / u ^ 2 - besselILogDeriv ν u / u - besselILogDeriv ν u ^ 2 :=
  (hasDerivAt_besselILogDeriv hν hu).deriv

/-- First derivative of `besselSqrtLog ν u = log (√u I_ν(u))` for `-1 < ν` and `0 < u`:
`g_ν'(u) = 1 / (2 * u) + r_ν(u)`. -/
theorem hasDerivAt_besselSqrtLog {ν u : ℝ} (hν : -1 < ν) (hu : 0 < u) :
    HasDerivAt (besselSqrtLog ν) (1 / (2 * u) + besselILogDeriv ν u) u := by
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hI_pos : 0 < Real.besselI ν u := Real.besselI_pos hν hu
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt u)) u := Real.hasDerivAt_sqrt hu.ne'
  have hI : HasDerivAt (Real.besselI ν) (deriv (Real.besselI ν) u) u :=
    (Real.hasDerivAt_besselI ν hu.ne').congr_deriv (Real.deriv_besselI ν hu.ne').symm
  refine (((hsqrt.mul hI).log (mul_pos hsqrt_pos hI_pos).ne').congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ besselSqrtLog_def ν y)).congr_deriv ?_
  dsimp only [Pi.mul_apply]
  rw [besselILogDeriv_def]
  field_simp [hsqrt_pos.ne', hI_pos.ne', hu.ne']
  rw [Real.sq_sqrt hu.le]
  ring

/-- Formula `deriv (besselSqrtLog ν) u = 1 / (2 * u) + besselILogDeriv ν u` for `-1 < ν` and
`0 < u`. -/
theorem deriv_besselSqrtLog {ν u : ℝ} (hν : -1 < ν) (hu : 0 < u) :
    deriv (besselSqrtLog ν) u = 1 / (2 * u) + besselILogDeriv ν u :=
  (hasDerivAt_besselSqrtLog hν hu).deriv

/-- Second-derivative `HasDerivAt` formula for `besselSqrtLog ν` on `(0, ∞)` when `-1 < ν`. -/
theorem hasDerivAt_deriv_besselSqrtLog {ν u : ℝ} (hν : -1 < ν) (hu : 0 < u) :
    HasDerivAt (deriv (besselSqrtLog ν))
      (1 + (ν ^ 2 - 1 / 2) / u ^ 2 - besselILogDeriv ν u / u - besselILogDeriv ν u ^ 2) u := by
  have hev : deriv (besselSqrtLog ν) =ᶠ[𝓝 u] (fun y ↦ 1 / (2 * y)) + besselILogDeriv ν := by
    filter_upwards [eventually_gt_nhds hu] with y hy
    rw [Pi.add_apply, deriv_besselSqrtLog hν hy]
  have hinv : HasDerivAt (fun y : ℝ ↦ 1 / (2 * y)) (-1 / (2 * u ^ 2)) u := by
    refine (((hasDerivAt_const u (1 : ℝ)).div ((hasDerivAt_id' u).const_mul 2)
      (by positivity)).congr_deriv ?_)
    field_simp [hu.ne']
    ring
  refine ((hinv.add (hasDerivAt_besselILogDeriv hν hu)).congr_of_eventuallyEq
    hev).congr_deriv ?_
  field_simp [hu.ne']
  ring

/-- Riccati normal form for `g_ν(u) = log (√u I_ν(u))` in terms of `r_ν = besselILogDeriv ν`: for
`-1 < ν` and `0 < u`, `g_ν''(u) = 1 + (ν ^ 2 - 1 / 2) / u ^ 2 - r_ν(u) / u - r_ν(u) ^ 2`. -/
theorem deriv2_besselSqrtLog_eq_riccati {ν u : ℝ} (hν : -1 < ν) (hu : 0 < u) :
    deriv (deriv (besselSqrtLog ν)) u =
      1 + (ν ^ 2 - 1 / 2) / u ^ 2 - besselILogDeriv ν u / u - besselILogDeriv ν u ^ 2 :=
  (hasDerivAt_deriv_besselSqrtLog hν hu).deriv

/-- Identification of `deriv (deriv (besselSqrtLog ν)) u` with the quadratic obstruction
`quadObstruction (1 + (ν ^ 2 - 1 / 2) / u ^ 2) (1 / u) 1 (besselILogDeriv ν u)` for `-1 < ν` and
`0 < u`. -/
theorem deriv2_besselSqrtLog_eq_quadObstruction {ν u : ℝ} (hν : -1 < ν) (hu : 0 < u) :
    deriv (deriv (besselSqrtLog ν)) u =
      quadObstruction (1 + (ν ^ 2 - 1 / 2) / u ^ 2) (1 / u) 1 (besselILogDeriv ν u) := by
  rw [deriv2_besselSqrtLog_eq_riccati hν hu, quadObstruction_apply]
  ring

/-- Riccati normal form for `g_ν(u) = log (√u I_ν(u))` in terms of the Bessel ratio
`q_ν = besselIShiftRatio ν`: for `-1 < ν` and `0 < u`,
`g_ν''(u) = 1 - q_ν(u) ^ 2 - (2 * ν + 1) * q_ν(u) / u - (ν + 1 / 2) / u ^ 2`. -/
theorem deriv2_besselSqrtLog_eq_shiftRatio {ν u : ℝ} (hν : -1 < ν) (hu : 0 < u) :
    deriv (deriv (besselSqrtLog ν)) u =
      1 - besselIShiftRatio ν u ^ 2 - (2 * ν + 1) * besselIShiftRatio ν u / u -
        (ν + 1 / 2) / u ^ 2 := by
  rw [deriv2_besselSqrtLog_eq_riccati hν hu, besselILogDeriv_eq_besselIShiftRatio_add hν hu]
  field_simp [hu.ne']
  ring

/-- Equivalence between strict log-concavity `g_ν''(u) < 0` and the Riccati inequality in `r_ν(u)`
for `-1 < ν` and `0 < u`. -/
theorem deriv2_besselSqrtLog_lt_zero_iff_riccati {ν u : ℝ} (hν : -1 < ν) (hu : 0 < u) :
    deriv (deriv (besselSqrtLog ν)) u < 0 ↔
      1 + (ν ^ 2 - 1 / 2) / u ^ 2 - besselILogDeriv ν u / u - besselILogDeriv ν u ^ 2 < 0 := by
  rw [deriv2_besselSqrtLog_eq_riccati hν hu]

/-- Equivalence between strict log-concavity `g_ν''(u) < 0` and the quadratic ratio lower bound
`1 < q_ν(u) ^ 2 + (2 * ν + 1) * q_ν(u) / u + (ν + 1 / 2) / u ^ 2` for `-1 < ν` and `0 < u`. -/
theorem deriv2_besselSqrtLog_lt_zero_iff_shiftRatio {ν u : ℝ} (hν : -1 < ν) (hu : 0 < u) :
    deriv (deriv (besselSqrtLog ν)) u < 0 ↔
      1 < besselIShiftRatio ν u ^ 2 + (2 * ν + 1) * besselIShiftRatio ν u / u +
        (ν + 1 / 2) / u ^ 2 := by
  rw [deriv2_besselSqrtLog_eq_shiftRatio hν hu]
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- Three-way equivalence of `g_ν''(u) < 0`, the Riccati inequality in `besselILogDeriv ν u`, and
the quadratic lower bound in `besselIShiftRatio ν u` for `-1 < ν` and `0 < u`. -/
theorem deriv2_besselSqrtLog_neg_tfae {ν u : ℝ} (hν : -1 < ν) (hu : 0 < u) :
    List.TFAE
      [deriv (deriv (besselSqrtLog ν)) u < 0,
       1 + (ν ^ 2 - 1 / 2) / u ^ 2 - besselILogDeriv ν u / u - besselILogDeriv ν u ^ 2 < 0,
       1 < besselIShiftRatio ν u ^ 2 + (2 * ν + 1) * besselIShiftRatio ν u / u +
         (ν + 1 / 2) / u ^ 2] := by
  tfae_have 1 ↔ 2 := deriv2_besselSqrtLog_lt_zero_iff_riccati hν hu
  tfae_have 1 ↔ 3 := deriv2_besselSqrtLog_lt_zero_iff_shiftRatio hν hu
  tfae_finish

/-- Joint continuity of `(ν, u) ↦ besselIShiftRatio ν u` at every `(ν, u)` with `-1 < ν` and
`0 < u`. -/
theorem continuousAt_besselIShiftRatio {ν u : ℝ} (hν : -1 < ν) (hu : 0 < u) :
    ContinuousAt (fun p : ℝ × ℝ ↦ besselIShiftRatio p.1 p.2) (ν, u) := by
  have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ Real.besselI (p.1 + 1) p.2) (ν, u) :=
    ContinuousAt.comp (g := fun q : ℝ × ℝ ↦ Real.besselI q.1 q.2) (x := (ν, u))
      (Real.continuousAt_besselI (Or.inl hu.ne'))
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 + 1, p.2)).continuousAt
  have h0 : ContinuousAt (fun p : ℝ × ℝ ↦ Real.besselI p.1 p.2) (ν, u) :=
    Real.continuousAt_besselI (Or.inl hu.ne')
  exact (h1.div h0 (Real.besselI_pos hν hu).ne').congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ besselIShiftRatio_def p.1 p.2)

/-- Joint continuity of `(ν, u) ↦ besselILogDeriv ν u` at every `(ν, u)` with `-1 < ν` and
`0 < u`. -/
theorem continuousAt_besselILogDeriv {ν u : ℝ} (hν : -1 < ν) (hu : 0 < u) :
    ContinuousAt (fun p : ℝ × ℝ ↦ besselILogDeriv p.1 p.2) (ν, u) := by
  have hopen : IsOpen {p : ℝ × ℝ | -1 < p.1 ∧ 0 < p.2} :=
    (isOpen_Ioi.preimage continuous_fst).inter (isOpen_Ioi.preimage continuous_snd)
  have hcont : ContinuousAt
      (fun p : ℝ × ℝ ↦ besselIShiftRatio p.1 p.2 + p.1 / p.2) (ν, u) :=
    (continuousAt_besselIShiftRatio hν hu).add
      (continuous_fst.continuousAt.div continuous_snd.continuousAt hu.ne')
  refine hcont.congr_of_eventuallyEq (eventually_of_mem (hopen.mem_nhds ⟨hν, hu⟩) fun p hp ↦ ?_)
  exact besselILogDeriv_eq_besselIShiftRatio_add hp.1 hp.2

/-- Joint continuity of `(ν, u) ↦ deriv (deriv (besselSqrtLog ν)) u` at every `(ν, u)` with
`-1 < ν` and `0 < u`. -/
theorem continuousAt_deriv2_besselSqrtLog {ν u : ℝ} (hν : -1 < ν) (hu : 0 < u) :
    ContinuousAt (fun p : ℝ × ℝ ↦ deriv (deriv (besselSqrtLog p.1)) p.2) (ν, u) := by
  have hopen : IsOpen {p : ℝ × ℝ | -1 < p.1 ∧ 0 < p.2} :=
    (isOpen_Ioi.preimage continuous_fst).inter (isOpen_Ioi.preimage continuous_snd)
  have hq : ContinuousAt (fun p : ℝ × ℝ ↦ besselIShiftRatio p.1 p.2) (ν, u) :=
    continuousAt_besselIShiftRatio hν hu
  have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ 1 - besselIShiftRatio p.1 p.2 ^ 2) (ν, u) :=
    continuousAt_const.sub (hq.pow 2)
  have h2 : ContinuousAt
      (fun p : ℝ × ℝ ↦ (2 * p.1 + 1) * besselIShiftRatio p.1 p.2 / p.2) (ν, u) :=
    (((by fun_prop : Continuous fun p : ℝ × ℝ ↦ 2 * p.1 + 1).continuousAt.mul hq).div
      continuous_snd.continuousAt hu.ne')
  have h3 : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1 + 1 / 2) / p.2 ^ 2) (ν, u) :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 + 1 / 2).continuousAt.div
      (continuous_snd.continuousAt.pow 2) (pow_ne_zero 2 hu.ne'))
  refine ((h1.sub h2).sub h3).congr_of_eventuallyEq
    (eventually_of_mem (hopen.mem_nhds ⟨hν, hu⟩) fun p hp ↦ ?_)
  dsimp only [Pi.sub_apply]
  exact deriv2_besselSqrtLog_eq_shiftRatio hp.1 hp.2

/-- Riccati normal form for the derivative of `besselKQuotient ν u = K_ν'(u) / K_ν(u) ^ 2` on
`(0, ∞)`: `g_ν'(u) = F_ν(u) / (u ^ 2 * K_ν(u))` for all `ν : ℝ` and `0 < u`. -/
theorem hasDerivAt_besselKQuotient (ν : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (besselKQuotient ν) (besselKRiccatiNum ν u / (u ^ 2 * Real.besselK ν u)) u := by
  have hK_pos : 0 < Real.besselK ν u := Real.besselK_pos ν hu
  have hd1 : HasDerivAt (Real.besselK ν) (deriv (Real.besselK ν) u) u :=
    (Real.hasDerivAt_besselK ν hu).congr_deriv (Real.deriv_besselK_eq_neg_add_div ν hu).symm
  have hevK : deriv (Real.besselK ν) =ᶠ[𝓝 u]
      fun y ↦ -(Real.besselK (ν - 1) y + Real.besselK (ν + 1) y) / 2 := by
    filter_upwards [eventually_gt_nhds hu] with y hy using Real.deriv_besselK_eq_neg_add_div ν hy
  have hd2' := ((((Real.hasDerivAt_besselK (ν - 1) hu).add
    (Real.hasDerivAt_besselK (ν + 1) hu)).neg).div_const 2).congr_of_eventuallyEq hevK
  have hd2 : HasDerivAt (deriv (Real.besselK ν)) (deriv (deriv (Real.besselK ν)) u) u :=
    hd2'.congr_deriv hd2'.deriv.symm
  have hden : HasDerivAt (fun y : ℝ ↦ Real.besselK ν y ^ 2)
      (2 * Real.besselK ν u * deriv (Real.besselK ν) u) u :=
    (hd1.pow 2).congr_deriv (by ring)
  have hode := Real.sq_mul_deriv_deriv_besselK_sub ν hu
  refine ((hd2.div hden (pow_pos hK_pos 2).ne').congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ besselKQuotient_def ν y)).congr_deriv ?_
  rw [besselKRiccatiNum_def, besselKScaledLogDeriv_def]
  field_simp [hu.ne', hK_pos.ne']
  linear_combination Real.besselK ν u * hode

/-- Formula `deriv (besselKQuotient ν) u = besselKRiccatiNum ν u / (u ^ 2 * Real.besselK ν u)` for
all `ν : ℝ` and `0 < u`. -/
theorem deriv_besselKQuotient (ν : ℝ) {u : ℝ} (hu : 0 < u) :
    deriv (besselKQuotient ν) u = besselKRiccatiNum ν u / (u ^ 2 * Real.besselK ν u) :=
  (hasDerivAt_besselKQuotient ν hu).deriv

/-- For `0 < u`, `deriv (besselKQuotient ν) u` is strictly positive if and only if
`besselKRiccatiNum ν u` is strictly positive. -/
theorem deriv_besselKQuotient_pos_iff (ν : ℝ) {u : ℝ} (hu : 0 < u) :
    0 < deriv (besselKQuotient ν) u ↔ 0 < besselKRiccatiNum ν u := by
  have hden : 0 < u ^ 2 * Real.besselK ν u := mul_pos (sq_pos_of_pos hu) (Real.besselK_pos ν hu)
  rw [deriv_besselKQuotient ν hu, div_pos_iff_of_pos_right hden]

/-- For `0 < u`, `deriv (besselKQuotient ν) u` is strictly negative if and only if
`besselKRiccatiNum ν u` is strictly negative. -/
theorem deriv_besselKQuotient_neg_iff (ν : ℝ) {u : ℝ} (hu : 0 < u) :
    deriv (besselKQuotient ν) u < 0 ↔ besselKRiccatiNum ν u < 0 := by
  have hden : 0 < u ^ 2 * Real.besselK ν u := mul_pos (sq_pos_of_pos hu) (Real.besselK_pos ν hu)
  rw [deriv_besselKQuotient ν hu, div_lt_iff₀ hden, zero_mul]

/-- For `0 < u`, `deriv (besselKQuotient ν) u = 0` if and only if `besselKRiccatiNum ν u = 0`. -/
theorem deriv_besselKQuotient_eq_zero_iff (ν : ℝ) {u : ℝ} (hu : 0 < u) :
    deriv (besselKQuotient ν) u = 0 ↔ besselKRiccatiNum ν u = 0 := by
  have hden : 0 < u ^ 2 * Real.besselK ν u := mul_pos (sq_pos_of_pos hu) (Real.besselK_pos ν hu)
  rw [deriv_besselKQuotient ν hu, div_eq_zero_iff, or_iff_left hden.ne']

end Papers.arxiv_2607_05538

end
