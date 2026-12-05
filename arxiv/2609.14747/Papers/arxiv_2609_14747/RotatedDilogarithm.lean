module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Watkins, Gene Chen, "A Canonical
   Lagrangian Formulation of the Two-Dimensional Lotka-Volterra System", arXiv:2609.14747 (v1),
   https://arxiv.org/abs/2609.14747. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
public import Papers.arxiv_2609_14747.RotatedCoordinates
import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Dilogarithm Total-Time-Derivative Reduction of the Rotated Lagrangian

Formalizes the dilogarithm gauge reduction in Section 5.3 of Dima Watkins and Gene Chen,
*"A Canonical Lagrangian Formulation of the Two-Dimensional Lotka-Volterra System"*
(`arXiv:2609.14747v1`):
1. Real dilogarithm $\mathrm{Li}_2(x)$ and its derivative $-\ln(1 - x)/x$ for $x < 0$.
2. The dilogarithm derivative identity for $\mathrm{Li}_2(-(\beta/\delta)e^{\sqrt{2}q(t)})$
   (Eq. 40) and the gauge function $h(q, t)$ (Eq. 41).
3. The reduced kinetic-minus-potential rotated Lagrangian $L_{\mathrm{LV}}'''$ (Eq. 42, with
   repaired linear potential $-q(\gamma - \alpha)/\sqrt{2}$), its relation
   $L_{\mathrm{LV}}''' = L_{\mathrm{LV}}'' - \frac{d}{dt} h(q, t)$, agreement of its
   Euler-Lagrange equation with the repaired rotated Euler-Lagrange equation, and a counterexample
   documenting the printed $-q(\alpha - \gamma)/2$ discrepancy in Eq. (42) of
   `arXiv:2609.14747v1`.

## Main declarations

- `Papers.«arxiv-2609.14747».realDilog`: real dilogarithm $\mathrm{Li}_2(x)$.
- `Papers.«arxiv-2609.14747».hasDerivAt_realDilog_of_neg` and
  `Papers.«arxiv-2609.14747».hasDerivAt_dilog_lv_term`: Eq. (40) derivative identity.
- `Papers.«arxiv-2609.14747».lvRotatedGaugeFn` and
  `Papers.«arxiv-2609.14747».totalTimeDeriv_lvRotatedGaugeFn`: gauge function $h(q, t)$ (Eq. 41).
- `Papers.«arxiv-2609.14747».lvRotatedLagrangianReduced` and
  `Papers.«arxiv-2609.14747».lvRotatedLagrangianReduced_eq_sub_totalTimeDeriv`: reduced rotated
  Lagrangian $L_{\mathrm{LV}}'''$ (Eq. 42, repaired linear potential sign and denominator).
- `Papers.«arxiv-2609.14747».eulerLagrange1D_lvRotatedLagrangianReduced_eq`: equivalence of the
  Euler-Lagrange equations of $L_{\mathrm{LV}}'''$ and $L_{\mathrm{LV}}''$.
- `Papers.«arxiv-2609.14747».erratum_eq38_sign_counterexample`: counterexample showing that the
  printed $-q(\alpha - \gamma)/2$ term in Eq. (42) breaks Euler-Lagrange equivalence.

## Source correspondence

- `main.tex`, Section 5.3 (`Rotated-Coordinates Transformation`),
  Eqs. (40)–(42).
- Note on Eq. (42): In `main.tex` (Eq. 42), the linear potential term of $L_{\mathrm{LV}}'''$ is
  printed as $-q(\alpha - \gamma)/2$ instead of $-q(\gamma - \alpha)/\sqrt{2}$. Replacing it with
  $-q(\gamma - \alpha)/\sqrt{2}$ preserves
  $L_{\mathrm{LV}}''' = L_{\mathrm{LV}}'' - \frac{d}{dt}h(q, t)$ and reproduces the repaired
  rotated Euler-Lagrange equation. See `lvRotatedLagrangianReduced_eq_sub_totalTimeDeriv` and
  `erratum_eq38_sign_counterexample`.
-/

public section

namespace Papers.arxiv_2609_14747

noncomputable section

private def rotDilogDenom (β δ q : ℝ) : ℝ :=
  δ * Real.exp (-q / Real.sqrt 2) + β * Real.exp (q / Real.sqrt 2)

private def rotDilogDenomDeriv (β δ q : ℝ) : ℝ :=
  1 / Real.sqrt 2 * (β * Real.exp (q / Real.sqrt 2) - δ * Real.exp (-q / Real.sqrt 2))

private lemma rotDilogDenom_pos {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (q : ℝ) :
    0 < rotDilogDenom β δ q :=
  add_pos (mul_pos hδ (Real.exp_pos _)) (mul_pos hβ (Real.exp_pos _))

private lemma hasDerivAt_rotDilogDenom (β δ q : ℝ) :
    HasDerivAt (rotDilogDenom β δ) (rotDilogDenomDeriv β δ q) q := by
  have ha : HasDerivAt (fun y : ℝ ↦ -y / Real.sqrt 2) (-1 / Real.sqrt 2) q := by
    simpa using (hasDerivAt_id q).neg.div_const (Real.sqrt 2)
  have hb : HasDerivAt (fun y : ℝ ↦ y / Real.sqrt 2) (1 / Real.sqrt 2) q := by
    simpa using (hasDerivAt_id q).div_const (Real.sqrt 2)
  have h1 := (ha.exp.const_mul δ).fun_add (hb.exp.const_mul β)
  change HasDerivAt (fun y : ℝ ↦ δ * Real.exp (-y / Real.sqrt 2) +
    β * Real.exp (y / Real.sqrt 2)) _ q
  convert h1 using 1
  dsimp only [rotDilogDenomDeriv]
  ring

/-! ### Dilogarithm Total-Time-Derivative Reduction (Eqs. 40–42) -/

/-- Real dilogarithm `\mathrm{Li}_2(x) = \mathrm{Re}\,\mathrm{Li}_2(x)` for `x \in \mathbb{R}`. -/
@[expose] def realDilog (x : ℝ) : ℝ :=
  (TauCeti.Polylog.polylog 2 (x : ℂ)).re

theorem realDilog_def (x : ℝ) :
    realDilog x = (TauCeti.Polylog.polylog 2 (x : ℂ)).re :=
  rfl

/-- For `x < 0`, `\frac{d}{dx} \mathrm{Li}_2(x) = -\ln(1 - x) / x`. -/
theorem hasDerivAt_realDilog_of_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt realDilog (-Real.log (1 - x) / x) x := by
  have hslit : 1 - (x : ℂ) ∈ Complex.slitPlane := by
    have h1 : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
    rw [h1]
    exact Complex.ofReal_mem_slitPlane.mpr (by linarith)
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne
  have hc : HasDerivAt (TauCeti.Polylog.polylog 2)
      (-Complex.log (1 - (x : ℂ)) / (x : ℂ)) (x : ℂ) :=
    TauCeti.Polylog.hasDerivAt_polylog_two hslit hx0
  have hr : HasDerivAt (fun t : ℝ ↦ (TauCeti.Polylog.polylog 2 (t : ℂ)).re)
      ((-Complex.log (1 - (x : ℂ)) / (x : ℂ)).re) x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc.comp_ofReal
  change HasDerivAt (fun t : ℝ ↦ (TauCeti.Polylog.polylog 2 (t : ℂ)).re) _ x
  convert hr using 1
  have hlog : Complex.log (1 - (x : ℂ)) = ((Real.log (1 - x) : ℝ) : ℂ) := by
    have h1 : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_log (by linarith : 0 ≤ 1 - x)]
  rw [hlog]
  have hdiv : (-((Real.log (1 - x) : ℝ) : ℂ) / (x : ℂ)) =
      (((-Real.log (1 - x) / x : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hdiv, Complex.ofReal_re]

/-- Dilogarithm derivative identity (Eq. 40): for `\beta, \delta > 0`,
`\frac{d}{dt}\mathrm{Li}_2(-(\beta/\delta)e^{\sqrt{2}q(t)}) =
-\bigl[\sqrt{2}\dot{q}\ln(\delta e^{-q/\sqrt{2}} + \beta e^{q/\sqrt{2}}) +
\frac{d}{dt}(q^2/2 - \sqrt{2}\ln(\delta) q)\bigr]`. -/
theorem hasDerivAt_dilog_lv_term {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ)
    {q : ℝ → ℝ} {q' t : ℝ} (hq : HasDerivAt q q' t) :
    HasDerivAt (fun s ↦ realDilog (-(β / δ) * Real.exp (Real.sqrt 2 * q s)))
      (-(Real.sqrt 2 * q' *
          Real.log (δ * Real.exp (-q t / Real.sqrt 2) + β * Real.exp (q t / Real.sqrt 2)) +
        (q t * q' - Real.sqrt 2 * Real.log δ * q'))) t := by
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : Real.sqrt 2 ≠ 0 := h2pos.ne'
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have harg_neg : -(β / δ) * Real.exp (Real.sqrt 2 * q t) < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr (div_pos hβ hδ)) (Real.exp_pos _)
  have hinner : HasDerivAt (fun s ↦ -(β / δ) * Real.exp (Real.sqrt 2 * q s))
      (-(β / δ) * (Real.exp (Real.sqrt 2 * q t) * (Real.sqrt 2 * q'))) t :=
    (hq.const_mul (Real.sqrt 2)).exp.const_mul (-(β / δ))
  have hcomp : HasDerivAt (fun s ↦ realDilog (-(β / δ) * Real.exp (Real.sqrt 2 * q s)))
      (-Real.log (1 - -(β / δ) * Real.exp (Real.sqrt 2 * q t)) /
          (-(β / δ) * Real.exp (Real.sqrt 2 * q t)) *
        (-(β / δ) * (Real.exp (Real.sqrt 2 * q t) * (Real.sqrt 2 * q')))) t :=
    HasDerivAt.comp t (hasDerivAt_realDilog_of_neg harg_neg) hinner
  convert hcomp using 1
  have hfac : δ * Real.exp (-q t / Real.sqrt 2) + β * Real.exp (q t / Real.sqrt 2) =
      (δ * Real.exp (-q t / Real.sqrt 2)) *
        (1 - -(β / δ) * Real.exp (Real.sqrt 2 * q t)) := by
    have hδ0 : δ ≠ 0 := hδ.ne'
    have hexp_prod : Real.exp (-q t / Real.sqrt 2) * Real.exp (Real.sqrt 2 * q t) =
        Real.exp (q t / Real.sqrt 2) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      rw [h2sq]
      linarith
    calc
      δ * Real.exp (-q t / Real.sqrt 2) + β * Real.exp (q t / Real.sqrt 2)
        = δ * Real.exp (-q t / Real.sqrt 2) +
            β * (Real.exp (-q t / Real.sqrt 2) * Real.exp (Real.sqrt 2 * q t)) := by
          rw [hexp_prod]
      _ = δ * Real.exp (-q t / Real.sqrt 2) *
            (1 - -(β / δ) * Real.exp (Real.sqrt 2 * q t)) := by
          field_simp
          ring
  have h1pos : 0 < 1 - -(β / δ) * Real.exp (Real.sqrt 2 * q t) := by linarith
  rw [hfac, Real.log_mul (mul_pos hδ (Real.exp_pos _)).ne' h1pos.ne',
    Real.log_mul hδ.ne' (Real.exp_ne_zero _), Real.log_exp]
  have harg0 : -(β / δ) * Real.exp (Real.sqrt 2 * q t) ≠ 0 := harg_neg.ne
  field_simp
  ring

/-- Total-time-derivative gauge function `h(q, t)` (Eq. 41):
`h(q, t) = \mathrm{Li}_2(-(\beta/\delta)e^{\sqrt{2}q}) + q^2/2 - \sqrt{2}\ln(e\delta) q -
(\alpha + \gamma)t`. -/
@[expose] def lvRotatedGaugeFn (α β γ δ : ℝ) (z : ℝ × ℝ) : ℝ :=
  realDilog (-(β / δ) * Real.exp (Real.sqrt 2 * z.1)) + z.1 ^ 2 / 2 -
    Real.sqrt 2 * Real.log (Real.exp 1 * δ) * z.1 - (α + γ) * z.2

theorem lvRotatedGaugeFn_apply (α β γ δ q t : ℝ) :
    lvRotatedGaugeFn α β γ δ (q, t) =
      realDilog (-(β / δ) * Real.exp (Real.sqrt 2 * q)) + q ^ 2 / 2 -
        Real.sqrt 2 * Real.log (Real.exp 1 * δ) * q - (α + γ) * t :=
  rfl

/-- Total time derivative `\frac{d}{dt} h(q, t)` (Eq. 41):
`\frac{d}{dt} h(q, t) = -\sqrt{2}\dot{q}\ln(\delta e^{-q/\sqrt{2}} + \beta e^{q/\sqrt{2}}) -
(\sqrt{2}\dot{q} + \alpha + \gamma)`. -/
theorem totalTimeDeriv_lvRotatedGaugeFn {α β γ δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (v q t : ℝ) :
    TauCeti.totalTimeDeriv (lvRotatedGaugeFn α β γ δ) v q t =
      -Real.sqrt 2 * v *
          Real.log (δ * Real.exp (-q / Real.sqrt 2) + β * Real.exp (q / Real.sqrt 2)) -
        (Real.sqrt 2 * v + α + γ) := by
  rw [TauCeti.totalTimeDeriv_def, partialFst_def, partialSnd_def]
  have hd1 := hasDerivAt_dilog_lv_term hβ hδ (hasDerivAt_id q)
  have hq_deriv : HasDerivAt
      (fun x : ℝ ↦ realDilog (-(β / δ) * Real.exp (Real.sqrt 2 * x)) + x ^ 2 / 2 -
        Real.sqrt 2 * Real.log (Real.exp 1 * δ) * x - (α + γ) * t)
      (-(Real.sqrt 2 * 1 *
          Real.log (δ * Real.exp (-q / Real.sqrt 2) + β * Real.exp (q / Real.sqrt 2)) +
        (q * 1 - Real.sqrt 2 * Real.log δ * 1)) +
        2 * q ^ 1 * 1 / 2 - Real.sqrt 2 * Real.log (Real.exp 1 * δ) * 1 - 0) q :=
    (((hd1.fun_add (((hasDerivAt_id q).pow 2).div_const 2)).fun_sub
      ((hasDerivAt_id q).const_mul (Real.sqrt 2 * Real.log (Real.exp 1 * δ)))).fun_sub
      (hasDerivAt_const q ((α + γ) * t)))
  have ht_deriv : HasDerivAt
      (fun s : ℝ ↦ realDilog (-(β / δ) * Real.exp (Real.sqrt 2 * q)) + q ^ 2 / 2 -
        Real.sqrt 2 * Real.log (Real.exp 1 * δ) * q - (α + γ) * s)
      (0 - (α + γ) * 1) t :=
    (hasDerivAt_const t _).fun_sub ((hasDerivAt_id t).const_mul (α + γ))
  change deriv (fun x : ℝ ↦ realDilog (-(β / δ) * Real.exp (Real.sqrt 2 * x)) + x ^ 2 / 2 -
      Real.sqrt 2 * Real.log (Real.exp 1 * δ) * x - (α + γ) * t) q * v +
    deriv (fun s : ℝ ↦ realDilog (-(β / δ) * Real.exp (Real.sqrt 2 * q)) + q ^ 2 / 2 -
      Real.sqrt 2 * Real.log (Real.exp 1 * δ) * q - (α + γ) * s) t = _
  rw [hq_deriv.deriv, ht_deriv.deriv,
    Real.log_mul (Real.exp_ne_zero 1) hδ.ne', Real.log_exp]
  ring

/-- Repaired reduced kinetic-minus-potential Lagrangian in rotated coordinates (Eq. 42):
`L_{\mathrm{LV}}'''(q, \dot{q}) = (\sqrt{2}\dot{q} + \alpha + \gamma)\ln(\sqrt{2}\dot{q} +
\alpha + \gamma) - (\gamma + \alpha)\ln(\delta e^{-q/\sqrt{2}} + \beta e^{q/\sqrt{2}}) -
q(\gamma - \alpha)/\sqrt{2}`. -/
@[expose] def lvRotatedLagrangianReduced (α β γ δ : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  (Real.sqrt 2 * z.1 + α + γ) * Real.log (Real.sqrt 2 * z.1 + α + γ) -
    (γ + α) * Real.log (δ * Real.exp (-z.2.1 / Real.sqrt 2) + β * Real.exp (z.2.1 / Real.sqrt 2)) -
    z.2.1 * ((γ - α) / Real.sqrt 2)

theorem lvRotatedLagrangianReduced_apply (α β γ δ v q t : ℝ) :
    lvRotatedLagrangianReduced α β γ δ (v, q, t) =
      (Real.sqrt 2 * v + α + γ) * Real.log (Real.sqrt 2 * v + α + γ) -
        (γ + α) * Real.log (δ * Real.exp (-q / Real.sqrt 2) + β * Real.exp (q / Real.sqrt 2)) -
        q * ((γ - α) / Real.sqrt 2) :=
  rfl

/-- `L_{\mathrm{LV}}''' = L_{\mathrm{LV}}'' - \frac{d}{dt} h(q, t)` on
`\sqrt{2}\dot{q} + \alpha + \gamma > 0` (`\beta, \delta > 0`). -/
theorem lvRotatedLagrangianReduced_eq_sub_totalTimeDeriv {α β γ δ v q t : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hv : 0 < Real.sqrt 2 * v + α + γ) :
    lvRotatedLagrangianReduced α β γ δ (v, q, t) =
      lvRotatedLagrangian α β γ δ (v, q, t) -
        TauCeti.totalTimeDeriv (lvRotatedGaugeFn α β γ δ) v q t := by
  have hden := rotDilogDenom_pos hβ hδ q
  dsimp only [rotDilogDenom] at hden
  rw [lvRotatedLagrangianReduced_apply, lvRotatedLagrangian_apply,
    totalTimeDeriv_lvRotatedGaugeFn hβ hδ, Real.log_div hv.ne' hden.ne']
  ring

/-- `L_{\mathrm{LV}}'''` and `L_{\mathrm{LV}}''` share the exact same Euler-Lagrange equation
(Eq. 39) on `\sqrt{2}\dot{q}(t) + \alpha + \gamma > 0`. -/
theorem eulerLagrange1D_lvRotatedLagrangianReduced_eq {α β γ δ : ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hv : 0 < Real.sqrt 2 * deriv q t + α + γ)
    (hdq : DifferentiableAt ℝ q t) (hcd : ContinuousAt (deriv q) t)
    (hdd : DifferentiableAt ℝ (deriv q) t) :
    TauCeti.eulerLagrange1D (lvRotatedLagrangianReduced α β γ δ) q t =
      TauCeti.eulerLagrange1D (lvRotatedLagrangian α β γ δ) q t := by
  have hD_pos := rotDilogDenom_pos hβ hδ
  rw [TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def]
  have hmom_fun : TauCeti.lagrangianMomentum (lvRotatedLagrangianReduced α β γ δ) q =
      fun s ↦ TauCeti.lagrangianVelDeriv (lvRotatedLagrangianReduced α β γ δ)
        (deriv q s) (q s) s := by
    ext s
    exact TauCeti.lagrangianMomentum_def (lvRotatedLagrangianReduced α β γ δ) q s
  rw [hmom_fun]
  have hev : (fun s ↦ TauCeti.lagrangianVelDeriv (lvRotatedLagrangianReduced α β γ δ)
      (deriv q s) (q s) s) =ᶠ[nhds t]
      (fun s ↦ Real.sqrt 2 * (Real.log (Real.sqrt 2 * deriv q s + α + γ) + 1)) := by
    have hopen : IsOpen {w : ℝ | 0 < Real.sqrt 2 * w + α + γ} :=
      isOpen_lt continuous_const
        ((continuous_const.mul continuous_id).fun_add continuous_const |>.fun_add continuous_const)
    filter_upwards [hcd.eventually (hopen.mem_nhds hv)] with s hs
    rw [TauCeti.lagrangianVelDeriv_def]
    have hlin : HasDerivAt (fun w : ℝ ↦ Real.sqrt 2 * w + α + γ)
        (Real.sqrt 2 * 1 + 0 + 0) (deriv q s) :=
      (((hasDerivAt_id (deriv q s)).const_mul (Real.sqrt 2)).fun_add
        (hasDerivAt_const (deriv q s) α)).fun_add (hasDerivAt_const (deriv q s) γ)
    have hd : HasDerivAt
        (fun w : ℝ ↦ (Real.sqrt 2 * w + α + γ) * Real.log (Real.sqrt 2 * w + α + γ) -
          (γ + α) * Real.log (rotDilogDenom β δ (q s)) - q s * ((γ - α) / Real.sqrt 2))
        ((Real.sqrt 2 * 1 + 0 + 0) * Real.log (Real.sqrt 2 * deriv q s + α + γ) +
          (Real.sqrt 2 * deriv q s + α + γ) *
            ((Real.sqrt 2 * 1 + 0 + 0) / (Real.sqrt 2 * deriv q s + α + γ)) -
          0 - 0) (deriv q s) :=
      ((hlin.mul (hlin.log hs.ne')).fun_sub
        (hasDerivAt_const (deriv q s) ((γ + α) * Real.log (rotDilogDenom β δ (q s))))).fun_sub
        (hasDerivAt_const (deriv q s) (q s * ((γ - α) / Real.sqrt 2)))
    change deriv (fun w : ℝ ↦ (Real.sqrt 2 * w + α + γ) * Real.log (Real.sqrt 2 * w + α + γ) -
      (γ + α) * Real.log (rotDilogDenom β δ (q s)) - q s * ((γ - α) / Real.sqrt 2)) (deriv q s) = _
    rw [hd.deriv]
    have hs0 : Real.sqrt 2 * deriv q s + α + γ ≠ 0 := hs.ne'
    field_simp
    ring
  rw [hev.deriv_eq]
  have hlin_t : HasDerivAt (fun s ↦ Real.sqrt 2 * deriv q s + α + γ)
      (Real.sqrt 2 * deriv (deriv q) t) t := by
    have h1 := ((hdd.hasDerivAt.const_mul (Real.sqrt 2)).fun_add (hasDerivAt_const t α)).fun_add
      (hasDerivAt_const t γ)
    convert h1 using 1
    ring
  have hmom_deriv : HasDerivAt
      (fun s ↦ Real.sqrt 2 * (Real.log (Real.sqrt 2 * deriv q s + α + γ) + 1))
      (Real.sqrt 2 * ((Real.sqrt 2 * deriv (deriv q) t) /
        (Real.sqrt 2 * deriv q t + α + γ) + 0)) t :=
    ((hlin_t.log hv.ne').fun_add (hasDerivAt_const t 1)).const_mul (Real.sqrt 2)
  have hpos_deriv : HasDerivAt
      (fun x : ℝ ↦ (Real.sqrt 2 * deriv q t + α + γ) *
          Real.log (Real.sqrt 2 * deriv q t + α + γ) -
        (γ + α) * Real.log (rotDilogDenom β δ x) - x * ((γ - α) / Real.sqrt 2))
      (0 - (γ + α) * (rotDilogDenomDeriv β δ (q t) / rotDilogDenom β δ (q t)) -
        1 * ((γ - α) / Real.sqrt 2)) (q t) :=
    ((hasDerivAt_const (q t) _).fun_sub
      (((hasDerivAt_rotDilogDenom β δ (q t)).log (hD_pos (q t)).ne').const_mul (γ + α))).fun_sub
      ((hasDerivAt_id (q t)).mul_const ((γ - α) / Real.sqrt 2))
  rw [TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def]
  have hmom_fun2 : TauCeti.lagrangianMomentum (lvRotatedLagrangian α β γ δ) q =
      fun s ↦ TauCeti.lagrangianVelDeriv (lvRotatedLagrangian α β γ δ) (deriv q s) (q s) s := by
    ext s
    exact TauCeti.lagrangianMomentum_def (lvRotatedLagrangian α β γ δ) q s
  rw [hmom_fun2]
  have hev2 : (fun s ↦ TauCeti.lagrangianVelDeriv (lvRotatedLagrangian α β γ δ)
      (deriv q s) (q s) s) =ᶠ[nhds t]
      (fun s ↦ lvRotatedMomentumOfVel α β γ δ (q s) (deriv q s)) := by
    have hopen : IsOpen {w : ℝ | 0 < Real.sqrt 2 * w + α + γ} :=
      isOpen_lt continuous_const
        ((continuous_const.mul continuous_id).fun_add continuous_const |>.fun_add continuous_const)
    filter_upwards [hcd.eventually (hopen.mem_nhds hv)] with s hs
    exact lagrangianVelDeriv_lvRotatedLagrangian hβ hδ hs
  rw [hev2.deriv_eq]
  have hnum2 : HasDerivAt (fun s ↦ α + γ + Real.sqrt 2 * deriv q s)
      (Real.sqrt 2 * deriv (deriv q) t) t := by
    have h1 := (hasDerivAt_const t (α + γ)).fun_add (hdd.hasDerivAt.const_mul (Real.sqrt 2))
    convert h1 using 1
    ring
  have hden_comp : HasDerivAt (fun s ↦ rotDilogDenom β δ (q s))
      (rotDilogDenomDeriv β δ (q t) * deriv q t) t :=
    (hasDerivAt_rotDilogDenom β δ (q t)).comp t hdq.hasDerivAt
  have hv_pos : 0 < (α + γ + Real.sqrt 2 * deriv q t) / rotDilogDenom β δ (q t) :=
    div_pos (by linarith) (hD_pos (q t))
  have hmom_deriv2 : HasDerivAt (fun s ↦ lvRotatedMomentumOfVel α β γ δ (q s) (deriv q s))
      (Real.sqrt 2 *
        (((Real.sqrt 2 * deriv (deriv q) t) * rotDilogDenom β δ (q t) -
            (α + γ + Real.sqrt 2 * deriv q t) * (rotDilogDenomDeriv β δ (q t) * deriv q t)) /
          rotDilogDenom β δ (q t) ^ 2) /
          ((α + γ + Real.sqrt 2 * deriv q t) / rotDilogDenom β δ (q t))) t := by
    have h1 := ((hnum2.div hden_comp (hD_pos (q t)).ne').log hv_pos.ne').const_mul (Real.sqrt 2)
    dsimp only [Pi.div_apply] at h1
    convert h1 using 1
    · rfl
    · ring
  have hpos_deriv2 : HasDerivAt
      (fun x : ℝ ↦ (Real.sqrt 2 * deriv q t + α + γ) *
          (Real.log ((Real.sqrt 2 * deriv q t + α + γ) / rotDilogDenom β δ x) - 1) -
        x * ((γ - α) / Real.sqrt 2))
      ((Real.sqrt 2 * deriv q t + α + γ) *
          ((-(Real.sqrt 2 * deriv q t + α + γ) * rotDilogDenomDeriv β δ (q t) /
              rotDilogDenom β δ (q t) ^ 2) /
            ((Real.sqrt 2 * deriv q t + α + γ) / rotDilogDenom β δ (q t))) -
        1 * ((γ - α) / Real.sqrt 2)) (q t) := by
    have hq1 : HasDerivAt (fun x : ℝ ↦ (Real.sqrt 2 * deriv q t + α + γ) / rotDilogDenom β δ x)
        (-(Real.sqrt 2 * deriv q t + α + γ) * rotDilogDenomDeriv β δ (q t) /
          rotDilogDenom β δ (q t) ^ 2) (q t) := by
      have hinv := ((hasDerivAt_rotDilogDenom β δ (q t)).inv (hD_pos (q t)).ne').const_mul
        (Real.sqrt 2 * deriv q t + α + γ)
      change HasDerivAt
        (fun x : ℝ ↦ (Real.sqrt 2 * deriv q t + α + γ) * (rotDilogDenom β δ x)⁻¹) _ (q t)
      convert hinv using 1
      ring
    have hq2 := (hq1.log (div_pos hv (hD_pos (q t))).ne').fun_sub (hasDerivAt_const (q t) 1)
    have h1 := (hq2.const_mul (Real.sqrt 2 * deriv q t + α + γ)).fun_sub
      ((hasDerivAt_id (q t)).mul_const ((γ - α) / Real.sqrt 2))
    dsimp only [id_eq] at h1
    convert h1 using 1
    ring
  change deriv (fun s ↦ Real.sqrt 2 * (Real.log (Real.sqrt 2 * deriv q s + α + γ) + 1)) t -
    deriv (fun x : ℝ ↦ (Real.sqrt 2 * deriv q t + α + γ) *
        Real.log (Real.sqrt 2 * deriv q t + α + γ) -
      (γ + α) * Real.log (rotDilogDenom β δ x) - x * ((γ - α) / Real.sqrt 2)) (q t) =
    deriv (fun s ↦ lvRotatedMomentumOfVel α β γ δ (q s) (deriv q s)) t -
      deriv (fun x : ℝ ↦ (Real.sqrt 2 * deriv q t + α + γ) *
          (Real.log ((Real.sqrt 2 * deriv q t + α + γ) / rotDilogDenom β δ x) - 1) -
        x * ((γ - α) / Real.sqrt 2)) (q t)
  rw [hmom_deriv.deriv, hpos_deriv.deriv, hmom_deriv2.deriv, hpos_deriv2.deriv]
  have hD0 : rotDilogDenom β δ (q t) ≠ 0 := (hD_pos (q t)).ne'
  have hv0 : Real.sqrt 2 * deriv q t + α + γ ≠ 0 := hv.ne'
  have hv0' : α + γ + Real.sqrt 2 * deriv q t ≠ 0 := by linarith
  field_simp
  ring

/-- Counterexample showing that the un-repaired Eq. (42) in `main.tex` (with
`- q(\alpha - \gamma)/2` instead of `- q(\gamma - \alpha)/\sqrt{2}`) fails to recover the rotated
Euler-Lagrange equation (Eq. 39) whenever `\alpha \ne \gamma` (e.g., `\alpha = 1, \beta = 1,
\gamma = 2, \delta = 1` at `q(t) = 0`). -/
theorem erratum_eq38_sign_counterexample :
    ∃ (α β γ δ : ℝ) (q : ℝ → ℝ) (t : ℝ),
      0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧ 0 < Real.sqrt 2 * deriv q t + α + γ ∧
      let L_unrepaired : ℝ × ℝ × ℝ → ℝ := fun (v, x, _) ↦
        (Real.sqrt 2 * v + α + γ) * Real.log (Real.sqrt 2 * v + α + γ) -
          (γ + α) * Real.log (δ * Real.exp (-x / Real.sqrt 2) + β * Real.exp (x / Real.sqrt 2)) -
          x * ((α - γ) / 2)
      TauCeti.eulerLagrange1D L_unrepaired q t ≠
        TauCeti.eulerLagrange1D (lvRotatedLagrangian α β γ δ) q t := by
  refine ⟨1, 1, 2, 1, fun _ ↦ 0, 0,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · simp only [deriv_const', mul_zero, zero_add]
    norm_num
  · dsimp only
    rw [TauCeti.eulerLagrange1D_def, TauCeti.eulerLagrange1D_def]
    have hconst1 : TauCeti.lagrangianMomentum
        (fun z : ℝ × ℝ × ℝ ↦
          (Real.sqrt 2 * z.1 + 1 + 2) * Real.log (Real.sqrt 2 * z.1 + 1 + 2) -
            (2 + 1) * Real.log (1 * Real.exp (-z.2.1 / Real.sqrt 2) +
              1 * Real.exp (z.2.1 / Real.sqrt 2)) -
            z.2.1 * ((1 - 2) / 2)) (fun _ : ℝ ↦ (0 : ℝ)) =
        fun _ : ℝ ↦ TauCeti.lagrangianVelDeriv
          (fun z : ℝ × ℝ × ℝ ↦
            (Real.sqrt 2 * z.1 + 1 + 2) * Real.log (Real.sqrt 2 * z.1 + 1 + 2) -
              (2 + 1) * Real.log (1 * Real.exp (-z.2.1 / Real.sqrt 2) +
                1 * Real.exp (z.2.1 / Real.sqrt 2)) -
              z.2.1 * ((1 - 2) / 2)) 0 0 0 := by
      ext s
      simp [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
    have hconst2 : TauCeti.lagrangianMomentum (lvRotatedLagrangian 1 1 2 1)
        (fun _ : ℝ ↦ (0 : ℝ)) =
        fun _ : ℝ ↦ TauCeti.lagrangianVelDeriv (lvRotatedLagrangian 1 1 2 1) 0 0 0 := by
      ext s
      simp [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def,
        lvRotatedLagrangian_apply]
    rw [hconst1, hconst2, TauCeti.lagrangianPosDeriv_def, TauCeti.lagrangianPosDeriv_def]
    simp only [deriv_const', zero_sub]
    have hden0 : HasDerivAt (rotDilogDenom 1 1) 0 0 := by
      have hd := hasDerivAt_rotDilogDenom 1 1 0
      convert hd using 1
      dsimp only [rotDilogDenomDeriv]
      simp
    have hden0_val : rotDilogDenom 1 1 0 = 2 := by
      dsimp only [rotDilogDenom]
      simp
      norm_num
    have hp1 : HasDerivAt
        (fun x : ℝ ↦
          (Real.sqrt 2 * 0 + 1 + 2) * Real.log (Real.sqrt 2 * 0 + 1 + 2) -
            (2 + 1) * Real.log (rotDilogDenom 1 1 x) - x * ((1 - 2) / 2))
        (1 / 2) 0 := by
      have hlog := (hden0.log (by norm_num [hden0_val])).const_mul (2 + 1)
      have hc := hasDerivAt_const (0 : ℝ)
        ((Real.sqrt 2 * 0 + 1 + 2) * Real.log (Real.sqrt 2 * 0 + 1 + 2))
      have h1 := (hc.fun_sub hlog).fun_sub ((hasDerivAt_id (0 : ℝ)).mul_const ((1 - 2) / 2))
      dsimp only [id_eq] at h1
      convert h1 using 1
      rw [hden0_val]
      norm_num
    have hp2 : HasDerivAt
        (fun x : ℝ ↦
          (Real.sqrt 2 * 0 + 1 + 2) *
              (Real.log ((Real.sqrt 2 * 0 + 1 + 2) / rotDilogDenom 1 1 x) - 1) -
            x * ((2 - 1) / Real.sqrt 2))
        (-1 / Real.sqrt 2) 0 := by
      have hdiv : HasDerivAt
          (fun x : ℝ ↦ (Real.sqrt 2 * 0 + 1 + 2) * (rotDilogDenom 1 1 x)⁻¹) 0 0 := by
        have h1 := (hden0.inv (by norm_num [hden0_val])).const_mul (Real.sqrt 2 * 0 + 1 + 2)
        convert h1 using 1
        ring
      have hdiv' : HasDerivAt
          (fun x : ℝ ↦ (Real.sqrt 2 * 0 + 1 + 2) / rotDilogDenom 1 1 x) 0 0 := by
        simpa [div_eq_mul_inv] using hdiv
      have hlog := (hdiv'.log (by norm_num [hden0_val])).fun_sub (hasDerivAt_const (0 : ℝ) 1)
      have h1 := (hlog.const_mul (Real.sqrt 2 * 0 + 1 + 2)).fun_sub
        ((hasDerivAt_id (0 : ℝ)).mul_const ((2 - 1) / Real.sqrt 2))
      dsimp only [id_eq] at h1
      convert h1 using 1
      rw [hden0_val]
      ring
    change -(deriv (fun x : ℝ ↦
        (Real.sqrt 2 * 0 + 1 + 2) * Real.log (Real.sqrt 2 * 0 + 1 + 2) -
          (2 + 1) * Real.log (rotDilogDenom 1 1 x) - x * ((1 - 2) / 2)) 0) ≠
      -(deriv (fun x : ℝ ↦
        (Real.sqrt 2 * 0 + 1 + 2) *
            (Real.log ((Real.sqrt 2 * 0 + 1 + 2) / rotDilogDenom 1 1 x) - 1) -
          x * ((2 - 1) / Real.sqrt 2)) 0)
    rw [hp1.deriv, hp2.deriv]
    intro h
    rw [neg_div, neg_neg] at h
    have hpos : 0 < 1 / Real.sqrt 2 :=
      div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
    linarith

end

end Papers.arxiv_2609_14747
