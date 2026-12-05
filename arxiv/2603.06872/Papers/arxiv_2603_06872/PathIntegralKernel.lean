module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boumediene Hamzi, Houman Owhadi, Umesh Vaidya, "Kernel Methods for Some Transport Equations with
Application to Learning Kernels for the Approximation of Koopman Eigenfunctions: A Unified Approach
via Variational Methods, Green's Functions and the Method of Characteristics", arXiv:2603.06872
(2026-03-06, v1), https://arxiv.org/abs/2603.06872v1. Original paper copyright (c) 2026 Boumediene
Hamzi, Houman Owhadi, Umesh Vaidya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
proofs, and formalization notes translated into Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2603_06872.CharacteristicKernel

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Path-Integral Koopman Eigenfunctions and Exponential Truncation Convergence

Formalization under standard Lean axioms of the repaired forward (`0 < lam`) and backward
(`lam < 0`) Deka–Vaidya path-integral characteristic coordinates, finite-horizon truncations,
exact telescoping orbit formulas, uniform exponential truncation convergence, and global Koopman
generator and transport PDE theorems from Section 4.4 of `arXiv:2603.06872v1` (all declarations in
`namespace Papers.arxiv_2603_06872`).

## Main declarations

* `integral_exp_neg_mul_fnl_eq_sub`: telescoping path-integral identity along trajectories of
  `F = E_lin + fnl` with `w ∘ E_lin = lam • w`.
* `unstableTruncCharCoord`, `unstableTruncCharCoord_eq_exp_mul`,
  `hasDerivAt_unstableTruncCharCoord_orbit`, `unstableTruncCharCoord_koopman_residual`,
  `unstableTruncCharCoord_fderiv_pde`, `unstableCharCoord`, `integrableOn_unstableCharCoord`,
  `continuousOn_unstableCharCoord`, `unstableCharKernel_properties`,
  `abs_unstableTruncCharCoord_sub_le`, `tendstoUniformlyOn_unstableTruncCharCoord`,
  `tendstoUniformlyOn_unstableTruncResidual`, `unstableCharCoord_koopman_orbit`,
  `isKoopmanGenEigenfunction_unstableCharCoord`, `unstableCharCoord_koopman_pde`: forward-time
  path-integral coordinates (`0 < lam`), uniform truncation bounds, and Koopman PDE theorems.
* `stableTruncCharCoord`, `stableTruncCharCoord_eq_exp_mul`,
  `hasDerivAt_stableTruncCharCoord_orbit`, `stableTruncCharCoord_koopman_residual`,
  `stableTruncCharCoord_fderiv_pde`, `stableCharCoord`, `stableCharCoord_eq_Iic`,
  `integrableOn_stableCharCoord_Iic`, `continuousOn_stableCharCoord`,
  `stableCharKernel_properties`, `abs_stableTruncCharCoord_sub_le`,
  `tendstoUniformlyOn_stableTruncCharCoord`, `tendstoUniformlyOn_stableTruncResidual`,
  `stableCharCoord_koopman_backward_orbit`, `stableCharCoord_koopman_orbit`,
  `isKoopmanGenEigenfunction_stableCharCoord`, `stableCharCoord_koopman_pde`: backward-time
  path-integral coordinates (`lam < 0`), `s = -t` change of variables, and Koopman PDE theorems.

## Source correspondence

* `main_koopman.tex` (`arXiv:2603.06872v1`, lines 1275–1562):
  - Deka–Vaidya path-integral coordinates and truncations (lines 1293, 1312, 1322):
    `integral_exp_neg_mul_fnl_eq_sub`, `unstableCharCoord`, `unstableTruncCharCoord`,
    `stableTruncCharCoord`.
  - Repaired unstable-mode theorems for `\label{thm:char-kernel}` (lines 1337–1435) and
    `\label{thm:truncated-characteristic-kernel}` (lines 1442–1547):
    `continuousOn_unstableCharCoord`, `unstableCharKernel_properties`,
    `unstableCharCoord_koopman_orbit`, `isKoopmanGenEigenfunction_unstableCharCoord`,
    `unstableCharCoord_koopman_pde`, `abs_unstableTruncCharCoord_sub_le`,
    `tendstoUniformlyOn_unstableTruncCharCoord`, `tendstoUniformlyOn_unstableTruncResidual`,
    `unstableTruncCharCoord_koopman_residual`, `unstableTruncCharCoord_fderiv_pde`.
  - Stable-mode path-integral remark (lines 1549–1561): `stableCharCoord`, `stableCharCoord_eq_Iic`,
    `continuousOn_stableCharCoord`, `stableCharKernel_properties`,
    `abs_stableTruncCharCoord_sub_le`, `tendstoUniformlyOn_stableTruncCharCoord`,
    `tendstoUniformlyOn_stableTruncResidual`, `stableTruncCharCoord_koopman_residual`,
    `stableTruncCharCoord_fderiv_pde`, `stableCharCoord_koopman_backward_orbit`,
    `stableCharCoord_koopman_orbit`, `isKoopmanGenEigenfunction_stableCharCoord`,
    `stableCharCoord_koopman_pde`.

## Formalization Notes

* `main_koopman.tex`, `\label{thm:char-kernel}` (lines 1341 & 1349,
  `arXiv:2603.06872v1`) and `\label{thm:truncated-characteristic-kernel}` (lines 1446 & 1454–1456,
  `arXiv:2603.06872v1`): for `0 < lam`, the forward path integrals `unstableCharCoord` and
  `unstableTruncCharCoord` (matching lines 1293 and 1312) satisfy the exact Koopman PDE and the
  exponentially small residual equation (`unstableCharCoord_koopman_pde`,
  `unstableTruncCharCoord_koopman_residual`), repairing the backward Laplace integrals in
  `CharacteristicKernel`.
* `main_koopman.tex`, Remark on stable modes (lines 1552 vs 1558,
  `arXiv:2603.06872v1`): substituting `s = -t` transforms `-∫_0^∞ e^{lam_s * t} w(f_nl(φ_{-t}(x)))`
  (line 1558) into `-∫_{-∞}^0 e^{-lam_s * s} w(f_nl(φ_s(x))) ds` (`stableCharCoord_eq_Iic`), rather
  than `+∫_{-∞}^0` (line 1552).
-/

public section
noncomputable section

namespace Papers.arxiv_2603_06872

open Dynamics.Semigroup Filter MeasureTheory RKHS Set Topology
open scoped Interval

private lemma hasDerivAt_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {f' g' : F} {x : ℝ} (hf : HasDerivAt f f' x)
    (hfg : ∀ t, f t = g t) (hd : f' = g') : HasDerivAt g g' x := by
  rw [← hd]; exact hf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ (hfg t).symm)

private lemma setIntegral_Ioi_add_right (g : ℝ → ℝ) (t : ℝ) :
    (∫ s in Ioi (0 : ℝ), g (s + t)) = ∫ u in Ioi t, g u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_sub_right_eq_self _ t,
    ← integral_indicator measurableSet_Ioi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
    simp only [indicator_apply, mem_Ioi, sub_pos, sub_add_cancel])

private lemma setIntegral_Iic_add_right (g : ℝ → ℝ) (t : ℝ) :
    (∫ s in Iic (0 : ℝ), g (s + t)) = ∫ u in Iic t, g u := by
  rw [← integral_indicator measurableSet_Iic, ← integral_sub_right_eq_self _ t,
    ← integral_indicator measurableSet_Iic]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
    simp only [indicator_apply, mem_Iic, sub_nonpos, sub_add_cancel])

private lemma setIntegral_Ioi_neg (g : ℝ → ℝ) :
    (∫ t in Ioi (0 : ℝ), g (-t)) = ∫ s in Iic (0 : ℝ), g s := by
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Ioi,
    ← integral_neg_eq_self, ← integral_indicator measurableSet_Iio]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
    simp only [indicator_apply, mem_Ioi, mem_Iio, neg_pos, neg_neg])

private lemma hasDerivAt_exp_mul_const (lam c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (lam * t) * c) (lam * c) 0 :=
  hasDerivAt_congr (((Real.hasDerivAt_exp (lam * (0 : ℝ))).comp (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).const_mul lam)).mul_const c) (fun _ ↦ rfl) (by simp)

/-! ### 1. Fundamental Telescoping Identity and Unstable Forward Path Integrals (`0 < lam`) -/

section RepairedPathIntegrals
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_exp_neg_mul_apply {F : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] ℝ}
    {fnl : E → E} {φ : ℝ → E → E} {lam : ℝ} {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y)
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Real.exp (-lam * r) * w (φ r x))
      (Real.exp (-lam * s) * w (fnl (φ s x))) s := by
  have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-lam * r)) (-lam * Real.exp (-lam * s)) s :=
    hasDerivAt_congr ((Real.hasDerivAt_exp (-lam * s)).comp s ((hasDerivAt_id s).const_mul (-lam)))
      (fun _ ↦ rfl) (by simp [mul_comm])
  have hwφ : HasDerivAt (fun r : ℝ ↦ w (φ r x)) (w (F (φ s x))) s :=
    hasDerivAt_congr (w.hasFDerivAt.comp_hasDerivAt s (hφ_ode s)) (fun _ ↦ rfl) rfl
  have hwE : w (E_lin (φ s x)) = lam * w (φ s x) := by
    simpa [smul_eq_mul] using DFunLike.congr_fun hw (φ s x)
  exact hasDerivAt_congr (hexp.mul hwφ) (fun _ ↦ rfl) (by rw [hfnl (φ s x), map_sub, hwE]; ring)

/-- Fundamental path-integral identity along any trajectory solving `γ' = F ∘ γ` with
`w ∘ E_lin = lam • w` and `fnl = F - E_lin`. -/
theorem integral_exp_neg_mul_fnl_eq_sub {F : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] ℝ}
    {fnl : E → E} {φ : ℝ → E → E} {lam : ℝ} {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y)
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t) {a b : ℝ}
    (hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-lam * s) * w (fnl (φ s x))) volume a b) :
    ∫ s in a..b, Real.exp (-lam * s) * w (fnl (φ s x)) =
      Real.exp (-lam * b) * w (φ b x) - Real.exp (-lam * a) * w (φ a x) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_exp_neg_mul_apply hw hfnl hφ_ode s) hint

/-- Forward-time truncated path-integral coordinate for an unstable mode (`0 < lam`):
`unstableTruncCharCoord w fnl φ lam T x = w x + ∫ s in 0..T, exp (-lam * s) * w (fnl (φ s x))`. -/
def unstableTruncCharCoord (w : E →L[ℝ] ℝ) (fnl : E → E) (φ : ℝ → E → E) (lam T : ℝ) (x : E) : ℝ :=
  w x + ∫ s in (0 : ℝ)..T, Real.exp (-lam * s) * w (fnl (φ s x))

/-- Unfolding formula for `unstableTruncCharCoord`. -/
theorem unstableTruncCharCoord_def (w : E →L[ℝ] ℝ) (fnl : E → E) (φ : ℝ → E → E) (lam T : ℝ)
    (x : E) : unstableTruncCharCoord w fnl φ lam T x =
      w x + ∫ s in (0 : ℝ)..T, Real.exp (-lam * s) * w (fnl (φ s x)) := by rfl

@[simp, grind =]
theorem unstableTruncCharCoord_apply (w : E →L[ℝ] ℝ) (fnl : E → E) (φ : ℝ → E → E) (lam T : ℝ)
    (x : E) : unstableTruncCharCoord w fnl φ lam T x =
      w x + ∫ s in (0 : ℝ)..T, Real.exp (-lam * s) * w (fnl (φ s x)) := by rfl

/-- Exact telescoping evaluation
`unstableTruncCharCoord w fnl φ lam T x = exp (-lam * T) * w (φ T x)`. -/
theorem unstableTruncCharCoord_eq_exp_mul {F : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] ℝ}
    {fnl : E → E} {φ : ℝ → E → E} {lam T : ℝ} {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hcont : Continuous (fun s : ℝ ↦ w (fnl (φ s x)))) :
    unstableTruncCharCoord w fnl φ lam T x = Real.exp (-lam * T) * w (φ T x) := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-lam * s) * w (fnl (φ s x))) volume 0 T :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcont).intervalIntegrable
      0 T
  rw [unstableTruncCharCoord_def, integral_exp_neg_mul_fnl_eq_sub hw hfnl hφ_ode hint,
    mul_zero, Real.exp_zero, one_mul, hφ0]; ring

/-- Exact orbit derivative of `unstableTruncCharCoord` at `t = 0`. -/
theorem hasDerivAt_unstableTruncCharCoord_orbit {F : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] ℝ}
    {fnl : E → E} {φ : ℝ → E → E} {lam T : ℝ} {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_add : ∀ s t : ℝ, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hcont : Continuous (fun s : ℝ ↦ w (fnl (φ s x)))) :
    HasDerivAt (fun t : ℝ ↦ unstableTruncCharCoord w fnl φ lam T (φ t x))
      (lam * unstableTruncCharCoord w fnl φ lam T x + Real.exp (-lam * T) * w (fnl (φ T x))) 0 := by
  have horb (t : ℝ) : unstableTruncCharCoord w fnl φ lam T (φ t x) =
      Real.exp (-lam * T) * w (φ (T + t) x) := by
    have h0' : φ 0 (φ t x) = φ t x := by rw [← hφ_add 0 t, zero_add]
    have hode' (u : ℝ) : HasDerivAt (fun r : ℝ ↦ φ r (φ t x)) (F (φ u (φ t x))) u :=
      hasDerivAt_congr (HasDerivAt.scomp (g₁ := fun r : ℝ ↦ φ r x) u (hφ_ode (u + t))
        ((hasDerivAt_id u).add_const t)) (fun r ↦ hφ_add r t) (by rw [one_smul, hφ_add u t])
    have hcont' : Continuous (fun s : ℝ ↦ w (fnl (φ s (φ t x)))) :=
      (hcont.comp (continuous_id.add continuous_const)).congr fun s ↦
        congrArg (w ∘ fnl) (hφ_add s t)
    rw [unstableTruncCharCoord_eq_exp_mul hw hfnl h0' hode' hcont', ← hφ_add T t]
  have hshift : HasDerivAt (fun t : ℝ ↦ φ (T + t) x) (F (φ T x)) 0 :=
    hasDerivAt_congr (HasDerivAt.scomp (g₁ := fun r : ℝ ↦ φ r x) (0 : ℝ) (hφ_ode (T + 0))
      ((hasDerivAt_const (0 : ℝ) T).add (hasDerivAt_id (0 : ℝ))))
      (fun _ ↦ rfl) (by rw [zero_add, one_smul, add_zero])
  have hwE : w (E_lin (φ T x)) = lam * w (φ T x) := by
    simpa [smul_eq_mul] using DFunLike.congr_fun hw (φ T x)
  refine hasDerivAt_congr ((w.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hshift).const_mul
    (Real.exp (-lam * T))) (fun t ↦ (horb t).symm) ?_
  rw [unstableTruncCharCoord_eq_exp_mul hw hfnl hφ0 hφ_ode hcont,
    show F (φ T x) = E_lin (φ T x) + fnl (φ T x) by rw [hfnl]; abel, map_add, hwE]; ring

/-- Exact truncated Koopman residual equation along `F` for `unstableTruncCharCoord`. -/
theorem unstableTruncCharCoord_koopman_residual {F : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] ℝ}
    {fnl : E → E} {φ : ℝ → E → E} {lam T : ℝ} {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_add : ∀ s t : ℝ, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hcont : Continuous (fun s : ℝ ↦ w (fnl (φ s x)))) :
    deriv (fun t : ℝ ↦ unstableTruncCharCoord w fnl φ lam T (φ t x)) 0 =
      lam * unstableTruncCharCoord w fnl φ lam T x + Real.exp (-lam * T) * w (fnl (φ T x)) :=
  (hasDerivAt_unstableTruncCharCoord_orbit hw hfnl hφ0 hφ_add hφ_ode hcont).deriv

/-- Fréchet-derivative form of the truncated Koopman PDE for `unstableTruncCharCoord`. -/
theorem unstableTruncCharCoord_fderiv_pde {F : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] ℝ}
    {fnl : E → E} {φ : ℝ → E → E} {lam T : ℝ} {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_add : ∀ s t : ℝ, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hcont : Continuous (fun s : ℝ ↦ w (fnl (φ s x))))
    (hdiff : DifferentiableAt ℝ (unstableTruncCharCoord w fnl φ lam T) x) :
    fderiv ℝ (unstableTruncCharCoord w fnl φ lam T) x (F x) =
      lam * unstableTruncCharCoord w fnl φ lam T x + Real.exp (-lam * T) * w (fnl (φ T x)) := by
  have hfd : HasFDerivAt (unstableTruncCharCoord w fnl φ lam T)
      (fderiv ℝ (unstableTruncCharCoord w fnl φ lam T) x) (φ 0 x) := by
    rw [hφ0]; exact hdiff.hasFDerivAt
  have hode0 : HasDerivAt (fun r : ℝ ↦ φ r x) (F x) 0 :=
    hasDerivAt_congr (hφ_ode 0) (fun _ ↦ rfl) (by rw [hφ0])
  have hL : HasDerivAt (fun t : ℝ ↦ unstableTruncCharCoord w fnl φ lam T (φ t x))
      (fderiv ℝ (unstableTruncCharCoord w fnl φ lam T) x (F x)) 0 :=
    hasDerivAt_congr (hfd.comp_hasDerivAt 0 hode0) (fun _ ↦ rfl) rfl
  exact hL.deriv.symm.trans
    (unstableTruncCharCoord_koopman_residual hw hfnl hφ0 hφ_add hφ_ode hcont)

/-- Infinite-horizon forward path-integral coordinate for an unstable mode (`0 < lam`):
`unstableCharCoord w fnl φ lam x = w x + ∫ s in Ioi 0, exp (-lam * s) * w (fnl (φ s x))`. -/
def unstableCharCoord (w : E →L[ℝ] ℝ) (fnl : E → E) (φ : ℝ → E → E) (lam : ℝ) (x : E) : ℝ :=
  w x + ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * w (fnl (φ s x))
/-- Unfolding formula for `unstableCharCoord`. -/
theorem unstableCharCoord_def (w : E →L[ℝ] ℝ) (fnl : E → E) (φ : ℝ → E → E) (lam : ℝ) (x : E) :
    unstableCharCoord w fnl φ lam x =
      w x + ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * w (fnl (φ s x)) := by rfl
@[simp, grind =]
theorem unstableCharCoord_apply (w : E →L[ℝ] ℝ) (fnl : E → E) (φ : ℝ → E → E) (lam : ℝ) (x : E) :
    unstableCharCoord w fnl φ lam x =
      w x + ∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * w (fnl (φ s x)) := by rfl

private lemma unstableCharCoord_eq_paperCharCoord (w : E →L[ℝ] ℝ) (fnl : E → E) (φ : ℝ → E → E)
    (lam : ℝ) (x : E) :
    unstableCharCoord w fnl φ lam x = paperCharCoord w fnl (fun s y ↦ φ (-s) y) lam x := by
  rw [unstableCharCoord_def, paperCharCoord_apply,
    ← setIntegral_Ioi_neg (fun s : ℝ ↦ Real.exp (lam * s) * w (fnl (φ (-s) x)))]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [mul_neg, neg_mul, neg_neg]

private lemma unstableTruncCharCoord_eq_paperTruncCharCoord {T : ℝ} (hT : 0 ≤ T) (w : E →L[ℝ] ℝ)
    (fnl : E → E) (φ : ℝ → E → E) (lam : ℝ) (x : E) :
    unstableTruncCharCoord w fnl φ lam T x =
      paperTruncCharCoord w fnl (fun s y ↦ φ (-s) y) lam T x := by
  rw [unstableTruncCharCoord_def, paperTruncCharCoord_apply, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_nonpos.mpr hT)]
  congr 1
  have hcomp := intervalIntegral.integral_comp_neg
    (fun u : ℝ ↦ Real.exp (lam * u) * w (fnl (φ (-u) x))) (a := 0) (b := T)
  rw [neg_zero] at hcomp; rw [← hcomp]
  exact intervalIntegral.integral_congr fun _ _ ↦ by rw [mul_neg, neg_mul, neg_neg]

/-- Integrability on `(0, ∞)` of `s ↦ exp (-lam * s) * w (fnl (φ s x))` when `0 < lam` and
`w (fnl (φ · x))` is continuous and bounded on `[0, ∞)`. -/
theorem integrableOn_unstableCharCoord {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E} {lam M : ℝ}
    {x : E} (hlam : 0 < lam) (hcont : ContinuousOn (fun s : ℝ ↦ w (fnl (φ s x))) (Ici (0 : ℝ)))
    (hbound : ∀ s ≥ (0 : ℝ), |w (fnl (φ s x))| ≤ M) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s) * w (fnl (φ s x))) (Ioi (0 : ℝ)) := by
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ Real.exp (-lam * s) * w (fnl (φ s x)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hcont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  refine ((exp_neg_integrableOn_Ioi 0 hlam).const_mul M).mono' hmeas
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hbound s (le_of_lt hs)) (Real.exp_pos _).le

/-- Continuity of `unstableCharCoord` on `Ω` when `0 < lam` and `(s, x) ↦ w (fnl (φ s x))` is
continuous and uniformly bounded on `[0, ∞) × Ω`. -/
theorem continuousOn_unstableCharCoord {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E} {lam M : ℝ}
    {Ω : Set E} (hlam : 0 < lam)
    (hcont : ContinuousOn (fun p : ℝ × E ↦ w (fnl (φ p.1 p.2))) (Ici (0 : ℝ) ×ˢ Ω))
    (hbound : ∀ x ∈ Ω, ∀ s ≥ (0 : ℝ), |w (fnl (φ s x))| ≤ M) :
    ContinuousOn (unstableCharCoord w fnl φ lam) Ω := by
  rw [show unstableCharCoord w fnl φ lam = paperCharCoord w fnl (fun s y ↦ φ (-s) y) lam from
    funext (unstableCharCoord_eq_paperCharCoord w fnl φ lam)]
  exact continuousOn_paperCharCoord hlam
    (hcont.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn
      fun p hp ↦ ⟨neg_nonneg.mpr hp.1, hp.2⟩)
    fun x hx s hs ↦ hbound x hx (-s) (neg_nonneg.mpr hs)

/-- Symmetry, joint continuity, and positive semidefiniteness on `Ω` of `rankOneKernel` built from
`unstableCharCoord`. -/
theorem unstableCharKernel_properties {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E} {lam M : ℝ}
    {Ω : Set E} (hlam : 0 < lam) (hfnl : Continuous fnl) (hφ : Continuous (Function.uncurry φ))
    (hbound : ∀ x ∈ Ω, ∀ s ≥ (0 : ℝ), |w (fnl (φ s x))| ≤ M) :
    let ξ : Ω → ℝ := fun x ↦ unstableCharCoord w fnl φ lam x.1
    (∀ x y : Ω, rankOneKernel ξ x y = rankOneKernel ξ y x) ∧
      Continuous (Function.uncurry (rankOneKernel ξ)) ∧ Matrix.PosSemidef (rankOneKernel ξ) := by
  intro ξ
  have hξ : Continuous ξ := continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_unstableCharCoord hlam (w.continuous.comp (hfnl.comp hφ)).continuousOn hbound)
  exact ⟨rankOneKernel_symm ξ, continuous_rankOneKernel hξ, posSemidef_rankOneKernel ξ⟩

/-- Exponential truncation error bound for `unstableTruncCharCoord` (`0 < lam`, `0 ≤ T`):
`|unstableTruncCharCoord ... T x - unstableCharCoord ... x| ≤ (M / lam) * exp (-lam * T)`. -/
theorem abs_unstableTruncCharCoord_sub_le {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E}
    {lam T M : ℝ} {x : E} (hlam : 0 < lam) (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun s : ℝ ↦ w (fnl (φ s x))) (Ici (0 : ℝ)))
    (hbound : ∀ s ≥ (0 : ℝ), |w (fnl (φ s x))| ≤ M) :
    |unstableTruncCharCoord w fnl φ lam T x - unstableCharCoord w fnl φ lam x| ≤
      (M / lam) * Real.exp (-lam * T) := by
  rw [unstableTruncCharCoord_eq_paperTruncCharCoord hT, unstableCharCoord_eq_paperCharCoord]
  exact abs_paperTruncCharCoord_sub_le hlam hT
    (hcont.comp continuous_neg.continuousOn fun s hs ↦ neg_nonneg.mpr hs)
    fun s hs ↦ hbound (-s) (neg_nonneg.mpr hs)

/-- Uniform convergence on `Ω` of `unstableTruncCharCoord w fnl φ lam T` to `unstableCharCoord` as
`T → ∞`. -/
theorem tendstoUniformlyOn_unstableTruncCharCoord {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E}
    {lam M : ℝ} {Ω : Set E} (hlam : 0 < lam)
    (hcont : ∀ x ∈ Ω, ContinuousOn (fun s : ℝ ↦ w (fnl (φ s x))) (Ici (0 : ℝ)))
    (hbound : ∀ x ∈ Ω, ∀ s ≥ (0 : ℝ), |w (fnl (φ s x))| ≤ M) :
    TendstoUniformlyOn (fun T x ↦ unstableTruncCharCoord w fnl φ lam T x)
      (unstableCharCoord w fnl φ lam) atTop Ω := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have htend : Tendsto (fun T : ℝ ↦ (max M 0 / lam) * Real.exp (-lam * T)) atTop (𝓝 0) := by
    have hcomp := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))).const_mul (max M 0 / lam)
    rw [mul_zero] at hcomp; exact hcomp.congr fun _ ↦ rfl
  filter_upwards [eventually_ge_atTop (0 : ℝ), htend.eventually (gt_mem_nhds hε)] with T hT hTε x hx
  rw [Real.dist_eq, abs_sub_comm]
  exact (abs_unstableTruncCharCoord_sub_le hlam hT (hcont x hx) fun s hs ↦
    (hbound x hx s hs).trans (le_max_left M 0)).trans_lt hTε

/-- Uniform convergence to `0` on `Ω` of `exp (-lam * T) * w (fnl (φ T x))` as `T → ∞`. -/
theorem tendstoUniformlyOn_unstableTruncResidual {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E}
    {lam M : ℝ} {Ω : Set E} (hlam : 0 < lam)
    (hbound : ∀ x ∈ Ω, ∀ s ≥ (0 : ℝ), |w (fnl (φ s x))| ≤ M) :
    TendstoUniformlyOn (fun T x ↦ Real.exp (-lam * T) * w (fnl (φ T x))) 0 atTop Ω := by
  have h := tendstoUniformlyOn_paperTruncResidual (w := -w) (φ := fun s y ↦ φ (-s) y) hlam
    fun x hx s hs ↦ by simpa using hbound x hx (-s) (neg_nonneg.mpr hs)
  exact h.congr (Filter.Eventually.of_forall fun _ _ _ ↦ by simp [neg_neg])

/-- Exact Koopman semiflow evolution for `unstableCharCoord` (`t ≥ 0`). -/
theorem unstableCharCoord_koopman_orbit {F : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] ℝ}
    {fnl : E → E} {φ : ℝ → E → E} {lam : ℝ} {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_add : ∀ s t : ℝ, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s) * w (fnl (φ s x))) (Ioi (0 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    unstableCharCoord w fnl φ lam (φ t x) =
      Real.exp (lam * t) * unstableCharCoord w fnl φ lam x := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-lam * u) * w (fnl (φ u x))
  have hshift : (∫ s in Ioi (0 : ℝ), Real.exp (-lam * s) * w (fnl (φ s (φ t x)))) =
      Real.exp (lam * t) * ∫ u in Ioi t, g u := by
    have hcongr : (fun s : ℝ ↦ Real.exp (-lam * s) * w (fnl (φ s (φ t x)))) =
        fun s : ℝ ↦ Real.exp (lam * t) * g (s + t) := by
      ext s; dsimp only [g]
      rw [← hφ_add s t, ← mul_assoc, ← Real.exp_add,
        show lam * t + -lam * (s + t) = -lam * s by ring]
    rw [hcongr, integral_const_mul, setIntegral_Ioi_add_right]
  have hiv : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (hint.mono_set Ioc_subset_Ioi_self)
  have hsplit := intervalIntegral.integral_interval_add_Ioi hint (hint.mono_set (Ioi_subset_Ioi ht))
  have hftc := integral_exp_neg_mul_fnl_eq_sub hw hfnl hφ_ode hiv
  rw [mul_zero, Real.exp_zero, one_mul, hφ0] at hftc
  rw [unstableCharCoord_def, unstableCharCoord_def, hshift]
  change w (φ t x) + Real.exp (lam * t) * ∫ u in Ioi t, g u =
    Real.exp (lam * t) * (w x + ∫ u in Ioi (0 : ℝ), g u)
  rw [← hsplit, hftc, mul_add, mul_add, mul_sub, ← mul_assoc, ← Real.exp_add,
    show lam * t + -lam * t = 0 by ring, Real.exp_zero, one_mul]; ring

/-- Global Koopman generator eigenfunction theorem for `unstableCharCoord`. -/
theorem isKoopmanGenEigenfunction_unstableCharCoord {F : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] ℝ}
    {fnl : E → E} {φ : ℝ → E → E} {lam : ℝ} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : ∀ x : E, φ 0 x = x)
    (hφ_add : ∀ s t : ℝ, ∀ x : E, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ (t : ℝ) (x : E), HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hint : ∀ x : E,
      IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s) * w (fnl (φ s x))) (Ioi (0 : ℝ))) :
    IsKoopmanGenEigenfunction φ (unstableCharCoord w fnl φ lam) lam := by
  rw [isKoopmanGenEigenfunction_iff_forall]; intro x
  exact (hasDerivAt_exp_mul_const lam (unstableCharCoord w fnl φ lam x)).hasDerivWithinAt.congr
    (fun t ht ↦ unstableCharCoord_koopman_orbit hw hfnl (hφ0 x) (fun s r ↦ hφ_add s r x)
      (fun r ↦ hφ_ode r x) (hint x) ht)
    (by rw [hφ0 x, mul_zero, Real.exp_zero, one_mul])

/-- Exact first-order Koopman transport PDE `fderiv ℝ (unstableCharCoord ...) x (F x) = lam * ξ_+ x`
whenever `unstableCharCoord` is Fréchet differentiable at `x`. -/
theorem unstableCharCoord_koopman_pde {F : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] ℝ}
    {fnl : E → E} {φ : ℝ → E → E} {lam : ℝ} {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_add : ∀ s t : ℝ, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s) * w (fnl (φ s x))) (Ioi (0 : ℝ)))
    (hdiff : DifferentiableAt ℝ (unstableCharCoord w fnl φ lam) x) :
    fderiv ℝ (unstableCharCoord w fnl φ lam) x (F x) = lam * unstableCharCoord w fnl φ lam x := by
  have hfd : HasFDerivAt (unstableCharCoord w fnl φ lam)
      (fderiv ℝ (unstableCharCoord w fnl φ lam) x) (φ 0 x) := by rw [hφ0]; exact hdiff.hasFDerivAt
  have hode0 : HasDerivAt (fun r : ℝ ↦ φ r x) (F x) 0 :=
    hasDerivAt_congr (hφ_ode 0) (fun _ ↦ rfl) (by rw [hφ0])
  have hd : HasDerivAt (fun t : ℝ ↦ unstableCharCoord w fnl φ lam (φ t x))
      (fderiv ℝ (unstableCharCoord w fnl φ lam) x (F x)) 0 :=
    hasDerivAt_congr (hfd.comp_hasDerivAt 0 hode0) (fun _ ↦ rfl) rfl
  have hR : HasDerivWithinAt (fun t : ℝ ↦ unstableCharCoord w fnl φ lam (φ t x))
      (lam * unstableCharCoord w fnl φ lam x) (Ici (0 : ℝ)) 0 :=
    (hasDerivAt_exp_mul_const lam (unstableCharCoord w fnl φ lam x)).hasDerivWithinAt.congr
      (fun t ht ↦ unstableCharCoord_koopman_orbit hw hfnl hφ0 hφ_add hφ_ode hint ht)
      (by rw [hφ0, mul_zero, Real.exp_zero, one_mul])
  exact (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
    (hR.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))

/-! ### 2. Stable Backward Path Integrals (`lam < 0`) and Two-Sided Koopman Evolution -/

/-- Backward-time truncated path-integral coordinate for a stable mode (`lam < 0`):
`stableTruncCharCoord w fnl φ lam T x = w x - ∫ s in (-T)..0, exp (-lam * s) * w (fnl (φ s x))`. -/
def stableTruncCharCoord (w : E →L[ℝ] ℝ) (fnl : E → E) (φ : ℝ → E → E) (lam T : ℝ) (x : E) : ℝ :=
  w x - ∫ s in (-T)..(0 : ℝ), Real.exp (-lam * s) * w (fnl (φ s x))
/-- Unfolding formula for `stableTruncCharCoord`. -/
theorem stableTruncCharCoord_def (w : E →L[ℝ] ℝ) (fnl : E → E) (φ : ℝ → E → E) (lam T : ℝ)
    (x : E) : stableTruncCharCoord w fnl φ lam T x =
      w x - ∫ s in (-T)..(0 : ℝ), Real.exp (-lam * s) * w (fnl (φ s x)) := by rfl
@[simp, grind =]
theorem stableTruncCharCoord_apply (w : E →L[ℝ] ℝ) (fnl : E → E) (φ : ℝ → E → E) (lam T : ℝ)
    (x : E) : stableTruncCharCoord w fnl φ lam T x =
      w x - ∫ s in (-T)..(0 : ℝ), Real.exp (-lam * s) * w (fnl (φ s x)) := by rfl
/-- Exact telescoping evaluation
`stableTruncCharCoord w fnl φ lam T x = exp (lam * T) * w (φ (-T) x)`. -/
theorem stableTruncCharCoord_eq_exp_mul {F : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] ℝ}
    {fnl : E → E} {φ : ℝ → E → E} {lam T : ℝ} {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hcont : Continuous (fun s : ℝ ↦ w (fnl (φ s x)))) :
    stableTruncCharCoord w fnl φ lam T x = Real.exp (lam * T) * w (φ (-T) x) := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-lam * s) * w (fnl (φ s x))) volume
      (-T) 0 :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcont).intervalIntegrable
      (-T) 0
  rw [stableTruncCharCoord_def, integral_exp_neg_mul_fnl_eq_sub hw hfnl hφ_ode hint,
    mul_zero, Real.exp_zero, one_mul, hφ0, mul_neg, neg_mul, neg_neg]; ring
/-- Exact orbit derivative of `stableTruncCharCoord` at `r = 0`. -/
theorem hasDerivAt_stableTruncCharCoord_orbit {F : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] ℝ}
    {fnl : E → E} {φ : ℝ → E → E} {lam T : ℝ} {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_add : ∀ s t : ℝ, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hcont : Continuous (fun s : ℝ ↦ w (fnl (φ s x)))) :
    HasDerivAt (fun r : ℝ ↦ stableTruncCharCoord w fnl φ lam T (φ r x))
      (lam * stableTruncCharCoord w fnl φ lam T x + Real.exp (lam * T) * w (fnl (φ (-T) x))) 0 := by
  have heq : stableTruncCharCoord w fnl φ lam T = unstableTruncCharCoord w fnl φ lam (-T) := by
    ext y; rw [stableTruncCharCoord_def, unstableTruncCharCoord_def,
      intervalIntegral.integral_symm (-T) 0, sub_eq_add_neg]
  rw [heq]
  simpa only [mul_neg, neg_mul, neg_neg] using
    hasDerivAt_unstableTruncCharCoord_orbit hw hfnl hφ0 hφ_add hφ_ode hcont (T := -T)
/-- Exact truncated Koopman residual equation along `F` for `stableTruncCharCoord`. -/
theorem stableTruncCharCoord_koopman_residual {F : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] ℝ}
    {fnl : E → E} {φ : ℝ → E → E} {lam T : ℝ} {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_add : ∀ s t : ℝ, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hcont : Continuous (fun s : ℝ ↦ w (fnl (φ s x)))) :
    deriv (fun r : ℝ ↦ stableTruncCharCoord w fnl φ lam T (φ r x)) 0 =
      lam * stableTruncCharCoord w fnl φ lam T x + Real.exp (lam * T) * w (fnl (φ (-T) x)) :=
  (hasDerivAt_stableTruncCharCoord_orbit hw hfnl hφ0 hφ_add hφ_ode hcont).deriv
/-- Fréchet-derivative form of the truncated Koopman PDE for `stableTruncCharCoord`. -/
theorem stableTruncCharCoord_fderiv_pde {F : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] ℝ}
    {fnl : E → E} {φ : ℝ → E → E} {lam T : ℝ} {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_add : ∀ s t : ℝ, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hcont : Continuous (fun s : ℝ ↦ w (fnl (φ s x))))
    (hdiff : DifferentiableAt ℝ (stableTruncCharCoord w fnl φ lam T) x) :
    fderiv ℝ (stableTruncCharCoord w fnl φ lam T) x (F x) =
      lam * stableTruncCharCoord w fnl φ lam T x + Real.exp (lam * T) * w (fnl (φ (-T) x)) := by
  have heq : stableTruncCharCoord w fnl φ lam T = unstableTruncCharCoord w fnl φ lam (-T) := by
    ext y; rw [stableTruncCharCoord_def, unstableTruncCharCoord_def,
      intervalIntegral.integral_symm (-T) 0, sub_eq_add_neg]
  rw [heq] at hdiff ⊢
  simpa only [mul_neg, neg_mul, neg_neg] using
    unstableTruncCharCoord_fderiv_pde hw hfnl hφ0 hφ_add hφ_ode hcont hdiff
/-- Infinite-horizon backward path-integral coordinate for a stable mode (`lam < 0`):
`stableCharCoord w fnl φ lam x = w x - ∫ t in Ioi 0, exp (lam * t) * w (fnl (φ (-t) x))`. -/
def stableCharCoord (w : E →L[ℝ] ℝ) (fnl : E → E) (φ : ℝ → E → E) (lam : ℝ) (x : E) : ℝ :=
  w x - ∫ t in Ioi (0 : ℝ), Real.exp (lam * t) * w (fnl (φ (-t) x))
/-- Unfolding formula for `stableCharCoord`. -/
theorem stableCharCoord_def (w : E →L[ℝ] ℝ) (fnl : E → E) (φ : ℝ → E → E) (lam : ℝ) (x : E) :
    stableCharCoord w fnl φ lam x =
      w x - ∫ t in Ioi (0 : ℝ), Real.exp (lam * t) * w (fnl (φ (-t) x)) := by rfl
@[simp, grind =]
theorem stableCharCoord_apply (w : E →L[ℝ] ℝ) (fnl : E → E) (φ : ℝ → E → E) (lam : ℝ) (x : E) :
    stableCharCoord w fnl φ lam x =
      w x - ∫ t in Ioi (0 : ℝ), Real.exp (lam * t) * w (fnl (φ (-t) x)) := by rfl
/-- Change-of-variables equivalence `s = -t`:
`stableCharCoord w fnl φ lam x = w x - ∫ s in Iic 0, exp (-lam * s) * w (fnl (φ s x))`. -/
theorem stableCharCoord_eq_Iic (w : E →L[ℝ] ℝ) (fnl : E → E) (φ : ℝ → E → E) (lam : ℝ) (x : E) :
    stableCharCoord w fnl φ lam x =
      w x - ∫ s in Iic (0 : ℝ), Real.exp (-lam * s) * w (fnl (φ s x)) := by
  rw [stableCharCoord_def,
    ← setIntegral_Ioi_neg (fun s : ℝ ↦ Real.exp (-lam * s) * w (fnl (φ s x)))]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [mul_neg, neg_mul, neg_neg]
private lemma stableCharCoord_eq_paperCharCoord (w : E →L[ℝ] ℝ) (fnl : E → E) (φ : ℝ → E → E)
    (lam : ℝ) (x : E) :
    stableCharCoord w fnl φ lam x = paperCharCoord w (-fnl) φ (-lam) x := by
  rw [stableCharCoord_eq_Iic, paperCharCoord_apply, sub_eq_add_neg, ← integral_neg]
  congr 1; exact setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by simp [Pi.neg_apply, map_neg]
private lemma stableTruncCharCoord_eq_paperTruncCharCoord {T : ℝ} (hT : 0 ≤ T) (w : E →L[ℝ] ℝ)
    (fnl : E → E) (φ : ℝ → E → E) (lam : ℝ) (x : E) :
    stableTruncCharCoord w fnl φ lam T x = paperTruncCharCoord w (-fnl) φ (-lam) T x := by
  rw [stableTruncCharCoord_def, paperTruncCharCoord_apply, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_nonpos.mpr hT), sub_eq_add_neg,
    ← intervalIntegral.integral_neg]
  congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by simp [Pi.neg_apply, map_neg]
/-- Integrability on `(-∞, 0]` of `s ↦ exp (-lam * s) * w (fnl (φ s x))` when `lam < 0` and
`w (fnl (φ · x))` is continuous and bounded on `(-∞, 0]`. -/
theorem integrableOn_stableCharCoord_Iic {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E}
    {lam M : ℝ} {x : E} (hlam : lam < 0)
    (hcont : ContinuousOn (fun s : ℝ ↦ w (fnl (φ s x))) (Iic (0 : ℝ)))
    (hbound : ∀ s ≤ (0 : ℝ), |w (fnl (φ s x))| ≤ M) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s) * w (fnl (φ s x))) (Iic (0 : ℝ)) :=
  integrableOn_paperCharCoord (neg_pos.mpr hlam) hcont hbound
/-- Continuity of `stableCharCoord` on `Ω` when `lam < 0` and `(s, x) ↦ w (fnl (φ s x))` is
continuous and uniformly bounded on `(-∞, 0] × Ω`. -/
theorem continuousOn_stableCharCoord {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E} {lam M : ℝ}
    {Ω : Set E} (hlam : lam < 0)
    (hcont : ContinuousOn (fun p : ℝ × E ↦ w (fnl (φ p.1 p.2))) (Iic (0 : ℝ) ×ˢ Ω))
    (hbound : ∀ x ∈ Ω, ∀ s ≤ (0 : ℝ), |w (fnl (φ s x))| ≤ M) :
    ContinuousOn (stableCharCoord w fnl φ lam) Ω := by
  rw [show stableCharCoord w fnl φ lam = paperCharCoord w (-fnl) φ (-lam) from
    funext (stableCharCoord_eq_paperCharCoord w fnl φ lam)]
  exact continuousOn_paperCharCoord (neg_pos.mpr hlam)
    (hcont.neg.congr fun _ _ ↦ by simp [Pi.neg_apply, map_neg])
    fun x hx s hs ↦ by simpa [Pi.neg_apply, map_neg] using hbound x hx s hs
/-- Symmetry, joint continuity, and positive semidefiniteness on `Ω` of `rankOneKernel` built from
`stableCharCoord`. -/
theorem stableCharKernel_properties {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E} {lam M : ℝ}
    {Ω : Set E} (hlam : lam < 0) (hfnl : Continuous fnl) (hφ : Continuous (Function.uncurry φ))
    (hbound : ∀ x ∈ Ω, ∀ s ≤ (0 : ℝ), |w (fnl (φ s x))| ≤ M) :
    let ξ : Ω → ℝ := fun x ↦ stableCharCoord w fnl φ lam x.1
    (∀ x y : Ω, rankOneKernel ξ x y = rankOneKernel ξ y x) ∧
      Continuous (Function.uncurry (rankOneKernel ξ)) ∧ Matrix.PosSemidef (rankOneKernel ξ) := by
  intro ξ
  have hξ : Continuous ξ := continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_stableCharCoord hlam (w.continuous.comp (hfnl.comp hφ)).continuousOn hbound)
  exact ⟨rankOneKernel_symm ξ, continuous_rankOneKernel hξ, posSemidef_rankOneKernel ξ⟩
/-- Exponential truncation error bound for `stableTruncCharCoord` (`lam < 0`, `0 ≤ T`):
`|stableTruncCharCoord ... T x - stableCharCoord ... x| ≤ (M / -lam) * exp (lam * T)`. -/
theorem abs_stableTruncCharCoord_sub_le {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E}
    {lam T M : ℝ} {x : E} (hlam : lam < 0) (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun s : ℝ ↦ w (fnl (φ s x))) (Iic (0 : ℝ)))
    (hbound : ∀ s ≤ (0 : ℝ), |w (fnl (φ s x))| ≤ M) :
    |stableTruncCharCoord w fnl φ lam T x - stableCharCoord w fnl φ lam x| ≤
      (M / -lam) * Real.exp (lam * T) := by
  rw [stableTruncCharCoord_eq_paperTruncCharCoord hT, stableCharCoord_eq_paperCharCoord]
  simpa only [neg_neg] using abs_paperTruncCharCoord_sub_le (neg_pos.mpr hlam) hT
    (hcont.neg.congr fun _ _ ↦ by simp [Pi.neg_apply, map_neg])
    fun s hs ↦ by simpa [Pi.neg_apply, map_neg] using hbound s hs
/-- Uniform convergence on `Ω` of `stableTruncCharCoord w fnl φ lam T` to `stableCharCoord` as
`T → ∞` when `lam < 0`. -/
theorem tendstoUniformlyOn_stableTruncCharCoord {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E}
    {lam M : ℝ} {Ω : Set E} (hlam : lam < 0)
    (hcont : ∀ x ∈ Ω, ContinuousOn (fun s : ℝ ↦ w (fnl (φ s x))) (Iic (0 : ℝ)))
    (hbound : ∀ x ∈ Ω, ∀ s ≤ (0 : ℝ), |w (fnl (φ s x))| ≤ M) :
    TendstoUniformlyOn (fun T x ↦ stableTruncCharCoord w fnl φ lam T x)
      (stableCharCoord w fnl φ lam) atTop Ω := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have htend : Tendsto (fun T : ℝ ↦ (max M 0 / -lam) * Real.exp (lam * T)) atTop (𝓝 0) := by
    have hcomp := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg hlam)).const_mul (max M 0 / -lam)
    rw [mul_zero] at hcomp; exact hcomp.congr fun _ ↦ rfl
  filter_upwards [eventually_ge_atTop (0 : ℝ), htend.eventually (gt_mem_nhds hε)] with T hT hTε x hx
  rw [Real.dist_eq, abs_sub_comm]
  exact (abs_stableTruncCharCoord_sub_le hlam hT (hcont x hx) fun s hs ↦
    (hbound x hx s hs).trans (le_max_left M 0)).trans_lt hTε
/-- Uniform convergence to `0` on `Ω` of `exp (lam * T) * w (fnl (φ (-T) x))` as `T → ∞`. -/
theorem tendstoUniformlyOn_stableTruncResidual {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E}
    {lam M : ℝ} {Ω : Set E} (hlam : lam < 0)
    (hbound : ∀ x ∈ Ω, ∀ s ≤ (0 : ℝ), |w (fnl (φ s x))| ≤ M) :
    TendstoUniformlyOn (fun T x ↦ Real.exp (lam * T) * w (fnl (φ (-T) x))) 0 atTop Ω := by
  have h := tendstoUniformlyOn_paperTruncResidual (w := -w) (lam := -lam) (neg_pos.mpr hlam)
    fun x hx s hs ↦ by simpa using hbound x hx s hs
  exact h.congr (Filter.Eventually.of_forall fun _ _ _ ↦ by simp)
private lemma setIntegral_Iic_exp_neg_orbit {w : E →L[ℝ] ℝ} {fnl : E → E} {φ : ℝ → E → E}
    {lam r : ℝ} {x : E} (hφ_add : ∀ s t : ℝ, φ (s + t) x = φ s (φ t x)) :
    (∫ s in Iic (0 : ℝ), Real.exp (-lam * s) * w (fnl (φ s (φ r x)))) =
      Real.exp (lam * r) * ∫ u in Iic r, Real.exp (-lam * u) * w (fnl (φ u x)) := by
  have hcongr : (fun s : ℝ ↦ Real.exp (-lam * s) * w (fnl (φ s (φ r x)))) =
      fun s : ℝ ↦ Real.exp (lam * r) * (Real.exp (-lam * (s + r)) * w (fnl (φ (s + r) x))) := by
    ext s; rw [← hφ_add s r, ← mul_assoc, ← Real.exp_add,
      show lam * r + -lam * (s + r) = -lam * s by ring]
  rw [hcongr, integral_const_mul,
    setIntegral_Iic_add_right (fun u : ℝ ↦ Real.exp (-lam * u) * w (fnl (φ u x))) r]
/-- Exact backward-orbit Koopman evolution for `stableCharCoord` (`t ≥ 0`). -/
theorem stableCharCoord_koopman_backward_orbit {F : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] ℝ}
    {fnl : E → E} {φ : ℝ → E → E} {lam : ℝ} {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_add : ∀ s t : ℝ, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s) * w (fnl (φ s x))) (Iic (0 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    stableCharCoord w fnl φ lam (φ (-t) x) =
      Real.exp (-lam * t) * stableCharCoord w fnl φ lam x := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-lam * u) * w (fnl (φ u x))
  have hiv : IntervalIntegrable g volume (-t) 0 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_nonpos.mpr ht)).mpr
      (hint.mono_set Ioc_subset_Iic_self)
  have hsub := intervalIntegral.integral_Iic_sub_Iic
    (hint.mono_set (Iic_subset_Iic.mpr (neg_nonpos.mpr ht))) hint
  have hftc := integral_exp_neg_mul_fnl_eq_sub hw hfnl hφ_ode hiv
  rw [mul_zero, Real.exp_zero, one_mul, hφ0, mul_neg, neg_mul, neg_neg] at hftc
  rw [stableCharCoord_eq_Iic, stableCharCoord_eq_Iic, setIntegral_Iic_exp_neg_orbit hφ_add,
    mul_neg, ← neg_mul]
  change w (φ (-t) x) - Real.exp (-lam * t) * ∫ u in Iic (-t), g u =
    Real.exp (-lam * t) * (w x - ∫ u in Iic (0 : ℝ), g u)
  have hI : ∫ u in Iic (0 : ℝ), g u =
      (∫ u in Iic (-t), g u) + (w x - Real.exp (lam * t) * w (φ (-t) x)) := by linarith
  rw [hI, mul_sub, mul_add, mul_sub, ← mul_assoc, ← Real.exp_add,
    show -lam * t + lam * t = 0 by ring, Real.exp_zero, one_mul]; ring
/-- Full two-sided Koopman flow evolution
`stableCharCoord ... (φ r x) = exp (lam * r) * stableCharCoord ... x` for all `r : ℝ`. -/
theorem stableCharCoord_koopman_orbit {F : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] ℝ}
    {fnl : E → E} {φ : ℝ → E → E} {lam : ℝ} {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_add : ∀ s t : ℝ, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s) * w (fnl (φ s x))) (Iic (0 : ℝ)))
    (hcont : Continuous (fun s : ℝ ↦ w (fnl (φ s x)))) (r : ℝ) :
    stableCharCoord w fnl φ lam (φ r x) = Real.exp (lam * r) * stableCharCoord w fnl φ lam x := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (-lam * u) * w (fnl (φ u x))
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcont
  have hint_r : IntegrableOn g (Iic r) := by
    rcases le_total r 0 with hr | hr
    · exact hint.mono_set (Iic_subset_Iic.mpr hr)
    · rw [← Iic_union_Ioc_eq_Iic hr]
      exact hint.union (hg_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have hsub := intervalIntegral.integral_Iic_sub_Iic hint hint_r
  have hftc := integral_exp_neg_mul_fnl_eq_sub hw hfnl hφ_ode (hg_cont.intervalIntegrable 0 r)
  rw [mul_zero, Real.exp_zero, one_mul, hφ0] at hftc
  rw [stableCharCoord_eq_Iic, stableCharCoord_eq_Iic, setIntegral_Iic_exp_neg_orbit hφ_add]
  change w (φ r x) - Real.exp (lam * r) * ∫ u in Iic r, g u =
    Real.exp (lam * r) * (w x - ∫ u in Iic (0 : ℝ), g u)
  have hI : ∫ u in Iic r, g u =
      (∫ u in Iic (0 : ℝ), g u) + (Real.exp (-lam * r) * w (φ r x) - w x) := by linarith
  rw [hI, mul_add, mul_sub, mul_sub, ← mul_assoc, ← Real.exp_add,
    show lam * r + -lam * r = 0 by ring, Real.exp_zero, one_mul]; ring
/-- Global Koopman generator eigenfunction theorem for `stableCharCoord`. -/
theorem isKoopmanGenEigenfunction_stableCharCoord {F : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] ℝ}
    {fnl : E → E} {φ : ℝ → E → E} {lam : ℝ} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : ∀ x : E, φ 0 x = x)
    (hφ_add : ∀ s t : ℝ, ∀ x : E, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ (t : ℝ) (x : E), HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hint : ∀ x : E,
      IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s) * w (fnl (φ s x))) (Iic (0 : ℝ)))
    (hcont : ∀ x : E, Continuous (fun s : ℝ ↦ w (fnl (φ s x)))) :
    IsKoopmanGenEigenfunction φ (stableCharCoord w fnl φ lam) lam := by
  rw [isKoopmanGenEigenfunction_iff_forall]; intro x
  rw [show (fun t : ℝ ↦ stableCharCoord w fnl φ lam (φ t x)) =
      fun t : ℝ ↦ Real.exp (lam * t) * stableCharCoord w fnl φ lam x from
      funext (stableCharCoord_koopman_orbit hw hfnl (hφ0 x) (fun s r ↦ hφ_add s r x)
        (fun r ↦ hφ_ode r x) (hint x) (hcont x))]
  exact (hasDerivAt_exp_mul_const lam (stableCharCoord w fnl φ lam x)).hasDerivWithinAt
/-- Exact first-order Koopman transport PDE `fderiv ℝ (stableCharCoord ...) x (F x) = lam * ξ_- x`
whenever `stableCharCoord` is Fréchet differentiable at `x`. -/
theorem stableCharCoord_koopman_pde {F : E → E} {E_lin : E →L[ℝ] E} {w : E →L[ℝ] ℝ}
    {fnl : E → E} {φ : ℝ → E → E} {lam : ℝ} {x : E} (hw : w.comp E_lin = lam • w)
    (hfnl : ∀ y : E, fnl y = F y - E_lin y) (hφ0 : φ 0 x = x)
    (hφ_add : ∀ s t : ℝ, φ (s + t) x = φ s (φ t x))
    (hφ_ode : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ φ r x) (F (φ t x)) t)
    (hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-lam * s) * w (fnl (φ s x))) (Iic (0 : ℝ)))
    (hcont : Continuous (fun s : ℝ ↦ w (fnl (φ s x))))
    (hdiff : DifferentiableAt ℝ (stableCharCoord w fnl φ lam) x) :
    fderiv ℝ (stableCharCoord w fnl φ lam) x (F x) = lam * stableCharCoord w fnl φ lam x := by
  have hfd : HasFDerivAt (stableCharCoord w fnl φ lam)
      (fderiv ℝ (stableCharCoord w fnl φ lam) x) (φ 0 x) := by rw [hφ0]; exact hdiff.hasFDerivAt
  have hode0 : HasDerivAt (fun r : ℝ ↦ φ r x) (F x) 0 :=
    hasDerivAt_congr (hφ_ode 0) (fun _ ↦ rfl) (by rw [hφ0])
  have hL : HasDerivAt (fun t : ℝ ↦ stableCharCoord w fnl φ lam (φ t x))
      (fderiv ℝ (stableCharCoord w fnl φ lam) x (F x)) 0 :=
    hasDerivAt_congr (hfd.comp_hasDerivAt 0 hode0) (fun _ ↦ rfl) rfl
  have hR : HasDerivAt (fun t : ℝ ↦ stableCharCoord w fnl φ lam (φ t x))
      (lam * stableCharCoord w fnl φ lam x) 0 := by
    rw [show (fun t : ℝ ↦ stableCharCoord w fnl φ lam (φ t x)) =
        fun t : ℝ ↦ Real.exp (lam * t) * stableCharCoord w fnl φ lam x from
        funext (stableCharCoord_koopman_orbit hw hfnl hφ0 hφ_add hφ_ode hint hcont)]
    exact hasDerivAt_exp_mul_const lam (stableCharCoord w fnl φ lam x)
  exact hL.deriv.symm.trans hR.deriv

end RepairedPathIntegrals

end Papers.arxiv_2603_06872
