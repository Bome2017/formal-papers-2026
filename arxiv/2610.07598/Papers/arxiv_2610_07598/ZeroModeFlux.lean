module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Papers.arxiv_2610_07598.FourierModes
public import Papers.arxiv_2610_07598.TimeDiffAndPoincare
public import Papers.arxiv_2610_07598.EllipticBounds
public import Papers.arxiv_2610_07598.ExpModeInfra

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Zero-Mode Flux Divergence, `L^∞-L²-L²` Flux Sums, and Channel Poincaré `\eqref{3.10}`

Zero-mode convective flux divergence rewrite `(∇^⊥ φ · ∇f)_0 = ∂_y (...)`, weighted `L²(D)`
second-order IBP, discrete Cauchy-Schwarz mode-series bounds, and channel mean-zero Poincaré
estimates (`\eqref{3.10}`) for Nangao Zhang, *Stability threshold of the Poiseuille flow in 2D
Navier-Stokes Boussinesq equations* (`arXiv:2610.07598`, `arXiv:2610.07598v1`), under standard Lean
axioms.

## Source correspondence

Corresponds to `arXiv:2610.07598v1`, Section 3 (`\eqref{3.1}`–`\eqref{3.10}`).
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex Filter
open scoped Topology Interval

/-! ### 1. Zero-Mode Flux Divergence Rewrite -/

private def negNZEquiv : {l : ℤ // l ≠ 0} ≃ {l : ℤ // l ≠ 0} where
  toFun l := ⟨-l.1, neg_ne_zero.mpr l.2⟩
  invFun l := ⟨-l.1, neg_ne_zero.mpr l.2⟩
  left_inv _ := Subtype.ext (neg_neg _)
  right_inv _ := Subtype.ext (neg_neg _)

private theorem negNZEquiv_coe (l : {l : ℤ // l ≠ 0}) : (negNZEquiv l).1 = -l.1 := rfl

/-- Antiderivative `∑'_{l ≠ 0} il φ_l(y) f_{-l}(y)` of the real part of the zero-mode convective
flux `(∇^⊥ φ · ∇f)_0`. -/
noncomputable def zeroFluxPrim (φk fk : ℤ → ℝ → ℂ) (y : ℝ) : ℝ :=
  (∑' l : {l : ℤ // l ≠ 0}, Complex.I * (l.1 : ℂ) * φk l.1 y * fk (-l.1) y).re

theorem zeroFluxPrim_def (φk fk : ℤ → ℝ → ℂ) (y : ℝ) :
    zeroFluxPrim φk fk y =
      (∑' l : {l : ℤ // l ≠ 0}, Complex.I * (l.1 : ℂ) * φk l.1 y * fk (-l.1) y).re := by rfl

private noncomputable def zeroFluxTerm (φk fk : ℤ → ℝ → ℂ) (l : {l : ℤ // l ≠ 0})
    (y : ℝ) : ℂ :=
  Complex.I * (l.1 : ℂ) * φk l.1 y * fk (-l.1) y

/-- Vertical derivative of the `l`-th Fourier zero-mode flux term `i l φ_l f_{-l}`. -/
noncomputable def zeroFluxDerivTerm (φk fk : ℤ → ℝ → ℂ) (l : {l : ℤ // l ≠ 0})
    (y : ℝ) : ℂ :=
  Complex.I * (l.1 : ℂ) * dyFun (φk l.1) y * fk (-l.1) y +
    Complex.I * (l.1 : ℂ) * φk l.1 y * dyFun (fk (-l.1)) y

theorem zeroFluxDerivTerm_def (φk fk : ℤ → ℝ → ℂ) (l : {l : ℤ // l ≠ 0}) (y : ℝ) :
    zeroFluxDerivTerm φk fk l y =
      Complex.I * (l.1 : ℂ) * dyFun (φk l.1) y * fk (-l.1) y +
        Complex.I * (l.1 : ℂ) * φk l.1 y * dyFun (fk (-l.1)) y := by rfl

private theorem hasDerivAt_zeroFluxTerm {D : VerticalDomain} {φk fk : ℤ → ℝ → ℂ}
    (hflux : ZeroFluxRegular D φk fk) (l : {l : ℤ // l ≠ 0}) (y : ℝ) :
    HasDerivAt (zeroFluxTerm φk fk l) (zeroFluxDerivTerm φk fk l y) y := by
  refine (((hflux.diff_φ l.1 y).hasDerivAt.const_mul (Complex.I * (l.1 : ℂ))).mul
    (hflux.diff_f (-l.1) y).hasDerivAt).congr_deriv ?_
  dsimp only [zeroFluxDerivTerm]; rw [dyFun_apply, dyFun_apply]

private theorem tsum_zeroFluxDerivTerm_eq {φk fk : ℤ → ℝ → ℂ} (y : ℝ) :
    ∑' l : {l : ℤ // l ≠ 0}, zeroFluxDerivTerm φk fk l y = modeAdvect φk fk 0 y := by
  rw [← negNZEquiv.tsum_eq (fun l ↦ zeroFluxDerivTerm φk fk l y)]
  have hterm : (fun l : {l : ℤ // l ≠ 0} ↦ zeroFluxDerivTerm φk fk (negNZEquiv l) y) =
      fun l ↦ modeAdvectTerm φk fk 0 l.1 y := funext fun l ↦ by
    dsimp only [zeroFluxDerivTerm]
    rw [negNZEquiv_coe, neg_neg, modeAdvectTerm_apply, zero_sub]; push_cast; ring
  rw [hterm]
  change ∑' l : {l : ℤ // l ∈ {l : ℤ | l ≠ 0}}, modeAdvectTerm φk fk 0 l.1 y = modeAdvect φk fk 0 y
  rw [tsum_subtype ({l : ℤ | l ≠ 0}) (fun l ↦ modeAdvectTerm φk fk 0 l y), modeAdvect_def]
  congr 1; ext l
  by_cases hl : l = 0
  · subst hl; simp [Set.indicator, modeAdvectTerm_apply]
  · simp [Set.indicator, hl]

theorem summable_zeroFluxTerm {D : VerticalDomain} {φk fk : ℤ → ℝ → ℂ}
    (hflux : ZeroFluxRegular D φk fk) (y : ℝ) :
    Summable (fun l : {l : ℤ // l ≠ 0} ↦ Complex.I * (l.1 : ℂ) * φk l.1 y * fk (-l.1) y) := by
  obtain ⟨B, hB_sum, hB⟩ := hflux.dominated_dy_flux
  exact summable_of_summable_hasDerivAt hB_sum (hasDerivAt_zeroFluxTerm hflux) hB
    hflux.summable_flux_zero y

theorem modeAdvect_zero_eq_tsum_deriv {D : VerticalDomain} {φk fk : ℤ → ℝ → ℂ}
    (hflux : ZeroFluxRegular D φk fk) (y : ℝ) :
    (modeAdvect φk fk 0 y).re = (∑' l : {l : ℤ // l ≠ 0}, zeroFluxDerivTerm φk fk l y).re ∧
      Summable (fun l : {l : ℤ // l ≠ 0} ↦ zeroFluxDerivTerm φk fk l y) := by
  obtain ⟨B, hB_sum, hB⟩ := hflux.dominated_dy_flux
  exact ⟨by rw [tsum_zeroFluxDerivTerm_eq], Summable.of_norm_bounded hB_sum fun l ↦ hB l y⟩

/-- Termwise vertical derivative `∂_y(zeroFluxPrim φk fk) = Re((∇^⊥ φ · ∇f)_0)`. -/
theorem hasDerivAt_zeroFluxPrim {D : VerticalDomain} {φk fk : ℤ → ℝ → ℂ}
    (hflux : ZeroFluxRegular D φk fk) (y : ℝ) :
    HasDerivAt (zeroFluxPrim φk fk) ((modeAdvect φk fk 0 y).re) y := by
  obtain ⟨B, hB_sum, hB⟩ := hflux.dominated_dy_flux
  have hd := hasDerivAt_tsum hB_sum (hasDerivAt_zeroFluxTerm hflux) hB hflux.summable_flux_zero y
  rw [tsum_zeroFluxDerivTerm_eq] at hd
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hd).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

theorem modeAdvect_zero_eq_dyFun_flux {D : VerticalDomain} {φk fk : ℤ → ℝ → ℂ}
    (hflux : ZeroFluxRegular D φk fk) (y : ℝ) :
    dyFun (zeroFluxPrim φk fk) y = (modeAdvect φk fk 0 y).re := by
  rw [dyFun_apply]; exact (hasDerivAt_zeroFluxPrim hflux y).deriv

private theorem zeroFluxPrim_bdry_zero {φk fk : ℤ → ℝ → ℂ} {D : VerticalDomain}
    (hbdry_φ : ∀ l ≠ 0, ∀ y ∈ D.boundarySet, φk l y = 0)
    {y : ℝ} (hy : y ∈ D.boundarySet) :
    zeroFluxPrim φk fk y = 0 := by
  have hfn : (fun l : {l : ℤ // l ≠ 0} ↦ Complex.I * (l.1 : ℂ) * φk l.1 y * fk (-l.1) y) =
      fun _ ↦ 0 := funext fun l ↦ by rw [hbdry_φ l.1 l.2 y hy, mul_zero, zero_mul]
  rw [zeroFluxPrim_def, hfn, tsum_zero, Complex.zero_re]

theorem modeAdvect_zero_bdry_zero {φk fk : ℤ → ℝ → ℂ} {D : VerticalDomain}
    (hbdry_φ : ∀ l ≠ 0, ∀ y ∈ D.boundarySet, φk l y = 0)
    (hbdry_f : ∀ l ≠ 0, ∀ y ∈ D.boundarySet, fk l y = 0)
    {y : ℝ} (hy : y ∈ D.boundarySet) :
    (modeAdvect φk fk 0 y).re = 0 := by
  have hfn : (fun l : ℤ ↦ modeAdvectTerm φk fk 0 l y) = fun _ ↦ 0 := funext fun l ↦ by
    by_cases hl : l = 0
    · subst hl; simp [modeAdvectTerm_apply]
    · rw [modeAdvectTerm_apply, zero_sub, hbdry_φ (-l) (neg_ne_zero.mpr hl) y hy,
        hbdry_f l hl y hy]; simp
  rw [modeAdvect_def, hfn, tsum_zero, Complex.zero_re]

/-- First-order integration by parts `∫_D g Re((∇^⊥ φ · ∇f)_0) = -∫_D (∂_y g) zeroFluxPrim`. -/
theorem yInner_modeAdvect_zero {D : VerticalDomain} {φk fk : ℤ → ℝ → ℂ} {g : ℝ → ℝ}
    (hflux : ZeroFluxRegular D φk fk)
    (hg_diff : Differentiable ℝ g) (hg : MemLp g 2 D.measure) (hdy : MemLp (dyFun g) 2 D.measure)
    (hbdry_φ : ∀ l ≠ 0, ∀ y ∈ D.boundarySet, φk l y = 0) :
    ∫ y, g y * (modeAdvect φk fk 0 y).re ∂D.measure =
      -∫ y, dyFun g y * zeroFluxPrim φk fk y ∂D.measure := by
  have hdy_flux : dyFun (zeroFluxPrim φk fk) = fun y ↦ (modeAdvect φk fk 0 y).re :=
    funext (modeAdvect_zero_eq_dyFun_flux hflux)
  have hibp := integral_dyFun_mul_eq_neg
    (fun y ↦ (hasDerivAt_zeroFluxPrim hflux y).differentiableAt)
    hg_diff hflux.memLp_flux hg (hdy_flux ▸ hflux.memLp_advect) hdy
    (fun y hy ↦ Or.inl (zeroFluxPrim_bdry_zero hbdry_φ hy))
  rw [hdy_flux] at hibp; simpa only [mul_comm] using hibp

theorem integral_y2_dy_dyAdvect_eq {D : VerticalDomain} {φk fk : ℤ → ℝ → ℂ} {g : ℝ → ℝ}
    (hflux : ZeroFluxRegular D φk fk) (reg : ZeroModeDecay D g)
    (hg_dy : Differentiable ℝ (dyFun g))
    (hbdry_φ : ∀ l ≠ 0, ∀ y ∈ D.boundarySet, φk l y = 0)
    (hbdry_f : ∀ l ≠ 0, ∀ y ∈ D.boundarySet, fk l y = 0)
    (hint_y2 : Integrable (fun y ↦
      y ^ 2 * dyFun g y * dyFun (fun y' ↦ (modeAdvect φk fk 0 y').re) y) D.measure) :
    -∫ y, (y ^ 2 * dyFun g y) * dyFun (fun y' ↦ (modeAdvect φk fk 0 y').re) y ∂D.measure =
      ∫ y, (2 * dyFun g y + y * dyyFun g y) * (y * (modeAdvect φk fk 0 y).re) ∂D.measure := by
  let A : ℝ → ℝ := fun y ↦ (modeAdvect φk fk 0 y).re
  let F : ℝ → ℝ := fun y ↦ (y ^ 2 * dyFun g y) * A y
  have hy2_dy : ∀ y : ℝ,
      HasDerivAt (fun z : ℝ ↦ z ^ 2 * dyFun g z) (2 * y * dyFun g y + y ^ 2 * dyyFun g y) y :=
    fun y ↦ ((hasDerivAt_pow 2 y).mul (hg_dy y).hasDerivAt).congr_deriv (by
      rw [← dyFun_apply (dyFun g) y, dyFun_dyFun]; norm_num)
  have hF_deriv : ∀ y : ℝ, HasDerivAt F
      ((2 * dyFun g y + y * dyyFun g y) * (y * A y) + (y ^ 2 * dyFun g y) * dyFun A y) y :=
    fun y ↦ ((hy2_dy y).mul (hflux.diff_advect y).hasDerivAt).congr_deriv
      (by dsimp only [A]; rw [dyFun_apply (fun y' ↦ (modeAdvect φk fk 0 y').re) y]; ring)
  have hderiv_eq : deriv F = fun y ↦
      (2 * dyFun g y + y * dyyFun g y) * (y * A y) + (y ^ 2 * dyFun g y) * dyFun A y :=
    funext fun y ↦ (hF_deriv y).deriv
  have hF_int : Integrable F D.measure :=
    (show F = fun y ↦ (y * dyFun g y) * (y * A y) from funext fun y ↦ by dsimp [F]; ring) ▸
      integrable_mul_of_memLp_real reg.memLp_y_dy hflux.memLp_y_advect
  have h1_int : Integrable (fun y ↦ (2 * dyFun g y + y * dyyFun g y) * (y * A y)) D.measure :=
    integrable_mul_of_memLp_real ((reg.memLp_dy.const_mul 2).add reg.memLp_y_dyy)
      hflux.memLp_y_advect
  have hzero : ∫ y, deriv F y ∂D.measure = 0 :=
    integral_deriv_eq_zero_of_bdry (fun y ↦ (hF_deriv y).differentiableAt) hF_int
      (hderiv_eq ▸ h1_int.add hint_y2) fun y hy ↦ by
        dsimp only [F, A]; rw [modeAdvect_zero_bdry_zero hbdry_φ hbdry_f hy, mul_zero]
  rw [hderiv_eq, integral_add h1_int hint_y2] at hzero; linarith

/-! ### 2. `L^∞-L²-L²` Flux Series Bounds and Weighted Helpers -/

private theorem integrable_mul_I_mul_re {D : VerticalDomain} {h : ℝ → ℝ} {p q : ℝ → ℂ} (c : ℤ)
    (hh : MemLp h 2 D.measure) (hp : MemLp p ⊤ D.measure) (hq : MemLp q 2 D.measure) :
    Integrable (fun y ↦ h y * (Complex.I * (c : ℂ) * p y * q y).re) D.measure ∧
      ∫ y, ‖h y * (Complex.I * (c : ℂ) * p y * q y).re‖ ∂D.measure ≤
        |(c : ℝ)| * ySupNorm D p * yNorm D h * yNorm D q := by
  have hdom : Integrable (fun y ↦ ‖p y‖ * ‖h y‖ * ‖q y‖) D.measure := by
    refine ((hh.norm.integrable_mul hq.norm).const_mul (ySupNorm D p)).mono'
      ((hp.aestronglyMeasurable.norm.mul hh.aestronglyMeasurable.norm).mul
        hq.aestronglyMeasurable.norm) ?_
    filter_upwards [ae_norm_le_ySupNorm hp] with y hy
    rw [Real.norm_of_nonneg (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_right hy (by positivity)
  have hmeas : AEStronglyMeasurable (fun y ↦ h y * (Complex.I * (c : ℂ) * p y * q y).re)
      D.measure := hh.aestronglyMeasurable.mul (Complex.continuous_re.comp_aestronglyMeasurable
    ((aestronglyMeasurable_const.mul hp.aestronglyMeasurable).mul hq.aestronglyMeasurable))
  have hpt : ∀ y : ℝ,
      ‖h y * (Complex.I * (c : ℂ) * p y * q y).re‖ ≤ |(c : ℝ)| * (‖p y‖ * ‖h y‖ * ‖q y‖) :=
    fun y ↦ by
      have hre : |(Complex.I * (c : ℂ) * p y * q y).re| ≤ |(c : ℝ)| * (‖p y‖ * ‖q y‖) :=
        (Complex.abs_re_le_norm _).trans_eq (by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]; ring)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left hre (abs_nonneg _)).trans_eq (by rw [Real.norm_eq_abs]; ring)
  refine ⟨(hdom.const_mul |(c : ℝ)|).mono' hmeas (ae_of_all _ hpt), ?_⟩
  calc ∫ y, ‖h y * (Complex.I * (c : ℂ) * p y * q y).re‖ ∂D.measure
      ≤ ∫ y, |(c : ℝ)| * (‖p y‖ * ‖h y‖ * ‖q y‖) ∂D.measure :=
          integral_mono ((hdom.const_mul |(c : ℝ)|).mono' hmeas.norm (ae_of_all _ fun y ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt y))
            (hdom.const_mul |(c : ℝ)|) hpt
    _ = |(c : ℝ)| * ∫ y, ‖p y‖ * ‖h y‖ * ‖q y‖ ∂D.measure := integral_const_mul _ _
    _ ≤ |(c : ℝ)| * (ySupNorm D p * yNorm D h * yNorm D q) :=
          mul_le_mul_of_nonneg_left (integral_norm_mul_three_le hp hh hq) (abs_nonneg _)
    _ = _ := by ring

private theorem abs_integral_mul_tsum_re_le {D : VerticalDomain} {h : ℝ → ℝ}
    {T : {l : ℤ // l ≠ 0} → ℝ → ℂ} {A₁ B₁ A₂ B₂ : {l : ℤ // l ≠ 0} → ℝ}
    (hh_nn : 0 ≤ yNorm D h) (hT_sum : ∀ y : ℝ, Summable fun l ↦ T l y)
    (hT_int : ∀ l, Integrable (fun y ↦ h y * (T l y).re) D.measure)
    (hbound : ∀ l, ∫ y, ‖h y * (T l y).re‖ ∂D.measure ≤ yNorm D h * (A₁ l * B₁ l + A₂ l * B₂ l))
    (hA₁ : ∀ l, 0 ≤ A₁ l) (hB₁ : ∀ l, 0 ≤ B₁ l)
    (hA₂ : ∀ l, 0 ≤ A₂ l) (hB₂ : ∀ l, 0 ≤ B₂ l)
    (hA₁2 : Summable fun l ↦ A₁ l ^ 2) (hB₁2 : Summable fun l ↦ B₁ l ^ 2)
    (hA₂2 : Summable fun l ↦ A₂ l ^ 2) (hB₂2 : Summable fun l ↦ B₂ l ^ 2) :
    |∫ y, h y * (∑' l, T l y).re ∂D.measure| ≤
      yNorm D h * (Real.sqrt (∑' l, A₁ l ^ 2) * Real.sqrt (∑' l, B₁ l ^ 2) +
        Real.sqrt (∑' l, A₂ l ^ 2) * Real.sqrt (∑' l, B₂ l ^ 2)) := by
  have hcs1 := tsum_cauchySchwarz_nonzero hA₁ hB₁ hA₁2 hB₁2
  have hcs2 := tsum_cauchySchwarz_nonzero hA₂ hB₂ hA₂2 hB₂2
  have hsum_ab := (hcs1.1.add hcs2.1).mul_left (yNorm D h)
  have hsum_norm : Summable fun l ↦ ∫ y, ‖h y * (T l y).re‖ ∂D.measure :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbound hsum_ab
  have hpt : (fun y ↦ h y * (∑' l, T l y).re) = fun y ↦ ∑' l, h y * (T l y).re := funext fun y ↦ by
    rw [← (Complex.hasSum_re (hT_sum y).hasSum).tsum_eq,
      tsum_mul_left (a := h y) (f := fun l ↦ (T l y).re)]
  have hexch := MeasureTheory.integral_tsum_of_summable_integral_norm hT_int hsum_norm
  have hsum_int : Summable fun l ↦ ‖∫ y, h y * (T l y).re ∂D.measure‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun l ↦ norm_integral_le_integral_norm _) hsum_norm
  rw [hpt, ← hexch]
  calc |∑' l, ∫ y, h y * (T l y).re ∂D.measure|
      ≤ ∑' l, ‖∫ y, h y * (T l y).re ∂D.measure‖ := norm_tsum_le_tsum_norm hsum_int
    _ ≤ ∑' l, ∫ y, ‖h y * (T l y).re‖ ∂D.measure :=
          Summable.tsum_mono hsum_int hsum_norm fun l ↦ norm_integral_le_integral_norm _
    _ ≤ ∑' l, yNorm D h * (A₁ l * B₁ l + A₂ l * B₂ l) :=
          Summable.tsum_mono hsum_norm hsum_ab hbound
    _ = yNorm D h * (∑' l, A₁ l * B₁ l + ∑' l, A₂ l * B₂ l) := by
          rw [tsum_mul_left, Summable.tsum_add hcs1.1 hcs2.1]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hcs1.2 hcs2.2) hh_nn

private theorem summable_neg_and_tsum_eq {m : ℝ} {G : ℤ → ℝ}
    (hG : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * G k.1) :
    Summable (fun l : {l : ℤ // l ≠ 0} ↦ |(l.1 : ℝ)| ^ (2 * m) * G (-l.1)) ∧
      ∑' l : {l : ℤ // l ≠ 0}, |(l.1 : ℝ)| ^ (2 * m) * G (-l.1) =
        ∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * G k.1 := by
  have hcomp : (fun l : {l : ℤ // l ≠ 0} ↦ |(l.1 : ℝ)| ^ (2 * m) * G (-l.1)) =
      (fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * G k.1) ∘ negNZEquiv := by
    ext l; rw [Function.comp_apply, negNZEquiv_coe, Int.cast_neg, abs_neg]
  rw [hcomp]
  exact ⟨negNZEquiv.summable_iff.mpr hG,
    negNZEquiv.tsum_eq fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * G k.1⟩

private theorem summable_const_mul_sqrt_sq {c : ℝ} {G : {l : ℤ // l ≠ 0} → ℝ}
    (hc : 0 ≤ c) (hG_nn : ∀ l, 0 ≤ G l) (hG_sum : Summable G) :
    Summable (fun l ↦ (c * Real.sqrt (G l)) ^ 2) ∧
      Real.sqrt (∑' l, (c * Real.sqrt (G l)) ^ 2) = c * Real.sqrt (∑' l, G l) := by
  have heq : (fun l ↦ (c * Real.sqrt (G l)) ^ 2) = fun l ↦ c ^ 2 * G l := funext fun l ↦ by
    rw [mul_pow, Real.sq_sqrt (hG_nn l)]
  rw [heq, tsum_mul_left, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  exact ⟨hG_sum.mul_left _, rfl⟩

theorem tsum_flux_single_bound {D : VerticalDomain} {h : ℝ → ℝ}
    (hh : MemLp h 2 D.measure) {p q : {l : ℤ // l ≠ 0} → ℝ → ℂ}
    (hp : ∀ l, MemLp (p l) ⊤ D.measure) (hq : ∀ l, MemLp (q l) 2 D.measure)
    (hT_sum : ∀ y : ℝ, Summable fun l ↦ Complex.I * (l.1 : ℂ) * p l y * q l y)
    {A B : {l : ℤ // l ≠ 0} → ℝ}
    (hb : ∀ l, |(l.1 : ℝ)| * ySupNorm D (p l) * yNorm D (q l) ≤ A l * B l)
    (hA : ∀ l, 0 ≤ A l) (hB : ∀ l, 0 ≤ B l)
    (hA2 : Summable fun l ↦ A l ^ 2) (hB2 : Summable fun l ↦ B l ^ 2) :
    |∫ y, h y * (∑' l : {l : ℤ // l ≠ 0},
        Complex.I * (l.1 : ℂ) * p l y * q l y).re ∂D.measure| ≤
      yNorm D h * (Real.sqrt (∑' l, A l ^ 2) * Real.sqrt (∑' l, B l ^ 2)) := by
  have hbd : ∀ l, ∫ y, ‖h y * (Complex.I * (l.1 : ℂ) * p l y * q l y).re‖ ∂D.measure ≤
      yNorm D h * (A l * B l + 0 * 0) := fun l ↦ by
    rw [mul_zero, add_zero]
    calc ∫ y, ‖h y * (Complex.I * (l.1 : ℂ) * p l y * q l y).re‖ ∂D.measure
        ≤ |(l.1 : ℝ)| * ySupNorm D (p l) * yNorm D h * yNorm D (q l) :=
            (integrable_mul_I_mul_re l.1 hh (hp l) (hq l)).2
      _ = yNorm D h * (|(l.1 : ℝ)| * ySupNorm D (p l) * yNorm D (q l)) := by ring
      _ ≤ yNorm D h * (A l * B l) := mul_le_mul_of_nonneg_left (hb l) (yNorm_nonneg D h)
  have hz2 : Summable fun _ : {l : ℤ // l ≠ 0} ↦ (0 : ℝ) ^ 2 := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, summable_zero]
  have hcs := abs_integral_mul_tsum_re_le (T := fun l y ↦ Complex.I * (l.1 : ℂ) * p l y * q l y)
      (A₁ := A) (B₁ := B) (A₂ := fun _ ↦ 0) (B₂ := fun _ ↦ 0) (yNorm_nonneg D h) hT_sum
      (fun l ↦ (integrable_mul_I_mul_re l.1 hh (hp l) (hq l)).1) hbd hA hB (fun _ ↦ le_rfl)
      (fun _ ↦ le_rfl) hA2 hB2 hz2 hz2
  have hts0 : ∑' _ : {l : ℤ // l ≠ 0}, (0 : ℝ) ^ 2 = 0 := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, tsum_zero]
  rw [hts0, Real.sqrt_zero, mul_zero, add_zero] at hcs
  exact hcs

theorem tsum_flux_pair_scaled {D : VerticalDomain} {m c₁ c₂ : ℝ} {h : ℝ → ℝ}
    (hh : MemLp h 2 D.measure) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    {p₁ p₂ q₁ q₂ : {l : ℤ // l ≠ 0} → ℝ → ℂ}
    (hp₁ : ∀ l, MemLp (p₁ l) ⊤ D.measure) (hp₂ : ∀ l, MemLp (p₂ l) ⊤ D.measure)
    (hq₁ : ∀ l, MemLp (q₁ l) 2 D.measure) (hq₂ : ∀ l, MemLp (q₂ l) 2 D.measure)
    (hT_sum : ∀ y : ℝ, Summable fun l ↦
      Complex.I * (l.1 : ℂ) * p₁ l y * q₁ l y + Complex.I * (l.1 : ℂ) * p₂ l y * q₂ l y)
    (X₁ Y₁ X₂ Y₂ : ℤ → ℝ)
    (hX₁ : ∀ k ≠ 0, 0 ≤ X₁ k) (hY₁ : ∀ k ≠ 0, 0 ≤ Y₁ k)
    (hX₂ : ∀ k ≠ 0, 0 ≤ X₂ k) (hY₂ : ∀ k ≠ 0, 0 ≤ Y₂ k)
    (hX₁s : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * X₁ k.1)
    (hY₁s : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * Y₁ k.1)
    (hX₂s : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * X₂ k.1)
    (hY₂s : Summable fun k : {k : ℤ // k ≠ 0} ↦ |(k.1 : ℝ)| ^ (2 * m) * Y₂ k.1)
    (hb₁ : ∀ l : {l : ℤ // l ≠ 0}, |(l.1 : ℝ)| * ySupNorm D (p₁ l) * yNorm D (q₁ l) ≤
      (c₁ * Real.sqrt (|(l.1 : ℝ)| ^ (2 * m) * X₁ l.1)) *
        Real.sqrt (|(l.1 : ℝ)| ^ (2 * m) * Y₁ (-l.1)))
    (hb₂ : ∀ l : {l : ℤ // l ≠ 0}, |(l.1 : ℝ)| * ySupNorm D (p₂ l) * yNorm D (q₂ l) ≤
      (c₂ * Real.sqrt (|(l.1 : ℝ)| ^ (2 * m) * X₂ l.1)) *
        Real.sqrt (|(l.1 : ℝ)| ^ (2 * m) * Y₂ (-l.1))) :
    |∫ y, h y * (∑' l : {l : ℤ // l ≠ 0},
        (Complex.I * (l.1 : ℂ) * p₁ l y * q₁ l y +
          Complex.I * (l.1 : ℂ) * p₂ l y * q₂ l y)).re ∂D.measure| ≤
      yNorm D h *
        (c₁ * Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * X₁ k.1) *
            Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * Y₁ k.1) +
          c₂ * Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * X₂ k.1) *
            Real.sqrt (∑' k : {k : ℤ // k ≠ 0}, |(k.1 : ℝ)| ^ (2 * m) * Y₂ k.1)) := by
  let A₁ : {l : ℤ // l ≠ 0} → ℝ := fun l ↦ c₁ * Real.sqrt (|(l.1 : ℝ)| ^ (2 * m) * X₁ l.1)
  let B₁ : {l : ℤ // l ≠ 0} → ℝ := fun l ↦ Real.sqrt (|(l.1 : ℝ)| ^ (2 * m) * Y₁ (-l.1))
  let A₂ : {l : ℤ // l ≠ 0} → ℝ := fun l ↦ c₂ * Real.sqrt (|(l.1 : ℝ)| ^ (2 * m) * X₂ l.1)
  let B₂ : {l : ℤ // l ≠ 0} → ℝ := fun l ↦ Real.sqrt (|(l.1 : ℝ)| ^ (2 * m) * Y₂ (-l.1))
  let T : {l : ℤ // l ≠ 0} → ℝ → ℂ := fun l y ↦
    Complex.I * (l.1 : ℂ) * p₁ l y * q₁ l y + Complex.I * (l.1 : ℂ) * p₂ l y * q₂ l y
  have hY₁n := summable_neg_and_tsum_eq hY₁s
  have hY₂n := summable_neg_and_tsum_eq hY₂s
  have hA₁ := summable_const_mul_sqrt_sq hc₁
    (fun l : {l : ℤ // l ≠ 0} ↦ mul_nonneg (by positivity) (hX₁ l.1 l.2)) hX₁s
  have hB₁ := summable_const_mul_sqrt_sq zero_le_one
    (fun l : {l : ℤ // l ≠ 0} ↦ mul_nonneg (by positivity) (hY₁ _ (neg_ne_zero.mpr l.2))) hY₁n.1
  have hA₂ := summable_const_mul_sqrt_sq hc₂
    (fun l : {l : ℤ // l ≠ 0} ↦ mul_nonneg (by positivity) (hX₂ l.1 l.2)) hX₂s
  have hB₂ := summable_const_mul_sqrt_sq zero_le_one
    (fun l : {l : ℤ // l ≠ 0} ↦ mul_nonneg (by positivity) (hY₂ _ (neg_ne_zero.mpr l.2))) hY₂n.1
  simp only [one_mul] at hB₁ hB₂
  have hTint : ∀ l, Integrable (fun y ↦ h y * (T l y).re) D.measure := fun l ↦
    ((integrable_mul_I_mul_re l.1 hh (hp₁ l) (hq₁ l)).1.add
      (integrable_mul_I_mul_re l.1 hh (hp₂ l) (hq₂ l)).1).congr
      (ae_of_all _ fun y ↦ by simp only [T, Pi.add_apply, Complex.add_re, mul_add])
  have hTbd : ∀ l, ∫ y, ‖h y * (T l y).re‖ ∂D.measure ≤
      yNorm D h * (A₁ l * B₁ l + A₂ l * B₂ l) := fun l ↦ by
    have hi1 := integrable_mul_I_mul_re l.1 hh (hp₁ l) (hq₁ l)
    have hi2 := integrable_mul_I_mul_re l.1 hh (hp₂ l) (hq₂ l)
    have htri : ∫ y, ‖h y * (T l y).re‖ ∂D.measure ≤
        ∫ y, ‖h y * (Complex.I * (l.1 : ℂ) * p₁ l y * q₁ l y).re‖ ∂D.measure +
        ∫ y, ‖h y * (Complex.I * (l.1 : ℂ) * p₂ l y * q₂ l y).re‖ ∂D.measure := by
      rw [← integral_add hi1.1.norm hi2.1.norm]
      refine integral_mono (hTint l).norm (hi1.1.norm.add hi2.1.norm) fun y ↦ ?_
      dsimp only [T]; rw [Complex.add_re, mul_add]; exact norm_add_le _ _
    exact (htri.trans ((add_le_add hi1.2 hi2.2).trans_eq (by ring))).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hb₁ l) (hb₂ l)) (yNorm_nonneg D h))
  have hcs := abs_integral_mul_tsum_re_le (T := T) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    (yNorm_nonneg D h) hT_sum hTint hTbd (fun _ ↦ by dsimp [A₁]; positivity)
    (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ by dsimp [A₂]; positivity)
    (fun _ ↦ Real.sqrt_nonneg _) hA₁.1 hB₁.1 hA₂.1 hB₂.1
  rw [hA₁.2, hB₁.2, hA₂.2, hB₂.2, hY₁n.2, hY₂n.2] at hcs
  change |∫ y, h y * (∑' l, T l y).re ∂D.measure| ≤ _
  exact hcs.trans_eq (by ring)

theorem timeDiffL2Real_deriv_re {D : VerticalDomain} {f : ℝ → ℝ → ℝ}
    (hf : TimeDiffL2Real D f) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun y ↦ deriv (fun s ↦ f s y) t) 2 D.measure ∧
      (∀ y : ℝ, DifferentiableAt ℝ (fun s ↦ f s y) t) := by
  rw [timeDiffL2Real_def] at hf
  have hdiff : ∀ y : ℝ, DifferentiableAt ℝ (fun s ↦ f s y) t := fun y ↦
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf.diffAt_t t ht y).hasDerivAt).differentiableAt
  have heq : (fun y ↦ deriv (fun s ↦ f s y) t) =
      Complex.reCLM ∘ (fun y ↦ deriv (fun s ↦ (f s y : ℂ)) t) := funext fun y ↦
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf.diffAt_t t ht y).hasDerivAt).deriv
  exact ⟨heq ▸ Complex.reCLM.comp_memLp' (hf.memLp_dt t ht), hdiff⟩

theorem deriv_eq_of_eqOn_domainSet_real (D : VerticalDomain) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Differentiable ℝ g₁) (hg₂ : Differentiable ℝ g₂)
    (heq : ∀ y ∈ D.domainSet, g₁ y = g₂ y) {y : ℝ} (hy : y ∈ D.domainSet) :
    deriv g₁ y = deriv g₂ y := by
  have hU := D.uniqueDiffOn_domainSet y hy
  rw [← (hg₁ y).derivWithin hU, ← (hg₂ y).derivWithin hU]
  exact derivWithin_congr heq (heq y hy)

theorem yNorm_le_sqrt_rpow {D : VerticalDomain} {E : Type*} [NormedAddCommGroup E]
    {α r p q C F : ℝ} (hα : 0 < α) (hr : 0 < r) (hC : 0 ≤ C) (hF : 0 ≤ F) {g : ℝ → E}
    (hle : α ^ (2 * p) * r ^ (2 * q) * yNormSq D g ≤ C * F) :
    yNorm D g ≤ Real.sqrt C * α ^ (-p) * r ^ (-q) * Real.sqrt F := by
  have hrpow : ∀ {x : ℝ} (hx : 0 ≤ x) (s : ℝ), (x ^ s) ^ 2 = x ^ (2 * s) := fun hx s ↦ by
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hx, mul_comm]
  rw [← Real.sqrt_sq (yNorm_nonneg D g)]
  refine (Real.sqrt_le_sqrt (y := (Real.sqrt C * α ^ (-p) * r ^ (-q) * Real.sqrt F) ^ 2)
    ?_).trans_eq (Real.sqrt_sq (by positivity))
  rw [sq_yNorm, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC, Real.sq_sqrt hF,
    hrpow hα.le _, hrpow hr.le _]
  have hp0 : α ^ (2 * p) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
  have hq0 : r ^ (2 * q) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have h1 : yNormSq D g = α ^ (2 * (-p)) * r ^ (2 * (-q)) *
      (α ^ (2 * p) * r ^ (2 * q) * yNormSq D g) := by
    rw [show (2 : ℝ) * (-p) = -(2 * p) by ring, show (2 : ℝ) * (-q) = -(2 * q) by ring,
      Real.rpow_neg hα.le, Real.rpow_neg hr.le]; field_simp
  rw [h1]; exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)

theorem yNorm_neg_le_sqrt_rpow {D : VerticalDomain} {α p q C : ℝ} {F : ℤ → ℝ}
    (hα : 0 < α) (hC : 0 ≤ C) (hF : ∀ k : ℤ, k ≠ 0 → 0 ≤ F k) {g : ℤ → ℝ → ℂ}
    (l : {l : ℤ // l ≠ 0})
    (hle : ∀ k : ℤ, k ≠ 0 → α ^ (2 * p) * |(k : ℝ)| ^ (2 * q) * yNormSq D (g k) ≤ C * F k) :
    yNorm D (g (-l.1)) ≤ Real.sqrt C * α ^ (-p) * |(l.1 : ℝ)| ^ (-q) * Real.sqrt (F (-l.1)) := by
  have hl' := neg_ne_zero.mpr l.2
  simpa [Int.cast_neg, abs_neg] using yNorm_le_sqrt_rpow hα (abs_pos.mpr (Int.cast_ne_zero.mpr hl'))
    hC (hF _ hl') (hle (-l.1) hl')

theorem yNorm_add_le_real {D : VerticalDomain} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 D.measure) (hf₂ : MemLp f₂ 2 D.measure) :
    yNorm D (fun y ↦ f₁ y + f₂ y) ≤ yNorm D f₁ + yNorm D f₂ := by
  rw [← Real.sqrt_sq (add_nonneg (yNorm_nonneg D f₁) (yNorm_nonneg D f₂)), yNorm_def]
  refine Real.sqrt_le_sqrt ?_
  have h1' : Integrable (fun y ↦ f₁ y ^ 2) D.measure := by
    simpa [Real.norm_eq_abs, sq_abs] using integrable_norm_sq_of_memLp hf₁
  have h2' : Integrable (fun y ↦ f₂ y ^ 2) D.measure := by
    simpa [Real.norm_eq_abs, sq_abs] using integrable_norm_sq_of_memLp hf₂
  have h12 := (integrable_mul_of_memLp_real hf₁ hf₂).const_mul 2
  have hadd : Integrable (fun y ↦ f₁ y ^ 2 + 2 * (f₁ y * f₂ y)) D.measure := h1'.add h12
  have hsq : yNormSq D (fun y ↦ f₁ y + f₂ y) =
      yNormSq D f₁ + 2 * ∫ y, f₁ y * f₂ y ∂D.measure + yNormSq D f₂ := by
    rw [yNormSq_def, yNormSq_def, yNormSq_def]; simp_rw [Real.norm_eq_abs, sq_abs]
    have hpt : (fun y ↦ (f₁ y + f₂ y) ^ 2) = fun y ↦ (f₁ y ^ 2 + 2 * (f₁ y * f₂ y)) + f₂ y ^ 2 :=
      funext fun y ↦ by ring
    rw [hpt, integral_add hadd h2', integral_add h1' h12, integral_const_mul]
  have hcs := (le_abs_self _).trans (abs_integral_mul_le_yNorm_mul_yNorm hf₁ hf₂)
  calc yNormSq D (fun y ↦ f₁ y + f₂ y)
      = yNorm D f₁ ^ 2 + 2 * ∫ y, f₁ y * f₂ y ∂D.measure + yNorm D f₂ ^ 2 := by
          rw [hsq, sq_yNorm, sq_yNorm]
    _ ≤ yNorm D f₁ ^ 2 + 2 * (yNorm D f₁ * yNorm D f₂) + yNorm D f₂ ^ 2 := by gcongr
    _ = (yNorm D f₁ + yNorm D f₂) ^ 2 := by ring

/-! ### 3. Channel Mean-Zero Poincaré `\eqref{3.10}` -/

private theorem integral_channel_eq_interval (f : ℝ → ℝ) :
    ∫ y, f y ∂VerticalDomain.channel.measure = ∫ y in (-1 : ℝ)..1, f y := by
  rw [VerticalDomain.measure_def, VerticalDomain.domainSet_channel,
    setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private theorem channel_diff_sq_le {h : ℝ → ℝ} (hd : Differentiable ℝ h)
    (hdy : MemLp (dyFun h) 2 VerticalDomain.channel.measure)
    {x y : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    (h x - h y) ^ 2 ≤ |x - y| * yNormSq .channel (dyFun h) := by
  wlog hxy : y ≤ x
  · rw [abs_sub_comm, show (h x - h y) ^ 2 = (h y - h x) ^ 2 by ring]
    exact this hd hdy hy hx (le_of_not_ge hxy)
  have hsub : Set.Ioc y x ⊆ Set.Icc (-1 : ℝ) 1 := fun z hz ↦ ⟨hy.1.trans hz.1.le, hz.2.trans hx.2⟩
  have hdy_Icc : MemLp (dyFun h) 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
    have h1 := hdy; rwa [VerticalDomain.measure_def, VerticalDomain.domainSet_channel] at h1
  have hint_intv : IntervalIntegrable (deriv h) volume y x := by
    have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
      isFiniteMeasure_restrict.mpr (by simp)
    rw [← show dyFun h = deriv h from funext (dyFun_apply h),
      intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
    exact IntegrableOn.mono_set (hdy_Icc.integrable one_le_two) hsub
  have hint_eq : h x - h y = ∫ z in Set.Ioc y x, dyFun h z := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ (hd z).hasDerivAt) hint_intv,
      intervalIntegral.integral_of_le hxy]; simp_rw [dyFun_apply]
  have hfin_sub : IsFiniteMeasure (volume.restrict (Set.Ioc y x)) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hsub).trans_lt (by simp)).ne
  have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (memLp_const (1 : ℝ) (μ := volume.restrict (Set.Ioc y x)) :
      MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2) _)
    (by
      simpa only [ENNReal.ofReal_ofNat] using
        hdy_Icc.mono_measure (Measure.restrict_mono hsub le_rfl))
  simp only [Real.norm_of_nonneg zero_le_one, one_pow, one_mul, Real.rpow_two,
    integral_const, smul_eq_mul, mul_one, ← Real.sqrt_eq_rpow] at hcs
  rw [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_real_Ioc_of_le hxy] at hcs
  have hnorm : |h x - h y| ≤ Real.sqrt (x - y) * Real.sqrt (∫ z in Set.Ioc y x, ‖dyFun h z‖ ^ 2) :=
    ((by rw [hint_eq]; exact norm_integral_le_integral_norm (f := dyFun h) :
      |h x - h y| ≤ ∫ z in Set.Ioc y x, ‖dyFun h z‖)).trans hcs
  have hsq : (h x - h y) ^ 2 ≤ (x - y) * ∫ z in Set.Ioc y x, ‖dyFun h z‖ ^ 2 := by
    calc (h x - h y) ^ 2 = |h x - h y| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt (x - y) * Real.sqrt (∫ z in Set.Ioc y x, ‖dyFun h z‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hnorm 2
      _ = (x - y) * ∫ z in Set.Ioc y x, ‖dyFun h z‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hxy),
              Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)]
  have hint_sq_Icc : IntegrableOn (fun z ↦ ‖dyFun h z‖ ^ 2) (Set.Icc (-1) 1) volume := by
    have hsq0 := integrable_norm_sq_of_memLp hdy
    rwa [VerticalDomain.measure_def, VerticalDomain.domainSet_channel] at hsq0
  have hmono : ∫ z in Set.Ioc y x, ‖dyFun h z‖ ^ 2 ≤ yNormSq .channel (dyFun h) := by
    rw [yNormSq_def, VerticalDomain.measure_def, VerticalDomain.domainSet_channel]
    exact setIntegral_mono_set hint_sq_Icc (ae_of_all _ fun _ ↦ sq_nonneg _) hsub.eventuallySubset
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
  exact hsq.trans (mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hxy))

/-- Mean-zero channel Poincaré inequality `‖h‖²_{L²[-1,1]} ≤ (2 / 3) ‖∂_y h‖²_{L²[-1,1]}`. -/
theorem yNormSq_channel_le_of_integral_zero {h : ℝ → ℝ} (hd : Differentiable ℝ h)
    (hdy : MemLp (dyFun h) 2 VerticalDomain.channel.measure)
    (hmean : ∫ y, h y ∂VerticalDomain.channel.measure = 0) :
    yNormSq .channel h ≤ (2 / 3 : ℝ) * yNormSq .channel (dyFun h) := by
  set H : ℝ := yNormSq .channel h
  set D : ℝ := yNormSq .channel (dyFun h)
  have hmean' : ∫ y in (-1 : ℝ)..1, h y = 0 := by rwa [← integral_channel_eq_interval]
  have hH_eq : ∫ y in (-1 : ℝ)..1, h y ^ 2 = H := by
    dsimp only [H]; rw [← integral_channel_eq_interval, yNormSq_def]
    congr 1; ext y; rw [Real.norm_eq_abs, sq_abs]
  have hi_h : IntervalIntegrable h volume (-1) 1 := hd.continuous.intervalIntegrable _ _
  have hi_h2 : IntervalIntegrable (fun y ↦ h y ^ 2) volume (-1) 1 :=
    (hd.continuous.pow 2).intervalIntegrable _ _
  have habs_int : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∫ y in (-1 : ℝ)..1, |x - y| = 1 + x ^ 2 := fun x hx ↦ by
    have hci : Continuous fun y : ℝ ↦ |x - y| := by fun_prop
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hci.intervalIntegrable (-1) x) (hci.intervalIntegrable x 1)
    have hl : ∫ y in (-1 : ℝ)..x, |x - y| = ∫ y in (-1 : ℝ)..x, (x - y) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le hx.1] at hy; exact abs_of_nonneg (sub_nonneg.mpr hy.2)
    have hr : ∫ y in x..1, |x - y| = ∫ y in x..1, (y - x) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le hx.2] at hy; rw [abs_of_nonpos (sub_nonpos.mpr hy.1)]; ring
    have hp1 : ∀ z, HasDerivAt (fun w : ℝ ↦ x * w - (1 / 2 : ℝ) * (w * w)) (x - z) z := fun z ↦
      (((hasDerivAt_id z).const_mul x).sub
        (((hasDerivAt_id z).mul (hasDerivAt_id z)).const_mul (1 / 2 : ℝ))).congr_deriv
        (by simp; ring)
    have hp2 : ∀ z, HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * (w * w) - x * w) (z - x) z := fun z ↦
      ((((hasDerivAt_id z).mul (hasDerivAt_id z)).const_mul (1 / 2 : ℝ)).sub
        ((hasDerivAt_id z).const_mul x)).congr_deriv (by simp; ring)
    rw [← hadj, hl, hr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hp1 z)
        ((continuous_const.sub continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hp2 z)
        ((continuous_id.sub continuous_const).intervalIntegrable _ _)]; ring
  have hpt : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 2 * h x ^ 2 + H ≤ (1 + x ^ 2) * D := fun x hx ↦ by
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
      (((continuous_const.sub hd.continuous).pow 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun y : ℝ ↦ |x - y| * D).intervalIntegrable _ _)
      fun y hy ↦ channel_diff_sq_le hd hdy hx hy
    have hsplit : ∫ y in (-1 : ℝ)..1, (((fun _ : ℝ ↦ h x) - h) ^ 2) y =
        ∫ y in (-1 : ℝ)..1, ((h x ^ 2 - 2 * h x * h y) + h y ^ 2) :=
      intervalIntegral.integral_congr fun y _ ↦ by simp only [Pi.pow_apply, Pi.sub_apply]; ring
    rw [hsplit, intervalIntegral.integral_add
        (intervalIntegrable_const.sub (hi_h.const_mul (2 * h x))) hi_h2,
      intervalIntegral.integral_sub intervalIntegrable_const (hi_h.const_mul (2 * h x)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hmean', mul_zero,
      sub_zero, hH_eq, intervalIntegral.integral_mul_const (f := fun y ↦ |x - y|),
      habs_int x hx] at hm
    simp only [smul_eq_mul] at hm; linarith
  have htot := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 : ℝ) ≤ 1)
    ((hi_h2.const_mul 2).add intervalIntegrable_const)
    ((by fun_prop : Continuous fun x : ℝ ↦ (1 + x ^ 2) * D).intervalIntegrable _ _) hpt
  have hpx : ∀ z, HasDerivAt (fun w : ℝ ↦ w + (1 / 3 : ℝ) * (w * (w * w))) (1 + z ^ 2) z :=
    fun z ↦ ((hasDerivAt_id z).add ((((hasDerivAt_id z).mul
      ((hasDerivAt_id z).mul (hasDerivAt_id z)))).const_mul (1 / 3 : ℝ))).congr_deriv
      (by simp; ring)
  rw [intervalIntegral.integral_add (hi_h2.const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, hH_eq, intervalIntegral.integral_const,
    intervalIntegral.integral_mul_const (f := fun x : ℝ ↦ 1 + x ^ 2),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hpx z)
      ((by fun_prop : Continuous fun z : ℝ ↦ 1 + z ^ 2).intervalIntegrable _ _)] at htot
  simp only [smul_eq_mul] at htot; linarith

theorem zeroOmegaDissipation_nonneg_of_nonneg {D : VerticalDomain} {α : ℝ} (hα : 0 ≤ α)
    (g : ℝ → ℝ) : 0 ≤ zeroOmegaDissipation D α g := by
  rw [zeroOmegaDissipation_def]
  positivity [yNormSq_nonneg D (dyFun g), yNormSq_nonneg D (fun y ↦ y * dyyFun g y),
    yNormSq_nonneg D (dyyFun g)]

private theorem two_mul_delta_kappa_energy_le {α κ δ₀ : ℝ} (hα : 0 < α)
    (hκα : κ ≤ α) (hδ₀ : 0 ≤ δ₀) {g : ℝ → ℝ} (reg : ZeroModeRegular .channel g) :
    2 * δ₀ * κ * zeroOmegaEnergy .channel α g ≤ δ₀ * zeroOmegaDissipation .channel α g := by
  have h1 : 2 * yNormSq .channel g ≤ yNormSq .channel (dyFun g) := by
    linarith [yNormSq_channel_le_of_bdry_zero_real reg.diff_g reg.memLp_dy reg.bdry_zero]
  have h2 : yNormSq .channel (fun y ↦ y * dyFun g y) ≤ yNormSq .channel (dyFun g) := by
    have hi1 := integrable_norm_sq_of_memLp reg.memLp_y_dy
    have hi2 := integrable_norm_sq_of_memLp reg.memLp_dy
    rw [VerticalDomain.measure_def, VerticalDomain.domainSet_channel] at hi1 hi2
    rw [yNormSq_def, yNormSq_def, VerticalDomain.measure_def, VerticalDomain.domainSet_channel]
    refine setIntegral_mono_on hi1 hi2 measurableSet_Icc fun y hy ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hy.1, hy.2])
  have hmean : ∫ y, dyFun g y ∂VerticalDomain.channel.measure = 0 := by
    have hdy_eq : dyFun g = deriv g := funext (dyFun_apply g)
    have hfin : IsFiniteMeasure VerticalDomain.channel.measure :=
      VerticalDomain.measure_def .channel ▸
        VerticalDomain.domainSet_channel ▸ isFiniteMeasure_restrict.mpr (by simp)
    rw [hdy_eq, integral_deriv_channel reg.diff_g (hdy_eq ▸ reg.memLp_dy.integrable one_le_two),
      reg.bdry_zero 1 (by simp), reg.bdry_zero (-1) (by simp), sub_self]
  have h3 : yNormSq .channel (dyFun g) ≤ (2 / 3 : ℝ) * yNormSq .channel (dyyFun g) := by
    have h := yNormSq_channel_le_of_integral_zero reg.diff_dy (dyFun_dyFun g ▸ reg.memLp_dyy) hmean
    rwa [dyFun_dyFun] at h
  have hα32 : α * α ^ (1 / 2 : ℝ) = α ^ (3 / 2 : ℝ) := by
    conv_lhs => lhs; rw [← Real.rpow_one α]
    rw [← Real.rpow_add hα]; norm_num
  have h2α : 2 * α * zeroOmegaEnergy .channel α g ≤ zeroOmegaDissipation .channel α g := by
    rw [zeroOmegaEnergy_def, zeroOmegaDissipation_def]
    have hA : (1 / 2 : ℝ) * (α * (2 * yNormSq .channel g +
        yNormSq .channel (fun y ↦ y * dyFun g y))) ≤ α * yNormSq .channel (dyFun g) := by
      have hs : 2 * yNormSq .channel g + yNormSq .channel (fun y ↦ y * dyFun g y) ≤
          2 * yNormSq .channel (dyFun g) := (add_le_add h1 h2).trans_eq (two_mul _).symm
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hα.le) (by norm_num)).trans_eq
        (by ring)
    have hB : (1 / 2 : ℝ) * (α * (2 * α ^ (1 / 2 : ℝ) * yNormSq .channel (dyFun g))) ≤
        (2 / 3 : ℝ) * (α ^ (3 / 2 : ℝ) * yNormSq .channel (dyyFun g)) := by
      have hm := mul_le_mul_of_nonneg_left h3
        (mul_nonneg hα.le (Real.rpow_nonneg hα.le (1 / 2 : ℝ)))
      rw [← hα32]
      calc (1 / 2 : ℝ) * (α * (2 * α ^ (1 / 2 : ℝ) * yNormSq .channel (dyFun g)))
          = α * α ^ (1 / 2 : ℝ) * yNormSq .channel (dyFun g) := by ring
        _ ≤ α * α ^ (1 / 2 : ℝ) * ((2 / 3 : ℝ) * yNormSq .channel (dyyFun g)) := hm
        _ = (2 / 3 : ℝ) * (α * α ^ (1 / 2 : ℝ) * yNormSq .channel (dyyFun g)) := by ring
    have hD_part : α * yNormSq .channel (dyFun g) +
        (2 / 3 : ℝ) * (α ^ (3 / 2 : ℝ) * yNormSq .channel (dyyFun g)) ≤
        α * yNormSq .channel (dyFun g) + α * yNormSq .channel (fun y ↦ y * dyyFun g y) +
          α ^ (3 / 2 : ℝ) * yNormSq .channel (dyyFun g) := by
      have h23 : (2 / 3 : ℝ) * (α ^ (3 / 2 : ℝ) * yNormSq .channel (dyyFun g)) ≤
          α ^ (3 / 2 : ℝ) * yNormSq .channel (dyyFun g) :=
        mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg hα.le _) (yNormSq_nonneg _ _))
          (by norm_num)
      exact add_le_add (le_add_of_le_of_nonneg le_rfl
        (mul_nonneg hα.le (yNormSq_nonneg .channel (fun y ↦ y * dyyFun g y)))) h23
    calc 2 * α * ((1 / 4 : ℝ) * (2 * yNormSq .channel g +
          yNormSq .channel (fun y ↦ y * dyFun g y) +
          2 * α ^ (1 / 2 : ℝ) * yNormSq .channel (dyFun g)))
        = (1 / 2 : ℝ) * (α * (2 * yNormSq .channel g + yNormSq .channel (fun y ↦ y * dyFun g y))) +
            (1 / 2 : ℝ) * (α * (2 * α ^ (1 / 2 : ℝ) * yNormSq .channel (dyFun g))) := by ring
      _ ≤ α * yNormSq .channel (dyFun g) +
            (2 / 3 : ℝ) * (α ^ (3 / 2 : ℝ) * yNormSq .channel (dyyFun g)) := add_le_add hA hB
      _ ≤ α * yNormSq .channel (dyFun g) + α * yNormSq .channel (fun y ↦ y * dyyFun g y) +
            α ^ (3 / 2 : ℝ) * yNormSq .channel (dyyFun g) := hD_part
  have hEnn : 0 ≤ zeroOmegaEnergy .channel α g := by
    rw [zeroOmegaEnergy_def]
    positivity [yNormSq_nonneg .channel g, yNormSq_nonneg .channel (fun y ↦ y * dyFun g y),
      yNormSq_nonneg .channel (dyFun g)]
  calc 2 * δ₀ * κ * zeroOmegaEnergy .channel α g ≤ 2 * δ₀ * α * zeroOmegaEnergy .channel α g := by
        gcongr
    _ = δ₀ * (2 * α * zeroOmegaEnergy .channel α g) := by ring
    _ ≤ δ₀ * zeroOmegaDissipation .channel α g := mul_le_mul_of_nonneg_left h2α hδ₀

/-- Channel Poincaré bound `\eqref{3.10}` for the zero-mode vorticity energy `zeroOmegaEnergy`. -/
theorem two_mul_delta_kappa_zeroOmegaEnergy_le {ν μ δ₀ : ℝ}
    (hν : 0 < ν) (_hμ : 0 ≤ μ) (hδ₀ : 0 ≤ δ₀) (hδ_le : δ₀ ≤ 1 / 6) {ω₀ : ℝ → ℝ}
    (reg : ZeroModeRegular .channel ω₀) :
    2 * δ₀ * kappaMin ν μ * zeroOmegaEnergy .channel ν ω₀ ≤
      (1 / 6 : ℝ) * zeroOmegaDissipation .channel ν ω₀ :=
  (two_mul_delta_kappa_energy_le hν (by rw [kappaMin_apply]; exact min_le_left _ _)
    hδ₀ reg).trans
    (mul_le_mul_of_nonneg_right hδ_le (zeroOmegaDissipation_nonneg_of_nonneg hν.le ω₀))

/-- Channel Poincaré bound `\eqref{3.10}` for the zero-mode temperature energy `zeroThetaEnergy`. -/
theorem two_mul_delta_kappa_zeroThetaEnergy_le {ν μ δ₀ : ℝ}
    (_hν : 0 ≤ ν) (hμ : 0 < μ) (hδ₀ : 0 ≤ δ₀) (hδ_le : δ₀ ≤ 1 / 6) {θ₀ : ℝ → ℝ}
    (reg : ZeroModeRegular .channel θ₀) :
    2 * δ₀ * kappaMin ν μ * zeroThetaEnergy .channel μ θ₀ ≤
      (1 / 6 : ℝ) * zeroThetaDissipation .channel μ θ₀ := by
  rw [zeroThetaEnergy_def, zeroThetaDissipation_def, ← zeroOmegaEnergy_def,
    ← zeroOmegaDissipation_def]
  exact (two_mul_delta_kappa_energy_le hμ (by rw [kappaMin_apply]; exact min_le_right _ _)
    hδ₀ reg).trans
    (mul_le_mul_of_nonneg_right hδ_le (zeroOmegaDissipation_nonneg_of_nonneg hμ.le θ₀))

end Papers.arxiv_2610_07598
