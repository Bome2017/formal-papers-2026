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

public import Papers.arxiv_2610_07598.Functionals

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Vertical `L²(D)` / `L^∞(D)` Inner-Product Algebra and Integration by Parts

Vertical `L²(D)` inner-product algebra, Cauchy-Schwarz and `L^∞-L²-L²` trilinear estimates, and
vertical integration-by-parts identities on `ℝ`, `[0, ∞)`, and `[-1, 1]` (including finite-channel
boundary traces) for Nangao Zhang, *Stability threshold of the Poiseuille flow in 2D Navier-Stokes
Boussinesq equations* (`arXiv:2610.07598`, `arXiv:2610.07598v1`), under standard Lean axioms.

## Main declarations

* `yInner_comm`, `yInnerRe_comm`, `yInnerRe_self_eq_yNormSq`, `yInnerRe_mul_I_self`,
  `abs_yInnerRe_le_yNorm_mul_yNorm`, `ae_norm_le_ySupNorm`, `abs_yInnerRe_mul_right_le`:
  vertical `L²(D)` inner-product algebra, Cauchy-Schwarz, and `L^∞-L²-L²` trilinear bounds.
* `integral_deriv_eq_zero_of_bdry`, `yInner_dyFun_left`, `yInnerRe_dyFun_left`,
  `yInnerRe_y_mul_dyFun`, `yInnerRe_y_sq_mul_modeLap`, `yInnerRe_shear_commutator`,
  `abs_yInnerRe_modeLap_I_mul_y_dyFun_le`, `integral_y_sq_dyFun_mul_dyyy`: vertical integration by
  parts on `ℝ`, `[0, ∞)`, and `[-1, 1]`, including boundary traces on `[-1, 1]`.

## Source correspondence

Corresponds to `arXiv:2610.07598` (`arXiv:2610.07598v1`):
* Section 3, `\eqref{3.8}`.
* Section 4, `\eqref{4.4}`, `\eqref{4.5}`, `\eqref{4.9}`, `\eqref{4.48}`, `\eqref{4.50}`, and
  `\eqref{4.62}`.
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Filter Complex
open scoped Topology Interval ENNReal

/-! ### 1. Vertical `L²(D)` / `L^∞(D)` Algebra and Cauchy-Schwarz -/

private theorem memLp_conj {D : VerticalDomain} {g : ℝ → ℂ} (hg : MemLp g 2 D.measure) :
    MemLp (fun y ↦ starRingEnd ℂ (g y)) 2 D.measure :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' hg

private theorem memLp_ofReal {D : VerticalDomain} {g : ℝ → ℝ} (hg : MemLp g 2 D.measure) :
    MemLp (fun y ↦ (g y : ℂ)) 2 D.measure :=
  Complex.ofRealCLM.comp_memLp' hg

theorem integrable_mul_conj_of_memLp {D : VerticalDomain} {f g : ℝ → ℂ}
    (hf : MemLp f 2 D.measure) (hg : MemLp g 2 D.measure) :
    Integrable (fun y ↦ f y * starRingEnd ℂ (g y)) D.measure :=
  hf.integrable_mul (memLp_conj hg)

theorem integrable_mul_of_memLp_real {D : VerticalDomain} {f g : ℝ → ℝ}
    (hf : MemLp f 2 D.measure) (hg : MemLp g 2 D.measure) :
    Integrable (fun y ↦ f y * g y) D.measure :=
  hf.integrable_mul hg

theorem integrable_norm_sq_of_memLp {F : Type*} [NormedAddCommGroup F]
    {D : VerticalDomain} {f : ℝ → F} (hf : MemLp f 2 D.measure) :
    Integrable (fun y ↦ ‖f y‖ ^ 2) D.measure := by
  simp_rw [sq]
  exact hf.norm.integrable_mul hf.norm

theorem yInner_comm (D : VerticalDomain) (f g : ℝ → ℂ) :
    yInner D f g = starRingEnd ℂ (yInner D g f) := by
  rw [yInner_def, yInner_def]
  change (∫ y, f y * starRingEnd ℂ (g y) ∂D.measure) =
    Complex.conjCLE (∫ y, g y * starRingEnd ℂ (f y) ∂D.measure)
  rw [← Complex.conjCLE.integral_comp_comm]
  congr 1
  ext y
  change f y * starRingEnd ℂ (g y) = starRingEnd ℂ (g y * starRingEnd ℂ (f y))
  rw [map_mul, Complex.conj_conj, mul_comm]

theorem yInnerRe_comm (D : VerticalDomain) (f g : ℝ → ℂ) :
    yInnerRe D f g = yInnerRe D g f := by
  rw [yInnerRe_apply, yInner_comm, Complex.conj_re, yInnerRe_apply]

theorem yInner_self_eq_yNormSq (D : VerticalDomain) (f : ℝ → ℂ) :
    yInner D f f = (yNormSq D f : ℂ) := by
  rw [yInner_def, yNormSq_def, ← integral_complex_ofReal]
  congr 1
  ext y
  rw [Complex.mul_conj']
  norm_cast

theorem yInnerRe_self_eq_yNormSq (D : VerticalDomain) (f : ℝ → ℂ) :
    yInnerRe D f f = yNormSq D f := by
  rw [yInnerRe_apply, yInner_self_eq_yNormSq, Complex.ofReal_re]

@[simp]
theorem yNormSq_ofReal (D : VerticalDomain) (f : ℝ → ℝ) :
    yNormSq D (fun y ↦ (f y : ℂ)) = yNormSq D f := by
  simp [yNormSq_def]

@[simp]
theorem yNorm_ofReal (D : VerticalDomain) (f : ℝ → ℝ) :
    yNorm D (fun y ↦ (f y : ℂ)) = yNorm D f := by
  rw [yNorm_def, yNorm_def, yNormSq_ofReal]

theorem yInnerRe_ofReal (D : VerticalDomain) (f g : ℝ → ℝ) :
    yInnerRe D (fun y ↦ (f y : ℂ)) (fun y ↦ (g y : ℂ)) = ∫ y, f y * g y ∂D.measure := by
  rw [yInnerRe_apply, yInner_def]
  have hfn : (fun y ↦ (f y : ℂ) * starRingEnd ℂ (g y : ℂ)) = fun y ↦ ((f y * g y : ℝ) : ℂ) := by
    ext y
    simp
  rw [hfn, integral_complex_ofReal, Complex.ofReal_re]

@[simp]
theorem yInner_zero_left (D : VerticalDomain) (g : ℝ → ℂ) :
    yInner D (fun _ ↦ 0) g = 0 := by
  simp [yInner_def]

@[simp]
theorem yInner_zero_right (D : VerticalDomain) (f : ℝ → ℂ) :
    yInner D f (fun _ ↦ 0) = 0 := by
  simp [yInner_def]

theorem yInnerRe_zero_left (D : VerticalDomain) (g : ℝ → ℂ) :
    yInnerRe D (fun _ ↦ 0) g = 0 := by
  simp [yInnerRe_apply]

theorem yInnerRe_zero_right (D : VerticalDomain) (f : ℝ → ℂ) :
    yInnerRe D f (fun _ ↦ 0) = 0 := by
  simp [yInnerRe_apply]

theorem yInner_neg_left (D : VerticalDomain) (f g : ℝ → ℂ) :
    yInner D (fun y ↦ -f y) g = -yInner D f g := by
  simp [yInner_def, integral_neg]

theorem yInner_neg_right (D : VerticalDomain) (f g : ℝ → ℂ) :
    yInner D f (fun y ↦ -g y) = -yInner D f g := by
  simp [yInner_def, integral_neg]

theorem yInnerRe_neg_left (D : VerticalDomain) (f g : ℝ → ℂ) :
    yInnerRe D (fun y ↦ -f y) g = -yInnerRe D f g := by
  rw [yInnerRe_apply, yInner_neg_left, Complex.neg_re, yInnerRe_apply]

theorem yInnerRe_neg_right (D : VerticalDomain) (f g : ℝ → ℂ) :
    yInnerRe D f (fun y ↦ -g y) = -yInnerRe D f g := by
  rw [yInnerRe_apply, yInner_neg_right, Complex.neg_re, yInnerRe_apply]

theorem yInner_const_mul_left (D : VerticalDomain) (c : ℂ) (f g : ℝ → ℂ) :
    yInner D (fun y ↦ c * f y) g = c * yInner D f g := by
  simp_rw [yInner_def, mul_assoc, integral_const_mul]

theorem yInner_const_mul_right (D : VerticalDomain) (c : ℂ) (f g : ℝ → ℂ) :
    yInner D f (fun y ↦ c * g y) = starRingEnd ℂ c * yInner D f g := by
  rw [yInner_def, yInner_def, ← integral_const_mul]
  congr 1
  ext y
  rw [map_mul]
  ring

theorem yInnerRe_const_mul_left (D : VerticalDomain) (c : ℝ) (f g : ℝ → ℂ) :
    yInnerRe D (fun y ↦ (c : ℂ) * f y) g = c * yInnerRe D f g := by
  rw [yInnerRe_apply, yInner_const_mul_left, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, yInnerRe_apply]

theorem yInnerRe_const_mul_right (D : VerticalDomain) (c : ℝ) (f g : ℝ → ℂ) :
    yInnerRe D f (fun y ↦ (c : ℂ) * g y) = c * yInnerRe D f g := by
  rw [yInnerRe_comm, yInnerRe_const_mul_left, yInnerRe_comm]

theorem yInner_add_left {D : VerticalDomain} {f₁ f₂ g : ℝ → ℂ}
    (hf₁ : MemLp f₁ 2 D.measure) (hf₂ : MemLp f₂ 2 D.measure) (hg : MemLp g 2 D.measure) :
    yInner D (fun y ↦ f₁ y + f₂ y) g = yInner D f₁ g + yInner D f₂ g := by
  simp_rw [yInner_def, add_mul]
  exact integral_add (integrable_mul_conj_of_memLp hf₁ hg) (integrable_mul_conj_of_memLp hf₂ hg)

theorem yInner_add_right {D : VerticalDomain} {f g₁ g₂ : ℝ → ℂ}
    (hf : MemLp f 2 D.measure) (hg₁ : MemLp g₁ 2 D.measure) (hg₂ : MemLp g₂ 2 D.measure) :
    yInner D f (fun y ↦ g₁ y + g₂ y) = yInner D f g₁ + yInner D f g₂ := by
  simp_rw [yInner_def, map_add, mul_add]
  exact integral_add (integrable_mul_conj_of_memLp hf hg₁) (integrable_mul_conj_of_memLp hf hg₂)

theorem yInner_sub_left {D : VerticalDomain} {f₁ f₂ g : ℝ → ℂ}
    (hf₁ : MemLp f₁ 2 D.measure) (hf₂ : MemLp f₂ 2 D.measure) (hg : MemLp g 2 D.measure) :
    yInner D (fun y ↦ f₁ y - f₂ y) g = yInner D f₁ g - yInner D f₂ g := by
  simp_rw [yInner_def, sub_mul]
  exact integral_sub (integrable_mul_conj_of_memLp hf₁ hg) (integrable_mul_conj_of_memLp hf₂ hg)

theorem yInner_sub_right {D : VerticalDomain} {f g₁ g₂ : ℝ → ℂ}
    (hf : MemLp f 2 D.measure) (hg₁ : MemLp g₁ 2 D.measure) (hg₂ : MemLp g₂ 2 D.measure) :
    yInner D f (fun y ↦ g₁ y - g₂ y) = yInner D f g₁ - yInner D f g₂ := by
  simp_rw [yInner_def, map_sub, mul_sub]
  exact integral_sub (integrable_mul_conj_of_memLp hf hg₁) (integrable_mul_conj_of_memLp hf hg₂)

theorem yInnerRe_add_left {D : VerticalDomain} {f₁ f₂ g : ℝ → ℂ}
    (hf₁ : MemLp f₁ 2 D.measure) (hf₂ : MemLp f₂ 2 D.measure) (hg : MemLp g 2 D.measure) :
    yInnerRe D (fun y ↦ f₁ y + f₂ y) g = yInnerRe D f₁ g + yInnerRe D f₂ g := by
  rw [yInnerRe_apply, yInner_add_left hf₁ hf₂ hg, Complex.add_re, yInnerRe_apply, yInnerRe_apply]

theorem yInnerRe_add_right {D : VerticalDomain} {f g₁ g₂ : ℝ → ℂ}
    (hf : MemLp f 2 D.measure) (hg₁ : MemLp g₁ 2 D.measure) (hg₂ : MemLp g₂ 2 D.measure) :
    yInnerRe D f (fun y ↦ g₁ y + g₂ y) = yInnerRe D f g₁ + yInnerRe D f g₂ := by
  rw [yInnerRe_apply, yInner_add_right hf hg₁ hg₂, Complex.add_re, yInnerRe_apply, yInnerRe_apply]

theorem yInnerRe_sub_left {D : VerticalDomain} {f₁ f₂ g : ℝ → ℂ}
    (hf₁ : MemLp f₁ 2 D.measure) (hf₂ : MemLp f₂ 2 D.measure) (hg : MemLp g 2 D.measure) :
    yInnerRe D (fun y ↦ f₁ y - f₂ y) g = yInnerRe D f₁ g - yInnerRe D f₂ g := by
  rw [yInnerRe_apply, yInner_sub_left hf₁ hf₂ hg, Complex.sub_re, yInnerRe_apply, yInnerRe_apply]

theorem yInnerRe_sub_right {D : VerticalDomain} {f g₁ g₂ : ℝ → ℂ}
    (hf : MemLp f 2 D.measure) (hg₁ : MemLp g₁ 2 D.measure) (hg₂ : MemLp g₂ 2 D.measure) :
    yInnerRe D f (fun y ↦ g₁ y - g₂ y) = yInnerRe D f g₁ - yInnerRe D f g₂ := by
  rw [yInnerRe_apply, yInner_sub_right hf hg₁ hg₂, Complex.sub_re, yInnerRe_apply, yInnerRe_apply]

/-- Purely imaginary skew-Hermitian cancellation `ℜ⟨g, i q g⟩ = 0` for real-valued `q`. -/
theorem yInnerRe_mul_I_self (D : VerticalDomain) (q : ℝ → ℝ) (g : ℝ → ℂ) :
    yInnerRe D g (fun y ↦ Complex.I * (q y : ℂ) * g y) = 0 := by
  rw [yInnerRe_apply, yInner_def]
  have hfn : (fun y ↦ g y * starRingEnd ℂ (Complex.I * (q y : ℂ) * g y)) =
      fun y ↦ (-Complex.I) * ((q y * ‖g y‖ ^ 2 : ℝ) : ℂ) := by
    ext y
    rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hnorm : g y * starRingEnd ℂ (g y) = ((‖g y‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj']
      norm_cast
    calc
      g y * (-Complex.I * (q y : ℂ) * starRingEnd ℂ (g y)) =
          (-Complex.I) * (q y : ℂ) * (g y * starRingEnd ℂ (g y)) := by ring
      _ = (-Complex.I) * ((q y * ‖g y‖ ^ 2 : ℝ) : ℂ) := by
          rw [hnorm]
          push_cast
          ring
  rw [hfn, integral_const_mul, integral_complex_ofReal]
  simp

theorem yInnerRe_I_mul_self (D : VerticalDomain) (q : ℝ → ℝ) (g : ℝ → ℂ) :
    yInnerRe D (fun y ↦ Complex.I * (q y : ℂ) * g y) g = 0 := by
  rw [yInnerRe_comm, yInnerRe_mul_I_self]

theorem yInner_congr_domainSet {D : VerticalDomain} {f₁ f₂ g₁ g₂ : ℝ → ℂ}
    (hf : ∀ y ∈ D.domainSet, f₁ y = f₂ y) (hg : ∀ y ∈ D.domainSet, g₁ y = g₂ y) :
    yInner D f₁ g₁ = yInner D f₂ g₂ := by
  rw [yInner_def, yInner_def, VerticalDomain.measure_def]
  refine setIntegral_congr_fun D.measurableSet_domainSet fun y hy ↦ ?_
  rw [hf y hy, hg y hy]

theorem yInnerRe_congr_domainSet {D : VerticalDomain} {f₁ f₂ g₁ g₂ : ℝ → ℂ}
    (hf : ∀ y ∈ D.domainSet, f₁ y = f₂ y) (hg : ∀ y ∈ D.domainSet, g₁ y = g₂ y) :
    yInnerRe D f₁ g₁ = yInnerRe D f₂ g₂ := by
  rw [yInnerRe_apply, yInner_congr_domainSet hf hg, yInnerRe_apply]

theorem yNormSq_congr_domainSet {F : Type*} [NormedAddCommGroup F]
    {D : VerticalDomain} {f₁ f₂ : ℝ → F} (hf : ∀ y ∈ D.domainSet, f₁ y = f₂ y) :
    yNormSq D f₁ = yNormSq D f₂ := by
  rw [yNormSq_def, yNormSq_def, VerticalDomain.measure_def]
  refine setIntegral_congr_fun D.measurableSet_domainSet fun y hy ↦ ?_
  rw [hf y hy]

theorem yNorm_congr_domainSet {F : Type*} [NormedAddCommGroup F]
    {D : VerticalDomain} {f₁ f₂ : ℝ → F} (hf : ∀ y ∈ D.domainSet, f₁ y = f₂ y) :
    yNorm D f₁ = yNorm D f₂ := by
  rw [yNorm_def, yNormSq_congr_domainSet hf, yNorm_def]

/-- Cauchy-Schwarz inequality `∫_D ‖f‖ ‖g‖ ≤ ‖f‖_{L²(D)} ‖g‖_{L²(D)}`. -/
theorem integral_norm_mul_le_yNorm_mul_yNorm {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {D : VerticalDomain} {f : ℝ → E} {g : ℝ → F}
    (hf : MemLp f 2 D.measure) (hg : MemLp g 2 D.measure) :
    ∫ y, ‖f y‖ * ‖g y‖ ∂D.measure ≤ yNorm D f * yNorm D g := by
  have hf' : MemLp (fun y ↦ ‖f y‖) (ENNReal.ofReal 2) D.measure := by
    simpa using hf.norm
  have hg' : MemLp (fun y ↦ ‖g y‖) (ENNReal.ofReal 2) D.measure := by
    simpa using hg.norm
  have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  simp only [Real.norm_of_nonneg (norm_nonneg _), Real.rpow_two] at hcs
  rwa [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← yNormSq_def, ← yNormSq_def,
    ← yNorm_def, ← yNorm_def] at hcs

theorem norm_yInner_le_yNorm_mul_yNorm {D : VerticalDomain} {f g : ℝ → ℂ}
    (hf : MemLp f 2 D.measure) (hg : MemLp g 2 D.measure) :
    ‖yInner D f g‖ ≤ yNorm D f * yNorm D g := by
  rw [yInner_def]
  calc
    ‖∫ y, f y * starRingEnd ℂ (g y) ∂D.measure‖
        ≤ ∫ y, ‖f y * starRingEnd ℂ (g y)‖ ∂D.measure := norm_integral_le_integral_norm _
    _ = ∫ y, ‖f y‖ * ‖g y‖ ∂D.measure := by simp
    _ ≤ yNorm D f * yNorm D g := integral_norm_mul_le_yNorm_mul_yNorm hf hg

theorem abs_yInnerRe_le_yNorm_mul_yNorm {D : VerticalDomain} {f g : ℝ → ℂ}
    (hf : MemLp f 2 D.measure) (hg : MemLp g 2 D.measure) :
    |yInnerRe D f g| ≤ yNorm D f * yNorm D g := by
  rw [yInnerRe_apply]
  exact (Complex.abs_re_le_norm _).trans (norm_yInner_le_yNorm_mul_yNorm hf hg)

theorem abs_integral_mul_le_yNorm_mul_yNorm {D : VerticalDomain} {f g : ℝ → ℝ}
    (hf : MemLp f 2 D.measure) (hg : MemLp g 2 D.measure) :
    |∫ y, f y * g y ∂D.measure| ≤ yNorm D f * yNorm D g := by
  rw [← yInnerRe_ofReal, ← yNorm_ofReal D f, ← yNorm_ofReal D g]
  exact abs_yInnerRe_le_yNorm_mul_yNorm (memLp_ofReal hf) (memLp_ofReal hg)

theorem yNormSq_add_le {F : Type*} [NormedAddCommGroup F]
    {D : VerticalDomain} {f g : ℝ → F}
    (hf : MemLp f 2 D.measure) (hg : MemLp g 2 D.measure) :
    yNormSq D (fun y ↦ f y + g y) ≤ 2 * yNormSq D f + 2 * yNormSq D g := by
  rw [yNormSq_def, yNormSq_def, yNormSq_def]
  have hint_fg : Integrable (fun y ↦ ‖f y + g y‖ ^ 2) D.measure :=
    integrable_norm_sq_of_memLp (hf.add hg)
  have hint_rhs : Integrable (fun y ↦ 2 * ‖f y‖ ^ 2 + 2 * ‖g y‖ ^ 2) D.measure :=
    ((integrable_norm_sq_of_memLp hf).const_mul 2).add
      ((integrable_norm_sq_of_memLp hg).const_mul 2)
  calc
    ∫ y, ‖f y + g y‖ ^ 2 ∂D.measure
        ≤ ∫ y, (2 * ‖f y‖ ^ 2 + 2 * ‖g y‖ ^ 2) ∂D.measure := by
          refine integral_mono hint_fg hint_rhs fun y ↦ ?_
          have htri : ‖f y + g y‖ ≤ ‖f y‖ + ‖g y‖ := norm_add_le _ _
          have hsq : ‖f y + g y‖ ^ 2 ≤ (‖f y‖ + ‖g y‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖f y‖ - ‖g y‖)]
    _ = 2 * ∫ y, ‖f y‖ ^ 2 ∂D.measure + 2 * ∫ y, ‖g y‖ ^ 2 ∂D.measure := by
          rw [integral_add ((integrable_norm_sq_of_memLp hf).const_mul 2)
            ((integrable_norm_sq_of_memLp hg).const_mul 2),
            integral_const_mul, integral_const_mul]

/-- Pointwise bound on `D.domainSet` implies `ySupNorm D g ≤ C`. -/
theorem ySupNorm_le_of_forall_mem {F : Type*} [NormedAddCommGroup F]
    {D : VerticalDomain} {g : ℝ → F} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ y ∈ D.domainSet, ‖g y‖ ≤ C) :
    ySupNorm D g ≤ C := by
  rw [ySupNorm_def]
  by_cases hg_meas : AEStronglyMeasurable g D.measure
  · rw [eLpNorm_exponent_top hg_meas]
    have hae : ∀ᵐ y ∂D.measure, ‖g y‖ ≤ C := by
      rw [VerticalDomain.measure_def]
      exact (ae_restrict_mem D.measurableSet_domainSet).mono hbound
    have hess : eLpNormEssSup g D.measure ≤ ENNReal.ofReal C :=
      eLpNormEssSup_le_of_ae_bound hae
    calc
      (eLpNormEssSup g D.measure).toReal ≤ (ENNReal.ofReal C).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hess
      _ = C := ENNReal.toReal_ofReal hC
  · rw [eLpNorm_of_not_aestronglyMeasurable hg_meas, ENNReal.toReal_top]
    exact hC

theorem ae_norm_le_ySupNorm {F : Type*} [NormedAddCommGroup F]
    {D : VerticalDomain} {g : ℝ → F} (hg : MemLp g ⊤ D.measure) :
    ∀ᵐ y ∂D.measure, ‖g y‖ ≤ ySupNorm D g := by
  have hg_meas : AEStronglyMeasurable g D.measure := hg.aestronglyMeasurable
  have htop : eLpNorm g ⊤ D.measure ≠ ⊤ := hg.eLpNorm_ne_top
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := D.measure)] with y hy
  rw [ySupNorm_def, eLpNorm_exponent_top hg_meas]
  rw [eLpNorm_exponent_top hg_meas] at htop
  have h1 := ENNReal.toReal_mono htop hy
  rwa [toReal_eNorm] at h1

theorem integral_norm_mul_three_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {D : VerticalDomain} {g : ℝ → E} {f₁ : ℝ → F} {f₂ : ℝ → G}
    (hg : MemLp g ⊤ D.measure) (hf₁ : MemLp f₁ 2 D.measure) (hf₂ : MemLp f₂ 2 D.measure) :
    ∫ y, ‖g y‖ * ‖f₁ y‖ * ‖f₂ y‖ ∂D.measure ≤
      ySupNorm D g * yNorm D f₁ * yNorm D f₂ := by
  have hint12 : Integrable (fun y ↦ ‖f₁ y‖ * ‖f₂ y‖) D.measure :=
    hf₁.norm.integrable_mul hf₂.norm
  have hae : ∀ᵐ y ∂D.measure,
      ‖g y‖ * ‖f₁ y‖ * ‖f₂ y‖ ≤ ySupNorm D g * (‖f₁ y‖ * ‖f₂ y‖) := by
    filter_upwards [ae_norm_le_ySupNorm hg] with y hy
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hy (by positivity)
  have hint3 : Integrable (fun y ↦ ‖g y‖ * ‖f₁ y‖ * ‖f₂ y‖) D.measure := by
    refine (hint12.const_mul (ySupNorm D g)).mono' ?_ ?_
    · exact ((hg.aestronglyMeasurable.norm.mul hf₁.aestronglyMeasurable.norm).mul
        hf₂.aestronglyMeasurable.norm)
    · filter_upwards [hae] with y hy
      rw [Real.norm_of_nonneg (by positivity)]
      exact hy
  calc
    ∫ y, ‖g y‖ * ‖f₁ y‖ * ‖f₂ y‖ ∂D.measure
        ≤ ∫ y, ySupNorm D g * (‖f₁ y‖ * ‖f₂ y‖) ∂D.measure :=
          integral_mono_ae hint3 (hint12.const_mul _) hae
    _ = ySupNorm D g * ∫ y, ‖f₁ y‖ * ‖f₂ y‖ ∂D.measure := integral_const_mul _ _
    _ ≤ ySupNorm D g * (yNorm D f₁ * yNorm D f₂) :=
          mul_le_mul_of_nonneg_left (integral_norm_mul_le_yNorm_mul_yNorm hf₁ hf₂)
            (ySupNorm_nonneg D g)
    _ = ySupNorm D g * yNorm D f₁ * yNorm D f₂ := by ring

theorem abs_yInnerRe_mul_right_le {D : VerticalDomain} {g f₁ f₂ : ℝ → ℂ}
    (hg : MemLp g ⊤ D.measure) (hf₁ : MemLp f₁ 2 D.measure) (hf₂ : MemLp f₂ 2 D.measure) :
    |yInnerRe D f₁ (fun y ↦ g y * f₂ y)| ≤ ySupNorm D g * yNorm D f₁ * yNorm D f₂ := by
  rw [yInnerRe_apply]
  calc
    |(yInner D f₁ (fun y ↦ g y * f₂ y)).re|
        ≤ ‖yInner D f₁ (fun y ↦ g y * f₂ y)‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ y, ‖f₁ y * starRingEnd ℂ (g y * f₂ y)‖ ∂D.measure := by
          rw [yInner_def]; exact norm_integral_le_integral_norm _
    _ = ∫ y, ‖g y‖ * ‖f₁ y‖ * ‖f₂ y‖ ∂D.measure := by
          congr 1; ext y; simp; ring
    _ ≤ ySupNorm D g * yNorm D f₁ * yNorm D f₂ := integral_norm_mul_three_le hg hf₁ hf₂

/-! ### 2. Vertical Fundamental Theorem of Calculus and Integration by Parts on `D` -/

private noncomputable def bdryTrace {E : Type*} [AddCommGroup E] :
    VerticalDomain → (ℝ → E) → E
  | .wholeLine, _ => 0
  | .halfLine, F => -F 0
  | .channel, F => F 1 - F (-1)

private theorem integral_deriv_eq_bdryTrace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (D : VerticalDomain) {F : ℝ → E}
    (hdiff : Differentiable ℝ F) (hF : Integrable F D.measure)
    (hF' : Integrable (deriv F) D.measure) :
    ∫ y, deriv F y ∂D.measure = bdryTrace D F := by
  cases D with
  | wholeLine =>
    rw [VerticalDomain.measure_def, VerticalDomain.domainSet_wholeLine, Measure.restrict_univ] at *
    exact integral_eq_zero_of_hasDerivAt_of_integrable (fun y ↦ (hdiff y).hasDerivAt) hF' hF
  | halfLine =>
    rw [VerticalDomain.measure_def, VerticalDomain.domainSet_halfLine,
      ← restrict_Ioi_eq_restrict_Ici] at *
    have hlim : Tendsto F atTop (𝓝 0) :=
      tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun y _ ↦ (hdiff y).hasDerivAt) hF' hF
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ ↦ (hdiff y).hasDerivAt) hF' hlim,
      zero_sub, bdryTrace]
  | channel =>
    rw [VerticalDomain.measure_def, VerticalDomain.domainSet_channel] at *
    have hF'on : IntegrableOn (deriv F) (Icc (-1) 1) volume := hF'
    have hint : IntervalIntegrable (deriv F) volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact hF'on.mono_set Ioc_subset_Icc_self
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ (hdiff y).hasDerivAt) hint,
      bdryTrace]

/-- Vertical Fundamental Theorem of Calculus with homogeneous boundary condition `F|_{∂D} = 0`. -/
theorem integral_deriv_eq_zero_of_bdry {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : VerticalDomain} {F : ℝ → E}
    (hdiff : Differentiable ℝ F) (hF : Integrable F D.measure)
    (hF' : Integrable (deriv F) D.measure) (hbdry : ∀ y ∈ D.boundarySet, F y = 0) :
    ∫ y, deriv F y ∂D.measure = 0 := by
  rw [integral_deriv_eq_bdryTrace D hdiff hF hF']
  cases D with
  | wholeLine => rfl
  | halfLine =>
    simp [bdryTrace, hbdry 0 (by simp)]
  | channel =>
    simp [bdryTrace, hbdry 1 (by simp), hbdry (-1) (by simp)]

theorem integral_deriv_channel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E} (hdiff : Differentiable ℝ F)
    (hF' : Integrable (deriv F) VerticalDomain.channel.measure) :
    ∫ y, deriv F y ∂VerticalDomain.channel.measure = F 1 - F (-1) := by
  have hF : Integrable F VerticalDomain.channel.measure := by
    rw [VerticalDomain.measure_def, VerticalDomain.domainSet_channel]
    exact hdiff.continuous.integrableOn_Icc
  exact integral_deriv_eq_bdryTrace .channel hdiff hF hF'

theorem dyFun_dyFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    dyFun (dyFun g) = dyyFun g := by
  ext y
  rw [dyFun_apply, dyyFun_apply]
  congr 1
  ext z
  exact dyFun_apply g z

private theorem hasDerivAt_conj_comp {g : ℝ → ℂ} {y : ℝ} (hg : DifferentiableAt ℝ g y) :
    HasDerivAt (fun z ↦ starRingEnd ℂ (g z)) (starRingEnd ℂ (dyFun g y)) y := by
  rw [dyFun_apply]
  exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y hg.hasDerivAt

private theorem hasDerivAt_norm_sq_complex {g : ℝ → ℂ} {y : ℝ} (hg : DifferentiableAt ℝ g y) :
    HasDerivAt (fun z ↦ ‖g z‖ ^ 2) (2 * (g y * starRingEnd ℂ (dyFun g y)).re) y := by
  have hfn : (fun z ↦ ‖g z‖ ^ 2) = ⇑Complex.reCLM ∘ fun z ↦ g z * starRingEnd ℂ (g z) := by
    ext z
    simp only [Function.comp_apply, Complex.reCLM_apply]
    rw [Complex.mul_conj']
    norm_cast
  rw [hfn]
  have hmul : HasDerivAt (fun z ↦ g z * starRingEnd ℂ (g z))
      (dyFun g y * starRingEnd ℂ (g y) + g y * starRingEnd ℂ (dyFun g y)) y :=
    (hg.hasDerivAt.mul (hasDerivAt_conj_comp hg)).congr_deriv (by rw [dyFun_apply g y])
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hmul).congr_deriv ?_
  simp only [Complex.reCLM_apply]
  have hconj : dyFun g y * starRingEnd ℂ (g y) =
      starRingEnd ℂ (g y * starRingEnd ℂ (dyFun g y)) := by
    rw [map_mul, Complex.conj_conj, mul_comm]
  rw [hconj, Complex.add_re, Complex.conj_re]
  ring

/-- Vertical integration by parts `⟨∂_y f, g⟩ = -⟨f, ∂_y g⟩` under `f = 0 ∨ g = 0` on `∂D`. -/
theorem yInner_dyFun_left {D : VerticalDomain} {f g : ℝ → ℂ}
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (hf : MemLp f 2 D.measure) (hg : MemLp g 2 D.measure)
    (hdf : MemLp (dyFun f) 2 D.measure) (hdg : MemLp (dyFun g) 2 D.measure)
    (hbdry : ∀ y ∈ D.boundarySet, f y = 0 ∨ g y = 0) :
    yInner D (dyFun f) g = -yInner D f (dyFun g) := by
  let F : ℝ → ℂ := fun y ↦ f y * starRingEnd ℂ (g y)
  have hF_deriv : ∀ y, HasDerivAt F
      (dyFun f y * starRingEnd ℂ (g y) + f y * starRingEnd ℂ (dyFun g y)) y := fun y ↦
    ((hf_diff y).hasDerivAt.mul (hasDerivAt_conj_comp (hg_diff y))).congr_deriv
      (by rw [dyFun_apply f y])
  have hF_diff : Differentiable ℝ F := fun y ↦ (hF_deriv y).differentiableAt
  have hderiv_eq : deriv F =
      fun y ↦ dyFun f y * starRingEnd ℂ (g y) + f y * starRingEnd ℂ (dyFun g y) := by
    ext y; exact (hF_deriv y).deriv
  have hint1 : Integrable (fun y ↦ dyFun f y * starRingEnd ℂ (g y)) D.measure :=
    integrable_mul_conj_of_memLp hdf hg
  have hint2 : Integrable (fun y ↦ f y * starRingEnd ℂ (dyFun g y)) D.measure :=
    integrable_mul_conj_of_memLp hf hdg
  have hzero : ∫ y, deriv F y ∂D.measure = 0 := by
    refine integral_deriv_eq_zero_of_bdry hF_diff (integrable_mul_conj_of_memLp hf hg) ?_ ?_
    · rw [hderiv_eq]; exact hint1.add hint2
    · intro y hy
      rcases hbdry y hy with hfy | hgy
      · simp [F, hfy]
      · simp [F, hgy]
  simp_rw [hderiv_eq] at hzero
  rw [integral_add hint1 hint2, ← yInner_def, ← yInner_def] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

theorem yInnerRe_dyFun_left {D : VerticalDomain} {f g : ℝ → ℂ}
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (hf : MemLp f 2 D.measure) (hg : MemLp g 2 D.measure)
    (hdf : MemLp (dyFun f) 2 D.measure) (hdg : MemLp (dyFun g) 2 D.measure)
    (hbdry : ∀ y ∈ D.boundarySet, f y = 0 ∨ g y = 0) :
    yInnerRe D (dyFun f) g = -yInnerRe D f (dyFun g) := by
  rw [yInnerRe_apply, yInner_dyFun_left hf_diff hg_diff hf hg hdf hdg hbdry,
    Complex.neg_re, yInnerRe_apply]

theorem integral_dyFun_mul_eq_neg {D : VerticalDomain} {f g : ℝ → ℝ}
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (hf : MemLp f 2 D.measure) (hg : MemLp g 2 D.measure)
    (hdf : MemLp (dyFun f) 2 D.measure) (hdg : MemLp (dyFun g) 2 D.measure)
    (hbdry : ∀ y ∈ D.boundarySet, f y = 0 ∨ g y = 0) :
    ∫ y, dyFun f y * g y ∂D.measure = -∫ y, f y * dyFun g y ∂D.measure := by
  let F : ℝ → ℝ := fun y ↦ f y * g y
  have hF_deriv : ∀ y, HasDerivAt F (dyFun f y * g y + f y * dyFun g y) y := by
    intro y
    rw [dyFun_apply, dyFun_apply]
    exact (hf_diff y).hasDerivAt.mul (hg_diff y).hasDerivAt
  have hderiv_eq : deriv F = fun y ↦ dyFun f y * g y + f y * dyFun g y := by
    ext y; exact (hF_deriv y).deriv
  have hint1 : Integrable (fun y ↦ dyFun f y * g y) D.measure :=
    integrable_mul_of_memLp_real hdf hg
  have hint2 : Integrable (fun y ↦ f y * dyFun g y) D.measure :=
    integrable_mul_of_memLp_real hf hdg
  have hzero : ∫ y, deriv F y ∂D.measure = 0 := by
    refine integral_deriv_eq_zero_of_bdry (fun y ↦ (hF_deriv y).differentiableAt)
      (integrable_mul_of_memLp_real hf hg) ?_ ?_
    · rw [hderiv_eq]; exact hint1.add hint2
    · intro y hy
      rcases hbdry y hy with hfy | hgy
      · simp [F, hfy]
      · simp [F, hgy]
  simp_rw [hderiv_eq] at hzero
  rw [integral_add hint1 hint2] at hzero
  linarith

/-- Mode-Laplacian Green identity `ℜ⟨g, Δ_k g⟩ = -‖∇_k g‖²` under `g|_{∂D} = 0`. -/
theorem yInnerRe_modeLap_self {D : VerticalDomain} {k : ℤ} {g : ℝ → ℂ}
    (hg_diff : Differentiable ℝ g) (hdy_diff : Differentiable ℝ (dyFun g))
    (hg : MemLp g 2 D.measure) (hdy : MemLp (dyFun g) 2 D.measure)
    (hdyy : MemLp (dyyFun g) 2 D.measure) (hbdry : ∀ y ∈ D.boundarySet, g y = 0) :
    yInnerRe D g (modeLap k g) = -modeGradSq D k g := by
  have hk2 : MemLp (fun y ↦ (((k : ℝ) ^ 2 : ℝ) : ℂ) * g y) 2 D.measure := hg.const_mul _
  have hml : modeLap k g = fun y ↦ dyyFun g y - (((k : ℝ) ^ 2 : ℝ) : ℂ) * g y := by
    ext y; rw [modeLap_apply]; push_cast; rfl
  have hdy2 : dyFun (dyFun g) = dyyFun g := dyFun_dyFun g
  have h1 : yInnerRe D g (modeLap k g) =
      yInnerRe D g (dyyFun g) - (k : ℝ) ^ 2 * yNormSq D g := by
    rw [hml, yInnerRe_sub_right hg hdyy hk2, yInnerRe_const_mul_right, yInnerRe_self_eq_yNormSq]
  have h2 : yInnerRe D g (dyyFun g) = -yNormSq D (dyFun g) := by
    rw [yInnerRe_comm, ← hdy2,
      yInnerRe_dyFun_left hdy_diff hg_diff hdy hg (hdy2.symm ▸ hdyy) hdy
        (fun y hy ↦ Or.inr (hbdry y hy)),
      yInnerRe_self_eq_yNormSq]
  rw [h1, h2, modeGradSq_def]
  ring

/-- Weighted vertical identity `2 ℜ⟨y g, ∂_y g⟩ = D.channelBdrySq g - ‖g‖²` on all three domains
without requiring `g` to vanish on `∂D`. -/
theorem two_mul_yInnerRe_y_mul_dyFun {D : VerticalDomain} {g : ℝ → ℂ}
    (hg_diff : Differentiable ℝ g) (hg : MemLp g 2 D.measure)
    (hyg : MemLp (fun y : ℝ ↦ (y : ℂ) * g y) 2 D.measure) (hdy : MemLp (dyFun g) 2 D.measure) :
    2 * yInnerRe D (fun y : ℝ ↦ (y : ℂ) * g y) (dyFun g) =
      D.channelBdrySq g - yNormSq D g := by
  let F : ℝ → ℝ := fun y ↦ y * ‖g y‖ ^ 2
  have hF_deriv : ∀ y : ℝ, HasDerivAt F
      (‖g y‖ ^ 2 + 2 * (((y : ℂ) * g y) * starRingEnd ℂ (dyFun g y)).re) y := by
    intro y
    refine ((hasDerivAt_id y).mul (hasDerivAt_norm_sq_complex (hg_diff y))).congr_deriv ?_
    simp only [id_eq, one_mul]
    have hre : (((y : ℂ) * g y) * starRingEnd ℂ (dyFun g y)).re =
        y * (g y * starRingEnd ℂ (dyFun g y)).re := by
      rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre]
    ring
  have hderiv_eq : deriv F =
      fun y : ℝ ↦ ‖g y‖ ^ 2 + 2 * (((y : ℂ) * g y) * starRingEnd ℂ (dyFun g y)).re := by
    ext y; exact (hF_deriv y).deriv
  have hF_cont : Continuous F := by
    have hc := hg_diff.continuous
    fun_prop
  have hF_int : Integrable F D.measure := by
    have hdom : Integrable (fun y : ℝ ↦ ‖(y : ℂ) * g y‖ * ‖g y‖) D.measure :=
      hyg.norm.integrable_mul hg.norm
    refine hdom.mono' hF_cont.aestronglyMeasurable ?_
    filter_upwards with y
    have hnormF : ‖F y‖ = |y| * ‖g y‖ ^ 2 := by
      change |y * ‖g y‖ ^ 2| = |y| * ‖g y‖ ^ 2
      rw [abs_mul, abs_of_nonneg (sq_nonneg (‖g y‖))]
    have hnormR : ‖(y : ℂ) * g y‖ * ‖g y‖ = |y| * ‖g y‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      ring
    rw [hnormF, hnormR]
  have hint1 : Integrable (fun y ↦ ‖g y‖ ^ 2) D.measure := integrable_norm_sq_of_memLp hg
  have hint_prod :
      Integrable (fun y : ℝ ↦ ((y : ℂ) * g y) * starRingEnd ℂ (dyFun g y)) D.measure :=
    integrable_mul_conj_of_memLp hyg hdy
  have hint2 : Integrable
      (fun y : ℝ ↦ 2 * (((y : ℂ) * g y) * starRingEnd ℂ (dyFun g y)).re) D.measure :=
    (Complex.reCLM.integrable_comp hint_prod).const_mul 2
  have hftc := integral_deriv_eq_bdryTrace D (fun y ↦ (hF_deriv y).differentiableAt) hF_int
    (hderiv_eq ▸ hint1.add hint2)
  have htrace : bdryTrace D F = D.channelBdrySq g := by
    cases D <;> simp [bdryTrace, F]
  simp_rw [htrace, hderiv_eq] at hftc
  rw [integral_add hint1 hint2, integral_const_mul, ← yNormSq_def] at hftc
  have hre_int : (∫ y : ℝ, (((y : ℂ) * g y) * starRingEnd ℂ (dyFun g y)).re ∂D.measure) =
      yInnerRe D (fun y : ℝ ↦ (y : ℂ) * g y) (dyFun g) := by
    rw [yInnerRe_apply, yInner_def]
    exact Complex.reCLM.integral_comp_comm hint_prod
  rw [hre_int] at hftc
  linarith

theorem yInnerRe_y_mul_dyFun {D : VerticalDomain} {g : ℝ → ℂ}
    (hg_diff : Differentiable ℝ g) (hg : MemLp g 2 D.measure)
    (hyg : MemLp (fun y : ℝ ↦ (y : ℂ) * g y) 2 D.measure) (hdy : MemLp (dyFun g) 2 D.measure)
    (hbdry : ∀ y ∈ D.boundarySet, g y = 0) :
    yInnerRe D (fun y : ℝ ↦ (y : ℂ) * g y) (dyFun g) = -(1 / 2 : ℝ) * yNormSq D g := by
  have h := two_mul_yInnerRe_y_mul_dyFun hg_diff hg hyg hdy
  have hB : D.channelBdrySq g = 0 := by
    cases D with
    | wholeLine => simp
    | halfLine => simp
    | channel => simp [hbdry 1 (by simp), hbdry (-1) (by simp)]
  rw [hB] at h
  linarith

theorem two_mul_integral_y_mul_dyFun_real {D : VerticalDomain} {g : ℝ → ℝ}
    (hg_diff : Differentiable ℝ g) (hg : MemLp g 2 D.measure)
    (hyg : MemLp (fun y ↦ y * g y) 2 D.measure) (hdy : MemLp (dyFun g) 2 D.measure) :
    2 * ∫ y, (y * g y) * dyFun g y ∂D.measure = D.channelBdrySq g - yNormSq D g := by
  let gC : ℝ → ℂ := fun y ↦ (g y : ℂ)
  have hgC_diff : Differentiable ℝ gC := fun y ↦
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hg_diff y).hasDerivAt).differentiableAt
  have hdyC : dyFun gC = fun y ↦ ((dyFun g y : ℝ) : ℂ) := by
    ext y
    rw [dyFun_apply, dyFun_apply]
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hg_diff y).hasDerivAt).deriv
  have hgC : MemLp gC 2 D.measure := memLp_ofReal hg
  have hygC : MemLp (fun y : ℝ ↦ (y : ℂ) * gC y) 2 D.measure := by
    have heq : (fun y : ℝ ↦ (y : ℂ) * gC y) = fun y ↦ ((y * g y : ℝ) : ℂ) := by
      ext y; simp [gC]
    rw [heq]
    exact memLp_ofReal hyg
  have hdyC_lp : MemLp (dyFun gC) 2 D.measure := by
    rw [hdyC]
    exact memLp_ofReal hdy
  have h := two_mul_yInnerRe_y_mul_dyFun hgC_diff hgC hygC hdyC_lp
  have hbdry : D.channelBdrySq gC = D.channelBdrySq g := by
    cases D <;> simp [gC]
  have hy_eq : (fun y : ℝ ↦ (y : ℂ) * gC y) = fun y ↦ ((y * g y : ℝ) : ℂ) := by
    ext y; simp [gC]
  rw [hdyC, hy_eq, yInnerRe_ofReal, hbdry, yNormSq_ofReal] at h
  exact h

/-- Weighted mode-Laplacian identity `ℜ⟨y² g, Δ_k g⟩ = ‖g‖² - ‖y ∇_k g‖²` (`(4.5)` / `(4.49)`). -/
theorem yInnerRe_y_sq_mul_modeLap {D : VerticalDomain} {k : ℤ} {g : ℝ → ℂ}
    (reg : ModeProfileRegular D g) :
    yInnerRe D (fun y : ℝ ↦ ((y : ℂ) ^ 2) * g y) (modeLap k g) =
      yNormSq D g - weightedModeGradSq D k g := by
  let F : ℝ → ℂ := fun y : ℝ ↦ (((y : ℂ) ^ 2) * g y) * starRingEnd ℂ (dyFun g y)
  have hy2_deriv : ∀ y : ℝ,
      HasDerivAt (fun z : ℝ ↦ ((z : ℂ) ^ 2) * g z)
        (2 * ((y : ℂ) * g y) + ((y : ℂ) ^ 2) * dyFun g y) y := by
    intro y
    have hz2_fn : (fun z : ℝ ↦ (z : ℂ) ^ 2) = ⇑Complex.ofRealCLM ∘ fun z : ℝ ↦ z ^ 2 := by
      ext z; simp
    have hz2 : HasDerivAt (fun z : ℝ ↦ (z : ℂ) ^ 2) (2 * (y : ℂ)) y := by
      rw [hz2_fn]
      refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_pow 2 y)).congr_deriv ?_
      simp
    refine (hz2.mul (reg.diff_g y).hasDerivAt).congr_deriv ?_
    rw [dyFun_apply]
    ring
  have hdy2 : dyFun (dyFun g) = dyyFun g := dyFun_dyFun g
  have hF_deriv : ∀ y : ℝ, HasDerivAt F
      (2 * (((y : ℂ) * g y) * starRingEnd ℂ (dyFun g y)) +
        (((y : ℂ) * dyFun g y) * starRingEnd ℂ ((y : ℂ) * dyFun g y)) +
        (((y : ℂ) ^ 2) * g y) * starRingEnd ℂ (dyyFun g y)) y := by
    intro y
    refine ((hy2_deriv y).mul (hasDerivAt_conj_comp (reg.diff_dy y))).congr_deriv ?_
    have hdyy : dyFun (dyFun g) y = dyyFun g y := congrFun hdy2 y
    rw [hdyy, map_mul, Complex.conj_ofReal]
    ring
  have hderiv_eq : deriv F = fun y : ℝ ↦
      (2 * (((y : ℂ) * g y) * starRingEnd ℂ (dyFun g y)) +
        (((y : ℂ) * dyFun g y) * starRingEnd ℂ ((y : ℂ) * dyFun g y))) +
        (((y : ℂ) ^ 2) * g y) * starRingEnd ℂ (dyyFun g y) := by
    ext y; exact (hF_deriv y).deriv
  have hint1 : Integrable
      (fun y : ℝ ↦ 2 * (((y : ℂ) * g y) * starRingEnd ℂ (dyFun g y))) D.measure :=
    (integrable_mul_conj_of_memLp reg.memLp_y_g reg.memLp_dy).const_mul 2
  have hint2 : Integrable
      (fun y : ℝ ↦ ((y : ℂ) * dyFun g y) * starRingEnd ℂ ((y : ℂ) * dyFun g y)) D.measure :=
    integrable_mul_conj_of_memLp reg.memLp_y_dy reg.memLp_y_dy
  have hint3 : Integrable
      (fun y : ℝ ↦ (((y : ℂ) ^ 2) * g y) * starRingEnd ℂ (dyyFun g y)) D.measure :=
    integrable_mul_conj_of_memLp reg.memLp_y2_g reg.memLp_dyy
  have hint12 : Integrable
      (fun y : ℝ ↦ 2 * (((y : ℂ) * g y) * starRingEnd ℂ (dyFun g y)) +
        (((y : ℂ) * dyFun g y) * starRingEnd ℂ ((y : ℂ) * dyFun g y))) D.measure :=
    hint1.add hint2
  have hzero : ∫ y, deriv F y ∂D.measure = 0 := by
    refine integral_deriv_eq_zero_of_bdry (fun y ↦ (hF_deriv y).differentiableAt)
      (integrable_mul_conj_of_memLp reg.memLp_y2_g reg.memLp_dy)
      (hderiv_eq ▸ hint12.add hint3) ?_
    intro y hy
    simp [F, reg.bdry_zero y hy]
  simp_rw [hderiv_eq] at hzero
  rw [integral_add hint12 hint3, integral_add hint1 hint2,
    integral_const_mul] at hzero
  have hre := congrArg Complex.re hzero
  simp only [Complex.add_re, Complex.zero_re] at hre
  have hre1 : (2 * ∫ y : ℝ, ((y : ℂ) * g y) * starRingEnd ℂ (dyFun g y) ∂D.measure).re =
      2 * yInnerRe D (fun y : ℝ ↦ (y : ℂ) * g y) (dyFun g) := by
    rw [Complex.mul_re]
    norm_num [yInnerRe_apply, yInner_def]
  have hre2 :
      (∫ y : ℝ, ((y : ℂ) * dyFun g y) * starRingEnd ℂ ((y : ℂ) * dyFun g y) ∂D.measure).re =
      yNormSq D (fun y : ℝ ↦ (y : ℂ) * dyFun g y) := by
    rw [← yInner_def, ← yInnerRe_apply, yInnerRe_self_eq_yNormSq]
  have hre3 : (∫ y : ℝ, (((y : ℂ) ^ 2) * g y) * starRingEnd ℂ (dyyFun g y) ∂D.measure).re =
      yInnerRe D (fun y : ℝ ↦ ((y : ℂ) ^ 2) * g y) (dyyFun g) := by
    rw [← yInner_def, ← yInnerRe_apply]
  rw [hre1, hre2, hre3,
    yInnerRe_y_mul_dyFun reg.diff_g reg.memLp_g reg.memLp_y_g reg.memLp_dy reg.bdry_zero] at hre
  have hk2 : yInnerRe D (fun y : ℝ ↦ ((y : ℂ) ^ 2) * g y)
      (fun y ↦ (((k : ℝ) ^ 2 : ℝ) : ℂ) * g y) =
      (k : ℝ) ^ 2 * yNormSq D (fun y : ℝ ↦ (y : ℂ) * g y) := by
    rw [yInnerRe_const_mul_right]
    congr 1
    rw [yInnerRe_apply, yInner_def, yNormSq_def]
    have hfn : (fun y : ℝ ↦ (((y : ℂ) ^ 2) * g y) * starRingEnd ℂ (g y)) =
        fun y : ℝ ↦ ((‖(y : ℂ) * g y‖ ^ 2 : ℝ) : ℂ) := by
      ext y
      have hnorm : g y * starRingEnd ℂ (g y) = ((‖g y‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj']; norm_cast
      rw [mul_assoc, hnorm, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      push_cast
      ring
    rw [hfn, integral_complex_ofReal, Complex.ofReal_re]
  have hml : modeLap k g = fun y ↦ dyyFun g y - (((k : ℝ) ^ 2 : ℝ) : ℂ) * g y := by
    ext y; rw [modeLap_apply]; push_cast; rfl
  rw [hml, yInnerRe_sub_right reg.memLp_y2_g reg.memLp_dyy (reg.memLp_g.const_mul _), hk2,
    weightedModeGradSq_def]
  linarith

/-- Shear-advection commutator identity
`ℜ⟨2 iky ∂_y g + ik g, ik y² g⟩ = -2 k² ‖y g‖²` used in `(4.4)` and `(4.48)`. -/
theorem yInnerRe_shear_commutator {D : VerticalDomain} {k : ℤ} {g : ℝ → ℂ}
    (reg : ModeProfileRegular D g) :
    yInnerRe D
        (fun y : ℝ ↦ 2 * Complex.I * (k : ℂ) * (y : ℂ) * dyFun g y + Complex.I * (k : ℂ) * g y)
        (fun y : ℝ ↦ Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) * g y) =
      -2 * (k : ℝ) ^ 2 * yNormSq D (fun y : ℝ ↦ (y : ℂ) * g y) := by
  let F : ℝ → ℝ := fun y ↦ y ^ 3 * ‖g y‖ ^ 2
  have hF_deriv : ∀ y : ℝ, HasDerivAt F
      (3 * ‖(y : ℂ) * g y‖ ^ 2 +
        2 * (((y : ℂ) * dyFun g y) * starRingEnd ℂ (((y : ℂ) ^ 2) * g y)).re) y := by
    intro y
    refine ((hasDerivAt_pow 3 y).mul (hasDerivAt_norm_sq_complex (reg.diff_g y))).congr_deriv ?_
    have h1 : ‖(y : ℂ) * g y‖ ^ 2 = y ^ 2 * ‖g y‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have h2 : (((y : ℂ) * dyFun g y) * starRingEnd ℂ (((y : ℂ) ^ 2) * g y)).re =
        y ^ 3 * (g y * starRingEnd ℂ (dyFun g y)).re := by
      rw [map_mul, map_pow, Complex.conj_ofReal]
      have hconj : dyFun g y * starRingEnd ℂ (g y) =
          starRingEnd ℂ (g y * starRingEnd ℂ (dyFun g y)) := by
        rw [map_mul, Complex.conj_conj, mul_comm]
      have hprod : ((y : ℂ) * dyFun g y) * ((y : ℂ) ^ 2 * starRingEnd ℂ (g y)) =
          ((y ^ 3 : ℝ) : ℂ) * (dyFun g y * starRingEnd ℂ (g y)) := by
        push_cast; ring
      rw [hprod, hconj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.conj_re]
    rw [h1, h2]
    push_cast
    ring
  have hderiv_eq : deriv F = fun y : ℝ ↦
      3 * ‖(y : ℂ) * g y‖ ^ 2 +
        2 * (((y : ℂ) * dyFun g y) * starRingEnd ℂ (((y : ℂ) ^ 2) * g y)).re := by
    ext y; exact (hF_deriv y).deriv
  have hF_cont : Continuous F := by
    have hc := reg.diff_g.continuous
    fun_prop
  have hF_int : Integrable F D.measure := by
    refine (reg.memLp_y_g.norm.integrable_mul reg.memLp_y2_g.norm).mono'
      hF_cont.aestronglyMeasurable ?_
    filter_upwards with y
    have hnormF : ‖F y‖ = |y| ^ 3 * ‖g y‖ ^ 2 := by
      change |y ^ 3 * ‖g y‖ ^ 2| = |y| ^ 3 * ‖g y‖ ^ 2
      rw [abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (‖g y‖))]
    have hnormR : ‖(y : ℂ) * g y‖ * ‖((y : ℂ) ^ 2) * g y‖ = |y| ^ 3 * ‖g y‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      ring
    rw [hnormF, Pi.mul_apply, hnormR]
  have hint1 : Integrable (fun y : ℝ ↦ 3 * ‖(y : ℂ) * g y‖ ^ 2) D.measure :=
    (integrable_norm_sq_of_memLp reg.memLp_y_g).const_mul 3
  have hint_prod : Integrable
      (fun y : ℝ ↦ ((y : ℂ) * dyFun g y) * starRingEnd ℂ (((y : ℂ) ^ 2) * g y)) D.measure :=
    integrable_mul_conj_of_memLp reg.memLp_y_dy reg.memLp_y2_g
  have hint2 : Integrable
      (fun y : ℝ ↦ 2 * (((y : ℂ) * dyFun g y) * starRingEnd ℂ (((y : ℂ) ^ 2) * g y)).re)
      D.measure :=
    (Complex.reCLM.integrable_comp hint_prod).const_mul 2
  have hzero : ∫ y, deriv F y ∂D.measure = 0 := by
    refine integral_deriv_eq_zero_of_bdry (fun y ↦ (hF_deriv y).differentiableAt) hF_int
      (hderiv_eq ▸ hint1.add hint2) ?_
    intro y hy
    simp [F, reg.bdry_zero y hy]
  simp_rw [hderiv_eq] at hzero
  rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul, ← yNormSq_def] at hzero
  have hpoint : (fun y : ℝ ↦
      (2 * Complex.I * (k : ℂ) * (y : ℂ) * dyFun g y + Complex.I * (k : ℂ) * g y) *
        starRingEnd ℂ (Complex.I * (k : ℂ) * ((y : ℂ) ^ 2) * g y)) =
      fun y : ℝ ↦ ((k : ℝ) ^ 2 : ℂ) *
        (2 * (((y : ℂ) * dyFun g y) * starRingEnd ℂ (((y : ℂ) ^ 2) * g y)) +
          ((‖(y : ℂ) * g y‖ ^ 2 : ℝ) : ℂ)) := by
    ext y
    have hnorm : g y * starRingEnd ℂ (g y) = ((‖g y‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj']; norm_cast
    have hy_norm :
        ((‖(y : ℂ) * g y‖ ^ 2 : ℝ) : ℂ) = ((y : ℂ) ^ 2) * (g y * starRingEnd ℂ (g y)) := by
      rw [hnorm, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      push_cast; ring
    rw [hy_norm]
    simp only [map_mul, map_pow, Complex.conj_I, map_intCast, Complex.conj_ofReal]
    push_cast
    calc
      (2 * Complex.I * (k : ℝ) * (y : ℂ) * dyFun g y + Complex.I * (k : ℝ) * g y) *
          (-Complex.I * (k : ℝ) * (y : ℂ) ^ 2 * starRingEnd ℂ (g y)) =
          -(Complex.I ^ 2) * ((k : ℝ) : ℂ) ^ 2 *
            (2 * ((y : ℂ) * dyFun g y * ((y : ℂ) ^ 2 * starRingEnd ℂ (g y))) +
              (y : ℂ) ^ 2 * (g y * starRingEnd ℂ (g y))) := by ring
      _ = ((k : ℝ) : ℂ) ^ 2 *
            (2 * ((y : ℂ) * dyFun g y * ((y : ℂ) ^ 2 * starRingEnd ℂ (g y))) +
              (y : ℂ) ^ 2 * (g y * starRingEnd ℂ (g y))) := by simp [Complex.I_sq]
  have hint_normC : Integrable (fun y : ℝ ↦ ((‖(y : ℂ) * g y‖ ^ 2 : ℝ) : ℂ)) D.measure :=
    Complex.ofRealCLM.integrable_comp (integrable_norm_sq_of_memLp reg.memLp_y_g)
  rw [yInnerRe_apply, yInner_def, hpoint, integral_const_mul,
    integral_add (hint_prod.const_mul 2) hint_normC,
    integral_const_mul, integral_complex_ofReal]
  have hre_prod :
      (∫ y : ℝ, (((y : ℂ) * dyFun g y) * starRingEnd ℂ (((y : ℂ) ^ 2) * g y)).re ∂D.measure) =
      (∫ y : ℝ, ((y : ℂ) * dyFun g y) * starRingEnd ℂ (((y : ℂ) ^ 2) * g y) ∂D.measure).re :=
    Complex.reCLM.integral_comp_comm hint_prod
  rw [hre_prod] at hzero
  have hcast : ((k : ℝ) : ℂ) ^ 2 = (((k : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  rw [← yNormSq_def]
  nlinarith

/-- Cross-term bound `|ℜ⟨Δ_k g, iky ∂_y g⟩| ≤ |k| √(modeGradSq (∂_y g)) √(weightedModeGradSq g)`
used in `(4.9)` and `(4.62)`. -/
theorem abs_yInnerRe_modeLap_I_mul_y_dyFun_le {D : VerticalDomain} {k : ℤ} {g : ℝ → ℂ}
    (reg : ModeProfileRegular D g) :
    |yInnerRe D (modeLap k g) (fun y : ℝ ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun g y)| ≤
      |(k : ℝ)| * Real.sqrt (modeGradSq D k (dyFun g)) *
        Real.sqrt (weightedModeGradSq D k g) := by
  let rhs : ℝ → ℂ := fun y : ℝ ↦ Complex.I * (k : ℂ) * (y : ℂ) * dyFun g y
  have hrhs : MemLp rhs 2 D.measure := by
    have heq : rhs = fun y : ℝ ↦ (Complex.I * (k : ℂ)) * ((y : ℂ) * dyFun g y) := by
      ext y; simp [rhs, mul_assoc]
    rw [heq]
    exact reg.memLp_y_dy.const_mul _
  have hml : modeLap k g = fun y ↦ dyyFun g y - ((k : ℝ) ^ 2 : ℂ) * g y := by
    ext y; exact modeLap_apply k g y
  have hsplit : yInnerRe D (modeLap k g) rhs =
      yInnerRe D (dyyFun g) rhs -
        yInnerRe D (fun y ↦ ((k : ℝ) ^ 2 : ℂ) * g y) rhs := by
    rw [hml]
    exact yInnerRe_sub_left reg.memLp_dyy (reg.memLp_g.const_mul _) hrhs
  have h1 : |yInnerRe D (dyyFun g) rhs| ≤
      |(k : ℝ)| * (yNorm D (dyyFun g) * yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun g y)) := by
    have hnorm : yNorm D rhs = |(k : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun g y) := by
      rw [yNorm_def, yNorm_def, yNormSq_def, yNormSq_def]
      have hfn : (fun y ↦ ‖rhs y‖ ^ 2) =
          fun y : ℝ ↦ |(k : ℝ)| ^ 2 * ‖(y : ℂ) * dyFun g y‖ ^ 2 := by
        ext y
        simp only [rhs, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
        ring
      rw [hfn, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]
    calc
      |yInnerRe D (dyyFun g) rhs| ≤ yNorm D (dyyFun g) * yNorm D rhs :=
        abs_yInnerRe_le_yNorm_mul_yNorm reg.memLp_dyy hrhs
      _ = |(k : ℝ)| * (yNorm D (dyyFun g) * yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun g y)) := by
        rw [hnorm]; ring
  have h2 : |yInnerRe D (fun y ↦ ((k : ℝ) ^ 2 : ℂ) * g y) rhs| ≤
      |(k : ℝ)| * ((|(k : ℝ)| * yNorm D (dyFun g)) *
        (|(k : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * g y))) := by
    have hrew : yInnerRe D (fun y ↦ ((k : ℝ) ^ 2 : ℂ) * g y) rhs =
        yInnerRe D (fun y : ℝ ↦ ((k : ℝ) ^ 2 : ℂ) * ((y : ℂ) * g y))
          (fun y ↦ Complex.I * (k : ℂ) * dyFun g y) := by
      rw [yInnerRe_apply, yInnerRe_apply, yInner_def, yInner_def]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      simp only [rhs, map_mul, Complex.conj_ofReal]
      ring
    rw [hrew]
    have hl : yNorm D (fun y : ℝ ↦ ((k : ℝ) ^ 2 : ℂ) * ((y : ℂ) * g y)) =
        |(k : ℝ)| ^ 2 * yNorm D (fun y : ℝ ↦ (y : ℂ) * g y) := by
      rw [yNorm_def, yNorm_def, yNormSq_def, yNormSq_def]
      have hfn : (fun y : ℝ ↦ ‖((k : ℝ) ^ 2 : ℂ) * ((y : ℂ) * g y)‖ ^ 2) =
          fun y : ℝ ↦ (|(k : ℝ)| ^ 2) ^ 2 * ‖(y : ℂ) * g y‖ ^ 2 := by
        ext y
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      rw [hfn, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
    have hr : yNorm D (fun y ↦ Complex.I * (k : ℂ) * dyFun g y) =
        |(k : ℝ)| * yNorm D (dyFun g) := by
      rw [yNorm_def, yNorm_def, yNormSq_def, yNormSq_def]
      have hfn : (fun y ↦ ‖Complex.I * (k : ℂ) * dyFun g y‖ ^ 2) =
          fun y ↦ |(k : ℝ)| ^ 2 * ‖dyFun g y‖ ^ 2 := by
        ext y
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
        ring
      rw [hfn, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]
    calc
      |yInnerRe D (fun y : ℝ ↦ ((k : ℝ) ^ 2 : ℂ) * ((y : ℂ) * g y))
          (fun y ↦ Complex.I * (k : ℂ) * dyFun g y)|
          ≤ yNorm D (fun y : ℝ ↦ ((k : ℝ) ^ 2 : ℂ) * ((y : ℂ) * g y)) *
              yNorm D (fun y ↦ Complex.I * (k : ℂ) * dyFun g y) :=
            abs_yInnerRe_le_yNorm_mul_yNorm (reg.memLp_y_g.const_mul _)
              (reg.memLp_dy.const_mul (Complex.I * (k : ℂ)))
      _ = |(k : ℝ)| * ((|(k : ℝ)| * yNorm D (dyFun g)) *
            (|(k : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * g y))) := by
            rw [hl, hr]; ring
  have hdy2 : dyFun (dyFun g) = dyyFun g := dyFun_dyFun g
  have h2d : yNorm D (dyyFun g) * yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun g y) +
      (|(k : ℝ)| * yNorm D (dyFun g)) * (|(k : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * g y)) ≤
      Real.sqrt (modeGradSq D k (dyFun g)) * Real.sqrt (weightedModeGradSq D k g) := by
    rw [← Real.sqrt_mul (modeGradSq_nonneg D k (dyFun g))]
    have hnonneg : 0 ≤ yNorm D (dyyFun g) * yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun g y) +
        (|(k : ℝ)| * yNorm D (dyFun g)) * (|(k : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * g y)) := by
      positivity [yNorm_nonneg D (dyyFun g), yNorm_nonneg D (fun y : ℝ ↦ (y : ℂ) * dyFun g y),
        yNorm_nonneg D (dyFun g), yNorm_nonneg D (fun y : ℝ ↦ (y : ℂ) * g y)]
    rw [← Real.sqrt_sq hnonneg]
    refine Real.sqrt_le_sqrt ?_
    have heq1 : modeGradSq D k (dyFun g) =
        yNorm D (dyyFun g) ^ 2 + (|(k : ℝ)| * yNorm D (dyFun g)) ^ 2 := by
      rw [modeGradSq_def, hdy2, ← sq_yNorm, ← sq_yNorm, mul_pow, sq_abs]
    have heq2 : weightedModeGradSq D k g =
        yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun g y) ^ 2 +
          (|(k : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * g y)) ^ 2 := by
      rw [weightedModeGradSq_def, ← sq_yNorm, ← sq_yNorm, mul_pow, sq_abs]
    rw [heq1, heq2]
    nlinarith [sq_nonneg (yNorm D (dyyFun g) * (|(k : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * g y)) -
      (|(k : ℝ)| * yNorm D (dyFun g)) * yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun g y))]
  rw [hsplit]
  calc
    |yInnerRe D (dyyFun g) rhs - yInnerRe D (fun y ↦ ((k : ℝ) ^ 2 : ℂ) * g y) rhs|
        ≤ |yInnerRe D (dyyFun g) rhs| + |yInnerRe D (fun y ↦ ((k : ℝ) ^ 2 : ℂ) * g y) rhs| :=
          abs_sub _ _
    _ ≤ |(k : ℝ)| * (yNorm D (dyyFun g) * yNorm D (fun y : ℝ ↦ (y : ℂ) * dyFun g y) +
          (|(k : ℝ)| * yNorm D (dyFun g)) * (|(k : ℝ)| * yNorm D (fun y : ℝ ↦ (y : ℂ) * g y))) := by
          linarith
    _ ≤ |(k : ℝ)| * (Real.sqrt (modeGradSq D k (dyFun g)) *
          Real.sqrt (weightedModeGradSq D k g)) :=
          mul_le_mul_of_nonneg_left h2d (abs_nonneg _)
    _ = |(k : ℝ)| * Real.sqrt (modeGradSq D k (dyFun g)) *
          Real.sqrt (weightedModeGradSq D k g) := by ring

/-- Zero-mode third-derivative identity `\eqref{3.8}` on all three vertical domains `D`, recording
the exact finite-channel boundary trace `-D.channelBdrySq (dyFun g)`. -/
theorem integral_y_sq_dyFun_mul_dyyy {D : VerticalDomain} {g : ℝ → ℝ}
    (reg : ZeroModeRegular D g) :
    ∫ y, (y ^ 2 * dyFun g y) * dyFun (dyyFun g) y ∂D.measure =
      -yNormSq D (fun y ↦ y * dyyFun g y) + yNormSq D (dyFun g) -
        D.channelBdrySq (dyFun g) := by
  let F : ℝ → ℝ := fun y ↦ (y * dyFun g y) * (y * dyyFun g y)
  have hdy2 : dyFun (dyFun g) = dyyFun g := dyFun_dyFun g
  have hy_dy : ∀ y, HasDerivAt (fun z ↦ z * dyFun g z) (dyFun g y + y * dyyFun g y) y := by
    intro y
    refine ((hasDerivAt_id y).mul (reg.diff_dy y).hasDerivAt).congr_deriv ?_
    rw [id_eq, one_mul, ← dyFun_apply (dyFun g) y, hdy2]
  have hy_dyy : ∀ y, HasDerivAt (fun z ↦ z * dyyFun g z)
      (dyyFun g y + y * dyFun (dyyFun g) y) y := by
    intro y
    refine ((hasDerivAt_id y).mul (reg.diff_dyy y).hasDerivAt).congr_deriv ?_
    rw [id_eq, one_mul, ← dyFun_apply (dyyFun g) y]
  have hF_deriv : ∀ y, HasDerivAt F
      ((2 * ((y * dyFun g y) * dyyFun g y) + (y * dyyFun g y) ^ 2) +
        (y ^ 2 * dyFun g y) * dyFun (dyyFun g) y) y := by
    intro y
    refine ((hy_dy y).mul (hy_dyy y)).congr_deriv ?_
    ring
  have hderiv_eq : deriv F = fun y ↦
      (2 * ((y * dyFun g y) * dyyFun g y) + (y * dyyFun g y) ^ 2) +
        (y ^ 2 * dyFun g y) * dyFun (dyyFun g) y := by
    ext y; exact (hF_deriv y).deriv
  have hint1 : Integrable (fun y ↦ 2 * ((y * dyFun g y) * dyyFun g y)) D.measure :=
    (integrable_mul_of_memLp_real reg.memLp_y_dy reg.memLp_dyy).const_mul 2
  have hint2 : Integrable (fun y ↦ (y * dyyFun g y) ^ 2) D.measure := by
    simpa [sq] using integrable_mul_of_memLp_real reg.memLp_y_dyy reg.memLp_y_dyy
  have hint3 : Integrable (fun y ↦ (y ^ 2 * dyFun g y) * dyFun (dyyFun g) y) D.measure :=
    reg.integrable_y2_dy_dyyy
  have hint12 : Integrable
      (fun y ↦ 2 * ((y * dyFun g y) * dyyFun g y) + (y * dyyFun g y) ^ 2) D.measure :=
    hint1.add hint2
  have hzero : ∫ y, deriv F y ∂D.measure = 0 := by
    refine integral_deriv_eq_zero_of_bdry (fun y ↦ (hF_deriv y).differentiableAt)
      (integrable_mul_of_memLp_real reg.memLp_y_dy reg.memLp_y_dyy)
      (hderiv_eq ▸ hint12.add hint3) ?_
    intro y hy
    change (y * dyFun g y) * (y * dyyFun g y) = 0
    rw [reg.bdry_dyy_zero y hy, mul_zero, mul_zero]
  simp_rw [hderiv_eq] at hzero
  rw [integral_add hint12 hint3, integral_add hint1 hint2,
    integral_const_mul] at hzero
  have hsq : ∫ y, (y * dyyFun g y) ^ 2 ∂D.measure = yNormSq D (fun y ↦ y * dyyFun g y) := by
    rw [yNormSq_def]
    congr 1; ext y; rw [Real.norm_eq_abs, sq_abs]
  have hibp := two_mul_integral_y_mul_dyFun_real reg.diff_dy reg.memLp_dy reg.memLp_y_dy
    (hdy2.symm ▸ reg.memLp_dyy)
  rw [hdy2] at hibp
  rw [hsq] at hzero
  linarith

theorem integral_y_sq_dyFun_mul_dyyy_le {D : VerticalDomain} {g : ℝ → ℝ}
    (reg : ZeroModeRegular D g) :
    ∫ y, (y ^ 2 * dyFun g y) * dyFun (dyyFun g) y ∂D.measure ≤
      -yNormSq D (fun y ↦ y * dyyFun g y) + yNormSq D (dyFun g) := by
  rw [integral_y_sq_dyFun_mul_dyyy reg]
  linarith [D.channelBdrySq_nonneg (dyFun g)]

end Papers.arxiv_2610_07598
