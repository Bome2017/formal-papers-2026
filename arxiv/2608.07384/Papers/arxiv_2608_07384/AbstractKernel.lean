module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Goldberg, Antoine Vinciguerra, "A
   Formalization of the Laplace Transform and Its Inversion in Lean 4", arXiv:2608.07384,
   https://arxiv.org/abs/2608.07384. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Abstract Laplace Kernel and Real-Axis Specialization

Formalizes the abstract generalized Laplace kernel on a complete normed `ℂ`-algebra `E`, its
linearity and parameter-addition rules, its specialization to the real axis inside `ℂ` via a
pushed-forward Lebesgue measure on `[0, ∞)`, and the direct positive half-line and truncated
Laplace transforms from arXiv:2608.07384 (Sections 2.1, 3.1, and 3.2; eqs. `eq:laplace` and
`eq:finite-laplace`).

## Main definitions

- `Papers.arxiv_2608_07384.laplaceKernel`: abstract exponential kernel `exp (-L e p)`.
- `Papers.arxiv_2608_07384.fullLaplaceKernel`: weighted integrand `f e * exp (-L e p)`.
- `Papers.arxiv_2608_07384.generalizedLaplaceTransform`: Bochner integral of
  `fullLaplaceKernel` with respect to a measure on `S ⊆ E`.
- `Papers.arxiv_2608_07384.realLine`, `realToRealLine`, `realLineToReal`: the real axis
  `{z : ℂ | z.im = 0}` and its measurable equivalence with `ℝ`.
- `Papers.arxiv_2608_07384.muReal`, `muRealLine`, `realLaplaceTransform`: specialization of
  `generalizedLaplaceTransform` to the pushed-forward Lebesgue measure on `[0, ∞)`.
- `Papers.arxiv_2608_07384.laplaceTransform`, `finiteLaplaceTransform`: direct positive
  half-line and truncated Laplace transforms on `(0, ∞)` and `(0, T]`.

## Main results

- `Papers.arxiv_2608_07384.generalizedLaplaceTransform_smul`,
  `generalizedLaplaceTransform_add`: scalar and additive linearity of the abstract transform.
- `Papers.arxiv_2608_07384.generalizedLaplaceTransform_add_param`: parameter-addition rule
  when `L e (p₁ + p₂) = L e p₁ + L e p₂` with commuting values.
- `Papers.arxiv_2608_07384.realLaplaceTransform_eq`: unfolds `realLaplaceTransform` to the
  explicit Lebesgue integral over `muReal`.
- `Papers.arxiv_2608_07384.realLaplaceTransform_eq_laplaceTransform`: equates the
  pushed-forward real-axis transform with the direct `(0, ∞)` set integral.
-/

public section

namespace Papers.arxiv_2608_07384

open MeasureTheory Set

section AbstractKernelBasic

variable {E : Type*} [NormedRing E]

/-- The abstract Laplace exponential kernel `exp (-L e p)` on a normed ring `E`. -/
noncomputable def laplaceKernel {S : Set E} (L : S → ℂ → E) (e : S) (p : ℂ) : E :=
  NormedSpace.exp (-(L e p))

/-- The integrand `f e * exp (-L e p)` of the generalized Laplace transform. -/
noncomputable def fullLaplaceKernel {S : Set E} (L : S → ℂ → E) (f : S → E) (p : ℂ) : S → E :=
  fun e ↦ f e * laplaceKernel L e p

/-- Evaluation of `laplaceKernel` at `p = 0` when `L e 0 = 0`. -/
theorem laplaceKernel_zero_of_map_zero {S : Set E} {L : S → ℂ → E} {e : S} (hL : L e 0 = 0) :
    laplaceKernel L e 0 = 1 := by
  simp [laplaceKernel, hL]

/-- Pointwise additivity of `fullLaplaceKernel`. -/
theorem fullLaplaceKernel_add {S : Set E} (L : S → ℂ → E) (f g : S → E) (p : ℂ) (e : S) :
    fullLaplaceKernel L (fun x ↦ f x + g x) p e =
      fullLaplaceKernel L f p e + fullLaplaceKernel L g p e := by
  simp [fullLaplaceKernel, add_mul]

end AbstractKernelBasic

section AbstractKernelAlgebra

variable {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]

/-- The generalized Laplace transform on a subset `S ⊆ E` with exponent map `L` and measure `μ`. -/
noncomputable def generalizedLaplaceTransform
    [MeasurableSpace E] {S : Set E} (L : S → ℂ → E) (f : S → E) (μ : Measure S) : ℂ → E :=
  fun p ↦ ∫ e, fullLaplaceKernel L f p e ∂μ

/-- Pointwise scalar multiplication of `fullLaplaceKernel`. -/
theorem fullLaplaceKernel_smul {S : Set E} (L : S → ℂ → E) (c : ℂ) (f : S → E) (p : ℂ) (e : S) :
    fullLaplaceKernel L (fun x ↦ c • f x) p e = c • fullLaplaceKernel L f p e := by
  simp [fullLaplaceKernel]

/-- Scalar linearity of the generalized Laplace transform. -/
theorem generalizedLaplaceTransform_smul [MeasurableSpace E]
    {S : Set E} (L : S → ℂ → E) (c : ℂ) (f : S → E) (μ : Measure S) (p : ℂ) :
    generalizedLaplaceTransform L (fun e ↦ c • f e) μ p =
      c • generalizedLaplaceTransform L f μ p := by
  unfold generalizedLaplaceTransform
  have hfun :
      (fun e ↦ fullLaplaceKernel L (fun x ↦ c • f x) p e) =
        fun e ↦ c • fullLaplaceKernel L f p e := by
    funext e
    exact fullLaplaceKernel_smul L c f p e
  rw [hfun, integral_smul]

/-- Additivity of the generalized Laplace transform under integrability of both kernels. -/
theorem generalizedLaplaceTransform_add [MeasurableSpace E]
    {S : Set E} (L : S → ℂ → E) {f g : S → E} {μ : Measure S} {p : ℂ}
    (hf : Integrable (fullLaplaceKernel L f p) μ)
    (hg : Integrable (fullLaplaceKernel L g p) μ) :
    generalizedLaplaceTransform L (fun e ↦ f e + g e) μ p =
      generalizedLaplaceTransform L f μ p + generalizedLaplaceTransform L g μ p := by
  unfold generalizedLaplaceTransform
  have hfun :
      (fun e ↦ fullLaplaceKernel L (fun x ↦ f x + g x) p e) =
        fun e ↦ fullLaplaceKernel L f p e + fullLaplaceKernel L g p e := by
    funext e
    exact fullLaplaceKernel_add L f g p e
  rw [hfun, integral_add hf hg]

/-- The generalized Laplace transform of the zero function is zero. -/
theorem generalizedLaplaceTransform_zero [MeasurableSpace E]
    {S : Set E} (L : S → ℂ → E) (μ : Measure S) (p : ℂ) :
    generalizedLaplaceTransform L (fun _ ↦ (0 : E)) μ p = 0 := by
  simp [generalizedLaplaceTransform, fullLaplaceKernel]

/-- Negation rule for the generalized Laplace transform. -/
theorem generalizedLaplaceTransform_neg [MeasurableSpace E]
    {S : Set E} (L : S → ℂ → E) (f : S → E) (μ : Measure S) (p : ℂ) :
    generalizedLaplaceTransform L (fun e ↦ -f e) μ p =
      -generalizedLaplaceTransform L f μ p := by
  unfold generalizedLaplaceTransform
  have hfun :
      (fun e ↦ fullLaplaceKernel L (fun x ↦ -f x) p e) =
        fun e ↦ -fullLaplaceKernel L f p e := by
    funext e
    simp [fullLaplaceKernel]
  rw [hfun, integral_neg]

/-- Subtraction rule for the generalized Laplace transform. -/
theorem generalizedLaplaceTransform_sub [MeasurableSpace E]
    {S : Set E} (L : S → ℂ → E) {f g : S → E} {μ : Measure S} {p : ℂ}
    (hf : Integrable (fullLaplaceKernel L f p) μ)
    (hg : Integrable (fullLaplaceKernel L g p) μ) :
    generalizedLaplaceTransform L (fun e ↦ f e - g e) μ p =
      generalizedLaplaceTransform L f μ p - generalizedLaplaceTransform L g μ p := by
  unfold generalizedLaplaceTransform
  have hfun :
      (fun e ↦ fullLaplaceKernel L (fun x ↦ f x - g x) p e) =
        fun e ↦ fullLaplaceKernel L f p e - fullLaplaceKernel L g p e := by
    funext e
    simp [fullLaplaceKernel, sub_mul]
  rw [hfun, integral_sub hf hg]

end AbstractKernelAlgebra

section AbstractKernelComplete

variable {E : Type*} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]

/-- Multiplicative splitting of the abstract Laplace kernel under additive commuting `L`. -/
theorem laplaceKernel_add {S : Set E} {L : S → ℂ → E} {e : S} {p₁ p₂ : ℂ}
    (hL : L e (p₁ + p₂) = L e p₁ + L e p₂) (hcomm : Commute (L e p₁) (L e p₂)) :
    laplaceKernel L e (p₁ + p₂) = laplaceKernel L e p₁ * laplaceKernel L e p₂ := by
  let _ : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℂ E
  unfold laplaceKernel
  rw [hL, neg_add_rev]
  have hcomm_neg : Commute (-(L e p₂)) (-(L e p₁)) := hcomm.symm.neg_left.neg_right
  rw [NormedSpace.exp_add_of_commute hcomm_neg]
  exact hcomm_neg.exp

/-- Parameter addition at the level of `fullLaplaceKernel`. -/
theorem fullLaplaceKernel_add_param {S : Set E} {L : S → ℂ → E} (f : S → E) {p₁ p₂ : ℂ} {e : S}
    (hL : L e (p₁ + p₂) = L e p₁ + L e p₂) (hcomm : Commute (L e p₁) (L e p₂)) :
    fullLaplaceKernel L f (p₁ + p₂) e =
      fullLaplaceKernel L (fullLaplaceKernel L f p₁) p₂ e := by
  simp [fullLaplaceKernel, laplaceKernel_add hL hcomm, mul_assoc]

/-- Parameter-addition rule for the generalized Laplace transform when `L` splits additively into
commuting elements. -/
theorem generalizedLaplaceTransform_add_param [MeasurableSpace E]
    {S : Set E} {L : S → ℂ → E} (f : S → E) (μ : Measure S) {p₁ p₂ : ℂ}
    (hL : ∀ e, L e (p₁ + p₂) = L e p₁ + L e p₂)
    (hcomm : ∀ e, Commute (L e p₁) (L e p₂)) :
    generalizedLaplaceTransform L f μ (p₁ + p₂) =
      generalizedLaplaceTransform L (fullLaplaceKernel L f p₁) μ p₂ := by
  unfold generalizedLaplaceTransform
  congr 1
  funext e
  exact fullLaplaceKernel_add_param f (hL e) (hcomm e)

end AbstractKernelComplete

section RealSpecialization

/-- The real axis `{z : ℂ | z.im = 0}` embedded as a subset of `ℂ`. -/
@[expose] def realLine : Set ℂ := {z : ℂ | z.im = 0}

/-- The canonical embedding `ℝ → realLine` mapping `x` to `(x : ℂ)`. -/
@[expose] def realToRealLine (x : ℝ) : realLine :=
  ⟨(x : ℂ), Complex.ofReal_im x⟩

/-- The canonical projection `realLine → ℝ` taking the real part. -/
@[expose] def realLineToReal (z : realLine) : ℝ :=
  z.1.re

/-- Left inverse relation `realLineToReal (realToRealLine x) = x`. -/
@[simp] theorem realLineToReal_realToRealLine (x : ℝ) :
    realLineToReal (realToRealLine x) = x :=
  Complex.ofReal_re x

/-- Right inverse relation `realToRealLine (realLineToReal z) = z`. -/
@[simp] theorem realToRealLine_realLineToReal (z : realLine) :
    realToRealLine (realLineToReal z) = z := by
  apply Subtype.ext
  exact Complex.ext rfl (by simpa [realToRealLine] using z.2.symm)

/-- Continuity of `realToRealLine`. -/
@[fun_prop] theorem continuous_realToRealLine : Continuous realToRealLine :=
  Complex.continuous_ofReal.subtype_mk _

/-- Continuity of `realLineToReal`. -/
@[fun_prop] theorem continuous_realLineToReal : Continuous realLineToReal :=
  Complex.continuous_re.comp continuous_subtype_val

/-- Measurability of `realToRealLine`. -/
@[fun_prop] theorem measurable_realToRealLine : Measurable realToRealLine :=
  continuous_realToRealLine.measurable

/-- Measurability of `realLineToReal`. -/
@[fun_prop] theorem measurable_realLineToReal : Measurable realLineToReal :=
  continuous_realLineToReal.measurable

/-- The embedding `realToRealLine` is a measurable embedding `ℝ → realLine`. -/
theorem measurableEmbedding_realToRealLine : MeasurableEmbedding realToRealLine := by
  refine MeasurableEquiv.measurableEmbedding
    { toFun := realToRealLine
      invFun := realLineToReal
      left_inv := realLineToReal_realToRealLine
      right_inv := realToRealLine_realLineToReal
      measurable_toFun := measurable_realToRealLine
      measurable_invFun := measurable_realLineToReal }

/-- Lebesgue measure on `ℝ` restricted to `[0, ∞)`. -/
noncomputable def muReal : Measure ℝ :=
  volume.restrict (Ici (0 : ℝ))

/-- Pushforward of `muReal` onto `realLine ⊆ ℂ`. -/
noncomputable def muRealLine : Measure realLine :=
  Measure.map realToRealLine muReal

/-- The exponent map `(x, z) ↦ x * z` on `realLine`. -/
@[expose] def realLineExponent (x : realLine) (z : ℂ) : ℂ :=
  (x : ℂ) * z

/-- Specialization of `generalizedLaplaceTransform` to complex-valued functions on `ℝ` via the
pushed-forward measure `muRealLine`. -/
noncomputable def realLaplaceTransform (f : ℝ → ℂ) : ℂ → ℂ :=
  generalizedLaplaceTransform realLineExponent (fun x ↦ f (realLineToReal x)) muRealLine

/-- Direct Bochner-integral definition of the Laplace transform on `(0, ∞)`. -/
noncomputable def laplaceTransform (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), f t * Complex.exp (-s * (t : ℂ))

/-- Truncated Laplace transform on `(0, T]`. -/
noncomputable def finiteLaplaceTransform (f : ℝ → ℂ) (s : ℂ) (T : ℝ) : ℂ :=
  ∫ t in Ioc (0 : ℝ) T, f t * Complex.exp (-s * (t : ℂ))

/-- Characterization of `laplaceTransform` as a set integral over `(0, ∞)`. -/
theorem laplaceTransform_eq_integral (f : ℝ → ℂ) (s : ℂ) :
    laplaceTransform f s = ∫ t in Ioi (0 : ℝ), f t * Complex.exp (-s * (t : ℂ)) := by
  rfl

/-- Characterization of `finiteLaplaceTransform` as a set integral over `(0, T]`. -/
theorem finiteLaplaceTransform_eq_integral (f : ℝ → ℂ) (s : ℂ) (T : ℝ) :
    finiteLaplaceTransform f s T = ∫ t in Ioc (0 : ℝ) T, f t * Complex.exp (-s * (t : ℂ)) := by
  rfl

/-- Characterization of `muReal` as `volume.restrict (Ici 0)`. -/
theorem muReal_eq : muReal = volume.restrict (Ici (0 : ℝ)) := by
  rfl

/-- `RealLaplaceTransformIs`: unfolding `realLaplaceTransform` to the explicit Lebesgue integral
`∫ t, exp (-p * t) * f t ∂muReal`. -/
theorem realLaplaceTransform_eq (f : ℝ → ℂ) (p : ℂ) :
    realLaplaceTransform f p = ∫ t, Complex.exp (-p * (t : ℂ)) * f t ∂muReal := by
  unfold realLaplaceTransform generalizedLaplaceTransform muRealLine
  rw [measurableEmbedding_realToRealLine.integral_map]
  congr 1
  funext t
  simp only [fullLaplaceKernel, laplaceKernel, realLineExponent, realLineToReal_realToRealLine,
    ← Complex.exp_eq_exp_ℂ]
  change f t * Complex.exp (-((t : ℂ) * p)) = Complex.exp (-p * (t : ℂ)) * f t
  ring_nf

/-- Equivalence of `realLaplaceTransform` (on `[0, ∞)` via pushed-forward measure) and the direct
set-integral `laplaceTransform` (on `(0, ∞)`). -/
theorem realLaplaceTransform_eq_laplaceTransform (f : ℝ → ℂ) (s : ℂ) :
    realLaplaceTransform f s = laplaceTransform f s := by
  rw [realLaplaceTransform_eq, muReal_eq, laplaceTransform_eq_integral]
  have hrestrict : volume.restrict (Ici (0 : ℝ)) = volume.restrict (Ioi (0 : ℝ)) :=
    (Measure.restrict_congr_set Ioi_ae_eq_Ici).symm
  rw [hrestrict]
  congr 1
  funext t
  ring

end RealSpecialization

end Papers.arxiv_2608_07384
