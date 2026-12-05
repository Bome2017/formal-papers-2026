module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shintaro Akamine, Wonjoo Lee, Seong-Deog Yang,
"Bernstein-type Theorems for constant mean curvature surfaces in the three-dimensional light cone",
arXiv:2603.17727 (v1), https://arxiv.org/abs/2603.17727. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv-2603.17727/README.md.
-/

public import PaperLib.Geometry.StrebelDessinModuli.ConeSphericalMetric
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Complex.Conformal.Schwarzian
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import PaperLib.Geometry.StrebelDessinModuli.RingDomainMetric
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Conformal
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.Complex.Wirtinger.LeviForm

/-!
# Planar Wirtinger Calculus, Simply Connected Primitives, and Riemann-Sphere Schwarzian

This module develops the complex-analytic infrastructure for constant mean curvature and zero mean
curvature surfaces in the three-dimensional light cone (`arXiv:2603.17727v1`).

1. **Planar Wirtinger calculus**: one-variable Wirtinger operators `derivZ`, `derivZbar`,
   `derivZZ`, and `derivZZbar` on complex normed spaces, together with real-valued specializations
   `realDerivZ`, `realDerivZbar`, `realDerivZZ`, and `realDerivZZbar`, product and scalar-chain
   rules for `\mathrm{log} \circ \tau` and `\mathrm{exp} \circ \omega`, mixed second-derivative
   symmetry, and the fourfold bridges to `TauCeti.RiemannSurface.complexLaplacian` and
   `Laplacian.laplacian`.
2. **Simply connected planar domains**: existence of global holomorphic primitives
   (`exists_holomorphic_primitive_of_isSimplyConnected`) via `Differentiable.isExactOn_univ` and
   `TauCeti.riemannMapping_openPartialHomeomorph`, existence of holomorphic logarithms
   (`exists_holomorphic_log_of_isSimplyConnected`), and constancy of holomorphic maps of constant
   modulus (`eqOn_const_of_differentiableOn_norm_eq`).
3. **Meromorphic immersions and Riemann-sphere Schwarzian**: locally univalent holomorphic maps
   `g : ℂ → OnePoint ℂ` (`IsMeromorphicImmersionOn`), their global Schwarzian derivative
   `riemannSphereSchwarzian`, holomorphicity across simple poles, `\mathrm{GL}(2, ℂ)` Möbius
   invariance (`riemannSphereSchwarzian_smul_gl`), characterization of vanishing Schwarzian as
   `\mathrm{SL}(2, ℂ)` Möbius transformations (`riemannSphereSchwarzian_eq_zero_iff`), and entire
   rigidity when `S(g) / (g_z)^2` is bounded (`deriv_eq_const_of_schwarzian_div_sq_bounded`).

## Main declarations

* `derivZ`, `derivZbar`, `derivZZ`, `derivZZbar`: first- and second-order planar Wirtinger
  operators on maps `ℂ → E`.
* `realDerivZ`, `realDerivZbar`, `realDerivZZ`, `realDerivZZbar`: Wirtinger operators on
  real-valued planar functions `ℂ → ℝ`.
* `complexLaplacian_eq_four_mul_realDerivZZbar`, `laplacian_eq_four_mul_realDerivZZbar`:
  `\Delta u = 4 u_{z\bar z}`.
* `realDerivZ_log`, `realDerivZZ_log`, `realDerivZZbar_log`, `realDerivZ_exp`, `realDerivZZ_exp`,
  `realDerivZZbar_exp`: logarithmic and exponential Wirtinger chain rules.
* `exists_holomorphic_primitive_of_isSimplyConnected`,
  `exists_holomorphic_log_of_isSimplyConnected`, `eqOn_const_of_differentiableOn_norm_eq`:
  primitives, logarithms, and constant-modulus rigidity on planar domains.
* `IsMeromorphicImmersionOn`, `riemannSphereSchwarzian`, `differentiableOn_riemannSphereSchwarzian`,
  `riemannSphereSchwarzian_smul_gl`: Schwarzian calculus for meromorphic immersions into
  `OnePoint ℂ`.
* `sl2ToGL`, `riemannSphereSchwarzian_eq_zero_iff`: `\mathrm{SL}(2, ℂ)` Möbius characterization of
  meromorphic immersions with vanishing Schwarzian.
* `deriv_eq_const_of_schwarzian_div_sq_bounded`, `schwarzian_eq_zero_of_schwarzian_div_sq_bounded`,
  `riemannSphereSchwarzian_eq_zero_of_div_sq_bounded`: Liouville--Schwarzian rigidity for entire
  immersions.

## Source correspondence

* `arXiv:2603.17727v1`, Section 2.4 (`\label{Sec.2}`, `\eqref{Eq:202601180923AM}`) and Section 4
  (`\eqref{Eq:202507101519}`): `derivZ`, `derivZbar`, `derivZZ`, `derivZZbar`, `realDerivZ`,
  `realDerivZbar`, `realDerivZZ`, `realDerivZZbar`, `realDerivZ_log`, `realDerivZZ_log`,
  `realDerivZZbar_log`, `realDerivZ_exp`, `realDerivZZ_exp`, `realDerivZZbar_exp`.
* `arXiv:2603.17727v1`, Section 4.1 (`\label{lemma:Schwarzian_ZMC}`, `\label{prop:zmc}`):
  `exists_holomorphic_primitive_of_isSimplyConnected`,
  `exists_holomorphic_log_of_isSimplyConnected`, `eqOn_const_of_differentiableOn_norm_eq`,
  `deriv_eq_const_of_schwarzian_div_sq_bounded`, `schwarzian_eq_zero_of_schwarzian_div_sq_bounded`.
* `arXiv:2603.17727v1`, Section 4.2 (`\label{Liouville}`, `\label{Lem:202602190936PM}`,
  `\label{prop:negative}`): `IsMeromorphicImmersionOn`, `riemannSphereSchwarzian`,
  `differentiableOn_riemannSphereSchwarzian`, `riemannSphereSchwarzian_smul_gl`, `sl2ToGL`,
  `riemannSphereSchwarzian_eq_zero_iff`, `riemannSphereSchwarzian_eq_zero_of_div_sq_bounded`.

-/

public noncomputable section

open Complex Filter Function Metric OnePoint Set Topology
open scoped ComplexConjugate Manifold MatrixGroups

namespace Papers.arxiv_2603_17727

/-! ### 1. Planar Wirtinger Calculus -/

section VectorWirtinger

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Holomorphic planar Wirtinger derivative `\partial_z f(z) = \frac{1}{2}(f_u - i f_v)`. -/
@[expose] def derivZ (f : ℂ → E) (z : ℂ) : E := TauCeti.wirtingerDeriv f z 1

/-- Definitional unfolding of `derivZ`. -/
theorem derivZ_def (f : ℂ → E) (z : ℂ) : derivZ f z = TauCeti.wirtingerDeriv f z 1 := rfl

/-- Antiholomorphic planar Wirtinger derivative `(f_u + i f_v) / 2`. -/
@[expose] def derivZbar (f : ℂ → E) (z : ℂ) : E := TauCeti.conjWirtingerDeriv f z 1

/-- Definitional unfolding of `derivZbar`. -/
theorem derivZbar_def (f : ℂ → E) (z : ℂ) : derivZbar f z = TauCeti.conjWirtingerDeriv f z 1 := rfl

/-- Iterated holomorphic planar Wirtinger derivative `\partial_z (\partial_z f)(z)`. -/
@[expose] def derivZZ (f : ℂ → E) (z : ℂ) : E := derivZ (derivZ f) z

/-- Definitional unfolding of `derivZZ`. -/
theorem derivZZ_def (f : ℂ → E) (z : ℂ) : derivZZ f z = derivZ (derivZ f) z := rfl

/-- Mixed planar Wirtinger derivative `\partial_{\bar z} (\partial_z f)(z)`. -/
@[expose] def derivZZbar (f : ℂ → E) (z : ℂ) : E := derivZbar (derivZ f) z

/-- Definitional unfolding of `derivZZbar`. -/
theorem derivZZbar_def (f : ℂ → E) (z : ℂ) : derivZZbar f z = derivZbar (derivZ f) z := rfl

/-- Expression of `derivZ` in terms of real directional derivatives along `1` and `I`. -/
theorem derivZ_eq_fderiv (f : ℂ → E) (z : ℂ) :
    derivZ f z = (2 : ℂ)⁻¹ • (fderiv ℝ f z 1 - Complex.I • fderiv ℝ f z Complex.I) := by
  rw [derivZ_def, TauCeti.wirtingerDeriv_apply, smul_eq_mul, mul_one]

/-- Expression of `derivZbar` in terms of real directional derivatives along `1` and `I`. -/
theorem derivZbar_eq_fderiv (f : ℂ → E) (z : ℂ) :
    derivZbar f z = (2 : ℂ)⁻¹ • (fderiv ℝ f z 1 + Complex.I • fderiv ℝ f z Complex.I) := by
  rw [derivZbar_def, TauCeti.conjWirtingerDeriv_apply, smul_eq_mul, mul_one]

/-- The sum `derivZ f z + derivZbar f z` recovers `fderiv ℝ f z 1`. -/
@[simp, grind =] theorem derivZ_add_derivZbar (f : ℂ → E) (z : ℂ) :
    derivZ f z + derivZbar f z = fderiv ℝ f z 1 :=
  TauCeti.wirtingerDeriv_add_conjWirtingerDeriv f z 1

/-- `derivZ` depends only on the germ of `f` at `z`. -/
theorem Filter.EventuallyEq.derivZ_eq {f₁ f₂ : ℂ → E} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    derivZ f₁ z = derivZ f₂ z := by rw [derivZ_def, derivZ_def, h.wirtingerDeriv_eq]

/-- `derivZbar` depends only on the germ of `f` at `z`. -/
theorem Filter.EventuallyEq.derivZbar_eq {f₁ f₂ : ℂ → E} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    derivZbar f₁ z = derivZbar f₂ z := by rw [derivZbar_def, derivZbar_def, h.conjWirtingerDeriv_eq]

/-- `derivZZ` depends only on the germ of `f` at `z`. -/
theorem Filter.EventuallyEq.derivZZ_eq {f₁ f₂ : ℂ → E} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    derivZZ f₁ z = derivZZ f₂ z :=
  Filter.EventuallyEq.derivZ_eq (Filter.Eventually.mono h.eventually_nhds fun _ hw ↦
    Filter.EventuallyEq.derivZ_eq hw)

/-- `derivZZbar` depends only on the germ of `f` at `z`. -/
theorem Filter.EventuallyEq.derivZZbar_eq {f₁ f₂ : ℂ → E} {z : ℂ} (h : f₁ =ᶠ[𝓝 z] f₂) :
    derivZZbar f₁ z = derivZZbar f₂ z :=
  Filter.EventuallyEq.derivZbar_eq (Filter.Eventually.mono h.eventually_nhds fun _ hw ↦
    Filter.EventuallyEq.derivZ_eq hw)

/-- `derivZ` of a constant map vanishes. -/
@[simp] theorem derivZ_const (c : E) (z : ℂ) : derivZ (fun _ ↦ c) z = 0 := by
  simp [derivZ_eq_fderiv]

/-- `derivZbar` of a constant map vanishes. -/
@[simp] theorem derivZbar_const (c : E) (z : ℂ) : derivZbar (fun _ ↦ c) z = 0 := by
  simp [derivZbar_eq_fderiv]

/-- `derivZZ` of a constant map vanishes. -/
@[simp] theorem derivZZ_const (c : E) (z : ℂ) : derivZZ (fun _ ↦ c) z = 0 := by
  rw [derivZZ_def, show derivZ (fun _ : ℂ ↦ c) = fun _ ↦ 0 from funext (derivZ_const c),
    derivZ_const]

/-- `derivZZbar` of a constant map vanishes. -/
@[simp] theorem derivZZbar_const (c : E) (z : ℂ) : derivZZbar (fun _ ↦ c) z = 0 := by
  rw [derivZZbar_def, show derivZ (fun _ : ℂ ↦ c) = fun _ ↦ 0 from funext (derivZ_const c),
    derivZbar_const]

/-- `derivZ` is additive on real-differentiable functions. -/
theorem derivZ_add {f₁ f₂ : ℂ → E} {z : ℂ} (h₁ : DifferentiableAt ℝ f₁ z)
    (h₂ : DifferentiableAt ℝ f₂ z) : derivZ (fun w ↦ f₁ w + f₂ w) z = derivZ f₁ z + derivZ f₂ z :=
  by rw [show (fun w ↦ f₁ w + f₂ w) = f₁ + f₂ from rfl]
     simpa only [derivZ_def, add_apply] using
       congrArg (fun L : ℂ →L[ℂ] E ↦ L 1) (TauCeti.wirtingerDeriv_add h₁ h₂)

/-- `derivZ` commutes with subtraction of real-differentiable functions. -/
theorem derivZ_sub {f₁ f₂ : ℂ → E} {z : ℂ} (h₁ : DifferentiableAt ℝ f₁ z)
    (h₂ : DifferentiableAt ℝ f₂ z) : derivZ (fun w ↦ f₁ w - f₂ w) z = derivZ f₁ z - derivZ f₂ z :=
  by rw [show (fun w ↦ f₁ w - f₂ w) = f₁ - f₂ from rfl]
     simpa only [derivZ_def, sub_apply] using
       congrArg (fun L : ℂ →L[ℂ] E ↦ L 1) (TauCeti.wirtingerDeriv_sub h₁ h₂)

/-- `derivZ` commutes with negation. -/
@[simp] theorem derivZ_neg (f : ℂ → E) (z : ℂ) : derivZ (fun w ↦ -f w) z = -derivZ f z := by
  rw [derivZ_eq_fderiv, derivZ_eq_fderiv, show (fun w ↦ -f w) = -f from rfl, fderiv_neg]
  simp only [neg_apply]; module

/-- `derivZ` commutes with multiplication by a complex scalar constant. -/
@[simp] theorem derivZ_const_smul (c : ℂ) (f : ℂ → E) (z : ℂ) :
    derivZ (fun w ↦ c • f w) z = c • derivZ f z := by
  rw [derivZ_eq_fderiv, derivZ_eq_fderiv, show (fun w ↦ c • f w) = c • f from rfl,
    fderiv_const_smul_field c]
  change (2 : ℂ)⁻¹ • (c • fderiv ℝ f z 1 - Complex.I • (c • fderiv ℝ f z Complex.I)) = _; module

/-- `derivZbar` is additive on real-differentiable functions. -/
theorem derivZbar_add {f₁ f₂ : ℂ → E} {z : ℂ} (h₁ : DifferentiableAt ℝ f₁ z)
    (h₂ : DifferentiableAt ℝ f₂ z) :
    derivZbar (fun w ↦ f₁ w + f₂ w) z = derivZbar f₁ z + derivZbar f₂ z := by
  rw [show (fun w ↦ f₁ w + f₂ w) = f₁ + f₂ from rfl]
  simpa only [derivZbar_def, add_apply] using
    congrArg (fun L : ℂ →L⋆[ℂ] E ↦ L 1) (TauCeti.conjWirtingerDeriv_add h₁ h₂)

/-- `derivZbar` commutes with subtraction of real-differentiable functions. -/
theorem derivZbar_sub {f₁ f₂ : ℂ → E} {z : ℂ} (h₁ : DifferentiableAt ℝ f₁ z)
    (h₂ : DifferentiableAt ℝ f₂ z) :
    derivZbar (fun w ↦ f₁ w - f₂ w) z = derivZbar f₁ z - derivZbar f₂ z := by
  rw [show (fun w ↦ f₁ w - f₂ w) = f₁ - f₂ from rfl]
  simpa only [derivZbar_def, sub_apply] using
    congrArg (fun L : ℂ →L⋆[ℂ] E ↦ L 1) (TauCeti.conjWirtingerDeriv_sub h₁ h₂)

/-- `derivZbar` commutes with negation. -/
@[simp] theorem derivZbar_neg (f : ℂ → E) (z : ℂ) :
    derivZbar (fun w ↦ -f w) z = -derivZbar f z := by
  rw [derivZbar_eq_fderiv, derivZbar_eq_fderiv, show (fun w ↦ -f w) = -f from rfl, fderiv_neg]
  simp only [neg_apply]; module

/-- `derivZbar` commutes with multiplication by a complex scalar constant. -/
@[simp] theorem derivZbar_const_smul (c : ℂ) (f : ℂ → E) (z : ℂ) :
    derivZbar (fun w ↦ c • f w) z = c • derivZbar f z := by
  rw [show (fun w ↦ c • f w) = c • f from rfl]
  simpa only [derivZbar_def, smul_apply] using
    congrArg (fun L : ℂ →L⋆[ℂ] E ↦ L 1) (TauCeti.conjWirtingerDeriv_const_smul (g := f) (x := z) c)

/-- Product rule for `derivZ` of a scalar-vector product `w ↦ c w • f w`. -/
theorem derivZ_smul {c : ℂ → ℂ} {f : ℂ → E} {z : ℂ}
    (hc : DifferentiableAt ℝ c z) (hf : DifferentiableAt ℝ f z) :
    derivZ (fun w ↦ c w • f w) z = c z • derivZ f z + derivZ c z • f z :=
  TauCeti.wirtingerDeriv_smul_apply hc hf 1

/-- Product rule for `derivZbar` of a scalar-vector product `w ↦ c w • f w`. -/
theorem derivZbar_smul {c : ℂ → ℂ} {f : ℂ → E} {z : ℂ}
    (hc : DifferentiableAt ℝ c z) (hf : DifferentiableAt ℝ f z) :
    derivZbar (fun w ↦ c w • f w) z = c z • derivZbar f z + derivZbar c z • f z :=
  TauCeti.conjWirtingerDeriv_smul_apply hc hf 1

/-- For a map `f : ℂ → E` that is complex differentiable at `z`, `derivZ f z = deriv f z`. -/
theorem derivZ_eq_deriv_of_differentiableAt {f : ℂ → E} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : derivZ f z = deriv f z := by
  rw [derivZ_def, hf.wirtingerDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]

/-- For a map `f : ℂ → E` that is complex differentiable at `z`, `derivZbar f z = 0`. -/
theorem derivZbar_eq_zero_of_differentiableAt {f : ℂ → E} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : derivZbar f z = 0 := by
  rw [derivZbar_def, hf.conjWirtingerDeriv_eq_zero, zero_apply]

/-- Combined holomorphic evaluation of `derivZ` and `derivZbar` at a complex-differentiable
point. -/
theorem derivZ_and_derivZbar_of_differentiableAt {f : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    derivZ f z = deriv f z ∧ derivZbar f z = 0 :=
  ⟨derivZ_eq_deriv_of_differentiableAt hf, derivZbar_eq_zero_of_differentiableAt hf⟩

/-- Cauchy--Riemann characterization: a real-differentiable map `f : ℂ → E` is complex
differentiable at `z` if and only if `derivZbar f z = 0`. -/
theorem differentiableAt_complex_iff_derivZbar_eq_zero {f : ℂ → E} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) : DifferentiableAt ℂ f z ↔ derivZbar f z = 0 :=
  TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hf

private lemma hasFDerivAt_derivZ {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    HasFDerivAt (derivZ f) ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ f) z).flip 1 -
      Complex.I • (fderiv ℝ (fderiv ℝ f) z).flip Complex.I)) z := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine (((hD.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z)).sub
    ((hD.hasFDerivAt.clm_apply (hasFDerivAt_const Complex.I z)).const_smul Complex.I)).const_smul
      (2 : ℂ)⁻¹).congr_of_eventuallyEq
        (.of_forall fun w ↦ derivZ_eq_fderiv f w) |>.congr_fderiv (by ext v; simp)

private lemma complex_I_mul_inv_two_mul_I : Complex.I * ((2 : ℂ)⁻¹ * Complex.I) = -(2 : ℂ)⁻¹ := by
  rw [mul_left_comm, Complex.I_mul_I]; ring

/-- Second-derivative formula for `derivZZbar` on any `C²` map `f : ℂ → E`:
`\partial_{\bar z}(\partial_z f)(z) = (f_{uu}(z) + f_{vv}(z)) / 4`. -/
theorem derivZZbar_eq_sndFDeriv {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    derivZZbar f z =
      (4 : ℂ)⁻¹ • (fderiv ℝ (fderiv ℝ f) z 1 1 + fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I) := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  rw [derivZZbar_def, derivZbar_eq_fderiv, (hasFDerivAt_derivZ hf).fderiv]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.flip_apply, hsymm Complex.I 1,
    smul_sub, smul_smul, complex_I_mul_inv_two_mul_I]; module

/-- Second-derivative formula for `derivZZ` on any `C²` map `f : ℂ → E`:
`\partial_z(\partial_z f)(z) = (f_{uu}(z) - f_{vv}(z) - 2 i f_{uv}(z)) / 4`. -/
theorem derivZZ_eq_sndFDeriv {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    derivZZ f z =
      (4 : ℂ)⁻¹ • (fderiv ℝ (fderiv ℝ f) z 1 1 - fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I -
        (2 * Complex.I) • fderiv ℝ (fderiv ℝ f) z 1 Complex.I) := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  rw [derivZZ_def, derivZ_eq_fderiv, (hasFDerivAt_derivZ hf).fderiv]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.flip_apply, hsymm Complex.I 1,
    smul_sub, smul_smul, complex_I_mul_inv_two_mul_I]; module

/-- Mixed planar Wirtinger derivatives commute on `C²` maps:
`\partial_z(\partial_{\bar z} f)(z) = \partial_{\bar z}(\partial_z f)(z)`. -/
theorem derivZ_derivZbar_comm {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    derivZ (derivZbar f) z = derivZZbar f z := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  rw [derivZ_eq_fderiv, show derivZbar f = fun y ↦ TauCeti.conjWirtingerDeriv f y 1 from rfl,
    (hf.hasFDerivAt_conjWirtingerDeriv_apply 1).fderiv, derivZZbar_eq_sndFDeriv hf]
  simp only [smul_eq_mul, mul_one, smul_apply, add_apply, ContinuousLinearMap.flip_apply,
    hsymm Complex.I 1, smul_add, smul_smul, complex_I_mul_inv_two_mul_I]; module

/-- `derivZZ` is additive on `C²` functions. -/
theorem derivZZ_add {f₁ f₂ : ℂ → E} {z : ℂ} (h₁ : ContDiffAt ℝ 2 f₁ z) (h₂ : ContDiffAt ℝ 2 f₂ z) :
    derivZZ (fun w ↦ f₁ w + f₂ w) z = derivZZ f₁ z + derivZZ f₂ z := by
  have h2 (v w : ℂ) : fderiv ℝ (fderiv ℝ (f₁ + f₂)) z v w =
      fderiv ℝ (fderiv ℝ f₁) z v w + fderiv ℝ (fderiv ℝ f₂) z v w := by
    simpa [iteratedFDeriv_two_apply] using congr($(iteratedFDeriv_add_apply (i := 2) h₁ h₂) ![v, w])
  have hcd : ContDiffAt ℝ 2 (f₁ + f₂) z := h₁.add h₂
  rw [show (fun w ↦ f₁ w + f₂ w) = f₁ + f₂ from rfl, derivZZ_eq_sndFDeriv hcd,
    derivZZ_eq_sndFDeriv h₁, derivZZ_eq_sndFDeriv h₂, h2 1 1, h2 Complex.I Complex.I,
    h2 1 Complex.I]; module

/-- `derivZZbar` is additive on `C²` functions. -/
theorem derivZZbar_add {f₁ f₂ : ℂ → E} {z : ℂ} (h₁ : ContDiffAt ℝ 2 f₁ z)
    (h₂ : ContDiffAt ℝ 2 f₂ z) :
    derivZZbar (fun w ↦ f₁ w + f₂ w) z = derivZZbar f₁ z + derivZZbar f₂ z := by
  have h2 (v w : ℂ) : fderiv ℝ (fderiv ℝ (f₁ + f₂)) z v w =
      fderiv ℝ (fderiv ℝ f₁) z v w + fderiv ℝ (fderiv ℝ f₂) z v w := by
    simpa [iteratedFDeriv_two_apply] using congr($(iteratedFDeriv_add_apply (i := 2) h₁ h₂) ![v, w])
  have hcd : ContDiffAt ℝ 2 (f₁ + f₂) z := h₁.add h₂
  rw [show (fun w ↦ f₁ w + f₂ w) = f₁ + f₂ from rfl, derivZZbar_eq_sndFDeriv hcd,
    derivZZbar_eq_sndFDeriv h₁, derivZZbar_eq_sndFDeriv h₂, h2 1 1, h2 Complex.I Complex.I]; module

/-- `derivZZ` commutes with complex scalar multiplication. -/
@[simp] theorem derivZZ_const_smul (c : ℂ) (f : ℂ → E) (z : ℂ) :
    derivZZ (fun w ↦ c • f w) z = c • derivZZ f z := by
  rw [derivZZ_def, show derivZ (fun w ↦ c • f w) = fun w ↦ c • derivZ f w from
    funext (derivZ_const_smul c f), derivZ_const_smul, derivZZ_def]

/-- `derivZZbar` commutes with complex scalar multiplication. -/
@[simp] theorem derivZZbar_const_smul (c : ℂ) (f : ℂ → E) (z : ℂ) :
    derivZZbar (fun w ↦ c • f w) z = c • derivZZbar f z := by
  rw [derivZZbar_def, show derivZ (fun w ↦ c • f w) = fun w ↦ c • derivZ f w from
    funext (derivZ_const_smul c f), derivZbar_const_smul, derivZZbar_def]

end VectorWirtinger

section ComplexScalarWirtinger

private lemma derivZ_and_derivZbar_star_comp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    derivZ (fun w ↦ star (f w)) z = star (derivZbar f z) ∧
      derivZbar (fun w ↦ star (f w)) z = star (derivZ f z) := by
  have hd (v : ℂ) : fderiv ℝ (fun w ↦ star (f w)) z v = star (fderiv ℝ f z v) := by
    rw [show (fun w ↦ star (f w)) = ⇑conjCLE.toContinuousLinearMap ∘ f from rfl]
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v)
      (conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  constructor
  · rw [derivZ_eq_fderiv, derivZbar_eq_fderiv, hd 1, hd Complex.I]
    apply Complex.ext <;> simp <;> ring
  · rw [derivZ_eq_fderiv, derivZbar_eq_fderiv, hd 1, hd Complex.I]; apply Complex.ext <;> simp

/-- `derivZ` of the identity function on `ℂ` is `1`. -/
@[simp] theorem derivZ_id (z : ℂ) : derivZ (fun w : ℂ ↦ w) z = 1 := by
  rw [show (fun w : ℂ ↦ w) = id from rfl, derivZ_eq_deriv_of_differentiableAt differentiableAt_id,
    deriv_id]

/-- `derivZbar` of the identity function on `ℂ` vanishes. -/
@[simp] theorem derivZbar_id (z : ℂ) : derivZbar (fun w : ℂ ↦ w) z = 0 :=
  derivZbar_eq_zero_of_differentiableAt differentiableAt_id

/-- `derivZ` of complex conjugation `w ↦ star w` vanishes. -/
theorem derivZ_star (z : ℂ) : derivZ (fun w : ℂ ↦ star w) z = 0 := by
  rw [show (fun w : ℂ ↦ star w) = fun w ↦ star (id w) from rfl,
    (derivZ_and_derivZbar_star_comp differentiableAt_id).1,
    show (id : ℂ → ℂ) = fun w ↦ w from rfl, derivZbar_id, star_zero]

@[simp] theorem derivZ_conj (z : ℂ) : derivZ (fun w : ℂ ↦ (starRingEnd ℂ) w) z = 0 :=
  derivZ_star z

/-- `derivZbar` of complex conjugation `w ↦ star w` is `1`. -/
theorem derivZbar_star (z : ℂ) : derivZbar (fun w : ℂ ↦ star w) z = 1 := by
  rw [show (fun w : ℂ ↦ star w) = fun w ↦ star (id w) from rfl,
    (derivZ_and_derivZbar_star_comp differentiableAt_id).2,
    show (id : ℂ → ℂ) = fun w ↦ w from rfl, derivZ_id, star_one]

@[simp] theorem derivZbar_conj (z : ℂ) : derivZbar (fun w : ℂ ↦ (starRingEnd ℂ) w) z = 1 :=
  derivZbar_star z

/-- Leibniz rule for `derivZ` of a product of complex-valued functions. -/
theorem derivZ_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    derivZ (fun w ↦ f w * g w) z = derivZ f z * g z + f z * derivZ g z := by
  simpa only [smul_eq_mul, add_comm] using derivZ_smul hf hg

/-- Leibniz rule for `derivZbar` of a product of complex-valued functions. -/
theorem derivZbar_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    derivZbar (fun w ↦ f w * g w) z = derivZbar f z * g z + f z * derivZbar g z := by
  simpa only [smul_eq_mul, add_comm] using derivZbar_smul hf hg

/-- Reciprocal rule for `derivZ` of a complex-valued function at a nonvanishing point. -/
theorem derivZ_inv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hz : f z ≠ 0) :
    derivZ (fun w ↦ (f w)⁻¹) z = -derivZ f z / (f z) ^ 2 := by
  have hinv : DifferentiableAt ℝ (fun w ↦ (f w)⁻¹) z :=
    ((differentiableAt_inv (𝕜 := ℂ) hz).restrictScalars ℝ).comp z hf
  have hev : (fun w ↦ f w * (f w)⁻¹) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) :=
    (hf.continuousAt.eventually_ne hz).mono fun _ hw ↦ mul_inv_cancel₀ hw
  have hprod : derivZ f z * (f z)⁻¹ + f z * derivZ (fun w ↦ (f w)⁻¹) z = 0 := by
    rw [← derivZ_mul hf hinv, Filter.EventuallyEq.derivZ_eq hev, derivZ_const]
  exact (eq_div_iff (pow_ne_zero 2 hz)).mpr
    (by linear_combination f z * hprod - derivZ f z * mul_inv_cancel₀ hz)

/-- Reciprocal rule for `derivZbar` of a complex-valued function at a nonvanishing point. -/
theorem derivZbar_inv {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hz : f z ≠ 0) :
    derivZbar (fun w ↦ (f w)⁻¹) z = -derivZbar f z / (f z) ^ 2 := by
  have hinv : DifferentiableAt ℝ (fun w ↦ (f w)⁻¹) z :=
    ((differentiableAt_inv (𝕜 := ℂ) hz).restrictScalars ℝ).comp z hf
  have hev : (fun w ↦ f w * (f w)⁻¹) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) :=
    (hf.continuousAt.eventually_ne hz).mono fun _ hw ↦ mul_inv_cancel₀ hw
  have hprod : derivZbar f z * (f z)⁻¹ + f z * derivZbar (fun w ↦ (f w)⁻¹) z = 0 := by
    rw [← derivZbar_mul hf hinv, Filter.EventuallyEq.derivZbar_eq hev, derivZbar_const]
  exact (eq_div_iff (pow_ne_zero 2 hz)).mpr
    (by linear_combination f z * hprod - derivZbar f z * mul_inv_cancel₀ hz)

end ComplexScalarWirtinger

section RealWirtinger

/-- Holomorphic planar Wirtinger derivative `u_z = (u_u - i u_v) / 2` of `u : ℂ → ℝ`. -/
@[expose] def realDerivZ (u : ℂ → ℝ) (z : ℂ) : ℂ := derivZ (fun w ↦ (u w : ℂ)) z

/-- Definitional unfolding of `realDerivZ`. -/
theorem realDerivZ_def (u : ℂ → ℝ) (z : ℂ) : realDerivZ u z = derivZ (fun w ↦ (u w : ℂ)) z := rfl

/-- Antiholomorphic planar Wirtinger derivative `u_{\bar z} = (u_u + i u_v) / 2` of `u : ℂ → ℝ`. -/
@[expose] def realDerivZbar (u : ℂ → ℝ) (z : ℂ) : ℂ := derivZbar (fun w ↦ (u w : ℂ)) z

/-- Definitional unfolding of `realDerivZbar`. -/
theorem realDerivZbar_def (u : ℂ → ℝ) (z : ℂ) :
    realDerivZbar u z = derivZbar (fun w ↦ (u w : ℂ)) z := rfl

/-- Second holomorphic planar Wirtinger derivative `u_{zz}` of `u : ℂ → ℝ`. -/
@[expose] def realDerivZZ (u : ℂ → ℝ) (z : ℂ) : ℂ := derivZZ (fun w ↦ (u w : ℂ)) z

/-- Definitional unfolding of `realDerivZZ`. -/
theorem realDerivZZ_def (u : ℂ → ℝ) (z : ℂ) :
    realDerivZZ u z = derivZZ (fun w ↦ (u w : ℂ)) z := rfl

/-- Real-valued mixed planar Wirtinger derivative `u_{z\bar z} = (u_{uu} + u_{vv}) / 4`. -/
@[expose] def realDerivZZbar (u : ℂ → ℝ) (z : ℂ) : ℝ := (derivZZbar (fun w ↦ (u w : ℂ)) z).re

/-- Definitional unfolding of `realDerivZZbar`. -/
theorem realDerivZZbar_def (u : ℂ → ℝ) (z : ℂ) :
    realDerivZZbar u z = (derivZZbar (fun w ↦ (u w : ℂ)) z).re := rfl

/-- `realDerivZ` depends only on the germ of `u` at `z`. -/
theorem Filter.EventuallyEq.realDerivZ_eq {u₁ u₂ : ℂ → ℝ} {z : ℂ} (h : u₁ =ᶠ[𝓝 z] u₂) :
    realDerivZ u₁ z = realDerivZ u₂ z :=
  Filter.EventuallyEq.derivZ_eq (h.mono fun _ hw ↦ congrArg Complex.ofReal hw)

/-- `realDerivZbar` depends only on the germ of `u` at `z`. -/
theorem Filter.EventuallyEq.realDerivZbar_eq {u₁ u₂ : ℂ → ℝ} {z : ℂ} (h : u₁ =ᶠ[𝓝 z] u₂) :
    realDerivZbar u₁ z = realDerivZbar u₂ z :=
  Filter.EventuallyEq.derivZbar_eq (h.mono fun _ hw ↦ congrArg Complex.ofReal hw)

/-- `realDerivZZ` depends only on the germ of `u` at `z`. -/
theorem Filter.EventuallyEq.realDerivZZ_eq {u₁ u₂ : ℂ → ℝ} {z : ℂ} (h : u₁ =ᶠ[𝓝 z] u₂) :
    realDerivZZ u₁ z = realDerivZZ u₂ z :=
  Filter.EventuallyEq.derivZZ_eq (h.mono fun _ hw ↦ congrArg Complex.ofReal hw)

/-- `realDerivZZbar` depends only on the germ of `u` at `z`. -/
theorem Filter.EventuallyEq.realDerivZZbar_eq {u₁ u₂ : ℂ → ℝ} {z : ℂ}
    (h : u₁ =ᶠ[𝓝 z] u₂) : realDerivZZbar u₁ z = realDerivZZbar u₂ z :=
  congrArg Complex.re
    (Filter.EventuallyEq.derivZZbar_eq (h.mono fun _ hw ↦ congrArg Complex.ofReal hw))

/-- Expression of `realDerivZ` in terms of `fderiv ℝ u z 1` and `fderiv ℝ u z Complex.I`. -/
theorem realDerivZ_eq_fderiv (u : ℂ → ℝ) (z : ℂ) :
    realDerivZ u z = ((fderiv ℝ u z 1 : ℂ) - Complex.I * (fderiv ℝ u z Complex.I : ℂ)) / 2 := by
  rw [realDerivZ_def, derivZ_eq_fderiv, TauCeti.fderiv_ofReal_comp_apply,
    TauCeti.fderiv_ofReal_comp_apply]
  simp only [smul_eq_mul]; ring

/-- Expression of `realDerivZbar` in terms of `fderiv ℝ u z 1` and `fderiv ℝ u z Complex.I`. -/
theorem realDerivZbar_eq_fderiv (u : ℂ → ℝ) (z : ℂ) :
    realDerivZbar u z = ((fderiv ℝ u z 1 : ℂ) + Complex.I * (fderiv ℝ u z Complex.I : ℂ)) / 2 := by
  rw [realDerivZbar_def, derivZbar_eq_fderiv, TauCeti.fderiv_ofReal_comp_apply,
    TauCeti.fderiv_ofReal_comp_apply]
  simp only [smul_eq_mul]; ring

/-- For a real-valued function `u : ℂ → ℝ`, `realDerivZbar u z = star (realDerivZ u z)`. -/
@[simp, grind =] theorem realDerivZbar_eq_star (u : ℂ → ℝ) (z : ℂ) :
    realDerivZbar u z = star (realDerivZ u z) := by
  simpa only [realDerivZbar_def, realDerivZ_def, derivZbar_def, derivZ_def, Complex.star_def] using
    TauCeti.conjWirtingerDeriv_ofReal_comp_apply u z 1

/-- Squared norm of `realDerivZ`: `‖u_z‖² = (u_u² + u_v²) / 4`. -/
theorem norm_realDerivZ_sq (u : ℂ → ℝ) (z : ℂ) :
    ‖realDerivZ u z‖ ^ 2 = ((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z Complex.I) ^ 2) / 4 := by
  rw [realDerivZ_eq_fderiv, Complex.sq_norm, Complex.normSq_apply]
  simp only [div_ofNat_re, sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
    sub_self, sub_zero, div_ofNat_im, sub_im, mul_im, one_mul, zero_sub]
  ring

/-- `realDerivZ` of a constant function vanishes. -/
@[simp] theorem realDerivZ_const (c : ℝ) (z : ℂ) : realDerivZ (fun _ ↦ c) z = 0 :=
  derivZ_const (c : ℂ) z

/-- `realDerivZZ` of a constant function vanishes. -/
@[simp] theorem realDerivZZ_const (c : ℝ) (z : ℂ) : realDerivZZ (fun _ ↦ c) z = 0 :=
  derivZZ_const (c : ℂ) z

/-- `realDerivZZbar` of a constant function vanishes. -/
@[simp] theorem realDerivZZbar_const (c : ℝ) (z : ℂ) : realDerivZZbar (fun _ ↦ c) z = 0 := by
  simp [realDerivZZbar_def]

private lemma contDiffAt_ofReal_comp {u : ℂ → ℝ} {z : ℂ} {n : WithTop ℕ∞}
    (hu : ContDiffAt ℝ n u z) : ContDiffAt ℝ n (fun w ↦ (u w : ℂ)) z :=
  ofRealCLM.contDiff.contDiffAt.comp z hu

/-- For a `C²` real-valued function `u`, `derivZZbar` of `u` equals `(realDerivZZbar u z : ℂ)`. -/
theorem derivZZbar_ofReal {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    derivZZbar (fun w ↦ (u w : ℂ)) z = (realDerivZZbar u z : ℂ) := by
  have hlevi : derivZZbar (fun w ↦ (u w : ℂ)) z = TauCeti.leviForm u z 1 1 :=
    TauCeti.conjWirtingerDeriv_wirtingerDeriv_eq_leviForm hu 1 1
  rw [realDerivZZbar_def, hlevi, TauCeti.leviForm_apply_self hu 1]; simp

/-- Second-derivative trace formula for `realDerivZZbar`: `u_{z\bar z} = (u_{uu} + u_{vv}) / 4`. -/
theorem realDerivZZbar_eq_sndFDeriv {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    realDerivZZbar u z =
      (fderiv ℝ (fderiv ℝ u) z 1 1 + fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I) / 4 := by
  have hlevi : derivZZbar (fun w ↦ (u w : ℂ)) z = TauCeti.leviForm u z 1 1 :=
    TauCeti.conjWirtingerDeriv_wirtingerDeriv_eq_leviForm hu 1 1
  rw [realDerivZZbar_def, hlevi, TauCeti.re_leviForm_apply, smul_eq_mul, mul_one]

/-- Second-derivative formula for `realDerivZZ`: `u_{zz} = (u_{uu} - u_{vv} - 2 i u_{uv}) / 4`. -/
theorem realDerivZZ_eq_sndFDeriv {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    realDerivZZ u z =
      ((fderiv ℝ (fderiv ℝ u) z 1 1 : ℂ) - (fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I : ℂ) -
        2 * Complex.I * (fderiv ℝ (fderiv ℝ u) z 1 Complex.I : ℂ)) / 4 := by
  have h2 (v w : ℂ) : fderiv ℝ (fderiv ℝ (fun y ↦ (u y : ℂ))) z v w =
      (fderiv ℝ (fderiv ℝ u) z v w : ℂ) := by
    simpa [iteratedFDeriv_two_apply, Function.comp_def] using
      congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℂ) ℂ ↦ L ![v, w])
        (ofRealCLM.iteratedFDeriv_comp_left (i := 2) hu (by simp))
  rw [realDerivZZ_def, derivZZ_eq_sndFDeriv (contDiffAt_ofReal_comp hu), h2 1 1,
    h2 Complex.I Complex.I, h2 1 Complex.I]; simp only [smul_eq_mul]; ring

/-- Bridge from `TauCeti.RiemannSurface.complexLaplacian` to `realDerivZZbar`:
`\Delta u = 4 u_{z\bar z}`. -/
theorem complexLaplacian_eq_four_mul_realDerivZZbar {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    TauCeti.RiemannSurface.complexLaplacian u z = 4 * realDerivZZbar u z := by
  rw [TauCeti.RiemannSurface.complexLaplacian_eq_sndFDeriv hu, realDerivZZbar_eq_sndFDeriv hu]; ring

/-- Bridge from `Laplacian.laplacian` to `realDerivZZbar`: `\Delta u = 4 u_{z\bar z}`. -/
theorem laplacian_eq_four_mul_realDerivZZbar {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    Laplacian.laplacian u z = 4 * realDerivZZbar u z := by
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane u) z,
    iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, realDerivZZbar_eq_sndFDeriv hu]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- If `u : ℂ → ℝ` is `C²` at `z` and `realDerivZZbar u z = 0`, then `realDerivZ u` is complex
differentiable at `z`. -/
theorem differentiableAt_realDerivZ_of_realDerivZZbar_eq_zero {u : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (h0 : realDerivZZbar u z = 0) :
    DifferentiableAt ℂ (realDerivZ u) z := by
  have hrd : DifferentiableAt ℝ (realDerivZ u) z :=
    (hasFDerivAt_derivZ (contDiffAt_ofReal_comp hu)).differentiableAt
  rw [differentiableAt_complex_iff_derivZbar_eq_zero hrd,
    show derivZbar (realDerivZ u) z = derivZZbar (fun w ↦ (u w : ℂ)) z from rfl,
    derivZZbar_ofReal hu, h0, ofReal_zero]

/-- `realDerivZ` is additive on real-differentiable functions. -/
theorem realDerivZ_add {u₁ u₂ : ℂ → ℝ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ u₁ z) (h₂ : DifferentiableAt ℝ u₂ z) :
    realDerivZ (fun w ↦ u₁ w + u₂ w) z = realDerivZ u₁ z + realDerivZ u₂ z := by
  simpa only [realDerivZ_def, ofReal_add] using derivZ_add h₁.ofReal_comp h₂.ofReal_comp

/-- `realDerivZ` commutes with subtraction of real-differentiable functions. -/
theorem realDerivZ_sub {u₁ u₂ : ℂ → ℝ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ u₁ z) (h₂ : DifferentiableAt ℝ u₂ z) :
    realDerivZ (fun w ↦ u₁ w - u₂ w) z = realDerivZ u₁ z - realDerivZ u₂ z := by
  simpa only [realDerivZ_def, ofReal_sub] using derivZ_sub h₁.ofReal_comp h₂.ofReal_comp

/-- `realDerivZ` commutes with negation. -/
@[simp] theorem realDerivZ_neg (u : ℂ → ℝ) (z : ℂ) :
    realDerivZ (fun w ↦ -u w) z = -realDerivZ u z := by
  simpa only [realDerivZ_def, ofReal_neg] using derivZ_neg (fun w ↦ (u w : ℂ)) z

/-- `realDerivZ` commutes with real constant multiplication. -/
@[simp] theorem realDerivZ_const_mul (c : ℝ) (u : ℂ → ℝ) (z : ℂ) :
    realDerivZ (fun w ↦ c * u w) z = (c : ℂ) * realDerivZ u z := by
  simpa only [realDerivZ_def, ofReal_mul, smul_eq_mul] using
    derivZ_const_smul (c : ℂ) (fun w ↦ (u w : ℂ)) z

/-- `realDerivZZ` is additive on `C²` real-valued functions. -/
theorem realDerivZZ_add {u₁ u₂ : ℂ → ℝ} {z : ℂ} (h₁ : ContDiffAt ℝ 2 u₁ z)
    (h₂ : ContDiffAt ℝ 2 u₂ z) :
    realDerivZZ (fun w ↦ u₁ w + u₂ w) z = realDerivZZ u₁ z + realDerivZZ u₂ z := by
  simpa only [realDerivZZ_def, ofReal_add] using
    derivZZ_add (contDiffAt_ofReal_comp h₁) (contDiffAt_ofReal_comp h₂)

/-- `realDerivZZ` commutes with negation. -/
@[simp] theorem realDerivZZ_neg (u : ℂ → ℝ) (z : ℂ) :
    realDerivZZ (fun w ↦ -u w) z = -realDerivZZ u z := by
  rw [realDerivZZ_def, show (fun w ↦ ((-u w : ℝ) : ℂ)) = fun w ↦ -(u w : ℂ) from
    funext fun _ ↦ ofReal_neg _, derivZZ_def,
    show derivZ (fun w ↦ -(u w : ℂ)) = fun w ↦ -derivZ (fun y ↦ (u y : ℂ)) w from
      funext (derivZ_neg _), derivZ_neg, realDerivZZ_def, derivZZ_def]

/-- `realDerivZZ` commutes with real constant multiplication. -/
@[simp] theorem realDerivZZ_const_mul (c : ℝ) (u : ℂ → ℝ) (z : ℂ) :
    realDerivZZ (fun w ↦ c * u w) z = (c : ℂ) * realDerivZZ u z := by
  simpa only [realDerivZZ_def, ofReal_mul, smul_eq_mul] using
    derivZZ_const_smul (c : ℂ) (fun w ↦ (u w : ℂ)) z

/-- `realDerivZZ` commutes with subtraction of `C²` real-valued functions. -/
theorem realDerivZZ_sub {u₁ u₂ : ℂ → ℝ} {z : ℂ} (h₁ : ContDiffAt ℝ 2 u₁ z)
    (h₂ : ContDiffAt ℝ 2 u₂ z) :
    realDerivZZ (fun w ↦ u₁ w - u₂ w) z = realDerivZZ u₁ z - realDerivZZ u₂ z := by
  simpa only [sub_eq_add_neg, realDerivZZ_neg] using realDerivZZ_add h₁ h₂.neg

/-- `realDerivZZbar` is additive on `C²` real-valued functions. -/
theorem realDerivZZbar_add {u₁ u₂ : ℂ → ℝ} {z : ℂ} (h₁ : ContDiffAt ℝ 2 u₁ z)
    (h₂ : ContDiffAt ℝ 2 u₂ z) :
    realDerivZZbar (fun w ↦ u₁ w + u₂ w) z = realDerivZZbar u₁ z + realDerivZZbar u₂ z := by
  simpa only [realDerivZZbar_def, ofReal_add, add_re] using
    congrArg Complex.re (derivZZbar_add (contDiffAt_ofReal_comp h₁) (contDiffAt_ofReal_comp h₂))

/-- `realDerivZZbar` commutes with negation. -/
@[simp] theorem realDerivZZbar_neg (u : ℂ → ℝ) (z : ℂ) :
    realDerivZZbar (fun w ↦ -u w) z = -realDerivZZbar u z := by
  rw [realDerivZZbar_def, show (fun w ↦ ((-u w : ℝ) : ℂ)) = fun w ↦ -(u w : ℂ) from
    funext fun _ ↦ ofReal_neg _, derivZZbar_def,
    show derivZ (fun w ↦ -(u w : ℂ)) = fun w ↦ -derivZ (fun y ↦ (u y : ℂ)) w from
      funext (derivZ_neg _), derivZbar_neg, neg_re, realDerivZZbar_def, derivZZbar_def]

/-- `realDerivZZbar` commutes with real constant multiplication. -/
@[simp] theorem realDerivZZbar_const_mul (c : ℝ) (u : ℂ → ℝ) (z : ℂ) :
    realDerivZZbar (fun w ↦ c * u w) z = c * realDerivZZbar u z := by
  simpa only [realDerivZZbar_def, ofReal_mul, smul_eq_mul, mul_re, ofReal_re, ofReal_im, zero_mul,
    sub_zero] using congrArg Complex.re (derivZZbar_const_smul (c : ℂ) (fun w ↦ (u w : ℂ)) z)

/-- `realDerivZZbar` commutes with subtraction of `C²` real-valued functions. -/
theorem realDerivZZbar_sub {u₁ u₂ : ℂ → ℝ} {z : ℂ} (h₁ : ContDiffAt ℝ 2 u₁ z)
    (h₂ : ContDiffAt ℝ 2 u₂ z) :
    realDerivZZbar (fun w ↦ u₁ w - u₂ w) z = realDerivZZbar u₁ z - realDerivZZbar u₂ z := by
  simpa only [sub_eq_add_neg, realDerivZZbar_neg] using realDerivZZbar_add h₁ h₂.neg

/-! ### 2. Scalar Chain Rules for `Real.log`, `Real.exp`, and Squared Modulus -/

/-- First-order Wirtinger chain rule for post-composition with `φ : ℝ → ℝ`. -/
theorem realDerivZ_comp {φ : ℝ → ℝ} {u : ℂ → ℝ} {z : ℂ}
    (hφ : DifferentiableAt ℝ φ (u z)) (hu : DifferentiableAt ℝ u z) :
    realDerivZ (fun w ↦ φ (u w)) z = Complex.ofReal (deriv φ (u z)) * realDerivZ u z := by
  have hfd (v : ℂ) : fderiv ℝ (φ ∘ u) z v = deriv φ (u z) * fderiv ℝ u z v := by
    simpa only [ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv, smul_eq_mul, mul_comm] using
      congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) (fderiv_comp z hφ hu)
  rw [show (fun w ↦ φ (u w)) = φ ∘ u from rfl, realDerivZ_eq_fderiv, realDerivZ_eq_fderiv, hfd 1,
    hfd Complex.I]
  push_cast; ring

/-- Second holomorphic Wirtinger chain rule for post-composition with `φ : ℝ → ℝ`. -/
theorem realDerivZZ_comp {φ : ℝ → ℝ} {u : ℂ → ℝ} {z : ℂ}
    (hφ : ContDiffAt ℝ 2 φ (u z)) (hu : ContDiffAt ℝ 2 u z) :
    realDerivZZ (fun w ↦ φ (u w)) z =
      Complex.ofReal (deriv φ (u z)) * realDerivZZ u z +
        Complex.ofReal (iteratedDeriv 2 φ (u z)) * (realDerivZ u z) ^ 2 := by
  rw [show (fun w ↦ φ (u w)) = φ ∘ u from rfl, realDerivZZ_eq_sndFDeriv (hφ.comp z hu),
    realDerivZZ_eq_sndFDeriv hu, realDerivZ_eq_fderiv,
    TauCeti.fderiv_fderiv_scalar_comp_apply hφ hu 1 1,
    TauCeti.fderiv_fderiv_scalar_comp_apply hφ hu Complex.I Complex.I,
    TauCeti.fderiv_fderiv_scalar_comp_apply hφ hu 1 Complex.I]
  simp only [smul_eq_mul]; push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Mixed Wirtinger chain rule for post-composition with `φ : ℝ → ℝ`. -/
theorem realDerivZZbar_comp {φ : ℝ → ℝ} {u : ℂ → ℝ} {z : ℂ}
    (hφ : ContDiffAt ℝ 2 φ (u z)) (hu : ContDiffAt ℝ 2 u z) :
    realDerivZZbar (fun w ↦ φ (u w)) z =
      deriv φ (u z) * realDerivZZbar u z + iteratedDeriv 2 φ (u z) * ‖realDerivZ u z‖ ^ 2 := by
  rw [show (fun w ↦ φ (u w)) = φ ∘ u from rfl, realDerivZZbar_eq_sndFDeriv (hφ.comp z hu),
    realDerivZZbar_eq_sndFDeriv hu, norm_realDerivZ_sq,
    TauCeti.fderiv_fderiv_scalar_comp_apply hφ hu 1 1,
    TauCeti.fderiv_fderiv_scalar_comp_apply hφ hu Complex.I Complex.I]
  simp only [smul_eq_mul]; ring

private lemma iteratedDeriv_two_log {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv 2 Real.log x = -(x ^ 2)⁻¹ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_log', (hasDerivAt_inv hx).deriv]

/-- First-order Wirtinger chain rule for `w ↦ Real.log (τ w)` at a positive point. -/
theorem realDerivZ_log {τ : ℂ → ℝ} {z : ℂ} (hτ_pos : 0 < τ z) (hτ : DifferentiableAt ℝ τ z) :
    realDerivZ (fun w ↦ Real.log (τ w)) z = realDerivZ τ z / (τ z : ℂ) := by
  rw [realDerivZ_comp (Real.differentiableAt_log hτ_pos.ne') hτ, Real.deriv_log, ofReal_inv,
    inv_mul_eq_div]

/-- Second holomorphic Wirtinger chain rule for `w ↦ Real.log (τ w)` at a positive `C²` point. -/
theorem realDerivZZ_log {τ : ℂ → ℝ} {z : ℂ} (hτ_pos : 0 < τ z) (hτ : ContDiffAt ℝ 2 τ z) :
    realDerivZZ (fun w ↦ Real.log (τ w)) z =
      ((τ z : ℂ) * realDerivZZ τ z - (realDerivZ τ z) ^ 2) / (τ z : ℂ) ^ 2 := by
  have hneC : (τ z : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ_pos.ne'
  rw [realDerivZZ_comp (Real.contDiffAt_log.mpr hτ_pos.ne') hτ, Real.deriv_log,
    iteratedDeriv_two_log hτ_pos.ne']
  push_cast; field_simp [hneC]; ring

/-- Mixed Wirtinger chain rule for `w ↦ Real.log (τ w)` at a positive `C²` point:
`(\ln \tau)_{z\bar z} = (\tau \tau_{z\bar z} - |\tau_z|^2) / \tau^2`. -/
theorem realDerivZZbar_log {τ : ℂ → ℝ} {z : ℂ} (hτ_pos : 0 < τ z) (hτ : ContDiffAt ℝ 2 τ z) :
    realDerivZZbar (fun w ↦ Real.log (τ w)) z =
      (τ z * realDerivZZbar τ z - ‖realDerivZ τ z‖ ^ 2) / (τ z) ^ 2 := by
  rw [realDerivZZbar_comp (Real.contDiffAt_log.mpr hτ_pos.ne') hτ, Real.deriv_log,
    iteratedDeriv_two_log hτ_pos.ne']
  field_simp [hτ_pos.ne']; ring

/-- First-order Wirtinger chain rule for `w ↦ Real.exp (ω w)`. -/
theorem realDerivZ_exp {ω : ℂ → ℝ} {z : ℂ} (hω : DifferentiableAt ℝ ω z) :
    realDerivZ (fun w ↦ Real.exp (ω w)) z = (Real.exp (ω z) : ℂ) * realDerivZ ω z := by
  rw [realDerivZ_comp Real.differentiable_exp.differentiableAt hω, Real.deriv_exp]

/-- Second holomorphic Wirtinger chain rule for `w ↦ Real.exp (ω w)`:
`(e^\omega)_{zz} = e^\omega (\omega_{zz} + \omega_z^2)`. -/
theorem realDerivZZ_exp {ω : ℂ → ℝ} {z : ℂ} (hω : ContDiffAt ℝ 2 ω z) :
    realDerivZZ (fun w ↦ Real.exp (ω w)) z =
      (Real.exp (ω z) : ℂ) * (realDerivZZ ω z + (realDerivZ ω z) ^ 2) := by
  rw [realDerivZZ_comp Real.contDiff_exp.contDiffAt hω, iteratedDeriv_succ, iteratedDeriv_one,
    Real.deriv_exp, Real.deriv_exp]; ring

/-- Mixed Wirtinger chain rule for `w ↦ Real.exp (ω w)`:
`(e^\omega)_{z\bar z} = e^\omega (\omega_{z\bar z} + |\omega_z|^2)`. -/
theorem realDerivZZbar_exp {ω : ℂ → ℝ} {z : ℂ} (hω : ContDiffAt ℝ 2 ω z) :
    realDerivZZbar (fun w ↦ Real.exp (ω w)) z =
      Real.exp (ω z) * (realDerivZZbar ω z + ‖realDerivZ ω z‖ ^ 2) := by
  rw [realDerivZZbar_comp Real.contDiff_exp.contDiffAt hω, iteratedDeriv_succ, iteratedDeriv_one,
    Real.deriv_exp, Real.deriv_exp]; ring

/-- Holomorphic Wirtinger derivative of `w ↦ ‖f w‖ ^ 2`: `(|f|^2)_z = f_z \overline{f}`. -/
theorem realDerivZ_norm_sq {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    realDerivZ (fun w ↦ ‖f w‖ ^ 2) z = deriv f z * star (f z) := by
  have heq : (fun w ↦ ((‖f w‖ ^ 2 : ℝ) : ℂ)) = fun w ↦ f w * star (f w) :=
    funext fun w ↦ by rw [← normSq_eq_norm_sq, ← mul_conj, Complex.star_def]
  have hfr : DifferentiableAt ℝ f z := hf.restrictScalars ℝ
  have hsr : DifferentiableAt ℝ (fun w ↦ star (f w)) z :=
    conjCLE.toContinuousLinearMap.differentiableAt.comp z hfr
  rw [realDerivZ_def, heq, derivZ_mul hfr hsr, derivZ_eq_deriv_of_differentiableAt hf,
    (derivZ_and_derivZbar_star_comp hfr).1, derivZbar_eq_zero_of_differentiableAt hf, star_zero,
    mul_zero, add_zero]

end RealWirtinger

/-! ### 3. Holomorphic Primitives, Logarithms, and Constant-Modulus Rigidity -/

/-- Every holomorphic function `f : ℂ → ℂ` on a simply connected open domain `U ⊆ ℂ` admits a
global holomorphic primitive on `U`. -/
theorem exists_holomorphic_primitive_of_isSimplyConnected {U : Set ℂ} {f : ℂ → ℂ}
    (hUo : IsOpen U) (hUc : IsSimplyConnected U) (hf : DifferentiableOn ℂ f U) :
    ∃ F : ℂ → ℂ, ∀ z ∈ U, HasDerivAt F (f z) z := by
  by_cases hU : U = univ
  · subst hU
    obtain ⟨F, hF⟩ := (differentiableOn_univ.mp hf).isExactOn_univ
    exact ⟨F, fun z hz ↦ hF z hz⟩
  · obtain ⟨e, hsrc, htgt, hed, hesd, -, -⟩ :=
      TauCeti.riemannMapping_openPartialHomeomorph hUo hUc hU
    have hmaps_symm : MapsTo e.symm (ball (0 : ℂ) 1) U := fun w hw ↦
      hsrc ▸ e.map_target (htgt.symm ▸ hw)
    obtain ⟨G, hG⟩ := ((hf.comp hesd hmaps_symm).mul (hesd.deriv isOpen_ball)).isExactOn_ball
    refine ⟨fun z ↦ G (e z), fun z hz ↦ ?_⟩
    have hz_src : z ∈ e.source := hsrc.symm ▸ hz
    have hez_ball : e z ∈ ball (0 : ℂ) 1 := htgt ▸ e.map_source hz_src
    have hed_z : DifferentiableAt ℂ e z := hed.differentiableAt (hUo.mem_nhds hz)
    have hesd_ez : DifferentiableAt ℂ e.symm (e z) :=
      hesd.differentiableAt (isOpen_ball.mem_nhds hez_ball)
    have hleft_ev : (e.symm ∘ e) =ᶠ[𝓝 z] id :=
      Filter.Eventually.mono (e.open_source.mem_nhds hz_src) fun w hw ↦ e.left_inv hw
    have hmul_one : deriv e.symm (e z) * deriv e z = 1 := by
      have h1 : deriv (e.symm ∘ e) z = 1 := by rw [hleft_ev.deriv_eq, deriv_id]
      rwa [deriv_comp z hesd_ez hed_z] at h1
    refine ((hG (e z) hez_ball).comp z hed_z.hasDerivAt).congr_deriv ?_
    simp only [Pi.mul_apply, Function.comp_apply, e.left_inv hz_src, mul_assoc, hmul_one, mul_one]

/-- Every nowhere-vanishing holomorphic function `f : ℂ → ℂ` on a simply connected open domain
`U ⊆ ℂ` admits a holomorphic logarithm `L` on `U` satisfying `deriv L z = deriv f z / f z` and
`Complex.exp (L z) = f z` for all `z ∈ U`. -/
theorem exists_holomorphic_log_of_isSimplyConnected {U : Set ℂ} {f : ℂ → ℂ}
    (hUo : IsOpen U) (hUc : IsSimplyConnected U) (hf : DifferentiableOn ℂ f U)
    (hne : ∀ z ∈ U, f z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L U ∧
      (∀ z ∈ U, deriv L z = deriv f z / f z) ∧
      ∀ z ∈ U, Complex.exp (L z) = f z := by
  have h0 : (0 : ℂ) ∉ f '' U := by rintro ⟨z, hz, hfz⟩; exact hne z hz hfz
  obtain ⟨L, hLd, hLeq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hUc hUo hf h0
  exact ⟨L, hLd, fun z hz ↦ by
    rw [TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp hUo hLd hLeq hz, logDeriv_apply],
    fun z hz ↦ hLeq hz⟩

/-- A holomorphic function on a preconnected open subset `U ⊆ ℂ` with constant modulus on `U` is
constant on `U`. -/
theorem eqOn_const_of_differentiableOn_norm_eq {U : Set ℂ} {f : ℂ → ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hf : DifferentiableOn ℂ f U)
    (hnorm : ∀ z ∈ U, ∀ w ∈ U, ‖f z‖ = ‖f w‖) :
    ∀ z ∈ U, ∀ w ∈ U, f z = f w := fun _ hz w hw ↦
  Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hUc hUo hf hw
    (fun x hx ↦ (hnorm x hx w hw).le) hz

/-! ### 4. Locally Univalent Meromorphic Maps and Riemann-Sphere Schwarzian -/

/-- A map `g : ℂ → OnePoint ℂ` is a *meromorphic immersion* (locally univalent meromorphic map) on
`U` if it is holomorphic as a manifold map into `OnePoint ℂ` and its local coordinate derivative is
nonzero in `affineChart` away from `∞` and in `invChart` at `∞`. -/
@[expose] def IsMeromorphicImmersionOn (g : ℂ → OnePoint ℂ) (U : Set ℂ) : Prop :=
  MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U ∧
    (∀ z ∈ U, g z ≠ ∞ → deriv (OnePoint.affineChart ∘ g) z ≠ 0) ∧
    (∀ z ∈ U, g z = ∞ → deriv (OnePoint.invChart ∘ g) z ≠ 0)

/-- Definitional unfolding of `IsMeromorphicImmersionOn`. -/
theorem isMeromorphicImmersionOn_def (g : ℂ → OnePoint ℂ) (U : Set ℂ) :
    IsMeromorphicImmersionOn g U ↔
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U ∧
        (∀ z ∈ U, g z ≠ ∞ → deriv (OnePoint.affineChart ∘ g) z ≠ 0) ∧
        (∀ z ∈ U, g z = ∞ → deriv (OnePoint.invChart ∘ g) z ≠ 0) := Iff.rfl

/-- Monotonicity of `IsMeromorphicImmersionOn` under shrinking the domain. -/
theorem IsMeromorphicImmersionOn.mono {g : ℂ → OnePoint ℂ} {U V : Set ℂ}
    (hg : IsMeromorphicImmersionOn g U) (hVU : V ⊆ U) : IsMeromorphicImmersionOn g V :=
  ⟨hg.1.mono hVU, fun z hz ↦ hg.2.1 z (hVU hz), fun z hz ↦ hg.2.2 z (hVU hz)⟩

/-- On an open set `U`, a finite-valued map `w ↦ (f w : OnePoint ℂ)` is a meromorphic immersion if
and only if `f` is holomorphic on `U` with nowhere-vanishing derivative. -/
theorem isMeromorphicImmersionOn_coe_iff {f : ℂ → ℂ} {U : Set ℂ} (hUo : IsOpen U) :
    IsMeromorphicImmersionOn (fun w ↦ (f w : OnePoint ℂ)) U ↔
      DifferentiableOn ℂ f U ∧ ∀ z ∈ U, deriv f z ≠ 0 := by
  have hcomp : OnePoint.affineChart ∘ (fun w ↦ (f w : OnePoint ℂ)) = f :=
    funext fun w ↦ OnePoint.affineChart_coe (f w)
  refine ⟨fun ⟨hmd, haff, _⟩ ↦ ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩,
    fun ⟨hf, hdf⟩ ↦ ⟨fun z hz ↦ ?_, fun z hz _ ↦ by rw [hcomp]; exact hdf z hz,
      fun _ _ hinf ↦ absurd hinf (coe_ne_infty _)⟩⟩
  · exact (mdifferentiableAt_iff_differentiableAt.mp (OnePoint.mdifferentiableAt_coe_comp_iff.mp
      (hmd.mdifferentiableAt (hUo.mem_nhds hz)))).differentiableWithinAt
  · simpa only [hcomp] using haff z hz (coe_ne_infty (f z))
  · exact (OnePoint.mdifferentiableAt_coe_comp_iff.mpr (mdifferentiableAt_iff_differentiableAt.mpr
      (hf.differentiableAt (hUo.mem_nhds hz)))).mdifferentiableWithinAt

/-- The Schwarzian derivative of a map `g : ℂ → OnePoint ℂ` into the Riemann sphere, computed in
`OnePoint.invChart` at poles (`g z = ∞`) and in `OnePoint.affineChart` at finite values. -/
@[expose] def riemannSphereSchwarzian (g : ℂ → OnePoint ℂ) (z : ℂ) : ℂ :=
  (g z).elim (TauCeti.schwarzian (OnePoint.invChart ∘ g) z)
    (fun _ ↦ TauCeti.schwarzian (OnePoint.affineChart ∘ g) z)

/-- Definitional unfolding of `riemannSphereSchwarzian`. -/
theorem riemannSphereSchwarzian_def (g : ℂ → OnePoint ℂ) (z : ℂ) :
    riemannSphereSchwarzian g z = (g z).elim (TauCeti.schwarzian (OnePoint.invChart ∘ g) z)
      (fun _ ↦ TauCeti.schwarzian (OnePoint.affineChart ∘ g) z) := rfl

/-- Evaluation of `riemannSphereSchwarzian` at a pole `g z = ∞`. -/
theorem riemannSphereSchwarzian_of_eq_infty {g : ℂ → OnePoint ℂ} {z : ℂ} (hz : g z = ∞) :
    riemannSphereSchwarzian g z = TauCeti.schwarzian (OnePoint.invChart ∘ g) z := by
  rw [riemannSphereSchwarzian_def, hz]; rfl

/-- Evaluation of `riemannSphereSchwarzian` at a finite point `g z ≠ ∞`. -/
theorem riemannSphereSchwarzian_of_ne_infty {g : ℂ → OnePoint ℂ} {z : ℂ} (hz : g z ≠ ∞) :
    riemannSphereSchwarzian g z = TauCeti.schwarzian (OnePoint.affineChart ∘ g) z := by
  rw [riemannSphereSchwarzian_def]
  cases h : g z with | infty => exact absurd h hz | coe _ => rfl

/-- For a finite-valued map `w ↦ (f w : OnePoint ℂ)`, `riemannSphereSchwarzian` coincides with
`TauCeti.schwarzian f`. -/
@[simp] theorem riemannSphereSchwarzian_coe (f : ℂ → ℂ) (z : ℂ) :
    riemannSphereSchwarzian (fun w ↦ (f w : OnePoint ℂ)) z = TauCeti.schwarzian f z := by
  change TauCeti.schwarzian (OnePoint.affineChart ∘ fun w ↦ (f w : OnePoint ℂ)) z = _
  rw [show OnePoint.affineChart ∘ (fun w ↦ (f w : OnePoint ℂ)) = f from
    funext fun w ↦ OnePoint.affineChart_coe (f w)]

/-- `riemannSphereSchwarzian` depends only on the germ of `g` at `z`. -/
theorem Filter.EventuallyEq.riemannSphereSchwarzian_eq {g₁ g₂ : ℂ → OnePoint ℂ} {z : ℂ}
    (h : g₁ =ᶠ[𝓝 z] g₂) : riemannSphereSchwarzian g₁ z = riemannSphereSchwarzian g₂ z := by
  rw [riemannSphereSchwarzian_def, riemannSphereSchwarzian_def, h.self_of_nhds,
    (h.fun_comp OnePoint.invChart).schwarzian_eq, (h.fun_comp OnePoint.affineChart).schwarzian_eq]

private lemma coe_affineChart_eq {x : OnePoint ℂ} (hx : x ≠ ∞) :
    ((OnePoint.affineChart x : ℂ) : OnePoint ℂ) = x := by
  simpa only [OnePoint.affineChart_symm_apply] using
    OnePoint.affineChart.left_inv (by rwa [OnePoint.affineChart_source])

private lemma analyticAt_affine_of_mdiff {g : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U) {z : ℂ} (hz : z ∈ U)
    (hne : g z ≠ ∞) : AnalyticAt ℂ (OnePoint.affineChart ∘ g) z := by
  let V := U ∩ g ⁻¹' {∞}ᶜ
  have hVo : IsOpen V := isOpen_iff_mem_nhds.mpr fun w ⟨hwU, hwg⟩ ↦ Filter.inter_mem
    (hUo.mem_nhds hwU)
    ((hg.mdifferentiableAt (hUo.mem_nhds hwU)).continuousAt.eventually (isOpen_ne.mem_nhds hwg))
  have hdiff : DifferentiableOn ℂ (OnePoint.affineChart ∘ g) V := fun w ⟨hwU, hwg⟩ ↦
    (mdifferentiableAt_iff_differentiableAt.mp ((OnePoint.mdifferentiableAt_iff_of_ne_infty hwg).mp
      (hg.mdifferentiableAt (hUo.mem_nhds hwU))).2).differentiableWithinAt
  exact hdiff.analyticOnNhd hVo z ⟨hz, hne⟩

private lemma analyticAt_inv_of_mdiff {g : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U) {z : ℂ} (hz : z ∈ U)
    (hne0 : g z ≠ ((0 : ℂ) : OnePoint ℂ)) : AnalyticAt ℂ (OnePoint.invChart ∘ g) z := by
  let W := U ∩ g ⁻¹' {((0 : ℂ) : OnePoint ℂ)}ᶜ
  have hWo : IsOpen W := isOpen_iff_mem_nhds.mpr fun w ⟨hwU, hwg⟩ ↦ Filter.inter_mem
    (hUo.mem_nhds hwU)
    ((hg.mdifferentiableAt (hUo.mem_nhds hwU)).continuousAt.eventually (isOpen_ne.mem_nhds hwg))
  have hdiff : DifferentiableOn ℂ (OnePoint.invChart ∘ g) W := fun w ⟨hwU, hwg⟩ ↦ by
    have hinv : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) OnePoint.invChart (g w) :=
      mdifferentiableAt_atlas (Or.inr rfl) (by rwa [OnePoint.invChart_source])
    exact (mdifferentiableAt_iff_differentiableAt.mp
      (hinv.comp w (hg.mdifferentiableAt (hUo.mem_nhds hwU)))).differentiableWithinAt
  exact hdiff.analyticOnNhd hWo z ⟨hz, hne0⟩

private lemma analyticAt_schwarzian {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hdf : deriv f z ≠ 0) :
    AnalyticAt ℂ (TauCeti.schwarzian f) z := by
  have heq : TauCeti.schwarzian f = fun w ↦
      (2 * deriv (deriv (deriv f)) w * deriv f w - 3 * deriv (deriv f) w ^ 2) /
        (2 * deriv f w ^ 2) := funext fun w ↦ by
    rw [TauCeti.schwarzian_def, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  rw [heq]
  exact (((analyticAt_const.mul hf.deriv.deriv.deriv).mul hf.deriv).sub
    (analyticAt_const.mul (hf.deriv.deriv.pow 2))).div
    (analyticAt_const.mul (hf.deriv.pow 2)) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hdf))

private lemma riemannSphereSchwarzian_eventuallyEq_invChart {g : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U) {z : ℂ} (hz : z ∈ U)
    (hne0 : g z ≠ ((0 : ℂ) : OnePoint ℂ)) :
    riemannSphereSchwarzian g =ᶠ[𝓝 z] TauCeti.schwarzian (OnePoint.invChart ∘ g) := by
  have hc := (hg.mdifferentiableAt (hUo.mem_nhds hz)).continuousAt
  filter_upwards [hUo.mem_nhds hz, hc.eventually (isOpen_ne.mem_nhds hne0)] with w hwU hwg0
  by_cases hwinf : g w = ∞
  · exact riemannSphereSchwarzian_of_eq_infty hwinf
  · rw [riemannSphereSchwarzian_of_ne_infty hwinf,
      show OnePoint.affineChart ∘ g = fun y ↦ ((OnePoint.invChart ∘ g) y)⁻¹ from
        funext fun y ↦ (OnePoint.inv_invChart (g y)).symm]
    have hinv_ne : (OnePoint.invChart ∘ g) w ≠ 0 := by
      cases hgw : g w with
      | infty => exact absurd hgw hwinf
      | coe c =>
        simpa [Function.comp_apply, hgw] using inv_ne_zero fun h ↦ hwg0 (by simp [hgw, h])
    exact TauCeti.schwarzian_fun_inv (analyticAt_inv_of_mdiff hUo hg hwU hwg0) hinv_ne

/-- If `g : ℂ → OnePoint ℂ` is a meromorphic immersion on an open set `U`, then
`riemannSphereSchwarzian g` is holomorphic on `U`. -/
theorem differentiableOn_riemannSphereSchwarzian {g : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hg : IsMeromorphicImmersionOn g U) :
    DifferentiableOn ℂ (riemannSphereSchwarzian g) U := by
  intro z hz
  by_cases hgz : g z = ∞
  · have hne0 : g z ≠ ((0 : ℂ) : OnePoint ℂ) := hgz ▸ infty_ne_coe 0
    have han := analyticAt_schwarzian (analyticAt_inv_of_mdiff hUo hg.1 hz hne0) (hg.2.2 z hz hgz)
    exact (han.differentiableAt.congr_of_eventuallyEq
      (riemannSphereSchwarzian_eventuallyEq_invChart hUo hg.1 hz hne0)).differentiableWithinAt
  · have hc := (hg.1.mdifferentiableAt (hUo.mem_nhds hz)).continuousAt
    have hev : riemannSphereSchwarzian g =ᶠ[𝓝 z] TauCeti.schwarzian (OnePoint.affineChart ∘ g) :=
      (hc.eventually (isOpen_ne.mem_nhds hgz)).mono fun _ hw ↦
        riemannSphereSchwarzian_of_ne_infty hw
    have han := analyticAt_schwarzian (analyticAt_affine_of_mdiff hUo hg.1 hz hgz) (hg.2.1 z hz hgz)
    exact (han.differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt

private def swapGL : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![(0 : ℂ), 1], ![1, 0]])
    (by simp [Matrix.det_fin_two])

private lemma swapGL_mul_self : swapGL * swapGL = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapGL, Matrix.mul_apply, Fin.sum_univ_two]

private lemma swapGL_smul_infty : swapGL • (∞ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_infty_eq_ite]; simp [swapGL]

private lemma affineChart_swapGL_smul (x : OnePoint ℂ) :
    OnePoint.affineChart (swapGL • x) = OnePoint.invChart x := by
  induction x using OnePoint.rec with
  | infty => rw [swapGL_smul_infty, OnePoint.affineChart_coe, OnePoint.invChart_infty]
  | coe w =>
    rw [OnePoint.smul_some_eq_ite]
    by_cases hw : w = 0 <;> simp [swapGL, hw]

private lemma moebius_affine_step {f : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) {z : ℂ} (hz : z ∈ U)
    (hfz : f z ≠ ∞) (hdf : deriv (OnePoint.affineChart ∘ f) z ≠ 0)
    (B : GL (Fin 2) ℂ) (hBfz : B • f z ≠ ∞) :
    deriv (OnePoint.affineChart ∘ fun w ↦ B • f w) z ≠ 0 ∧
      TauCeti.schwarzian (OnePoint.affineChart ∘ fun w ↦ B • f w) z =
        TauCeti.schwarzian (OnePoint.affineChart ∘ f) z := by
  set φ := OnePoint.affineChart ∘ f
  let a : ℂ := B.1 0 0; let b : ℂ := B.1 0 1; let c : ℂ := B.1 1 0; let d : ℂ := B.1 1 1
  have hφ_an : AnalyticAt ℂ φ z := analyticAt_affine_of_mdiff hUo hf hz hfz
  have hden0 : c * φ z + d ≠ 0 := fun h0 ↦
    hBfz (coe_affineChart_eq hfz ▸ OnePoint.smul_some_eq_infty_iff.mpr h0)
  have hc_f : ContinuousAt f z := (hf.mdifferentiableAt (hUo.mem_nhds hz)).continuousAt
  have hev : (OnePoint.affineChart ∘ fun w ↦ B • f w) =ᶠ[𝓝 z]
      fun w ↦ (a * φ w + b) / (c * φ w + d) := by
    have hden_ev : ∀ᶠ w in 𝓝 z, c * φ w + d ≠ 0 :=
      ((continuousAt_const.mul hφ_an.continuousAt).add continuousAt_const).eventually_ne hden0
    filter_upwards [hc_f.eventually (isOpen_ne.mem_nhds hfz), hden_ev] with w hwf hwd
    rw [Function.comp_apply, ← coe_affineChart_eq hwf, OnePoint.smul_some_eq_ite]
    split_ifs with h0
    · exact absurd h0 hwd
    · exact OnePoint.affineChart_coe _
  have hdet_ne : a * d - b * c ≠ 0 := by simpa [Matrix.det_fin_two, a, b, c, d] using B.det_ne_zero
  have hmob_d : HasDerivAt (fun y : ℂ ↦ (a * y + b) / (c * y + d))
      ((a * d - b * c) / (c * φ z + d) ^ 2) (φ z) :=
    ((((hasDerivAt_id' (φ z)).const_mul a).add_const b).div
      (((hasDerivAt_id' (φ z)).const_mul c).add_const d) hden0).congr_deriv (by ring)
  have hder_eq : deriv (OnePoint.affineChart ∘ fun w ↦ B • f w) z =
      ((a * d - b * c) / (c * φ z + d) ^ 2) * deriv φ z := by
    rw [hev.deriv_eq]; exact (hmob_d.comp z hφ_an.differentiableAt.hasDerivAt).deriv
  exact ⟨hder_eq ▸ mul_ne_zero (div_ne_zero hdet_ne (pow_ne_zero 2 hden0)) hdf,
    hev.schwarzian_eq.trans (TauCeti.schwarzian_moebius hdet_ne hφ_an hden0)⟩

/-- Postcomposition with any `M : GL (Fin 2) ℂ` Möbius transformation preserves both
`IsMeromorphicImmersionOn` and `riemannSphereSchwarzian` on an open set `U`. -/
theorem riemannSphereSchwarzian_smul_gl {g : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hg : IsMeromorphicImmersionOn g U) (M : GL (Fin 2) ℂ) :
    IsMeromorphicImmersionOn (fun w ↦ M • g w) U ∧
      ∀ z ∈ U, riemannSphereSchwarzian (fun w ↦ M • g w) z = riemannSphereSchwarzian g z := by
  have hmd_smul (A : GL (Fin 2) ℂ) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun w ↦ A • g w) U :=
    fun z hz ↦ ((contMDiff_const_smul (I := 𝓘(ℂ)) (n := 1) A (g z)).mdifferentiableAt
      one_ne_zero).comp_mdifferentiableWithinAt z (hg.1 z hz)
  have hpt (z : ℂ) (hz : z ∈ U) :
      (M • g z ≠ ∞ → deriv (OnePoint.affineChart ∘ fun w ↦ M • g w) z ≠ 0) ∧
      (M • g z = ∞ → deriv (OnePoint.invChart ∘ fun w ↦ M • g w) z ≠ 0) ∧
      riemannSphereSchwarzian (fun w ↦ M • g w) z = riemannSphereSchwarzian g z := by
    obtain ⟨g₁, B, hg₁_md, hg₁_fin, hdg₁, hSg₁, hMg⟩ :
        ∃ (g₁ : ℂ → OnePoint ℂ) (B : GL (Fin 2) ℂ),
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g₁ U ∧ g₁ z ≠ ∞ ∧
          deriv (OnePoint.affineChart ∘ g₁) z ≠ 0 ∧
          riemannSphereSchwarzian g z = TauCeti.schwarzian (OnePoint.affineChart ∘ g₁) z ∧
          (fun w ↦ M • g w) = fun w ↦ B • g₁ w := by
      by_cases hgz : g z = ∞
      · have hchart1 : (OnePoint.affineChart ∘ fun w ↦ swapGL • g w) = OnePoint.invChart ∘ g :=
          funext fun w ↦ affineChart_swapGL_smul (g w)
        refine ⟨fun w ↦ swapGL • g w, M * swapGL, hmd_smul swapGL,
          show swapGL • g z ≠ ∞ by rw [hgz, swapGL_smul_infty]; exact coe_ne_infty 0,
          hchart1 ▸ hg.2.2 z hz hgz,
          (riemannSphereSchwarzian_of_eq_infty hgz).trans (by rw [hchart1]), ?_⟩
        funext w; rw [mul_smul, ← mul_smul swapGL swapGL, swapGL_mul_self, one_smul]
      · exact ⟨g, M, hg.1, hgz, hg.2.1 z hz hgz, riemannSphereSchwarzian_of_ne_infty hgz, rfl⟩
    have hBg₁ : M • g z = B • g₁ z := congrFun hMg z
    by_cases hMz : M • g z = ∞
    · have hfin' : (swapGL * B) • g₁ z ≠ ∞ := by
        rw [mul_smul, ← hBg₁, hMz, swapGL_smul_infty]; exact coe_ne_infty 0
      obtain ⟨hd', hS'⟩ := moebius_affine_step hUo hg₁_md hz hg₁_fin hdg₁ (swapGL * B) hfin'
      have hchart : (OnePoint.invChart ∘ fun w ↦ M • g w) =
          (OnePoint.affineChart ∘ fun w ↦ (swapGL * B) • g₁ w) :=
        funext fun w ↦ by
          rw [Function.comp_apply, Function.comp_apply, congrFun hMg w, mul_smul,
            affineChart_swapGL_smul]
      exact ⟨fun hne ↦ absurd hMz hne, fun _ ↦ hchart ▸ hd',
        by rw [riemannSphereSchwarzian_of_eq_infty hMz, hchart, hS', hSg₁]⟩
    · obtain ⟨hd', hS'⟩ := moebius_affine_step hUo hg₁_md hz hg₁_fin hdg₁ B (hBg₁ ▸ hMz)
      exact ⟨fun _ ↦ hMg ▸ hd', fun heq ↦ absurd heq hMz,
        by rw [riemannSphereSchwarzian_of_ne_infty hMz, hMg, hS', hSg₁]⟩
  exact ⟨⟨hmd_smul M, fun z hz ↦ (hpt z hz).1, fun z hz ↦ (hpt z hz).2.1⟩,
    fun z hz ↦ (hpt z hz).2.2⟩

/-- Postcomposition of a meromorphic immersion on an open set `U` with `M : GL (Fin 2) ℂ` is again
a meromorphic immersion on `U`. -/
theorem IsMeromorphicImmersionOn.smul_gl {g : ℂ → OnePoint ℂ} {U : Set ℂ}
    (hUo : IsOpen U) (hg : IsMeromorphicImmersionOn g U) (M : GL (Fin 2) ℂ) :
    IsMeromorphicImmersionOn (fun w ↦ M • g w) U :=
  (riemannSphereSchwarzian_smul_gl hUo hg M).1

/-- Canonical embedding of `\mathrm{SL}(2, ℂ)` into `\mathrm{GL}(2, ℂ)` built from
`Matrix.GeneralLinearGroup.mkOfDetNeZero` and `A.prop`. -/
@[expose] def sl2ToGL (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (A : Matrix (Fin 2) (Fin 2) ℂ)
    (by rw [A.prop]; exact one_ne_zero)

/-- Definitional unfolding of `sl2ToGL`. -/
theorem sl2ToGL_def (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sl2ToGL A = Matrix.GeneralLinearGroup.mkOfDetNeZero (A : Matrix (Fin 2) (Fin 2) ℂ)
      (by rw [A.prop]; exact one_ne_zero) := rfl

/-- `sl2ToGL` agrees with the standard coercion `SL(2, ℂ) → GL(2, ℂ)`. -/
theorem sl2ToGL_eq_coe (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sl2ToGL A = (A : GL (Fin 2) ℂ) := Units.ext rfl

/-- Underlying matrix of `sl2ToGL A`. -/
theorem coe_sl2ToGL (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ((sl2ToGL A : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = (A : Matrix (Fin 2) (Fin 2) ℂ) := rfl

/-- Matrix entry evaluation of `sl2ToGL A`. -/
@[simp, grind =] theorem sl2ToGL_apply (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) (i j : Fin 2) :
    (sl2ToGL A) i j = A i j := rfl

/-- `sl2ToGL` preserves the identity matrix. -/
@[simp, grind =] theorem sl2ToGL_one : sl2ToGL 1 = 1 := Units.ext rfl

/-- `sl2ToGL` preserves matrix multiplication. -/
@[simp, grind =] theorem sl2ToGL_mul (A B : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sl2ToGL (A * B) = sl2ToGL A * sl2ToGL B := Units.ext rfl

/-- `sl2ToGL` preserves matrix inversion. -/
@[simp, grind =] theorem sl2ToGL_inv (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sl2ToGL A⁻¹ = (sl2ToGL A)⁻¹ := by
  rw [sl2ToGL_eq_coe, sl2ToGL_eq_coe]; exact map_inv Matrix.SpecialLinearGroup.toGL A

private def mkSL2 (a b c d : ℂ) (hd : a * d - b * c = 1) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![a, b], ![c, d]], by simpa [Matrix.det_fin_two] using hd⟩

private lemma mkSL2_smul_coe (a b c d : ℂ) (hd : a * d - b * c = 1) (z : ℂ) [DecidableEq ℂ] :
    sl2ToGL (mkSL2 a b c d hd) • (z : OnePoint ℂ) =
      if c * z + d = 0 then ∞ else (((a * z + b) / (c * z + d) : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]; rfl

private lemma mkSL2_smul_infty (a b c d : ℂ) (hd : a * d - b * c = 1) [DecidableEq ℂ] :
    sl2ToGL (mkSL2 a b c d hd) • (∞ : OnePoint ℂ) =
      if c = 0 then ∞ else ((a / c : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_infty_eq_ite]; rfl

/-! ### 5. Characterization of Vanishing Schwarzian and Entire Schwarzian Rigidity -/

private lemma eventuallyEq_zero_of_riccati {P : ℂ → ℂ} {z₀ : ℂ}
    (hPan : AnalyticAt ℂ P z₀) (hP0 : P z₀ = 0)
    (hode : deriv P =ᶠ[𝓝 z₀] fun w ↦ P w ^ 2 / 2) : P =ᶠ[𝓝 z₀] 0 := by
  by_contra hne
  obtain ⟨q, hq_an, hq0, hPeq⟩ :=
    hPan.analyticOrderAt_ne_top.mp fun htop ↦ hne (analyticOrderAt_eq_top.mp htop)
  set n : ℕ := analyticOrderNatAt P z₀
  have hn_pos : 1 ≤ n := by
    by_contra hn0; have h0 : n = 0 := by omega
    have hPz0 := hPeq.self_of_nhds; simp [h0, hP0] at hPz0; exact hq0 hPz0.symm
  set m : ℕ := n - 1
  have hm_add : m + 1 = n := by omega
  have hder_eq : ∀ᶠ w in 𝓝 z₀,
      deriv P w = (w - z₀) ^ m * ((n : ℂ) * q w + (w - z₀) * deriv q w) := by
    filter_upwards [hPeq.eventually_nhds, hq_an.eventually_analyticAt] with w hw hqw
    rw [Filter.EventuallyEq.deriv_eq hw]
    have h1 : HasDerivAt (fun y : ℂ ↦ (y - z₀) ^ n) ((n : ℂ) * (w - z₀) ^ m) w := by
      simpa [m] using ((hasDerivAt_id w).fun_sub (hasDerivAt_const w z₀)).fun_pow n
    rw [show (fun y : ℂ ↦ (y - z₀) ^ n • q y) = fun y ↦ (y - z₀) ^ n * q y from
      funext fun _ ↦ smul_eq_mul _ _, (h1.fun_mul hqw.differentiableAt.hasDerivAt).deriv,
      ← hm_add, pow_succ]; ring
  have hcancel : (fun w ↦ (n : ℂ) * q w + (w - z₀) * deriv q w) =ᶠ[𝓝[≠] z₀]
      fun w ↦ (w - z₀) ^ (n + 1) * q w ^ 2 / 2 := by
    filter_upwards [nhdsWithin_le_nhds hder_eq, nhdsWithin_le_nhds hode,
      nhdsWithin_le_nhds hPeq, self_mem_nhdsWithin] with w hdw hodew hPw hwne
    refine mul_left_cancel₀ (pow_ne_zero m (sub_ne_zero.mpr hwne)) ?_
    rw [← hdw, hodew, hPw, smul_eq_mul, mul_pow, ← pow_mul,
      show n * 2 = m + (n + 1) by omega, pow_add]
    ring
  have hlim_L : Tendsto (fun w ↦ (n : ℂ) * q w + (w - z₀) * deriv q w)
      (𝓝[≠] z₀) (𝓝 ((n : ℂ) * q z₀)) := by
    have hc : ContinuousAt (fun w ↦ (n : ℂ) * q w + (w - z₀) * deriv q w) z₀ :=
      (continuousAt_const.mul hq_an.continuousAt).add
        ((continuousAt_id.sub continuousAt_const).mul hq_an.deriv.continuousAt)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_R : Tendsto (fun w ↦ (w - z₀) ^ (n + 1) * q w ^ 2 / 2) (𝓝[≠] z₀) (𝓝 (0 : ℂ)) := by
    have hc : ContinuousAt (fun w ↦ (w - z₀) ^ (n + 1) * q w ^ 2 / 2) z₀ :=
      (((continuousAt_id.sub continuousAt_const).pow (n + 1)).mul
        (hq_an.continuousAt.pow 2)).div_const 2
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hq0
    (tendsto_nhds_unique hlim_L (hlim_R.congr' hcancel.symm))

/-- On a nonempty preconnected open domain `U ⊆ ℂ`, a meromorphic immersion `g : ℂ → OnePoint ℂ`
has identically vanishing Schwarzian derivative on `U` if and only if `g` is the restriction of an
`\mathrm{SL}(2, ℂ)` Möbius transformation `z ↦ sl2ToGL A • (z : OnePoint ℂ)`. -/
theorem riemannSphereSchwarzian_eq_zero_iff {U : Set ℂ} {g : ℂ → OnePoint ℂ}
    (hUo : IsOpen U) (hUne : U.Nonempty) (hUc : IsPreconnected U)
    (hg : IsMeromorphicImmersionOn g U) :
    (∀ z ∈ U, riemannSphereSchwarzian g z = 0) ↔
      ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℂ, ∀ z ∈ U, g z = sl2ToGL A • (z : OnePoint ℂ) := by
  classical
  constructor
  · intro hS0
    obtain ⟨z₀, hz₀⟩ := hUne
    -- Step 1: Normalize `g z₀` to `0` by `M₁ ∈ SL(2, ℂ)`.
    obtain ⟨M₁, hM₁⟩ : ∃ M₁ : Matrix.SpecialLinearGroup (Fin 2) ℂ,
        sl2ToGL M₁ • g z₀ = ((0 : ℂ) : OnePoint ℂ) := by
      cases hgz₀ : g z₀ with
      | infty => refine ⟨mkSL2 0 (-1) 1 0 (by ring), by rw [mkSL2_smul_infty]; simp⟩
      | coe w₀ => refine ⟨mkSL2 1 (-w₀) 0 1 (by ring), by rw [mkSL2_smul_coe]; simp⟩
    set g₁ : ℂ → OnePoint ℂ := fun w ↦ sl2ToGL M₁ • g w
    obtain ⟨hg₁, hSg₁⟩ := riemannSphereSchwarzian_smul_gl hUo hg (sl2ToGL M₁)
    -- Step 2: Normalize the 1-jet and 2-jet of `φ₁ := affineChart ∘ g₁` at `z₀`.
    set φ₁ := OnePoint.affineChart ∘ g₁
    have hg₁_ne : g₁ z₀ ≠ ∞ := by
      rw [show g₁ z₀ = sl2ToGL M₁ • g z₀ from rfl, hM₁]; exact coe_ne_infty 0
    have hφ₁_0 : φ₁ z₀ = 0 := by simp [φ₁, g₁, hM₁]
    have hφ₁_an : AnalyticAt ℂ φ₁ z₀ := analyticAt_affine_of_mdiff hUo hg₁.1 hz₀ hg₁_ne
    have hd₁ : deriv φ₁ z₀ ≠ 0 := hg₁.2.1 z₀ hz₀ hg₁_ne
    set u : ℂ := Complex.exp (Complex.log (deriv φ₁ z₀) / 2)
    have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
    have hu_sq : u ^ 2 = deriv φ₁ z₀ := by
      rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hd₁]
    set c : ℂ := deriv (deriv φ₁) z₀ / (2 * u ^ 3)
    let M₂ := mkSL2 u⁻¹ 0 c u (by rw [inv_mul_cancel₀ hu_ne, zero_mul, sub_zero])
    set g₂ : ℂ → OnePoint ℂ := fun w ↦ sl2ToGL M₂ • g₁ w
    obtain ⟨hg₂, hSg₂⟩ := riemannSphereSchwarzian_smul_gl hUo hg₁ (sl2ToGL M₂)
    have hg₂_0 : g₂ z₀ = ((0 : ℂ) : OnePoint ℂ) := by
      change sl2ToGL M₂ • (sl2ToGL M₁ • g z₀) = _; rw [hM₁, mkSL2_smul_coe]; simp [hu_ne]
    set φ₂ := OnePoint.affineChart ∘ g₂
    have hg₂_ne : g₂ z₀ ≠ ∞ := by rw [hg₂_0]; exact coe_ne_infty 0
    have hφ₂_0 : φ₂ z₀ = 0 := by simp [φ₂, hg₂_0]
    have hφ₂_an : AnalyticAt ℂ φ₂ z₀ := analyticAt_affine_of_mdiff hUo hg₂.1 hz₀ hg₂_ne
    have hden_ev : ∀ᶠ w in 𝓝 z₀, c * φ₁ w + u ≠ 0 :=
      ((continuousAt_const.fun_mul hφ₁_an.continuousAt).fun_add continuousAt_const).eventually_ne
        (by rw [hφ₁_0, mul_zero, zero_add]; exact hu_ne)
    have hφ₂_ev : φ₂ =ᶠ[𝓝 z₀] fun w ↦ (u⁻¹ * φ₁ w) / (c * φ₁ w + u) := by
      have hc_g₁ : ContinuousAt g₁ z₀ := (hg₁.1.mdifferentiableAt (hUo.mem_nhds hz₀)).continuousAt
      filter_upwards [hc_g₁.eventually (isOpen_ne.mem_nhds hg₁_ne), hden_ev] with w hwg₁ hwd
      have hcw : g₁ w = ((φ₁ w : ℂ) : OnePoint ℂ) := (coe_affineChart_eq hwg₁).symm
      change OnePoint.affineChart (sl2ToGL M₂ • g₁ w) = _; rw [hcw, mkSL2_smul_coe]; simp [hwd]
    have hdφ₂_ev : deriv φ₂ =ᶠ[𝓝 z₀] fun w ↦ deriv φ₁ w / (c * φ₁ w + u) ^ 2 := by
      filter_upwards [hφ₂_ev.eventually_nhds, hφ₁_an.eventually_analyticAt, hden_ev]
        with w hw hφw hwd
      rw [Filter.EventuallyEq.deriv_eq hw]
      refine ((hφw.differentiableAt.hasDerivAt.const_mul u⁻¹).fun_div
        ((hφw.differentiableAt.hasDerivAt.const_mul c).add_const u) hwd).deriv.trans ?_
      have h1 : u⁻¹ * deriv φ₁ w * (c * φ₁ w + u) - u⁻¹ * φ₁ w * (c * deriv φ₁ w) = deriv φ₁ w :=
        calc u⁻¹ * deriv φ₁ w * (c * φ₁ w + u) - u⁻¹ * φ₁ w * (c * deriv φ₁ w)
            = (u⁻¹ * u) * deriv φ₁ w := by ring
          _ = deriv φ₁ w := by rw [inv_mul_cancel₀ hu_ne, one_mul]
      rw [h1]
    have hdφ₂_z₀ : deriv φ₂ z₀ = 1 := by
      rw [hdφ₂_ev.self_of_nhds]; dsimp only
      rw [hφ₁_0, mul_zero, zero_add, ← hu_sq, div_self (pow_ne_zero 2 hu_ne)]
    have hddφ₂_z₀ : deriv (deriv φ₂) z₀ = 0 := by
      rw [hdφ₂_ev.deriv_eq]
      have hd_den : HasDerivAt (fun w ↦ (c * φ₁ w + u) ^ 2)
          (2 * (c * φ₁ z₀ + u) * (c * deriv φ₁ z₀)) z₀ := by
        simpa [mul_assoc] using (((hφ₁_an.differentiableAt.hasDerivAt.const_mul c).add_const u)
          |>.fun_pow 2)
      rw [(hφ₁_an.deriv.differentiableAt.hasDerivAt.fun_div hd_den
        (by rw [hφ₁_0, mul_zero, zero_add]; exact pow_ne_zero 2 hu_ne)).deriv,
        hφ₁_0, mul_zero, zero_add, ← hu_sq]; simp only [c]; field_simp [hu_ne]; ring
    -- Step 3: Solve the pre-Schwarzian Riccati equation near `z₀`.
    set P := logDeriv (deriv φ₂)
    have hdφ₂_ne : deriv φ₂ z₀ ≠ 0 := hdφ₂_z₀ ▸ one_ne_zero
    have hP_eq : P = fun w ↦ deriv (deriv φ₂) w / deriv φ₂ w := funext (logDeriv_apply _)
    have hPan : AnalyticAt ℂ P z₀ := hP_eq ▸ hφ₂_an.deriv.deriv.div hφ₂_an.deriv hdφ₂_ne
    have hP0 : P z₀ = 0 := by rw [congrFun hP_eq z₀, hddφ₂_z₀, zero_div]
    have hc_g₂ : ContinuousAt g₂ z₀ := (hg₂.1.mdifferentiableAt (hUo.mem_nhds hz₀)).continuousAt
    have hode : deriv P =ᶠ[𝓝 z₀] fun w ↦ P w ^ 2 / 2 := by
      filter_upwards [hUo.mem_nhds hz₀, hc_g₂.eventually (isOpen_ne.mem_nhds hg₂_ne),
        hφ₂_an.eventually_analyticAt, hφ₂_an.deriv.continuousAt.eventually_ne hdφ₂_ne]
        with w hwU hwg₂ hφw hdw
      have hSw : TauCeti.schwarzian φ₂ w = 0 := by
        rw [← riemannSphereSchwarzian_of_ne_infty hwg₂, hSg₂ w hwU, hSg₁ w hwU, hS0 w hwU]
      have hric := TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub hφw hdw
      rw [hSw] at hric; exact sub_eq_zero.mp hric.symm
    have hP_ev : P =ᶠ[𝓝 z₀] 0 := eventuallyEq_zero_of_riccati hPan hP0 hode
    -- Integrate `deriv (deriv φ₂) = 0` and `deriv φ₂ = 1` on a small disc around `z₀`.
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (Filter.inter_mem
      (Filter.inter_mem (hc_g₂.preimage_mem_nhds (isOpen_ne.mem_nhds hg₂_ne))
        hφ₂_an.eventually_analyticAt) (hφ₂_an.deriv.continuousAt.eventually_ne hdφ₂_ne)) hP_ev)
    have hdd_zero : EqOn (deriv (deriv φ₂)) 0 (ball z₀ r) := fun w hw ↦
      (div_eq_zero_iff.mp (logDeriv_apply (deriv φ₂) w ▸ (hball hw).2)).resolve_right
        (hball hw).1.2
    have hd_one : ∀ w ∈ ball z₀ r, deriv φ₂ w = 1 := fun w hw ↦ by
      rw [isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected
        (fun y hy ↦ (hball hy).1.1.2.deriv.differentiableAt.differentiableWithinAt)
        hdd_zero hw (mem_ball_self hr), hdφ₂_z₀]
    have hlin_der : EqOn (deriv (fun y ↦ φ₂ y - (y - z₀))) 0 (ball z₀ r) := fun w hw ↦ by
      change deriv (fun y ↦ φ₂ y - (y - z₀)) w = 0
      have hd := ((hball hw).1.1.2.differentiableAt.hasDerivAt.fun_sub
        ((hasDerivAt_id w).sub_const z₀)).deriv
      rw [show (fun i ↦ φ₂ i - (id i - z₀)) = fun y ↦ φ₂ y - (y - z₀) from rfl] at hd
      rw [hd, hd_one w hw, sub_self]
    have hφ₂_ball : ∀ w ∈ ball z₀ r, φ₂ w = w - z₀ := fun w hw ↦ by
      have hc := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected
        (fun y hy ↦ ((hball hy).1.1.2.differentiableAt.sub
          (differentiableAt_id.sub_const z₀)).differentiableWithinAt) hlin_der hw (mem_ball_self hr)
      change φ₂ w - (w - z₀) = φ₂ z₀ - (z₀ - z₀) at hc
      rw [hφ₂_0, sub_self, sub_zero] at hc; exact sub_eq_zero.mp hc
    -- Step 4: Identify `g₂` with `z ↦ sl2ToGL T • z` on `ball z₀ r`, hence on all of `U`.
    let T := mkSL2 1 (-z₀) 0 1 (by ring)
    have hT_act : ∀ w : ℂ, sl2ToGL T • (w : OnePoint ℂ) = ((w - z₀ : ℂ) : OnePoint ℂ) := fun w ↦ by
      rw [mkSL2_smul_coe]; simp [sub_eq_add_neg]
    have hg₂_ev : g₂ =ᶠ[𝓝 z₀] fun w ↦ sl2ToGL T • (w : OnePoint ℂ) := by
      filter_upwards [ball_mem_nhds z₀ hr] with w hw
      have hcw : ((φ₂ w : ℂ) : OnePoint ℂ) = g₂ w := coe_affineChart_eq (hball hw).1.1.1
      rw [hT_act, ← hφ₂_ball w hw, hcw]
    have hT_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ sl2ToGL T • (w : OnePoint ℂ)) U :=
      fun (z : ℂ) _ ↦
        ((Matrix.GeneralLinearGroup.contMDiff_smul_coe (sl2ToGL T) z).mdifferentiableAt
          (by simp)).mdifferentiableWithinAt
    have heq_on :=
      TauCeti.RiemannSurface.mdifferentiableOn_eqOn_of_eventuallyEq hUo hUc hg₂.1 hT_md hz₀ hg₂_ev
    refine ⟨(M₂ * M₁)⁻¹ * T, fun z hz ↦ ?_⟩
    have h1 : sl2ToGL (M₂ * M₁) • g z = sl2ToGL T • (z : OnePoint ℂ) := by
      simpa only [g₂, g₁, sl2ToGL_mul, mul_smul] using heq_on hz
    have h2 : (sl2ToGL (M₂ * M₁))⁻¹ • (sl2ToGL (M₂ * M₁) • g z) =
        (sl2ToGL (M₂ * M₁))⁻¹ • (sl2ToGL T • (z : OnePoint ℂ)) := congrArg _ h1
    rwa [inv_smul_smul, ← sl2ToGL_inv, ← mul_smul, ← sl2ToGL_mul] at h2
  · rintro ⟨A, hA⟩
    have hι : IsMeromorphicImmersionOn (fun w ↦ (w : OnePoint ℂ)) U :=
      (isMeromorphicImmersionOn_coe_iff hUo).mpr ⟨differentiableOn_id, fun _ _ ↦ by simp⟩
    obtain ⟨-, hS⟩ := riemannSphereSchwarzian_smul_gl hUo hι (sl2ToGL A)
    intro z hz
    have hev : g =ᶠ[𝓝 z] fun w ↦ sl2ToGL A • (w : OnePoint ℂ) :=
      Filter.Eventually.mono (hUo.mem_nhds hz) fun w hw ↦ hA w hw
    rw [Filter.EventuallyEq.riemannSphereSchwarzian_eq hev, hS z hz, riemannSphereSchwarzian_coe,
      show (fun w : ℂ ↦ w) = fun w ↦ 1 * w + 0 from funext fun w ↦ by ring,
      TauCeti.schwarzian_affine]

private lemma eq_of_deriv_eq_entire {f p : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hp : ∀ z : ℂ, HasDerivAt p (deriv f z) z) (h0 : p 0 = f 0) (z : ℂ) : f z = p z := by
  have hd0 : ∀ w : ℂ, deriv (fun y ↦ f y - p y) w = 0 := fun w ↦ by
    rw [((hf w).hasDerivAt.fun_sub (hp w)).deriv, sub_self]
  have hdiff : Differentiable ℂ (fun y ↦ f y - p y) := fun w ↦ (hf w).sub (hp w).differentiableAt
  have hc := is_const_of_deriv_eq_zero hdiff hd0 z 0
  rw [h0, sub_self] at hc
  exact sub_eq_zero.mp hc

/-- Entire Liouville--Schwarzian rigidity: if an entire function `g : ℂ → ℂ` has nowhere-vanishing
derivative and `S(g) / (g')²` is bounded on `ℂ`, then `g` is a nonconstant affine map
`z ↦ a * z + b` (`a ≠ 0`). -/
theorem deriv_eq_const_of_schwarzian_div_sq_bounded {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hdg : ∀ z : ℂ, deriv g z ≠ 0)
    (hbdd : ∃ C : ℝ, ∀ z : ℂ, ‖TauCeti.schwarzian g z / (deriv g z) ^ 2‖ ≤ C) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z : ℂ, g z = a * z + b := by
  have hga : ∀ z : ℂ, AnalyticAt ℂ g z := fun z ↦
    hg.differentiableOn.analyticOnNhd isOpen_univ z (mem_univ z)
  have hd1 : Differentiable ℂ (deriv g) := fun z ↦ (hga z).deriv.differentiableAt
  have hd2 : Differentiable ℂ (deriv (deriv g)) := fun z ↦ (hga z).deriv.deriv.differentiableAt
  let q : ℂ → ℂ := fun z ↦ TauCeti.schwarzian g z / (deriv g z) ^ 2
  have hq_diff : Differentiable ℂ q := fun z ↦
    (analyticAt_schwarzian (hga z) (hdg z)).differentiableAt.div ((hd1 z).pow 2)
      (pow_ne_zero 2 (hdg z))
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨c₀, hc₀⟩ := hq_diff.exists_const_forall_eq_of_bounded
    (isBounded_iff_forall_norm_le.mpr ⟨C, by rintro _ ⟨z, rfl⟩; exact hC z⟩)
  let M : ℂ → ℂ := fun z ↦ (deriv g z)⁻¹
  have hM_ne : ∀ z : ℂ, M z ≠ 0 := fun z ↦ inv_ne_zero (hdg z)
  have hM_an : ∀ z : ℂ, AnalyticAt ℂ M z := fun z ↦ (hga z).deriv.inv (hdg z)
  have hM1 : ∀ z : ℂ, deriv M z = -deriv (deriv g) z / (deriv g z) ^ 2 := fun z ↦
    ((hd1 z).hasDerivAt.inv (hdg z)).deriv
  have hM2 : ∀ z : ℂ, deriv (deriv M) z =
      (-deriv (deriv (deriv g)) z * deriv g z + 2 * deriv (deriv g) z ^ 2) / (deriv g z) ^ 3 := by
    intro z; rw [funext hM1]
    have hnum := (hd2 z).hasDerivAt.fun_neg
    have hden : HasDerivAt (fun w ↦ (deriv g w) ^ 2) (2 * deriv g z * deriv (deriv g) z) z := by
      simpa [mul_assoc] using (hd1 z).hasDerivAt.fun_pow 2
    rw [(hnum.fun_div hden (pow_ne_zero 2 (hdg z))).deriv]; field_simp [hdg z]; ring
  have hM_id : ∀ z : ℂ, -M z * deriv (deriv M) z + (1 / 2 : ℂ) * (deriv M z) ^ 2 = c₀ := by
    intro z; rw [← hc₀ z, hM1 z, hM2 z]; dsimp only [M, q]
    rw [TauCeti.schwarzian_def, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    field_simp [hdg z]; ring
  have hM3_zero : ∀ z : ℂ, deriv (deriv (deriv M)) z = 0 := fun z ↦ by
    have hd_sq : HasDerivAt (fun w ↦ (deriv M w) ^ 2) (2 * deriv M z * deriv (deriv M) z) z := by
      simpa [mul_assoc] using (hM_an z).deriv.differentiableAt.hasDerivAt.fun_pow 2
    have hd_lhs := (((hM_an z).differentiableAt.hasDerivAt.fun_neg).fun_mul
      (hM_an z).deriv.deriv.differentiableAt.hasDerivAt).fun_add (hd_sq.const_mul (1 / 2 : ℂ))
    have heq0 := (hd_lhs.congr_of_eventuallyEq (.of_forall fun w ↦ (hM_id w).symm)).unique
      (hasDerivAt_const z c₀)
    have hprod : M z * deriv (deriv (deriv M)) z = 0 := by linear_combination -heq0
    exact (mul_eq_zero.mp hprod).resolve_left (hM_ne z)
  set a₂ : ℂ := deriv (deriv M) 0 / 2
  have hM2_const : ∀ z : ℂ, deriv (deriv M) z = 2 * a₂ := fun z ↦ by
    rw [is_const_of_deriv_eq_zero (fun w ↦ (hM_an w).deriv.deriv.differentiableAt) hM3_zero z 0]
    dsimp only [a₂]; ring
  set a₁ : ℂ := deriv M 0
  have hM1_lin : ∀ z : ℂ, deriv M z = a₁ + 2 * a₂ * z :=
    eq_of_deriv_eq_entire (fun w ↦ (hM_an w).deriv.differentiableAt)
      (fun z ↦ (((hasDerivAt_id z).const_mul (2 * a₂)).const_add a₁).congr_deriv
        (by rw [hM2_const z, mul_one])) (by simp [a₁])
  set a₀ : ℂ := M 0
  have hM_quad : ∀ z : ℂ, M z = a₀ + a₁ * z + a₂ * z ^ 2 :=
    eq_of_deriv_eq_entire (fun w ↦ (hM_an w).differentiableAt)
      (fun z ↦ ((((hasDerivAt_id z).const_mul a₁).const_add a₀).fun_add
        (((hasDerivAt_id z).fun_pow 2).const_mul a₂)).congr_deriv
        (by dsimp only [id]; rw [hM1_lin z]; ring)) (by simp [a₀])
  let p : Polynomial ℂ :=
    Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₂ * Polynomial.X ^ 2
  have hp_eval : ∀ z : ℂ, p.eval z = M z := fun z ↦ by simp [p, hM_quad z]
  have hp_deg : p.degree ≤ 0 := by
    by_contra! hpos
    obtain ⟨z, hz⟩ := Complex.exists_root hpos
    exact hM_ne z (hp_eval z ▸ hz)
  have hM_const : ∀ z : ℂ, M z = M 0 := fun z ↦ by
    rw [← hp_eval z, ← hp_eval 0, Polynomial.eq_C_of_degree_le_zero hp_deg]; simp
  have hdg_const : ∀ z : ℂ, deriv g z = deriv g 0 := fun z ↦ inv_inj.mp (hM_const z)
  exact ⟨deriv g 0, g 0, hdg 0, eq_of_deriv_eq_entire hg
    (fun z ↦ (((hasDerivAt_id z).const_mul (deriv g 0)).add_const (g 0)).congr_deriv
      (by rw [hdg_const z, mul_one])) (by simp)⟩

/-- Corollary of `deriv_eq_const_of_schwarzian_div_sq_bounded`: under the same hypotheses,
`TauCeti.schwarzian g` vanishes identically on `ℂ`. -/
theorem schwarzian_eq_zero_of_schwarzian_div_sq_bounded {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hdg : ∀ z : ℂ, deriv g z ≠ 0)
    (hbdd : ∃ C : ℝ, ∀ z : ℂ, ‖TauCeti.schwarzian g z / (deriv g z) ^ 2‖ ≤ C) (z : ℂ) :
    TauCeti.schwarzian g z = 0 := by
  obtain ⟨a, b, -, hgeq⟩ := deriv_eq_const_of_schwarzian_div_sq_bounded hg hdg hbdd
  rw [show g = fun w ↦ a * w + b from funext hgeq, TauCeti.schwarzian_affine]

/-- Meromorphic entire Liouville--Schwarzian rigidity on `OnePoint ℂ`: if `g : ℂ → OnePoint ℂ` is
a meromorphic immersion on `ℂ` such that `‖S(g)(z) / (g'(z))²‖ ≤ C` at all finite points `g z ≠ ∞`,
then `riemannSphereSchwarzian g` vanishes identically and `g` is an `\mathrm{SL}(2, ℂ)` Möbius
transformation. -/
theorem riemannSphereSchwarzian_eq_zero_of_div_sq_bounded {g : ℂ → OnePoint ℂ}
    (hg : IsMeromorphicImmersionOn g univ) (hbdd : ∃ C : ℝ, ∀ z : ℂ, g z ≠ ∞ →
      ‖riemannSphereSchwarzian g z / (deriv (OnePoint.affineChart ∘ g) z) ^ 2‖ ≤ C) :
    (∀ z : ℂ, riemannSphereSchwarzian g z = 0) ∧
      ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℂ, ∀ z : ℂ, g z = sl2ToGL A • (z : OnePoint ℂ) := by
  have hS_diff : Differentiable ℂ (riemannSphereSchwarzian g) :=
    differentiableOn_univ.mp (differentiableOn_riemannSphereSchwarzian isOpen_univ hg)
  let q : ℂ → ℂ := fun z ↦
    (g z).elim 0 (fun _ ↦ riemannSphereSchwarzian g z / (deriv (OnePoint.affineChart ∘ g) z) ^ 2)
  have hq_infty {z : ℂ} (hz : g z = ∞) : q z = 0 := by dsimp only [q]; rw [hz]; rfl
  have hq_fin {z : ℂ} (hz : g z ≠ ∞) :
      q z = riemannSphereSchwarzian g z / (deriv (OnePoint.affineChart ∘ g) z) ^ 2 := by
    dsimp only [q]; cases h : g z with | infty => exact absurd h hz | coe _ => rfl
  have hq_diff : Differentiable ℂ q := fun z₀ ↦ by
    have hc_g : ContinuousAt g z₀ := (hg.1.mdifferentiableAt Filter.univ_mem).continuousAt
    by_cases hgz₀ : g z₀ = ∞
    · set ψ := OnePoint.invChart ∘ g
      have hne0 : g z₀ ≠ ((0 : ℂ) : OnePoint ℂ) := hgz₀ ▸ infty_ne_coe 0
      have hψ_an := analyticAt_inv_of_mdiff isOpen_univ hg.1 (mem_univ z₀) hne0
      have hev : q =ᶠ[𝓝 z₀] fun w ↦ riemannSphereSchwarzian g w * (ψ w) ^ 4 / (deriv ψ w) ^ 2 := by
        filter_upwards [hc_g.eventually (isOpen_ne.mem_nhds hne0)] with w hwg0
        by_cases hwinf : g w = ∞
        · rw [hq_infty hwinf, show ψ w = 0 by simp [ψ, hwinf]]; simp
        · have hψ_an_w := analyticAt_inv_of_mdiff isOpen_univ hg.1 (mem_univ w) hwg0
          have hψw_ne : ψ w ≠ 0 := by
            cases hgw : g w with
            | infty => exact absurd hgw hwinf
            | coe c => simpa [ψ, hgw] using inv_ne_zero fun h ↦ hwg0 (by simp [hgw, h])
          have hder : deriv (OnePoint.affineChart ∘ g) w = -deriv ψ w / (ψ w) ^ 2 := by
            rw [show OnePoint.affineChart ∘ g = fun y ↦ (ψ y)⁻¹ from
              funext fun y ↦ (OnePoint.inv_invChart (g y)).symm]
            exact (hψ_an_w.differentiableAt.hasDerivAt.inv hψw_ne).deriv
          have hdψ_ne : deriv ψ w ≠ 0 := fun h0 ↦
            hg.2.1 w (mem_univ w) hwinf (by rw [hder, h0]; simp)
          rw [hq_fin hwinf, hder]; field_simp [hψw_ne, hdψ_ne]
      exact (((hS_diff z₀).mul (hψ_an.differentiableAt.pow 4)).div
        (hψ_an.deriv.differentiableAt.pow 2)
        (pow_ne_zero 2 (hg.2.2 z₀ (mem_univ z₀) hgz₀))).congr_of_eventuallyEq hev
    · set φ := OnePoint.affineChart ∘ g
      have hφ_an := analyticAt_affine_of_mdiff isOpen_univ hg.1 (mem_univ z₀) hgz₀
      exact ((hS_diff z₀).div (hφ_an.deriv.differentiableAt.pow 2)
        (pow_ne_zero 2 (hg.2.1 z₀ (mem_univ z₀) hgz₀))).congr_of_eventuallyEq
        ((hc_g.eventually (isOpen_ne.mem_nhds hgz₀)).mono fun _ hwf ↦ hq_fin hwf)
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨c₀, hc₀⟩ := hq_diff.exists_const_forall_eq_of_bounded
    (isBounded_iff_forall_norm_le.mpr ⟨max C 0, by
      rintro _ ⟨z, rfl⟩
      by_cases hz : g z = ∞
      · rw [hq_infty hz]; simp
      · rw [hq_fin hz]; exact (hC z hz).trans (le_max_left C 0)⟩)
  have hS0 : ∀ z : ℂ, riemannSphereSchwarzian g z = 0 := by
    by_cases hpole : ∃ z₀ : ℂ, g z₀ = ∞
    · obtain ⟨z₀, hz₀⟩ := hpole
      have hc0_eq : c₀ = 0 := (hc₀ z₀).symm.trans (hq_infty hz₀)
      have hfin0 : ∀ w : ℂ, g w ≠ ∞ → riemannSphereSchwarzian g w = 0 := fun w hw ↦
        (div_eq_zero_iff.mp ((hq_fin hw).symm.trans ((hc₀ w).trans hc0_eq))).resolve_right
          (pow_ne_zero 2 (hg.2.1 w (mem_univ w) hw))
      intro z
      by_cases hgz : g z = ∞
      · set ψ := OnePoint.invChart ∘ g
        have hdψ := (analyticAt_inv_of_mdiff isOpen_univ hg.1 (mem_univ z)
          (hgz ▸ infty_ne_coe 0)).differentiableAt.hasDerivAt
        have hev_ne : ∀ᶠ w in 𝓝[≠] z, ψ w ≠ 0 := by
          simpa only [show ψ z = 0 by simp [ψ, hgz]] using
            hdψ.eventually_ne (hg.2.2 z (mem_univ z) hgz)
        exact tendsto_nhds_unique
          ((hS_diff z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (tendsto_const_nhds.congr' (hev_ne.mono fun w hw ↦
            (hfin0 w fun hwinf ↦ hw (by simp [ψ, hwinf])).symm))
      · exact hfin0 z hgz
    · push Not at hpole
      set f := OnePoint.affineChart ∘ g
      have hgeq : g = fun w ↦ (f w : OnePoint ℂ) :=
        funext fun w ↦ (coe_affineChart_eq (hpole w)).symm
      obtain ⟨hf_diff, hdf_ne⟩ := (isMeromorphicImmersionOn_coe_iff isOpen_univ).mp (hgeq ▸ hg)
      intro z; rw [hgeq, riemannSphereSchwarzian_coe]
      refine schwarzian_eq_zero_of_schwarzian_div_sq_bounded (differentiableOn_univ.mp hf_diff)
        (fun w ↦ hdf_ne w (mem_univ w)) ⟨C, fun w ↦ ?_⟩ z
      have h1 := hC w (hpole w); rwa [hgeq, riemannSphereSchwarzian_coe] at h1
  obtain ⟨A, hA⟩ := (riemannSphereSchwarzian_eq_zero_iff isOpen_univ ⟨0, mem_univ 0⟩
    isPreconnected_univ hg).mp fun z _ ↦ hS0 z
  exact ⟨hS0, A, fun z ↦ hA z (mem_univ z)⟩

end Papers.arxiv_2603_17727

