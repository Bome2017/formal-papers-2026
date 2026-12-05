module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Warda, "Weakly nonlinear dynamics
   of follower-force-induced oscillations in Cosserat rods", arXiv:2605.14702 (v2),
   https://arxiv.org/abs/2605.14702v2, DOI: https://doi.org/10.1103/h38f-7zr1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14702.HopfEnclosures

import PaperLib.Analysis.BrouwerDegree.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Benchmark Cosserat Hopf Eigenmodes via Topological Brouwer Degree

This module establishes closed-form hyperbolic antiderivatives for four-term spectral combinations,
continuity and Vieta identities for the right-half-plane Cosserat spectral root branches at
$\kappa = 20$ and $\tilde{\gamma}_3 = 1/20$, and existence via `TauCeti.brouwerDegree` near
$(\tilde{\mathcal{F}}_{c,0}, \omega_{c,0}) = (17945/1000, 70243/1000)$ of a genuine $C^\infty$
critical primal and adjoint Hopf eigenpair with tight rational enclosures on the critical
parameters, spectral roots, hyperbolic evaluations, tip values, and $\Gamma$-weighted normalization
constant $\mathcal{N}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_14702.fourTerm`, `Papers.arxiv_2605_14702.fourTermQuadVal`,
  `Papers.arxiv_2605_14702.integral_fourTerm`,
  `Papers.arxiv_2605_14702.integral_mul_fourTerm`,
  `Papers.arxiv_2605_14702.integral_fourTerm_mul`: closed-form hyperbolic four-term basis and
  exact interval integrals on $[0, 1]$.
* `Papers.arxiv_2605_14702.continuousOn_rhpSqrt`,
  `Papers.arxiv_2605_14702.hopfRoot_sum_and_prod`,
  `Papers.arxiv_2605_14702.isGlobalPrimalEigenmode_div_const`: slit-plane continuity of
  `rhpSqrt`, exact Vieta identities, and scalar normalization of global primal eigenmodes.
* `Papers.arxiv_2605_14702.exists_benchmark_hopf_eigenpair`: existence via
  `TauCeti.brouwerDegree` of a normalized smooth critical Hopf eigenpair at $\kappa = 20$,
  $\tilde{\gamma}_3 = 1/20$ with tight rational enclosures.

## Source correspondence

* Critical primal and adjoint boundary-value problems, normalization constant $\mathcal{N}$, and
  semi-analytical benchmark eigenpair computation (`\label{sec:hopfbifurcation}`,
  `eq:alphabetaformulas`, `eq:primal_eigenproblem`,
  `eq:adjoint_eigenproblem`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14702

/-! ### Section 1: Closed-Form Four-Term Hyperbolic Basis and Exact Integrals -/

/-- Four-term hyperbolic linear combination
$c_1 \cosh(a u) + s_1 \sinh(a u) + c_2 \cosh(b u) + s_2 \sinh(b u)$. -/
noncomputable def fourTerm (a b c1 s1 c2 s2 : ℂ) (u : ℝ) : ℂ :=
  c1 * Complex.cosh (a * (u : ℂ)) + s1 * Complex.sinh (a * (u : ℂ)) +
    c2 * Complex.cosh (b * (u : ℂ)) + s2 * Complex.sinh (b * (u : ℂ))

theorem fourTerm_def (a b c1 s1 c2 s2 : ℂ) (u : ℝ) :
    fourTerm a b c1 s1 c2 s2 u =
      c1 * Complex.cosh (a * (u : ℂ)) + s1 * Complex.sinh (a * (u : ℂ)) +
        c2 * Complex.cosh (b * (u : ℂ)) + s2 * Complex.sinh (b * (u : ℂ)) := by rfl

/-- Every `fourTerm` profile is globally $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_fourTerm (a b c1 s1 c2 s2 : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fourTerm a b c1 s1 c2 s2) := by
  have hlin (z : ℂ) : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ z * (u : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  have hc : ContDiff ℝ (⊤ : ℕ∞) Complex.cosh := Complex.contDiff_cosh.restrict_scalars ℝ
  have hs : ContDiff ℝ (⊤ : ℕ∞) Complex.sinh := Complex.contDiff_sinh.restrict_scalars ℝ
  exact (((contDiff_const.mul (hc.comp (hlin a))).add (contDiff_const.mul (hs.comp (hlin a)))).add
    (contDiff_const.mul (hc.comp (hlin b)))).add (contDiff_const.mul (hs.comp (hlin b)))

private theorem hasDerivAt_cosh_lin (a : ℂ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.cosh (a * (x : ℂ)))
      (a * Complex.sinh (a * (u : ℂ))) u := by
  have hlin : HasDerivAt (fun x : ℝ ↦ a * (x : ℂ)) a u := by
    simpa using (hasDerivAt_id u).ofReal_comp.const_mul a
  simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_cosh (a * (u : ℂ))).scomp u hlin

private theorem hasDerivAt_sinh_lin (a : ℂ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.sinh (a * (x : ℂ)))
      (a * Complex.cosh (a * (u : ℂ))) u := by
  have hlin : HasDerivAt (fun x : ℝ ↦ a * (x : ℂ)) a u := by
    simpa using (hasDerivAt_id u).ofReal_comp.const_mul a
  simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_sinh (a * (u : ℂ))).scomp u hlin

/-- Pointwise derivative of `fourTerm`. -/
theorem hasDerivAt_fourTerm (a b c1 s1 c2 s2 : ℂ) (u : ℝ) :
    HasDerivAt (fourTerm a b c1 s1 c2 s2)
      (fourTerm a b (a * s1) (a * c1) (b * s2) (b * c2) u) u := by
  unfold fourTerm
  have h1 := (((hasDerivAt_cosh_lin a u).const_mul c1).fun_add
    ((hasDerivAt_sinh_lin a u).const_mul s1)).fun_add
    ((hasDerivAt_cosh_lin b u).const_mul c2) |>.fun_add
    ((hasDerivAt_sinh_lin b u).const_mul s2)
  convert h1 using 1; ring

/-- Functional derivative identity for `fourTerm`. -/
theorem deriv_fourTerm (a b c1 s1 c2 s2 : ℂ) :
    deriv (fourTerm a b c1 s1 c2 s2) =
      fourTerm a b (a * s1) (a * c1) (b * s2) (b * c2) :=
  funext fun u ↦ (hasDerivAt_fourTerm a b c1 s1 c2 s2 u).deriv

/-- Second arclength derivative of `fourTerm`. -/
theorem iteratedDeriv_two_fourTerm (a b c1 s1 c2 s2 : ℂ) (u : ℝ) :
    iteratedDeriv 2 (fourTerm a b c1 s1 c2 s2) u =
      fourTerm a b (a ^ 2 * c1) (a ^ 2 * s1) (b ^ 2 * c2) (b ^ 2 * s2) u := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_fourTerm, deriv_fourTerm]
  simp only [fourTerm]; ring

/-- Evaluation of `fourTerm` at $u = 0$. -/
@[simp]
theorem fourTerm_zero (a b c1 s1 c2 s2 : ℂ) :
    fourTerm a b c1 s1 c2 s2 0 = c1 + c2 := by
  simp only [fourTerm, Complex.ofReal_zero, mul_zero, Complex.cosh_zero, Complex.sinh_zero]; ring

/-- Evaluation of `fourTerm` at $u = 1$. -/
theorem fourTerm_one (a b c1 s1 c2 s2 : ℂ) :
    fourTerm a b c1 s1 c2 s2 1 =
      c1 * Complex.cosh a + s1 * Complex.sinh a +
        c2 * Complex.cosh b + s2 * Complex.sinh b := by
  rw [fourTerm, Complex.ofReal_one, mul_one, mul_one]

/-- Complex conjugation of `fourTerm` for real argument $u$. -/
theorem star_fourTerm (a b c1 s1 c2 s2 : ℂ) (u : ℝ) :
    star (fourTerm a b c1 s1 c2 s2 u) =
      fourTerm (star a) (star b) (star c1) (star s1) (star c2) (star s2) u := by
  have hu : star (u : ℂ) = (u : ℂ) := Complex.conj_ofReal u
  have hch (z : ℂ) : star (Complex.cosh (z * (u : ℂ))) = Complex.cosh (star z * (u : ℂ)) := by
    rw [Complex.star_def, ← Complex.cosh_conj, map_mul, ← Complex.star_def, hu]
  have hsh (z : ℂ) : star (Complex.sinh (z * (u : ℂ))) = Complex.sinh (star z * (u : ℂ)) := by
    rw [Complex.star_def, ← Complex.sinh_conj, map_mul, ← Complex.star_def, hu]
  simp only [fourTerm, star_add, star_mul, hch, hsh]; ring

/-- Representation of `primalThetaRaw` as a `fourTerm` profile. -/
theorem primalThetaRaw_eq_fourTerm (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) :
    primalThetaRaw kt2 gt3 nu Fc ωc r1 r2 =
      fourTerm r1 r2
        (primalMatrix12 kt2 gt3 nu Fc ωc r1 r2)
        (-(primalMatrix11 r1 r2 * primalSpectralB2 kt2 gt3 nu Fc ωc r2 / r1))
        (-primalMatrix12 kt2 gt3 nu Fc ωc r1 r2)
        (primalMatrix11 r1 r2 * primalSpectralB1 kt2 gt3 nu Fc ωc r1 / r2) := by
  ext u; simp only [primalThetaRaw_def, fourTerm]; ring

/-- Representation of `primalYRaw` as a `fourTerm` profile. -/
theorem primalYRaw_eq_fourTerm (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) :
    primalYRaw kt2 gt3 nu Fc ωc r1 r2 =
      let mu : ℂ := (anisoMu kt2 nu Fc : ℂ)
      let m11 := primalMatrix11 r1 r2
      let m12 := primalMatrix12 kt2 gt3 nu Fc ωc r1 r2
      let b1 := primalSpectralB1 kt2 gt3 nu Fc ωc r1
      let b2 := primalSpectralB2 kt2 gt3 nu Fc ωc r2
      fourTerm r1 r2
        (-(m11 * (mu / (kt2 : ℂ))))
        (m12 * (kt2 : ℂ) * b1 * r1 / (Complex.I * (ωc : ℂ) * mu))
        (m11 * (mu / (kt2 : ℂ)))
        (-(m12 * (kt2 : ℂ) * b2 * r2 / (Complex.I * (ωc : ℂ) * mu))) := by
  ext u; simp only [primalYRaw_def, fourTerm]; ring

/-- Representation of `adjointPsiThetaRaw` as a `fourTerm` profile. -/
theorem adjointPsiThetaRaw_eq_fourTerm (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) :
    adjointPsiThetaRaw kt2 gt3 nu Fc ωc r1 r2 =
      fourTerm (star r1) (star r2)
        (adjointMatrix12 kt2 gt3 nu Fc ωc r1 r2)
        (-(adjointMatrix11 kt2 gt3 nu Fc ωc r1 r2 *
          star (primalSpectralB2 kt2 gt3 nu Fc ωc r2) / star r1))
        (-adjointMatrix12 kt2 gt3 nu Fc ωc r1 r2)
        (adjointMatrix11 kt2 gt3 nu Fc ωc r1 r2 *
          star (primalSpectralB1 kt2 gt3 nu Fc ωc r1) / star r2) := by
  ext u; simp only [adjointPsiThetaRaw_def, fourTerm]; ring

/-- Representation of `adjointPsiYRaw` as a `fourTerm` profile. -/
theorem adjointPsiYRaw_eq_fourTerm (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) :
    adjointPsiYRaw kt2 gt3 nu Fc ωc r1 r2 =
      let mu : ℂ := (anisoMu kt2 nu Fc : ℂ)
      let ma11 := adjointMatrix11 kt2 gt3 nu Fc ωc r1 r2
      let ma12 := adjointMatrix12 kt2 gt3 nu Fc ωc r1 r2
      let ba1 := star (primalSpectralB1 kt2 gt3 nu Fc ωc r1)
      let ba2 := star (primalSpectralB2 kt2 gt3 nu Fc ωc r2)
      fourTerm (star r1) (star r2)
        (-(ma11 * (mu / (kt2 : ℂ))))
        (ma12 * (kt2 : ℂ) * ba1 * star r1 / (-(Complex.I * (ωc : ℂ) * mu)))
        (ma11 * (mu / (kt2 : ℂ)))
        (-(ma12 * (kt2 : ℂ) * ba2 * star r2 / (-(Complex.I * (ωc : ℂ) * mu)))) := by
  ext u; simp only [adjointPsiYRaw_def, fourTerm]; ring

/-- Exact closed-form integral $\int_0^1 \mathrm{fourTerm}(u)\,\mathrm{d}u$. -/
theorem integral_fourTerm {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (c1 s1 c2 s2 : ℂ) :
    ∫ u in (0 : ℝ)..1, fourTerm a b c1 s1 c2 s2 u =
      (c1 * Complex.sinh a + s1 * (Complex.cosh a - 1)) / a +
        (c2 * Complex.sinh b + s2 * (Complex.cosh b - 1)) / b := by
  let F : ℝ → ℂ := fun u ↦
    (c1 * Complex.sinh (a * (u : ℂ)) + s1 * (Complex.cosh (a * (u : ℂ)) - 1)) / a +
      (c2 * Complex.sinh (b * (u : ℂ)) + s2 * (Complex.cosh (b * (u : ℂ)) - 1)) / b
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (fourTerm a b c1 s1 c2 s2 u) u := by
    intro u _
    have h1 := (((hasDerivAt_sinh_lin a u).const_mul c1).fun_add
      (((hasDerivAt_cosh_lin a u).sub_const 1).const_mul s1)).div_const a
    have h2 := (((hasDerivAt_sinh_lin b u).const_mul c2).fun_add
      (((hasDerivAt_cosh_lin b u).sub_const 1).const_mul s2)).div_const b
    convert h1.fun_add h2 using 1
    simp only [fourTerm]; field_simp [ha, hb]; ring
  have hint := (contDiff_fourTerm a b c1 s1 c2 s2).continuous.intervalIntegrable
    (μ := MeasureTheory.volume) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
    Complex.sinh_zero, Complex.cosh_zero]; ring

/-- Exact closed-form moment integral $\int_0^1 u \cdot \mathrm{fourTerm}(u)\,\mathrm{d}u$. -/
theorem integral_mul_fourTerm {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (c1 s1 c2 s2 : ℂ) :
    ∫ u in (0 : ℝ)..1, (u : ℂ) * fourTerm a b c1 s1 c2 s2 u =
      c1 * (Complex.sinh a / a - (Complex.cosh a - 1) / a ^ 2) +
        s1 * (Complex.cosh a / a - Complex.sinh a / a ^ 2) +
        c2 * (Complex.sinh b / b - (Complex.cosh b - 1) / b ^ 2) +
        s2 * (Complex.cosh b / b - Complex.sinh b / b ^ 2) := by
  let F : ℝ → ℂ := fun u ↦
    c1 * ((u : ℂ) * Complex.sinh (a * (u : ℂ)) / a - (Complex.cosh (a * (u : ℂ)) - 1) / a ^ 2) +
      s1 * ((u : ℂ) * Complex.cosh (a * (u : ℂ)) / a - Complex.sinh (a * (u : ℂ)) / a ^ 2) +
      c2 * ((u : ℂ) * Complex.sinh (b * (u : ℂ)) / b - (Complex.cosh (b * (u : ℂ)) - 1) / b ^ 2) +
      s2 * ((u : ℂ) * Complex.cosh (b * (u : ℂ)) / b - Complex.sinh (b * (u : ℂ)) / b ^ 2)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((u : ℂ) * fourTerm a b c1 s1 c2 s2 u) u := by
    intro u _
    have hu : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
    have hca := hasDerivAt_cosh_lin a u; have hsa := hasDerivAt_sinh_lin a u
    have hcb := hasDerivAt_cosh_lin b u; have hsb := hasDerivAt_sinh_lin b u
    have t1 := (((hu.mul hsa).div_const a).sub ((hca.sub_const 1).div_const (a ^ 2))).const_mul c1
    have t2 := (((hu.mul hca).div_const a).sub (hsa.div_const (a ^ 2))).const_mul s1
    have t3 := (((hu.mul hsb).div_const b).sub ((hcb.sub_const 1).div_const (b ^ 2))).const_mul c2
    have t4 := (((hu.mul hcb).div_const b).sub (hsb.div_const (b ^ 2))).const_mul s2
    convert (((t1.fun_add t2).fun_add t3).fun_add t4) using 1
    simp only [fourTerm]; field_simp [ha, hb]; ring
  have hint := (Complex.ofRealCLM.continuous.mul
    (contDiff_fourTerm a b c1 s1 c2 s2).continuous).intervalIntegrable
    (μ := MeasureTheory.volume) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, Complex.ofReal_one, Complex.ofReal_zero, one_mul, mul_one, mul_zero,
    Complex.sinh_zero, Complex.cosh_zero]; ring

/-- Closed-form bilinear integral value of two `fourTerm` profiles with non-resonant exponents
$a^2 \neq b^2$ on $[0, 1]$. -/
noncomputable def fourTermQuadVal (a b c1 s1 c2 s2 d1 t1 d2 t2 : ℂ) : ℂ :=
  let cha := Complex.cosh a; let sha := Complex.sinh a
  let chb := Complex.cosh b; let shb := Complex.sinh b
  let Ia := c1 * d1 * (1 + sha * cha / a) / 2 + s1 * t1 * (sha * cha / a - 1) / 2 +
    (c1 * t1 + s1 * d1) * (sha ^ 2 / (2 * a))
  let Ib := c2 * d2 * (1 + shb * chb / b) / 2 + s2 * t2 * (shb * chb / b - 1) / 2 +
    (c2 * t2 + s2 * d2) * (shb ^ 2 / (2 * b))
  let Icc := (a * sha * chb - b * cha * shb) / (a ^ 2 - b ^ 2)
  let Iss := (a * cha * shb - b * sha * chb) / (a ^ 2 - b ^ 2)
  let Ics := (a * sha * shb - b * cha * chb + b) / (a ^ 2 - b ^ 2)
  let Isc := (a * cha * chb - b * sha * shb - a) / (a ^ 2 - b ^ 2)
  Ia + Ib + ((c1 * d2 + d1 * c2) * Icc + (s1 * t2 + t1 * s2) * Iss +
    (c1 * t2 + d1 * s2) * Ics + (s1 * d2 + t1 * c2) * Isc)

theorem fourTermQuadVal_def (a b c1 s1 c2 s2 d1 t1 d2 t2 : ℂ) :
    fourTermQuadVal a b c1 s1 c2 s2 d1 t1 d2 t2 =
      let cha := Complex.cosh a; let sha := Complex.sinh a
      let chb := Complex.cosh b; let shb := Complex.sinh b
      let Ia := c1 * d1 * (1 + sha * cha / a) / 2 + s1 * t1 * (sha * cha / a - 1) / 2 +
        (c1 * t1 + s1 * d1) * (sha ^ 2 / (2 * a))
      let Ib := c2 * d2 * (1 + shb * chb / b) / 2 + s2 * t2 * (shb * chb / b - 1) / 2 +
        (c2 * t2 + s2 * d2) * (shb ^ 2 / (2 * b))
      let Icc := (a * sha * chb - b * cha * shb) / (a ^ 2 - b ^ 2)
      let Iss := (a * cha * shb - b * sha * chb) / (a ^ 2 - b ^ 2)
      let Ics := (a * sha * shb - b * cha * chb + b) / (a ^ 2 - b ^ 2)
      let Isc := (a * cha * chb - b * sha * shb - a) / (a ^ 2 - b ^ 2)
      Ia + Ib + ((c1 * d2 + d1 * c2) * Icc + (s1 * t2 + t1 * s2) * Iss +
        (c1 * t2 + d1 * s2) * Ics + (s1 * d2 + t1 * c2) * Isc) := by rfl

/-- Exact closed-form integral of the product of two `fourTerm` profiles on $[0, 1]$. -/
theorem integral_fourTerm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 ≠ b ^ 2)
    (c1 s1 c2 s2 d1 t1 d2 t2 : ℂ) :
    ∫ u in (0 : ℝ)..1, fourTerm a b c1 s1 c2 s2 u * fourTerm a b d1 t1 d2 t2 u =
      fourTermQuadVal a b c1 s1 c2 s2 d1 t1 d2 t2 := by
  have hd : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr hab
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  let F : ℝ → ℂ := fun u ↦
    let ca := Complex.cosh (a * (u : ℂ)); let sa := Complex.sinh (a * (u : ℂ))
    let cb := Complex.cosh (b * (u : ℂ)); let sb := Complex.sinh (b * (u : ℂ))
    (c1 * d1 * ((u : ℂ) + sa * ca / a) / 2 + s1 * t1 * (sa * ca / a - (u : ℂ)) / 2 +
        (c1 * t1 + s1 * d1) * (sa ^ 2 / (2 * a))) +
      (c2 * d2 * ((u : ℂ) + sb * cb / b) / 2 + s2 * t2 * (sb * cb / b - (u : ℂ)) / 2 +
        (c2 * t2 + s2 * d2) * (sb ^ 2 / (2 * b))) +
      ((c1 * d2 + d1 * c2) * ((a * sa * cb - b * ca * sb) / (a ^ 2 - b ^ 2)) +
        (s1 * t2 + t1 * s2) * ((a * ca * sb - b * sa * cb) / (a ^ 2 - b ^ 2)) +
        (c1 * t2 + d1 * s2) * ((a * sa * sb - b * ca * cb + b) / (a ^ 2 - b ^ 2)) +
        (s1 * d2 + t1 * c2) * ((a * ca * cb - b * sa * sb - a) / (a ^ 2 - b ^ 2)))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (fourTerm a b c1 s1 c2 s2 u * fourTerm a b d1 t1 d2 t2 u) u := by
    intro u _
    have hu : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
    have hca := hasDerivAt_cosh_lin a u; have hsa := hasDerivAt_sinh_lin a u
    have hcb := hasDerivAt_cosh_lin b u; have hsb := hasDerivAt_sinh_lin b u
    have hsa_ca := (hsa.mul hca).div_const a; have hsb_cb := (hsb.mul hcb).div_const b
    have hsa2 := (hsa.pow 2).div_const (2 * a); have hsb2 := (hsb.pow 2).div_const (2 * b)
    have h1 := ((((hu.fun_add hsa_ca).const_mul (c1 * d1)).div_const 2).fun_add
      (((hsa_ca.sub hu).const_mul (s1 * t1)).div_const 2)).fun_add
      (hsa2.const_mul (c1 * t1 + s1 * d1))
    have h2' := ((((hu.fun_add hsb_cb).const_mul (c2 * d2)).div_const 2).fun_add
      (((hsb_cb.sub hu).const_mul (s2 * t2)).div_const 2)).fun_add
      (hsb2.const_mul (c2 * t2 + s2 * d2))
    have hcc := (((hsa.const_mul a).mul hcb).sub ((hca.const_mul b).mul hsb)).div_const
      (a ^ 2 - b ^ 2) |>.const_mul (c1 * d2 + d1 * c2)
    have hss := (((hca.const_mul a).mul hsb).sub ((hsa.const_mul b).mul hcb)).div_const
      (a ^ 2 - b ^ 2) |>.const_mul (s1 * t2 + t1 * s2)
    have hcs := ((((hsa.const_mul a).mul hsb).sub ((hca.const_mul b).mul hcb)).add_const b
      |>.div_const (a ^ 2 - b ^ 2)).const_mul (c1 * t2 + d1 * s2)
    have hsc := ((((hca.const_mul a).mul hcb).sub ((hsa.const_mul b).mul hsb)).sub_const a
      |>.div_const (a ^ 2 - b ^ 2)).const_mul (s1 * d2 + t1 * c2)
    convert (h1.fun_add h2').fun_add (((hcc.fun_add hss).fun_add hcs).fun_add hsc) using 1
    simp only [fourTerm, Nat.cast_ofNat]
    set ca := Complex.cosh (a * (u : ℂ)); set sa := Complex.sinh (a * (u : ℂ))
    set cb := Complex.cosh (b * (u : ℂ)); set sb := Complex.sinh (b * (u : ℂ))
    have hca2 : ca ^ 2 = 1 + sa ^ 2 := by
      linear_combination Complex.cosh_sq_sub_sinh_sq (a * (u : ℂ))
    have hcb2 : cb ^ 2 = 1 + sb ^ 2 := by
      linear_combination Complex.cosh_sq_sub_sinh_sq (b * (u : ℂ))
    field_simp [ha, hb, hd, h2]
    linear_combination
      (c1 * d1 - s1 * t1) * (a ^ 2 - b ^ 2) * hca2 +
      (c2 * d2 - s2 * t2) * (a ^ 2 - b ^ 2) * hcb2
  have hint := ((contDiff_fourTerm a b c1 s1 c2 s2).continuous.mul
    (contDiff_fourTerm a b d1 t1 d2 t2).continuous).intervalIntegrable
    (μ := MeasureTheory.volume) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, fourTermQuadVal, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
    Complex.sinh_zero, Complex.cosh_zero]; ring

/-! ### Section 2: Slit-Plane Continuity, Vieta Identities, and Eigenmode Normalization -/

/-- Continuity of `rhpSqrt` on the slit plane
$\{z \in \mathbb{C} \mid 0 < \|z\| + \mathrm{Re}\,z\}$. -/
theorem continuousOn_rhpSqrt : ContinuousOn rhpSqrt {z : ℂ | 0 < ‖z‖ + z.re} := by
  rw [funext rhpSqrt_def]
  have hu : ContinuousOn (fun z : ℂ ↦ Real.sqrt ((‖z‖ + z.re) / 2))
      {z : ℂ | 0 < ‖z‖ + z.re} :=
    Real.continuous_sqrt.comp_continuousOn
      (((continuous_norm.add Complex.continuous_re).div_const 2).continuousOn)
  have h2u_ne : ∀ z ∈ {z : ℂ | 0 < ‖z‖ + z.re},
      2 * Real.sqrt ((‖z‖ + z.re) / 2) ≠ 0 := fun z hz ↦
    mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (by rw [Set.mem_ofPred_eq] at hz; linarith)).ne'
  have him : ContinuousOn
      (fun z : ℂ ↦ z.im / (2 * Real.sqrt ((‖z‖ + z.re) / 2)))
      {z : ℂ | 0 < ‖z‖ + z.re} :=
    Complex.continuous_im.continuousOn.div (continuousOn_const.mul hu) h2u_ne
  exact (Complex.continuous_ofReal.comp_continuousOn hu).add
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn him))

/-- Exact Vieta sum and product identities for `hopfRootR1` and `hopfRootR2` at $\kappa = 20$,
$\tilde{\gamma}_3 = 1/20$. -/
theorem hopfRoot_sum_and_prod {Fc ωc : ℝ}
    (hd : 0 < ‖(((Fc ^ 2 : ℝ) : ℂ) - 4 * Complex.I * (ωc : ℂ))‖ +
      (((Fc ^ 2 : ℝ) : ℂ) - 4 * Complex.I * (ωc : ℂ)).re)
    (hz1 : 0 < ‖(hopfSpectralSum Fc ωc + sqrtDisc Fc ωc) / 2‖ +
      ((hopfSpectralSum Fc ωc + sqrtDisc Fc ωc) / 2).re)
    (hz2 : 0 < ‖(hopfSpectralSum Fc ωc - sqrtDisc Fc ωc) / 2‖ +
      ((hopfSpectralSum Fc ωc - sqrtDisc Fc ωc) / 2).re) :
    let nu := 1 - Fc / 20
    (hopfRootR1 Fc ωc) ^ 2 + (hopfRootR2 Fc ωc) ^ 2 =
      (((20 : ℝ) : ℂ) * primalSpectralZ 20 (1 / 20) nu Fc ωc -
        ((anisoMu 20 nu Fc ^ 2 : ℝ) : ℂ) + Complex.I * (ωc : ℂ)) / ((20 : ℝ) : ℂ) ∧
    (hopfRootR1 Fc ωc) ^ 2 * (hopfRootR2 Fc ωc) ^ 2 =
      Complex.I * (ωc : ℂ) * primalSpectralZ 20 (1 / 20) nu Fc ωc / ((20 : ℝ) : ℂ) := by
  intro nu
  have hmu : anisoMu 20 nu Fc = 20 := by rw [anisoMu_def]; simp only [nu]; ring
  have hsd_sq : (sqrtDisc Fc ωc) ^ 2 = ((Fc ^ 2 : ℝ) : ℂ) - 4 * Complex.I * (ωc : ℂ) := by
    rw [sqrtDisc_def]; exact rhpSqrt_sq hd
  have hr1_sq : (hopfRootR1 Fc ωc) ^ 2 = (hopfSpectralSum Fc ωc + sqrtDisc Fc ωc) / 2 := by
    rw [hopfRootR1_def]; exact rhpSqrt_sq hz1
  have hr2_sq : (hopfRootR2 Fc ωc) ^ 2 = (hopfSpectralSum Fc ωc - sqrtDisc Fc ωc) / 2 := by
    rw [hopfRootR2_def]; exact rhpSqrt_sq hz2
  have hZ : primalSpectralZ 20 (1 / 20) nu Fc ωc =
      ((20 - Fc : ℝ) : ℂ) + Complex.I * ((ωc / 20 : ℝ) : ℂ) := by
    rw [primalSpectralZ_def, hmu]; simp only [nu]; push_cast; ring
  refine ⟨by rw [hr1_sq, hr2_sq, hmu, hZ, hopfSpectralSum_def]; push_cast; ring, ?_⟩
  rw [hr1_sq, hr2_sq, hZ]
  calc ((hopfSpectralSum Fc ωc + sqrtDisc Fc ωc) / 2) *
        ((hopfSpectralSum Fc ωc - sqrtDisc Fc ωc) / 2)
    _ = ((hopfSpectralSum Fc ωc) ^ 2 - (sqrtDisc Fc ωc) ^ 2) / 4 := by ring
    _ = Complex.I * (ωc : ℂ) * (((20 - Fc : ℝ) : ℂ) + Complex.I * ((ωc / 20 : ℝ) : ℂ)) /
          ((20 : ℝ) : ℂ) := by
        rw [hsd_sq, hopfSpectralSum_def]; push_cast; ring

/-- Dividing a global critical primal eigenmode by any complex constant preserves
`IsGlobalPrimalEigenmode`. -/
theorem isGlobalPrimalEigenmode_div_const {kt1 kt2 gt1 gt3 nu Fc ωc : ℝ}
    {Yraw Θraw : ℝ → ℂ} (hgt3 : gt3 ≠ 0) (c : ℂ)
    (h : IsGlobalPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Yraw Θraw) :
    IsGlobalPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc
      (fun u ↦ Yraw u / c) (fun u ↦ Θraw u / c) := by
  rw [isGlobalPrimalEigenmode_iff hgt3] at h ⊢
  rcases h with ⟨hY, hΘ, hY0, hΘ0, hbcY1, hdΘ1, hode⟩
  have hd1 (f : ℝ → ℂ) : deriv (fun u ↦ f u / c) = fun u ↦ deriv f u / c :=
    funext fun _ ↦ deriv_div_const c
  have hd2 (f : ℝ → ℂ) (u : ℝ) :
      iteratedDeriv 2 (fun x ↦ f x / c) u = iteratedDeriv 2 f u / c := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_div_const,
    ← iteratedDeriv_one, ← iteratedDeriv_succ']
  refine ⟨hY.div_const c, hΘ.div_const c, by simp [hY0], by simp [hΘ0], ?_, ?_, fun u ↦ ?_⟩
  · rw [deriv_div_const, ← mul_div_assoc, ← sub_div, hbcY1, zero_div]
  · rw [deriv_div_const, hdΘ1, zero_div]
  · obtain ⟨ho1, ho2⟩ := hode u
    rw [hd2 Yraw u, hd2 Θraw u, deriv_div_const, deriv_div_const]
    exact ⟨by linear_combination ho1 / c, by linear_combination ho2 / c⟩

/-! ### Section 3: Point-Enclosure Algebra for Mode Evaluations and $\mathcal{N}$ -/

noncomputable section

private def cLit (a b : ℝ) : ℂ := (a : ℂ) + Complex.I * (b : ℂ)

@[simp] private theorem cLit_re (a b : ℝ) : (cLit a b).re = a := by simp [cLit]
@[simp] private theorem cLit_im (a b : ℝ) : (cLit a b).im = b := by simp [cLit]
@[simp] private theorem normSq_cLit (a b : ℝ) : Complex.normSq (cLit a b) = a ^ 2 + b ^ 2 := by
  rw [Complex.normSq_apply]; simp; ring
@[simp] private theorem cLit_add (a b c d : ℝ) :
    cLit a b + cLit c d = cLit (a + c) (b + d) := by simp only [cLit]; push_cast; ring
@[simp] private theorem cLit_sub (a b c d : ℝ) :
    cLit a b - cLit c d = cLit (a - c) (b - d) := by simp only [cLit]; push_cast; ring
@[simp] private theorem cLit_neg (a b : ℝ) : -cLit a b = cLit (-a) (-b) := by
  simp only [cLit]; push_cast; ring
@[simp] private theorem cLit_star (a b : ℝ) : star (cLit a b) = cLit a (-b) := by
  simp only [cLit, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring
@[simp] private theorem cLit_mul (a b c d : ℝ) :
    cLit a b * cLit c d = cLit (a * c - b * d) (a * d + b * c) := by
  simp only [cLit]; push_cast; linear_combination ((b : ℂ) * (d : ℂ)) * Complex.I_sq
@[simp] private theorem cLit_inv (a b : ℝ) :
    (cLit a b)⁻¹ = cLit (a / (a ^ 2 + b ^ 2)) (-b / (a ^ 2 + b ^ 2)) := by
  rw [Complex.inv_def, normSq_cLit, ← Complex.star_def, cLit_star]
  simp only [cLit]; push_cast; ring

private theorem two_mul_cLit (a b : ℝ) : 2 * cLit a b = cLit (2 * a) (2 * b) := by
  simp only [cLit]; push_cast; ring
private theorem cLit_div_two (a b : ℝ) : cLit a b / 2 = cLit (a / 2) (b / 2) := by
  simp only [cLit]; push_cast; ring

private theorem norm_cLit_le (a b : ℝ) : ‖cLit a b‖ ≤ |a| + |b| := by
  simpa [cLit_re, cLit_im] using Complex.norm_le_abs_re_add_abs_im (cLit a b)

private theorem norm_ge_of_sq_le_normSq {z : ℂ} {L : ℝ} (hsq : L ^ 2 ≤ Complex.normSq z) :
    L ≤ ‖z‖ := by rw [Complex.normSq_eq_norm_sq] at hsq; nlinarith [norm_nonneg z]

private theorem norm_le_of_normSq_le_sq {z : ℂ} {u : ℝ} (hu : 0 ≤ u)
    (hsq : Complex.normSq z ≤ u ^ 2) : ‖z‖ ≤ u := by
  rw [Complex.normSq_eq_norm_sq] at hsq; nlinarith [norm_nonneg z]

private theorem norm_inv_sub_inv_le {y vy : ℂ} {ey L : ℝ}
    (hy : ‖y - vy‖ ≤ ey) (hL_sq : L ^ 2 ≤ Complex.normSq vy) (hL_gt : ey < L) :
    ‖y⁻¹ - vy⁻¹‖ ≤ ey / (L * (L - ey)) := by
  have hey0 : 0 ≤ ey := (norm_nonneg _).trans hy
  have hvy_norm : L ≤ ‖vy‖ := norm_ge_of_sq_le_normSq hL_sq
  have hvy_ne : vy ≠ 0 := by intro h0; rw [h0, norm_zero] at hvy_norm; linarith
  have hy_norm : L - ey ≤ ‖y‖ := by
    have htri := norm_sub_le y (y - vy)
    rw [show y - (y - vy) = vy by ring] at htri; linarith
  have hy_ne : y ≠ 0 := by intro h0; rw [h0, norm_zero] at hy_norm; linarith
  have hdiff : y⁻¹ - vy⁻¹ = (vy - y) / (y * vy) := by field_simp [hy_ne, hvy_ne]
  rw [hdiff, norm_div, norm_mul, norm_sub_rev]
  exact div_le_div₀ hey0 hy (mul_pos (by linarith) (by linarith)) (by nlinarith)

private theorem pt_of_re_im {z : ℂ} {a b e : ℝ} (h : |z.re - a| + |z.im - b| ≤ e) :
    ‖z - cLit a b‖ ≤ e := by
  refine (Complex.norm_le_abs_re_add_abs_im (z - cLit a b)).trans ?_
  simpa [cLit] using h

private theorem pt_add_round {x y : ℂ} {a b c d ex ey : ℝ}
    (hx : ‖x - cLit a b‖ ≤ ex) (hy : ‖y - cLit c d‖ ≤ ey) (na nb en : ℝ)
    (hb : ex + ey + (|a + c - na| + |b + d - nb|) ≤ en := by norm_num) :
    ‖x + y - cLit na nb‖ ≤ en := by
  have hvn : ‖cLit a b + cLit c d - cLit na nb‖ ≤ |a + c - na| + |b + d - nb| := by
    rw [cLit_add, cLit_sub]; exact norm_cLit_le _ _
  rw [show x + y - cLit na nb =
      (x - cLit a b) + (y - cLit c d) + (cLit a b + cLit c d - cLit na nb) by ring]
  exact (norm_add_le _ _).trans (by linarith [norm_add_le (x - cLit a b) (y - cLit c d)])

private theorem pt_sub_round {x y : ℂ} {a b c d ex ey : ℝ}
    (hx : ‖x - cLit a b‖ ≤ ex) (hy : ‖y - cLit c d‖ ≤ ey) (na nb en : ℝ)
    (hb : ex + ey + (|a - c - na| + |b - d - nb|) ≤ en := by norm_num) :
    ‖x - y - cLit na nb‖ ≤ en := by
  have hvn : ‖cLit a b - cLit c d - cLit na nb‖ ≤ |a - c - na| + |b - d - nb| := by
    rw [cLit_sub, cLit_sub]; exact norm_cLit_le _ _
  rw [show x - y - cLit na nb =
      (x - cLit a b) - (y - cLit c d) + (cLit a b - cLit c d - cLit na nb) by ring]
  exact (norm_add_le _ _).trans (by linarith [norm_sub_le (x - cLit a b) (y - cLit c d)])

private theorem pt_neg_round {x : ℂ} {a b ex : ℝ}
    (hx : ‖x - cLit a b‖ ≤ ex) (na nb : ℝ)
    (ha : -a = na := by norm_num) (hb : -b = nb := by norm_num) :
    ‖-x - cLit na nb‖ ≤ ex := by
  have hvn : -cLit a b = cLit na nb := by rw [cLit_neg, ha, hb]
  rw [← hvn, show -x - -cLit a b = -(x - cLit a b) by ring, norm_neg]; exact hx

private theorem pt_star_round {x : ℂ} {a b ex : ℝ}
    (hx : ‖x - cLit a b‖ ≤ ex) (na nb : ℝ)
    (ha : a = na := by norm_num) (hb : -b = nb := by norm_num) :
    ‖star x - cLit na nb‖ ≤ ex := by
  have hvn : star (cLit a b) = cLit na nb := by rw [cLit_star, ha, hb]
  rw [← hvn, show star x - star (cLit a b) = star (x - cLit a b) by rw [star_sub], norm_star]
  exact hx

private theorem pt_two_mul {x : ℂ} {a b ex : ℝ}
    (hx : ‖x - cLit a b‖ ≤ ex) (na nb en : ℝ)
    (hb : 2 * ex + (|2 * a - na| + |2 * b - nb|) ≤ en := by norm_num) :
    ‖2 * x - cLit na nb‖ ≤ en := by
  have hvn : ‖2 * cLit a b - cLit na nb‖ ≤ |2 * a - na| + |2 * b - nb| := by
    rw [two_mul_cLit, cLit_sub]; exact norm_cLit_le _ _
  rw [show 2 * x - cLit na nb =
      (x - cLit a b) + (x - cLit a b) + (2 * cLit a b - cLit na nb) by ring]
  exact (norm_add_le _ _).trans (by linarith [norm_add_le (x - cLit a b) (x - cLit a b)])

private theorem pt_half_round {x : ℂ} {a b ex : ℝ}
    (hx : ‖x - cLit a b‖ ≤ ex) (na nb en : ℝ)
    (hb : ex / 2 + (|a / 2 - na| + |b / 2 - nb|) ≤ en := by norm_num) :
    ‖x / 2 - cLit na nb‖ ≤ en := by
  have hvn : ‖cLit a b / 2 - cLit na nb‖ ≤ |a / 2 - na| + |b / 2 - nb| := by
    rw [cLit_div_two, cLit_sub]; exact norm_cLit_le _ _
  rw [show x / 2 - cLit na nb = (x - cLit a b) / 2 + (cLit a b / 2 - cLit na nb) by ring]
  have hhalf : ‖(x - cLit a b) / 2‖ ≤ ex / 2 := by
    rw [norm_div, Complex.norm_ofNat]; exact div_le_div_of_nonneg_right hx zero_le_two
  exact (norm_add_le _ _).trans (by linarith)

private theorem pt_div20_round {x : ℂ} {a b ex : ℝ}
    (hx : ‖x - cLit a b‖ ≤ ex) (na nb en : ℝ)
    (hb : ex / 20 + (|a / 20 - na| + |b / 20 - nb|) ≤ en := by norm_num) :
    ‖((1 / 20 : ℝ) : ℂ) * x - cLit na nb‖ ≤ en := by
  have hc20 : ((1 / 20 : ℝ) : ℂ) * cLit a b = cLit (a / 20) (b / 20) := by
    simp only [cLit]; push_cast; ring
  have hvn : ‖((1 / 20 : ℝ) : ℂ) * cLit a b - cLit na nb‖ ≤
      |a / 20 - na| + |b / 20 - nb| := by
    rw [hc20, cLit_sub]; exact norm_cLit_le _ _
  rw [show ((1 / 20 : ℝ) : ℂ) * x - cLit na nb =
      ((1 / 20 : ℝ) : ℂ) * (x - cLit a b) + (((1 / 20 : ℝ) : ℂ) * cLit a b - cLit na nb) by
    ring]
  have hm : ‖((1 / 20 : ℝ) : ℂ) * (x - cLit a b)‖ ≤ ex / 20 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20)]
    linarith
  exact (norm_add_le _ _).trans (by linarith)

private theorem pt_mul_round {x y : ℂ} {a b c d ex ey : ℝ}
    (hx : ‖x - cLit a b‖ ≤ ex) (hy : ‖y - cLit c d‖ ≤ ey)
    (na nb ux uy en : ℝ)
    (hb : 0 ≤ ux ∧ 0 ≤ uy ∧ a ^ 2 + b ^ 2 ≤ ux ^ 2 ∧ c ^ 2 + d ^ 2 ≤ uy ^ 2 ∧
      ux * ey + ex * uy + ex * ey +
        (|a * c - b * d - na| + |a * d + b * c - nb|) ≤ en := by norm_num) :
    ‖x * y - cLit na nb‖ ≤ en := by
  rcases hb with ⟨hux0, huy0, hux, huy, hb⟩
  have hvx : ‖cLit a b‖ ≤ ux := norm_le_of_normSq_le_sq hux0 (by rwa [normSq_cLit])
  have hvy : ‖cLit c d‖ ≤ uy := norm_le_of_normSq_le_sq huy0 (by rwa [normSq_cLit])
  have hvn : ‖cLit a b * cLit c d - cLit na nb‖ ≤
      |a * c - b * d - na| + |a * d + b * c - nb| := by
    rw [cLit_mul, cLit_sub]; exact norm_cLit_le _ _
  rw [show x * y - cLit na nb =
      cLit a b * (y - cLit c d) + (x - cLit a b) * cLit c d +
        (x - cLit a b) * (y - cLit c d) + (cLit a b * cLit c d - cLit na nb) by ring]
  have t1 : ‖cLit a b * (y - cLit c d)‖ ≤ ux * ey := by
    rw [norm_mul]; exact mul_le_mul hvx hy (norm_nonneg _) hux0
  have t2 : ‖(x - cLit a b) * cLit c d‖ ≤ ex * uy := by
    rw [norm_mul]; exact mul_le_mul hx hvy (norm_nonneg _) ((norm_nonneg _).trans hx)
  have t3 : ‖(x - cLit a b) * (y - cLit c d)‖ ≤ ex * ey := by
    rw [norm_mul]; exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  have h123 : ‖cLit a b * (y - cLit c d) + (x - cLit a b) * cLit c d +
      (x - cLit a b) * (y - cLit c d)‖ ≤ ux * ey + ex * uy + ex * ey :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)
  exact (norm_add_le _ _).trans (by linarith)

private theorem pt_mul2_add {a' b' c' d' : ℂ} {a1 b1 a2 b2 c1 d1 c2 d2 ea eb ec ed : ℝ}
    (ha : ‖a' - cLit a1 b1‖ ≤ ea) (hb : ‖b' - cLit a2 b2‖ ≤ eb)
    (hc : ‖c' - cLit c1 d1‖ ≤ ec) (hd : ‖d' - cLit c2 d2‖ ≤ ed)
    (na nb ua ub uc ud en : ℝ)
    (h : 0 ≤ ua ∧ 0 ≤ ub ∧ 0 ≤ uc ∧ 0 ≤ ud ∧
      a1 ^ 2 + b1 ^ 2 ≤ ua ^ 2 ∧ a2 ^ 2 + b2 ^ 2 ≤ ub ^ 2 ∧
      c1 ^ 2 + d1 ^ 2 ≤ uc ^ 2 ∧ c2 ^ 2 + d2 ^ 2 ≤ ud ^ 2 ∧
      ua * eb + ea * ub + ea * eb + (uc * ed + ec * ud + ec * ed) +
        (|a1 * a2 - b1 * b2 + (c1 * c2 - d1 * d2) - na| +
         |a1 * b2 + b1 * a2 + (c1 * d2 + d1 * c2) - nb|) ≤ en := by norm_num) :
    ‖(a' * b' + c' * d') - cLit na nb‖ ≤ en := by
  rcases h with ⟨hua0, hub0, huc0, hud0, hua, hub, huc, hud, h⟩
  have h1 := pt_mul_round ha hb (a1 * a2 - b1 * b2) (a1 * b2 + b1 * a2)
    ua ub (ua * eb + ea * ub + ea * eb) ⟨hua0, hub0, hua, hub, by simp⟩
  have h2 := pt_mul_round hc hd (c1 * c2 - d1 * d2) (c1 * d2 + d1 * c2)
    uc ud (uc * ed + ec * ud + ec * ed) ⟨huc0, hud0, huc, hud, by simp⟩
  exact pt_add_round h1 h2 na nb en h

private theorem pt_mul2_sub {a' b' c' d' : ℂ} {a1 b1 a2 b2 c1 d1 c2 d2 ea eb ec ed : ℝ}
    (ha : ‖a' - cLit a1 b1‖ ≤ ea) (hb : ‖b' - cLit a2 b2‖ ≤ eb)
    (hc : ‖c' - cLit c1 d1‖ ≤ ec) (hd : ‖d' - cLit c2 d2‖ ≤ ed)
    (na nb ua ub uc ud en : ℝ)
    (h : 0 ≤ ua ∧ 0 ≤ ub ∧ 0 ≤ uc ∧ 0 ≤ ud ∧
      a1 ^ 2 + b1 ^ 2 ≤ ua ^ 2 ∧ a2 ^ 2 + b2 ^ 2 ≤ ub ^ 2 ∧
      c1 ^ 2 + d1 ^ 2 ≤ uc ^ 2 ∧ c2 ^ 2 + d2 ^ 2 ≤ ud ^ 2 ∧
      ua * eb + ea * ub + ea * eb + (uc * ed + ec * ud + ec * ed) +
        (|a1 * a2 - b1 * b2 - (c1 * c2 - d1 * d2) - na| +
         |a1 * b2 + b1 * a2 - (c1 * d2 + d1 * c2) - nb|) ≤ en := by norm_num) :
    ‖(a' * b' - c' * d') - cLit na nb‖ ≤ en := by
  rcases h with ⟨hua0, hub0, huc0, hud0, hua, hub, huc, hud, h⟩
  have h1 := pt_mul_round ha hb (a1 * a2 - b1 * b2) (a1 * b2 + b1 * a2)
    ua ub (ua * eb + ea * ub + ea * eb) ⟨hua0, hub0, hua, hub, by simp⟩
  have h2 := pt_mul_round hc hd (c1 * c2 - d1 * d2) (c1 * d2 + d1 * c2)
    uc ud (uc * ed + ec * ud + ec * ed) ⟨huc0, hud0, huc, hud, by simp⟩
  exact pt_sub_round h1 h2 na nb en h

private theorem pt_div_round {x y : ℂ} {a b c d ex ey : ℝ}
    (hx : ‖x - cLit a b‖ ≤ ex) (hy : ‖y - cLit c d‖ ≤ ey)
    (na nb L ux uyi ei en : ℝ)
    (h : 0 ≤ ux ∧ 0 < L ∧ 1 ≤ uyi * L ∧ L ^ 2 ≤ c ^ 2 + d ^ 2 ∧
      ey < L ∧ ey / (L * (L - ey)) ≤ ei ∧ a ^ 2 + b ^ 2 ≤ ux ^ 2 ∧
      ux * ei + ex * uyi + ex * ei +
        (|a * (c / (c ^ 2 + d ^ 2)) - b * (-d / (c ^ 2 + d ^ 2)) - na| +
         |a * (-d / (c ^ 2 + d ^ 2)) + b * (c / (c ^ 2 + d ^ 2)) - nb|) ≤ en := by norm_num) :
    ‖x / y - cLit na nb‖ ≤ en := by
  rcases h with ⟨hux0, hL0, huyi, hL_sq, hL_gt, hi, hux, hb⟩
  have huyi0 : 0 ≤ uyi := by nlinarith
  have hvy_norm : L ≤ ‖cLit c d‖ := norm_ge_of_sq_le_normSq (by rwa [normSq_cLit])
  have hvy_inv_sq : (c / (c ^ 2 + d ^ 2)) ^ 2 + (-d / (c ^ 2 + d ^ 2)) ^ 2 ≤ uyi ^ 2 := by
    have hns : Complex.normSq (cLit c d)⁻¹ ≤ uyi ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, norm_inv]
      have h1 : ‖cLit c d‖⁻¹ ≤ uyi := by
        have hdiv : ‖cLit c d‖⁻¹ ≤ L⁻¹ := inv_anti₀ hL0 hvy_norm
        have hL_inv : L⁻¹ ≤ uyi := (inv_le_iff_one_le_mul₀' hL0).mpr (by linarith)
        exact hdiv.trans hL_inv
      nlinarith [inv_nonneg.mpr (norm_nonneg (cLit c d))]
    rwa [cLit_inv, normSq_cLit] at hns
  have hy_inv : ‖y⁻¹ - cLit (c / (c ^ 2 + d ^ 2)) (-d / (c ^ 2 + d ^ 2))‖ ≤ ei := by
    rw [← cLit_inv]
    exact (norm_inv_sub_inv_le hy (by rwa [normSq_cLit]) hL_gt).trans hi
  rw [div_eq_mul_inv]
  exact pt_mul_round hx hy_inv na nb ux uyi en ⟨hux0, huyi0, hux, hvy_inv_sq, hb⟩

private theorem norm_sub_of_pt {x : ℂ} {a b ex : ℝ} (hx : ‖x - cLit a b‖ ≤ ex)
    (ta tb B : ℝ) (hb : ex + (|a - ta| + |b - tb|) ≤ B := by norm_num) :
    ‖x - ((ta : ℂ) + Complex.I * (tb : ℂ))‖ ≤ B := by
  have hvn : ‖cLit a b - cLit ta tb‖ ≤ |a - ta| + |b - tb| := by
    rw [cLit_sub]; exact norm_cLit_le _ _
  rw [show x - ((ta : ℂ) + Complex.I * (tb : ℂ)) = (x - cLit a b) + (cLit a b - cLit ta tb) by
    simp only [cLit]; ring]
  exact (norm_add_le _ _).trans (by linarith)

private theorem ne_zero_of_norm_sub_le {z : ℂ} {a b B : ℝ}
    (hz : ‖z - ((a : ℂ) + Complex.I * (b : ℂ))‖ ≤ B) (hgt : B < |a|) : z ≠ 0 := by
  intro h0
  rw [h0, zero_sub, norm_neg] at hz
  have hre : |a| ≤ ‖(a : ℂ) + Complex.I * (b : ℂ)‖ := by
    simpa [cLit] using Complex.abs_re_le_norm (cLit a b)
  linarith

private theorem point_modes {r1 r2 ch1 sh1 ch2 sh2 Zm20 Iwc : ℂ}
    (hp_r1 : ‖r1 - cLit (4215517 / 5000000) (-691831 / 10000000)‖ ≤ (11 / 50000000))
    (hp_r2 : ‖r2 - cLit (4062499 / 5000000) (21972239 / 5000000)‖ ≤ (1 / 5000000))
    (hp_ch1 : ‖ch1 - cLit (6868379 / 5000000) (-654363 / 10000000)‖ ≤ (23 / 100000000))
    (hp_sh1 : ‖sh1 - cLit (377733 / 400000) (-95187 / 1000000)‖ ≤ (3 / 10000000))
    (hp_ch2 : ‖ch2 - cLit (-527001 / 1250000) (-8595411 / 10000000)‖ ≤ (23 / 100000000))
    (hp_sh2 : ‖sh2 - cLit (-1414401 / 5000000) (-3202621 / 2500000)‖ ≤ (9 / 50000000))
    (hp_Zm20 : ‖Zm20 - cLit (-179449781 / 10000000) (175607971 / 50000000)‖ ≤ (21 / 20000000))
    (hp_Iwc : ‖Iwc - cLit 0 (175607971 / 2500000)‖ ≤ (1 / 1000000)) :
    let b1 := Zm20 - r1 ^ 2
    let b2 := Zm20 - r2 ^ 2
    let m11 := r1 * sh1 - r2 * sh2
    let m12 := b2 * ch1 - b1 * ch2
    let sma11 := b1 * ch1 - b2 * ch2
    let sma12 := b1 * b2 * (sh1 / r1 - sh2 / r2)
    let Y1 := (m12 * (b1 * r1 * sh1 - b2 * r2 * sh2)) / Iwc - m11 * (ch1 - ch2)
    let T1 := m12 * (ch1 - ch2) - m11 * (b2 * (sh1 / r1) - b1 * (sh2 / r2))
    ‖b1 - cLit (-3730203 / 200000) (226801 / 62500)‖ ≤ (1 / 500000) ∧
    ‖b2 - cLit (353019 / 500000) (-3628817 / 1000000)‖ ≤ (39 / 10000000) ∧
    ‖m11 - cLit (-1152519 / 250000) (213837 / 100000)‖ ≤ (121 / 50000000) ∧
    ‖m12 - cLit (-2562497 / 250000) (-19532421 / 1000000)‖ ≤ (653 / 50000000) ∧
    ‖b1 * r1 - cLit (-15473681 / 1000000) (2174901 / 500000)‖ ≤ (161 / 25000000) ∧
    ‖b2 * r2 - cLit (16520303 / 1000000) (77117 / 500000)‖ ≤ (1861 / 100000000) ∧
    ‖sma11 - cLit (-343222 / 15625) (5282227 / 1000000)‖ ≤ (19 / 1562500) ∧
    ‖sma12 - cLit (2175901 / 1000000) (3106431 / 31250)‖ ≤ (22519 / 100000000) ∧
    ‖Y1 - cLit (70153 / 8000) (-2261393 / 250000)‖ ≤ (697 / 20000000) ∧
    ‖T1 / Y1 - cLit (93509 / 100000) (-1075133 / 250000)‖ ≤ (313 / 12500000) ∧
    ‖(star (m11 * (b1 - b2) / Y1)) ^ 2 *
        ((m12 * (b1 * r1 ^ 2 - b2 * r2 ^ 2) / Iwc) / Y1) - cLit (715039 / 100000) (62823 / 500)‖ ≤
      (20379 / 12500000) := by
  intro b1 b2 m11 m12 sma11 sma12 Y1 T1
  have hp_z1 := pt_mul_round hp_r1 hp_r1 (706037 / 1000000) (-116657 / 1000000) (423 / 500)
    (423 / 500) (43 / 100000000)
  have hp_z2 := pt_mul_round hp_r2 hp_r2 (-2331377 / 125000) (446311 / 62500) (4469 / 1000)
    (4469 / 1000) (233 / 100000000)
  rw [← sq] at hp_z1 hp_z2
  have hp_b1 := pt_sub_round hp_Zm20 hp_z1 (-3730203 / 200000) (226801 / 62500) (1 / 500000)
  have hp_b2 := pt_sub_round hp_Zm20 hp_z2 (353019 / 500000) (-3628817 / 1000000) (39 / 10000000)
  have hp_m11 := pt_mul2_sub hp_r1 hp_sh1 hp_r2 hp_sh2 (-1152519 / 250000) (213837 / 100000)
    (423 / 500) (2373 / 2500) (4469 / 1000) (164 / 125) (121 / 50000000)
  have hp_m12 := pt_mul2_sub hp_b2 hp_ch1 hp_b1 hp_ch2 (-2562497 / 250000) (-19532421 / 1000000)
    (36969 / 10000) (13753 / 10000) (23751 / 1250) (4787 / 5000) (653 / 50000000)
  have hp_sh1_r1 := pt_div_round hp_sh1 hp_r1 (560889 / 500000) (-417 / 20000) (8459 / 10000)
    (2373 / 2500) (59109 / 50000) (31 / 100000000) (53 / 50000000)
  have hp_sh2_r2 := pt_div_round hp_sh2 hp_r2 (-73347 / 250000) (10127 / 1000000) (44689 / 10000)
    (164 / 125) (22377 / 100000) (1 / 50000000) (49 / 100000000)
  have hp_b1r1 := pt_mul_round hp_b1 hp_r1 (-15473681 / 1000000) (2174901 / 500000) (23751 / 1250)
    (423 / 500) (161 / 25000000)
  have hp_b2r2 := pt_mul_round hp_b2 hp_r2 (16520303 / 1000000) (77117 / 500000) (36969 / 10000)
    (4469 / 1000) (1861 / 100000000)
  have hp1 := pt_sub_round hp_ch1 hp_ch2 (1795277 / 1000000) (158821 / 200000) (53 / 50000000)
  have hp2 := pt_mul2_sub hp_b1r1 hp_sh1 hp_b2r2 hp_sh2 (-972257 / 100000) (2678749 / 100000)
    (32147 / 2000) (2373 / 2500) (165211 / 10000) (164 / 125) (3861 / 100000000)
  have hp3 := pt_mul_round hp_m12 hp2 (311440379 / 500000) (-84666121 / 1000000) (110293 / 5000)
    (142487 / 5000) (12243 / 10000000)
  have hp4 := pt_div_round hp3 hp_Iwc (-1205329 / 1000000) (-886749 / 100000) (702431 / 10000)
    (6286087 / 10000) (89 / 6250) (1 / 100000000) (487 / 20000000)
  have hp5 := pt_mul_round hp_m11 hp1 (-4987227 / 500000) (89041 / 500000) (50819 / 10000)
    (19631 / 10000) (21 / 2000000)
  have hp_Yraw1 := pt_sub_round hp4 hp5 (70153 / 8000) (-2261393 / 250000) (697 / 20000000)
  have hp6 := pt_mul_round hp_m12 hp1 (-115631 / 40000) (-43205673 / 1000000) (110293 / 5000)
    (19631 / 10000) (31 / 625000)
  have hp7 := pt_mul2_sub hp_b2 hp_sh1_r1 hp_b1 hp_sh2_r2 (-2359439 / 500000) (-1415959 / 500000)
    (36969 / 10000) (561 / 500) (23751 / 1250) (367 / 1250) (459 / 25000000)
  have hp8 := pt_mul_round hp_m11 hp7 (1112403 / 40000) (59293 / 20000) (50819 / 10000)
    (11007 / 2000) (5349 / 50000000)
  have hp_Traw1 := pt_sub_round hp6 hp8 (-614017 / 20000) (-46170323 / 1000000) (7829 / 50000000)
  have hp_Theta1 := pt_div_round hp_Traw1 hp_Yraw1 (93509 / 100000) (-1075133 / 250000)
    (7874 / 625) (554459 / 10000) (3969 / 50000) (11 / 50000000) (313 / 12500000)
  have hp9 := pt_sub_round hp_b1 hp_b2 (-19357053 / 1000000) (7257633 / 1000000) (59 / 10000000)
  have hp10 := pt_mul_round hp_m11 hp9 (73717981 / 1000000) (-74850781 / 1000000) (50819 / 10000)
    (206729 / 10000) (2009 / 25000000)
  have hp11 := pt_div_round hp10 hp_Yraw1 (8338653 / 1000000) (65811 / 1000000) (7874 / 625)
    (1050571 / 10000) (3969 / 50000) (11 / 50000000) (607 / 20000000)
  have hp12 := pt_mul2_sub hp_b1 hp_z1 hp_b2 hp_z2 (-25489949 / 1000000) (-2719403 / 40000)
    (23751 / 1250) (7157 / 10000) (36969 / 10000) (99857 / 5000) (9663 / 100000000)
  have hp13 := pt_mul_round hp_m12 hp12 (-213328287 / 200000) (597363309 / 500000) (110293 / 5000)
    (363033 / 5000) (38501 / 12500000)
  have hp14 := pt_div_round hp13 hp_Iwc (8504217 / 500000) (759249 / 50000) (702431 / 10000)
    (4003979 / 2500) (89 / 6250) (1 / 100000000) (1209 / 20000000)
  have hp15 := pt_div_round hp14 hp_Yraw1 (9287 / 125000) (45207 / 25000) (7874 / 625)
    (228007 / 10000) (3969 / 50000) (11 / 50000000) (41 / 4000000)
  have hp16 := pt_star_round hp11 (8338653 / 1000000) (-65811 / 1000000)
  have hp17 := pt_mul_round hp16 hp16 (69528803 / 1000000) (-21951 / 20000) (8339 / 1000)
    (8339 / 1000) (2533 / 5000000)
  have hp_err5 := pt_mul_round hp17 hp15 (715039 / 100000) (62823 / 500) (5563 / 80)
    (18099 / 10000) (20379 / 12500000)
  have hp_sma11 := pt_mul2_sub hp_b1 hp_ch1 hp_b2 hp_ch2 (-343222 / 15625) (5282227 / 1000000)
    (23751 / 1250) (13753 / 10000) (36969 / 10000) (4787 / 5000) (19 / 1562500)
  have hp18 := pt_mul_round hp_b1 hp_b2 (-1 / 62500) (35121601 / 500000) (23751 / 1250)
    (36969 / 10000) (8193 / 100000000)
  have hp19 := pt_sub_round hp_sh1_r1 hp_sh2_r2 (707583 / 500000) (-30977 / 1000000)
    (31 / 20000000)
  have hp_sma12 := pt_mul_round hp18 hp19 (2175901 / 1000000) (3106431 / 31250) (702433 / 10000)
    (3539 / 2500) (22519 / 100000000)
  rw [← sq] at hp_err5
  exact ⟨hp_b1, hp_b2, hp_m11, hp_m12, hp_b1r1, hp_b2r2, hp_sma11, hp_sma12,
    hp_Yraw1, hp_Theta1, hp_err5⟩

private theorem point_kernels {r1 r2 ch1 sh1 ch2 sh2 : ℂ}
    (hp_r1 : ‖r1 - cLit (4215517 / 5000000) (-691831 / 10000000)‖ ≤ (11 / 50000000))
    (hp_r2 : ‖r2 - cLit (4062499 / 5000000) (21972239 / 5000000)‖ ≤ (1 / 5000000))
    (hp_ch1 : ‖ch1 - cLit (6868379 / 5000000) (-654363 / 10000000)‖ ≤ (23 / 100000000))
    (hp_sh1 : ‖sh1 - cLit (377733 / 400000) (-95187 / 1000000)‖ ≤ (3 / 10000000))
    (hp_ch2 : ‖ch2 - cLit (-527001 / 1250000) (-8595411 / 10000000)‖ ≤ (23 / 100000000))
    (hp_sh2 : ‖sh2 - cLit (-1414401 / 5000000) (-3202621 / 2500000)‖ ≤ (9 / 50000000)) :
    ‖(1 + sh1 * ch1 / r1) / 2 - cLit (634899 / 500000) (-3189 / 62500)‖ ≤ (97 / 50000000) ∧
    ‖(sh1 * ch1 / r1 - 1) / 2 - cLit (134899 / 500000) (-3189 / 62500)‖ ≤ (97 / 50000000) ∧
    ‖sh1 * sh1 / (2 * r1) - cLit (528673 / 1000000) (-31617 / 500000)‖ ≤ (3 / 2500000) ∧
    ‖(1 + sh2 * ch2 / r2) / 2 - cLit (283099 / 500000) (61977 / 500000)‖ ≤ (119 / 100000000) ∧
    ‖(sh2 * ch2 / r2 - 1) / 2 - cLit (-216901 / 500000) (61977 / 500000)‖ ≤ (119 / 100000000) ∧
    ‖sh2 * sh2 / (2 * r2) - cLit (47983 / 1000000) (18649 / 100000)‖ ≤ (49 / 50000000) ∧
    ‖(r1 * sh1 * ch2 - r2 * ch1 * sh2) / (r1 ^ 2 - r2 ^ 2) -
        cLit (-398733 / 1000000) (-211 / 200000)‖ ≤
      (91 / 100000000) ∧
    ‖(r1 * ch1 * sh2 - r2 * sh1 * ch2) / (r1 ^ 2 - r2 ^ 2) -
        cLit (-181493 / 1000000) (-107 / 125000)‖ ≤
      (17 / 25000000) ∧
    ‖(r1 * sh1 * sh2 - r2 * ch1 * ch2 + r2) / (r1 ^ 2 - r2 ^ 2) -
        cLit (-309379 / 1000000) (50709 / 200000)‖ ≤
      (61 / 100000000) ∧
    ‖(r1 * ch1 * ch2 - r2 * sh1 * sh2 - r1) / (r1 ^ 2 - r2 ^ 2) -
        cLit (-317939 / 1000000) (-6403 / 250000)‖ ≤
      (1 / 1250000) := by
  have hp_one : ‖(1 : ℂ) - cLit 1 0‖ ≤ 0 := by simp [cLit]
  have hp_2r1 := pt_two_mul hp_r1 (4215517 / 2500000) (-691831 / 5000000) (11 / 25000000)
  have hp_2r2 := pt_two_mul hp_r2 (4062499 / 2500000) (21972239 / 2500000) (1 / 2500000)
  have hp_z1 := pt_mul_round hp_r1 hp_r1 (706037 / 1000000) (-116657 / 1000000) (423 / 500)
    (423 / 500) (43 / 100000000)
  have hp_z2 := pt_mul_round hp_r2 hp_r2 (-2331377 / 125000) (446311 / 62500) (4469 / 1000)
    (4469 / 1000) (233 / 100000000)
  rw [← sq] at hp_z1 hp_z2
  have hp1 := pt_mul_round hp_sh1 hp_ch1 (645489 / 500000) (-3851 / 20000) (2373 / 2500)
    (13753 / 10000) (19 / 20000000)
  have hp2 := pt_div_round hp1 hp_r1 (307919 / 200000) (-102047 / 1000000) (8459 / 10000)
    (13053 / 10000) (59109 / 50000) (31 / 100000000) (93 / 50000000)
  have hp3 := pt_mul_round hp_sh2 hp_ch2 (-981851 / 1000000) (391619 / 500000) (164 / 125)
    (4787 / 5000) (9 / 10000000)
  have hp4 := pt_div_round hp3 hp_r2 (132397 / 1000000) (247909 / 1000000) (44689 / 10000)
    (157 / 125) (22377 / 100000) (1 / 50000000) (37 / 100000000)
  have hp5 := pt_add_round hp_one hp2 (507919 / 200000) (-102047 / 1000000) (93 / 50000000)
  have hp_ka1 := pt_half_round hp5 (634899 / 500000) (-3189 / 62500) (97 / 50000000)
  have hp6 := pt_sub_round hp2 hp_one (107919 / 200000) (-102047 / 1000000) (93 / 50000000)
  have hp_ka2 := pt_half_round hp6 (134899 / 500000) (-3189 / 62500) (97 / 50000000)
  have hp7 := pt_mul_round hp_sh1 hp_sh1 (882703 / 1000000) (-2809 / 15625) (2373 / 2500)
    (2373 / 2500) (31 / 25000000)
  have hp_ka3 := pt_div_round hp7 hp_2r1 (528673 / 1000000) (-31617 / 500000) (8459 / 5000)
    (9009 / 10000) (59109 / 100000) (1 / 6250000) (3 / 2500000)
  have hp8 := pt_add_round hp_one hp4 (1132397 / 1000000) (247909 / 1000000) (37 / 100000000)
  have hp_kb1 := pt_half_round hp8 (283099 / 500000) (61977 / 500000) (119 / 100000000)
  have hp9 := pt_sub_round hp4 hp_one (-867603 / 1000000) (247909 / 1000000) (37 / 100000000)
  have hp_kb2 := pt_half_round hp9 (-216901 / 500000) (61977 / 500000) (119 / 100000000)
  have hp10 := pt_mul_round hp_sh2 hp_sh2 (-195133 / 125000) (362383 / 500000) (164 / 125)
    (164 / 125) (57 / 50000000)
  have hp_kb3 := pt_div_round hp10 hp_2r2 (47983 / 1000000) (18649 / 100000) (44689 / 5000)
    (4303 / 2500) (11189 / 100000) (1 / 100000000) (49 / 50000000)
  have hp11 := pt_sub_round hp_z1 hp_z2 (19357053 / 1000000) (-7257633 / 1000000) (69 / 25000000)
  have hp12 := pt_mul_round hp_r1 hp_sh1 (157917 / 200000) (-9099 / 62500) (423 / 500)
    (2373 / 2500) (119 / 100000000)
  have hp13 := pt_mul_round hp_r2 hp_ch1 (350917 / 250000) (299169 / 50000) (4469 / 1000)
    (13753 / 10000) (197 / 100000000)
  have hp14 := pt_mul_round hp_r1 hp_ch1 (144203 / 125000) (-30041 / 200000) (423 / 500)
    (13753 / 10000) (113 / 100000000)
  have hp15 := pt_mul_round hp_r2 hp_sh1 (296391 / 250000) (25453 / 6250) (4469 / 1000)
    (2373 / 2500) (113 / 50000000)
  have hp16 := pt_mul2_sub hp12 hp_ch2 hp13 hp_sh2 (-1545191 / 200000) (718361 / 250000)
    (8029 / 10000) (4787 / 5000) (61459 / 10000) (164 / 125) (137 / 25000000)
  have hp_Icc := pt_div_round hp16 hp11 (-398733 / 1000000) (-211 / 200000) (25841 / 1250)
    (82431 / 10000) (2419 / 50000) (1 / 100000000) (91 / 100000000)
  have hp17 := pt_mul2_sub hp14 hp_sh2 hp15 hp_ch2 (-1759693 / 500000) (325161 / 250000)
    (5817 / 5000) (164 / 125) (2651 / 625) (4787 / 5000) (283 / 50000000)
  have hp_Iss := pt_div_round hp17 hp11 (-181493 / 1000000) (-107 / 125000) (25841 / 1250)
    (37521 / 10000) (2419 / 50000) (1 / 100000000) (17 / 25000000)
  have hp18 := pt_mul2_sub hp12 hp_sh2 hp13 hp_ch2 (-620129 / 125000) (1379397 / 500000)
    (8029 / 10000) (164 / 125) (61459 / 10000) (4787 / 5000) (289 / 50000000)
  have hp19 := pt_add_round hp18 hp_r2 (-1037133 / 250000) (3576621 / 500000) (319 / 50000000)
  have hp_Ics := pt_div_round hp19 hp11 (-309379 / 1000000) (50709 / 200000) (25841 / 1250)
    (20673 / 2500) (2419 / 50000) (1 / 100000000) (61 / 100000000)
  have hp20 := pt_mul2_sub hp14 hp_ch2 hp15 hp_sh2 (-1374287 / 250000) (27227 / 15625)
    (5817 / 5000) (4787 / 5000) (2651 / 625) (164 / 125) (563 / 100000000)
  have hp21 := pt_sub_round hp20 hp_r1 (-6340251 / 1000000) (1811711 / 1000000) (127 / 20000000)
  have hp_Isc := pt_div_round hp21 hp11 (-317939 / 1000000) (-6403 / 250000) (25841 / 1250)
    (65941 / 10000) (2419 / 50000) (1 / 100000000) (1 / 1250000)
  exact ⟨hp_ka1, hp_ka2, hp_ka3, hp_kb1, hp_kb2, hp_kb3, hp_Icc, hp_Iss, hp_Ics, hp_Isc⟩

private theorem point_qY {m11 m12 sma11 sma12 b1r1 b2r2 Iwc ka1 ka2 ka3 kb1 kb2 kb3
    Icc Iss Ics Isc : ℂ}
    (hp_m11 : ‖m11 - cLit (-1152519 / 250000) (213837 / 100000)‖ ≤ (121 / 50000000))
    (hp_m12 : ‖m12 - cLit (-2562497 / 250000) (-19532421 / 1000000)‖ ≤ (653 / 50000000))
    (hp_sma11 : ‖sma11 - cLit (-343222 / 15625) (5282227 / 1000000)‖ ≤ (19 / 1562500))
    (hp_sma12 : ‖sma12 - cLit (2175901 / 1000000) (3106431 / 31250)‖ ≤ (22519 / 100000000))
    (hp_b1r1 : ‖b1r1 - cLit (-15473681 / 1000000) (2174901 / 500000)‖ ≤ (161 / 25000000))
    (hp_b2r2 : ‖b2r2 - cLit (16520303 / 1000000) (77117 / 500000)‖ ≤ (1861 / 100000000))
    (hp_Iwc : ‖Iwc - cLit 0 (175607971 / 2500000)‖ ≤ (1 / 1000000))
    (hp_ka1 : ‖ka1 - cLit (634899 / 500000) (-3189 / 62500)‖ ≤ (97 / 50000000))
    (hp_ka2 : ‖ka2 - cLit (134899 / 500000) (-3189 / 62500)‖ ≤ (97 / 50000000))
    (hp_ka3 : ‖ka3 - cLit (528673 / 1000000) (-31617 / 500000)‖ ≤ (3 / 2500000))
    (hp_kb1 : ‖kb1 - cLit (283099 / 500000) (61977 / 500000)‖ ≤ (119 / 100000000))
    (hp_kb2 : ‖kb2 - cLit (-216901 / 500000) (61977 / 500000)‖ ≤ (119 / 100000000))
    (hp_kb3 : ‖kb3 - cLit (47983 / 1000000) (18649 / 100000)‖ ≤ (49 / 50000000))
    (hp_Icc : ‖Icc - cLit (-398733 / 1000000) (-211 / 200000)‖ ≤ (91 / 100000000))
    (hp_Iss : ‖Iss - cLit (-181493 / 1000000) (-107 / 125000)‖ ≤ (17 / 25000000))
    (hp_Ics : ‖Ics - cLit (-309379 / 1000000) (50709 / 200000)‖ ≤ (61 / 100000000))
    (hp_Isc : ‖Isc - cLit (-317939 / 1000000) (-6403 / 250000)‖ ≤ (1 / 1250000)) :
    let c1 := -sma11; let s1 := sma12 * b1r1 / Iwc
    let c2 := sma11; let s2 := -(sma12 * b2r2 / Iwc)
    let d1 := -m11; let t1 := m12 * b1r1 / Iwc
    let d2 := m11; let t2 := -(m12 * b2r2 / Iwc)
    ‖(((c1 * d1 * ka1 + s1 * t1 * ka2) + ((c1 * t1 + s1 * d1) * ka3 + c2 * d2 * kb1)) +
        ((s2 * t2 * kb2 + (c2 * t2 + s2 * d2) * kb3) +
          ((c1 * d2 + d1 * c2) * Icc + (s1 * t2 + t1 * s2) * Iss))) +
      ((c1 * t2 + d1 * s2) * Ics + (s1 * d2 + t1 * c2) * Isc) -
      cLit (289745013 / 1000000) (-112900027 / 500000)‖ ≤ (172359 / 50000000) := by
  intro c1 s1 c2 s2 d1 t1 d2 t2
  have hp1 := pt_neg_round hp_sma11 (343222 / 15625) (-5282227 / 1000000)
  have hp2 := pt_mul_round hp_sma12 hp_b1r1 (-466064711 / 1000000) (-191088597 / 125000)
    (994297 / 10000) (32147 / 2000) (85211 / 20000000)
  have hp3 := pt_div_round hp2 hp_Iwc (-21763089 / 1000000) (829377 / 125000) (702431 / 10000)
    (15981761 / 10000) (89 / 6250) (1 / 100000000) (7733 / 100000000)
  have hp4 := pt_mul_round hp_sma12 hp_b2r2 (20614791 / 1000000) (821274701 / 500000)
    (994297 / 10000) (165211 / 10000) (278559 / 50000000)
  have hp5 := pt_div_round hp4 hp_Iwc (23383753 / 1000000) (-293477 / 1000000) (702431 / 10000)
    (4106697 / 2500) (89 / 6250) (1 / 100000000) (967 / 10000000)
  have hp6 := pt_neg_round hp5 (-23383753 / 1000000) (293477 / 1000000)
  have hp7 := pt_neg_round hp_m11 (1152519 / 250000) (-213837 / 100000)
  have hp8 := pt_mul_round hp_m12 hp_b1r1 (30445901 / 125000) (257653033 / 1000000)
    (110293 / 5000) (32147 / 2000) (35289 / 100000000)
  have hp9 := pt_div_round hp8 hp_Iwc (1834007 / 500000) (-693497 / 200000) (702431 / 10000)
    (1772781 / 5000) (89 / 6250) (1 / 100000000) (183 / 20000000)
  have hp10 := pt_mul_round hp_m12 hp_b2r2 (-20790043 / 125000) (-32426241 / 100000)
    (110293 / 5000) (165211 / 10000) (62647 / 100000000)
  have hp11 := pt_div_round hp10 hp_Iwc (-4616283 / 1000000) (2367779 / 1000000) (702431 / 10000)
    (3644291 / 10000) (89 / 6250) (1 / 100000000) (649 / 50000000)
  have hp12 := pt_neg_round hp11 (4616283 / 1000000) (-2367779 / 1000000)
  have hp13 := pt_mul_round hp1 hp7 (89970533 / 1000000) (-17830837 / 250000) (56481 / 2500)
    (50819 / 10000) (11703 / 100000000)
  have hp14 := pt_mul_round hp3 hp9 (-56820497 / 1000000) (24950129 / 250000) (227521 / 10000)
    (12619 / 2500) (14977 / 25000000)
  have hp15 := pt_mul2_add hp13 hp_ka1 hp14 hp_ka2 (20073473 / 200000) (-1020808 / 15625)
    (1148117 / 10000) (12709 / 10000) (574211 / 5000) (1373 / 5000) (75967 / 100000000)
  have hp16 := pt_mul2_add hp1 hp9 hp3 hp7 (-1194253 / 50000) (-3683463 / 200000) (56481 / 2500)
    (12619 / 2500) (227521 / 10000) (50819 / 10000) (17923 / 25000000)
  have hp17 := pt_mul_round hp_sma11 hp_m11 (89970533 / 1000000) (-17830837 / 250000)
    (56481 / 2500) (50819 / 10000) (11703 / 100000000)
  have hp18 := pt_mul2_add hp16 hp_ka3 hp17 hp_kb1 (45989963 / 1000000) (-37457319 / 1000000)
    (75403 / 2500) (213 / 400) (1148117 / 10000) (5797 / 10000) (62289 / 100000000)
  have hp19 := pt_mul_round hp6 hp12 (-107251133 / 1000000) (14180583 / 250000) (14616 / 625)
    (25941 / 5000) (40283 / 50000000)
  have hp20 := pt_mul2_add hp_sma11 hp12 hp6 hp_m11 (1827823 / 100000) (12519657 / 500000)
    (56481 / 2500) (25941 / 5000) (14616 / 625) (50819 / 10000) (45257 / 50000000)
  have hp21 := pt_mul2_add hp19 hp_kb2 hp20 hp_kb3 (35702259 / 1000000) (-33290299 / 1000000)
    (121327 / 1000) (282 / 625) (31001 / 1000) (963 / 5000) (3567 / 5000000)
  have hp22 := pt_mul2_add hp1 hp_m11 hp7 hp_sma11 (-35988213 / 200000) (17830837 / 125000)
    (56481 / 2500) (50819 / 10000) (50819 / 10000) (56481 / 2500) (23331 / 100000000)
  have hp23 := pt_mul2_add hp3 hp12 hp9 hp6 (-169508633 / 1000000) (164318587 / 1000000)
    (227521 / 10000) (25941 / 5000) (12619 / 2500) (14616 / 625) (139929 / 100000000)
  have hp24 := pt_mul2_add hp22 hp_Icc hp23 hp_Iss (5140211 / 50000) (-86365681 / 1000000)
    (1148117 / 5000) (997 / 2500) (2360801 / 10000) (363 / 2000) (71667 / 100000000)
  have hp25 := pt_mul2_add hp1 hp12 hp7 hp6 (-1827823 / 100000) (-12519657 / 500000)
    (56481 / 2500) (25941 / 5000) (50819 / 10000) (14616 / 625) (45257 / 50000000)
  have hp26 := pt_mul2_add hp3 hp_m11 hp9 hp_sma11 (1194253 / 50000) (3683463 / 200000)
    (227521 / 10000) (50819 / 10000) (12619 / 2500) (56481 / 2500) (17923 / 25000000)
  have hp27 := pt_mul2_add hp25 hp_Ics hp26 hp_Isc (2440603 / 500000) (-3355043 / 1000000)
    (31001 / 1000) (4001 / 10000) (75403 / 2500) (319 / 1000) (12691 / 20000000)
  have hp28 := pt_add_round hp15 hp18 (9147333 / 62500) (-102789031 / 1000000) (8641 / 6250000)
  have hp29 := pt_add_round hp21 hp24 (138506479 / 1000000) (-5982799 / 50000) (143007 / 100000000)
  have hp30 := pt_add_round hp28 hp29 (284863807 / 1000000) (-222445011 / 1000000)
    (281263 / 100000000)
  exact pt_add_round hp30 hp27 (289745013 / 1000000) (-112900027 / 500000) (172359 / 50000000)

private theorem point_qT {r1 r2 m11 m12 b1 b2 sma11 sma12 ka1 ka2 ka3 kb1 kb2 kb3
    Icc Iss Ics Isc : ℂ}
    (hp_r1 : ‖r1 - cLit (4215517 / 5000000) (-691831 / 10000000)‖ ≤ (11 / 50000000))
    (hp_r2 : ‖r2 - cLit (4062499 / 5000000) (21972239 / 5000000)‖ ≤ (1 / 5000000))
    (hp_m11 : ‖m11 - cLit (-1152519 / 250000) (213837 / 100000)‖ ≤ (121 / 50000000))
    (hp_m12 : ‖m12 - cLit (-2562497 / 250000) (-19532421 / 1000000)‖ ≤ (653 / 50000000))
    (hp_b1 : ‖b1 - cLit (-3730203 / 200000) (226801 / 62500)‖ ≤ (1 / 500000))
    (hp_b2 : ‖b2 - cLit (353019 / 500000) (-3628817 / 1000000)‖ ≤ (39 / 10000000))
    (hp_sma11 : ‖sma11 - cLit (-343222 / 15625) (5282227 / 1000000)‖ ≤ (19 / 1562500))
    (hp_sma12 : ‖sma12 - cLit (2175901 / 1000000) (3106431 / 31250)‖ ≤ (22519 / 100000000))
    (hp_ka1 : ‖ka1 - cLit (634899 / 500000) (-3189 / 62500)‖ ≤ (97 / 50000000))
    (hp_ka2 : ‖ka2 - cLit (134899 / 500000) (-3189 / 62500)‖ ≤ (97 / 50000000))
    (hp_ka3 : ‖ka3 - cLit (528673 / 1000000) (-31617 / 500000)‖ ≤ (3 / 2500000))
    (hp_kb1 : ‖kb1 - cLit (283099 / 500000) (61977 / 500000)‖ ≤ (119 / 100000000))
    (hp_kb2 : ‖kb2 - cLit (-216901 / 500000) (61977 / 500000)‖ ≤ (119 / 100000000))
    (hp_kb3 : ‖kb3 - cLit (47983 / 1000000) (18649 / 100000)‖ ≤ (49 / 50000000))
    (hp_Icc : ‖Icc - cLit (-398733 / 1000000) (-211 / 200000)‖ ≤ (91 / 100000000))
    (hp_Iss : ‖Iss - cLit (-181493 / 1000000) (-107 / 125000)‖ ≤ (17 / 25000000))
    (hp_Ics : ‖Ics - cLit (-309379 / 1000000) (50709 / 200000)‖ ≤ (61 / 100000000))
    (hp_Isc : ‖Isc - cLit (-317939 / 1000000) (-6403 / 250000)‖ ≤ (1 / 1250000)) :
    let c1 := sma12; let s1 := -(sma11 * b2 / r1)
    let c2 := -sma12; let s2 := sma11 * b1 / r2
    let d1 := m12; let t1 := -(m11 * b2 / r1)
    let d2 := -m12; let t2 := m11 * b1 / r2
    ‖(((c1 * d1 * ka1 + s1 * t1 * ka2) + ((c1 * t1 + s1 * d1) * ka3 + c2 * d2 * kb1)) +
        ((s2 * t2 * kb2 + (c2 * t2 + s2 * d2) * kb3) +
          ((c1 * d2 + d1 * c2) * Icc + (s1 * t2 + t1 * s2) * Iss))) +
      ((c1 * t2 + d1 * s2) * Ics + (s1 * d2 + t1 * c2) * Isc) -
      cLit (5848694521 / 1000000) (-3230305003 / 1000000)‖ ≤ (6249361 / 100000000) := by
  intro c1 s1 c2 s2 d1 t1 d2 t2
  have hp1 := pt_mul_round hp_sma11 hp_b2 (1829629 / 500000) (41720401 / 500000) (56481 / 2500)
    (36969 / 10000) (267 / 2000000)
  have hp2 := pt_div_round hp1 hp_r1 (-469453 / 125000) (24665117 / 250000) (8459 / 10000)
    (835211 / 10000) (59109 / 50000) (31 / 100000000) (3689 / 20000000)
  have hp3 := pt_neg_round hp2 (469453 / 125000) (-24665117 / 250000)
  have hp4 := pt_neg_round hp_sma12 (-2175901 / 1000000) (-3106431 / 31250)
  have hp5 := pt_mul_round hp_sma11 hp_b1 (78104769 / 200000) (-89115111 / 500000) (56481 / 2500)
    (23751 / 1250) (5527 / 20000000)
  have hp6 := pt_div_round hp5 hp_r2 (-23329589 / 1000000) (-93181021 / 1000000) (44689 / 10000)
    (2146363 / 5000) (22377 / 100000) (1 / 50000000) (3539 / 50000000)
  have hp7 := pt_mul_round hp_m11 hp_b2 (900973 / 200000) (18238893 / 1000000) (50819 / 10000)
    (36969 / 10000) (739 / 25000000)
  have hp8 := pt_div_round hp7 hp_r1 (886043 / 250000) (21923871 / 1000000) (8459 / 10000)
    (18787 / 1000) (59109 / 50000) (31 / 100000000) (259 / 6250000)
  have hp9 := pt_neg_round hp8 (-886043 / 250000) (-21923871 / 1000000)
  have hp10 := pt_neg_round hp_m12 (2562497 / 250000) (19532421 / 1000000)
  have hp11 := pt_mul_round hp_m11 hp_b1 (15644569 / 200000) (-3538243 / 62500) (50819 / 10000)
    (23751 / 1250) (57 / 1000000)
  have hp12 := pt_div_round hp11 hp_r2 (-9274393 / 1000000) (-3903029 / 200000) (44689 / 10000)
    (193119 / 2000) (22377 / 100000) (1 / 50000000) (1513 / 100000000)
  have hp13 := pt_mul_round hp_sma12 hp_m12 (95966641 / 50000) (-106140879 / 100000)
    (994297 / 10000) (110293 / 5000) (313323 / 50000000)
  have hp14 := pt_mul_round hp3 hp9 (-2176329951 / 1000000) (66832963 / 250000) (24683 / 250)
    (44417 / 2000) (409413 / 50000000)
  have hp15 := pt_mul2_add hp13 hp_ka1 hp14 hp_ka2 (904739263 / 500000) (-631268069 / 500000)
    (10966343 / 5000) (12709 / 10000) (35083 / 16) (1373 / 5000) (93609 / 5000000)
  have hp16 := pt_mul2_add hp_sma12 hp9 hp3 hp_m12 (41215019 / 200000) (537896787 / 1000000)
    (994297 / 10000) (44417 / 2000) (24683 / 250) (110293 / 5000) (57921 / 4000000)
  have hp17 := pt_mul_round hp4 hp10 (95966641 / 50000) (-106140879 / 100000) (994297 / 10000)
    (110293 / 5000) (313323 / 50000000)
  have hp18 := pt_mul2_add hp16 hp_ka3 hp17 hp_kb1 (1361247973 / 1000000) (-45858999 / 500000)
    (360013 / 625) (213 / 400) (10966343 / 5000) (5797 / 10000) (732257 / 50000000)
  have hp19 := pt_mul_round hp6 hp12 (-1602073359 / 1000000) (1319477721 / 1000000)
    (240143 / 2500) (216069 / 10000) (149143 / 50000000)
  have hp20 := pt_mul2_add hp4 hp12 hp6 hp10 (-1058798 / 3125) (-55799537 / 125000)
    (994297 / 10000) (216069 / 10000) (240143 / 2500) (110293 / 5000) (11483 / 1250000)
  have hp21 := pt_mul2_add hp19 hp_kb2 hp20 hp_kb3 (299209577 / 500000) (-171116117 / 200000)
    (4150981 / 2000) (282 / 625) (1120831 / 2000) (963 / 5000) (306749 / 50000000)
  have hp22 := pt_mul2_add hp_sma12 hp10 hp_m12 hp4 (-95966641 / 25000) (2122817579 / 1000000)
    (994297 / 10000) (110293 / 5000) (110293 / 5000) (994297 / 10000) (1253199 / 100000000)
  have hp23 := pt_mul2_add hp3 hp12 hp9 hp6 (-98010227 / 25000) (210431109 / 125000) (24683 / 250)
    (216069 / 10000) (44417 / 2000) (240143 / 2500) (551611 / 50000000)
  have hp24 := pt_mul2_add hp22 hp_Icc hp23 hp_Iss (2245810077 / 1000000) (-228913189 / 200000)
    (10966343 / 2500) (997 / 2500) (21332843 / 5000) (363 / 2000) (6947 / 500000)
  have hp25 := pt_mul2_add hp_sma12 hp12 hp_m12 hp6 (1058798 / 3125) (55799537 / 125000)
    (994297 / 10000) (216069 / 10000) (110293 / 5000) (240143 / 2500) (11483 / 1250000)
  have hp26 := pt_mul2_add hp3 hp10 hp9 hp4 (-41215019 / 200000) (-537896787 / 1000000)
    (24683 / 250) (110293 / 5000) (44417 / 2000) (994297 / 10000) (57921 / 4000000)
  have hp27 := pt_mul2_add hp25 hp_Ics hp26 hp_Isc (-166261209 / 1000000) (124095663 / 1000000)
    (1120831 / 2000) (4001 / 10000) (360013 / 625) (319 / 1000) (909769 / 100000000)
  have hp28 := pt_add_round hp15 hp18 (3170726499 / 1000000) (-169281767 / 125000)
    (1668347 / 50000000)
  have hp29 := pt_add_round hp21 hp24 (2844229231 / 1000000) (-200014653 / 100000)
    (1001449 / 50000000)
  have hp30 := pt_add_round hp28 hp29 (601495573 / 100000) (-1677200333 / 500000)
    (667449 / 12500000)
  exact pt_add_round hp30 hp27 (5848694521 / 1000000) (-3230305003 / 1000000) (6249361 / 100000000)

private theorem benchmark_hopf_point_enclosures {dF dW : ℝ}
    (hdF : |dF| ≤ hopfBallRho) (hdW : |dW| ≤ hopfBallRho) :
    let Fc := hopfFcCenter + dF; let ωc := hopfWcCenter + dW; let nu := 1 - Fc / 20
    let r1 := hopfRootR1 Fc ωc; let r2 := hopfRootR2 Fc ωc
    let Yraw := primalYRaw 20 (1 / 20) nu Fc ωc r1 r2
    let Θraw := primalThetaRaw 20 (1 / 20) nu Fc ωc r1 r2
    let m11 := primalMatrix11 r1 r2
    let m12 := primalMatrix12 20 (1 / 20) nu Fc ωc r1 r2
    let b1 := primalSpectralB1 20 (1 / 20) nu Fc ωc r1
    let b2 := primalSpectralB2 20 (1 / 20) nu Fc ωc r2
    let sma11 := star (adjointMatrix11 20 (1 / 20) nu Fc ωc r1 r2)
    let sma12 := star (adjointMatrix12 20 (1 / 20) nu Fc ωc r1 r2)
    let Nraw :=
      fourTermQuadVal r1 r2
        (-(sma11 * ((anisoMu 20 nu Fc : ℂ) / 20)))
        (sma12 * 20 * b1 * r1 / (Complex.I * (ωc : ℂ) * (anisoMu 20 nu Fc : ℂ)))
        (sma11 * ((anisoMu 20 nu Fc : ℂ) / 20))
        (-(sma12 * 20 * b2 * r2 / (Complex.I * (ωc : ℂ) * (anisoMu 20 nu Fc : ℂ))))
        (-(m11 * ((anisoMu 20 nu Fc : ℂ) / 20)))
        (m12 * 20 * b1 * r1 / (Complex.I * (ωc : ℂ) * (anisoMu 20 nu Fc : ℂ)))
        (m11 * ((anisoMu 20 nu Fc : ℂ) / 20))
        (-(m12 * 20 * b2 * r2 / (Complex.I * (ωc : ℂ) * (anisoMu 20 nu Fc : ℂ)))) +
      ((1 / 20 : ℝ) : ℂ) *
        fourTermQuadVal r1 r2
          sma12 (-(sma11 * b2 / r1)) (-sma12) (sma11 * b1 / r2)
          m12 (-(m11 * b2 / r1)) (-m12) (m11 * b1 / r2)
    Yraw 1 ≠ 0 ∧ Θraw 1 / Yraw 1 ≠ 0 ∧ Nraw / Yraw 1 ≠ 0 ∧
    ((star ((m11 * (b1 - b2)) / Yraw 1)) ^ 2 *
      ((m12 * (b1 * r1 ^ 2 - b2 * r2 ^ 2) / (Complex.I * (ωc : ℂ))) / Yraw 1)).im ≠ 0 ∧
    ‖r1 - ((8431 / 10000 : ℂ) + Complex.I * (-3459 / 50000 : ℂ))‖ ≤ 1 / 100000 ∧
    ‖r2 - ((13 / 16 : ℂ) + Complex.I * (87889 / 20000 : ℂ))‖ ≤ 1 / 100000 ∧
    ‖Complex.cosh r1 - ((17171 / 12500 : ℂ) + Complex.I * (-409 / 6250 : ℂ))‖ ≤ 1 / 100000 ∧
    ‖Complex.sinh r1 - ((94433 / 100000 : ℂ) + Complex.I * (-9519 / 100000 : ℂ))‖ ≤ 1 / 100000 ∧
    ‖Complex.cosh r2 - ((-527 / 1250 : ℂ) + Complex.I * (-42977 / 50000 : ℂ))‖ ≤ 1 / 100000 ∧
    ‖Complex.sinh r2 - ((-884 / 3125 : ℂ) + Complex.I * (-25621 / 20000 : ℂ))‖ ≤ 1 / 100000 ∧
    ‖Yraw 1 - ((54807 / 6250 : ℂ) + Complex.I * (-904557 / 100000 : ℂ))‖ ≤ 1 / 20000 ∧
    ‖Θraw 1 / Yraw 1 - ((93509 / 100000 : ℂ) + Complex.I * (-430053 / 100000 : ℂ))‖ ≤ 1 / 20000 ∧
    ‖Nraw / Yraw 1 - ((5423831 / 100000 : ℂ) + Complex.I * (235601 / 20000 : ℂ))‖ ≤ 1 / 1000 := by
  intro Fc ωc nu r1 r2 Yraw Θraw m11 m12 b1 b2 sma11 sma12 Nraw
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h_r1, h_r2, h_ch1, h_sh1, h_ch2, h_sh2⟩ :=
    benchmark_hopf_aff_enclosures hdF hdW
  have hmu : anisoMu 20 nu Fc = 20 := by rw [anisoMu_def]; simp only [nu]; ring
  have hωc_pos : 0 < ωc := by
    have := abs_le.mp hdW; simp only [ωc, hopfWcCenter_def, hopfBallRho_def] at *; linarith
  have hωc_c : (ωc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωc_pos.ne'
  have hp_r1 : ‖r1 - cLit (4215517 / 5000000) (-691831 / 10000000)‖ ≤ (11 / 50000000) :=
    pt_of_re_im h_r1
  have hp_r2 : ‖r2 - cLit (4062499 / 5000000) (21972239 / 5000000)‖ ≤ (1 / 5000000) :=
    pt_of_re_im h_r2
  have hp_ch1 : ‖Complex.cosh r1 - cLit (6868379 / 5000000) (-654363 / 10000000)‖ ≤
      (23 / 100000000) := pt_of_re_im h_ch1
  have hp_sh1 : ‖Complex.sinh r1 - cLit (377733 / 400000) (-95187 / 1000000)‖ ≤
      (3 / 10000000) := pt_of_re_im h_sh1
  have hp_ch2 : ‖Complex.cosh r2 - cLit (-527001 / 1250000) (-8595411 / 10000000)‖ ≤
      (23 / 100000000) := pt_of_re_im h_ch2
  have hp_sh2 : ‖Complex.sinh r2 - cLit (-1414401 / 5000000) (-3202621 / 2500000)‖ ≤
      (9 / 50000000) := pt_of_re_im h_sh2
  have hp_Zm20 : ‖((-Fc : ℝ) : ℂ) + Complex.I * ((ωc / 20 : ℝ) : ℂ) -
      cLit (-179449781 / 10000000) (175607971 / 50000000)‖ ≤ (21 / 20000000) := by
    rw [show ((-Fc : ℝ) : ℂ) + Complex.I * ((ωc / 20 : ℝ) : ℂ) -
        cLit (-179449781 / 10000000) (175607971 / 50000000) = cLit (-dF) (dW / 20) by
      simp only [Fc, ωc, hopfFcCenter_def, hopfWcCenter_def, cLit]; push_cast; ring]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [cLit_re, cLit_im, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
    rw [hopfBallRho_def] at hdF hdW; linarith
  have hp_Iwc : ‖Complex.I * (ωc : ℂ) - cLit 0 (175607971 / 2500000)‖ ≤ (1 / 1000000) := by
    rw [show Complex.I * (ωc : ℂ) - cLit 0 (175607971 / 2500000) = cLit 0 dW by
      simp only [ωc, hopfWcCenter_def, cLit]; push_cast; ring]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [cLit_re, cLit_im, abs_zero, zero_add]; rwa [hopfBallRho_def] at hdW
  obtain ⟨hp_b1, hp_b2, hp_m11, hp_m12, hp_b1r1, hp_b2r2, hp_sma11, hp_sma12,
      hp_Yraw1, hp_Theta1, hp_err5⟩ :=
    point_modes hp_r1 hp_r2 hp_ch1 hp_sh1 hp_ch2 hp_sh2 hp_Zm20 hp_Iwc
  obtain ⟨hp_ka1, hp_ka2, hp_ka3, hp_kb1, hp_kb2, hp_kb3, hp_Icc, hp_Iss, hp_Ics, hp_Isc⟩ :=
    point_kernels hp_r1 hp_r2 hp_ch1 hp_sh1 hp_ch2 hp_sh2
  have hp_qY := point_qY hp_m11 hp_m12 hp_sma11 hp_sma12 hp_b1r1 hp_b2r2 hp_Iwc
    hp_ka1 hp_ka2 hp_ka3 hp_kb1 hp_kb2 hp_kb3 hp_Icc hp_Iss hp_Ics hp_Isc
  have hp_qT := point_qT hp_r1 hp_r2 hp_m11 hp_m12 hp_b1 hp_b2 hp_sma11 hp_sma12
    hp_ka1 hp_ka2 hp_ka3 hp_kb1 hp_kb2 hp_kb3 hp_Icc hp_Iss hp_Ics hp_Isc
  have hquad_eq (c1 s1 c2 s2 d1 t1 d2 t2 : ℂ) :
      (((c1 * d1 * ((1 + Complex.sinh r1 * Complex.cosh r1 / r1) / 2) +
            s1 * t1 * ((Complex.sinh r1 * Complex.cosh r1 / r1 - 1) / 2)) +
          ((c1 * t1 + s1 * d1) * (Complex.sinh r1 * Complex.sinh r1 / (2 * r1)) +
            c2 * d2 * ((1 + Complex.sinh r2 * Complex.cosh r2 / r2) / 2))) +
        ((s2 * t2 * ((Complex.sinh r2 * Complex.cosh r2 / r2 - 1) / 2) +
            (c2 * t2 + s2 * d2) * (Complex.sinh r2 * Complex.sinh r2 / (2 * r2))) +
          ((c1 * d2 + d1 * c2) * ((r1 * Complex.sinh r1 * Complex.cosh r2 -
              r2 * Complex.cosh r1 * Complex.sinh r2) / (r1 ^ 2 - r2 ^ 2)) +
            (s1 * t2 + t1 * s2) * ((r1 * Complex.cosh r1 * Complex.sinh r2 -
              r2 * Complex.sinh r1 * Complex.cosh r2) / (r1 ^ 2 - r2 ^ 2))))) +
      ((c1 * t2 + d1 * s2) * ((r1 * Complex.sinh r1 * Complex.sinh r2 -
            r2 * Complex.cosh r1 * Complex.cosh r2 + r2) / (r1 ^ 2 - r2 ^ 2)) +
        (s1 * d2 + t1 * c2) * ((r1 * Complex.cosh r1 * Complex.cosh r2 -
            r2 * Complex.sinh r1 * Complex.sinh r2 - r1) / (r1 ^ 2 - r2 ^ 2))) =
      fourTermQuadVal r1 r2 c1 s1 c2 s2 d1 t1 d2 t2 := by
    rw [fourTermQuadVal_def]; ring
  dsimp only at hp_qY hp_qT
  rw [hquad_eq] at hp_qY hp_qT
  have hp1 := pt_div20_round hp_qT (146217363 / 500000) (-646061 / 4000) (312489 / 100000000)
  have hp_Nraw := pt_add_round hp_qY hp1 (582179739 / 1000000) (-48414413 / 125000)
    (657207 / 100000000)
  have hp_N := pt_div_round hp_Nraw hp_Yraw1 (54238277 / 1000000) (5890037 / 500000) (7874 / 625)
    (6992471 / 10000) (3969 / 50000) (11 / 50000000) (67617 / 100000000)
  have hb1_eq : ((-Fc : ℝ) : ℂ) + Complex.I * ((ωc / 20 : ℝ) : ℂ) - r1 ^ 2 = b1 := by
    simp only [b1, primalSpectralB1_def, primalSpectralZ_def, hmu, nu]; push_cast; ring
  have hb2_eq : ((-Fc : ℝ) : ℂ) + Complex.I * ((ωc / 20 : ℝ) : ℂ) - r2 ^ 2 = b2 := by
    simp only [b2, primalSpectralB2_def, primalSpectralZ_def, hmu, nu]; push_cast; ring
  have hm11_eq : r1 * Complex.sinh r1 - r2 * Complex.sinh r2 = m11 := by
    simp only [m11, primalMatrix11_def]
  have hm12_eq : b2 * Complex.cosh r1 - b1 * Complex.cosh r2 = m12 := by
    simp only [m12, primalMatrix12_def, b1, b2]
  have hsma11_eq : b1 * Complex.cosh r1 - b2 * Complex.cosh r2 = sma11 := by
    simp only [sma11, adjointMatrix11_def, b1, b2, star_sub, star_mul, star_star]
    rw [Complex.star_def, ← Complex.cosh_conj, ← Complex.star_def, star_star,
      Complex.star_def, ← Complex.cosh_conj, ← Complex.star_def, star_star]; ring
  have hsma12_eq : b1 * b2 * (Complex.sinh r1 / r1 - Complex.sinh r2 / r2) = sma12 := by
    simp only [sma12, adjointMatrix12_def, b1, b2, star_mul, star_sub, star_div₀, star_star]
    rw [Complex.star_def, ← Complex.sinh_conj, ← Complex.star_def, star_star,
      Complex.star_def, ← Complex.sinh_conj, ← Complex.star_def, star_star]; ring
  have hYraw1_eq : m12 * (b1 * r1 * Complex.sinh r1 - b2 * r2 * Complex.sinh r2) /
      (Complex.I * (ωc : ℂ)) - m11 * (Complex.cosh r1 - Complex.cosh r2) = Yraw 1 := by
    simp only [Yraw, primalYRaw_def, hmu, Complex.ofReal_one, mul_one, m11, m12, b1, b2]
    push_cast; field_simp [Complex.I_ne_zero, hωc_c]
  have hTraw1_eq : m12 * (Complex.cosh r1 - Complex.cosh r2) -
      m11 * (b2 * (Complex.sinh r1 / r1) - b1 * (Complex.sinh r2 / r2)) = Θraw 1 := by
    simp only [Θraw, primalThetaRaw_def, Complex.ofReal_one, mul_one, m11, m12, b1, b2]; ring
  have hNraw_eq : fourTermQuadVal r1 r2 (-sma11) (sma12 * (b1 * r1) / (Complex.I * (ωc : ℂ)))
        sma11 (-(sma12 * (b2 * r2) / (Complex.I * (ωc : ℂ)))) (-m11)
        (m12 * (b1 * r1) / (Complex.I * (ωc : ℂ))) m11
        (-(m12 * (b2 * r2) / (Complex.I * (ωc : ℂ)))) +
      ((1 / 20 : ℝ) : ℂ) * fourTermQuadVal r1 r2 sma12 (-(sma11 * b2 / r1)) (-sma12)
        (sma11 * b1 / r2) m12 (-(m11 * b2 / r1)) (-m12) (m11 * b1 / r2) = Nraw := by
    have hq1_arg (x y z : ℂ) :
        x * (y * z) / (Complex.I * (ωc : ℂ)) = x * 20 * y * z / (Complex.I * (ωc : ℂ) * 20) := by
      field_simp [Complex.I_ne_zero, hωc_c]
    simp only [Nraw, hmu]; push_cast; simp only [hq1_arg]; congr 1; congr 1 <;> ring
  simp only [hb1_eq, hb2_eq, hm11_eq, hm12_eq, hsma11_eq, hsma12_eq, hYraw1_eq, hTraw1_eq,
    hNraw_eq] at hp_Yraw1 hp_Theta1 hp_err5 hp_N
  have hn_r1 := norm_sub_of_pt hp_r1 (8431 / 10000) (-3459 / 50000) (1 / 100000)
  have hn_r2 := norm_sub_of_pt hp_r2 (13 / 16) (87889 / 20000) (1 / 100000)
  have hn_ch1 := norm_sub_of_pt hp_ch1 (17171 / 12500) (-409 / 6250) (1 / 100000)
  have hn_sh1 := norm_sub_of_pt hp_sh1 (94433 / 100000) (-9519 / 100000) (1 / 100000)
  have hn_ch2 := norm_sub_of_pt hp_ch2 (-527 / 1250) (-42977 / 50000) (1 / 100000)
  have hn_sh2 := norm_sub_of_pt hp_sh2 (-884 / 3125) (-25621 / 20000) (1 / 100000)
  have hn_Yraw1 := norm_sub_of_pt hp_Yraw1 (54807 / 6250) (-904557 / 100000) (1 / 20000)
  have hn_Theta1 := norm_sub_of_pt hp_Theta1 (93509 / 100000) (-430053 / 100000) (1 / 20000)
  have hn_N := norm_sub_of_pt hp_N (5423831 / 100000) (235601 / 20000) (1 / 1000)
  have hYraw1_ne : Yraw 1 ≠ 0 := ne_zero_of_norm_sub_le hn_Yraw1 (by norm_num)
  have hTheta1_ne : Θraw 1 / Yraw 1 ≠ 0 := ne_zero_of_norm_sub_le hn_Theta1 (by norm_num)
  have hN_ne : Nraw / Yraw 1 ≠ 0 := ne_zero_of_norm_sub_le hn_N (by norm_num)
  have hOrigin_ne : ((star ((m11 * (b1 - b2)) / Yraw 1)) ^ 2 *
      ((m12 * (b1 * r1 ^ 2 - b2 * r2 ^ 2) / (Complex.I * (ωc : ℂ))) / Yraw 1)).im ≠ 0 := by
    have him_le := (Complex.abs_im_le_norm _).trans hp_err5
    rw [Complex.sub_im, cLit_im] at him_le; linarith [(abs_le.mp him_le).1]
  push_cast at hn_r1 hn_r2 hn_ch1 hn_sh1 hn_ch2 hn_sh2 hn_Yraw1 hn_Theta1 hn_N
  exact ⟨hYraw1_ne, hTheta1_ne, hN_ne, hOrigin_ne,
    hn_r1, hn_r2, hn_ch1, hn_sh1, hn_ch2, hn_sh2, hn_Yraw1, hn_Theta1, hn_N⟩

/-! ### Section 4: Brouwer-Degree Existence of the Benchmark Critical Hopf Eigenpair -/

private def hopfDetAt (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  let Fc := hopfFcCenter + x 0
  let ωc := hopfWcCenter + x 1
  primalCharacteristicDet 20 (1 / 20) (1 - Fc / 20) Fc ωc (hopfRootR1 Fc ωc) (hopfRootR2 Fc ωc)

private theorem hopfDetAt_continuousOn :
    ContinuousOn hopfDetAt
      {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ hopfBallRho ∧ |x 1| ≤ hopfBallRho} := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ hopfBallRho ∧ |x 1| ≤ hopfBallRho}
  let Fc : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ hopfFcCenter + x 0
  let ωc : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ hopfWcCenter + x 1
  let r1 : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ hopfRootR1 (Fc x) (ωc x)
  let r2 : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ hopfRootR2 (Fc x) (ωc x)
  have hFc : ContinuousOn Fc S :=
    continuousOn_const.add (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousOn
  have hωc : ContinuousOn ωc S :=
    continuousOn_const.add (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousOn
  have hωc_c := Complex.continuous_ofReal.comp_continuousOn hωc
  have hdisc : ContinuousOn (fun x ↦ (((Fc x) ^ 2 : ℝ) : ℂ) - 4 * Complex.I * (ωc x : ℂ)) S :=
    (Complex.continuous_ofReal.comp_continuousOn (hFc.pow 2)).sub (continuousOn_const.mul hωc_c)
  have hsd : ContinuousOn (fun x ↦ sqrtDisc (Fc x) (ωc x)) S := by
    simp only [fun x ↦ sqrtDisc_def (Fc x) (ωc x)]
    exact continuousOn_rhpSqrt.comp hdisc fun x hx ↦ (benchmark_hopf_aff_enclosures hx.1 hx.2).1
  have hsum : ContinuousOn (fun x ↦ hopfSpectralSum (Fc x) (ωc x)) S := by
    simp only [fun x ↦ hopfSpectralSum_def (Fc x) (ωc x)]
    exact (Complex.continuous_ofReal.comp_continuousOn hFc.neg).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hωc.div_const 10)))
  have hr1 : ContinuousOn r1 S := by
    simp only [r1, fun x ↦ hopfRootR1_def (Fc x) (ωc x)]
    exact continuousOn_rhpSqrt.comp ((hsum.add hsd).div_const 2) fun x hx ↦
      (benchmark_hopf_aff_enclosures hx.1 hx.2).2.1
  have hr2 : ContinuousOn r2 S := by
    simp only [r2, fun x ↦ hopfRootR2_def (Fc x) (ωc x)]
    exact continuousOn_rhpSqrt.comp ((hsum.sub hsd).div_const 2) fun x hx ↦
      (benchmark_hopf_aff_enclosures hx.1 hx.2).2.2.1
  have hb1_eq (F W : ℝ) (r : ℂ) : primalSpectralB1 20 (1 / 20) (1 - F / 20) F W r =
      ((-F : ℝ) : ℂ) + Complex.I * ((W / 20 : ℝ) : ℂ) - r ^ 2 := by
    simp only [primalSpectralB1_def, primalSpectralZ_def, anisoMu_def]; push_cast; ring
  have hb2_eq (F W : ℝ) (r : ℂ) : primalSpectralB2 20 (1 / 20) (1 - F / 20) F W r =
      ((-F : ℝ) : ℂ) + Complex.I * ((W / 20 : ℝ) : ℂ) - r ^ 2 := by
    simp only [primalSpectralB2_def, primalSpectralZ_def, anisoMu_def]; push_cast; ring
  have hZm : ContinuousOn (fun x ↦ ((-(Fc x) : ℝ) : ℂ) + Complex.I * ((ωc x / 20 : ℝ) : ℂ)) S :=
    (Complex.continuous_ofReal.comp_continuousOn hFc.neg).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hωc.div_const 20)))
  have hb1 := hZm.sub (hr1.pow 2); have hb2 := hZm.sub (hr2.pow 2)
  have hIwc20 : ContinuousOn (fun x ↦ Complex.I * ((ωc x * (1 / 20) : ℝ) : ℂ)) S :=
    continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (hωc.mul continuousOn_const))
  have hq1 := (hr1.pow 2).neg.add hIwc20; have hq2 := (hr2.pow 2).neg.add hIwc20
  have hch1 := Complex.continuous_cosh.comp_continuousOn hr1
  have hsh1 := Complex.continuous_sinh.comp_continuousOn hr1
  have hch2 := Complex.continuous_cosh.comp_continuousOn hr2
  have hsh2 := Complex.continuous_sinh.comp_continuousOn hr2
  have hr1_ne : ∀ x ∈ S, r1 x ≠ 0 :=
    fun x hx ↦ (benchmark_hopf_aff_enclosures hx.1 hx.2).2.2.2.2.2.2.2.1
  have hr2_ne : ∀ x ∈ S, r2 x ≠ 0 :=
    fun x hx ↦ (benchmark_hopf_aff_enclosures hx.1 hx.2).2.2.2.2.2.2.2.2.1
  have hm11 : ContinuousOn (fun x ↦ primalMatrix11 (r1 x) (r2 x)) S := by
    simp only [fun x ↦ primalMatrix11_def (r1 x) (r2 x)]; exact (hr1.mul hsh1).sub (hr2.mul hsh2)
  have hm12 : ContinuousOn
      (fun x ↦ primalMatrix12 20 (1 / 20) (1 - Fc x / 20) (Fc x) (ωc x) (r1 x) (r2 x)) S := by
    simp only [fun x ↦ primalMatrix12_def 20 (1 / 20) (1 - Fc x / 20) (Fc x) (ωc x) (r1 x) (r2 x),
      hb1_eq, hb2_eq]
    exact (hb2.mul hch1).sub (hb1.mul hch2)
  have hm21 : ContinuousOn (fun x ↦ primalMatrix21 (1 / 20) (ωc x) (r1 x) (r2 x)) S := by
    simp only [fun x ↦ primalMatrix21_def (1 / 20) (ωc x) (r1 x) (r2 x),
      primalSpectralQ1_def, primalSpectralQ2_def]
    exact (hq1.mul hch1).sub (hq2.mul hch2)
  have hm22 : ContinuousOn
      (fun x ↦ primalMatrix22 20 (1 / 20) (1 - Fc x / 20) (Fc x) (ωc x) (r1 x) (r2 x)) S := by
    simp only [fun x ↦ primalMatrix22_def 20 (1 / 20) (1 - Fc x / 20) (Fc x) (ωc x) (r1 x) (r2 x),
      hb1_eq, hb2_eq, primalSpectralQ1_def, primalSpectralQ2_def]
    exact (((hb2.mul hq1).mul hsh1).div hr1 hr1_ne).sub
      (((hb1.mul hq2).mul hsh2).div hr2 hr2_ne)
  rw [show hopfDetAt = fun x : EuclideanSpace ℝ (Fin 2) ↦
      primalMatrix11 (r1 x) (r2 x) *
        primalMatrix22 20 (1 / 20) (1 - Fc x / 20) (Fc x) (ωc x) (r1 x) (r2 x) -
      primalMatrix12 20 (1 / 20) (1 - Fc x / 20) (Fc x) (ωc x) (r1 x) (r2 x) *
        primalMatrix21 (1 / 20) (ωc x) (r1 x) (r2 x) from
    funext fun x ↦ by simp only [hopfDetAt, primalCharacteristicDet_def, Fc, ωc, r1, r2]]
  exact (hm11.mul hm22).sub (hm12.mul hm21)

private theorem exists_hopf_det_zero :
    ∃ x : EuclideanSpace ℝ (Fin 2),
      |x 0| < hopfBallRho ∧ |x 1| < hopfBallRho ∧ hopfDetAt x = 0 := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| < hopfBallRho ∧ |x 1| < hopfBallRho}
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ hopfBallRho ∧ |x 1| ≤ hopfBallRho}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).abs continuous_const).inter
      (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).abs continuous_const)
  have hS_closed : IsClosed S :=
    (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).abs continuous_const).inter
      (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).abs continuous_const)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω := by
    simp only [Ω, Set.mem_ofPred_eq, PiLp.zero_apply, abs_zero, hopfBallRho_def]
    constructor <;> norm_num
  have hΩ_bdd : Bornology.IsBounded Ω := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨2 * hopfBallRho, fun x hx ↦ ?_⟩
    have hsq := EuclideanSpace.norm_sq_eq x
    rw [Fin.sum_univ_two] at hsq; simp only [Real.norm_eq_abs] at hsq
    have hρ0 : 0 ≤ hopfBallRho := by rw [hopfBallRho_def]; norm_num
    have h0 : |x.ofLp 0| ^ 2 ≤ hopfBallRho ^ 2 := by nlinarith [abs_nonneg (x.ofLp 0), hx.1]
    have h1 : |x.ofLp 1| ^ 2 ≤ hopfBallRho ^ 2 := by nlinarith [abs_nonneg (x.ofLp 1), hx.2]
    nlinarith [norm_nonneg x]
  have hcl_sub : closure Ω ⊆ S := closure_minimal (fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩) hS_closed
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    !₂[(-159 / 50000000) * (hopfDetAt x).re + (-1352853 / 100000000) * (hopfDetAt x).im,
       (-495649 / 6250000) * (hopfDetAt x).re + (-2177333 / 50000000) * (hopfDetAt x).im]
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x - F x
  let H : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦ p.2 - p.1 • φ p.2
  have hdet_re := Complex.continuous_re.comp_continuousOn hopfDetAt_continuousOn
  have hdet_im := Complex.continuous_im.comp_continuousOn hopfDetAt_continuousOn
  have hF0 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (-159 / 50000000) * (hopfDetAt x).re + (-1352853 / 100000000) * (hopfDetAt x).im) S :=
    (continuousOn_const.mul hdet_re).add (continuousOn_const.mul hdet_im)
  have hF1 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (-495649 / 6250000) * (hopfDetAt x).re + (-2177333 / 50000000) * (hopfDetAt x).im) S :=
    (continuousOn_const.mul hdet_re).add (continuousOn_const.mul hdet_im)
  have hF_cont : ContinuousOn F S :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp_continuousOn
      (hF0.matrixVecCons (hF1.matrixVecCons continuousOn_const))
  have hφ_cont : ContinuousOn φ (closure Ω) := (continuousOn_id.sub hF_cont).mono hcl_sub
  have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ closure Ω) :=
    continuousOn_snd.sub (continuousOn_fst.smul (hφ_cont.comp continuousOn_snd Set.mapsTo_snd_prod))
  have hH_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, H (t, x) ≠ 0 := by
    intro t ht x hx hzero
    have hxS : x ∈ S := hcl_sub ((hΩ_open.frontier_eq ▸ hx).1)
    have hnot : x ∉ Ω := (hΩ_open.frontier_eq ▸ hx).2
    have hxt : x = t • φ x := sub_eq_zero.mp hzero
    obtain ⟨_, _, _, hφ0, hφ1, _⟩ := benchmark_hopf_aff_enclosures hxS.1 hxS.2
    have hφ0' : |(φ x) 0| < hopfBallRho := by simpa [φ, F, hopfDetAt] using hφ0
    have hφ1' : |(φ x) 1| < hopfBallRho := by simpa [φ, F, hopfDetAt] using hφ1
    have hx0_lt : |x 0| < hopfBallRho := by
      have h0 : x 0 = t * (φ x) 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hxt
      rw [h0, abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hφ0'
    have hx1_lt : |x 1| < hopfBallRho := by
      have h1 : x 1 = t * (φ x) 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hxt
      rw [h1, abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hφ1'
    exact hnot ⟨hx0_lt, hx1_lt⟩
  have hdeg_hom := TauCeti.brouwerDegree_eq_of_homotopyOn hΩ_open hΩ_bdd hH_cont hH_ne
  have h0_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ H (0, x)) = id := funext fun x ↦ by simp [H]
  have h1_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ H (1, x)) = F := funext fun x ↦ by simp [H, φ]
  rw [h0_eq, h1_eq, TauCeti.brouwerDegree_id_of_mem hΩ_open h0_mem] at hdeg_hom
  have hdeg_ne : TauCeti.brouwerDegree F Ω 0 ≠ 0 := by rw [← hdeg_hom]; exact one_ne_zero
  obtain ⟨x, hxΩ, hFx⟩ := TauCeti.exists_mem_and_eq_of_brouwerDegree_ne_zero hdeg_ne
  refine ⟨x, hxΩ.1, hxΩ.2, benchmark_newton_matrix_injective ?_ ?_⟩
  · simpa [F, hopfDetAt] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hFx
  · simpa [F, hopfDetAt] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hFx

/-- Existence via `TauCeti.brouwerDegree` of a smooth critical primal and adjoint Cosserat Hopf
eigenpair near $(\tilde{\mathcal{F}}_{c,0}, \omega_{c,0}) = (17945/1000, 70243/1000)$ at
$\kappa = 20$ and $\tilde{\gamma}_3 = 1/20$, satisfying all nondegeneracy conditions and tight
rational enclosures on parameters, spectral roots, hyperbolic evaluations, tip values, and
$\Gamma$-weighted normalization constant $\mathcal{N}$. -/
theorem exists_benchmark_hopf_eigenpair :
    ∃ Fc ωc : ℝ,
      let nu := 1 - Fc / 20
      let r1 := hopfRootR1 Fc ωc
      let r2 := hopfRootR2 Fc ωc
      let Yraw := primalYRaw 20 (1 / 20) nu Fc ωc r1 r2
      let Θraw := primalThetaRaw 20 (1 / 20) nu Fc ωc r1 r2
      let Y : ℝ → ℂ := fun u ↦ Yraw u / Yraw 1
      let Θ : ℝ → ℂ := fun u ↦ Θraw u / Yraw 1
      let ΨY := adjointPsiYRaw 20 (1 / 20) nu Fc ωc r1 r2
      let ΨΘ := adjointPsiThetaRaw 20 (1 / 20) nu Fc ωc r1 r2
      0 < Fc ∧ Fc < 20 ∧ 0 < ωc ∧
      |Fc - hopfFcCenter| < hopfBallRho ∧
      |ωc - hopfWcCenter| < hopfBallRho ∧
      r1 ≠ 0 ∧ r2 ≠ 0 ∧ r1 ^ 2 ≠ r2 ^ 2 ∧
      0 < r1.re ∧ 0 < r2.re ∧
      primalCharacteristicDet 20 (1 / 20) nu Fc ωc r1 r2 = 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) Y ∧ ContDiff ℝ (⊤ : ℕ∞) Θ ∧
      ContDiff ℝ (⊤ : ℕ∞) ΨY ∧ ContDiff ℝ (⊤ : ℕ∞) ΨΘ ∧
      (∀ gt1 : ℝ, IsGlobalPrimalEigenmode 20 20 gt1 (1 / 20) nu Fc ωc Y Θ) ∧
      (∀ gt1 : ℝ, IsAdjointEigenmode 20 20 gt1 (1 / 20) nu Fc ωc ΨY ΨΘ) ∧
      Y 1 = 1 ∧ Θ 1 ≠ 0 ∧
      adjointNorm 1 (1 / 20) ΨY ΨΘ Y Θ ≠ 0 ∧
      ((star (deriv Θ 0)) ^ 2 * deriv Y 0).im ≠ 0 ∧
      ‖r1 - ((8431 / 10000 : ℂ) + Complex.I * (-3459 / 50000 : ℂ))‖ ≤ 1 / 100000 ∧
      ‖r2 - ((13 / 16 : ℂ) + Complex.I * (87889 / 20000 : ℂ))‖ ≤ 1 / 100000 ∧
      ‖Complex.cosh r1 - ((17171 / 12500 : ℂ) + Complex.I * (-409 / 6250 : ℂ))‖ ≤ 1 / 100000 ∧
      ‖Complex.sinh r1 - ((94433 / 100000 : ℂ) + Complex.I * (-9519 / 100000 : ℂ))‖ ≤ 1 / 100000 ∧
      ‖Complex.cosh r2 - ((-527 / 1250 : ℂ) + Complex.I * (-42977 / 50000 : ℂ))‖ ≤ 1 / 100000 ∧
      ‖Complex.sinh r2 - ((-884 / 3125 : ℂ) + Complex.I * (-25621 / 20000 : ℂ))‖ ≤ 1 / 100000 ∧
      ‖Yraw 1 - ((54807 / 6250 : ℂ) + Complex.I * (-904557 / 100000 : ℂ))‖ ≤ 1 / 20000 ∧
      ‖Θ 1 - ((93509 / 100000 : ℂ) + Complex.I * (-430053 / 100000 : ℂ))‖ ≤ 1 / 20000 ∧
      ‖adjointNorm 1 (1 / 20) ΨY ΨΘ Y Θ -
        ((5423831 / 100000 : ℂ) + Complex.I * (235601 / 20000 : ℂ))‖ ≤ 1 / 1000 := by
  obtain ⟨x, hx0, hx1, hdet⟩ := exists_hopf_det_zero
  refine ⟨hopfFcCenter + x 0, hopfWcCenter + x 1, ?_⟩
  intro nu r1 r2 Yraw Θraw Y Θ ΨY ΨΘ
  set Fc := hopfFcCenter + x 0; set ωc := hopfWcCenter + x 1
  have hx0' := abs_lt.mp hx0; have hx1' := abs_lt.mp hx1
  simp only [hopfBallRho_def] at hx0' hx1'
  have hFc_pos : 0 < Fc := by simp only [Fc, hopfFcCenter_def]; linarith
  have hFc_lt : Fc < 20 := by simp only [Fc, hopfFcCenter_def]; linarith
  have hωc_pos : 0 < ωc := by simp only [ωc, hopfWcCenter_def]; linarith
  have hFc_ball : |Fc - hopfFcCenter| < hopfBallRho := by simpa [Fc] using hx0
  have hωc_ball : |ωc - hopfWcCenter| < hopfBallRho := by simpa [ωc] using hx1
  obtain ⟨hd_slit, hz1_slit, hz2_slit, _, _, hr1_re, hr2_re, hr1_ne, hr2_ne, hr12_sq, _⟩ :=
    benchmark_hopf_aff_enclosures hx0.le hx1.le
  obtain ⟨hYraw1_ne, hTheta1_ne, hN_ne, hOrigin_ne, hn_r1, hn_r2, hn_ch1, hn_sh1, hn_ch2, hn_sh2,
      hn_Yraw1, hn_Theta1, hn_N⟩ := benchmark_hopf_point_enclosures hx0.le hx1.le
  obtain ⟨hsum, hprod⟩ := hopfRoot_sum_and_prod hd_slit hz1_slit hz2_slit
  have hmu_eq : anisoMu 20 nu Fc = 20 := by rw [anisoMu_def]; simp only [nu]; ring
  have hmu_ne : anisoMu 20 nu Fc ≠ 0 := by rw [hmu_eq]; norm_num
  have hωc_c : (ωc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωc_pos.ne'
  obtain ⟨hYraw_sm, hΘraw_sm⟩ := primalRaw_smooth 20 (1 / 20) nu Fc ωc r1 r2
  obtain ⟨hΨY_sm, hΨΘ_sm⟩ := adjointRaw_smooth 20 (1 / 20) nu Fc ωc r1 r2
  have hprim : ∀ gt1 : ℝ, IsGlobalPrimalEigenmode 20 20 gt1 (1 / 20) nu Fc ωc Y Θ := fun gt1 ↦
    isGlobalPrimalEigenmode_div_const (by norm_num) (Yraw 1)
      (isGlobalPrimalEigenmode_of_det_eq_zero 20 (by norm_num) (by norm_num) hωc_pos.ne' hmu_ne
        hr1_ne hr2_ne hsum hprod hdet gt1)
  have hadj : ∀ gt1 : ℝ, IsAdjointEigenmode 20 20 gt1 (1 / 20) nu Fc ωc ΨY ΨΘ :=
    isAdjointEigenmode_of_det_eq_zero 20 (by norm_num) (by norm_num) hωc_pos.ne' hmu_ne
      hr1_ne hr2_ne hsum hprod hdet
  set m11 := primalMatrix11 r1 r2; set m12 := primalMatrix12 20 (1 / 20) nu Fc ωc r1 r2
  set b1 := primalSpectralB1 20 (1 / 20) nu Fc ωc r1
  set b2 := primalSpectralB2 20 (1 / 20) nu Fc ωc r2
  set sma11 := star (adjointMatrix11 20 (1 / 20) nu Fc ωc r1 r2)
  set sma12 := star (adjointMatrix12 20 (1 / 20) nu Fc ωc r1 r2)
  let yc1 := -(sma11 * ((anisoMu 20 nu Fc : ℂ) / 20))
  let ys1 := sma12 * 20 * b1 * r1 / (Complex.I * (ωc : ℂ) * (anisoMu 20 nu Fc : ℂ))
  let yc2 := sma11 * ((anisoMu 20 nu Fc : ℂ) / 20)
  let ys2 := -(sma12 * 20 * b2 * r2 / (Complex.I * (ωc : ℂ) * (anisoMu 20 nu Fc : ℂ)))
  let yd1 := -(m11 * ((anisoMu 20 nu Fc : ℂ) / 20))
  let yt1 := m12 * 20 * b1 * r1 / (Complex.I * (ωc : ℂ) * (anisoMu 20 nu Fc : ℂ))
  let yd2 := m11 * ((anisoMu 20 nu Fc : ℂ) / 20)
  let yt2 := -(m12 * 20 * b2 * r2 / (Complex.I * (ωc : ℂ) * (anisoMu 20 nu Fc : ℂ)))
  have hN_eq : adjointNorm 1 (1 / 20) ΨY ΨΘ Y Θ =
      (fourTermQuadVal r1 r2 yc1 ys1 yc2 ys2 yd1 yt1 yd2 yt2 +
        ((1 / 20 : ℝ) : ℂ) * fourTermQuadVal r1 r2
          sma12 (-(sma11 * b2 / r1)) (-sma12) (sma11 * b1 / r2)
          m12 (-(m11 * b2 / r1)) (-m12) (m11 * b1 / r2)) / Yraw 1 := by
    have hc_mu : star (anisoMu 20 nu Fc : ℂ) = (anisoMu 20 nu Fc : ℂ) := Complex.conj_ofReal _
    have hc_ωc : star (ωc : ℂ) = (ωc : ℂ) := Complex.conj_ofReal ωc
    have hc_I : star Complex.I = -Complex.I := by simp
    have hI_Y : IntervalIntegrable (fun u ↦ star (ΨY u) * Yraw u) MeasureTheory.volume 0 1 :=
      (hΨY_sm.continuous.star.mul hYraw_sm.continuous).intervalIntegrable 0 1
    have hI_Θ : IntervalIntegrable (fun u ↦ ((1 / 20 : ℝ) : ℂ) * (star (ΨΘ u) * Θraw u))
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul (hΨΘ_sm.continuous.star.mul hΘraw_sm.continuous)).intervalIntegrable 0 1
    rw [adjointNorm_def, show (fun u ↦ ((1 : ℝ) : ℂ) * star (ΨY u) * Y u +
          ((1 / 20 : ℝ) : ℂ) * star (ΨΘ u) * Θ u) =
        fun u ↦ (star (ΨY u) * Yraw u + ((1 / 20 : ℝ) : ℂ) * (star (ΨΘ u) * Θraw u)) / Yraw 1
        by ext u; simp only [Y, Θ, Complex.ofReal_one, one_mul]; ring,
      intervalIntegral.integral_div, intervalIntegral.integral_add hI_Y hI_Θ,
      intervalIntegral.integral_const_mul]
    have hIY : (∫ u in (0 : ℝ)..1, star (ΨY u) * Yraw u) =
        fourTermQuadVal r1 r2 yc1 ys1 yc2 ys2 yd1 yt1 yd2 yt2 := by
      rw [show (fun u ↦ star (ΨY u) * Yraw u) =
          fun u ↦ fourTerm r1 r2 yc1 ys1 yc2 ys2 u * fourTerm r1 r2 yd1 yt1 yd2 yt2 u by
        ext u
        rw [show ΨY = adjointPsiYRaw 20 (1 / 20) nu Fc ωc r1 r2 from rfl,
          show Yraw = primalYRaw 20 (1 / 20) nu Fc ωc r1 r2 from rfl,
          adjointPsiYRaw_eq_fourTerm, primalYRaw_eq_fourTerm, star_fourTerm]
        simp only [star_neg, star_mul, star_div₀, star_star, hc_mu, hc_ωc, star_ofNat, hc_I,
          Complex.ofReal_ofNat, fourTerm, yc1, ys1, yc2, ys2, yd1, yt1, yd2, yt2,
          sma11, sma12, m11, m12, b1, b2]; ring]
      exact integral_fourTerm_mul hr1_ne hr2_ne hr12_sq _ _ _ _ _ _ _ _
    have hIΘ : (∫ u in (0 : ℝ)..1, star (ΨΘ u) * Θraw u) =
        fourTermQuadVal r1 r2 sma12 (-(sma11 * b2 / r1)) (-sma12) (sma11 * b1 / r2)
          m12 (-(m11 * b2 / r1)) (-m12) (m11 * b1 / r2) := by
      rw [show (fun u ↦ star (ΨΘ u) * Θraw u) = fun u ↦
          fourTerm r1 r2 sma12 (-(sma11 * b2 / r1)) (-sma12) (sma11 * b1 / r2) u *
          fourTerm r1 r2 m12 (-(m11 * b2 / r1)) (-m12) (m11 * b1 / r2) u by
        ext u
        rw [show ΨΘ = adjointPsiThetaRaw 20 (1 / 20) nu Fc ωc r1 r2 from rfl,
          show Θraw = primalThetaRaw 20 (1 / 20) nu Fc ωc r1 r2 from rfl,
          adjointPsiThetaRaw_eq_fourTerm, primalThetaRaw_eq_fourTerm, star_fourTerm]
        simp only [star_neg, star_mul, star_div₀, star_star, fourTerm,
          sma11, sma12, m11, m12, b1, b2]; ring]
      exact integral_fourTerm_mul hr1_ne hr2_ne hr12_sq _ _ _ _ _ _ _ _
    rw [hIY, hIΘ]
  have hr1' : r1 ≠ 0 := hr1_ne; have hr2' : r2 ≠ 0 := hr2_ne
  have hdΘ0 : deriv Θ 0 = (m11 * (b1 - b2)) / Yraw 1 := by
    rw [show Θ = fun u ↦ Θraw u / Yraw 1 from rfl, deriv_div_const]; congr 1
    rw [show Θraw = primalThetaRaw 20 (1 / 20) nu Fc ωc r1 r2 from rfl,
      primalThetaRaw_eq_fourTerm, deriv_fourTerm, fourTerm_zero]
    dsimp only [m11, b1, b2]; field_simp [hr1', hr2']; ring
  have hdY0 : deriv Y 0 =
      (m12 * (b1 * r1 ^ 2 - b2 * r2 ^ 2) / (Complex.I * (ωc : ℂ))) / Yraw 1 := by
    rw [show Y = fun u ↦ Yraw u / Yraw 1 from rfl, deriv_div_const]; congr 1
    rw [show Yraw = primalYRaw 20 (1 / 20) nu Fc ωc r1 r2 from rfl,
      primalYRaw_eq_fourTerm, deriv_fourTerm, fourTerm_zero, hmu_eq]
    simp only [Complex.ofReal_ofNat, m12, b1, b2]; field_simp [Complex.I_ne_zero, hωc_c]; ring
  refine ⟨hFc_pos, hFc_lt, hωc_pos, hFc_ball, hωc_ball, hr1_ne, hr2_ne, hr12_sq, hr1_re, hr2_re,
    hdet, hYraw_sm.div_const _, hΘraw_sm.div_const _, hΨY_sm, hΨΘ_sm, hprim, hadj,
    div_self hYraw1_ne, hTheta1_ne, ?_, ?_, hn_r1, hn_r2, hn_ch1, hn_sh1, hn_ch2, hn_sh2,
    hn_Yraw1, hn_Theta1, ?_⟩
  · rw [hN_eq]; exact hN_ne
  · rw [hdΘ0, hdY0]; exact hOrigin_ne
  · rw [hN_eq]; exact hn_N

end

end Papers.arxiv_2605_14702
