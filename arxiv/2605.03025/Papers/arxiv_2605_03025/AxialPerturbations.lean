module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shauvik Biswas, "Can wormholes have
   vanishing Love numbers?", arXiv:2605.03025 (v2), https://arxiv.org/abs/2605.03025v2, DOI:
   https://doi.org/10.1103/z8hm-fvx3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2605_03025.AxialMetricFamily
public import Papers.arxiv_2605_03025.AxialMetricVariation
public import Papers.arxiv_2605_03025.SpacetimeGeometry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2605_03025.WormholeCurvature

/-!
# Axial Gravitational Perturbations and Harmonic Mode Einstein Variations

Formalizes the axial metric harmonic expansion and linearized Einstein tensor components in
Section 3 (`\label{sec-3}`, `main.tex:112–154`) of Shauvik Biswas, *"Can wormholes have vanishing
Love numbers?"*, `arXiv:2605.03025v2`:

- Polar spherical harmonic factor `axialAngularFactor l θ = sin θ (d/dθ) P_l(cos θ)` using
  `Polynomial.legendre` and `Real.assocLegendre` from
  `PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre`.
- Complex harmonic mode functions `modePert l ω h` (`\label{components-h-mu-nu}`,
  `main.tex:131–134`), bridging real and imaginary parts to `axialMetricFamily` and deriving exact
  mode formulas for `δR_{rφ}`, `δG_{tφ}` (`\label{G-t-phi}`, `main.tex:145–149`), and `δG_{θφ}`
  (`main.tex:151–154`).

## Source correspondence

`main.tex` (`arXiv:2605.03025v2`), Section 3 (`\label{sec-3}`,
`main.tex:131–154`).

## Source notes

`\label{G-r-Phi}` (`main.tex:139–144`) writes `δG_{rφ} = δR_{rφ} - R δg_{rφ}` without the `1/2`
factor and expands `R` with `1/g` and altered derivative signs; the exact variation proven here is
`δG_{rφ} = δR_{rφ} - (1/2) R^{(0)} h_{rφ}` (see `ErrataCounterexamples.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_03025

open Bundle CovariantDerivative Filter Module Set TopologicalSpace TauCeti.Manifold
open scoped ContDiff Manifold Matrix Topology

/-! ### 1. Polar Legendre Angular Factor (`\label{components-h-mu-nu}`, `main.tex:131–154`) -/

/-- Polar derivative `d/dθ [P_l(cos θ)]` of the classical Legendre polynomial `P_l`. -/
def legendrePolarDeriv (l : ℕ) (θ : ℝ) : ℝ :=
  deriv (fun α ↦ (Polynomial.legendre l).eval (Real.cos α)) θ

theorem legendrePolarDeriv_def (l : ℕ) (θ : ℝ) :
    legendrePolarDeriv l θ =
      deriv (fun α ↦ (Polynomial.legendre l).eval (Real.cos α)) θ := by
  rfl

theorem hasDerivAt_legendre_cos (l : ℕ) (θ : ℝ) :
    HasDerivAt (fun α ↦ (Polynomial.legendre l).eval (Real.cos α))
      (-Real.sin θ * (Polynomial.derivative (Polynomial.legendre l)).eval (Real.cos θ)) θ := by
  have hp := (Polynomial.legendre l).hasDerivAt (Real.cos θ)
  exact (hp.comp θ (Real.hasDerivAt_cos θ)).congr_deriv (by ring)

theorem legendrePolarDeriv_eq (l : ℕ) (θ : ℝ) :
    legendrePolarDeriv l θ =
      -Real.sin θ * (Polynomial.derivative (Polynomial.legendre l)).eval (Real.cos θ) :=
  (hasDerivAt_legendre_cos l θ).deriv

/-- On `[0, π]`, `legendrePolarDeriv l θ` coincides with Condon–Shortley `P_l¹(cos θ)`. -/
theorem legendrePolarDeriv_eq_assocLegendre {l : ℕ} {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    legendrePolarDeriv l θ = Real.assocLegendre l 1 (Real.cos θ) := by
  rw [legendrePolarDeriv_eq, Real.assocLegendre_cos l 1 hθ]
  simp

/-- Smooth axial angular harmonic factor `S_l(θ) = sin θ (d/dθ)[P_l(cos θ)]` appearing in
`h_{tφ}` and `h_{rφ}` (`\label{components-h-mu-nu}`, `main.tex:131–134`). -/
def axialAngularFactor (l : ℕ) (θ : ℝ) : ℝ :=
  Real.sin θ * legendrePolarDeriv l θ

theorem axialAngularFactor_def (l : ℕ) (θ : ℝ) :
    axialAngularFactor l θ = Real.sin θ * legendrePolarDeriv l θ := by
  rfl

theorem axialAngularFactor_eq (l : ℕ) (θ : ℝ) :
    axialAngularFactor l θ =
      -(Real.sin θ ^ 2) * (Polynomial.derivative (Polynomial.legendre l)).eval (Real.cos θ) := by
  rw [axialAngularFactor_def, legendrePolarDeriv_eq]
  ring

private lemma contDiff_polynomial_eval (p : Polynomial ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ ↦ p.eval x) := by
  have h : (fun x : ℝ ↦ p.eval x) =
      fun x ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i := by
    funext x; exact Polynomial.eval_eq_sum_range (p := p) x
  rw [h]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

theorem contDiff_axialAngularFactor (l : ℕ) : ContDiff ℝ ∞ (axialAngularFactor l) := by
  have hfn : axialAngularFactor l = fun θ ↦
      -(Real.sin θ ^ 2) * (Polynomial.derivative (Polynomial.legendre l)).eval (Real.cos θ) :=
    funext (axialAngularFactor_eq l)
  rw [hfn]
  have hp := contDiff_polynomial_eval (Polynomial.derivative (Polynomial.legendre l))
  exact ((Real.contDiff_sin.pow 2).neg).mul (hp.comp Real.contDiff_cos)

theorem hasDerivAt_axialAngularFactor (l : ℕ) (θ : ℝ) :
    HasDerivAt (axialAngularFactor l)
      (-((l : ℝ) * ((l : ℝ) + 1)) * Real.sin θ * (Polynomial.legendre l).eval (Real.cos θ)) θ := by
  have hfn : axialAngularFactor l = fun α ↦
      -(1 - Real.cos α ^ 2) *
        (Polynomial.derivative (Polynomial.legendre l)).eval (Real.cos α) := by
    funext α
    rw [axialAngularFactor_eq, show 1 - Real.cos α ^ 2 = Real.sin α ^ 2 by
      linarith [Real.sin_sq_add_cos_sq α]]
  rw [hfn]
  have h1 : HasDerivAt (fun α ↦ -(1 - Real.cos α ^ 2)) (-(2 * Real.cos θ * Real.sin θ)) θ := by
    have hc := (hasDerivAt_pow 2 (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
    exact ((hasDerivAt_const θ (1 : ℝ)).fun_sub hc).neg.congr_deriv (by ring)
  have h2 : HasDerivAt (fun α ↦ (Polynomial.derivative (Polynomial.legendre l)).eval (Real.cos α))
      ((Polynomial.derivative (Polynomial.derivative (Polynomial.legendre l))).eval (Real.cos θ) *
        (-Real.sin θ)) θ :=
    ((Polynomial.derivative (Polynomial.legendre l)).hasDerivAt (Real.cos θ)).comp θ
      (Real.hasDerivAt_cos θ)
  refine (h1.fun_mul h2).congr_deriv ?_
  have hode := Polynomial.iterate_derivative_legendre_eval_ode l 0 (Real.cos θ)
  simp only [Function.iterate_zero, id_eq, Function.iterate_one, Nat.cast_zero, zero_add,
    mul_one, sub_zero] at hode
  rw [Function.iterate_succ_apply', Function.iterate_one] at hode
  linear_combination Real.sin θ * hode

theorem hasDerivAt_deriv_axialAngularFactor (l : ℕ) (θ : ℝ) :
    HasDerivAt (deriv (axialAngularFactor l))
      (-((l : ℝ) * ((l : ℝ) + 1)) *
        (Real.cos θ * (Polynomial.legendre l).eval (Real.cos θ) + axialAngularFactor l θ)) θ := by
  have hd : deriv (axialAngularFactor l) = fun α ↦
      -((l : ℝ) * ((l : ℝ) + 1)) * (Real.sin α * (Polynomial.legendre l).eval (Real.cos α)) := by
    funext α
    rw [(hasDerivAt_axialAngularFactor l α).deriv]
    ring
  rw [hd]
  have hp : HasDerivAt (fun α ↦ Real.sin α * (Polynomial.legendre l).eval (Real.cos α))
      (Real.cos θ * (Polynomial.legendre l).eval (Real.cos θ) +
        Real.sin θ *
          (-Real.sin θ * (Polynomial.derivative (Polynomial.legendre l)).eval (Real.cos θ))) θ :=
    (Real.hasDerivAt_sin θ).fun_mul (hasDerivAt_legendre_cos l θ)
  refine (hp.const_mul (-((l : ℝ) * ((l : ℝ) + 1)))).congr_deriv ?_
  rw [axialAngularFactor_eq]
  ring

/-- Angular Sturm–Liouville ODE satisfied by `S_l(θ) = sin θ dP_l/dθ`:
`S_l''(θ) - cot θ S_l'(θ) = -l(l+1) S_l(θ)`. -/
theorem axialAngularFactor_ode (l : ℕ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    deriv (deriv (axialAngularFactor l)) θ -
        (Real.cos θ / Real.sin θ) * deriv (axialAngularFactor l) θ =
      -((l : ℝ) * ((l : ℝ) + 1)) * axialAngularFactor l θ := by
  rw [(hasDerivAt_deriv_axialAngularFactor l θ).deriv,
    (hasDerivAt_axialAngularFactor l θ).deriv]
  field_simp [hsin]
  ring

/-- Angular `θφ` identity (`main.tex:151–154`):
`S_l'(θ) - 2 cot θ S_l(θ) = -(l(l+1) sin θ P_l(cos θ) + 2 cos θ dP_l/dθ)`. -/
theorem deriv_axialAngularFactor_sub_two_cot (l : ℕ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    deriv (axialAngularFactor l) θ - 2 * (Real.cos θ / Real.sin θ) * axialAngularFactor l θ =
      -(((l : ℝ) * ((l : ℝ) + 1)) * Real.sin θ * (Polynomial.legendre l).eval (Real.cos θ) +
        2 * Real.cos θ * legendrePolarDeriv l θ) := by
  rw [(hasDerivAt_axialAngularFactor l θ).deriv, axialAngularFactor_def]
  field_simp [hsin]
  ring

/-- Concrete nonvanishing witness `S_2(π / 4) = -3 √2 / 4 ≠ 0`. -/
theorem axialAngularFactor_two_pi_div_four :
    axialAngularFactor 2 (Real.pi / 4) = -(3 * Real.sqrt 2 / 4) := by
  rw [axialAngularFactor_eq]
  simp only [Polynomial.legendre_two, Polynomial.derivative_sub, Polynomial.derivative_C_mul,
    Polynomial.derivative_X_sq, Polynomial.derivative_C, sub_zero, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hsq]
  linear_combination -(3 / 8 : ℝ) * hcube

theorem axialAngularFactor_two_pi_div_four_ne_zero :
    axialAngularFactor 2 (Real.pi / 4) ≠ 0 := by
  rw [axialAngularFactor_two_pi_div_four]
  have hpos : 0 < Real.sqrt 2 := by positivity
  linarith

/-! ### 2. Complex Harmonic Modes and Perturbed Einstein Components (`main.tex:131–154`) -/

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

/-- Separable product `a (x 0) * b (x 1) * c (x 2)` of time, radial, and polar functions on `E4`. -/
def sepProd3 (a b c : ℝ → ℂ) (x : E4) : ℂ := a (x 0) * b (x 1) * c (x 2)

theorem sepProd3_def (a b c : ℝ → ℂ) (x : E4) :
    sepProd3 a b c x = a (x 0) * b (x 1) * c (x 2) := by
  rfl

private lemma coord_contDiffAt (k : Fin 4) (x : E4) :
    ContDiffAt ℝ ∞ (fun z : E4 ↦ z k) x := by
  have hc : (fun z : E4 ↦ z k) = coordCLM k := funext fun z ↦ (coordCLM_apply k z).symm
  rw [hc]
  exact (coordCLM k).contDiff.contDiffAt

private lemma contDiffAt_sepProd3 {a b c : ℝ → ℂ} {x : E4}
    (ha : ContDiffAt ℝ ∞ a (x 0)) (hb : ContDiffAt ℝ ∞ b (x 1))
    (hc : ContDiffAt ℝ ∞ c (x 2)) :
    ContDiffAt ℝ ∞ (sepProd3 a b c) x :=
  ((ha.comp x (coord_contDiffAt 0 x)).mul (hb.comp x (coord_contDiffAt 1 x))).mul
    (hc.comp x (coord_contDiffAt 2 x))

private lemma hasFDerivAt_coord (k : Fin 4) (x : E4) :
    HasFDerivAt (fun z : E4 ↦ z k) (coordCLM k) x := by
  have hc : (fun z : E4 ↦ z k) = coordCLM k := funext fun z ↦ (coordCLM_apply k z).symm
  rw [hc]
  exact (coordCLM k).hasFDerivAt

private lemma hasFDerivAt_sepProd3 {a b c : ℝ → ℂ} {a' b' c' : ℂ} {x : E4}
    (ha : HasDerivAt a a' (x 0)) (hb : HasDerivAt b b' (x 1)) (hc : HasDerivAt c c' (x 2)) :
    HasFDerivAt (sepProd3 a b c)
      ((b (x 1) * c (x 2)) • (Complex.ofRealCLM.comp (coordCLM 0)).smulRight a' +
        (a (x 0) * c (x 2)) • (Complex.ofRealCLM.comp (coordCLM 1)).smulRight b' +
        (a (x 0) * b (x 1)) • (Complex.ofRealCLM.comp (coordCLM 2)).smulRight c') x := by
  have h0 : HasFDerivAt (fun z : E4 ↦ a (z 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ a').comp (coordCLM 0)) x :=
    ha.hasFDerivAt.comp x (hasFDerivAt_coord 0 x)
  have h1 : HasFDerivAt (fun z : E4 ↦ b (z 1))
      ((ContinuousLinearMap.toSpanSingleton ℝ b').comp (coordCLM 1)) x :=
    hb.hasFDerivAt.comp x (hasFDerivAt_coord 1 x)
  have h2 : HasFDerivAt (fun z : E4 ↦ c (z 2))
      ((ContinuousLinearMap.toSpanSingleton ℝ c').comp (coordCLM 2)) x :=
    hc.hasFDerivAt.comp x (hasFDerivAt_coord 2 x)
  have hmul := (h0.mul h1).mul h2
  refine hmul.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply,
    coordCLM_apply, Complex.ofRealCLM_apply, Complex.real_smul, Pi.mul_apply]
  ring

private lemma fderiv_sepProd3_apply {a b c : ℝ → ℂ} {a' b' c' : ℂ} {x : E4}
    (ha : HasDerivAt a a' (x 0)) (hb : HasDerivAt b b' (x 1)) (hc : HasDerivAt c c' (x 2))
    (q : Fin 4) :
    fderiv ℝ (sepProd3 a b c) x (e4Basis q) =
      if q = 0 then a' * b (x 1) * c (x 2)
      else if q = 1 then a (x 0) * b' * c (x 2)
      else if q = 2 then a (x 0) * b (x 1) * c'
      else 0 := by
  rw [(hasFDerivAt_sepProd3 ha hb hc).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, coordCLM_apply, e4Basis_apply, Complex.ofRealCLM_apply]
  fin_cases q <;> simp <;> ring

private lemma coordDeriv_re_sepProd3 {a b c : ℝ → ℂ} {a' b' c' : ℂ} {x : E4}
    (ha : HasDerivAt a a' (x 0)) (hb : HasDerivAt b b' (x 1)) (hc : HasDerivAt c c' (x 2))
    (q : Fin 4) :
    coordDeriv (fun z ↦ (sepProd3 a b c z).re) x q =
      (if q = 0 then a' * b (x 1) * c (x 2)
       else if q = 1 then a (x 0) * b' * c (x 2)
       else if q = 2 then a (x 0) * b (x 1) * c'
       else 0).re := by
  have hre : HasFDerivAt (fun z ↦ (sepProd3 a b c z).re)
      (Complex.reCLM.comp (fderiv ℝ (sepProd3 a b c) x)) x :=
    Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_sepProd3 ha hb hc).differentiableAt.hasFDerivAt
  rw [coordDeriv_def, hre.fderiv, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    fderiv_sepProd3_apply ha hb hc q]

private lemma coordDeriv_im_sepProd3 {a b c : ℝ → ℂ} {a' b' c' : ℂ} {x : E4}
    (ha : HasDerivAt a a' (x 0)) (hb : HasDerivAt b b' (x 1)) (hc : HasDerivAt c c' (x 2))
    (q : Fin 4) :
    coordDeriv (fun z ↦ (sepProd3 a b c z).im) x q =
      (if q = 0 then a' * b (x 1) * c (x 2)
       else if q = 1 then a (x 0) * b' * c (x 2)
       else if q = 2 then a (x 0) * b (x 1) * c'
       else 0).im := by
  have him : HasFDerivAt (fun z ↦ (sepProd3 a b c z).im)
      (Complex.imCLM.comp (fderiv ℝ (sepProd3 a b c) x)) x :=
    Complex.imCLM.hasFDerivAt.comp x (hasFDerivAt_sepProd3 ha hb hc).differentiableAt.hasFDerivAt
  rw [coordDeriv_def, him.fderiv, ContinuousLinearMap.comp_apply, Complex.imCLM_apply,
    fderiv_sepProd3_apply ha hb hc q]

private lemma coordDeriv_sepProd3_nhds_re_im {a b c : ℝ → ℂ} {x : E4}
    (ha : ContDiffAt ℝ ∞ a (x 0)) (hb : ContDiffAt ℝ ∞ b (x 1))
    (hc : ContDiffAt ℝ ∞ c (x 2)) (q : Fin 4) :
    ∀ᶠ z in 𝓝 x,
      coordDeriv (fun w ↦ (sepProd3 a b c w).re) z q =
        (if q = 0 then deriv a (z 0) * b (z 1) * c (z 2)
         else if q = 1 then a (z 0) * deriv b (z 1) * c (z 2)
         else if q = 2 then a (z 0) * b (z 1) * deriv c (z 2)
         else 0).re ∧
      coordDeriv (fun w ↦ (sepProd3 a b c w).im) z q =
        (if q = 0 then deriv a (z 0) * b (z 1) * c (z 2)
         else if q = 1 then a (z 0) * deriv b (z 1) * c (z 2)
         else if q = 2 then a (z 0) * b (z 1) * deriv c (z 2)
         else 0).im := by
  have ha_ev : ∀ᶠ t in 𝓝 (x 0), ContDiffAt ℝ (1 : ℕ∞ω) a t :=
    (ha.of_le (by simp)).eventually (by simp)
  have hb_ev : ∀ᶠ t in 𝓝 (x 1), ContDiffAt ℝ (1 : ℕ∞ω) b t :=
    (hb.of_le (by simp)).eventually (by simp)
  have hc_ev : ∀ᶠ t in 𝓝 (x 2), ContDiffAt ℝ (1 : ℕ∞ω) c t :=
    (hc.of_le (by simp)).eventually (by simp)
  filter_upwards [(coord_contDiffAt 0 x).continuousAt.eventually ha_ev,
    (coord_contDiffAt 1 x).continuousAt.eventually hb_ev,
    (coord_contDiffAt 2 x).continuousAt.eventually hc_ev] with z hza hzb hzc
  have hda : HasDerivAt a (deriv a (z 0)) (z 0) := (hza.differentiableAt (by simp)).hasDerivAt
  have hdb : HasDerivAt b (deriv b (z 1)) (z 1) := (hzb.differentiableAt (by simp)).hasDerivAt
  have hdc : HasDerivAt c (deriv c (z 2)) (z 2) := (hzc.differentiableAt (by simp)).hasDerivAt
  exact ⟨coordDeriv_re_sepProd3 hda hdb hdc q, coordDeriv_im_sepProd3 hda hdb hdc q⟩

private lemma deriv_of_contDiffAt {f : ℝ → ℂ} {t : ℝ} (hf : ContDiffAt ℝ ∞ f t) :
    HasDerivAt (deriv f) (deriv (deriv f) t) t := by
  have h : ContDiffAt ℝ (1 : ℕ∞ω) (deriv f) t := hf.derivWithin (by simp)
  exact (h.differentiableAt (by simp)).hasDerivAt

private lemma coordHess_sepProd3_re_im {a b c : ℝ → ℂ} {x : E4}
    (ha : ContDiffAt ℝ ∞ a (x 0)) (hb : ContDiffAt ℝ ∞ b (x 1))
    (hc : ContDiffAt ℝ ∞ c (x 2)) (m q : Fin 4) :
    coordHess (fun w ↦ (sepProd3 a b c w).re) x m q =
      ((if q = 0 then
          if m = 0 then deriv (deriv a) (x 0) * b (x 1) * c (x 2)
          else if m = 1 then deriv a (x 0) * deriv b (x 1) * c (x 2)
          else if m = 2 then deriv a (x 0) * b (x 1) * deriv c (x 2)
          else 0
        else if q = 1 then
          if m = 0 then deriv a (x 0) * deriv b (x 1) * c (x 2)
          else if m = 1 then a (x 0) * deriv (deriv b) (x 1) * c (x 2)
          else if m = 2 then a (x 0) * deriv b (x 1) * deriv c (x 2)
          else 0
        else if q = 2 then
          if m = 0 then deriv a (x 0) * b (x 1) * deriv c (x 2)
          else if m = 1 then a (x 0) * deriv b (x 1) * deriv c (x 2)
          else if m = 2 then a (x 0) * b (x 1) * deriv (deriv c) (x 2)
          else 0
        else 0)).re ∧
    coordHess (fun w ↦ (sepProd3 a b c w).im) x m q =
      ((if q = 0 then
          if m = 0 then deriv (deriv a) (x 0) * b (x 1) * c (x 2)
          else if m = 1 then deriv a (x 0) * deriv b (x 1) * c (x 2)
          else if m = 2 then deriv a (x 0) * b (x 1) * deriv c (x 2)
          else 0
        else if q = 1 then
          if m = 0 then deriv a (x 0) * deriv b (x 1) * c (x 2)
          else if m = 1 then a (x 0) * deriv (deriv b) (x 1) * c (x 2)
          else if m = 2 then a (x 0) * deriv b (x 1) * deriv c (x 2)
          else 0
        else if q = 2 then
          if m = 0 then deriv a (x 0) * b (x 1) * deriv c (x 2)
          else if m = 1 then a (x 0) * deriv b (x 1) * deriv c (x 2)
          else if m = 2 then a (x 0) * b (x 1) * deriv (deriv c) (x 2)
          else 0
        else 0)).im := by
  have hev := coordDeriv_sepProd3_nhds_re_im ha hb hc q
  have hda : HasDerivAt a (deriv a (x 0)) (x 0) := (ha.differentiableAt (by simp)).hasDerivAt
  have hdb : HasDerivAt b (deriv b (x 1)) (x 1) := (hb.differentiableAt (by simp)).hasDerivAt
  have hdc : HasDerivAt c (deriv c (x 2)) (x 2) := (hc.differentiableAt (by simp)).hasDerivAt
  have hda2 := deriv_of_contDiffAt ha
  have hdb2 := deriv_of_contDiffAt hb
  have hdc2 := deriv_of_contDiffAt hc
  have hev_re : (fun w ↦ coordDeriv (fun z ↦ (sepProd3 a b c z).re) w q) =ᶠ[𝓝 x]
      if q = 0 then fun w ↦ (sepProd3 (deriv a) b c w).re
      else if q = 1 then fun w ↦ (sepProd3 a (deriv b) c w).re
      else if q = 2 then fun w ↦ (sepProd3 a b (deriv c) w).re
      else fun _ ↦ 0 := by
    refine hev.mono fun z hz ↦ ?_
    rcases fin4_cases q with rfl | rfl | rfl | rfl <;> exact hz.1
  have hev_im : (fun w ↦ coordDeriv (fun z ↦ (sepProd3 a b c z).im) w q) =ᶠ[𝓝 x]
      if q = 0 then fun w ↦ (sepProd3 (deriv a) b c w).im
      else if q = 1 then fun w ↦ (sepProd3 a (deriv b) c w).im
      else if q = 2 then fun w ↦ (sepProd3 a b (deriv c) w).im
      else fun _ ↦ 0 := by
    refine hev.mono fun z hz ↦ ?_
    rcases fin4_cases q with rfl | rfl | rfl | rfl <;> exact hz.2
  rw [coordHess_def, coordHess_def]
  change fderiv ℝ (fun w ↦ coordDeriv (fun z ↦ (sepProd3 a b c z).re) w q) x (e4Basis m) = _ ∧
    fderiv ℝ (fun w ↦ coordDeriv (fun z ↦ (sepProd3 a b c z).im) w q) x (e4Basis m) = _
  rw [hev_re.fderiv_eq, hev_im.fderiv_eq]
  rcases fin4_cases q with rfl | rfl | rfl | rfl
  · exact ⟨coordDeriv_re_sepProd3 hda2 hdb hdc m, coordDeriv_im_sepProd3 hda2 hdb hdc m⟩
  · exact ⟨coordDeriv_re_sepProd3 hda hdb2 hdc m, coordDeriv_im_sepProd3 hda hdb2 hdc m⟩
  · exact ⟨coordDeriv_re_sepProd3 hda hdb hdc2 m, coordDeriv_im_sepProd3 hda hdb hdc2 m⟩
  · simp

/-- Complexified coordinate first derivative `∂_q w(x)`. -/
def coordDerivC (w : E4 → ℂ) (x : E4) (q : Fin 4) : ℂ :=
  (coordDeriv (fun z ↦ (w z).re) x q : ℂ) + Complex.I * (coordDeriv (fun z ↦ (w z).im) x q : ℂ)

/-- Complexified coordinate second derivative `∂_m ∂_q w(x)`. -/
def coordHessC (w : E4 → ℂ) (x : E4) (m q : Fin 4) : ℂ :=
  (coordHess (fun z ↦ (w z).re) x m q : ℂ) +
    Complex.I * (coordHess (fun z ↦ (w z).im) x m q : ℂ)

private lemma complex_re_add_I_im (z : ℂ) : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
  simpa [mul_comm] using Complex.re_add_im z

private lemma coordDerivC_sepProd3 {a b c : ℝ → ℂ} {x : E4}
    (ha : ContDiffAt ℝ ∞ a (x 0)) (hb : ContDiffAt ℝ ∞ b (x 1))
    (hc : ContDiffAt ℝ ∞ c (x 2)) (q : Fin 4) :
    coordDerivC (sepProd3 a b c) x q =
      if q = 0 then deriv a (x 0) * b (x 1) * c (x 2)
      else if q = 1 then a (x 0) * deriv b (x 1) * c (x 2)
      else if q = 2 then a (x 0) * b (x 1) * deriv c (x 2)
      else 0 := by
  have hda : HasDerivAt a (deriv a (x 0)) (x 0) := (ha.differentiableAt (by simp)).hasDerivAt
  have hdb : HasDerivAt b (deriv b (x 1)) (x 1) := (hb.differentiableAt (by simp)).hasDerivAt
  have hdc : HasDerivAt c (deriv c (x 2)) (x 2) := (hc.differentiableAt (by simp)).hasDerivAt
  rw [coordDerivC, coordDeriv_re_sepProd3 hda hdb hdc q, coordDeriv_im_sepProd3 hda hdb hdc q,
    complex_re_add_I_im]

private lemma coordHessC_sepProd3 {a b c : ℝ → ℂ} {x : E4}
    (ha : ContDiffAt ℝ ∞ a (x 0)) (hb : ContDiffAt ℝ ∞ b (x 1))
    (hc : ContDiffAt ℝ ∞ c (x 2)) (m q : Fin 4) :
    coordHessC (sepProd3 a b c) x m q =
      if q = 0 then
        if m = 0 then deriv (deriv a) (x 0) * b (x 1) * c (x 2)
        else if m = 1 then deriv a (x 0) * deriv b (x 1) * c (x 2)
        else if m = 2 then deriv a (x 0) * b (x 1) * deriv c (x 2)
        else 0
      else if q = 1 then
        if m = 0 then deriv a (x 0) * deriv b (x 1) * c (x 2)
        else if m = 1 then a (x 0) * deriv (deriv b) (x 1) * c (x 2)
        else if m = 2 then a (x 0) * deriv b (x 1) * deriv c (x 2)
        else 0
      else if q = 2 then
        if m = 0 then deriv a (x 0) * b (x 1) * deriv c (x 2)
        else if m = 1 then a (x 0) * deriv b (x 1) * deriv c (x 2)
        else if m = 2 then a (x 0) * b (x 1) * deriv (deriv c) (x 2)
        else 0
      else 0 := by
  obtain ⟨hre, him⟩ := coordHess_sepProd3_re_im ha hb hc m q
  rw [coordHessC, hre, him, complex_re_add_I_im]

/-- Complex axial metric harmonic mode `h(r) sin θ (d/dθ P_l(cos θ)) e^{-iωt}`
(`\label{components-h-mu-nu}`, `main.tex:131–134`). -/
def modePert (l : ℕ) (freq : ℝ) (h : ℝ → ℝ) (x : E4) : ℂ :=
  sepProd3 (fun t ↦ Complex.exp (-(Complex.I * (freq : ℂ) * (t : ℂ))))
    (fun r ↦ (h r : ℂ)) (fun θ ↦ (axialAngularFactor l θ : ℂ)) x

theorem modePert_def (l : ℕ) (freq : ℝ) (h : ℝ → ℝ) (x : E4) :
    modePert l freq h x =
      Complex.exp (-(Complex.I * (freq : ℂ) * (x 0 : ℂ))) * (h (x 1) : ℂ) *
        (axialAngularFactor l (x 2) : ℂ) := by
  rfl

private lemma modePert_eq_sepProd3 (l : ℕ) (freq : ℝ) (h : ℝ → ℝ) :
    modePert l freq h = sepProd3 (fun t ↦ Complex.exp (-(Complex.I * (freq : ℂ) * (t : ℂ))))
      (fun r ↦ (h r : ℂ)) (fun θ ↦ (axialAngularFactor l θ : ℂ)) := rfl

private lemma hasDerivAt_cexp_freq (freq t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-(Complex.I * (freq : ℂ) * (s : ℂ))))
      (-(Complex.I * (freq : ℂ)) * Complex.exp (-(Complex.I * (freq : ℂ) * (t : ℂ)))) t := by
  have he := (Complex.hasDerivAt_exp (-(Complex.I * (freq : ℂ)) * (t : ℂ))).comp t
    (Complex.ofRealCLM.hasDerivAt.const_mul (-(Complex.I * (freq : ℂ))))
  refine (he.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp [Complex.ofRealCLM_apply, mul_assoc]
  · simp [Complex.ofRealCLM_apply, mul_assoc]; ring

private lemma contDiff_cexp_freq (freq : ℝ) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ Complex.exp (-(Complex.I * (freq : ℂ) * (s : ℂ)))) := by
  have hlin : ContDiff ℝ ∞ (fun s : ℝ ↦ -(Complex.I * (freq : ℂ) * (s : ℂ))) :=
    ((contDiff_const (c := Complex.I * (freq : ℂ))).mul Complex.ofRealCLM.contDiff).neg
  exact hlin.cexp

private lemma deriv_deriv_cexp_freq (freq t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ Complex.exp (-(Complex.I * (freq : ℂ) * (s : ℂ))))) t =
      -((freq : ℂ) ^ 2) * Complex.exp (-(Complex.I * (freq : ℂ) * (t : ℂ))) := by
  have hev : deriv (fun s : ℝ ↦ Complex.exp (-(Complex.I * (freq : ℂ) * (s : ℂ)))) =
      fun s : ℝ ↦ -(Complex.I * (freq : ℂ)) * Complex.exp (-(Complex.I * (freq : ℂ) * (s : ℂ))) :=
    funext fun s ↦ (hasDerivAt_cexp_freq freq s).deriv
  rw [hev, ((hasDerivAt_cexp_freq freq t).const_mul (-(Complex.I * (freq : ℂ)))).deriv]
  ring_nf
  simp

private lemma contDiff_ofReal_comp {h : ℝ → ℝ} {r : ℝ} (hh : ContDiffAt ℝ ∞ h r) :
    ContDiffAt ℝ ∞ (fun s : ℝ ↦ (h s : ℂ)) r :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp r hh

theorem contDiffAt_modePert {l : ℕ} {freq : ℝ} {h : ℝ → ℝ} {x : E4}
    (hh : ContDiffAt ℝ ∞ h (x 1)) : ContDiffAt ℝ ∞ (modePert l freq h) x :=
  contDiffAt_sepProd3 (contDiff_cexp_freq freq).contDiffAt (contDiff_ofReal_comp hh)
    (contDiff_ofReal_comp (contDiff_axialAngularFactor l).contDiffAt)

private lemma deriv_ofReal_realFn {h : ℝ → ℝ} {r : ℝ} (hh : DifferentiableAt ℝ h r) :
    deriv (fun s : ℝ ↦ (h s : ℂ)) r = ((deriv h r : ℝ) : ℂ) := by
  have hc := Complex.ofRealCLM.hasDerivAt.scomp r hh.hasDerivAt
  simpa [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul] using hc.deriv

private lemma deriv_deriv_ofReal_realFn {h : ℝ → ℝ} {r : ℝ} (hh : ContDiffAt ℝ ∞ h r) :
    deriv (deriv (fun s : ℝ ↦ (h s : ℂ))) r = ((deriv (deriv h) r : ℝ) : ℂ) := by
  have h1 : ContDiffAt ℝ (1 : ℕ∞ω) h r := hh.of_le (by simp)
  have hev : deriv (fun s : ℝ ↦ (h s : ℂ)) =ᶠ[𝓝 r] fun s ↦ ((deriv h s : ℝ) : ℂ) := by
    filter_upwards [h1.eventually (by simp)] with s hs
    exact deriv_ofReal_realFn (hs.differentiableAt (by simp))
  have hd1 : ContDiffAt ℝ (1 : ℕ∞ω) (deriv h) r := hh.derivWithin (by simp)
  have hd : DifferentiableAt ℝ (deriv h) r := hd1.differentiableAt (by simp)
  rw [hev.deriv_eq]
  have hc := Complex.ofRealCLM.hasDerivAt.scomp r hd.hasDerivAt
  simpa [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul] using hc.deriv

private lemma coordDerivC_modePert {l : ℕ} {freq : ℝ} {h : ℝ → ℝ} {x : E4}
    (hh : ContDiffAt ℝ ∞ h (x 1)) (q : Fin 4) :
    coordDerivC (modePert l freq h) x q =
      if q = 0 then
        (-(Complex.I * (freq : ℂ)) * Complex.exp (-(Complex.I * (freq : ℂ) * (x 0 : ℂ)))) *
          (h (x 1) : ℂ) * (axialAngularFactor l (x 2) : ℂ)
      else if q = 1 then
        Complex.exp (-(Complex.I * (freq : ℂ) * (x 0 : ℂ))) * ((deriv h (x 1) : ℝ) : ℂ) *
          (axialAngularFactor l (x 2) : ℂ)
      else if q = 2 then
        Complex.exp (-(Complex.I * (freq : ℂ) * (x 0 : ℂ))) * (h (x 1) : ℂ) *
          ((deriv (axialAngularFactor l) (x 2) : ℝ) : ℂ)
      else 0 := by
  have hexp := (contDiff_cexp_freq freq).contDiffAt (x := x 0)
  have hS := contDiff_ofReal_comp ((contDiff_axialAngularFactor l).contDiffAt (x := x 2))
  rw [modePert_eq_sepProd3, coordDerivC_sepProd3 hexp (contDiff_ofReal_comp hh) hS]
  simp only [(hasDerivAt_cexp_freq freq (x 0)).deriv,
    deriv_ofReal_realFn (hh.differentiableAt (by simp)),
    deriv_ofReal_realFn
      (((contDiff_axialAngularFactor l).contDiffAt (x := x 2)).differentiableAt (by simp))]

private lemma coordHessC_modePert {l : ℕ} {freq : ℝ} {h : ℝ → ℝ} {x : E4}
    (hh : ContDiffAt ℝ ∞ h (x 1)) (m q : Fin 4) :
    coordHessC (modePert l freq h) x m q =
      if q = 0 then
        if m = 0 then
          (-((freq : ℂ) ^ 2) * Complex.exp (-(Complex.I * (freq : ℂ) * (x 0 : ℂ)))) *
            (h (x 1) : ℂ) * (axialAngularFactor l (x 2) : ℂ)
        else if m = 1 then
          (-(Complex.I * (freq : ℂ)) * Complex.exp (-(Complex.I * (freq : ℂ) * (x 0 : ℂ)))) *
            ((deriv h (x 1) : ℝ) : ℂ) * (axialAngularFactor l (x 2) : ℂ)
        else if m = 2 then
          (-(Complex.I * (freq : ℂ)) * Complex.exp (-(Complex.I * (freq : ℂ) * (x 0 : ℂ)))) *
            (h (x 1) : ℂ) * ((deriv (axialAngularFactor l) (x 2) : ℝ) : ℂ)
        else 0
      else if q = 1 then
        if m = 0 then
          (-(Complex.I * (freq : ℂ)) * Complex.exp (-(Complex.I * (freq : ℂ) * (x 0 : ℂ)))) *
            ((deriv h (x 1) : ℝ) : ℂ) * (axialAngularFactor l (x 2) : ℂ)
        else if m = 1 then
          Complex.exp (-(Complex.I * (freq : ℂ) * (x 0 : ℂ))) *
            ((deriv (deriv h) (x 1) : ℝ) : ℂ) * (axialAngularFactor l (x 2) : ℂ)
        else if m = 2 then
          Complex.exp (-(Complex.I * (freq : ℂ) * (x 0 : ℂ))) * ((deriv h (x 1) : ℝ) : ℂ) *
            ((deriv (axialAngularFactor l) (x 2) : ℝ) : ℂ)
        else 0
      else if q = 2 then
        if m = 0 then
          (-(Complex.I * (freq : ℂ)) * Complex.exp (-(Complex.I * (freq : ℂ) * (x 0 : ℂ)))) *
            (h (x 1) : ℂ) * ((deriv (axialAngularFactor l) (x 2) : ℝ) : ℂ)
        else if m = 1 then
          Complex.exp (-(Complex.I * (freq : ℂ) * (x 0 : ℂ))) * ((deriv h (x 1) : ℝ) : ℂ) *
            ((deriv (axialAngularFactor l) (x 2) : ℝ) : ℂ)
        else if m = 2 then
          Complex.exp (-(Complex.I * (freq : ℂ) * (x 0 : ℂ))) * (h (x 1) : ℂ) *
            ((deriv (deriv (axialAngularFactor l)) (x 2) : ℝ) : ℂ)
        else 0
      else 0 := by
  have hexp := (contDiff_cexp_freq freq).contDiffAt (x := x 0)
  have hS := contDiff_ofReal_comp ((contDiff_axialAngularFactor l).contDiffAt (x := x 2))
  rw [modePert_eq_sepProd3, coordHessC_sepProd3 hexp (contDiff_ofReal_comp hh) hS]
  simp only [(hasDerivAt_cexp_freq freq (x 0)).deriv, deriv_deriv_cexp_freq freq (x 0),
    deriv_ofReal_realFn (hh.differentiableAt (by simp)), deriv_deriv_ofReal_realFn hh,
    deriv_ofReal_realFn
      (((contDiff_axialAngularFactor l).contDiffAt (x := x 2)).differentiableAt (by simp)),
    deriv_deriv_ofReal_realFn ((contDiff_axialAngularFactor l).contDiffAt (x := x 2))]

theorem modePert_phi_deriv_zero {l : ℕ} {freq : ℝ} {h : ℝ → ℝ} {x : E4}
    (hh : ContDiffAt ℝ ∞ h (x 1)) :
    (∀ᶠ z in 𝓝 x, fderiv ℝ (fun w ↦ (modePert l freq h w).re) z (e4Basis 3) = 0) ∧
      (∀ᶠ z in 𝓝 x, fderiv ℝ (fun w ↦ (modePert l freq h w).im) z (e4Basis 3) = 0) := by
  have hev := coordDeriv_sepProd3_nhds_re_im (contDiff_cexp_freq freq).contDiffAt
    (contDiff_ofReal_comp hh)
    (contDiff_ofReal_comp (contDiff_axialAngularFactor l).contDiffAt) 3
  exact ⟨hev.mono fun z hz ↦ by simpa [modePert, coordDeriv_def] using hz.1,
    hev.mono fun z hz ↦ by simpa [modePert, coordDeriv_def] using hz.2⟩

/-- Complexified linearized Ricci variation `δR_{tφ}`. -/
def axialDeltaR03C (f g : ℝ → ℝ) (u v : E4 → ℂ) (x : E4) : ℂ :=
  (axialDeltaR03 f g (fun z ↦ (u z).re) (fun z ↦ (v z).re) x : ℂ) +
    Complex.I * (axialDeltaR03 f g (fun z ↦ (u z).im) (fun z ↦ (v z).im) x : ℂ)

theorem axialDeltaR03C_def (f g : ℝ → ℝ) (u v : E4 → ℂ) (x : E4) :
    axialDeltaR03C f g u v x =
      (axialDeltaR03 f g (fun z ↦ (u z).re) (fun z ↦ (v z).re) x : ℂ) +
        Complex.I * (axialDeltaR03 f g (fun z ↦ (u z).im) (fun z ↦ (v z).im) x : ℂ) := by
  rfl

/-- Complexified linearized Ricci variation `δR_{rφ}`. -/
def axialDeltaR13C (f g : ℝ → ℝ) (u v : E4 → ℂ) (x : E4) : ℂ :=
  (axialDeltaR13 f g (fun z ↦ (u z).re) (fun z ↦ (v z).re) x : ℂ) +
    Complex.I * (axialDeltaR13 f g (fun z ↦ (u z).im) (fun z ↦ (v z).im) x : ℂ)

theorem axialDeltaR13C_def (f g : ℝ → ℝ) (u v : E4 → ℂ) (x : E4) :
    axialDeltaR13C f g u v x =
      (axialDeltaR13 f g (fun z ↦ (u z).re) (fun z ↦ (v z).re) x : ℂ) +
        Complex.I * (axialDeltaR13 f g (fun z ↦ (u z).im) (fun z ↦ (v z).im) x : ℂ) := by
  rfl

/-- Complexified linearized Ricci variation `δR_{θφ}`. -/
def axialDeltaR23C (f g : ℝ → ℝ) (u v : E4 → ℂ) (x : E4) : ℂ :=
  (axialDeltaR23 f g (fun z ↦ (u z).re) (fun z ↦ (v z).re) x : ℂ) +
    Complex.I * (axialDeltaR23 f g (fun z ↦ (u z).im) (fun z ↦ (v z).im) x : ℂ)

theorem axialDeltaR23C_def (f g : ℝ → ℝ) (u v : E4 → ℂ) (x : E4) :
    axialDeltaR23C f g u v x =
      (axialDeltaR23 f g (fun z ↦ (u z).re) (fun z ↦ (v z).re) x : ℂ) +
        Complex.I * (axialDeltaR23 f g (fun z ↦ (u z).im) (fun z ↦ (v z).im) x : ℂ) := by
  rfl

/-- Complexified linearized Einstein variation `δG_{tφ} = δR_{tφ} - (1/2) R^{(0)} h_{tφ}`. -/
def axialDeltaG03C (f g : ℝ → ℝ) (u v : E4 → ℂ) (R0 : ℝ) (x : E4) : ℂ :=
  axialDeltaR03C f g u v x - (2⁻¹ * R0 : ℂ) * u x

theorem axialDeltaG03C_def (f g : ℝ → ℝ) (u v : E4 → ℂ) (R0 : ℝ) (x : E4) :
    axialDeltaG03C f g u v R0 x = axialDeltaR03C f g u v x - (2⁻¹ * R0 : ℂ) * u x := by
  rfl

/-- Complexified linearized Einstein variation `δG_{rφ} = δR_{rφ} - (1/2) R^{(0)} h_{rφ}`
(repairing the missing `1/2` factor and `1/g` misprint in `\label{G-r-Phi}`,
`main.tex:139–144`). -/
def axialDeltaG13C (f g : ℝ → ℝ) (u v : E4 → ℂ) (R0 : ℝ) (x : E4) : ℂ :=
  axialDeltaR13C f g u v x - (2⁻¹ * R0 : ℂ) * v x

theorem axialDeltaG13C_def (f g : ℝ → ℝ) (u v : E4 → ℂ) (R0 : ℝ) (x : E4) :
    axialDeltaG13C f g u v R0 x = axialDeltaR13C f g u v x - (2⁻¹ * R0 : ℂ) * v x := by
  rfl

private lemma axialDeltaR03C_eq (f g : ℝ → ℝ) (u v : E4 → ℂ) (x : E4) :
    axialDeltaR03C f g u v x =
      -(coordHessC u x 2 2 - ((Real.cos (x 2) / Real.sin (x 2) : ℝ) : ℂ) * coordDerivC u x 2) /
          (2 * (x 1 : ℂ) ^ 2) -
        (g (x 1) : ℂ) * coordHessC u x 1 1 / 2 +
        ((g (x 1) * deriv f (x 1) / f (x 1) - deriv g (x 1) : ℝ) : ℂ) * coordDerivC u x 1 / 4 +
        (g (x 1) : ℂ) * coordHessC v x 0 1 / 2 +
        ((g (x 1) / x 1 + deriv g (x 1) / 4 -
            g (x 1) * deriv f (x 1) / (4 * f (x 1)) : ℝ) : ℂ) * coordDerivC v x 0 -
        ((g (x 1) * deriv f (x 1) / (x 1 * f (x 1)) : ℝ) : ℂ) * u x := by
  simp only [axialDeltaR03C, axialDeltaR03_def, coordDerivC, coordHessC]
  push_cast
  conv_rhs => rw [← complex_re_add_I_im (u x)]
  ring

private lemma axialDeltaR13C_eq (f g : ℝ → ℝ) (u v : E4 → ℂ) (x : E4) :
    axialDeltaR13C f g u v x =
      (coordHessC v x 0 0 - coordHessC u x 0 1 + 2 * coordDerivC u x 0 / (x 1 : ℂ)) /
          (2 * (f (x 1) : ℂ)) -
        v x / 2 * ((deriv g (x 1) / x 1 +
          g (x 1) * (2 * f (x 1) + x 1 * deriv f (x 1)) / (x 1 ^ 2 * f (x 1)) : ℝ) : ℂ) -
        (coordHessC v x 2 2 - ((Real.cos (x 2) / Real.sin (x 2) : ℝ) : ℂ) * coordDerivC v x 2) /
          (2 * (x 1 : ℂ) ^ 2) := by
  simp only [axialDeltaR13C, axialDeltaR13_def, coordDerivC, coordHessC]
  push_cast
  conv_rhs => rw [← complex_re_add_I_im (v x)]
  ring

private lemma axialDeltaR23C_eq (f g : ℝ → ℝ) (u v : E4 → ℂ) (x : E4) :
    axialDeltaR23C f g u v x =
      (-(coordHessC u x 0 2 -
          2 * ((Real.cos (x 2) / Real.sin (x 2) : ℝ) : ℂ) * coordDerivC u x 0) / (f (x 1) : ℂ) +
        (g (x 1) : ℂ) * (coordHessC v x 1 2 -
          2 * ((Real.cos (x 2) / Real.sin (x 2) : ℝ) : ℂ) * coordDerivC v x 1) +
        (2⁻¹ * (g (x 1) * deriv f (x 1) / f (x 1) + deriv g (x 1)) : ℝ) *
          (coordDerivC v x 2 -
            2 * ((Real.cos (x 2) / Real.sin (x 2) : ℝ) : ℂ) * v x)) / 2 := by
  simp only [axialDeltaR23C, axialDeltaR23_def, coordDerivC, coordHessC]
  push_cast
  conv_rhs => rw [← complex_re_add_I_im (v x)]
  ring

/-- Local complex axial family existence: around any `x₀ ∈ U`, there exists an open neighborhood
`V ≤ U` (`x₀.1 ∈ V`) and `δ > 0` such that both the real and imaginary metric families of `(u, v)`
are globally nondegenerate on `V`, and their `einsteinTensor` first variations at `s = 0` match
`axialDeltaG{03,13}C` and `axialDeltaR23C`. -/
theorem hasDerivAt_einsteinTensor_axial_complex (U : Opens E4) (f g : ℝ → ℝ) (u v : E4 → ℂ)
    (δ : ℝ) (hδ : 0 < δ) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1))
    (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1)) (hu : ∀ x ∈ U, ContDiffAt ℝ ∞ u x)
    (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x) (hreg : IsRegularMetricDomain f g U)
    (hndRe : ∀ x ∈ U, ∀ η, |η| ≤ δ / 2 →
      -(f (x 1) * (x 1) ^ 4 * Real.sin (x 2) ^ 2 / g (x 1)) +
        η ^ 2 * (x 1) ^ 2 * (f (x 1) * (v x).re ^ 2 - (u x).re ^ 2 / g (x 1)) ≠ 0)
    (hndIm : ∀ x ∈ U, ∀ η, |η| ≤ δ / 2 →
      -(f (x 1) * (x 1) ^ 4 * Real.sin (x 2) ^ 2 / g (x 1)) +
        η ^ 2 * (x 1) ^ 2 * (f (x 1) * (v x).im ^ 2 - (u x).im ^ 2 / g (x 1)) ≠ 0)
    (x : U) (hu_ax : ∀ᶠ z in 𝓝 x.1, fderiv ℝ u z (e4Basis 3) = 0)
    (hv_ax : ∀ᶠ z in 𝓝 x.1, fderiv ℝ v z (e4Basis 3) = 0) (j k : Fin 4) :
    let famRe := axialMetricFamily U f g (fun z ↦ (u z).re) (fun z ↦ (v z).re) δ hδ hf hg
      (fun z hz ↦ Complex.reCLM.contDiff.contDiffAt.comp z (hu z hz))
      (fun z hz ↦ Complex.reCLM.contDiff.contDiffAt.comp z (hv z hz)) hreg hndRe
    let famIm := axialMetricFamily U f g (fun z ↦ (u z).im) (fun z ↦ (v z).im) δ hδ hf hg
      (fun z hz ↦ Complex.imCLM.contDiff.contDiffAt.comp z (hu z hz))
      (fun z hz ↦ Complex.imCLM.contDiff.contDiffAt.comp z (hv z hz)) hreg hndIm
    let B := (trivializationAt E4 (TangentSpace I4 : U → Type _) x).basisAt e4Basis
      (mem_baseSet_trivializationAt E4 _ x)
    let R0 := metricScalarCurvature (wormholeMetric U f g hf hg hreg) x
    HasDerivAt (fun s ↦ einsteinTensor (famRe.metric s) x (B j) (B k))
        (if (j = 0 ∧ k = 3) ∨ (j = 3 ∧ k = 0) then (axialDeltaG03C f g u v R0 x.1).re
        else if (j = 1 ∧ k = 3) ∨ (j = 3 ∧ k = 1) then (axialDeltaG13C f g u v R0 x.1).re
        else if (j = 2 ∧ k = 3) ∨ (j = 3 ∧ k = 2) then (axialDeltaR23C f g u v x.1).re
        else 0) 0 ∧
      HasDerivAt (fun s ↦ einsteinTensor (famIm.metric s) x (B j) (B k))
        (if (j = 0 ∧ k = 3) ∨ (j = 3 ∧ k = 0) then (axialDeltaG03C f g u v R0 x.1).im
        else if (j = 1 ∧ k = 3) ∨ (j = 3 ∧ k = 1) then (axialDeltaG13C f g u v R0 x.1).im
        else if (j = 2 ∧ k = 3) ∨ (j = 3 ∧ k = 2) then (axialDeltaR23C f g u v x.1).im
        else 0) 0 := by
  intro famRe famIm B R0
  have hhu : ∀ᶠ z in 𝓝 x.1, ContDiffAt ℝ (1 : ℕ∞ω) u z :=
    ((hu x.1 x.2).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
  have hhv : ∀ᶠ z in 𝓝 x.1, ContDiffAt ℝ (1 : ℕ∞ω) v z :=
    ((hv x.1 x.2).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
  have huRe_ax : ∀ᶠ z in 𝓝 x.1, fderiv ℝ (fun w ↦ (u w).re) z (e4Basis 3) = 0 := by
    filter_upwards [hu_ax, hhu] with z hz1 hz2
    have hd := Complex.reCLM.hasFDerivAt.comp z (hz2.differentiableAt (by simp)).hasFDerivAt
    rw [show (fun w ↦ (u w).re) = Complex.reCLM ∘ u by rfl, hd.fderiv,
      ContinuousLinearMap.comp_apply, Complex.reCLM_apply, hz1, Complex.zero_re]
  have hvRe_ax : ∀ᶠ z in 𝓝 x.1, fderiv ℝ (fun w ↦ (v w).re) z (e4Basis 3) = 0 := by
    filter_upwards [hv_ax, hhv] with z hz1 hz2
    have hd := Complex.reCLM.hasFDerivAt.comp z (hz2.differentiableAt (by simp)).hasFDerivAt
    rw [show (fun w ↦ (v w).re) = Complex.reCLM ∘ v by rfl, hd.fderiv,
      ContinuousLinearMap.comp_apply, Complex.reCLM_apply, hz1, Complex.zero_re]
  have huIm_ax : ∀ᶠ z in 𝓝 x.1, fderiv ℝ (fun w ↦ (u w).im) z (e4Basis 3) = 0 := by
    filter_upwards [hu_ax, hhu] with z hz1 hz2
    have hd := Complex.imCLM.hasFDerivAt.comp z (hz2.differentiableAt (by simp)).hasFDerivAt
    rw [show (fun w ↦ (u w).im) = Complex.imCLM ∘ u by rfl, hd.fderiv,
      ContinuousLinearMap.comp_apply, Complex.imCLM_apply, hz1, Complex.zero_im]
  have hvIm_ax : ∀ᶠ z in 𝓝 x.1, fderiv ℝ (fun w ↦ (v w).im) z (e4Basis 3) = 0 := by
    filter_upwards [hv_ax, hhv] with z hz1 hz2
    have hd := Complex.imCLM.hasFDerivAt.comp z (hz2.differentiableAt (by simp)).hasFDerivAt
    rw [show (fun w ↦ (v w).im) = Complex.imCLM ∘ v by rfl, hd.fderiv,
      ContinuousLinearMap.comp_apply, Complex.imCLM_apply, hz1, Complex.zero_im]
  have hRe := hasDerivAt_einsteinTensor_axial U f g (fun z ↦ (u z).re) (fun z ↦ (v z).re)
    δ hδ hf hg (fun z hz ↦ Complex.reCLM.contDiff.contDiffAt.comp z (hu z hz))
    (fun z hz ↦ Complex.reCLM.contDiff.contDiffAt.comp z (hv z hz)) hreg hndRe x
    huRe_ax hvRe_ax j k
  have hIm := hasDerivAt_einsteinTensor_axial U f g (fun z ↦ (u z).im) (fun z ↦ (v z).im)
    δ hδ hf hg (fun z hz ↦ Complex.imCLM.contDiff.contDiffAt.comp z (hu z hz))
    (fun z hz ↦ Complex.imCLM.contDiff.contDiffAt.comp z (hv z hz)) hreg hndIm x
    huIm_ax hvIm_ax j k
  refine ⟨hRe.congr_deriv ?_, hIm.congr_deriv ?_⟩ <;>
    (split_ifs <;>
      simp [R0, axialDeltaG03C, axialDeltaG13C, axialDeltaR03C, axialDeltaR13C, axialDeltaR23C])

/-- Exact mode evaluation of `δR_{rφ}` (`\label{G-r-Phi}`, `main.tex:139–144`). -/
theorem axialDeltaR13C_mode (U : Opens E4) (f g h0 h1 : ℝ → ℝ) (l : ℕ) (freq : ℝ)
    (hh0 : ∀ x ∈ U, ContDiffAt ℝ ∞ h0 (x 1)) (hh1 : ∀ x ∈ U, ContDiffAt ℝ ∞ h1 (x 1))
    (hreg : IsRegularMetricDomain f g U) (x : U) :
    let r := (x : E4) 1
    let θ := (x : E4) 2
    let t := (x : E4) 0
    axialDeltaR13C f g (modePert l freq h0) (modePert l freq h1) x.1 =
      (Complex.exp (-(Complex.I * (freq : ℂ) * (t : ℂ))) / 2) *
        (axialAngularFactor l θ : ℂ) *
        (-((freq : ℂ) ^ 2 / (f r : ℂ)) * (h1 r : ℂ) +
          Complex.I * (freq : ℂ) / (f r : ℂ) * ((r : ℂ) ^ 2 *
            ((deriv (fun s ↦ h0 s / s ^ 2) r : ℝ) : ℂ)) -
          (h1 r : ℂ) * ((deriv g r / r +
            g r / (r ^ 2 * f r) * (2 * f r + r * deriv f r) : ℝ) : ℂ) +
          (h1 r : ℂ) * (((l : ℂ) * ((l : ℂ) + 1)) / (r : ℂ) ^ 2)) := by
  intro r θ t
  dsimp only [r, θ, t]
  have hr := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  have hh0_cd := hh0 x.1 x.2
  have hh1_cd := hh1 x.1 x.2
  have h_inv_h0 : deriv (fun s ↦ h0 s / s ^ 2) (x.1 1) =
      (deriv h0 (x.1 1) * (x.1 1) - 2 * h0 (x.1 1)) / (x.1 1) ^ 3 := by
    have hd := (hh0_cd.differentiableAt (by simp)).hasDerivAt.fun_div (hasDerivAt_pow 2 (x.1 1))
      (pow_ne_zero 2 hr.1)
    rw [hd.deriv]; field_simp [hr.1]; ring
  rw [axialDeltaR13C_eq]
  simp only [modePert_def, coordDerivC_modePert hh0_cd, coordHessC_modePert hh0_cd,
    coordDerivC_modePert hh1_cd, coordHessC_modePert hh1_cd,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  have hS_ode : (((deriv (deriv (axialAngularFactor l)) (x.1 2) : ℝ) : ℂ) -
      ((Real.cos (x.1 2) / Real.sin (x.1 2) : ℝ) : ℂ) *
        ((deriv (axialAngularFactor l) (x.1 2) : ℝ) : ℂ)) =
      -((l : ℂ) * ((l : ℂ) + 1)) * (axialAngularFactor l (x.1 2) : ℂ) := by
    have h := congrArg ((↑) : ℝ → ℂ) (axialAngularFactor_ode l hr.2.1)
    push_cast at h ⊢
    exact h
  have h_rhs_S : (Complex.exp (-(Complex.I * (freq : ℂ) * (x.1 0 : ℂ))) * (h1 (x.1 1) : ℂ) *
        ((deriv (deriv (axialAngularFactor l)) (x.1 2) : ℝ) : ℂ) -
      ((Real.cos (x.1 2) / Real.sin (x.1 2) : ℝ) : ℂ) *
        (Complex.exp (-(Complex.I * (freq : ℂ) * (x.1 0 : ℂ))) * (h1 (x.1 1) : ℂ) *
          ((deriv (axialAngularFactor l) (x.1 2) : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * (freq : ℂ) * (x.1 0 : ℂ))) * (h1 (x.1 1) : ℂ) *
        (-((l : ℂ) * ((l : ℂ) + 1)) * (axialAngularFactor l (x.1 2) : ℂ)) := by
    linear_combination
      Complex.exp (-(Complex.I * (freq : ℂ) * (x.1 0 : ℂ))) * (h1 (x.1 1) : ℂ) * hS_ode
  rw [h_rhs_S, h_inv_h0]
  push_cast
  have hrC : (x.1 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1
  have hfC : (f (x.1 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.2.2.1
  field_simp [hrC, hfC]
  ring

/-- Exact repaired mode evaluation of `δG_{rφ} = δR_{rφ} - (1/2) R^{(0)} h_{rφ}`
(`\label{G-r-Phi}`, `main.tex:139–144`). -/
theorem axialDeltaG13C_mode (U : Opens E4) (f g h0 h1 : ℝ → ℝ) (l : ℕ) (freq : ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hh0 : ∀ x ∈ U, ContDiffAt ℝ ∞ h0 (x 1)) (hh1 : ∀ x ∈ U, ContDiffAt ℝ ∞ h1 (x 1))
    (hreg : IsRegularMetricDomain f g U) (x : U) :
    let r := (x : E4) 1
    let θ := (x : E4) 2
    let t := (x : E4) 0
    let R0 := metricScalarCurvature (wormholeMetric U f g hf hg hreg) x
    axialDeltaG13C f g (modePert l freq h0) (modePert l freq h1) R0 x.1 =
      (Complex.exp (-(Complex.I * (freq : ℂ) * (t : ℂ))) / 2) *
        (axialAngularFactor l θ : ℂ) *
        (-((freq : ℂ) ^ 2 / (f r : ℂ)) * (h1 r : ℂ) +
          Complex.I * (freq : ℂ) / (f r : ℂ) * ((r : ℂ) ^ 2 *
            ((deriv (fun s ↦ h0 s / s ^ 2) r : ℝ) : ℂ)) -
          (h1 r : ℂ) * ((deriv g r / r +
            g r / (r ^ 2 * f r) * (2 * f r + r * deriv f r) : ℝ) : ℂ) +
          (h1 r : ℂ) * (((l : ℂ) * ((l : ℂ) + 1)) / (r : ℂ) ^ 2 - (R0 : ℂ))) := by
  intro r θ t R0
  rw [axialDeltaG13C, axialDeltaR13C_mode U f g h0 h1 l freq hh0 hh1 hreg x, modePert_def]
  ring

/-- Exact mode evaluation of `δG_{tφ}` (`\label{G-t-phi}`, `main.tex:145–149`). -/
theorem axialDeltaG03C_mode (U : Opens E4) (f g h0 h1 : ℝ → ℝ) (l : ℕ) (freq : ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hh0 : ∀ x ∈ U, ContDiffAt ℝ ∞ h0 (x 1)) (hh1 : ∀ x ∈ U, ContDiffAt ℝ ∞ h1 (x 1))
    (hreg : IsRegularMetricDomain f g U) (x : U) :
    let r := (x : E4) 1
    let θ := (x : E4) 2
    let t := (x : E4) 0
    let R0 := metricScalarCurvature (wormholeMetric U f g hf hg hreg) x
    axialDeltaG03C f g (modePert l freq h0) (modePert l freq h1) R0 x.1 =
      Complex.exp (-(Complex.I * (freq : ℂ) * (t : ℂ))) / (4 * (r : ℂ) ^ 2 * (f r : ℂ) ^ 2) *
        (axialAngularFactor l θ : ℂ) *
        (2 * ((l : ℂ) - 1) * ((l : ℂ) + 2) * (f r : ℂ) ^ 2 * (h0 r : ℂ) +
          (g r : ℂ) * (4 * (f r : ℂ) ^ 2 * (h0 r : ℂ) -
            4 * Complex.I * (r : ℂ) * (freq : ℂ) * (f r : ℂ) ^ 2 * (h1 r : ℂ) +
            Complex.I * (r : ℂ) ^ 2 * (freq : ℂ) * (f r : ℂ) * ((deriv f r : ℝ) : ℂ) * (h1 r : ℂ) -
            (r : ℂ) ^ 2 * (h0 r : ℂ) * ((deriv f r : ℝ) : ℂ) ^ 2 +
            (r : ℂ) ^ 2 * (f r : ℂ) * ((deriv f r : ℝ) : ℂ) * ((deriv h0 r : ℝ) : ℂ) -
            2 * Complex.I * (freq : ℂ) * (r : ℂ) ^ 2 * (f r : ℂ) ^ 2 * ((deriv h1 r : ℝ) : ℂ) +
            2 * (r : ℂ) ^ 2 * (f r : ℂ) * ((deriv (deriv f) r : ℝ) : ℂ) * (h0 r : ℂ) -
            2 * (r : ℂ) ^ 2 * (f r : ℂ) ^ 2 * ((deriv (deriv h0) r : ℝ) : ℂ)) +
          ((deriv g r : ℝ) : ℂ) * (4 * (r : ℂ) * (f r : ℂ) ^ 2 * (h0 r : ℂ) -
            Complex.I * (r : ℂ) ^ 2 * (freq : ℂ) * (f r : ℂ) ^ 2 * (h1 r : ℂ) +
            (r : ℂ) ^ 2 * (f r : ℂ) * ((deriv f r : ℝ) : ℂ) * (h0 r : ℂ) -
            (r : ℂ) ^ 2 * (f r : ℂ) ^ 2 * ((deriv h0 r : ℝ) : ℂ))) := by
  intro r θ t R0
  dsimp only [r, θ, t]
  have hr := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  have hh0_cd := hh0 x.1 x.2
  have hh1_cd := hh1 x.1 x.2
  have hR0 : R0 = -g (x.1 1) * deriv (deriv f) (x.1 1) / f (x.1 1) +
      g (x.1 1) * deriv f (x.1 1) ^ 2 / (2 * f (x.1 1) ^ 2) -
      deriv g (x.1 1) * deriv f (x.1 1) / (2 * f (x.1 1)) -
      2 * g (x.1 1) * deriv f (x.1 1) / (x.1 1 * f (x.1 1)) -
      2 * deriv g (x.1 1) / x.1 1 + 2 * (1 - g (x.1 1)) / x.1 1 ^ 2 :=
    scalarCurvature_wormholeMetric U f g hf hg hreg x
  rw [axialDeltaG03C, axialDeltaR03C_eq, modePert_def, hR0]
  simp only [coordDerivC_modePert hh0_cd, coordHessC_modePert hh0_cd,
    coordDerivC_modePert hh1_cd, coordHessC_modePert hh1_cd,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  have hS_ode : (((deriv (deriv (axialAngularFactor l)) (x.1 2) : ℝ) : ℂ) -
      ((Real.cos (x.1 2) / Real.sin (x.1 2) : ℝ) : ℂ) *
        ((deriv (axialAngularFactor l) (x.1 2) : ℝ) : ℂ)) =
      -((l : ℂ) * ((l : ℂ) + 1)) * (axialAngularFactor l (x.1 2) : ℂ) := by
    have h := congrArg ((↑) : ℝ → ℂ) (axialAngularFactor_ode l hr.2.1)
    push_cast at h ⊢
    exact h
  have h_rhs_S : (Complex.exp (-(Complex.I * (freq : ℂ) * (x.1 0 : ℂ))) * (h0 (x.1 1) : ℂ) *
        ((deriv (deriv (axialAngularFactor l)) (x.1 2) : ℝ) : ℂ) -
      ((Real.cos (x.1 2) / Real.sin (x.1 2) : ℝ) : ℂ) *
        (Complex.exp (-(Complex.I * (freq : ℂ) * (x.1 0 : ℂ))) * (h0 (x.1 1) : ℂ) *
          ((deriv (axialAngularFactor l) (x.1 2) : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * (freq : ℂ) * (x.1 0 : ℂ))) * (h0 (x.1 1) : ℂ) *
        (-((l : ℂ) * ((l : ℂ) + 1)) * (axialAngularFactor l (x.1 2) : ℂ)) := by
    linear_combination
      Complex.exp (-(Complex.I * (freq : ℂ) * (x.1 0 : ℂ))) * (h0 (x.1 1) : ℂ) * hS_ode
  rw [h_rhs_S]
  push_cast
  have hrC : (x.1 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1
  have hfC : (f (x.1 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.2.2.1
  field_simp [hrC, hfC]
  ring

/-- Exact mode evaluation of `δG_{θφ} = δR_{θφ}` (`main.tex:151–154`). -/
theorem axialDeltaR23C_mode (U : Opens E4) (f g h0 h1 : ℝ → ℝ) (l : ℕ) (freq : ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hh0 : ∀ x ∈ U, ContDiffAt ℝ ∞ h0 (x 1)) (hh1 : ∀ x ∈ U, ContDiffAt ℝ ∞ h1 (x 1))
    (hreg : IsRegularMetricDomain f g U) (hf_pos : ∀ x ∈ U, 0 < f (x 1))
    (hg_pos : ∀ x ∈ U, 0 < g (x 1)) (x : U) :
    let r := (x : E4) 1
    let θ := (x : E4) 2
    let t := (x : E4) 0
    axialDeltaR23C f g (modePert l freq h0) (modePert l freq h1) x.1 =
      2⁻¹ * Complex.exp (-(Complex.I * (freq : ℂ) * (t : ℂ))) *
        (Real.sqrt (g r / f r) : ℂ) *
        (-(Complex.I * (freq : ℂ) * (h0 r : ℂ) / (Real.sqrt (f r * g r) : ℂ)) -
          ((deriv (fun s ↦ Real.sqrt (f s * g s) * h1 s) r : ℝ) : ℂ)) *
        (((l : ℂ) * ((l : ℂ) + 1) * (Real.sin θ : ℂ) *
          (((Polynomial.legendre l).eval (Real.cos θ) : ℝ) : ℂ) +
          2 * (Real.cos θ : ℂ) * (legendrePolarDeriv l θ : ℂ))) := by
  intro r θ t
  dsimp only [r, θ, t]
  have hr := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  have hf_p := hf_pos x.1 x.2
  have hg_p := hg_pos x.1 x.2
  have hfg_p : 0 < f (x.1 1) * g (x.1 1) := mul_pos hf_p hg_p
  have hd_fg : HasDerivAt (fun s ↦ Real.sqrt (f s * g s) * h1 s)
      ((deriv f (x.1 1) * g (x.1 1) + f (x.1 1) * deriv g (x.1 1)) /
          (2 * Real.sqrt (f (x.1 1) * g (x.1 1))) * h1 (x.1 1) +
        Real.sqrt (f (x.1 1) * g (x.1 1)) * deriv h1 (x.1 1)) (x.1 1) := by
    have hmul := ((hf x.1 x.2).differentiableAt (by simp)).hasDerivAt.mul
      ((hg x.1 x.2).differentiableAt (by simp)).hasDerivAt
    exact (hmul.sqrt hfg_p.ne').mul ((hh1 x.1 x.2).differentiableAt (by simp)).hasDerivAt
  have hsf_pos : 0 < Real.sqrt (f (x.1 1)) := Real.sqrt_pos.mpr hf_p
  have hsg_pos : 0 < Real.sqrt (g (x.1 1)) := Real.sqrt_pos.mpr hg_p
  have hrad_id : Real.sqrt (g (x.1 1) / f (x.1 1)) *
        deriv (fun s ↦ Real.sqrt (f s * g s) * h1 s) (x.1 1) =
      g (x.1 1) * deriv h1 (x.1 1) +
        2⁻¹ * (g (x.1 1) * deriv f (x.1 1) / f (x.1 1) + deriv g (x.1 1)) * h1 (x.1 1) := by
    rw [hd_fg.deriv, Real.sqrt_div hg_p.le, Real.sqrt_mul hf_p.le]
    have hsf : Real.sqrt (f (x.1 1)) ^ 2 = f (x.1 1) := Real.sq_sqrt hf_p.le
    have hsg : Real.sqrt (g (x.1 1)) ^ 2 = g (x.1 1) := Real.sq_sqrt hg_p.le
    have hsub : Real.sqrt (g (x.1 1)) / Real.sqrt (f (x.1 1)) *
        ((deriv f (x.1 1) * g (x.1 1) + f (x.1 1) * deriv g (x.1 1)) /
            (2 * (Real.sqrt (f (x.1 1)) * Real.sqrt (g (x.1 1)))) * h1 (x.1 1) +
          Real.sqrt (f (x.1 1)) * Real.sqrt (g (x.1 1)) * deriv h1 (x.1 1)) =
        (deriv f (x.1 1) * g (x.1 1) + f (x.1 1) * deriv g (x.1 1)) * h1 (x.1 1) /
            (2 * Real.sqrt (f (x.1 1)) ^ 2) +
          Real.sqrt (g (x.1 1)) ^ 2 * deriv h1 (x.1 1) := by
      field_simp [hsf_pos.ne', hsg_pos.ne']
    have hf_r : f (x.1 1) ≠ 0 := hf_p.ne'
    rw [hsub, hsf, hsg]
    field_simp [hf_r]
    ring
  have h_sqrt_ratio :
      Real.sqrt (g (x.1 1) / f (x.1 1)) / Real.sqrt (f (x.1 1) * g (x.1 1)) = (f (x.1 1))⁻¹ := by
    rw [Real.sqrt_div hg_p.le, Real.sqrt_mul hf_p.le]
    have hsub : (Real.sqrt (g (x.1 1)) / Real.sqrt (f (x.1 1))) /
        (Real.sqrt (f (x.1 1)) * Real.sqrt (g (x.1 1))) =
        (Real.sqrt (f (x.1 1)) ^ 2)⁻¹ := by
      field_simp [hsf_pos.ne', hsg_pos.ne']
    rw [hsub, Real.sq_sqrt hf_p.le]
  have hh0_cd := hh0 x.1 x.2
  have hh1_cd := hh1 x.1 x.2
  rw [axialDeltaR23C_eq]
  simp only [modePert_def, coordDerivC_modePert hh0_cd, coordHessC_modePert hh0_cd,
    coordDerivC_modePert hh1_cd, coordHessC_modePert hh1_cd,
    Fin.isValue, Fin.reduceEq, ↓reduceIte]
  have hS_cot : (((deriv (axialAngularFactor l) (x.1 2) : ℝ) : ℂ) -
      2 * ((Real.cos (x.1 2) / Real.sin (x.1 2) : ℝ) : ℂ) *
        (axialAngularFactor l (x.1 2) : ℂ)) =
      -(((l : ℂ) * ((l : ℂ) + 1) * (Real.sin (x.1 2) : ℂ) *
        (((Polynomial.legendre l).eval (Real.cos (x.1 2)) : ℝ) : ℂ) +
        2 * (Real.cos (x.1 2) : ℂ) * (legendrePolarDeriv l (x.1 2) : ℂ))) := by
    have h := congrArg ((↑) : ℝ → ℂ) (deriv_axialAngularFactor_sub_two_cot l hr.2.1)
    push_cast at h ⊢
    exact h
  rw [show (-(Complex.I * (freq : ℂ)) *
          Complex.exp (-(Complex.I * (freq : ℂ) * (x.1 0 : ℂ)))) *
        (h0 (x.1 1) : ℂ) * ((deriv (axialAngularFactor l) (x.1 2) : ℝ) : ℂ) -
      2 * ((Real.cos (x.1 2) / Real.sin (x.1 2) : ℝ) : ℂ) *
        (-(Complex.I * (freq : ℂ)) * Complex.exp (-(Complex.I * (freq : ℂ) * (x.1 0 : ℂ))) *
          (h0 (x.1 1) : ℂ) * (axialAngularFactor l (x.1 2) : ℂ)) =
      -(Complex.I * (freq : ℂ)) * Complex.exp (-(Complex.I * (freq : ℂ) * (x.1 0 : ℂ))) *
        (h0 (x.1 1) : ℂ) *
        (((deriv (axialAngularFactor l) (x.1 2) : ℝ) : ℂ) -
          2 * ((Real.cos (x.1 2) / Real.sin (x.1 2) : ℝ) : ℂ) *
            (axialAngularFactor l (x.1 2) : ℂ)) by ring]
  rw [show Complex.exp (-(Complex.I * (freq : ℂ) * (x.1 0 : ℂ))) * ((deriv h1 (x.1 1) : ℝ) : ℂ) *
        ((deriv (axialAngularFactor l) (x.1 2) : ℝ) : ℂ) -
      2 * ((Real.cos (x.1 2) / Real.sin (x.1 2) : ℝ) : ℂ) *
        (Complex.exp (-(Complex.I * (freq : ℂ) * (x.1 0 : ℂ))) * ((deriv h1 (x.1 1) : ℝ) : ℂ) *
          (axialAngularFactor l (x.1 2) : ℂ)) =
      Complex.exp (-(Complex.I * (freq : ℂ) * (x.1 0 : ℂ))) * ((deriv h1 (x.1 1) : ℝ) : ℂ) *
        (((deriv (axialAngularFactor l) (x.1 2) : ℝ) : ℂ) -
          2 * ((Real.cos (x.1 2) / Real.sin (x.1 2) : ℝ) : ℂ) *
            (axialAngularFactor l (x.1 2) : ℂ)) by ring]
  rw [show Complex.exp (-(Complex.I * (freq : ℂ) * (x.1 0 : ℂ))) * (h1 (x.1 1) : ℂ) *
        ((deriv (axialAngularFactor l) (x.1 2) : ℝ) : ℂ) -
      2 * ((Real.cos (x.1 2) / Real.sin (x.1 2) : ℝ) : ℂ) *
        (Complex.exp (-(Complex.I * (freq : ℂ) * (x.1 0 : ℂ))) * (h1 (x.1 1) : ℂ) *
          (axialAngularFactor l (x.1 2) : ℂ)) =
      Complex.exp (-(Complex.I * (freq : ℂ) * (x.1 0 : ℂ))) * (h1 (x.1 1) : ℂ) *
        (((deriv (axialAngularFactor l) (x.1 2) : ℝ) : ℂ) -
          2 * ((Real.cos (x.1 2) / Real.sin (x.1 2) : ℝ) : ℂ) *
            (axialAngularFactor l (x.1 2) : ℂ)) by ring]
  rw [hS_cot]
  have hrad_C : (Real.sqrt (g (x.1 1) / f (x.1 1)) : ℂ) *
      ((deriv (fun s ↦ Real.sqrt (f s * g s) * h1 s) (x.1 1) : ℝ) : ℂ) =
      (g (x.1 1) : ℂ) * ((deriv h1 (x.1 1) : ℝ) : ℂ) +
        2⁻¹ * ((g (x.1 1) : ℂ) * ((deriv f (x.1 1) : ℝ) : ℂ) / (f (x.1 1) : ℂ) +
          ((deriv g (x.1 1) : ℝ) : ℂ)) * (h1 (x.1 1) : ℂ) := by
    have h := congrArg ((↑) : ℝ → ℂ) hrad_id
    push_cast at h ⊢
    exact h
  have hsr_C : (Real.sqrt (g (x.1 1) / f (x.1 1)) : ℂ) /
      (Real.sqrt (f (x.1 1) * g (x.1 1)) : ℂ) = ((f (x.1 1) : ℂ))⁻¹ := by
    have h := congrArg ((↑) : ℝ → ℂ) h_sqrt_ratio
    push_cast at h ⊢
    exact h
  push_cast
  linear_combination
    (-(Complex.I * (freq : ℂ) * Complex.exp (-(Complex.I * (freq : ℂ) * (x.1 0 : ℂ))) *
        (h0 (x.1 1) : ℂ) / 2) *
      ((l : ℂ) * ((l : ℂ) + 1) * Complex.sin (x.1 2 : ℂ) *
        (((Polynomial.legendre l).eval (Real.cos (x.1 2)) : ℝ) : ℂ) +
        2 * Complex.cos (x.1 2 : ℂ) * (legendrePolarDeriv l (x.1 2) : ℂ))) * hsr_C.symm -
    (2⁻¹ * Complex.exp (-(Complex.I * (freq : ℂ) * (x.1 0 : ℂ))) *
      ((l : ℂ) * ((l : ℂ) + 1) * Complex.sin (x.1 2 : ℂ) *
        (((Polynomial.legendre l).eval (Real.cos (x.1 2)) : ℝ) : ℂ) +
        2 * Complex.cos (x.1 2 : ℂ) * (legendrePolarDeriv l (x.1 2) : ℂ))) * hrad_C.symm

end Papers.arxiv_2605_03025
