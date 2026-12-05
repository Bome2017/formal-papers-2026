module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abreu, Geng Chen, Faris El-Katri,
   Erivaldo Lima, "Complex Dynamics of Wave-Character Transitions in Radially Symmetric
   Isentropic Euler Flows: Theory and Numerics", arXiv:2603.09929 (v1),
   https://arxiv.org/abs/2603.09929. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radially Symmetric Isentropic Euler Formulation, Characteristic Flows, and Wave Characters

Core space-time calculus helpers, thermodynamic and characteristic variables, classical radially
symmetric isentropic compressible Euler solutions, characteristic flow maps, domains of influence,
wave-character predicates, initial-data inversion, and weighted conservative reformulation for
Sections 1–4 of Abreu, Chen, El-Katri, and Lima (`arXiv:2603.09929v1`).

## Main declarations

* `partialR`, `partialT`, `partialT_partialR_eq_partialR_partialT`,
  `hasDerivAt_comp_along_curve`, `contDiffOn_partialR`, `contDiffOn_partialT`: coordinate partial
  derivatives, Clairaut symmetry for `C²` functions on open sets, and chain rule along curves.
* `pressure`, `soundSpeed`, `charSpeed1`, `charSpeed2`, `riemannZ`, `riemannW`, `gradAlpha`,
  `gradBeta`: polytropic pressure, sound speed, characteristic speeds, Riemann invariants, and
  gradient variables, together with `γ = 3` specializations.
* `IsRadialEulerSolution`: classical non-vacuum solutions of the radially symmetric isentropic
  compressible Euler equations on a space-time domain `U ⊆ ℝ × ℝ`.
* `IsCharFlow`, `domainOfInfluence`: characteristic flow maps and domain of influence `D(Ω, T)`.
* `IsOneRarefaction`, `IsOneCompression`, `IsTwoRarefaction`, `IsTwoCompression`, `ChangesRToC`,
  `ChangesCToR`: rarefaction/compression wave characters and local character-transition predicates.
* `initialData_inversion_recovers_gradients`, `initialData_integral_hasDerivAt`: inversion of the
  Section 2.1.1 initial-data integral equations.
* `isRadialEulerSolution_iff_weightedConservative`: equivalence with the Section 4 weighted
  conservative `(s, w)` formulation.

## Source correspondence

Source: `msVersion02Mar26.tex` (`arXiv:2603.09929v1`).
- Equations `\eqref{EulerSystem1}`–`\eqref{EulerSystem3}` (lines 179–183):
  `IsRadialEulerSolution`, `pressure`.
- Equations `\eqref{eq:h_function}`, `\eqref{riemann_variables}`,
  `\eqref{eq:alpha}`–`\eqref{eq:beta}` (lines 187–195, 217–228): `soundSpeed`, `charSpeed1`,
  `charSpeed2`, `riemannZ`, `riemannW`, `gradAlpha`, `gradBeta`.
- Equations `\eqref{eq:u0}`–`\eqref{eq:p0}` (lines 234–241):
  `initialData_inversion_recovers_gradients`, `initialData_integral_hasDerivAt`.
- Section 3 flow maps (lines 275–281) and Definition 3.1 (lines 294–296):
  `IsCharFlow`, `domainOfInfluence`.
- Definition 3.2 (lines 332–335) and transition definitions (lines 353–362):
  `IsOneRarefaction`, `IsOneCompression`, `IsTwoRarefaction`, `IsTwoCompression`, `ChangesRToC`,
  `ChangesCToR`.
- Equations `\eqref{eq:sdle_s}`–`\eqref{eq:sdle_p}` (lines 756–767):
  `isRadialEulerSolution_iff_weightedConservative`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_09929

open Set Filter Topology MeasureTheory
open scoped intervalIntegral

/-! ### 1. Partial Derivatives and `C²` Space-Time Calculus Helpers -/

section SpaceTimeCalculus

/-- Spatial partial derivative $\partial_r f(r, t)$ of a space-time function $f : \mathbb{R} \times
\mathbb{R} \to \mathbb{R}$. -/
def partialR (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun r' ↦ f (r', p.2)) p.1

/-- Temporal partial derivative $\partial_t f(r, t)$ of a space-time function $f : \mathbb{R} \times
\mathbb{R} \to \mathbb{R}$. -/
def partialT (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun t' ↦ f (p.1, t')) p.2

/-- Explicit defining formula for `partialR`. -/
theorem partialR_def (f : ℝ × ℝ → ℝ) :
    partialR f = fun p ↦ deriv (fun r' ↦ f (r', p.2)) p.1 := rfl

/-- Explicit defining formula for `partialT`. -/
theorem partialT_def (f : ℝ × ℝ → ℝ) :
    partialT f = fun p ↦ deriv (fun t' ↦ f (p.1, t')) p.2 := rfl

@[simp, grind =]
theorem partialR_apply (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialR f p = deriv (fun r' ↦ f (r', p.2)) p.1 := rfl

@[simp, grind =]
theorem partialT_apply (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialT f p = deriv (fun t' ↦ f (p.1, t')) p.2 := rfl

/-- The radial slice `r' ↦ (r', t)` has derivative `(1, 0)`. -/
private lemma hasDerivAt_prod_mk_left (r t : ℝ) :
    HasDerivAt (fun r' : ℝ ↦ (r', t)) ((1 : ℝ), (0 : ℝ)) r :=
  (hasDerivAt_id' r).prodMk (hasDerivAt_const r t)

/-- The temporal slice `t' ↦ (r, t')` has derivative `(0, 1)`. -/
private lemma hasDerivAt_prod_mk_right (r t : ℝ) :
    HasDerivAt (fun t' : ℝ ↦ (r, t')) ((0 : ℝ), (1 : ℝ)) t :=
  (hasDerivAt_const t r).prodMk (hasDerivAt_id' t)

/-- A Fréchet-differentiable space-time function has radial derivative equal to its directional
Fréchet derivative along `(1, 0)`. -/
theorem hasDerivAt_slice_r_of_differentiableAt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun r' ↦ f (r', p.2)) (fderiv ℝ f p (1, 0)) p.1 :=
  hf.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_prod_mk_left p.1 p.2)

/-- A Fréchet-differentiable space-time function has temporal derivative equal to its directional
Fréchet derivative along `(0, 1)`. -/
theorem hasDerivAt_slice_t_of_differentiableAt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t' ↦ f (p.1, t')) (fderiv ℝ f p (0, 1)) p.2 :=
  hf.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_prod_mk_right p.1 p.2)

/-- For a Fréchet-differentiable function `f`, `partialR f p = fderiv ℝ f p (1, 0)`. -/
theorem partialR_eq_fderiv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialR f p = fderiv ℝ f p (1, 0) :=
  (hasDerivAt_slice_r_of_differentiableAt hf).deriv

/-- For a Fréchet-differentiable function `f`, `partialT f p = fderiv ℝ f p (0, 1)`. -/
theorem partialT_eq_fderiv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialT f p = fderiv ℝ f p (0, 1) :=
  (hasDerivAt_slice_t_of_differentiableAt hf).deriv

/-- Radial slice `HasDerivAt` expressed directly via `partialR`. -/
theorem hasDerivAt_partialR {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun r' ↦ f (r', p.2)) (partialR f p) p.1 := by
  rw [partialR_eq_fderiv hf]
  exact hasDerivAt_slice_r_of_differentiableAt hf

/-- Temporal slice `HasDerivAt` expressed directly via `partialT`. -/
theorem hasDerivAt_partialT {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t' ↦ f (p.1, t')) (partialT f p) p.2 := by
  rw [partialT_eq_fderiv hf]
  exact hasDerivAt_slice_t_of_differentiableAt hf

/-- Decomposition of the Fréchet derivative of `f : ℝ × ℝ → ℝ` into `partialR` and `partialT`. -/
theorem fderiv_apply_eq_partialR_add_partialT {f : ℝ × ℝ → ℝ} {p v : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ f p v = v.1 * partialR f p + v.2 * partialT f p := by
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    partialR_eq_fderiv hf, partialT_eq_fderiv hf]

/-- Chain rule along a differentiable curve `t ↦ (γ t, t)`. -/
theorem hasDerivAt_comp_along_curve {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ} {t v : ℝ}
    (hf : DifferentiableAt ℝ f (γ t, t)) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ f (γ s, s)) (partialT f (γ t, t) + v * partialR f (γ t, t)) t := by
  have hcurve : HasDerivAt (fun s : ℝ ↦ (γ s, s)) (v, (1 : ℝ)) t :=
    hγ.prodMk (hasDerivAt_id' t)
  have hcomp := HasFDerivAt.comp_hasDerivAt t (l := f) (f := fun s : ℝ ↦ (γ s, s))
    hf.hasFDerivAt hcurve
  rw [fderiv_apply_eq_partialR_add_partialT hf] at hcomp
  simpa only [Function.comp_def, one_mul, add_comm] using hcomp

/-- If `f` is `C^{n+1}` on an open set `U`, then `partialR f` is `C^n` on `U`. -/
theorem contDiffOn_partialR {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {n : ℕ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) :
    ContDiffOn ℝ n (partialR f) U := by
  have hfd : ContDiffOn ℝ n (fderiv ℝ f) U := by
    have h1 := hf.fderivWithin hU.uniqueDiffOn (m := n) (by simp)
    refine h1.congr fun p hp ↦ ?_
    exact (fderivWithin_of_isOpen hU hp).symm
  have hev : ContDiffOn ℝ n (fun p ↦ fderiv ℝ f p ((1 : ℝ), (0 : ℝ))) U :=
    hfd.clm_apply contDiffOn_const
  refine hev.congr fun p hp ↦ ?_
  exact partialR_eq_fderiv ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))

/-- If `f` is `C^{n+1}` on an open set `U`, then `partialT f` is `C^n` on `U`. -/
theorem contDiffOn_partialT {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {n : ℕ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) :
    ContDiffOn ℝ n (partialT f) U := by
  have hfd : ContDiffOn ℝ n (fderiv ℝ f) U := by
    have h1 := hf.fderivWithin hU.uniqueDiffOn (m := n) (by simp)
    refine h1.congr fun p hp ↦ ?_
    exact (fderivWithin_of_isOpen hU hp).symm
  have hev : ContDiffOn ℝ n (fun p ↦ fderiv ℝ f p ((0 : ℝ), (1 : ℝ))) U :=
    hfd.clm_apply contDiffOn_const
  refine hev.congr fun p hp ↦ ?_
  exact partialT_eq_fderiv ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))

/-- Clairaut symmetry of mixed partial derivatives for a `C²` function at an interior point. -/
theorem partialT_partialR_eq_partialR_partialT {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hp : p ∈ U) :
    partialT (partialR f) p = partialR (partialT f) p := by
  have hca : ContDiffAt ℝ 2 f p := hf.contDiffAt (hU.mem_nhds hp)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hca.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt one_ne_zero
  have hR_eq : partialR f =ᶠ[𝓝 p] fun q ↦ fderiv ℝ f q ((1 : ℝ), (0 : ℝ)) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact partialR_eq_fderiv ((hf.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
  have hT_eq : partialT f =ᶠ[𝓝 p] fun q ↦ fderiv ℝ f q ((0 : ℝ), (1 : ℝ)) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact partialT_eq_fderiv ((hf.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
  have hTR : HasDerivAt (fun t' ↦ partialR f (p.1, t'))
      (fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0)) p.2 := by
    have h1 : HasDerivAt (fun t' ↦ fderiv ℝ f (p.1, t'))
        (fderiv ℝ (fderiv ℝ f) p (0, 1)) p.2 :=
      hfd_diff.hasFDerivAt.comp_hasDerivAt p.2 (hasDerivAt_prod_mk_right p.1 p.2)
    have h2 : HasDerivAt (fun t' ↦ fderiv ℝ f (p.1, t') (1, 0))
        (fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0)) p.2 :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt p.2 h1
    refine h2.congr_of_eventuallyEq ?_
    exact ((continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hR_eq)
  have hRT : HasDerivAt (fun r' ↦ partialT f (r', p.2))
      (fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1)) p.1 := by
    have h1 : HasDerivAt (fun r' ↦ fderiv ℝ f (r', p.2))
        (fderiv ℝ (fderiv ℝ f) p (1, 0)) p.1 :=
      hfd_diff.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_prod_mk_left p.1 p.2)
    have h2 : HasDerivAt (fun r' ↦ fderiv ℝ f (r', p.2) (0, 1))
        (fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1)) p.1 :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt p.1 h1
    refine h2.congr_of_eventuallyEq ?_
    exact ((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually hT_eq)
  rw [partialT_apply, hTR.deriv, partialR_apply, hRT.deriv]
  exact hca.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)

end SpaceTimeCalculus

/-! ### 2. Thermodynamic, Characteristic, Riemann, and Gradient Variables -/

section Variables

/-- Polytropic pressure law $p = K \rho^\gamma$. -/
def pressure (K γ : ℝ) (ρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  K * (ρ p) ^ γ

/-- Sound speed $h = \sqrt{K \gamma}\,\rho^{(\gamma - 1)/2}$. -/
def soundSpeed (K γ : ℝ) (ρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (K * γ) * (ρ p) ^ ((γ - 1) / 2)

/-- First characteristic speed $c_1 = u - h$. -/
def charSpeed1 (K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  u p - soundSpeed K γ ρ p

/-- Second characteristic speed $c_2 = u + h$. -/
def charSpeed2 (K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  u p + soundSpeed K γ ρ p

/-- First Riemann invariant $z = u - \frac{2}{\gamma - 1} h$. -/
def riemannZ (K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  u p - (2 / (γ - 1)) * soundSpeed K γ ρ p

/-- Second Riemann invariant $w = u + \frac{2}{\gamma - 1} h$. -/
def riemannW (K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  u p + (2 / (γ - 1)) * soundSpeed K γ ρ p

/-- Gradient variable $\alpha = u_r + \frac{2}{\gamma - 1} h_r + \frac{m}{r}\frac{h u}{c_2}$
associated with the 2-characteristic family $c_2$. -/
def gradAlpha (m K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialR u p + (2 / (γ - 1)) * partialR (soundSpeed K γ ρ) p +
    (m / p.1) * (soundSpeed K γ ρ p * u p / charSpeed2 K γ ρ u p)

/-- Gradient variable $\beta = u_r - \frac{2}{\gamma - 1} h_r - \frac{m}{r}\frac{h u}{c_1}$
associated with the 1-characteristic family $c_1$. -/
def gradBeta (m K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialR u p - (2 / (γ - 1)) * partialR (soundSpeed K γ ρ) p -
    (m / p.1) * (soundSpeed K γ ρ p * u p / charSpeed1 K γ ρ u p)

theorem pressure_def (K γ : ℝ) (ρ : ℝ × ℝ → ℝ) :
    pressure K γ ρ = fun p ↦ K * (ρ p) ^ γ := rfl

theorem soundSpeed_def (K γ : ℝ) (ρ : ℝ × ℝ → ℝ) :
    soundSpeed K γ ρ = fun p ↦ Real.sqrt (K * γ) * (ρ p) ^ ((γ - 1) / 2) := rfl

theorem charSpeed1_def (K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) :
    charSpeed1 K γ ρ u = fun p ↦ u p - soundSpeed K γ ρ p := rfl

theorem charSpeed2_def (K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) :
    charSpeed2 K γ ρ u = fun p ↦ u p + soundSpeed K γ ρ p := rfl

theorem riemannZ_def (K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) :
    riemannZ K γ ρ u = fun p ↦ u p - (2 / (γ - 1)) * soundSpeed K γ ρ p := rfl

theorem riemannW_def (K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) :
    riemannW K γ ρ u = fun p ↦ u p + (2 / (γ - 1)) * soundSpeed K γ ρ p := rfl

theorem gradAlpha_def (m K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) :
    gradAlpha m K γ ρ u = fun p ↦
      partialR u p + (2 / (γ - 1)) * partialR (soundSpeed K γ ρ) p +
        (m / p.1) * (soundSpeed K γ ρ p * u p / charSpeed2 K γ ρ u p) := rfl

theorem gradBeta_def (m K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) :
    gradBeta m K γ ρ u = fun p ↦
      partialR u p - (2 / (γ - 1)) * partialR (soundSpeed K γ ρ) p -
        (m / p.1) * (soundSpeed K γ ρ p * u p / charSpeed1 K γ ρ u p) := rfl

@[simp, grind =]
theorem pressure_apply (K γ : ℝ) (ρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    pressure K γ ρ p = K * (ρ p) ^ γ := rfl

@[simp, grind =]
theorem soundSpeed_apply (K γ : ℝ) (ρ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    soundSpeed K γ ρ p = Real.sqrt (K * γ) * (ρ p) ^ ((γ - 1) / 2) := rfl

@[simp, grind =]
theorem charSpeed1_apply (K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    charSpeed1 K γ ρ u p = u p - soundSpeed K γ ρ p := rfl

@[simp, grind =]
theorem charSpeed2_apply (K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    charSpeed2 K γ ρ u p = u p + soundSpeed K γ ρ p := rfl

@[simp, grind =]
theorem riemannZ_apply (K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    riemannZ K γ ρ u p = u p - (2 / (γ - 1)) * soundSpeed K γ ρ p := rfl

@[simp, grind =]
theorem riemannW_apply (K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    riemannW K γ ρ u p = u p + (2 / (γ - 1)) * soundSpeed K γ ρ p := rfl

@[simp, grind =]
theorem gradAlpha_apply (m K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    gradAlpha m K γ ρ u p =
      partialR u p + (2 / (γ - 1)) * partialR (soundSpeed K γ ρ) p +
        (m / p.1) * (soundSpeed K γ ρ p * u p / charSpeed2 K γ ρ u p) := rfl

@[simp, grind =]
theorem gradBeta_apply (m K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    gradBeta m K γ ρ u p =
      partialR u p - (2 / (γ - 1)) * partialR (soundSpeed K γ ρ) p -
        (m / p.1) * (soundSpeed K γ ρ p * u p / charSpeed1 K γ ρ u p) := rfl

/-- For `K > 0`, `γ > 0`, and `ρ p > 0`, the sound speed `soundSpeed K γ ρ p` is strictly
positive. -/
theorem soundSpeed_pos {K γ : ℝ} {ρ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hK : 0 < K) (hγ : 0 < γ) (hρ : 0 < ρ p) :
    0 < soundSpeed K γ ρ p := by
  rw [soundSpeed_apply]
  exact mul_pos (Real.sqrt_pos.mpr (mul_pos hK hγ)) (Real.rpow_pos_of_pos hρ _)

/-- Strict hyperbolicity: `c₁ < c₂` whenever `K > 0`, `γ > 0`, and `ρ p > 0`. -/
theorem charSpeed1_lt_charSpeed2 {K γ : ℝ} {ρ u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hK : 0 < K) (hγ : 0 < γ) (hρ : 0 < ρ p) :
    charSpeed1 K γ ρ u p < charSpeed2 K γ ρ u p := by
  rw [charSpeed1_apply, charSpeed2_apply]
  linarith [soundSpeed_pos hK hγ hρ]

/-- Algebraic identity $c_2^2 - c_1^2 = 4 h u$. -/
theorem charSpeed2_sq_sub_charSpeed1_sq (K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (charSpeed2 K γ ρ u p) ^ 2 - (charSpeed1 K γ ρ u p) ^ 2 =
      4 * soundSpeed K γ ρ p * u p := by
  rw [charSpeed1_apply, charSpeed2_apply]; ring

/-- For $\gamma = 3$, the sound speed is linear in density: $h = \sqrt{3 K}\,\rho$. -/
theorem soundSpeed_gamma_three {K : ℝ} {ρ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} :
    soundSpeed K 3 ρ p = Real.sqrt (K * 3) * ρ p := by
  rw [soundSpeed_apply]
  have hexp : ((3 : ℝ) - 1) / 2 = 1 := by norm_num
  rw [hexp, Real.rpow_one]

/-- For $\gamma = 3$, the first Riemann invariant coincides with $c_1$. -/
theorem riemannZ_gamma_three (K : ℝ) (ρ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    riemannZ K 3 ρ u p = charSpeed1 K 3 ρ u p := by
  rw [riemannZ_apply, charSpeed1_apply]
  norm_num

/-- For $\gamma = 3$, the second Riemann invariant coincides with $c_2$. -/
theorem riemannW_gamma_three (K : ℝ) (ρ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    riemannW K 3 ρ u p = charSpeed2 K 3 ρ u p := by
  rw [riemannW_apply, charSpeed2_apply]
  norm_num

/-- For $\gamma = 3$, the gradient variable $\alpha$ simplifies to
$(c_2)_r + \frac{m}{4 r}\frac{c_2^2 - c_1^2}{c_2}$. -/
theorem gradAlpha_gamma_three {m K : ℝ} {ρ u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hρ : DifferentiableAt ℝ ρ p) (hu : DifferentiableAt ℝ u p) :
    gradAlpha m K 3 ρ u p =
      partialR (charSpeed2 K 3 ρ u) p +
        (m / (4 * p.1)) * (((charSpeed2 K 3 ρ u p) ^ 2 - (charSpeed1 K 3 ρ u p) ^ 2) /
          charSpeed2 K 3 ρ u p) := by
  have hh_eq : soundSpeed K 3 ρ = fun q ↦ Real.sqrt (K * 3) * ρ q := by
    ext q; exact soundSpeed_gamma_three
  have hh_diff : DifferentiableAt ℝ (soundSpeed K 3 ρ) p := by
    rw [hh_eq]; exact hρ.const_mul _
  have hc2_r : partialR (charSpeed2 K 3 ρ u) p = partialR u p + partialR (soundSpeed K 3 ρ) p := by
    have hd := (hasDerivAt_partialR hu).fun_add (hasDerivAt_partialR hh_diff)
    simpa only [partialR_apply, charSpeed2_apply] using hd.deriv
  rw [gradAlpha_apply, hc2_r, charSpeed2_sq_sub_charSpeed1_sq]
  have h2 : (2 : ℝ) / (3 - 1) = 1 := by norm_num
  rw [h2, one_mul]
  ring

/-- For $\gamma = 3$, the gradient variable $\beta$ simplifies to
$(c_1)_r - \frac{m}{4 r}\frac{c_2^2 - c_1^2}{c_1}$. -/
theorem gradBeta_gamma_three {m K : ℝ} {ρ u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hρ : DifferentiableAt ℝ ρ p) (hu : DifferentiableAt ℝ u p) :
    gradBeta m K 3 ρ u p =
      partialR (charSpeed1 K 3 ρ u) p -
        (m / (4 * p.1)) * (((charSpeed2 K 3 ρ u p) ^ 2 - (charSpeed1 K 3 ρ u p) ^ 2) /
          charSpeed1 K 3 ρ u p) := by
  have hh_eq : soundSpeed K 3 ρ = fun q ↦ Real.sqrt (K * 3) * ρ q := by
    ext q; exact soundSpeed_gamma_three
  have hh_diff : DifferentiableAt ℝ (soundSpeed K 3 ρ) p := by
    rw [hh_eq]; exact hρ.const_mul _
  have hc1_r : partialR (charSpeed1 K 3 ρ u) p = partialR u p - partialR (soundSpeed K 3 ρ) p := by
    have hd := (hasDerivAt_partialR hu).fun_sub (hasDerivAt_partialR hh_diff)
    simpa only [partialR_apply, charSpeed1_apply] using hd.deriv
  rw [gradBeta_apply, hc1_r, charSpeed2_sq_sub_charSpeed1_sq]
  have h2 : (2 : ℝ) / (3 - 1) = 1 := by norm_num
  rw [h2, one_mul]
  ring

end Variables

/-! ### 3. Classical Radially Symmetric Isentropic Euler Solutions and Characteristic Flows -/

section EulerAndFlows

/-- A pair `(ρ, u)` of space-time functions is a classical non-vacuum solution of the radially
symmetric isentropic compressible Euler system with geometric parameter `m`, polytropic constant
`K`, and adiabatic exponent `γ` on a domain `U ⊆ ℝ × ℝ` if on `U` the radius and density are
strictly positive and `(r^m ρ)_t + (r^m ρ u)_r = 0` and
`(r^m ρ u)_t + (r^m ρ u^2)_r + r^m (K ρ^γ)_r = 0`. -/
def IsRadialEulerSolution (m K γ : ℝ) (U : Set (ℝ × ℝ)) (ρ u : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ U,
    0 < p.1 ∧ 0 < ρ p ∧
    partialT (fun q ↦ q.1 ^ m * ρ q) p + partialR (fun q ↦ q.1 ^ m * ρ q * u q) p = 0 ∧
    partialT (fun q ↦ q.1 ^ m * ρ q * u q) p +
      partialR (fun q ↦ q.1 ^ m * ρ q * (u q) ^ 2) p +
      p.1 ^ m * partialR (pressure K γ ρ) p = 0

@[simp, grind =]
theorem isRadialEulerSolution_iff {m K γ : ℝ} {U : Set (ℝ × ℝ)} {ρ u : ℝ × ℝ → ℝ} :
    IsRadialEulerSolution m K γ U ρ u ↔
      ∀ p ∈ U,
        0 < p.1 ∧ 0 < ρ p ∧
        partialT (fun q ↦ q.1 ^ m * ρ q) p + partialR (fun q ↦ q.1 ^ m * ρ q * u q) p = 0 ∧
        partialT (fun q ↦ q.1 ^ m * ρ q * u q) p +
          partialR (fun q ↦ q.1 ^ m * ρ q * (u q) ^ 2) p +
          p.1 ^ m * partialR (pressure K γ ρ) p = 0 := Iff.rfl

/-- Domain monotonicity of `IsRadialEulerSolution`. -/
theorem IsRadialEulerSolution.mono {m K γ : ℝ} {U V : Set (ℝ × ℝ)} {ρ u : ℝ × ℝ → ℝ}
    (h : IsRadialEulerSolution m K γ V ρ u) (hUV : U ⊆ V) :
    IsRadialEulerSolution m K γ U ρ u :=
  fun p hp ↦ h p (hUV hp)

/-- Characteristic flow map `φ(r₀, t)` solving `∂_t φ(r₀, t) = c(φ(r₀, t), t)` with initial
position `φ(r₀, 0) = r₀` for all `r₀ ∈ Ω` and `t ∈ [0, T]`, staying inside `U` and jointly
continuous on `Ω × [0, T]`. -/
def IsCharFlow (c : ℝ × ℝ → ℝ) (Ω : Set ℝ) (T : ℝ) (U : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn φ (Ω ×ˢ Icc 0 T) ∧
  ∀ r₀ ∈ Ω, φ (r₀, 0) = r₀ ∧
    ∀ t ∈ Icc 0 T, (φ (r₀, t), t) ∈ U ∧
      HasDerivAt (fun s ↦ φ (r₀, s)) (c (φ (r₀, t), t)) t

@[simp, grind =]
theorem isCharFlow_iff {c : ℝ × ℝ → ℝ} {Ω : Set ℝ} {T : ℝ} {U : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → ℝ} :
    IsCharFlow c Ω T U φ ↔
      ContinuousOn φ (Ω ×ˢ Icc 0 T) ∧
      ∀ r₀ ∈ Ω, φ (r₀, 0) = r₀ ∧
        ∀ t ∈ Icc 0 T, (φ (r₀, t), t) ∈ U ∧
          HasDerivAt (fun s ↦ φ (r₀, s)) (c (φ (r₀, t), t)) t := Iff.rfl

/-- Domain restriction for `IsCharFlow` in space and time. -/
theorem IsCharFlow.mono {c : ℝ × ℝ → ℝ} {Ω₁ Ω₂ : Set ℝ} {T₁ T₂ : ℝ} {U₁ U₂ : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → ℝ} (h : IsCharFlow c Ω₂ T₂ U₁ φ) (hΩ : Ω₁ ⊆ Ω₂) (hT : T₁ ≤ T₂)
    (hU : U₁ ⊆ U₂) :
    IsCharFlow c Ω₁ T₁ U₂ φ := by
  refine ⟨h.1.mono (Set.prod_mono hΩ (Icc_subset_Icc_right hT)), fun r₀ hr₀ ↦ ?_⟩
  obtain ⟨h0, hflow⟩ := h.2 r₀ (hΩ hr₀)
  exact ⟨h0, fun t ht ↦ ⟨hU (hflow t ⟨ht.1, ht.2.trans hT⟩).1,
    (hflow t ⟨ht.1, ht.2.trans hT⟩).2⟩⟩

/-- Domain of influence $D(\Omega, T)$: all $(r, t) \in \mathbb{R} \times [0, T]$ for which
there exist $r_1, r_2 \in \Omega$ with $\psi(r_1, t) = \xi(r_2, t) = r$. -/
def domainOfInfluence (ξ ψ : ℝ × ℝ → ℝ) (Ω : Set ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Icc 0 T ∧ ∃ r₁ ∈ Ω, ∃ r₂ ∈ Ω, ψ (r₁, p.2) = p.1 ∧ ξ (r₂, p.2) = p.1}

@[simp, grind =]
theorem mem_domainOfInfluence_iff {ξ ψ : ℝ × ℝ → ℝ} {Ω : Set ℝ} {T : ℝ} {p : ℝ × ℝ} :
    p ∈ domainOfInfluence ξ ψ Ω T ↔
      p.2 ∈ Icc 0 T ∧ ∃ r₁ ∈ Ω, ∃ r₂ ∈ Ω, ψ (r₁, p.2) = p.1 ∧ ξ (r₂, p.2) = p.1 := Iff.rfl

/-- Every point of `domainOfInfluence ξ ψ Ω T` lies in `U` whenever `ξ` is a characteristic flow
staying in `U`. -/
theorem domainOfInfluence_subset_of_isCharFlow {c₁ : ℝ × ℝ → ℝ} {Ω : Set ℝ} {T : ℝ}
    {U : Set (ℝ × ℝ)} {ξ ψ : ℝ × ℝ → ℝ} (hξ : IsCharFlow c₁ Ω T U ξ) :
    domainOfInfluence ξ ψ Ω T ⊆ U := by
  rintro ⟨r, t⟩ ⟨ht, _, _, r₂, hr₂, _, hξr⟩
  have hmem := (hξ.2 r₂ hr₂).2 t ht
  simpa only [hξr] using hmem.1

/-- 1-rarefaction wave character at `p`: $\beta(p) > 0$. -/
def IsOneRarefaction (m K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  0 < gradBeta m K γ ρ u p

/-- 1-compression wave character at `p`: $\beta(p) < 0$. -/
def IsOneCompression (m K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  gradBeta m K γ ρ u p < 0

/-- 2-rarefaction wave character at `p`: $\alpha(p) > 0$. -/
def IsTwoRarefaction (m K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  0 < gradAlpha m K γ ρ u p

/-- 2-compression wave character at `p`: $\alpha(p) < 0$. -/
def IsTwoCompression (m K γ : ℝ) (ρ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  gradAlpha m K γ ρ u p < 0

@[simp, grind =]
theorem isOneRarefaction_iff {m K γ : ℝ} {ρ u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} :
    IsOneRarefaction m K γ ρ u p ↔ 0 < gradBeta m K γ ρ u p := Iff.rfl

@[simp, grind =]
theorem isOneCompression_iff {m K γ : ℝ} {ρ u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} :
    IsOneCompression m K γ ρ u p ↔ gradBeta m K γ ρ u p < 0 := Iff.rfl

@[simp, grind =]
theorem isTwoRarefaction_iff {m K γ : ℝ} {ρ u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} :
    IsTwoRarefaction m K γ ρ u p ↔ 0 < gradAlpha m K γ ρ u p := Iff.rfl

@[simp, grind =]
theorem isTwoCompression_iff {m K γ : ℝ} {ρ u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} :
    IsTwoCompression m K γ ρ u p ↔ gradAlpha m K γ ρ u p < 0 := Iff.rfl

/-- Local wave-character transition from rarefaction ($> 0$) to compression ($< 0$) at time `tStar`:
`g tStar = 0` and there exists `ε > 0` such that `g (tStar - τ) > 0` and `g (tStar + τ) < 0` for
all `τ ∈ (0, ε)`. -/
def ChangesRToC (g : ℝ → ℝ) (tStar : ℝ) : Prop :=
  g tStar = 0 ∧ ∃ ε > 0, ∀ τ ∈ Ioo 0 ε, 0 < g (tStar - τ) ∧ g (tStar + τ) < 0

/-- Local wave-character transition from compression ($< 0$) to rarefaction ($> 0$) at time `tStar`:
`g tStar = 0` and there exists `ε > 0` such that `g (tStar - τ) < 0` and `g (tStar + τ) > 0` for
all `τ ∈ (0, ε)`. -/
def ChangesCToR (g : ℝ → ℝ) (tStar : ℝ) : Prop :=
  g tStar = 0 ∧ ∃ ε > 0, ∀ τ ∈ Ioo 0 ε, g (tStar - τ) < 0 ∧ 0 < g (tStar + τ)

@[simp, grind =]
theorem changesRToC_iff {g : ℝ → ℝ} {tStar : ℝ} :
    ChangesRToC g tStar ↔
      g tStar = 0 ∧ ∃ ε > 0, ∀ τ ∈ Ioo 0 ε, 0 < g (tStar - τ) ∧ g (tStar + τ) < 0 := Iff.rfl

@[simp, grind =]
theorem changesCToR_iff {g : ℝ → ℝ} {tStar : ℝ} :
    ChangesCToR g tStar ↔
      g tStar = 0 ∧ ∃ ε > 0, ∀ τ ∈ Ioo 0 ε, g (tStar - τ) < 0 ∧ 0 < g (tStar + τ) := Iff.rfl

/-- `ChangesRToC` and `ChangesCToR` are mutually exclusive at the same point. -/
theorem not_changesRToC_of_changesCToR {g : ℝ → ℝ} {tStar : ℝ} (h : ChangesCToR g tStar) :
    ¬ ChangesRToC g tStar := by
  rintro ⟨_, ε₁, hε₁, h1⟩
  obtain ⟨_, ε₂, hε₂, h2⟩ := h
  set τ : ℝ := min ε₁ ε₂ / 2
  have hτ1 : τ ∈ Ioo 0 ε₁ := ⟨by positivity, lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂))
    (min_le_left _ _)⟩
  have hτ2 : τ ∈ Ioo 0 ε₂ := ⟨by positivity, lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂))
    (min_le_right _ _)⟩
  linarith [(h1 τ hτ1).1, (h2 τ hτ2).1]

/-- Symmetric mutual exclusion: `ChangesRToC` precludes `ChangesCToR`. -/
theorem not_changesCToR_of_changesRToC {g : ℝ → ℝ} {tStar : ℝ} (h : ChangesRToC g tStar) :
    ¬ ChangesCToR g tStar :=
  fun h' ↦ not_changesRToC_of_changesCToR h' h

end EulerAndFlows

/-! ### 4. Section 2 Initial-Data Inversion and Section 4 Weighted Conservative Reformulation -/

section FormulationIdentities

/-- Initial-data inversion: if profiles `(u₀, h₀)` are differentiable at `r` (via `HasDerivAt`)
with the prescribed derivatives determined by gradient variables `(α₀, β₀)`, and satisfy
`r > 0`, `h₀ r > 0`, `u₀ r ± h₀ r ≠ 0`, `K > 0`, `γ > 1`, then for
`ρ₀ = (h₀ r ^ 2 / (K * γ)) ^ (1 / (γ - 1))`, we have `ρ₀ > 0`, `h₀ r` is the exact sound speed
of `ρ₀`, and `(u₀, h₀)` recover `α₀ r` and `β₀ r`. -/
theorem initialData_inversion_recovers_gradients {m K γ r : ℝ}
    {u₀ h₀ α₀ β₀ : ℝ → ℝ}
    (hK : 0 < K) (hγ : 1 < γ) (hr : 0 < r) (hh : 0 < h₀ r)
    (hc1 : u₀ r - h₀ r ≠ 0) (hc2 : u₀ r + h₀ r ≠ 0)
    (hu_d : HasDerivAt u₀
      ((1 / 2) * (α₀ r + β₀ r) +
        m * (h₀ r) ^ 2 * u₀ r / (r * ((u₀ r) ^ 2 - (h₀ r) ^ 2))) r)
    (hh_d : HasDerivAt h₀
      (((γ - 1) / 4) * ((α₀ r - β₀ r) -
        2 * m * h₀ r * (u₀ r) ^ 2 / (r * ((u₀ r) ^ 2 - (h₀ r) ^ 2)))) r) :
    let ρ₀ : ℝ := ((h₀ r) ^ 2 / (K * γ)) ^ (1 / (γ - 1))
    0 < ρ₀ ∧
    Real.sqrt (K * γ) * ρ₀ ^ ((γ - 1) / 2) = h₀ r ∧
    deriv u₀ r + (2 / (γ - 1)) * deriv h₀ r + (m / r) * (h₀ r * u₀ r / (u₀ r + h₀ r)) = α₀ r ∧
    deriv u₀ r - (2 / (γ - 1)) * deriv h₀ r - (m / r) * (h₀ r * u₀ r / (u₀ r - h₀ r)) = β₀ r := by
  intro ρ₀
  have hγpos : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hKγ : 0 < K * γ := mul_pos hK hγpos
  have harg : 0 < (h₀ r) ^ 2 / (K * γ) := div_pos (sq_pos_of_pos hh) hKγ
  have hρ₀_pos : 0 < ρ₀ := Real.rpow_pos_of_pos harg _
  have hsound : Real.sqrt (K * γ) * ρ₀ ^ ((γ - 1) / 2) = h₀ r := by
    dsimp only [ρ₀]
    rw [← Real.rpow_mul harg.le]
    have hexp : (1 / (γ - 1)) * ((γ - 1) / 2) = 1 / 2 := by field_simp [hγ1.ne']
    rw [hexp, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hKγ.le, mul_div_cancel₀ _ hKγ.ne',
      Real.sqrt_sq hh.le]
  have hdiff : (u₀ r) ^ 2 - (h₀ r) ^ 2 = (u₀ r - h₀ r) * (u₀ r + h₀ r) := by ring
  have hsq_ne : (u₀ r) ^ 2 - (h₀ r) ^ 2 ≠ 0 := by rw [hdiff]; exact mul_ne_zero hc1 hc2
  refine ⟨hρ₀_pos, hsound, ?_, ?_⟩
  · rw [hu_d.deriv, hh_d.deriv]
    field_simp [hγ1.ne', hr.ne', hc1, hc2, hsq_ne]
    ring
  · rw [hu_d.deriv, hh_d.deriv]
    field_simp [hγ1.ne', hr.ne', hc1, hc2, hsq_ne]
    ring

/-- Differentiates the integral inversion equations for `(u₀, h₀)` on an open interval `(a, b)`
via the fundamental theorem of calculus to obtain pointwise `HasDerivAt` identities. -/
theorem initialData_integral_hasDerivAt {m γ r₀ a b r : ℝ}
    {u₀ h₀ α₀ β₀ : ℝ → ℝ} (hr₀ : r₀ ∈ Ioo a b) (hr : r ∈ Ioo a b)
    (hu_cont : ContinuousOn
      (fun r' ↦ (1 / 2) * (α₀ r' + β₀ r') +
        m * (h₀ r') ^ 2 * u₀ r' / (r' * ((u₀ r') ^ 2 - (h₀ r') ^ 2))) (Ioo a b))
    (hh_cont : ContinuousOn
      (fun r' ↦ ((γ - 1) / 4) * ((α₀ r' - β₀ r') -
        2 * m * h₀ r' * (u₀ r') ^ 2 / (r' * ((u₀ r') ^ 2 - (h₀ r') ^ 2)))) (Ioo a b))
    (va hc : ℝ)
    (hu_int : ∀ x ∈ Ioo a b, u₀ x = va + ∫ r' in r₀..x,
      ((1 / 2) * (α₀ r' + β₀ r') +
        m * (h₀ r') ^ 2 * u₀ r' / (r' * ((u₀ r') ^ 2 - (h₀ r') ^ 2))))
    (hh_int : ∀ x ∈ Ioo a b, h₀ x = hc + ∫ r' in r₀..x,
      (((γ - 1) / 4) * ((α₀ r' - β₀ r') -
        2 * m * h₀ r' * (u₀ r') ^ 2 / (r' * ((u₀ r') ^ 2 - (h₀ r') ^ 2))))) :
    HasDerivAt u₀
      ((1 / 2) * (α₀ r + β₀ r) +
        m * (h₀ r) ^ 2 * u₀ r / (r * ((u₀ r) ^ 2 - (h₀ r) ^ 2))) r ∧
    HasDerivAt h₀
      (((γ - 1) / 4) * ((α₀ r - β₀ r) -
        2 * m * h₀ r * (u₀ r) ^ 2 / (r * ((u₀ r) ^ 2 - (h₀ r) ^ 2)))) r := by
  have hsub : uIcc r₀ r ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hr₀ hr
  have h1 : HasDerivAt (fun x ↦ va + ∫ r' in r₀..x,
      ((1 / 2) * (α₀ r' + β₀ r') +
        m * (h₀ r') ^ 2 * u₀ r' / (r' * ((u₀ r') ^ 2 - (h₀ r') ^ 2))))
      ((1 / 2) * (α₀ r + β₀ r) +
        m * (h₀ r) ^ 2 * u₀ r / (r * ((u₀ r) ^ 2 - (h₀ r) ^ 2))) r :=
    (intervalIntegral.integral_hasDerivAt_right
      ((hu_cont.mono hsub).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hu_cont r hr)
      (hu_cont.continuousAt (isOpen_Ioo.mem_nhds hr))).const_add va
  have h2 : HasDerivAt (fun x ↦ hc + ∫ r' in r₀..x,
      (((γ - 1) / 4) * ((α₀ r' - β₀ r') -
        2 * m * h₀ r' * (u₀ r') ^ 2 / (r' * ((u₀ r') ^ 2 - (h₀ r') ^ 2)))))
      (((γ - 1) / 4) * ((α₀ r - β₀ r) -
        2 * m * h₀ r * (u₀ r) ^ 2 / (r * ((u₀ r) ^ 2 - (h₀ r) ^ 2)))) r :=
    (intervalIntegral.integral_hasDerivAt_right
      ((hh_cont.mono hsub).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hh_cont r hr)
      (hh_cont.continuousAt (isOpen_Ioo.mem_nhds hr))).const_add hc
  refine ⟨h1.congr_of_eventuallyEq ?_, h2.congr_of_eventuallyEq ?_⟩
  · filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx using hu_int x hx
  · filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx using hh_int x hx

/-- Equivalence of `IsRadialEulerSolution` on an open non-vacuum domain `U ⊆ {r > 0}` with the
weighted conservative `(s, w)` formulation, where $s = r^m \rho$, $w = r^m \rho u$,
$H_1(s) = s (w / s)$, $H_2(w) = w (w / s)$, and $p = K (s / r^m)^\gamma$. -/
theorem isRadialEulerSolution_iff_weightedConservative {m K γ : ℝ} {U : Set (ℝ × ℝ)}
    {ρ u : ℝ × ℝ → ℝ} (hU : IsOpen U) (hpos : ∀ p ∈ U, 0 < p.1 ∧ 0 < ρ p) :
    let s : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ m * ρ q
    let w : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ m * ρ q * u q
    IsRadialEulerSolution m K γ U ρ u ↔
      ∀ p ∈ U,
        partialT s p + partialR (fun q ↦ s q * (w q / s q)) p = 0 ∧
        partialT w p + partialR (fun q ↦ w q * (w q / s q)) p =
          -(p.1 ^ m * partialR (fun q ↦ K * (s q / q.1 ^ m) ^ γ) p) := by
  intro s w
  have hs_pos : ∀ q ∈ U, 0 < s q := fun q hq ↦
    mul_pos (Real.rpow_pos_of_pos (hpos q hq).1 m) (hpos q hq).2
  have hH1 : ∀ p ∈ U, partialR (fun q ↦ s q * (w q / s q)) p = partialR w p := fun p hp ↦ by
    apply Filter.EventuallyEq.deriv_eq
    have hnb : (fun r' ↦ (r', p.2)) ⁻¹' U ∈ 𝓝 p.1 :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hp)
    filter_upwards [hnb] with r' hr'
    exact mul_div_cancel₀ _ (hs_pos (r', p.2) hr').ne'
  have hH2 : ∀ p ∈ U, partialR (fun q ↦ w q * (w q / s q)) p =
      partialR (fun q ↦ q.1 ^ m * ρ q * (u q) ^ 2) p := fun p hp ↦ by
    apply Filter.EventuallyEq.deriv_eq
    have hnb : (fun r' ↦ (r', p.2)) ⁻¹' U ∈ 𝓝 p.1 :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hp)
    filter_upwards [hnb] with r' hr'
    have hsr : s (r', p.2) ≠ 0 := (hs_pos (r', p.2) hr').ne'
    have hw_div : w (r', p.2) / s (r', p.2) = u (r', p.2) := by
      dsimp only [w, s]; exact mul_div_cancel_left₀ _ hsr
    rw [hw_div]; dsimp only [w]; ring
  have hP : ∀ p ∈ U, partialR (fun q ↦ K * (s q / q.1 ^ m) ^ γ) p =
      partialR (pressure K γ ρ) p := fun p hp ↦ by
    apply Filter.EventuallyEq.deriv_eq
    have hnb : (fun r' ↦ (r', p.2)) ⁻¹' U ∈ 𝓝 p.1 :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hp)
    filter_upwards [hnb] with r' hr'
    have hrm : (r' ^ m) ≠ 0 := (Real.rpow_pos_of_pos (hpos (r', p.2) hr').1 m).ne'
    simp only [s, pressure_apply, mul_div_cancel_left₀ _ hrm]
  constructor
  · intro hsol p hp
    obtain ⟨_, _, hm, hmom⟩ := hsol p hp
    rw [hH1 p hp, hH2 p hp, hP p hp]
    exact ⟨hm, by linarith⟩
  · intro hcons p hp
    obtain ⟨hm, hmom⟩ := hcons p hp
    rw [hH1 p hp] at hm
    rw [hH2 p hp, hP p hp] at hmom
    exact ⟨(hpos p hp).1, (hpos p hp).2, hm, by linarith⟩

end FormulationIdentities

end Papers.arxiv_2603_09929
