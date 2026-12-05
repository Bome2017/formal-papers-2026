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

public import Papers.arxiv_2605_14702.LinearAdjoint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Physical Cosserat Hopf Eigenmodes via Spectral Basis and Anisotropic Scaling

This module constructs the closed-form hyperbolic spectral basis for the fourth-order critical
primal and formal-adjoint transverse Cosserat eigenproblems under follower-force loading, proves
exact boundary-residual and conjugate determinant duality, and establishes the exact shear-stretch
anisotropic rescaling carrying isotropic critical Hopf eigenpairs to anisotropic ones.

## Main declarations

* `Papers.arxiv_2605_14702.primalCharacteristicDet`, `Papers.arxiv_2605_14702.primalThetaRaw`,
  `Papers.arxiv_2605_14702.primalYRaw`, `Papers.arxiv_2605_14702.adjointPsiThetaRaw`,
  `Papers.arxiv_2605_14702.adjointPsiYRaw`: closed-form hyperbolic spectral basis for the
  fourth-order transverse Cosserat eigenproblem and its formal adjoint.
* `Papers.arxiv_2605_14702.primalRaw_smooth`, `Papers.arxiv_2605_14702.adjointRaw_smooth`,
  `Papers.arxiv_2605_14702.primalRaw_bc_and_ode`,
  `Papers.arxiv_2605_14702.isGlobalPrimalEigenmode_of_det_eq_zero`,
  `Papers.arxiv_2605_14702.adjointRaw_bc_residual_eq_star_det`,
  `Papers.arxiv_2605_14702.isAdjointEigenmode_of_det_eq_zero`: smoothness, exact
  boundary-residual formula, and conjugate determinant duality showing that a single vanishing
  characteristic determinant yields smooth primal and adjoint eigenmodes for all $\tilde{\gamma}_1$.
* `Papers.arxiv_2605_14702.anisotropic_hopf_scaling`: exact shear-stretch anisotropic rescaling
  carrying any smooth isotropic critical Hopf eigenpair to a smooth anisotropic eigenpair with
  $\tilde{k}_1 \neq \tilde{k}_2$.

## Source correspondence

* Section III (`sec:hopfbifurcation`, Eqs. (13)–(17)) of `manuscript.tex` (`v2`): linearized
  Cosserat operator $\mathcal{L}$, primal boundary conditions, and $\Gamma$-weighted inner product
  (`eq:linearization`, `eq:inner product`) in isotropic and anisotropic generality.
* Section V (`sec:stuartlandau`, Eq. (29) `eq:alphabetaformulas`): critical primal and adjoint
  eigenmodes $(0, Y, \Theta)$, $(0, \Psi_Y, \Psi_\Theta)$ and denominator normalization integral
  `adjointNorm` ($\int_0^1 (\Psi_Y^* Y + \tilde{\gamma}_3 \Psi_\Theta^* \Theta)\,\mathrm{d}u$),
  preserved under `anisotropic_hopf_scaling`.
* Appendix B.4 (`sec:weaklynonlinear`): critical primal and formal-adjoint eigenvalue
  boundary-value problems (`eq:primal_eigenproblem`, `eq:adjoint_eigenproblem`) realized by the
  closed-form hyperbolic spectral basis and rescaling.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14702

/-! ### Section 1: Closed-Form Hyperbolic Basis and Derivatives -/

private noncomputable def fourTerm (a b c1 s1 c2 s2 : ℂ) (u : ℝ) : ℂ :=
  c1 * Complex.cosh (a * (u : ℂ)) + s1 * Complex.sinh (a * (u : ℂ)) +
    c2 * Complex.cosh (b * (u : ℂ)) + s2 * Complex.sinh (b * (u : ℂ))

private theorem contDiff_fourTerm (a b c1 s1 c2 s2 : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fourTerm a b c1 s1 c2 s2) := by
  have ha : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ a * (u : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  have hb : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ b * (u : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  have hc : ContDiff ℝ (⊤ : ℕ∞) Complex.cosh := Complex.contDiff_cosh.restrict_scalars ℝ
  have hs : ContDiff ℝ (⊤ : ℕ∞) Complex.sinh := Complex.contDiff_sinh.restrict_scalars ℝ
  exact (((contDiff_const.mul (hc.comp ha)).add
    (contDiff_const.mul (hs.comp ha))).add
    (contDiff_const.mul (hc.comp hb))).add
    (contDiff_const.mul (hs.comp hb))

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

private theorem hasDerivAt_fourTerm (a b c1 s1 c2 s2 : ℂ) (u : ℝ) :
    HasDerivAt (fourTerm a b c1 s1 c2 s2)
      (fourTerm a b (a * s1) (a * c1) (b * s2) (b * c2) u) u := by
  unfold fourTerm
  have h1 := (((hasDerivAt_cosh_lin a u).const_mul c1).fun_add
    ((hasDerivAt_sinh_lin a u).const_mul s1)).fun_add
    ((hasDerivAt_cosh_lin b u).const_mul c2) |>.fun_add
    ((hasDerivAt_sinh_lin b u).const_mul s2)
  convert h1 using 1
  ring

private theorem deriv_fourTerm (a b c1 s1 c2 s2 : ℂ) :
    deriv (fourTerm a b c1 s1 c2 s2) =
      fourTerm a b (a * s1) (a * c1) (b * s2) (b * c2) :=
  funext fun u ↦ (hasDerivAt_fourTerm a b c1 s1 c2 s2 u).deriv

private theorem iteratedDeriv_two_fourTerm (a b c1 s1 c2 s2 : ℂ) (u : ℝ) :
    iteratedDeriv 2 (fourTerm a b c1 s1 c2 s2) u =
      fourTerm a b (a ^ 2 * c1) (a ^ 2 * s1) (b ^ 2 * c2) (b ^ 2 * s2) u := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_fourTerm, deriv_fourTerm]
  simp only [fourTerm]; ring

private theorem fourTerm_zero (a b c1 s1 c2 s2 : ℂ) :
    fourTerm a b c1 s1 c2 s2 0 = c1 + c2 := by
  simp only [fourTerm, Complex.ofReal_zero, mul_zero, Complex.cosh_zero, Complex.sinh_zero]
  ring

private theorem fourTerm_one (a b c1 s1 c2 s2 : ℂ) :
    fourTerm a b c1 s1 c2 s2 1 =
      c1 * Complex.cosh a + s1 * Complex.sinh a +
        c2 * Complex.cosh b + s2 * Complex.sinh b := by
  rw [fourTerm, Complex.ofReal_one, mul_one, mul_one]

private theorem fourTerm_linear_eq_zero {a b c1 s1 c2 s2 : ℂ}
    (hc1 : c1 = 0) (hs1 : s1 = 0) (hc2 : c2 = 0) (hs2 : s2 = 0) (u : ℝ) :
    fourTerm a b c1 s1 c2 s2 u = 0 := by
  simp only [fourTerm, hc1, hs1, hc2, hs2, zero_mul, add_zero]

private theorem star_fourTerm (a b c1 s1 c2 s2 : ℂ) (u : ℝ) :
    star (fourTerm a b c1 s1 c2 s2 u) =
      fourTerm (star a) (star b) (star c1) (star s1) (star c2) (star s2) u := by
  have hu : star (u : ℂ) = (u : ℂ) := Complex.conj_ofReal u
  have hca : star (Complex.cosh (a * (u : ℂ))) = Complex.cosh (star a * (u : ℂ)) := by
    rw [Complex.star_def, ← Complex.cosh_conj, map_mul, ← Complex.star_def, hu]
  have hsa : star (Complex.sinh (a * (u : ℂ))) = Complex.sinh (star a * (u : ℂ)) := by
    rw [Complex.star_def, ← Complex.sinh_conj, map_mul, ← Complex.star_def, hu]
  have hcb : star (Complex.cosh (b * (u : ℂ))) = Complex.cosh (star b * (u : ℂ)) := by
    rw [Complex.star_def, ← Complex.cosh_conj, map_mul, ← Complex.star_def, hu]
  have hsb : star (Complex.sinh (b * (u : ℂ))) = Complex.sinh (star b * (u : ℂ)) := by
    rw [Complex.star_def, ← Complex.sinh_conj, map_mul, ← Complex.star_def, hu]
  simp only [fourTerm, star_add, star_mul, hca, hsa, hcb, hsb]; ring

/-! ### Section 2: Closed-Form Primal and Adjoint Spectral Construction -/

/-- Spectral coupling constant $Z = \mu \nu + i \omega_c \tilde{\gamma}_3$ where
$\mu = \tilde{k}_2 \nu + \tilde{\mathcal{F}}_c$. -/
noncomputable def primalSpectralZ (kt2 gt3 nu Fc ωc : ℝ) : ℂ :=
  ((anisoMu kt2 nu Fc * nu : ℝ) : ℂ) + Complex.I * ((ωc * gt3 : ℝ) : ℂ)

theorem primalSpectralZ_def (kt2 gt3 nu Fc ωc : ℝ) :
    primalSpectralZ kt2 gt3 nu Fc ωc =
      ((anisoMu kt2 nu Fc * nu : ℝ) : ℂ) + Complex.I * ((ωc * gt3 : ℝ) : ℂ) := by rfl

/-- First spectral auxiliary coefficient $b_1 = Z - \mu^2 / \tilde{k}_2 - r_1^2$. -/
noncomputable def primalSpectralB1 (kt2 gt3 nu Fc ωc : ℝ) (r1 : ℂ) : ℂ :=
  primalSpectralZ kt2 gt3 nu Fc ωc - ((anisoMu kt2 nu Fc ^ 2 / kt2 : ℝ) : ℂ) - r1 ^ 2

theorem primalSpectralB1_def (kt2 gt3 nu Fc ωc : ℝ) (r1 : ℂ) :
    primalSpectralB1 kt2 gt3 nu Fc ωc r1 =
      primalSpectralZ kt2 gt3 nu Fc ωc - ((anisoMu kt2 nu Fc ^ 2 / kt2 : ℝ) : ℂ) - r1 ^ 2 := by
  rfl

/-- Second spectral auxiliary coefficient $b_2 = Z - \mu^2 / \tilde{k}_2 - r_2^2$. -/
noncomputable def primalSpectralB2 (kt2 gt3 nu Fc ωc : ℝ) (r2 : ℂ) : ℂ :=
  primalSpectralZ kt2 gt3 nu Fc ωc - ((anisoMu kt2 nu Fc ^ 2 / kt2 : ℝ) : ℂ) - r2 ^ 2

theorem primalSpectralB2_def (kt2 gt3 nu Fc ωc : ℝ) (r2 : ℂ) :
    primalSpectralB2 kt2 gt3 nu Fc ωc r2 =
      primalSpectralZ kt2 gt3 nu Fc ωc - ((anisoMu kt2 nu Fc ^ 2 / kt2 : ℝ) : ℂ) - r2 ^ 2 := by
  rfl

/-- First tip-shear auxiliary coefficient $q_1 = -r_1^2 + i \omega_c \tilde{\gamma}_3$. -/
noncomputable def primalSpectralQ1 (gt3 ωc : ℝ) (r1 : ℂ) : ℂ :=
  -r1 ^ 2 + Complex.I * ((ωc * gt3 : ℝ) : ℂ)

theorem primalSpectralQ1_def (gt3 ωc : ℝ) (r1 : ℂ) :
    primalSpectralQ1 gt3 ωc r1 = -r1 ^ 2 + Complex.I * ((ωc * gt3 : ℝ) : ℂ) := by rfl

/-- Second tip-shear auxiliary coefficient $q_2 = -r_2^2 + i \omega_c \tilde{\gamma}_3$. -/
noncomputable def primalSpectralQ2 (gt3 ωc : ℝ) (r2 : ℂ) : ℂ :=
  -r2 ^ 2 + Complex.I * ((ωc * gt3 : ℝ) : ℂ)

theorem primalSpectralQ2_def (gt3 ωc : ℝ) (r2 : ℂ) :
    primalSpectralQ2 gt3 ωc r2 = -r2 ^ 2 + Complex.I * ((ωc * gt3 : ℝ) : ℂ) := by rfl

/-- Boundary matrix entry $m_{11} = r_1 \sinh r_1 - r_2 \sinh r_2$. -/
noncomputable def primalMatrix11 (r1 r2 : ℂ) : ℂ :=
  r1 * Complex.sinh r1 - r2 * Complex.sinh r2

theorem primalMatrix11_def (r1 r2 : ℂ) :
    primalMatrix11 r1 r2 = r1 * Complex.sinh r1 - r2 * Complex.sinh r2 := by rfl

/-- Boundary matrix entry $m_{12} = b_2 \cosh r_1 - b_1 \cosh r_2$. -/
noncomputable def primalMatrix12 (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) : ℂ :=
  primalSpectralB2 kt2 gt3 nu Fc ωc r2 * Complex.cosh r1 -
    primalSpectralB1 kt2 gt3 nu Fc ωc r1 * Complex.cosh r2

theorem primalMatrix12_def (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) :
    primalMatrix12 kt2 gt3 nu Fc ωc r1 r2 =
      primalSpectralB2 kt2 gt3 nu Fc ωc r2 * Complex.cosh r1 -
        primalSpectralB1 kt2 gt3 nu Fc ωc r1 * Complex.cosh r2 := by rfl

/-- Boundary matrix entry $m_{21} = q_1 \cosh r_1 - q_2 \cosh r_2$. -/
noncomputable def primalMatrix21 (gt3 ωc : ℝ) (r1 r2 : ℂ) : ℂ :=
  primalSpectralQ1 gt3 ωc r1 * Complex.cosh r1 - primalSpectralQ2 gt3 ωc r2 * Complex.cosh r2

theorem primalMatrix21_def (gt3 ωc : ℝ) (r1 r2 : ℂ) :
    primalMatrix21 gt3 ωc r1 r2 =
      primalSpectralQ1 gt3 ωc r1 * Complex.cosh r1 -
        primalSpectralQ2 gt3 ωc r2 * Complex.cosh r2 := by rfl

/-- Boundary matrix entry $m_{22} = b_2 q_1 \sinh r_1 / r_1 - b_1 q_2 \sinh r_2 / r_2$. -/
noncomputable def primalMatrix22 (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) : ℂ :=
  primalSpectralB2 kt2 gt3 nu Fc ωc r2 * primalSpectralQ1 gt3 ωc r1 * Complex.sinh r1 / r1 -
    primalSpectralB1 kt2 gt3 nu Fc ωc r1 * primalSpectralQ2 gt3 ωc r2 * Complex.sinh r2 / r2

theorem primalMatrix22_def (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) :
    primalMatrix22 kt2 gt3 nu Fc ωc r1 r2 =
      primalSpectralB2 kt2 gt3 nu Fc ωc r2 * primalSpectralQ1 gt3 ωc r1 * Complex.sinh r1 / r1 -
        primalSpectralB1 kt2 gt3 nu Fc ωc r1 * primalSpectralQ2 gt3 ωc r2 *
          Complex.sinh r2 / r2 := by rfl

/-- Characteristic boundary determinant $\det M = m_{11} m_{22} - m_{12} m_{21}$ of the primal
transverse Cosserat boundary-value problem. -/
noncomputable def primalCharacteristicDet (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) : ℂ :=
  primalMatrix11 r1 r2 * primalMatrix22 kt2 gt3 nu Fc ωc r1 r2 -
    primalMatrix12 kt2 gt3 nu Fc ωc r1 r2 * primalMatrix21 gt3 ωc r1 r2

theorem primalCharacteristicDet_def (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) :
    primalCharacteristicDet kt2 gt3 nu Fc ωc r1 r2 =
      primalMatrix11 r1 r2 * primalMatrix22 kt2 gt3 nu Fc ωc r1 r2 -
        primalMatrix12 kt2 gt3 nu Fc ωc r1 r2 * primalMatrix21 gt3 ωc r1 r2 := by rfl

/-- Unnormalized angular spectral mode $\Theta_{\mathrm{raw}}(u)$ satisfying clamping at $u = 0$
and zero bending moment $\Theta_{\mathrm{raw}}'(1) = 0$ identically. -/
noncomputable def primalThetaRaw (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) (u : ℝ) : ℂ :=
  let m11 := primalMatrix11 r1 r2
  let m12 := primalMatrix12 kt2 gt3 nu Fc ωc r1 r2
  let b1 := primalSpectralB1 kt2 gt3 nu Fc ωc r1
  let b2 := primalSpectralB2 kt2 gt3 nu Fc ωc r2
  m12 * (Complex.cosh (r1 * (u : ℂ)) - Complex.cosh (r2 * (u : ℂ))) -
    m11 * (b2 * Complex.sinh (r1 * (u : ℂ)) / r1 - b1 * Complex.sinh (r2 * (u : ℂ)) / r2)

theorem primalThetaRaw_def (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) (u : ℝ) :
    primalThetaRaw kt2 gt3 nu Fc ωc r1 r2 u =
      primalMatrix12 kt2 gt3 nu Fc ωc r1 r2 *
          (Complex.cosh (r1 * (u : ℂ)) - Complex.cosh (r2 * (u : ℂ))) -
        primalMatrix11 r1 r2 *
          (primalSpectralB2 kt2 gt3 nu Fc ωc r2 * Complex.sinh (r1 * (u : ℂ)) / r1 -
            primalSpectralB1 kt2 gt3 nu Fc ωc r1 * Complex.sinh (r2 * (u : ℂ)) / r2) := by rfl

/-- Unnormalized transverse spectral mode $Y_{\mathrm{raw}}(u)$ paired with `primalThetaRaw`. -/
noncomputable def primalYRaw (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) (u : ℝ) : ℂ :=
  let mu : ℂ := (anisoMu kt2 nu Fc : ℂ)
  let m11 := primalMatrix11 r1 r2
  let m12 := primalMatrix12 kt2 gt3 nu Fc ωc r1 r2
  let b1 := primalSpectralB1 kt2 gt3 nu Fc ωc r1
  let b2 := primalSpectralB2 kt2 gt3 nu Fc ωc r2
  m12 * ((kt2 : ℂ) * b1 * r1 * Complex.sinh (r1 * (u : ℂ)) -
      (kt2 : ℂ) * b2 * r2 * Complex.sinh (r2 * (u : ℂ))) / (Complex.I * (ωc : ℂ) * mu) -
    m11 * (mu / (kt2 : ℂ)) * (Complex.cosh (r1 * (u : ℂ)) - Complex.cosh (r2 * (u : ℂ)))

theorem primalYRaw_def (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) (u : ℝ) :
    primalYRaw kt2 gt3 nu Fc ωc r1 r2 u =
      primalMatrix12 kt2 gt3 nu Fc ωc r1 r2 *
          ((kt2 : ℂ) * primalSpectralB1 kt2 gt3 nu Fc ωc r1 * r1 * Complex.sinh (r1 * (u : ℂ)) -
            (kt2 : ℂ) * primalSpectralB2 kt2 gt3 nu Fc ωc r2 * r2 * Complex.sinh (r2 * (u : ℂ))) /
          (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ)) -
        primalMatrix11 r1 r2 * ((anisoMu kt2 nu Fc : ℂ) / (kt2 : ℂ)) *
          (Complex.cosh (r1 * (u : ℂ)) - Complex.cosh (r2 * (u : ℂ))) := by rfl

/-- Adjoint boundary coefficient $m^{\mathrm{adj}}_{11} = \bar{b}_1 \cosh \bar{r}_1 -
\bar{b}_2 \cosh \bar{r}_2$. -/
noncomputable def adjointMatrix11 (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) : ℂ :=
  star (primalSpectralB1 kt2 gt3 nu Fc ωc r1) * Complex.cosh (star r1) -
    star (primalSpectralB2 kt2 gt3 nu Fc ωc r2) * Complex.cosh (star r2)

theorem adjointMatrix11_def (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) :
    adjointMatrix11 kt2 gt3 nu Fc ωc r1 r2 =
      star (primalSpectralB1 kt2 gt3 nu Fc ωc r1) * Complex.cosh (star r1) -
        star (primalSpectralB2 kt2 gt3 nu Fc ωc r2) * Complex.cosh (star r2) := by rfl

/-- Adjoint boundary coefficient $m^{\mathrm{adj}}_{12} = \bar{b}_1 \bar{b}_2
(\sinh \bar{r}_1 / \bar{r}_1 - \sinh \bar{r}_2 / \bar{r}_2)$. -/
noncomputable def adjointMatrix12 (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) : ℂ :=
  star (primalSpectralB1 kt2 gt3 nu Fc ωc r1) * star (primalSpectralB2 kt2 gt3 nu Fc ωc r2) *
    (Complex.sinh (star r1) / star r1 - Complex.sinh (star r2) / star r2)

theorem adjointMatrix12_def (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) :
    adjointMatrix12 kt2 gt3 nu Fc ωc r1 r2 =
      star (primalSpectralB1 kt2 gt3 nu Fc ωc r1) * star (primalSpectralB2 kt2 gt3 nu Fc ωc r2) *
        (Complex.sinh (star r1) / star r1 - Complex.sinh (star r2) / star r2) := by rfl

/-- Unnormalized adjoint angular mode $\Psi_{\Theta,\mathrm{raw}}(u)$ at eigenvalue $-i\omega_c$. -/
noncomputable def adjointPsiThetaRaw (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) (u : ℝ) : ℂ :=
  let ma11 := adjointMatrix11 kt2 gt3 nu Fc ωc r1 r2
  let ma12 := adjointMatrix12 kt2 gt3 nu Fc ωc r1 r2
  let ba1 := star (primalSpectralB1 kt2 gt3 nu Fc ωc r1)
  let ba2 := star (primalSpectralB2 kt2 gt3 nu Fc ωc r2)
  ma12 * (Complex.cosh (star r1 * (u : ℂ)) - Complex.cosh (star r2 * (u : ℂ))) -
    ma11 * (ba2 * Complex.sinh (star r1 * (u : ℂ)) / star r1 -
      ba1 * Complex.sinh (star r2 * (u : ℂ)) / star r2)

theorem adjointPsiThetaRaw_def (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) (u : ℝ) :
    adjointPsiThetaRaw kt2 gt3 nu Fc ωc r1 r2 u =
      adjointMatrix12 kt2 gt3 nu Fc ωc r1 r2 *
          (Complex.cosh (star r1 * (u : ℂ)) - Complex.cosh (star r2 * (u : ℂ))) -
        adjointMatrix11 kt2 gt3 nu Fc ωc r1 r2 *
          (star (primalSpectralB2 kt2 gt3 nu Fc ωc r2) *
              Complex.sinh (star r1 * (u : ℂ)) / star r1 -
            star (primalSpectralB1 kt2 gt3 nu Fc ωc r1) *
              Complex.sinh (star r2 * (u : ℂ)) / star r2) := by rfl

/-- Unnormalized adjoint transverse mode $\Psi_{Y,\mathrm{raw}}(u)$ paired with
`adjointPsiThetaRaw`. -/
noncomputable def adjointPsiYRaw (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) (u : ℝ) : ℂ :=
  let mu : ℂ := (anisoMu kt2 nu Fc : ℂ)
  let ma11 := adjointMatrix11 kt2 gt3 nu Fc ωc r1 r2
  let ma12 := adjointMatrix12 kt2 gt3 nu Fc ωc r1 r2
  let ba1 := star (primalSpectralB1 kt2 gt3 nu Fc ωc r1)
  let ba2 := star (primalSpectralB2 kt2 gt3 nu Fc ωc r2)
  ma12 * ((kt2 : ℂ) * ba1 * star r1 * Complex.sinh (star r1 * (u : ℂ)) -
      (kt2 : ℂ) * ba2 * star r2 * Complex.sinh (star r2 * (u : ℂ))) /
      (-(Complex.I * (ωc : ℂ) * mu)) -
    ma11 * (mu / (kt2 : ℂ)) *
      (Complex.cosh (star r1 * (u : ℂ)) - Complex.cosh (star r2 * (u : ℂ)))

theorem adjointPsiYRaw_def (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) (u : ℝ) :
    adjointPsiYRaw kt2 gt3 nu Fc ωc r1 r2 u =
      adjointMatrix12 kt2 gt3 nu Fc ωc r1 r2 *
          ((kt2 : ℂ) * star (primalSpectralB1 kt2 gt3 nu Fc ωc r1) * star r1 *
              Complex.sinh (star r1 * (u : ℂ)) -
            (kt2 : ℂ) * star (primalSpectralB2 kt2 gt3 nu Fc ωc r2) * star r2 *
              Complex.sinh (star r2 * (u : ℂ))) /
          (-(Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ))) -
        adjointMatrix11 kt2 gt3 nu Fc ωc r1 r2 * ((anisoMu kt2 nu Fc : ℂ) / (kt2 : ℂ)) *
          (Complex.cosh (star r1 * (u : ℂ)) - Complex.cosh (star r2 * (u : ℂ))) := by rfl

private theorem primalThetaRaw_eq_fourTerm (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) :
    primalThetaRaw kt2 gt3 nu Fc ωc r1 r2 =
      fourTerm r1 r2
        (primalMatrix12 kt2 gt3 nu Fc ωc r1 r2)
        (-(primalMatrix11 r1 r2 * primalSpectralB2 kt2 gt3 nu Fc ωc r2 / r1))
        (-primalMatrix12 kt2 gt3 nu Fc ωc r1 r2)
        (primalMatrix11 r1 r2 * primalSpectralB1 kt2 gt3 nu Fc ωc r1 / r2) := by
  ext u; simp only [primalThetaRaw, fourTerm]; ring

private theorem primalYRaw_eq_fourTerm (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) :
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
  ext u; simp only [primalYRaw, fourTerm]; ring

private theorem adjointPsiThetaRaw_eq_fourTerm (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) :
    adjointPsiThetaRaw kt2 gt3 nu Fc ωc r1 r2 =
      fourTerm (star r1) (star r2)
        (adjointMatrix12 kt2 gt3 nu Fc ωc r1 r2)
        (-(adjointMatrix11 kt2 gt3 nu Fc ωc r1 r2 *
          star (primalSpectralB2 kt2 gt3 nu Fc ωc r2) / star r1))
        (-adjointMatrix12 kt2 gt3 nu Fc ωc r1 r2)
        (adjointMatrix11 kt2 gt3 nu Fc ωc r1 r2 *
          star (primalSpectralB1 kt2 gt3 nu Fc ωc r1) / star r2) := by
  ext u; simp only [adjointPsiThetaRaw, fourTerm]; ring

private theorem adjointPsiYRaw_eq_fourTerm (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) :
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
  ext u; simp only [adjointPsiYRaw, fourTerm]; ring

/-- Both `primalYRaw` and `primalThetaRaw` are globally $C^\infty$ on $\mathbb{R}$. -/
theorem primalRaw_smooth (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (primalYRaw kt2 gt3 nu Fc ωc r1 r2) ∧
      ContDiff ℝ (⊤ : ℕ∞) (primalThetaRaw kt2 gt3 nu Fc ωc r1 r2) := by
  rw [primalYRaw_eq_fourTerm, primalThetaRaw_eq_fourTerm]
  exact ⟨contDiff_fourTerm _ _ _ _ _ _, contDiff_fourTerm _ _ _ _ _ _⟩

/-- Both `adjointPsiYRaw` and `adjointPsiThetaRaw` are globally $C^\infty$ on $\mathbb{R}$. -/
theorem adjointRaw_smooth (kt2 gt3 nu Fc ωc : ℝ) (r1 r2 : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (adjointPsiYRaw kt2 gt3 nu Fc ωc r1 r2) ∧
      ContDiff ℝ (⊤ : ℕ∞) (adjointPsiThetaRaw kt2 gt3 nu Fc ωc r1 r2) := by
  rw [adjointPsiYRaw_eq_fourTerm, adjointPsiThetaRaw_eq_fourTerm]
  exact ⟨contDiff_fourTerm _ _ _ _ _ _, contDiff_fourTerm _ _ _ _ _ _⟩

private theorem spectral_b_identities {kt2 gt3 nu Fc ωc : ℝ} {r1 r2 : ℂ}
    (hkt2 : kt2 ≠ 0)
    (hsum : r1 ^ 2 + r2 ^ 2 =
      ((kt2 : ℂ) * primalSpectralZ kt2 gt3 nu Fc ωc - ((anisoMu kt2 nu Fc ^ 2 : ℝ) : ℂ) +
        Complex.I * (ωc : ℂ)) / (kt2 : ℂ))
    (hprod : r1 ^ 2 * r2 ^ 2 =
      Complex.I * (ωc : ℂ) * primalSpectralZ kt2 gt3 nu Fc ωc / (kt2 : ℂ)) :
    let b1 := primalSpectralB1 kt2 gt3 nu Fc ωc r1
    let b2 := primalSpectralB2 kt2 gt3 nu Fc ωc r2
    let mu : ℂ := (anisoMu kt2 nu Fc : ℂ)
    b1 = r2 ^ 2 - Complex.I * (ωc : ℂ) / (kt2 : ℂ) ∧
    b2 = r1 ^ 2 - Complex.I * (ωc : ℂ) / (kt2 : ℂ) ∧
    b1 * b2 = Complex.I * (ωc : ℂ) * mu ^ 2 / (kt2 : ℂ) ^ 2 ∧
    primalSpectralQ1 gt3 ωc r1 = b1 + (Fc : ℂ) * mu / (kt2 : ℂ) ∧
    primalSpectralQ2 gt3 ωc r2 = b2 + (Fc : ℂ) * mu / (kt2 : ℂ) := by
  intro b1 b2 mu
  have hkt2_c : (kt2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkt2
  have hmu_eq : mu = (kt2 : ℂ) * (nu : ℂ) + (Fc : ℂ) := by
    simp only [mu, anisoMu_def, Complex.ofReal_add, Complex.ofReal_mul]
  have hZ_eq : primalSpectralZ kt2 gt3 nu Fc ωc =
      mu * (nu : ℂ) + Complex.I * (ωc : ℂ) * (gt3 : ℂ) := by
    simp only [primalSpectralZ_def, mu, Complex.ofReal_mul]; ring
  have hb1_def : b1 = primalSpectralZ kt2 gt3 nu Fc ωc - mu ^ 2 / (kt2 : ℂ) - r1 ^ 2 := by
    simp only [b1, primalSpectralB1_def, mu, Complex.ofReal_div, Complex.ofReal_pow]
  have hb2_def : b2 = primalSpectralZ kt2 gt3 nu Fc ωc - mu ^ 2 / (kt2 : ℂ) - r2 ^ 2 := by
    simp only [b2, primalSpectralB2_def, mu, Complex.ofReal_div, Complex.ofReal_pow]
  have hsum' : (kt2 : ℂ) * (r1 ^ 2 + r2 ^ 2) =
      (kt2 : ℂ) * primalSpectralZ kt2 gt3 nu Fc ωc - mu ^ 2 + Complex.I * (ωc : ℂ) := by
    have h := congrArg ((kt2 : ℂ) * ·) hsum
    simp only [mu, Complex.ofReal_pow] at h ⊢
    calc (kt2 : ℂ) * (r1 ^ 2 + r2 ^ 2)
      _ = (kt2 : ℂ) * (((kt2 : ℂ) * primalSpectralZ kt2 gt3 nu Fc ωc -
            (anisoMu kt2 nu Fc : ℂ) ^ 2 + Complex.I * (ωc : ℂ)) / (kt2 : ℂ)) := h
      _ = _ := by field_simp [hkt2_c]
  have hprod' : (kt2 : ℂ) * (r1 ^ 2 * r2 ^ 2) =
      Complex.I * (ωc : ℂ) * primalSpectralZ kt2 gt3 nu Fc ωc := by
    have h := congrArg ((kt2 : ℂ) * ·) hprod
    calc (kt2 : ℂ) * (r1 ^ 2 * r2 ^ 2)
      _ = (kt2 : ℂ) * (Complex.I * (ωc : ℂ) * primalSpectralZ kt2 gt3 nu Fc ωc / (kt2 : ℂ)) := h
      _ = _ := by field_simp [hkt2_c]
  have hb1 : b1 = r2 ^ 2 - Complex.I * (ωc : ℂ) / (kt2 : ℂ) := by
    rw [hb1_def]; apply mul_left_cancel₀ hkt2_c
    have hlhs : (kt2 : ℂ) * (primalSpectralZ kt2 gt3 nu Fc ωc - mu ^ 2 / (kt2 : ℂ) - r1 ^ 2) =
        (kt2 : ℂ) * primalSpectralZ kt2 gt3 nu Fc ωc - mu ^ 2 - (kt2 : ℂ) * r1 ^ 2 := by
      field_simp [hkt2_c]
    have hrhs : (kt2 : ℂ) * (r2 ^ 2 - Complex.I * (ωc : ℂ) / (kt2 : ℂ)) =
        (kt2 : ℂ) * r2 ^ 2 - Complex.I * (ωc : ℂ) := by field_simp [hkt2_c]
    rw [hlhs, hrhs]; linear_combination -hsum'
  have hb2 : b2 = r1 ^ 2 - Complex.I * (ωc : ℂ) / (kt2 : ℂ) := by
    rw [hb2_def]; apply mul_left_cancel₀ hkt2_c
    have hlhs : (kt2 : ℂ) * (primalSpectralZ kt2 gt3 nu Fc ωc - mu ^ 2 / (kt2 : ℂ) - r2 ^ 2) =
        (kt2 : ℂ) * primalSpectralZ kt2 gt3 nu Fc ωc - mu ^ 2 - (kt2 : ℂ) * r2 ^ 2 := by
      field_simp [hkt2_c]
    have hrhs : (kt2 : ℂ) * (r1 ^ 2 - Complex.I * (ωc : ℂ) / (kt2 : ℂ)) =
        (kt2 : ℂ) * r1 ^ 2 - Complex.I * (ωc : ℂ) := by field_simp [hkt2_c]
    rw [hlhs, hrhs]; linear_combination -hsum'
  have hbprod : b1 * b2 = Complex.I * (ωc : ℂ) * mu ^ 2 / (kt2 : ℂ) ^ 2 := by
    rw [hb1, hb2]
    apply mul_left_cancel₀ (pow_ne_zero 2 hkt2_c)
    have hlhs : (kt2 : ℂ) ^ 2 *
        ((r2 ^ 2 - Complex.I * (ωc : ℂ) / (kt2 : ℂ)) *
          (r1 ^ 2 - Complex.I * (ωc : ℂ) / (kt2 : ℂ))) =
        ((kt2 : ℂ) * r2 ^ 2 - Complex.I * (ωc : ℂ)) *
          ((kt2 : ℂ) * r1 ^ 2 - Complex.I * (ωc : ℂ)) := by
      field_simp [hkt2_c]
    have hrhs : (kt2 : ℂ) ^ 2 * (Complex.I * (ωc : ℂ) * mu ^ 2 / (kt2 : ℂ) ^ 2) =
        Complex.I * (ωc : ℂ) * mu ^ 2 := by field_simp [hkt2_c]
    rw [hlhs, hrhs]
    linear_combination (kt2 : ℂ) * hprod' - Complex.I * (ωc : ℂ) * hsum'
  have hq1 : primalSpectralQ1 gt3 ωc r1 = b1 + (Fc : ℂ) * mu / (kt2 : ℂ) := by
    rw [primalSpectralQ1_def, hb1_def, hZ_eq, hmu_eq]
    simp only [Complex.ofReal_mul]; field_simp [hkt2_c]; ring
  have hq2 : primalSpectralQ2 gt3 ωc r2 = b2 + (Fc : ℂ) * mu / (kt2 : ℂ) := by
    rw [primalSpectralQ2_def, hb2_def, hZ_eq, hmu_eq]
    simp only [Complex.ofReal_mul]; field_simp [hkt2_c]; ring
  exact ⟨hb1, hb2, hbprod, hq1, hq2⟩

/-- Exact primal boundary evaluations, bulk ODE satisfaction on $\mathbb{R}$, and tip-shear
residual formula $Y_{\mathrm{raw}}'(1) - \nu \Theta_{\mathrm{raw}}(1) = -\det M / \mu$. -/
theorem primalRaw_bc_and_ode {kt2 gt3 nu Fc ωc : ℝ} {r1 r2 : ℂ}
    (hkt2 : kt2 ≠ 0) (hωc : ωc ≠ 0) (hmu : anisoMu kt2 nu Fc ≠ 0)
    (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (hsum : r1 ^ 2 + r2 ^ 2 =
      ((kt2 : ℂ) * primalSpectralZ kt2 gt3 nu Fc ωc - ((anisoMu kt2 nu Fc ^ 2 : ℝ) : ℂ) +
        Complex.I * (ωc : ℂ)) / (kt2 : ℂ))
    (hprod : r1 ^ 2 * r2 ^ 2 =
      Complex.I * (ωc : ℂ) * primalSpectralZ kt2 gt3 nu Fc ωc / (kt2 : ℂ)) :
    let Y := primalYRaw kt2 gt3 nu Fc ωc r1 r2
    let Θ := primalThetaRaw kt2 gt3 nu Fc ωc r1 r2
    Y 0 = 0 ∧ Θ 0 = 0 ∧ deriv Θ 1 = 0 ∧
      deriv Y 1 - (nu : ℂ) * Θ 1 =
        -primalCharacteristicDet kt2 gt3 nu Fc ωc r1 r2 / (anisoMu kt2 nu Fc : ℂ) ∧
      ∀ u : ℝ,
        (kt2 : ℂ) * iteratedDeriv 2 Y u - (anisoMu kt2 nu Fc : ℂ) * deriv Θ u =
          Complex.I * (ωc : ℂ) * Y u ∧
        iteratedDeriv 2 Θ u + (anisoMu kt2 nu Fc : ℂ) * (deriv Y u - (nu : ℂ) * Θ u) =
          (gt3 : ℂ) * (Complex.I * (ωc : ℂ) * Θ u) := by
  intro Y Θ
  have hkt2_c : (kt2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkt2
  have hωc_c : (ωc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωc
  have hmu_c : (anisoMu kt2 nu Fc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmu
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  obtain ⟨hb1, hb2, hbprod, hq1, hq2⟩ := spectral_b_identities hkt2 hsum hprod
  have hY_ft := primalYRaw_eq_fourTerm kt2 gt3 nu Fc ωc r1 r2
  have hΘ_ft := primalThetaRaw_eq_fourTerm kt2 gt3 nu Fc ωc r1 r2
  have hY0 : Y 0 = 0 := by change primalYRaw _ _ _ _ _ _ _ 0 = 0; rw [hY_ft, fourTerm_zero]; ring
  have hΘ0 : Θ 0 = 0 := by
    change primalThetaRaw _ _ _ _ _ _ _ 0 = 0; rw [hΘ_ft, fourTerm_zero]; ring
  have hdΘ1 : deriv Θ 1 = 0 := by
    change deriv (primalThetaRaw kt2 gt3 nu Fc ωc r1 r2) 1 = 0
    rw [hΘ_ft, deriv_fourTerm, fourTerm_one]
    simp only [primalMatrix11_def, primalMatrix12_def]
    field_simp [hr1, hr2]; ring
  have hprod_c : (kt2 : ℂ) * (r1 ^ 2 * r2 ^ 2) =
      Complex.I * (ωc : ℂ) *
        ((anisoMu kt2 nu Fc : ℂ) * (nu : ℂ) + Complex.I * (ωc : ℂ) * (gt3 : ℂ)) := by
    have h := congrArg ((kt2 : ℂ) * ·) hprod
    have hZ : primalSpectralZ kt2 gt3 nu Fc ωc =
        (anisoMu kt2 nu Fc : ℂ) * (nu : ℂ) + Complex.I * (ωc : ℂ) * (gt3 : ℂ) := by
      simp only [primalSpectralZ_def, Complex.ofReal_mul]; ring
    rw [← hZ]
    calc (kt2 : ℂ) * (r1 ^ 2 * r2 ^ 2)
      _ = (kt2 : ℂ) * (Complex.I * (ωc : ℂ) * primalSpectralZ kt2 gt3 nu Fc ωc / (kt2 : ℂ)) := h
      _ = _ := by field_simp [hkt2_c]
  have hb1_r : (kt2 : ℂ) * r1 ^ 2 - Complex.I * (ωc : ℂ) =
      (kt2 : ℂ) * primalSpectralB2 kt2 gt3 nu Fc ωc r2 := by rw [hb2]; field_simp [hkt2_c]
  have hb2_r : (kt2 : ℂ) * r2 ^ 2 - Complex.I * (ωc : ℂ) =
      (kt2 : ℂ) * primalSpectralB1 kt2 gt3 nu Fc ωc r1 := by rw [hb1]; field_simp [hkt2_c]
  have hbprod_k : (kt2 : ℂ) ^ 2 *
      (primalSpectralB1 kt2 gt3 nu Fc ωc r1 * primalSpectralB2 kt2 gt3 nu Fc ωc r2) =
      Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ) ^ 2 := by rw [hbprod]; field_simp [hkt2_c]
  -- Exact evaluation of `kt2 * b_k * r_k^2 / (I * ωc * mu)`!
  have hbk1 : (kt2 : ℂ) * primalSpectralB1 kt2 gt3 nu Fc ωc r1 * r1 ^ 2 /
        (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ)) =
      (nu : ℂ) + primalSpectralQ1 gt3 ωc r1 / (anisoMu kt2 nu Fc : ℂ) := by
    have hnum : (kt2 : ℂ) * primalSpectralB1 kt2 gt3 nu Fc ωc r1 * r1 ^ 2 =
        Complex.I * (ωc : ℂ) * ((anisoMu kt2 nu Fc : ℂ) * (nu : ℂ) +
          primalSpectralQ1 gt3 ωc r1) := by
      rw [primalSpectralQ1_def]; simp only [Complex.ofReal_mul]
      linear_combination r1 ^ 2 * hb2_r.symm + hprod_c
    rw [hnum]; field_simp [hI, hωc_c, hmu_c]
  have hbk2 : (kt2 : ℂ) * primalSpectralB2 kt2 gt3 nu Fc ωc r2 * r2 ^ 2 /
        (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ)) =
      (nu : ℂ) + primalSpectralQ2 gt3 ωc r2 / (anisoMu kt2 nu Fc : ℂ) := by
    have hnum : (kt2 : ℂ) * primalSpectralB2 kt2 gt3 nu Fc ωc r2 * r2 ^ 2 =
        Complex.I * (ωc : ℂ) * ((anisoMu kt2 nu Fc : ℂ) * (nu : ℂ) +
          primalSpectralQ2 gt3 ωc r2) := by
      rw [primalSpectralQ2_def]; simp only [Complex.ofReal_mul]
      linear_combination r2 ^ 2 * hb1_r.symm + hprod_c
    rw [hnum]; field_simp [hI, hωc_c, hmu_c]
  have hbcY1 : deriv Y 1 - (nu : ℂ) * Θ 1 =
      -primalCharacteristicDet kt2 gt3 nu Fc ωc r1 r2 / (anisoMu kt2 nu Fc : ℂ) := by
    change deriv (primalYRaw kt2 gt3 nu Fc ωc r1 r2) 1 -
        (nu : ℂ) * primalThetaRaw kt2 gt3 nu Fc ωc r1 r2 1 = _
    rw [hY_ft, hΘ_ft, deriv_fourTerm, fourTerm_one, fourTerm_one, primalCharacteristicDet_def,
      primalMatrix21_def, primalMatrix22_def]
    have ht1 : r1 * (primalMatrix12 kt2 gt3 nu Fc ωc r1 r2 * (kt2 : ℂ) *
          primalSpectralB1 kt2 gt3 nu Fc ωc r1 * r1 /
          (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ))) =
        primalMatrix12 kt2 gt3 nu Fc ωc r1 r2 *
          ((nu : ℂ) + primalSpectralQ1 gt3 ωc r1 / (anisoMu kt2 nu Fc : ℂ)) := by
      rw [← hbk1]; ring
    have ht2 : r2 * -(primalMatrix12 kt2 gt3 nu Fc ωc r1 r2 * (kt2 : ℂ) *
          primalSpectralB2 kt2 gt3 nu Fc ωc r2 * r2 /
          (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ))) =
        -primalMatrix12 kt2 gt3 nu Fc ωc r1 r2 *
          ((nu : ℂ) + primalSpectralQ2 gt3 ωc r2 / (anisoMu kt2 nu Fc : ℂ)) := by
      rw [← hbk2]; ring
    rw [ht1, ht2, hq1, hq2]
    have hmu_eq : (anisoMu kt2 nu Fc : ℂ) = (kt2 : ℂ) * (nu : ℂ) + (Fc : ℂ) := by
      simp [anisoMu_def]
    field_simp [hmu_c, hkt2_c, hr1, hr2]
    apply mul_left_cancel₀ hkt2_c
    linear_combination
      (r1 * Complex.sinh r2 * primalMatrix11 r1 r2 * (anisoMu kt2 nu Fc : ℂ) ^ 2) * hb2_r +
      (r2 * Complex.sinh r1 * primalMatrix11 r1 r2 * (anisoMu kt2 nu Fc : ℂ) ^ 2) * (-hb1_r) +
      (primalMatrix11 r1 r2 * (r2 * Complex.sinh r1 - r1 * Complex.sinh r2)) * hbprod_k +
      ((kt2 : ℂ) * (anisoMu kt2 nu Fc : ℂ) * primalMatrix11 r1 r2 *
        (r1 * primalSpectralB1 kt2 gt3 nu Fc ωc r1 * Complex.sinh r2 -
          r2 * primalSpectralB2 kt2 gt3 nu Fc ωc r2 * Complex.sinh r1)) * hmu_eq
  refine ⟨hY0, hΘ0, hdΘ1, hbcY1, fun u ↦ ?_⟩
  change (kt2 : ℂ) * iteratedDeriv 2 (primalYRaw kt2 gt3 nu Fc ωc r1 r2) u -
      (anisoMu kt2 nu Fc : ℂ) * deriv (primalThetaRaw kt2 gt3 nu Fc ωc r1 r2) u =
      Complex.I * (ωc : ℂ) * primalYRaw kt2 gt3 nu Fc ωc r1 r2 u ∧
    iteratedDeriv 2 (primalThetaRaw kt2 gt3 nu Fc ωc r1 r2) u +
      (anisoMu kt2 nu Fc : ℂ) *
        (deriv (primalYRaw kt2 gt3 nu Fc ωc r1 r2) u -
          (nu : ℂ) * primalThetaRaw kt2 gt3 nu Fc ωc r1 r2 u) =
      (gt3 : ℂ) * (Complex.I * (ωc : ℂ) * primalThetaRaw kt2 gt3 nu Fc ωc r1 r2 u)
  rw [hY_ft, hΘ_ft, iteratedDeriv_two_fourTerm, iteratedDeriv_two_fourTerm,
    deriv_fourTerm, deriv_fourTerm]
  constructor
  · rw [← sub_eq_zero]
    trans fourTerm r1 r2
      (((kt2 : ℂ) * r1 ^ 2 - Complex.I * (ωc : ℂ)) *
          (-(primalMatrix11 r1 r2 * ((anisoMu kt2 nu Fc : ℂ) / (kt2 : ℂ)))) -
        (anisoMu kt2 nu Fc : ℂ) *
          (r1 * -(primalMatrix11 r1 r2 * primalSpectralB2 kt2 gt3 nu Fc ωc r2 / r1)))
      (((kt2 : ℂ) * r1 ^ 2 - Complex.I * (ωc : ℂ)) *
          (primalMatrix12 kt2 gt3 nu Fc ωc r1 r2 * (kt2 : ℂ) *
            primalSpectralB1 kt2 gt3 nu Fc ωc r1 * r1 /
            (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ))) -
        (anisoMu kt2 nu Fc : ℂ) * (r1 * primalMatrix12 kt2 gt3 nu Fc ωc r1 r2))
      (((kt2 : ℂ) * r2 ^ 2 - Complex.I * (ωc : ℂ)) *
          (primalMatrix11 r1 r2 * ((anisoMu kt2 nu Fc : ℂ) / (kt2 : ℂ))) -
        (anisoMu kt2 nu Fc : ℂ) *
          (r2 * (primalMatrix11 r1 r2 * primalSpectralB1 kt2 gt3 nu Fc ωc r1 / r2)))
      (((kt2 : ℂ) * r2 ^ 2 - Complex.I * (ωc : ℂ)) *
          (-(primalMatrix12 kt2 gt3 nu Fc ωc r1 r2 * (kt2 : ℂ) *
            primalSpectralB2 kt2 gt3 nu Fc ωc r2 * r2 /
            (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ)))) -
        (anisoMu kt2 nu Fc : ℂ) * (r2 * -primalMatrix12 kt2 gt3 nu Fc ωc r1 r2)) u
    · simp only [fourTerm]; ring
    · refine fourTerm_linear_eq_zero ?_ ?_ ?_ ?_ u
      · rw [hb1_r]; field_simp [hkt2_c, hr1]; ring
      · rw [hb1_r]; field_simp [hI, hωc_c, hmu_c]
        linear_combination (primalMatrix12 kt2 gt3 nu Fc ωc r1 r2 * r1) * hbprod_k
      · rw [hb2_r]; field_simp [hkt2_c, hr2]; ring
      · rw [hb2_r]; field_simp [hI, hωc_c, hmu_c]
        linear_combination -(primalMatrix12 kt2 gt3 nu Fc ωc r1 r2 * r2) * hbprod_k
  · rw [← sub_eq_zero]
    trans fourTerm r1 r2
      (r1 ^ 2 * primalMatrix12 kt2 gt3 nu Fc ωc r1 r2 +
        (anisoMu kt2 nu Fc : ℂ) *
          (r1 * (primalMatrix12 kt2 gt3 nu Fc ωc r1 r2 * (kt2 : ℂ) *
              primalSpectralB1 kt2 gt3 nu Fc ωc r1 * r1 /
              (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ))) -
            (nu : ℂ) * primalMatrix12 kt2 gt3 nu Fc ωc r1 r2) -
        (gt3 : ℂ) * (Complex.I * (ωc : ℂ) * primalMatrix12 kt2 gt3 nu Fc ωc r1 r2))
      (r1 ^ 2 * -(primalMatrix11 r1 r2 * primalSpectralB2 kt2 gt3 nu Fc ωc r2 / r1) +
        (anisoMu kt2 nu Fc : ℂ) *
          (r1 * -(primalMatrix11 r1 r2 * ((anisoMu kt2 nu Fc : ℂ) / (kt2 : ℂ))) -
            (nu : ℂ) * -(primalMatrix11 r1 r2 * primalSpectralB2 kt2 gt3 nu Fc ωc r2 / r1)) -
        (gt3 : ℂ) * (Complex.I * (ωc : ℂ) *
          -(primalMatrix11 r1 r2 * primalSpectralB2 kt2 gt3 nu Fc ωc r2 / r1)))
      (r2 ^ 2 * -primalMatrix12 kt2 gt3 nu Fc ωc r1 r2 +
        (anisoMu kt2 nu Fc : ℂ) *
          (r2 * -(primalMatrix12 kt2 gt3 nu Fc ωc r1 r2 * (kt2 : ℂ) *
              primalSpectralB2 kt2 gt3 nu Fc ωc r2 * r2 /
              (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ))) -
            (nu : ℂ) * -primalMatrix12 kt2 gt3 nu Fc ωc r1 r2) -
        (gt3 : ℂ) * (Complex.I * (ωc : ℂ) * -primalMatrix12 kt2 gt3 nu Fc ωc r1 r2))
      (r2 ^ 2 * (primalMatrix11 r1 r2 * primalSpectralB1 kt2 gt3 nu Fc ωc r1 / r2) +
        (anisoMu kt2 nu Fc : ℂ) *
          (r2 * (primalMatrix11 r1 r2 * ((anisoMu kt2 nu Fc : ℂ) / (kt2 : ℂ))) -
            (nu : ℂ) * (primalMatrix11 r1 r2 * primalSpectralB1 kt2 gt3 nu Fc ωc r1 / r2)) -
        (gt3 : ℂ) * (Complex.I * (ωc : ℂ) *
          (primalMatrix11 r1 r2 * primalSpectralB1 kt2 gt3 nu Fc ωc r1 / r2))) u
    · simp only [fourTerm]; ring
    · refine fourTerm_linear_eq_zero ?_ ?_ ?_ ?_ u
      · have heq : r1 * (primalMatrix12 kt2 gt3 nu Fc ωc r1 r2 * (kt2 : ℂ) *
            primalSpectralB1 kt2 gt3 nu Fc ωc r1 * r1 /
            (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ))) =
          primalMatrix12 kt2 gt3 nu Fc ωc r1 r2 *
            ((nu : ℂ) + primalSpectralQ1 gt3 ωc r1 / (anisoMu kt2 nu Fc : ℂ)) := by
          rw [← hbk1]; ring
        rw [heq, primalSpectralQ1_def]; simp only [Complex.ofReal_mul]
        field_simp [hmu_c]; ring
      · have hb1_def := primalSpectralB1_def kt2 gt3 nu Fc ωc r1
        rw [primalSpectralZ_def] at hb1_def
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow] at hb1_def
        field_simp [hkt2_c] at hb1_def
        have hz1 : (kt2 : ℂ) * (r1 ^ 2 - (anisoMu kt2 nu Fc : ℂ) * (nu : ℂ) -
            (gt3 : ℂ) * (Complex.I * (ωc : ℂ))) =
            -((kt2 : ℂ) * primalSpectralB1 kt2 gt3 nu Fc ωc r1 +
              (anisoMu kt2 nu Fc : ℂ) ^ 2) := by
          linear_combination hb1_def
        apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hkt2_c) hr1)
        rw [mul_zero]
        have hclear : (kt2 : ℂ) ^ 2 * r1 *
            (r1 ^ 2 * -(primalMatrix11 r1 r2 * primalSpectralB2 kt2 gt3 nu Fc ωc r2 / r1) +
              (anisoMu kt2 nu Fc : ℂ) *
                (r1 * -(primalMatrix11 r1 r2 * ((anisoMu kt2 nu Fc : ℂ) / (kt2 : ℂ))) -
                  (nu : ℂ) *
                    -(primalMatrix11 r1 r2 * primalSpectralB2 kt2 gt3 nu Fc ωc r2 / r1)) -
              (gt3 : ℂ) * (Complex.I * (ωc : ℂ) *
                -(primalMatrix11 r1 r2 * primalSpectralB2 kt2 gt3 nu Fc ωc r2 / r1))) =
            -((kt2 : ℂ) * primalMatrix11 r1 r2 * primalSpectralB2 kt2 gt3 nu Fc ωc r2) *
              ((kt2 : ℂ) * (r1 ^ 2 - (anisoMu kt2 nu Fc : ℂ) * (nu : ℂ) -
                (gt3 : ℂ) * (Complex.I * (ωc : ℂ)))) -
              (kt2 : ℂ) * primalMatrix11 r1 r2 * (anisoMu kt2 nu Fc : ℂ) ^ 2 * r1 ^ 2 := by
          field_simp [hr1, hkt2_c]; ring
        rw [hclear, hz1]
        linear_combination
          primalMatrix11 r1 r2 * hbprod_k -
          ((anisoMu kt2 nu Fc : ℂ) ^ 2 * primalMatrix11 r1 r2) * hb1_r
      · have heq : r2 * -(primalMatrix12 kt2 gt3 nu Fc ωc r1 r2 * (kt2 : ℂ) *
            primalSpectralB2 kt2 gt3 nu Fc ωc r2 * r2 /
            (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ))) =
          -primalMatrix12 kt2 gt3 nu Fc ωc r1 r2 *
            ((nu : ℂ) + primalSpectralQ2 gt3 ωc r2 / (anisoMu kt2 nu Fc : ℂ)) := by
          rw [← hbk2]; ring
        rw [heq, primalSpectralQ2_def]; simp only [Complex.ofReal_mul]
        field_simp [hmu_c]; ring
      · have hb2_def := primalSpectralB2_def kt2 gt3 nu Fc ωc r2
        rw [primalSpectralZ_def] at hb2_def
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow] at hb2_def
        field_simp [hkt2_c] at hb2_def
        have hz2 : (kt2 : ℂ) * (r2 ^ 2 - (anisoMu kt2 nu Fc : ℂ) * (nu : ℂ) -
            (gt3 : ℂ) * (Complex.I * (ωc : ℂ))) =
            -((kt2 : ℂ) * primalSpectralB2 kt2 gt3 nu Fc ωc r2 +
              (anisoMu kt2 nu Fc : ℂ) ^ 2) := by
          linear_combination hb2_def
        apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hkt2_c) hr2)
        rw [mul_zero]
        have hclear : (kt2 : ℂ) ^ 2 * r2 *
            (r2 ^ 2 * (primalMatrix11 r1 r2 * primalSpectralB1 kt2 gt3 nu Fc ωc r1 / r2) +
              (anisoMu kt2 nu Fc : ℂ) *
                (r2 * (primalMatrix11 r1 r2 * ((anisoMu kt2 nu Fc : ℂ) / (kt2 : ℂ))) -
                  (nu : ℂ) *
                    (primalMatrix11 r1 r2 * primalSpectralB1 kt2 gt3 nu Fc ωc r1 / r2)) -
              (gt3 : ℂ) * (Complex.I * (ωc : ℂ) *
                (primalMatrix11 r1 r2 * primalSpectralB1 kt2 gt3 nu Fc ωc r1 / r2))) =
            ((kt2 : ℂ) * primalMatrix11 r1 r2 * primalSpectralB1 kt2 gt3 nu Fc ωc r1) *
              ((kt2 : ℂ) * (r2 ^ 2 - (anisoMu kt2 nu Fc : ℂ) * (nu : ℂ) -
                (gt3 : ℂ) * (Complex.I * (ωc : ℂ)))) +
              (kt2 : ℂ) * primalMatrix11 r1 r2 * (anisoMu kt2 nu Fc : ℂ) ^ 2 * r2 ^ 2 := by
          field_simp [hr2, hkt2_c]; ring
        rw [hclear, hz2]
        linear_combination
          -primalMatrix11 r1 r2 * hbprod_k +
          ((anisoMu kt2 nu Fc : ℂ) ^ 2 * primalMatrix11 r1 r2) * hb2_r

/-- Whenever `primalCharacteristicDet kt2 gt3 nu Fc ωc r1 r2 = 0`, `(primalYRaw, primalThetaRaw)`
is a global critical primal eigenmode for every longitudinal stiffness `kt1` and drag `gt1`. -/
theorem isGlobalPrimalEigenmode_of_det_eq_zero (kt1 : ℝ) {kt2 gt3 nu Fc ωc : ℝ} {r1 r2 : ℂ}
    (hkt2 : kt2 ≠ 0) (hgt3 : gt3 ≠ 0) (hωc : ωc ≠ 0) (hmu : anisoMu kt2 nu Fc ≠ 0)
    (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (hsum : r1 ^ 2 + r2 ^ 2 =
      ((kt2 : ℂ) * primalSpectralZ kt2 gt3 nu Fc ωc - ((anisoMu kt2 nu Fc ^ 2 : ℝ) : ℂ) +
        Complex.I * (ωc : ℂ)) / (kt2 : ℂ))
    (hprod : r1 ^ 2 * r2 ^ 2 =
      Complex.I * (ωc : ℂ) * primalSpectralZ kt2 gt3 nu Fc ωc / (kt2 : ℂ))
    (hdet : primalCharacteristicDet kt2 gt3 nu Fc ωc r1 r2 = 0) (gt1 : ℝ) :
    IsGlobalPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc
      (primalYRaw kt2 gt3 nu Fc ωc r1 r2) (primalThetaRaw kt2 gt3 nu Fc ωc r1 r2) := by
  rw [isGlobalPrimalEigenmode_iff hgt3]
  have hle : ((2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by decide
  obtain ⟨hY_sm, hΘ_sm⟩ := primalRaw_smooth kt2 gt3 nu Fc ωc r1 r2
  obtain ⟨hY0, hΘ0, hdΘ1, hbcY1, hode⟩ :=
    primalRaw_bc_and_ode hkt2 hωc hmu hr1 hr2 hsum hprod
  rw [hdet, neg_zero, zero_div] at hbcY1
  exact ⟨hY_sm.of_le hle, hΘ_sm.of_le hle, hY0, hΘ0, hbcY1, hdΘ1, hode⟩

/-- Exact conjugate determinant duality: the second adjoint tip boundary residual equals
`star (primalCharacteristicDet kt2 gt3 nu Fc ωc r1 r2)`. -/
theorem adjointRaw_bc_residual_eq_star_det {kt2 gt3 nu Fc ωc : ℝ} {r1 r2 : ℂ}
    (hkt2 : kt2 ≠ 0) (hωc : ωc ≠ 0) (hmu : anisoMu kt2 nu Fc ≠ 0)
    (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (hsum : r1 ^ 2 + r2 ^ 2 =
      ((kt2 : ℂ) * primalSpectralZ kt2 gt3 nu Fc ωc - ((anisoMu kt2 nu Fc ^ 2 : ℝ) : ℂ) +
        Complex.I * (ωc : ℂ)) / (kt2 : ℂ))
    (hprod : r1 ^ 2 * r2 ^ 2 =
      Complex.I * (ωc : ℂ) * primalSpectralZ kt2 gt3 nu Fc ωc / (kt2 : ℂ)) :
    deriv (adjointPsiThetaRaw kt2 gt3 nu Fc ωc r1 r2) 1 +
        (Fc : ℂ) * adjointPsiYRaw kt2 gt3 nu Fc ωc r1 r2 1 =
      star (primalCharacteristicDet kt2 gt3 nu Fc ωc r1 r2) := by
  apply star_injective
  rw [star_star]
  have hkt2_c : (kt2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkt2
  have hωc_c : (ωc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωc
  have hmu_c : (anisoMu kt2 nu Fc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmu
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  obtain ⟨_, _, hbprod, hq1, hq2⟩ := spectral_b_identities hkt2 hsum hprod
  rw [adjointPsiThetaRaw_eq_fourTerm, adjointPsiYRaw_eq_fourTerm,
    deriv_fourTerm, fourTerm_one, fourTerm_one]
  have hc_kt2 : star (kt2 : ℂ) = (kt2 : ℂ) := Complex.conj_ofReal kt2
  have hc_Fc : star (Fc : ℂ) = (Fc : ℂ) := Complex.conj_ofReal Fc
  have hc_ωc : star (ωc : ℂ) = (ωc : ℂ) := Complex.conj_ofReal ωc
  have hc_mu : star (anisoMu kt2 nu Fc : ℂ) = (anisoMu kt2 nu Fc : ℂ) := Complex.conj_ofReal _
  have hc_I : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
  have hch1 : star (Complex.cosh (star r1)) = Complex.cosh r1 := by
    rw [Complex.star_def, ← Complex.cosh_conj, ← Complex.star_def, star_star]
  have hsh1 : star (Complex.sinh (star r1)) = Complex.sinh r1 := by
    rw [Complex.star_def, ← Complex.sinh_conj, ← Complex.star_def, star_star]
  have hch2 : star (Complex.cosh (star r2)) = Complex.cosh r2 := by
    rw [Complex.star_def, ← Complex.cosh_conj, ← Complex.star_def, star_star]
  have hsh2 : star (Complex.sinh (star r2)) = Complex.sinh r2 := by
    rw [Complex.star_def, ← Complex.sinh_conj, ← Complex.star_def, star_star]
  have hma11_s : star (adjointMatrix11 kt2 gt3 nu Fc ωc r1 r2) =
      primalSpectralB1 kt2 gt3 nu Fc ωc r1 * Complex.cosh r1 -
        primalSpectralB2 kt2 gt3 nu Fc ωc r2 * Complex.cosh r2 := by
    simp only [adjointMatrix11_def, star_sub, star_mul, star_star, hch1, hch2]; ring
  have hma12_s : star (adjointMatrix12 kt2 gt3 nu Fc ωc r1 r2) =
      (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ) ^ 2 / (kt2 : ℂ) ^ 2) *
        (Complex.sinh r1 / r1 - Complex.sinh r2 / r2) := by
    simp only [adjointMatrix12_def, star_mul, star_sub, star_div₀, star_star, hsh1, hsh2]
    rw [← hbprod]; ring
  simp only [star_add, star_mul, star_neg, star_div₀, star_star,
    hc_kt2, hc_Fc, hc_ωc, hc_mu, hc_I, hch1, hsh1, hch2, hsh2, hma11_s, hma12_s,
    primalCharacteristicDet_def, primalMatrix11_def, primalMatrix12_def,
    primalMatrix21_def, primalMatrix22_def, hq1, hq2]
  have hid1 : Complex.cosh r1 ^ 2 - Complex.sinh r1 ^ 2 = 1 := Complex.cosh_sq_sub_sinh_sq r1
  have hid2 : Complex.cosh r2 ^ 2 - Complex.sinh r2 ^ 2 = 1 := Complex.cosh_sq_sub_sinh_sq r2
  have hbprod_k : (kt2 : ℂ) ^ 2 *
      (primalSpectralB1 kt2 gt3 nu Fc ωc r1 * primalSpectralB2 kt2 gt3 nu Fc ωc r2) =
      Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ) ^ 2 := by rw [hbprod]; field_simp [hkt2_c]
  field_simp [hI, hωc_c, hmu_c, hkt2_c, hr1, hr2]
  linear_combination
    (-(kt2 : ℂ) * r1 * r2 *
      ((Fc : ℂ) * (anisoMu kt2 nu Fc : ℂ) *
        (primalSpectralB1 kt2 gt3 nu Fc ωc r1 - primalSpectralB2 kt2 gt3 nu Fc ωc r2))) *
      (hid1 - hid2) +
    (r1 * r2 * (Complex.sinh r1 ^ 2 + Complex.sinh r2 ^ 2) -
      (r1 ^ 2 + r2 ^ 2) * Complex.sinh r1 * Complex.sinh r2) * (-hbprod_k)

/-- Exact adjoint boundary evaluations and bulk ODE satisfaction on $\mathbb{R}$, yielding
`IsAdjointEigenmode` whenever `primalCharacteristicDet = 0`. -/
theorem isAdjointEigenmode_of_det_eq_zero (kt1 : ℝ) {kt2 gt3 nu Fc ωc : ℝ} {r1 r2 : ℂ}
    (hkt2 : kt2 ≠ 0) (hgt3 : gt3 ≠ 0) (hωc : ωc ≠ 0) (hmu : anisoMu kt2 nu Fc ≠ 0)
    (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0)
    (hsum : r1 ^ 2 + r2 ^ 2 =
      ((kt2 : ℂ) * primalSpectralZ kt2 gt3 nu Fc ωc - ((anisoMu kt2 nu Fc ^ 2 : ℝ) : ℂ) +
        Complex.I * (ωc : ℂ)) / (kt2 : ℂ))
    (hprod : r1 ^ 2 * r2 ^ 2 =
      Complex.I * (ωc : ℂ) * primalSpectralZ kt2 gt3 nu Fc ωc / (kt2 : ℂ))
    (hdet : primalCharacteristicDet kt2 gt3 nu Fc ωc r1 r2 = 0) (gt1 : ℝ) :
    IsAdjointEigenmode kt1 kt2 gt1 gt3 nu Fc ωc
      (adjointPsiYRaw kt2 gt3 nu Fc ωc r1 r2) (adjointPsiThetaRaw kt2 gt3 nu Fc ωc r1 r2) := by
  rw [isAdjointEigenmode_iff hgt3]
  have hle : ((2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by decide
  obtain ⟨hΨY_sm, hΨΘ_sm⟩ := adjointRaw_smooth kt2 gt3 nu Fc ωc r1 r2
  have hkt2_c : (kt2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkt2
  have hωc_c : (ωc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωc
  have hmu_c : (anisoMu kt2 nu Fc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmu
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  obtain ⟨hb1, hb2, hbprod, hq1, hq2⟩ := spectral_b_identities hkt2 hsum hprod
  have hΨY_ft := adjointPsiYRaw_eq_fourTerm kt2 gt3 nu Fc ωc r1 r2
  have hΨΘ_ft := adjointPsiThetaRaw_eq_fourTerm kt2 gt3 nu Fc ωc r1 r2
  have hΨY0 : adjointPsiYRaw kt2 gt3 nu Fc ωc r1 r2 0 = 0 := by
    rw [hΨY_ft, fourTerm_zero]; ring
  have hΨΘ0 : adjointPsiThetaRaw kt2 gt3 nu Fc ωc r1 r2 0 = 0 := by
    rw [hΨΘ_ft, fourTerm_zero]; ring
  have hadj2 : deriv (adjointPsiThetaRaw kt2 gt3 nu Fc ωc r1 r2) 1 +
      (Fc : ℂ) * adjointPsiYRaw kt2 gt3 nu Fc ωc r1 r2 1 = 0 := by
    rw [adjointRaw_bc_residual_eq_star_det hkt2 hωc hmu hr1 hr2 hsum hprod, hdet, star_zero]
  have hc_kt2 : star (kt2 : ℂ) = (kt2 : ℂ) := Complex.conj_ofReal kt2
  have hc_nu : star (nu : ℂ) = (nu : ℂ) := Complex.conj_ofReal nu
  have hc_gt3 : star (gt3 : ℂ) = (gt3 : ℂ) := Complex.conj_ofReal gt3
  have hc_ωc : star (ωc : ℂ) = (ωc : ℂ) := Complex.conj_ofReal ωc
  have hc_mu : star (anisoMu kt2 nu Fc : ℂ) = (anisoMu kt2 nu Fc : ℂ) := Complex.conj_ofReal _
  have hc_I : star (Complex.I : ℂ) = -Complex.I := Complex.conj_I
  have hch1 : star (Complex.cosh (star r1)) = Complex.cosh r1 := by
    rw [Complex.star_def, ← Complex.cosh_conj, ← Complex.star_def, star_star]
  have hsh1 : star (Complex.sinh (star r1)) = Complex.sinh r1 := by
    rw [Complex.star_def, ← Complex.sinh_conj, ← Complex.star_def, star_star]
  have hch2 : star (Complex.cosh (star r2)) = Complex.cosh r2 := by
    rw [Complex.star_def, ← Complex.cosh_conj, ← Complex.star_def, star_star]
  have hsh2 : star (Complex.sinh (star r2)) = Complex.sinh r2 := by
    rw [Complex.star_def, ← Complex.sinh_conj, ← Complex.star_def, star_star]
  have hma11_s : star (adjointMatrix11 kt2 gt3 nu Fc ωc r1 r2) =
      primalSpectralB1 kt2 gt3 nu Fc ωc r1 * Complex.cosh r1 -
        primalSpectralB2 kt2 gt3 nu Fc ωc r2 * Complex.cosh r2 := by
    simp only [adjointMatrix11_def, star_sub, star_mul, star_star, hch1, hch2]; ring
  have hma12_s : star (adjointMatrix12 kt2 gt3 nu Fc ωc r1 r2) =
      (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ) ^ 2 / (kt2 : ℂ) ^ 2) *
        (Complex.sinh r1 / r1 - Complex.sinh r2 / r2) := by
    simp only [adjointMatrix12_def, star_mul, star_sub, star_div₀, star_star, hsh1, hsh2]
    rw [← hbprod]; ring
  have hb1_r : (kt2 : ℂ) * r1 ^ 2 - Complex.I * (ωc : ℂ) =
      (kt2 : ℂ) * primalSpectralB2 kt2 gt3 nu Fc ωc r2 := by rw [hb2]; field_simp [hkt2_c]
  have hb2_r : (kt2 : ℂ) * r2 ^ 2 - Complex.I * (ωc : ℂ) =
      (kt2 : ℂ) * primalSpectralB1 kt2 gt3 nu Fc ωc r1 := by rw [hb1]; field_simp [hkt2_c]
  have hbprod_k : (kt2 : ℂ) ^ 2 *
      (primalSpectralB1 kt2 gt3 nu Fc ωc r1 * primalSpectralB2 kt2 gt3 nu Fc ωc r2) =
      Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ) ^ 2 := by rw [hbprod]; field_simp [hkt2_c]
  have hprod_c : (kt2 : ℂ) * (r1 ^ 2 * r2 ^ 2) =
      Complex.I * (ωc : ℂ) *
        ((anisoMu kt2 nu Fc : ℂ) * (nu : ℂ) + Complex.I * (ωc : ℂ) * (gt3 : ℂ)) := by
    have h := congrArg ((kt2 : ℂ) * ·) hprod
    have hZ : primalSpectralZ kt2 gt3 nu Fc ωc =
        (anisoMu kt2 nu Fc : ℂ) * (nu : ℂ) + Complex.I * (ωc : ℂ) * (gt3 : ℂ) := by
      simp only [primalSpectralZ_def, Complex.ofReal_mul]; ring
    rw [← hZ]
    calc (kt2 : ℂ) * (r1 ^ 2 * r2 ^ 2)
      _ = (kt2 : ℂ) * (Complex.I * (ωc : ℂ) * primalSpectralZ kt2 gt3 nu Fc ωc / (kt2 : ℂ)) := h
      _ = _ := by field_simp [hkt2_c]
  have hk2_r1_b1 : (kt2 : ℂ) ^ 2 * (r1 ^ 2 * primalSpectralB1 kt2 gt3 nu Fc ωc r1) =
      (kt2 : ℂ) * Complex.I * (ωc : ℂ) * primalSpectralB1 kt2 gt3 nu Fc ωc r1 +
        Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ) ^ 2 := by
    have hb1_d := primalSpectralB1_def kt2 gt3 nu Fc ωc r1
    rw [primalSpectralZ_def] at hb1_d
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow] at hb1_d
    field_simp [hkt2_c] at hb1_d
    linear_combination (-((kt2 : ℂ) * r1 ^ 2)) * hb2_r -
      (Complex.I * (ωc : ℂ)) * hb1_d + (kt2 : ℂ) * hprod_c
  have hk2_r2_b2 : (kt2 : ℂ) ^ 2 * (r2 ^ 2 * primalSpectralB2 kt2 gt3 nu Fc ωc r2) =
      (kt2 : ℂ) * Complex.I * (ωc : ℂ) * primalSpectralB2 kt2 gt3 nu Fc ωc r2 +
        Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ) ^ 2 := by
    have hb2_d := primalSpectralB2_def kt2 gt3 nu Fc ωc r2
    rw [primalSpectralZ_def] at hb2_d
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow] at hb2_d
    field_simp [hkt2_c] at hb2_d
    linear_combination (-((kt2 : ℂ) * r2 ^ 2)) * hb1_r -
      (Complex.I * (ωc : ℂ)) * hb2_d + (kt2 : ℂ) * hprod_c
  have hadj1 : (kt2 : ℂ) * deriv (adjointPsiYRaw kt2 gt3 nu Fc ωc r1 r2) 1 -
      (anisoMu kt2 nu Fc : ℂ) * adjointPsiThetaRaw kt2 gt3 nu Fc ωc r1 r2 1 = 0 := by
    have hma12_raw : star (adjointMatrix12 kt2 gt3 nu Fc ωc r1 r2) =
        primalSpectralB1 kt2 gt3 nu Fc ωc r1 * primalSpectralB2 kt2 gt3 nu Fc ωc r2 *
          (Complex.sinh r1 / r1 - Complex.sinh r2 / r2) := by
      rw [adjointMatrix12_def]
      simp only [star_mul, star_sub, star_div₀, star_star, hsh1, hsh2]; ring
    apply star_injective; rw [star_zero]
    rw [hΨY_ft, hΨΘ_ft, deriv_fourTerm, fourTerm_one, fourTerm_one]
    simp only [star_sub, star_add, star_mul, star_neg, star_div₀, star_star,
      hc_kt2, hc_ωc, hc_mu, hc_I, hch1, hsh1, hch2, hsh2, hma11_s]
    have htY : (kt2 : ℂ) *
        (star (adjointMatrix12 kt2 gt3 nu Fc ωc r1 r2) * (kt2 : ℂ) *
          primalSpectralB1 kt2 gt3 nu Fc ωc r1 * r1 /
          (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ)) * (r1 * Complex.cosh r1) +
        -(star (adjointMatrix12 kt2 gt3 nu Fc ωc r1 r2) * (kt2 : ℂ) *
          primalSpectralB2 kt2 gt3 nu Fc ωc r2 * r2 /
          (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ))) * (r2 * Complex.cosh r2)) =
        (anisoMu kt2 nu Fc : ℂ) * (Complex.sinh r1 / r1 - Complex.sinh r2 / r2) *
          (primalSpectralB1 kt2 gt3 nu Fc ωc r1 * r1 ^ 2 * Complex.cosh r1 -
            primalSpectralB2 kt2 gt3 nu Fc ωc r2 * r2 ^ 2 * Complex.cosh r2) := by
      rw [hma12_s]; field_simp [hI, hωc_c, hmu_c, hkt2_c, hr1, hr2]; ring
    trans (kt2 : ℂ) *
        (star (adjointMatrix12 kt2 gt3 nu Fc ωc r1 r2) * (kt2 : ℂ) *
          primalSpectralB1 kt2 gt3 nu Fc ωc r1 * r1 /
          (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ)) * (r1 * Complex.cosh r1) +
        -(star (adjointMatrix12 kt2 gt3 nu Fc ωc r1 r2) * (kt2 : ℂ) *
          primalSpectralB2 kt2 gt3 nu Fc ωc r2 * r2 /
          (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ))) * (r2 * Complex.cosh r2)) -
      (anisoMu kt2 nu Fc : ℂ) *
        (primalSpectralB1 kt2 gt3 nu Fc ωc r1 * Complex.cosh r1 -
          primalSpectralB2 kt2 gt3 nu Fc ωc r2 * Complex.cosh r2) *
        (r1 * Complex.sinh r1 - r2 * Complex.sinh r2) -
      (anisoMu kt2 nu Fc : ℂ) *
        (star (adjointMatrix12 kt2 gt3 nu Fc ωc r1 r2) * (Complex.cosh r1 - Complex.cosh r2) +
          (primalSpectralB1 kt2 gt3 nu Fc ωc r1 * Complex.cosh r1 -
              primalSpectralB2 kt2 gt3 nu Fc ωc r2 * Complex.cosh r2) *
            (primalSpectralB1 kt2 gt3 nu Fc ωc r1 * Complex.sinh r2 / r2 -
              primalSpectralB2 kt2 gt3 nu Fc ωc r2 * Complex.sinh r1 / r1))
    · field_simp [hI, hωc_c, hmu_c, hkt2_c, hr1, hr2]; ring
    · rw [htY, hma12_raw, hb1, hb2]
      field_simp [hkt2_c, hr1, hr2]; ring
  refine ⟨hΨY_sm.of_le hle, hΨΘ_sm.of_le hle, hΨY0, hΨΘ0, hadj1, hadj2, fun u _ ↦ ?_⟩
  have hbk1 : (kt2 : ℂ) * primalSpectralB1 kt2 gt3 nu Fc ωc r1 * r1 ^ 2 /
        (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ)) =
      (nu : ℂ) + primalSpectralQ1 gt3 ωc r1 / (anisoMu kt2 nu Fc : ℂ) := by
    have hnum : (kt2 : ℂ) * primalSpectralB1 kt2 gt3 nu Fc ωc r1 * r1 ^ 2 =
        Complex.I * (ωc : ℂ) * ((anisoMu kt2 nu Fc : ℂ) * (nu : ℂ) +
          primalSpectralQ1 gt3 ωc r1) := by
      rw [primalSpectralQ1_def]; simp only [Complex.ofReal_mul]
      linear_combination r1 ^ 2 * hb2_r.symm + hprod_c
    rw [hnum]; field_simp [hI, hωc_c, hmu_c]
  have hbk2 : (kt2 : ℂ) * primalSpectralB2 kt2 gt3 nu Fc ωc r2 * r2 ^ 2 /
        (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ)) =
      (nu : ℂ) + primalSpectralQ2 gt3 ωc r2 / (anisoMu kt2 nu Fc : ℂ) := by
    have hnum : (kt2 : ℂ) * primalSpectralB2 kt2 gt3 nu Fc ωc r2 * r2 ^ 2 =
        Complex.I * (ωc : ℂ) * ((anisoMu kt2 nu Fc : ℂ) * (nu : ℂ) +
          primalSpectralQ2 gt3 ωc r2) := by
      rw [primalSpectralQ2_def]; simp only [Complex.ofReal_mul]
      linear_combination r2 ^ 2 * hb1_r.symm + hprod_c
    rw [hnum]; field_simp [hI, hωc_c, hmu_c]
  let A11 := star (adjointMatrix11 kt2 gt3 nu Fc ωc r1 r2)
  let A12 := star (adjointMatrix12 kt2 gt3 nu Fc ωc r1 r2)
  rw [hΨY_ft, hΨΘ_ft, iteratedDeriv_two_fourTerm, iteratedDeriv_two_fourTerm,
    deriv_fourTerm, deriv_fourTerm]
  constructor
  · apply star_injective
    simp only [star_sub, star_mul, star_neg, star_fourTerm, star_pow, star_div₀, star_star,
      hc_kt2, hc_mu, hc_I, hc_ωc]
    rw [← sub_eq_zero]
    trans fourTerm r1 r2
      (((kt2 : ℂ) * r1 ^ 2 - Complex.I * (ωc : ℂ)) *
          (-(A11 * ((anisoMu kt2 nu Fc : ℂ) / (kt2 : ℂ)))) -
        (anisoMu kt2 nu Fc : ℂ) * (r1 * -(A11 * primalSpectralB2 kt2 gt3 nu Fc ωc r2 / r1)))
      (((kt2 : ℂ) * r1 ^ 2 - Complex.I * (ωc : ℂ)) *
          (A12 * (kt2 : ℂ) * primalSpectralB1 kt2 gt3 nu Fc ωc r1 * r1 /
            (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ))) -
        (anisoMu kt2 nu Fc : ℂ) * (r1 * A12))
      (((kt2 : ℂ) * r2 ^ 2 - Complex.I * (ωc : ℂ)) * (A11 * ((anisoMu kt2 nu Fc : ℂ) / (kt2 : ℂ))) -
        (anisoMu kt2 nu Fc : ℂ) * (r2 * (A11 * primalSpectralB1 kt2 gt3 nu Fc ωc r1 / r2)))
      (((kt2 : ℂ) * r2 ^ 2 - Complex.I * (ωc : ℂ)) *
          (-(A12 * (kt2 : ℂ) * primalSpectralB2 kt2 gt3 nu Fc ωc r2 * r2 /
            (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ)))) -
        (anisoMu kt2 nu Fc : ℂ) * (r2 * -A12)) u
    · simp only [fourTerm, A11, A12]; ring
    · refine fourTerm_linear_eq_zero ?_ ?_ ?_ ?_ u
      · rw [hb1_r]; field_simp [hkt2_c, hr1]; ring
      · rw [hb1_r]; field_simp [hI, hωc_c, hmu_c]; linear_combination (A12 * r1) * hbprod_k
      · rw [hb2_r]; field_simp [hkt2_c, hr2]; ring
      · rw [hb2_r]; field_simp [hI, hωc_c, hmu_c]; linear_combination -(A12 * r2) * hbprod_k
  · apply star_injective
    simp only [star_add, star_sub, star_mul, star_neg, star_fourTerm, star_pow, star_div₀,
      star_star, hc_kt2, hc_mu, hc_nu, hc_gt3, hc_I, hc_ωc]
    rw [← sub_eq_zero]
    trans fourTerm r1 r2
      (r1 ^ 2 * A12 + (anisoMu kt2 nu Fc : ℂ) *
          (r1 * (A12 * (kt2 : ℂ) * primalSpectralB1 kt2 gt3 nu Fc ωc r1 * r1 /
              (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ))) - (nu : ℂ) * A12) -
        (gt3 : ℂ) * (Complex.I * (ωc : ℂ) * A12))
      (r1 ^ 2 * -(A11 * primalSpectralB2 kt2 gt3 nu Fc ωc r2 / r1) +
        (anisoMu kt2 nu Fc : ℂ) *
          (r1 * -(A11 * ((anisoMu kt2 nu Fc : ℂ) / (kt2 : ℂ))) -
            (nu : ℂ) * -(A11 * primalSpectralB2 kt2 gt3 nu Fc ωc r2 / r1)) -
        (gt3 : ℂ) * (Complex.I * (ωc : ℂ) * -(A11 * primalSpectralB2 kt2 gt3 nu Fc ωc r2 / r1)))
      (r2 ^ 2 * -A12 + (anisoMu kt2 nu Fc : ℂ) *
          (r2 * -(A12 * (kt2 : ℂ) * primalSpectralB2 kt2 gt3 nu Fc ωc r2 * r2 /
              (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ))) - (nu : ℂ) * -A12) -
        (gt3 : ℂ) * (Complex.I * (ωc : ℂ) * -A12))
      (r2 ^ 2 * (A11 * primalSpectralB1 kt2 gt3 nu Fc ωc r1 / r2) +
        (anisoMu kt2 nu Fc : ℂ) *
          (r2 * (A11 * ((anisoMu kt2 nu Fc : ℂ) / (kt2 : ℂ))) -
            (nu : ℂ) * (A11 * primalSpectralB1 kt2 gt3 nu Fc ωc r1 / r2)) -
        (gt3 : ℂ) * (Complex.I * (ωc : ℂ) * (A11 * primalSpectralB1 kt2 gt3 nu Fc ωc r1 / r2))) u
    · simp only [fourTerm, A11, A12]; ring
    · refine fourTerm_linear_eq_zero ?_ ?_ ?_ ?_ u
      · have heq : r1 * (A12 * (kt2 : ℂ) * primalSpectralB1 kt2 gt3 nu Fc ωc r1 * r1 /
            (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ))) =
          A12 * ((nu : ℂ) + primalSpectralQ1 gt3 ωc r1 / (anisoMu kt2 nu Fc : ℂ)) := by
          rw [← hbk1]; ring
        rw [heq, primalSpectralQ1_def]; simp only [Complex.ofReal_mul]; field_simp [hmu_c]; ring
      · have hb1_def := primalSpectralB1_def kt2 gt3 nu Fc ωc r1
        rw [primalSpectralZ_def] at hb1_def
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow] at hb1_def
        field_simp [hkt2_c] at hb1_def
        have hz1 : (kt2 : ℂ) * (r1 ^ 2 - (anisoMu kt2 nu Fc : ℂ) * (nu : ℂ) -
            (gt3 : ℂ) * (Complex.I * (ωc : ℂ))) =
            -((kt2 : ℂ) * primalSpectralB1 kt2 gt3 nu Fc ωc r1 +
              (anisoMu kt2 nu Fc : ℂ) ^ 2) := by
          linear_combination hb1_def
        apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hkt2_c) hr1)
        rw [mul_zero]
        have hclear : (kt2 : ℂ) ^ 2 * r1 *
            (r1 ^ 2 * -(A11 * primalSpectralB2 kt2 gt3 nu Fc ωc r2 / r1) +
              (anisoMu kt2 nu Fc : ℂ) *
                (r1 * -(A11 * ((anisoMu kt2 nu Fc : ℂ) / (kt2 : ℂ))) -
                  (nu : ℂ) * -(A11 * primalSpectralB2 kt2 gt3 nu Fc ωc r2 / r1)) -
              (gt3 : ℂ) * (Complex.I * (ωc : ℂ) *
                -(A11 * primalSpectralB2 kt2 gt3 nu Fc ωc r2 / r1))) =
            -((kt2 : ℂ) * A11 * primalSpectralB2 kt2 gt3 nu Fc ωc r2) *
              ((kt2 : ℂ) * (r1 ^ 2 - (anisoMu kt2 nu Fc : ℂ) * (nu : ℂ) -
                (gt3 : ℂ) * (Complex.I * (ωc : ℂ)))) -
              (kt2 : ℂ) * A11 * (anisoMu kt2 nu Fc : ℂ) ^ 2 * r1 ^ 2 := by
          field_simp [hr1, hkt2_c]; ring
        rw [hclear, hz1]
        linear_combination
          A11 * hbprod_k - ((anisoMu kt2 nu Fc : ℂ) ^ 2 * A11) * hb1_r
      · have heq : r2 * -(A12 * (kt2 : ℂ) * primalSpectralB2 kt2 gt3 nu Fc ωc r2 * r2 /
            (Complex.I * (ωc : ℂ) * (anisoMu kt2 nu Fc : ℂ))) =
          -A12 * ((nu : ℂ) + primalSpectralQ2 gt3 ωc r2 / (anisoMu kt2 nu Fc : ℂ)) := by
          rw [← hbk2]; ring
        rw [heq, primalSpectralQ2_def]; simp only [Complex.ofReal_mul]; field_simp [hmu_c]; ring
      · have hb2_def := primalSpectralB2_def kt2 gt3 nu Fc ωc r2
        rw [primalSpectralZ_def] at hb2_def
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow] at hb2_def
        field_simp [hkt2_c] at hb2_def
        have hz2 : (kt2 : ℂ) * (r2 ^ 2 - (anisoMu kt2 nu Fc : ℂ) * (nu : ℂ) -
            (gt3 : ℂ) * (Complex.I * (ωc : ℂ))) =
            -((kt2 : ℂ) * primalSpectralB2 kt2 gt3 nu Fc ωc r2 +
              (anisoMu kt2 nu Fc : ℂ) ^ 2) := by
          linear_combination hb2_def
        apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hkt2_c) hr2)
        rw [mul_zero]
        have hclear : (kt2 : ℂ) ^ 2 * r2 *
            (r2 ^ 2 * (A11 * primalSpectralB1 kt2 gt3 nu Fc ωc r1 / r2) +
              (anisoMu kt2 nu Fc : ℂ) *
                (r2 * (A11 * ((anisoMu kt2 nu Fc : ℂ) / (kt2 : ℂ))) -
                  (nu : ℂ) * (A11 * primalSpectralB1 kt2 gt3 nu Fc ωc r1 / r2)) -
              (gt3 : ℂ) * (Complex.I * (ωc : ℂ) *
                (A11 * primalSpectralB1 kt2 gt3 nu Fc ωc r1 / r2))) =
            ((kt2 : ℂ) * A11 * primalSpectralB1 kt2 gt3 nu Fc ωc r1) *
              ((kt2 : ℂ) * (r2 ^ 2 - (anisoMu kt2 nu Fc : ℂ) * (nu : ℂ) -
                (gt3 : ℂ) * (Complex.I * (ωc : ℂ)))) +
              (kt2 : ℂ) * A11 * (anisoMu kt2 nu Fc : ℂ) ^ 2 * r2 ^ 2 := by
          field_simp [hr2, hkt2_c]; ring
        rw [hclear, hz2]
        linear_combination
          -A11 * hbprod_k + ((anisoMu kt2 nu Fc : ℂ) ^ 2 * A11) * hb2_r

/-! ### Section 5: Exact Shear-Stretch Anisotropic Scaling -/

/-- Exact rescaling carrying any smooth shear-stretch isotropic critical Hopf eigenpair
$(\kappa, \tilde{\gamma}_3, \tilde{\mathcal{F}}_c, \omega_c, Y, \Theta, \Psi_Y, \Psi_\Theta)$ into
a shear-stretch anisotropic eigenpair ($\tilde{k}_1 \neq \tilde{k}_2$) for any scale $c \neq 1$
above $\nu = 1 - \tilde{\mathcal{F}}_c / \kappa$. -/
theorem anisotropic_hopf_scaling {κ gt3 Fc ωc c : ℝ} {Y Θ ΨY ΨΘ : ℝ → ℂ}
    (hκ : 0 < κ) (hgt3 : 0 < gt3) (hFc : 0 < Fc) (hFcκ : Fc < κ) (hωc : 0 < ωc)
    (hc_gt : 1 - Fc / κ < c) (hc_ne : c ≠ 1)
    (hY_sm : ContDiff ℝ (⊤ : ℕ∞) Y) (hΘ_sm : ContDiff ℝ (⊤ : ℕ∞) Θ)
    (hΨY_sm : ContDiff ℝ (⊤ : ℕ∞) ΨY) (hΨΘ_sm : ContDiff ℝ (⊤ : ℕ∞) ΨΘ)
    (hprim : ∀ gt1 : ℝ, IsGlobalPrimalEigenmode κ κ gt1 gt3 (1 - Fc / κ) Fc ωc Y Θ)
    (hadj : ∀ gt1 : ℝ, IsAdjointEigenmode κ κ gt1 gt3 (1 - Fc / κ) Fc ωc ΨY ΨΘ)
    (hY1 : Y 1 = 1) (hΘ1 : Θ 1 ≠ 0)
    (herr5 : ((star (deriv Θ 0)) ^ 2 * deriv Y 0).im ≠ 0)
    (hN : adjointNorm 1 gt3 ΨY ΨΘ Y Θ ≠ 0) :
    let nu := 1 - Fc / κ
    let ωc' := c ^ 2 * ωc
    let kt2' := c ^ 2 * κ
    let gt3' := gt3 / c ^ 2
    let nu' := nu / c
    let Fc' := c * Fc
    let kt1' := Fc' / (1 - nu')
    let Y' := Y
    let Θ' := fun u ↦ (c : ℂ) * Θ u
    let ΨY' := ΨY
    let ΨΘ' := fun u ↦ (c : ℂ) * ΨΘ u
    0 < kt1' ∧ 0 < kt2' ∧ kt1' ≠ kt2' ∧ 0 < gt3' ∧ 0 < Fc' ∧ Fc' < kt1' ∧ 0 < ωc' ∧
      nu' = 1 - Fc' / kt1' ∧ anisoMu kt2' nu' Fc' = c * κ ∧
      ContDiff ℝ (⊤ : ℕ∞) Y' ∧ ContDiff ℝ (⊤ : ℕ∞) Θ' ∧
      ContDiff ℝ (⊤ : ℕ∞) ΨY' ∧ ContDiff ℝ (⊤ : ℕ∞) ΨΘ' ∧
      (∀ gt1 : ℝ, IsGlobalPrimalEigenmode kt1' kt2' gt1 gt3' nu' Fc' ωc' Y' Θ') ∧
      (∀ gt1 : ℝ, IsAdjointEigenmode kt1' kt2' gt1 gt3' nu' Fc' ωc' ΨY' ΨΘ') ∧
      Y' 1 = 1 ∧ Θ' 1 ≠ 0 ∧
      ((star (deriv Θ' 0)) ^ 2 * deriv Y' 0).im ≠ 0 ∧
      adjointNorm 1 gt3' ΨY' ΨΘ' Y' Θ' = adjointNorm 1 gt3 ΨY ΨΘ Y Θ ∧
      adjointNorm 1 gt3' ΨY' ΨΘ' Y' Θ' ≠ 0 := by
  intro nu ωc' kt2' gt3' nu' Fc' kt1' Y' Θ' ΨY' ΨΘ'
  have hnu_pos : 0 < nu := by
    change 0 < 1 - Fc / κ; rw [sub_pos, div_lt_one hκ]; exact hFcκ
  have hc_pos : 0 < c := hnu_pos.trans hc_gt
  have hc_ne0 : c ≠ 0 := hc_pos.ne'
  have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_ne0
  have h1nu' : 0 < 1 - nu' := by
    change 0 < 1 - nu / c; rw [sub_pos, div_lt_one hc_pos]; exact hc_gt
  have hFc'_pos : 0 < Fc' := mul_pos hc_pos hFc
  have hkt1'_pos : 0 < kt1' := div_pos hFc'_pos h1nu'
  have hkt2'_pos : 0 < kt2' := mul_pos (sq_pos_of_pos hc_pos) hκ
  have hgt3'_pos : 0 < gt3' := div_pos hgt3 (sq_pos_of_pos hc_pos)
  have hωc'_pos : 0 < ωc' := mul_pos (sq_pos_of_pos hc_pos) hωc
  have hnu'_eq : nu' = 1 - Fc' / kt1' := by
    change nu' = 1 - Fc' / (Fc' / (1 - nu'))
    field_simp [hFc'_pos.ne', h1nu'.ne']; ring
  have hFc'_lt : Fc' < kt1' := by
    have hnu'_pos : 0 < nu' := div_pos hnu_pos hc_pos
    rw [hnu'_eq, sub_pos, div_lt_one hkt1'_pos] at hnu'_pos; exact hnu'_pos
  have hkt_ne : kt1' ≠ kt2' := by
    intro heq
    have h1 : Fc' = kt2' * (1 - nu') := by
      have := (div_eq_iff h1nu'.ne').mp heq; linear_combination this
    have h2 : c - 1 = 0 := by
      change c * Fc = c ^ 2 * κ * (1 - nu / c) at h1
      have hFc_eq : Fc = κ * (1 - nu) := by
        change Fc = κ * (1 - (1 - Fc / κ)); field_simp [hκ.ne']; ring
      rw [hFc_eq] at h1
      have hprod_ne : c * κ ≠ 0 := (mul_pos hc_pos hκ).ne'
      field_simp [hc_ne0] at h1
      nlinarith [mul_pos hc_pos hκ]
    exact hc_ne (sub_eq_zero.mp h2)
  have hmu' : anisoMu kt2' nu' Fc' = c * κ := by
    rw [anisoMu_def]
    change c ^ 2 * κ * ((1 - Fc / κ) / c) + c * Fc = c * κ
    field_simp [hc_ne0, hκ.ne']; ring
  have hmu_iso : anisoMu κ (1 - Fc / κ) Fc = κ := anisoMu_iso hκ.ne' rfl rfl
  have hΘ'_sm : ContDiff ℝ (⊤ : ℕ∞) Θ' := contDiff_const.mul hΘ_sm
  have hΨΘ'_sm : ContDiff ℝ (⊤ : ℕ∞) ΨΘ' := contDiff_const.mul hΨΘ_sm
  have hΘ_diff : Differentiable ℝ Θ := hΘ_sm.differentiable (by decide)
  have hΨΘ_diff : Differentiable ℝ ΨΘ := hΨΘ_sm.differentiable (by decide)
  have hdΘ' : ∀ u, deriv Θ' u = (c : ℂ) * deriv Θ u := fun u ↦
    ((hΘ_diff u).hasDerivAt.const_mul (c : ℂ)).deriv
  have hdΨΘ' : ∀ u, deriv ΨΘ' u = (c : ℂ) * deriv ΨΘ u := fun u ↦
    ((hΨΘ_diff u).hasDerivAt.const_mul (c : ℂ)).deriv
  have hd2Θ' : ∀ u, iteratedDeriv 2 Θ' u = (c : ℂ) * iteratedDeriv 2 Θ u := fun u ↦ by
    have hd1 : deriv Θ' = fun s ↦ (c : ℂ) * deriv Θ s := funext hdΘ'
    have hle1 : ((1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by decide
    have hd_diff : Differentiable ℝ (deriv Θ) := by
      have h2 : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) Θ := hΘ_sm.of_le (by decide)
      have hc1 : ContDiff ℝ 1 (deriv Θ) := by
        simpa [iteratedDeriv_one] using (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp h2).2
      exact hc1.differentiable one_ne_zero
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1,
      ((hd_diff u).hasDerivAt.const_mul (c : ℂ)).deriv, iteratedDeriv_succ, iteratedDeriv_one]
  have hd2ΨΘ' : ∀ u, iteratedDeriv 2 ΨΘ' u = (c : ℂ) * iteratedDeriv 2 ΨΘ u := fun u ↦ by
    have hd1 : deriv ΨΘ' = fun s ↦ (c : ℂ) * deriv ΨΘ s := funext hdΨΘ'
    have hd_diff : Differentiable ℝ (deriv ΨΘ) := by
      have h2 : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) ΨΘ := hΨΘ_sm.of_le (by decide)
      have hc1 : ContDiff ℝ 1 (deriv ΨΘ) := by
        simpa [iteratedDeriv_one] using (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp h2).2
      exact hc1.differentiable one_ne_zero
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1,
      ((hd_diff u).hasDerivAt.const_mul (c : ℂ)).deriv, iteratedDeriv_succ, iteratedDeriv_one]
  have hle2 : ((2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by decide
  have hprim' : ∀ gt1 : ℝ, IsGlobalPrimalEigenmode kt1' kt2' gt1 gt3' nu' Fc' ωc' Y' Θ' := by
    intro gt1
    rw [isGlobalPrimalEigenmode_iff hgt3'_pos.ne']
    have hp := (isGlobalPrimalEigenmode_iff hgt3.ne' Y Θ).mp (hprim gt1)
    rcases hp with ⟨_, _, hY0, hΘ0, hbc1, hbc2, hode⟩
    rw [hmu_iso] at hode
    refine ⟨hY_sm.of_le hle2, hΘ'_sm.of_le hle2, hY0, by simp [Θ', hΘ0], ?_, ?_, fun u ↦ ?_⟩
    · change deriv Y 1 - ((nu / c : ℝ) : ℂ) * ((c : ℂ) * Θ 1) = 0
      simp only [Complex.ofReal_div]; field_simp [hc_c]
      exact hbc1
    · rw [hdΘ' 1, hbc2, mul_zero]
    · obtain ⟨ho1, ho2⟩ := hode u
      rw [hmu', hdΘ' u, hd2Θ' u]
      constructor
      · change ((c ^ 2 * κ : ℝ) : ℂ) * iteratedDeriv 2 Y u -
            ((c * κ : ℝ) : ℂ) * ((c : ℂ) * deriv Θ u) =
            Complex.I * ((c ^ 2 * ωc : ℝ) : ℂ) * Y u
        simp only [Complex.ofReal_mul, Complex.ofReal_pow]
        linear_combination (c : ℂ) ^ 2 * ho1
      · change (c : ℂ) * iteratedDeriv 2 Θ u +
            ((c * κ : ℝ) : ℂ) * (deriv Y u - (((1 - Fc / κ) / c : ℝ) : ℂ) * ((c : ℂ) * Θ u)) =
            ((gt3 / c ^ 2 : ℝ) : ℂ) * (Complex.I * ((c ^ 2 * ωc : ℝ) : ℂ) * ((c : ℂ) * Θ u))
        have ho2' : iteratedDeriv 2 Θ u +
            (κ : ℂ) * (deriv Y u - ((1 : ℂ) - (Fc : ℂ) / (κ : ℂ)) * Θ u) =
            (gt3 : ℂ) * (Complex.I * (ωc : ℂ) * Θ u) := by
          simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div] using ho2
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
          Complex.ofReal_sub, Complex.ofReal_one]
        field_simp [hc_c, Complex.ofReal_ne_zero.mpr hκ.ne'] at ho2' ⊢
        linear_combination ho2'
  have hadj' : ∀ gt1 : ℝ, IsAdjointEigenmode kt1' kt2' gt1 gt3' nu' Fc' ωc' ΨY' ΨΘ' := by
    intro gt1
    rw [isAdjointEigenmode_iff hgt3'_pos.ne']
    have ha := (isAdjointEigenmode_iff hgt3.ne' ΨY ΨΘ).mp (hadj gt1)
    rcases ha with ⟨_, _, hY0, hΘ0, hbc1, hbc2, hode⟩
    rw [hmu_iso] at hbc1 hode
    refine ⟨hΨY_sm.of_le hle2, hΨΘ'_sm.of_le hle2, hY0, by simp [ΨΘ', hΘ0], ?_, ?_, fun u hu ↦ ?_⟩
    · rw [hmu']
      change ((c ^ 2 * κ : ℝ) : ℂ) * deriv ΨY 1 - ((c * κ : ℝ) : ℂ) * ((c : ℂ) * ΨΘ 1) = 0
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]; linear_combination (c : ℂ) ^ 2 * hbc1
    · rw [hdΨΘ' 1]
      change (c : ℂ) * deriv ΨΘ 1 + ((c * Fc : ℝ) : ℂ) * ΨY 1 = 0
      simp only [Complex.ofReal_mul]; linear_combination (c : ℂ) * hbc2
    · obtain ⟨ho1, ho2⟩ := hode u hu
      rw [hmu', hdΨΘ' u, hd2ΨΘ' u]
      constructor
      · change ((c ^ 2 * κ : ℝ) : ℂ) * iteratedDeriv 2 ΨY u -
            ((c * κ : ℝ) : ℂ) * ((c : ℂ) * deriv ΨΘ u) =
            -(Complex.I * ((c ^ 2 * ωc : ℝ) : ℂ)) * ΨY u
        simp only [Complex.ofReal_mul, Complex.ofReal_pow]; linear_combination (c : ℂ) ^ 2 * ho1
      · change (c : ℂ) * iteratedDeriv 2 ΨΘ u +
            ((c * κ : ℝ) : ℂ) * (deriv ΨY u - (((1 - Fc / κ) / c : ℝ) : ℂ) * ((c : ℂ) * ΨΘ u)) =
            ((gt3 / c ^ 2 : ℝ) : ℂ) *
              (-(Complex.I * ((c ^ 2 * ωc : ℝ) : ℂ)) * ((c : ℂ) * ΨΘ u))
        have ho2' : iteratedDeriv 2 ΨΘ u +
            (κ : ℂ) * (deriv ΨY u - ((1 : ℂ) - (Fc : ℂ) / (κ : ℂ)) * ΨΘ u) =
            (gt3 : ℂ) * (-(Complex.I * (ωc : ℂ)) * ΨΘ u) := by
          simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div] using ho2
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
          Complex.ofReal_sub, Complex.ofReal_one]
        field_simp [hc_c, Complex.ofReal_ne_zero.mpr hκ.ne'] at ho2' ⊢
        linear_combination ho2'
  have herr5' : ((star (deriv Θ' 0)) ^ 2 * deriv Y' 0).im ≠ 0 := by
    rw [hdΘ' 0]
    have hc_star : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
    have hmul : (star ((c : ℂ) * deriv Θ 0)) ^ 2 * deriv Y 0 =
        ((c ^ 2 : ℝ) : ℂ) * ((star (deriv Θ 0)) ^ 2 * deriv Y 0) := by
      simp only [star_mul, hc_star, Complex.ofReal_pow]; ring
    rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_ne_zero (pow_ne_zero 2 hc_ne0) herr5
  have hN_eq : adjointNorm 1 gt3' ΨY' ΨΘ' Y' Θ' = adjointNorm 1 gt3 ΨY ΨΘ Y Θ := by
    rw [adjointNorm_def, adjointNorm_def]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hc_star : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
    change (1 : ℝ) * star (ΨY u) * Y u +
        ((gt3 / c ^ 2 : ℝ) : ℂ) * star ((c : ℂ) * ΨΘ u) * ((c : ℂ) * Θ u) = _
    simp only [Complex.ofReal_div, Complex.ofReal_pow, star_mul, hc_star]
    field_simp [hc_c]
  exact ⟨hkt1'_pos, hkt2'_pos, hkt_ne, hgt3'_pos, hFc'_pos, hFc'_lt, hωc'_pos, hnu'_eq, hmu',
    hY_sm, hΘ'_sm, hΨY_sm, hΨΘ'_sm, hprim', hadj', hY1, mul_ne_zero hc_c hΘ1, herr5',
    hN_eq, hN_eq.symm ▸ hN⟩

end Papers.arxiv_2605_14702
