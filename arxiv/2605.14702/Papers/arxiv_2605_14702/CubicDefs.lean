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
public import Papers.arxiv_2605_14702.QuadModes
public import Papers.arxiv_2605_14702.StuartLandau

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cubic Resonant Forcing Profiles, Fredholm Vector, and Landau Coefficients

This module defines the $\mathcal{O}(\varepsilon^3)$ resonant forcing profiles $(g_1, g_2, g_3,
g_4)$, their shear-stretch isotropic specializations, the resonant forcing vector $\mathcal{G}$,
and the cubic and detuning Landau coefficients $\alpha$ and $\beta$ (in both shear-stretch
anisotropic and isotropic forms) from `arXiv:2605.14702v2` under standard Lean axioms, together
with the algebraic Fredholm-projection bridge to `stuartLandauRHS` and the Appendix C eigenvalue
sensitivity consistency identity $\beta = \mathrm{d}\lambda/\mathrm{d}\tilde{\mathcal{F}}|_{
\tilde{\mathcal{F}}_c}$.

## Main declarations

* `Papers.arxiv_2605_14702.anisoH2`: leading-order transverse shear strain mode shape
  $H_2(u) = Y'(u) - \nu \Theta(u)$.
* `Papers.arxiv_2605_14702.anisoG1`, `Papers.arxiv_2605_14702.isoG1`,
  `Papers.arxiv_2605_14702.anisoG2`, `Papers.arxiv_2605_14702.isoG2`,
  `Papers.arxiv_2605_14702.anisoG3`, `Papers.arxiv_2605_14702.isoG3`,
  `Papers.arxiv_2605_14702.anisoG4`, `Papers.arxiv_2605_14702.isoG4`: resonant cubic and
  detuning forcing mode shapes in shear-stretch anisotropic and isotropic generality.
* `Papers.arxiv_2605_14702.resonantVectorG`, `Papers.arxiv_2605_14702.resonantVectorGIso`:
  resonant forcing vector $\mathcal{G}(u)$ in $\Gamma^{-1} f^{(3)} = \mathcal{G} e^{i\omega_c\tau}
  + \mathrm{c.c.} + \mathrm{n.s.t.}$.
* `Papers.arxiv_2605_14702.landauAlpha`, `Papers.arxiv_2605_14702.landauBeta`,
  `Papers.arxiv_2605_14702.landauAlphaIso`, `Papers.arxiv_2605_14702.landauBetaIso`,
  `Papers.arxiv_2605_14702.fredholm_resonantVectorG_iff_stuartLandauRHS`: cubic and detuning
  Landau coefficients and exact algebraic equivalence between $(\Psi, \mathcal{G})_\Gamma = 0$ and
  the Stuart-Landau right-hand side when $\mathcal{N} \neq 0$.
* `Papers.arxiv_2605_14702.landauBeta_eq_deriv_eigenvalue`: Appendix C consistency identity
  proving $\beta = \left.\frac{\mathrm{d}\lambda}{\mathrm{d}\tilde{\mathcal{F}}}\right|_{
  \tilde{\mathcal{F}}_c}$ along any smooth branch of critical primal eigenpairs parameterized by
  the follower force $\tilde{\mathcal{F}}$.

## Source correspondence

* Section IV (`sec:weaklynonlinearreduction`, `eq:resonantforcing`) of `manuscript.tex`: resonant
  forcing decomposition at $\mathcal{O}(\varepsilon^3)$.
* Section V (`sec:stuartlandau`, `eq:SL`, `eq:alphabetaformulas`) of `manuscript.tex`:
  Stuart-Landau normal form and integral formulas for $\alpha$ and $\beta$.
* Appendix B.3–B.4 (`eq:cubicforcing`, `eq:forcing_decomposition`, `eq:G_vector`,
  `eq:fredholm_condition`, `eq:stuart_landau`) of `manuscript.tex`: explicit anisotropic resonant
  forcing mode shapes $(g_1, g_2, g_3, g_4)$, resonant forcing vector $\mathcal{G}$, Fredholm
  orthogonality condition, and Landau coefficients.
* Appendix C (`sec:consistency`) of `manuscript.tex`: consistency check
  $\beta = \mathrm{d}\lambda/\mathrm{d}\tilde{\mathcal{F}}|_{\tilde{\mathcal{F}}_c}$ comparing
  $\beta$ with the critical eigenvalue sensitivity.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14702

/-! ### 1. Resonant Cubic and Detuning Forcing Mode Shapes -/

/-- Leading-order shear-strain mode shape $H_2(u) = Y'(u) - \nu \Theta(u)$. -/
noncomputable def anisoH2 (nu : ℝ) (Y Θ : ℝ → ℂ) (u : ℝ) : ℂ :=
  deriv Y u - (nu : ℂ) * Θ u

/-- Unapplied unfolding of `anisoH2`. -/
theorem anisoH2_def (nu : ℝ) (Y Θ : ℝ → ℂ) :
    anisoH2 nu Y Θ = fun u ↦ deriv Y u - (nu : ℂ) * Θ u := by rfl

@[simp, grind =]
theorem anisoH2_apply (nu : ℝ) (Y Θ : ℝ → ℂ) (u : ℝ) :
    anisoH2 nu Y Θ u = deriv Y u - (nu : ℂ) * Θ u := by rfl

/-- Exact shear-stretch anisotropic cubic transverse resonant forcing mode shape $g_1(u)$. -/
noncomputable def anisoG1 (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ X2 P0 P2 : ℝ → ℂ) (u : ℝ) : ℂ :=
  Complex.I * (ωc : ℂ) * (((1 - (kt2 / kt1) * gt1 : ℝ) : ℂ)) *
      (2 * X2 u * star (Θ u) - star (Y u) * Θ u ^ 2 + 2 * Y u * (‖Θ u‖ ^ 2 : ℂ)) +
    (((1 - kt2 / kt1 : ℝ) : ℂ)) *
      (star (deriv Θ u) * (P2 u + (kt2 : ℂ) * Θ u * anisoH2 nu Y Θ u) +
        2 * deriv Θ u * (((P0 u + (kt2 : ℂ) * star (Θ u) * anisoH2 nu Y Θ u).re : ℝ) : ℂ))

/-- Unapplied unfolding of `anisoG1`. -/
theorem anisoG1_def (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ X2 P0 P2 : ℝ → ℂ) :
    anisoG1 kt1 kt2 gt1 ωc nu Y Θ X2 P0 P2 = fun u ↦
      Complex.I * (ωc : ℂ) * (((1 - (kt2 / kt1) * gt1 : ℝ) : ℂ)) *
          (2 * X2 u * star (Θ u) - star (Y u) * Θ u ^ 2 + 2 * Y u * (‖Θ u‖ ^ 2 : ℂ)) +
        (((1 - kt2 / kt1 : ℝ) : ℂ)) *
          (star (deriv Θ u) * (P2 u + (kt2 : ℂ) * Θ u * anisoH2 nu Y Θ u) +
            2 * deriv Θ u *
              (((P0 u + (kt2 : ℂ) * star (Θ u) * anisoH2 nu Y Θ u).re : ℝ) : ℂ)) := by rfl

@[simp, grind =]
theorem anisoG1_apply (kt1 kt2 gt1 ωc nu : ℝ) (Y Θ X2 P0 P2 : ℝ → ℂ) (u : ℝ) :
    anisoG1 kt1 kt2 gt1 ωc nu Y Θ X2 P0 P2 u =
      Complex.I * (ωc : ℂ) * (((1 - (kt2 / kt1) * gt1 : ℝ) : ℂ)) *
          (2 * X2 u * star (Θ u) - star (Y u) * Θ u ^ 2 + 2 * Y u * (‖Θ u‖ ^ 2 : ℂ)) +
        (((1 - kt2 / kt1 : ℝ) : ℂ)) *
          (star (deriv Θ u) * (P2 u + (kt2 : ℂ) * Θ u * anisoH2 nu Y Θ u) +
            2 * deriv Θ u *
              (((P0 u + (kt2 : ℂ) * star (Θ u) * anisoH2 nu Y Θ u).re : ℝ) : ℂ)) := by rfl

/-- Shear-stretch isotropic cubic transverse resonant forcing mode shape
$i \omega_c (1 - \tilde{\gamma}_1)(2 X_2 \Theta^* - Y^* \Theta^2 + 2 Y |\Theta|^2)$. -/
noncomputable def isoG1 (gt1 ωc : ℝ) (Y Θ X2 : ℝ → ℂ) (u : ℝ) : ℂ :=
  Complex.I * (ωc : ℂ) * (((1 - gt1 : ℝ) : ℂ)) *
    (2 * X2 u * star (Θ u) - star (Y u) * Θ u ^ 2 + 2 * Y u * (‖Θ u‖ ^ 2 : ℂ))

/-- Unapplied unfolding of `isoG1`. -/
theorem isoG1_def (gt1 ωc : ℝ) (Y Θ X2 : ℝ → ℂ) :
    isoG1 gt1 ωc Y Θ X2 = fun u ↦
      Complex.I * (ωc : ℂ) * (((1 - gt1 : ℝ) : ℂ)) *
        (2 * X2 u * star (Θ u) - star (Y u) * Θ u ^ 2 + 2 * Y u * (‖Θ u‖ ^ 2 : ℂ)) := by rfl

@[simp, grind =]
theorem isoG1_apply (gt1 ωc : ℝ) (Y Θ X2 : ℝ → ℂ) (u : ℝ) :
    isoG1 gt1 ωc Y Θ X2 u =
      Complex.I * (ωc : ℂ) * (((1 - gt1 : ℝ) : ℂ)) *
        (2 * X2 u * star (Θ u) - star (Y u) * Θ u ^ 2 + 2 * Y u * (‖Θ u‖ ^ 2 : ℂ)) := by rfl

/-- At shear-stretch isotropy $\tilde{k}_1 = \tilde{k}_2 = \kappa \neq 0$, `anisoG1` reduces
identically to `isoG1`. -/
theorem anisoG1_iso {κ : ℝ} (hκ : κ ≠ 0) (gt1 ωc nu : ℝ) (Y Θ X2 P0 P2 : ℝ → ℂ) (u : ℝ) :
    anisoG1 κ κ gt1 ωc nu Y Θ X2 P0 P2 u = isoG1 gt1 ωc Y Θ X2 u := by
  simp [anisoG1_apply, isoG1_apply, div_self hκ]

/-- Shear-stretch anisotropic detuning transverse resonant forcing mode shape
$g_2(u) = \frac{i \omega_c}{\tilde{k}_1} \Theta(1) u - (1 - \frac{\tilde{k}_2}{\tilde{k}_1})
\Theta'(u)$. -/
noncomputable def anisoG2 (kt1 kt2 ωc : ℝ) (Θ : ℝ → ℂ) (u : ℝ) : ℂ :=
  (Complex.I * (ωc : ℂ) / (kt1 : ℂ)) * Θ 1 * (u : ℂ) -
    (((1 - kt2 / kt1 : ℝ) : ℂ)) * deriv Θ u

/-- Unapplied unfolding of `anisoG2`. -/
theorem anisoG2_def (kt1 kt2 ωc : ℝ) (Θ : ℝ → ℂ) :
    anisoG2 kt1 kt2 ωc Θ = fun (u : ℝ) ↦
      (Complex.I * (ωc : ℂ) / (kt1 : ℂ)) * Θ 1 * (u : ℂ) -
        (((1 - kt2 / kt1 : ℝ) : ℂ)) * deriv Θ u := by rfl

@[simp, grind =]
theorem anisoG2_apply (kt1 kt2 ωc : ℝ) (Θ : ℝ → ℂ) (u : ℝ) :
    anisoG2 kt1 kt2 ωc Θ u =
      (Complex.I * (ωc : ℂ) / (kt1 : ℂ)) * Θ 1 * (u : ℂ) -
        (((1 - kt2 / kt1 : ℝ) : ℂ)) * deriv Θ u := by rfl

/-- Shear-stretch isotropic detuning transverse resonant forcing mode shape
$\frac{i \omega_c}{\kappa} \Theta(1) u$. -/
noncomputable def isoG2 (κ ωc : ℝ) (Θ : ℝ → ℂ) (u : ℝ) : ℂ :=
  (Complex.I * (ωc : ℂ) / (κ : ℂ)) * Θ 1 * (u : ℂ)

/-- Unapplied unfolding of `isoG2`. -/
theorem isoG2_def (κ ωc : ℝ) (Θ : ℝ → ℂ) :
    isoG2 κ ωc Θ = fun (u : ℝ) ↦ (Complex.I * (ωc : ℂ) / (κ : ℂ)) * Θ 1 * (u : ℂ) := by rfl

@[simp, grind =]
theorem isoG2_apply (κ ωc : ℝ) (Θ : ℝ → ℂ) (u : ℝ) :
    isoG2 κ ωc Θ u = (Complex.I * (ωc : ℂ) / (κ : ℂ)) * Θ 1 * (u : ℂ) := by rfl

/-- At shear-stretch isotropy $\tilde{k}_1 = \tilde{k}_2 = \kappa \neq 0$, `anisoG2` reduces to
`isoG2`. -/
theorem anisoG2_iso {κ : ℝ} (hκ : κ ≠ 0) (ωc : ℝ) (Θ : ℝ → ℂ) (u : ℝ) :
    anisoG2 κ κ ωc Θ u = isoG2 κ ωc Θ u := by
  simp [anisoG2_apply, isoG2_apply, div_self hκ]

/-- Shear-stretch anisotropic cubic angular resonant forcing mode shape $g_3(u)$. -/
noncomputable def anisoG3 (kt1 kt2 nu Fc : ℝ) (Y Θ P0 P2 : ℝ → ℂ) (u : ℝ) : ℂ :=
  let mu := anisoMu kt2 nu Fc
  star (Θ u) * (deriv Θ u ^ 2 - (((mu / kt1 : ℝ) : ℂ)) * P2 u) +
    2 * Θ u * ((‖deriv Θ u‖ ^ 2 : ℂ) - (((mu / kt1 : ℝ) : ℂ)) * (((P0 u).re : ℝ) : ℂ)) -
    (((1 - kt2 / kt1 : ℝ) : ℂ)) *
      (P2 u * star (anisoH2 nu Y Θ u) + 2 * anisoH2 nu Y Θ u * (((P0 u).re : ℝ) : ℂ))

/-- Unapplied unfolding of `anisoG3`. -/
theorem anisoG3_def (kt1 kt2 nu Fc : ℝ) (Y Θ P0 P2 : ℝ → ℂ) :
    anisoG3 kt1 kt2 nu Fc Y Θ P0 P2 = fun u ↦
      let mu := anisoMu kt2 nu Fc
      star (Θ u) * (deriv Θ u ^ 2 - (((mu / kt1 : ℝ) : ℂ)) * P2 u) +
        2 * Θ u * ((‖deriv Θ u‖ ^ 2 : ℂ) - (((mu / kt1 : ℝ) : ℂ)) * (((P0 u).re : ℝ) : ℂ)) -
        (((1 - kt2 / kt1 : ℝ) : ℂ)) *
          (P2 u * star (anisoH2 nu Y Θ u) + 2 * anisoH2 nu Y Θ u * (((P0 u).re : ℝ) : ℂ)) := by rfl

@[simp, grind =]
theorem anisoG3_apply (kt1 kt2 nu Fc : ℝ) (Y Θ P0 P2 : ℝ → ℂ) (u : ℝ) :
    anisoG3 kt1 kt2 nu Fc Y Θ P0 P2 u =
      star (Θ u) * (deriv Θ u ^ 2 - (((anisoMu kt2 nu Fc / kt1 : ℝ) : ℂ)) * P2 u) +
        2 * Θ u * ((‖deriv Θ u‖ ^ 2 : ℂ) -
          (((anisoMu kt2 nu Fc / kt1 : ℝ) : ℂ)) * (((P0 u).re : ℝ) : ℂ)) -
        (((1 - kt2 / kt1 : ℝ) : ℂ)) *
          (P2 u * star (anisoH2 nu Y Θ u) + 2 * anisoH2 nu Y Θ u * (((P0 u).re : ℝ) : ℂ)) := by rfl

/-- Shear-stretch isotropic cubic angular resonant forcing mode shape
$\Theta^*((\Theta')^2 - P_2) + 2\Theta(|\Theta'|^2 - \mathrm{Re}\,P_0)$. -/
noncomputable def isoG3 (Θ P0 P2 : ℝ → ℂ) (u : ℝ) : ℂ :=
  star (Θ u) * (deriv Θ u ^ 2 - P2 u) +
    2 * Θ u * ((‖deriv Θ u‖ ^ 2 : ℂ) - (((P0 u).re : ℝ) : ℂ))

/-- Unapplied unfolding of `isoG3`. -/
theorem isoG3_def (Θ P0 P2 : ℝ → ℂ) :
    isoG3 Θ P0 P2 = fun u ↦
      star (Θ u) * (deriv Θ u ^ 2 - P2 u) +
        2 * Θ u * ((‖deriv Θ u‖ ^ 2 : ℂ) - (((P0 u).re : ℝ) : ℂ)) := by rfl

@[simp, grind =]
theorem isoG3_apply (Θ P0 P2 : ℝ → ℂ) (u : ℝ) :
    isoG3 Θ P0 P2 u =
      star (Θ u) * (deriv Θ u ^ 2 - P2 u) +
        2 * Θ u * ((‖deriv Θ u‖ ^ 2 : ℂ) - (((P0 u).re : ℝ) : ℂ)) := by rfl

/-- At shear-stretch isotropy $\tilde{k}_1 = \tilde{k}_2 = \kappa \neq 0$ with
$\nu = 1 - \tilde{\mathcal{F}}_c / \kappa$, `anisoG3` reduces to `isoG3`. -/
theorem anisoG3_iso {κ nu Fc : ℝ} (hκ : κ ≠ 0) (hnu : nu = 1 - Fc / κ)
    (Y Θ P0 P2 : ℝ → ℂ) (u : ℝ) :
    anisoG3 κ κ nu Fc Y Θ P0 P2 u = isoG3 Θ P0 P2 u := by
  have hmu : anisoMu κ nu Fc = κ := anisoMu_iso hκ hnu rfl
  simp [anisoG3_apply, isoG3_apply, hmu, div_self hκ]

/-- Shear-stretch anisotropic detuning angular resonant forcing mode shape
$g_4(u) = \frac{\mu}{\tilde{k}_1}(\Theta(u) - \Theta(1)) +
(1 - \frac{\tilde{k}_2}{\tilde{k}_1}) H_2(u)$. -/
noncomputable def anisoG4 (kt1 kt2 nu Fc : ℝ) (Y Θ : ℝ → ℂ) (u : ℝ) : ℂ :=
  (((anisoMu kt2 nu Fc / kt1 : ℝ) : ℂ)) * (Θ u - Θ 1) +
    (((1 - kt2 / kt1 : ℝ) : ℂ)) * anisoH2 nu Y Θ u

/-- Unapplied unfolding of `anisoG4`. -/
theorem anisoG4_def (kt1 kt2 nu Fc : ℝ) (Y Θ : ℝ → ℂ) :
    anisoG4 kt1 kt2 nu Fc Y Θ = fun u ↦
      (((anisoMu kt2 nu Fc / kt1 : ℝ) : ℂ)) * (Θ u - Θ 1) +
        (((1 - kt2 / kt1 : ℝ) : ℂ)) * anisoH2 nu Y Θ u := by rfl

@[simp, grind =]
theorem anisoG4_apply (kt1 kt2 nu Fc : ℝ) (Y Θ : ℝ → ℂ) (u : ℝ) :
    anisoG4 kt1 kt2 nu Fc Y Θ u =
      (((anisoMu kt2 nu Fc / kt1 : ℝ) : ℂ)) * (Θ u - Θ 1) +
        (((1 - kt2 / kt1 : ℝ) : ℂ)) * anisoH2 nu Y Θ u := by rfl

/-- Shear-stretch isotropic detuning angular resonant forcing mode shape
$\Theta(u) - \Theta(1)$. -/
def isoG4 (Θ : ℝ → ℂ) (u : ℝ) : ℂ := Θ u - Θ 1

/-- Unapplied unfolding of `isoG4`. -/
theorem isoG4_def (Θ : ℝ → ℂ) : isoG4 Θ = fun u ↦ Θ u - Θ 1 := by rfl

@[simp, grind =]
theorem isoG4_apply (Θ : ℝ → ℂ) (u : ℝ) : isoG4 Θ u = Θ u - Θ 1 := by rfl

/-- At shear-stretch isotropy $\tilde{k}_1 = \tilde{k}_2 = \kappa \neq 0$ with
$\nu = 1 - \tilde{\mathcal{F}}_c / \kappa$, `anisoG4` reduces to `isoG4`. -/
theorem anisoG4_iso {κ nu Fc : ℝ} (hκ : κ ≠ 0) (hnu : nu = 1 - Fc / κ)
    (Y Θ : ℝ → ℂ) (u : ℝ) :
    anisoG4 κ κ nu Fc Y Θ u = isoG4 Θ u := by
  have hmu : anisoMu κ nu Fc = κ := anisoMu_iso hκ hnu rfl
  simp [anisoG4_apply, isoG4_apply, hmu, div_self hκ]

/-! ### 2. Resonant Forcing Vector $\mathcal{G}$ and Landau Coefficients $\alpha, \beta$ -/

/-- Resonant forcing vector $\mathcal{G}(u)$ in $\Gamma^{-1} f^{(3)} = \mathcal{G} e^{i\omega_c\tau}
+ \mathrm{c.c.} + \mathrm{n.s.t.}$ for complex amplitude $a = A(T)$ and slow-time derivative
$d_a = \mathrm{d}A/\mathrm{d}T$, in shear-stretch anisotropic generality. -/
noncomputable def resonantVectorG (kt1 kt2 gt1 gt3 ωc nu Fc χ : ℝ)
    (Y Θ X2 P0 P2 : ℝ → ℂ) (a da : ℂ) : RodProfile :=
  mkProfile 0
    (fun u ↦ (‖a‖ ^ 2 : ℂ) * a * anisoG1 kt1 kt2 gt1 ωc nu Y Θ X2 P0 P2 u +
      (χ : ℂ) * a * anisoG2 kt1 kt2 ωc Θ u - da * Y u)
    (fun u ↦ (gt3 : ℂ)⁻¹ *
        ((‖a‖ ^ 2 : ℂ) * a * anisoG3 kt1 kt2 nu Fc Y Θ P0 P2 u +
          (χ : ℂ) * a * anisoG4 kt1 kt2 nu Fc Y Θ u) -
      da * Θ u)

/-- Unfolding of `resonantVectorG`. -/
theorem resonantVectorG_def (kt1 kt2 gt1 gt3 ωc nu Fc χ : ℝ)
    (Y Θ X2 P0 P2 : ℝ → ℂ) (a da : ℂ) :
    resonantVectorG kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 a da =
      mkProfile 0
        (fun u ↦ (‖a‖ ^ 2 : ℂ) * a * anisoG1 kt1 kt2 gt1 ωc nu Y Θ X2 P0 P2 u +
          (χ : ℂ) * a * anisoG2 kt1 kt2 ωc Θ u - da * Y u)
        (fun u ↦ (gt3 : ℂ)⁻¹ *
            ((‖a‖ ^ 2 : ℂ) * a * anisoG3 kt1 kt2 nu Fc Y Θ P0 P2 u +
              (χ : ℂ) * a * anisoG4 kt1 kt2 nu Fc Y Θ u) -
          da * Θ u) := by rfl

@[simp, grind =]
theorem resonantVectorG_zero (kt1 kt2 gt1 gt3 ωc nu Fc χ : ℝ)
    (Y Θ X2 P0 P2 : ℝ → ℂ) (a da : ℂ) (u : ℝ) :
    resonantVectorG kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 a da u 0 = 0 := by
  simp [resonantVectorG]

@[simp, grind =]
theorem resonantVectorG_one (kt1 kt2 gt1 gt3 ωc nu Fc χ : ℝ)
    (Y Θ X2 P0 P2 : ℝ → ℂ) (a da : ℂ) (u : ℝ) :
    resonantVectorG kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 a da u 1 =
      (‖a‖ ^ 2 : ℂ) * a * anisoG1 kt1 kt2 gt1 ωc nu Y Θ X2 P0 P2 u +
        (χ : ℂ) * a * anisoG2 kt1 kt2 ωc Θ u - da * Y u := by
  simp [resonantVectorG]

@[simp, grind =]
theorem resonantVectorG_two (kt1 kt2 gt1 gt3 ωc nu Fc χ : ℝ)
    (Y Θ X2 P0 P2 : ℝ → ℂ) (a da : ℂ) (u : ℝ) :
    resonantVectorG kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 a da u 2 =
      (gt3 : ℂ)⁻¹ *
          ((‖a‖ ^ 2 : ℂ) * a * anisoG3 kt1 kt2 nu Fc Y Θ P0 P2 u +
            (χ : ℂ) * a * anisoG4 kt1 kt2 nu Fc Y Θ u) -
        da * Θ u := by
  simp [resonantVectorG]

/-- Shear-stretch isotropic resonant forcing vector $\mathcal{G}(u)$ matching `eq:G_vector`. -/
noncomputable def resonantVectorGIso (κ gt1 gt3 ωc χ : ℝ)
    (Y Θ X2 P0 P2 : ℝ → ℂ) (a da : ℂ) : RodProfile :=
  mkProfile 0
    (fun u ↦ (‖a‖ ^ 2 : ℂ) * a * isoG1 gt1 ωc Y Θ X2 u +
      (χ : ℂ) * a * isoG2 κ ωc Θ u - da * Y u)
    (fun u ↦ (gt3 : ℂ)⁻¹ *
        ((‖a‖ ^ 2 : ℂ) * a * isoG3 Θ P0 P2 u + (χ : ℂ) * a * isoG4 Θ u) -
      da * Θ u)

/-- Unfolding of `resonantVectorGIso`. -/
theorem resonantVectorGIso_def (κ gt1 gt3 ωc χ : ℝ)
    (Y Θ X2 P0 P2 : ℝ → ℂ) (a da : ℂ) :
    resonantVectorGIso κ gt1 gt3 ωc χ Y Θ X2 P0 P2 a da =
      mkProfile 0
        (fun u ↦ (‖a‖ ^ 2 : ℂ) * a * isoG1 gt1 ωc Y Θ X2 u +
          (χ : ℂ) * a * isoG2 κ ωc Θ u - da * Y u)
        (fun u ↦ (gt3 : ℂ)⁻¹ *
            ((‖a‖ ^ 2 : ℂ) * a * isoG3 Θ P0 P2 u + (χ : ℂ) * a * isoG4 Θ u) -
          da * Θ u) := by rfl

/-- At shear-stretch isotropy $\tilde{k}_1 = \tilde{k}_2 = \kappa \neq 0$ with
$\nu = 1 - \tilde{\mathcal{F}}_c / \kappa$, `resonantVectorG` reduces to `resonantVectorGIso`. -/
theorem resonantVectorG_iso {κ nu Fc : ℝ} (hκ : κ ≠ 0) (hnu : nu = 1 - Fc / κ)
    (gt1 gt3 ωc χ : ℝ) (Y Θ X2 P0 P2 : ℝ → ℂ) (a da : ℂ) :
    resonantVectorG κ κ gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 a da =
      resonantVectorGIso κ gt1 gt3 ωc χ Y Θ X2 P0 P2 a da := by
  rw [resonantVectorG_def, resonantVectorGIso_def]
  congr 1
  · funext u
    rw [anisoG1_iso hκ, anisoG2_iso hκ]
  · funext u
    rw [anisoG3_iso hκ hnu, anisoG4_iso hκ hnu]

/-- Cubic Landau coefficient $\alpha$ in shear-stretch anisotropic generality:
$\alpha = \frac{1}{\mathcal{N}} \int_0^1
(\Psi_Y^*(u) g_1(u) + \Psi_\Theta^*(u) g_3(u))\,\mathrm{d}u$. -/
noncomputable def landauAlpha (kt1 kt2 gt1 gt3 ωc nu Fc : ℝ)
    (ΨY ΨΘ Y Θ X2 P0 P2 : ℝ → ℂ) : ℂ :=
  (adjointNorm 1 gt3 ΨY ΨΘ Y Θ)⁻¹ *
    ∫ u in (0 : ℝ)..1,
      (star (ΨY u) * anisoG1 kt1 kt2 gt1 ωc nu Y Θ X2 P0 P2 u +
        star (ΨΘ u) * anisoG3 kt1 kt2 nu Fc Y Θ P0 P2 u)

/-- Unfolding of `landauAlpha`. -/
theorem landauAlpha_def (kt1 kt2 gt1 gt3 ωc nu Fc : ℝ)
    (ΨY ΨΘ Y Θ X2 P0 P2 : ℝ → ℂ) :
    landauAlpha kt1 kt2 gt1 gt3 ωc nu Fc ΨY ΨΘ Y Θ X2 P0 P2 =
      (adjointNorm 1 gt3 ΨY ΨΘ Y Θ)⁻¹ *
        ∫ u in (0 : ℝ)..1,
          (star (ΨY u) * anisoG1 kt1 kt2 gt1 ωc nu Y Θ X2 P0 P2 u +
            star (ΨΘ u) * anisoG3 kt1 kt2 nu Fc Y Θ P0 P2 u) := by rfl

/-- Detuning Landau coefficient $\beta$ in shear-stretch anisotropic generality:
$\beta = \frac{1}{\mathcal{N}} \int_0^1
(\Psi_Y^*(u) g_2(u) + \Psi_\Theta^*(u) g_4(u))\,\mathrm{d}u$. -/
noncomputable def landauBeta (kt1 kt2 gt3 ωc nu Fc : ℝ)
    (ΨY ΨΘ Y Θ : ℝ → ℂ) : ℂ :=
  (adjointNorm 1 gt3 ΨY ΨΘ Y Θ)⁻¹ *
    ∫ u in (0 : ℝ)..1,
      (star (ΨY u) * anisoG2 kt1 kt2 ωc Θ u +
        star (ΨΘ u) * anisoG4 kt1 kt2 nu Fc Y Θ u)

/-- Unfolding of `landauBeta`. -/
theorem landauBeta_def (kt1 kt2 gt3 ωc nu Fc : ℝ)
    (ΨY ΨΘ Y Θ : ℝ → ℂ) :
    landauBeta kt1 kt2 gt3 ωc nu Fc ΨY ΨΘ Y Θ =
      (adjointNorm 1 gt3 ΨY ΨΘ Y Θ)⁻¹ *
        ∫ u in (0 : ℝ)..1,
          (star (ΨY u) * anisoG2 kt1 kt2 ωc Θ u +
            star (ΨΘ u) * anisoG4 kt1 kt2 nu Fc Y Θ u) := by rfl

/-- Shear-stretch isotropic specialization of the cubic Landau coefficient $\alpha$. -/
noncomputable def landauAlphaIso (gt1 gt3 ωc : ℝ) (ΨY ΨΘ Y Θ X2 P0 P2 : ℝ → ℂ) : ℂ :=
  (adjointNorm 1 gt3 ΨY ΨΘ Y Θ)⁻¹ *
      (∫ u in (0 : ℝ)..1,
        Complex.I * (ωc : ℂ) * (((1 - gt1 : ℝ) : ℂ)) * star (ΨY u) *
          (2 * X2 u * star (Θ u) - star (Y u) * Θ u ^ 2 + 2 * Y u * (‖Θ u‖ ^ 2 : ℂ))) +
    (adjointNorm 1 gt3 ΨY ΨΘ Y Θ)⁻¹ *
      (∫ u in (0 : ℝ)..1,
        star (ΨΘ u) *
          (star (Θ u) * (deriv Θ u ^ 2 - P2 u) +
            2 * Θ u * ((‖deriv Θ u‖ ^ 2 : ℂ) - (((P0 u).re : ℝ) : ℂ))))

/-- Unfolding of `landauAlphaIso`. -/
theorem landauAlphaIso_def (gt1 gt3 ωc : ℝ) (ΨY ΨΘ Y Θ X2 P0 P2 : ℝ → ℂ) :
    landauAlphaIso gt1 gt3 ωc ΨY ΨΘ Y Θ X2 P0 P2 =
      (adjointNorm 1 gt3 ΨY ΨΘ Y Θ)⁻¹ *
          (∫ u in (0 : ℝ)..1,
            Complex.I * (ωc : ℂ) * (((1 - gt1 : ℝ) : ℂ)) * star (ΨY u) *
              (2 * X2 u * star (Θ u) - star (Y u) * Θ u ^ 2 + 2 * Y u * (‖Θ u‖ ^ 2 : ℂ))) +
        (adjointNorm 1 gt3 ΨY ΨΘ Y Θ)⁻¹ *
          (∫ u in (0 : ℝ)..1,
            star (ΨΘ u) *
              (star (Θ u) * (deriv Θ u ^ 2 - P2 u) +
                2 * Θ u * ((‖deriv Θ u‖ ^ 2 : ℂ) - (((P0 u).re : ℝ) : ℂ)))) := by rfl

/-- Shear-stretch isotropic specialization of the detuning Landau coefficient $\beta$. -/
noncomputable def landauBetaIso (κ gt3 ωc : ℝ) (ΨY ΨΘ Y Θ : ℝ → ℂ) : ℂ :=
  (adjointNorm 1 gt3 ΨY ΨΘ Y Θ)⁻¹ *
    ∫ u in (0 : ℝ)..1,
      ((Complex.I * (ωc : ℂ) / (κ : ℂ)) * star (ΨY u) * Θ 1 * (u : ℂ) +
        (Θ u - Θ 1) * star (ΨΘ u))

/-- Unfolding of `landauBetaIso`. -/
theorem landauBetaIso_def (κ gt3 ωc : ℝ) (ΨY ΨΘ Y Θ : ℝ → ℂ) :
    landauBetaIso κ gt3 ωc ΨY ΨΘ Y Θ =
      (adjointNorm 1 gt3 ΨY ΨΘ Y Θ)⁻¹ *
        ∫ u in (0 : ℝ)..1,
          ((Complex.I * (ωc : ℂ) / (κ : ℂ)) * star (ΨY u) * Θ 1 * (u : ℂ) +
            (Θ u - Θ 1) * star (ΨΘ u)) := by rfl

/-- At shear-stretch isotropy $\tilde{k}_1 = \tilde{k}_2 = \kappa \neq 0$ with
$\nu = 1 - \tilde{\mathcal{F}}_c / \kappa$, `landauAlpha` equals `landauAlphaIso` under
interval integrability of the two summands. -/
theorem landauAlpha_iso {κ nu Fc : ℝ} (hκ : κ ≠ 0) (hnu : nu = 1 - Fc / κ)
    (gt1 gt3 ωc : ℝ) (ΨY ΨΘ Y Θ X2 P0 P2 : ℝ → ℂ)
    (hi1 : IntervalIntegrable
      (fun u ↦ star (ΨY u) * isoG1 gt1 ωc Y Θ X2 u) MeasureTheory.volume 0 1)
    (hi2 : IntervalIntegrable
      (fun u ↦ star (ΨΘ u) * isoG3 Θ P0 P2 u) MeasureTheory.volume 0 1) :
    landauAlpha κ κ gt1 gt3 ωc nu Fc ΨY ΨΘ Y Θ X2 P0 P2 =
      landauAlphaIso gt1 gt3 ωc ΨY ΨΘ Y Θ X2 P0 P2 := by
  rw [landauAlpha_def, landauAlphaIso_def]
  have hcongr : (fun u ↦ star (ΨY u) * anisoG1 κ κ gt1 ωc nu Y Θ X2 P0 P2 u +
        star (ΨΘ u) * anisoG3 κ κ nu Fc Y Θ P0 P2 u) =
      fun u ↦ star (ΨY u) * isoG1 gt1 ωc Y Θ X2 u + star (ΨΘ u) * isoG3 Θ P0 P2 u :=
    funext fun u ↦ by rw [anisoG1_iso hκ, anisoG3_iso hκ hnu]
  rw [hcongr, intervalIntegral.integral_add hi1 hi2, mul_add]
  congr 2
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [isoG1_apply]
  ring

/-- At shear-stretch isotropy $\tilde{k}_1 = \tilde{k}_2 = \kappa \neq 0$ with
$\nu = 1 - \tilde{\mathcal{F}}_c / \kappa$, `landauBeta` equals `landauBetaIso` unconditionally. -/
theorem landauBeta_iso {κ nu Fc : ℝ} (hκ : κ ≠ 0) (hnu : nu = 1 - Fc / κ)
    (gt3 ωc : ℝ) (ΨY ΨΘ Y Θ : ℝ → ℂ) :
    landauBeta κ κ gt3 ωc nu Fc ΨY ΨΘ Y Θ = landauBetaIso κ gt3 ωc ΨY ΨΘ Y Θ := by
  rw [landauBeta_def, landauBetaIso_def]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [anisoG2_iso hκ, anisoG4_iso hκ hnu, isoG2_apply, isoG4_apply]
  ring

/-- Expansion of the $\Gamma$-weighted inner product $(\Psi, \mathcal{G})_\Gamma$ into cubic,
detuning, and slow-time derivative projections. -/
theorem gammaInner_resonantVectorG {kt1 kt2 gt1 gt3 ωc nu Fc χ : ℝ} (hgt3 : gt3 ≠ 0)
    (ΨY ΨΘ Y Θ X2 P0 P2 : ℝ → ℂ) (a da : ℂ)
    (h1 : IntervalIntegrable
      (fun u ↦ star (ΨY u) * anisoG1 kt1 kt2 gt1 ωc nu Y Θ X2 P0 P2 u +
        star (ΨΘ u) * anisoG3 kt1 kt2 nu Fc Y Θ P0 P2 u) MeasureTheory.volume 0 1)
    (h2 : IntervalIntegrable
      (fun u ↦ star (ΨY u) * anisoG2 kt1 kt2 ωc Θ u +
        star (ΨΘ u) * anisoG4 kt1 kt2 nu Fc Y Θ u) MeasureTheory.volume 0 1)
    (hN : IntervalIntegrable
      (fun u ↦ (1 : ℝ) * star (ΨY u) * Y u + (gt3 : ℂ) * star (ΨΘ u) * Θ u)
      MeasureTheory.volume 0 1) :
    gammaInner gt1 gt3 (mkProfile 0 ΨY ΨΘ)
        (resonantVectorG kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 a da) =
      (‖a‖ ^ 2 : ℂ) * a *
          (∫ u in (0 : ℝ)..1,
            (star (ΨY u) * anisoG1 kt1 kt2 gt1 ωc nu Y Θ X2 P0 P2 u +
              star (ΨΘ u) * anisoG3 kt1 kt2 nu Fc Y Θ P0 P2 u)) +
        (χ : ℂ) * a *
          (∫ u in (0 : ℝ)..1,
            (star (ΨY u) * anisoG2 kt1 kt2 ωc Θ u +
              star (ΨΘ u) * anisoG4 kt1 kt2 nu Fc Y Θ u)) -
        da * adjointNorm 1 gt3 ΨY ΨΘ Y Θ := by
  have hgt3_c : (gt3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt3
  rw [gammaInner_def, adjointNorm_def]
  have hpt : (fun u ↦ gammaInnerIntegrand gt1 gt3 (mkProfile 0 ΨY ΨΘ)
        (resonantVectorG kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 a da) u) =
      fun u ↦
        ((‖a‖ ^ 2 : ℂ) * a) *
            (star (ΨY u) * anisoG1 kt1 kt2 gt1 ωc nu Y Θ X2 P0 P2 u +
              star (ΨΘ u) * anisoG3 kt1 kt2 nu Fc Y Θ P0 P2 u) +
          ((χ : ℂ) * a) *
            (star (ΨY u) * anisoG2 kt1 kt2 ωc Θ u +
              star (ΨΘ u) * anisoG4 kt1 kt2 nu Fc Y Θ u) -
          da * ((1 : ℝ) * star (ΨY u) * Y u + (gt3 : ℂ) * star (ΨΘ u) * Θ u) := by
    ext u
    rw [gammaInnerIntegrand_def]
    simp only [mkProfile_zero, mkProfile_one, mkProfile_two, resonantVectorG_zero,
      resonantVectorG_one, resonantVectorG_two, Pi.zero_apply, star_zero, mul_zero, zero_add,
      Complex.ofReal_one]
    field_simp [hgt3_c]
    ring
  rw [hpt, intervalIntegral.integral_sub ((h1.const_mul _).add (h2.const_mul _)) (hN.const_mul _),
    intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- Exact algebraic equivalence between the Fredholm solvability condition
$(\Psi, \mathcal{G})_\Gamma = 0$ and the Stuart-Landau right-hand side
$d_a = \alpha |a|^2 a + \beta \chi a$ whenever $\mathcal{N} \neq 0$. -/
theorem fredholm_resonantVectorG_iff_stuartLandauRHS
    {kt1 kt2 gt1 gt3 ωc nu Fc χ : ℝ} (hgt3 : gt3 ≠ 0)
    {ΨY ΨΘ Y Θ X2 P0 P2 : ℝ → ℂ}
    (hN_ne : adjointNorm 1 gt3 ΨY ΨΘ Y Θ ≠ 0)
    (h1 : IntervalIntegrable
      (fun u ↦ star (ΨY u) * anisoG1 kt1 kt2 gt1 ωc nu Y Θ X2 P0 P2 u +
        star (ΨΘ u) * anisoG3 kt1 kt2 nu Fc Y Θ P0 P2 u) MeasureTheory.volume 0 1)
    (h2 : IntervalIntegrable
      (fun u ↦ star (ΨY u) * anisoG2 kt1 kt2 ωc Θ u +
        star (ΨΘ u) * anisoG4 kt1 kt2 nu Fc Y Θ u) MeasureTheory.volume 0 1)
    (hN : IntervalIntegrable
      (fun u ↦ (1 : ℝ) * star (ΨY u) * Y u + (gt3 : ℂ) * star (ΨΘ u) * Θ u)
      MeasureTheory.volume 0 1)
    (a da : ℂ) :
    gammaInner gt1 gt3 (mkProfile 0 ΨY ΨΘ)
        (resonantVectorG kt1 kt2 gt1 gt3 ωc nu Fc χ Y Θ X2 P0 P2 a da) = 0 ↔
      da = stuartLandauRHS
        (landauAlpha kt1 kt2 gt1 gt3 ωc nu Fc ΨY ΨΘ Y Θ X2 P0 P2)
        (landauBeta kt1 kt2 gt3 ωc nu Fc ΨY ΨΘ Y Θ) χ a := by
  rw [gammaInner_resonantVectorG hgt3 ΨY ΨΘ Y Θ X2 P0 P2 a da h1 h2 hN,
    stuartLandauRHS_def, landauAlpha_def, landauBeta_def]
  set N := adjointNorm 1 gt3 ΨY ΨΘ Y Θ
  set I1 := ∫ u in (0 : ℝ)..1,
    (star (ΨY u) * anisoG1 kt1 kt2 gt1 ωc nu Y Θ X2 P0 P2 u +
      star (ΨΘ u) * anisoG3 kt1 kt2 nu Fc Y Θ P0 P2 u)
  set I2 := ∫ u in (0 : ℝ)..1,
    (star (ΨY u) * anisoG2 kt1 kt2 ωc Θ u +
      star (ΨΘ u) * anisoG4 kt1 kt2 nu Fc Y Θ u)
  constructor
  · intro h0
    have hda : da * N = (‖a‖ ^ 2 : ℂ) * a * I1 + (χ : ℂ) * a * I2 := by
      linear_combination -h0
    calc da = (da * N) * N⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hN_ne, mul_one]
      _ = N⁻¹ * I1 * (‖a‖ ^ 2 : ℂ) * a + N⁻¹ * I2 * (χ : ℂ) * a := by rw [hda]; ring
  · intro hda
    rw [hda]
    calc (‖a‖ ^ 2 : ℂ) * a * I1 + (χ : ℂ) * a * I2 -
          (N⁻¹ * I1 * (‖a‖ ^ 2 : ℂ) * a + N⁻¹ * I2 * (χ : ℂ) * a) * N
      _ = ((‖a‖ ^ 2 : ℂ) * a * I1 + (χ : ℂ) * a * I2) * (1 - N⁻¹ * N) := by ring
      _ = 0 := by rw [inv_mul_cancel₀ hN_ne, sub_self, mul_zero]

/-! ### 3. Consistency of β with the Eigenvalue Sensitivity (Appendix C) -/

/-- Consistency of the detuning Landau coefficient $\beta$ with the critical eigenvalue sensitivity
$\left.\frac{\mathrm{d}\lambda}{\mathrm{d}\tilde{\mathcal{F}}}\right|_{\tilde{\mathcal{F}}_c}$:
along any smooth branch of primal eigenpairs
$(\lambda(\tilde{\mathcal{F}}), 0, Y_{\tilde{\mathcal{F}}}, \Theta_{\tilde{\mathcal{F}}})$
passing through the critical Hopf eigenmode $(i\omega_c, 0, Y, \Theta)$ at
$\tilde{\mathcal{F}} = \tilde{\mathcal{F}}_c$ with nonzero adjoint normalization
$\mathcal{N} \neq 0$, the eigenvalue derivative equals `landauBeta`. -/
theorem landauBeta_eq_deriv_eigenvalue
    {kt1 kt2 gt1 gt3 Fc ωc : ℝ} (hkt1 : kt1 ≠ 0) (hgt3 : gt3 ≠ 0)
    {ΨY ΨΘ Y Θ : ℝ → ℂ}
    (hm : IsPrimalEigenmode kt1 kt2 gt1 gt3 (1 - Fc / kt1) Fc ωc Y Θ)
    (hadj : IsAdjointEigenmode kt1 kt2 gt1 gt3 (1 - Fc / kt1) Fc ωc ΨY ΨΘ)
    (hN_ne : adjointNorm 1 gt3 ΨY ΨΘ Y Θ ≠ 0)
    {lam : ℝ → ℂ} {dlam : ℂ} {Y_fam Θ_fam : ℝ → ℝ → ℂ} {dY dΘ : ℝ → ℂ}
    (hlam_Fc : lam Fc = Complex.I * (ωc : ℂ))
    (hY_Fc : Y_fam Fc = Y) (hΘ_Fc : Θ_fam Fc = Θ)
    (hlam_deriv : HasDerivAt lam dlam Fc)
    (hbc_near : ∀ᶠ F in nhds Fc,
      SatisfiesPrimalBC (1 - F / kt1) (mkProfile 0 (Y_fam F) (Θ_fam F)))
    (hode_near : ∀ᶠ F in nhds Fc, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      linearOpL kt1 kt2 gt1 gt3 (1 - F / kt1) F (mkProfile 0 (Y_fam F) (Θ_fam F)) u i =
        lam F * mkProfile 0 (Y_fam F) (Θ_fam F) u i)
    (hdY_c2 : ContDiff ℝ 2 dY) (hdΘ_c2 : ContDiff ℝ 2 dΘ)
    (hderiv0 : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun F ↦ Y_fam F u) (dY u) Fc ∧
        HasDerivAt (fun F ↦ Θ_fam F u) (dΘ u) Fc)
    (hderiv1 : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun F ↦ deriv (Y_fam F) u) (deriv dY u) Fc ∧
        HasDerivAt (fun F ↦ deriv (Θ_fam F) u) (deriv dΘ u) Fc)
    (hderiv2 : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun F ↦ iteratedDeriv 2 (Y_fam F) u) (iteratedDeriv 2 dY u) Fc ∧
        HasDerivAt (fun F ↦ iteratedDeriv 2 (Θ_fam F) u) (iteratedDeriv 2 dΘ u) Fc) :
    dlam = landauBeta kt1 kt2 gt3 ωc (1 - Fc / kt1) Fc ΨY ΨΘ Y Θ ∧
      HasDerivAt lam (landauBeta kt1 kt2 gt3 ωc (1 - Fc / kt1) Fc ΨY ΨΘ Y Θ) Fc := by
  have hkt1_c : (kt1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkt1
  have hgt3_c : (gt3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt3
  have hadj1 : IsAdjointEigenmode kt1 kt2 1 gt3 (1 - Fc / kt1) Fc ωc ΨY ΨΘ :=
    (isAdjointEigenmode_iff hgt3 ΨY ΨΘ).mpr ((isAdjointEigenmode_iff hgt3 ΨY ΨΘ).mp hadj)
  have hnu_deriv : HasDerivAt (fun F : ℝ ↦ ((1 - F / kt1 : ℝ) : ℂ))
      (-((1 / kt1 : ℝ) : ℂ)) Fc := by
    have h := (hasDerivAt_const Fc (1 : ℂ)).sub
      (((hasDerivAt_id Fc).ofReal_comp).div_const (kt1 : ℂ))
    have hd : (0 : ℂ) - ((1 : ℝ) : ℂ) / (kt1 : ℂ) = -((1 / kt1 : ℝ) : ℂ) := by push_cast; ring
    rw [hd] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun F ↦ by simp)
  have hmu_deriv : HasDerivAt (fun F : ℝ ↦ (anisoMu kt2 (1 - F / kt1) F : ℂ))
      (((1 - kt2 / kt1 : ℝ) : ℂ)) Fc := by
    have h := (hnu_deriv.const_mul (kt2 : ℂ)).add (hasDerivAt_id Fc).ofReal_comp
    have hd : (kt2 : ℂ) * -((1 / kt1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) = ((1 - kt2 / kt1 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hd] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun F ↦ by simp [anisoMu_def])
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hdY0 : dY 0 = 0 := by
    have hev : (fun F ↦ Y_fam F 0) =ᶠ[nhds Fc] fun _ ↦ (0 : ℂ) :=
      hbc_near.mono fun F hF ↦ by
        have h := ((SatisfiesPrimalBC_def _ _).mp hF).2.1
        simpa only [mkProfile_one] using h
    exact (hderiv0 0 h0_mem).1.unique ((hasDerivAt_const Fc (0 : ℂ)).congr_of_eventuallyEq hev)
  have hdΘ0 : dΘ 0 = 0 := by
    have hev : (fun F ↦ Θ_fam F 0) =ᶠ[nhds Fc] fun _ ↦ (0 : ℂ) :=
      hbc_near.mono fun F hF ↦ by
        have h := ((SatisfiesPrimalBC_def _ _).mp hF).2.2.1
        simpa only [mkProfile_two] using h
    exact (hderiv0 0 h0_mem).2.unique ((hasDerivAt_const Fc (0 : ℂ)).congr_of_eventuallyEq hev)
  have hdΘ1 : deriv dΘ 1 = 0 := by
    have hev : (fun F ↦ deriv (Θ_fam F) 1) =ᶠ[nhds Fc] fun _ ↦ (0 : ℂ) :=
      hbc_near.mono fun F hF ↦ by
        have h := ((SatisfiesPrimalBC_def _ _).mp hF).2.2.2.2.2
        simpa only [mkProfile_two] using h
    exact (hderiv1 1 h1_mem).2.unique ((hasDerivAt_const Fc (0 : ℂ)).congr_of_eventuallyEq hev)
  have hdY1 : deriv dY 1 + ((1 / kt1 : ℝ) : ℂ) * Θ 1 - ((1 - Fc / kt1 : ℝ) : ℂ) * dΘ 1 = 0 := by
    have hev : (fun F ↦ deriv (Y_fam F) 1 - ((1 - F / kt1 : ℝ) : ℂ) * Θ_fam F 1) =ᶠ[nhds Fc]
        fun _ ↦ (0 : ℂ) :=
      hbc_near.mono fun F hF ↦ by
        have h := ((SatisfiesPrimalBC_def _ _).mp hF).2.2.2.2.1
        simpa only [mkProfile_one, mkProfile_two] using h
    have hd := (hderiv1 1 h1_mem).1.sub (hnu_deriv.mul (hderiv0 1 h1_mem).2)
    have huniq := hd.unique ((hasDerivAt_const Fc (0 : ℂ)).congr_of_eventuallyEq hev)
    rw [hΘ_Fc] at huniq
    linear_combination huniq
  let c_shift : ℂ := ((1 / kt1 : ℝ) : ℂ) * Θ 1
  let Y_hom : ℝ → ℂ := fun u ↦ dY u + c_shift * (u : ℂ)
  let Φtilde : RodProfile := mkProfile 0 Y_hom dΘ
  have hY_hom_c2 : ContDiff ℝ 2 Y_hom :=
    hdY_c2.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hderiv_Y_hom : ∀ u : ℝ, deriv Y_hom u = deriv dY u + c_shift := fun u ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ c_shift * (s : ℂ)) (c_shift * 1) u :=
      ((hasDerivAt_id u).ofReal_comp).const_mul c_shift
    have hd : HasDerivAt Y_hom (deriv dY u + c_shift * 1) u :=
      (hdY_c2.differentiable (by decide) u).hasDerivAt.add hlin
    simpa only [mul_one] using hd.deriv
  have hderiv2_Y_hom : ∀ u : ℝ, iteratedDeriv 2 Y_hom u = iteratedDeriv 2 dY u := fun u ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    have hfun : deriv Y_hom = fun s ↦ deriv dY s + c_shift := funext hderiv_Y_hom
    rw [hfun]
    exact deriv_add_const c_shift
  have hΦtilde_c2 : ∀ i, ContDiff ℝ 2 (fun u ↦ Φtilde u i) := fun i ↦ by
    fin_cases i
    · change ContDiff ℝ 2 (fun u ↦ mkProfile 0 Y_hom dΘ u 0)
      simpa only [mkProfile_zero, Pi.zero_apply] using
        (contDiff_const : ContDiff ℝ 2 fun _ : ℝ ↦ (0 : ℂ))
    · change ContDiff ℝ 2 (fun u ↦ mkProfile 0 Y_hom dΘ u 1)
      simpa only [mkProfile_one] using hY_hom_c2
    · change ContDiff ℝ 2 (fun u ↦ mkProfile 0 Y_hom dΘ u 2)
      simpa only [mkProfile_two] using hdΘ_c2
  have hbc_Φtilde : SatisfiesPrimalBC (1 - Fc / kt1) Φtilde := by
    rw [SatisfiesPrimalBC_def]
    refine ⟨by simp [Φtilde], ?_, by simpa only [Φtilde, mkProfile_two] using hdΘ0,
      by simp [Φtilde], ?_, by simpa only [Φtilde, mkProfile_two] using hdΘ1⟩
    · simp [Φtilde, Y_hom, hdY0]
    · simp only [Φtilde, mkProfile_one, mkProfile_two, hderiv_Y_hom, c_shift]
      exact hdY1
  have hcomp1 : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      Complex.I * (ωc : ℂ) * Φtilde u 1 -
          linearOpL kt1 kt2 1 gt3 (1 - Fc / kt1) Fc Φtilde u 1 =
        anisoG2 kt1 kt2 ωc Θ u - dlam * Y u := by
    intro u hu
    have hev : (fun F ↦ (kt2 : ℂ) * iteratedDeriv 2 (Y_fam F) u -
          (anisoMu kt2 (1 - F / kt1) F : ℂ) * deriv (Θ_fam F) u) =ᶠ[nhds Fc]
        fun F ↦ lam F * Y_fam F u :=
      hode_near.mono fun F hF ↦ by
        simpa only [linearOpL_one, mkProfile_one, mkProfile_two] using hF u hu 1
    have hlhs := ((hderiv2 u hu).1.const_mul (kt2 : ℂ)).sub (hmu_deriv.mul (hderiv1 u hu).2)
    have hrhs := hlam_deriv.mul (hderiv0 u hu).1
    have huniq := hlhs.unique (hrhs.congr_of_eventuallyEq hev)
    rw [hlam_Fc, hY_Fc, hΘ_Fc] at huniq
    simp only [Φtilde, mkProfile_one, linearOpL_one, mkProfile_two, hderiv2_Y_hom u,
      anisoG2_apply, Y_hom, c_shift]
    set μc : ℝ := anisoMu kt2 (1 - Fc / kt1) Fc
    have h1 : (((1 / kt1 : ℝ) : ℂ)) = 1 / (kt1 : ℂ) := by push_cast; rfl
    have h2 : (((1 - kt2 / kt1 : ℝ) : ℂ)) = 1 - (kt2 : ℂ) / (kt1 : ℂ) := by push_cast; rfl
    rw [h2] at huniq
    rw [h1, h2]
    field_simp [hkt1_c] at huniq ⊢
    linear_combination -huniq
  have hcomp2 : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      Complex.I * (ωc : ℂ) * Φtilde u 2 -
          linearOpL kt1 kt2 1 gt3 (1 - Fc / kt1) Fc Φtilde u 2 =
        (gt3 : ℂ)⁻¹ * anisoG4 kt1 kt2 (1 - Fc / kt1) Fc Y Θ u - dlam * Θ u := by
    intro u hu
    have hev : (fun F ↦ (gt3 : ℂ)⁻¹ * (iteratedDeriv 2 (Θ_fam F) u +
          (anisoMu kt2 (1 - F / kt1) F : ℂ) *
            (deriv (Y_fam F) u - ((1 - F / kt1 : ℝ) : ℂ) * Θ_fam F u))) =ᶠ[nhds Fc]
        fun F ↦ lam F * Θ_fam F u :=
      hode_near.mono fun F hF ↦ by
        simpa only [linearOpL_two, mkProfile_one, mkProfile_two] using hF u hu 2
    have hshear := (hderiv1 u hu).1.sub (hnu_deriv.mul (hderiv0 u hu).2)
    have hlhs := ((hderiv2 u hu).2.add (hmu_deriv.mul hshear)).const_mul (gt3 : ℂ)⁻¹
    have hrhs := hlam_deriv.mul (hderiv0 u hu).2
    have huniq := hlhs.unique (hrhs.congr_of_eventuallyEq hev)
    simp only [Pi.sub_apply, Pi.mul_apply] at huniq
    rw [hlam_Fc, hY_Fc, hΘ_Fc] at huniq
    simp only [Φtilde, mkProfile_one, mkProfile_two, linearOpL_two, hderiv_Y_hom u,
      anisoG4_apply, anisoH2_apply, c_shift]
    set νc : ℝ := 1 - Fc / kt1
    set μc : ℝ := anisoMu kt2 νc Fc
    have h1 : (((1 / kt1 : ℝ) : ℂ)) = 1 / (kt1 : ℂ) := by push_cast; rfl
    have h2 : (((1 - kt2 / kt1 : ℝ) : ℂ)) = 1 - (kt2 : ℂ) / (kt1 : ℂ) := by push_cast; rfl
    have h3 : (((μc / kt1 : ℝ) : ℂ)) = (μc : ℂ) / (kt1 : ℂ) := by push_cast; rfl
    rw [h1, h2] at huniq
    rw [h1, h2, h3]
    field_simp [hkt1_c, hgt3_c] at huniq ⊢
    linear_combination -huniq
  have hfred := fredholm_orthogonality_core one_ne_zero hgt3 hadj1 hΦtilde_c2 hbc_Φtilde
  have ⟨hY_c2, hΘ_c2, _, _⟩ := (IsPrimalEigenmode_def ..).mp hm
  have ⟨hΨY_c2, hΨΘ_c2, _, _⟩ := (IsAdjointEigenmode_def ..).mp hadj
  have hY_cont : Continuous Y := hY_c2.continuous
  have hΘ_cont : Continuous Θ := hΘ_c2.continuous
  have hdY_cont : Continuous (deriv Y) := by
    simpa [iteratedDeriv_one] using hY_c2.continuous_iteratedDeriv 1 (by norm_num)
  have hdΘ_cont : Continuous (deriv Θ) := by
    simpa [iteratedDeriv_one] using hΘ_c2.continuous_iteratedDeriv 1 (by norm_num)
  have hΨY_cont : Continuous ΨY := hΨY_c2.continuous
  have hΨΘ_cont : Continuous ΨΘ := hΨΘ_c2.continuous
  have hi_num : IntervalIntegrable
      (fun u ↦ star (ΨY u) * anisoG2 kt1 kt2 ωc Θ u +
        star (ΨΘ u) * anisoG4 kt1 kt2 (1 - Fc / kt1) Fc Y Θ u) MeasureTheory.volume 0 1 := by
    have hc_g2 : Continuous (anisoG2 kt1 kt2 ωc Θ) :=
      (continuous_const.mul Complex.continuous_ofReal).sub (continuous_const.mul hdΘ_cont)
    have hc_g4 : Continuous (anisoG4 kt1 kt2 (1 - Fc / kt1) Fc Y Θ) :=
      (continuous_const.mul (hΘ_cont.sub continuous_const)).add
        (continuous_const.mul (hdY_cont.sub (continuous_const.mul hΘ_cont)))
    exact ((hΨY_cont.star.mul hc_g2).add (hΨΘ_cont.star.mul hc_g4)).intervalIntegrable 0 1
  have hi_den : IntervalIntegrable
      (fun u ↦ (1 : ℂ) * star (ΨY u) * Y u + (gt3 : ℂ) * star (ΨΘ u) * Θ u)
      MeasureTheory.volume 0 1 :=
    (((continuous_const.mul hΨY_cont.star).mul hY_cont).add
      ((continuous_const.mul hΨΘ_cont.star).mul hΘ_cont)).intervalIntegrable 0 1
  have hcongr : gammaInner 1 gt3 (mkProfile 0 ΨY ΨΘ)
        (fun u i ↦ Complex.I * (ωc : ℂ) * Φtilde u i -
          linearOpL kt1 kt2 1 gt3 (1 - Fc / kt1) Fc Φtilde u i) =
      (∫ u in (0 : ℝ)..1,
        (star (ΨY u) * anisoG2 kt1 kt2 ωc Θ u +
          star (ΨΘ u) * anisoG4 kt1 kt2 (1 - Fc / kt1) Fc Y Θ u)) -
        dlam * adjointNorm 1 gt3 ΨY ΨΘ Y Θ := by
    rw [gammaInner_def, adjointNorm_def]
    have hpt : ∫ u in (0 : ℝ)..1, gammaInnerIntegrand 1 gt3 (mkProfile 0 ΨY ΨΘ)
          (fun u i ↦ Complex.I * (ωc : ℂ) * Φtilde u i -
            linearOpL kt1 kt2 1 gt3 (1 - Fc / kt1) Fc Φtilde u i) u =
        ∫ u in (0 : ℝ)..1,
          ((star (ΨY u) * anisoG2 kt1 kt2 ωc Θ u +
            star (ΨΘ u) * anisoG4 kt1 kt2 (1 - Fc / kt1) Fc Y Θ u) -
            dlam * ((1 : ℂ) * star (ΨY u) * Y u + (gt3 : ℂ) * star (ΨΘ u) * Θ u)) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      rw [gammaInnerIntegrand_def]
      simp only [mkProfile_zero, mkProfile_one, mkProfile_two, Pi.zero_apply, star_zero,
        zero_mul, zero_add]
      rw [hcomp1 u hu, hcomp2 u hu]
      field_simp [hgt3_c]
      ring
    rw [hpt, intervalIntegral.integral_sub hi_num (hi_den.const_mul dlam),
      intervalIntegral.integral_const_mul]
    simp only [Complex.ofReal_one]
  rw [hcongr] at hfred
  have hdlam_eq : dlam = landauBeta kt1 kt2 gt3 ωc (1 - Fc / kt1) Fc ΨY ΨΘ Y Θ := by
    rw [landauBeta_def]
    set N := adjointNorm 1 gt3 ΨY ΨΘ Y Θ
    set I2 := ∫ u in (0 : ℝ)..1,
      (star (ΨY u) * anisoG2 kt1 kt2 ωc Θ u +
        star (ΨΘ u) * anisoG4 kt1 kt2 (1 - Fc / kt1) Fc Y Θ u)
    have hmul : dlam * N = I2 := by linear_combination -hfred
    calc dlam = (dlam * N) * N⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hN_ne, mul_one]
      _ = N⁻¹ * I2 := by rw [hmul, mul_comm]
  exact ⟨hdlam_eq, hdlam_eq ▸ hlam_deriv⟩

end Papers.arxiv_2605_14702
