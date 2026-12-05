module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "A necessary condition for
   cylindrical curves in terms of curvature and torsion", arXiv:2605.13022v1,
   https://arxiv.org/abs/2605.13022v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13022.Defs
public import Papers.arxiv_2605_13022.Examples

import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Counterexamples and Repairs for Viviani's Curve

This module formalizes compiling genuine-carrier counterexamples and sharp repairs for the two
source discrepancies in Section 4.2 of Rafael López's `arXiv:2605.13022`
(`cylindrical-curve-revised.tex:592, 594`), using `vivianiCurve 1` at `t = Real.pi / 2` under
standard Lean axioms:

1. `cylindrical-curve-revised.tex:592`: the printed formula for $\kappa'(s)$ has $(7 + \cos t)$
   and an extra factor of $2$ in the denominator, whereas the true arc-length derivative of
   curvature on `vivianiCurve ρ` is `vivianiKappaArcDeriv ρ t` (with $(5 + \cos t)$ and no $2$
   in the denominator). At $\rho = 1, t = \pi/2$, the true value is
   $5\sqrt{2} / (9\sqrt{13})$ while the printed formula gives $7\sqrt{2} / (18\sqrt{13})$.
2. `cylindrical-curve-revised.tex:594`: the printed squared sphere radius $r^2 = 2\rho$ omits the
   square on $\rho$ and factor $2^2 = 4$ (matching $r = 2\rho$ in line 566); the true squared
   sphere radius and spherical invariant `sphericalInvariant` equal $4\rho^2$, so at $\rho = 1$
   we have $4 \neq 2$.

## Main declarations

- `Papers.«arxiv-2605.13022».printedVivianiKappaArcDeriv`: the literal printed Section 4.2 formula
  for $\kappa'(s)$ on Viviani's curve.
- `Papers.«arxiv-2605.13022».viviani_kappaArcDeriv_repair`: exact arc-length derivative formula
  `deriv (frenetCurvature (vivianiCurve ρ)) t / ‖deriv (vivianiCurve ρ) t‖ =
  vivianiKappaArcDeriv ρ t`.
- `Papers.«arxiv-2605.13022».viviani_kappaArcDeriv_counterexample`: verified counterexample on
  `vivianiCurve 1` at `t = Real.pi / 2` satisfying all standing assumptions.
- `Papers.«arxiv-2605.13022».viviani_sphereRadiusSq_repair`: exact spherical invariant and
  squared radius $4\rho^2$ on `vivianiCurve ρ`.
- `Papers.«arxiv-2605.13022».viviani_sphereRadiusSq_counterexample`: verified counterexample on
  `vivianiCurve 1` at `t = Real.pi / 2` (and general $\rho > 0$ with $\rho \neq 1/2$).

## Source correspondence

- `cylindrical-curve-revised.tex:592`: `printedVivianiKappaArcDeriv`,
  `viviani_kappaArcDeriv_repair`, `viviani_kappaArcDeriv_counterexample`.
- `cylindrical-curve-revised.tex:594`: `viviani_sphereRadiusSq_repair`,
  `viviani_sphereRadiusSq_counterexample`.
-/

public section

open InnerProductGeometry Set
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2605_13022

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The formula printed in the source for the arc-length derivative $\kappa'(s)$ of Viviani's
curve: $\frac{3\sqrt{2}\sin t (7 + \cos t)}{2\rho^2 (3 + \cos t)^3 \sqrt{13 + 3\cos t}}$. -/
noncomputable def printedVivianiKappaArcDeriv (ρ t : ℝ) : ℝ :=
  3 * √2 * Real.sin t * (7 + Real.cos t) /
    (2 * ρ ^ 2 * (3 + Real.cos t) ^ 3 * √(13 + 3 * Real.cos t))

/-- Definitional unfolding of `printedVivianiKappaArcDeriv`. -/
lemma printedVivianiKappaArcDeriv_def (ρ t : ℝ) :
    printedVivianiKappaArcDeriv ρ t =
      3 * √2 * Real.sin t * (7 + Real.cos t) /
        (2 * ρ ^ 2 * (3 + Real.cos t) ^ 3 * √(13 + 3 * Real.cos t)) := by
  rfl

/-- Sharp repair for the arc-length derivative of curvature on `vivianiCurve ρ`: for every
$\rho > 0$ and $t \in \mathbb{R}$,
$\kappa'(s) = \dot{\kappa}(t) / \|\dot{\mathbf{r}}(t)\| = \mathrm{vivianiKappaArcDeriv}(\rho, t)$
with $(5 + \cos t)$ in the numerator and no factor of $2$ in the denominator. -/
theorem viviani_kappaArcDeriv_repair {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    deriv (frenetCurvature (vivianiCurve ρ)) t / ‖deriv (vivianiCurve ρ) t‖ =
      vivianiKappaArcDeriv ρ t := by
  have hκ_fn : frenetCurvature (vivianiCurve ρ) = vivianiKappa ρ :=
    funext (frenetCurvature_vivianiCurve hρ)
  rw [hκ_fn, norm_deriv_vivianiCurve hρ, deriv_vivianiKappa_div_speed hρ t]

private lemma vivianiCurve_one_standing_at_pi_div_two :
    (∀ u : ℝ, vivianiCurve 1 u ∈
        circularCylinderAt (WithLp.toLp 2 ![1, 0, 0]) (WithLp.toLp 2 ![0, 0, 1]) 1) ∧
      ContDiff ℝ 4 (vivianiCurve 1) ∧
      0 < ‖deriv (vivianiCurve 1) (Real.pi / 2)‖ ∧
      0 < frenetCurvature (vivianiCurve 1) (Real.pi / 2) ∧
      frenetTorsion (vivianiCurve 1) (Real.pi / 2) ≠ 0 := by
  refine ⟨fun u ↦ vivianiCurve_mem_circularCylinderAt 1 u, contDiff_vivianiCurve 1, ?_, ?_, ?_⟩
  · rw [norm_deriv_vivianiCurve one_pos]
    exact vivianiSpeed_pos one_pos (Real.pi / 2)
  · rw [frenetCurvature_vivianiCurve one_pos]
    exact vivianiKappa_pos one_pos (Real.pi / 2)
  · rw [frenetTorsion_vivianiCurve one_pos, vivianiTau_def]
    have hcos_pos : 0 < Real.cos (Real.pi / 2 / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h13 : 0 < 13 + 3 * Real.cos (Real.pi / 2) := by
      rw [Real.cos_pi_div_two]; norm_num
    positivity

/-- Disproof of the printed formula for $\kappa'(s)$ on `vivianiCurve 1` at $t = \pi/2$ under all
standing regularity, cylinder-containment, and biregularity hypotheses: the true arc-length
derivative of curvature is $5\sqrt{2} / (9\sqrt{13})$, whereas the printed expression evaluates
to $7\sqrt{2} / (18\sqrt{13})$. -/
theorem viviani_kappaArcDeriv_counterexample :
    (∀ u : ℝ, vivianiCurve 1 u ∈
        circularCylinderAt (WithLp.toLp 2 ![1, 0, 0]) (WithLp.toLp 2 ![0, 0, 1]) 1) ∧
      ContDiff ℝ 4 (vivianiCurve 1) ∧
      0 < ‖deriv (vivianiCurve 1) (Real.pi / 2)‖ ∧
      0 < frenetCurvature (vivianiCurve 1) (Real.pi / 2) ∧
      frenetTorsion (vivianiCurve 1) (Real.pi / 2) ≠ 0 ∧
      deriv (frenetCurvature (vivianiCurve 1)) (Real.pi / 2) /
          ‖deriv (vivianiCurve 1) (Real.pi / 2)‖ ≠
        printedVivianiKappaArcDeriv 1 (Real.pi / 2) := by
  obtain ⟨hcyl, hcd, hsp, hκ, hτ⟩ := vivianiCurve_one_standing_at_pi_div_two
  refine ⟨hcyl, hcd, hsp, hκ, hτ, ?_⟩
  rw [viviani_kappaArcDeriv_repair one_pos (Real.pi / 2), vivianiKappaArcDeriv_def,
    printedVivianiKappaArcDeriv_def, Real.sin_pi_div_two, Real.cos_pi_div_two]
  have hsq2 : (√2 : ℝ) ≠ 0 := by positivity
  have hsq13 : (√(13 + 3 * 0) : ℝ) ≠ 0 := by positivity
  intro heq
  have hcross := congrArg (· * (54 * √(13 + 3 * 0) / √2)) heq
  field_simp [hsq2, hsq13] at hcross
  linarith

/-- Sharp repair for the spherical invariant and squared sphere radius of `vivianiCurve ρ`: for
every $\rho > 0$ and every $t$ with $\cos(t/2) \neq 0$,
$\|\mathbf{r}(t)\|^2 = \frac{1}{\kappa^2} + \left(\frac{\kappa'}{\kappa^2\tau}\right)^2 = 4\rho^2$.
-/
theorem viviani_sphereRadiusSq_repair {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ}
    (hcos : Real.cos (t / 2) ≠ 0) :
    ‖vivianiCurve ρ t‖ ^ 2 = 4 * ρ ^ 2 ∧
      sphericalInvariant (frenetCurvature (vivianiCurve ρ) t)
          (deriv (frenetCurvature (vivianiCurve ρ)) t / ‖deriv (vivianiCurve ρ) t‖)
          (frenetTorsion (vivianiCurve ρ) t) =
        4 * ρ ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [norm_vivianiCurve_eq hρ.le t]; ring
  · rw [frenetCurvature_vivianiCurve hρ, viviani_kappaArcDeriv_repair hρ,
      frenetTorsion_vivianiCurve hρ, viviani_sphericalInvariant_eq hρ hcos]

/-- Disproof of the printed squared sphere radius $r^2 = 2\rho$ on `vivianiCurve`: for every
$\rho > 0$ with $\rho \neq 1/2$ and at $t = \pi/2$ (specifically at $\rho = 1$), the genuine
curve satisfies all standing assumptions, has squared radius and spherical invariant equal to
$4\rho^2$ ($4$ at $\rho = 1$), and violates $4\rho^2 = 2\rho$ ($4 \neq 2$). -/
theorem viviani_sphereRadiusSq_counterexample :
    (∀ u : ℝ, vivianiCurve 1 u ∈
        circularCylinderAt (WithLp.toLp 2 ![1, 0, 0]) (WithLp.toLp 2 ![0, 0, 1]) 1) ∧
      ContDiff ℝ 4 (vivianiCurve 1) ∧
      0 < ‖deriv (vivianiCurve 1) (Real.pi / 2)‖ ∧
      0 < frenetCurvature (vivianiCurve 1) (Real.pi / 2) ∧
      frenetTorsion (vivianiCurve 1) (Real.pi / 2) ≠ 0 ∧
      ‖vivianiCurve 1 (Real.pi / 2)‖ ^ 2 = 4 ∧
      sphericalInvariant (frenetCurvature (vivianiCurve 1) (Real.pi / 2))
          (deriv (frenetCurvature (vivianiCurve 1)) (Real.pi / 2) /
            ‖deriv (vivianiCurve 1) (Real.pi / 2)‖)
          (frenetTorsion (vivianiCurve 1) (Real.pi / 2)) = 4 ∧
      ∀ {ρ : ℝ}, 0 < ρ → ρ ≠ 1 / 2 →
        ‖vivianiCurve ρ (Real.pi / 2)‖ ^ 2 ≠ 2 * ρ := by
  obtain ⟨hcyl, hcd, hsp, hκ, hτ⟩ := vivianiCurve_one_standing_at_pi_div_two
  have hcos : Real.cos (Real.pi / 2 / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
  obtain ⟨hnorm1, hsph1⟩ := viviani_sphereRadiusSq_repair one_pos hcos
  refine ⟨hcyl, hcd, hsp, hκ, hτ, by simpa using hnorm1, by simpa using hsph1, ?_⟩
  intro ρ hρ hne heq
  rw [norm_vivianiCurve_eq hρ.le] at heq
  have hfac : 2 * ρ * (2 * ρ - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · linarith
  · exact hne (by linarith)

end Papers.arxiv_2605_13022
