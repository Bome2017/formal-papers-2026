module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beldjilali Gherici, Bayour Benaoumeur,
   Bouzir Habib, "Torse-forming vector field with certain deformations", arXiv:2602.00112 (v1),
   https://arxiv.org/abs/2602.00112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00112.DIsometricDeformation

import PaperLib.Geometry.TorseForming.DiagonalMetric

/-!
# $\omega$-Conformal ($\mathcal{D}$-Conformal) Deformation of Torse-Forming Vector Fields

This module formalizes Section 2.3 of Beldjilali Gherici, Bayour Benaoumeur, and Bouzir Habib,
*Torse-forming vector field with certain deformations* (`arXiv:2602.00112v1`), under standard Lean
axioms. Given a smooth torse-forming vector field `V` on a finite-dimensional Riemannian manifold
`(M, g)` with dual one-form `ω = g.flat V` satisfying `ω_x(V_x) = e^{2 ρ(x)}`, and a smooth
conformal factor `σ : M → ℝ`, the $\omega$-conformal ($\mathcal{D}$-conformal) deformation
`ĝ = e^{2σ}(g + ω ⊗ ω) = (g.addFlatSq V hV).expRescale σ hσ` combines the $\mathcal{D}$-isometric
deformation `ḡ = g + ω ⊗ ω` with a conformal rescaling by `e^{2σ}`.

We derive the Levi-Civita connection `∇̂` of `ĝ` (Proposition 2.6 / `\label{NablaHat}`), specialize
`∇̂_X V` along `V` (`\label{NablaHat2}`, and repaired `\label{430}`), and establish
Theorem 2.7 for general and proper torse-forming fields (including recurrent,
concircular, and parallel specializations). Concrete three-dimensional counterexamples and
non-vacuity witnesses on `EuclideanSpace ℝ (Fin 3)` are provided in
`Papers.arxiv_2602_00112.OmegaConformalCounterexamples`.

## Main declarations

- `Papers.arxiv_2602_00112.omegaConformalMetric`, `omegaConformalMetric_def`,
  `omegaConformalMetric_inner`: the $\omega$-conformal metric `ĝ = e^{2σ}(g + ω ⊗ ω)`.
- `Papers.arxiv_2602_00112.mgradient_addFlatSq_of_flat_self_eq_exp`: Eq. `\label{Eq310}`
  expressing `grad_{ḡ} σ = grad_g σ - (V(σ) / (1 + e^{2ρ})) V`.
- `Papers.arxiv_2602_00112.leviCivitaConnection_omegaConformalMetric_apply`: Proposition 2.6
  formula for `∇̂_u Y(x)`.
- `Papers.arxiv_2602_00112.leviCivitaConnection_omegaConformalMetric_self_with_form`,
  `Papers.arxiv_2602_00112.leviCivitaConnection_omegaConformalMetric_self`,
  `Papers.arxiv_2602_00112.leviCivitaConnection_omegaConformalMetric_self_of_grad_eq`:
  specializations `\label{NablaHat2}`, and repaired `\label{430}` for `∇̂_u V(x)`.
- `Papers.arxiv_2602_00112.isTorseFormingWith_omegaConformalMetric_of_grad_eq`,
  `Papers.arxiv_2602_00112.isTorseForming_omegaConformalMetric_of_proper_of_grad_eq`: Theorem 2.7,
  Part 1 (`\label{Eq450}`: `V` is torse-forming on `(M, ĝ)`).
- `Papers.arxiv_2602_00112.isRecurrentWith_omegaConformalMetric_of_grad_eq`,
  `Papers.arxiv_2602_00112.isRecurrent_omegaConformalMetric_of_grad_eq`,
  `Papers.arxiv_2602_00112.isRecurrentWith_omegaConformalMetric_of_proper_of_grad_eq`,
  `Papers.arxiv_2602_00112.isRecurrent_omegaConformalMetric_of_proper_of_grad_eq`: Theorem 2.7 (i)
  (`V` is recurrent with generating form `dρ` on `(M, ĝ)` when `f = (e^{2ρ} / (1 + e^{2ρ})) V(ρ)`).
- `Papers.arxiv_2602_00112.isConcircularWith_omegaConformalMetric_of_grad_eq`,
  `Papers.arxiv_2602_00112.isConcircularWith_omegaConformalMetric_of_proper_of_grad_eq`,
  `Papers.arxiv_2602_00112.isConcircular_omegaConformalMetric_of_proper_of_grad_eq`:
  Theorem 2.7 (ii) (`V` is concircular with factor `V(ρ)` on `(M, ĝ)`).
- `Papers.arxiv_2602_00112.isParallelVectorField_omegaConformalMetric_of_grad_eq`,
  `isTorseFormingWith_omegaConformalMetric_of_grad_eq_of_mvfderiv_self_eq_zero`,
  `generatingForm_eq_zero_of_mvfderiv_eq_of_mvfderiv_self_eq_zero`,
  `Papers.arxiv_2602_00112.not_isProperTorseFormingWith_of_mvfderiv_eq_of_mvfderiv_self_eq_zero`:
  parallel and `V(ρ) = 0` specializations of Theorem 2.7.

## Formalization notes

- In Eq. `\label{430}` and Theorem 2.7 (i) of `arXiv:2602.00112v1`, the conformal scalar `f̂` of `V`
  with respect to `ĝ` is written as `f - e^{2ρ}/(1 + e^{2ρ})`, omitting `V(ρ)` from
  `V(σ) = -(e^{2ρ}/(1 + e^{2ρ})) V(ρ)` in Eq. `\label{Eq420}`. With the exact scalar
  `f - (e^{2ρ}/(1 + e^{2ρ})) V(ρ)`, `f = (e^{2ρ}/(1 + e^{2ρ})) V(ρ)` simplifies the generating form
  identically to `dρ` (and for proper torse-forming fields `f ≠ 0` automatically gives `dρ ≠ 0`);
  the literal omitted-`V(ρ)` formulas are refuted in `OmegaConformalCounterexamples`.
- In Theorem 2.7's final remark ("In addition, if `V(ρ) = 0` then `V` is parallel on `(M, ĝ)`"),
  Part (ii) together with `V(ρ) = 0` forces both `θ = 0` and `f = 0` (excluding proper
  torse-forming fields on any manifold), while without Part (ii) `V` remains torse-forming and
  need not be parallel.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00112

open Bundle ContMDiffRiemannianMetric Manifold VectorField
open scoped Bundle ContDiff Manifold Topology

section MetricDefinition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- The $\omega$-conformal ($\mathcal{D}$-conformal) deformation
$\hat{g} = e^{2\sigma}(g + \omega \otimes \omega)$ of `g` along `V` with conformal factor
$\sigma \in C^\infty(M)$. -/
def omegaConformalMetric
    (V : Π x : M, TangentSpace I x) (hV : CMDiff ∞ (T% V))
    (σ : M → ℝ) (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) :
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
  (g.addFlatSq V hV).expRescale σ hσ

/-- Unfolding identity for `omegaConformalMetric`. -/
theorem omegaConformalMetric_def
    (V : Π x : M, TangentSpace I x) (hV : CMDiff ∞ (T% V))
    (σ : M → ℝ) (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) :
    omegaConformalMetric g V hV σ hσ = (g.addFlatSq V hV).expRescale σ hσ := by rfl

/-- Fibrewise inner product of `omegaConformalMetric g V hV σ hσ`:
$\hat{g}_x(u, w) = e^{2\sigma(x)}(g_x(u, w) + \omega_x(u)\omega_x(w))$. -/
theorem omegaConformalMetric_inner
    (V : Π x : M, TangentSpace I x) (hV : CMDiff ∞ (T% V))
    (σ : M → ℝ) (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (x : M) (u w : TangentSpace I x) :
    (omegaConformalMetric g V hV σ hσ).inner x u w =
      Real.exp (2 * σ x) * (g.inner x u w + g.flat V x u * g.flat V x w) := by
  rw [omegaConformalMetric_def, expRescale_inner, addFlatSq_inner]

end MetricDefinition

section LeviCivitaOmegaConformal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

/-- **Equation `\label{Eq310}`.** Gradient of `σ` under the $\mathcal{D}$-isometric metric
$\bar{g} = g + \omega \otimes \omega$ when $\omega(V) = e^{2\rho}$:
$\mathrm{grad}_{\bar{g}} \sigma = \mathrm{grad}_g \sigma - \frac{V(\sigma)}{1 + e^{2\rho}} V$. -/
theorem mgradient_addFlatSq_of_flat_self_eq_exp
    {ρ : M → ℝ} {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (σ : M → ℝ) (x : M) :
    (g.addFlatSq V hV).mgradient σ x =
      g.mgradient σ x - (1 + Real.exp (2 * ρ x))⁻¹ • (mvfderiv I σ x (V x) • V x) := by
  have hinner : g.inner x (V x) (V x) = Real.exp (2 * ρ x) := by
    rw [← g.flat_apply]; exact hρ x
  have hflat : ∀ z : TangentSpace I x,
      g.flat V x z = (1 + Real.exp (2 * ρ x))⁻¹ * (g.addFlatSq V hV).inner x (V x) z := by
    intro z
    rw [g.flat_eq_inv_one_add_mul_addFlatSq_inner V hV x z, hinner]
  symm
  rw [(g.addFlatSq V hV).eq_mgradient_iff]
  intro z
  rw [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, map_smul, smul_apply, smul_eq_mul,
    addFlatSq_inner, flat_apply, g.inner_mgradient, g.inner_mgradient_right, hflat z]
  ring

/-- **Proposition 2.6.** Levi-Civita connection $\hat{\nabla}$ of the
$\omega$-conformal deformation $\hat{g} = e^{2\sigma}(g + \omega \otimes \omega)$ for a
torse-forming vector field `V` with `(f, θ)` satisfying $\omega(V) = e^{2\rho}$. -/
theorem leviCivitaConnection_omegaConformalMetric_apply
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    (omegaConformalMetric g V hV σ hσ).leviCivitaConnection Y x u =
      g.leviCivitaConnection Y x u + mvfderiv I σ x u • Y x + mvfderiv I σ x (Y x) • u -
        g.inner x u (Y x) • g.mgradient σ x -
        (g.flat V x u * g.flat V x (Y x)) • g.mgradient (σ + ρ) x +
        (1 + Real.exp (2 * ρ x))⁻¹ •
          (((f x + mvfderiv I σ x (V x)) * g.inner x u (Y x) +
              mvfderiv I ρ x u * g.flat V x (Y x) +
              g.flat V x u * mvfderiv I ρ x (Y x) +
              (mvfderiv I ρ x (V x) + mvfderiv I σ x (V x) - f x * Real.exp (-2 * ρ x)) *
                (g.flat V x u * g.flat V x (Y x))) • V x) := by
  have hρ_diff : MDiffAt ρ x :=
    ((g.contMDiff_of_flat_self_eq_exp_two_mul hV hρ) x).mdifferentiableAt (by simp)
  have hσ_diff : MDiffAt σ x := (hσ x).mdifferentiableAt (by simp)
  rw [omegaConformalMetric_def,
    (g.addFlatSq V hV).leviCivitaConnection_expRescale_apply σ hσ hY u,
    leviCivitaConnection_addFlatSq_apply g hV h hρ hY u,
    mgradient_addFlatSq_of_flat_self_eq_exp g hV hρ σ x,
    g.addFlatSq_inner, g.mgradient_add hσ_diff hρ_diff]
  simp only [add_smul, smul_add, smul_sub, smul_smul]
  module

/-- **Equation `\label{NablaHat2}`.** Specializing Proposition 2.6 to `Y = V` in terms of `θ`,
`grad_g σ`, and `grad_g ρ`. -/
theorem leviCivitaConnection_omegaConformalMetric_self_with_form
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (x : M) (u : TangentSpace I x) :
    (omegaConformalMetric g V hV σ hσ).leviCivitaConnection V x u =
      (f x + mvfderiv I σ x (V x)) • u + θ x u • V x + mvfderiv I σ x u • V x -
        ((1 + Real.exp (2 * ρ x)) * g.flat V x u) • g.mgradient σ x -
        (Real.exp (2 * ρ x) * g.flat V x u) • g.mgradient ρ x +
        (1 + Real.exp (2 * ρ x))⁻¹ •
          ((Real.exp (2 * ρ x) * mvfderiv I ρ x u +
              (1 + Real.exp (2 * ρ x)) * (mvfderiv I ρ x (V x) + mvfderiv I σ x (V x)) *
                g.flat V x u) • V x) := by
  have hρ_diff : MDiffAt ρ x :=
    ((g.contMDiff_of_flat_self_eq_exp_two_mul hV hρ) x).mdifferentiableAt (by simp)
  have hσ_diff : MDiffAt σ x := (hσ x).mdifferentiableAt (by simp)
  have hexp : Real.exp (-2 * ρ x) * Real.exp (2 * ρ x) = 1 := by
    rw [← Real.exp_add, show -2 * ρ x + 2 * ρ x = 0 by ring, Real.exp_zero]
  rw [leviCivitaConnection_omegaConformalMetric_apply g hV h hρ hσ (h.mdifferentiableAt x) u,
    h.leviCivitaConnection_eq x u, g.flat_apply_comm V x u, hρ x,
    g.mgradient_add hσ_diff hρ_diff]
  have hsc :
      (f x + mvfderiv I σ x (V x)) * g.flat V x u +
        mvfderiv I ρ x u * Real.exp (2 * ρ x) +
        g.flat V x u * mvfderiv I ρ x (V x) +
        (mvfderiv I ρ x (V x) + mvfderiv I σ x (V x) - f x * Real.exp (-2 * ρ x)) *
          (g.flat V x u * Real.exp (2 * ρ x)) =
      Real.exp (2 * ρ x) * mvfderiv I ρ x u +
        (1 + Real.exp (2 * ρ x)) * (mvfderiv I ρ x (V x) + mvfderiv I σ x (V x)) *
          g.flat V x u := by
    calc (f x + mvfderiv I σ x (V x)) * g.flat V x u +
          mvfderiv I ρ x u * Real.exp (2 * ρ x) +
          g.flat V x u * mvfderiv I ρ x (V x) +
          (mvfderiv I ρ x (V x) + mvfderiv I σ x (V x) - f x * Real.exp (-2 * ρ x)) *
            (g.flat V x u * Real.exp (2 * ρ x))
        = Real.exp (2 * ρ x) * mvfderiv I ρ x u +
            (1 + Real.exp (2 * ρ x)) * (mvfderiv I ρ x (V x) + mvfderiv I σ x (V x)) *
              g.flat V x u +
            f x * g.flat V x u * (1 - Real.exp (-2 * ρ x) * Real.exp (2 * ρ x)) := by ring
      _ = Real.exp (2 * ρ x) * mvfderiv I ρ x u +
            (1 + Real.exp (2 * ρ x)) * (mvfderiv I ρ x (V x) + mvfderiv I σ x (V x)) *
              g.flat V x u := by rw [hexp]; ring
  rw [hsc]
  simp only [add_smul, smul_add]
  module

/-- **Equation `\label{Eq400}`.** Specializing Proposition 2.6 to `Y = V`
and substituting $\theta = d\rho - f e^{-2\rho}\omega$ expresses $\hat{\nabla}_u V(x)$ in terms of
`u`, `V_x`, `grad_g σ`, and `grad_g ρ`. -/
theorem leviCivitaConnection_omegaConformalMetric_self
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (x : M) (u : TangentSpace I x) :
    (omegaConformalMetric g V hV σ hσ).leviCivitaConnection V x u =
      (f x + mvfderiv I σ x (V x)) • u +
        (mvfderiv I σ x u +
            (mvfderiv I ρ x (V x) + mvfderiv I σ x (V x) - f x * Real.exp (-2 * ρ x)) *
              g.flat V x u +
            ((1 + 2 * Real.exp (2 * ρ x)) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x u) •
          V x -
        ((1 + Real.exp (2 * ρ x)) * g.flat V x u) • g.mgradient σ x -
        (Real.exp (2 * ρ x) * g.flat V x u) • g.mgradient ρ x := by
  have hpos : 1 + Real.exp (2 * ρ x) ≠ 0 :=
    (add_pos zero_lt_one (Real.exp_pos (2 * ρ x))).ne'
  rw [leviCivitaConnection_omegaConformalMetric_self_with_form g hV h hρ hσ x u,
    g.generatingForm_apply_of_isTorseFormingWith h hρ x u, smul_smul]
  have hsc :
      (1 + Real.exp (2 * ρ x))⁻¹ *
        (Real.exp (2 * ρ x) * mvfderiv I ρ x u +
          (1 + Real.exp (2 * ρ x)) * (mvfderiv I ρ x (V x) + mvfderiv I σ x (V x)) *
            g.flat V x u) =
      (Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x u +
        (mvfderiv I ρ x (V x) + mvfderiv I σ x (V x)) * g.flat V x u := by
    calc (1 + Real.exp (2 * ρ x))⁻¹ *
          (Real.exp (2 * ρ x) * mvfderiv I ρ x u +
            (1 + Real.exp (2 * ρ x)) * (mvfderiv I ρ x (V x) + mvfderiv I σ x (V x)) *
              g.flat V x u)
        = (Real.exp (2 * ρ x) * (1 + Real.exp (2 * ρ x))⁻¹) * mvfderiv I ρ x u +
            ((1 + Real.exp (2 * ρ x))⁻¹ * (1 + Real.exp (2 * ρ x))) *
              ((mvfderiv I ρ x (V x) + mvfderiv I σ x (V x)) * g.flat V x u) := by ring
      _ = (Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x u +
            (mvfderiv I ρ x (V x) + mvfderiv I σ x (V x)) * g.flat V x u := by
          rw [← div_eq_mul_inv, inv_mul_cancel₀ hpos, one_mul]
  have hcoeff :
      (1 : ℝ) + Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x)) =
        (1 + 2 * Real.exp (2 * ρ x)) / (1 + Real.exp (2 * ρ x)) := by
    field_simp [hpos]
    ring
  rw [hsc, ← hcoeff]
  simp only [add_smul, sub_smul]
  module

end LeviCivitaOmegaConformal

section Theorem27

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))

private theorem mvfderiv_eq_neg_exp_div_mul_of_grad_eq
    {ρ σ : M → ℝ}
    (hgrad : ∀ x : M,
      g.mgradient σ x = -(Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) • g.mgradient ρ x)
    (x : M) (z : TangentSpace I x) :
    mvfderiv I σ x z = -(Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x z := by
  rw [← g.inner_mgradient σ x z, hgrad x, map_smul, smul_apply, smul_eq_mul, g.inner_mgradient]

/-- **Equation `\label{430}` (repaired with the `V(ρ)` factor).** Reduced formula for
$\hat{\nabla}_u V(x)$ under $\mathrm{grad}_g \sigma = -\frac{e^{2\rho}}{1 + e^{2\rho}}
\mathrm{grad}_g \rho$. -/
theorem leviCivitaConnection_omegaConformalMetric_self_of_grad_eq
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hgrad : ∀ x : M,
      g.mgradient σ x = -(Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) • g.mgradient ρ x)
    (x : M) (u : TangentSpace I x) :
    (omegaConformalMetric g V hV σ hσ).leviCivitaConnection V x u =
      (f x - (Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x (V x)) • u +
        (mvfderiv I ρ x u +
            ((mvfderiv I ρ x (V x) / (1 + Real.exp (2 * ρ x))) - f x * Real.exp (-2 * ρ x)) *
              g.flat V x u) • V x := by
  have hpos : 1 + Real.exp (2 * ρ x) ≠ 0 :=
    (add_pos zero_lt_one (Real.exp_pos (2 * ρ x))).ne'
  have hcancel : (1 + Real.exp (2 * ρ x)) * (1 + Real.exp (2 * ρ x))⁻¹ = 1 :=
    mul_inv_cancel₀ hpos
  rw [leviCivitaConnection_omegaConformalMetric_self g hV h hρ hσ x u,
    mvfderiv_eq_neg_exp_div_mul_of_grad_eq g hgrad x u,
    mvfderiv_eq_neg_exp_div_mul_of_grad_eq g hgrad x (V x), hgrad x]
  have hsc₁ :
      f x + -(Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x (V x) =
        f x - (Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x (V x) := by ring
  have hsc₂ :
      -(Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x u +
        (mvfderiv I ρ x (V x) +
            -(Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x (V x) -
            f x * Real.exp (-2 * ρ x)) * g.flat V x u +
        ((1 + 2 * Real.exp (2 * ρ x)) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x u =
      mvfderiv I ρ x u +
        ((mvfderiv I ρ x (V x) / (1 + Real.exp (2 * ρ x))) - f x * Real.exp (-2 * ρ x)) *
          g.flat V x u := by
    simp only [div_eq_mul_inv]
    calc -(Real.exp (2 * ρ x) * (1 + Real.exp (2 * ρ x))⁻¹) * mvfderiv I ρ x u +
          (mvfderiv I ρ x (V x) +
              -(Real.exp (2 * ρ x) * (1 + Real.exp (2 * ρ x))⁻¹) * mvfderiv I ρ x (V x) -
              f x * Real.exp (-2 * ρ x)) * g.flat V x u +
          ((1 + 2 * Real.exp (2 * ρ x)) * (1 + Real.exp (2 * ρ x))⁻¹) * mvfderiv I ρ x u
        = ((1 + Real.exp (2 * ρ x)) * (1 + Real.exp (2 * ρ x))⁻¹) * mvfderiv I ρ x u +
            ((1 - Real.exp (2 * ρ x) * (1 + Real.exp (2 * ρ x))⁻¹) * mvfderiv I ρ x (V x) -
              f x * Real.exp (-2 * ρ x)) * g.flat V x u := by ring
      _ = mvfderiv I ρ x u +
            ((((1 + Real.exp (2 * ρ x)) * (1 + Real.exp (2 * ρ x))⁻¹) -
                Real.exp (2 * ρ x) * (1 + Real.exp (2 * ρ x))⁻¹) * mvfderiv I ρ x (V x) -
              f x * Real.exp (-2 * ρ x)) * g.flat V x u := by rw [hcancel, one_mul]
      _ = mvfderiv I ρ x u +
            (mvfderiv I ρ x (V x) * (1 + Real.exp (2 * ρ x))⁻¹ - f x * Real.exp (-2 * ρ x)) *
              g.flat V x u := by ring
  have hgrad_cancel :
      ((1 + Real.exp (2 * ρ x)) * g.flat V x u) •
          (-(Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) • g.mgradient ρ x) +
        (Real.exp (2 * ρ x) * g.flat V x u) • g.mgradient ρ x = 0 := by
    rw [smul_smul, ← add_smul]
    have hzero :
        ((1 + Real.exp (2 * ρ x)) * g.flat V x u) *
            -(Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) +
          Real.exp (2 * ρ x) * g.flat V x u = 0 := by
      rw [div_eq_mul_inv]
      calc ((1 + Real.exp (2 * ρ x)) * g.flat V x u) *
            -(Real.exp (2 * ρ x) * (1 + Real.exp (2 * ρ x))⁻¹) +
          Real.exp (2 * ρ x) * g.flat V x u
          = -(((1 + Real.exp (2 * ρ x)) * (1 + Real.exp (2 * ρ x))⁻¹) *
              (Real.exp (2 * ρ x) * g.flat V x u)) +
            Real.exp (2 * ρ x) * g.flat V x u := by ring
        _ = 0 := by rw [hcancel]; ring
    rw [hzero, zero_smul]
  rw [hsc₁, hsc₂, sub_sub, hgrad_cancel, sub_zero]

/-- **Theorem 2.7, Part 1.** If `V` is torse-forming with `(f, θ)` on `(M, g)`,
$\omega(V) = e^{2\rho}$, and $\mathrm{grad}_g \sigma = -\frac{e^{2\rho}}{1 + e^{2\rho}}
\mathrm{grad}_g \rho$, then `V` is torse-forming on $(M, \hat{g})$ with conformal scalar
$\hat{f} = f - \frac{e^{2\rho}}{1 + e^{2\rho}} V(\rho)$ and generating one-form
$\hat{\theta} = d\rho + \bigl(\frac{V(\rho)}{1 + e^{2\rho}} - f e^{-2\rho}\bigr)\omega$. -/
theorem isTorseFormingWith_omegaConformalMetric_of_grad_eq
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hgrad : ∀ x : M,
      g.mgradient σ x = -(Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) • g.mgradient ρ x) :
    (omegaConformalMetric g V hV σ hσ).IsTorseFormingWith
      (fun x ↦ f x - (Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x (V x))
      (fun x ↦
        mvfderiv I ρ x +
          ((mvfderiv I ρ x (V x) / (1 + Real.exp (2 * ρ x))) - f x * Real.exp (-2 * ρ x)) •
            g.flat V x) V := by
  rw [isTorseFormingWith_iff]
  have hρ_smooth : ContMDiff I 𝓘(ℝ) ∞ ρ := g.contMDiff_of_flat_self_eq_exp_two_mul hV hρ
  have hexp_pos : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.exp (2 * ρ x)) :=
    Real.contDiff_exp.comp_contMDiff ((contMDiff_const (c := (2 : ℝ))).mul hρ_smooth)
  have hexp_neg : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.exp (-2 * ρ x)) :=
    Real.contDiff_exp.comp_contMDiff ((contMDiff_const (c := (-2 : ℝ))).mul hρ_smooth)
  have hinv : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ (1 + Real.exp (2 * ρ x))⁻¹) :=
    (contMDiff_const.add hexp_pos).inv₀
      fun x ↦ (add_pos zero_lt_one (Real.exp_pos (2 * ρ x))).ne'
  have hVρ_smooth : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ mvfderiv I ρ x (V x)) :=
    (g.contMDiff_inner hV (g.contMDiff_mgradient hρ_smooth)).congr
      fun x ↦ (g.inner_mgradient_right ρ x (V x)).symm
  have hratio : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) := by
    refine (hexp_pos.mul hinv).congr fun x ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [div_eq_mul_inv]
  have hf_hat : ContMDiff I 𝓘(ℝ) ∞
      (fun x ↦ f x - (Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x (V x)) :=
    h.contMDiff_scalar.sub (hratio.mul hVρ_smooth)
  have hc : ContMDiff I 𝓘(ℝ) ∞
      (fun x ↦ (mvfderiv I ρ x (V x) / (1 + Real.exp (2 * ρ x))) - f x * Real.exp (-2 * ρ x)) := by
    have hdiv : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ mvfderiv I ρ x (V x) / (1 + Real.exp (2 * ρ x))) := by
      refine (hVρ_smooth.mul hinv).congr fun x ↦ ?_
      dsimp only [Pi.mul_apply]
      rw [div_eq_mul_inv]
    exact hdiv.sub (h.contMDiff_scalar.mul hexp_neg)
  have hθ_hat : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x
        (mvfderiv I ρ x +
          ((mvfderiv I ρ x (V x) / (1 + Real.exp (2 * ρ x))) - f x * Real.exp (-2 * ρ x)) •
            g.flat V x)) := by
    refine (g.contMDiff_flat ((g.contMDiff_mgradient hρ_smooth).add_section
      (hc.smul_section hV))).congr fun x ↦ ?_
    congr 1
    ext u
    rw [add_apply, smul_apply, smul_eq_mul, flat_apply, flat_apply, Pi.add_apply, map_add,
      add_apply, g.inner_mgradient]
    congr 1
    change _ = g.inner x
      (((mvfderiv I ρ x (V x) / (1 + Real.exp (2 * ρ x))) - f x * Real.exp (-2 * ρ x)) • V x) u
    rw [map_smul, smul_apply, smul_eq_mul]
  refine ⟨hV, hf_hat, hθ_hat, fun x u ↦ ?_⟩
  rw [leviCivitaConnection_omegaConformalMetric_self_of_grad_eq g hV h hρ hσ hgrad x u,
    add_apply, smul_apply, smul_eq_mul]

/-- **Theorem 2.7, Part 1 (`IsProperTorseFormingWith` form).** If `V` is proper torse-forming
with `(f, θ)` on `(M, g)`, $\omega(V) = e^{2\rho}$, and
$\mathrm{grad}_g \sigma = -\frac{e^{2\rho}}{1 + e^{2\rho}} \mathrm{grad}_g \rho$, then `V` is
torse-forming on $(M, \hat{g})$. -/
theorem isTorseForming_omegaConformalMetric_of_proper_of_grad_eq
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (hp : g.IsProperTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hgrad : ∀ x : M,
      g.mgradient σ x = -(Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) • g.mgradient ρ x) :
    (omegaConformalMetric g V hV σ hσ).IsTorseForming V :=
  (isTorseFormingWith_omegaConformalMetric_of_grad_eq
    g hV hp.isTorseFormingWith hρ hσ hgrad).isTorseForming

/-- **Theorem 2.7, Part (i) (repaired).** Under the hypotheses of Part 1, if
$f = \frac{e^{2\rho}}{1 + e^{2\rho}} V(\rho)$ and $\hat{\theta} \neq 0$, then `V` is recurrent
with generating one-form $\hat{\theta}$ on $(M, \hat{g})$. -/
theorem isRecurrentWith_omegaConformalMetric_of_grad_eq
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hgrad : ∀ x : M,
      g.mgradient σ x = -(Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) • g.mgradient ρ x)
    (hf : ∀ x : M,
      f x = (Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x (V x))
    (hθ : (fun x ↦
      mvfderiv I ρ x +
        ((mvfderiv I ρ x (V x) / (1 + Real.exp (2 * ρ x))) - f x * Real.exp (-2 * ρ x)) •
          g.flat V x) ≠ 0) :
    (omegaConformalMetric g V hV σ hσ).IsRecurrentWith
      (fun x ↦
        mvfderiv I ρ x +
          ((mvfderiv I ρ x (V x) / (1 + Real.exp (2 * ρ x))) - f x * Real.exp (-2 * ρ x)) •
            g.flat V x) V := by
  rw [(omegaConformalMetric g V hV σ hσ).isRecurrentWith_def]
  have htf := isTorseFormingWith_omegaConformalMetric_of_grad_eq g hV h hρ hσ hgrad
  refine ⟨((omegaConformalMetric g V hV σ hσ).isTorseFormingWith_congr_scalar_form
    (fun x ↦ by simp [hf x]) (fun _ _ ↦ rfl)).mp htf, hθ⟩

/-- Existential form of Theorem 2.7, Part (i). -/
theorem isRecurrent_omegaConformalMetric_of_grad_eq
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hgrad : ∀ x : M,
      g.mgradient σ x = -(Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) • g.mgradient ρ x)
    (hf : ∀ x : M,
      f x = (Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x (V x))
    (hθ : (fun x ↦
      mvfderiv I ρ x +
        ((mvfderiv I ρ x (V x) / (1 + Real.exp (2 * ρ x))) - f x * Real.exp (-2 * ρ x)) •
          g.flat V x) ≠ 0) :
    (omegaConformalMetric g V hV σ hσ).IsRecurrent V := by
  rw [isRecurrent_iff]
  exact ⟨_, isRecurrentWith_omegaConformalMetric_of_grad_eq g hV h hρ hσ hgrad hf hθ⟩

/-- **Theorem 2.7, Part (i) (`IsProperTorseFormingWith` form).** When `V` is proper torse-forming
with `(f, θ)` on `(M, g)` and $f = \frac{e^{2\rho}}{1 + e^{2\rho}} V(\rho)$, the condition `f ≠ 0`
automatically implies $d\rho \neq 0$, so `V` is recurrent with generating one-form $d\rho$ on
$(M, \hat{g})$. -/
theorem isRecurrentWith_omegaConformalMetric_of_proper_of_grad_eq
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (hp : g.IsProperTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hgrad : ∀ x : M,
      g.mgradient σ x = -(Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) • g.mgradient ρ x)
    (hf : ∀ x : M,
      f x = (Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x (V x)) :
    (omegaConformalMetric g V hV σ hσ).IsRecurrentWith (mvfderiv I ρ) V := by
  have hdρ_ne : mvfderiv I ρ ≠ 0 := by
    intro hdρ0
    have hf0 : f = 0 := funext fun x ↦ by
      have hx : mvfderiv I ρ x = 0 := congrFun hdρ0 x
      simp [hf x, hx]
    exact hp.scalar_ne_zero hf0
  rw [(omegaConformalMetric g V hV σ hσ).isRecurrentWith_def]
  have htf := isTorseFormingWith_omegaConformalMetric_of_grad_eq
    g hV hp.isTorseFormingWith hρ hσ hgrad
  refine ⟨((omegaConformalMetric g V hV σ hσ).isTorseFormingWith_congr_scalar_form
    (fun x ↦ by simp [hf x]) (fun x u ↦ ?_)).mp htf, hdρ_ne⟩
  have hexp : Real.exp (2 * ρ x) * Real.exp (-2 * ρ x) = 1 := by
    rw [← Real.exp_add, show 2 * ρ x + -2 * ρ x = 0 by ring, Real.exp_zero]
  have hcoeff :
      mvfderiv I ρ x (V x) / (1 + Real.exp (2 * ρ x)) - f x * Real.exp (-2 * ρ x) = 0 := by
    rw [hf x, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc, mul_comm (mvfderiv I ρ x (V x)),
      ← mul_assoc, hexp, one_mul, sub_self]
  simp only [add_apply, smul_apply, smul_eq_mul, hcoeff, zero_mul, add_zero]

/-- Existential form of Theorem 2.7, Part (i) for a proper torse-forming vector field `V`. -/
theorem isRecurrent_omegaConformalMetric_of_proper_of_grad_eq
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (hp : g.IsProperTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hgrad : ∀ x : M,
      g.mgradient σ x = -(Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) • g.mgradient ρ x)
    (hf : ∀ x : M,
      f x = (Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x (V x)) :
    (omegaConformalMetric g V hV σ hσ).IsRecurrent V := by
  rw [isRecurrent_iff]
  exact ⟨mvfderiv I ρ,
    isRecurrentWith_omegaConformalMetric_of_proper_of_grad_eq g hV hp hρ hσ hgrad hf⟩

/-- **Theorem 2.7, Part (ii).** Under the hypotheses of Part 1, if
$d\rho = \bigl(f e^{-2\rho} - \frac{V(\rho)}{1 + e^{2\rho}}\bigr)\omega$, then `V` is concircular
with factor $V(\rho)$ on $(M, \hat{g})$. -/
theorem isConcircularWith_omegaConformalMetric_of_grad_eq
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hgrad : ∀ x : M,
      g.mgradient σ x = -(Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) • g.mgradient ρ x)
    (hdρ : ∀ x : M,
      mvfderiv I ρ x =
        (f x * Real.exp (-2 * ρ x) - (mvfderiv I ρ x (V x) / (1 + Real.exp (2 * ρ x)))) •
          g.flat V x) :
    (omegaConformalMetric g V hV σ hσ).IsConcircularWith (fun x ↦ mvfderiv I ρ x (V x)) V := by
  rw [(omegaConformalMetric g V hV σ hσ).isConcircularWith_def]
  have htf := isTorseFormingWith_omegaConformalMetric_of_grad_eq g hV h hρ hσ hgrad
  refine ((omegaConformalMetric g V hV σ hσ).isTorseFormingWith_congr_scalar_form
    (fun x ↦ ?_) (fun x u ↦ ?_)).mp htf
  · have hpos : 1 + Real.exp (2 * ρ x) ≠ 0 :=
      (add_pos zero_lt_one (Real.exp_pos (2 * ρ x))).ne'
    have hexp : Real.exp (-2 * ρ x) * Real.exp (2 * ρ x) = 1 := by
      rw [← Real.exp_add, show -2 * ρ x + 2 * ρ x = 0 by ring, Real.exp_zero]
    have hVρ : mvfderiv I ρ x (V x) =
        (f x * Real.exp (-2 * ρ x) - (mvfderiv I ρ x (V x) / (1 + Real.exp (2 * ρ x)))) *
          Real.exp (2 * ρ x) := by
      have h1 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (V x)) (hdρ x)
      simpa only [smul_apply, smul_eq_mul, hρ x] using h1
    calc f x - (Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) * mvfderiv I ρ x (V x)
        = (f x * Real.exp (-2 * ρ x) - (mvfderiv I ρ x (V x) / (1 + Real.exp (2 * ρ x)))) *
              Real.exp (2 * ρ x) +
            f x * (1 - Real.exp (-2 * ρ x) * Real.exp (2 * ρ x)) := by
          field_simp [hpos]
          ring
      _ = mvfderiv I ρ x (V x) := by rw [← hVρ, hexp]; ring
  · set c := (mvfderiv I ρ x (V x) / (1 + Real.exp (2 * ρ x))) - f x * Real.exp (-2 * ρ x)
    change (mvfderiv I ρ x + c • g.flat V x) u = 0
    rw [hdρ x]
    simp only [add_apply, smul_apply, smul_eq_mul, c]
    ring

/-- **Theorem 2.7, Part (ii) (`IsProperTorseFormingWith` form).** Under the hypotheses of Part 1
for a proper torse-forming field `V`, if
$d\rho = \bigl(f e^{-2\rho} - \frac{V(\rho)}{1 + e^{2\rho}}\bigr)\omega$, then `V` is concircular
with factor $V(\rho)$ on $(M, \hat{g})$. -/
theorem isConcircularWith_omegaConformalMetric_of_proper_of_grad_eq
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (hp : g.IsProperTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hgrad : ∀ x : M,
      g.mgradient σ x = -(Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) • g.mgradient ρ x)
    (hdρ : ∀ x : M,
      mvfderiv I ρ x =
        (f x * Real.exp (-2 * ρ x) - (mvfderiv I ρ x (V x) / (1 + Real.exp (2 * ρ x)))) •
          g.flat V x) :
    (omegaConformalMetric g V hV σ hσ).IsConcircularWith (fun x ↦ mvfderiv I ρ x (V x)) V :=
  isConcircularWith_omegaConformalMetric_of_grad_eq g hV hp.isTorseFormingWith hρ hσ hgrad hdρ

/-- Existential form of Theorem 2.7, Part (ii) for a proper torse-forming vector field `V`. -/
theorem isConcircular_omegaConformalMetric_of_proper_of_grad_eq
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (hp : g.IsProperTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hgrad : ∀ x : M,
      g.mgradient σ x = -(Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) • g.mgradient ρ x)
    (hdρ : ∀ x : M,
      mvfderiv I ρ x =
        (f x * Real.exp (-2 * ρ x) - (mvfderiv I ρ x (V x) / (1 + Real.exp (2 * ρ x)))) •
          g.flat V x) :
    (omegaConformalMetric g V hV σ hσ).IsConcircular V := by
  rw [(omegaConformalMetric g V hV σ hσ).isConcircular_iff]
  exact ⟨fun x ↦ mvfderiv I ρ x (V x),
    isConcircularWith_omegaConformalMetric_of_proper_of_grad_eq g hV hp hρ hσ hgrad hdρ⟩

/-- **Theorem 2.7, parallel specialization.** Under the hypotheses of Part (ii), if additionally
$V(\rho) = 0$, then `V` is parallel on $(M, \hat{g})$. -/
theorem isParallelVectorField_omegaConformalMetric_of_grad_eq
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hgrad : ∀ x : M,
      g.mgradient σ x = -(Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) • g.mgradient ρ x)
    (hdρ : ∀ x : M,
      mvfderiv I ρ x =
        (f x * Real.exp (-2 * ρ x) - (mvfderiv I ρ x (V x) / (1 + Real.exp (2 * ρ x)))) •
          g.flat V x)
    (hVρ : ∀ x : M, mvfderiv I ρ x (V x) = 0) :
    (omegaConformalMetric g V hV σ hσ).IsParallelVectorField V := by
  rw [(omegaConformalMetric g V hV σ hσ).isParallelVectorField_def]
  have hconc := isConcircularWith_omegaConformalMetric_of_grad_eq g hV h hρ hσ hgrad hdρ
  rw [(omegaConformalMetric g V hV σ hσ).isConcircularWith_def] at hconc
  refine ((omegaConformalMetric g V hV σ hσ).isTorseFormingWith_congr_scalar_form
    (fun x ↦ hVρ x) (fun _ _ ↦ rfl)).mp hconc

/-- Specialization of Theorem 2.7, Part 1 when $V(\rho) = 0$: `V` is torse-forming on
$(M, \hat{g})$ with `(f, fun x ↦ mvfderiv I ρ x + (-f x * Real.exp (-2 * ρ x)) • g.flat V x)`. -/
theorem isTorseFormingWith_omegaConformalMetric_of_grad_eq_of_mvfderiv_self_eq_zero
    {f ρ σ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hσ : ContMDiff I 𝓘(ℝ) ∞ σ)
    (hgrad : ∀ x : M,
      g.mgradient σ x = -(Real.exp (2 * ρ x) / (1 + Real.exp (2 * ρ x))) • g.mgradient ρ x)
    (hVρ : ∀ x : M, mvfderiv I ρ x (V x) = 0) :
    (omegaConformalMetric g V hV σ hσ).IsTorseFormingWith f
      (fun x ↦ mvfderiv I ρ x + (-f x * Real.exp (-2 * ρ x)) • g.flat V x) V := by
  have htf := isTorseFormingWith_omegaConformalMetric_of_grad_eq g hV h hρ hσ hgrad
  refine ((omegaConformalMetric g V hV σ hσ).isTorseFormingWith_congr_scalar_form
    (fun x ↦ by rw [hVρ x]; ring) (fun x u ↦ ?_)).mp htf
  rw [hVρ x]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- **Formalization note for Theorem 2.7.** In the parallel specialization where
$d\rho = \bigl(f e^{-2\rho} - \frac{V(\rho)}{1 + e^{2\rho}}\bigr)\omega$ and $V(\rho) = 0$,
evaluating both sides on `V` with $\omega(V) = e^{2\rho}$ forces $f = 0$ as well as $\theta = 0$
(so `V` is already parallel on `(M, g)`). -/
theorem generatingForm_eq_zero_of_mvfderiv_eq_of_mvfderiv_self_eq_zero
    {f ρ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x}
    (h : g.IsTorseFormingWith f θ V)
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hdρ : ∀ x : M,
      mvfderiv I ρ x =
        (f x * Real.exp (-2 * ρ x) - (mvfderiv I ρ x (V x) / (1 + Real.exp (2 * ρ x)))) •
          g.flat V x)
    (hVρ : ∀ x : M, mvfderiv I ρ x (V x) = 0) :
    θ = 0 := by
  ext x u
  rw [g.generatingForm_apply_of_isTorseFormingWith h hρ x u, hdρ x, hVρ x]
  simp

/-- **Formalization note for Theorem 2.7.** On any manifold `(M, g)`, assuming both
$d\rho = \bigl(f e^{-2\rho} - \frac{V(\rho)}{1 + e^{2\rho}}\bigr)\omega$ and $V(\rho) = 0$ forces
`θ = 0`, which rules out proper torse-forming fields (`g.IsProperTorseFormingWith f θ V`). -/
theorem not_isProperTorseFormingWith_of_mvfderiv_eq_of_mvfderiv_self_eq_zero
    {f ρ : M → ℝ} {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    {V : Π x : M, TangentSpace I x}
    (hρ : ∀ x : M, g.flat V x (V x) = Real.exp (2 * ρ x))
    (hdρ : ∀ x : M,
      mvfderiv I ρ x =
        (f x * Real.exp (-2 * ρ x) - (mvfderiv I ρ x (V x) / (1 + Real.exp (2 * ρ x)))) •
          g.flat V x)
    (hVρ : ∀ x : M, mvfderiv I ρ x (V x) = 0) :
    ¬ g.IsProperTorseFormingWith f θ V := by
  intro hp
  have : Nonempty M := by
    by_contra hempty
    exact hp.scalar_ne_zero (funext fun x ↦ False.elim (hempty ⟨x⟩))
  have hθ0 : θ = 0 :=
    generatingForm_eq_zero_of_mvfderiv_eq_of_mvfderiv_self_eq_zero
      g hp.isTorseFormingWith hρ hdρ hVρ
  rw [hθ0] at hp
  exact g.not_isProperTorseFormingWith_zero_form f V hp

end Theorem27

end Papers.arxiv_2602_00112
