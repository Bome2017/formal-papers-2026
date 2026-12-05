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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linearized Cosserat Rod Operator, Non-Hermiticity, and Adjoint Duality

This module formalizes the linearized overdamped Cosserat rod operator $\mathcal{L}$, its
diagonal friction tensor $\Gamma = \mathrm{diag}(\tilde{\gamma}_1, 1, \tilde{\gamma}_3)$, the
canonical $\Gamma$-weighted inner product on $[0, 1]$, the primal and adjoint boundary-value
problems, non-Hermiticity under follower-force loading, exact integration-by-parts adjoint
duality, Fredholm orthogonality, and the neutral planar beating oscillation at the Hopf threshold
from `arXiv:2605.14702v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_14702.RodProfile`, `Papers.arxiv_2605_14702.mkProfile`:
  3-component complex perturbation profile $(X, Y, \Theta) : \mathbb{R} \to \mathrm{Fin}\,3 \to
  \mathbb{C}$ along the rod arclength $u$.
* `Papers.arxiv_2605_14702.gammaApply`, `Papers.arxiv_2605_14702.gammaInvApply`:
  action of $\Gamma = \mathrm{diag}(\tilde{\gamma}_1, 1, \tilde{\gamma}_3)$ and $\Gamma^{-1}$.
* `Papers.arxiv_2605_14702.gammaInnerIntegrand`, `Papers.arxiv_2605_14702.gammaInner`,
  `Papers.arxiv_2605_14702.adjointNorm`: canonical $\Gamma$-weighted inner product
  $(\Psi, \Phi)_\Gamma = \int_0^1 \Psi^\dagger(u) \Gamma \Phi(u)\,\mathrm{d}u$, sesquilinearity,
  transverse specialization, and strict positive-definiteness on $C([0, 1])$.
* `Papers.arxiv_2605_14702.anisoMu`, `Papers.arxiv_2605_14702.linearOpM`,
  `Papers.arxiv_2605_14702.linearOpL`, `Papers.arxiv_2605_14702.linearOpLIso`,
  `Papers.arxiv_2605_14702.adjointOpL`: weighted stiffness operator $\mathcal{M}$, primal
  operator $\mathcal{L} = \Gamma^{-1}\mathcal{M}$ (anisotropic and isotropic specializations),
  and formal adjoint operator $\mathcal{L}^\dagger$.
* `Papers.arxiv_2605_14702.SatisfiesPrimalBC`, `Papers.arxiv_2605_14702.SatisfiesAdjointBC`,
  `Papers.arxiv_2605_14702.gammaInner_linearOpL_commutator`,
  `Papers.arxiv_2605_14702.linearOpL_hermitian_of_Fc_eq_zero`,
  `Papers.arxiv_2605_14702.linearOpL_not_hermitian_of_Fc_ne_zero`,
  `Papers.arxiv_2605_14702.gammaInner_linearOpL_adjoint_duality`: primal and adjoint boundary
  conditions, exact tip commutator, Hermiticity at $\tilde{\mathcal{F}}_c = 0$, smooth
  non-Hermiticity witnesses for $\tilde{\mathcal{F}}_c \neq 0$, and exact adjoint duality.
* `Papers.arxiv_2605_14702.IsPrimalEigenmode`,
  `Papers.arxiv_2605_14702.IsGlobalPrimalEigenmode`,
  `Papers.arxiv_2605_14702.IsAdjointEigenmode`,
  `Papers.arxiv_2605_14702.fredholm_orthogonality_core`,
  `Papers.arxiv_2605_14702.neutralBeatingY`, `Papers.arxiv_2605_14702.neutralBeatingTheta`,
  `Papers.arxiv_2605_14702.neutralBeatingProfile`: critical eigenmode predicates, Fredholm
  orthogonality, and real-valued neutral beating solutions of $\partial_t \xi = \mathcal{L}\xi$.

## Source correspondence

* Section III (`sec:hopfbifurcation`) of `manuscript.tex`: linearized system
  (`eq:linearization`), $\Gamma$-inner product (`eq:inner product`), neutral planar beating mode
  (`eq:neutral`), and tip trajectory (`eq:tiplinear`).
* Appendix B.1 (`sec:weaklynonlinear`): leading-order $\mathcal{O}(\epsilon)$ linear dynamics
  (`eq:dynamicslinear`, `eq:followerlinear`, `eq:solutionlinear`).
* Appendix B.4 (`sec:weaklynonlinear`): weighted linear dynamics (`eq:weighted_linear_dynamics`)
  and primal and adjoint eigenproblems (`eq:primal_eigenproblem`, `eq:adjoint_eigenproblem`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14702

/-! ### 1. 3-Component Complex Rod Profile Carrier and Friction Tensor `Γ` -/

/-- Complex 3-component perturbation profile $(X(u), Y(u), \Theta(u))$ along $u \in \mathbb{R}$. -/
abbrev RodProfile := ℝ → Fin 3 → ℂ

/-- Construct a `RodProfile` from its longitudinal, transverse, and angular components
$(X, Y, \Theta)$. -/
def mkProfile (X Y Θ : ℝ → ℂ) : RodProfile :=
  fun u i ↦ match i with | 0 => X u | 1 => Y u | 2 => Θ u

theorem mkProfile_def (X Y Θ : ℝ → ℂ) :
    mkProfile X Y Θ = fun u i ↦ match i with | 0 => X u | 1 => Y u | 2 => Θ u := by rfl

@[simp, grind =]
theorem mkProfile_zero (X Y Θ : ℝ → ℂ) (u : ℝ) : mkProfile X Y Θ u 0 = X u := by rfl

@[simp, grind =]
theorem mkProfile_one (X Y Θ : ℝ → ℂ) (u : ℝ) : mkProfile X Y Θ u 1 = Y u := by rfl

@[simp, grind =]
theorem mkProfile_two (X Y Θ : ℝ → ℂ) (u : ℝ) : mkProfile X Y Θ u 2 = Θ u := by rfl

@[simp, grind =]
theorem mkProfile_add (X₁ Y₁ Θ₁ X₂ Y₂ Θ₂ : ℝ → ℂ) :
    mkProfile (X₁ + X₂) (Y₁ + Y₂) (Θ₁ + Θ₂) = mkProfile X₁ Y₁ Θ₁ + mkProfile X₂ Y₂ Θ₂ := by
  ext u i; fin_cases i <;> rfl

@[simp, grind =]
theorem mkProfile_smul (c : ℂ) (X Y Θ : ℝ → ℂ) :
    mkProfile (c • X) (c • Y) (c • Θ) = c • mkProfile X Y Θ := by
  ext u i; fin_cases i <;> rfl

@[simp, grind =]
theorem mkProfile_zero_all : mkProfile 0 0 0 = (0 : RodProfile) := by
  ext u i; fin_cases i <;> rfl

/-- Pointwise action of the diagonal friction tensor
$\Gamma = \mathrm{diag}(\tilde{\gamma}_1, 1, \tilde{\gamma}_3)$. -/
def gammaApply (gt1 gt3 : ℝ) (Φ : RodProfile) : RodProfile :=
  mkProfile (fun u ↦ (gt1 : ℂ) * Φ u 0) (fun u ↦ Φ u 1) (fun u ↦ (gt3 : ℂ) * Φ u 2)

theorem gammaApply_def (gt1 gt3 : ℝ) (Φ : RodProfile) :
    gammaApply gt1 gt3 Φ =
      mkProfile (fun u ↦ (gt1 : ℂ) * Φ u 0) (fun u ↦ Φ u 1) (fun u ↦ (gt3 : ℂ) * Φ u 2) := by
  rfl

@[simp, grind =]
theorem gammaApply_zero (gt1 gt3 : ℝ) (Φ : RodProfile) (u : ℝ) :
    gammaApply gt1 gt3 Φ u 0 = (gt1 : ℂ) * Φ u 0 := by rfl

@[simp, grind =]
theorem gammaApply_one (gt1 gt3 : ℝ) (Φ : RodProfile) (u : ℝ) :
    gammaApply gt1 gt3 Φ u 1 = Φ u 1 := by rfl

@[simp, grind =]
theorem gammaApply_two (gt1 gt3 : ℝ) (Φ : RodProfile) (u : ℝ) :
    gammaApply gt1 gt3 Φ u 2 = (gt3 : ℂ) * Φ u 2 := by rfl

/-- Pointwise action of the inverse diagonal friction tensor
$\Gamma^{-1} = \mathrm{diag}(\tilde{\gamma}_1^{-1}, 1, \tilde{\gamma}_3^{-1})$. -/
noncomputable def gammaInvApply (gt1 gt3 : ℝ) (Φ : RodProfile) : RodProfile :=
  mkProfile (fun u ↦ (gt1 : ℂ)⁻¹ * Φ u 0) (fun u ↦ Φ u 1) (fun u ↦ (gt3 : ℂ)⁻¹ * Φ u 2)

theorem gammaInvApply_def (gt1 gt3 : ℝ) (Φ : RodProfile) :
    gammaInvApply gt1 gt3 Φ =
      mkProfile (fun u ↦ (gt1 : ℂ)⁻¹ * Φ u 0) (fun u ↦ Φ u 1) (fun u ↦ (gt3 : ℂ)⁻¹ * Φ u 2) := by
  rfl

@[simp, grind =]
theorem gammaInvApply_zero (gt1 gt3 : ℝ) (Φ : RodProfile) (u : ℝ) :
    gammaInvApply gt1 gt3 Φ u 0 = (gt1 : ℂ)⁻¹ * Φ u 0 := by rfl

@[simp, grind =]
theorem gammaInvApply_one (gt1 gt3 : ℝ) (Φ : RodProfile) (u : ℝ) :
    gammaInvApply gt1 gt3 Φ u 1 = Φ u 1 := by rfl

@[simp, grind =]
theorem gammaInvApply_two (gt1 gt3 : ℝ) (Φ : RodProfile) (u : ℝ) :
    gammaInvApply gt1 gt3 Φ u 2 = (gt3 : ℂ)⁻¹ * Φ u 2 := by rfl

/-- Left inverse cancellation $\Gamma^{-1}(\Gamma \Phi) = \Phi$ for nonzero drag ratios. -/
@[simp]
theorem gammaInvApply_gammaApply {gt1 gt3 : ℝ} (hgt1 : gt1 ≠ 0) (hgt3 : gt3 ≠ 0)
    (Φ : RodProfile) :
    gammaInvApply gt1 gt3 (gammaApply gt1 gt3 Φ) = Φ := by
  have h1 : (gt1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt1
  have h3 : (gt3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt3
  ext u i; fin_cases i <;> simp [h1, h3]

/-- Right inverse cancellation $\Gamma(\Gamma^{-1} \Phi) = \Phi$ for nonzero drag ratios. -/
@[simp]
theorem gammaApply_gammaInvApply {gt1 gt3 : ℝ} (hgt1 : gt1 ≠ 0) (hgt3 : gt3 ≠ 0)
    (Φ : RodProfile) :
    gammaApply gt1 gt3 (gammaInvApply gt1 gt3 Φ) = Φ := by
  have h1 : (gt1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt1
  have h3 : (gt3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt3
  ext u i; fin_cases i <;> simp [h1, h3]

/-! ### 2. Canonical `Γ`-Weighted Inner Product -/

/-- Pointwise integrand $\Psi^\dagger(u)\Gamma\Phi(u)$ of the $\Gamma$-weighted inner product. -/
noncomputable def gammaInnerIntegrand (gt1 gt3 : ℝ) (Ψ Φ : RodProfile) (u : ℝ) : ℂ :=
  star (Ψ u 0) * (gt1 : ℂ) * Φ u 0 + star (Ψ u 1) * Φ u 1 + star (Ψ u 2) * (gt3 : ℂ) * Φ u 2

theorem gammaInnerIntegrand_def (gt1 gt3 : ℝ) (Ψ Φ : RodProfile) (u : ℝ) :
    gammaInnerIntegrand gt1 gt3 Ψ Φ u =
      star (Ψ u 0) * (gt1 : ℂ) * Φ u 0 + star (Ψ u 1) * Φ u 1 +
        star (Ψ u 2) * (gt3 : ℂ) * Φ u 2 := by rfl

/-- Canonical $\Gamma$-weighted sesquilinear inner product
$(\Psi, \Phi)_\Gamma = \int_0^1 \Psi^\dagger(u)\Gamma\Phi(u)\,\mathrm{d}u$ on $[0, 1]$. -/
noncomputable def gammaInner (gt1 gt3 : ℝ) (Ψ Φ : RodProfile) : ℂ :=
  ∫ u in (0 : ℝ)..1, gammaInnerIntegrand gt1 gt3 Ψ Φ u

theorem gammaInner_def (gt1 gt3 : ℝ) (Ψ Φ : RodProfile) :
    gammaInner gt1 gt3 Ψ Φ = ∫ u in (0 : ℝ)..1, gammaInnerIntegrand gt1 gt3 Ψ Φ u := by rfl

/-- Integrand identity expressing $\Psi^\dagger \Gamma \Phi$ via `gammaApply`. -/
theorem gammaInnerIntegrand_eq_gammaApply (gt1 gt3 : ℝ) (Ψ Φ : RodProfile) (u : ℝ) :
    gammaInnerIntegrand gt1 gt3 Ψ Φ u =
      star (Ψ u 0) * gammaApply gt1 gt3 Φ u 0 +
        star (Ψ u 1) * gammaApply gt1 gt3 Φ u 1 +
        star (Ψ u 2) * gammaApply gt1 gt3 Φ u 2 := by
  simp only [gammaInnerIntegrand, gammaApply_zero, gammaApply_one, gammaApply_two]; ring

/-- Pointwise conjugate symmetry of `gammaInnerIntegrand` for real drag ratios. -/
theorem gammaInnerIntegrand_conj_symm (gt1 gt3 : ℝ) (Ψ Φ : RodProfile) (u : ℝ) :
    gammaInnerIntegrand gt1 gt3 Φ Ψ u = star (gammaInnerIntegrand gt1 gt3 Ψ Φ u) := by
  have h1 : star (gt1 : ℂ) = (gt1 : ℂ) := Complex.conj_ofReal gt1
  have h3 : star (gt3 : ℂ) = (gt3 : ℂ) := Complex.conj_ofReal gt3
  simp only [gammaInnerIntegrand, star_add, star_mul, star_star, h1, h3]; ring

/-- Conjugate symmetry $(\Phi, \Psi)_\Gamma = \overline{(\Psi, \Phi)_\Gamma}$ of `gammaInner`. -/
theorem gammaInner_conj_symm (gt1 gt3 : ℝ) (Ψ Φ : RodProfile) :
    gammaInner gt1 gt3 Φ Ψ = star (gammaInner gt1 gt3 Ψ Φ) := by
  simp only [gammaInner]
  have hcongr : (fun u ↦ gammaInnerIntegrand gt1 gt3 Φ Ψ u) =
      fun u ↦ (starRingEnd ℂ) (gammaInnerIntegrand gt1 gt3 Ψ Φ u) :=
    funext fun u ↦ gammaInnerIntegrand_conj_symm gt1 gt3 Ψ Φ u
  rw [hcongr, intervalIntegral.intervalIntegral_conj, Complex.star_def]

/-- Right additivity of `gammaInner` on interval-integrable profiles. -/
theorem gammaInner_add_right (gt1 gt3 : ℝ) (Ψ Φ₁ Φ₂ : RodProfile)
    (h₁ : IntervalIntegrable (gammaInnerIntegrand gt1 gt3 Ψ Φ₁) MeasureTheory.volume 0 1)
    (h₂ : IntervalIntegrable (gammaInnerIntegrand gt1 gt3 Ψ Φ₂) MeasureTheory.volume 0 1) :
    gammaInner gt1 gt3 Ψ (Φ₁ + Φ₂) = gammaInner gt1 gt3 Ψ Φ₁ + gammaInner gt1 gt3 Ψ Φ₂ := by
  simp only [gammaInner]
  have hpt : (fun u ↦ gammaInnerIntegrand gt1 gt3 Ψ (Φ₁ + Φ₂) u) =
      fun u ↦ gammaInnerIntegrand gt1 gt3 Ψ Φ₁ u + gammaInnerIntegrand gt1 gt3 Ψ Φ₂ u := by
    ext u; simp only [gammaInnerIntegrand, Pi.add_apply]; ring
  rw [hpt, intervalIntegral.integral_add h₁ h₂]

/-- Right subtraction for `gammaInner` on interval-integrable profiles. -/
theorem gammaInner_sub_right (gt1 gt3 : ℝ) (Ψ Φ₁ Φ₂ : RodProfile)
    (h₁ : IntervalIntegrable (gammaInnerIntegrand gt1 gt3 Ψ Φ₁) MeasureTheory.volume 0 1)
    (h₂ : IntervalIntegrable (gammaInnerIntegrand gt1 gt3 Ψ Φ₂) MeasureTheory.volume 0 1) :
    gammaInner gt1 gt3 Ψ (Φ₁ - Φ₂) = gammaInner gt1 gt3 Ψ Φ₁ - gammaInner gt1 gt3 Ψ Φ₂ := by
  simp only [gammaInner]
  have hpt : (fun u ↦ gammaInnerIntegrand gt1 gt3 Ψ (Φ₁ - Φ₂) u) =
      fun u ↦ gammaInnerIntegrand gt1 gt3 Ψ Φ₁ u - gammaInnerIntegrand gt1 gt3 Ψ Φ₂ u := by
    ext u; simp only [gammaInnerIntegrand, Pi.sub_apply]; ring
  rw [hpt, intervalIntegral.integral_sub h₁ h₂]

/-- Right complex-linearity $(\Psi, c \cdot \Phi)_\Gamma = c (\Psi, \Phi)_\Gamma$. -/
theorem gammaInner_smul_right (gt1 gt3 : ℝ) (c : ℂ) (Ψ Φ : RodProfile) :
    gammaInner gt1 gt3 Ψ (c • Φ) = c * gammaInner gt1 gt3 Ψ Φ := by
  simp only [gammaInner]
  have hpt : (fun u ↦ gammaInnerIntegrand gt1 gt3 Ψ (c • Φ) u) =
      fun u ↦ c * gammaInnerIntegrand gt1 gt3 Ψ Φ u := by
    ext u; simp only [gammaInnerIntegrand, Pi.smul_apply, smul_eq_mul]; ring
  rw [hpt, intervalIntegral.integral_const_mul]

/-- Left additivity of `gammaInner` on interval-integrable profiles. -/
theorem gammaInner_add_left (gt1 gt3 : ℝ) (Ψ₁ Ψ₂ Φ : RodProfile)
    (h₁ : IntervalIntegrable (gammaInnerIntegrand gt1 gt3 Ψ₁ Φ) MeasureTheory.volume 0 1)
    (h₂ : IntervalIntegrable (gammaInnerIntegrand gt1 gt3 Ψ₂ Φ) MeasureTheory.volume 0 1) :
    gammaInner gt1 gt3 (Ψ₁ + Ψ₂) Φ = gammaInner gt1 gt3 Ψ₁ Φ + gammaInner gt1 gt3 Ψ₂ Φ := by
  simp only [gammaInner]
  have hpt : (fun u ↦ gammaInnerIntegrand gt1 gt3 (Ψ₁ + Ψ₂) Φ u) =
      fun u ↦ gammaInnerIntegrand gt1 gt3 Ψ₁ Φ u + gammaInnerIntegrand gt1 gt3 Ψ₂ Φ u := by
    ext u; simp only [gammaInnerIntegrand, Pi.add_apply, star_add]; ring
  rw [hpt, intervalIntegral.integral_add h₁ h₂]

/-- Left conjugate-linearity $(c \cdot \Psi, \Phi)_\Gamma = \bar{c} (\Psi, \Phi)_\Gamma$. -/
theorem gammaInner_smul_left (gt1 gt3 : ℝ) (c : ℂ) (Ψ Φ : RodProfile) :
    gammaInner gt1 gt3 (fun u i ↦ c * Ψ u i) Φ = star c * gammaInner gt1 gt3 Ψ Φ := by
  simp only [gammaInner]
  have hpt : (fun u ↦ gammaInnerIntegrand gt1 gt3 (fun s i ↦ c * Ψ s i) Φ u) =
      fun u ↦ star c * gammaInnerIntegrand gt1 gt3 Ψ Φ u := by
    ext u; simp only [gammaInnerIntegrand, star_mul]; ring
  rw [hpt, intervalIntegral.integral_const_mul]

/-- Left conjugate-linearity in scalar-multiplication notation `c • Ψ`. -/
theorem gammaInner_smul_left' (gt1 gt3 : ℝ) (c : ℂ) (Ψ Φ : RodProfile) :
    gammaInner gt1 gt3 (c • Ψ) Φ = star c * gammaInner gt1 gt3 Ψ Φ :=
  gammaInner_smul_left gt1 gt3 c Ψ Φ

/-- Adjoint normalization pairing
$\mathcal{N} = \int_0^1 (\tilde{\gamma}_2 \Psi_Y^*(u) Y(u) +
\tilde{\gamma}_3 \Psi_\Theta^*(u) \Theta(u))\,\mathrm{d}u$ for transverse modes. -/
noncomputable def adjointNorm (gt2 gt3 : ℝ) (ΨY ΨΘ Y Θ : ℝ → ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, ((gt2 : ℂ) * star (ΨY u) * Y u + (gt3 : ℂ) * star (ΨΘ u) * Θ u)

theorem adjointNorm_def (gt2 gt3 : ℝ) (ΨY ΨΘ Y Θ : ℝ → ℂ) :
    adjointNorm gt2 gt3 ΨY ΨΘ Y Θ =
      ∫ u in (0 : ℝ)..1, ((gt2 : ℂ) * star (ΨY u) * Y u + (gt3 : ℂ) * star (ΨΘ u) * Θ u) := by
  rfl

/-- Transverse specialization: when $\Psi_0 = 0$ on $[0, 1]$, `gammaInner` reduces to
`adjointNorm 1 gt3`. -/
theorem gammaInner_eq_adjointNorm_of_left_transverse (gt1 gt3 : ℝ) (Ψ Φ : RodProfile)
    (hΨ0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, Ψ u 0 = 0) :
    gammaInner gt1 gt3 Ψ Φ =
      adjointNorm 1 gt3 (fun u ↦ Ψ u 1) (fun u ↦ Ψ u 2) (fun u ↦ Φ u 1) (fun u ↦ Φ u 2) := by
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  simp only [gammaInnerIntegrand, hΨ0 u hu, star_zero, zero_mul, zero_add, Complex.ofReal_one,
    one_mul]; ring

/-- Transverse specialization: when $\Phi_0 = 0$ on $[0, 1]$, `gammaInner` reduces to
`adjointNorm 1 gt3`. -/
theorem gammaInner_eq_adjointNorm_of_right_transverse (gt1 gt3 : ℝ) (Ψ Φ : RodProfile)
    (hΦ0 : ∀ u ∈ Set.Icc (0 : ℝ) 1, Φ u 0 = 0) :
    gammaInner gt1 gt3 Ψ Φ =
      adjointNorm 1 gt3 (fun u ↦ Ψ u 1) (fun u ↦ Ψ u 2) (fun u ↦ Φ u 1) (fun u ↦ Φ u 2) := by
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  simp only [gammaInnerIntegrand, hΦ0 u hu, mul_zero, zero_add, Complex.ofReal_one, one_mul]; ring

/-- In nondimensional units ($\tilde{\gamma}_2 = 1$), `adjointNorm 1 gt3` equals the
$\Gamma$-inner product of `(0, ΨY, ΨΘ)` and `(0, Y, Θ)`. -/
theorem adjointNorm_one_eq_gammaInner (gt1 gt3 : ℝ) (ΨY ΨΘ Y Θ : ℝ → ℂ) :
    adjointNorm 1 gt3 ΨY ΨΘ Y Θ =
      gammaInner gt1 gt3 (mkProfile 0 ΨY ΨΘ) (mkProfile 0 Y Θ) :=
  (gammaInner_eq_adjointNorm_of_left_transverse gt1 gt3
    (mkProfile 0 ΨY ΨΘ) (mkProfile 0 Y Θ) (fun _ _ ↦ rfl)).symm

private noncomputable def gammaQuadDensity (gt1 gt3 : ℝ) (Φ : RodProfile) (u : ℝ) : ℝ :=
  gt1 * Complex.normSq (Φ u 0) + Complex.normSq (Φ u 1) + gt3 * Complex.normSq (Φ u 2)

private theorem gammaQuadDensity_nonneg {gt1 gt3 : ℝ} (hgt1 : 0 < gt1) (hgt3 : 0 < gt3)
    (Φ : RodProfile) (u : ℝ) : 0 ≤ gammaQuadDensity gt1 gt3 Φ u :=
  add_nonneg (add_nonneg (mul_nonneg hgt1.le (Complex.normSq_nonneg _))
    (Complex.normSq_nonneg _)) (mul_nonneg hgt3.le (Complex.normSq_nonneg _))

private theorem gammaInner_self_eq_ofReal (gt1 gt3 : ℝ) (Φ : RodProfile) :
    gammaInner gt1 gt3 Φ Φ = ((∫ u in (0 : ℝ)..1, gammaQuadDensity gt1 gt3 Φ u : ℝ) : ℂ) := by
  rw [gammaInner]
  have h (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  have hcongr : (fun u ↦ gammaInnerIntegrand gt1 gt3 Φ Φ u) =
      fun u ↦ ((gammaQuadDensity gt1 gt3 Φ u : ℝ) : ℂ) := by
    ext u
    simp only [gammaInnerIntegrand, gammaQuadDensity, Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination (gt1 : ℂ) * h (Φ u 0) + h (Φ u 1) + (gt3 : ℂ) * h (Φ u 2)
  rw [hcongr, intervalIntegral.integral_ofReal]

/-- The self-pairing $(\Phi, \Phi)_\Gamma$ has zero imaginary part for all real drag weights. -/
@[simp]
theorem gammaInner_self_im (gt1 gt3 : ℝ) (Φ : RodProfile) :
    (gammaInner gt1 gt3 Φ Φ).im = 0 := by
  rw [gammaInner_self_eq_ofReal, Complex.ofReal_im]

/-- Nonnegativity of $(\Phi, \Phi)_\Gamma$ for positive drag ratios $\tilde{\gamma}_1,
\tilde{\gamma}_3 > 0$. -/
theorem gammaInner_self_re_nonneg {gt1 gt3 : ℝ} (hgt1 : 0 < gt1) (hgt3 : 0 < gt3)
    (Φ : RodProfile) :
    0 ≤ (gammaInner gt1 gt3 Φ Φ).re := by
  rw [gammaInner_self_eq_ofReal, Complex.ofReal_re]
  exact intervalIntegral.integral_nonneg zero_le_one
    fun u _ ↦ gammaQuadDensity_nonneg hgt1 hgt3 Φ u

/-- Strict positive-definiteness of `gammaInner` on continuous profiles over $[0, 1]$ when
$\tilde{\gamma}_1 > 0$ and $\tilde{\gamma}_3 > 0$. -/
theorem gammaInner_self_eq_zero_iff {gt1 gt3 : ℝ} (hgt1 : 0 < gt1) (hgt3 : 0 < gt3)
    {Φ : RodProfile} (hΦ : ContinuousOn Φ (Set.Icc 0 1)) :
    gammaInner gt1 gt3 Φ Φ = 0 ↔ ∀ u ∈ Set.Icc (0 : ℝ) 1, Φ u = 0 := by
  rw [gammaInner_self_eq_ofReal, Complex.ofReal_eq_zero]
  have hci (i : Fin 3) : ContinuousOn (fun u ↦ Φ u i) (Set.Icc 0 1) :=
    (continuous_apply i).comp_continuousOn hΦ
  have hcq : ContinuousOn (gammaQuadDensity gt1 gt3 Φ) (Set.Icc 0 1) :=
    ((continuousOn_const.mul (Complex.continuous_normSq.comp_continuousOn (hci 0))).add
      (Complex.continuous_normSq.comp_continuousOn (hci 1))).add
      (continuousOn_const.mul (Complex.continuous_normSq.comp_continuousOn (hci 2)))
  constructor
  · intro hint u hu
    by_contra hne
    have hpos_u : 0 < gammaQuadDensity gt1 gt3 Φ u := by
      have hex : Φ u 0 ≠ 0 ∨ Φ u 1 ≠ 0 ∨ Φ u 2 ≠ 0 := by
        by_contra hall; push Not at hall
        exact hne (funext fun i ↦ by fin_cases i; exacts [hall.1, hall.2.1, hall.2.2])
      have h0 : 0 ≤ gt1 * Complex.normSq (Φ u 0) := mul_nonneg hgt1.le (Complex.normSq_nonneg _)
      have h1 : 0 ≤ Complex.normSq (Φ u 1) := Complex.normSq_nonneg _
      have h2 : 0 ≤ gt3 * Complex.normSq (Φ u 2) := mul_nonneg hgt3.le (Complex.normSq_nonneg _)
      unfold gammaQuadDensity
      rcases hex with hne0 | hne1 | hne2
      · have hp := mul_pos hgt1 (Complex.normSq_pos.mpr hne0); linarith
      · have hp := Complex.normSq_pos.mpr hne1; linarith
      · have hp := mul_pos hgt3 (Complex.normSq_pos.mpr hne2); linarith
    have hint_pos := intervalIntegral.integral_pos zero_lt_one hcq
      (fun s _ ↦ gammaQuadDensity_nonneg hgt1 hgt3 Φ s) ⟨u, hu, hpos_u⟩
    linarith
  · intro hzero
    have hcongr : ∫ s in (0 : ℝ)..1, gammaQuadDensity gt1 gt3 Φ s = ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hu; simp [gammaQuadDensity, hzero u hu]
    rw [hcongr, intervalIntegral.integral_zero]

/-! ### 3. Linearized Differential Operators `M`, `L`, `L^\dagger` -/

/-- Effective transverse coupling parameter $\mu = \tilde{k}_2 \nu + \tilde{\mathcal{F}}_c$ for
shear-stretch anisotropic Cosserat rods. -/
def anisoMu (kt2 nu Fc : ℝ) : ℝ := kt2 * nu + Fc

theorem anisoMu_def (kt2 nu Fc : ℝ) : anisoMu kt2 nu Fc = kt2 * nu + Fc := by rfl

/-- Under shear-stretch isotropy ($\tilde{k}_2 = \tilde{k}_1 \neq 0$) and
$\nu = 1 - \tilde{\mathcal{F}}_c / \tilde{k}_1$, the coupling parameter equals $\tilde{k}_1$. -/
theorem anisoMu_iso {kt1 kt2 nu Fc : ℝ} (hkt1 : kt1 ≠ 0) (hnu : nu = 1 - Fc / kt1)
    (hkt : kt2 = kt1) :
    anisoMu kt2 nu Fc = kt1 := by
  rw [anisoMu, hkt, hnu]; field_simp [hkt1]; ring

/-- Weighted linearized stiffness operator $\mathcal{M}$ in $\Gamma \partial_\tau \xi =
\mathcal{M}\xi$. -/
noncomputable def linearOpM (kt1 kt2 nu Fc : ℝ) (ξ : RodProfile) : RodProfile :=
  mkProfile
    (fun u ↦ (kt1 : ℂ) * iteratedDeriv 2 (fun s ↦ ξ s 0) u)
    (fun u ↦ (kt2 : ℂ) * iteratedDeriv 2 (fun s ↦ ξ s 1) u -
      (anisoMu kt2 nu Fc : ℂ) * deriv (fun s ↦ ξ s 2) u)
    (fun u ↦ iteratedDeriv 2 (fun s ↦ ξ s 2) u +
      (anisoMu kt2 nu Fc : ℂ) * (deriv (fun s ↦ ξ s 1) u - (nu : ℂ) * ξ u 2))

theorem linearOpM_def (kt1 kt2 nu Fc : ℝ) (ξ : RodProfile) :
    linearOpM kt1 kt2 nu Fc ξ =
      mkProfile
        (fun u ↦ (kt1 : ℂ) * iteratedDeriv 2 (fun s ↦ ξ s 0) u)
        (fun u ↦ (kt2 : ℂ) * iteratedDeriv 2 (fun s ↦ ξ s 1) u -
          (anisoMu kt2 nu Fc : ℂ) * deriv (fun s ↦ ξ s 2) u)
        (fun u ↦ iteratedDeriv 2 (fun s ↦ ξ s 2) u +
          (anisoMu kt2 nu Fc : ℂ) * (deriv (fun s ↦ ξ s 1) u - (nu : ℂ) * ξ u 2)) := by rfl

@[simp, grind =]
theorem linearOpM_zero (kt1 kt2 nu Fc : ℝ) (ξ : RodProfile) (u : ℝ) :
    linearOpM kt1 kt2 nu Fc ξ u 0 = (kt1 : ℂ) * iteratedDeriv 2 (fun s ↦ ξ s 0) u := by rfl

@[simp, grind =]
theorem linearOpM_one (kt1 kt2 nu Fc : ℝ) (ξ : RodProfile) (u : ℝ) :
    linearOpM kt1 kt2 nu Fc ξ u 1 =
      (kt2 : ℂ) * iteratedDeriv 2 (fun s ↦ ξ s 1) u -
        (anisoMu kt2 nu Fc : ℂ) * deriv (fun s ↦ ξ s 2) u := by rfl

@[simp, grind =]
theorem linearOpM_two (kt1 kt2 nu Fc : ℝ) (ξ : RodProfile) (u : ℝ) :
    linearOpM kt1 kt2 nu Fc ξ u 2 =
      iteratedDeriv 2 (fun s ↦ ξ s 2) u +
        (anisoMu kt2 nu Fc : ℂ) * (deriv (fun s ↦ ξ s 1) u - (nu : ℂ) * ξ u 2) := by rfl

/-- Primal linearized differential operator $\mathcal{L} = \Gamma^{-1}\mathcal{M}$. -/
noncomputable def linearOpL (kt1 kt2 gt1 gt3 nu Fc : ℝ) (ξ : RodProfile) : RodProfile :=
  gammaInvApply gt1 gt3 (linearOpM kt1 kt2 nu Fc ξ)

theorem linearOpL_def (kt1 kt2 gt1 gt3 nu Fc : ℝ) (ξ : RodProfile) :
    linearOpL kt1 kt2 gt1 gt3 nu Fc ξ = gammaInvApply gt1 gt3 (linearOpM kt1 kt2 nu Fc ξ) := by
  rfl

@[simp, grind =]
theorem linearOpL_zero (kt1 kt2 gt1 gt3 nu Fc : ℝ) (ξ : RodProfile) (u : ℝ) :
    linearOpL kt1 kt2 gt1 gt3 nu Fc ξ u 0 =
      (gt1 : ℂ)⁻¹ * ((kt1 : ℂ) * iteratedDeriv 2 (fun s ↦ ξ s 0) u) := by rfl

@[simp, grind =]
theorem linearOpL_one (kt1 kt2 gt1 gt3 nu Fc : ℝ) (ξ : RodProfile) (u : ℝ) :
    linearOpL kt1 kt2 gt1 gt3 nu Fc ξ u 1 =
      (kt2 : ℂ) * iteratedDeriv 2 (fun s ↦ ξ s 1) u -
        (anisoMu kt2 nu Fc : ℂ) * deriv (fun s ↦ ξ s 2) u := by rfl

@[simp, grind =]
theorem linearOpL_two (kt1 kt2 gt1 gt3 nu Fc : ℝ) (ξ : RodProfile) (u : ℝ) :
    linearOpL kt1 kt2 gt1 gt3 nu Fc ξ u 2 =
      (gt3 : ℂ)⁻¹ * (iteratedDeriv 2 (fun s ↦ ξ s 2) u +
        (anisoMu kt2 nu Fc : ℂ) * (deriv (fun s ↦ ξ s 1) u - (nu : ℂ) * ξ u 2)) := by rfl

/-- Recovering the weighted stiffness operator $\Gamma(\mathcal{L}\xi) = \mathcal{M}\xi$. -/
@[simp]
theorem gammaApply_linearOpL {gt1 gt3 : ℝ} (hgt1 : gt1 ≠ 0) (hgt3 : gt3 ≠ 0)
    (kt1 kt2 nu Fc : ℝ) (ξ : RodProfile) :
    gammaApply gt1 gt3 (linearOpL kt1 kt2 gt1 gt3 nu Fc ξ) = linearOpM kt1 kt2 nu Fc ξ :=
  gammaApply_gammaInvApply hgt1 hgt3 (linearOpM kt1 kt2 nu Fc ξ)

/-- Shear-stretch isotropic specialization $\tilde{k}_1 = \tilde{k}_2 = \kappa$,
$\nu = 1 - \tilde{\mathcal{F}}_c / \kappa$ of $\mathcal{L}$. -/
noncomputable def linearOpLIso (κ gt1 gt3 Fc : ℝ) (ξ : RodProfile) : RodProfile :=
  linearOpL κ κ gt1 gt3 (1 - Fc / κ) Fc ξ

theorem linearOpLIso_def (κ gt1 gt3 Fc : ℝ) (ξ : RodProfile) :
    linearOpLIso κ gt1 gt3 Fc ξ = linearOpL κ κ gt1 gt3 (1 - Fc / κ) Fc ξ := by rfl

/-- Longitudinal component $(\mathcal{L}\xi)_0 = \tilde{\gamma}_1^{-1} \kappa \partial_u^2 \xi_0$
in the isotropic specialization. -/
@[simp]
theorem linearOpLIso_zero (κ gt1 gt3 Fc : ℝ) (ξ : RodProfile) (u : ℝ) :
    linearOpLIso κ gt1 gt3 Fc ξ u 0 =
      (gt1 : ℂ)⁻¹ * ((κ : ℂ) * iteratedDeriv 2 (fun s ↦ ξ s 0) u) := by rfl

/-- Transverse component $(\mathcal{L}\xi)_1 = \kappa \partial_u^2 \xi_1 - \kappa \partial_u \xi_2$
in the isotropic specialization ($\kappa \neq 0$). -/
theorem linearOpLIso_one {κ : ℝ} (hκ : κ ≠ 0) (gt1 gt3 Fc : ℝ) (ξ : RodProfile) (u : ℝ) :
    linearOpLIso κ gt1 gt3 Fc ξ u 1 =
      (κ : ℂ) * iteratedDeriv 2 (fun s ↦ ξ s 1) u - (κ : ℂ) * deriv (fun s ↦ ξ s 2) u := by
  simp only [linearOpLIso, linearOpL_one, anisoMu_iso hκ rfl rfl]

/-- Angular component $(\mathcal{L}\xi)_2 = \tilde{\gamma}_3^{-1}(\partial_u^2 \xi_2 +
\kappa \partial_u \xi_1 - \nu \kappa \xi_2)$ in the isotropic specialization ($\kappa \neq 0$). -/
theorem linearOpLIso_two {κ : ℝ} (hκ : κ ≠ 0) (gt1 gt3 Fc : ℝ) (ξ : RodProfile) (u : ℝ) :
    linearOpLIso κ gt1 gt3 Fc ξ u 2 =
      (gt3 : ℂ)⁻¹ * ((κ : ℂ) * deriv (fun s ↦ ξ s 1) u +
        (iteratedDeriv 2 (fun s ↦ ξ s 2) u -
          ((1 - Fc / κ : ℝ) : ℂ) * (κ : ℂ) * ξ u 2)) := by
  simp only [linearOpLIso, linearOpL_two, anisoMu_iso hκ rfl rfl]; ring

/-- Formal adjoint differential operator $\mathcal{L}^\dagger$ wrt `gammaInner`. Its formal
differential action equals `linearOpL`, while its domain carries `SatisfiesAdjointBC`. -/
noncomputable def adjointOpL (kt1 kt2 gt1 gt3 nu Fc : ℝ) (Ψ : RodProfile) : RodProfile :=
  linearOpL kt1 kt2 gt1 gt3 nu Fc Ψ

theorem adjointOpL_def (kt1 kt2 gt1 gt3 nu Fc : ℝ) (Ψ : RodProfile) :
    adjointOpL kt1 kt2 gt1 gt3 nu Fc Ψ = linearOpL kt1 kt2 gt1 gt3 nu Fc Ψ := by rfl

@[simp, grind =]
theorem adjointOpL_zero (kt1 kt2 gt1 gt3 nu Fc : ℝ) (Ψ : RodProfile) (u : ℝ) :
    adjointOpL kt1 kt2 gt1 gt3 nu Fc Ψ u 0 =
      (gt1 : ℂ)⁻¹ * ((kt1 : ℂ) * iteratedDeriv 2 (fun s ↦ Ψ s 0) u) := by rfl

@[simp, grind =]
theorem adjointOpL_one (kt1 kt2 gt1 gt3 nu Fc : ℝ) (Ψ : RodProfile) (u : ℝ) :
    adjointOpL kt1 kt2 gt1 gt3 nu Fc Ψ u 1 =
      (kt2 : ℂ) * iteratedDeriv 2 (fun s ↦ Ψ s 1) u -
        (anisoMu kt2 nu Fc : ℂ) * deriv (fun s ↦ Ψ s 2) u := by rfl

@[simp, grind =]
theorem adjointOpL_two (kt1 kt2 gt1 gt3 nu Fc : ℝ) (Ψ : RodProfile) (u : ℝ) :
    adjointOpL kt1 kt2 gt1 gt3 nu Fc Ψ u 2 =
      (gt3 : ℂ)⁻¹ * (iteratedDeriv 2 (fun s ↦ Ψ s 2) u +
        (anisoMu kt2 nu Fc : ℂ) * (deriv (fun s ↦ Ψ s 1) u - (nu : ℂ) * Ψ u 2)) := by rfl

/-! ### 4. Primal and Adjoint Boundary Conditions, Commutator, Non-Hermiticity, and Duality -/

/-- Primal clamped/follower-force boundary conditions:
$\xi(0) = 0$ and $\partial_u \xi_0(1) = \partial_u \xi_1(1) - \nu \xi_2(1) =
\partial_u \xi_2(1) = 0$. -/
def SatisfiesPrimalBC (nu : ℝ) (ξ : RodProfile) : Prop :=
  ξ 0 0 = 0 ∧ ξ 0 1 = 0 ∧ ξ 0 2 = 0 ∧
    deriv (fun s ↦ ξ s 0) 1 = 0 ∧
    deriv (fun s ↦ ξ s 1) 1 - (nu : ℂ) * ξ 1 2 = 0 ∧
    deriv (fun s ↦ ξ s 2) 1 = 0

theorem SatisfiesPrimalBC_def (nu : ℝ) (ξ : RodProfile) :
    SatisfiesPrimalBC nu ξ ↔
      ξ 0 0 = 0 ∧ ξ 0 1 = 0 ∧ ξ 0 2 = 0 ∧
        deriv (fun s ↦ ξ s 0) 1 = 0 ∧
        deriv (fun s ↦ ξ s 1) 1 - (nu : ℂ) * ξ 1 2 = 0 ∧
        deriv (fun s ↦ ξ s 2) 1 = 0 := Iff.rfl

/-- Adjoint boundary conditions:
$\Psi(0) = 0$, $\partial_u \Psi_0(1) = 0$,
$\tilde{k}_2 \partial_u \Psi_1(1) - \mu \Psi_2(1) = 0$, and
$\partial_u \Psi_2(1) + \tilde{\mathcal{F}}_c \Psi_1(1) = 0$. -/
def SatisfiesAdjointBC (kt2 nu Fc : ℝ) (Ψ : RodProfile) : Prop :=
  Ψ 0 0 = 0 ∧ Ψ 0 1 = 0 ∧ Ψ 0 2 = 0 ∧
    deriv (fun s ↦ Ψ s 0) 1 = 0 ∧
    (kt2 : ℂ) * deriv (fun s ↦ Ψ s 1) 1 - (anisoMu kt2 nu Fc : ℂ) * Ψ 1 2 = 0 ∧
    deriv (fun s ↦ Ψ s 2) 1 + (Fc : ℂ) * Ψ 1 1 = 0

theorem SatisfiesAdjointBC_def (kt2 nu Fc : ℝ) (Ψ : RodProfile) :
    SatisfiesAdjointBC kt2 nu Fc Ψ ↔
      Ψ 0 0 = 0 ∧ Ψ 0 1 = 0 ∧ Ψ 0 2 = 0 ∧
        deriv (fun s ↦ Ψ s 0) 1 = 0 ∧
        (kt2 : ℂ) * deriv (fun s ↦ Ψ s 1) 1 - (anisoMu kt2 nu Fc : ℂ) * Ψ 1 2 = 0 ∧
        deriv (fun s ↦ Ψ s 2) 1 + (Fc : ℂ) * Ψ 1 1 = 0 := Iff.rfl

private theorem contDiff_one_deriv_of_two {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have h : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) f := hf
  simpa [iteratedDeriv_one] using (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp h).2

private theorem hasDerivAt_star_wronskian {f g : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (u : ℝ) :
    HasDerivAt (fun s ↦ star (f s) * deriv g s - star (deriv f s) * g s)
      (star (f u) * iteratedDeriv 2 g u - star (iteratedDeriv 2 f u) * g u) u := by
  have hf0 : Differentiable ℝ f := hf.differentiable (by decide)
  have hg0 : Differentiable ℝ g := hg.differentiable (by decide)
  have hdf : Differentiable ℝ (deriv f) := (contDiff_one_deriv_of_two hf).differentiable one_ne_zero
  have hdg : Differentiable ℝ (deriv g) := (contDiff_one_deriv_of_two hg).differentiable one_ne_zero
  have hsub := ((hf0 u).hasDerivAt.star.mul (hdg u).hasDerivAt).sub
    ((hdf u).hasDerivAt.star.mul (hg0 u).hasDerivAt)
  have heq :
      (star (deriv f u) * deriv g u + star (f u) * deriv (deriv g) u) -
        (star (deriv (deriv f) u) * g u + star (deriv f u) * deriv g u) =
      star (f u) * iteratedDeriv 2 g u - star (iteratedDeriv 2 f u) * g u := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]; ring
  rwa [heq] at hsub

private theorem continuous_linearOpL_components (kt1 kt2 gt1 gt3 nu Fc : ℝ) {Φ : RodProfile}
    (hΦ : ∀ i, ContDiff ℝ 2 (fun u ↦ Φ u i)) :
    ∀ i, Continuous (fun u ↦ linearOpL kt1 kt2 gt1 gt3 nu Fc Φ u i) := fun i ↦ by
  have h0_2 := (hΦ 0).continuous_iteratedDeriv 2 le_rfl
  have h1_2 := (hΦ 1).continuous_iteratedDeriv 2 le_rfl
  have h2_2 := (hΦ 2).continuous_iteratedDeriv 2 le_rfl
  have h1_1 : Continuous (deriv (fun s ↦ Φ s 1)) := by
    simpa [iteratedDeriv_one] using (hΦ 1).continuous_iteratedDeriv 1 (by norm_num)
  have h2_1 : Continuous (deriv (fun s ↦ Φ s 2)) := by
    simpa [iteratedDeriv_one] using (hΦ 2).continuous_iteratedDeriv 1 (by norm_num)
  fin_cases i
  · exact continuous_const.mul (continuous_const.mul h0_2)
  · exact (continuous_const.mul h1_2).sub (continuous_const.mul h2_1)
  · exact continuous_const.mul
      (h2_2.add (continuous_const.mul (h1_1.sub (continuous_const.mul (hΦ 2).continuous))))

private theorem intervalIntegrable_gammaInnerIntegrand_of_continuous (gt1 gt3 : ℝ)
    {Ψ Φ : RodProfile} (hΨ : ∀ i, Continuous (fun u ↦ Ψ u i))
    (hΦ : ∀ i, Continuous (fun u ↦ Φ u i)) :
    IntervalIntegrable (gammaInnerIntegrand gt1 gt3 Ψ Φ) MeasureTheory.volume 0 1 :=
  ((((hΨ 0).star.mul continuous_const |>.mul (hΦ 0)).add ((hΨ 1).star.mul (hΦ 1))).add
    ((hΨ 2).star.mul continuous_const |>.mul (hΦ 2))).intervalIntegrable 0 1

/-- General integration-by-parts identity on `[0, 1]` for $(\Psi, \mathcal{L}\Phi)_\Gamma -
(\mathcal{L}\Psi, \Phi)_\Gamma$ under clamping $\Psi(0) = \Phi(0) = 0$ and
$\tilde{\gamma}_1, \tilde{\gamma}_3 \neq 0$. -/
theorem gammaInner_linearOpL_ibp {kt1 kt2 gt1 gt3 nu Fc : ℝ}
    (hgt1 : gt1 ≠ 0) (hgt3 : gt3 ≠ 0) {Ψ Φ : RodProfile}
    (hΨ : ∀ i, ContDiff ℝ 2 (fun u ↦ Ψ u i))
    (hΦ : ∀ i, ContDiff ℝ 2 (fun u ↦ Φ u i))
    (hΨ0 : Ψ 0 0 = 0 ∧ Ψ 0 1 = 0 ∧ Ψ 0 2 = 0)
    (hΦ0 : Φ 0 0 = 0 ∧ Φ 0 1 = 0 ∧ Φ 0 2 = 0) :
    gammaInner gt1 gt3 Ψ (linearOpL kt1 kt2 gt1 gt3 nu Fc Φ) -
        gammaInner gt1 gt3 (linearOpL kt1 kt2 gt1 gt3 nu Fc Ψ) Φ =
      (kt1 : ℂ) * (star (Ψ 1 0) * deriv (fun s ↦ Φ s 0) 1 -
          star (deriv (fun s ↦ Ψ s 0) 1) * Φ 1 0) +
        (kt2 : ℂ) * (star (Ψ 1 1) * deriv (fun s ↦ Φ s 1) 1 -
          star (deriv (fun s ↦ Ψ s 1) 1) * Φ 1 1) +
        (star (Ψ 1 2) * deriv (fun s ↦ Φ s 2) 1 -
          star (deriv (fun s ↦ Ψ s 2) 1) * Φ 1 2) +
        (anisoMu kt2 nu Fc : ℂ) *
          (star (Ψ 1 2) * Φ 1 1 - star (Ψ 1 1) * Φ 1 2) := by
  have h1_c : (gt1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt1
  have h3_c : (gt3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt3
  have hc_gt1 : star (gt1 : ℂ) = (gt1 : ℂ) := Complex.conj_ofReal gt1
  have hc_gt3 : star (gt3 : ℂ) = (gt3 : ℂ) := Complex.conj_ofReal gt3
  have hc_kt1 : star (kt1 : ℂ) = (kt1 : ℂ) := Complex.conj_ofReal kt1
  have hc_kt2 : star (kt2 : ℂ) = (kt2 : ℂ) := Complex.conj_ofReal kt2
  have hc_nu : star (nu : ℂ) = (nu : ℂ) := Complex.conj_ofReal nu
  have hc_mu : star (anisoMu kt2 nu Fc : ℂ) = (anisoMu kt2 nu Fc : ℂ) := Complex.conj_ofReal _
  have hint_left := intervalIntegrable_gammaInnerIntegrand_of_continuous gt1 gt3
    (fun i ↦ (hΨ i).continuous) (continuous_linearOpL_components kt1 kt2 gt1 gt3 nu Fc hΦ)
  have hint_right := intervalIntegrable_gammaInnerIntegrand_of_continuous gt1 gt3
    (continuous_linearOpL_components kt1 kt2 gt1 gt3 nu Fc hΨ) (fun i ↦ (hΦ i).continuous)
  rw [gammaInner, gammaInner, ← intervalIntegral.integral_sub hint_left hint_right]
  let B : ℝ → ℂ := fun u ↦
    (kt1 : ℂ) * (star (Ψ u 0) * deriv (fun s ↦ Φ s 0) u -
        star (deriv (fun s ↦ Ψ s 0) u) * Φ u 0) +
      (kt2 : ℂ) * (star (Ψ u 1) * deriv (fun s ↦ Φ s 1) u -
        star (deriv (fun s ↦ Ψ s 1) u) * Φ u 1) +
      (star (Ψ u 2) * deriv (fun s ↦ Φ s 2) u -
        star (deriv (fun s ↦ Ψ s 2) u) * Φ u 2) +
      (anisoMu kt2 nu Fc : ℂ) * (star (Ψ u 2) * Φ u 1 - star (Ψ u 1) * Φ u 2)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt B (gammaInnerIntegrand gt1 gt3 Ψ (linearOpL kt1 kt2 gt1 gt3 nu Fc Φ) u -
        gammaInnerIntegrand gt1 gt3 (linearOpL kt1 kt2 gt1 gt3 nu Fc Ψ) Φ u) u := by
    intro u _
    have hW0 := (hasDerivAt_star_wronskian (hΨ 0) (hΦ 0) u).const_mul (kt1 : ℂ)
    have hW1 := (hasDerivAt_star_wronskian (hΨ 1) (hΦ 1) u).const_mul (kt2 : ℂ)
    have hW2 := hasDerivAt_star_wronskian (hΨ 2) (hΦ 2) u
    have hP12 := (((hΨ 2).differentiable (by decide) u).hasDerivAt.star.mul
      ((hΦ 1).differentiable (by decide) u).hasDerivAt).sub
      (((hΨ 1).differentiable (by decide) u).hasDerivAt.star.mul
        ((hΦ 2).differentiable (by decide) u).hasDerivAt) |>.const_mul (anisoMu kt2 nu Fc : ℂ)
    have hB := ((hW0.add hW1).add hW2).add hP12
    have heq :
        ((kt1 : ℂ) * (star (Ψ u 0) * iteratedDeriv 2 (fun s ↦ Φ s 0) u -
            star (iteratedDeriv 2 (fun s ↦ Ψ s 0) u) * Φ u 0) +
          (kt2 : ℂ) * (star (Ψ u 1) * iteratedDeriv 2 (fun s ↦ Φ s 1) u -
            star (iteratedDeriv 2 (fun s ↦ Ψ s 1) u) * Φ u 1) +
          (star (Ψ u 2) * iteratedDeriv 2 (fun s ↦ Φ s 2) u -
            star (iteratedDeriv 2 (fun s ↦ Ψ s 2) u) * Φ u 2)) +
          (anisoMu kt2 nu Fc : ℂ) *
            ((star (deriv (fun s ↦ Ψ s 2) u) * Φ u 1 + star (Ψ u 2) * deriv (fun s ↦ Φ s 1) u) -
              (star (deriv (fun s ↦ Ψ s 1) u) * Φ u 2 +
                star (Ψ u 1) * deriv (fun s ↦ Φ s 2) u)) =
        gammaInnerIntegrand gt1 gt3 Ψ (linearOpL kt1 kt2 gt1 gt3 nu Fc Φ) u -
          gammaInnerIntegrand gt1 gt3 (linearOpL kt1 kt2 gt1 gt3 nu Fc Ψ) Φ u := by
      simp only [gammaInnerIntegrand, linearOpL_zero, linearOpL_one, linearOpL_two,
        star_mul, star_inv₀, star_add, star_sub, hc_gt1, hc_gt3, hc_kt1, hc_kt2, hc_nu, hc_mu]
      field_simp [h1_c, h3_c]; ring
    rwa [heq] at hB
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_left.sub hint_right)]
  rcases hΨ0 with ⟨hΨ00, hΨ01, hΨ02⟩
  rcases hΦ0 with ⟨hΦ00, hΦ01, hΦ02⟩
  simp only [B, hΨ00, hΨ01, hΨ02, hΦ00, hΦ01, hΦ02, star_zero, zero_mul, mul_zero, sub_zero,
    add_zero]

/-- **(a) Primal-Primal Boundary Commutator**: on smooth profiles satisfying `SatisfiesPrimalBC nu`,
the non-self-adjoint defect of $\mathcal{L}$ under `gammaInner` equals the tip commutator
$\tilde{\mathcal{F}}_c (\Psi_\Theta^*(1)\Phi_Y(1) - \Psi_Y^*(1)\Phi_\Theta(1))$. -/
theorem gammaInner_linearOpL_commutator {kt1 kt2 gt1 gt3 nu Fc : ℝ}
    (hgt1 : gt1 ≠ 0) (hgt3 : gt3 ≠ 0) {Ψ Φ : RodProfile}
    (hΨ : ∀ i, ContDiff ℝ 2 (fun u ↦ Ψ u i))
    (hΦ : ∀ i, ContDiff ℝ 2 (fun u ↦ Φ u i))
    (hbcΨ : SatisfiesPrimalBC nu Ψ) (hbcΦ : SatisfiesPrimalBC nu Φ) :
    gammaInner gt1 gt3 Ψ (linearOpL kt1 kt2 gt1 gt3 nu Fc Φ) -
        gammaInner gt1 gt3 (linearOpL kt1 kt2 gt1 gt3 nu Fc Ψ) Φ =
      (Fc : ℂ) * (star (Ψ 1 2) * Φ 1 1 - star (Ψ 1 1) * Φ 1 2) := by
  rcases hbcΨ with ⟨hΨ00, hΨ01, hΨ02, hdΨ0, hdΨ1, hdΨ2⟩
  rcases hbcΦ with ⟨hΦ00, hΦ01, hΦ02, hdΦ0, hdΦ1, hdΦ2⟩
  rw [gammaInner_linearOpL_ibp hgt1 hgt3 hΨ hΦ ⟨hΨ00, hΨ01, hΨ02⟩ ⟨hΦ00, hΦ01, hΦ02⟩]
  have hdΨ1' : deriv (fun s ↦ Ψ s 1) 1 = (nu : ℂ) * Ψ 1 2 := sub_eq_zero.mp hdΨ1
  have hdΦ1' : deriv (fun s ↦ Φ s 1) 1 = (nu : ℂ) * Φ 1 2 := sub_eq_zero.mp hdΦ1
  have hc_nu : star (nu : ℂ) = (nu : ℂ) := Complex.conj_ofReal nu
  simp only [hdΨ0, hdΦ0, hdΨ1', hdΦ1', hdΨ2, hdΦ2, anisoMu, Complex.ofReal_add,
    Complex.ofReal_mul, star_zero, star_mul, hc_nu, mul_zero, zero_mul]
  ring

/-- **(b.1) Hermiticity at zero follower force**: when $\tilde{\mathcal{F}}_c = 0$, `linearOpL` is
Hermitian wrt `gammaInner` on smooth profiles satisfying `SatisfiesPrimalBC nu`. -/
theorem linearOpL_hermitian_of_Fc_eq_zero {kt1 kt2 gt1 gt3 nu : ℝ}
    (hgt1 : gt1 ≠ 0) (hgt3 : gt3 ≠ 0) {Ψ Φ : RodProfile}
    (hΨ : ∀ i, ContDiff ℝ 2 (fun u ↦ Ψ u i))
    (hΦ : ∀ i, ContDiff ℝ 2 (fun u ↦ Φ u i))
    (hbcΨ : SatisfiesPrimalBC nu Ψ) (hbcΦ : SatisfiesPrimalBC nu Φ) :
    gammaInner gt1 gt3 Ψ (linearOpL kt1 kt2 gt1 gt3 nu 0 Φ) =
      gammaInner gt1 gt3 (linearOpL kt1 kt2 gt1 gt3 nu 0 Ψ) Φ := by
  have hcomm := gammaInner_linearOpL_commutator (kt1 := kt1) (kt2 := kt2) (Fc := 0)
    hgt1 hgt3 hΨ hΦ hbcΨ hbcΦ
  simp only [Complex.ofReal_zero, zero_mul] at hcomm
  exact sub_eq_zero.mp hcomm

/-- **(b.2) Non-Hermiticity for nonzero follower force**: whenever $\tilde{\mathcal{F}}_c \neq 0$
and $\tilde{\gamma}_1, \tilde{\gamma}_3 \neq 0$, there exist $C^\infty$ profiles $\Psi, \Phi$
satisfying `SatisfiesPrimalBC nu` for which
$(\Psi, \mathcal{L}\Phi)_\Gamma \neq (\mathcal{L}\Psi, \Phi)_\Gamma$. -/
theorem linearOpL_not_hermitian_of_Fc_ne_zero {kt1 kt2 gt1 gt3 nu Fc : ℝ}
    (hgt1 : gt1 ≠ 0) (hgt3 : gt3 ≠ 0) (hFc : Fc ≠ 0) :
    ∃ Ψ Φ : RodProfile,
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun u ↦ Ψ u i)) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun u ↦ Φ u i)) ∧
      SatisfiesPrimalBC nu Ψ ∧
      SatisfiesPrimalBC nu Φ ∧
      gammaInner gt1 gt3 Ψ (linearOpL kt1 kt2 gt1 gt3 nu Fc Φ) ≠
        gammaInner gt1 gt3 (linearOpL kt1 kt2 gt1 gt3 nu Fc Ψ) Φ := by
  let p : ℝ → ℂ := fun u ↦ 2 * (u : ℂ) - (u : ℂ) ^ 2
  let q : ℝ → ℂ := fun u ↦ (nu : ℂ) / 2 * (u : ℂ) ^ 2
  let Ψ : RodProfile := mkProfile 0 p 0
  let Φ : RodProfile := mkProfile 0 q p
  have hp_smooth : ContDiff ℝ (⊤ : ℕ∞) p :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).sub (Complex.ofRealCLM.contDiff.pow 2)
  have hq_smooth : ContDiff ℝ (⊤ : ℕ∞) q :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2)
  have hc1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).ofReal_comp
  have hderiv_p1 : deriv p 1 = 0 := by
    have hp_d : HasDerivAt p (2 * (1 : ℂ) - 2 * (1 : ℂ) ^ (2 - 1) * 1) 1 :=
      (hc1.const_mul 2).sub (hc1.pow 2)
    rw [hp_d.deriv]; ring
  have hderiv_q1 : deriv q 1 = (nu : ℂ) := by
    have hq_d : HasDerivAt q ((nu : ℂ) / 2 * (2 * (1 : ℂ) ^ (2 - 1) * 1)) 1 :=
      (hc1.pow 2).const_mul ((nu : ℂ) / 2)
    rw [hq_d.deriv]; ring
  have hΨ_smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun u ↦ Ψ u i) := fun i ↦ by
    fin_cases i; exacts [contDiff_const, hp_smooth, contDiff_const]
  have hΦ_smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun u ↦ Φ u i) := fun i ↦ by
    fin_cases i; exacts [contDiff_const, hq_smooth, hp_smooth]
  have hbcΨ : SatisfiesPrimalBC nu Ψ :=
    ⟨rfl, by simp [Ψ, p], rfl, by simp [Ψ], by simp [Ψ, hderiv_p1], by simp [Ψ]⟩
  have hbcΦ : SatisfiesPrimalBC nu Φ :=
    ⟨rfl, by simp [Φ, q], by simp [Φ, p], by simp [Φ],
      by simp only [Φ, mkProfile_one, mkProfile_two, hderiv_q1, p, Complex.ofReal_one]; ring,
      by simp [Φ, hderiv_p1]⟩
  refine ⟨Ψ, Φ, hΨ_smooth, hΦ_smooth, hbcΨ, hbcΦ, fun heq ↦ ?_⟩
  have hle : ((2 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by decide
  have hcomm := gammaInner_linearOpL_commutator (kt1 := kt1) (kt2 := kt2) (Fc := Fc)
    hgt1 hgt3 (fun i ↦ (hΨ_smooth i).of_le hle) (fun i ↦ (hΦ_smooth i).of_le hle) hbcΨ hbcΦ
  rw [heq, sub_self] at hcomm
  have hp1 : p 1 = 1 := by simp only [p, Complex.ofReal_one]; ring
  have hΨ12 : Ψ 1 2 = 0 := rfl
  have hΨ11 : Ψ 1 1 = 1 := hp1
  have hΦ12 : Φ 1 2 = 1 := hp1
  rw [hΨ12, hΨ11, hΦ12] at hcomm
  simp only [star_zero, star_one, zero_mul, zero_sub, mul_neg, mul_one, zero_eq_neg] at hcomm
  exact Complex.ofReal_ne_zero.mpr hFc hcomm

/-- **(c) Exact Adjoint Duality**: when $\Phi$ satisfies `SatisfiesPrimalBC nu` and $\Psi$
satisfies `SatisfiesAdjointBC kt2 nu Fc` (with $C^2$ components and $\tilde{\gamma}_1,
\tilde{\gamma}_3 \neq 0$), $(\Psi, \mathcal{L}\Phi)_\Gamma =
(\mathcal{L}^\dagger \Psi, \Phi)_\Gamma$. -/
theorem gammaInner_linearOpL_adjoint_duality {kt1 kt2 gt1 gt3 nu Fc : ℝ}
    (hgt1 : gt1 ≠ 0) (hgt3 : gt3 ≠ 0) {Ψ Φ : RodProfile}
    (hΨ : ∀ i, ContDiff ℝ 2 (fun u ↦ Ψ u i))
    (hΦ : ∀ i, ContDiff ℝ 2 (fun u ↦ Φ u i))
    (hbcΨ : SatisfiesAdjointBC kt2 nu Fc Ψ) (hbcΦ : SatisfiesPrimalBC nu Φ) :
    gammaInner gt1 gt3 Ψ (linearOpL kt1 kt2 gt1 gt3 nu Fc Φ) =
      gammaInner gt1 gt3 (adjointOpL kt1 kt2 gt1 gt3 nu Fc Ψ) Φ := by
  rw [adjointOpL_def, ← sub_eq_zero]
  rcases hbcΨ with ⟨hΨ00, hΨ01, hΨ02, hdΨ0, hadj1, hadj2⟩
  rcases hbcΦ with ⟨hΦ00, hΦ01, hΦ02, hdΦ0, hdΦ1, hdΦ2⟩
  rw [gammaInner_linearOpL_ibp hgt1 hgt3 hΨ hΦ ⟨hΨ00, hΨ01, hΨ02⟩ ⟨hΦ00, hΦ01, hΦ02⟩]
  have hdΦ1' : deriv (fun s ↦ Φ s 1) 1 = (nu : ℂ) * Φ 1 2 := sub_eq_zero.mp hdΦ1
  have hadj1' : (kt2 : ℂ) * deriv (fun s ↦ Ψ s 1) 1 = (anisoMu kt2 nu Fc : ℂ) * Ψ 1 2 :=
    sub_eq_zero.mp hadj1
  have hadj2' : deriv (fun s ↦ Ψ s 2) 1 = -(Fc : ℂ) * Ψ 1 1 := by linear_combination hadj2
  have hc_kt2 : star (kt2 : ℂ) = (kt2 : ℂ) := Complex.conj_ofReal kt2
  have hc_mu : star (anisoMu kt2 nu Fc : ℂ) = (anisoMu kt2 nu Fc : ℂ) := Complex.conj_ofReal _
  have hc_Fc : star (Fc : ℂ) = (Fc : ℂ) := Complex.conj_ofReal Fc
  have hstar_adj1 : (kt2 : ℂ) * star (deriv (fun s ↦ Ψ s 1) 1) =
      (anisoMu kt2 nu Fc : ℂ) * star (Ψ 1 2) := by
    have hs := congrArg star hadj1'
    simp only [star_mul, hc_kt2, hc_mu] at hs; linear_combination hs
  have hstar_adj2 : star (deriv (fun s ↦ Ψ s 2) 1) = -(Fc : ℂ) * star (Ψ 1 1) := by
    have hs := congrArg star hadj2'
    simp only [star_mul, star_neg, hc_Fc] at hs; linear_combination hs
  simp only [hdΨ0, hdΦ0, hdΦ1', hdΦ2, hstar_adj2, star_zero, mul_zero, zero_mul]
  calc
    (kt1 : ℂ) * (0 - 0) +
        (kt2 : ℂ) * (star (Ψ 1 1) * ((nu : ℂ) * Φ 1 2) -
          star (deriv (fun s ↦ Ψ s 1) 1) * Φ 1 1) +
        (0 - -(Fc : ℂ) * star (Ψ 1 1) * Φ 1 2) +
        (anisoMu kt2 nu Fc : ℂ) * (star (Ψ 1 2) * Φ 1 1 - star (Ψ 1 1) * Φ 1 2)
      = ((kt2 : ℂ) * (nu : ℂ) + (Fc : ℂ) - (anisoMu kt2 nu Fc : ℂ)) *
          (star (Ψ 1 1) * Φ 1 2) +
          ((anisoMu kt2 nu Fc : ℂ) * star (Ψ 1 2) -
            (kt2 : ℂ) * star (deriv (fun s ↦ Ψ s 1) 1)) * Φ 1 1 := by ring
    _ = 0 := by
      rw [hstar_adj1, sub_self, zero_mul, add_zero]
      simp only [anisoMu, Complex.ofReal_add, Complex.ofReal_mul, sub_self, zero_mul]

/-! ### 5. Critical Primal and Adjoint Eigenmodes, Fredholm Orthogonality, and Neutral Beating -/

private theorem linearOpL_transverse_eq_iff {kt1 kt2 gt1 gt3 nu Fc : ℝ} (hgt3 : gt3 ≠ 0)
    (Y Θ : ℝ → ℂ) (muEig : ℂ) (u : ℝ) :
    (∀ i, linearOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 Y Θ) u i =
        muEig * mkProfile 0 Y Θ u i) ↔
      (kt2 : ℂ) * iteratedDeriv 2 Y u - (anisoMu kt2 nu Fc : ℂ) * deriv Θ u = muEig * Y u ∧
        iteratedDeriv 2 Θ u + (anisoMu kt2 nu Fc : ℂ) * (deriv Y u - (nu : ℂ) * Θ u) =
          (gt3 : ℂ) * (muEig * Θ u) := by
  have h3_c : (gt3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgt3
  constructor
  · intro h
    refine ⟨h 1, ?_⟩
    have h2 : (gt3 : ℂ)⁻¹ *
        (iteratedDeriv 2 Θ u + (anisoMu kt2 nu Fc : ℂ) * (deriv Y u - (nu : ℂ) * Θ u)) =
        muEig * Θ u := h 2
    calc
      iteratedDeriv 2 Θ u + (anisoMu kt2 nu Fc : ℂ) * (deriv Y u - (nu : ℂ) * Θ u)
        = (gt3 : ℂ) * ((gt3 : ℂ)⁻¹ *
            (iteratedDeriv 2 Θ u + (anisoMu kt2 nu Fc : ℂ) * (deriv Y u - (nu : ℂ) * Θ u))) := by
          field_simp [h3_c]
      _ = (gt3 : ℂ) * (muEig * Θ u) := by rw [h2]
  · rintro ⟨h1, h2⟩ i
    fin_cases i
    · simp
    · exact h1
    · change (gt3 : ℂ)⁻¹ *
        (iteratedDeriv 2 Θ u + (anisoMu kt2 nu Fc : ℂ) * (deriv Y u - (nu : ℂ) * Θ u)) =
        muEig * Θ u
      rw [h2]; field_simp [h3_c]

/-- Critical transverse primal eigenmode $(0, Y, \Theta)$ at Hopf frequency $\omega_c$ on
$[0, 1]$. -/
def IsPrimalEigenmode (kt1 kt2 gt1 gt3 nu Fc ωc : ℝ) (Y Θ : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 Y ∧ ContDiff ℝ 2 Θ ∧ SatisfiesPrimalBC nu (mkProfile 0 Y Θ) ∧
    ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      linearOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 Y Θ) u i =
        Complex.I * (ωc : ℂ) * mkProfile 0 Y Θ u i

theorem IsPrimalEigenmode_def (kt1 kt2 gt1 gt3 nu Fc ωc : ℝ) (Y Θ : ℝ → ℂ) :
    IsPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ ↔
      ContDiff ℝ 2 Y ∧ ContDiff ℝ 2 Θ ∧ SatisfiesPrimalBC nu (mkProfile 0 Y Θ) ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i,
          linearOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 Y Θ) u i =
            Complex.I * (ωc : ℂ) * mkProfile 0 Y Θ u i := Iff.rfl

/-- Componentwise ODE and boundary characterization of `IsPrimalEigenmode` on $[0, 1]$ for
$\tilde{\gamma}_3 \neq 0$. -/
theorem isPrimalEigenmode_iff {kt1 kt2 gt1 gt3 nu Fc ωc : ℝ} (hgt3 : gt3 ≠ 0)
    (Y Θ : ℝ → ℂ) :
    IsPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ ↔
      ContDiff ℝ 2 Y ∧ ContDiff ℝ 2 Θ ∧ Y 0 = 0 ∧ Θ 0 = 0 ∧
        deriv Y 1 - (nu : ℂ) * Θ 1 = 0 ∧ deriv Θ 1 = 0 ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1,
          (kt2 : ℂ) * iteratedDeriv 2 Y u - (anisoMu kt2 nu Fc : ℂ) * deriv Θ u =
            Complex.I * (ωc : ℂ) * Y u ∧
          iteratedDeriv 2 Θ u + (anisoMu kt2 nu Fc : ℂ) * (deriv Y u - (nu : ℂ) * Θ u) =
            (gt3 : ℂ) * (Complex.I * (ωc : ℂ) * Θ u) := by
  constructor
  · rintro ⟨hY, hΘ, ⟨_, hY0, hΘ0, _, hdY1, hdΘ1⟩, hode⟩
    exact ⟨hY, hΘ, hY0, hΘ0, hdY1, hdΘ1, fun u hu ↦
      (linearOpL_transverse_eq_iff hgt3 Y Θ (Complex.I * (ωc : ℂ)) u).mp (hode u hu)⟩
  · rintro ⟨hY, hΘ, hY0, hΘ0, hdY1, hdΘ1, hode⟩
    exact ⟨hY, hΘ, ⟨rfl, hY0, hΘ0, by simp, hdY1, hdΘ1⟩, fun u hu ↦
      (linearOpL_transverse_eq_iff hgt3 Y Θ (Complex.I * (ωc : ℂ)) u).mpr (hode u hu)⟩

/-- Global-on-$\mathbb{R}$ transverse primal eigenmode predicate. -/
def IsGlobalPrimalEigenmode (kt1 kt2 gt1 gt3 nu Fc ωc : ℝ) (Y Θ : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 Y ∧ ContDiff ℝ 2 Θ ∧ SatisfiesPrimalBC nu (mkProfile 0 Y Θ) ∧
    ∀ u : ℝ, ∀ i,
      linearOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 Y Θ) u i =
        Complex.I * (ωc : ℂ) * mkProfile 0 Y Θ u i

theorem IsGlobalPrimalEigenmode_def (kt1 kt2 gt1 gt3 nu Fc ωc : ℝ) (Y Θ : ℝ → ℂ) :
    IsGlobalPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ ↔
      ContDiff ℝ 2 Y ∧ ContDiff ℝ 2 Θ ∧ SatisfiesPrimalBC nu (mkProfile 0 Y Θ) ∧
        ∀ u : ℝ, ∀ i,
          linearOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 Y Θ) u i =
            Complex.I * (ωc : ℂ) * mkProfile 0 Y Θ u i := Iff.rfl

/-- Every global primal eigenmode restricts to a primal eigenmode on $[0, 1]$. -/
theorem IsGlobalPrimalEigenmode.isPrimalEigenmode {kt1 kt2 gt1 gt3 nu Fc ωc : ℝ}
    {Y Θ : ℝ → ℂ} (h : IsGlobalPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ) :
    IsPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ :=
  ⟨h.1, h.2.1, h.2.2.1, fun u _ i ↦ h.2.2.2 u i⟩

/-- Componentwise ODE and boundary characterization of `IsGlobalPrimalEigenmode` for
$\tilde{\gamma}_3 \neq 0$. -/
theorem isGlobalPrimalEigenmode_iff {kt1 kt2 gt1 gt3 nu Fc ωc : ℝ} (hgt3 : gt3 ≠ 0)
    (Y Θ : ℝ → ℂ) :
    IsGlobalPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ ↔
      ContDiff ℝ 2 Y ∧ ContDiff ℝ 2 Θ ∧ Y 0 = 0 ∧ Θ 0 = 0 ∧
        deriv Y 1 - (nu : ℂ) * Θ 1 = 0 ∧ deriv Θ 1 = 0 ∧
        ∀ u : ℝ,
          (kt2 : ℂ) * iteratedDeriv 2 Y u - (anisoMu kt2 nu Fc : ℂ) * deriv Θ u =
            Complex.I * (ωc : ℂ) * Y u ∧
          iteratedDeriv 2 Θ u + (anisoMu kt2 nu Fc : ℂ) * (deriv Y u - (nu : ℂ) * Θ u) =
            (gt3 : ℂ) * (Complex.I * (ωc : ℂ) * Θ u) := by
  constructor
  · rintro ⟨hY, hΘ, ⟨_, hY0, hΘ0, _, hdY1, hdΘ1⟩, hode⟩
    exact ⟨hY, hΘ, hY0, hΘ0, hdY1, hdΘ1, fun u ↦
      (linearOpL_transverse_eq_iff hgt3 Y Θ (Complex.I * (ωc : ℂ)) u).mp (hode u)⟩
  · rintro ⟨hY, hΘ, hY0, hΘ0, hdY1, hdΘ1, hode⟩
    exact ⟨hY, hΘ, ⟨rfl, hY0, hΘ0, by simp, hdY1, hdΘ1⟩, fun u ↦
      (linearOpL_transverse_eq_iff hgt3 Y Θ (Complex.I * (ωc : ℂ)) u).mpr (hode u)⟩

/-- Critical transverse adjoint eigenmode $(0, \Psi_Y, \Psi_\Theta)$ satisfying
$\mathcal{L}^\dagger \Psi = -i \omega_c \Psi$ on $[0, 1]$ and `SatisfiesAdjointBC kt2 nu Fc`. -/
def IsAdjointEigenmode (kt1 kt2 gt1 gt3 nu Fc ωc : ℝ) (ΨY ΨΘ : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 ΨY ∧ ContDiff ℝ 2 ΨΘ ∧ SatisfiesAdjointBC kt2 nu Fc (mkProfile 0 ΨY ΨΘ) ∧
    ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      adjointOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 ΨY ΨΘ) u i =
        -(Complex.I * (ωc : ℂ)) * mkProfile 0 ΨY ΨΘ u i

theorem IsAdjointEigenmode_def (kt1 kt2 gt1 gt3 nu Fc ωc : ℝ) (ΨY ΨΘ : ℝ → ℂ) :
    IsAdjointEigenmode kt1 kt2 gt1 gt3 nu Fc ωc ΨY ΨΘ ↔
      ContDiff ℝ 2 ΨY ∧ ContDiff ℝ 2 ΨΘ ∧ SatisfiesAdjointBC kt2 nu Fc (mkProfile 0 ΨY ΨΘ) ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i,
          adjointOpL kt1 kt2 gt1 gt3 nu Fc (mkProfile 0 ΨY ΨΘ) u i =
            -(Complex.I * (ωc : ℂ)) * mkProfile 0 ΨY ΨΘ u i := Iff.rfl

/-- Componentwise ODE and boundary characterization of `IsAdjointEigenmode` on $[0, 1]$ for
$\tilde{\gamma}_3 \neq 0$. -/
theorem isAdjointEigenmode_iff {kt1 kt2 gt1 gt3 nu Fc ωc : ℝ} (hgt3 : gt3 ≠ 0)
    (ΨY ΨΘ : ℝ → ℂ) :
    IsAdjointEigenmode kt1 kt2 gt1 gt3 nu Fc ωc ΨY ΨΘ ↔
      ContDiff ℝ 2 ΨY ∧ ContDiff ℝ 2 ΨΘ ∧ ΨY 0 = 0 ∧ ΨΘ 0 = 0 ∧
        (kt2 : ℂ) * deriv ΨY 1 - (anisoMu kt2 nu Fc : ℂ) * ΨΘ 1 = 0 ∧
        deriv ΨΘ 1 + (Fc : ℂ) * ΨY 1 = 0 ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1,
          (kt2 : ℂ) * iteratedDeriv 2 ΨY u - (anisoMu kt2 nu Fc : ℂ) * deriv ΨΘ u =
            -(Complex.I * (ωc : ℂ)) * ΨY u ∧
          iteratedDeriv 2 ΨΘ u + (anisoMu kt2 nu Fc : ℂ) * (deriv ΨY u - (nu : ℂ) * ΨΘ u) =
            (gt3 : ℂ) * (-(Complex.I * (ωc : ℂ)) * ΨΘ u) := by
  constructor
  · rintro ⟨hY, hΘ, ⟨_, hY0, hΘ0, _, hdY1, hdΘ1⟩, hode⟩
    exact ⟨hY, hΘ, hY0, hΘ0, hdY1, hdΘ1, fun u hu ↦
      (linearOpL_transverse_eq_iff hgt3 ΨY ΨΘ (-(Complex.I * (ωc : ℂ))) u).mp (hode u hu)⟩
  · rintro ⟨hY, hΘ, hY0, hΘ0, hdY1, hdΘ1, hode⟩
    exact ⟨hY, hΘ, ⟨rfl, hY0, hΘ0, by simp, hdY1, hdΘ1⟩, fun u hu ↦
      (linearOpL_transverse_eq_iff hgt3 ΨY ΨΘ (-(Complex.I * (ωc : ℂ))) u).mpr (hode u hu)⟩

/-- **Fredholm Orthogonality Core Lemma**: for any critical adjoint eigenmode
$(0, \Psi_Y, \Psi_\Theta)$ and any $C^2$ profile $\Phi$ satisfying `SatisfiesPrimalBC nu`
($\tilde{\gamma}_1, \tilde{\gamma}_3 \neq 0$), $(i\omega_c - \mathcal{L})\Phi$ is orthogonal to
$\Psi$ under `gammaInner`. -/
theorem fredholm_orthogonality_core {kt1 kt2 gt1 gt3 nu Fc ωc : ℝ}
    (hgt1 : gt1 ≠ 0) (hgt3 : gt3 ≠ 0) {ΨY ΨΘ : ℝ → ℂ}
    (hadj : IsAdjointEigenmode kt1 kt2 gt1 gt3 nu Fc ωc ΨY ΨΘ)
    {Φ : RodProfile} (hΦ : ∀ i, ContDiff ℝ 2 (fun u ↦ Φ u i))
    (hbcΦ : SatisfiesPrimalBC nu Φ) :
    gammaInner gt1 gt3 (mkProfile 0 ΨY ΨΘ)
      (fun u i ↦ Complex.I * (ωc : ℂ) * Φ u i -
        linearOpL kt1 kt2 gt1 gt3 nu Fc Φ u i) = 0 := by
  let Ψ : RodProfile := mkProfile 0 ΨY ΨΘ
  rcases hadj with ⟨hΨY, hΨΘ, hbcΨ, hodeΨ⟩
  have hΨ : ∀ i, ContDiff ℝ 2 (fun u ↦ Ψ u i) := fun i ↦ by
    fin_cases i; exacts [contDiff_const, hΨY, hΨΘ]
  have hint1 : IntervalIntegrable
      (gammaInnerIntegrand gt1 gt3 Ψ ((Complex.I * (ωc : ℂ)) • Φ)) MeasureTheory.volume 0 1 :=
    intervalIntegrable_gammaInnerIntegrand_of_continuous gt1 gt3
      (fun i ↦ (hΨ i).continuous) (fun i ↦ continuous_const.mul (hΦ i).continuous)
  have hint2 := intervalIntegrable_gammaInnerIntegrand_of_continuous gt1 gt3
    (fun i ↦ (hΨ i).continuous) (continuous_linearOpL_components kt1 kt2 gt1 gt3 nu Fc hΦ)
  change gammaInner gt1 gt3 Ψ
      (((Complex.I * (ωc : ℂ)) • Φ) - linearOpL kt1 kt2 gt1 gt3 nu Fc Φ) = 0
  rw [gammaInner_sub_right gt1 gt3 Ψ _ _ hint1 hint2, gammaInner_smul_right,
    gammaInner_linearOpL_adjoint_duality hgt1 hgt3 hΨ hΦ hbcΨ hbcΦ]
  have hadj_eval : gammaInner gt1 gt3 (adjointOpL kt1 kt2 gt1 gt3 nu Fc Ψ) Φ =
      gammaInner gt1 gt3 (fun u i ↦ -(Complex.I * (ωc : ℂ)) * Ψ u i) Φ := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    have h0 := hodeΨ u hu 0; have h1 := hodeΨ u hu 1; have h2 := hodeΨ u hu 2
    simp only [gammaInnerIntegrand]; rw [h0, h1, h2]
  rw [hadj_eval, gammaInner_smul_left]
  have hc_ω : star (ωc : ℂ) = (ωc : ℂ) := Complex.conj_ofReal ωc
  have hc_I : star Complex.I = -Complex.I := Complex.conj_I
  have hstar : star (-(Complex.I * (ωc : ℂ))) = Complex.I * (ωc : ℂ) := by
    simp only [star_neg, star_mul, hc_I, hc_ω]; ring
  rw [hstar, sub_self]

/-- Transverse neutral beating component
$y^{(1)}(u, t) = \tilde{A} Y(u) e^{i\omega_c t} + \mathrm{c.c.}$ at the Hopf threshold. -/
noncomputable def neutralBeatingY (Atilde : ℂ) (ωc : ℝ) (Y : ℝ → ℂ) (u t : ℝ) : ℂ :=
  Atilde * Y u * Complex.exp (Complex.I * (ωc : ℂ) * (t : ℂ)) +
    star (Atilde * Y u * Complex.exp (Complex.I * (ωc : ℂ) * (t : ℂ)))

theorem neutralBeatingY_def (Atilde : ℂ) (ωc : ℝ) (Y : ℝ → ℂ) (u t : ℝ) :
    neutralBeatingY Atilde ωc Y u t =
      Atilde * Y u * Complex.exp (Complex.I * (ωc : ℂ) * (t : ℂ)) +
        star (Atilde * Y u * Complex.exp (Complex.I * (ωc : ℂ) * (t : ℂ))) := by rfl

/-- Angular neutral beating component
$\theta^{(1)}(u, t) = \tilde{A} \Theta(u) e^{i\omega_c t} + \mathrm{c.c.}$ at the Hopf threshold. -/
noncomputable def neutralBeatingTheta (Atilde : ℂ) (ωc : ℝ) (Θ : ℝ → ℂ) (u t : ℝ) : ℂ :=
  Atilde * Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (t : ℂ)) +
    star (Atilde * Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (t : ℂ)))

theorem neutralBeatingTheta_def (Atilde : ℂ) (ωc : ℝ) (Θ : ℝ → ℂ) (u t : ℝ) :
    neutralBeatingTheta Atilde ωc Θ u t =
      Atilde * Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (t : ℂ)) +
        star (Atilde * Θ u * Complex.exp (Complex.I * (ωc : ℂ) * (t : ℂ))) := by rfl

/-- Full 3-component neutral planar beating solution
$\xi(t, u) = (0, y^{(1)}(u, t), \theta^{(1)}(u, t))$ at the Hopf threshold. -/
noncomputable def neutralBeatingProfile (Atilde : ℂ) (ωc : ℝ) (Y Θ : ℝ → ℂ) (t : ℝ) :
    RodProfile :=
  mkProfile 0 (fun u ↦ neutralBeatingY Atilde ωc Y u t)
    (fun u ↦ neutralBeatingTheta Atilde ωc Θ u t)

theorem neutralBeatingProfile_def (Atilde : ℂ) (ωc : ℝ) (Y Θ : ℝ → ℂ) (t : ℝ) :
    neutralBeatingProfile Atilde ωc Y Θ t =
      mkProfile 0 (fun u ↦ neutralBeatingY Atilde ωc Y u t)
        (fun u ↦ neutralBeatingTheta Atilde ωc Θ u t) := by rfl

private theorem add_star_self_im (z : ℂ) : (z + star z).im = 0 := by simp

/-- `neutralBeatingY` is identically real-valued (`im = 0`). -/
@[simp]
theorem neutralBeatingY_im (Atilde : ℂ) (ωc : ℝ) (Y : ℝ → ℂ) (u t : ℝ) :
    (neutralBeatingY Atilde ωc Y u t).im = 0 := add_star_self_im _

/-- `neutralBeatingTheta` is identically real-valued (`im = 0`). -/
@[simp]
theorem neutralBeatingTheta_im (Atilde : ℂ) (ωc : ℝ) (Θ : ℝ → ℂ) (u t : ℝ) :
    (neutralBeatingTheta Atilde ωc Θ u t).im = 0 := add_star_self_im _

/-- Every component of `neutralBeatingProfile` is real-valued (`im = 0`). -/
@[simp]
theorem neutralBeatingProfile_im (Atilde : ℂ) (ωc : ℝ) (Y Θ : ℝ → ℂ) (t u : ℝ) (i : Fin 3) :
    (neutralBeatingProfile Atilde ωc Y Θ t u i).im = 0 := by
  fin_cases i <;> simp [neutralBeatingProfile]

/-- Under tip normalization $Y(1) = 1$, the transverse tip trajectory simplifies to
$\tilde{A} e^{i\omega_c t} + \mathrm{c.c.}$. -/
theorem neutralBeatingY_tip {Y : ℝ → ℂ} (hY1 : Y 1 = 1) (Atilde : ℂ) (ωc t : ℝ) :
    neutralBeatingY Atilde ωc Y 1 t =
      Atilde * Complex.exp (Complex.I * (ωc : ℂ) * (t : ℂ)) +
        star (Atilde * Complex.exp (Complex.I * (ωc : ℂ) * (t : ℂ))) := by
  simp [neutralBeatingY, hY1]

private theorem deriv_add_star {F : ℝ → ℂ} (hF : Differentiable ℝ F) (α : ℂ) :
    deriv (fun s ↦ α * F s + star (α * F s)) = fun u ↦ α * deriv F u + star (α * deriv F u) := by
  ext u
  have h1 : HasDerivAt (fun s ↦ α * F s) (α * deriv F u) u := (hF u).hasDerivAt.const_mul α
  have h2 : HasDerivAt (fun s ↦ α * F s + star (α * F s))
      (α * deriv F u + star (α * deriv F u)) u := h1.add h1.star
  exact h2.deriv

private theorem iteratedDeriv_two_add_star {F : ℝ → ℂ} (hF : ContDiff ℝ 2 F) (α : ℂ) (u : ℝ) :
    iteratedDeriv 2 (fun s ↦ α * F s + star (α * F s)) u =
      α * iteratedDeriv 2 F u + star (α * iteratedDeriv 2 F u) := by
  have hF0 : Differentiable ℝ F := hF.differentiable (by decide)
  have hF1 : Differentiable ℝ (deriv F) := (contDiff_one_deriv_of_two hF).differentiable one_ne_zero
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_add_star hF0 α,
    congrFun (deriv_add_star hF1 α) u, iteratedDeriv_succ, iteratedDeriv_one]

private theorem neutralBeatingProfile_eq_add_star (Atilde : ℂ) (ωc : ℝ) (Y Θ : ℝ → ℂ) (t : ℝ) :
    neutralBeatingProfile Atilde ωc Y Θ t =
      let α : ℂ := Atilde * Complex.exp (Complex.I * (ωc : ℂ) * (t : ℂ))
      fun u i ↦ α * mkProfile 0 Y Θ u i + star (α * mkProfile 0 Y Θ u i) := by
  ext u i; fin_cases i
  · simp [neutralBeatingProfile]
  · change neutralBeatingY Atilde ωc Y u t =
        Atilde * Complex.exp (Complex.I * (ωc : ℂ) * (t : ℂ)) * Y u +
          star (Atilde * Complex.exp (Complex.I * (ωc : ℂ) * (t : ℂ)) * Y u)
    simp only [neutralBeatingY_def, star_mul]; ring
  · change neutralBeatingTheta Atilde ωc Θ u t =
        Atilde * Complex.exp (Complex.I * (ωc : ℂ) * (t : ℂ)) * Θ u +
          star (Atilde * Complex.exp (Complex.I * (ωc : ℂ) * (t : ℂ)) * Θ u)
    simp only [neutralBeatingTheta_def, star_mul]; ring

private theorem linearOpL_add_star (kt1 kt2 gt1 gt3 nu Fc : ℝ) {Φ : RodProfile}
    (hΦ : ∀ i, ContDiff ℝ 2 (fun u ↦ Φ u i)) (α : ℂ) (u : ℝ) (i : Fin 3) :
    linearOpL kt1 kt2 gt1 gt3 nu Fc (fun s j ↦ α * Φ s j + star (α * Φ s j)) u i =
      α * linearOpL kt1 kt2 gt1 gt3 nu Fc Φ u i +
        star (α * linearOpL kt1 kt2 gt1 gt3 nu Fc Φ u i) := by
  have hc_kt1 : star (kt1 : ℂ) = (kt1 : ℂ) := Complex.conj_ofReal kt1
  have hc_kt2 : star (kt2 : ℂ) = (kt2 : ℂ) := Complex.conj_ofReal kt2
  have hc_gt1 : star (gt1 : ℂ) = (gt1 : ℂ) := Complex.conj_ofReal gt1
  have hc_gt3 : star (gt3 : ℂ) = (gt3 : ℂ) := Complex.conj_ofReal gt3
  have hc_nu : star (nu : ℂ) = (nu : ℂ) := Complex.conj_ofReal nu
  have hc_mu : star (anisoMu kt2 nu Fc : ℂ) = (anisoMu kt2 nu Fc : ℂ) := Complex.conj_ofReal _
  have h1_d := congrFun (deriv_add_star ((hΦ 1).differentiable (by decide)) α) u
  have h2_d := congrFun (deriv_add_star ((hΦ 2).differentiable (by decide)) α) u
  fin_cases i
  · change (gt1 : ℂ)⁻¹ *
        ((kt1 : ℂ) * iteratedDeriv 2 (fun s ↦ α * Φ s 0 + star (α * Φ s 0)) u) =
      α * ((gt1 : ℂ)⁻¹ * ((kt1 : ℂ) * iteratedDeriv 2 (fun s ↦ Φ s 0) u)) +
        star (α * ((gt1 : ℂ)⁻¹ * ((kt1 : ℂ) * iteratedDeriv 2 (fun s ↦ Φ s 0) u)))
    rw [iteratedDeriv_two_add_star (hΦ 0) α u]
    simp only [star_mul, star_inv₀, hc_gt1, hc_kt1]; ring
  · change (kt2 : ℂ) * iteratedDeriv 2 (fun s ↦ α * Φ s 1 + star (α * Φ s 1)) u -
        (anisoMu kt2 nu Fc : ℂ) * deriv (fun s ↦ α * Φ s 2 + star (α * Φ s 2)) u =
      α * ((kt2 : ℂ) * iteratedDeriv 2 (fun s ↦ Φ s 1) u -
          (anisoMu kt2 nu Fc : ℂ) * deriv (fun s ↦ Φ s 2) u) +
        star (α * ((kt2 : ℂ) * iteratedDeriv 2 (fun s ↦ Φ s 1) u -
          (anisoMu kt2 nu Fc : ℂ) * deriv (fun s ↦ Φ s 2) u))
    rw [iteratedDeriv_two_add_star (hΦ 1) α u, h2_d]
    simp only [star_mul, star_sub, hc_kt2, hc_mu]; ring
  · change (gt3 : ℂ)⁻¹ * (iteratedDeriv 2 (fun s ↦ α * Φ s 2 + star (α * Φ s 2)) u +
        (anisoMu kt2 nu Fc : ℂ) * (deriv (fun s ↦ α * Φ s 1 + star (α * Φ s 1)) u -
          (nu : ℂ) * (α * Φ u 2 + star (α * Φ u 2)))) =
      α * ((gt3 : ℂ)⁻¹ * (iteratedDeriv 2 (fun s ↦ Φ s 2) u +
          (anisoMu kt2 nu Fc : ℂ) * (deriv (fun s ↦ Φ s 1) u - (nu : ℂ) * Φ u 2))) +
        star (α * ((gt3 : ℂ)⁻¹ * (iteratedDeriv 2 (fun s ↦ Φ s 2) u +
          (anisoMu kt2 nu Fc : ℂ) * (deriv (fun s ↦ Φ s 1) u - (nu : ℂ) * Φ u 2))))
    rw [iteratedDeriv_two_add_star (hΦ 2) α u, h1_d]
    simp only [star_mul, star_inv₀, star_add, star_sub, hc_gt3, hc_mu, hc_nu]; ring

/-- Whenever $(Y, \Theta)$ is a critical primal eigenmode (`IsPrimalEigenmode`),
`neutralBeatingProfile Atilde ωc Y Θ` satisfies `SatisfiesPrimalBC nu` for all $t \in \mathbb{R}$
and solves the linearized Cosserat PDE $\partial_t \xi = \mathcal{L}\xi$ for all $u \in [0, 1]$
and $t \in \mathbb{R}$. -/
theorem neutralBeatingProfile_solves_linearized_pde {kt1 kt2 gt1 gt3 nu Fc ωc : ℝ}
    {Y Θ : ℝ → ℂ} (hm : IsPrimalEigenmode kt1 kt2 gt1 gt3 nu Fc ωc Y Θ)
    (Atilde : ℂ) (t : ℝ) :
    SatisfiesPrimalBC nu (neutralBeatingProfile Atilde ωc Y Θ t) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i,
        deriv (fun τ ↦ neutralBeatingProfile Atilde ωc Y Θ τ u i) t =
          linearOpL kt1 kt2 gt1 gt3 nu Fc (neutralBeatingProfile Atilde ωc Y Θ t) u i := by
  rcases hm with ⟨hY, hΘ, ⟨_, hY0', hΘ0', _, hdY1', hdΘ1'⟩, hode⟩
  have hdΘ1 : deriv Θ 1 = 0 := hdΘ1'
  let Φc : RodProfile := mkProfile 0 Y Θ
  let α : ℝ → ℂ := fun τ ↦ Atilde * Complex.exp (Complex.I * (ωc : ℂ) * (τ : ℂ))
  have hΦc : ∀ i, ContDiff ℝ 2 (fun u ↦ Φc u i) := fun i ↦ by
    fin_cases i; exacts [contDiff_const, hY, hΘ]
  have hc_nu : star (nu : ℂ) = (nu : ℂ) := Complex.conj_ofReal nu
  refine ⟨?_, ?_⟩
  · rw [neutralBeatingProfile_eq_add_star]
    refine ⟨by simp, by simp [hY0'], by simp [hΘ0'], ?_, ?_, ?_⟩
    · rw [congrFun (deriv_add_star ((hΦc 0).differentiable (by decide)) (α t)) 1]; simp [Φc]
    · rw [congrFun (deriv_add_star ((hΦc 1).differentiable (by decide)) (α t)) 1]
      have hd1 : deriv Y 1 = (nu : ℂ) * Θ 1 := sub_eq_zero.mp hdY1'
      change α t * deriv Y 1 + star (α t * deriv Y 1) -
          (nu : ℂ) * (α t * Θ 1 + star (α t * Θ 1)) = 0
      rw [hd1]; simp only [star_mul, hc_nu]; ring
    · rw [congrFun (deriv_add_star ((hΦc 2).differentiable (by decide)) (α t)) 1]
      change α t * deriv Θ 1 + star (α t * deriv Θ 1) = 0
      rw [hdΘ1]; simp
  · intro u hu i
    have hτ : (fun τ ↦ neutralBeatingProfile Atilde ωc Y Θ τ u i) =
        fun τ ↦ α τ * Φc u i + star (α τ * Φc u i) :=
      funext fun τ ↦ by rw [neutralBeatingProfile_eq_add_star]
    have hα_deriv : HasDerivAt (fun τ ↦ α τ * Φc u i)
        (α t * (Complex.I * (ωc : ℂ) * Φc u i)) t := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ Complex.I * (ωc : ℂ) * (τ : ℂ))
          (Complex.I * (ωc : ℂ)) t := by
        simpa using (hasDerivAt_id t).ofReal_comp.const_mul (Complex.I * (ωc : ℂ))
      have he := (((Complex.hasDerivAt_exp _).comp t hlin).const_mul Atilde).mul_const (Φc u i)
      have heq : (Atilde * (Complex.exp (Complex.I * (ωc : ℂ) * (t : ℂ)) *
            (Complex.I * (ωc : ℂ)))) * Φc u i =
          α t * (Complex.I * (ωc : ℂ) * Φc u i) := by dsimp [α]; ring
      rwa [heq] at he
    have hsum_deriv : HasDerivAt (fun τ ↦ α τ * Φc u i + star (α τ * Φc u i))
        (α t * (Complex.I * (ωc : ℂ) * Φc u i) +
          star (α t * (Complex.I * (ωc : ℂ) * Φc u i))) t :=
      hα_deriv.add hα_deriv.star
    rw [hτ, hsum_deriv.deriv, neutralBeatingProfile_eq_add_star,
      linearOpL_add_star kt1 kt2 gt1 gt3 nu Fc hΦc (α t) u i, hode u hu i]

end Papers.arxiv_2605_14702
