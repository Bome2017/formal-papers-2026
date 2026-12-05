module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahat Pandapotan Nainggolan, Julius Fergy
   Tiongson Rabago, Hirofumi Notsu, "Numerical methods for diffusion coefficient recovery",
   arXiv:2602.01656 (v1), https://arxiv.org/abs/2602.01656. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01656.ForwardProblem
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Continuity and Fréchet Differentiability of the Forward Map for `arxiv-2602.01656`

This module formalizes Section 2.2 (Continuity and differentiability of the forward map) of
Nainggolan, Rabago, and Notsu, *Numerical methods for diffusion coefficient recovery*
(`arXiv:2602.01656v1`).

## Main results

* `ccbmForm_forwardMap_sub_eq`, `ccbmForm_forwardMap_sub_eq₂`: weak-form increment identity
  `B(F(α + β) - F(α), v; α + β) = -(β ∇F(α), ∇v)_{0,Ω}` (`eq:weakform_increment`).
* `norm_forwardMap_sub_le`, `proposition_2_5_lipschitz`, `continuousAt_forwardMap`,
  `continuousOn_forwardMap`, `proposition_2_5_deriv_bound`: **Proposition 2.5**
  (`prop:continuity_operator_F`, `eq:lipschitzF`), proving Lipschitz continuity of `F` on `𝒜̄` with
  constant `C / αMin²` and the equivalent operator-norm bound `‖F'(α)‖ ≤ C / αMin²`.
* `forwardDeriv`, `forwardDeriv_spec`, `forwardDeriv_unique`, `existsUnique_forwardDeriv`,
  `norm_forwardDeriv_apply_le`, `norm_forwardDeriv_le`, `hasFDerivAt_forwardMap`,
  `proposition_2_6_first_derivative`, `forwardDerivFun`, `fderiv_forwardMap_eq`:
  **Proposition 2.6** (`prop:first_derivative_of_F`, `eq:first_derivative`,
  `eq:first_derivative_bound`), proving Fréchet differentiability of `F` on the open positive cone
  `{α | IsPosCoeff Ω α} ⊃ 𝒜̄` with unique weak-form characterization and uniform bound.
* `admissibleBoundary`, `feasibleDirections`, `remark_2_7_boundary_differentiable`:
  **Remark 2.7**, establishing Fréchet differentiability and uniform operator-norm boundedness of
  `F` at every boundary point `α ∈ ∂𝒜̄` (including restricted differentiability along `𝒜̄` and along
  the feasible direction cone `widetilde{𝒜}`).
* `ccbmForm_forwardDeriv_sub_eq`, `norm_forwardDeriv_sub_apply_le`, `norm_forwardDeriv_sub_le`:
  second-order increment identity (`eq:weakform_second_increment`) and Lipschitz continuity of `F'`
  with constant `4 (‖Q‖ + ‖f‖ + ‖g‖) / αMin³` (`main.tex:801`).
* `forwardSecondDeriv`, `forwardSecondDeriv_spec`, `forwardSecondDeriv_unique`,
  `existsUnique_forwardSecondDeriv`, `forwardSecondDeriv_symm`, `norm_forwardSecondDeriv_apply_le`,
  `proposition_2_8_second_derivative_bound`, `hasFDerivAt_forwardDerivFun`,
  `hasFDerivAt_fderiv_forwardMap`, `proposition_2_8_second_derivative`: **Proposition 2.8**
  (`prop:second_derivative`, `eq:second_derivative`, `eq:second_derivative_bound`), proving twice
  Fréchet differentiability of `F` with unique symmetric bilinear derivative and `O(αMin⁻³)` bound.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_01656

/-! ### 1. Perturbation Right-Hand Side Algebra and Increment Identity (`eq:weakform_increment`) -/

section IncrementIdentity

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Pointwise evaluation formula for `diffusionPerturbRhs`. -/
theorem diffusionPerturbRhs_apply (β : LInftyDomain Ω) (u v : ComplexH1 Ω) :
    diffusionPerturbRhs β u v = -(sesqOfRealBilin (diffusionRealForm β) u v) := by
  rw [diffusionPerturbRhs_def]; rfl

/-- Additivity of `diffusionPerturbRhs` in the coefficient perturbation `β`. -/
theorem diffusionPerturbRhs_add_left (β₁ β₂ : LInftyDomain Ω) (u v : ComplexH1 Ω) :
    diffusionPerturbRhs (β₁ + β₂) u v =
      diffusionPerturbRhs β₁ u v + diffusionPerturbRhs β₂ u v := by
  rw [diffusionPerturbRhs_apply, diffusionPerturbRhs_apply, diffusionPerturbRhs_apply]
  apply Complex.ext <;>
    simp only [Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
      sesqOfRealBilin_re, sesqOfRealBilin_im, diffusionRealForm_add] <;> ring

/-- Subtractivity of `diffusionPerturbRhs` in the coefficient perturbation `β`. -/
theorem diffusionPerturbRhs_sub_left (β₁ β₂ : LInftyDomain Ω) (u v : ComplexH1 Ω) :
    diffusionPerturbRhs (β₁ - β₂) u v =
      diffusionPerturbRhs β₁ u v - diffusionPerturbRhs β₂ u v := by
  rw [diffusionPerturbRhs_apply, diffusionPerturbRhs_apply, diffusionPerturbRhs_apply]
  apply Complex.ext <;>
    simp only [Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im,
      sesqOfRealBilin_re, sesqOfRealBilin_im, diffusionRealForm_sub] <;> ring

/-- Real scalar homogeneity of `diffusionPerturbRhs` in the coefficient perturbation `β`. -/
theorem diffusionPerturbRhs_smul_left (r : ℝ) (β : LInftyDomain Ω) (u v : ComplexH1 Ω) :
    diffusionPerturbRhs (r • β) u v = (r : ℂ) * diffusionPerturbRhs β u v := by
  rw [diffusionPerturbRhs_apply, diffusionPerturbRhs_apply]
  apply Complex.ext <;>
    simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, sesqOfRealBilin_re, sesqOfRealBilin_im,
      diffusionRealForm_smul] <;> ring

private theorem conjLinear_add_apply (φ₁ φ₂ : ComplexH1 Ω →L⋆[ℂ] ℂ) (v : ComplexH1 Ω) :
    (φ₁ + φ₂) v = φ₁ v + φ₂ v := rfl

/-- Additivity of `diffusionPerturbRhs` in the state argument `u`. -/
theorem diffusionPerturbRhs_add_right (β : LInftyDomain Ω) (u₁ u₂ v : ComplexH1 Ω) :
    diffusionPerturbRhs β (u₁ + u₂) v =
      diffusionPerturbRhs β u₁ v + diffusionPerturbRhs β u₂ v := by
  have h := congrArg (fun φ : ComplexH1 Ω →L⋆[ℂ] ℂ ↦ φ v)
    (map_add (sesqOfRealBilin (diffusionRealForm β)) u₁ u₂)
  change _ = sesqOfRealBilin _ u₁ v + sesqOfRealBilin _ u₂ v at h
  rw [diffusionPerturbRhs_apply, diffusionPerturbRhs_apply, diffusionPerturbRhs_apply, h]; ring

/-- Subtractivity of `diffusionPerturbRhs` in the state argument `u`. -/
theorem diffusionPerturbRhs_sub_right (β : LInftyDomain Ω) (u₁ u₂ v : ComplexH1 Ω) :
    diffusionPerturbRhs β (u₁ - u₂) v =
      diffusionPerturbRhs β u₁ v - diffusionPerturbRhs β u₂ v := by
  have h := congrArg (fun φ : ComplexH1 Ω →L⋆[ℂ] ℂ ↦ φ v)
    (map_sub (sesqOfRealBilin (diffusionRealForm β)) u₁ u₂)
  change _ = sesqOfRealBilin _ u₁ v - sesqOfRealBilin _ u₂ v at h
  rw [diffusionPerturbRhs_apply, diffusionPerturbRhs_apply, diffusionPerturbRhs_apply, h]; ring

/-- Real scalar homogeneity of `diffusionPerturbRhs` in the state argument `u`. -/
theorem diffusionPerturbRhs_smul_right (r : ℝ) (β : LInftyDomain Ω) (u v : ComplexH1 Ω) :
    diffusionPerturbRhs β (r • u) v = (r : ℂ) * diffusionPerturbRhs β u v := by
  have hsm : (r : ℝ) • u = (r : ℂ) • u := (algebraMap_smul ℂ r u).symm
  have h := congrArg (fun φ : ComplexH1 Ω →L⋆[ℂ] ℂ ↦ φ v)
    (map_smul (sesqOfRealBilin (diffusionRealForm β)) (r : ℂ) u)
  change _ = (r : ℂ) * sesqOfRealBilin _ u v at h
  rw [diffusionPerturbRhs_apply, diffusionPerturbRhs_apply, hsm, h]; ring

private lemma ccbmForm_add_left (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (b : W1InftyVec Ω) (c α : LInftyDomain Ω) (u₁ u₂ v : ComplexH1 Ω) :
    ccbmForm hd hΩ b c α (u₁ + u₂) v =
      ccbmForm hd hΩ b c α u₁ v + ccbmForm hd hΩ b c α u₂ v :=
  congrArg (fun φ : ComplexH1 Ω →L⋆[ℂ] ℂ ↦ φ v) (map_add (ccbmForm hd hΩ b c α) u₁ u₂)

private lemma ccbmForm_sub_left (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (b : W1InftyVec Ω) (c α : LInftyDomain Ω) (u₁ u₂ v : ComplexH1 Ω) :
    ccbmForm hd hΩ b c α (u₁ - u₂) v =
      ccbmForm hd hΩ b c α u₁ v - ccbmForm hd hΩ b c α u₂ v :=
  congrArg (fun φ : ComplexH1 Ω →L⋆[ℂ] ℂ ↦ φ v) (map_sub (ccbmForm hd hΩ b c α) u₁ u₂)

private lemma ccbmForm_real_smul_left (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (b : W1InftyVec Ω) (c α : LInftyDomain Ω) (r : ℝ) (u v : ComplexH1 Ω) :
    ccbmForm hd hΩ b c α (r • u) v = (r : ℂ) * ccbmForm hd hΩ b c α u v := by
  rw [show (r : ℝ) • u = (r : ℂ) • u from (algebraMap_smul ℂ r u).symm]
  exact congrArg (fun φ : ComplexH1 Ω →L⋆[ℂ] ℂ ↦ φ v) (map_smul (ccbmForm hd hΩ b c α) (r : ℂ) u)

/-- Two-point weak-form increment identity: for any uniformly positive `α₁, α₂ ∈ L^∞(Ω)`,
`B(F(α₁) - F(α₂), v; α₁) = -((α₁ - α₂) ∇F(α₂), ∇v)_{0,Ω}` for all `v ∈ H¹(Ω; ℂ)`. -/
theorem ccbmForm_forwardMap_sub_eq₂ (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c) (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    {α₁ α₂ : LInftyDomain Ω} (hα₁ : IsPosCoeff Ω α₁) (hα₂ : IsPosCoeff Ω α₂)
    (v : ComplexH1 Ω) :
    ccbmForm hd hΩ b c α₁
        (forwardMap hd hΩ hCoeff Q f g α₁ - forwardMap hd hΩ hCoeff Q f g α₂) v =
      diffusionPerturbRhs (α₁ - α₂) (forwardMap hd hΩ hCoeff Q f g α₂) v := by
  have h1 := forwardMap_isWeakSolution hd hΩ hCoeff Q f g hα₁ v
  have h2 := forwardMap_isWeakSolution hd hΩ hCoeff Q f g hα₂ v
  have hsub := eq_add_of_sub_eq
    (ccbmForm_sub_coeff hd hΩ b c α₁ α₂ (forwardMap hd hΩ hCoeff Q f g α₂) v)
  have hleft := ccbmForm_sub_left hd hΩ b c α₁
    (forwardMap hd hΩ hCoeff Q f g α₁) (forwardMap hd hΩ hCoeff Q f g α₂) v
  rw [hleft, h1, hsub, h2, diffusionPerturbRhs_apply]; ring

/-- **Weak-form increment identity (`eq:weakform_increment`, `main.tex:548-554`)**:
for uniformly positive `α` and `α + β`,
`B(F(α + β) - F(α), v; α + β) = -(β ∇F(α), ∇v)_{0,Ω}` for all `v ∈ H¹(Ω; ℂ)`. -/
theorem ccbmForm_forwardMap_sub_eq (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    {α β : LInftyDomain Ω} (hα : IsPosCoeff Ω α) (hαβ : IsPosCoeff Ω (α + β))
    (v : ComplexH1 Ω) :
    ccbmForm hd hΩ b c (α + β)
        (forwardMap hd hΩ hCoeff Q f g (α + β) - forwardMap hd hΩ hCoeff Q f g α) v =
      diffusionPerturbRhs β (forwardMap hd hΩ hCoeff Q f g α) v := by
  simpa only [add_sub_cancel_left] using
    ccbmForm_forwardMap_sub_eq₂ hd hΩ hCoeff Q f g hαβ hα v

end IncrementIdentity

/-! ### 2. Proposition 2.5 (`prop:continuity_operator_F`): Lipschitz Continuity of `F` -/

section ContinuityOfForwardMap

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Every element of the `L^∞`-closure `𝒜̄` satisfies `αMin ≤ α` a.e. in `Ω`. -/
theorem ae_ge_of_mem_admissibleClosure {αMin αMax : ℝ} {α : LInftyDomain Ω}
    (hmem : α ∈ admissibleClosure Ω αMin αMax) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α x := by
  have hsub : admissibleClosure Ω αMin αMax ⊆ admissibleBox Ω αMin αMax :=
    closure_minimal (fun γ hγ ↦ by
      change ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        αMin < γ x ∧ γ x < αMax at hγ
      filter_upwards [hγ] with x hx
      exact ⟨hx.1.le, hx.2.le⟩)
      (isClosed_admissibleBox Ω αMin αMax)
  have hbox : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      αMin ≤ α x ∧ α x ≤ αMax := hsub hmem
  filter_upwards [hbox] with x hx
  exact hx.1

/-- Every element of `𝒜` satisfies `αMin ≤ α` a.e. in `Ω`. -/
theorem ae_ge_of_mem_admissibleSet {αMin αMax : ℝ} {α : LInftyDomain Ω}
    (hmem : α ∈ admissibleSet Ω αMin αMax) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α x := by
  change ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
    αMin < α x ∧ α x < αMax at hmem
  filter_upwards [hmem] with x hx
  exact hx.1.le

private lemma ae_ge_half_of_norm_sub_lt {α α' : LInftyDomain Ω} {δ : ℝ}
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), δ ≤ α x)
    (hdist : ‖α' - α‖ < δ / 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), δ / 2 ≤ α' x := by
  filter_upwards [hα, ae_abs_le_norm_top (α' - α), Lp.coeFn_sub α' α] with x hx hnorm hsub
  rw [hsub, Pi.sub_apply, abs_le] at hnorm
  linarith [hnorm.1, hdist]

private lemma ae_ge_half_add_of_norm_lt {α β : LInftyDomain Ω} {δ : ℝ}
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), δ ≤ α x)
    (hβ : ‖β‖ < δ / 2) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), δ / 2 ≤ (α + β) x := by
  refine ae_ge_half_of_norm_sub_lt hα ?_
  rwa [add_sub_cancel_left]

/-- A priori bound for `forwardMap` at any coefficient satisfying `α ≥ δ > 0` a.e. -/
theorem norm_forwardMap_le_of_ae_ge (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin δ : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) {α : LInftyDomain Ω}
    (hδ : 0 < δ)
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), δ ≤ α x) :
    ‖forwardMap hd hΩ hCoeff Q f g α‖ ≤ (‖Q‖ + ‖f‖ + ‖g‖) / min αMin δ := by
  have hc₀ : 0 < min αMin δ := lt_min hCoeff.1 hδ
  have h1 := norm_le_of_coercive_eq hc₀ (ccbmForm_re_self_ge_min hd hΩ hCoeff hα)
    (forwardMap_isWeakSolution hd hΩ hCoeff Q f g ⟨δ, hδ, hα⟩)
  exact h1.trans (div_le_div_of_nonneg_right (norm_ccbmRhs_le Q f g) hc₀.le)

/-- Quantitative Lipschitz estimate for `forwardMap` on `{α | α ≥ δ a.e.}` for any `δ > 0`. -/
theorem norm_forwardMap_sub_le_of_ae_ge (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin δ : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) {α₁ α₂ : LInftyDomain Ω}
    (hδ : 0 < δ)
    (hα₁ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), δ ≤ α₁ x)
    (hα₂ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), δ ≤ α₂ x) :
    ‖forwardMap hd hΩ hCoeff Q f g α₁ - forwardMap hd hΩ hCoeff Q f g α₂‖ ≤
      (Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) / (min αMin δ) ^ 2) * ‖α₁ - α₂‖ := by
  set c₀ : ℝ := min αMin δ
  have hc₀ : 0 < c₀ := lt_min hCoeff.1 hδ
  have hpos₁ : IsPosCoeff Ω α₁ := ⟨δ, hδ, hα₁⟩
  have hpos₂ : IsPosCoeff Ω α₂ := ⟨δ, hδ, hα₂⟩
  have hle := norm_le_of_coercive_eq hc₀ (ccbmForm_re_self_ge_min hd hΩ hCoeff hα₁)
    (ccbmForm_forwardMap_sub_eq₂ hd hΩ hCoeff Q f g hpos₁ hpos₂)
  have hrhs := norm_diffusionPerturbRhs_le (α₁ - α₂) (forwardMap hd hΩ hCoeff Q f g α₂)
  have hu₂ := norm_forwardMap_le_of_ae_ge hd hΩ hCoeff Q f g hδ hα₂
  have hnum : ‖diffusionPerturbRhs (α₁ - α₂) (forwardMap hd hΩ hCoeff Q f g α₂)‖ ≤
      Real.sqrt 2 * ‖α₁ - α₂‖ * ((‖Q‖ + ‖f‖ + ‖g‖) / c₀) :=
    hrhs.trans (mul_le_mul_of_nonneg_left hu₂ (by positivity))
  calc
    ‖forwardMap hd hΩ hCoeff Q f g α₁ - forwardMap hd hΩ hCoeff Q f g α₂‖
      ≤ ‖diffusionPerturbRhs (α₁ - α₂) (forwardMap hd hΩ hCoeff Q f g α₂)‖ / c₀ := hle
    _ ≤ (Real.sqrt 2 * ‖α₁ - α₂‖ * ((‖Q‖ + ‖f‖ + ‖g‖) / c₀)) / c₀ :=
        div_le_div_of_nonneg_right hnum hc₀.le
    _ = (Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2) * ‖α₁ - α₂‖ := by ring

/-- Quantitative Lipschitz estimate (`eq:lipschitzF`) on `{α | α ≥ αMin a.e.}`:
`‖F(α₁) - F(α₂)‖_{1,Ω} ≤ (√2 (‖Q‖ + ‖f‖ + ‖g‖) / αMin²) ‖α₁ - α₂‖_{L^∞}`. -/
theorem norm_forwardMap_sub_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) {α₁ α₂ : LInftyDomain Ω}
    (hα₁ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α₁ x)
    (hα₂ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α₂ x) :
    ‖forwardMap hd hΩ hCoeff Q f g α₁ - forwardMap hd hΩ hCoeff Q f g α₂‖ ≤
      (Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) / αMin ^ 2) * ‖α₁ - α₂‖ := by
  simpa only [min_self] using
    norm_forwardMap_sub_le_of_ae_ge hd hΩ hCoeff Q f g hCoeff.1 hα₁ hα₂

/-- **Proposition 2.5 (`prop:continuity_operator_F`, `eq:lipschitzF`, `main.tex:524-532`)**:
the forward map `F : 𝒜̄ ⊂ L^∞(Ω) → H¹(Ω; ℂ)` is Lipschitz continuous with a positive constant
`C / αMin²` independent of `α₁, α₂ ∈ 𝒜̄`. -/
theorem proposition_2_5_lipschitz (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin αMax : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ α₁ ∈ admissibleClosure Ω αMin αMax, ∀ α₂ ∈ admissibleClosure Ω αMin αMax,
      ‖forwardMap hd hΩ hCoeff Q f g α₁ - forwardMap hd hΩ hCoeff Q f g α₂‖ ≤
        (C / αMin ^ 2) * ‖α₁ - α₂‖ := by
  refine ⟨Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) + 1, by positivity, fun α₁ h₁ α₂ h₂ ↦ ?_⟩
  have hlip := norm_forwardMap_sub_le hd hΩ hCoeff Q f g
    (ae_ge_of_mem_admissibleClosure h₁) (ae_ge_of_mem_admissibleClosure h₂)
  have hC : Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) / αMin ^ 2 ≤
      (Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) + 1) / αMin ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg αMin)
  exact hlip.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

/-- Continuity of `forwardMap` at every uniformly positive diffusion coefficient. -/
theorem continuousAt_forwardMap (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) {α : LInftyDomain Ω}
    (hα : IsPosCoeff Ω α) :
    ContinuousAt (forwardMap hd hΩ hCoeff Q f g) α := by
  obtain ⟨δ, hδ, hαδ⟩ := hα
  rw [Metric.continuousAt_iff]
  intro ε hε
  set L : ℝ := Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) / (min αMin (δ / 2)) ^ 2
  have hL : 0 ≤ L := by positivity
  refine ⟨min (δ / 2) (ε / (L + 1)), lt_min (half_pos hδ) (div_pos hε (by linarith)),
    fun α' hα' ↦ ?_⟩
  rw [dist_eq_norm] at hα' ⊢
  have hα'_ge : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), δ / 2 ≤ α' x :=
    ae_ge_half_of_norm_sub_lt hαδ (hα'.trans_le (min_le_left _ _))
  have hα_ge : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), δ / 2 ≤ α x :=
    hαδ.mono fun _ hx ↦ by linarith
  have hlip := norm_forwardMap_sub_le_of_ae_ge hd hΩ hCoeff Q f g (half_pos hδ) hα'_ge hα_ge
  have hlt : ‖α' - α‖ < ε / (L + 1) := hα'.trans_le (min_le_right _ _)
  have hL1 : 0 < L + 1 := by linarith
  calc
    ‖forwardMap hd hΩ hCoeff Q f g α' - forwardMap hd hΩ hCoeff Q f g α‖
      ≤ L * ‖α' - α‖ := hlip
    _ ≤ (L + 1) * ‖α' - α‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hlt hL1
    _ = ε := mul_div_cancel₀ ε hL1.ne'

/-- Continuity of `forwardMap` on the open positive cone `{α | IsPosCoeff Ω α}`. -/
theorem continuousOn_forwardMap (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) :
    ContinuousOn (forwardMap hd hΩ hCoeff Q f g) {α : LInftyDomain Ω | IsPosCoeff Ω α} :=
  fun _ hα ↦ (continuousAt_forwardMap hd hΩ hCoeff Q f g hα).continuousWithinAt

end ContinuityOfForwardMap

/-! ### 3. Proposition 2.6 (`prop:first_derivative_of_F`): First Fréchet Derivative of `F` -/

section FirstDerivative

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The first Fréchet derivative `F'(α) ∈ 𝓑(L^∞(Ω), H¹(Ω; ℂ))` of the forward map at a uniformly
positive coefficient `α`, defined as the continuous linear solver of
`B(u', v; α) = -(β ∇F(α), ∇v)_{0,Ω}` (`eq:first_derivative`, `main.tex:565-572`). -/
def forwardDeriv (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    (α : LInftyDomain Ω) (hα : IsPosCoeff Ω α) :
    LInftyDomain Ω →L[ℝ] ComplexH1 Ω :=
  let δ : ℝ := hα.choose
  have hδ : 0 < δ := hα.choose_spec.1
  have hαδ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), δ ≤ α x :=
    hα.choose_spec.2
  let c₀ : ℝ := min αMin δ
  have hc₀ : 0 < c₀ := lt_min hCoeff.1 hδ
  have hcoer : ∀ v : ComplexH1 Ω, c₀ * ‖v‖ ^ 2 ≤ (ccbmForm hd hΩ b c α v v).re :=
    ccbmForm_re_self_ge_min hd hΩ hCoeff hαδ
  let u : ComplexH1 Ω := forwardMap hd hΩ hCoeff Q f g α
  let toFun : LInftyDomain Ω → ComplexH1 Ω :=
    fun β ↦ solveSesqOfCoercive hc₀ hcoer (diffusionPerturbRhs β u)
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun β₁ β₂ ↦ by
        symm
        refine solveSesqOfCoercive_unique hc₀ hcoer fun v ↦ ?_
        rw [ccbmForm_add_left,
          solveSesqOfCoercive_spec hc₀ hcoer (diffusionPerturbRhs β₁ u) v,
          solveSesqOfCoercive_spec hc₀ hcoer (diffusionPerturbRhs β₂ u) v,
          diffusionPerturbRhs_add_left]
      map_smul' := fun r β ↦ by
        symm
        refine solveSesqOfCoercive_unique hc₀ hcoer fun v ↦ ?_
        rw [RingHom.id_apply, ccbmForm_real_smul_left,
          solveSesqOfCoercive_spec hc₀ hcoer (diffusionPerturbRhs β u) v,
          diffusionPerturbRhs_smul_left] }
    (Real.sqrt 2 * ‖u‖ / c₀)
    (fun β ↦ by
      have h1 := norm_le_of_coercive_eq hc₀ hcoer
        (solveSesqOfCoercive_spec hc₀ hcoer (diffusionPerturbRhs β u))
      have h2 := norm_diffusionPerturbRhs_le β u
      calc
        ‖toFun β‖ ≤ ‖diffusionPerturbRhs β u‖ / c₀ := h1
        _ ≤ (Real.sqrt 2 * ‖β‖ * ‖u‖) / c₀ := div_le_div_of_nonneg_right h2 hc₀.le
        _ = (Real.sqrt 2 * ‖u‖ / c₀) * ‖β‖ := by ring)

/-- Defining variational equation (`eq:first_derivative`) for `forwardDeriv`. -/
theorem forwardDeriv_spec (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) (β : LInftyDomain Ω) (v : ComplexH1 Ω) :
    ccbmForm hd hΩ b c α (forwardDeriv hd hΩ hCoeff Q f g α hα β) v =
      diffusionPerturbRhs β (forwardMap hd hΩ hCoeff Q f g α) v := by
  exact solveSesqOfCoercive_spec (lt_min hCoeff.1 hα.choose_spec.1)
    (ccbmForm_re_self_ge_min hd hΩ hCoeff hα.choose_spec.2)
    (diffusionPerturbRhs β (forwardMap hd hΩ hCoeff Q f g α)) v

/-- Uniqueness of the solution to the linearized variational equation (`eq:first_derivative`). -/
theorem forwardDeriv_unique (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    {Q : L2Domain Ω} {f g : HNegHalfBoundary Ω}
    {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) {β : LInftyDomain Ω} {u' : ComplexH1 Ω}
    (hu' : ∀ v : ComplexH1 Ω,
      ccbmForm hd hΩ b c α u' v = diffusionPerturbRhs β (forwardMap hd hΩ hCoeff Q f g α) v) :
    u' = forwardDeriv hd hΩ hCoeff Q f g α hα β :=
  solveSesqOfCoercive_unique (lt_min hCoeff.1 hα.choose_spec.1)
    (ccbmForm_re_self_ge_min hd hΩ hCoeff hα.choose_spec.2) hu'

/-- Existence and uniqueness for the linearized variational problem (`eq:first_derivative`). -/
theorem existsUnique_forwardDeriv (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) (β : LInftyDomain Ω) :
    ∃! u' : ComplexH1 Ω, ∀ v : ComplexH1 Ω,
      ccbmForm hd hΩ b c α u' v = diffusionPerturbRhs β (forwardMap hd hΩ hCoeff Q f g α) v :=
  ⟨forwardDeriv hd hΩ hCoeff Q f g α hα β, forwardDeriv_spec hd hΩ hCoeff Q f g hα β,
    fun _ hu' ↦ forwardDeriv_unique hd hΩ hCoeff hα hu'⟩

/-- Quantitative bound for `forwardDeriv` at any coefficient satisfying `α ≥ δ > 0` a.e. -/
theorem norm_forwardDeriv_apply_le_of_ae_ge (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin δ : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) {α : LInftyDomain Ω}
    (hδ : 0 < δ)
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), δ ≤ α x)
    (β : LInftyDomain Ω) :
    ‖forwardDeriv hd hΩ hCoeff Q f g α ⟨δ, hδ, hα⟩ β‖ ≤
      (Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) / (min αMin δ) ^ 2) * ‖β‖ := by
  set c₀ : ℝ := min αMin δ
  have hc₀ : 0 < c₀ := lt_min hCoeff.1 hδ
  have hle := norm_le_of_coercive_eq hc₀ (ccbmForm_re_self_ge_min hd hΩ hCoeff hα)
    (forwardDeriv_spec hd hΩ hCoeff Q f g ⟨δ, hδ, hα⟩ β)
  have hrhs := norm_diffusionPerturbRhs_le β (forwardMap hd hΩ hCoeff Q f g α)
  have hu := norm_forwardMap_le_of_ae_ge hd hΩ hCoeff Q f g hδ hα
  have hnum : ‖diffusionPerturbRhs β (forwardMap hd hΩ hCoeff Q f g α)‖ ≤
      Real.sqrt 2 * ‖β‖ * ((‖Q‖ + ‖f‖ + ‖g‖) / c₀) :=
    hrhs.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  calc
    ‖forwardDeriv hd hΩ hCoeff Q f g α ⟨δ, hδ, hα⟩ β‖
      ≤ ‖diffusionPerturbRhs β (forwardMap hd hΩ hCoeff Q f g α)‖ / c₀ := hle
    _ ≤ (Real.sqrt 2 * ‖β‖ * ((‖Q‖ + ‖f‖ + ‖g‖) / c₀)) / c₀ :=
        div_le_div_of_nonneg_right hnum hc₀.le
    _ = (Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2) * ‖β‖ := by ring

/-- Quantitative directional bound (`eq:first_derivative_bound`) for `forwardDeriv`:
for `α ≥ αMin` a.e., `‖F'(α) β‖_{1,Ω} ≤ (√2 (‖Q‖ + ‖f‖ + ‖g‖) / αMin²) ‖β‖_{L^∞}`. -/
theorem norm_forwardDeriv_apply_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) {α : LInftyDomain Ω}
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α x)
    (β : LInftyDomain Ω) :
    ‖forwardDeriv hd hΩ hCoeff Q f g α ⟨αMin, hCoeff.1, hα⟩ β‖ ≤
      (Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) / αMin ^ 2) * ‖β‖ := by
  simpa only [min_self] using
    norm_forwardDeriv_apply_le_of_ae_ge hd hΩ hCoeff Q f g hCoeff.1 hα β

/-- Operator-norm bound (`prop:continuity_operator_F`, second part, `main.tex:533-537`):
for `α ≥ αMin` a.e., `‖F'(α)‖ ≤ √2 (‖Q‖ + ‖f‖ + ‖g‖) / αMin²`. -/
theorem norm_forwardDeriv_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) {α : LInftyDomain Ω}
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α x) :
    ‖forwardDeriv hd hΩ hCoeff Q f g α ⟨αMin, hCoeff.1, hα⟩‖ ≤
      Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) / αMin ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_forwardDeriv_apply_le hd hΩ hCoeff Q f g hα)

/-- **Proposition 2.5 (`prop:continuity_operator_F`, operator-norm bound, `main.tex:533-537`)**:
there exists `C > 0` independent of `α ∈ 𝒜̄` such that `‖F'(α)‖ ≤ C / αMin²` for all `α ∈ 𝒜̄`. -/
theorem proposition_2_5_deriv_bound (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin αMax : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ α ∈ admissibleClosure Ω αMin αMax, ∀ hα : IsPosCoeff Ω α,
      ‖forwardDeriv hd hΩ hCoeff Q f g α hα‖ ≤ C / αMin ^ 2 := by
  refine ⟨Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) + 1, by positivity, fun α hmem _ ↦ ?_⟩
  have hbound := norm_forwardDeriv_le hd hΩ hCoeff Q f g (ae_ge_of_mem_admissibleClosure hmem)
  exact hbound.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg αMin))

/-- Quadratic remainder bound for the first Fréchet expansion of `forwardMap`:
when `α ≥ δ > 0` a.e. and `‖β‖ < δ / 2`,
`‖F(α + β) - F(α) - F'(α) β‖ ≤ (2 (‖Q‖ + ‖f‖ + ‖g‖) / (min αMin (δ / 2) * (min αMin δ)²)) ‖β‖²`. -/
theorem norm_forwardMap_sub_sub_forwardDeriv_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin δ : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    {α β : LInftyDomain Ω} (hδ : 0 < δ)
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), δ ≤ α x)
    (hβ : ‖β‖ < δ / 2) :
    ‖forwardMap hd hΩ hCoeff Q f g (α + β) - forwardMap hd hΩ hCoeff Q f g α -
        forwardDeriv hd hΩ hCoeff Q f g α ⟨δ, hδ, hα⟩ β‖ ≤
      (2 * (‖Q‖ + ‖f‖ + ‖g‖) / (min αMin (δ / 2) * (min αMin δ) ^ 2)) * ‖β‖ ^ 2 := by
  set c₀ : ℝ := min αMin δ
  set c₁ : ℝ := min αMin (δ / 2)
  have hc₀ : 0 < c₀ := lt_min hCoeff.1 hδ
  have hc₁ : 0 < c₁ := lt_min hCoeff.1 (half_pos hδ)
  have hαβ_ge : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), δ / 2 ≤ (α + β) x :=
    ae_ge_half_add_of_norm_lt hα hβ
  have hpos : IsPosCoeff Ω α := ⟨δ, hδ, hα⟩
  have hposβ : IsPosCoeff Ω (α + β) := ⟨δ / 2, half_pos hδ, hαβ_ge⟩
  set u' : ComplexH1 Ω := forwardDeriv hd hΩ hCoeff Q f g α hpos β
  have hrem_eq : ∀ v : ComplexH1 Ω,
      ccbmForm hd hΩ b c (α + β)
          (forwardMap hd hΩ hCoeff Q f g (α + β) - forwardMap hd hΩ hCoeff Q f g α - u') v =
        diffusionPerturbRhs β u' v := fun v ↦ by
    have hinc := ccbmForm_forwardMap_sub_eq hd hΩ hCoeff Q f g hpos hposβ v
    have hder := forwardDeriv_spec hd hΩ hCoeff Q f g hpos β v
    have hsub := ccbmForm_sub_coeff hd hΩ b c (α + β) α u' v
    rw [add_sub_cancel_left] at hsub
    have hdiff : ccbmForm hd hΩ b c (α + β)
        (forwardMap hd hΩ hCoeff Q f g (α + β) - forwardMap hd hΩ hCoeff Q f g α - u') v =
      ccbmForm hd hΩ b c (α + β)
          (forwardMap hd hΩ hCoeff Q f g (α + β) - forwardMap hd hΩ hCoeff Q f g α) v -
        ccbmForm hd hΩ b c (α + β) u' v := ccbmForm_sub_left hd hΩ b c (α + β) _ u' v
    rw [hdiff, hinc, ← hder, ← neg_sub, hsub, diffusionPerturbRhs_apply]
  have hle := norm_le_of_coercive_eq hc₁ (ccbmForm_re_self_ge_min hd hΩ hCoeff hαβ_ge) hrem_eq
  have hrhs := norm_diffusionPerturbRhs_le β u'
  have hu' := norm_forwardDeriv_apply_le_of_ae_ge hd hΩ hCoeff Q f g hδ hα β
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hnum : ‖diffusionPerturbRhs β u'‖ ≤
      (2 * (‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2) * ‖β‖ ^ 2 := by
    have hmul : Real.sqrt 2 * ‖β‖ * ((Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2) * ‖β‖) =
        (2 * (‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2) * ‖β‖ ^ 2 := by
      calc
        Real.sqrt 2 * ‖β‖ * ((Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2) * ‖β‖)
          = (Real.sqrt 2 * Real.sqrt 2) * ((‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2 * ‖β‖ ^ 2) := by ring
        _ = 2 * ((‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2 * ‖β‖ ^ 2) :=
            congrArg (· * ((‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2 * ‖β‖ ^ 2)) hsq2
        _ = (2 * (‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2) * ‖β‖ ^ 2 := by ring
    exact hrhs.trans ((mul_le_mul_of_nonneg_left hu' (by positivity)).trans_eq hmul)
  calc
    ‖forwardMap hd hΩ hCoeff Q f g (α + β) - forwardMap hd hΩ hCoeff Q f g α - u'‖
      ≤ ‖diffusionPerturbRhs β u'‖ / c₁ := hle
    _ ≤ ((2 * (‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2) * ‖β‖ ^ 2) / c₁ :=
        div_le_div_of_nonneg_right hnum hc₁.le
    _ = (2 * (‖Q‖ + ‖f‖ + ‖g‖) / (c₁ * c₀ ^ 2)) * ‖β‖ ^ 2 := by ring

private lemma hasFDerivAt_of_quadratic_remainder {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {x : E} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hrem : ∀ h : E, ‖h‖ < r → ‖f (x + h) - f x - f' h‖ ≤ M * ‖h‖ ^ 2) :
    HasFDerivAt f f' x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hM1 : 0 < M + 1 := by linarith
  rw [Metric.eventually_nhds_iff]
  refine ⟨min r (c / (M + 1)), lt_min hr (div_pos hc hM1), fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hhr : ‖h‖ < r := hh.trans_le (min_le_left _ _)
  have hhc : ‖h‖ ≤ c / (M + 1) := hh.le.trans (min_le_right _ _)
  have hMh : M * ‖h‖ ≤ c := by
    calc
      M * ‖h‖ ≤ (M + 1) * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
      _ ≤ (M + 1) * (c / (M + 1)) := mul_le_mul_of_nonneg_left hhc hM1.le
      _ = c := mul_div_cancel₀ c hM1.ne'
  calc
    ‖f (x + h) - f x - f' h‖
      ≤ M * ‖h‖ ^ 2 := hrem h hhr
    _ = (M * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hMh (norm_nonneg h)

/-- **Fréchet differentiability of `forwardMap`**: at every uniformly positive diffusion
coefficient `α`, `forwardMap` is Fréchet differentiable with derivative `forwardDeriv ... α hα`. -/
theorem hasFDerivAt_forwardMap (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) :
    HasFDerivAt (forwardMap hd hΩ hCoeff Q f g)
      (forwardDeriv hd hΩ hCoeff Q f g α hα) α := by
  obtain ⟨δ, hδ, hαδ⟩ := hα
  have hc₁ : 0 < min αMin (δ / 2) := lt_min hCoeff.1 (half_pos hδ)
  have hc₀ : 0 < min αMin δ := lt_min hCoeff.1 hδ
  exact hasFDerivAt_of_quadratic_remainder (half_pos hδ) (by positivity)
    (fun β hβ ↦ norm_forwardMap_sub_sub_forwardDeriv_le hd hΩ hCoeff Q f g hδ hαδ hβ)

/-- **Proposition 2.6 (`prop:first_derivative_of_F`, `eq:first_derivative`,
`eq:first_derivative_bound`, `main.tex:560-580`)**: for every `α ∈ 𝒜`, `F` is Fréchet
differentiable at `α`, `F'(α) β` uniquely solves `B(u', v; α) = -(β ∇F(α), ∇v)_{0,Ω}`, and
`‖F'(α) β‖_{1,Ω} ≤ (C / αMin²) ‖β‖_{L^∞}` for a positive constant `C` independent of `α` and `β`. -/
theorem proposition_2_6_first_derivative (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin αMax : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ α ∈ admissibleSet Ω αMin αMax,
      ∃ hα : IsPosCoeff Ω α,
        HasFDerivAt (forwardMap hd hΩ hCoeff Q f g)
          (forwardDeriv hd hΩ hCoeff Q f g α hα) α ∧
        (∀ β : LInftyDomain Ω,
          (∀ v : ComplexH1 Ω,
            ccbmForm hd hΩ b c α (forwardDeriv hd hΩ hCoeff Q f g α hα β) v =
              diffusionPerturbRhs β (forwardMap hd hΩ hCoeff Q f g α) v) ∧
          (∀ u' : ComplexH1 Ω,
            (∀ v : ComplexH1 Ω,
              ccbmForm hd hΩ b c α u' v =
                diffusionPerturbRhs β (forwardMap hd hΩ hCoeff Q f g α) v) →
            u' = forwardDeriv hd hΩ hCoeff Q f g α hα β) ∧
          ‖forwardDeriv hd hΩ hCoeff Q f g α hα β‖ ≤ (C / αMin ^ 2) * ‖β‖) := by
  refine ⟨Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) + 1, by positivity, fun α hmem ↦ ?_⟩
  have hge := ae_ge_of_mem_admissibleSet hmem
  refine ⟨⟨αMin, hCoeff.1, hge⟩, hasFDerivAt_forwardMap hd hΩ hCoeff Q f g ⟨αMin, hCoeff.1, hge⟩,
    fun β ↦ ⟨forwardDeriv_spec hd hΩ hCoeff Q f g ⟨αMin, hCoeff.1, hge⟩ β,
      fun _ hu' ↦ forwardDeriv_unique hd hΩ hCoeff ⟨αMin, hCoeff.1, hge⟩ hu', ?_⟩⟩
  have hbound := norm_forwardDeriv_apply_le hd hΩ hCoeff Q f g hge β
  have hC : Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) / αMin ^ 2 ≤
      (Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) + 1) / αMin ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg αMin)
  exact hbound.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg β))

/-- Totalized first Fréchet derivative map `α ↦ F'(α) ∈ 𝓑(L^∞(Ω), H¹(Ω; ℂ))`, equal to
`forwardDeriv` on `{α | IsPosCoeff Ω α}` and `0` outside. -/
def forwardDerivFun (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    (α : LInftyDomain Ω) : LInftyDomain Ω →L[ℝ] ComplexH1 Ω := by
  classical
  exact if h : IsPosCoeff Ω α then forwardDeriv hd hΩ hCoeff Q f g α h else 0

/-- Evaluation of `forwardDerivFun` on the open positive cone `{α | IsPosCoeff Ω α}`. -/
theorem forwardDerivFun_eq_of_isPosCoeff (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) :
    forwardDerivFun hd hΩ hCoeff Q f g α = forwardDeriv hd hΩ hCoeff Q f g α hα := by
  classical
  unfold forwardDerivFun
  simp only [hα, ↓reduceDIte]

/-- Identification of the Mathlib Fréchet derivative `fderiv ℝ (forwardMap ...)` with
`forwardDeriv` on the open positive cone `{α | IsPosCoeff Ω α}`. -/
theorem fderiv_forwardMap_eq (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) :
    fderiv ℝ (forwardMap hd hΩ hCoeff Q f g) α = forwardDeriv hd hΩ hCoeff Q f g α hα :=
  (hasFDerivAt_forwardMap hd hΩ hCoeff Q f g hα).fderiv

end FirstDerivative

/-! ### 4. Remark 2.7: Differentiability on the Admissible Boundary `∂𝒜̄` -/

section BoundaryDifferentiability

variable {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))

/-- Admissible boundary `∂𝒜 := 𝒜̄ \ 𝒜` (`main.tex:583`). -/
@[expose] def admissibleBoundary (αMin αMax : ℝ) : Set (LInftyDomain Ω) :=
  admissibleClosure Ω αMin αMax \ admissibleSet Ω αMin αMax

/-- Largest feasible direction cone `widetilde{𝒜}` at `α ∈ 𝒜̄`: directions `β ∈ L^∞(Ω)` such that
`α + t β ∈ 𝒜̄` for all sufficiently small `t > 0` (`main.tex:583-584`). -/
@[expose] def feasibleDirections (αMin αMax : ℝ) (α : LInftyDomain Ω) : Set (LInftyDomain Ω) :=
  {β : LInftyDomain Ω |
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) t₀, α + t • β ∈ admissibleClosure Ω αMin αMax}

/-- The zero direction is always feasible at any `α ∈ 𝒜̄`. -/
theorem zero_mem_feasibleDirections {αMin αMax : ℝ} {α : LInftyDomain Ω}
    (hα : α ∈ admissibleClosure Ω αMin αMax) :
    (0 : LInftyDomain Ω) ∈ feasibleDirections Ω αMin αMax α :=
  ⟨1, zero_lt_one, fun _ _ ↦ by simpa only [smul_zero, add_zero] using hα⟩

private lemma hasFDerivAt_add_left_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {x : E} (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun h ↦ f (x + h)) f' 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hf ⊢
  simpa only [zero_add, add_zero] using hf

/-- **Remark 2.7 (`main.tex:582-587`)**: at every boundary point `α ∈ ∂𝒜 := 𝒜̄ \ 𝒜` (for
`0 < αMin < αMax`), the forward map `F` is Fréchet differentiable at `α` (hence also
differentiable within `𝒜̄` and along the feasible direction cone `widetilde{𝒜}`), with a uniform
operator-norm bound `‖F'(α)‖ ≤ C / αMin²`. -/
theorem remark_2_7_boundary_differentiable (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin αMax : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c) (hαMax : αMin < αMax)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ α ∈ admissibleBoundary Ω αMin αMax,
      ∃ hα : IsPosCoeff Ω α,
        HasFDerivAt (forwardMap hd hΩ hCoeff Q f g)
          (forwardDeriv hd hΩ hCoeff Q f g α hα) α ∧
        HasFDerivWithinAt (forwardMap hd hΩ hCoeff Q f g)
          (forwardDeriv hd hΩ hCoeff Q f g α hα) (admissibleClosure Ω αMin αMax) α ∧
        HasFDerivWithinAt (fun β ↦ forwardMap hd hΩ hCoeff Q f g (α + β))
          (forwardDeriv hd hΩ hCoeff Q f g α hα) (feasibleDirections Ω αMin αMax α) 0 ∧
        ‖forwardDeriv hd hΩ hCoeff Q f g α hα‖ ≤ C / αMin ^ 2 := by
  refine ⟨Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) + 1, by positivity, fun α hmem ↦ ?_⟩
  have hpos : IsPosCoeff Ω α :=
    isPosCoeff_of_mem_admissibleClosure Ω hCoeff.1 hαMax
      (volume_lt_top_of_isBoundedLipschitzDomain hΩ) hmem.1
  have hfd := hasFDerivAt_forwardMap hd hΩ hCoeff Q f g hpos
  have hbound := norm_forwardDeriv_le hd hΩ hCoeff Q f g (ae_ge_of_mem_admissibleClosure hmem.1)
  refine ⟨hpos, hfd, hfd.hasFDerivWithinAt, (hasFDerivAt_add_left_zero hfd).hasFDerivWithinAt,
    hbound.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg αMin))⟩

end BoundaryDifferentiability

/-! ### 5. Second Increment Identity (`eq:weakform_second_increment`) and Lipschitz `F'` -/

section SecondIncrementAndLipschitzDeriv

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Two-point second-order increment identity: for uniformly positive `α₁, α₂ ∈ L^∞(Ω)` and any
`β, v`,
`B(F'(α₁) β - F'(α₂) β, v; α₁) = -(β ∇(F(α₁) - F(α₂)), ∇v) - ((α₁ - α₂) ∇(F'(α₂) β), ∇v)`. -/
theorem ccbmForm_forwardDeriv_sub_eq₂ (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    {α₁ α₂ : LInftyDomain Ω} (hα₁ : IsPosCoeff Ω α₁) (hα₂ : IsPosCoeff Ω α₂)
    (β : LInftyDomain Ω) (v : ComplexH1 Ω) :
    ccbmForm hd hΩ b c α₁
        (forwardDeriv hd hΩ hCoeff Q f g α₁ hα₁ β - forwardDeriv hd hΩ hCoeff Q f g α₂ hα₂ β) v =
      diffusionPerturbRhs β
        (forwardMap hd hΩ hCoeff Q f g α₁ - forwardMap hd hΩ hCoeff Q f g α₂) v +
      diffusionPerturbRhs (α₁ - α₂) (forwardDeriv hd hΩ hCoeff Q f g α₂ hα₂ β) v := by
  have h1 := forwardDeriv_spec hd hΩ hCoeff Q f g hα₁ β v
  have h2 := forwardDeriv_spec hd hΩ hCoeff Q f g hα₂ β v
  have hsub := eq_add_of_sub_eq
    (ccbmForm_sub_coeff hd hΩ b c α₁ α₂ (forwardDeriv hd hΩ hCoeff Q f g α₂ hα₂ β) v)
  have hleft := ccbmForm_sub_left hd hΩ b c α₁
    (forwardDeriv hd hΩ hCoeff Q f g α₁ hα₁ β) (forwardDeriv hd hΩ hCoeff Q f g α₂ hα₂ β) v
  have hrhs1 := diffusionPerturbRhs_sub_right β
    (forwardMap hd hΩ hCoeff Q f g α₁) (forwardMap hd hΩ hCoeff Q f g α₂) v
  have hrhs2 := diffusionPerturbRhs_apply (α₁ - α₂) (forwardDeriv hd hΩ hCoeff Q f g α₂ hα₂ β) v
  rw [hleft, h1, hsub, h2, hrhs1, hrhs2]
  ring

/-- **Second-order weak-form increment identity (`eq:weakform_second_increment`,
`main.tex:599-609`)**: for uniformly positive `α` and `α + β₁`,
`B(F'(α + β₁) β₂ - F'(α) β₂, v; α + β₁) = -(β₂ ∇(F(α + β₁) - F(α)), ∇v) - (β₁ ∇(F'(α) β₂), ∇v)`. -/
theorem ccbmForm_forwardDeriv_sub_eq (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    {α β₁ : LInftyDomain Ω} (hα : IsPosCoeff Ω α) (hαβ : IsPosCoeff Ω (α + β₁))
    (β₂ : LInftyDomain Ω) (v : ComplexH1 Ω) :
    ccbmForm hd hΩ b c (α + β₁)
        (forwardDeriv hd hΩ hCoeff Q f g (α + β₁) hαβ β₂ -
          forwardDeriv hd hΩ hCoeff Q f g α hα β₂) v =
      diffusionPerturbRhs β₂
        (forwardMap hd hΩ hCoeff Q f g (α + β₁) - forwardMap hd hΩ hCoeff Q f g α) v +
      diffusionPerturbRhs β₁ (forwardDeriv hd hΩ hCoeff Q f g α hα β₂) v := by
  simpa only [add_sub_cancel_left] using
    ccbmForm_forwardDeriv_sub_eq₂ hd hΩ hCoeff Q f g hαβ hα β₂ v

/-- Quantitative directional Lipschitz bound for `F'` on `{α | α ≥ δ a.e.}` for any `δ > 0`. -/
theorem norm_forwardDeriv_sub_apply_le_of_ae_ge (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin δ : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) {α₁ α₂ : LInftyDomain Ω}
    (hδ : 0 < δ)
    (hα₁ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), δ ≤ α₁ x)
    (hα₂ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), δ ≤ α₂ x)
    (β : LInftyDomain Ω) :
    ‖forwardDeriv hd hΩ hCoeff Q f g α₁ ⟨δ, hδ, hα₁⟩ β -
        forwardDeriv hd hΩ hCoeff Q f g α₂ ⟨δ, hδ, hα₂⟩ β‖ ≤
      (4 * (‖Q‖ + ‖f‖ + ‖g‖) / (min αMin δ) ^ 3) * ‖α₁ - α₂‖ * ‖β‖ := by
  set c₀ : ℝ := min αMin δ
  have hc₀ : 0 < c₀ := lt_min hCoeff.1 hδ
  have hpos₁ : IsPosCoeff Ω α₁ := ⟨δ, hδ, hα₁⟩
  have hpos₂ : IsPosCoeff Ω α₂ := ⟨δ, hδ, hα₂⟩
  set φ : ComplexH1 Ω →L⋆[ℂ] ℂ :=
    diffusionPerturbRhs β (forwardMap hd hΩ hCoeff Q f g α₁ - forwardMap hd hΩ hCoeff Q f g α₂) +
      diffusionPerturbRhs (α₁ - α₂) (forwardDeriv hd hΩ hCoeff Q f g α₂ hpos₂ β)
  have heq : ∀ v : ComplexH1 Ω,
      ccbmForm hd hΩ b c α₁
          (forwardDeriv hd hΩ hCoeff Q f g α₁ hpos₁ β -
            forwardDeriv hd hΩ hCoeff Q f g α₂ hpos₂ β) v = φ v :=
    fun v ↦ ccbmForm_forwardDeriv_sub_eq₂ hd hΩ hCoeff Q f g hpos₁ hpos₂ β v
  have hle := norm_le_of_coercive_eq hc₀ (ccbmForm_re_self_ge_min hd hΩ hCoeff hα₁) heq
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have ht1 : ‖diffusionPerturbRhs β
      (forwardMap hd hΩ hCoeff Q f g α₁ - forwardMap hd hΩ hCoeff Q f g α₂)‖ ≤
      (2 * (‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2) * ‖α₁ - α₂‖ * ‖β‖ := by
    have h1 := norm_diffusionPerturbRhs_le β
      (forwardMap hd hΩ hCoeff Q f g α₁ - forwardMap hd hΩ hCoeff Q f g α₂)
    have h2 := norm_forwardMap_sub_le_of_ae_ge hd hΩ hCoeff Q f g hδ hα₁ hα₂
    calc
      ‖diffusionPerturbRhs β
          (forwardMap hd hΩ hCoeff Q f g α₁ - forwardMap hd hΩ hCoeff Q f g α₂)‖
        ≤ Real.sqrt 2 * ‖β‖ *
            ‖forwardMap hd hΩ hCoeff Q f g α₁ - forwardMap hd hΩ hCoeff Q f g α₂‖ := h1
      _ ≤ Real.sqrt 2 * ‖β‖ * ((Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2) * ‖α₁ - α₂‖) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((Real.sqrt 2 * Real.sqrt 2) * (‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2) * ‖α₁ - α₂‖ * ‖β‖ := by ring
      _ = (2 * (‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2) * ‖α₁ - α₂‖ * ‖β‖ := by rw [hsq2]
  have ht2 : ‖diffusionPerturbRhs (α₁ - α₂) (forwardDeriv hd hΩ hCoeff Q f g α₂ hpos₂ β)‖ ≤
      (2 * (‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2) * ‖α₁ - α₂‖ * ‖β‖ := by
    have h1 := norm_diffusionPerturbRhs_le (α₁ - α₂) (forwardDeriv hd hΩ hCoeff Q f g α₂ hpos₂ β)
    have h2 := norm_forwardDeriv_apply_le_of_ae_ge hd hΩ hCoeff Q f g hδ hα₂ β
    calc
      ‖diffusionPerturbRhs (α₁ - α₂) (forwardDeriv hd hΩ hCoeff Q f g α₂ hpos₂ β)‖
        ≤ Real.sqrt 2 * ‖α₁ - α₂‖ * ‖forwardDeriv hd hΩ hCoeff Q f g α₂ hpos₂ β‖ := h1
      _ ≤ Real.sqrt 2 * ‖α₁ - α₂‖ * ((Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2) * ‖β‖) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((Real.sqrt 2 * Real.sqrt 2) * (‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2) * ‖α₁ - α₂‖ * ‖β‖ := by ring
      _ = (2 * (‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2) * ‖α₁ - α₂‖ * ‖β‖ := by rw [hsq2]
  have hφ : ‖φ‖ ≤ (4 * (‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2) * ‖α₁ - α₂‖ * ‖β‖ := by
    have htri := norm_add_le
      (diffusionPerturbRhs β (forwardMap hd hΩ hCoeff Q f g α₁ - forwardMap hd hΩ hCoeff Q f g α₂))
      (diffusionPerturbRhs (α₁ - α₂) (forwardDeriv hd hΩ hCoeff Q f g α₂ hpos₂ β))
    have hsum := add_le_add ht1 ht2
    calc
      ‖φ‖ ≤ (2 * (‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2) * ‖α₁ - α₂‖ * ‖β‖ +
            (2 * (‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2) * ‖α₁ - α₂‖ * ‖β‖ := htri.trans hsum
      _ = (4 * (‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2) * ‖α₁ - α₂‖ * ‖β‖ := by ring
  calc
    ‖forwardDeriv hd hΩ hCoeff Q f g α₁ hpos₁ β - forwardDeriv hd hΩ hCoeff Q f g α₂ hpos₂ β‖
      ≤ ‖φ‖ / c₀ := hle
    _ ≤ ((4 * (‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 2) * ‖α₁ - α₂‖ * ‖β‖) / c₀ :=
        div_le_div_of_nonneg_right hφ hc₀.le
    _ = (4 * (‖Q‖ + ‖f‖ + ‖g‖) / c₀ ^ 3) * ‖α₁ - α₂‖ * ‖β‖ := by ring

/-- **Lipschitz continuity of `F'` (`main.tex:801`)**, directional form:
for `α₁, α₂ ≥ αMin` a.e.,
`‖F'(α₁) β - F'(α₂) β‖_{1,Ω} ≤ (4 (‖Q‖ + ‖f‖ + ‖g‖) / αMin³) ‖α₁ - α₂‖_{L^∞} ‖β‖_{L^∞}`. -/
theorem norm_forwardDeriv_sub_apply_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) {α₁ α₂ : LInftyDomain Ω}
    (hα₁ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α₁ x)
    (hα₂ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α₂ x)
    (β : LInftyDomain Ω) :
    ‖forwardDeriv hd hΩ hCoeff Q f g α₁ ⟨αMin, hCoeff.1, hα₁⟩ β -
        forwardDeriv hd hΩ hCoeff Q f g α₂ ⟨αMin, hCoeff.1, hα₂⟩ β‖ ≤
      (4 * (‖Q‖ + ‖f‖ + ‖g‖) / αMin ^ 3) * ‖α₁ - α₂‖ * ‖β‖ := by
  simpa only [min_self] using
    norm_forwardDeriv_sub_apply_le_of_ae_ge hd hΩ hCoeff Q f g hCoeff.1 hα₁ hα₂ β

/-- **Lipschitz continuity of `F'`**, operator-norm form:
for `α₁, α₂ ≥ αMin` a.e.,
`‖F'(α₁) - F'(α₂)‖ ≤ (4 (‖Q‖ + ‖f‖ + ‖g‖) / αMin³) ‖α₁ - α₂‖_{L^∞}`. -/
theorem norm_forwardDeriv_sub_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) {α₁ α₂ : LInftyDomain Ω}
    (hα₁ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α₁ x)
    (hα₂ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α₂ x) :
    ‖forwardDeriv hd hΩ hCoeff Q f g α₁ ⟨αMin, hCoeff.1, hα₁⟩ -
        forwardDeriv hd hΩ hCoeff Q f g α₂ ⟨αMin, hCoeff.1, hα₂⟩‖ ≤
      (4 * (‖Q‖ + ‖f‖ + ‖g‖) / αMin ^ 3) * ‖α₁ - α₂‖ := by
  have hαMin : 0 < αMin := hCoeff.1
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun β ↦
    norm_forwardDeriv_sub_apply_le hd hΩ hCoeff Q f g hα₁ hα₂ β

end SecondIncrementAndLipschitzDeriv

/-! ### 6. Proposition 2.8 (`prop:second_derivative`): Second Fréchet Derivative of `F` -/

section SecondDerivative

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma sqrt2_mul_bound {A B M c x y : ℝ} (hy : 0 ≤ y)
    (h1 : A ≤ Real.sqrt 2 * y * B) (h2 : B ≤ (Real.sqrt 2 * M / c) * x) :
    A ≤ (2 * M / c) * x * y := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hmul : Real.sqrt 2 * y * ((Real.sqrt 2 * M / c) * x) = (2 * M / c) * x * y := by
    calc
      Real.sqrt 2 * y * ((Real.sqrt 2 * M / c) * x)
        = (Real.sqrt 2 * Real.sqrt 2) * (M / c * x * y) := by ring
      _ = 2 * (M / c * x * y) := congrArg (· * (M / c * x * y)) hsq2
      _ = (2 * M / c) * x * y := by ring
  have hy' : 0 ≤ Real.sqrt 2 * y := mul_nonneg (Real.sqrt_nonneg 2) hy
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 hy').trans_eq hmul)

private def forwardSecondDerivToFun (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    (α : LInftyDomain Ω) (hα : IsPosCoeff Ω α) (β₁ β₂ : LInftyDomain Ω) : ComplexH1 Ω :=
  solveSesqOfCoercive (lt_min hCoeff.1 hα.choose_spec.1)
    (ccbmForm_re_self_ge_min hd hΩ hCoeff hα.choose_spec.2)
    (diffusionPerturbRhs β₂ (forwardDeriv hd hΩ hCoeff Q f g α hα β₁) +
      diffusionPerturbRhs β₁ (forwardDeriv hd hΩ hCoeff Q f g α hα β₂))

private theorem forwardSecondDerivToFun_spec (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) (β₁ β₂ : LInftyDomain Ω) (v : ComplexH1 Ω) :
    ccbmForm hd hΩ b c α (forwardSecondDerivToFun hd hΩ hCoeff Q f g α hα β₁ β₂) v =
      diffusionPerturbRhs β₂ (forwardDeriv hd hΩ hCoeff Q f g α hα β₁) v +
      diffusionPerturbRhs β₁ (forwardDeriv hd hΩ hCoeff Q f g α hα β₂) v :=
  solveSesqOfCoercive_spec (lt_min hCoeff.1 hα.choose_spec.1)
    (ccbmForm_re_self_ge_min hd hΩ hCoeff hα.choose_spec.2) _ v

private theorem forwardSecondDerivToFun_unique (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    {Q : L2Domain Ω} {f g : HNegHalfBoundary Ω}
    {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) {β₁ β₂ : LInftyDomain Ω} {u'' : ComplexH1 Ω}
    (hu'' : ∀ v : ComplexH1 Ω,
      ccbmForm hd hΩ b c α u'' v =
        diffusionPerturbRhs β₂ (forwardDeriv hd hΩ hCoeff Q f g α hα β₁) v +
        diffusionPerturbRhs β₁ (forwardDeriv hd hΩ hCoeff Q f g α hα β₂) v) :
    u'' = forwardSecondDerivToFun hd hΩ hCoeff Q f g α hα β₁ β₂ :=
  solveSesqOfCoercive_unique (lt_min hCoeff.1 hα.choose_spec.1)
    (ccbmForm_re_self_ge_min hd hΩ hCoeff hα.choose_spec.2) hu''

private theorem norm_forwardSecondDeriv_of_spec (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin δ : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    {α : LInftyDomain Ω} (hδ : 0 < δ)
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), δ ≤ α x)
    (hpos : IsPosCoeff Ω α) (β₁ β₂ : LInftyDomain Ω) (u'' : ComplexH1 Ω)
    (hspec : ∀ v : ComplexH1 Ω,
      ccbmForm hd hΩ b c α u'' v =
        (diffusionPerturbRhs β₂ (forwardDeriv hd hΩ hCoeff Q f g α hpos β₁) +
          diffusionPerturbRhs β₁ (forwardDeriv hd hΩ hCoeff Q f g α hpos β₂)) v) :
    ‖u''‖ ≤ (4 * (‖Q‖ + ‖f‖ + ‖g‖) / (min αMin δ) ^ 3) * ‖β₁‖ * ‖β₂‖ := by
  have hc₀ : 0 < min αMin δ := lt_min hCoeff.1 hδ
  have hle := norm_le_of_coercive_eq hc₀ (ccbmForm_re_self_ge_min hd hΩ hCoeff hα) hspec
  have heq : forwardDeriv hd hΩ hCoeff Q f g α hpos =
      forwardDeriv hd hΩ hCoeff Q f g α ⟨δ, hδ, hα⟩ := rfl
  have hd1 : ‖forwardDeriv hd hΩ hCoeff Q f g α hpos β₁‖ ≤
      (Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) / (min αMin δ) ^ 2) * ‖β₁‖ := by
    rw [heq]
    exact norm_forwardDeriv_apply_le_of_ae_ge hd hΩ hCoeff Q f g hδ hα β₁
  have hd2 : ‖forwardDeriv hd hΩ hCoeff Q f g α hpos β₂‖ ≤
      (Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) / (min αMin δ) ^ 2) * ‖β₂‖ := by
    rw [heq]
    exact norm_forwardDeriv_apply_le_of_ae_ge hd hΩ hCoeff Q f g hδ hα β₂
  have ht1 : ‖diffusionPerturbRhs β₂ (forwardDeriv hd hΩ hCoeff Q f g α hpos β₁)‖ ≤
      (2 * (‖Q‖ + ‖f‖ + ‖g‖) / (min αMin δ) ^ 2) * ‖β₁‖ * ‖β₂‖ :=
    sqrt2_mul_bound (norm_nonneg β₂) (norm_diffusionPerturbRhs_le _ _) hd1
  have ht2 : ‖diffusionPerturbRhs β₁ (forwardDeriv hd hΩ hCoeff Q f g α hpos β₂)‖ ≤
      (2 * (‖Q‖ + ‖f‖ + ‖g‖) / (min αMin δ) ^ 2) * ‖β₁‖ * ‖β₂‖ := by
    have h := sqrt2_mul_bound (norm_nonneg β₁) (norm_diffusionPerturbRhs_le _ _) hd2
    linarith
  have htri := norm_add_le
    (diffusionPerturbRhs β₂ (forwardDeriv hd hΩ hCoeff Q f g α hpos β₁))
    (diffusionPerturbRhs β₁ (forwardDeriv hd hΩ hCoeff Q f g α hpos β₂))
  have hrhs : ‖diffusionPerturbRhs β₂ (forwardDeriv hd hΩ hCoeff Q f g α hpos β₁) +
      diffusionPerturbRhs β₁ (forwardDeriv hd hΩ hCoeff Q f g α hpos β₂)‖ ≤
      (4 * (‖Q‖ + ‖f‖ + ‖g‖) / (min αMin δ) ^ 2) * ‖β₁‖ * ‖β₂‖ :=
    (htri.trans (add_le_add ht1 ht2)).trans_eq (by ring)
  calc
    ‖u''‖ ≤ ‖diffusionPerturbRhs β₂ (forwardDeriv hd hΩ hCoeff Q f g α hpos β₁) +
        diffusionPerturbRhs β₁ (forwardDeriv hd hΩ hCoeff Q f g α hpos β₂)‖ / min αMin δ := hle
    _ ≤ ((4 * (‖Q‖ + ‖f‖ + ‖g‖) / (min αMin δ) ^ 2) * ‖β₁‖ * ‖β₂‖) / min αMin δ :=
        div_le_div_of_nonneg_right hrhs hc₀.le
    _ = (4 * (‖Q‖ + ‖f‖ + ‖g‖) / (min αMin δ) ^ 3) * ‖β₁‖ * ‖β₂‖ := by ring

private theorem forwardSecondDerivToFun_add (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    (α : LInftyDomain Ω) (hα : IsPosCoeff Ω α) (β₁ β₂ β₂' : LInftyDomain Ω) :
    forwardSecondDerivToFun hd hΩ hCoeff Q f g α hα β₁ (β₂ + β₂') =
      forwardSecondDerivToFun hd hΩ hCoeff Q f g α hα β₁ β₂ +
        forwardSecondDerivToFun hd hΩ hCoeff Q f g α hα β₁ β₂' := by
  symm
  refine forwardSecondDerivToFun_unique hd hΩ hCoeff hα fun v ↦ ?_
  have hL := (ccbmForm_add_left hd hΩ b c α _ _ v).trans
    (congrArg₂ (· + ·)
      (forwardSecondDerivToFun_spec hd hΩ hCoeff Q f g hα β₁ β₂ v)
      (forwardSecondDerivToFun_spec hd hΩ hCoeff Q f g hα β₁ β₂' v))
  have hR₁ := diffusionPerturbRhs_add_left β₂ β₂'
    (forwardDeriv hd hΩ hCoeff Q f g α hα β₁) v
  have hR₂ := (congrArg (fun w ↦ diffusionPerturbRhs β₁ w v)
    (map_add (forwardDeriv hd hΩ hCoeff Q f g α hα) β₂ β₂')).trans
    (diffusionPerturbRhs_add_right β₁ _ _ v)
  exact hL.trans ((add_add_add_comm _ _ _ _).trans (congrArg₂ (· + ·) hR₁.symm hR₂.symm))

private theorem forwardSecondDerivToFun_smul (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    (α : LInftyDomain Ω) (hα : IsPosCoeff Ω α) (β₁ : LInftyDomain Ω)
    (r : ℝ) (β₂ : LInftyDomain Ω) :
    forwardSecondDerivToFun hd hΩ hCoeff Q f g α hα β₁ (r • β₂) =
      r • forwardSecondDerivToFun hd hΩ hCoeff Q f g α hα β₁ β₂ := by
  symm
  refine forwardSecondDerivToFun_unique hd hΩ hCoeff hα fun v ↦ ?_
  have hL := (ccbmForm_real_smul_left hd hΩ b c α r _ v).trans
    (congrArg ((r : ℂ) * ·)
      (forwardSecondDerivToFun_spec hd hΩ hCoeff Q f g hα β₁ β₂ v))
  have hR₁ := diffusionPerturbRhs_smul_left r β₂
    (forwardDeriv hd hΩ hCoeff Q f g α hα β₁) v
  have hR₂ := (congrArg (fun w ↦ diffusionPerturbRhs β₁ w v)
    (map_smul (forwardDeriv hd hΩ hCoeff Q f g α hα) r β₂)).trans
    (diffusionPerturbRhs_smul_right r β₁ _ v)
  exact hL.trans ((mul_add _ _ _).trans (congrArg₂ (· + ·) hR₁.symm hR₂.symm))

private def forwardSecondDerivInner (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    (α : LInftyDomain Ω) (hα : IsPosCoeff Ω α) (β₁ : LInftyDomain Ω) :
    LInftyDomain Ω →L[ℝ] ComplexH1 Ω :=
  LinearMap.mkContinuous
    { toFun := forwardSecondDerivToFun hd hΩ hCoeff Q f g α hα β₁
      map_add' := forwardSecondDerivToFun_add hd hΩ hCoeff Q f g α hα β₁
      map_smul' := fun r β₂ ↦ by
        rw [RingHom.id_apply]
        exact forwardSecondDerivToFun_smul hd hΩ hCoeff Q f g α hα β₁ r β₂ }
    ((4 * (‖Q‖ + ‖f‖ + ‖g‖) / (min αMin hα.choose) ^ 3) * ‖β₁‖)
    (fun β₂ ↦ norm_forwardSecondDeriv_of_spec hd hΩ hCoeff Q f g hα.choose_spec.1
      hα.choose_spec.2 hα β₁ β₂ _ (forwardSecondDerivToFun_spec hd hΩ hCoeff Q f g hα β₁ β₂))

private theorem forwardSecondDerivInner_spec (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) (β₁ β₂ : LInftyDomain Ω) (v : ComplexH1 Ω) :
    ccbmForm hd hΩ b c α (forwardSecondDerivInner hd hΩ hCoeff Q f g α hα β₁ β₂) v =
      diffusionPerturbRhs β₂ (forwardDeriv hd hΩ hCoeff Q f g α hα β₁) v +
      diffusionPerturbRhs β₁ (forwardDeriv hd hΩ hCoeff Q f g α hα β₂) v :=
  forwardSecondDerivToFun_spec hd hΩ hCoeff Q f g hα β₁ β₂ v

private theorem forwardSecondDerivInner_unique (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    {Q : L2Domain Ω} {f g : HNegHalfBoundary Ω}
    {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) {β₁ β₂ : LInftyDomain Ω} {u'' : ComplexH1 Ω}
    (hu'' : ∀ v : ComplexH1 Ω,
      ccbmForm hd hΩ b c α u'' v =
        diffusionPerturbRhs β₂ (forwardDeriv hd hΩ hCoeff Q f g α hα β₁) v +
        diffusionPerturbRhs β₁ (forwardDeriv hd hΩ hCoeff Q f g α hα β₂) v) :
    u'' = forwardSecondDerivInner hd hΩ hCoeff Q f g α hα β₁ β₂ :=
  forwardSecondDerivToFun_unique hd hΩ hCoeff hα hu''

private theorem norm_forwardSecondDerivInner_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    (α : LInftyDomain Ω) (hα : IsPosCoeff Ω α) (β₁ : LInftyDomain Ω) :
    ‖forwardSecondDerivInner hd hΩ hCoeff Q f g α hα β₁‖ ≤
      (4 * (‖Q‖ + ‖f‖ + ‖g‖) / (min αMin hα.choose) ^ 3) * ‖β₁‖ := by
  have hc₀ : 0 < min αMin hα.choose := lt_min hCoeff.1 hα.choose_spec.1
  unfold forwardSecondDerivInner
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

private theorem forwardSecondDerivInner_add (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    (α : LInftyDomain Ω) (hα : IsPosCoeff Ω α) (β₁ β₁' : LInftyDomain Ω) :
    forwardSecondDerivInner hd hΩ hCoeff Q f g α hα (β₁ + β₁') =
      forwardSecondDerivInner hd hΩ hCoeff Q f g α hα β₁ +
        forwardSecondDerivInner hd hΩ hCoeff Q f g α hα β₁' := by
  refine ContinuousLinearMap.ext fun β₂ ↦ ?_
  symm
  refine forwardSecondDerivInner_unique hd hΩ hCoeff hα fun v ↦ ?_
  have hL := (ccbmForm_add_left hd hΩ b c α _ _ v).trans
    (congrArg₂ (· + ·)
      (forwardSecondDerivInner_spec hd hΩ hCoeff Q f g hα β₁ β₂ v)
      (forwardSecondDerivInner_spec hd hΩ hCoeff Q f g hα β₁' β₂ v))
  have hR₁ := (congrArg (fun w ↦ diffusionPerturbRhs β₂ w v)
    (map_add (forwardDeriv hd hΩ hCoeff Q f g α hα) β₁ β₁')).trans
    (diffusionPerturbRhs_add_right β₂ _ _ v)
  have hR₂ := diffusionPerturbRhs_add_left β₁ β₁'
    (forwardDeriv hd hΩ hCoeff Q f g α hα β₂) v
  exact hL.trans ((add_add_add_comm _ _ _ _).trans (congrArg₂ (· + ·) hR₁.symm hR₂.symm))

private theorem forwardSecondDerivInner_smul (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    (α : LInftyDomain Ω) (hα : IsPosCoeff Ω α) (r : ℝ) (β₁ : LInftyDomain Ω) :
    forwardSecondDerivInner hd hΩ hCoeff Q f g α hα (r • β₁) =
      r • forwardSecondDerivInner hd hΩ hCoeff Q f g α hα β₁ := by
  refine ContinuousLinearMap.ext fun β₂ ↦ ?_
  symm
  refine forwardSecondDerivInner_unique hd hΩ hCoeff hα fun v ↦ ?_
  have hL := (ccbmForm_real_smul_left hd hΩ b c α r _ v).trans
    (congrArg ((r : ℂ) * ·)
      (forwardSecondDerivInner_spec hd hΩ hCoeff Q f g hα β₁ β₂ v))
  have hR₁ := (congrArg (fun w ↦ diffusionPerturbRhs β₂ w v)
    (map_smul (forwardDeriv hd hΩ hCoeff Q f g α hα) r β₁)).trans
    (diffusionPerturbRhs_smul_right r β₂ _ v)
  have hR₂ := diffusionPerturbRhs_smul_left r β₁
    (forwardDeriv hd hΩ hCoeff Q f g α hα β₂) v
  exact hL.trans ((mul_add _ _ _).trans (congrArg₂ (· + ·) hR₁.symm hR₂.symm))

/-- The second Fréchet derivative `F''(α) ∈ 𝓑(L^∞(Ω), 𝓑(L^∞(Ω), H¹(Ω; ℂ)))` of the forward map at
a uniformly positive coefficient `α`, defined as the continuous bilinear solver of
`B(u'', v; α) = -(β₂ ∇(F'(α) β₁), ∇v) - (β₁ ∇(F'(α) β₂), ∇v)` (`eq:second_derivative`,
`main.tex:621-629`). -/
def forwardSecondDeriv (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    (α : LInftyDomain Ω) (hα : IsPosCoeff Ω α) :
    LInftyDomain Ω →L[ℝ] LInftyDomain Ω →L[ℝ] ComplexH1 Ω :=
  LinearMap.mkContinuous
    { toFun := forwardSecondDerivInner hd hΩ hCoeff Q f g α hα
      map_add' := forwardSecondDerivInner_add hd hΩ hCoeff Q f g α hα
      map_smul' := fun r β₁ ↦ by
        rw [RingHom.id_apply]
        exact forwardSecondDerivInner_smul hd hΩ hCoeff Q f g α hα r β₁ }
    (4 * (‖Q‖ + ‖f‖ + ‖g‖) / (min αMin hα.choose) ^ 3)
    (fun β₁ ↦ norm_forwardSecondDerivInner_le hd hΩ hCoeff Q f g α hα β₁)

/-- Defining variational equation (`eq:second_derivative`) for `forwardSecondDeriv`. -/
theorem forwardSecondDeriv_spec (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) (β₁ β₂ : LInftyDomain Ω) (v : ComplexH1 Ω) :
    ccbmForm hd hΩ b c α (forwardSecondDeriv hd hΩ hCoeff Q f g α hα β₁ β₂) v =
      diffusionPerturbRhs β₂ (forwardDeriv hd hΩ hCoeff Q f g α hα β₁) v +
      diffusionPerturbRhs β₁ (forwardDeriv hd hΩ hCoeff Q f g α hα β₂) v :=
  forwardSecondDerivInner_spec hd hΩ hCoeff Q f g hα β₁ β₂ v

/-- Uniqueness of the solution to the second-order variational equation (`eq:second_derivative`). -/
theorem forwardSecondDeriv_unique (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    {Q : L2Domain Ω} {f g : HNegHalfBoundary Ω}
    {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) {β₁ β₂ : LInftyDomain Ω} {u'' : ComplexH1 Ω}
    (hu'' : ∀ v : ComplexH1 Ω,
      ccbmForm hd hΩ b c α u'' v =
        diffusionPerturbRhs β₂ (forwardDeriv hd hΩ hCoeff Q f g α hα β₁) v +
        diffusionPerturbRhs β₁ (forwardDeriv hd hΩ hCoeff Q f g α hα β₂) v) :
    u'' = forwardSecondDeriv hd hΩ hCoeff Q f g α hα β₁ β₂ :=
  forwardSecondDerivInner_unique hd hΩ hCoeff hα hu''

/-- Existence and uniqueness for the second-order variational problem (`eq:second_derivative`). -/
theorem existsUnique_forwardSecondDeriv (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) (β₁ β₂ : LInftyDomain Ω) :
    ∃! u'' : ComplexH1 Ω, ∀ v : ComplexH1 Ω,
      ccbmForm hd hΩ b c α u'' v =
        diffusionPerturbRhs β₂ (forwardDeriv hd hΩ hCoeff Q f g α hα β₁) v +
        diffusionPerturbRhs β₁ (forwardDeriv hd hΩ hCoeff Q f g α hα β₂) v :=
  ⟨forwardSecondDeriv hd hΩ hCoeff Q f g α hα β₁ β₂,
    forwardSecondDeriv_spec hd hΩ hCoeff Q f g hα β₁ β₂,
    fun _ hu'' ↦ forwardSecondDeriv_unique hd hΩ hCoeff hα hu''⟩

/-- Symmetry of the second Fréchet derivative: `F''(α)[β₁, β₂] = F''(α)[β₂, β₁]`. -/
theorem forwardSecondDeriv_symm (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) (β₁ β₂ : LInftyDomain Ω) :
    forwardSecondDeriv hd hΩ hCoeff Q f g α hα β₁ β₂ =
      forwardSecondDeriv hd hΩ hCoeff Q f g α hα β₂ β₁ :=
  forwardSecondDeriv_unique hd hΩ hCoeff hα fun v ↦ by
    rw [forwardSecondDeriv_spec, add_comm]

/-- Quantitative bound for `forwardSecondDeriv` at any coefficient satisfying `α ≥ δ > 0` a.e. -/
theorem norm_forwardSecondDeriv_apply_le_of_ae_ge (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin δ : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) {α : LInftyDomain Ω}
    (hδ : 0 < δ)
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), δ ≤ α x)
    (β₁ β₂ : LInftyDomain Ω) :
    ‖forwardSecondDeriv hd hΩ hCoeff Q f g α ⟨δ, hδ, hα⟩ β₁ β₂‖ ≤
      (4 * (‖Q‖ + ‖f‖ + ‖g‖) / (min αMin δ) ^ 3) * ‖β₁‖ * ‖β₂‖ :=
  norm_forwardSecondDeriv_of_spec hd hΩ hCoeff Q f g hδ hα ⟨δ, hδ, hα⟩ β₁ β₂ _
    (forwardSecondDeriv_spec hd hΩ hCoeff Q f g ⟨δ, hδ, hα⟩ β₁ β₂)

/-- Quantitative bound (`eq:second_derivative_bound`) for `forwardSecondDeriv`:
for `α ≥ αMin` a.e.,
`‖F''(α)[β₁, β₂]‖_{1,Ω} ≤ (4 (‖Q‖ + ‖f‖ + ‖g‖) / αMin³) ‖β₁‖_{L^∞} ‖β₂‖_{L^∞}`. -/
theorem norm_forwardSecondDeriv_apply_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) {α : LInftyDomain Ω}
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α x)
    (β₁ β₂ : LInftyDomain Ω) :
    ‖forwardSecondDeriv hd hΩ hCoeff Q f g α ⟨αMin, hCoeff.1, hα⟩ β₁ β₂‖ ≤
      (4 * (‖Q‖ + ‖f‖ + ‖g‖) / αMin ^ 3) * ‖β₁‖ * ‖β₂‖ := by
  simpa only [min_self] using
    norm_forwardSecondDeriv_apply_le_of_ae_ge hd hΩ hCoeff Q f g hCoeff.1 hα β₁ β₂

/-- Operator-norm bound for `forwardSecondDeriv`: for `α ≥ αMin` a.e.,
`‖F''(α)‖ ≤ 4 (‖Q‖ + ‖f‖ + ‖g‖) / αMin³`. -/
theorem norm_forwardSecondDeriv_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) {α : LInftyDomain Ω}
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α x) :
    ‖forwardSecondDeriv hd hΩ hCoeff Q f g α ⟨αMin, hCoeff.1, hα⟩‖ ≤
      4 * (‖Q‖ + ‖f‖ + ‖g‖) / αMin ^ 3 := by
  have hαMin : 0 < αMin := hCoeff.1
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun β₁ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun β₂ ↦
      norm_forwardSecondDeriv_apply_le hd hΩ hCoeff Q f g hα β₁ β₂

/-- **Proposition 2.8 (`eq:second_derivative_bound`, `main.tex:630-637`)**:
there exists `C > 0` independent of `α ∈ 𝒜̄` such that
`‖F''(α)[β₁, β₂]‖_{1,Ω} ≤ (C / αMin³) ‖β₁‖_{L^∞} ‖β₂‖_{L^∞}` for all `α ∈ 𝒜̄` and
`β₁, β₂ ∈ L^∞(Ω)`. -/
theorem proposition_2_8_second_derivative_bound (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin αMax : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ α ∈ admissibleClosure Ω αMin αMax, ∀ hα : IsPosCoeff Ω α,
      ∀ β₁ β₂ : LInftyDomain Ω,
        ‖forwardSecondDeriv hd hΩ hCoeff Q f g α hα β₁ β₂‖ ≤
          (C / αMin ^ 3) * ‖β₁‖ * ‖β₂‖ := by
  refine ⟨4 * (‖Q‖ + ‖f‖ + ‖g‖) + 1, by positivity, fun α hmem _ β₁ β₂ ↦ ?_⟩
  have hbound := norm_forwardSecondDeriv_apply_le hd hΩ hCoeff Q f g
    (ae_ge_of_mem_admissibleClosure hmem) β₁ β₂
  have hC : 4 * (‖Q‖ + ‖f‖ + ‖g‖) / αMin ^ 3 ≤ (4 * (‖Q‖ + ‖f‖ + ‖g‖) + 1) / αMin ^ 3 :=
    div_le_div_of_nonneg_right (by linarith) (pow_nonneg hCoeff.1.le 3)
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (norm_nonneg β₁)) (norm_nonneg β₂))

private lemma complex_sub_cancel {a b c d : ℂ} :
    (a + b) - (c + b - d) = (a - c) + d := by
  ring

private lemma second_deriv_rem_bound {R P₁ P₂ r₁ u₂ M c₀ c₁ x y : ℝ}
    (hM : 0 ≤ M) (hc₁ : 0 < c₁) (hc₁_le : c₁ ≤ c₀) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hR : R ≤ (P₁ + P₂) / c₁) (hP₁ : P₁ ≤ Real.sqrt 2 * y * r₁)
    (hr₁ : r₁ ≤ (2 * M / (c₁ * c₀ ^ 2)) * x ^ 2) (hP₂ : P₂ ≤ Real.sqrt 2 * x * u₂)
    (hu₂ : u₂ ≤ (4 * M / c₀ ^ 3) * x * y) :
    R ≤ (6 * Real.sqrt 2 * M / c₁ ^ 4) * x ^ 2 * y := by
  have hc_pow3 : c₁ ^ 3 ≤ c₀ ^ 3 := pow_le_pow_left₀ hc₁.le hc₁_le 3
  have hc_prod : c₁ ^ 3 ≤ c₁ * c₀ ^ 2 := (by ring : c₁ ^ 3 = c₁ * c₁ ^ 2).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₁.le hc₁_le 2) hc₁.le)
  have hdiv₁ : 2 * M / (c₁ * c₀ ^ 2) ≤ 2 * M / c₁ ^ 3 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hc₁ 3) hc_prod
  have hdiv₂ : 4 * M / c₀ ^ 3 ≤ 4 * M / c₁ ^ 3 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hc₁ 3) hc_pow3
  have ht1 : P₁ ≤ (2 * Real.sqrt 2 * M / c₁ ^ 3) * x ^ 2 * y :=
    (hP₁.trans (mul_le_mul_of_nonneg_left
      (hr₁.trans (mul_le_mul_of_nonneg_right hdiv₁ (sq_nonneg x))) (by positivity))).trans_eq
      (by ring)
  have ht2 : P₂ ≤ (4 * Real.sqrt 2 * M / c₁ ^ 3) * x ^ 2 * y :=
    (hP₂.trans (mul_le_mul_of_nonneg_left
      (hu₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv₂ hx) hy))
      (by positivity))).trans_eq (by ring)
  have hsum : P₁ + P₂ ≤ (6 * Real.sqrt 2 * M / c₁ ^ 3) * x ^ 2 * y := by
    calc
      P₁ + P₂ ≤ (2 * Real.sqrt 2 * M / c₁ ^ 3) * x ^ 2 * y +
          (4 * Real.sqrt 2 * M / c₁ ^ 3) * x ^ 2 * y := add_le_add ht1 ht2
      _ = (6 * Real.sqrt 2 * M / c₁ ^ 3) * x ^ 2 * y := by ring
  calc
    R ≤ (P₁ + P₂) / c₁ := hR
    _ ≤ ((6 * Real.sqrt 2 * M / c₁ ^ 3) * x ^ 2 * y) / c₁ :=
        div_le_div_of_nonneg_right hsum hc₁.le
    _ = (6 * Real.sqrt 2 * M / c₁ ^ 4) * x ^ 2 * y := by ring

private theorem ccbmForm_secondDerivRem_eq (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω} (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) {α β₁ : LInftyDomain Ω}
    (hpos : IsPosCoeff Ω α) (hposβ : IsPosCoeff Ω (α + β₁))
    (β₂ : LInftyDomain Ω) (v : ComplexH1 Ω) :
    ccbmForm hd hΩ b c (α + β₁)
        (forwardDeriv hd hΩ hCoeff Q f g (α + β₁) hposβ β₂ -
          forwardDeriv hd hΩ hCoeff Q f g α hpos β₂ -
          forwardSecondDeriv hd hΩ hCoeff Q f g α hpos β₁ β₂) v =
      (diffusionPerturbRhs β₂
          (forwardMap hd hΩ hCoeff Q f g (α + β₁) - forwardMap hd hΩ hCoeff Q f g α -
            forwardDeriv hd hΩ hCoeff Q f g α hpos β₁) +
        diffusionPerturbRhs β₁
          (forwardSecondDeriv hd hΩ hCoeff Q f g α hpos β₁ β₂)) v := by
  have hsub := (ccbmForm_sub_coeff hd hΩ b c (α + β₁) α
      (forwardSecondDeriv hd hΩ hCoeff Q f g α hpos β₁ β₂) v).trans
    (congrArg (fun γ ↦ sesqOfRealBilin (diffusionRealForm γ)
      (forwardSecondDeriv hd hΩ hCoeff Q f g α hpos β₁ β₂) v) (add_sub_cancel_left α β₁))
  have hneg : sesqOfRealBilin (diffusionRealForm β₁)
        (forwardSecondDeriv hd hΩ hCoeff Q f g α hpos β₁ β₂) v =
      -diffusionPerturbRhs β₁ (forwardSecondDeriv hd hΩ hCoeff Q f g α hpos β₁ β₂) v :=
    (neg_neg _).symm.trans (congrArg (- ·) (diffusionPerturbRhs_apply β₁ _ v).symm)
  have hsplit := (eq_add_of_sub_eq hsub).trans
    ((congrArg₂ (· + ·) hneg (forwardSecondDeriv_spec hd hΩ hCoeff Q f g hpos β₁ β₂ v)).trans
      ((add_comm _ _).trans (sub_eq_add_neg _ _).symm))
  have hL := (ccbmForm_sub_left hd hΩ b c (α + β₁) _ _ v).trans
    (congrArg₂ (· - ·) (ccbmForm_forwardDeriv_sub_eq hd hΩ hCoeff Q f g hpos hposβ β₂ v) hsplit)
  have hR₁ := conjLinear_add_apply
    (diffusionPerturbRhs β₂
      (forwardMap hd hΩ hCoeff Q f g (α + β₁) - forwardMap hd hΩ hCoeff Q f g α -
        forwardDeriv hd hΩ hCoeff Q f g α hpos β₁))
    (diffusionPerturbRhs β₁ (forwardSecondDeriv hd hΩ hCoeff Q f g α hpos β₁ β₂)) v
  have hR₂ := congrArg
    (· + diffusionPerturbRhs β₁ (forwardSecondDeriv hd hΩ hCoeff Q f g α hpos β₁ β₂) v)
    (diffusionPerturbRhs_sub_right β₂
      (forwardMap hd hΩ hCoeff Q f g (α + β₁) - forwardMap hd hΩ hCoeff Q f g α)
      (forwardDeriv hd hΩ hCoeff Q f g α hpos β₁) v)
  exact hL.trans (complex_sub_cancel.trans (hR₁.trans hR₂).symm)

private theorem norm_forwardDeriv_sub_sub_forwardSecondDeriv_apply_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin δ : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω} (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) {α β₁ : LInftyDomain Ω} (hδ : 0 < δ)
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), δ ≤ α x)
    (hβ₁ : ‖β₁‖ < δ / 2) (β₂ : LInftyDomain Ω) :
    ‖forwardDeriv hd hΩ hCoeff Q f g (α + β₁)
          ⟨δ / 2, half_pos hδ, ae_ge_half_add_of_norm_lt hα hβ₁⟩ β₂ -
        forwardDeriv hd hΩ hCoeff Q f g α ⟨δ, hδ, hα⟩ β₂ -
        forwardSecondDeriv hd hΩ hCoeff Q f g α ⟨δ, hδ, hα⟩ β₁ β₂‖ ≤
      (6 * Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) / (min αMin (δ / 2)) ^ 4) * ‖β₁‖ ^ 2 * ‖β₂‖ := by
  have hc₁ : 0 < min αMin (δ / 2) := lt_min hCoeff.1 (half_pos hδ)
  have hc₁_le : min αMin (δ / 2) ≤ min αMin δ := min_le_min_left αMin (by linarith)
  have hαβ_ge := ae_ge_half_add_of_norm_lt hα hβ₁
  have hle := (norm_le_of_coercive_eq hc₁ (ccbmForm_re_self_ge_min hd hΩ hCoeff hαβ_ge)
      (ccbmForm_secondDerivRem_eq hd hΩ hCoeff Q f g ⟨δ, hδ, hα⟩
        ⟨δ / 2, half_pos hδ, hαβ_ge⟩ β₂)).trans
    (div_le_div_of_nonneg_right (norm_add_le _ _) hc₁.le)
  exact second_deriv_rem_bound (by positivity) hc₁ hc₁_le (norm_nonneg β₁) (norm_nonneg β₂) hle
    (norm_diffusionPerturbRhs_le β₂ _)
    (norm_forwardMap_sub_sub_forwardDeriv_le hd hΩ hCoeff Q f g hδ hα hβ₁)
    (norm_diffusionPerturbRhs_le β₁ _)
    (norm_forwardSecondDeriv_apply_le_of_ae_ge hd hΩ hCoeff Q f g hδ hα β₁ β₂)

/-- Quadratic operator-norm remainder bound for the Fréchet expansion of `forwardDerivFun`:
when `α ≥ δ > 0` a.e. and `‖β₁‖ < δ / 2`,
`‖F'(α + β₁) - F'(α) - F''(α) β₁‖ ≤ (6 √2 (‖Q‖ + ‖f‖ + ‖g‖) / (min αMin (δ / 2))⁴) ‖β₁‖²`. -/
theorem norm_forwardDeriv_sub_sub_forwardSecondDeriv_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin δ : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    {α β₁ : LInftyDomain Ω} (hδ : 0 < δ)
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), δ ≤ α x)
    (hβ₁ : ‖β₁‖ < δ / 2) :
    ‖forwardDerivFun hd hΩ hCoeff Q f g (α + β₁) -
        forwardDerivFun hd hΩ hCoeff Q f g α -
        forwardSecondDeriv hd hΩ hCoeff Q f g α ⟨δ, hδ, hα⟩ β₁‖ ≤
      (6 * Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g‖) / (min αMin (δ / 2)) ^ 4) * ‖β₁‖ ^ 2 := by
  have hc₁ : 0 < min αMin (δ / 2) := lt_min hCoeff.1 (half_pos hδ)
  have hposβ : IsPosCoeff Ω (α + β₁) := ⟨δ / 2, half_pos hδ, ae_ge_half_add_of_norm_lt hα hβ₁⟩
  have heq : forwardDerivFun hd hΩ hCoeff Q f g (α + β₁) -
      forwardDerivFun hd hΩ hCoeff Q f g α -
      forwardSecondDeriv hd hΩ hCoeff Q f g α ⟨δ, hδ, hα⟩ β₁ =
    forwardDeriv hd hΩ hCoeff Q f g (α + β₁) hposβ -
      forwardDeriv hd hΩ hCoeff Q f g α ⟨δ, hδ, hα⟩ -
      forwardSecondDeriv hd hΩ hCoeff Q f g α ⟨δ, hδ, hα⟩ β₁ :=
    congrArg (· - forwardSecondDeriv hd hΩ hCoeff Q f g α ⟨δ, hδ, hα⟩ β₁)
      (congrArg₂ (· - ·)
        (forwardDerivFun_eq_of_isPosCoeff hd hΩ hCoeff Q f g hposβ)
        (forwardDerivFun_eq_of_isPosCoeff hd hΩ hCoeff Q f g ⟨δ, hδ, hα⟩))
  exact (congrArg norm heq).trans_le (ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    fun β₂ ↦ norm_forwardDeriv_sub_sub_forwardSecondDeriv_apply_le hd hΩ hCoeff Q f g hδ hα hβ₁ β₂)

/-- **Fréchet differentiability of `forwardDerivFun`**: at every uniformly positive `α`,
`forwardDerivFun` has Fréchet derivative `forwardSecondDeriv ... α hα`. -/
theorem hasFDerivAt_forwardDerivFun (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) :
    HasFDerivAt (forwardDerivFun hd hΩ hCoeff Q f g)
      (forwardSecondDeriv hd hΩ hCoeff Q f g α hα) α := by
  obtain ⟨δ, hδ, hαδ⟩ := hα
  exact hasFDerivAt_of_quadratic_remainder (half_pos hδ) (by positivity)
    (fun β₁ hβ₁ ↦ norm_forwardDeriv_sub_sub_forwardSecondDeriv_le hd hΩ hCoeff Q f g hδ hαδ hβ₁)

/-- **Twice Fréchet differentiability of `forwardMap`**: at every uniformly positive `α`,
`fderiv ℝ (forwardMap ...)` has Fréchet derivative `forwardSecondDeriv ... α hα`. -/
theorem hasFDerivAt_fderiv_forwardMap (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    {α : LInftyDomain Ω} (hα : IsPosCoeff Ω α) :
    HasFDerivAt (fderiv ℝ (forwardMap hd hΩ hCoeff Q f g))
      (forwardSecondDeriv hd hΩ hCoeff Q f g α hα) α := by
  have heq : fderiv ℝ (forwardMap hd hΩ hCoeff Q f g) =ᶠ[𝓝 α]
      forwardDerivFun hd hΩ hCoeff Q f g := by
    filter_upwards [(isOpen_setOf_isPosCoeff Ω).mem_nhds hα] with β hβ
    rw [fderiv_forwardMap_eq hd hΩ hCoeff Q f g hβ,
      forwardDerivFun_eq_of_isPosCoeff hd hΩ hCoeff Q f g hβ]
  exact (hasFDerivAt_forwardDerivFun hd hΩ hCoeff Q f g hα).congr_of_eventuallyEq heq

/-- **Proposition 2.8 (`prop:second_derivative`, `eq:second_derivative`,
`eq:second_derivative_bound`, `main.tex:614-638`)**: for every `α ∈ 𝒜`, `F` is twice Fréchet
differentiable at `α`; for any `β₁, β₂ ∈ L^∞(Ω)`, `F''(α)[β₁, β₂]` uniquely solves
`B(u'', v; α) = -(β₂ ∇(F'(α) β₁), ∇v) - (β₁ ∇(F'(α) β₂), ∇v)`, is symmetric in `(β₁, β₂)`, and
satisfies `‖F''(α)[β₁, β₂]‖_{1,Ω} ≤ (C / αMin³) ‖β₁‖_{L^∞} ‖β₂‖_{L^∞}` for a positive constant `C`
independent of `α`, `β₁`, `β₂`. -/
theorem proposition_2_8_second_derivative (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin αMax : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ α ∈ admissibleSet Ω αMin αMax,
      ∃ hα : IsPosCoeff Ω α,
        HasFDerivAt (fderiv ℝ (forwardMap hd hΩ hCoeff Q f g))
          (forwardSecondDeriv hd hΩ hCoeff Q f g α hα) α ∧
        (∀ β₁ β₂ : LInftyDomain Ω,
          (∀ v : ComplexH1 Ω,
            ccbmForm hd hΩ b c α (forwardSecondDeriv hd hΩ hCoeff Q f g α hα β₁ β₂) v =
              diffusionPerturbRhs β₂ (forwardDeriv hd hΩ hCoeff Q f g α hα β₁) v +
              diffusionPerturbRhs β₁ (forwardDeriv hd hΩ hCoeff Q f g α hα β₂) v) ∧
          (∀ u'' : ComplexH1 Ω,
            (∀ v : ComplexH1 Ω,
              ccbmForm hd hΩ b c α u'' v =
                diffusionPerturbRhs β₂ (forwardDeriv hd hΩ hCoeff Q f g α hα β₁) v +
                diffusionPerturbRhs β₁ (forwardDeriv hd hΩ hCoeff Q f g α hα β₂) v) →
            u'' = forwardSecondDeriv hd hΩ hCoeff Q f g α hα β₁ β₂) ∧
          forwardSecondDeriv hd hΩ hCoeff Q f g α hα β₁ β₂ =
            forwardSecondDeriv hd hΩ hCoeff Q f g α hα β₂ β₁ ∧
          ‖forwardSecondDeriv hd hΩ hCoeff Q f g α hα β₁ β₂‖ ≤
            (C / αMin ^ 3) * ‖β₁‖ * ‖β₂‖) := by
  refine ⟨4 * (‖Q‖ + ‖f‖ + ‖g‖) + 1, by positivity, fun α hmem ↦ ?_⟩
  have hge := ae_ge_of_mem_admissibleSet hmem
  refine ⟨⟨αMin, hCoeff.1, hge⟩,
    hasFDerivAt_fderiv_forwardMap hd hΩ hCoeff Q f g ⟨αMin, hCoeff.1, hge⟩,
    fun β₁ β₂ ↦ ⟨forwardSecondDeriv_spec hd hΩ hCoeff Q f g ⟨αMin, hCoeff.1, hge⟩ β₁ β₂,
      fun _ hu'' ↦ forwardSecondDeriv_unique hd hΩ hCoeff ⟨αMin, hCoeff.1, hge⟩ hu'',
      forwardSecondDeriv_symm hd hΩ hCoeff Q f g ⟨αMin, hCoeff.1, hge⟩ β₁ β₂, ?_⟩⟩
  have hbound := norm_forwardSecondDeriv_apply_le hd hΩ hCoeff Q f g hge β₁ β₂
  have hC : 4 * (‖Q‖ + ‖f‖ + ‖g‖) / αMin ^ 3 ≤ (4 * (‖Q‖ + ‖f‖ + ‖g‖) + 1) / αMin ^ 3 :=
    div_le_div_of_nonneg_right (by linarith) (pow_nonneg hCoeff.1.le 3)
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (norm_nonneg β₁)) (norm_nonneg β₂))

end SecondDerivative

end Papers.arxiv_2602_01656
