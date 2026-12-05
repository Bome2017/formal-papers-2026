module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, Leo Rebholz, "On a blended
   Anderson / NGMRES acceleration for the Navier-Stokes Picard iteration: convergence analysis
   and adaptive depth selection", arXiv:2605.17664, https://arxiv.org/abs/2605.17664. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.SteadyNavierStokes.AbstractOseen
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Steady Navier–Stokes Nonlinear Residual, Dual Inner-Product Forms, and Picard Estimates

Foundational variational operators and a priori residual/iterate bounds for Anderson acceleration
with nonlinear residual minimization applied to the steady Navier–Stokes Oseen–Picard iteration,
proved under standard Lean axioms on canonical `PaperLib` inner-product form and
Navier–Stokes carriers.

## Main declarations

- **Dual norm and dual inner-product forms**: `dualFormNorm_eq_sSup_pos_div`,
  `finiteDimDualForm`, `isInnerProductForm_finiteDimDualForm`, `formNorm_finiteDimDualForm_eq`,
  `hilbertDualForm`, `isInnerProductForm_hilbertDualForm`, `formNorm_hilbertDualForm_eq`.
- **Steady Navier–Stokes nonlinear residual**: `nsNonlinearResidual`, `nsNonlinearResidual_def`,
  `nsNonlinearResidual_apply`, `nsNonlinearResidual_eq_zero_iff_isWeakSteadyNSSolution`,
  `nsNonlinearResidual_bddAbove`, `nsNonlinearResidualCLM`.
- **Trilinear, Picard, and iterate-difference bounds**: `dualFormNorm_bStar_le`,
  `formNorm_picard_residual_contraction`, `formNorm_picardStep_sub_le`,
  `dualFormNorm_nsNonlinearResidual_picardStep_le`,
  `formNorm_sub_le_of_nsNonlinearResidual`, `formNorm_picardStep_diff_le`.

## Source correspondence

- `Modified_AA_NSE.tex` (`arXiv:2605.17664`, Section 2):
  - Eq. `\eqref{bbounds2}`: `dualFormNorm_bStar_le`.
  - Eq. `\eqref{Picresid}`: `formNorm_picard_residual_contraction`.
  - Eqs. `\eqref{gdefn}`, `\eqref{eq:def-V'norm}`: `nsNonlinearResidual`,
    `dualFormNorm_eq_sSup_pos_div`.
  - Eqs. `\eqref{wg1}`, `\eqref{wg2}`: `formNorm_picardStep_sub_le`,
    `dualFormNorm_nsNonlinearResidual_picardStep_le`.
  - Lemma `\ref{ebound1}`: `formNorm_sub_le_of_nsNonlinearResidual`.
  - Eq. `\eqref{etbound}`: `formNorm_picardStep_diff_le`.

## Formalization Notes

None for the Section 2 estimates formalized in this module; `formNorm_sub_le_of_nsNonlinearResidual`
holds unconditionally for arbitrary velocity pairs in the contractive regime without requiring an
external depth bound `m > 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_17664

open TauCeti.PDE

/-! ### Dual norm supremum characterization and dual inner-product forms -/

section DualNormAndForms

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]

/-- Characterization of the dual form norm as the supremum of `(f χ) / ‖χ‖_A` over nonzero test
vectors `χ ≠ 0` when `Vh` is nontrivial and `f` is bounded relative to `formNorm A`. -/
theorem dualFormNorm_eq_sSup_pos_div {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    [Nontrivial Vh] {f : Vh →ₗ[ℝ] ℝ} (hbdd : ∃ C : ℝ, ∀ v : Vh, |f v| ≤ C * formNorm A v) :
    dualFormNorm A f = sSup {r : ℝ | ∃ χ : Vh, χ ≠ 0 ∧ f χ / formNorm A χ = r} := by
  let S₁ : Set ℝ := {r : ℝ | ∃ v : Vh, formNorm A v ≤ 1 ∧ r = |f v|}
  let S₂ : Set ℝ := {r : ℝ | ∃ χ : Vh, χ ≠ 0 ∧ f χ / formNorm A χ = r}
  have hS₁_ne : S₁.Nonempty := ⟨0, 0, by simp, by simp⟩
  obtain ⟨χ₀, hχ₀⟩ := exists_ne (0 : Vh)
  have hS₂_ne : S₂.Nonempty := ⟨f χ₀ / formNorm A χ₀, χ₀, hχ₀, rfl⟩
  obtain ⟨C, hC⟩ := hbdd
  have hC0 : 0 ≤ C := by
    have h0 := hC χ₀
    have hpos : 0 < formNorm A χ₀ := (formNorm_pos_iff hA).mpr hχ₀
    nlinarith [abs_nonneg (f χ₀)]
  have hS₁_bdd : BddAbove S₁ := ⟨C, by
    rintro _ ⟨v, hv, rfl⟩
    exact (hC v).trans (by simpa using mul_le_mul_of_nonneg_left hv hC0)⟩
  have hS₂_bdd : BddAbove S₂ := ⟨C, by
    rintro _ ⟨χ, hχ, rfl⟩
    have hpos : 0 < formNorm A χ := (formNorm_pos_iff hA).mpr hχ
    rw [div_le_iff₀ hpos]
    exact (le_abs_self (f χ)).trans (hC χ)⟩
  rw [dualFormNorm_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le hS₁_ne ?_
    rintro _ ⟨v, hv, rfl⟩
    by_cases hv0 : v = 0
    · subst hv0
      simp only [map_zero, abs_zero]
      have hpos : 0 < formNorm A χ₀ := (formNorm_pos_iff hA).mpr hχ₀
      rcases le_total 0 (f χ₀) with hge | hle
      · exact le_trans (div_nonneg hge hpos.le) (le_csSup hS₂_bdd ⟨χ₀, hχ₀, rfl⟩)
      · have hneg : 0 ≤ f (-χ₀) / formNorm A (-χ₀) := by
          rw [map_neg, formNorm_neg]
          exact div_nonneg (neg_nonneg.mpr hle) hpos.le
        exact le_trans hneg (le_csSup hS₂_bdd ⟨-χ₀, neg_ne_zero.mpr hχ₀, rfl⟩)
    · have hpos : 0 < formNorm A v := (formNorm_pos_iff hA).mpr hv0
      rcases le_total 0 (f v) with hge | hle
      · have h1 : f v / formNorm A v ≤ sSup S₂ := le_csSup hS₂_bdd ⟨v, hv0, rfl⟩
        have h2 : |f v| ≤ f v / formNorm A v := by
          rw [abs_of_nonneg hge, le_div_iff₀ hpos]
          exact mul_le_of_le_one_right hge hv
        exact h2.trans h1
      · have h1 : f (-v) / formNorm A (-v) ≤ sSup S₂ :=
          le_csSup hS₂_bdd ⟨-v, neg_ne_zero.mpr hv0, rfl⟩
        have h2 : |f v| ≤ f (-v) / formNorm A (-v) := by
          rw [map_neg, formNorm_neg, abs_of_nonpos hle, le_div_iff₀ hpos]
          exact mul_le_of_le_one_right (neg_nonneg.mpr hle) hv
        exact h2.trans h1
  · refine csSup_le hS₂_ne ?_
    rintro _ ⟨χ, hχ, rfl⟩
    have hpos : 0 < formNorm A χ := (formNorm_pos_iff hA).mpr hχ
    rw [div_le_iff₀ hpos, ← dualFormNorm_def]
    exact (le_abs_self (f χ)).trans (abs_apply_le_dualFormNorm_mul hA ⟨C, hC⟩ χ)

section FiniteDimDual

variable [FiniteDimensional ℝ Vh]

/-- On a finite-dimensional real vector space `Vh` equipped with an inner-product form `A`, the
Riesz-induced bilinear form on `Module.Dual ℝ Vh` representing `dualFormNorm A`. -/
def finiteDimDualForm {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) :
    Module.Dual ℝ Vh →ₗ[ℝ] Module.Dual ℝ Vh →ₗ[ℝ] ℝ :=
  let e : Module.Dual ℝ Vh ≃ₗ[ℝ] Vh :=
    (LinearEquiv.ofBijective A (bijective_of_isInnerProductForm hA)).symm
  A.compl₁₂ e.toLinearMap e.toLinearMap

/-- Explicit formula unfolding `finiteDimDualForm`. -/
theorem finiteDimDualForm_def {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) :
    finiteDimDualForm hA =
      let e := (LinearEquiv.ofBijective A (bijective_of_isInnerProductForm hA)).symm.toLinearMap
      A.compl₁₂ e e := by rfl

@[simp, grind =]
theorem finiteDimDualForm_apply {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    (φ ψ : Module.Dual ℝ Vh) :
    finiteDimDualForm hA φ ψ =
      A ((LinearEquiv.ofBijective A (bijective_of_isInnerProductForm hA)).symm φ)
        ((LinearEquiv.ofBijective A (bijective_of_isInnerProductForm hA)).symm ψ) := by rfl

/-- `finiteDimDualForm hA` is a symmetric positive-definite inner-product form on
`Module.Dual ℝ Vh`. -/
theorem isInnerProductForm_finiteDimDualForm {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    (hA : IsInnerProductForm A) :
    IsInnerProductForm (finiteDimDualForm hA) :=
  hA.compl₁₂ (LinearEquiv.ofBijective A (bijective_of_isInnerProductForm hA)).symm.injective

/-- The quadratic norm induced by `finiteDimDualForm hA` coincides identically with
`dualFormNorm A`. -/
theorem formNorm_finiteDimDualForm_eq {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    (φ : Module.Dual ℝ Vh) :
    formNorm (finiteDimDualForm hA) φ = dualFormNorm A φ := by
  let e := LinearEquiv.ofBijective A (bijective_of_isInnerProductForm hA)
  have he : A (e.symm φ) = φ := e.apply_symm_apply φ
  rw [finiteDimDualForm_def, formNorm_compl₁₂]
  dsimp only [LinearEquiv.coe_toLinearMap]
  rw [← dualFormNorm_apply_left hA (e.symm φ), he]

end FiniteDimDual

section HilbertDual

private theorem abs_apply_le_sq_max_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A) {C : ℝ}
    (hhi : ∀ v : H, formNorm A v ≤ C * ‖v‖) (u v : H) :
    ‖A u v‖ ≤ (max C 0) ^ 2 * ‖u‖ * ‖v‖ := by
  rw [Real.norm_eq_abs]
  have h1 : formNorm A u ≤ max C 0 * ‖u‖ :=
    (hhi u).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg u))
  have h2 : formNorm A v ≤ max C 0 * ‖v‖ :=
    (hhi v).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg v))
  calc |A u v| ≤ formNorm A u * formNorm A v := abs_apply_le_formNorm_mul hA u v
    _ ≤ (max C 0 * ‖u‖) * (max C 0 * ‖v‖) :=
        mul_le_mul h1 h2 (formNorm_nonneg A v) (mul_nonneg (le_max_right C 0) (norm_nonneg u))
    _ = (max C 0) ^ 2 * ‖u‖ * ‖v‖ := by ring

private theorem isCoercive_of_mul_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {c C : ℝ} (hc : 0 < c) (hlo : ∀ v : H, c * ‖v‖ ≤ formNorm A v)
    (hhi : ∀ v : H, formNorm A v ≤ C * ‖v‖) :
    IsCoercive (LinearMap.mkContinuous₂ A ((max C 0) ^ 2)
      (abs_apply_le_sq_max_norm hA hhi)) := by
  refine ⟨c ^ 2, sq_pos_of_pos hc, fun v ↦ ?_⟩
  change c ^ 2 * ‖v‖ * ‖v‖ ≤ A v v
  have hsq := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg v)) (hlo v) 2
  rw [← formNorm_sq hA v]
  linarith [show (c * ‖v‖) ^ 2 = c ^ 2 * ‖v‖ * ‖v‖ by ring]

/-- Riesz representative of a continuous linear functional `φ : StrongDual ℝ H` relative to a
norm-equivalent inner-product form `A` on a complete inner-product space `H`. -/
def hilbertDualRep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {c C : ℝ} (hc : 0 < c) (hlo : ∀ v : H, c * ‖v‖ ≤ formNorm A v)
    (hhi : ∀ v : H, formNorm A v ≤ C * ‖v‖) :
    StrongDual ℝ H →ₗ[ℝ] H :=
  (isCoercive_of_mul_norm_le hA hc hlo hhi).solutionOfFunctional.toLinearMap

/-- Defining Riesz representation identity: `A (hilbertDualRep ... φ) v = φ v`. -/
theorem hilbertDualRep_spec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {c C : ℝ} (hc : 0 < c) (hlo : ∀ v : H, c * ‖v‖ ≤ formNorm A v)
    (hhi : ∀ v : H, formNorm A v ≤ C * ‖v‖) (φ : StrongDual ℝ H) (v : H) :
    A (hilbertDualRep hA hc hlo hhi φ) v = φ v := by
  rw [hilbertDualRep]
  exact IsCoercive.apply_solutionOfFunctional_eq (isCoercive_of_mul_norm_le hA hc hlo hhi) φ v

private theorem hilbertDualRep_injective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {c C : ℝ} (hc : 0 < c) (hlo : ∀ v : H, c * ‖v‖ ≤ formNorm A v)
    (hhi : ∀ v : H, formNorm A v ≤ C * ‖v‖) :
    Function.Injective (hilbertDualRep hA hc hlo hhi) := by
  intro φ ψ h
  ext v
  rw [← hilbertDualRep_spec hA hc hlo hhi φ v, h, hilbertDualRep_spec hA hc hlo hhi ψ v]

/-- On a complete real inner-product space `H` carrying a norm-equivalent inner-product form `A`,
the Riesz-induced bilinear form on `StrongDual ℝ H` whose `formNorm` equals `dualFormNorm A`. -/
def hilbertDualForm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {c C : ℝ} (hc : 0 < c) (hlo : ∀ v : H, c * ‖v‖ ≤ formNorm A v)
    (hhi : ∀ v : H, formNorm A v ≤ C * ‖v‖) :
    StrongDual ℝ H →ₗ[ℝ] StrongDual ℝ H →ₗ[ℝ] ℝ :=
  A.compl₁₂ (hilbertDualRep hA hc hlo hhi) (hilbertDualRep hA hc hlo hhi)

/-- Explicit formula unfolding `hilbertDualForm`. -/
theorem hilbertDualForm_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {c C : ℝ} (hc : 0 < c) (hlo : ∀ v : H, c * ‖v‖ ≤ formNorm A v)
    (hhi : ∀ v : H, formNorm A v ≤ C * ‖v‖) :
    hilbertDualForm hA hc hlo hhi =
      A.compl₁₂ (hilbertDualRep hA hc hlo hhi) (hilbertDualRep hA hc hlo hhi) := by rfl

/-- `hilbertDualForm` is a symmetric positive-definite inner-product form on `StrongDual ℝ H`. -/
theorem isInnerProductForm_hilbertDualForm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {c C : ℝ} (hc : 0 < c) (hlo : ∀ v : H, c * ‖v‖ ≤ formNorm A v)
    (hhi : ∀ v : H, formNorm A v ≤ C * ‖v‖) :
    IsInnerProductForm (hilbertDualForm hA hc hlo hhi) := by
  rw [hilbertDualForm_def]
  exact hA.compl₁₂ (hilbertDualRep_injective hA hc hlo hhi)

/-- The quadratic norm induced by `hilbertDualForm` coincides with `dualFormNorm A`. -/
theorem formNorm_hilbertDualForm_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {c C : ℝ} (hc : 0 < c) (hlo : ∀ v : H, c * ‖v‖ ≤ formNorm A v)
    (hhi : ∀ v : H, formNorm A v ≤ C * ‖v‖) (φ : StrongDual ℝ H) :
    formNorm (hilbertDualForm hA hc hlo hhi) φ = dualFormNorm A φ.toLinearMap := by
  rw [hilbertDualForm_def, formNorm_compl₁₂, ← dualFormNorm_apply_left hA]
  congr 1
  ext v
  exact hilbertDualRep_spec hA hc hlo hhi φ v

end HilbertDual

end DualNormAndForms

/-! ### Steady Navier–Stokes nonlinear residual operator and Section 2 bounds -/

section NonlinearResidualAndBounds

variable {Vh : Type*} [AddCommGroup Vh] [Module ℝ Vh]

/-- Weak steady Navier–Stokes nonlinear residual operator $g : V_h \to V_h^*$, defined by
$\langle g(v), \chi \rangle = \nu A(v, \chi) + b^*(v, v, \chi) - f(\chi)$ for $v, \chi \in V_h$.
-/
def nsNonlinearResidual (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ) (v : Vh) :
    Vh →ₗ[ℝ] ℝ :=
  ν • A v + bStar v v - f

/-- Explicit formula unfolding `nsNonlinearResidual`. -/
theorem nsNonlinearResidual_def (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ) (v : Vh) :
    nsNonlinearResidual A bStar ν f v = ν • A v + bStar v v - f := by rfl

@[simp, grind =]
theorem nsNonlinearResidual_apply (A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ)
    (bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (ν : ℝ) (f : Vh →ₗ[ℝ] ℝ) (v χ : Vh) :
    nsNonlinearResidual A bStar ν f v χ = ν * A v χ + bStar v v χ - f χ := by
  rw [nsNonlinearResidual_def]
  simp

/-- A velocity `v ∈ V_h` is a weak steady Navier–Stokes solution if and only if its nonlinear
residual `nsNonlinearResidual A bStar ν f v` vanishes identically. -/
theorem nsNonlinearResidual_eq_zero_iff_isWeakSteadyNSSolution
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {ν : ℝ} {f : Vh →ₗ[ℝ] ℝ} {v : Vh} :
    nsNonlinearResidual A bStar ν f v = 0 ↔ IsWeakSteadyNSSolution A bStar ν f v := by
  rw [LinearMap.ext_iff, isWeakSteadyNSSolution_iff]
  refine forall_congr' fun χ ↦ ?_
  rw [nsNonlinearResidual_apply, LinearMap.zero_apply, sub_eq_zero]

/-- Boundedness of the nonlinear residual functional `g(v)` with respect to `formNorm A`. -/
theorem nsNonlinearResidual_bddAbove {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F : ℝ}
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {f : Vh →ₗ[ℝ] ℝ} (hf : ∀ χ : Vh, |f χ| ≤ F * formNorm A χ) (v : Vh) :
    ∃ C : ℝ, ∀ χ : Vh, |nsNonlinearResidual A bStar ν f v χ| ≤ C * formNorm A χ := by
  refine ⟨|ν| * formNorm A v + M * formNorm A v * formNorm A v + F, fun χ ↦ ?_⟩
  rw [nsNonlinearResidual_apply]
  have h1 : |ν * A v χ| ≤ |ν| * formNorm A v * formNorm A χ := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_apply_le_formNorm_mul hA v χ) (abs_nonneg ν)).trans_eq
      (mul_assoc _ _ _).symm
  have h2 := hbBound v v χ
  have h3 := hf χ
  have htri : |ν * A v χ + bStar v v χ - f χ| ≤ |ν * A v χ| + |bStar v v χ| + |f χ| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- Package `nsNonlinearResidual` as an element of `StrongDual ℝ H` on a normed space `H` where
`formNorm A v ≤ C * ‖v‖`. -/
def nsNonlinearResidualCLM {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : H →ₗ[ℝ] H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (ν : ℝ) {M F C : ℝ}
    (hhi : ∀ v : H, formNorm A v ≤ C * ‖v‖)
    (hbBound : ∀ x y z : H, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {f : H →ₗ[ℝ] ℝ} (hf : ∀ χ : H, |f χ| ≤ F * formNorm A χ) (v : H) :
    StrongDual ℝ H :=
  let hbdd := nsNonlinearResidual_bddAbove (ν := ν) hA hbBound hf v
  LinearMap.mkContinuous (nsNonlinearResidual A bStar ν f v)
    (max hbdd.choose 0 * max C 0) fun χ ↦ by
    rw [Real.norm_eq_abs]
    have h1 := hbdd.choose_spec χ
    have h2 : hbdd.choose * formNorm A χ ≤ max hbdd.choose 0 * formNorm A χ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (formNorm_nonneg A χ)
    have h3 : max hbdd.choose 0 * formNorm A χ ≤ max hbdd.choose 0 * (max C 0 * ‖χ‖) :=
      mul_le_mul_of_nonneg_left
        ((hhi χ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg χ)))
        (le_max_right _ _)
    exact (h1.trans (h2.trans h3)).trans_eq (mul_assoc _ _ _).symm

@[simp, grind =]
theorem nsNonlinearResidualCLM_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {A : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : H →ₗ[ℝ] H →ₗ[ℝ] H →ₗ[ℝ] ℝ} (ν : ℝ) {M F C : ℝ}
    (hhi : ∀ v : H, formNorm A v ≤ C * ‖v‖)
    (hbBound : ∀ x y z : H, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {f : H →ₗ[ℝ] ℝ} (hf : ∀ χ : H, |f χ| ≤ F * formNorm A χ) (v χ : H) :
    nsNonlinearResidualCLM hA ν hhi hbBound hf v χ =
      nsNonlinearResidual A bStar ν f v χ := by rfl

/-- Dual-norm bound for the convective trilinear form:
`‖b^*(v, w, \cdot)‖_{A^{-1}} ≤ M ‖v‖_A ‖w‖_A`. -/
theorem dualFormNorm_bStar_le {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ}
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (v w : Vh) :
    dualFormNorm A (bStar v w) ≤ M * formNorm A v * formNorm A w :=
  dualFormNorm_le_of_forall_le
    (mul_nonneg (mul_nonneg hM (formNorm_nonneg A v)) (formNorm_nonneg A w))
    (hbBound v w)

/-- Picard fixed-point residual contraction for two consecutive Oseen–Picard updates:
if `q(u₀) = u₁` and `q(u₁) = u₂` with `‖u₁‖_A ≤ ν⁻¹ F`, then
`‖q(u₁) - u₁‖_A ≤ κ ‖q(u₀) - u₀‖_A`. -/
theorem formNorm_picard_residual_contraction {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    {f : Vh →ₗ[ℝ] ℝ} {u₀ u₁ u₂ : Vh}
    (hskew : ∀ w : Vh, bStar u₁ w w = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (hu₁ : formNorm A u₁ ≤ ν⁻¹ * F)
    (hstep₁ : IsOseenPicardStep A bStar ν f u₀ u₁)
    (hstep₂ : IsOseenPicardStep A bStar ν f u₁ u₂) :
    formNorm A (u₂ - u₁) ≤ oseenKappa M ν F * formNorm A (u₁ - u₀) :=
  formNorm_sub_le_of_isOseenPicardStep hA hν hM hskew hbBound hu₁ hstep₂ hstep₁

/-- Picard fixed-point residual bound in terms of the nonlinear residual:
if `ũ = q(u)` solves the Oseen–Picard step from `u`, then `‖ũ - u‖_A ≤ ν⁻¹ ‖g(u)‖_{A^{-1}}`. -/
theorem formNorm_picardStep_sub_le {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F : ℝ} (hν : 0 < ν)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {f : Vh →ₗ[ℝ] ℝ} (hf : ∀ χ : Vh, |f χ| ≤ F * formNorm A χ)
    {u uTilde : Vh} (hskew : bStar u (uTilde - u) (uTilde - u) = 0)
    (hstep : IsOseenPicardStep A bStar ν f u uTilde) :
    formNorm A (uTilde - u) ≤ ν⁻¹ * dualFormNorm A (nsNonlinearResidual A bStar ν f u) := by
  set w : Vh := uTilde - u
  have h1 := hstep w
  have hAw : A w w = A uTilde w - A u w := by simp [w]
  have hbw : bStar u w w = bStar u uTilde w - bStar u u w := by simp [w]
  have hres_w : ν * A w w = -nsNonlinearResidual A bStar ν f u w := by
    rw [nsNonlinearResidual_apply, hAw]
    have hbw0 : bStar u uTilde w - bStar u u w = 0 := hbw.symm.trans hskew
    linarith [h1, hbw0]
  rw [← formNorm_sq hA w] at hres_w
  have hbdd := nsNonlinearResidual_bddAbove (ν := ν) hA hbBound hf u
  have hle : ν * formNorm A w ^ 2 ≤
      dualFormNorm A (nsNonlinearResidual A bStar ν f u) * formNorm A w := by
    calc ν * formNorm A w ^ 2 = -nsNonlinearResidual A bStar ν f u w := hres_w
      _ ≤ |-nsNonlinearResidual A bStar ν f u w| := le_abs_self _
      _ = |nsNonlinearResidual A bStar ν f u w| := abs_neg _
      _ ≤ dualFormNorm A (nsNonlinearResidual A bStar ν f u) * formNorm A w :=
          abs_apply_le_dualFormNorm_mul hA hbdd w
  by_cases hw0 : formNorm A w = 0
  · rw [hw0]
    exact mul_nonneg (inv_nonneg.mpr hν.le) (dualFormNorm_nonneg A _)
  · have hpos : 0 < formNorm A w := lt_of_le_of_ne (formNorm_nonneg A w) (Ne.symm hw0)
    have hmul : ν * formNorm A w ≤ dualFormNorm A (nsNonlinearResidual A bStar ν f u) := by
      nlinarith [sq (formNorm A w)]
    exact (le_inv_mul_iff₀ hν).mpr hmul

/-- Nonlinear residual contraction across a Picard step: if `ũ = q(u)` satisfies
`‖ũ‖_A ≤ ν⁻¹ F`, then `‖g(ũ)‖_{A^{-1}} ≤ κ ‖g(u)‖_{A^{-1}}` where `κ = M ν⁻² F`. -/
theorem dualFormNorm_nsNonlinearResidual_picardStep_le
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {f : Vh →ₗ[ℝ] ℝ} (hf : ∀ χ : Vh, |f χ| ≤ F * formNorm A χ)
    {u uTilde : Vh} (hskew : bStar u (uTilde - u) (uTilde - u) = 0)
    (huTilde : formNorm A uTilde ≤ ν⁻¹ * F)
    (hstep : IsOseenPicardStep A bStar ν f u uTilde) :
    dualFormNorm A (nsNonlinearResidual A bStar ν f uTilde) ≤
      oseenKappa M ν F * dualFormNorm A (nsNonlinearResidual A bStar ν f u) := by
  have heq : nsNonlinearResidual A bStar ν f uTilde = bStar (uTilde - u) uTilde := by
    ext χ
    rw [nsNonlinearResidual_apply, map_sub, LinearMap.sub_apply, LinearMap.sub_apply]
    linarith [hstep χ]
  rw [heq]
  have hw := formNorm_picardStep_sub_le hA hν hbBound hf hskew hstep
  have hb := dualFormNorm_bStar_le hM hbBound (uTilde - u) uTilde
  have h1 : M * formNorm A (uTilde - u) * formNorm A uTilde ≤
      M * (ν⁻¹ * dualFormNorm A (nsNonlinearResidual A bStar ν f u)) * (ν⁻¹ * F) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left hw hM) huTilde (formNorm_nonneg A uTilde) ?_
    exact mul_nonneg hM (mul_nonneg (inv_nonneg.mpr hν.le) (dualFormNorm_nonneg A _))
  refine hb.trans (h1.trans_eq ?_)
  rw [oseenKappa_def]
  ring

/-- Difference between successive iterates bounded by nonlinear residuals:
for `κ = M ν⁻² F < 1`, any two iterates `u_k, u_{k-1}` whose Picard updates `ũ_{k+1}, ũ_k`
satisfy the uniform bound `‖ũ_k‖_A ≤ ν⁻¹ F` obey
`‖u_k - u_{k-1}‖_A ≤ (ν⁻¹ / (1 - κ)) * (‖g(u_k)‖_{A^{-1}} + ‖g(u_{k-1})‖_{A^{-1}})`. -/
theorem formNorm_sub_le_of_nsNonlinearResidual
    {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    (hκ : oseenKappa M ν F < 1)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    {f : Vh →ₗ[ℝ] ℝ} (hf : ∀ χ : Vh, |f χ| ≤ F * formNorm A χ)
    {uCurr uPrev uTildeNext uTildeCurr : Vh}
    (hskewCurr : ∀ w : Vh, bStar uCurr w w = 0)
    (hskewPrev : bStar uPrev (uTildeCurr - uPrev) (uTildeCurr - uPrev) = 0)
    (huTildeCurr : formNorm A uTildeCurr ≤ ν⁻¹ * F)
    (hstepNext : IsOseenPicardStep A bStar ν f uCurr uTildeNext)
    (hstepCurr : IsOseenPicardStep A bStar ν f uPrev uTildeCurr) :
    formNorm A (uCurr - uPrev) ≤
      (ν⁻¹ / (1 - oseenKappa M ν F)) *
        (dualFormNorm A (nsNonlinearResidual A bStar ν f uCurr) +
          dualFormNorm A (nsNonlinearResidual A bStar ν f uPrev)) := by
  set κ := oseenKappa M ν F
  have hdecomp : uCurr - uPrev =
      (-(uTildeNext - uCurr) + (uTildeNext - uTildeCurr)) + (uTildeCurr - uPrev) := by abel
  have htri : formNorm A (uCurr - uPrev) ≤
      formNorm A (uTildeNext - uCurr) + formNorm A (uTildeNext - uTildeCurr) +
        formNorm A (uTildeCurr - uPrev) := by
    rw [hdecomp]
    have h1 := formNorm_add_le hA (-(uTildeNext - uCurr) + (uTildeNext - uTildeCurr))
      (uTildeCurr - uPrev)
    have h2 := formNorm_add_le hA (-(uTildeNext - uCurr)) (uTildeNext - uTildeCurr)
    rw [formNorm_neg] at h2
    linarith
  have hwNext := formNorm_picardStep_sub_le hA hν hbBound hf (hskewCurr _) hstepNext
  have hwCurr := formNorm_picardStep_sub_le hA hν hbBound hf hskewPrev hstepCurr
  have hlip := formNorm_sub_le_of_isOseenPicardStep hA hν hM hskewCurr hbBound huTildeCurr
    hstepNext hstepCurr
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ
  have hcomb : (1 - κ) * formNorm A (uCurr - uPrev) ≤
      ν⁻¹ * (dualFormNorm A (nsNonlinearResidual A bStar ν f uCurr) +
        dualFormNorm A (nsNonlinearResidual A bStar ν f uPrev)) := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1κ, mul_comm]
  exact hcomb

/-- Contraction bound on differences of Picard iterates
`\tilde{e}_k = \tilde{u}_k - \tilde{u}_{k-1}`: `‖ũ_k - ũ_{k-1}‖_A ≤ κ ‖u_{k-1} - u_{k-2}‖_A`. -/
theorem formNorm_picardStep_diff_le {A : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} (hA : IsInnerProductForm A)
    {bStar : Vh →ₗ[ℝ] Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ} {ν M F : ℝ} (hν : 0 < ν) (hM : 0 ≤ M)
    {f : Vh →ₗ[ℝ] ℝ} {uPrev₁ uTilde₁ uPrev₂ uTilde₂ : Vh}
    (hskew₁ : ∀ w : Vh, bStar uPrev₁ w w = 0)
    (hbBound : ∀ x y z : Vh, |bStar x y z| ≤ M * formNorm A x * formNorm A y * formNorm A z)
    (huTilde₂ : formNorm A uTilde₂ ≤ ν⁻¹ * F)
    (hstep₁ : IsOseenPicardStep A bStar ν f uPrev₁ uTilde₁)
    (hstep₂ : IsOseenPicardStep A bStar ν f uPrev₂ uTilde₂) :
    formNorm A (uTilde₁ - uTilde₂) ≤
      oseenKappa M ν F * formNorm A (uPrev₁ - uPrev₂) :=
  formNorm_sub_le_of_isOseenPicardStep hA hν hM hskew₁ hbBound huTilde₂ hstep₁ hstep₂

end NonlinearResidualAndBounds

end Papers.arxiv_2605_17664

end
