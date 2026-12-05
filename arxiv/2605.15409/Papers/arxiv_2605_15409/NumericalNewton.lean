module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvie Bronsard, Charles S. Peskin, "A
   Model of a Buoyancy-Driven Heat Exchanger, with Implications for Optimal Design",
   arXiv:2605.15409, https://arxiv.org/abs/2605.15409. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NonlinearEquations.PicardNewton
public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2605_15409.Numerical

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Jacobian, Newton Solver, Mesh Refinement, and Relative Mass Flux

Formalization of the Fr\'echet Jacobian, Newton step equation, stopping criterion, initial guess
verification, nested mesh-refinement $O(\Delta z^2)$ error bounds, and scale-invariant relative
mass flux for the dimensionless buoyancy-driven heat exchanger system (`arXiv:2605.15409`,
Sections 3–4).

## Main declarations

- **Jacobian & Fr\'echet differentiability**: `discreteJacobian`,
  `differentiableAt_discreteResidualVec`, `hasFDerivAt_discreteResidualVec`.
- **Newton iteration & initial guess**: `IsDiscreteNewtonStep`, `IsDiscreteNewtonSeq`,
  `isDiscreteNewtonStep_self_iff`, `discreteNewtonTol`, `DiscreteNewtonStop`,
  `discreteInitialGuess`, `discreteInitialGuess_isRegular`, `repairedDiscBC2_discreteInitialGuess`,
  `discreteInitialGuess_exit_and_tube2_inflow_bc`, `discBC1_and_discBC3_discreteInitialGuess`,
  `discreteResidualVec_discreteInitialGuess_ne_zero`, `concrete_initialGuess_regular_and_nonzero`.
- **Mesh refinement & relative flux**: `meshCommonDiffNorm`, `meshCommonRefNorm`,
  `meshRelativeDiff`, `scalarRelativeDiff`, `meshRelativeDiff_scale_invariant`,
  `meshCommonDiffNorm_le_of_second_order`, `meshRelativeDiff_le_of_second_order`, `relativeFlux`,
  `relativeFlux_toDimless`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.15409`):
- Section 3 (`\label{section3}`, lines 534–552): `discreteJacobian`,
  `differentiableAt_discreteResidualVec`, `IsDiscreteNewtonStep`, `IsDiscreteNewtonSeq`,
  `discreteNewtonTol`, `DiscreteNewtonStop`, `discreteInitialGuess`.
- Section 4 (`\label{numexp}`, lines 557–575): `meshCommonDiffNorm`, `meshCommonRefNorm`,
  `meshRelativeDiff`, `scalarRelativeDiff`, `meshRelativeDiff_le_of_second_order`, `relativeFlux`,
  `relativeFlux_toDimless`.

## Formalization Notes

Minor typographical normalizations documented in `Papers/arxiv_2605_15409/README.md`: the Newton
equation and stopping norm print $\mathbf{X}^{(k)} - \mathbf{X}^{(k)}$ in lines 542 and 544
(normalized to $\mathbf{X}^{(k)} - \mathbf{X}^{(k-1)}$ in `IsDiscreteNewtonStep` and
`DiscreteNewtonStop`), and the Section 4 relative difference numerator prints
$T_1^{2n-1}(z)$ in line 560 (normalized to $v_i^{2n-1}(z)$ in `meshCommonDiffNorm` and
`meshRelativeDiff`).
-/

@[expose] public section

namespace Papers.arxiv_2605_15409

open Set

/-! ### Jacobian, Newton Iteration, Initial Guess, and Relative Invariants -/

section NewtonAndRefinement

/-- Fr\'echet Jacobian $J(\mathbf{X}) = D\mathbf{F}(\mathbf{X})$ of `discreteResidualVec`. -/
noncomputable def discreteJacobian (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (X : Fin (4 * n + 2) → ℝ) : (Fin (4 * n + 2) → ℝ) →L[ℝ] (Fin (4 * n + 2) → ℝ) :=
  fderiv ℝ (discreteResidualVec D n hn) X

lemma discreteJacobian_def (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n) :
    discreteJacobian D n hn = fderiv ℝ (discreteResidualVec D n hn) := rfl

@[simp, grind =] lemma discreteJacobian_apply (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (X : Fin (4 * n + 2) → ℝ) :
    discreteJacobian D n hn X = fderiv ℝ (discreteResidualVec D n hn) X := rfl

private lemma diffAt_coord {m : ℕ} (k : Fin m) (X : Fin m → ℝ) :
    DifferentiableAt ℝ (fun Y : Fin m → ℝ ↦ Y k) X :=
  (differentiableAt_pi.mp differentiableAt_id) k

private lemma diffAt_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {X : E} (hf : DifferentiableAt ℝ f X) (hg : DifferentiableAt ℝ g X)
    (hne : g X ≠ 0) : DifferentiableAt ℝ (fun Y ↦ f Y / g Y) X := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hne)

private lemma diffAt_div_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {X : E} (hf : DifferentiableAt ℝ f X) (c : ℝ) :
    DifferentiableAt ℝ (fun Y ↦ f Y / c) X := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (differentiableAt_const c⁻¹)

private lemma diffAt_mom_eq {n : ℕ} {X : Fin (4 * n + 2) → ℝ}
    {dp dρ ρj Φ : (Fin (4 * n + 2) → ℝ) → ℝ} {g' : ℝ}
    (hdp : DifferentiableAt ℝ dp X) (hdρ : DifferentiableAt ℝ dρ X)
    (hρj : DifferentiableAt ℝ ρj X) (hΦ : DifferentiableAt ℝ Φ X) (hρne : ρj X ≠ 0) :
    DifferentiableAt ℝ (fun Y ↦ dp Y - (Φ Y ^ 2 / ρj Y ^ 2) * dρ Y + g' * ρj Y) X :=
  (hdp.fun_sub ((diffAt_div (hΦ.fun_pow 2) (hρj.fun_pow 2) (pow_ne_zero 2 hρne)).fun_mul
    hdρ)).fun_add (hρj.const_mul g')

private lemma diffAt_en_eq {n : ℕ} {X : Fin (4 * n + 2) → ℝ}
    {dT dρ ρj T₁j T₂j Φ : (Fin (4 * n + 2) → ℝ) → ℝ} {σ' g' : ℝ}
    (hdT : DifferentiableAt ℝ dT X) (hdρ : DifferentiableAt ℝ dρ X)
    (hρj : DifferentiableAt ℝ ρj X) (hT₁j : DifferentiableAt ℝ T₁j X)
    (hT₂j : DifferentiableAt ℝ T₂j X) (hΦ : DifferentiableAt ℝ Φ X)
    (hρne : ρj X ≠ 0) (hΦne : Φ X ≠ 0) :
    DifferentiableAt ℝ (fun Y ↦ (7 / 2 : ℝ) * dT Y - (Φ Y ^ 2 / ρj Y ^ 3) * dρ Y +
      (σ' / Φ Y) * (T₁j Y - T₂j Y) + g') X :=
  (((hdT.const_mul _).fun_sub ((diffAt_div (hΦ.fun_pow 2) (hρj.fun_pow 3)
    (pow_ne_zero 3 hρne)).fun_mul hdρ)).fun_add
    ((diffAt_div (differentiableAt_const σ') hΦ hΦne).fun_mul (hT₁j.fun_sub hT₂j))).add_const g'

/-- `discreteResidualVec` is genuinely Fr\'echet differentiable at every regular discrete state
(with $T_{\mathrm{int}}' > 0$). -/
theorem differentiableAt_discreteResidualVec {D : DimensionlessParams} (hT : 0 < D.TInt')
    {n : ℕ} (hn : 3 ≤ n) {X : Fin (4 * n + 2) → ℝ}
    (hreg : ((discreteStateEquiv n).symm X).IsRegular) :
    DifferentiableAt ℝ (discreteResidualVec D n hn) X := by
  rw [DiscreteState.isRegular_iff] at hreg; rcases hreg with ⟨hΦ, hpInt, hnod⟩
  have hρ₁ : ∀ k, DifferentiableAt ℝ (fun Y ↦ ((discreteStateEquiv n).symm Y).ρ₁ k) X := fun k ↦
    diffAt_coord ⟨k.1, by omega⟩ X
  have hρ₂ : ∀ k, DifferentiableAt ℝ (fun Y ↦ ((discreteStateEquiv n).symm Y).ρ₂ k) X := fun k ↦
    diffAt_coord ⟨n + k.1, by omega⟩ X
  have hT₁ : ∀ k, DifferentiableAt ℝ (fun Y ↦ ((discreteStateEquiv n).symm Y).T₁ k) X := fun k ↦
    diffAt_coord ⟨2 * n + k.1, by omega⟩ X
  have hT₂ : ∀ k, DifferentiableAt ℝ (fun Y ↦ ((discreteStateEquiv n).symm Y).T₂ k) X := fun k ↦
    diffAt_coord ⟨3 * n + k.1, by omega⟩ X
  have hp₁ : ∀ k, DifferentiableAt ℝ (fun Y ↦ ((discreteStateEquiv n).symm Y).p₁ k) X := fun k ↦
    by simpa only [DiscreteState.p₁_apply, discreteStateEquiv_symm_T₁,
      discreteStateEquiv_symm_ρ₁] using (hT₁ k).fun_mul (hρ₁ k)
  have hp₂ : ∀ k, DifferentiableAt ℝ (fun Y ↦ ((discreteStateEquiv n).symm Y).p₂ k) X := fun k ↦
    by simpa only [DiscreteState.p₂_apply, discreteStateEquiv_symm_T₂,
      discreteStateEquiv_symm_ρ₂] using (hT₂ k).fun_mul (hρ₂ k)
  have hdΦ := diffAt_coord ⟨4 * n, by omega⟩ X; have hdpInt := diffAt_coord ⟨4 * n + 1, by omega⟩ X
  have h2b {f : (Fin (4 * n + 2) → ℝ) → Fin n → ℝ}
      (hf : ∀ k, DifferentiableAt ℝ (fun Y ↦ f Y k) X) j hj :
      DifferentiableAt ℝ (fun Y ↦ upwindDeriv2Back (f Y) (gridStep n) j hj) X :=
    diffAt_div_const ((((hf j).const_mul 3).fun_sub
      ((hf ⟨j.1 - 1, by omega⟩).const_mul 4)).fun_add (hf ⟨j.1 - 2, by omega⟩)) _
  have h2f {f : (Fin (4 * n + 2) → ℝ) → Fin n → ℝ}
      (hf : ∀ k, DifferentiableAt ℝ (fun Y ↦ f Y k) X) j hj :
      DifferentiableAt ℝ (fun Y ↦ upwindDeriv2Fwd (f Y) (gridStep n) j hj) X :=
    diffAt_div_const ((((hf ⟨j.1 + 2, _⟩).fun_neg).fun_add
      ((hf ⟨j.1 + 1, by omega⟩).const_mul 4)).fun_sub ((hf j).const_mul 3)) _
  have h1b {f : (Fin (4 * n + 2) → ℝ) → Fin n → ℝ}
      (hf : ∀ k, DifferentiableAt ℝ (fun Y ↦ f Y k) X) j hj :
      DifferentiableAt ℝ (fun Y ↦ upwindDeriv1Back (f Y) (gridStep n) j hj) X :=
    diffAt_div_const ((hf j).fun_sub (hf ⟨j.1 - 1, by omega⟩)) _
  have h1f {f : (Fin (4 * n + 2) → ℝ) → Fin n → ℝ}
      (hf : ∀ k, DifferentiableAt ℝ (fun Y ↦ f Y k) X) j hj :
      DifferentiableAt ℝ (fun Y ↦ upwindDeriv1Fwd (f Y) (gridStep n) j hj) X :=
    diffAt_div_const ((hf ⟨j.1 + 1, _⟩).fun_sub (hf j)) _
  rw [differentiableAt_pi]; intro i; rw [discreteResidualVec_def]; dsimp only
  have hrw : ∀ {j : Fin (4 * n + 2)} {g : DiscreteState n → ℝ},
      (∀ S, discreteResidual D n hn S j = g S) → i = j →
      DifferentiableAt ℝ (fun Y ↦ g ((discreteStateEquiv n).symm Y)) X →
      DifferentiableAt ℝ (fun Y ↦ discreteResidual D n hn ((discreteStateEquiv n).symm Y) i) X :=
    fun {_ _} h hij hd ↦ hij ▸ hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y ↦ h _)
  by_cases h1 : (i : ℕ) < n
  · by_cases h10 : (i : ℕ) = 0
    · exact hrw (discreteResidual_tube1_zero D n hn) (Fin.ext h10) ((diffAt_div (hp₁ ⟨0, by omega⟩)
        ((hρ₁ ⟨0, by omega⟩).rpow_const (Or.inl (hnod ⟨0, by omega⟩).1.ne'))
        (Real.rpow_pos_of_pos (hnod ⟨0, by omega⟩).1 _).ne').fun_sub (diffAt_div hdpInt
        ((diffAt_div_const hdpInt D.TInt').rpow_const (Or.inl (div_pos hpInt hT).ne'))
        (Real.rpow_pos_of_pos (div_pos hpInt hT) _).ne'))
    · by_cases h11 : (i : ℕ) = 1
      · exact hrw (discreteResidual_tube1_one D n hn) (Fin.ext h11) (diffAt_mom_eq (h1b hp₁ _ _)
          (h1b hρ₁ _ _) (hρ₁ ⟨1, by omega⟩) hdΦ (hnod ⟨1, by omega⟩).1.ne')
      · have hj2 : 2 ≤ (i : ℕ) := by omega
        exact hrw (fun S ↦ discreteResidual_tube1_interior D n hn S ⟨i.1, h1⟩ hj2) (Fin.ext rfl)
          (diffAt_mom_eq (h2b hp₁ ⟨i.1, h1⟩ hj2) (h2b hρ₁ ⟨i.1, h1⟩ hj2) (hρ₁ ⟨i.1, h1⟩) hdΦ
            (hnod ⟨i.1, h1⟩).1.ne')
  · by_cases h2 : (i : ℕ) < 2 * n
    · by_cases hk2 : (i : ℕ) - n + 2 < n
      · exact hrw (fun S ↦ discreteResidual_tube2_interior D n hn S ⟨(i : ℕ) - n, by omega⟩ hk2)
          (Fin.ext (by dsimp; omega)) (diffAt_mom_eq (h2f hp₂ _ _) (h2f hρ₂ _ _)
            (hρ₂ ⟨(i : ℕ) - n, by omega⟩) hdΦ (hnod ⟨(i : ℕ) - n, by omega⟩).2.1.ne')
      · by_cases hk1 : (i : ℕ) - n = n - 2
        · exact hrw (discreteResidual_tube2_near D n hn) (Fin.ext (by dsimp; omega))
            (diffAt_mom_eq (h1f hp₂ _ _) (h1f hρ₂ _ _) (hρ₂ ⟨n - 2, by omega⟩) hdΦ
              (hnod ⟨n - 2, by omega⟩).2.1.ne')
        · exact hrw (discreteResidual_tube2_inflow D n hn) (Fin.ext (by dsimp; omega))
            ((diffAt_div (hp₂ ⟨n - 1, by omega⟩) ((hρ₂ ⟨n - 1, by omega⟩).rpow_const
              (Or.inl (hnod ⟨n - 1, by omega⟩).2.1.ne'))
              (Real.rpow_pos_of_pos (hnod ⟨n - 1, by omega⟩).2.1 _).ne').sub_const 1)
    · by_cases h3 : (i : ℕ) < 3 * n
      · by_cases hk0 : (i : ℕ) - 2 * n = 0
        · exact hrw (discreteResidual_energy1_zero D n hn) (Fin.ext (by dsimp; omega))
            ((((hT₁ ⟨0, by omega⟩).const_mul _).fun_add (((diffAt_div hdΦ (hρ₁ ⟨0, by omega⟩)
              (hnod ⟨0, by omega⟩).1.ne').fun_pow 2).const_mul _)).sub_const _)
        · by_cases hk1 : (i : ℕ) - 2 * n = 1
          · exact hrw (discreteResidual_energy1_one D n hn) (Fin.ext (by dsimp; omega))
              (diffAt_en_eq (h1b hT₁ _ _) (h1b hρ₁ _ _) (hρ₁ ⟨1, by omega⟩) (hT₁ ⟨1, by omega⟩)
                (hT₂ ⟨1, by omega⟩) hdΦ (hnod ⟨1, by omega⟩).1.ne' hΦ.ne')
          · have hj2 : 2 ≤ (i : ℕ) - 2 * n := by omega
            exact hrw (fun S ↦ discreteResidual_energy1_interior D n hn S
                ⟨(i : ℕ) - 2 * n, by omega⟩ hj2) (Fin.ext (by dsimp; omega))
              (diffAt_en_eq (h2b hT₁ ⟨(i : ℕ) - 2 * n, by omega⟩ hj2)
                (h2b hρ₁ ⟨(i : ℕ) - 2 * n, by omega⟩ hj2) (hρ₁ ⟨(i : ℕ) - 2 * n, by omega⟩)
                (hT₁ ⟨(i : ℕ) - 2 * n, by omega⟩) (hT₂ ⟨(i : ℕ) - 2 * n, by omega⟩) hdΦ
                (hnod ⟨(i : ℕ) - 2 * n, by omega⟩).1.ne' hΦ.ne')
      · by_cases h4 : (i : ℕ) < 4 * n
        · by_cases hk2 : (i : ℕ) - 3 * n + 2 < n
          · exact hrw (fun S ↦ discreteResidual_energy2_interior D n hn S
                ⟨(i : ℕ) - 3 * n, by omega⟩ hk2) (Fin.ext (by dsimp; omega))
              (diffAt_en_eq (h2f hT₂ _ _) (h2f hρ₂ _ _) (hρ₂ ⟨(i : ℕ) - 3 * n, by omega⟩)
                (hT₁ ⟨(i : ℕ) - 3 * n, by omega⟩) (hT₂ ⟨(i : ℕ) - 3 * n, by omega⟩) hdΦ
                (hnod ⟨(i : ℕ) - 3 * n, by omega⟩).2.1.ne' hΦ.ne')
          · by_cases hk1 : (i : ℕ) - 3 * n = n - 2
            · exact hrw (discreteResidual_energy2_near D n hn) (Fin.ext (by dsimp; omega))
                (diffAt_en_eq (h1f hT₂ _ _) (h1f hρ₂ _ _) (hρ₂ ⟨n - 2, by omega⟩)
                  (hT₁ ⟨n - 2, by omega⟩) (hT₂ ⟨n - 2, by omega⟩) hdΦ
                  (hnod ⟨n - 2, by omega⟩).2.1.ne' hΦ.ne')
            · exact hrw (discreteResidual_energy2_inflow D n hn) (Fin.ext (by dsimp; omega))
                ((((hT₂ ⟨n - 1, by omega⟩).const_mul _).fun_add (((diffAt_div hdΦ
                  (hρ₂ ⟨n - 1, by omega⟩) (hnod ⟨n - 1, by omega⟩).2.1.ne').fun_pow
                  2).const_mul _)).sub_const _)
        · by_cases h5 : (i : ℕ) = 4 * n
          · exact hrw (discreteResidual_exit1 D n hn) (Fin.ext h5)
              ((hp₁ ⟨n - 1, by omega⟩).sub_const 1)
          · exact hrw (discreteResidual_exit2 D n hn) (Fin.ext (by dsimp; omega))
              ((hp₂ ⟨0, by omega⟩).fun_sub hdpInt)

/-- `discreteJacobian` is the Fr\'echet derivative of `discreteResidualVec` at every regular
discrete state (with $T_{\mathrm{int}}' > 0$). -/
theorem hasFDerivAt_discreteResidualVec {D : DimensionlessParams} (hT : 0 < D.TInt')
    {n : ℕ} (hn : 3 ≤ n) {X : Fin (4 * n + 2) → ℝ}
    (hreg : ((discreteStateEquiv n).symm X).IsRegular) :
    HasFDerivAt (discreteResidualVec D n hn) (discreteJacobian D n hn X) X :=
  (differentiableAt_discreteResidualVec hT hn hreg).hasFDerivAt

/-- Repaired Newton step $J(\mathbf{X}_{\mathrm{prev}}) (\mathbf{X}_{\mathrm{next}} -
\mathbf{X}_{\mathrm{prev}}) = -\mathbf{F}(\mathbf{X}_{\mathrm{prev}})$. -/
def IsDiscreteNewtonStep (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (XPrev XNext : Fin (4 * n + 2) → ℝ) : Prop :=
  NumericalAnalysis.NonlinearEquations.IsNewtonStep
    (discreteJacobian D n hn) (discreteResidualVec D n hn) XPrev (XNext - XPrev)

lemma isDiscreteNewtonStep_def (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (XPrev XNext : Fin (4 * n + 2) → ℝ) : IsDiscreteNewtonStep D n hn XPrev XNext =
      NumericalAnalysis.NonlinearEquations.IsNewtonStep
        (discreteJacobian D n hn) (discreteResidualVec D n hn) XPrev (XNext - XPrev) := rfl

@[simp, grind =] lemma isDiscreteNewtonStep_iff {D : DimensionlessParams} {n : ℕ} {hn : 3 ≤ n}
    {XPrev XNext : Fin (4 * n + 2) → ℝ} : IsDiscreteNewtonStep D n hn XPrev XNext ↔
      discreteJacobian D n hn XPrev (XNext - XPrev) = -discreteResidualVec D n hn XPrev := by
  rw [isDiscreteNewtonStep_def, NumericalAnalysis.NonlinearEquations.isNewtonStep_iff]

/-- Discrete Newton iterate sequence $(\mathbf{X}^{(k)})_{k \in \mathbb{N}}$. -/
def IsDiscreteNewtonSeq (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (X : ℕ → Fin (4 * n + 2) → ℝ) : Prop :=
  ∀ k : ℕ, IsDiscreteNewtonStep D n hn (X k) (X (k + 1))

lemma isDiscreteNewtonSeq_def (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (X : ℕ → Fin (4 * n + 2) → ℝ) :
    IsDiscreteNewtonSeq D n hn X = (∀ k : ℕ, IsDiscreteNewtonStep D n hn (X k) (X (k + 1))) := rfl

@[simp, grind =] lemma isDiscreteNewtonSeq_iff {D : DimensionlessParams} {n : ℕ} {hn : 3 ≤ n}
    {X : ℕ → Fin (4 * n + 2) → ℝ} :
    IsDiscreteNewtonSeq D n hn X ↔ ∀ k : ℕ, IsDiscreteNewtonStep D n hn (X k) (X (k + 1)) :=
  Iff.rfl

/-- Fixed-point characterization: `X` takes a zero Newton step iff `discreteResidualVec`
vanishes at `X`. -/
theorem isDiscreteNewtonStep_self_iff {D : DimensionlessParams} {n : ℕ} {hn : 3 ≤ n}
    {X : Fin (4 * n + 2) → ℝ} :
    IsDiscreteNewtonStep D n hn X X ↔ discreteResidualVec D n hn X = 0 := by
  rw [isDiscreteNewtonStep_iff, sub_self, map_zero, zero_eq_neg]

/-- Newton stopping tolerance $10^{-12}$. -/
noncomputable def discreteNewtonTol : ℝ := (10 : ℝ) ^ (-12 : ℤ)

/-- Repaired Newton stopping criterion in the $L^\infty$ norm on $\mathbb{R}^{4n+2}$. -/
def DiscreteNewtonStop (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (XPrev XNext : Fin (4 * n + 2) → ℝ) : Prop :=
  ‖discreteResidualVec D n hn XNext‖ < discreteNewtonTol ∨ ‖XNext - XPrev‖ < discreteNewtonTol

lemma discreteNewtonStop_def (D : DimensionlessParams) (n : ℕ) (hn : 3 ≤ n)
    (XPrev XNext : Fin (4 * n + 2) → ℝ) : DiscreteNewtonStop D n hn XPrev XNext =
      (‖discreteResidualVec D n hn XNext‖ < discreteNewtonTol ∨
        ‖XNext - XPrev‖ < discreteNewtonTol) := rfl

@[simp, grind =] lemma discreteNewtonStop_iff {D : DimensionlessParams} {n : ℕ} {hn : 3 ≤ n}
    {XPrev XNext : Fin (4 * n + 2) → ℝ} : DiscreteNewtonStop D n hn XPrev XNext ↔
      ‖discreteResidualVec D n hn XNext‖ < discreteNewtonTol ∨
        ‖XNext - XPrev‖ < discreteNewtonTol := Iff.rfl

/-- Initial guess for Newton's method: $\rho_{1,j} = 1 / T_{\mathrm{int}}'$, $\rho_{2,j} = 1$,
$T_{1,j} = T_{\mathrm{int}}'$, $T_{2,j} = 1$, $p_{\mathrm{int}} = 1$, and $\Phi = 1/2$. -/
noncomputable def discreteInitialGuess (D : DimensionlessParams) (n : ℕ) : DiscreteState n where
  ρ₁ _ := 1 / D.TInt'; ρ₂ _ := 1; T₁ _ := D.TInt'; T₂ _ := 1; Φ := 1 / 2; pInt := 1

@[simp, grind =] lemma discreteInitialGuess_ρ₁ (D : DimensionlessParams) (n : ℕ) (j : Fin n) :
    (discreteInitialGuess D n).ρ₁ j = 1 / D.TInt' := rfl

@[simp, grind =] lemma discreteInitialGuess_ρ₂ (D : DimensionlessParams) (n : ℕ) (j : Fin n) :
    (discreteInitialGuess D n).ρ₂ j = 1 := rfl

@[simp, grind =] lemma discreteInitialGuess_T₁ (D : DimensionlessParams) (n : ℕ) (j : Fin n) :
    (discreteInitialGuess D n).T₁ j = D.TInt' := rfl

@[simp, grind =] lemma discreteInitialGuess_T₂ (D : DimensionlessParams) (n : ℕ) (j : Fin n) :
    (discreteInitialGuess D n).T₂ j = 1 := rfl

@[simp, grind =] lemma discreteInitialGuess_Φ (D : DimensionlessParams) (n : ℕ) :
    (discreteInitialGuess D n).Φ = 1 / 2 := rfl

@[simp, grind =] lemma discreteInitialGuess_pInt (D : DimensionlessParams) (n : ℕ) :
    (discreteInitialGuess D n).pInt = 1 := rfl

/-- Regularity of `discreteInitialGuess D n` whenever $T_{\mathrm{int}}' > 0$. -/
theorem discreteInitialGuess_isRegular {D : DimensionlessParams} (hT : 0 < D.TInt') (n : ℕ) :
    (discreteInitialGuess D n).IsRegular := by
  rw [DiscreteState.isRegular_iff]
  exact ⟨by norm_num, by norm_num, fun _ ↦ ⟨div_pos one_pos hT, one_pos, hT, one_pos⟩⟩

lemma discreteInitialGuess_p₁ {D : DimensionlessParams} (hT : D.TInt' ≠ 0) (n : ℕ) (j : Fin n) :
    (discreteInitialGuess D n).p₁ j = 1 := by
  rw [DiscreteState.p₁_apply, discreteInitialGuess_T₁, discreteInitialGuess_ρ₁,
    mul_one_div_cancel hT]

lemma discreteInitialGuess_p₂ (D : DimensionlessParams) (n : ℕ) (j : Fin n) :
    (discreteInitialGuess D n).p₂ j = 1 := by
  rw [DiscreteState.p₂_apply, discreteInitialGuess_T₂, discreteInitialGuess_ρ₂, mul_one]

/-- The initial guess satisfies the repaired tube-1 inflow adiabatic residual equation. -/
theorem repairedDiscBC2_discreteInitialGuess {D : DimensionlessParams} (hT : D.TInt' ≠ 0)
    (n : ℕ) (hn : 1 ≤ n) : repairedDiscBC2 D n hn (discreteInitialGuess D n) = 0 := by
  rw [repairedDiscBC2_apply, discreteInitialGuess_p₁ hT, discreteInitialGuess_ρ₁,
    discreteInitialGuess_pInt, one_div, sub_self]

/-- The initial guess satisfies the exit pressure conditions (`discBC5`, `discBC6`) and the
tube-2 inflow adiabatic condition (`discBC4`). -/
theorem discreteInitialGuess_exit_and_tube2_inflow_bc {D : DimensionlessParams}
    (hT : D.TInt' ≠ 0) (n : ℕ) (hn : 1 ≤ n) : discBC4 n hn (discreteInitialGuess D n) = 0 ∧
      discBC5 n hn (discreteInitialGuess D n) = 0 ∧
      discBC6 n hn (discreteInitialGuess D n) = 0 :=
  ⟨by rw [discBC4_apply, discreteInitialGuess_p₂, discreteInitialGuess_ρ₂, Real.one_rpow, div_one,
      sub_self], by rw [discBC5_apply, discreteInitialGuess_p₁ hT, sub_self],
   by rw [discBC6_apply, discreteInitialGuess_p₂, discreteInitialGuess_pInt, sub_self]⟩

/-- Evaluation of the inflow Bernoulli residuals `discBC1` and `discBC3` at
`discreteInitialGuess`. -/
theorem discBC1_and_discBC3_discreteInitialGuess {D : DimensionlessParams} (hT : D.TInt' ≠ 0)
    (n : ℕ) (hn : 1 ≤ n) :
    discBC1 D n hn (discreteInitialGuess D n) = (1 / 8 : ℝ) * D.TInt' ^ 2 ∧
      discBC3 n hn (discreteInitialGuess D n) = 1 / 8 :=
  ⟨by rw [discBC1_apply, discreteInitialGuess_T₁, discreteInitialGuess_Φ, discreteInitialGuess_ρ₁]
      field_simp [hT]; ring,
   by rw [discBC3_apply, discreteInitialGuess_T₂, discreteInitialGuess_Φ, discreteInitialGuess_ρ₂]
      ring⟩

/-- At `discreteInitialGuess`, `discreteResidualVec` is Fr\'echet differentiable and nonzero when
$T_{\mathrm{int}}' > 0$ and $n \ge 3$. -/
theorem discreteResidualVec_discreteInitialGuess_ne_zero {D : DimensionlessParams}
    (hT : 0 < D.TInt') (n : ℕ) (hn : 3 ≤ n) :
    let X₀ := discreteStateEquiv n (discreteInitialGuess D n)
    DifferentiableAt ℝ (discreteResidualVec D n hn) X₀ ∧ discreteResidualVec D n hn X₀ ≠ 0 := by
  have hreg' : ((discreteStateEquiv n).symm
      (discreteStateEquiv n (discreteInitialGuess D n))).IsRegular := by
    simpa only [Equiv.symm_apply_apply] using discreteInitialGuess_isRegular hT n
  refine ⟨differentiableAt_discreteResidualVec hT hn hreg', fun hzero ↦ ?_⟩
  rw [discreteResidualVec_apply, Equiv.symm_apply_apply] at hzero
  have hbc1 := (discreteResidual_eq_zero_iff.mp hzero).2.2.2.2.2.2.2.2.1
  rw [(discBC1_and_discBC3_discreteInitialGuess hT.ne' n (by omega)).1] at hbc1
  have hpos : (0 : ℝ) < (1 / 8 : ℝ) * D.TInt' ^ 2 := by positivity
  linarith

/-- Verification that `discreteInitialGuess` is regular with nonzero discrete residual on both
`realisticDimlessParams` and `stressTestDimlessParams`. -/
theorem concrete_initialGuess_regular_and_nonzero (n : ℕ) (hn : 3 ≤ n) :
    (discreteInitialGuess realisticDimlessParams n).IsRegular ∧
      discreteResidualVec realisticDimlessParams n hn
        (discreteStateEquiv n (discreteInitialGuess realisticDimlessParams n)) ≠ 0 ∧
      (discreteInitialGuess stressTestDimlessParams n).IsRegular ∧
      discreteResidualVec stressTestDimlessParams n hn
        (discreteStateEquiv n (discreteInitialGuess stressTestDimlessParams n)) ≠ 0 := by
  have hr : 0 < realisticDimlessParams.TInt' := by
    have h := realisticDimlessParams_isStrictlyConductive
    rw [DimensionlessParams.isStrictlyConductive_iff] at h; linarith
  have hs : 0 < stressTestDimlessParams.TInt' := by
    have h := stressTestDimlessParams_isStrictlyConductive
    rw [DimensionlessParams.isStrictlyConductive_iff] at h; linarith
  exact ⟨discreteInitialGuess_isRegular hr n,
    (discreteResidualVec_discreteInitialGuess_ne_zero hr n hn).2,
    discreteInitialGuess_isRegular hs n,
    (discreteResidualVec_discreteInitialGuess_ne_zero hs n hn).2⟩

/-- Maximum absolute difference between `u : Fin n → ℝ` and `v : Fin (2 * n - 1) → ℝ` over common
mesh nodes $j \mapsto 2j$. -/
noncomputable def meshCommonDiffNorm {n : ℕ} (hn : 1 ≤ n)
    (u : Fin n → ℝ) (v : Fin (2 * n - 1) → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j : Fin n ↦ |u j - v ⟨2 * (j : ℕ), by omega⟩|

lemma meshCommonDiffNorm_nonneg {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℝ)
    (v : Fin (2 * n - 1) → ℝ) : 0 ≤ meshCommonDiffNorm hn u v := (abs_nonneg _).trans
  (Finset.le_sup' (fun j : Fin n ↦ |u j - v ⟨2 * (j : ℕ), by omega⟩|) (Finset.mem_univ ⟨0, hn⟩))

/-- Maximum absolute value of `v : Fin (2 * n - 1) → ℝ` over coarse-mesh nodes $j \mapsto 2j$. -/
noncomputable def meshCommonRefNorm {n : ℕ} (hn : 1 ≤ n) (v : Fin (2 * n - 1) → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j : Fin n ↦ |v ⟨2 * (j : ℕ), by omega⟩|

lemma meshCommonRefNorm_nonneg {n : ℕ} (hn : 1 ≤ n) (v : Fin (2 * n - 1) → ℝ) :
    0 ≤ meshCommonRefNorm hn v := (abs_nonneg _).trans
  (Finset.le_sup' (fun j : Fin n ↦ |v ⟨2 * (j : ℕ), by omega⟩|) (Finset.mem_univ ⟨0, hn⟩))

/-- Relative maximum-norm difference $\max_z |u(z) - v(z)| / \max_z |v(z)|$. -/
noncomputable def meshRelativeDiff {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℝ) (v : Fin (2 * n - 1) → ℝ) :
    ℝ := meshCommonDiffNorm hn u v / meshCommonRefNorm hn v

lemma meshRelativeDiff_def {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℝ) (v : Fin (2 * n - 1) → ℝ) :
    meshRelativeDiff hn u v = meshCommonDiffNorm hn u v / meshCommonRefNorm hn v := rfl

lemma meshRelativeDiff_nonneg {n : ℕ} (hn : 1 ≤ n) (u : Fin n → ℝ) (v : Fin (2 * n - 1) → ℝ) :
    0 ≤ meshRelativeDiff hn u v :=
  div_nonneg (meshCommonDiffNorm_nonneg hn u v) (meshCommonRefNorm_nonneg hn v)

/-- Relative difference $|a - b| / |b|$ for global scalar unknowns ($\Phi$, $p_{\mathrm{int}}$). -/
noncomputable def scalarRelativeDiff (a b : ℝ) : ℝ := |a - b| / |b|

lemma scalarRelativeDiff_def (a b : ℝ) : scalarRelativeDiff a b = |a - b| / |b| := rfl

private lemma sup'_mul_abs {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c ≠ 0) (f : Fin n → ℝ) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j ↦ |c * f j|) =
      |c| * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j ↦ |f j|) := by
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun j : Fin n ↦ |f j|) (Finset.mem_univ j)) (abs_nonneg c)
  · rw [mul_comm, ← le_div_iff₀ (abs_pos.mpr hc)]; refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rw [le_div_iff₀ (abs_pos.mpr hc), mul_comm, ← abs_mul]
    exact Finset.le_sup' (fun j : Fin n ↦ |c * f j|) (Finset.mem_univ j)

/-- Scale invariance of `meshRelativeDiff` under nonzero rescaling. -/
theorem meshRelativeDiff_scale_invariant {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c ≠ 0)
    (u : Fin n → ℝ) (v : Fin (2 * n - 1) → ℝ) :
    meshRelativeDiff hn (fun j ↦ c * u j) (fun k ↦ c * v k) = meshRelativeDiff hn u v := by
  have hnum : meshCommonDiffNorm hn (fun j ↦ c * u j) (fun k ↦ c * v k) =
      |c| * meshCommonDiffNorm hn u v := by
    simpa only [meshCommonDiffNorm, mul_sub] using
      sup'_mul_abs hn hc (fun j : Fin n ↦ u j - v ⟨2 * (j : ℕ), by omega⟩)
  have hden : meshCommonRefNorm hn (fun k ↦ c * v k) = |c| * meshCommonRefNorm hn v := by
    simpa only [meshCommonRefNorm] using
      sup'_mul_abs hn hc (fun j : Fin n ↦ v ⟨2 * (j : ℕ), by omega⟩)
  rw [meshRelativeDiff_def, meshRelativeDiff_def, hnum, hden]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr hc)

/-- Second-order convergence bound on nested grids. -/
theorem meshCommonDiffNorm_le_of_second_order {n : ℕ} (hn : 1 ≤ n) {exact : ℝ → ℝ} {C : ℝ}
    (u : Fin n → ℝ) (v : Fin (2 * n - 1) → ℝ)
    (hu : ∀ j : Fin n, |u j - exact (gridNode n j)| ≤ C * gridStep n ^ 2)
    (hv : ∀ k : Fin (2 * n - 1),
      |v k - exact (gridNode (2 * n - 1) k)| ≤ C * gridStep (2 * n - 1) ^ 2) :
    meshCommonDiffNorm hn u v ≤ (5 / 4 : ℝ) * C * gridStep n ^ 2 := by
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  have h2 := hv ⟨2 * (j : ℕ), by omega⟩; rw [gridNode_refine hn j, gridStep_refine hn] at h2
  calc |u j - v ⟨2 * (j : ℕ), by omega⟩|
        = |(u j - exact (gridNode n j)) - (v ⟨2 * (j : ℕ), by omega⟩ - exact (gridNode n j))| := by
          ring_nf
    _ ≤ |u j - exact (gridNode n j)| + |v ⟨2 * (j : ℕ), by omega⟩ - exact (gridNode n j)| :=
          abs_sub _ _
    _ ≤ C * gridStep n ^ 2 + C * (gridStep n / 2) ^ 2 := add_le_add (hu j) h2
    _ = (5 / 4 : ℝ) * C * gridStep n ^ 2 := by ring

/-- Second-order bound on `meshRelativeDiff` under a positive lower bound `m ≤ |v|` on common
nodes. -/
theorem meshRelativeDiff_le_of_second_order {n : ℕ} (hn : 1 ≤ n) {exact : ℝ → ℝ} {C m : ℝ}
    (hm : 0 < m) (u : Fin n → ℝ) (v : Fin (2 * n - 1) → ℝ)
    (hu : ∀ j : Fin n, |u j - exact (gridNode n j)| ≤ C * gridStep n ^ 2)
    (hv : ∀ k : Fin (2 * n - 1),
      |v k - exact (gridNode (2 * n - 1) k)| ≤ C * gridStep (2 * n - 1) ^ 2)
    (hv_lo : ∃ j : Fin n, m ≤ |v ⟨2 * (j : ℕ), by omega⟩|) :
    meshRelativeDiff hn u v ≤ ((5 / 4 : ℝ) * C / m) * gridStep n ^ 2 := by
  obtain ⟨j₀, hj₀⟩ := hv_lo
  have hden := hj₀.trans (Finset.le_sup' (fun j : Fin n ↦ |v ⟨2 * (j : ℕ), by omega⟩|)
    (Finset.mem_univ j₀))
  have hCsq : 0 ≤ C * gridStep n ^ 2 := (abs_nonneg _).trans (hu ⟨0, hn⟩)
  rw [meshRelativeDiff_def]
  exact (div_le_div₀ (by linarith) (meshCommonDiffNorm_le_of_second_order hn u v hu hv)
    hm hden).trans_eq (by ring)

/-- Relative mass flux $\Phi_{\mathrm{rel}} = \Phi / \Phi_0$. -/
noncomputable def relativeFlux (Φ Φ₀ : ℝ) : ℝ := Φ / Φ₀

lemma relativeFlux_def (Φ Φ₀ : ℝ) : relativeFlux Φ Φ₀ = Φ / Φ₀ := rfl

@[simp, grind =] lemma relativeFlux_apply (Φ Φ₀ : ℝ) : relativeFlux Φ Φ₀ = Φ / Φ₀ := rfl

lemma relativeFlux_self {Φ₀ : ℝ} (hΦ₀ : Φ₀ ≠ 0) : relativeFlux Φ₀ Φ₀ = 1 := div_self hΦ₀

lemma relativeFlux_scale_invariant {c : ℝ} (hc : c ≠ 0) (Φ Φ₀ : ℝ) :
    relativeFlux (Φ / c) (Φ₀ / c) = relativeFlux Φ Φ₀ := by
  rw [relativeFlux_apply, relativeFlux_apply, div_div_div_cancel_right₀ hc]

/-- Equivalence of dimensionless and physical relative mass flux for any admissible parameters. -/
theorem relativeFlux_toDimless {P : ExchangerParams} (hP : P.IsAdmissible) (S S₀ : ExchangerState) :
    relativeFlux (S.toDimless P).Φ (S₀.toDimless P).Φ = relativeFlux S.Φ S₀.Φ := by
  rw [ExchangerParams.isAdmissible_iff] at hP
  rcases hP with ⟨hR, hm, _, _, _, _, _, hTe, _, _, _, hρE, _⟩
  have hsqrt : 0 < Real.sqrt (P.R * P.TExt / P.m) := Real.sqrt_pos.mpr (by positivity)
  have hscale : P.ρExt * Real.sqrt (P.R * P.TExt / P.m) ≠ 0 := by positivity
  rw [ExchangerState.toDimless_Φ, ExchangerState.toDimless_Φ]
  exact relativeFlux_scale_invariant hscale S.Φ S₀.Φ

end NewtonAndRefinement

end Papers.arxiv_2605_15409
