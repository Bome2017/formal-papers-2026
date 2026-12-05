module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha, Saurav
   Samantaray, "Asymptotic-Preserving and Well-Balanced Linearly Implicit IMEX Schemes for the
   Anelastic Limit of the Isentropic Euler Equations with Gravity", arXiv:2604.11573,
   https://arxiv.org/abs/2604.11573v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11573.FirstOrderTime
public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Higher-Order Additive IMEX-RK Time Discretizations and Strong Asymptotic Consistency

This module formalizes Section 3 of Artiano, Ranocha, and Samantaray,
*Asymptotic-Preserving and Well-Balanced Linearly Implicit IMEX Schemes for the Anelastic Limit
of the Isentropic Euler Equations with Gravity* (`arXiv:2604.11573v1`):

- `IsTypeAIMEX` and `IsTypeCKIMEX`: classification of IMEX-RK schemes
  by invertibility of the stiff Butcher matrix $A$ or its $(s-1)\times(s-1)$ submatrix $A_{s-1}$;
- `ars111Tableau_isTypeCKIMEX`, `dpA121Tableau`, and `dp2a2Tableau`: concrete Type-CK and Type-A
  globally stiffly accurate (GSA) IMEX-RK
  tableaux with verified order and structural properties;
- `IsHigherOrderStageSystem` and `IsHigherOrderReformulatedStageSystem`: $s$-stage additive
  IMEX-RK semi-discrete scheme and its scalar
  elliptic reformulation, together with their equivalence
  `isHigherOrderStageSystem_iff_reformulated` and reduction to the first-order scheme for
  `ARS(1,1,1)` (`ars111_stageSystem_iff_firstOrder`);
- `higherOrder_stage_density_step`, `higherOrder_stage_divergence_step`,
  `higherOrder_stage_density_eq_rhoeq`, and `higherOrder_stage_divergence_eq_zero`: stagewise
  projection onto $\rho_{\mathrm{eq}}$ and $\nabla \cdot (\rho^k_{(0)} \mathbf{u}^k_{(0)}) = 0$
  for higher-order IMEX-RK schemes.
-/

open MeasureTheory
open scoped Gradient Laplacian Matrix

namespace Papers.arxiv_2604_11573

public section

section TableauxClassification

/-- Type-A IMEX-RK scheme: the stiff Butcher matrix $A$ is invertible. -/
@[expose] def IsTypeAIMEX {s : ℕ} (T : IMEXButcherTableau s) : Prop :=
  IsUnit T.implicit.matrix.det

lemma isTypeAIMEX_def {s : ℕ} (T : IMEXButcherTableau s) :
    IsTypeAIMEX T = IsUnit T.implicit.matrix.det := rfl

@[simp, grind =]
lemma isTypeAIMEX_iff {s : ℕ} {T : IMEXButcherTableau s} :
    IsTypeAIMEX T ↔ IsUnit T.implicit.matrix.det := Iff.rfl

/-- For a diagonally implicit (DIRK) IMEX-RK scheme, Type-A holds if and
only if every diagonal entry $a_{k,k}$ of $A$ is nonzero. -/
theorem isTypeAIMEX_iff_diag_ne_zero_of_dirk
    {s : ℕ} {T : IMEXButcherTableau s} (hdirk : T.implicit.IsDiagonallyImplicit) :
    IsTypeAIMEX T ↔ ∀ k : Fin s, T.implicit.matrix k k ≠ 0 := by
  have htri : T.implicit.matrix.IsLowerTriangular :=
    fun i j hij ↦ hdirk i j hij
  rw [isTypeAIMEX_iff, Matrix.det_of_isLowerTriangular T.implicit.matrix htri,
    isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  simp

/-- Type-CK IMEX-RK scheme for $(s + 2) \ge 2$ stages: the first row of
$A$ is zero and the bottom-right $(s + 1) \times (s + 1)$ submatrix $A_{s+1}$ is invertible. -/
@[expose] def IsTypeCKIMEX {s : ℕ} (T : IMEXButcherTableau (s + 2)) : Prop :=
  (∀ j : Fin (s + 2), T.implicit.matrix 0 j = 0) ∧
  IsUnit (T.implicit.matrix.submatrix Fin.succ Fin.succ).det

lemma isTypeCKIMEX_def {s : ℕ} (T : IMEXButcherTableau (s + 2)) :
    IsTypeCKIMEX T =
      ((∀ j : Fin (s + 2), T.implicit.matrix 0 j = 0) ∧
      IsUnit (T.implicit.matrix.submatrix Fin.succ Fin.succ).det) := rfl

@[simp, grind =]
lemma isTypeCKIMEX_iff {s : ℕ} {T : IMEXButcherTableau (s + 2)} :
    IsTypeCKIMEX T ↔
      (∀ j : Fin (s + 2), T.implicit.matrix 0 j = 0) ∧
      IsUnit (T.implicit.matrix.submatrix Fin.succ Fin.succ).det := Iff.rfl

/-- `ARS(1,1,1)` (`\label{eq:ars_dp}` left) is a Type-CK IMEX-RK scheme and is not Type-A. -/
theorem ars111Tableau_isTypeCKIMEX :
    IsTypeCKIMEX ars111Tableau ∧ ¬ IsTypeAIMEX ars111Tableau := by
  refine ⟨⟨fun j ↦ ?_, ?_⟩, ?_⟩
  · fin_cases j
    · exact ars111Tableau_implicit_matrix_zero_zero
    · exact ars111Tableau_implicit_matrix_zero_one
  · have hdet : (ars111Tableau.implicit.matrix.submatrix Fin.succ Fin.succ).det = 1 := by
      rw [Matrix.det_unique]
      exact ars111Tableau_implicit_matrix_one_one
    rw [hdet]
    exact isUnit_one
  · rw [isTypeAIMEX_iff_diag_ne_zero_of_dirk ars111Tableau_isDIRKExplicit.1]
    intro h
    have h0 := h 0
    rw [ars111Tableau_implicit_matrix_zero_zero] at h0
    exact h0 rfl

/-- 2-stage Type-A GSA IMEX-RK scheme `DP-A(1,2,1)` (`\label{eq:ars_dp}` right, Pareschi–Russo /
Dimarco–Pareschi) parameterized by $\beta \in \mathbb{R}$. -/
@[expose] def dpA121Tableau (β : ℝ) : IMEXButcherTableau 2 where
  implicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 0, 0 => β
        | 1, 0 => 1 - β
        | 1, 1 => β
        | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 1 - β | _ => β
      nodes := fun i ↦ match i.1 with | 0 => β | _ => 1 }
  explicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 1, 0 => 1
        | _, _ => 0
      weights := fun i ↦ match i.1 with | 0 => 1 | _ => 0
      nodes := fun i ↦ match i.1 with | 0 => 0 | _ => 1 }

/-- `DP-A(1,2,1)` is DIRK-explicit, globally stiffly accurate (GSA), first-order IMEX-accurate,
and Type-A whenever $\beta \neq 0$ (in particular for $\beta > 1/2$). -/
theorem dpA121Tableau_properties {β : ℝ} (hβ : β ≠ 0) :
    (dpA121Tableau β).IsDIRKExplicit ∧
    (dpA121Tableau β).IsStifflyAccurate ∧
    (dpA121Tableau β).IsIMEXOrderOne ∧
    IsTypeAIMEX (dpA121Tableau β) := by
  have hdirk : (dpA121Tableau β).IsDIRKExplicit := by
    rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
      ButcherTableau.isExplicit_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> fin_cases i <;> fin_cases j <;>
      simp_all [dpA121Tableau]
  refine ⟨hdirk, ?_, ?_, ?_⟩
  · rw [IMEXButcherTableau.isStifflyAccurate_iff, ButcherTableau.isStifflyAccurate_iff,
      ButcherTableau.isStifflyAccurate_iff]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> simp [dpA121Tableau]
  · rw [IMEXButcherTableau.isIMEXOrderOne_iff, ButcherTableau.isOrderOne_iff,
      ButcherTableau.isOrderOne_iff]
    refine ⟨?_, ?_⟩ <;> simp [Fin.sum_univ_two, dpA121Tableau]
  · rw [isTypeAIMEX_iff_diag_ne_zero_of_dirk hdirk.1]
    intro k
    fin_cases k <;> simp [dpA121Tableau, hβ]

/-- 4-stage second-order Type-A GSA IMEX-RK scheme `DP2-A(2,4,2)` (`\label{eq:dp2a2}`,
Dimarco–Pareschi) parameterized by $\beta \in \mathbb{R}$. -/
@[expose] noncomputable def dp2a2Tableau (β : ℝ) : IMEXButcherTableau 4 where
  implicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 0, 0 => β
        | 1, 0 => -β
        | 1, 1 => β
        | 2, 1 => 1 - β
        | 2, 2 => β
        | 3, 1 => 1 / 2
        | 3, 2 => 1 / 2 - β
        | 3, 3 => β
        | _, _ => 0
      weights := fun i ↦ match i.1 with
        | 0 => 0
        | 1 => 1 / 2
        | 2 => 1 / 2 - β
        | _ => β
      nodes := fun i ↦ match i.1 with
        | 0 => β
        | 1 => 0
        | _ => 1 }
  explicit :=
    { matrix := Matrix.of fun i j ↦ match i.1, j.1 with
        | 2, 1 => 1
        | 3, 1 => 1 / 2
        | 3, 2 => 1 / 2
        | _, _ => 0
      weights := fun i ↦ match i.1 with
        | 1 => 1 / 2
        | 2 => 1 / 2
        | _ => 0
      nodes := fun i ↦ match i.1 with
        | 0 => 0
        | 1 => 0
        | _ => 1 }

/-- `DP2-A(2,4,2)` is DIRK-explicit, globally stiffly accurate (GSA),
second-order IMEX-accurate, and Type-A whenever $\beta \neq 0$ (e.g. $\beta = 0.7$). -/
theorem dp2a2Tableau_properties {β : ℝ} (hβ : β ≠ 0) :
    (dp2a2Tableau β).IsDIRKExplicit ∧
    (dp2a2Tableau β).IsStifflyAccurate ∧
    (dp2a2Tableau β).IsIMEXOrderTwo ∧
    IsTypeAIMEX (dp2a2Tableau β) := by
  have hdirk : (dp2a2Tableau β).IsDIRKExplicit := by
    rw [IMEXButcherTableau.isDIRKExplicit_iff, ButcherTableau.isDiagonallyImplicit_iff,
      ButcherTableau.isExplicit_iff]
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> fin_cases i <;> fin_cases j <;>
      simp_all [dp2a2Tableau]
  refine ⟨hdirk, ?_, ?_, ?_⟩
  · rw [IMEXButcherTableau.isStifflyAccurate_iff, ButcherTableau.isStifflyAccurate_iff,
      ButcherTableau.isStifflyAccurate_iff]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> simp [dp2a2Tableau]
  · rw [IMEXButcherTableau.isIMEXOrderTwo_iff, ButcherTableau.isOrderTwo_iff,
      ButcherTableau.isOrderOne_iff, ButcherTableau.isOrderTwo_iff,
      ButcherTableau.isOrderOne_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      simp [Fin.sum_univ_four, dp2a2Tableau] <;> ring
  · rw [isTypeAIMEX_iff_diag_ne_zero_of_dirk hdirk.1]
    intro k
    fin_cases k <;> simp [dp2a2Tableau, hβ]

end TableauxClassification

section HigherOrderSchemes

variable {d s : ℕ}

/-- Non-stiff explicit momentum tendency at stage $\ell$ in `\label{eq:mom_ho_k}`. -/
@[expose] noncomputable def explicitMomentumTendency
    (γ ε : ℝ)
    (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρₗ : EuclideanSpace ℝ (Fin d) → ℝ)
    (qₗ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  momentumFluxDivergence ρₗ qₗ x +
    (1 / ε ^ 2) • (∇ (fun y ↦ isentropicPressure γ (ρₗ y)) x + ρₗ x • ∇ φ x) -
    (1 / ε ^ 2) • (∇ ρₗ x - (ρₗ x / ρeq x) • ∇ ρeq x)

lemma explicitMomentumTendency_def
    (γ ε : ℝ)
    (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρₗ : EuclideanSpace ℝ (Fin d) → ℝ)
    (qₗ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    explicitMomentumTendency γ ε φ ρeq ρₗ qₗ x =
      momentumFluxDivergence ρₗ qₗ x +
        (1 / ε ^ 2) • (∇ (fun y ↦ isentropicPressure γ (ρₗ y)) x + ρₗ x • ∇ φ x) -
        (1 / ε ^ 2) • (∇ ρₗ x - (ρₗ x / ρeq x) • ∇ ρeq x) := rfl

/-- Stiff linear hydrostatic relaxation tendency at stage $\ell$ in `\label{eq:mom_ho_k}`. -/
@[expose] noncomputable def stiffMomentumTendency
    (ε : ℝ)
    (ρeq ρₗ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / ε ^ 2) • (∇ ρₗ x - (ρₗ x / ρeq x) • ∇ ρeq x)

lemma stiffMomentumTendency_def
    (ε : ℝ)
    (ρeq ρₗ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    stiffMomentumTendency ε ρeq ρₗ x =
      (1 / ε ^ 2) • (∇ ρₗ x - (ρₗ x / ρeq x) • ∇ ρeq x) := rfl

/-- Higher-order $(s + 1)$-stage additive IMEX-RK time semi-discrete scheme (`\label{def:ho_TSD}`,
equations `\label{eq:mass_ho_k}`–`\label{eq:mom_ho_k}`) with GSA final readout at stage
`Fin.last s`. -/
@[expose] def IsHigherOrderStageSystem
    (T : IMEXButcherTableau (s + 1))
    (γ ε dt : ℝ)
    (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρₙ ρₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (qₙ qₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρstg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (qstg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ k : Fin (s + 1),
    ρstg k x = ρₙ x - dt * ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
      T.implicit.matrix k ℓ * divergence (qstg ℓ) x) ∧
  (∀ k : Fin (s + 1),
    qstg k x = qₙ x -
      dt • ∑ ℓ ∈ Finset.univ.filter (· < k),
        T.explicit.matrix k ℓ •
          explicitMomentumTendency γ ε φ ρeq (ρstg ℓ) (qstg ℓ) x -
      dt • ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
        T.implicit.matrix k ℓ •
          stiffMomentumTendency ε ρeq (ρstg ℓ) x) ∧
  ρₙ₁ x = ρstg (Fin.last s) x ∧
  qₙ₁ x = qstg (Fin.last s) x

lemma isHigherOrderStageSystem_def
    (T : IMEXButcherTableau (s + 1))
    (γ ε dt : ℝ)
    (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρₙ ρₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (qₙ qₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρstg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (qstg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    IsHigherOrderStageSystem T γ ε dt φ ρeq ρₙ ρₙ₁ qₙ qₙ₁ ρstg qstg x =
      ((∀ k : Fin (s + 1),
        ρstg k x = ρₙ x - dt * ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
          T.implicit.matrix k ℓ * divergence (qstg ℓ) x) ∧
      (∀ k : Fin (s + 1),
        qstg k x = qₙ x -
          dt • ∑ ℓ ∈ Finset.univ.filter (· < k),
            T.explicit.matrix k ℓ •
              explicitMomentumTendency γ ε φ ρeq (ρstg ℓ) (qstg ℓ) x -
          dt • ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
            T.implicit.matrix k ℓ •
              stiffMomentumTendency ε ρeq (ρstg ℓ) x) ∧
      ρₙ₁ x = ρstg (Fin.last s) x ∧
      qₙ₁ x = qstg (Fin.last s) x) := rfl

@[simp, grind =]
lemma isHigherOrderStageSystem_iff
    {T : IMEXButcherTableau (s + 1)}
    {γ ε dt : ℝ}
    {φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρₙ ρₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {qₙ qₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρstg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {qstg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    IsHigherOrderStageSystem T γ ε dt φ ρeq ρₙ ρₙ₁ qₙ qₙ₁ ρstg qstg x ↔
      (∀ k : Fin (s + 1),
        ρstg k x = ρₙ x - dt * ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
          T.implicit.matrix k ℓ * divergence (qstg ℓ) x) ∧
      (∀ k : Fin (s + 1),
        qstg k x = qₙ x -
          dt • ∑ ℓ ∈ Finset.univ.filter (· < k),
            T.explicit.matrix k ℓ •
              explicitMomentumTendency γ ε φ ρeq (ρstg ℓ) (qstg ℓ) x -
          dt • ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
            T.implicit.matrix k ℓ •
              stiffMomentumTendency ε ρeq (ρstg ℓ) x) ∧
      ρₙ₁ x = ρstg (Fin.last s) x ∧
      qₙ₁ x = qstg (Fin.last s) x := Iff.rfl

/-- Explicit stage density predictor $\hat{\rho}^k$. -/
@[expose] noncomputable def higherOrderExplicitStageDensity
    (T : IMEXButcherTableau (s + 1))
    (dt : ℝ)
    (ρₙ : EuclideanSpace ℝ (Fin d) → ℝ)
    (qstg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin (s + 1))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ρₙ x - dt * ∑ ℓ ∈ Finset.univ.filter (· < k),
    T.implicit.matrix k ℓ * divergence (qstg ℓ) x

lemma higherOrderExplicitStageDensity_def
    (T : IMEXButcherTableau (s + 1))
    (dt : ℝ)
    (ρₙ : EuclideanSpace ℝ (Fin d) → ℝ)
    (qstg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin (s + 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    higherOrderExplicitStageDensity T dt ρₙ qstg k x =
      ρₙ x - dt * ∑ ℓ ∈ Finset.univ.filter (· < k),
        T.implicit.matrix k ℓ * divergence (qstg ℓ) x := rfl

/-- Explicit stage momentum predictor $\hat{\mathbf{q}}^k$. -/
@[expose] noncomputable def higherOrderExplicitStageMomentum
    (T : IMEXButcherTableau (s + 1))
    (γ ε dt : ℝ)
    (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (qₙ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρstg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (qstg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin (s + 1))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  qₙ x -
    dt • ∑ ℓ ∈ Finset.univ.filter (· < k),
      T.explicit.matrix k ℓ •
        explicitMomentumTendency γ ε φ ρeq (ρstg ℓ) (qstg ℓ) x -
    dt • ∑ ℓ ∈ Finset.univ.filter (· < k),
      T.implicit.matrix k ℓ •
        stiffMomentumTendency ε ρeq (ρstg ℓ) x

lemma higherOrderExplicitStageMomentum_def
    (T : IMEXButcherTableau (s + 1))
    (γ ε dt : ℝ)
    (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (qₙ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρstg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (qstg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin (s + 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    higherOrderExplicitStageMomentum T γ ε dt φ ρeq qₙ ρstg qstg k x =
      qₙ x -
        dt • ∑ ℓ ∈ Finset.univ.filter (· < k),
          T.explicit.matrix k ℓ •
            explicitMomentumTendency γ ε φ ρeq (ρstg ℓ) (qstg ℓ) x -
        dt • ∑ ℓ ∈ Finset.univ.filter (· < k),
          T.implicit.matrix k ℓ •
            stiffMomentumTendency ε ρeq (ρstg ℓ) x := rfl

/-- Reformulated $(s + 1)$-stage IMEX-RK time semi-discrete scheme (`\label{def:ho_TSD_ref}`,
equations `\label{eq:elliptic_ho}` and `\label{eq:q_k_ho_rec}`). -/
@[expose] def IsHigherOrderReformulatedStageSystem
    (T : IMEXButcherTableau (s + 1))
    (γ ε dt : ℝ)
    (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρₙ ρₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (qₙ qₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρstg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (qstg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ k : Fin (s + 1),
    -((dt ^ 2 * (T.implicit.matrix k k) ^ 2) / ε ^ 2) * Δ (ρstg k) x +
      ((dt ^ 2 * (T.implicit.matrix k k) ^ 2) / ε ^ 2) *
        divergence (fun y ↦ (ρstg k y / ρeq y) • ∇ ρeq y) x +
      ρstg k x =
        higherOrderExplicitStageDensity T dt ρₙ qstg k x -
          dt * T.implicit.matrix k k *
            divergence (higherOrderExplicitStageMomentum T γ ε dt φ ρeq qₙ ρstg qstg k) x) ∧
  (∀ k : Fin (s + 1),
    qstg k x =
      higherOrderExplicitStageMomentum T γ ε dt φ ρeq qₙ ρstg qstg k x -
        ((dt * T.implicit.matrix k k) / ε ^ 2) •
          (∇ (ρstg k) x - (ρstg k x / ρeq x) • ∇ ρeq x)) ∧
  ρₙ₁ x = ρstg (Fin.last s) x ∧
  qₙ₁ x = qstg (Fin.last s) x

lemma isHigherOrderReformulatedStageSystem_def
    (T : IMEXButcherTableau (s + 1))
    (γ ε dt : ℝ)
    (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρₙ ρₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (qₙ qₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρstg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (qstg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    IsHigherOrderReformulatedStageSystem T γ ε dt φ ρeq ρₙ ρₙ₁ qₙ qₙ₁ ρstg qstg x =
      ((∀ k : Fin (s + 1),
        -((dt ^ 2 * (T.implicit.matrix k k) ^ 2) / ε ^ 2) * Δ (ρstg k) x +
          ((dt ^ 2 * (T.implicit.matrix k k) ^ 2) / ε ^ 2) *
            divergence (fun y ↦ (ρstg k y / ρeq y) • ∇ ρeq y) x +
          ρstg k x =
            higherOrderExplicitStageDensity T dt ρₙ qstg k x -
              dt * T.implicit.matrix k k *
                divergence (higherOrderExplicitStageMomentum T γ ε dt φ ρeq qₙ ρstg qstg k) x) ∧
      (∀ k : Fin (s + 1),
        qstg k x =
          higherOrderExplicitStageMomentum T γ ε dt φ ρeq qₙ ρstg qstg k x -
            ((dt * T.implicit.matrix k k) / ε ^ 2) •
              (∇ (ρstg k) x - (ρstg k x / ρeq x) • ∇ ρeq x)) ∧
      ρₙ₁ x = ρstg (Fin.last s) x ∧
      qₙ₁ x = qstg (Fin.last s) x) := rfl

@[simp, grind =]
lemma isHigherOrderReformulatedStageSystem_iff
    {T : IMEXButcherTableau (s + 1)}
    {γ ε dt : ℝ}
    {φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρₙ ρₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {qₙ qₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρstg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {qstg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    IsHigherOrderReformulatedStageSystem T γ ε dt φ ρeq ρₙ ρₙ₁ qₙ qₙ₁ ρstg qstg x ↔
      (∀ k : Fin (s + 1),
        -((dt ^ 2 * (T.implicit.matrix k k) ^ 2) / ε ^ 2) * Δ (ρstg k) x +
          ((dt ^ 2 * (T.implicit.matrix k k) ^ 2) / ε ^ 2) *
            divergence (fun y ↦ (ρstg k y / ρeq y) • ∇ ρeq y) x +
          ρstg k x =
            higherOrderExplicitStageDensity T dt ρₙ qstg k x -
              dt * T.implicit.matrix k k *
                divergence (higherOrderExplicitStageMomentum T γ ε dt φ ρeq qₙ ρstg qstg k) x) ∧
      (∀ k : Fin (s + 1),
        qstg k x =
          higherOrderExplicitStageMomentum T γ ε dt φ ρeq qₙ ρstg qstg k x -
            ((dt * T.implicit.matrix k k) / ε ^ 2) •
              (∇ (ρstg k) x - (ρstg k x / ρeq x) • ∇ ρeq x)) ∧
      ρₙ₁ x = ρstg (Fin.last s) x ∧
      qₙ₁ x = qstg (Fin.last s) x := Iff.rfl

private lemma filter_le_eq_insert_filter_lt {n : ℕ} (k : Fin n) :
    Finset.univ.filter (· ≤ k) = insert k (Finset.univ.filter (· < k)) := by
  ext ℓ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  exact le_iff_eq_or_lt

/-- Proposition in Section 3.2 (`\label{def:ho_TSD}` $\iff$ `\label{def:ho_TSD_ref}`):
on any open set $U$ where every stage density $\rho^k$ is $C^2$ and $\hat{\mathbf{q}}^k$ and
$\frac{\rho^k}{\rho_{\mathrm{eq}}}\nabla\rho_{\mathrm{eq}}$ are differentiable, the higher-order
IMEX-RK semi-discrete scheme and its scalar elliptic reformulation are equivalent. -/
theorem isHigherOrderStageSystem_iff_reformulated
    (T : IMEXButcherTableau (s + 1))
    {γ ε dt : ℝ}
    {φ ρeq ρₙ ρₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {qₙ qₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρstg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {qstg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hρ_c2 : ∀ k x, x ∈ U → ContDiffAt ℝ 2 (ρstg k) x)
    (hqhat_diff : ∀ k x, x ∈ U →
      DifferentiableAt ℝ (higherOrderExplicitStageMomentum T γ ε dt φ ρeq qₙ ρstg qstg k) x)
    (hlin_diff : ∀ k x, x ∈ U →
      DifferentiableAt ℝ (fun y ↦ (ρstg k y / ρeq y) • ∇ ρeq y) x) :
    (∀ x ∈ U, IsHigherOrderStageSystem T γ ε dt φ ρeq ρₙ ρₙ₁ qₙ qₙ₁ ρstg qstg x) ↔
    (∀ x ∈ U, IsHigherOrderReformulatedStageSystem T γ ε dt φ ρeq ρₙ ρₙ₁ qₙ qₙ₁ ρstg qstg x) := by
  have hrho_split : ∀ k x,
      ρₙ x - dt * ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
        T.implicit.matrix k ℓ * divergence (qstg ℓ) x =
      higherOrderExplicitStageDensity T dt ρₙ qstg k x -
        dt * T.implicit.matrix k k * divergence (qstg k) x := by
    intro k x
    rw [filter_le_eq_insert_filter_lt k,
      Finset.sum_insert (by simp)]
    simp only [higherOrderExplicitStageDensity_def]
    ring
  have hq_split : ∀ k x,
      qₙ x -
        dt • ∑ ℓ ∈ Finset.univ.filter (· < k),
          T.explicit.matrix k ℓ •
            explicitMomentumTendency γ ε φ ρeq (ρstg ℓ) (qstg ℓ) x -
        dt • ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
          T.implicit.matrix k ℓ •
            stiffMomentumTendency ε ρeq (ρstg ℓ) x =
      higherOrderExplicitStageMomentum T γ ε dt φ ρeq qₙ ρstg qstg k x -
        ((dt * T.implicit.matrix k k) / ε ^ 2) •
          (∇ (ρstg k) x - (ρstg k x / ρeq x) • ∇ ρeq x) := by
    intro k x
    rw [filter_le_eq_insert_filter_lt k,
      Finset.sum_insert (by simp)]
    simp only [higherOrderExplicitStageMomentum_def, stiffMomentumTendency_def]
    ext i
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdiv_rec : ∀ k x, x ∈ U →
      divergence (fun y ↦
        higherOrderExplicitStageMomentum T γ ε dt φ ρeq qₙ ρstg qstg k y -
          ((dt * T.implicit.matrix k k) / ε ^ 2) •
            (∇ (ρstg k) y - (ρstg k y / ρeq y) • ∇ ρeq y)) x =
      divergence (higherOrderExplicitStageMomentum T γ ε dt φ ρeq qₙ ρstg qstg k) x -
        ((dt * T.implicit.matrix k k) / ε ^ 2) * Δ (ρstg k) x +
        ((dt * T.implicit.matrix k k) / ε ^ 2) *
          divergence (fun y ↦ (ρstg k y / ρeq y) • ∇ ρeq y) x := by
    intro k x hx
    have hgrad_diff : DifferentiableAt ℝ (∇ (ρstg k)) x := by
      have hf : DifferentiableAt ℝ (fderiv ℝ (ρstg k)) x :=
        ((hρ_c2 k x hx).fderiv_right (by norm_num)).differentiableAt one_ne_zero
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.differentiableAt.comp x hf
    have hsub_diff : DifferentiableAt ℝ
        (fun y ↦ ∇ (ρstg k) y - (ρstg k y / ρeq y) • ∇ ρeq y) x :=
      hgrad_diff.sub (hlin_diff k x hx)
    have hsmul_diff : DifferentiableAt ℝ
        (fun y ↦ ((dt * T.implicit.matrix k k) / ε ^ 2) •
          (∇ (ρstg k) y - (ρstg k y / ρeq y) • ∇ ρeq y)) x :=
      hsub_diff.const_smul ((dt * T.implicit.matrix k k) / ε ^ 2)
    rw [divergence_sub (hqhat_diff k x hx) hsmul_diff,
      divergence_const_smul ((dt * T.implicit.matrix k k) / ε ^ 2) hsub_diff,
      divergence_sub hgrad_diff (hlin_diff k x hx),
      divergence_gradient_eq_laplacian (hρ_c2 k x hx)]
    ring
  have hdiv_eq : ∀ k x, x ∈ U →
      (∀ y ∈ U, qstg k y =
        higherOrderExplicitStageMomentum T γ ε dt φ ρeq qₙ ρstg qstg k y -
          ((dt * T.implicit.matrix k k) / ε ^ 2) •
            (∇ (ρstg k) y - (ρstg k y / ρeq y) • ∇ ρeq y)) →
      divergence (qstg k) x =
        divergence (higherOrderExplicitStageMomentum T γ ε dt φ ρeq qₙ ρstg qstg k) x -
          ((dt * T.implicit.matrix k k) / ε ^ 2) * Δ (ρstg k) x +
          ((dt * T.implicit.matrix k k) / ε ^ 2) *
            divergence (fun y ↦ (ρstg k y / ρeq y) • ∇ ρeq y) x := by
    intro k x hx hq_eq
    have hev : qstg k =ᶠ[nhds x] fun y ↦
        higherOrderExplicitStageMomentum T γ ε dt φ ρeq qₙ ρstg qstg k y -
          ((dt * T.implicit.matrix k k) / ε ^ 2) •
            (∇ (ρstg k) y - (ρstg k y / ρeq y) • ∇ ρeq y) :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hq_eq
    have hdiv_congr : divergence (qstg k) x = divergence
        (fun y ↦ higherOrderExplicitStageMomentum T γ ε dt φ ρeq qₙ ρstg qstg k y -
          ((dt * T.implicit.matrix k k) / ε ^ 2) •
            (∇ (ρstg k) y - (ρstg k y / ρeq y) • ∇ ρeq y)) x := by
      simp only [divergence_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hev_i : (fun y ↦ (qstg k y).ofLp i) =ᶠ[nhds x]
          (fun y ↦ (higherOrderExplicitStageMomentum T γ ε dt φ ρeq qₙ ρstg qstg k y -
            ((dt * T.implicit.matrix k k) / ε ^ 2) •
              (∇ (ρstg k) y - (ρstg k y / ρeq y) • ∇ ρeq y)).ofLp i) :=
        hev.fun_comp (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i)
      rw [hev_i.fderiv_eq]
    rw [hdiv_congr, hdiv_rec k x hx]
  constructor
  · intro h x hx
    have hmom : ∀ k y, y ∈ U → qstg k y =
        higherOrderExplicitStageMomentum T γ ε dt φ ρeq qₙ ρstg qstg k y -
          ((dt * T.implicit.matrix k k) / ε ^ 2) •
            (∇ (ρstg k) y - (ρstg k y / ρeq y) • ∇ ρeq y) := by
      intro k y hy
      rw [← hq_split k y]
      exact (h y hy).2.1 k
    refine ⟨fun k ↦ ?_, fun k ↦ hmom k x hx, (h x hx).2.2.1, (h x hx).2.2.2⟩
    have hmass := (h x hx).1 k
    rw [hrho_split k x, hdiv_eq k x hx (hmom k)] at hmass
    linear_combination hmass
  · intro h x hx
    have hmom : ∀ k y, y ∈ U → qstg k y =
        higherOrderExplicitStageMomentum T γ ε dt φ ρeq qₙ ρstg qstg k y -
          ((dt * T.implicit.matrix k k) / ε ^ 2) •
            (∇ (ρstg k) y - (ρstg k y / ρeq y) • ∇ ρeq y) :=
      fun k y hy ↦ (h y hy).2.1 k
    refine ⟨fun k ↦ ?_, fun k ↦ by rw [hq_split k x]; exact hmom k x hx,
      (h x hx).2.2.1, (h x hx).2.2.2⟩
    rw [hrho_split k x, hdiv_eq k x hx (hmom k)]
    have hell := (h x hx).1 k
    linear_combination hell

/-- Remark in Section 3.2: applying the higher-order scheme with the
`ARS(1,1,1)` tableau yields stage $0$ equal to $(\rho^n, \mathbf{q}^n)$
and stage $1$ equivalent to the first-order time semi-discrete scheme. -/
theorem ars111_stageSystem_iff_firstOrder
    {γ ε dt : ℝ} (hdt : dt ≠ 0)
    (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρₙ ρₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (qₙ qₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρstg : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ)
    (qstg : Fin 2 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) :
    (∀ x ∈ U, IsHigherOrderStageSystem ars111Tableau γ ε dt φ ρeq ρₙ ρₙ₁ qₙ qₙ₁ ρstg qstg x) ↔
    (∀ x ∈ U, ρstg 0 x = ρₙ x ∧ qstg 0 x = qₙ x ∧
      ρₙ₁ x = ρstg 1 x ∧ qₙ₁ x = qstg 1 x ∧
      IsFirstOrderTimeSemiDiscrete γ ε dt φ ρeq (ρstg 0) ρₙ₁ (qstg 0) qₙ₁ x) := by
  have hf0 : Finset.univ.filter (· ≤ (0 : Fin 2)) = {(0 : Fin 2)} := by decide
  have hf0_lt : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by decide
  have hf1 : Finset.univ.filter (· ≤ (1 : Fin 2)) = {(0 : Fin 2), (1 : Fin 2)} := by decide
  have hf1_lt : Finset.univ.filter (· < (1 : Fin 2)) = {(0 : Fin 2)} := by decide
  have h10 : (0 : Fin 2) ≠ 1 := by decide
  have hlast1 : (Fin.last 1 : Fin 2) = 1 := rfl
  have hpoint : ∀ x,
      IsHigherOrderStageSystem ars111Tableau γ ε dt φ ρeq ρₙ ρₙ₁ qₙ qₙ₁ ρstg qstg x ↔
      (ρstg 0 x = ρₙ x ∧ qstg 0 x = qₙ x ∧
        ρₙ₁ x = ρstg 1 x ∧ qₙ₁ x = qstg 1 x ∧
        ρstg 1 x = ρₙ x - dt * divergence (qstg 1) x ∧
        qstg 1 x = qₙ x -
          dt • explicitMomentumTendency γ ε φ ρeq (ρstg 0) (qstg 0) x -
          dt • stiffMomentumTendency ε ρeq (ρstg 1) x) := by
    intro x
    rw [isHigherOrderStageSystem_def, Fin.forall_fin_two, Fin.forall_fin_two]
    simp only [hf0, hf0_lt, hf1, hf1_lt, Finset.sum_singleton, Finset.sum_empty,
      Finset.sum_pair h10, ars111Tableau_implicit_matrix_zero_zero,
      ars111Tableau_implicit_matrix_one_zero, ars111Tableau_implicit_matrix_one_one,
      ars111Tableau_explicit_matrix_one_zero, zero_mul, zero_smul, one_mul, one_smul, mul_zero,
      sub_zero, hlast1]
    constructor
    · rintro ⟨⟨hρ0, hρ1⟩, ⟨hq0, hq1⟩, hlast_ρ, hlast_q⟩
      have hρ0' : ρstg 0 x = ρₙ x := by linarith
      have hq0' : qstg 0 x = qₙ x := by simpa using hq0
      have hρ1' : ρstg 1 x = ρₙ x - dt * divergence (qstg 1) x := by linarith
      have hq1' : qstg 1 x = qₙ x -
          dt • explicitMomentumTendency γ ε φ ρeq (ρstg 0) (qstg 0) x -
          dt • stiffMomentumTendency ε ρeq (ρstg 1) x := by
        simpa [zero_add] using hq1
      exact ⟨hρ0', hq0', hlast_ρ, hlast_q, hρ1', hq1'⟩
    · rintro ⟨hρ0, hq0, hlast_ρ, hlast_q, hρ1, hq1⟩
      refine ⟨⟨by linarith, by linarith⟩, ⟨by simpa using hq0, by simpa [zero_add] using hq1⟩,
        hlast_ρ, hlast_q⟩
  constructor
  · intro h x hx
    obtain ⟨hρ0, hq0, hlast_ρ, hlast_q, hρ1, hq1⟩ := (hpoint x).mp (h x hx)
    have hev_q : qₙ₁ =ᶠ[nhds x] qstg 1 :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ ((hpoint y).mp (h y hy)).2.2.2.1
    have hdiv_eq : divergence qₙ₁ x = divergence (qstg 1) x := by
      simp only [divergence_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hev_i : (fun y ↦ (qₙ₁ y).ofLp i) =ᶠ[nhds x] (fun y ↦ (qstg 1 y).ofLp i) :=
        hev_q.fun_comp (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i)
      rw [hev_i.fderiv_eq]
    have hev_ρ : ρₙ₁ =ᶠ[nhds x] ρstg 1 :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ ((hpoint y).mp (h y hy)).2.2.1
    have hgrad_eq : ∇ ρₙ₁ x = ∇ (ρstg 1) x := by
      simp only [gradient, hev_ρ.fderiv_eq]
    refine ⟨hρ0, hq0, hlast_ρ, hlast_q, ?_⟩
    rw [isFirstOrderTimeSemiDiscrete_iff]
    refine ⟨?_, ?_⟩
    · rw [hdiv_eq, hlast_ρ, hρ0, hρ1]
      field_simp [hdt]
      ring
    · rw [hlast_q, hq0, hgrad_eq, hlast_ρ]
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hq1
      simp only [explicitMomentumTendency_def, stiffMomentumTendency_def,
        WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_zero, Pi.zero_apply] at hi ⊢
      rw [hi]
      field_simp [hdt]
      ring
  · intro h x hx
    obtain ⟨hρ0, hq0, hlast_ρ, hlast_q, hfo⟩ := h x hx
    rw [isFirstOrderTimeSemiDiscrete_iff] at hfo
    have hev_q : qₙ₁ =ᶠ[nhds x] qstg 1 :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ (h y hy).2.2.2.1
    have hdiv_eq : divergence qₙ₁ x = divergence (qstg 1) x := by
      simp only [divergence_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hev_i : (fun y ↦ (qₙ₁ y).ofLp i) =ᶠ[nhds x] (fun y ↦ (qstg 1 y).ofLp i) :=
        hev_q.fun_comp (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i)
      rw [hev_i.fderiv_eq]
    have hev_ρ : ρₙ₁ =ᶠ[nhds x] ρstg 1 :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ (h y hy).2.2.1
    have hgrad_eq : ∇ ρₙ₁ x = ∇ (ρstg 1) x := by
      simp only [gradient, hev_ρ.fderiv_eq]
    refine (hpoint x).mpr ⟨hρ0, hq0, hlast_ρ, hlast_q, ?_, ?_⟩
    · have hmass := hfo.1
      rw [hlast_ρ, hρ0, hdiv_eq] at hmass
      have hmul := congrArg (dt * ·) hmass
      simp only [mul_zero] at hmul
      have h1 : dt * ((ρstg 1 x - ρₙ x) / dt) = ρstg 1 x - ρₙ x := by
        field_simp [hdt]
      linear_combination hmul - h1
    · have hmom := hfo.2
      rw [hlast_q, hq0, hlast_ρ, hgrad_eq] at hmom
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hmom
      simp only [explicitMomentumTendency_def, stiffMomentumTendency_def,
        WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_zero, Pi.zero_apply] at hi ⊢
      field_simp [hdt] at hi
      rw [mul_zero] at hi
      linear_combination hi

end HigherOrderSchemes

section HigherOrderAsymptotics

variable {d s : ℕ}

/-- Asymptotic $\mathcal{O}(\varepsilon^{-2})$ and $\mathcal{O}(\varepsilon^0)$ multi-scale stage
equations for an $(s + 1)$-stage DIRK-GSA IMEX-RK scheme. -/
@[expose] def IsHigherOrderAsymptoticStageLimit
    (T : IMEXButcherTableau (s + 1))
    (γ dt : ℝ)
    (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ₀ₙ ρ₀ₙ₁ ρ₂ₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ₙ u₀ₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ₀stg ρ₂stg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀stg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ k : Fin (s + 1),
    ∑ ℓ ∈ Finset.univ.filter (· < k),
      T.explicit.matrix k ℓ •
        ((∇ (fun y ↦ isentropicPressure γ (ρ₀stg ℓ y)) x + ρ₀stg ℓ x • ∇ φ x) -
          (∇ (ρ₀stg ℓ) x - (ρ₀stg ℓ x / ρeq x) • ∇ ρeq x)) +
    ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
      T.implicit.matrix k ℓ •
        (∇ (ρ₀stg ℓ) x - (ρ₀stg ℓ x / ρeq x) • ∇ ρeq x) = 0) ∧
  (∀ k : Fin (s + 1),
    ρ₀stg k x = ρ₀ₙ x - dt * ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
      T.implicit.matrix k ℓ * divergence (fun y ↦ ρ₀stg ℓ y • u₀stg ℓ y) x) ∧
  (∀ k : Fin (s + 1),
    ρ₀stg k x • u₀stg k x = ρ₀ₙ x • u₀ₙ x -
      dt • ∑ ℓ ∈ Finset.univ.filter (· < k),
        T.explicit.matrix k ℓ •
          (tensorDivergence (ρ₀stg ℓ) (u₀stg ℓ) x +
            (∇ (fun y ↦ ρ₂stg ℓ y * isentropicPressureDeriv γ (ρ₀stg ℓ y)) x +
              ρ₂stg ℓ x • ∇ φ x) -
            (∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x)) -
      dt • ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
        T.implicit.matrix k ℓ •
          (∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x)) ∧
  ρ₀ₙ₁ x = ρ₀stg (Fin.last s) x ∧
  ρ₂ₙ₁ x = ρ₂stg (Fin.last s) x ∧
  u₀ₙ₁ x = u₀stg (Fin.last s) x

lemma isHigherOrderAsymptoticStageLimit_def
    (T : IMEXButcherTableau (s + 1))
    (γ dt : ℝ)
    (φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ)
    (ρ₀ₙ ρ₀ₙ₁ ρ₂ₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ₙ u₀ₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ₀stg ρ₂stg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀stg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    IsHigherOrderAsymptoticStageLimit T γ dt φ ρeq ρ₀ₙ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ u₀ₙ₁
        ρ₀stg ρ₂stg u₀stg x =
      ((∀ k : Fin (s + 1),
        ∑ ℓ ∈ Finset.univ.filter (· < k),
          T.explicit.matrix k ℓ •
            ((∇ (fun y ↦ isentropicPressure γ (ρ₀stg ℓ y)) x + ρ₀stg ℓ x • ∇ φ x) -
              (∇ (ρ₀stg ℓ) x - (ρ₀stg ℓ x / ρeq x) • ∇ ρeq x)) +
        ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
          T.implicit.matrix k ℓ •
            (∇ (ρ₀stg ℓ) x - (ρ₀stg ℓ x / ρeq x) • ∇ ρeq x) = 0) ∧
      (∀ k : Fin (s + 1),
        ρ₀stg k x = ρ₀ₙ x - dt * ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
          T.implicit.matrix k ℓ * divergence (fun y ↦ ρ₀stg ℓ y • u₀stg ℓ y) x) ∧
      (∀ k : Fin (s + 1),
        ρ₀stg k x • u₀stg k x = ρ₀ₙ x • u₀ₙ x -
          dt • ∑ ℓ ∈ Finset.univ.filter (· < k),
            T.explicit.matrix k ℓ •
              (tensorDivergence (ρ₀stg ℓ) (u₀stg ℓ) x +
                (∇ (fun y ↦ ρ₂stg ℓ y * isentropicPressureDeriv γ (ρ₀stg ℓ y)) x +
                  ρ₂stg ℓ x • ∇ φ x) -
                (∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x)) -
          dt • ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
            T.implicit.matrix k ℓ •
              (∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x)) ∧
      ρ₀ₙ₁ x = ρ₀stg (Fin.last s) x ∧
      ρ₂ₙ₁ x = ρ₂stg (Fin.last s) x ∧
      u₀ₙ₁ x = u₀stg (Fin.last s) x) := rfl

@[simp, grind =]
lemma isHigherOrderAsymptoticStageLimit_iff
    {T : IMEXButcherTableau (s + 1)}
    {γ dt : ℝ}
    {φ ρeq : EuclideanSpace ℝ (Fin d) → ℝ}
    {ρ₀ₙ ρ₀ₙ₁ ρ₂ₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ₙ u₀ₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀stg ρ₂stg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀stg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    IsHigherOrderAsymptoticStageLimit T γ dt φ ρeq ρ₀ₙ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ u₀ₙ₁
        ρ₀stg ρ₂stg u₀stg x ↔
      (∀ k : Fin (s + 1),
        ∑ ℓ ∈ Finset.univ.filter (· < k),
          T.explicit.matrix k ℓ •
            ((∇ (fun y ↦ isentropicPressure γ (ρ₀stg ℓ y)) x + ρ₀stg ℓ x • ∇ φ x) -
              (∇ (ρ₀stg ℓ) x - (ρ₀stg ℓ x / ρeq x) • ∇ ρeq x)) +
        ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
          T.implicit.matrix k ℓ •
            (∇ (ρ₀stg ℓ) x - (ρ₀stg ℓ x / ρeq x) • ∇ ρeq x) = 0) ∧
      (∀ k : Fin (s + 1),
        ρ₀stg k x = ρ₀ₙ x - dt * ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
          T.implicit.matrix k ℓ * divergence (fun y ↦ ρ₀stg ℓ y • u₀stg ℓ y) x) ∧
      (∀ k : Fin (s + 1),
        ρ₀stg k x • u₀stg k x = ρ₀ₙ x • u₀ₙ x -
          dt • ∑ ℓ ∈ Finset.univ.filter (· < k),
            T.explicit.matrix k ℓ •
              (tensorDivergence (ρ₀stg ℓ) (u₀stg ℓ) x +
                (∇ (fun y ↦ ρ₂stg ℓ y * isentropicPressureDeriv γ (ρ₀stg ℓ y)) x +
                  ρ₂stg ℓ x • ∇ φ x) -
                (∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x)) -
          dt • ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
            T.implicit.matrix k ℓ •
              (∇ (ρ₂stg ℓ) x - (ρ₂stg ℓ x / ρeq x) • ∇ ρeq x)) ∧
      ρ₀ₙ₁ x = ρ₀stg (Fin.last s) x ∧
      ρ₂ₙ₁ x = ρ₂stg (Fin.last s) x ∧
      u₀ₙ₁ x = u₀stg (Fin.last s) x := Iff.rfl

private lemma integrableOn_divergence_Icc
    {a b : Fin (d + 1) → ℝ}
    {q : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hq_c1 : ∀ x ∈ WithLp.toLp 2 '' Set.Icc a b, ContDiffAt ℝ 1 q x) :
    IntegrableOn (fun x : Fin (d + 1) → ℝ ↦ divergence q (WithLp.toLp 2 x)) (Set.Icc a b) := by
  let Ω := WithLp.toLp 2 '' Set.Icc a b
  let eL : (Fin (d + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm.toContinuousLinearEquiv
  have hcont_div : ContinuousOn
      (fun x : Fin (d + 1) → ℝ ↦ divergence q (WithLp.toLp 2 x)) (Set.Icc a b) := by
    have hdiv_eq_sum :
        (fun x : Fin (d + 1) → ℝ ↦ divergence q (WithLp.toLp 2 x)) =
        fun x ↦ ∑ i : Fin (d + 1),
          (fderiv ℝ (fun y ↦ (q y).ofLp i) (WithLp.toLp 2 x)) (EuclideanSpace.single i 1) := by
      ext x
      exact divergence_def _ _
    rw [hdiv_eq_sum]
    have hterm : ∀ i : Fin (d + 1), ContinuousOn
        (fun x : Fin (d + 1) → ℝ ↦
          (fderiv ℝ (fun y ↦ (q y).ofLp i) (WithLp.toLp 2 x))
            (EuclideanSpace.single i 1)) (Set.Icc a b) := by
      intro i x hx
      have hxΩ : WithLp.toLp 2 x ∈ Ω := ⟨x, hx, rfl⟩
      have hproj : ContDiffAt ℝ 1 (fun y ↦ (q y).ofLp i) (WithLp.toLp 2 x) :=
        (((ContinuousLinearMap.proj i).comp
          (WithLp.linearEquiv 2 ℝ
            (Fin (d + 1) → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
          ).contDiff.contDiffAt).comp (WithLp.toLp 2 x) (hq_c1 _ hxΩ)
      have hfd_cont : ContinuousAt (fderiv ℝ (fun y ↦ (q y).ofLp i)) (WithLp.toLp 2 x) :=
        hproj.continuousAt_fderiv one_ne_zero
      have h1 : ContinuousAt (fun y ↦ (fderiv ℝ (fun z ↦ (q z).ofLp i) y)
          (EuclideanSpace.single i 1)) (WithLp.toLp 2 x) :=
        (ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single i 1)).continuous.continuousAt.comp hfd_cont
      exact (h1.comp eL.continuous.continuousAt).continuousWithinAt
    induction (Finset.univ : Finset (Fin (d + 1))) using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert i s hi ih =>
      have hsum :
          (fun x : Fin (d + 1) → ℝ ↦ ∑ j ∈ insert i s,
            (fderiv ℝ (fun y ↦ (q y).ofLp j) (WithLp.toLp 2 x))
              (EuclideanSpace.single j 1)) =
          (fun x : Fin (d + 1) → ℝ ↦
            (fderiv ℝ (fun y ↦ (q y).ofLp i) (WithLp.toLp 2 x))
              (EuclideanSpace.single i 1) +
            ∑ j ∈ s,
              (fderiv ℝ (fun y ↦ (q y).ofLp j) (WithLp.toLp 2 x))
                (EuclideanSpace.single j 1)) := by
        ext x
        exact Finset.sum_insert hi
      rw [hsum]
      exact (hterm i).add ih
  exact hcont_div.integrableOn_Icc

private lemma isOpen_image_boxOpen {d : ℕ} (a' b' : Fin (d + 1) → ℝ) :
    IsOpen (WithLp.toLp 2 '' Set.pi Set.univ fun i ↦ Set.Ioo (a' i) (b' i)) := by
  let eL : (Fin (d + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (d + 1) → ℝ)).symm.toContinuousLinearEquiv
  have hpre :
      (WithLp.toLp 2 '' Set.pi Set.univ fun i ↦ Set.Ioo (a' i) (b' i)) =
        eL.symm ⁻¹' (Set.pi Set.univ fun i ↦ Set.Ioo (a' i) (b' i)) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy; exact ⟨eL.symm y, hy, eL.apply_symm_apply y⟩
  rw [hpre]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage eL.symm.continuous

private lemma image_Icc_subset_boxOpen {d : ℕ} {a' a b b' : Fin (d + 1) → ℝ}
    (ha'a : ∀ i, a' i < a i) (hbb' : ∀ i, b i < b' i) :
    WithLp.toLp 2 '' Set.Icc a b ⊆
      WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, fun i _ ↦ ⟨lt_of_lt_of_le (ha'a i) (hx.1 i), lt_of_le_of_lt (hx.2 i) (hbb' i)⟩, rfl⟩

/-- Single-stage density projection step for any stage $k$ with $a_{k,k} \neq 0$, assuming all
earlier stages $\ell < k$ satisfy $\rho^\ell_{(0)} = \rho_{\mathrm{eq}}$ on $U$. -/
theorem higherOrder_stage_density_step
    {T : IMEXButcherTableau (s + 1)} (k : Fin (s + 1))
    (hdiagk : T.implicit.matrix k k ≠ 0)
    {γ dt : ℝ}
    {a' a b b' : Fin (d + 1) → ℝ}
    (ha'a : ∀ i, a' i < a i) (hlt : ∀ i, a i < b i) (hbb' : ∀ i, b i < b' i)
    {φ ρeq ρ₀ₙ ρ₀ₙ₁ ρ₂ₙ₁ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {u₀ₙ u₀ₙ₁ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {ρ₀stg ρ₂stg : Fin (s + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {u₀stg : Fin (s + 1) → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hρeq_pos : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      0 < ρeq x)
    (hρeq_cont : ContinuousOn ρeq
      (WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i))))
    (hρeq_diff : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      DifferentiableAt ℝ ρeq x)
    (hρeq_hb : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsHydrostaticBalance γ φ ρeq x)
    (hρeq_lhb : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsLinearHydrostaticBalance ρeq ρeq x)
    (hρ₀ₙ_int : IntegrableOn (fun x : Fin (d + 1) → ℝ ↦ ρ₀ₙ (WithLp.toLp 2 x)) (Set.Icc a b))
    (hmass_init :
      (∫ x in Set.Icc a b, ρ₀ₙ (WithLp.toLp 2 x)) =
      (∫ x in Set.Icc a b, ρeq (WithLp.toLp 2 x)))
    (hρ₀stg_diff_k : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      DifferentiableAt ℝ (ρ₀stg k) x)
    (hq_c1 : ∀ ℓ x, x ∈ WithLp.toLp 2 '' Set.Icc a b →
      ContDiffAt ℝ 1 (fun y ↦ ρ₀stg ℓ y • u₀stg ℓ y) x)
    (hbc : ∀ ℓ,
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀stg ℓ (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀stg ℓ (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i =
        (ρ₀stg ℓ (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀stg ℓ (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i) ∨
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀stg ℓ (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀stg ℓ (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i = 0 ∧
        (ρ₀stg ℓ (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀stg ℓ (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i = 0))
    (hlim : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsHigherOrderAsymptoticStageLimit T γ dt φ ρeq ρ₀ₙ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ u₀ₙ₁
        ρ₀stg ρ₂stg u₀stg x)
    (hprev : ∀ ℓ < k,
      ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
        ρ₀stg ℓ x = ρeq x) :
    ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      ρ₀stg k x = ρeq x := by
  let boxOpen : Set (Fin (d + 1) → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (a' i) (b' i)
  let U := WithLp.toLp 2 '' boxOpen
  let Ω := WithLp.toLp 2 '' Set.Icc a b
  have hU_open : IsOpen U := isOpen_image_boxOpen a' b'
  have hΩU : Ω ⊆ U := image_Icc_subset_boxOpen ha'a hbb'
  have hρeq_int_pos : 0 < ∫ x in Set.Icc a b, ρeq (WithLp.toLp 2 x) :=
    integral_pos_of_pos_on_box hlt (hρeq_cont.mono hΩU) (fun x hx ↦ hρeq_pos x (hΩU hx))
  have hlhb_k : ∀ x ∈ U, IsLinearHydrostaticBalance ρeq (ρ₀stg k) x := by
    intro x hx
    have heq_lt : ∀ ℓ < k, ρ₀stg ℓ =ᶠ[nhds x] ρeq :=
      fun ℓ hℓ ↦ Filter.eventuallyEq_of_mem (hU_open.mem_nhds hx) (hprev ℓ hℓ)
    have h_lhb_lt : ∀ ℓ < k,
        ∇ (ρ₀stg ℓ) x - (ρ₀stg ℓ x / ρeq x) • ∇ ρeq x = 0 := by
      intro ℓ hℓ
      have hgrad : ∇ (ρ₀stg ℓ) x = ∇ ρeq x := by
        simp only [gradient, (heq_lt ℓ hℓ).fderiv_eq]
      rw [hgrad, hprev ℓ hℓ x hx]
      exact isLinearHydrostaticBalance_iff.mp (hρeq_lhb x hx)
    have h_hb_lt : ∀ ℓ < k,
        ∇ (fun y ↦ isentropicPressure γ (ρ₀stg ℓ y)) x + ρ₀stg ℓ x • ∇ φ x = 0 := by
      intro ℓ hℓ
      have hev_p : (fun y ↦ isentropicPressure γ (ρ₀stg ℓ y)) =ᶠ[nhds x]
          (fun y ↦ isentropicPressure γ (ρeq y)) :=
        (heq_lt ℓ hℓ).fun_comp (isentropicPressure γ)
      have hgrad_p : ∇ (fun y ↦ isentropicPressure γ (ρ₀stg ℓ y)) x =
          ∇ (fun y ↦ isentropicPressure γ (ρeq y)) x := by
        simp only [gradient, hev_p.fderiv_eq]
      rw [hgrad_p, hprev ℓ hℓ x hx]
      exact add_eq_zero_iff_eq_neg.mpr (isHydrostaticBalance_iff.mp (hρeq_hb x hx))
    have h1 := (hlim x hx).1 k
    have hsum_exp :
        ∑ ℓ ∈ Finset.univ.filter (· < k),
          T.explicit.matrix k ℓ •
            ((∇ (fun y ↦ isentropicPressure γ (ρ₀stg ℓ y)) x + ρ₀stg ℓ x • ∇ φ x) -
              (∇ (ρ₀stg ℓ) x - (ρ₀stg ℓ x / ρeq x) • ∇ ρeq x)) = 0 := by
      refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      have hℓ_lt : ℓ < k := (Finset.mem_filter.mp hℓ).2
      rw [h_hb_lt ℓ hℓ_lt, h_lhb_lt ℓ hℓ_lt, sub_zero, smul_zero]
    rw [filter_le_eq_insert_filter_lt k, Finset.sum_insert (by simp)] at h1
    have hsum_imp :
        ∑ ℓ ∈ Finset.univ.filter (· < k),
          T.implicit.matrix k ℓ •
            (∇ (ρ₀stg ℓ) x - (ρ₀stg ℓ x / ρeq x) • ∇ ρeq x) = 0 := by
      refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      have hℓ_lt : ℓ < k := (Finset.mem_filter.mp hℓ).2
      rw [h_lhb_lt ℓ hℓ_lt, smul_zero]
    rw [hsum_exp, hsum_imp, zero_add, add_zero] at h1
    exact (smul_eq_zero.mp h1).resolve_left hdiagk
  have hK_box : ∀ (a'' b'' : Fin (d + 1) → ℝ),
      (∀ i, a' i < a'' i) → (∀ i, a'' i ≤ a i) →
      (∀ i, b i ≤ b'' i) → (∀ i, b'' i < b' i) →
      ∀ x ∈ WithLp.toLp 2 '' Set.Icc a'' b'', ρ₀stg k x = ρeq x := by
    intro a'' b'' ha'a'' ha''a hbb'' hb''b'
    have hΩ''U : WithLp.toLp 2 '' Set.Icc a'' b'' ⊆ U := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, fun i _ ↦ ⟨lt_of_lt_of_le (ha'a'' i) (hx.1 i),
        lt_of_le_of_lt (hx.2 i) (hb''b' i)⟩, rfl⟩
    obtain ⟨K, hK⟩ := eq_const_mul_of_isLinearHydrostaticBalance
      (fun x hx ↦ hρeq_diff x (hΩ''U hx))
      (fun x hx ↦ hρ₀stg_diff_k x (hΩ''U hx))
      (fun x hx ↦ hρeq_pos x (hΩ''U hx))
      (fun x hx ↦ hlhb_k x (hΩ''U hx))
    have hΩΩ'' : Ω ⊆ WithLp.toLp 2 '' Set.Icc a'' b'' := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, ⟨fun i ↦ le_trans (ha''a i) (hx.1 i),
        fun i ↦ le_trans (hx.2 i) (hbb'' i)⟩, rfl⟩
    have hint_lhs :
        (∫ x in Set.Icc a b, ρ₀stg k (WithLp.toLp 2 x)) =
        K * ∫ x in Set.Icc a b, ρeq (WithLp.toLp 2 x) := by
      have hcongr : Set.EqOn
          (fun x : Fin (d + 1) → ℝ ↦ ρ₀stg k (WithLp.toLp 2 x))
          (fun x : Fin (d + 1) → ℝ ↦ K * ρeq (WithLp.toLp 2 x)) (Set.Icc a b) := by
        intro x hx; dsimp only; exact hK _ (hΩΩ'' ⟨x, hx, rfl⟩)
      rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_const_mul]
    have hdiv_zero : ∀ ℓ : Fin (s + 1),
        (∫ x in Set.Icc a b,
          divergence (fun y ↦ ρ₀stg ℓ y • u₀stg ℓ y) (WithLp.toLp 2 x)) = 0 :=
      fun ℓ ↦ integral_divergence_box_eq_zero (fun i ↦ (hlt i).le) (hq_c1 ℓ) (hbc ℓ)
    have hint_sum :
        (∫ x in Set.Icc a b,
          ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
            T.implicit.matrix k ℓ *
              divergence (fun y ↦ ρ₀stg ℓ y • u₀stg ℓ y) (WithLp.toLp 2 x)) = 0 := by
      rw [MeasureTheory.integral_finsetSum _ (fun ℓ _ ↦
        (integrableOn_divergence_Icc (hq_c1 ℓ)).const_mul _)]
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      rw [integral_const_mul, hdiv_zero ℓ, mul_zero]
    have hint_rhs :
        (∫ x in Set.Icc a b,
          (ρ₀ₙ (WithLp.toLp 2 x) - dt * ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
            T.implicit.matrix k ℓ *
              divergence (fun y ↦ ρ₀stg ℓ y • u₀stg ℓ y) (WithLp.toLp 2 x))) =
        ∫ x in Set.Icc a b, ρeq (WithLp.toLp 2 x) := by
      have hint_s : IntegrableOn
          (fun x : Fin (d + 1) → ℝ ↦
            dt * ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
              T.implicit.matrix k ℓ *
                divergence (fun y ↦ ρ₀stg ℓ y • u₀stg ℓ y) (WithLp.toLp 2 x))
          (Set.Icc a b) := by
        refine Integrable.const_mul ?_ dt
        induction (Finset.univ.filter (· ≤ k)) using Finset.induction_on with
        | empty => simp
        | insert ℓ S hℓ ih =>
          simp_rw [Finset.sum_insert hℓ]
          exact ((integrableOn_divergence_Icc (hq_c1 ℓ)).const_mul _).add ih
      rw [integral_sub hρ₀ₙ_int hint_s, integral_const_mul, hint_sum, mul_zero,
        sub_zero, hmass_init]
    have heq_int :
        (∫ x in Set.Icc a b, ρ₀stg k (WithLp.toLp 2 x)) =
        ∫ x in Set.Icc a b,
          (ρ₀ₙ (WithLp.toLp 2 x) - dt * ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
            T.implicit.matrix k ℓ *
              divergence (fun y ↦ ρ₀stg ℓ y • u₀stg ℓ y) (WithLp.toLp 2 x)) := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
      exact (hlim (WithLp.toLp 2 x) (hΩU ⟨x, hx, rfl⟩)).2.1 k
    rw [hint_lhs, hint_rhs] at heq_int
    have hK1 : K = 1 := by
      have hsub : (K - 1) * ∫ x in Set.Icc a b, ρeq (WithLp.toLp 2 x) = 0 := by linarith
      rcases mul_eq_zero.mp hsub with h1 | h2 <;> linarith
    intro x hx
    rw [hK x hx, hK1, one_mul]
  rintro _ ⟨x, hx, rfl⟩
  let a'' : Fin (d + 1) → ℝ := fun i ↦ min (a i) ((a' i + x i) / 2)
  let b'' : Fin (d + 1) → ℝ := fun i ↦ max (b i) ((x i + b' i) / 2)
  have hxi : ∀ i, a' i < x i ∧ x i < b' i := fun i ↦ hx i (Set.mem_univ i)
  refine hK_box a'' b'' (fun i ↦ ?_) (fun i ↦ min_le_left _ _)
    (fun i ↦ le_max_left _ _) (fun i ↦ ?_) (WithLp.toLp 2 x) ⟨x, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, rfl⟩
  · exact lt_min (ha'a i) (by linarith [(hxi i).1])
  · exact max_lt (hbb' i) (by linarith [(hxi i).2])
  · exact min_le_of_right_le (by linarith [(hxi i).1])
  · exact le_max_of_le_right (by linarith [(hxi i).2])

/-- Single-stage divergence-free projection step for any stage $k$ with $a_{k,k} \neq 0$, assuming
$\rho^n_{(0)} = \rho^k_{(0)} = \rho_{\mathrm{eq}}$ and earlier stages are divergence-free. -/
theorem higherOrder_stage_divergence_step
    {T : IMEXButcherTableau (s + 1)} (k : Fin (s + 1))
    (hdiagk : T.implicit.matrix k k ≠ 0)
    {γ dt : ℝ} (hdt : dt ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin d))}
    {φ ρeq ρ₀ₙ ρ₀ₙ₁ ρ₂ₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ₙ u₀ₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀stg ρ₂stg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀stg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ₀ₙ_eq : ∀ x ∈ U, ρ₀ₙ x = ρeq x)
    (hρ₀stg_k : ∀ x ∈ U, ρ₀stg k x = ρeq x)
    (hlim : ∀ x ∈ U,
      IsHigherOrderAsymptoticStageLimit T γ dt φ ρeq ρ₀ₙ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ u₀ₙ₁
        ρ₀stg ρ₂stg u₀stg x)
    (hprev : ∀ ℓ < k, ∀ x ∈ U, divergence (fun y ↦ ρ₀stg ℓ y • u₀stg ℓ y) x = 0) :
    ∀ x ∈ U, divergence (fun y ↦ ρ₀stg k y • u₀stg k y) x = 0 := by
  intro x hx
  have hm := (hlim x hx).2.1 k
  rw [hρ₀stg_k x hx, hρ₀ₙ_eq x hx] at hm
  have hsum0 : ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
      T.implicit.matrix k ℓ * divergence (fun y ↦ ρ₀stg ℓ y • u₀stg ℓ y) x = 0 := by
    have hsub : dt * ∑ ℓ ∈ Finset.univ.filter (· ≤ k),
        T.implicit.matrix k ℓ * divergence (fun y ↦ ρ₀stg ℓ y • u₀stg ℓ y) x = 0 := by
      linarith
    exact (mul_eq_zero.mp hsub).resolve_left hdt
  rw [filter_le_eq_insert_filter_lt k, Finset.sum_insert (by simp)] at hsum0
  have hlt0 : ∑ ℓ ∈ Finset.univ.filter (· < k),
      T.implicit.matrix k ℓ * divergence (fun y ↦ ρ₀stg ℓ y • u₀stg ℓ y) x = 0 := by
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    rw [hprev ℓ (Finset.mem_filter.mp hℓ).2 x hx, mul_zero]
  rw [hlt0, add_zero] at hsum0
  exact (mul_eq_zero.mp hsum0).resolve_left hdiagk

/-- Stagewise density projection lemma for Type-A DIRK-GSA schemes: on a box
$\Omega = \prod_{i=1}^{d+1} [a_i, b_i]$ inside an open box
$U = \prod_{i=1}^{d+1} (a'_i, b'_i)$,
if the initial leading density $\rho^n_{(0)}$ has total mass equal to
$\int_\Omega \rho_{\mathrm{eq}}$,
then every intermediate stage leading density $\rho^k_{(0)}$ equals $\rho_{\mathrm{eq}}$ on $U$
(and hence $\rho^{n+1}_{(0)} = \rho_{\mathrm{eq}}$), even when $(\rho^n, \mathbf{u}^n)$ is
ill-prepared. -/
theorem higherOrder_stage_density_eq_rhoeq
    {T : IMEXButcherTableau (s + 1)}
    (hdiag : ∀ k : Fin (s + 1), T.implicit.matrix k k ≠ 0)
    {γ dt : ℝ}
    {a' a b b' : Fin (d + 1) → ℝ}
    (ha'a : ∀ i, a' i < a i) (hlt : ∀ i, a i < b i) (hbb' : ∀ i, b i < b' i)
    {φ ρeq ρ₀ₙ ρ₀ₙ₁ ρ₂ₙ₁ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {u₀ₙ u₀ₙ₁ : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {ρ₀stg ρ₂stg : Fin (s + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {u₀stg : Fin (s + 1) → EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    (hρeq_pos : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      0 < ρeq x)
    (hρeq_cont : ContinuousOn ρeq
      (WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i))))
    (hρeq_diff : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      DifferentiableAt ℝ ρeq x)
    (hρeq_hb : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsHydrostaticBalance γ φ ρeq x)
    (hρeq_lhb : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsLinearHydrostaticBalance ρeq ρeq x)
    (hρ₀ₙ_int : IntegrableOn (fun x : Fin (d + 1) → ℝ ↦ ρ₀ₙ (WithLp.toLp 2 x)) (Set.Icc a b))
    (hmass_init :
      (∫ x in Set.Icc a b, ρ₀ₙ (WithLp.toLp 2 x)) =
      (∫ x in Set.Icc a b, ρeq (WithLp.toLp 2 x)))
    (hρ₀stg_diff : ∀ k x,
      x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)) →
        DifferentiableAt ℝ (ρ₀stg k) x)
    (hq_c1 : ∀ k x, x ∈ WithLp.toLp 2 '' Set.Icc a b →
      ContDiffAt ℝ 1 (fun y ↦ ρ₀stg k y • u₀stg k y) x)
    (hbc : ∀ k,
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i =
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i) ∨
      (∀ (i : Fin (d + 1)) (x : Fin d → ℝ),
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (b i) x))).ofLp i = 0 ∧
        (ρ₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x)) •
          u₀stg k (WithLp.toLp 2 (Fin.insertNth i (a i) x))).ofLp i = 0))
    (hlim : ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      IsHigherOrderAsymptoticStageLimit T γ dt φ ρeq ρ₀ₙ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ u₀ₙ₁
        ρ₀stg ρ₂stg u₀stg x) :
    (∀ k : Fin (s + 1),
      ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
        ρ₀stg k x = ρeq x) ∧
    (∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
      ρ₀ₙ₁ x = ρeq x) := by
  have hstages_nat : ∀ n : ℕ, ∀ (hn : n < s + 1),
      ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
        ρ₀stg ⟨n, hn⟩ x = ρeq x := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      let k : Fin (s + 1) := ⟨n, hn⟩
      exact higherOrder_stage_density_step k (hdiag k) ha'a hlt hbb' hρeq_pos hρeq_cont
        hρeq_diff hρeq_hb hρeq_lhb hρ₀ₙ_int hmass_init (hρ₀stg_diff k) hq_c1 hbc hlim
        fun ℓ hℓ ↦ ih ℓ.1 hℓ ℓ.2
  have hstages : ∀ k : Fin (s + 1),
      ∀ x ∈ WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Ioo (a' i) (b' i)),
        ρ₀stg k x = ρeq x :=
    fun k ↦ hstages_nat k.1 k.2
  refine ⟨hstages, fun x hx ↦ ?_⟩
  rw [(hlim x hx).2.2.2.1, hstages (Fin.last s) x hx]

/-- Stagewise divergence-free projection lemma: if $\rho^n_{(0)} = \rho_{\mathrm{eq}}$ and every
stage leading density $\rho^k_{(0)} = \rho_{\mathrm{eq}}$ on an open set $U$, then for any
Type-A DIRK scheme ($a_{k,k} \neq 0$) with $\Delta t \neq 0$, every intermediate stage mass flux
satisfies $\nabla \cdot (\rho^k_{(0)} \mathbf{u}^k_{(0)}) = 0$ on $U$. -/
theorem higherOrder_stage_divergence_eq_zero
    {T : IMEXButcherTableau (s + 1)}
    (hdiag : ∀ k : Fin (s + 1), T.implicit.matrix k k ≠ 0)
    {γ dt : ℝ} (hdt : dt ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {φ ρeq ρ₀ₙ ρ₀ₙ₁ ρ₂ₙ₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ₙ u₀ₙ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ₀stg ρ₂stg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀stg : Fin (s + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ₀ₙ_eq : ∀ x ∈ U, ρ₀ₙ x = ρeq x)
    (hρ₀stg_eq : ∀ k : Fin (s + 1), ∀ x ∈ U, ρ₀stg k x = ρeq x)
    (hlim : ∀ x ∈ U,
      IsHigherOrderAsymptoticStageLimit T γ dt φ ρeq ρ₀ₙ ρ₀ₙ₁ ρ₂ₙ₁ u₀ₙ u₀ₙ₁
        ρ₀stg ρ₂stg u₀stg x) :
    (∀ k : Fin (s + 1), ∀ x ∈ U, divergence (fun y ↦ ρ₀stg k y • u₀stg k y) x = 0) ∧
    (∀ x ∈ U, divergence (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) x = 0) := by
  have hstages_nat : ∀ n : ℕ, ∀ (hn : n < s + 1), ∀ x ∈ U,
      divergence (fun y ↦ ρ₀stg ⟨n, hn⟩ y • u₀stg ⟨n, hn⟩ y) x = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      let k : Fin (s + 1) := ⟨n, hn⟩
      exact higherOrder_stage_divergence_step k (hdiag k) hdt hρ₀ₙ_eq (hρ₀stg_eq k) hlim
        fun ℓ hℓ ↦ ih ℓ.1 hℓ ℓ.2
  have hstages : ∀ k : Fin (s + 1), ∀ x ∈ U,
      divergence (fun y ↦ ρ₀stg k y • u₀stg k y) x = 0 :=
    fun k ↦ hstages_nat k.1 k.2
  refine ⟨hstages, fun x hx ↦ ?_⟩
  have hev : (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) =ᶠ[nhds x]
      (fun y ↦ ρ₀stg (Fin.last s) y • u₀stg (Fin.last s) y) := by
    refine Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ ?_
    rw [(hlim y hy).2.2.2.1, (hlim y hy).2.2.2.2.2]
  have hdiv_congr : divergence (fun y ↦ ρ₀ₙ₁ y • u₀ₙ₁ y) x =
      divergence (fun y ↦ ρ₀stg (Fin.last s) y • u₀stg (Fin.last s) y) x := by
    simp only [divergence_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev_i : (fun y ↦ (ρ₀ₙ₁ y • u₀ₙ₁ y).ofLp i) =ᶠ[nhds x]
        (fun y ↦ (ρ₀stg (Fin.last s) y • u₀stg (Fin.last s) y).ofLp i) :=
      hev.fun_comp (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i)
    rw [hev_i.fderiv_eq]
  rw [hdiv_congr]
  exact hstages (Fin.last s) x hx

end HigherOrderAsymptotics

end

end Papers.arxiv_2604_11573
