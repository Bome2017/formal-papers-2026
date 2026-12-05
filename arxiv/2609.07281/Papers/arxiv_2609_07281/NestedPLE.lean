module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qinyu Xie, Bin Zhou,
"Semi-Global Exact Prescribed-Time Stabilization of Linear Systems by Bounded Linear
Time-Varying Feedback", arXiv:2609.07281 (v1), https://arxiv.org/abs/2609.07281.
Original paper copyright (c) 2026 Qinyu Xie, Bin Zhou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2609.07281/README.md.
-/

public import PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic
public import Papers.arxiv_2609_07281.ParametricLyapunov

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Nested Parametric Lyapunov Equations, Algebraic Riccati Structure, and Equivariance

This module formalizes the sequential nested parametric Lyapunov equation (PLE) construction
$P(\gamma) = Y(\gamma) - X(\gamma)$, its linear Lyapunov and Kronecker vectorization forms,
closed-loop pole shifting, algebraic Riccati identity and stabilizing uniqueness, trace and Loewner
quadratic bounds, parametric sensitivity equations, and nonsingular state-transformation
equivariance from Section III.A, Section III.B, and Appendix B of Xie–Zhou (`arXiv:2609.07281v1`):

1. **Nested PLE predicates and canonical matrix families**: `IsFirstNestedPLESolution`,
   `IsSecondNestedPLESolution`, `nestedX`, `nestedXInv`, `nestedY`, `nestedYInv`, `nestedP`,
   unconditional symmetry, and equivalences to the single PLE and linear inverse Lyapunov forms.
2. **Solvability, vectorization, rationality, and closed-loop poles**: unique positive-definite
   solvability under `IsControllableClosedLHP A B` and `0 < γ`, linear Lyapunov and Kronecker-sum
   vectorization identities, eigenvalue reflection $\lambda_i(A + B B^{\mathrm{T}} X) =
   \gamma - \lambda_i(A)$, rationality and smoothness on $(0, \infty)$, closed-loop pole shift
   $\lambda_i(A - B B^{\mathrm{T}} P) = \lambda_i(A) - 2\gamma$, and Hurwitz stability of
   $A - B B^{\mathrm{T}} P$ and $A - B B^{\mathrm{T}} P + \frac{\gamma}{2} I_n$.
3. **Algebraic Riccati identity, positive definiteness, trace, and Loewner bounds**: coupled ARE
   $A^{\mathrm{T}} P + P A - P B B^{\mathrm{T}} P = -\gamma(X + Y)$, positive definiteness and
   stabilizing CARE uniqueness of $P(\gamma)$, $\mathrm{tr}(B^{\mathrm{T}} P B) = 2 n \gamma$,
   $P B B^{\mathrm{T}} P \le 2 n \gamma P$, and $A^{\mathrm{T}} P + P A - P B B^{\mathrm{T}} P \le
   -\gamma P$.
4. **Sensitivity equations, state-transformation equivariance, and `Fin 2` witness**: closed-loop
   Lyapunov equations for $\mathrm{d}P / \mathrm{d}\gamma$ and $P$, congruence equivariance under
   $(P_{\mathrm{inv}} A P_{\mathrm{fwd}}, P_{\mathrm{inv}} B)$, and a concrete `Fin 2` witness.

## Main declarations

- `IsFirstNestedPLESolution`, `IsSecondNestedPLESolution`,
  `nestedX`, `nestedXInv`, `nestedY`, `nestedYInv`,
  `Papers.«arxiv-2609.07281».nestedP`.
- `existsUnique_isFirstNestedPLESolution`, `isFirstNestedPLESolution_nestedX`,
  `nestedXInv_lyapunov`, `kroneckerSum_mulVec_vec_nestedXInv`,
  `add_mul_nestedX_eq`, `eigenvalueMultiset_add_mul_nestedX`,
  `Papers.«arxiv-2609.07281».isControllable_add_mul_nestedX`,
  `Papers.«arxiv-2609.07281».neg_two_mul_minEigenvalueRe_add_mul_nestedX_lt`.
- `existsUnique_isSecondNestedPLESolution`, `isSecondNestedPLESolution_nestedY`,
  `nestedYInv_lyapunov`, `kroneckerSum_mulVec_vec_nestedYInv`,
  `isRationalMatrixOn_nestedX`, `isRationalMatrixOn_nestedY`,
  `isRationalMatrixOn_nestedP`, `differentiableAt_nestedP`,
  `sub_mul_nestedP_eq`, `eigenvalueMultiset_sub_mul_nestedP`,
  `Papers.«arxiv-2609.07281».isHurwitzStable_sub_mul_nestedP`,
  `Papers.«arxiv-2609.07281».isHurwitzStable_sub_mul_nestedP_add_half_smul_one`.
- `nestedP_riccati`, `posDef_nestedP`, `isStabilizingCARE_nestedP`,
  `eq_nestedP_of_isStabilizingCARE`, `trace_transpose_mul_nestedP_mul`,
  `Papers.«arxiv-2609.07281».posSemidef_two_card_smul_nestedP_sub_mul`,
  `Papers.«arxiv-2609.07281».posSemidef_neg_smul_nestedP_sub_riccati`.
- `deriv_nestedP_lyapunov`, `nestedP_ac_lyapunov`,
  `nestedX_conj`, `nestedY_conj`, `nestedP_conj`,
  `Papers.«arxiv-2609.07281».exists_fin_two_isControllableClosedLHP_not_imagAxis`.

## Source correspondence

Anchored to compiled `tac0906article.tex` (`arXiv:2609.07281v1`):
- `\label{ple0}`, `\label{ple1}`, `\label{lyap0}`, `\label{lyap00}` and vectorization
  (lines 303–308, 355–368): `IsFirstNestedPLESolution`, `IsSecondNestedPLESolution`, `nestedX`,
  `nestedXInv`, `nestedY`, `nestedYInv`, `nestedP`, `nestedXInv_lyapunov`, `nestedYInv_lyapunov`,
  `kroneckerSum_mulVec_vec_nestedXInv`, `kroneckerSum_mulVec_vec_nestedYInv`.
- `\label{theoP}` Item 1, `\label{poles}`, `\label{i-xax}`, `\label{eqeigABBX}`,
  `\label{eqpleABBP}` (lines 310–314, 855–884, 1219–1220, 1262): unique solvability, rationality,
  `add_mul_nestedX_eq`, `eigenvalueMultiset_add_mul_nestedX`, `sub_mul_nestedP_eq`,
  `eigenvalueMultiset_sub_mul_nestedP`, `isHurwitzStable_sub_mul_nestedP`,
  `isHurwitzStable_sub_mul_nestedP_add_half_smul_one`.
- `\label{theoP}` Items 2–3, Item 4 RHS, `\label{ARE}`, `\label{eqdVleV0}`, `\label{pli}`
  (lines 315–319, 450, 886–908): `nestedP_riccati`, `posDef_nestedP`, `isStabilizingCARE_nestedP`,
  `eq_nestedP_of_isStabilizingCARE`, `trace_transpose_mul_nestedP_mul`,
  `posSemidef_two_card_smul_nestedP_sub_mul`, `posSemidef_neg_smul_nestedP_sub_riccati`.
- `\label{dP1}`, `\label{dP2}` and state-transformation equivariance (lines 918, 1234–1248):
  `deriv_nestedP_lyapunov`, `nestedP_ac_lyapunov`, `nestedX_conj`, `nestedY_conj`, `nestedP_conj`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Kronecker Matrix Topology

namespace Papers.arxiv_2609_07281

/-! ### 1. Nested PLE Predicates, Canonical Matrix Functions, and Basic Equivalences -/

section NestedPLEDefs

/-- Predicate stating that `X` is a positive-definite solution of the first nested parametric
Lyapunov equation $A^{\mathrm{T}} X + X A + X B B^{\mathrm{T}} X = \gamma X$. -/
def IsFirstNestedPLESolution {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) (X : Matrix n n ℝ) : Prop :=
  X.PosDef ∧ Aᵀ * X + X * A + X * B * Bᵀ * X = γ • X

/-- Definitional expansion of `Papers.«arxiv-2609.07281».IsFirstNestedPLESolution`. -/
theorem isFirstNestedPLESolution_def {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) (X : Matrix n n ℝ) :
    IsFirstNestedPLESolution A B γ X =
      (X.PosDef ∧ Aᵀ * X + X * A + X * B * Bᵀ * X = γ • X) := rfl

/-- Equivalence characterization of `Papers.«arxiv-2609.07281».IsFirstNestedPLESolution`. -/
@[simp, grind =]
theorem isFirstNestedPLESolution_iff {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ} {X : Matrix n n ℝ} :
    IsFirstNestedPLESolution A B γ X ↔
      X.PosDef ∧ Aᵀ * X + X * A + X * B * Bᵀ * X = γ • X := Iff.rfl

/-- Solving the first nested PLE for `(A, B, γ)` is equivalent to solving the single PLE for
`(-A, B, γ)`. -/
theorem isFirstNestedPLESolution_iff_isSinglePLESolution_neg {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ} {X : Matrix n n ℝ} :
    IsFirstNestedPLESolution A B γ X ↔ IsSinglePLESolution (-A) B γ X := by
  rw [isFirstNestedPLESolution_iff, isSinglePLESolution_iff]
  refine and_congr_right fun _ ↦ ?_
  have hlhs : (-A)ᵀ * X + X * (-A) - X * B * Bᵀ * X = -(Aᵀ * X + X * A + X * B * Bᵀ * X) := by
    rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg]; abel
  rw [hlhs, neg_inj]

/-- Predicate stating that `Y` is a positive-definite solution of the second nested parametric
Lyapunov equation
$(A + B B^{\mathrm{T}} X)^{\mathrm{T}} Y + Y (A + B B^{\mathrm{T}} X) - Y B B^{\mathrm{T}} Y =
  -\gamma Y$. -/
def IsSecondNestedPLESolution {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) (X Y : Matrix n n ℝ) : Prop :=
  Y.PosDef ∧ (A + B * Bᵀ * X)ᵀ * Y + Y * (A + B * Bᵀ * X) - Y * B * Bᵀ * Y = -(γ • Y)

/-- Definitional expansion of `Papers.«arxiv-2609.07281».IsSecondNestedPLESolution`. -/
theorem isSecondNestedPLESolution_def {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) (X Y : Matrix n n ℝ) :
    IsSecondNestedPLESolution A B γ X Y =
      (Y.PosDef ∧ (A + B * Bᵀ * X)ᵀ * Y + Y * (A + B * Bᵀ * X) - Y * B * Bᵀ * Y = -(γ • Y)) := rfl

/-- Equivalence characterization of `Papers.«arxiv-2609.07281».IsSecondNestedPLESolution`. -/
@[simp, grind =]
theorem isSecondNestedPLESolution_iff {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ} {X Y : Matrix n n ℝ} :
    IsSecondNestedPLESolution A B γ X Y ↔
      Y.PosDef ∧ (A + B * Bᵀ * X)ᵀ * Y + Y * (A + B * Bᵀ * X) - Y * B * Bᵀ * Y = -(γ • Y) := Iff.rfl

/-- Solving the second nested PLE with parameter matrix `X` is equivalent to solving the single PLE
with drift matrix `A + B * Bᵀ * X`. -/
theorem isSecondNestedPLESolution_iff_isSinglePLESolution {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ} {X Y : Matrix n n ℝ} :
    IsSecondNestedPLESolution A B γ X Y ↔ IsSinglePLESolution (A + B * Bᵀ * X) B γ Y := by
  rw [isSecondNestedPLESolution_iff, isSinglePLESolution_iff]

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Explicit matrix family $X(\gamma) = P_0(-A, B, \gamma)$ solving the first nested PLE. -/
noncomputable def nestedX (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) : Matrix n n ℝ :=
  singlePLESol (-A) B γ

/-- Definitional expansion of `Papers.«arxiv-2609.07281».nestedX`. -/
theorem nestedX_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    nestedX A B γ = singlePLESol (-A) B γ := rfl

/-- Controllability-Gramian family $\tilde{X}(\gamma) = X(\gamma)^{-1}$ solving the linear Lyapunov
equation associated with the first nested PLE. -/
noncomputable def nestedXInv (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) : Matrix n n ℝ :=
  singlePLEGramian (-A) B γ

/-- Definitional expansion of `Papers.«arxiv-2609.07281».nestedXInv`. -/
theorem nestedXInv_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    nestedXInv A B γ = singlePLEGramian (-A) B γ := rfl

/-- Explicit matrix family $Y(\gamma) = P_0(A + B B^{\mathrm{T}} X(\gamma), B, \gamma)$ solving the
second nested PLE. -/
noncomputable def nestedY (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) : Matrix n n ℝ :=
  singlePLESol (A + B * Bᵀ * nestedX A B γ) B γ

/-- Definitional expansion of `Papers.«arxiv-2609.07281».nestedY`. -/
theorem nestedY_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    nestedY A B γ = singlePLESol (A + B * Bᵀ * nestedX A B γ) B γ := rfl

/-- Controllability-Gramian family $\tilde{Y}(\gamma) = Y(\gamma)^{-1}$ solving the linear Lyapunov
equation associated with the second nested PLE. -/
noncomputable def nestedYInv (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) : Matrix n n ℝ :=
  singlePLEGramian (A + B * Bᵀ * nestedX A B γ) B γ

/-- Definitional expansion of `Papers.«arxiv-2609.07281».nestedYInv`. -/
theorem nestedYInv_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    nestedYInv A B γ = singlePLEGramian (A + B * Bᵀ * nestedX A B γ) B γ := rfl

/-- Nested PLE Lyapunov matrix $P(\gamma) = Y(\gamma) - X(\gamma)$. -/
noncomputable def nestedP (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) : Matrix n n ℝ :=
  nestedY A B γ - nestedX A B γ

/-- Definitional expansion of `Papers.«arxiv-2609.07281».nestedP`. -/
theorem nestedP_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    nestedP A B γ = nestedY A B γ - nestedX A B γ := rfl

/-- `nestedX A B γ` is the nonsingular matrix inverse `(nestedXInv A B γ)⁻¹`. -/
theorem nestedX_eq_inv_nestedXInv (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    nestedX A B γ = (nestedXInv A B γ)⁻¹ := by rw [nestedX_def, singlePLESol_def, nestedXInv_def]

/-- `nestedY A B γ` is the nonsingular matrix inverse `(nestedYInv A B γ)⁻¹`. -/
theorem nestedY_eq_inv_nestedYInv (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    nestedY A B γ = (nestedYInv A B γ)⁻¹ := by rw [nestedY_def, singlePLESol_def, nestedYInv_def]

/-- `nestedXInv A B γ` is symmetric for every `A`, `B`, `γ`. -/
theorem isSymm_nestedXInv (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    (nestedXInv A B γ).IsSymm := by
  rw [nestedXInv_def, singlePLEGramian_def]; exact Matrix.isSymm_infiniteControllabilityGramian _ _

/-- `nestedX A B γ` is symmetric for every `A`, `B`, `γ`. -/
theorem isSymm_nestedX (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) : (nestedX A B γ).IsSymm := by
  rw [nestedX_eq_inv_nestedXInv]; exact (isSymm_nestedXInv A B γ).inv

/-- `nestedYInv A B γ` is symmetric for every `A`, `B`, `γ`. -/
theorem isSymm_nestedYInv (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    (nestedYInv A B γ).IsSymm := by
  rw [nestedYInv_def, singlePLEGramian_def]; exact Matrix.isSymm_infiniteControllabilityGramian _ _

/-- `nestedY A B γ` is symmetric for every `A`, `B`, `γ`. -/
theorem isSymm_nestedY (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) : (nestedY A B γ).IsSymm := by
  rw [nestedY_eq_inv_nestedYInv]; exact (isSymm_nestedYInv A B γ).inv

/-- `nestedP A B γ` is symmetric for every `A`, `B`, `γ`. -/
theorem isSymm_nestedP (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) : (nestedP A B γ).IsSymm := by
  rw [nestedP_def]; exact (isSymm_nestedY A B γ).sub (isSymm_nestedX A B γ)

private lemma singlePLE_iff_inv_lyapunov {F M : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ} :
    IsSinglePLESolution F B γ M ↔
      M.PosDef ∧
        M⁻¹ * (F + (γ / 2) • (1 : Matrix n n ℝ))ᵀ +
          (F + (γ / 2) • (1 : Matrix n n ℝ)) * M⁻¹ = B * Bᵀ := by
  rw [isSinglePLESolution_iff]
  refine and_congr_right fun hpd ↦ ?_
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hMR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hunit
  have hML : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
  have hexp_inv : M⁻¹ * (F + (γ / 2) • (1 : Matrix n n ℝ))ᵀ +
      (F + (γ / 2) • (1 : Matrix n n ℝ)) * M⁻¹ = M⁻¹ * Fᵀ + F * M⁻¹ + γ • M⁻¹ := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
      Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hexp_inv]
  constructor
  · intro hple
    have hsand := congrArg (fun Z ↦ M⁻¹ * Z * M⁻¹) hple
    have hlhs : M⁻¹ * (Fᵀ * M + M * F - M * B * Bᵀ * M) * M⁻¹ = M⁻¹ * Fᵀ + F * M⁻¹ - B * Bᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
      have h1 : M⁻¹ * (Fᵀ * M) * M⁻¹ = M⁻¹ * Fᵀ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hMR, Matrix.mul_one]
      have h2 : M⁻¹ * (M * F) * M⁻¹ = F * M⁻¹ := by
        rw [← Matrix.mul_assoc M⁻¹ M F, hML, Matrix.one_mul]
      have h3 : M⁻¹ * (M * B * Bᵀ * M) * M⁻¹ = B * Bᵀ := by
        calc M⁻¹ * (M * B * Bᵀ * M) * M⁻¹ = (M⁻¹ * M) * (B * Bᵀ) * (M * M⁻¹) := by
              simp only [Matrix.mul_assoc]
          _ = B * Bᵀ := by rw [hML, hMR, Matrix.one_mul, Matrix.mul_one]
      rw [h1, h2, h3]
    have hrhs : M⁻¹ * -(γ • M) * M⁻¹ = -(γ • M⁻¹) := by
      rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, hML, Matrix.one_mul]
    rw [hlhs, hrhs] at hsand; rw [sub_eq_iff_eq_add.mp hsand]; abel
  · intro hinv
    have hsand := congrArg (fun Z ↦ M * Z * M) hinv
    have hlhs : M * (M⁻¹ * Fᵀ + F * M⁻¹ + γ • M⁻¹) * M = Fᵀ * M + M * F + γ • M := by
      rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
      have h1 : M * (M⁻¹ * Fᵀ) * M = Fᵀ * M := by
        rw [← Matrix.mul_assoc M M⁻¹ Fᵀ, hMR, Matrix.one_mul]
      have h2 : M * (F * M⁻¹) * M = M * F := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hML, Matrix.mul_one]
      have h3 : M * (γ • M⁻¹) * M = γ • M := by
        rw [Matrix.mul_smul, Matrix.smul_mul, hMR, Matrix.one_mul]
      rw [h1, h2, h3]
    have hrhs : M * (B * Bᵀ) * M = M * B * Bᵀ * M := by simp only [Matrix.mul_assoc]
    rw [hlhs, hrhs] at hsand; rw [← hsand]; abel

/-- Equivalence of the first nested PLE with the linear inverse Lyapunov equation
$X^{-1}(A - \frac{\gamma}{2} I_n)^{\mathrm{T}} + (A - \frac{\gamma}{2} I_n) X^{-1} =
  - B B^{\mathrm{T}}$. -/
theorem isFirstNestedPLESolution_iff_inv_lyapunov {A X : Matrix n n ℝ} {B : Matrix n m ℝ}
    {γ : ℝ} :
    IsFirstNestedPLESolution A B γ X ↔
      X.PosDef ∧
        X⁻¹ * (A - (γ / 2) • (1 : Matrix n n ℝ))ᵀ +
          (A - (γ / 2) • (1 : Matrix n n ℝ)) * X⁻¹ = -(B * Bᵀ) := by
  rw [isFirstNestedPLESolution_iff_isSinglePLESolution_neg, singlePLE_iff_inv_lyapunov]
  refine and_congr_right fun _ ↦ ?_
  have hF : -A + (γ / 2) • (1 : Matrix n n ℝ) = -(A - (γ / 2) • (1 : Matrix n n ℝ)) := by abel
  rw [hF, Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul, ← neg_add, neg_eq_iff_eq_neg]

/-- Equivalence of the second nested PLE with the linear inverse Lyapunov equation
$Y^{-1}(A + B B^{\mathrm{T}} X + \frac{\gamma}{2} I_n)^{\mathrm{T}} +
  (A + B B^{\mathrm{T}} X + \frac{\gamma}{2} I_n) Y^{-1} = B B^{\mathrm{T}}$. -/
theorem isSecondNestedPLESolution_iff_inv_lyapunov {A X Y : Matrix n n ℝ} {B : Matrix n m ℝ}
    {γ : ℝ} :
    IsSecondNestedPLESolution A B γ X Y ↔
      Y.PosDef ∧
        Y⁻¹ * (A + B * Bᵀ * X + (γ / 2) • (1 : Matrix n n ℝ))ᵀ +
          (A + B * Bᵀ * X + (γ / 2) • (1 : Matrix n n ℝ)) * Y⁻¹ = B * Bᵀ := by
  rw [isSecondNestedPLESolution_iff_isSinglePLESolution, singlePLE_iff_inv_lyapunov]

end NestedPLEDefs

/-! ### 2. First Nested PLE: Solvability, Vectorization, and Spectral Reflection -/

section FirstNestedPLE

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- State-feedback invariance of controllability for `A + B * Bᵀ * nestedX A B γ`. -/
theorem isControllable_add_mul_nestedX_iff (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    Matrix.IsControllable (A + B * Bᵀ * nestedX A B γ) B ↔ Matrix.IsControllable A B := by
  rw [Matrix.mul_assoc]; exact Matrix.isControllable_add_mul_iff (Bᵀ * nestedX A B γ)

/-- Kalman controllability of `(A, B)` implies Kalman controllability of
`(A + B * Bᵀ * nestedX A B γ, B)`. -/
theorem isControllable_add_mul_nestedX {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : Matrix.IsControllable A B) :
    Matrix.IsControllable (A + B * Bᵀ * nestedX A B γ) B :=
  (isControllable_add_mul_nestedX_iff A B γ).mpr hAB

private lemma isControllable_neg_of_closedLHP {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    Matrix.IsControllable (-A) B :=
  isControllable_neg_iff.mpr (isControllableClosedLHP_iff.mp hAB).1

private lemma vec_eq_inv_kroneckerSum_mulVec_of_ker_trivial
    {F W R : Matrix n n ℝ} (hker : ∀ Z : Matrix n n ℝ, F * Z + Z * Fᵀ = 0 → Z = 0)
    (hLyap : W * Fᵀ + F * W = R) :
    Matrix.kroneckerSum F F *ᵥ W.vec = R.vec ∧
      W.vec = (Matrix.kroneckerSum F F)⁻¹ *ᵥ R.vec := by
  have hunit : IsUnit (Matrix.kroneckerSum F F).det :=
    ((Matrix.sylvesterAddLinearMap_bijective_tfae F F).out 4 5).mp hker
  have hvec : Matrix.kroneckerSum F F *ᵥ W.vec = R.vec := by
    rw [← Matrix.vec_add_mul_transpose_eq_kroneckerSum_mulVec, add_comm, hLyap]
  refine ⟨hvec, ?_⟩
  calc W.vec = (1 : Matrix (n × n) (n × n) ℝ) *ᵥ W.vec := (Matrix.one_mulVec _).symm
    _ = ((Matrix.kroneckerSum F F)⁻¹ * Matrix.kroneckerSum F F) *ᵥ W.vec := by
      rw [Matrix.nonsing_inv_mul _ hunit]
    _ = (Matrix.kroneckerSum F F)⁻¹ *ᵥ R.vec := by rw [← Matrix.mulVec_mulVec, hvec]

section NonemptyFirstPLE

variable [Nonempty n]

private lemma neg_two_mul_minEigenvalueRe_neg_lt_of_closedLHP
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    -2 * minEigenvalueRe (-A) < γ := by
  have habsc : spectralAbscissa A ≤ 0 := (isControllableClosedLHP_iff_spectralAbscissa.mp hAB).2
  rw [minEigenvalueRe_neg_eq_neg_spectralAbscissa]; linarith

/-- Under `IsControllableClosedLHP A B` and `0 < γ`, `nestedXInv A B γ` is positive definite. -/
theorem posDef_nestedXInv {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) : (nestedXInv A B γ).PosDef := by
  rw [nestedXInv_def]
  exact posDef_singlePLEGramian (isControllable_neg_of_closedLHP hAB)
    (neg_two_mul_minEigenvalueRe_neg_lt_of_closedLHP hAB hγ)

/-- Under `IsControllableClosedLHP A B` and `0 < γ`, `nestedX A B γ` is positive definite. -/
theorem posDef_nestedX {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) : (nestedX A B γ).PosDef := by
  rw [nestedX_def]
  exact posDef_singlePLESol (isControllable_neg_of_closedLHP hAB)
    (neg_two_mul_minEigenvalueRe_neg_lt_of_closedLHP hAB hγ)

/-- Left-inverse identity `nestedX A B γ * nestedXInv A B γ = 1` for `0 < γ`. -/
theorem nestedX_mul_nestedXInv {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) : nestedX A B γ * nestedXInv A B γ = 1 := by
  rw [nestedX_def, nestedXInv_def]
  exact singlePLESol_mul_singlePLEGramian (isControllable_neg_of_closedLHP hAB)
    (neg_two_mul_minEigenvalueRe_neg_lt_of_closedLHP hAB hγ)

/-- Right-inverse identity `nestedXInv A B γ * nestedX A B γ = 1` for `0 < γ`. -/
theorem nestedXInv_mul_nestedX {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) : nestedXInv A B γ * nestedX A B γ = 1 := by
  rw [nestedXInv_def, nestedX_def]
  exact singlePLEGramian_mul_singlePLESol (isControllable_neg_of_closedLHP hAB)
    (neg_two_mul_minEigenvalueRe_neg_lt_of_closedLHP hAB hγ)

/-- Under `IsControllableClosedLHP A B` and `0 < γ`, `(nestedX A B γ)⁻¹ = nestedXInv A B γ`. -/
theorem inv_nestedX_eq_nestedXInv {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) : (nestedX A B γ)⁻¹ = nestedXInv A B γ := by
  rw [nestedX_eq_inv_nestedXInv]
  exact Matrix.nonsing_inv_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (posDef_nestedXInv hAB hγ).det_pos.ne')

/-- Under `IsControllableClosedLHP A B` and `0 < γ`, `nestedX A B γ` solves the first nested PLE. -/
theorem isFirstNestedPLESolution_nestedX {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    IsFirstNestedPLESolution A B γ (nestedX A B γ) := by
  rw [isFirstNestedPLESolution_iff_isSinglePLESolution_neg, nestedX_def]
  exact isSinglePLESolution_singlePLESol (isControllable_neg_of_closedLHP hAB)
    (neg_two_mul_minEigenvalueRe_neg_lt_of_closedLHP hAB hγ)

/-- Any positive-definite solution `X` of `IsFirstNestedPLESolution A B γ X` under
`IsControllableClosedLHP A B` and `0 < γ` equals `nestedX A B γ`. -/
theorem eq_nestedX_of_isFirstNestedPLESolution {A X : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ)
    (hX : IsFirstNestedPLESolution A B γ X) : X = nestedX A B γ := by
  rw [nestedX_def]
  exact eq_singlePLESol_of_isSinglePLESolution
    (neg_two_mul_minEigenvalueRe_neg_lt_of_closedLHP hAB hγ)
    (isFirstNestedPLESolution_iff_isSinglePLESolution_neg.mp hX)

/-- Under `IsControllableClosedLHP A B` and `0 < γ`, the first nested PLE has a unique
positive-definite solution. -/
theorem existsUnique_isFirstNestedPLESolution {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) : ∃! X, IsFirstNestedPLESolution A B γ X :=
  ⟨nestedX A B γ, isFirstNestedPLESolution_nestedX hAB hγ,
    fun _ hX ↦ eq_nestedX_of_isFirstNestedPLESolution hAB hγ hX⟩

/-- Linear Lyapunov equation satisfied by `nestedXInv A B γ` for `0 < γ`:
`nestedXInv A B γ * (A - (γ / 2) • 1)ᵀ + (A - (γ / 2) • 1) * nestedXInv A B γ = -(B * Bᵀ)`. -/
theorem nestedXInv_lyapunov {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    nestedXInv A B γ * (A - (γ / 2) • (1 : Matrix n n ℝ))ᵀ +
      (A - (γ / 2) • (1 : Matrix n n ℝ)) * nestedXInv A B γ = -(B * Bᵀ) := by
  rw [← inv_nestedX_eq_nestedXInv hAB hγ]
  exact (isFirstNestedPLESolution_iff_inv_lyapunov.mp (isFirstNestedPLESolution_nestedX hAB hγ)).2

/-- Kronecker-sum vectorization identity for `nestedXInv A B γ`: letting
`F_X = A - (γ / 2) • 1`, `kroneckerSum F_X F_X *ᵥ (nestedXInv A B γ).vec = -(B * Bᵀ).vec`. -/
theorem kroneckerSum_mulVec_vec_nestedXInv {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    Matrix.kroneckerSum (A - (γ / 2) • (1 : Matrix n n ℝ))
        (A - (γ / 2) • (1 : Matrix n n ℝ)) *ᵥ (nestedXInv A B γ).vec =
      -(B * Bᵀ).vec := by
  rw [← Matrix.vec_add_mul_transpose_eq_kroneckerSum_mulVec, add_comm,
    nestedXInv_lyapunov hAB hγ, Matrix.vec_neg]

/-- Explicit vectorized inverse formula for `nestedXInv A B γ` via `Matrix.kroneckerSum`. -/
theorem vec_nestedXInv_eq_inv_kroneckerSum_mulVec {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    (nestedXInv A B γ).vec =
      (Matrix.kroneckerSum (A - (γ / 2) • (1 : Matrix n n ℝ))
        (A - (γ / 2) • (1 : Matrix n n ℝ)))⁻¹ *ᵥ (-(B * Bᵀ).vec) := by
  have habsc : spectralAbscissa A ≤ 0 := (isControllableClosedLHP_iff_spectralAbscissa.mp hAB).2
  have hHurw : (A - (γ / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable :=
    isHurwitzStable_sub_half_smul_one_iff.mpr (by linarith)
  have hsol := (vec_eq_inv_kroneckerSum_mulVec_of_ker_trivial
    (fun _ hZ ↦ hHurw.eq_zero_of_mul_add_mul_transpose_eq_zero hZ)
    (nestedXInv_lyapunov hAB hγ)).2
  rwa [Matrix.vec_neg] at hsol

/-- Similarity reflection identity for `A + B * Bᵀ * nestedX A B γ`:
`A + B * Bᵀ * nestedX A B γ = γ • 1 - (nestedX A B γ)⁻¹ * Aᵀ * nestedX A B γ`. -/
theorem add_mul_nestedX_eq {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    A + B * Bᵀ * nestedX A B γ =
      γ • (1 : Matrix n n ℝ) - (nestedX A B γ)⁻¹ * Aᵀ * nestedX A B γ := by
  have hsingle : IsSinglePLESolution (-A) B γ (nestedX A B γ) :=
    isFirstNestedPLESolution_iff_isSinglePLESolution_neg.mp
      (isFirstNestedPLESolution_nestedX hAB hγ)
  have hsub := congrArg Neg.neg hsingle.sub_mul_transpose_mul_eq
  have hlhs : -(-A - B * Bᵀ * nestedX A B γ) = A + B * Bᵀ * nestedX A B γ := by abel
  have hrhs : -((nestedX A B γ)⁻¹ * -(-A)ᵀ * nestedX A B γ - γ • (1 : Matrix n n ℝ)) =
      γ • (1 : Matrix n n ℝ) - (nestedX A B γ)⁻¹ * Aᵀ * nestedX A B γ := by
    rw [Matrix.transpose_neg, neg_neg]; abel
  rwa [hlhs, hrhs] at hsub

/-- Complex eigenvalue multiset reflection for `A + B * Bᵀ * nestedX A B γ`: every eigenvalue `μ`
of `A` maps to `(γ : ℂ) - μ`. -/
theorem eigenvalueMultiset_add_mul_nestedX {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    eigenvalueMultiset (A + B * Bᵀ * nestedX A B γ) =
      (eigenvalueMultiset A).map (fun μ ↦ (γ : ℂ) - μ) := by
  have hneg_eq : A + B * Bᵀ * nestedX A B γ = -(-A - B * Bᵀ * nestedX A B γ) := by abel
  rw [hneg_eq, eigenvalueMultiset_neg, nestedX_def,
    eigenvalueMultiset_sub_singlePLESol (isControllable_neg_of_closedLHP hAB)
      (neg_two_mul_minEigenvalueRe_neg_lt_of_closedLHP hAB hγ),
    eigenvalueMultiset_neg, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun μ _ ↦ ?_
  dsimp only [Function.comp_apply]; ring

/-- Minimum eigenvalue real part of `A + B * Bᵀ * nestedX A B γ` equals `γ - spectralAbscissa A`.
-/
theorem minEigenvalueRe_add_mul_nestedX {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    minEigenvalueRe (A + B * Bᵀ * nestedX A B γ) = γ - spectralAbscissa A := by
  set X := nestedX A B γ
  have hunit : IsUnit X.det := isUnit_iff_ne_zero.mpr (posDef_nestedX hAB hγ).det_pos.ne'
  have hform : A + B * Bᵀ * X = X⁻¹ * (-Aᵀ) * X + γ • (1 : Matrix n n ℝ) := by
    rw [add_mul_nestedX_eq hAB hγ, Matrix.mul_neg, Matrix.neg_mul]; abel
  rw [hform, minEigenvalueRe_add_smul_one, minEigenvalueRe_conj_of_isUnit hunit,
    minEigenvalueRe_neg_eq_neg_spectralAbscissa, spectralAbscissa_transpose]
  ring

/-- Solvability threshold `-2 * minEigenvalueRe (A + B * Bᵀ * nestedX A B γ) < γ` for the second
nested PLE under `IsControllableClosedLHP A B` and `0 < γ`. -/
theorem neg_two_mul_minEigenvalueRe_add_mul_nestedX_lt {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {γ : ℝ} (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    -2 * minEigenvalueRe (A + B * Bᵀ * nestedX A B γ) < γ := by
  rw [minEigenvalueRe_add_mul_nestedX hAB hγ]
  have habsc : spectralAbscissa A ≤ 0 := (isControllableClosedLHP_iff_spectralAbscissa.mp hAB).2
  linarith

/-- Closed-form trace `(Bᵀ * nestedX A B γ * B).trace = (Fintype.card n : ℝ) * γ - 2 * A.trace`. -/
theorem trace_transpose_mul_nestedX_mul {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    (Bᵀ * nestedX A B γ * B).trace = (Fintype.card n : ℝ) * γ - 2 * A.trace := by
  rw [nestedX_def, trace_transpose_mul_singlePLESol_mul (isControllable_neg_of_closedLHP hAB)
    (neg_two_mul_minEigenvalueRe_neg_lt_of_closedLHP hAB hγ), Matrix.trace_neg]
  ring

end NonemptyFirstPLE

end FirstNestedPLE

/-! ### 3. Second Nested PLE, Rationality, Smoothness, and Closed-Loop Spectrum -/

section SecondNestedPLEAndSpectrum

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m]

omit [Nonempty n] in
private lemma isControllable_add_mul_nestedX_of_closedLHP {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {γ : ℝ} (hAB : IsControllableClosedLHP A B) :
    Matrix.IsControllable (A + B * Bᵀ * nestedX A B γ) B :=
  isControllable_add_mul_nestedX (isControllableClosedLHP_iff.mp hAB).1

/-- Under `IsControllableClosedLHP A B` and `0 < γ`, `nestedYInv A B γ` is positive definite. -/
theorem posDef_nestedYInv {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) : (nestedYInv A B γ).PosDef := by
  rw [nestedYInv_def]
  exact posDef_singlePLEGramian (isControllable_add_mul_nestedX_of_closedLHP hAB)
    (neg_two_mul_minEigenvalueRe_add_mul_nestedX_lt hAB hγ)

/-- Under `IsControllableClosedLHP A B` and `0 < γ`, `nestedY A B γ` is positive definite. -/
theorem posDef_nestedY {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) : (nestedY A B γ).PosDef := by
  rw [nestedY_def]
  exact posDef_singlePLESol (isControllable_add_mul_nestedX_of_closedLHP hAB)
    (neg_two_mul_minEigenvalueRe_add_mul_nestedX_lt hAB hγ)

/-- Left-inverse identity `nestedY A B γ * nestedYInv A B γ = 1` for `0 < γ`. -/
theorem nestedY_mul_nestedYInv {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) : nestedY A B γ * nestedYInv A B γ = 1 := by
  rw [nestedY_def, nestedYInv_def]
  exact singlePLESol_mul_singlePLEGramian (isControllable_add_mul_nestedX_of_closedLHP hAB)
    (neg_two_mul_minEigenvalueRe_add_mul_nestedX_lt hAB hγ)

/-- Right-inverse identity `nestedYInv A B γ * nestedY A B γ = 1` for `0 < γ`. -/
theorem nestedYInv_mul_nestedY {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) : nestedYInv A B γ * nestedY A B γ = 1 := by
  rw [nestedYInv_def, nestedY_def]
  exact singlePLEGramian_mul_singlePLESol (isControllable_add_mul_nestedX_of_closedLHP hAB)
    (neg_two_mul_minEigenvalueRe_add_mul_nestedX_lt hAB hγ)

/-- Under `IsControllableClosedLHP A B` and `0 < γ`, `(nestedY A B γ)⁻¹ = nestedYInv A B γ`. -/
theorem inv_nestedY_eq_nestedYInv {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) : (nestedY A B γ)⁻¹ = nestedYInv A B γ := by
  rw [nestedY_eq_inv_nestedYInv]
  exact Matrix.nonsing_inv_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (posDef_nestedYInv hAB hγ).det_pos.ne')

/-- Under `IsControllableClosedLHP A B` and `0 < γ`, `nestedY A B γ` solves the second nested PLE
with parameter matrix `nestedX A B γ`. -/
theorem isSecondNestedPLESolution_nestedY {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    IsSecondNestedPLESolution A B γ (nestedX A B γ) (nestedY A B γ) := by
  rw [isSecondNestedPLESolution_iff_isSinglePLESolution, nestedY_def]
  exact isSinglePLESolution_singlePLESol (isControllable_add_mul_nestedX_of_closedLHP hAB)
    (neg_two_mul_minEigenvalueRe_add_mul_nestedX_lt hAB hγ)

/-- Any positive-definite solution `Y` of `IsSecondNestedPLESolution A B γ (nestedX A B γ) Y` under
`IsControllableClosedLHP A B` and `0 < γ` equals `nestedY A B γ`. -/
theorem eq_nestedY_of_isSecondNestedPLESolution {A Y : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ)
    (hY : IsSecondNestedPLESolution A B γ (nestedX A B γ) Y) : Y = nestedY A B γ := by
  rw [nestedY_def]
  exact eq_singlePLESol_of_isSinglePLESolution
    (neg_two_mul_minEigenvalueRe_add_mul_nestedX_lt hAB hγ)
    (isSecondNestedPLESolution_iff_isSinglePLESolution.mp hY)

/-- Under `IsControllableClosedLHP A B` and `0 < γ`, the second nested PLE with `X = nestedX A B γ`
has a unique positive-definite solution. -/
theorem existsUnique_isSecondNestedPLESolution {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    ∃! Y, IsSecondNestedPLESolution A B γ (nestedX A B γ) Y :=
  ⟨nestedY A B γ, isSecondNestedPLESolution_nestedY hAB hγ,
    fun _ hY ↦ eq_nestedY_of_isSecondNestedPLESolution hAB hγ hY⟩

/-- Linear Lyapunov equation satisfied by `nestedYInv A B γ` for `0 < γ`:
`nestedYInv A B γ * (A + B * Bᵀ * nestedX A B γ + (γ / 2) • 1)ᵀ +
  (A + B * Bᵀ * nestedX A B γ + (γ / 2) • 1) * nestedYInv A B γ = B * Bᵀ`. -/
theorem nestedYInv_lyapunov {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    nestedYInv A B γ * (A + B * Bᵀ * nestedX A B γ + (γ / 2) • (1 : Matrix n n ℝ))ᵀ +
      (A + B * Bᵀ * nestedX A B γ + (γ / 2) • (1 : Matrix n n ℝ)) * nestedYInv A B γ = B * Bᵀ := by
  rw [nestedYInv_def, add_comm]
  exact singlePLEGramian_lyapunov B (neg_two_mul_minEigenvalueRe_add_mul_nestedX_lt hAB hγ)

private lemma isHurwitzStable_neg_add_mul_nestedX_sub_half {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {γ : ℝ} (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    (-(A + B * Bᵀ * nestedX A B γ) - (γ / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable :=
  isHurwitzStable_neg_sub_half_smul_one_iff.mpr
    (neg_two_mul_minEigenvalueRe_add_mul_nestedX_lt hAB hγ)

/-- Kronecker-sum vectorization identity for `nestedYInv A B γ`: letting
`F_Y = A + B * Bᵀ * nestedX A B γ + (γ / 2) • 1`,
`kroneckerSum F_Y F_Y *ᵥ (nestedYInv A B γ).vec = (B * Bᵀ).vec`. -/
theorem kroneckerSum_mulVec_vec_nestedYInv {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    Matrix.kroneckerSum (A + B * Bᵀ * nestedX A B γ + (γ / 2) • (1 : Matrix n n ℝ))
        (A + B * Bᵀ * nestedX A B γ + (γ / 2) • (1 : Matrix n n ℝ)) *ᵥ
      (nestedYInv A B γ).vec = (B * Bᵀ).vec := by
  rw [← Matrix.vec_add_mul_transpose_eq_kroneckerSum_mulVec, add_comm,
    nestedYInv_lyapunov hAB hγ]

/-- Explicit vectorized inverse formula for `nestedYInv A B γ` via `Matrix.kroneckerSum`. -/
theorem vec_nestedYInv_eq_inv_kroneckerSum_mulVec {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    (nestedYInv A B γ).vec =
      (Matrix.kroneckerSum (A + B * Bᵀ * nestedX A B γ + (γ / 2) • (1 : Matrix n n ℝ))
        (A + B * Bᵀ * nestedX A B γ + (γ / 2) • (1 : Matrix n n ℝ)))⁻¹ *ᵥ (B * Bᵀ).vec := by
  set F_Y := A + B * Bᵀ * nestedX A B γ + (γ / 2) • (1 : Matrix n n ℝ)
  have hnegF : -F_Y = -(A + B * Bᵀ * nestedX A B γ) - (γ / 2) • (1 : Matrix n n ℝ) := by
    dsimp only [F_Y]; abel
  have hHurw_neg : (-F_Y).IsHurwitzStable := by
    rw [hnegF]; exact isHurwitzStable_neg_add_mul_nestedX_sub_half hAB hγ
  have hker : ∀ Z : Matrix n n ℝ, F_Y * Z + Z * F_Yᵀ = 0 → Z = 0 := fun Z hZ ↦ by
    refine hHurw_neg.eq_zero_of_mul_add_mul_transpose_eq_zero ?_
    rw [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, ← neg_add, hZ, neg_zero]
  exact (vec_eq_inv_kroneckerSum_mulVec_of_ker_trivial hker (nestedYInv_lyapunov hAB hγ)).2

/-- Under `IsControllableClosedLHP A B`, `nestedXInv A B` is a rational matrix function on
`Set.Ioi 0`. -/
theorem isRationalMatrixOn_nestedXInv {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    IsRationalMatrixOn (nestedXInv A B) (Set.Ioi 0) := by
  have hsub : Set.Ioi (0 : ℝ) ⊆ {γ : ℝ | -2 * minEigenvalueRe (-A) < γ} :=
    fun _ hγ ↦ neg_two_mul_minEigenvalueRe_neg_lt_of_closedLHP hAB hγ
  exact ((isRationalMatrixOn_singlePLEGramian (-A) B).mono hsub).congr
    fun γ _ ↦ (nestedXInv_def A B γ).symm

/-- Under `IsControllableClosedLHP A B`, `nestedX A B` is a rational matrix function on
`Set.Ioi 0`. -/
theorem isRationalMatrixOn_nestedX {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    IsRationalMatrixOn (nestedX A B) (Set.Ioi 0) := by
  have hsub : Set.Ioi (0 : ℝ) ⊆ {γ : ℝ | -2 * minEigenvalueRe (-A) < γ} :=
    fun _ hγ ↦ neg_two_mul_minEigenvalueRe_neg_lt_of_closedLHP hAB hγ
  exact ((isRationalMatrixOn_singlePLESol (isControllable_neg_of_closedLHP hAB)).mono hsub).congr
    fun γ _ ↦ (nestedX_def A B γ).symm

/-- Under `IsControllableClosedLHP A B`, `nestedYInv A B` is a rational matrix function on
`Set.Ioi 0`. -/
theorem isRationalMatrixOn_nestedYInv {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    IsRationalMatrixOn (nestedYInv A B) (Set.Ioi 0) := by
  let S : Set ℝ := Set.Ioi 0
  let F : ℝ → Matrix n n ℝ :=
    fun γ ↦ -(A + B * Bᵀ * nestedX A B γ) - (γ / 2) • (1 : Matrix n n ℝ)
  have hhalf : IsRationalFunctionOn (fun γ : ℝ ↦ γ / 2) S :=
    ((isRationalFunctionOn_id S).const_mul (1 / 2)).congr fun _ _ ↦ by ring
  have hBX_rat : IsRationalMatrixOn (fun γ ↦ B * Bᵀ * nestedX A B γ) S :=
    ((isRationalMatrixOn_const (B * Bᵀ) S).mul (isRationalMatrixOn_nestedX hAB)).congr
      fun _ _ ↦ by simp only [Matrix.mul_assoc]
  have hF_rat : IsRationalMatrixOn F S :=
    ((isRationalMatrixOn_const A S).add hBX_rat).neg.sub
      (IsRationalMatrixOn.smul hhalf (isRationalMatrixOn_const 1 S))
  have hHurw : ∀ γ ∈ S, (F γ).IsHurwitzStable :=
    fun _ hγ ↦ isHurwitzStable_neg_add_mul_nestedX_sub_half hAB hγ
  refine isRationalMatrixOn_of_lyapunov hF_rat (isRationalMatrixOn_const (B * Bᵀ) S) hHurw ?_
  intro γ hγ
  rw [nestedYInv_def, singlePLEGramian_def]
  exact (hHurw γ hγ).mul_infiniteControllabilityGramian_add_mul_transpose B

/-- Under `IsControllableClosedLHP A B`, `nestedY A B` is a rational matrix function on
`Set.Ioi 0`. -/
theorem isRationalMatrixOn_nestedY {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    IsRationalMatrixOn (nestedY A B) (Set.Ioi 0) := by
  have hdet : ∀ γ ∈ Set.Ioi (0 : ℝ), (nestedYInv A B γ).det ≠ 0 :=
    fun _ hγ ↦ (posDef_nestedYInv hAB hγ).det_pos.ne'
  exact ((isRationalMatrixOn_nestedYInv hAB).inv hdet).congr
    fun γ _ ↦ (nestedY_eq_inv_nestedYInv A B γ).symm

/-- Under `IsControllableClosedLHP A B`, `nestedP A B` is a rational matrix function on
`Set.Ioi 0`. -/
theorem isRationalMatrixOn_nestedP {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) :
    IsRationalMatrixOn (nestedP A B) (Set.Ioi 0) :=
  ((isRationalMatrixOn_nestedY hAB).sub (isRationalMatrixOn_nestedX hAB)).congr
    fun γ _ ↦ (nestedP_def A B γ).symm

/-- Under `IsControllableClosedLHP A B`, `nestedX A B` is differentiable at every `γ > 0`. -/
theorem differentiableAt_nestedX {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) : DifferentiableAt ℝ (nestedX A B) γ :=
  (isRationalMatrixOn_nestedX hAB).differentiableAt isOpen_Ioi hγ

/-- Under `IsControllableClosedLHP A B`, `nestedY A B` is differentiable at every `γ > 0`. -/
theorem differentiableAt_nestedY {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) : DifferentiableAt ℝ (nestedY A B) γ :=
  (isRationalMatrixOn_nestedY hAB).differentiableAt isOpen_Ioi hγ

/-- Under `IsControllableClosedLHP A B`, `nestedP A B` is differentiable at every `γ > 0`. -/
theorem differentiableAt_nestedP {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) : DifferentiableAt ℝ (nestedP A B) γ :=
  (isRationalMatrixOn_nestedP hAB).differentiableAt isOpen_Ioi hγ

/-- Under `IsControllableClosedLHP A B`, `nestedX A B` is continuous on `Set.Ioi 0`. -/
theorem continuousOn_nestedX {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) : ContinuousOn (nestedX A B) (Set.Ioi 0) :=
  fun _ hγ ↦ (differentiableAt_nestedX hAB hγ).continuousAt.continuousWithinAt

/-- Under `IsControllableClosedLHP A B`, `nestedY A B` is continuous on `Set.Ioi 0`. -/
theorem continuousOn_nestedY {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) : ContinuousOn (nestedY A B) (Set.Ioi 0) :=
  fun _ hγ ↦ (differentiableAt_nestedY hAB hγ).continuousAt.continuousWithinAt

/-- Under `IsControllableClosedLHP A B`, `nestedP A B` is continuous on `Set.Ioi 0`. -/
theorem continuousOn_nestedP {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hAB : IsControllableClosedLHP A B) : ContinuousOn (nestedP A B) (Set.Ioi 0) :=
  fun _ hγ ↦ (differentiableAt_nestedP hAB hγ).continuousAt.continuousWithinAt

/-- Closed-loop similarity identity for `A - B * Bᵀ * nestedP A B γ`:
`A - B * Bᵀ * nestedP A B γ =
  -(γ • 1) - (nestedY A B γ)⁻¹ * (A + B * Bᵀ * nestedX A B γ)ᵀ * nestedY A B γ`. -/
theorem sub_mul_nestedP_eq {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    A - B * Bᵀ * nestedP A B γ =
      -(γ • (1 : Matrix n n ℝ)) -
        (nestedY A B γ)⁻¹ * (A + B * Bᵀ * nestedX A B γ)ᵀ * nestedY A B γ := by
  have hsplit : A - B * Bᵀ * nestedP A B γ =
      (A + B * Bᵀ * nestedX A B γ) - B * Bᵀ * nestedY A B γ := by
    rw [nestedP_def, Matrix.mul_sub]; abel
  have hsingle : IsSinglePLESolution (A + B * Bᵀ * nestedX A B γ) B γ (nestedY A B γ) :=
    isSecondNestedPLESolution_iff_isSinglePLESolution.mp
      (isSecondNestedPLESolution_nestedY hAB hγ)
  rw [hsplit, hsingle.sub_mul_transpose_mul_eq, Matrix.mul_neg, Matrix.neg_mul]; abel

/-- Exact closed-loop eigenvalue shift for `nestedP A B γ`: every complex eigenvalue `μ` of `A`
maps to `μ - 2 * γ` in `eigenvalueMultiset (A - B * Bᵀ * nestedP A B γ)`. -/
theorem eigenvalueMultiset_sub_mul_nestedP {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    eigenvalueMultiset (A - B * Bᵀ * nestedP A B γ) =
      (eigenvalueMultiset A).map (fun μ ↦ μ - (2 * γ : ℂ)) := by
  have hsplit : A - B * Bᵀ * nestedP A B γ =
      (A + B * Bᵀ * nestedX A B γ) - B * Bᵀ * nestedY A B γ := by
    rw [nestedP_def, Matrix.mul_sub]; abel
  rw [hsplit, nestedY_def,
    eigenvalueMultiset_sub_singlePLESol
      (isControllable_add_mul_nestedX (isControllableClosedLHP_iff.mp hAB).1)
      (neg_two_mul_minEigenvalueRe_add_mul_nestedX_lt hAB hγ),
    eigenvalueMultiset_add_mul_nestedX hAB hγ, Multiset.map_map]
  refine Multiset.map_congr rfl fun μ _ ↦ ?_
  dsimp only [Function.comp_apply]; ring

/-- Spectral abscissa of `A - B * Bᵀ * nestedP A B γ` equals `spectralAbscissa A - 2 * γ`. -/
theorem spectralAbscissa_sub_mul_nestedP {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    spectralAbscissa (A - B * Bᵀ * nestedP A B γ) = spectralAbscissa A - 2 * γ := by
  set Y := nestedY A B γ
  have hunit : IsUnit Y.det := isUnit_iff_ne_zero.mpr (posDef_nestedY hAB hγ).det_pos.ne'
  have hform : A - B * Bᵀ * nestedP A B γ =
      Y⁻¹ * -(A + B * Bᵀ * nestedX A B γ)ᵀ * Y - γ • (1 : Matrix n n ℝ) := by
    rw [sub_mul_nestedP_eq hAB hγ, Matrix.mul_neg, Matrix.neg_mul]; abel
  rw [hform, spectralAbscissa_sub_smul_one, spectralAbscissa_conj_of_isUnit hunit,
    spectralAbscissa_neg_eq_neg_minEigenvalueRe, minEigenvalueRe_transpose,
    minEigenvalueRe_add_mul_nestedX hAB hγ]
  ring

/-- Under `IsControllableClosedLHP A B` and `0 < γ`, the closed-loop drift matrix
`A - B * Bᵀ * nestedP A B γ` is Hurwitz stable. -/
theorem isHurwitzStable_sub_mul_nestedP {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    (A - B * Bᵀ * nestedP A B γ).IsHurwitzStable := by
  rw [← spectralAbscissa_lt_zero_iff_isHurwitzStable, spectralAbscissa_sub_mul_nestedP hAB hγ]
  have habsc : spectralAbscissa A ≤ 0 := (isControllableClosedLHP_iff_spectralAbscissa.mp hAB).2
  linarith

/-- Under `IsControllableClosedLHP A B` and `0 < γ`, the shifted closed-loop matrix
`A - B * Bᵀ * nestedP A B γ + (γ / 2) • 1` is Hurwitz stable (with spectral abscissa
`spectralAbscissa A - 3 * γ / 2 < 0`). -/
theorem isHurwitzStable_sub_mul_nestedP_add_half_smul_one {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {γ : ℝ} (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    (A - B * Bᵀ * nestedP A B γ + (γ / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable := by
  rw [← spectralAbscissa_lt_zero_iff_isHurwitzStable, spectralAbscissa_add_smul_one,
    spectralAbscissa_sub_mul_nestedP hAB hγ]
  have habsc : spectralAbscissa A ≤ 0 := (isControllableClosedLHP_iff_spectralAbscissa.mp hAB).2
  linarith

end SecondNestedPLEAndSpectrum

/-! ### 4. Algebraic Riccati Identity, Positive Definiteness, Trace, and Loewner Bounds -/

section RiccatiTraceAndInequalities

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m]

/-- **Coupled algebraic Riccati equation** satisfied by `nestedP A B γ`:
`Aᵀ * P + P * A - P * B * Bᵀ * P = -(γ • (nestedX A B γ + nestedY A B γ))`. -/
theorem nestedP_riccati {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    Aᵀ * nestedP A B γ + nestedP A B γ * A - nestedP A B γ * B * Bᵀ * nestedP A B γ =
      -(γ • (nestedX A B γ + nestedY A B γ)) := by
  set X := nestedX A B γ
  set Y := nestedY A B γ
  let W : Matrix n n ℝ := B * Bᵀ
  have hX_symm : Xᵀ = X := (isSymm_nestedX A B γ).eq
  have hple0 : Aᵀ * X + X * A + X * W * X = γ • X := by
    simpa only [X, W, Matrix.mul_assoc] using
      (isFirstNestedPLESolution_iff.mp (isFirstNestedPLESolution_nestedX hAB hγ)).2
  have hple1 : (Aᵀ + X * W) * Y + Y * (A + W * X) - Y * W * Y = -(γ • Y) := by
    have htr : (A + B * Bᵀ * X)ᵀ = Aᵀ + X * W := by
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hX_symm]
    have h2 := (isSecondNestedPLESolution_iff.mp (isSecondNestedPLESolution_nestedY hAB hγ)).2
    rw [htr] at h2; simpa only [X, Y, W, Matrix.mul_assoc] using h2
  have hquad_W : (Y - X) * B * Bᵀ * (Y - X) = (Y - X) * W * (Y - X) := by
    simp only [W, Matrix.mul_assoc]
  rw [nestedP_def, hquad_W]
  have halg : Aᵀ * (Y - X) + (Y - X) * A - (Y - X) * W * (Y - X) =
      ((Aᵀ + X * W) * Y + Y * (A + W * X) - Y * W * Y) -
        (Aᵀ * X + X * A + X * W * X) := by noncomm_ring
  rw [halg, hple1, hple0, smul_add]; abel

/-- **Positive definiteness of `nestedP A B γ`**: under `IsControllableClosedLHP A B` and `0 < γ`,
`nestedP A B γ` is positive definite. -/
theorem posDef_nestedP {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) : (nestedP A B γ).PosDef := by
  set P := nestedP A B γ; set X := nestedX A B γ; set Y := nestedY A B γ
  let W : Matrix n n ℝ := B * Bᵀ
  set F := A - B * Bᵀ * P; set Q := γ • (X + Y) + P * B * Bᵀ * P
  have hP_symm : Pᵀ = P := (isSymm_nestedP A B γ).eq
  have hF_W : F = A - W * P := rfl
  have hFT : Fᵀ = Aᵀ - P * W := by
    rw [hF_W, Matrix.transpose_sub, Matrix.transpose_mul, hP_symm]
    simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hPWP : P * B * Bᵀ * P = P * W * P := by simp only [W, Matrix.mul_assoc]
  have hLyap : Fᵀ * P + P * F = -Q := by
    have hexp : Fᵀ * P + P * F = (Aᵀ * P + P * A - P * W * P) - P * W * P := by
      rw [hFT, hF_W]; noncomm_ring
    rw [hexp, ← hPWP, nestedP_riccati hAB hγ]
    dsimp only [Q, X, Y]; abel
  have hPBBP_psd : (P * B * Bᵀ * P).PosSemidef := by
    have hsq : P * B * Bᵀ * P = (Bᵀ * P)ᴴ * (Bᵀ * P) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose, hP_symm]
      simp only [Matrix.mul_assoc]
    rw [hsq]; exact Matrix.posSemidef_conjTranspose_mul_self (Bᵀ * P)
  have hQ_pd : Q.PosDef :=
    (((posDef_nestedX hAB hγ).add (posDef_nestedY hAB hγ)).smul hγ).add_posSemidef hPBBP_psd
  exact posDef_of_transpose_lyapunov (isHurwitzStable_sub_mul_nestedP hAB hγ) hQ_pd hLyap

section StabilizingCARE

variable [DecidableEq m]

/-- `nestedP A B γ` is a stabilizing solution (`Matrix.IsStabilizingCARE`) of the continuous-time
algebraic Riccati equation with input weight `1` and state weight
`γ • (nestedX A B γ + nestedY A B γ)`. -/
theorem isStabilizingCARE_nestedP {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    Matrix.IsStabilizingCARE A B (1 : Matrix m m ℝ)
      (γ • (nestedX A B γ + nestedY A B γ)) (nestedP A B γ) := by
  rw [Matrix.isStabilizingCARE_iff, Matrix.isContinuousARE_iff]
  refine ⟨⟨isSymm_nestedP A B γ, ?_⟩, ?_⟩
  · rw [Matrix.careResidual_def, inv_one, Matrix.mul_one, nestedP_riccati hAB hγ, neg_add_cancel]
  · rw [Matrix.careClosedLoop_def, Matrix.careGain_def, inv_one, Matrix.one_mul,
      ← Matrix.mul_assoc]
    exact isHurwitzStable_sub_mul_nestedP hAB hγ

/-- **Uniqueness of `nestedP A B γ` as a stabilizing CARE solution**: any stabilizing solution of
the coupled algebraic Riccati equation equals `nestedP A B γ`. -/
theorem eq_nestedP_of_isStabilizingCARE {A P : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ)
    (hP : Matrix.IsStabilizingCARE A B (1 : Matrix m m ℝ)
      (γ • (nestedX A B γ + nestedY A B γ)) P) :
    P = nestedP A B γ :=
  Matrix.eq_of_isStabilizingCARE Matrix.isSymm_one hP (isStabilizingCARE_nestedP hAB hγ)

/-- Existence and uniqueness of the stabilizing CARE solution for input weight `1` and state weight
`γ • (nestedX A B γ + nestedY A B γ)`. -/
theorem existsUnique_isStabilizingCARE_nestedP {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    ∃! P, Matrix.IsStabilizingCARE A B (1 : Matrix m m ℝ)
      (γ • (nestedX A B γ + nestedY A B γ)) P :=
  ⟨nestedP A B γ, isStabilizingCARE_nestedP hAB hγ,
    fun _ hP ↦ eq_nestedP_of_isStabilizingCARE hAB hγ hP⟩

end StabilizingCARE

/-- **Closed-form trace identity**: under `IsControllableClosedLHP A B` and `0 < γ`,
`(Bᵀ * nestedP A B γ * B).trace = 2 * (Fintype.card n : ℝ) * γ`. -/
theorem trace_transpose_mul_nestedP_mul {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    (Bᵀ * nestedP A B γ * B).trace = 2 * (Fintype.card n : ℝ) * γ := by
  have htrX := trace_transpose_mul_nestedX_mul hAB hγ
  have htrA₁ : (A + B * Bᵀ * nestedX A B γ).trace = (Fintype.card n : ℝ) * γ - A.trace := by
    rw [Matrix.trace_add, ← Matrix.trace_mul_cycle Bᵀ (nestedX A B γ) B, htrX]; ring
  have htrY : (Bᵀ * nestedY A B γ * B).trace =
      3 * (Fintype.card n : ℝ) * γ - 2 * A.trace := by
    rw [nestedY_def, trace_transpose_mul_singlePLESol_mul
      (isControllable_add_mul_nestedX (isControllableClosedLHP_iff.mp hAB).1)
      (neg_two_mul_minEigenvalueRe_add_mul_nestedX_lt hAB hγ), htrA₁]
    ring
  rw [nestedP_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, htrY, htrX]; ring

/-- **Quadratic-term Loewner upper bound**: under `IsControllableClosedLHP A B` and `0 < γ`,
`(2 * Fintype.card n * γ) • nestedP A B γ - nestedP A B γ * B * Bᵀ * nestedP A B γ` is positive
semidefinite. -/
theorem posSemidef_two_card_smul_nestedP_sub_mul {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    ((2 * (Fintype.card n : ℝ) * γ) • nestedP A B γ -
      nestedP A B γ * B * Bᵀ * nestedP A B γ).PosSemidef := by
  rw [← trace_transpose_mul_nestedP_mul hAB hγ]
  exact posSemidef_trace_smul_sub_mul_transpose_mul B (posDef_nestedP hAB hγ)

/-- Exact difference identity between `-(γ • nestedP A B γ)` and the Riccati LHS:
`-(γ • P) - (Aᵀ * P + P * A - P * B * Bᵀ * P) = (2 * γ) • nestedX A B γ`. -/
theorem neg_smul_nestedP_sub_riccati_eq {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    -(γ • nestedP A B γ) -
        (Aᵀ * nestedP A B γ + nestedP A B γ * A - nestedP A B γ * B * Bᵀ * nestedP A B γ) =
      (2 * γ) • nestedX A B γ := by
  rw [nestedP_riccati hAB hγ, nestedP_def]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- **Right-hand Lyapunov Riccati inequality**: under `IsControllableClosedLHP A B` and `0 < γ`,
`-(γ • P) - (Aᵀ * P + P * A - P * B * Bᵀ * P)` is positive semidefinite. -/
theorem posSemidef_neg_smul_nestedP_sub_riccati {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    (-(γ • nestedP A B γ) -
      (Aᵀ * nestedP A B γ + nestedP A B γ * A -
        nestedP A B γ * B * Bᵀ * nestedP A B γ)).PosSemidef := by
  rw [neg_smul_nestedP_sub_riccati_eq hAB hγ]
  exact ((posDef_nestedX hAB hγ).smul (by positivity)).posSemidef

end RiccatiTraceAndInequalities

/-! ### 5. Parametric Sensitivity Equations for `nestedP` and `nestedX` -/

section MatrixDerivHelpers

private lemma hasDerivAt_matrix_const {l n : Type*} [Finite l] [Finite n]
    (C : Matrix l n ℝ) (γ : ℝ) : HasDerivAt (fun _ : ℝ ↦ C) 0 γ := by
  let _ : Fintype l := Fintype.ofFinite l; let _ : Fintype n := Fintype.ofFinite n
  exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hasDerivAt_const γ (C i j)

private lemma hasDerivAt_matrix_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {M : ℝ → Matrix l m ℝ} {N : ℝ → Matrix m n ℝ} {M' : Matrix l m ℝ} {N' : Matrix m n ℝ}
    {γ : ℝ} (hM : HasDerivAt M M' γ) (hN : HasDerivAt N N' γ) :
    HasDerivAt (fun s ↦ M s * N s) (M' * N γ + M γ * N') γ := by
  let _ : Fintype l := Fintype.ofFinite l; let _ : Fintype n := Fintype.ofFinite n
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun k ↦ ?_
  have hsum : HasDerivAt (fun s ↦ ∑ j : m, M s i j * N s j k)
      (∑ j : m, (M' i j * N γ j k + M γ i j * N' j k)) γ :=
    HasDerivAt.fun_sum fun j _ ↦
      ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp hM) i)) j).mul
        ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp hN) j)) k)
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum

private lemma hasDerivAt_matrix_smul {l n : Type*} [Finite l] [Finite n]
    {f : ℝ → ℝ} {M : ℝ → Matrix l n ℝ} {f' : ℝ} {M' : Matrix l n ℝ} {γ : ℝ}
    (hf : HasDerivAt f f' γ) (hM : HasDerivAt M M' γ) :
    HasDerivAt (fun s ↦ f s • M s) (f' • M γ + f γ • M') γ := by
  let _ : Fintype l := Fintype.ofFinite l; let _ : Fintype n := Fintype.ofFinite n
  exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ by
    simpa only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] using
      hf.fun_mul ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp hM) i)) j)

end MatrixDerivHelpers

section SensitivityEquations

open scoped Matrix.Norms.Elementwise

private lemma ac_lyapunov_expand {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm)
    (M : Matrix n n ℝ) (γ : ℝ) :
    (A - B * Bᵀ * P + (γ / 2) • (1 : Matrix n n ℝ))ᵀ * M +
      M * (A - B * Bᵀ * P + (γ / 2) • (1 : Matrix n n ℝ)) =
      (Aᵀ * M + M * A - (M * B * Bᵀ * P + P * B * Bᵀ * M)) + γ • M := by
  have hAcT : (A - B * Bᵀ * P + (γ / 2) • (1 : Matrix n n ℝ))ᵀ =
      Aᵀ - P * B * Bᵀ + (γ / 2) • (1 : Matrix n n ℝ) := by
    rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
    congr 2
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq,
      Matrix.mul_assoc]
  rw [hAcT, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  have hmul : M * (B * Bᵀ * P) = M * B * Bᵀ * P := by simp only [Matrix.mul_assoc]
  rw [hmul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

variable {n m : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m]

/-- Under `IsControllableClosedLHP A B` and `0 < γ`,
`deriv (nestedP A B) γ = deriv (nestedY A B) γ - deriv (nestedX A B) γ`. -/
theorem deriv_nestedP_eq {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    deriv (nestedP A B) γ = deriv (nestedY A B) γ - deriv (nestedX A B) γ := by
  have hfun : nestedP A B = fun s ↦ nestedY A B s - nestedX A B s := funext (nestedP_def A B)
  rw [hfun]
  exact ((differentiableAt_nestedY hAB hγ).hasDerivAt.sub
    (differentiableAt_nestedX hAB hγ).hasDerivAt).deriv

/-- **Sensitivity Lyapunov equation for `deriv (nestedP A B) γ`**: letting
`A_c = A - B * Bᵀ * nestedP A B γ + (γ / 2) • 1`, we have
`A_cᵀ * deriv (nestedP A B) γ + deriv (nestedP A B) γ * A_c =
  -nestedX A B γ - nestedY A B γ - (2 * γ) • deriv (nestedX A B) γ`. -/
theorem deriv_nestedP_lyapunov {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    (A - B * Bᵀ * nestedP A B γ + (γ / 2) • (1 : Matrix n n ℝ))ᵀ * deriv (nestedP A B) γ +
      deriv (nestedP A B) γ * (A - B * Bᵀ * nestedP A B γ + (γ / 2) • (1 : Matrix n n ℝ)) =
      -nestedX A B γ - nestedY A B γ - (2 * γ) • deriv (nestedX A B) γ := by
  set X : ℝ → Matrix n n ℝ := nestedX A B; set Y : ℝ → Matrix n n ℝ := nestedY A B
  set P : ℝ → Matrix n n ℝ := nestedP A B
  set X' : Matrix n n ℝ := deriv X γ; set Y' : Matrix n n ℝ := deriv Y γ
  set P' : Matrix n n ℝ := deriv P γ
  have hX : HasDerivAt X X' γ := (differentiableAt_nestedX hAB hγ).hasDerivAt
  have hY : HasDerivAt Y Y' γ := (differentiableAt_nestedY hAB hγ).hasDerivAt
  have hP : HasDerivAt P P' γ := (differentiableAt_nestedP hAB hγ).hasDerivAt
  have hd_l1 : HasDerivAt (fun s ↦ Aᵀ * P s) (Aᵀ * P') γ := by
    simpa only [Matrix.zero_mul, zero_add] using
      hasDerivAt_matrix_mul (hasDerivAt_matrix_const Aᵀ γ) hP
  have hd_l2 : HasDerivAt (fun s ↦ P s * A) (P' * A) γ := by
    simpa only [Matrix.mul_zero, add_zero] using
      hasDerivAt_matrix_mul hP (hasDerivAt_matrix_const A γ)
  have hd_q1 : HasDerivAt (fun s ↦ P s * (B * Bᵀ)) (P' * (B * Bᵀ)) γ := by
    simpa only [Matrix.mul_zero, add_zero] using
      hasDerivAt_matrix_mul hP (hasDerivAt_matrix_const (B * Bᵀ) γ)
  have hd_quad : HasDerivAt (fun s ↦ P s * B * Bᵀ * P s)
      (P' * B * Bᵀ * P γ + P γ * B * Bᵀ * P') γ := by
    simpa only [Matrix.mul_assoc] using hasDerivAt_matrix_mul hd_q1 hP
  have hd_lhs := (hd_l1.add hd_l2).sub hd_quad
  have hd_rhs : HasDerivAt (fun s ↦ -(s • (X s + Y s)))
      ((-1 : ℝ) • (X γ + Y γ) + (-γ) • (X' + Y')) γ := by
    simpa only [neg_smul] using hasDerivAt_matrix_smul (hasDerivAt_id' γ).fun_neg (hX.fun_add hY)
  have hev : (fun s ↦ Aᵀ * P s + P s * A - P s * B * Bᵀ * P s) =ᶠ[𝓝 γ]
      fun s ↦ -(s • (X s + Y s)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hγ] with s hs; exact nestedP_riccati hAB hs
  have hderiv_eq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  have hP_eq : P' = Y' - X' := deriv_nestedP_eq hAB hγ
  rw [ac_lyapunov_expand A B (isSymm_nestedP A B γ) P' γ, hderiv_eq, hP_eq]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Shifted closed-loop Lyapunov equation for `nestedP A B γ`**: letting
`A_c = A - B * Bᵀ * nestedP A B γ + (γ / 2) • 1`, we have
`A_cᵀ * nestedP A B γ + nestedP A B γ * A_c =
  -(nestedP A B γ * B * Bᵀ * nestedP A B γ) - (2 * γ) • nestedX A B γ`. -/
theorem nestedP_ac_lyapunov {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    (A - B * Bᵀ * nestedP A B γ + (γ / 2) • (1 : Matrix n n ℝ))ᵀ * nestedP A B γ +
      nestedP A B γ * (A - B * Bᵀ * nestedP A B γ + (γ / 2) • (1 : Matrix n n ℝ)) =
      -(nestedP A B γ * B * Bᵀ * nestedP A B γ) - (2 * γ) • nestedX A B γ := by
  rw [ac_lyapunov_expand A B (isSymm_nestedP A B γ) (nestedP A B γ) γ]
  have hsplit : Aᵀ * nestedP A B γ + nestedP A B γ * A -
      (nestedP A B γ * B * Bᵀ * nestedP A B γ + nestedP A B γ * B * Bᵀ * nestedP A B γ) =
      (Aᵀ * nestedP A B γ + nestedP A B γ * A - nestedP A B γ * B * Bᵀ * nestedP A B γ) -
        nestedP A B γ * B * Bᵀ * nestedP A B γ := by abel
  rw [hsplit, nestedP_riccati hAB hγ, nestedP_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Parametric derivative Loewner lower bound for `nestedX A B γ`: under
`IsControllableClosedLHP A B` and `0 < γ`,
`deriv (nestedX A B) γ - ((Fintype.card n * γ - 2 * A.trace)⁻¹) • nestedX A B γ` is positive
semidefinite. -/
theorem posSemidef_deriv_nestedX_sub {A : Matrix n n ℝ} {B : Matrix n m ℝ} {γ : ℝ}
    (hAB : IsControllableClosedLHP A B) (hγ : 0 < γ) :
    (deriv (nestedX A B) γ -
      (((Fintype.card n : ℝ) * γ - 2 * A.trace)⁻¹) • nestedX A B γ).PosSemidef := by
  have habsc : spectralAbscissa A ≤ 0 := (isControllableClosedLHP_iff_spectralAbscissa.mp hAB).2
  have hfun : nestedX A B = singlePLESol (-A) B := funext (nestedX_def A B)
  rw [hfun]
  exact posSemidef_deriv_singlePLESol_neg_sub (isControllableClosedLHP_iff.mp hAB).1 (by linarith)

end SensitivityEquations

/-! ### 6. Nonsingular State-Transformation Equivariance -/

section StateTransformationEquivariance

variable {n n' m : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m]

private lemma mul_conj_transpose_eq_one {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_ip : P_inv * P_fwd = 1) (h_pi : P_fwd * P_inv = 1) {W V : Matrix n n ℝ}
    (hWV : W * V = 1) : (P_inv * W * P_invᵀ) * (P_fwdᵀ * V * P_fwd) = 1 := by
  have h_tr : P_invᵀ * P_fwdᵀ = 1 := by rw [← Matrix.transpose_mul, h_pi, Matrix.transpose_one]
  calc (P_inv * W * P_invᵀ) * (P_fwdᵀ * V * P_fwd) =
        P_inv * W * (P_invᵀ * P_fwdᵀ) * V * P_fwd := by simp only [Matrix.mul_assoc]
    _ = P_inv * (W * V) * P_fwd := by rw [h_tr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hWV, Matrix.mul_one, h_ip]

private lemma inv_conj_of_mul_eq_one {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_ip : P_inv * P_fwd = 1) (h_pi : P_fwd * P_inv = 1) (W : Matrix n n ℝ) :
    (P_inv * W * P_invᵀ)⁻¹ = P_fwdᵀ * W⁻¹ * P_fwd := by
  have h_tr_pi : P_invᵀ * P_fwdᵀ = 1 := by rw [← Matrix.transpose_mul, h_pi, Matrix.transpose_one]
  have h_tr_ip : P_fwdᵀ * P_invᵀ = 1 := by rw [← Matrix.transpose_mul, h_ip, Matrix.transpose_one]
  by_cases hW : IsUnit W.det
  · have hMN := mul_conj_transpose_eq_one h_ip h_pi (Matrix.mul_nonsing_inv W hW)
    have hM'_unit : IsUnit (P_inv * W * P_invᵀ).det :=
      IsUnit.of_mul_eq_one (P_fwdᵀ * W⁻¹ * P_fwd).det
        (by rw [← Matrix.det_mul, hMN, Matrix.det_one])
    calc (P_inv * W * P_invᵀ)⁻¹ =
          (P_inv * W * P_invᵀ)⁻¹ * ((P_inv * W * P_invᵀ) * (P_fwdᵀ * W⁻¹ * P_fwd)) := by
          rw [hMN, Matrix.mul_one]
      _ = P_fwdᵀ * W⁻¹ * P_fwd := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM'_unit, Matrix.one_mul]
  · have hM'_not_unit : ¬ IsUnit (P_inv * W * P_invᵀ).det := fun hM' ↦ hW <| by
      have hMN := mul_conj_transpose_eq_one h_pi h_ip
        (Matrix.mul_nonsing_inv (P_inv * W * P_invᵀ) hM')
      have hW_rec : P_fwd * (P_inv * W * P_invᵀ) * P_fwdᵀ = W := by
        calc P_fwd * (P_inv * W * P_invᵀ) * P_fwdᵀ =
              (P_fwd * P_inv) * W * (P_invᵀ * P_fwdᵀ) := by simp only [Matrix.mul_assoc]
          _ = W := by rw [h_pi, h_tr_pi, Matrix.one_mul, Matrix.mul_one]
      rw [hW_rec] at hMN
      exact IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, hMN, Matrix.det_one])
    rw [Matrix.nonsing_inv_apply_not_isUnit W hW,
      Matrix.nonsing_inv_apply_not_isUnit _ hM'_not_unit, Matrix.mul_zero, Matrix.zero_mul]

private lemma exp_smul_conj_of_mul_eq_one {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_ip : P_inv * P_fwd = 1) (h_pi : P_fwd * P_inv = 1) (F : Matrix n n ℝ) (v : ℝ) :
    NormedSpace.exp (v • (P_inv * F * P_fwd)) = P_inv * NormedSpace.exp (v • F) * P_fwd := by
  open scoped Matrix.Norms.L2Operator in
  set F' : Matrix n' n' ℝ := P_inv * F * P_fwd
  open scoped Matrix.Norms.L2Operator in
  let Φ : ℝ → Matrix n' n' ℝ :=
    fun t ↦ NormedSpace.exp ((-t) • F') * P_inv * NormedSpace.exp (t • F) * P_fwd
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ 0 t := fun t ↦ by
    open scoped Matrix.Norms.L2Operator in
    have hd₁ : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • F'))
        (-(NormedSpace.exp ((-t) • F') * F')) t := by
      let : NormedAlgebra ℚ (Matrix n' n' ℝ) := .restrictScalars ℚ ℝ _
      simpa only [neg_smul, smul_neg, Matrix.mul_neg] using hasDerivAt_exp_smul_const (-F') t
    open scoped Matrix.Norms.L2Operator in
    have hd₂ : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • F))
        (F * NormedSpace.exp (t • F)) t := by
      let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
      exact hasDerivAt_exp_smul_const' F t
    refine (hasDerivAt_matrix_mul
      (hasDerivAt_matrix_mul (hasDerivAt_matrix_mul hd₁ (hasDerivAt_matrix_const P_inv t)) hd₂)
      (hasDerivAt_matrix_const P_fwd t)).congr_deriv ?_
    have hFP : F' * P_inv = P_inv * F := by
      calc (P_inv * F * P_fwd) * P_inv = P_inv * F * (P_fwd * P_inv) := by
            simp only [Matrix.mul_assoc]
        _ = P_inv * F := by rw [h_pi, Matrix.mul_one]
    simp only [Matrix.mul_zero, add_zero, Matrix.neg_mul, Matrix.mul_assoc]
    have hFP' : F' * (P_inv * NormedSpace.exp (t • F)) = P_inv * (F * NormedSpace.exp (t • F)) := by
      rw [← Matrix.mul_assoc, hFP, Matrix.mul_assoc]
    rw [hFP', neg_add_cancel, Matrix.zero_mul]
  have hΦ_eq : Φ v = Φ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hΦ_deriv s).differentiableAt)
      (fun s ↦ (hΦ_deriv s).deriv) v 0
  have hΦ0 : Φ 0 = 1 := by
    dsimp only [Φ]; open scoped Matrix.Norms.L2Operator in
    rw [neg_zero, zero_smul, zero_smul, NormedSpace.exp_zero, NormedSpace.exp_zero,
      Matrix.one_mul, Matrix.mul_one, h_ip]
  rw [hΦ0] at hΦ_eq
  open scoped Matrix.Norms.L2Operator in
  have hexp_cancel : NormedSpace.exp (v • F') * NormedSpace.exp ((-v) • F') = 1 := by
    let : NormedAlgebra ℚ (Matrix n' n' ℝ) := .restrictScalars ℚ ℝ _
    rw [neg_smul, ← NormedSpace.exp_add_of_commute (Commute.refl (v • F')).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  have hmul := congrArg (NormedSpace.exp (v • F') * ·) hΦ_eq
  dsimp only [Φ] at hmul
  have hlhs : NormedSpace.exp (v • F') *
      (NormedSpace.exp ((-v) • F') * P_inv * NormedSpace.exp (v • F) * P_fwd) =
      P_inv * NormedSpace.exp (v • F) * P_fwd := by
    calc NormedSpace.exp (v • F') *
          (NormedSpace.exp ((-v) • F') * P_inv * NormedSpace.exp (v • F) * P_fwd) =
          (NormedSpace.exp (v • F') * NormedSpace.exp ((-v) • F')) *
            (P_inv * NormedSpace.exp (v • F) * P_fwd) := by simp only [Matrix.mul_assoc]
      _ = P_inv * NormedSpace.exp (v • F) * P_fwd := by rw [hexp_cancel, Matrix.one_mul]
  rw [hlhs, Matrix.mul_one] at hmul; exact hmul.symm

private lemma infiniteControllabilityGramian_conj_of_mul_eq_one
    {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_ip : P_inv * P_fwd = 1) (h_pi : P_fwd * P_inv = 1)
    (F : Matrix n n ℝ) (B : Matrix n m ℝ) :
    Matrix.infiniteControllabilityGramian (P_inv * F * P_fwd) (P_inv * B) =
      P_inv * Matrix.infiniteControllabilityGramian F B * P_invᵀ := by
  open scoped Matrix.Norms.L2Operator in
  have h_tr_pi : P_invᵀ * P_fwdᵀ = 1 := by rw [← Matrix.transpose_mul, h_pi, Matrix.transpose_one]
  have h_tr_ip : P_fwdᵀ * P_invᵀ = 1 := by rw [← Matrix.transpose_mul, h_ip, Matrix.transpose_one]
  let L : Matrix n n ℝ ≃L[ℝ] Matrix n' n' ℝ :=
    { toFun := fun X ↦ P_inv * X * P_invᵀ
      invFun := fun Y ↦ P_fwd * Y * P_fwdᵀ
      left_inv := fun X ↦ by
        dsimp only
        calc P_fwd * (P_inv * X * P_invᵀ) * P_fwdᵀ =
              (P_fwd * P_inv) * X * (P_invᵀ * P_fwdᵀ) := by simp only [Matrix.mul_assoc]
          _ = X := by rw [h_pi, h_tr_pi, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun Y ↦ by
        dsimp only
        calc P_inv * (P_fwd * Y * P_fwdᵀ) * P_invᵀ =
              (P_inv * P_fwd) * Y * (P_fwdᵀ * P_invᵀ) := by simp only [Matrix.mul_assoc]
          _ = Y := by rw [h_ip, h_tr_ip, Matrix.one_mul, Matrix.mul_one]
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
      continuous_toFun := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
      continuous_invFun :=
        (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const }
  rw [Matrix.infiniteControllabilityGramian_def, Matrix.infiniteControllabilityGramian_def]
  have hint : ∀ v : ℝ,
      NormedSpace.exp (v • (P_inv * F * P_fwd)) * ((P_inv * B) * (P_inv * B)ᵀ) *
        NormedSpace.exp (v • (P_inv * F * P_fwd)ᵀ) =
      L (NormedSpace.exp (v • F) * (B * Bᵀ) * NormedSpace.exp (v • Fᵀ)) := fun v ↦ by
    have hFT : (P_inv * F * P_fwd)ᵀ = P_fwdᵀ * Fᵀ * P_invᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hFT, exp_smul_conj_of_mul_eq_one h_ip h_pi F v,
      exp_smul_conj_of_mul_eq_one h_tr_ip h_tr_pi Fᵀ v, Matrix.transpose_mul]
    dsimp only [L, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk]
    calc (P_inv * NormedSpace.exp (v • F) * P_fwd) * (P_inv * B * (Bᵀ * P_invᵀ)) *
            (P_fwdᵀ * NormedSpace.exp (v • Fᵀ) * P_invᵀ) =
          P_inv * NormedSpace.exp (v • F) * (P_fwd * P_inv) * (B * Bᵀ) *
            (P_invᵀ * P_fwdᵀ) * NormedSpace.exp (v • Fᵀ) * P_invᵀ := by
          simp only [Matrix.mul_assoc]
      _ = P_inv * (NormedSpace.exp (v • F) * (B * Bᵀ) * NormedSpace.exp (v • Fᵀ)) * P_invᵀ := by
          rw [h_pi, h_tr_pi, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  simp_rw [hint]
  exact L.integral_comp_comm (μ := volume.restrict (Set.Ici (0 : ℝ))) _

/-- Congruence equivariance of `singlePLEGramian` under a nonsingular state transformation
`(P_inv * A * P_fwd, P_inv * B)`. -/
theorem singlePLEGramian_conj {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_ip : P_inv * P_fwd = 1) (h_pi : P_fwd * P_inv = 1)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    singlePLEGramian (P_inv * A * P_fwd) (P_inv * B) γ =
      P_inv * singlePLEGramian A B γ * P_invᵀ := by
  have hshift : -(P_inv * A * P_fwd) - (γ / 2) • (1 : Matrix n' n' ℝ) =
      P_inv * (-A - (γ / 2) • (1 : Matrix n n ℝ)) * P_fwd := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h_ip]
  rw [singlePLEGramian_def, singlePLEGramian_def, hshift]
  exact infiniteControllabilityGramian_conj_of_mul_eq_one h_ip h_pi _ B

/-- Congruence equivariance of `singlePLESol` under a nonsingular state transformation
`(P_inv * A * P_fwd, P_inv * B)`. -/
theorem singlePLESol_conj {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_ip : P_inv * P_fwd = 1) (h_pi : P_fwd * P_inv = 1)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    singlePLESol (P_inv * A * P_fwd) (P_inv * B) γ = P_fwdᵀ * singlePLESol A B γ * P_fwd := by
  rw [singlePLESol_def, singlePLESol_def, singlePLEGramian_conj h_ip h_pi,
    inv_conj_of_mul_eq_one h_ip h_pi]

/-- Congruence equivariance of `nestedXInv` under a nonsingular state transformation. -/
theorem nestedXInv_conj {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_ip : P_inv * P_fwd = 1) (h_pi : P_fwd * P_inv = 1)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    nestedXInv (P_inv * A * P_fwd) (P_inv * B) γ = P_inv * nestedXInv A B γ * P_invᵀ := by
  have hneg : -(P_inv * A * P_fwd) = P_inv * (-A) * P_fwd := by rw [Matrix.mul_neg, Matrix.neg_mul]
  rw [nestedXInv_def, nestedXInv_def, hneg, singlePLEGramian_conj h_ip h_pi]

/-- **Congruence equivariance of `nestedX`** under a nonsingular state transformation
`(P_inv * A * P_fwd, P_inv * B)`:
`nestedX (P_inv * A * P_fwd) (P_inv * B) γ = P_fwdᵀ * nestedX A B γ * P_fwd`. -/
theorem nestedX_conj {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_ip : P_inv * P_fwd = 1) (h_pi : P_fwd * P_inv = 1)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    nestedX (P_inv * A * P_fwd) (P_inv * B) γ = P_fwdᵀ * nestedX A B γ * P_fwd := by
  have hneg : -(P_inv * A * P_fwd) = P_inv * (-A) * P_fwd := by rw [Matrix.mul_neg, Matrix.neg_mul]
  rw [nestedX_def, nestedX_def, hneg, singlePLESol_conj h_ip h_pi]

private lemma add_mul_nestedX_conj_drift {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_ip : P_inv * P_fwd = 1) (h_pi : P_fwd * P_inv = 1)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    P_inv * A * P_fwd + (P_inv * B) * (P_inv * B)ᵀ *
        nestedX (P_inv * A * P_fwd) (P_inv * B) γ =
      P_inv * (A + B * Bᵀ * nestedX A B γ) * P_fwd := by
  have h_tr_pi : P_invᵀ * P_fwdᵀ = 1 := by rw [← Matrix.transpose_mul, h_pi, Matrix.transpose_one]
  rw [nestedX_conj h_ip h_pi, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul]
  congr 1
  calc P_inv * B * (Bᵀ * P_invᵀ) * (P_fwdᵀ * nestedX A B γ * P_fwd) =
        P_inv * B * Bᵀ * (P_invᵀ * P_fwdᵀ) * nestedX A B γ * P_fwd := by
        simp only [Matrix.mul_assoc]
    _ = P_inv * (B * Bᵀ * nestedX A B γ) * P_fwd := by
        rw [h_tr_pi, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Congruence equivariance of `nestedYInv` under a nonsingular state transformation. -/
theorem nestedYInv_conj {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_ip : P_inv * P_fwd = 1) (h_pi : P_fwd * P_inv = 1)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    nestedYInv (P_inv * A * P_fwd) (P_inv * B) γ = P_inv * nestedYInv A B γ * P_invᵀ := by
  rw [nestedYInv_def, nestedYInv_def, add_mul_nestedX_conj_drift h_ip h_pi,
    singlePLEGramian_conj h_ip h_pi]

/-- **Congruence equivariance of `nestedY`** under a nonsingular state transformation
`(P_inv * A * P_fwd, P_inv * B)`:
`nestedY (P_inv * A * P_fwd) (P_inv * B) γ = P_fwdᵀ * nestedY A B γ * P_fwd`. -/
theorem nestedY_conj {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_ip : P_inv * P_fwd = 1) (h_pi : P_fwd * P_inv = 1)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    nestedY (P_inv * A * P_fwd) (P_inv * B) γ = P_fwdᵀ * nestedY A B γ * P_fwd := by
  rw [nestedY_def, nestedY_def, add_mul_nestedX_conj_drift h_ip h_pi, singlePLESol_conj h_ip h_pi]

/-- **Congruence equivariance of `nestedP`** under a nonsingular state transformation
`(P_inv * A * P_fwd, P_inv * B)`:
`nestedP (P_inv * A * P_fwd) (P_inv * B) γ = P_fwdᵀ * nestedP A B γ * P_fwd`. -/
theorem nestedP_conj {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_ip : P_inv * P_fwd = 1) (h_pi : P_fwd * P_inv = 1)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (γ : ℝ) :
    nestedP (P_inv * A * P_fwd) (P_inv * B) γ = P_fwdᵀ * nestedP A B γ * P_fwd := by
  rw [nestedP_def, nestedP_def, nestedY_conj h_ip h_pi, nestedX_conj h_ip h_pi,
    Matrix.mul_sub, Matrix.sub_mul]

private lemma card_eq_of_mul_eq_one {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_ip : P_inv * P_fwd = 1) (h_pi : P_fwd * P_inv = 1) :
    Fintype.card n' = Fintype.card n := by
  have htr : (P_inv * P_fwd).trace = (P_fwd * P_inv).trace := Matrix.trace_mul_comm P_inv P_fwd
  rw [h_ip, h_pi, Matrix.trace_one, Matrix.trace_one] at htr
  exact Nat.cast_inj.mp htr

/-- Similarity invariance of `eigenvalueMultiset` across finite state index types under two-sided
inverses `P_inv * P_fwd = 1` and `P_fwd * P_inv = 1`. -/
theorem eigenvalueMultiset_conj {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_ip : P_inv * P_fwd = 1) (h_pi : P_fwd * P_inv = 1) (A : Matrix n n ℝ) :
    eigenvalueMultiset (P_inv * A * P_fwd) = eigenvalueMultiset A := by
  let e : n' ≃ n := Fintype.equivOfCardEq (card_eq_of_mul_eq_one h_ip h_pi)
  let Q_fwd : Matrix n n ℝ := P_fwd.submatrix id e.symm
  let Q_inv : Matrix n n ℝ := P_inv.submatrix e.symm id
  have hQ_mul : Q_fwd * Q_inv = 1 := Matrix.ext fun i j ↦
    (e.symm.sum_comp (fun k' ↦ P_fwd i k' * P_inv k' j)).trans (congr_fun₂ h_pi i j)
  have hreind : P_inv * A * P_fwd = Matrix.reindex e.symm e.symm (Q_inv * A * Q_fwd) := by
    ext i j; simp [Q_fwd, Q_inv, Matrix.mul_apply]
  have hchar : (P_inv * A * P_fwd).charpoly = A.charpoly := by
    rw [hreind, Matrix.charpoly_reindex, Matrix.mul_assoc, Matrix.charpoly_mul_comm,
      Matrix.mul_assoc, hQ_mul, Matrix.mul_one]
  rw [eigenvalueMultiset_def, Matrix.charpoly_map, hchar, ← Matrix.charpoly_map,
    ← eigenvalueMultiset_def]

private lemma spectrum_map_conj {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_ip : P_inv * P_fwd = 1) (h_pi : P_fwd * P_inv = 1) (A : Matrix n n ℝ) :
    spectrum ℂ ((P_inv * A * P_fwd).map (algebraMap ℝ ℂ)) =
      spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
  ext z
  rw [← mem_eigenvalueMultiset_iff_mem_spectrum, ← mem_eigenvalueMultiset_iff_mem_spectrum,
    eigenvalueMultiset_conj h_ip h_pi]

/-- Similarity invariance of `minEigenvalueRe` across finite state index types. -/
theorem minEigenvalueRe_conj {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_ip : P_inv * P_fwd = 1) (h_pi : P_fwd * P_inv = 1) (A : Matrix n n ℝ) :
    minEigenvalueRe (P_inv * A * P_fwd) = minEigenvalueRe A := by
  rw [minEigenvalueRe_def, minEigenvalueRe_def, spectrum_map_conj h_ip h_pi]

/-- Similarity invariance of `spectralAbscissa` across finite state index types. -/
theorem spectralAbscissa_conj {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_ip : P_inv * P_fwd = 1) (h_pi : P_fwd * P_inv = 1) (A : Matrix n n ℝ) :
    spectralAbscissa (P_inv * A * P_fwd) = spectralAbscissa A := by
  rw [spectralAbscissa_def, spectralAbscissa_def, spectrum_map_conj h_ip h_pi]

private lemma pow_conj_of_mul_eq_one {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_ip : P_inv * P_fwd = 1) (h_pi : P_fwd * P_inv = 1) (A : Matrix n n ℝ) :
    ∀ k : ℕ, (P_inv * A * P_fwd) ^ k = P_inv * A ^ k * P_fwd
  | 0 => by rw [pow_zero, pow_zero, Matrix.mul_one, h_ip]
  | k + 1 => by
    rw [pow_succ, pow_conj_of_mul_eq_one h_ip h_pi A k, pow_succ]
    calc (P_inv * A ^ k * P_fwd) * (P_inv * A * P_fwd) =
          P_inv * A ^ k * (P_fwd * P_inv) * A * P_fwd := by simp only [Matrix.mul_assoc]
      _ = P_inv * (A ^ k * A) * P_fwd := by rw [h_pi, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma reachableSubmoduleUpTo_conj {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_ip : P_inv * P_fwd = 1) (h_pi : P_fwd * P_inv = 1)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (k : ℕ) :
    Matrix.reachableSubmoduleUpTo (P_inv * A * P_fwd) (P_inv * B) k =
      (Matrix.reachableSubmoduleUpTo A B k).map P_inv.mulVecLin := by
  rw [Matrix.reachableSubmoduleUpTo_def, Matrix.reachableSubmoduleUpTo_def, Submodule.map_iSup]
  refine iSup_congr fun j ↦ ?_
  rw [Submodule.map_iSup]; refine iSup_congr fun _ ↦ ?_
  rw [← LinearMap.range_comp]; congr 1; ext u i
  have hpow : (P_inv * A * P_fwd) ^ j * (P_inv * B) = P_inv * (A ^ j * B) := by
    rw [pow_conj_of_mul_eq_one h_ip h_pi A j]
    calc (P_inv * A ^ j * P_fwd) * (P_inv * B) = P_inv * A ^ j * (P_fwd * P_inv) * B := by
          simp only [Matrix.mul_assoc]
      _ = P_inv * (A ^ j * B) := by rw [h_pi, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, hpow, Matrix.mulVec_mulVec]

omit [DecidableEq n'] in
private lemma mulVecLin_injective_of_mul_eq_one {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_pi : P_fwd * P_inv = 1) : Function.Injective P_inv.mulVecLin := fun _ _ hxy ↦ by
  simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h_pi, Matrix.one_mulVec] using
    congrArg (P_fwd *ᵥ ·) hxy

/-- Invariance of Kalman controllability across nonsingular state transformations. -/
theorem isControllable_conj_iff {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_ip : P_inv * P_fwd = 1) (h_pi : P_fwd * P_inv = 1)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    Matrix.IsControllable (P_inv * A * P_fwd) (P_inv * B) ↔ Matrix.IsControllable A B := by
  have hsurj : Function.Surjective P_inv.mulVecLin := fun y ↦
    ⟨P_fwd *ᵥ y, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h_ip, Matrix.one_mulVec]⟩
  have htop : (⊤ : Submodule ℝ (n → ℝ)).map P_inv.mulVecLin = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top]; exact hsurj
  rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card,
    Matrix.isControllable_iff_reachableSubmoduleUpTo_card,
    card_eq_of_mul_eq_one h_ip h_pi, reachableSubmoduleUpTo_conj h_ip h_pi, ← htop]
  exact (Submodule.map_injective_of_injective (mulVecLin_injective_of_mul_eq_one h_pi)).eq_iff

/-- Invariance of `IsControllableClosedLHP` across nonsingular state transformations. -/
theorem isControllableClosedLHP_conj_iff {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_ip : P_inv * P_fwd = 1) (h_pi : P_fwd * P_inv = 1)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    IsControllableClosedLHP (P_inv * A * P_fwd) (P_inv * B) ↔ IsControllableClosedLHP A B := by
  rw [isControllableClosedLHP_iff, isControllableClosedLHP_iff,
    isControllable_conj_iff h_ip h_pi, eigenvalueMultiset_conj h_ip h_pi]

/-- Invariance of `controllabilityIndex` across nonsingular state transformations. -/
theorem controllabilityIndex_conj {P_inv : Matrix n' n ℝ} {P_fwd : Matrix n n' ℝ}
    (h_ip : P_inv * P_fwd = 1) (h_pi : P_fwd * P_inv = 1)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    controllabilityIndex (P_inv * A * P_fwd) (P_inv * B) = controllabilityIndex A B := by
  have hfull : Matrix.reachableSubmodule (P_inv * A * P_fwd) (P_inv * B) =
      (Matrix.reachableSubmodule A B).map P_inv.mulVecLin := by
    rw [← Matrix.reachableSubmoduleUpTo_card, ← Matrix.reachableSubmoduleUpTo_card,
      card_eq_of_mul_eq_one h_ip h_pi, reachableSubmoduleUpTo_conj h_ip h_pi]
  rw [controllabilityIndex_def, controllabilityIndex_def]; congr 1; ext k
  simp only [Set.mem_ofPred_eq, reachableSubmoduleUpTo_conj h_ip h_pi, hfull,
    (Submodule.map_injective_of_injective (mulVecLin_injective_of_mul_eq_one h_pi)).eq_iff]

end StateTransformationEquivariance

/-! ### 7. Concrete `Fin 2` Witness Separating Closed-LHP from Imaginary-Axis Systems -/

section FinTwoWitness

/-- Non-vacuity witness on `Fin 2`: the controllable damped integrator
$A = \begin{bmatrix} 0 & 1 \\ 0 & -1 \end{bmatrix}$, $B = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$
has eigenvalues $\{0, -1\}$, so it satisfies `IsControllableClosedLHP A B` while failing
`IsControllableImagAxis A B` (and failing single-PLE solvability at `γ = 1`), whereas
`nestedP A B γ` is positive definite, Hurwitz stabilizing, and satisfies
`(Bᵀ * nestedP A B γ * B).trace = 4 * γ` for every `γ > 0`. -/
theorem exists_fin_two_isControllableClosedLHP_not_imagAxis :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ),
      IsControllableClosedLHP A B ∧
        ¬ IsControllableImagAxis A B ∧
        (¬ ∃ P₀, IsSinglePLESolution A B 1 P₀) ∧
        ∀ γ > 0, (nestedP A B γ).PosDef ∧
          (A - B * Bᵀ * nestedP A B γ).IsHurwitzStable ∧
          (Bᵀ * nestedP A B γ * B).trace = 4 * γ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then -1 else 0
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  have hctrl : Matrix.IsControllable A B := by
    rw [Matrix.isControllable_real_iff_pbh]
    intro lam v hv hAv hBv
    have hv1 : v 1 = 0 := by
      have h0 := congrFun hBv 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.transpose_apply] at h0
      simpa [B] using h0
    have hv0 : v 0 = 0 := by
      have h1 := congrFun hAv 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.transpose_apply] at h1
      simpa [A, hv1] using h1
    exact hv (funext fun i ↦ by fin_cases i <;> assumption)
  have hchar : A.charpoly = Polynomial.X ^ 2 + Polynomial.X := by
    rw [Matrix.charpoly_fin_two]
    have htr : A.trace = -1 := by simp [A, Matrix.trace]
    have hdet : A.det = 0 := by simp [A, Matrix.det_fin_two]
    simp [htr, hdet, sub_neg_eq_add]
  have heig : ∀ μ ∈ eigenvalueMultiset A, μ = 0 ∨ μ = -1 := fun μ hμ ↦ by
    rw [mem_eigenvalueMultiset_iff_aeval_charpoly, hchar, map_add, map_pow,
      Polynomial.aeval_X] at hμ
    have hfac : μ * (μ + 1) = 0 := by linear_combination hμ
    exact (mul_eq_zero.mp hfac).imp id eq_neg_of_add_eq_zero_left
  have hneg1_mem : (-1 : ℂ) ∈ eigenvalueMultiset A := by
    rw [mem_eigenvalueMultiset_iff_aeval_charpoly, hchar, map_add, map_pow, Polynomial.aeval_X]
    ring
  have hCLHP : IsControllableClosedLHP A B := by
    rw [isControllableClosedLHP_iff]
    refine ⟨hctrl, fun μ hμ ↦ ?_⟩
    rcases heig μ hμ with rfl | rfl <;> norm_num
  have hnotIA : ¬ IsControllableImagAxis A B := by
    rw [isControllableImagAxis_iff]
    rintro ⟨_, himag⟩
    have h := himag (-1) hneg1_mem; norm_num at h
  have hno_single : ¬ ∃ P₀, IsSinglePLESolution A B 1 P₀ := by
    rw [exists_isSinglePLESolution_iff hctrl]
    have hle : minEigenvalueRe A ≤ (-1 : ℂ).re :=
      minEigenvalueRe_le_re_of_mem_eigenvalueMultiset hneg1_mem
    norm_num at hle ⊢; linarith
  refine ⟨A, B, hCLHP, hnotIA, hno_single, fun γ hγ ↦
    ⟨posDef_nestedP hCLHP hγ, isHurwitzStable_sub_mul_nestedP hCLHP hγ, ?_⟩⟩
  rw [trace_transpose_mul_nestedP_mul hCLHP hγ, Fintype.card_fin]; norm_num

end FinTwoWitness

end Papers.arxiv_2609_07281
