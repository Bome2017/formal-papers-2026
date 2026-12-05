module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franthiescolly Vieira de Carvalho, Daniel
   Coutinho, Gustavo de Andrade, Christophe Prieur, Mohamed Maghenem, "H$_1$-ISS Analysis and
   Boundary Control Design for Coupled Linear ODEs and Hyperbolic PDEs", arXiv:2607.22881,
   https://arxiv.org/abs/2607.22881. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2607_22881.IssLyapunov

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Section 4: H₁-ISS LMI Stability Analysis (Theorem 1)

This module formalizes Section 4 (`thm:h1-iss`, Theorem 1) of the coupled hyperbolic PDE / ODE
stability analysis: the block-matrix LMI conditions, direct Schur-complement dissipation inequality,
exponential `H₁`-ISS and ultimate-bound region invariance/attractivity, a counterexample refuting
the literal printed LMI (which omits `-B_u K_2 D_v B_w` from the fifth block of `Φ_b`), and a
genuine two-dimensional coupled non-vacuity witness.

## Main declarations

- `Papers.arxiv_2607_22881.IdxThm1`: five-block index type for
  `φ₂ = [∂_z ξ(t,1), ξ(t,1), η(t), v(t), w(t)]`.
- `Papers.arxiv_2607_22881.thm1PsiA`, `Papers.arxiv_2607_22881.thm1PhiA`,
  `Papers.arxiv_2607_22881.thm1PhiB`, `Papers.arxiv_2607_22881.thm1PhiBLiteral`,
  `Papers.arxiv_2607_22881.thm1LMI`, `Papers.arxiv_2607_22881.thm1LMILiteral`:
  Theorem 1 block matrices (repaired and literal).
- `Papers.arxiv_2607_22881.thm1_schur_quad_nonpos`: quadratic-form Schur complement.
- `Papers.arxiv_2607_22881.thm1_dissipation`: Lyapunov dissipation inequality (13) from the
  repaired LMI.
- `Papers.arxiv_2607_22881.thm1_h1_iss`: Theorem 1 (`thm:h1-iss`, repaired), establishing
  `IsExpISS` together with forward invariance and attractivity of `ℛ = {V ≤ 1}`.
- `Papers.arxiv_2607_22881.thm1_literal_lmi_counterexample`: 1D counterexample with Hurwitz `M`,
  feasible literal LMI, explicit `C²` trajectory, and `w ∈ 𝒲` strictly violating (13).
- `Papers.arxiv_2607_22881.thm1_nonvacuous_2d`: 2D coupled non-vacuity witness satisfying all
  hypotheses of `thm1_h1_iss` and deducing `IsExpISS`.

## Source correspondence

Formalizes Section 4 (`thm:h1-iss`, equations (22)–(41)) of
`main_-_H1_-_final_-_2column.tex` (`arXiv:2607.22881`).

## Formalization Notes

Refutes the literal printed fifth block `-B_v B_w` of `Φ_b` in Theorem 1 (`lines 339–340`) via
`thm1_literal_lmi_counterexample` and proves the sharp repaired Theorem 1 with
`-(B_v + B_u K_2 D_v) B_w` in `thm1_h1_iss`.
-/

public section

namespace Papers.arxiv_2607_22881

open MeasureTheory Matrix

/-! ### 1. Block Matrices for Theorem 1 -/

/-- Five-block index type for the augmented boundary/state/disturbance vector
`φ₂ = [∂_z ξ(t,1), ξ(t,1), η(t), v(t), w(t)]`. -/
abbrev IdxThm1 (n n_η n_v n_w : ℕ) := Fin n ⊕ Fin n ⊕ Fin n_η ⊕ Fin n_v ⊕ Fin n_w

/-- Symmetric five-block matrix `Ψ_a` of Theorem 1 (`eqn:thm1-not-2`), with `ϑ = α + β / 2`. -/
noncomputable def thm1PsiA {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) (α β : ℝ)
    (p₁ p₂ : Fin n → ℝ) (P₃ : Matrix (Fin n_η) (Fin n_η) ℝ)
    (P₄ : Matrix (Fin n_v) (Fin n_v) ℝ) :
    Matrix (IdxThm1 n n_η n_v n_w) (IdxThm1 n n_η n_v n_w) ℝ :=
  let ϑ : ℝ := α + β / 2
  let B45 : Matrix (Fin n_v ⊕ Fin n_w) (Fin n_v ⊕ Fin n_w) ℝ :=
    Matrix.fromBlocks
      (he (P₄ * sys.M + ϑ • P₄))
      (P₄ * sys.B_w)
      (P₄ * sys.B_w)ᵀ
      ((-β) • (1 : Matrix (Fin n_w) (Fin n_w) ℝ))
  let B35 : Matrix (Fin n_η ⊕ Fin n_v ⊕ Fin n_w) (Fin n_η ⊕ Fin n_v ⊕ Fin n_w) ℝ :=
    Matrix.fromBlocks
      (he (P₃ * sys.R + ϑ • P₃))
      (Matrix.fromCols (P₃ * sys.S * sys.D_v) (0 : Matrix (Fin n_η) (Fin n_w) ℝ))
      (Matrix.fromRows (P₃ * sys.S * sys.D_v)ᵀ (0 : Matrix (Fin n_w) (Fin n_η) ℝ))
      B45
  let B25 : Matrix (Fin n ⊕ Fin n_η ⊕ Fin n_v ⊕ Fin n_w)
      (Fin n ⊕ Fin n_η ⊕ Fin n_v ⊕ Fin n_w) ℝ :=
    Matrix.fromBlocks
      ((-Real.exp (-1)) • (sys.Λ * Matrix.diagonal p₁))
      (Matrix.fromCols (P₃ * sys.S)ᵀ (0 : Matrix (Fin n) (Fin n_v ⊕ Fin n_w) ℝ))
      (Matrix.fromRows (P₃ * sys.S) (0 : Matrix (Fin n_v ⊕ Fin n_w) (Fin n) ℝ))
      B35
  Matrix.fromBlocks
    ((-Real.exp (-1)) • (sys.Λ * Matrix.diagonal p₂))
    (0 : Matrix (Fin n) (Fin n ⊕ Fin n_η ⊕ Fin n_v ⊕ Fin n_w) ℝ)
    (0 : Matrix (Fin n ⊕ Fin n_η ⊕ Fin n_v ⊕ Fin n_w) (Fin n) ℝ)
    B25

/-- Unfolding lemma for `thm1PsiA`. -/
lemma thm1PsiA_def {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) (α β : ℝ)
    (p₁ p₂ : Fin n → ℝ) (P₃ : Matrix (Fin n_η) (Fin n_η) ℝ)
    (P₄ : Matrix (Fin n_v) (Fin n_v) ℝ) :
    thm1PsiA sys α β p₁ p₂ P₃ P₄ =
      Matrix.fromBlocks
        ((-Real.exp (-1)) • (sys.Λ * Matrix.diagonal p₂))
        (0 : Matrix (Fin n) (Fin n ⊕ Fin n_η ⊕ Fin n_v ⊕ Fin n_w) ℝ)
        (0 : Matrix (Fin n ⊕ Fin n_η ⊕ Fin n_v ⊕ Fin n_w) (Fin n) ℝ)
        (Matrix.fromBlocks
          ((-Real.exp (-1)) • (sys.Λ * Matrix.diagonal p₁))
          (Matrix.fromCols (P₃ * sys.S)ᵀ (0 : Matrix (Fin n) (Fin n_v ⊕ Fin n_w) ℝ))
          (Matrix.fromRows (P₃ * sys.S) (0 : Matrix (Fin n_v ⊕ Fin n_w) (Fin n) ℝ))
          (Matrix.fromBlocks
            (he (P₃ * sys.R + (α + β / 2) • P₃))
            (Matrix.fromCols (P₃ * sys.S * sys.D_v) (0 : Matrix (Fin n_η) (Fin n_w) ℝ))
            (Matrix.fromRows (P₃ * sys.S * sys.D_v)ᵀ (0 : Matrix (Fin n_w) (Fin n_η) ℝ))
            (Matrix.fromBlocks
              (he (P₄ * sys.M + (α + β / 2) • P₄))
              (P₄ * sys.B_w)
              (P₄ * sys.B_w)ᵀ
              ((-β) • (1 : Matrix (Fin n_w) (Fin n_w) ℝ))))) := by rfl

/-- Boundary row block `Φ_a = [0, H + B_u K_2, B_u K_1, B_v + B_u K_2 D_v, 0]` of Theorem 1. -/
def thm1PhiA {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) :
    Matrix (Fin n) (IdxThm1 n n_η n_v n_w) ℝ :=
  Matrix.fromCols (0 : Matrix (Fin n) (Fin n) ℝ)
    (Matrix.fromCols (sys.H + sys.B_u * sys.K_2)
      (Matrix.fromCols (sys.B_u * sys.K_1)
        (Matrix.fromCols (sys.B_v + sys.B_u * sys.K_2 * sys.D_v)
          (0 : Matrix (Fin n) (Fin n_w) ℝ))))

/-- Unfolding lemma for `thm1PhiA`. -/
lemma thm1PhiA_def {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) :
    thm1PhiA sys =
      Matrix.fromCols (0 : Matrix (Fin n) (Fin n) ℝ)
        (Matrix.fromCols (sys.H + sys.B_u * sys.K_2)
          (Matrix.fromCols (sys.B_u * sys.K_1)
            (Matrix.fromCols (sys.B_v + sys.B_u * sys.K_2 * sys.D_v)
              (0 : Matrix (Fin n) (Fin n_w) ℝ)))) := by rfl

/-- Repaired differentiated-boundary row block `Φ_b` of Theorem 1, restoring the
`-(B_u K_2 D_v B_w)` contribution in block 5. -/
def thm1PhiB {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) :
    Matrix (Fin n) (IdxThm1 n n_η n_v n_w) ℝ :=
  Matrix.fromCols ((sys.H + sys.B_u * sys.K_2) * sys.Λ)
    (Matrix.fromCols (-(sys.B_u * sys.K_1 * sys.S))
      (Matrix.fromCols (-(sys.B_u * sys.K_1 * sys.R))
        (Matrix.fromCols
          (-(sys.B_v * sys.M + sys.B_u * sys.K_1 * sys.S * sys.D_v +
            sys.B_u * sys.K_2 * sys.D_v * sys.M))
          (-((sys.B_v + sys.B_u * sys.K_2 * sys.D_v) * sys.B_w)))))

/-- Unfolding lemma for `thm1PhiB`. -/
lemma thm1PhiB_def {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) :
    thm1PhiB sys =
      Matrix.fromCols ((sys.H + sys.B_u * sys.K_2) * sys.Λ)
        (Matrix.fromCols (-(sys.B_u * sys.K_1 * sys.S))
          (Matrix.fromCols (-(sys.B_u * sys.K_1 * sys.R))
            (Matrix.fromCols
              (-(sys.B_v * sys.M + sys.B_u * sys.K_1 * sys.S * sys.D_v +
                sys.B_u * sys.K_2 * sys.D_v * sys.M))
              (-((sys.B_v + sys.B_u * sys.K_2 * sys.D_v) * sys.B_w))))) := by rfl

/-- Literal printed differentiated-boundary row block `Φ_b` of Theorem 1 (`lines 339–340`),
with fifth block `-(B_v * B_w)` omitting `-(B_u * K_2 * D_v * B_w)`. -/
def thm1PhiBLiteral {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) :
    Matrix (Fin n) (IdxThm1 n n_η n_v n_w) ℝ :=
  Matrix.fromCols ((sys.H + sys.B_u * sys.K_2) * sys.Λ)
    (Matrix.fromCols (-(sys.B_u * sys.K_1 * sys.S))
      (Matrix.fromCols (-(sys.B_u * sys.K_1 * sys.R))
        (Matrix.fromCols
          (-(sys.B_v * sys.M + sys.B_u * sys.K_1 * sys.S * sys.D_v +
            sys.B_u * sys.K_2 * sys.D_v * sys.M))
          (-(sys.B_v * sys.B_w)))))

/-- Unfolding lemma for `thm1PhiBLiteral`. -/
lemma thm1PhiBLiteral_def {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) :
    thm1PhiBLiteral sys =
      Matrix.fromCols ((sys.H + sys.B_u * sys.K_2) * sys.Λ)
        (Matrix.fromCols (-(sys.B_u * sys.K_1 * sys.S))
          (Matrix.fromCols (-(sys.B_u * sys.K_1 * sys.R))
            (Matrix.fromCols
              (-(sys.B_v * sys.M + sys.B_u * sys.K_1 * sys.S * sys.D_v +
                sys.B_u * sys.K_2 * sys.D_v * sys.M))
              (-(sys.B_v * sys.B_w))))) := by rfl

private noncomputable def thm1LMIWith {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) (α β : ℝ)
    (p₁ p₂ : Fin n → ℝ) (P₃ : Matrix (Fin n_η) (Fin n_η) ℝ)
    (P₄ : Matrix (Fin n_v) (Fin n_v) ℝ)
    (Φ_b : Matrix (Fin n) (IdxThm1 n n_η n_v n_w) ℝ) :
    Matrix (IdxThm1 n n_η n_v n_w ⊕ (Fin n ⊕ Fin n))
      (IdxThm1 n n_η n_v n_w ⊕ (Fin n ⊕ Fin n)) ℝ :=
  let B := Matrix.fromRows (Matrix.diagonal p₁ * sys.Λ * thm1PhiA sys)
    (Matrix.diagonal p₂ * Φ_b)
  Matrix.fromBlocks
    (thm1PsiA sys α β p₁ p₂ P₃ P₄)
    Bᵀ
    B
    (Matrix.fromBlocks (-(Matrix.diagonal p₁ * sys.Λ)) 0 0 (-(Matrix.diagonal p₂ * sys.Λ)))

/-- Repaired LMI block matrix of Theorem 1 (`eqn:thm1-LMI-2`). -/
noncomputable def thm1LMI {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) (α β : ℝ)
    (p₁ p₂ : Fin n → ℝ) (P₃ : Matrix (Fin n_η) (Fin n_η) ℝ)
    (P₄ : Matrix (Fin n_v) (Fin n_v) ℝ) :
    Matrix (IdxThm1 n n_η n_v n_w ⊕ (Fin n ⊕ Fin n))
      (IdxThm1 n n_η n_v n_w ⊕ (Fin n ⊕ Fin n)) ℝ :=
  thm1LMIWith sys α β p₁ p₂ P₃ P₄ (thm1PhiB sys)

/-- Unfolding lemma for `thm1LMI`. -/
lemma thm1LMI_def {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) (α β : ℝ)
    (p₁ p₂ : Fin n → ℝ) (P₃ : Matrix (Fin n_η) (Fin n_η) ℝ)
    (P₄ : Matrix (Fin n_v) (Fin n_v) ℝ) :
    thm1LMI sys α β p₁ p₂ P₃ P₄ =
      Matrix.fromBlocks
        (thm1PsiA sys α β p₁ p₂ P₃ P₄)
        (Matrix.fromRows (Matrix.diagonal p₁ * sys.Λ * thm1PhiA sys)
          (Matrix.diagonal p₂ * thm1PhiB sys))ᵀ
        (Matrix.fromRows (Matrix.diagonal p₁ * sys.Λ * thm1PhiA sys)
          (Matrix.diagonal p₂ * thm1PhiB sys))
        (Matrix.fromBlocks (-(Matrix.diagonal p₁ * sys.Λ)) 0 0
          (-(Matrix.diagonal p₂ * sys.Λ))) := by rfl

/-- Literal printed LMI block matrix of Theorem 1 (`eqn:thm1-LMI-2`, using `thm1PhiBLiteral`). -/
noncomputable def thm1LMILiteral {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) (α β : ℝ)
    (p₁ p₂ : Fin n → ℝ) (P₃ : Matrix (Fin n_η) (Fin n_η) ℝ)
    (P₄ : Matrix (Fin n_v) (Fin n_v) ℝ) :
    Matrix (IdxThm1 n n_η n_v n_w ⊕ (Fin n ⊕ Fin n))
      (IdxThm1 n n_η n_v n_w ⊕ (Fin n ⊕ Fin n)) ℝ :=
  thm1LMIWith sys α β p₁ p₂ P₃ P₄ (thm1PhiBLiteral sys)

/-- Unfolding lemma for `thm1LMILiteral`. -/
lemma thm1LMILiteral_def {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) (α β : ℝ)
    (p₁ p₂ : Fin n → ℝ) (P₃ : Matrix (Fin n_η) (Fin n_η) ℝ)
    (P₄ : Matrix (Fin n_v) (Fin n_v) ℝ) :
    thm1LMILiteral sys α β p₁ p₂ P₃ P₄ =
      Matrix.fromBlocks
        (thm1PsiA sys α β p₁ p₂ P₃ P₄)
        (Matrix.fromRows (Matrix.diagonal p₁ * sys.Λ * thm1PhiA sys)
          (Matrix.diagonal p₂ * thm1PhiBLiteral sys))ᵀ
        (Matrix.fromRows (Matrix.diagonal p₁ * sys.Λ * thm1PhiA sys)
          (Matrix.diagonal p₂ * thm1PhiBLiteral sys))
        (Matrix.fromBlocks (-(Matrix.diagonal p₁ * sys.Λ)) 0 0
          (-(Matrix.diagonal p₂ * sys.Λ))) := by rfl

/-! ### 2. Block Quadratic-Form Algebra and Schur Complement -/

private lemma continuousOn_sum_fin {α : Type*} [TopologicalSpace α] {k : ℕ}
    {f : Fin k → α → ℝ} {s : Set α} (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i : Fin k, f i x) s := by
  classical
  have h : ∀ t : Finset (Fin k), ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := fun t ↦
    Finset.induction_on t (by simpa using continuousOn_const) (fun a t' ha ih ↦
      ((hf a).add ih).congr (fun _ _ ↦ by simp [Finset.sum_insert ha]))
  exact h Finset.univ

private lemma dotProduct_sumElim {α β : Type*} [Fintype α] [Fintype β]
    (u₁ v₁ : α → ℝ) (u₂ v₂ : β → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma dotProduct_transpose_mulVec {m k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m k ℝ) (x : k → ℝ) (y : m → ℝ) :
    x ⬝ᵥ Aᵀ *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

private lemma diagonal_mul_Λ_symm {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) (p : Fin n → ℝ) :
    Matrix.diagonal p * sys.Λ = sys.Λ * Matrix.diagonal p := by
  rw [CoupledHyperbolicODE.Λ_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; ring

private lemma isHermitian_diagonal_mul_Λ {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) (p : Fin n → ℝ) :
    (sys.Λ * Matrix.diagonal p).IsHermitian := by
  rw [CoupledHyperbolicODE.Λ_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma isHermitian_thm1PsiA {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) (α β : ℝ)
    (p₁ p₂ : Fin n → ℝ) (P₃ : Matrix (Fin n_η) (Fin n_η) ℝ)
    (P₄ : Matrix (Fin n_v) (Fin n_v) ℝ) :
    (thm1PsiA sys α β p₁ p₂ P₃ P₄).IsHermitian := by
  rw [thm1PsiA_def, Matrix.isHermitian_fromBlocks_iff]
  refine ⟨?_, by simp, by simp, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      (isHermitian_diagonal_mul_Λ sys p₂).eq]
  · rw [Matrix.isHermitian_fromBlocks_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        (isHermitian_diagonal_mul_Λ sys p₁).eq]
    · simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_fromCols]
    · simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_fromRows]
    · rw [Matrix.isHermitian_fromBlocks_iff]
      refine ⟨he_isHermitian _, ?_, ?_, ?_⟩
      · simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_fromCols]
      · simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_fromRows]
      · rw [Matrix.isHermitian_fromBlocks_iff]
        refine ⟨he_isHermitian _, by simp [Matrix.conjTranspose_eq_transpose_of_trivial],
          by simp [Matrix.conjTranspose_eq_transpose_of_trivial], ?_⟩
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]

private lemma isHermitian_thm1LMIWith {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) (α β : ℝ)
    (p₁ p₂ : Fin n → ℝ) (P₃ : Matrix (Fin n_η) (Fin n_η) ℝ)
    (P₄ : Matrix (Fin n_v) (Fin n_v) ℝ)
    (Φ_b : Matrix (Fin n) (IdxThm1 n n_η n_v n_w) ℝ) :
    (thm1LMIWith sys α β p₁ p₂ P₃ P₄ Φ_b).IsHermitian := by
  rw [thm1LMIWith, Matrix.isHermitian_fromBlocks_iff]
  refine ⟨isHermitian_thm1PsiA sys α β p₁ p₂ P₃ P₄,
    by simp [Matrix.conjTranspose_eq_transpose_of_trivial],
    by simp [Matrix.conjTranspose_eq_transpose_of_trivial], ?_⟩
  rw [Matrix.isHermitian_fromBlocks_iff]
  refine ⟨?_, by simp, by simp, ?_⟩
  · rw [diagonal_mul_Λ_symm]; exact (isHermitian_diagonal_mul_Λ sys p₁).neg
  · rw [diagonal_mul_Λ_symm]; exact (isHermitian_diagonal_mul_Λ sys p₂).neg

private lemma thm1PhiA_mulVec {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w)
    (x₁ x₂ : Fin n → ℝ) (x₃ : Fin n_η → ℝ) (x₄ : Fin n_v → ℝ) (x₅ : Fin n_w → ℝ) :
    thm1PhiA sys *ᵥ Sum.elim x₁ (Sum.elim x₂ (Sum.elim x₃ (Sum.elim x₄ x₅))) =
      (sys.H + sys.B_u * sys.K_2) *ᵥ x₂ +
      (sys.B_u * sys.K_1) *ᵥ x₃ +
      (sys.B_v + sys.B_u * sys.K_2 * sys.D_v) *ᵥ x₄ := by
  rw [thm1PhiA_def]
  simp only [Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec, zero_add, add_zero, add_assoc]

private lemma thm1PhiB_mulVec {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w)
    (x₁ x₂ : Fin n → ℝ) (x₃ : Fin n_η → ℝ) (x₄ : Fin n_v → ℝ) (x₅ : Fin n_w → ℝ) :
    thm1PhiB sys *ᵥ Sum.elim x₁ (Sum.elim x₂ (Sum.elim x₃ (Sum.elim x₄ x₅))) =
      ((sys.H + sys.B_u * sys.K_2) * sys.Λ) *ᵥ x₁ +
      (-(sys.B_u * sys.K_1 * sys.S)) *ᵥ x₂ +
      (-(sys.B_u * sys.K_1 * sys.R)) *ᵥ x₃ +
      (-(sys.B_v * sys.M + sys.B_u * sys.K_1 * sys.S * sys.D_v +
        sys.B_u * sys.K_2 * sys.D_v * sys.M)) *ᵥ x₄ +
      (-((sys.B_v + sys.B_u * sys.K_2 * sys.D_v) * sys.B_w)) *ᵥ x₅ := by
  rw [thm1PhiB_def]
  simp only [Matrix.fromCols_mulVec_sumElim, add_assoc]

private lemma thm1PhiBLiteral_mulVec {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w)
    (x₁ x₂ : Fin n → ℝ) (x₃ : Fin n_η → ℝ) (x₄ : Fin n_v → ℝ) (x₅ : Fin n_w → ℝ) :
    thm1PhiBLiteral sys *ᵥ Sum.elim x₁ (Sum.elim x₂ (Sum.elim x₃ (Sum.elim x₄ x₅))) =
      ((sys.H + sys.B_u * sys.K_2) * sys.Λ) *ᵥ x₁ +
      (-(sys.B_u * sys.K_1 * sys.S)) *ᵥ x₂ +
      (-(sys.B_u * sys.K_1 * sys.R)) *ᵥ x₃ +
      (-(sys.B_v * sys.M + sys.B_u * sys.K_1 * sys.S * sys.D_v +
        sys.B_u * sys.K_2 * sys.D_v * sys.M)) *ᵥ x₄ +
      (-(sys.B_v * sys.B_w)) *ᵥ x₅ := by
  rw [thm1PhiBLiteral_def]
  simp only [Matrix.fromCols_mulVec_sumElim, add_assoc]

private lemma quadForm_thm1PsiA {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) (α β : ℝ)
    (p₁ p₂ : Fin n → ℝ) (P₃ : Matrix (Fin n_η) (Fin n_η) ℝ)
    (P₄ : Matrix (Fin n_v) (Fin n_v) ℝ)
    (x₁ x₂ : Fin n → ℝ) (x₃ : Fin n_η → ℝ) (x₄ : Fin n_v → ℝ) (x₅ : Fin n_w → ℝ) :
    let φ := Sum.elim x₁ (Sum.elim x₂ (Sum.elim x₃ (Sum.elim x₄ x₅)))
    φ ⬝ᵥ thm1PsiA sys α β p₁ p₂ P₃ P₄ *ᵥ φ =
      -Real.exp (-1) * (x₁ ⬝ᵥ (sys.Λ * Matrix.diagonal p₂) *ᵥ x₁) -
      Real.exp (-1) * (x₂ ⬝ᵥ (sys.Λ * Matrix.diagonal p₁) *ᵥ x₂) +
      2 * (x₃ ⬝ᵥ (P₃ * sys.S) *ᵥ x₂) +
      2 * (x₃ ⬝ᵥ (P₃ * sys.R) *ᵥ x₃) +
      (2 * α + β) * (x₃ ⬝ᵥ P₃ *ᵥ x₃) +
      2 * (x₃ ⬝ᵥ (P₃ * sys.S * sys.D_v) *ᵥ x₄) +
      2 * (x₄ ⬝ᵥ (P₄ * sys.M) *ᵥ x₄) +
      (2 * α + β) * (x₄ ⬝ᵥ P₄ *ᵥ x₄) +
      2 * (x₄ ⬝ᵥ (P₄ * sys.B_w) *ᵥ x₅) -
      β * (x₅ ⬝ᵥ x₅) := by
  intro φ
  rw [thm1PsiA_def]
  simp only [φ, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.fromCols_mulVec_sumElim, Matrix.fromRows_mulVec, Matrix.zero_mulVec,
    dotProduct_sumElim, dotProduct_add, dotProduct_zero, add_zero, zero_add,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.one_mulVec,
    dotProduct_he_mulVec, Matrix.add_mulVec, dotProduct_transpose_mulVec]
  ring

private lemma quadForm_thm1LMIWith {n n_u n_v n_η n_w : ℕ}
    (sys : CoupledHyperbolicODE n n_u n_v n_η n_w) (α β : ℝ)
    (p₁ p₂ : Fin n → ℝ) (P₃ : Matrix (Fin n_η) (Fin n_η) ℝ)
    (P₄ : Matrix (Fin n_v) (Fin n_v) ℝ)
    (Φ_b : Matrix (Fin n) (IdxThm1 n n_η n_v n_w) ℝ)
    (φ : IdxThm1 n n_η n_v n_w → ℝ) (y₁ y₂ : Fin n → ℝ) :
    let v := Sum.elim φ (Sum.elim y₁ y₂)
    v ⬝ᵥ thm1LMIWith sys α β p₁ p₂ P₃ P₄ Φ_b *ᵥ v =
      φ ⬝ᵥ thm1PsiA sys α β p₁ p₂ P₃ P₄ *ᵥ φ +
      2 * (y₁ ⬝ᵥ (Matrix.diagonal p₁ * sys.Λ) *ᵥ (thm1PhiA sys *ᵥ φ)) -
      (y₁ ⬝ᵥ (Matrix.diagonal p₁ * sys.Λ) *ᵥ y₁) +
      2 * (y₂ ⬝ᵥ Matrix.diagonal p₂ *ᵥ (Φ_b *ᵥ φ)) -
      (y₂ ⬝ᵥ (Matrix.diagonal p₂ * sys.Λ) *ᵥ y₂) := by
  intro v
  rw [thm1LMIWith]
  simp only [v, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.fromRows_mulVec, Matrix.zero_mulVec, Matrix.neg_mulVec,
    dotProduct_sumElim, dotProduct_add, dotProduct_neg, add_zero, zero_add,
    dotProduct_transpose_mulVec, Matrix.mulVec_mulVec]
  ring

/-- Quadratic-form Schur complement for the repaired Theorem 1 LMI: if `(-thm1LMI ...).PosDef`,
then `φᵀ (Ψ_a + Φ_aᵀ P₁ Λ Φ_a + Φ_bᵀ P₂ Λ⁻¹ Φ_b) φ ≤ 0` for every `φ`. -/
theorem thm1_schur_quad_nonpos {n n_u n_v n_η n_w : ℕ}
    {sys : CoupledHyperbolicODE n n_u n_v n_η n_w} {α β : ℝ}
    {p₁ p₂ : Fin n → ℝ} {P₃ : Matrix (Fin n_η) (Fin n_η) ℝ}
    {P₄ : Matrix (Fin n_v) (Fin n_v) ℝ}
    (hLMI : (-(thm1LMI sys α β p₁ p₂ P₃ P₄)).PosDef)
    (φ : IdxThm1 n n_η n_v n_w → ℝ) :
    φ ⬝ᵥ thm1PsiA sys α β p₁ p₂ P₃ P₄ *ᵥ φ +
      (thm1PhiA sys *ᵥ φ) ⬝ᵥ (Matrix.diagonal p₁ * sys.Λ) *ᵥ (thm1PhiA sys *ᵥ φ) +
      (thm1PhiB sys *ᵥ φ) ⬝ᵥ (Matrix.diagonal p₂ * sys.ΛInv) *ᵥ (thm1PhiB sys *ᵥ φ) ≤ 0 := by
  let y₁ : Fin n → ℝ := thm1PhiA sys *ᵥ φ
  let z : Fin n → ℝ := thm1PhiB sys *ᵥ φ
  let y₂ : Fin n → ℝ := sys.ΛInv *ᵥ z
  let v : IdxThm1 n n_η n_v n_w ⊕ (Fin n ⊕ Fin n) → ℝ := Sum.elim φ (Sum.elim y₁ y₂)
  have hv_nonneg : 0 ≤ v ⬝ᵥ (-(thm1LMI sys α β p₁ p₂ P₃ P₄)) *ᵥ v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact le_of_lt ((Matrix.posDef_iff_dotProduct_mulVec.mp hLMI).2 hv)
  have hneg : v ⬝ᵥ thm1LMI sys α β p₁ p₂ P₃ P₄ *ᵥ v ≤ 0 := by
    rw [Matrix.neg_mulVec, dotProduct_neg] at hv_nonneg
    linarith
  have hq := quadForm_thm1LMIWith sys α β p₁ p₂ P₃ P₄ (thm1PhiB sys) φ y₁ y₂
  have hterm2_a : y₂ ⬝ᵥ Matrix.diagonal p₂ *ᵥ z =
      z ⬝ᵥ (Matrix.diagonal p₂ * sys.ΛInv) *ᵥ z := by
    simp only [y₂, CoupledHyperbolicODE.ΛInv_def, Matrix.diagonal_mul_diagonal,
      dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  have hterm2_b : y₂ ⬝ᵥ (Matrix.diagonal p₂ * sys.Λ) *ᵥ y₂ =
      z ⬝ᵥ (Matrix.diagonal p₂ * sys.ΛInv) *ᵥ z := by
    have hmul : (Matrix.diagonal p₂ * sys.Λ) *ᵥ y₂ = Matrix.diagonal p₂ *ᵥ z := by
      simp only [y₂, Matrix.mulVec_mulVec, Matrix.mul_assoc, CoupledHyperbolicODE.Λ_mul_ΛInv,
        Matrix.mul_one]
    rw [hmul, hterm2_a]
  change v ⬝ᵥ thm1LMIWith sys α β p₁ p₂ P₃ P₄ (thm1PhiB sys) *ᵥ v ≤ 0 at hneg
  rw [hq] at hneg
  change φ ⬝ᵥ thm1PsiA sys α β p₁ p₂ P₃ P₄ *ᵥ φ +
      2 * (y₁ ⬝ᵥ (Matrix.diagonal p₁ * sys.Λ) *ᵥ y₁) -
      (y₁ ⬝ᵥ (Matrix.diagonal p₁ * sys.Λ) *ᵥ y₁) +
      2 * (y₂ ⬝ᵥ Matrix.diagonal p₂ *ᵥ z) -
      (y₂ ⬝ᵥ (Matrix.diagonal p₂ * sys.Λ) *ᵥ y₂) ≤ 0 at hneg
  rw [hterm2_a, hterm2_b] at hneg
  linarith

/-! ### 3. Repaired Theorem 1 (`thm:h1-iss`) -/

private lemma weighted_decay_integral_nonpos {n : ℕ}
    {lam p : Fin n → ℝ} {γ : ℝ}
    (hp : ∀ i, 0 < p i) (hlam : ∀ i, 0 < lam i)
    (hγ : ∀ i, γ ≤ Real.exp (-1) * lam i)
    {u : ℝ → Fin n → ℝ} (hu : ContinuousOn u (Set.Icc 0 1)) :
    γ * (∫ z in (0 : ℝ)..1, Real.exp (-1 * z) * (u z ⬝ᵥ Matrix.diagonal p *ᵥ u z)) -
      1 * (∫ z in (0 : ℝ)..1,
        Real.exp (-1 * z) * (u z ⬝ᵥ (Matrix.diagonal p * Matrix.diagonal lam) *ᵥ u z)) ≤ 0 := by
  have hexp1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hle : ∀ i, γ ≤ lam i := fun i ↦ le_trans (hγ i) (by nlinarith [hlam i, hexp1])
  have hc1 : ContinuousOn (fun z ↦ Real.exp (-1 * z) * (u z ⬝ᵥ Matrix.diagonal p *ᵥ u z))
      (Set.Icc 0 1) := by
    refine ContinuousOn.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn ?_
    simpa [dotProduct, Matrix.mulVec_diagonal] using continuousOn_sum_fin (fun i : Fin n ↦
      ((continuous_apply i).comp_continuousOn hu).mul
        (continuousOn_const.mul ((continuous_apply i).comp_continuousOn hu)))
  have hc2 : ContinuousOn
      (fun z ↦ Real.exp (-1 * z) * (u z ⬝ᵥ (Matrix.diagonal p * Matrix.diagonal lam) *ᵥ u z))
      (Set.Icc 0 1) := by
    refine ContinuousOn.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn ?_
    simpa [Matrix.diagonal_mul_diagonal, dotProduct, Matrix.mulVec_diagonal] using
      continuousOn_sum_fin (fun i : Fin n ↦
        ((continuous_apply i).comp_continuousOn hu).mul
          (continuousOn_const.mul ((continuous_apply i).comp_continuousOn hu)))
  have hi1 : IntervalIntegrable (fun z ↦ Real.exp (-1 * z) * (u z ⬝ᵥ Matrix.diagonal p *ᵥ u z))
      volume 0 1 := (hc1.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun z ↦ Real.exp (-1 * z) * (u z ⬝ᵥ (Matrix.diagonal p * Matrix.diagonal lam) *ᵥ u z))
      volume 0 1 := (hc2.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  rw [one_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    (hi1.const_mul γ) hi2]
  have hnonpos : ∫ z in (0 : ℝ)..1,
      (γ * (Real.exp (-1 * z) * (u z ⬝ᵥ Matrix.diagonal p *ᵥ u z)) -
        Real.exp (-1 * z) * (u z ⬝ᵥ (Matrix.diagonal p * Matrix.diagonal lam) *ᵥ u z)) ≤
      ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
    apply intervalIntegral.integral_mono_on zero_le_one ((hi1.const_mul γ).sub hi2)
      intervalIntegrable_const
    intro z _
    have hsum_le : ∑ i : Fin n, γ * (u z i * (p i * u z i)) ≤
        ∑ i : Fin n, u z i * (p i * lam i * u z i) := by
      apply Finset.sum_le_sum
      intro i _
      have hpsq : 0 ≤ p i * (u z i * u z i) := mul_nonneg (le_of_lt (hp i)) (mul_self_nonneg _)
      have hmul : γ * (p i * (u z i * u z i)) ≤ lam i * (p i * (u z i * u z i)) :=
        mul_le_mul_of_nonneg_right (hle i) hpsq
      linarith
    have hquad : γ * (u z ⬝ᵥ Matrix.diagonal p *ᵥ u z) ≤
        u z ⬝ᵥ (Matrix.diagonal p * Matrix.diagonal lam) *ᵥ u z := by
      simpa [Matrix.diagonal_mul_diagonal, dotProduct, Matrix.mulVec_diagonal,
        Finset.mul_sum] using hsum_le
    nlinarith [Real.exp_pos (-1 * z)]
  simpa using hnonpos

private lemma hasDerivAt_thm1_lyapunov {n n_u n_v n_η n_w : ℕ}
    {sys : CoupledHyperbolicODE n n_u n_v n_η n_w} {α β : ℝ}
    {p₁ p₂ : Fin n → ℝ} {P₃ : Matrix (Fin n_η) (Fin n_η) ℝ}
    {P₄ : Matrix (Fin n_v) (Fin n_v) ℝ}
    (hP₃ : P₃.IsHermitian) (hP₄ : P₄.IsHermitian)
    (tr : ClassicalTrajectory sys) {t : ℝ} (ht : 0 < t) :
    let φ : IdxThm1 n n_η n_v n_w → ℝ :=
      Sum.elim (tr.ξ_z t 1) (Sum.elim (tr.ξ t 1) (Sum.elim (tr.η t) (Sum.elim (tr.v t) (tr.w t))))
    ∃ dV : ℝ,
      HasDerivAt (fun s ↦ quadraticLyapunov 1 1 p₁ p₂ P₃ P₄ (tr.ξ s) (tr.ξ_z s) (tr.v s) (tr.η s))
        dV t ∧
      dV + (2 * α + β) * quadraticLyapunov 1 1 p₁ p₂ P₃ P₄ (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t) -
        β * (tr.w t ⬝ᵥ tr.w t) =
        (φ ⬝ᵥ thm1PsiA sys α β p₁ p₂ P₃ P₄ *ᵥ φ +
          (thm1PhiA sys *ᵥ φ) ⬝ᵥ (Matrix.diagonal p₁ * sys.Λ) *ᵥ (thm1PhiA sys *ᵥ φ) +
          (thm1PhiB sys *ᵥ φ) ⬝ᵥ (Matrix.diagonal p₂ * sys.ΛInv) *ᵥ (thm1PhiB sys *ᵥ φ)) +
        ((2 * α + β) *
          (∫ z in (0 : ℝ)..1, Real.exp (-1 * z) * (tr.ξ t z ⬝ᵥ Matrix.diagonal p₁ *ᵥ tr.ξ t z)) -
          1 * (∫ z in (0 : ℝ)..1,
            Real.exp (-1 * z) * (tr.ξ t z ⬝ᵥ (Matrix.diagonal p₁ * sys.Λ) *ᵥ tr.ξ t z))) +
        ((2 * α + β) *
          (∫ z in (0 : ℝ)..1,
            Real.exp (-1 * z) * (tr.ξ_z t z ⬝ᵥ Matrix.diagonal p₂ *ᵥ tr.ξ_z t z)) -
          1 * (∫ z in (0 : ℝ)..1,
            Real.exp (-1 * z) * (tr.ξ_z t z ⬝ᵥ (Matrix.diagonal p₂ * sys.Λ) *ᵥ tr.ξ_z t z))) := by
  intro φ
  have hsum := (((hasDerivAt_lyapunovV1 1 p₁ tr ht).add (hasDerivAt_lyapunovV2 1 p₂ tr ht)).add
    (hasDerivAt_lyapunovV3 hP₃ tr ht)).add (hasDerivAt_lyapunovV4 hP₄ tr ht)
  refine ⟨_, hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ ↦ by
    simp [quadraticLyapunov_def])), ?_⟩
  have hbc0 : tr.ξ t 0 = thm1PhiA sys *ᵥ φ := by
    rw [tr.bc t (le_of_lt ht), thm1PhiA_mulVec]
    simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    ext i; simp only [Pi.add_apply]; ring
  have hbc_z0 : sys.Λ *ᵥ tr.ξ_z t 0 = thm1PhiB sys *ᵥ φ := by
    rw [bc_time_deriv_expanded tr ht, thm1PhiB_mulVec]
  have hξ0_quad : tr.ξ t 0 ⬝ᵥ (sys.Λ * Matrix.diagonal p₁) *ᵥ tr.ξ t 0 =
      (thm1PhiA sys *ᵥ φ) ⬝ᵥ (Matrix.diagonal p₁ * sys.Λ) *ᵥ (thm1PhiA sys *ᵥ φ) := by
    rw [hbc0, diagonal_mul_Λ_symm]
  have hξz0_quad : tr.ξ_z t 0 ⬝ᵥ (sys.Λ * Matrix.diagonal p₂) *ᵥ tr.ξ_z t 0 =
      (thm1PhiB sys *ᵥ φ) ⬝ᵥ (Matrix.diagonal p₂ * sys.ΛInv) *ᵥ (thm1PhiB sys *ᵥ φ) := by
    have hξz0 : tr.ξ_z t 0 = sys.ΛInv *ᵥ (thm1PhiB sys *ᵥ φ) := by
      rw [← hbc_z0, Matrix.mulVec_mulVec, CoupledHyperbolicODE.ΛInv_mul_Λ, Matrix.one_mulVec]
    rw [hξz0]
    simp only [CoupledHyperbolicODE.Λ_def, CoupledHyperbolicODE.ΛInv_def,
      Matrix.diagonal_mul_diagonal, dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    have hne : sys.lam i ≠ 0 := ne_of_gt (sys.lam_pos i)
    field_simp [hne]
  have hV3_eq : 2 * (tr.η t ⬝ᵥ P₃ *ᵥ (sys.R *ᵥ tr.η t +
        sys.S *ᵥ (tr.ξ t 1 + sys.D_v *ᵥ tr.v t))) =
      2 * (tr.η t ⬝ᵥ (P₃ * sys.R) *ᵥ tr.η t) +
      2 * (tr.η t ⬝ᵥ (P₃ * sys.S) *ᵥ tr.ξ t 1) +
      2 * (tr.η t ⬝ᵥ (P₃ * sys.S * sys.D_v) *ᵥ tr.v t) := by
    simp only [Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]; ring
  have hV4_eq : 2 * (tr.v t ⬝ᵥ P₄ *ᵥ (sys.M *ᵥ tr.v t + sys.B_w *ᵥ tr.w t)) =
      2 * (tr.v t ⬝ᵥ (P₄ * sys.M) *ᵥ tr.v t) +
      2 * (tr.v t ⬝ᵥ (P₄ * sys.B_w) *ᵥ tr.w t) := by
    simp only [Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_mulVec]; ring
  have hPsi := quadForm_thm1PsiA sys α β p₁ p₂ P₃ P₄ (tr.ξ_z t 1) (tr.ξ t 1) (tr.η t)
    (tr.v t) (tr.w t)
  rw [quadraticLyapunov_def, lyapunovV1_def, lyapunovV2_def, lyapunovV3_def, lyapunovV4_def,
    hξ0_quad, hξz0_quad, hV3_eq, hV4_eq]
  dsimp only [φ] at hPsi ⊢
  rw [hPsi]; ring

/-- Lyapunov dissipation inequality (13) from the repaired Theorem 1 LMI (`eqn:thm1-LMI-1`,
`eqn:thm1-LMI-2`). -/
theorem thm1_dissipation {n n_u n_v n_η n_w : ℕ}
    {sys : CoupledHyperbolicODE n n_u n_v n_η n_w} {α β : ℝ}
    {p₁ p₂ : Fin n → ℝ} {P₃ : Matrix (Fin n_η) (Fin n_η) ℝ}
    {P₄ : Matrix (Fin n_v) (Fin n_v) ℝ}
    (hγ : ∀ i, 2 * α + β ≤ Real.exp (-1) * sys.lam i)
    (hp₁ : ∀ i, 0 < p₁ i) (hp₂ : ∀ i, 0 < p₂ i)
    (hP₃ : P₃.PosDef) (hP₄ : P₄.PosDef)
    (hLMI : (-(thm1LMI sys α β p₁ p₂ P₃ P₄)).PosDef)
    (tr : ClassicalTrajectory sys) {t : ℝ} (ht : 0 < t) :
    ∃ dV : ℝ,
      HasDerivAt (fun s ↦ quadraticLyapunov 1 1 p₁ p₂ P₃ P₄ (tr.ξ s) (tr.ξ_z s) (tr.v s) (tr.η s))
        dV t ∧
      dV + (2 * α + β) *
        quadraticLyapunov 1 1 p₁ p₂ P₃ P₄ (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t) ≤
        β * (tr.w t ⬝ᵥ tr.w t) := by
  rcases hasDerivAt_thm1_lyapunov (α := α) (β := β) hP₃.isHermitian hP₄.isHermitian tr ht with
    ⟨dV, hdV, heq⟩
  refine ⟨dV, hdV, ?_⟩
  have hschur := thm1_schur_quad_nonpos hLMI
    (Sum.elim (tr.ξ_z t 1) (Sum.elim (tr.ξ t 1) (Sum.elim (tr.η t) (Sum.elim (tr.v t) (tr.w t)))))
  have hint1 := weighted_decay_integral_nonpos hp₁ sys.lam_pos hγ (tr.ξ_cont_z (le_of_lt ht))
  have hint2 := weighted_decay_integral_nonpos hp₂ sys.lam_pos hγ (tr.ξ_z_cont_z (le_of_lt ht))
  simp only [CoupledHyperbolicODE.Λ_def] at heq hschur
  linarith

/-- Theorem 1 (`thm:h1-iss`, repaired): if `2 α + β ≤ e⁻¹ λ_i` and the repaired block LMI
`thm1LMI sys α β p₁ p₂ P₃ P₄ < 0` holds for positive-definite `diag(p₁), diag(p₂), P₃, P₄`, then
the coupled PDE/ODE system is exponentially `H₁`-ISS with respect to `𝒲`, and the Lyapunov sublevel
set `ℛ = {V ≤ 1}` (with `μ₁ = μ₂ = 1`) is forward invariant and attracting for all `w ∈ 𝒲`. -/
theorem thm1_h1_iss {n n_u n_v n_η n_w : ℕ}
    {sys : CoupledHyperbolicODE n n_u n_v n_η n_w} {α β : ℝ}
    {p₁ p₂ : Fin n → ℝ} {P₃ : Matrix (Fin n_η) (Fin n_η) ℝ}
    {P₄ : Matrix (Fin n_v) (Fin n_v) ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hγ : ∀ i, 2 * α + β ≤ Real.exp (-1) * sys.lam i)
    (hp₁ : ∀ i, 0 < p₁ i) (hp₂ : ∀ i, 0 < p₂ i)
    (hP₃ : P₃.PosDef) (hP₄ : P₄.PosDef)
    (hLMI : (-(thm1LMI sys α β p₁ p₂ P₃ P₄)).PosDef) :
    let V : ℝ → (ℝ → Fin n → ℝ) → (ℝ → Fin n → ℝ) → (Fin n_v → ℝ) → (Fin n_η → ℝ) → ℝ :=
      fun _ ξ ξ_z v η ↦ quadraticLyapunov 1 1 p₁ p₂ P₃ P₄ ξ ξ_z v η
    IsExpISS sys ∧
      ∀ tr : ClassicalTrajectory sys, tr.w ∈ admissibleDisturbance →
        (((tr.ξ 0, tr.ξ_z 0, tr.v 0, tr.η 0) ∈ lyapunovSublevel V 0 1 →
          ∀ t ≥ 0, (tr.ξ t, tr.ξ_z t, tr.v t, tr.η t) ∈ lyapunovSublevel V t 1) ∧
        (∃ T ≥ 0, ∀ t ≥ T, (tr.ξ t, tr.ξ_z t, tr.v t, tr.η t) ∈ lyapunovSublevel V t 1)) := by
  intro V
  rcases quadraticLyapunov_bounds (sys := sys) one_pos one_pos hp₁ hp₂ hP₃ hP₄ with
    ⟨ε₁, hε₁, ε₂, hε₂, hbounds⟩
  have hcont : ∀ tr : ClassicalTrajectory sys, tr.w ∈ admissibleDisturbance →
      ContinuousOn (fun t ↦ V t (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t)) (Set.Ici 0) :=
    fun tr _ ↦ continuousOn_quadraticLyapunov 1 1 p₁ p₂ P₃ P₄ tr
  have hderiv : ∀ tr : ClassicalTrajectory sys, tr.w ∈ admissibleDisturbance →
      ∀ t > 0, ∃ dV,
        HasDerivAt (fun s ↦ V s (tr.ξ s) (tr.ξ_z s) (tr.v s) (tr.η s)) dV t ∧
        dV + (2 * α + β) * V t (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t) ≤
          β * (tr.w t ⬝ᵥ tr.w t) :=
    fun tr _ t ht ↦ thm1_dissipation hγ hp₁ hp₂ hP₃ hP₄ hLMI tr ht
  refine ⟨iss_of_lyapunov V hε₁ hε₂ hα hβ
    (fun tr _ t ht ↦ (hbounds tr t ht).1)
    (fun tr _ t ht ↦ (hbounds tr t ht).2)
    hcont hderiv, ?_⟩
  intro tr hw
  exact ⟨fun h0 ↦ lyapunov_sublevel_invariant hα hβ le_rfl hw (hcont tr hw) (hderiv tr hw) h0,
    lyapunov_sublevel_attracting hα hβ hw (hcont tr hw) (hderiv tr hw)⟩

/-! ### 4. Counterexample to Literal Theorem 1 (`lines 339–340`) -/

private lemma isHurwitz_smul_one {k : ℕ} {c : ℝ} (hc : c < 0) :
    Matrix.IsHurwitzStable (c • (1 : Matrix (Fin k) (Fin k) ℝ)) := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro μ v hv hmul
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  have hrow := congrFun hmul i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, apply_ite (algebraMap ℝ ℂ), map_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.smul_apply] at hrow
  have hμ : μ = (c : ℂ) := mul_right_cancel₀ hi (by simpa [mul_comm] using hrow.symm)
  rw [hμ, Complex.ofReal_re]
  exact hc

private lemma eq_zero_of_mul_sq_nonpos {c x : ℝ} (hc : 0 < c) (h : c * x ^ 2 ≤ 0) : x = 0 := by
  have hx : x ^ 2 ≤ 0 := by nlinarith
  exact sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg x))

private lemma eq_zero_pair_of_nonpos {c₁ c₂ u v : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : c₁ * u ^ 2 + c₂ * v ^ 2 ≤ 0) : u = 0 ∧ v = 0 :=
  ⟨eq_zero_of_mul_sq_nonpos hc₁ (by linarith [mul_nonneg (le_of_lt hc₂) (sq_nonneg v)]),
   eq_zero_of_mul_sq_nonpos hc₂ (by linarith [mul_nonneg (le_of_lt hc₁) (sq_nonneg u)])⟩

private lemma one_third_lt_exp_neg_one : (1 / 3 : ℝ) < Real.exp (-1) := by
  have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [Real.exp_neg, one_div]
  exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr hexp_lt

private noncomputable def ceBump0 (u : ℝ) : ℝ :=
  (1 / 2) * (max u 0) ^ 3 * Real.exp (-u)

private noncomputable def ceBump1 (u : ℝ) : ℝ :=
  ((3 / 2) * (max u 0) ^ 2 - (1 / 2) * (max u 0) ^ 3) * Real.exp (-u)

private noncomputable def ceBump2 (u : ℝ) : ℝ :=
  (3 * max u 0 - 3 * (max u 0) ^ 2 + (1 / 2) * (max u 0) ^ 3) * Real.exp (-u)

private lemma continuous_ceBump0 : Continuous ceBump0 := by unfold ceBump0; fun_prop

private lemma continuous_ceBump1 : Continuous ceBump1 := by unfold ceBump1; fun_prop

private lemma continuous_ceBump2 : Continuous ceBump2 := by unfold ceBump2; fun_prop

private lemma hasDerivAt_ceBump0 (u : ℝ) : HasDerivAt ceBump0 (ceBump1 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : ceBump0 =ᶠ[nhds u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hu] with x hx
      simp [ceBump0, max_eq_right (le_of_lt hx)]
    rw [show ceBump1 u = 0 by simp [ceBump1, max_eq_right (le_of_lt hu)]]
    exact (hasDerivAt_const u 0).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero, show ceBump0 0 = 0 by simp [ceBump0],
      show ceBump1 0 = 0 by simp [ceBump1]]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ (1 / 2) * t ^ 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t _
      simp only [zero_add, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases htp : 0 < t
      · have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hpos : 0 ≤ ceBump0 t := by unfold ceBump0; positivity
        rw [abs_of_pos htp, abs_of_nonneg hpos, ceBump0, max_eq_left (le_of_lt htp)]
        have hcalc : t⁻¹ * ((1 / 2) * t ^ 3 * Real.exp (-t)) =
            (1 / 2) * t ^ 2 * Real.exp (-t) := by field_simp [ne_of_gt htp]
        rw [hcalc]
        nlinarith [sq_nonneg t]
      · have hz : ceBump0 t = 0 := by simp [ceBump0, max_eq_right (not_lt.mp htp)]
        rw [hz, abs_zero, mul_zero]
        positivity
    · have hc : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) := by fun_prop
      have htend : Filter.Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) (nhds 0) (nhds 0) := by
        simpa using hc.tendsto 0
      exact htend.mono_left nhdsWithin_le_nhds
  · have hev : ceBump0 =ᶠ[nhds u] fun x ↦ (1 / 2) * x ^ 3 * Real.exp (-x) := by
      filter_upwards [Ioi_mem_nhds hu] with x hx
      simp [ceBump0, max_eq_left (le_of_lt hx)]
    have hp : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 3) ((3 / 2) * u ^ 2) u := by
      convert (hasDerivAt_pow 3 u).const_mul (1 / 2 : ℝ) using 1; ring
    have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2) * x ^ 3 * Real.exp (-x)) (ceBump1 u) u := by
      convert hp.mul he using 1
      simp only [ceBump1, max_eq_left (le_of_lt hu)]; ring
    exact hd.congr_of_eventuallyEq hev

private lemma hasDerivAt_ceBump1 (u : ℝ) : HasDerivAt ceBump1 (ceBump2 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : ceBump1 =ᶠ[nhds u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hu] with x hx
      simp [ceBump1, max_eq_right (le_of_lt hx)]
    rw [show ceBump2 u = 0 by simp [ceBump2, max_eq_right (le_of_lt hu)]]
    exact (hasDerivAt_const u 0).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero, show ceBump1 0 = 0 by simp [ceBump1],
      show ceBump2 0 = 0 by simp [ceBump2]]
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ 2 * |t|) ?_ ?_
    · filter_upwards [inter_mem_nhdsWithin _ (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1))] with t ht
      simp only [zero_add, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases htp : 0 < t
      · have ht1 : t < 1 := ht.2.2
        have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
        rw [abs_of_pos htp, ceBump1, max_eq_left (le_of_lt htp)]
        have hnonneg : 0 ≤ ((3 / 2) * t ^ 2 - (1 / 2) * t ^ 3) * Real.exp (-t) :=
          mul_nonneg (by nlinarith) (le_of_lt hexp_pos)
        rw [abs_of_nonneg hnonneg]
        have hcalc : t⁻¹ * (((3 / 2) * t ^ 2 - (1 / 2) * t ^ 3) * Real.exp (-t)) =
            ((3 / 2) * t - (1 / 2) * t ^ 2) * Real.exp (-t) := by field_simp [ne_of_gt htp]
        rw [hcalc]
        nlinarith [sq_nonneg t]
      · simp [ceBump1, max_eq_right (not_lt.mp htp)]
    · have hc : Continuous (fun t : ℝ ↦ (2 : ℝ) * |t|) := by fun_prop
      have htend : Filter.Tendsto (fun t : ℝ ↦ (2 : ℝ) * |t|) (nhds 0) (nhds 0) := by
        simpa using hc.tendsto 0
      exact htend.mono_left nhdsWithin_le_nhds
  · have hev : ceBump1 =ᶠ[nhds u] fun x ↦ ((3 / 2) * x ^ 2 - (1 / 2) * x ^ 3) * Real.exp (-x) := by
      filter_upwards [Ioi_mem_nhds hu] with x hx
      simp [ceBump1, max_eq_left (le_of_lt hx)]
    have hp : HasDerivAt (fun x : ℝ ↦ (3 / 2 : ℝ) * x ^ 2 - (1 / 2 : ℝ) * x ^ 3)
        (3 * u - (3 / 2) * u ^ 2) u := by
      convert ((hasDerivAt_pow 2 u).const_mul (3 / 2 : ℝ)).sub
        ((hasDerivAt_pow 3 u).const_mul (1 / 2 : ℝ)) using 1; ring
    have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    have hd : HasDerivAt (fun x : ℝ ↦ ((3 / 2) * x ^ 2 - (1 / 2) * x ^ 3) * Real.exp (-x))
        (ceBump2 u) u := by
      convert hp.mul he using 1
      simp only [ceBump2, max_eq_left (le_of_lt hu)]; ring
    exact hd.congr_of_eventuallyEq hev

private noncomputable def ceSys : CoupledHyperbolicODE 1 1 1 1 1 where
  lam := fun _ ↦ 4
  lam_pos := fun _ ↦ by norm_num
  H := Matrix.of (fun _ _ ↦ (-1 / 4 : ℝ))
  B_u := 1
  B_v := 1
  M := (-1 : ℝ) • 1
  B_w := 1
  D_v := Matrix.of (fun _ _ ↦ (2 : ℝ))
  K_1 := 0
  K_2 := Matrix.of (fun _ _ ↦ (1 / 4 : ℝ))
  R := (-1 : ℝ) • 1
  S := 0

private noncomputable def ceTraj : ClassicalTrajectory ceSys where
  ξ := fun t z _ ↦ (3 / 2) * ceBump0 (t - z / 4 - 1)
  ξ_z := fun t z _ ↦ -(3 / 8) * ceBump1 (t - z / 4 - 1)
  ξ_zz := fun t z _ ↦ (3 / 32) * ceBump2 (t - z / 4 - 1)
  v := fun t _ ↦ ceBump0 (t - 1)
  η := fun _ _ ↦ 0
  w := fun t _ ↦ (3 / 2) * (max (t - 1) 0) ^ 2 * Real.exp (-(t - 1))
  ξ_cont := (continuous_pi (fun _ ↦ continuous_const.mul
    (continuous_ceBump0.comp (by fun_prop)))).continuousOn
  ξ_z_cont := (continuous_pi (fun _ ↦ continuous_const.mul
    (continuous_ceBump1.comp (by fun_prop)))).continuousOn
  ξ_zz_cont := (continuous_pi (fun _ ↦ continuous_const.mul
    (continuous_ceBump2.comp (by fun_prop)))).continuousOn
  v_cont := (continuous_pi (fun _ ↦ continuous_ceBump0.comp (by fun_prop))).continuousOn
  η_cont := continuousOn_const
  hasDerivAt_ξ_z := by
    intro t _ z _
    rw [hasDerivAt_pi]; intro _
    have hlin : HasDerivAt (fun s : ℝ ↦ t - s / 4 - 1) (-1 / 4) z := by
      have h := ((hasDerivAt_const z t).sub ((hasDerivAt_id z).div_const 4)).sub_const 1
      rw [show (0 : ℝ) - 1 / 4 = -1 / 4 by ring] at h
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ ↦ rfl))
    have hc : HasDerivAt (fun s : ℝ ↦ (3 / 2) * ceBump0 (t - s / 4 - 1))
        ((3 / 2) * (ceBump1 (t - z / 4 - 1) * (-1 / 4))) z :=
      ((hasDerivAt_ceBump0 (t - z / 4 - 1)).comp z hlin).const_mul (3 / 2 : ℝ)
    convert hc using 1; ring
  hasDerivAt_ξ_zz := by
    intro t _ z _
    rw [hasDerivAt_pi]; intro _
    have hlin : HasDerivAt (fun s : ℝ ↦ t - s / 4 - 1) (-1 / 4) z := by
      have h := ((hasDerivAt_const z t).sub ((hasDerivAt_id z).div_const 4)).sub_const 1
      rw [show (0 : ℝ) - 1 / 4 = -1 / 4 by ring] at h
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ ↦ rfl))
    have hc : HasDerivAt (fun s : ℝ ↦ -(3 / 8) * ceBump1 (t - s / 4 - 1))
        (-(3 / 8) * (ceBump2 (t - z / 4 - 1) * (-1 / 4))) z :=
      ((hasDerivAt_ceBump1 (t - z / 4 - 1)).comp z hlin).const_mul (-(3 / 8 : ℝ))
    convert hc using 1; ring
  pde := by
    intro t _ z _
    rw [hasDerivAt_pi]; intro i
    have hlin : HasDerivAt (fun s : ℝ ↦ s - z / 4 - 1) 1 t :=
      ((hasDerivAt_id t).sub_const (z / 4)).sub_const 1
    have hc : HasDerivAt (fun s : ℝ ↦ (3 / 2) * ceBump0 (s - z / 4 - 1))
        ((3 / 2) * (ceBump1 (t - z / 4 - 1) * 1)) t :=
      ((hasDerivAt_ceBump0 (t - z / 4 - 1)).comp t hlin).const_mul (3 / 2 : ℝ)
    convert hc using 1
    simp only [Pi.neg_apply, CoupledHyperbolicODE.Λ_mulVec, ceSys]; ring
  pde_z := by
    intro t _ z _
    rw [hasDerivAt_pi]; intro i
    have hlin : HasDerivAt (fun s : ℝ ↦ s - z / 4 - 1) 1 t :=
      ((hasDerivAt_id t).sub_const (z / 4)).sub_const 1
    have hc : HasDerivAt (fun s : ℝ ↦ -(3 / 8) * ceBump1 (s - z / 4 - 1))
        (-(3 / 8) * (ceBump2 (t - z / 4 - 1) * 1)) t :=
      ((hasDerivAt_ceBump1 (t - z / 4 - 1)).comp t hlin).const_mul (-(3 / 8 : ℝ))
    convert hc using 1
    simp only [Pi.neg_apply, CoupledHyperbolicODE.Λ_mulVec, ceSys]; ring
  bc := by
    intro t _
    ext i; fin_cases i
    simp [ceSys, Matrix.mulVec, dotProduct]; ring
  ode_v := by
    intro t _
    rw [hasDerivAt_pi]; intro i; fin_cases i
    have hlin : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := by simpa using (hasDerivAt_id t).sub_const 1
    have hc : HasDerivAt (fun s : ℝ ↦ ceBump0 (s - 1)) (ceBump1 (t - 1) * 1) t :=
      ((hasDerivAt_ceBump0 (t - 1)).comp t hlin).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (fun _ ↦ rfl))
    convert hc using 1
    simp [ceSys, ceBump0, ceBump1, Matrix.mulVec, dotProduct]; ring
  ode_η := by
    intro t _
    rw [hasDerivAt_pi]; intro i; fin_cases i
    simpa [ceSys, Matrix.mulVec, dotProduct] using hasDerivAt_const t (0 : ℝ)

private lemma ceTraj_w_admissible : ceTraj.w ∈ admissibleDisturbance := by
  rw [mem_admissibleDisturbance_iff]
  have hw_pt : ∀ t : ℝ, 0 ≤ ceTraj.w t 0 ∧ ceTraj.w t 0 ≤ 1 := by
    intro t
    refine ⟨by simp only [ceTraj]; positivity, ?_⟩
    simp only [ceTraj]
    by_cases ht : t ≤ 1
    · simp [max_eq_right (sub_nonpos.mpr ht)]
    · have hu : 0 ≤ t - 1 := by linarith
      rw [max_eq_left hu]
      set u := t - 1
      have h1 : u / 2 ≤ Real.exp (u / 2 - 1) := by linarith [Real.add_one_le_exp (u / 2 - 1)]
      have hsq : (u / 2) ^ 2 ≤ Real.exp (u - 2) := calc
        (u / 2) ^ 2 ≤ Real.exp (u / 2 - 1) ^ 2 := by nlinarith [Real.exp_pos (u / 2 - 1)]
        _ = Real.exp (u - 2) := by rw [sq, ← Real.exp_add]; congr 1; ring
      have hexp2 : (6 : ℝ) ≤ Real.exp 2 := by
        have he := Real.exp_one_gt_d9
        rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
        nlinarith
      have hprod : (3 / 2) * u ^ 2 * Real.exp (-u) ≤ 6 * Real.exp (-2) := by
        have hmul := mul_le_mul_of_nonneg_right hsq (le_of_lt (Real.exp_pos (-u)))
        rw [show Real.exp (u - 2) * Real.exp (-u) = Real.exp (-2) by
          rw [← Real.exp_add]; congr 1; ring] at hmul
        linarith
      have h6 : 6 * Real.exp (-2) ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_right hexp2 (le_of_lt (Real.exp_pos (-2)))
        rw [show Real.exp 2 * Real.exp (-2) = 1 by rw [← Real.exp_add]; simp] at hmul
        linarith
      linarith
  constructor
  · have hf_cont : Continuous (fun t ↦ (WithLp.toLp 2 (ceTraj.w t) : EuclideanSpace ℝ (Fin 1))) :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
        (continuous_pi (fun _ ↦ by simp only [ceTraj]; fun_prop))
    rw [MeasureTheory.memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable]
    have hdom : IntegrableOn (fun t : ℝ ↦ (24 ^ 2 * Real.exp 1) * Real.exp (-1 * t))
        (Set.Ici 0) volume :=
      ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) (-1)).mono_set
        (fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx)).const_mul _
    refine hdom.mono' (hf_cont.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t _
    have hnorm : ‖(WithLp.toLp 2 (ceTraj.w t) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
        (ceTraj.w t 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hnorm]
    by_cases ht : t ≤ 1
    · rw [show ceTraj.w t 0 = 0 by simp [ceTraj, max_eq_right (sub_nonpos.mpr ht)],
        zero_pow (by norm_num)]
      positivity
    · have hu : 0 ≤ t - 1 := by linarith
      have hw_eq : ceTraj.w t 0 = (3 / 2) * (t - 1) ^ 2 * Real.exp (-(t - 1)) := by
        simp [ceTraj, max_eq_left hu]
      set u := t - 1
      have h1 : u / 4 ≤ Real.exp (u / 4) := by linarith [Real.add_one_le_exp (u / 4)]
      have hsq : (u / 4) ^ 2 ≤ Real.exp (u / 2) := calc
        (u / 4) ^ 2 ≤ Real.exp (u / 4) ^ 2 := by nlinarith [Real.exp_pos (u / 4)]
        _ = Real.exp (u / 2) := by rw [sq, ← Real.exp_add]; congr 1; ring
      have hw_le : ceTraj.w t 0 ≤ 24 * Real.exp (-u / 2) := by
        rw [hw_eq]
        have hmul := mul_le_mul_of_nonneg_right hsq (le_of_lt (Real.exp_pos (-u)))
        rw [show Real.exp (u / 2) * Real.exp (-u) = Real.exp (-u / 2) by
          rw [← Real.exp_add]; congr 1; ring] at hmul
        linarith
      have hw_sq : (ceTraj.w t 0) ^ 2 ≤ (24 * Real.exp (-u / 2)) ^ 2 := by
        nlinarith [(hw_pt t).1, Real.exp_pos (-u / 2)]
      have hrewrite : (24 * Real.exp (-u / 2)) ^ 2 =
          (24 ^ 2 * Real.exp 1) * Real.exp (-1 * t) := by
        rw [mul_pow, sq (Real.exp (-u / 2)), ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2; dsimp [u]; ring
      linarith
  · intro t _
    have hpt := hw_pt t
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    nlinarith

private lemma weighted_tail_zero_integral_le {f : ℝ → ℝ} {a M : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hcont : ContinuousOn f (Set.Icc 0 1))
    (hbound : ∀ z ∈ Set.Icc 0 a, f z ^ 2 ≤ M)
    (hzero : ∀ z ∈ Set.Icc a 1, f z = 0) :
    ∫ z in (0 : ℝ)..1, Real.exp (-1 * z) * f z ^ 2 ≤ a * M := by
  have hfc : ContinuousOn (fun z : ℝ ↦ Real.exp (-1 * z) * f z ^ 2) (Set.Icc 0 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul (hcont.pow 2)
  have hi_0a : IntervalIntegrable (fun z : ℝ ↦ Real.exp (-1 * z) * f z ^ 2) volume 0 a :=
    (hfc.mono (by
      rw [Set.uIcc_of_le ha0]
      exact fun _ hz ↦ ⟨hz.1, le_trans hz.2 ha1⟩)).intervalIntegrable
  have hi_a1 : IntervalIntegrable (fun z : ℝ ↦ Real.exp (-1 * z) * f z ^ 2) volume a 1 :=
    (hfc.mono (by
      rw [Set.uIcc_of_le ha1]
      exact fun _ hz ↦ ⟨le_trans ha0 hz.1, hz.2⟩)).intervalIntegrable
  have hzero_a1 : ∫ z in a..1, Real.exp (-1 * z) * f z ^ 2 = 0 := by
    have hcongr : Set.EqOn (fun z : ℝ ↦ Real.exp (-1 * z) * f z ^ 2) (fun _ ↦ 0)
        (Set.uIcc a 1) := by
      intro z hz; rw [Set.uIcc_of_le ha1] at hz; simp [hzero z hz]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hle_0a : ∫ z in (0 : ℝ)..a, Real.exp (-1 * z) * f z ^ 2 ≤ a * M := by
    have hmono := intervalIntegral.integral_mono_on ha0 hi_0a intervalIntegrable_const
      (fun z hz ↦ by
        rcases hz with ⟨hz0, _⟩
        have hexp : Real.exp (-1 * z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hbz := hbound z ⟨hz0, ‹_›⟩
        nlinarith [sq_nonneg (f z), Real.exp_pos (-1 * z)])
    simpa using hmono
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_0a hi_a1, hzero_a1, add_zero]
  exact hle_0a

private lemma ce_lmi_lit_posDef :
    (-(thm1LMILiteral ceSys (1 / 100) (1 / 10) (fun _ ↦ 1 / 10000) (fun _ ↦ 7 / 20)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) ((21 / 160 : ℝ) • 1))).PosDef := by
  let α : ℝ := 1 / 100; let β : ℝ := 1 / 10
  let p₁ : Fin 1 → ℝ := fun _ ↦ 1 / 10000; let p₂ : Fin 1 → ℝ := fun _ ↦ 7 / 20
  let P₃ : Matrix (Fin 1) (Fin 1) ℝ := 1; let P₄ : Matrix (Fin 1) (Fin 1) ℝ := (21 / 160 : ℝ) • 1
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_thm1LMIWith ceSys α β p₁ p₂ P₃ P₄ (thm1PhiBLiteral ceSys)).neg, ?_⟩
  intro v hv
  let φ := v ∘ Sum.inl; let y := v ∘ Sum.inr
  let x₁ := φ ∘ Sum.inl; let x₂ := (φ ∘ Sum.inr) ∘ Sum.inl
  let x₃ := ((φ ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl
  let x₄ := (((φ ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl
  let x₅ := (((φ ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr
  let y₁ := y ∘ Sum.inl; let y₂ := y ∘ Sum.inr
  have hv_eq : v = Sum.elim (Sum.elim x₁ (Sum.elim x₂ (Sum.elim x₃ (Sum.elim x₄ x₅))))
      (Sum.elim y₁ y₂) := by
    ext k; rcases k with (i | (i | (i | (i | i)))) | (i | i) <;> rfl
  have hneg_eq : star v ⬝ᵥ (-(thm1LMILiteral ceSys α β p₁ p₂ P₃ P₄)) *ᵥ v =
      (7 / 5 * Real.exp (-1)) * (x₁ 0) ^ 2 +
      (1 / 2500 * Real.exp (-1)) * (x₂ 0) ^ 2 +
      (47 / 25) * (x₃ 0) ^ 2 +
      (1959 / 40000) * (x₄ 0) ^ 2 +
      (1 / 80) * (x₅ 0) ^ 2 +
      (1 / 2500) * (y₁ 0 - (3 / 2) * x₄ 0) ^ 2 +
      (7 / 5) * (y₂ 0 - (3 / 8) * x₄ 0 + (1 / 4) * x₅ 0) ^ 2 := by
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, hv_eq]
    change -(Sum.elim (Sum.elim x₁ (Sum.elim x₂ (Sum.elim x₃ (Sum.elim x₄ x₅))))
      (Sum.elim y₁ y₂) ⬝ᵥ
      thm1LMIWith ceSys α β p₁ p₂ P₃ P₄ (thm1PhiBLiteral ceSys) *ᵥ
      Sum.elim (Sum.elim x₁ (Sum.elim x₂ (Sum.elim x₃ (Sum.elim x₄ x₅))))
      (Sum.elim y₁ y₂)) = _
    rw [quadForm_thm1LMIWith, quadForm_thm1PsiA, thm1PhiA_mulVec, thm1PhiBLiteral_mulVec]
    simp only [ceSys, α, β, p₁, p₂, P₃, P₄, CoupledHyperbolicODE.Λ_def,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.diagonal_apply_eq, Matrix.of_apply, Matrix.one_apply_eq,
      Matrix.zero_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply,
      Pi.add_apply, smul_eq_mul]
    ring
  rw [hneg_eq]
  set e := Real.exp (-1); have he : 0 < e := Real.exp_pos _
  have ht1 : 0 ≤ (7 / 5 * e) * (x₁ 0) ^ 2 + (1 / 2500 * e) * (x₂ 0) ^ 2 := by positivity
  have ht2 : 0 ≤ (47 / 25 : ℝ) * (x₃ 0) ^ 2 + (1959 / 40000) * (x₄ 0) ^ 2 := by positivity
  have ht3 : 0 ≤ (1 / 80 : ℝ) * (x₅ 0) ^ 2 := by positivity
  have ht4 : 0 ≤ (1 / 2500 : ℝ) * (y₁ 0 - (3 / 2) * x₄ 0) ^ 2 +
      (7 / 5) * (y₂ 0 - (3 / 8) * x₄ 0 + (1 / 4) * x₅ 0) ^ 2 := by positivity
  by_contra hle; push Not at hle
  have ⟨hx1, hx2⟩ := eq_zero_pair_of_nonpos (by positivity) (by positivity)
    (by linarith only [hle, ht2, ht3, ht4] :
      (7 / 5 * e) * (x₁ 0) ^ 2 + (1 / 2500 * e) * (x₂ 0) ^ 2 ≤ 0)
  have ⟨hx3, hx4⟩ := eq_zero_pair_of_nonpos (by norm_num) (by norm_num)
    (by linarith only [hle, ht1, ht3, ht4] :
      (47 / 25) * (x₃ 0) ^ 2 + (1959 / 40000) * (x₄ 0) ^ 2 ≤ 0)
  have hx5 := eq_zero_of_mul_sq_nonpos (by norm_num)
    (by linarith only [hle, ht1, ht2, ht4] : (1 / 80 : ℝ) * (x₅ 0) ^ 2 ≤ 0)
  have ⟨hy1', hy2'⟩ := eq_zero_pair_of_nonpos (by norm_num) (by norm_num)
    (by linarith only [hle, ht1, ht2, ht3] :
      (1 / 2500) * (y₁ 0 - (3 / 2) * x₄ 0) ^ 2 +
      (7 / 5) * (y₂ 0 - (3 / 8) * x₄ 0 + (1 / 4) * x₅ 0) ^ 2 ≤ 0)
  have hy1 : y₁ 0 = 0 := by linarith only [hy1', hx4]
  have hy2 : y₂ 0 = 0 := by linarith only [hy2', hx4, hx5]
  apply hv; rw [hv_eq]; ext k
  rcases k with (i | (i | (i | (i | i)))) | (i | i) <;> fin_cases i <;>
    simp [hx1, hx2, hx3, hx4, hx5, hy1, hy2]

private lemma integral_diag_fin1 (c : ℝ) (u : ℝ → Fin 1 → ℝ) :
    ∫ z in (0 : ℝ)..1, Real.exp (-1 * z) * (u z ⬝ᵥ Matrix.diagonal (fun _ ↦ c) *ᵥ u z) =
      c * ∫ z in (0 : ℝ)..1, Real.exp (-1 * z) * (u z 0) ^ 2 := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun _ _ ↦ by
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]; ring)

private lemma ce_int1_le :
    ∫ z in (0 : ℝ)..1, Real.exp (-1 * z) * (ceTraj.ξ (101 / 100) z 0) ^ 2 ≤
      4 * (1 / 100 : ℝ) ^ 7 := by
  have h := weighted_tail_zero_integral_le (f := fun z ↦ ceTraj.ξ (101 / 100) z 0)
    (a := 4 * (1 / 100)) (M := (1 / 100 : ℝ) ^ 6) (by norm_num) (by norm_num)
    ((continuous_apply 0).comp_continuousOn (ceTraj.ξ_cont_z (by norm_num)))
    (fun z hz ↦ by
      rcases hz with ⟨hz0, hz1⟩
      have hu_le : (101 / 100 : ℝ) - z / 4 - 1 ≤ 1 / 100 := by linarith
      have hu_nonneg : 0 ≤ (101 / 100 : ℝ) - z / 4 - 1 := by linarith
      have hbu : 0 ≤ ceBump0 ((101 / 100 : ℝ) - z / 4 - 1) ∧
          ceBump0 ((101 / 100 : ℝ) - z / 4 - 1) ≤ (1 / 2) * (1 / 100 : ℝ) ^ 3 := by
        unfold ceBump0; rw [max_eq_left hu_nonneg]
        have hexp_u : Real.exp (-((101 / 100 : ℝ) - z / 4 - 1)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        have hpow : ((101 / 100 : ℝ) - z / 4 - 1) ^ 3 ≤ (1 / 100 : ℝ) ^ 3 :=
          pow_le_pow_left₀ hu_nonneg hu_le 3
        refine ⟨by positivity, ?_⟩
        nlinarith [Real.exp_pos (-((101 / 100 : ℝ) - z / 4 - 1))]
      simp only [ceTraj]
      nlinarith [hbu.1, hbu.2])
    (fun z hz ↦ by
      rcases hz with ⟨hz0, _⟩
      have hle : (101 / 100 : ℝ) - z / 4 - 1 ≤ 0 := by linarith
      simp [ceTraj, ceBump0, max_eq_right hle])
  linarith

private lemma ce_int2_le :
    ∫ z in (0 : ℝ)..1, Real.exp (-1 * z) * (ceTraj.ξ_z (101 / 100) z 0) ^ 2 ≤
      (4 / 3) * (1 / 100 : ℝ) ^ 5 := by
  have h := weighted_tail_zero_integral_le (f := fun z ↦ ceTraj.ξ_z (101 / 100) z 0)
    (a := 4 * (1 / 100)) (M := (1 / 3) * (1 / 100 : ℝ) ^ 4) (by norm_num) (by norm_num)
    ((continuous_apply 0).comp_continuousOn (ceTraj.ξ_z_cont_z (by norm_num)))
    (fun z hz ↦ by
      rcases hz with ⟨hz0, hz1⟩
      set u : ℝ := (101 / 100 : ℝ) - z / 4 - 1
      have hu_le : u ≤ 1 / 100 := by dsimp [u]; linarith
      have hu_nonneg : 0 ≤ u := by dsimp [u]; linarith
      have hbu : 0 ≤ ceBump1 u ∧ ceBump1 u ≤ (3 / 2) * (1 / 100 : ℝ) ^ 2 := by
        unfold ceBump1; rw [max_eq_left hu_nonneg]
        have hexp_u : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hpoly_nonneg : 0 ≤ (3 / 2) * u ^ 2 - (1 / 2) * u ^ 3 := by
          have : u ^ 3 = u ^ 2 * u := by ring
          nlinarith [sq_nonneg u]
        have hpow2 : u ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hu_nonneg hu_le 2
        have hpow3 : 0 ≤ u ^ 3 := pow_nonneg hu_nonneg 3
        refine ⟨mul_nonneg hpoly_nonneg (le_of_lt (Real.exp_pos (-u))), ?_⟩
        nlinarith [Real.exp_pos (-u)]
      simp only [ceTraj]
      nlinarith [hbu.1, hbu.2])
    (fun z hz ↦ by
      rcases hz with ⟨hz0, _⟩
      have hle : (101 / 100 : ℝ) - z / 4 - 1 ≤ 0 := by linarith
      simp [ceTraj, ceBump1, max_eq_right hle])
  linarith

/-- Counterexample to the literal printed Theorem 1 (`lines 339–340`): for a 1D coupled system
with Hurwitz `M = -1`, `2 α + β ≤ e⁻¹ λ`, positive-definite Lyapunov weights, and strictly feasible
literal LMI `thm1LMILiteral < 0`, there exists a classical `C²` trajectory with `w ∈ 𝒲` whose
Lyapunov functional strictly violates the dissipation inequality (13) at `t = 101 / 100`. -/
theorem thm1_literal_lmi_counterexample :
    ∃ (sys : CoupledHyperbolicODE 1 1 1 1 1) (α β : ℝ)
      (p₁ p₂ : Fin 1 → ℝ) (P₃ : Matrix (Fin 1) (Fin 1) ℝ)
      (P₄ : Matrix (Fin 1) (Fin 1) ℝ) (tr : ClassicalTrajectory sys)
      (t dV : ℝ),
      Matrix.IsHurwitzStable sys.M ∧
      0 < α ∧ 0 < β ∧
      (∀ i, 2 * α + β ≤ Real.exp (-1) * sys.lam i) ∧
      (∀ i, 0 < p₁ i) ∧ (∀ i, 0 < p₂ i) ∧ P₃.PosDef ∧ P₄.PosDef ∧
      (-(thm1LMILiteral sys α β p₁ p₂ P₃ P₄)).PosDef ∧
      tr.w ∈ admissibleDisturbance ∧
      0 < t ∧
      HasDerivAt
        (fun s ↦ quadraticLyapunov 1 1 p₁ p₂ P₃ P₄ (tr.ξ s) (tr.ξ_z s) (tr.v s) (tr.η s))
        dV t ∧
      β * (tr.w t ⬝ᵥ tr.w t) <
        dV + (2 * α + β) *
          quadraticLyapunov 1 1 p₁ p₂ P₃ P₄ (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t) := by
  let α : ℝ := 1 / 100; let β : ℝ := 1 / 10
  let p₁ : Fin 1 → ℝ := fun _ ↦ 1 / 10000; let p₂ : Fin 1 → ℝ := fun _ ↦ 7 / 20
  let P₃ : Matrix (Fin 1) (Fin 1) ℝ := 1; let P₄ : Matrix (Fin 1) (Fin 1) ℝ := (21 / 160 : ℝ) • 1
  have hP₃ : P₃.PosDef := Matrix.PosDef.one
  have hP₄ : P₄.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 21 / 160)
  have hγ : ∀ i, 2 * α + β ≤ Real.exp (-1) * ceSys.lam i := by
    intro _; simp only [α, β, ceSys]; linarith [one_third_lt_exp_neg_one]
  let t : ℝ := 101 / 100; have ht : 0 < t := by norm_num [t]
  rcases hasDerivAt_thm1_lyapunov (α := α) (β := β) (p₁ := p₁) (p₂ := p₂)
      hP₃.isHermitian hP₄.isHermitian ceTraj ht with ⟨dV, hdV, heq⟩
  refine ⟨ceSys, α, β, p₁, p₂, P₃, P₄, ceTraj, t, dV,
    isHurwitz_smul_one (by norm_num), by norm_num [α], by norm_num [β], hγ,
    fun _ ↦ by norm_num [p₁], fun _ ↦ by norm_num [p₂], hP₃, hP₄, ce_lmi_lit_posDef,
    ceTraj_w_admissible, ht, hdV, ?_⟩
  let ε : ℝ := 1 / 100; have ht_sub : t - 1 = ε := by norm_num [t, ε]
  have hξ1_zero : ceTraj.ξ t 1 0 = 0 := by simp [ceTraj, ceBump0, t]; norm_num
  have hξz1_zero : ceTraj.ξ_z t 1 0 = 0 := by simp [ceTraj, ceBump1, t]; norm_num
  have hv_val : ceTraj.v t 0 = (1 / 2) * ε ^ 3 * Real.exp (-ε) := by
    simp only [ceTraj, ceBump0]; rw [ht_sub, max_eq_left (by norm_num [ε] : (0 : ℝ) ≤ ε)]
  have hw_val : ceTraj.w t 0 = (3 / 2) * ε ^ 2 * Real.exp (-ε) := by
    simp only [ceTraj]; rw [ht_sub, max_eq_left (by norm_num [ε] : (0 : ℝ) ≤ ε)]
  have hexp_sq : (9 / 10 : ℝ) ≤ Real.exp (-ε) ^ 2 := by
    have hlow : (99 / 100 : ℝ) ≤ Real.exp (-ε) := by
      have := Real.add_one_le_exp (-ε); norm_num [ε] at this ⊢; linarith
    nlinarith only [hlow]
  let φ := Sum.elim (ceTraj.ξ_z t 1) (Sum.elim (ceTraj.ξ t 1)
    (Sum.elim (ceTraj.η t) (Sum.elim (ceTraj.v t) (ceTraj.w t))))
  have hquad_pos :
      (18 / 100) * ε ^ 4 ≤
        φ ⬝ᵥ thm1PsiA ceSys α β p₁ p₂ P₃ P₄ *ᵥ φ +
        (thm1PhiA ceSys *ᵥ φ) ⬝ᵥ (Matrix.diagonal p₁ * ceSys.Λ) *ᵥ (thm1PhiA ceSys *ᵥ φ) +
        (thm1PhiB ceSys *ᵥ φ) ⬝ᵥ (Matrix.diagonal p₂ * ceSys.ΛInv) *ᵥ (thm1PhiB ceSys *ᵥ φ) := by
    dsimp only [φ]
    rw [quadForm_thm1PsiA, thm1PhiA_mulVec, thm1PhiB_mulVec]
    have hη_zero : ceTraj.η t 0 = 0 := rfl
    simp only [ceSys, α, β, p₁, p₂, P₃, P₄, CoupledHyperbolicODE.Λ_def,
      CoupledHyperbolicODE.ΛInv_def, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.diagonal_apply_eq,
      Matrix.of_apply, Matrix.one_apply_eq, Matrix.zero_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.neg_apply, Pi.add_apply, smul_eq_mul,
      hξ1_zero, hξz1_zero, hη_zero, hv_val, hw_val]
    suffices h : (18 / 100) * ε ^ 4 ≤
        ((279 / 1280) - (63 / 640) * ε - (1959 / 160000) * ε ^ 2) * ε ^ 4 * Real.exp (-ε) ^ 2 by
      exact le_trans h (le_of_eq (by ring))
    norm_num [ε] at hexp_sq ⊢; nlinarith only [hexp_sq]
  have hI1_bound :
      -((1 / 1000 : ℝ) * ε ^ 4) ≤
        (2 * α + β) * (∫ z in (0 : ℝ)..1,
          Real.exp (-1 * z) * (ceTraj.ξ t z ⬝ᵥ Matrix.diagonal p₁ *ᵥ ceTraj.ξ t z)) -
        1 * (∫ z in (0 : ℝ)..1, Real.exp (-1 * z) *
          (ceTraj.ξ t z ⬝ᵥ (Matrix.diagonal p₁ * ceSys.Λ) *ᵥ ceTraj.ξ t z)) := by
    have h1 := ce_int1_le
    have hmul : Matrix.diagonal p₁ * ceSys.Λ = Matrix.diagonal (fun _ ↦ (4 / 10000 : ℝ)) := by
      rw [CoupledHyperbolicODE.Λ_def, Matrix.diagonal_mul_diagonal]
      congr 1; ext _; norm_num [p₁, ceSys]
    rw [hmul, integral_diag_fin1 (1 / 10000), integral_diag_fin1 (4 / 10000)]
    norm_num [α, β, ε, t] at h1 ⊢; linarith
  have hI2_bound :
      -((3 / 100 : ℝ) * ε ^ 4) ≤
        (2 * α + β) * (∫ z in (0 : ℝ)..1,
          Real.exp (-1 * z) * (ceTraj.ξ_z t z ⬝ᵥ Matrix.diagonal p₂ *ᵥ ceTraj.ξ_z t z)) -
        1 * (∫ z in (0 : ℝ)..1, Real.exp (-1 * z) *
          (ceTraj.ξ_z t z ⬝ᵥ (Matrix.diagonal p₂ * ceSys.Λ) *ᵥ ceTraj.ξ_z t z)) := by
    have h2 := ce_int2_le
    have hmul : Matrix.diagonal p₂ * ceSys.Λ = Matrix.diagonal (fun _ ↦ (7 / 5 : ℝ)) := by
      rw [CoupledHyperbolicODE.Λ_def, Matrix.diagonal_mul_diagonal]
      congr 1; ext _; norm_num [p₂, ceSys]
    rw [hmul, integral_diag_fin1 (7 / 20), integral_diag_fin1 (7 / 5)]
    norm_num [α, β, ε, t] at h2 ⊢; linarith
  rw [← sub_pos, heq]
  have hcomb := add_le_add (add_le_add hquad_pos hI1_bound) hI2_bound
  have hpos : (0 : ℝ) < (18 / 100) * ε ^ 4 + -((1 / 1000 : ℝ) * ε ^ 4) +
      -((3 / 100 : ℝ) * ε ^ 4) := by norm_num [ε]
  exact lt_of_lt_of_le hpos hcomb

/-! ### 5. Non-Vacuity Witness on a Genuine 2D Coupled System -/

private noncomputable def nonvacH2D : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j ↦
    if i = 0 ∧ j = 1 then (1 / 4 : ℝ)
    else if i = 1 ∧ j = 0 then (-1 / 4 : ℝ)
    else 0)

private noncomputable def nonvacSys2D : CoupledHyperbolicODE 2 2 2 2 2 where
  lam := fun i ↦ if i = 0 then 4 else 5
  lam_pos := fun i ↦ by fin_cases i <;> norm_num
  H := nonvacH2D
  B_u := 1
  B_v := (1 / 10 : ℝ) • 1
  M := (-4 : ℝ) • 1
  B_w := 1
  D_v := (1 / 10 : ℝ) • 1
  K_1 := 0
  K_2 := -nonvacH2D
  R := (-2 : ℝ) • 1
  S := 0

private lemma nonvac2D_lmi_posDef :
    (-(thm1LMI nonvacSys2D (1 / 10) 1 (fun _ ↦ 1) (fun _ ↦ 1)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 1)).PosDef := by
  let α : ℝ := 1 / 10; let β : ℝ := 1
  let p₁ : Fin 2 → ℝ := fun _ ↦ 1; let p₂ : Fin 2 → ℝ := fun _ ↦ 1
  let P₃ : Matrix (Fin 2) (Fin 2) ℝ := 1; let P₄ : Matrix (Fin 2) (Fin 2) ℝ := 1
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_thm1LMIWith nonvacSys2D α β p₁ p₂ P₃ P₄ (thm1PhiB nonvacSys2D)).neg, ?_⟩
  intro v hv
  let φ := v ∘ Sum.inl; let y := v ∘ Sum.inr
  let x₁ := φ ∘ Sum.inl; let x₂ := (φ ∘ Sum.inr) ∘ Sum.inl
  let x₃ := ((φ ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl
  let x₄ := (((φ ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inl
  let x₅ := (((φ ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr) ∘ Sum.inr
  let y₁ := y ∘ Sum.inl; let y₂ := y ∘ Sum.inr
  have hv_eq : v = Sum.elim (Sum.elim x₁ (Sum.elim x₂ (Sum.elim x₃ (Sum.elim x₄ x₅))))
      (Sum.elim y₁ y₂) := by
    ext k; rcases k with (i | (i | (i | (i | i)))) | (i | i) <;> rfl
  let a0 : ℝ := (1 / 10) * x₄ 0 - (1 / 40) * x₄ 1
  let a1 : ℝ := (1 / 40) * x₄ 0 + (1 / 10) * x₄ 1
  let b0 : ℝ := (1 / 10) * (4 * x₄ 0 - x₅ 0) - (1 / 40) * (4 * x₄ 1 - x₅ 1)
  let b1 : ℝ := (1 / 40) * (4 * x₄ 0 - x₅ 0) + (1 / 10) * (4 * x₄ 1 - x₅ 1)
  have hneg_eq : star v ⬝ᵥ (-(thm1LMI nonvacSys2D α β p₁ p₂ P₃ P₄)) *ᵥ v =
      (4 * Real.exp (-1)) * (x₁ 0) ^ 2 + (5 * Real.exp (-1)) * (x₁ 1) ^ 2 +
      (4 * Real.exp (-1)) * (x₂ 0) ^ 2 + (5 * Real.exp (-1)) * (x₂ 1) ^ 2 +
      (14 / 5) * (x₃ 0) ^ 2 + (14 / 5) * (x₃ 1) ^ 2 +
      4 * (y₁ 0 - a0) ^ 2 + 5 * (y₁ 1 - a1) ^ 2 +
      4 * (y₂ 0 - b0 / 4) ^ 2 + 5 * (y₂ 1 - b1 / 5) ^ 2 +
      ((34 / 5) * ((x₄ 0) ^ 2 + (x₄ 1) ^ 2) - 2 * (x₄ 0 * x₅ 0 + x₄ 1 * x₅ 1) +
        ((x₅ 0) ^ 2 + (x₅ 1) ^ 2) -
        (4 * a0 ^ 2 + 5 * a1 ^ 2) - (b0 ^ 2 / 4 + b1 ^ 2 / 5)) := by
    rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, hv_eq]
    change -(Sum.elim (Sum.elim x₁ (Sum.elim x₂ (Sum.elim x₃ (Sum.elim x₄ x₅))))
      (Sum.elim y₁ y₂) ⬝ᵥ
      thm1LMIWith nonvacSys2D α β p₁ p₂ P₃ P₄ (thm1PhiB nonvacSys2D) *ᵥ
      Sum.elim (Sum.elim x₁ (Sum.elim x₂ (Sum.elim x₃ (Sum.elim x₄ x₅))))
      (Sum.elim y₁ y₂)) = _
    rw [quadForm_thm1LMIWith, quadForm_thm1PsiA, thm1PhiA_mulVec, thm1PhiB_mulVec]
    simp only [nonvacSys2D, nonvacH2D, α, β, p₁, p₂, P₃, P₄, a0, a1, b0, b1,
      CoupledHyperbolicODE.Λ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.one_apply,
      Matrix.zero_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply,
      Pi.add_apply, smul_eq_mul]
    norm_num; ring
  rw [hneg_eq]
  have ha_norm : a0 ^ 2 + a1 ^ 2 = (17 / 1600) * ((x₄ 0) ^ 2 + (x₄ 1) ^ 2) := by
    dsimp only [a0, a1]; ring
  have hb_norm : b0 ^ 2 + b1 ^ 2 =
      (17 / 1600) * ((4 * x₄ 0 - x₅ 0) ^ 2 + (4 * x₄ 1 - x₅ 1) ^ 2) := by
    dsimp only [b0, b1]; ring
  have hrem_lb : 2 * (x₄ 0) ^ 2 + 2 * (x₄ 1) ^ 2 +
      (13 / 20) * (x₅ 0) ^ 2 + (13 / 20) * (x₅ 1) ^ 2 ≤
      (34 / 5) * ((x₄ 0) ^ 2 + (x₄ 1) ^ 2) - 2 * (x₄ 0 * x₅ 0 + x₄ 1 * x₅ 1) +
      ((x₅ 0) ^ 2 + (x₅ 1) ^ 2) -
      (4 * a0 ^ 2 + 5 * a1 ^ 2) - (b0 ^ 2 / 4 + b1 ^ 2 / 5) := by
    have ha_le : 4 * a0 ^ 2 + 5 * a1 ^ 2 ≤ (17 / 320) * ((x₄ 0) ^ 2 + (x₄ 1) ^ 2) := by
      linarith only [ha_norm, sq_nonneg a0]
    have h40 : (4 * x₄ 0 - x₅ 0) ^ 2 ≤ 32 * (x₄ 0) ^ 2 + 2 * (x₅ 0) ^ 2 := by
      nlinarith only [sq_nonneg (4 * x₄ 0 + x₅ 0)]
    have h41 : (4 * x₄ 1 - x₅ 1) ^ 2 ≤ 32 * (x₄ 1) ^ 2 + 2 * (x₅ 1) ^ 2 := by
      nlinarith only [sq_nonneg (4 * x₄ 1 + x₅ 1)]
    have hb_le : b0 ^ 2 / 4 + b1 ^ 2 / 5 ≤
        (17 / 200) * ((x₄ 0) ^ 2 + (x₄ 1) ^ 2) + (17 / 3200) * ((x₅ 0) ^ 2 + (x₅ 1) ^ 2) := by
      linarith only [hb_norm, h40, h41, sq_nonneg b1]
    have hc0 : 2 * (x₄ 0 * x₅ 0) ≤ 4 * (x₄ 0) ^ 2 + (1 / 4) * (x₅ 0) ^ 2 := by
      nlinarith only [sq_nonneg (2 * x₄ 0 - x₅ 0 / 2)]
    have hc1 : 2 * (x₄ 1 * x₅ 1) ≤ 4 * (x₄ 1) ^ 2 + (1 / 4) * (x₅ 1) ^ 2 := by
      nlinarith only [sq_nonneg (2 * x₄ 1 - x₅ 1 / 2)]
    linarith only [ha_le, hb_le, hc0, hc1, sq_nonneg (x₄ 0), sq_nonneg (x₄ 1),
      sq_nonneg (x₅ 0), sq_nonneg (x₅ 1)]
  set e := Real.exp (-1)
  have he : 0 < e := Real.exp_pos _
  have hs1 : 0 ≤ (4 * e) * (x₁ 0) ^ 2 + (5 * e) * (x₁ 1) ^ 2 := by positivity
  have hs2 : 0 ≤ (4 * e) * (x₂ 0) ^ 2 + (5 * e) * (x₂ 1) ^ 2 := by positivity
  have hs3 : 0 ≤ (14 / 5 : ℝ) * (x₃ 0) ^ 2 + (14 / 5) * (x₃ 1) ^ 2 := by positivity
  have hs4 : 0 ≤ (4 : ℝ) * (y₁ 0 - a0) ^ 2 + 5 * (y₁ 1 - a1) ^ 2 := by positivity
  have hs5 : 0 ≤ (4 : ℝ) * (y₂ 0 - b0 / 4) ^ 2 + 5 * (y₂ 1 - b1 / 5) ^ 2 := by positivity
  have hs6 : 0 ≤ (2 : ℝ) * (x₄ 0) ^ 2 + 2 * (x₄ 1) ^ 2 := by positivity
  have hs7 : 0 ≤ (13 / 20 : ℝ) * (x₅ 0) ^ 2 + (13 / 20) * (x₅ 1) ^ 2 := by positivity
  by_contra hle; push Not at hle
  have hsum : ((4 * e) * (x₁ 0) ^ 2 + (5 * e) * (x₁ 1) ^ 2) +
      ((4 * e) * (x₂ 0) ^ 2 + (5 * e) * (x₂ 1) ^ 2) +
      ((14 / 5) * (x₃ 0) ^ 2 + (14 / 5) * (x₃ 1) ^ 2) +
      (4 * (y₁ 0 - a0) ^ 2 + 5 * (y₁ 1 - a1) ^ 2) +
      (4 * (y₂ 0 - b0 / 4) ^ 2 + 5 * (y₂ 1 - b1 / 5) ^ 2) +
      (2 * (x₄ 0) ^ 2 + 2 * (x₄ 1) ^ 2) +
      ((13 / 20) * (x₅ 0) ^ 2 + (13 / 20) * (x₅ 1) ^ 2) ≤ 0 := by linarith only [hle, hrem_lb]
  have ⟨hx10, hx11⟩ := eq_zero_pair_of_nonpos (by positivity) (by positivity)
    (by linarith only [hsum, hs2, hs3, hs4, hs5, hs6, hs7] :
      (4 * e) * (x₁ 0) ^ 2 + (5 * e) * (x₁ 1) ^ 2 ≤ 0)
  have ⟨hx20, hx21⟩ := eq_zero_pair_of_nonpos (by positivity) (by positivity)
    (by linarith only [hsum, hs1, hs3, hs4, hs5, hs6, hs7] :
      (4 * e) * (x₂ 0) ^ 2 + (5 * e) * (x₂ 1) ^ 2 ≤ 0)
  have ⟨hx30, hx31⟩ := eq_zero_pair_of_nonpos (by norm_num) (by norm_num)
    (by linarith only [hsum, hs1, hs2, hs4, hs5, hs6, hs7] :
      (14 / 5) * (x₃ 0) ^ 2 + (14 / 5) * (x₃ 1) ^ 2 ≤ 0)
  have ⟨hy10', hy11'⟩ := eq_zero_pair_of_nonpos (by norm_num) (by norm_num)
    (by linarith only [hsum, hs1, hs2, hs3, hs5, hs6, hs7] :
      4 * (y₁ 0 - a0) ^ 2 + 5 * (y₁ 1 - a1) ^ 2 ≤ 0)
  have ⟨hy20', hy21'⟩ := eq_zero_pair_of_nonpos (by norm_num) (by norm_num)
    (by linarith only [hsum, hs1, hs2, hs3, hs4, hs6, hs7] :
      4 * (y₂ 0 - b0 / 4) ^ 2 + 5 * (y₂ 1 - b1 / 5) ^ 2 ≤ 0)
  have ⟨hx40, hx41⟩ := eq_zero_pair_of_nonpos (by norm_num) (by norm_num)
    (by linarith only [hsum, hs1, hs2, hs3, hs4, hs5, hs7] :
      2 * (x₄ 0) ^ 2 + 2 * (x₄ 1) ^ 2 ≤ 0)
  have ⟨hx50, hx51⟩ := eq_zero_pair_of_nonpos (by norm_num) (by norm_num)
    (by linarith only [hsum, hs1, hs2, hs3, hs4, hs5, hs6] :
      (13 / 20) * (x₅ 0) ^ 2 + (13 / 20) * (x₅ 1) ^ 2 ≤ 0)
  have hy10 : y₁ 0 = 0 := by dsimp only [a0] at hy10'; linarith only [hy10', hx40, hx41]
  have hy11 : y₁ 1 = 0 := by dsimp only [a1] at hy11'; linarith only [hy11', hx40, hx41]
  have hy20 : y₂ 0 = 0 := by dsimp only [b0] at hy20'; linarith only [hy20', hx40, hx41, hx50, hx51]
  have hy21 : y₂ 1 = 0 := by dsimp only [b1] at hy21'; linarith only [hy21', hx40, hx41, hx50, hx51]
  apply hv; rw [hv_eq]; ext k
  rcases k with (i | (i | (i | (i | i)))) | (i | i) <;> fin_cases i <;>
    simp [hx10, hx11, hx20, hx21, hx30, hx31, hx40, hx41, hx50, hx51, hy10, hy11, hy20, hy21]

/-- Non-vacuity witness on a genuine 2D coupled hyperbolic PDE / ODE system with distinct transport
speeds `λ = (4, 5)`, skew-symmetric off-diagonal reflection coupling `H ≠ 0`, nonzero `D_v ≠ 0`,
and Hurwitz disturbance filter `M = -4 I₂`: all hypotheses of `thm1_h1_iss` hold jointly, yielding
`IsExpISS`. -/
theorem thm1_nonvacuous_2d :
    ∃ (sys : CoupledHyperbolicODE 2 2 2 2 2) (α β : ℝ)
      (p₁ p₂ : Fin 2 → ℝ) (P₃ : Matrix (Fin 2) (Fin 2) ℝ)
      (P₄ : Matrix (Fin 2) (Fin 2) ℝ),
      sys.lam 0 ≠ sys.lam 1 ∧
      sys.H 0 1 ≠ 0 ∧
      sys.D_v ≠ 0 ∧
      Matrix.IsHurwitzStable sys.M ∧
      0 < α ∧ 0 < β ∧
      (∀ i, 2 * α + β ≤ Real.exp (-1) * sys.lam i) ∧
      (∀ i, 0 < p₁ i) ∧ (∀ i, 0 < p₂ i) ∧ P₃.PosDef ∧ P₄.PosDef ∧
      (-(thm1LMI sys α β p₁ p₂ P₃ P₄)).PosDef ∧
      IsExpISS sys := by
  have hγ : ∀ i, 2 * (1 / 10 : ℝ) + 1 ≤ Real.exp (-1) * nonvacSys2D.lam i := by
    intro i; fin_cases i <;> simp only [nonvacSys2D] <;> norm_num <;>
      linarith [one_third_lt_exp_neg_one]
  have hiss : IsExpISS nonvacSys2D :=
    (thm1_h1_iss (by norm_num) (by norm_num) hγ (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      Matrix.PosDef.one Matrix.PosDef.one nonvac2D_lmi_posDef).1
  have hDv_ne : nonvacSys2D.D_v ≠ 0 := by
    intro h0; have h00 := congrFun (congrFun h0 0) 0; simp [nonvacSys2D] at h00
  refine ⟨nonvacSys2D, 1 / 10, 1, fun _ ↦ 1, fun _ ↦ 1, 1, 1,
    by norm_num [nonvacSys2D], by norm_num [nonvacSys2D, nonvacH2D], hDv_ne,
    isHurwitz_smul_one (by norm_num), by norm_num, by norm_num, hγ,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, Matrix.PosDef.one, Matrix.PosDef.one,
    nonvac2D_lmi_posDef, hiss⟩

end Papers.arxiv_2607_22881
