module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingkai Zhang, Xing-Long Lyu, Tiexiang Li,
   Wen-Wei Lin, "An Efficient Parity-Blocked Method for Band-Structure Computation of 3D
   Anisotropic Phononic Crystals", arXiv:2606.03599v1, https://arxiv.org/abs/2606.03599. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianPencil
public import Papers.arxiv_2606_03599.BlochDefs
public import Papers.arxiv_2606_03599.DiscreteOperatorDefs
public import Papers.arxiv_2606_03599.OperatorDefs

/-!
# Parity Operators, Subspaces, Mode Selectors, and Eigenpair Predicates

Core parity operators `Γ₁₂, Γ₁₃`, lifted velocity and stress parity operators
`Γ_a^{(v)}, Γ_a^{(e)}`, orthogonal projectors `P_σ`, parity invariant subspaces `𝒱_σ`, nodewise
locality `IsNodewiseLocal`, generalized eigenpair predicate `IsGeneralizedEigenpair`, unified
Fourier mode selector `BlockMode`, and FCC IBZ high-symmetry point tags `FCCHighSymmetryPoint`.

## Main declarations

- `Papers.arxiv_2606_03599.ParityLabel`, `Papers.arxiv_2606_03599.ParityPair`,
  `Papers.arxiv_2606_03599.paritySign12`, `Papers.arxiv_2606_03599.paritySign13`,
  `Papers.arxiv_2606_03599.parityOp12`, `Papers.arxiv_2606_03599.parityOp13`,
  `Papers.arxiv_2606_03599.velParityOp12`, `Papers.arxiv_2606_03599.velParityOp13`,
  `Papers.arxiv_2606_03599.stressParityOp12`, `Papers.arxiv_2606_03599.stressParityOp13`,
  `Papers.arxiv_2606_03599.parityProjector`, `Papers.arxiv_2606_03599.paritySubspace`,
  `Papers.arxiv_2606_03599.IsNodewiseLocal`,
  `Papers.arxiv_2606_03599.IsGeneralizedEigenpair`,
  `Papers.arxiv_2606_03599.BlockMode`, `Papers.arxiv_2606_03599.FCCHighSymmetryPoint`.

## Source correspondence

- `main.tex` (`arXiv:2606.03599v1`), Sections 4, 5.3, and 7.1
  (`\label{eq:Gamma12_13_sign_main}`–`\label{eq:V_sigma_main}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_03599

open Matrix Complex
open scoped Kronecker

/-! ### Parity Operators, Projectors, Subspaces, and Generalized Eigenpairs -/

section ParityOperators

/-- Binary sign label representing elements of `{+1, -1}`. -/
inductive ParityLabel : Type
  | pos : ParityLabel
  | neg : ParityLabel
  deriving DecidableEq, Repr

/-- Finite enumeration of the two parity labels `.pos` and `.neg`. -/
instance : Fintype ParityLabel where
  elems := {.pos, .neg}
  complete x := by cases x <;> simp

/-- Interpretation of a `ParityLabel` as `±1 : ℂ`. -/
def ParityLabel.toSign : ParityLabel → ℂ
  | .pos => 1
  | .neg => -1

/-- Sign value of `ParityLabel.pos` is `1`. -/
@[simp] lemma ParityLabel.toSign_pos : ParityLabel.pos.toSign = 1 := by rfl
/-- Sign value of `ParityLabel.neg` is `-1`. -/
@[simp] lemma ParityLabel.toSign_neg : ParityLabel.neg.toSign = -1 := by rfl

/-- Pair of parity signs `σ = (σ₁₂, σ₁₃) ∈ {+1, -1}²`. -/
abbrev ParityPair : Type := ParityLabel × ParityLabel

/-- First spatial parity multiplier `g₁₂(i, j, k) = (-1)^{i + j}`. -/
def paritySign12 {n₁ n₂ n₃ : ℕ} (x : Grid3D n₁ n₂ n₃) : ℂ :=
  (-1 : ℂ) ^ ((x.2.2 : ℕ) + (x.2.1 : ℕ))

/-- Definitional unfolding of `paritySign12`. -/
lemma paritySign12_def {n₁ n₂ n₃ : ℕ} (x : Grid3D n₁ n₂ n₃) :
    paritySign12 x = (-1 : ℂ) ^ ((x.2.2 : ℕ) + (x.2.1 : ℕ)) := by rfl

/-- Second spatial parity multiplier `g₁₃(i, j, k) = (-1)^{i + k}`. -/
def paritySign13 {n₁ n₂ n₃ : ℕ} (x : Grid3D n₁ n₂ n₃) : ℂ :=
  (-1 : ℂ) ^ ((x.2.2 : ℕ) + (x.1 : ℕ))

/-- Definitional unfolding of `paritySign13`. -/
lemma paritySign13_def {n₁ n₂ n₃ : ℕ} (x : Grid3D n₁ n₂ n₃) :
    paritySign13 x = (-1 : ℂ) ^ ((x.2.2 : ℕ) + (x.1 : ℕ)) := by rfl

/-- Scalar diagonal parity operator `Γ₁₂` on `ℂ^n`. -/
def parityOp12 (n₁ n₂ n₃ : ℕ) :
    Matrix (Grid3D n₁ n₂ n₃) (Grid3D n₁ n₂ n₃) ℂ :=
  Matrix.diagonal paritySign12

/-- Definitional unfolding of `parityOp12`. -/
lemma parityOp12_def (n₁ n₂ n₃ : ℕ) :
    parityOp12 n₁ n₂ n₃ = Matrix.diagonal paritySign12 := by rfl

/-- Entrywise evaluation of `parityOp12`. -/
@[simp] lemma parityOp12_apply (n₁ n₂ n₃ : ℕ) (x y : Grid3D n₁ n₂ n₃) :
    parityOp12 n₁ n₂ n₃ x y = if x = y then paritySign12 x else 0 := by
  rw [parityOp12_def, Matrix.diagonal_apply]

/-- Scalar diagonal parity operator `Γ₁₃` on `ℂ^n`. -/
def parityOp13 (n₁ n₂ n₃ : ℕ) :
    Matrix (Grid3D n₁ n₂ n₃) (Grid3D n₁ n₂ n₃) ℂ :=
  Matrix.diagonal paritySign13

/-- Definitional unfolding of `parityOp13`. -/
lemma parityOp13_def (n₁ n₂ n₃ : ℕ) :
    parityOp13 n₁ n₂ n₃ = Matrix.diagonal paritySign13 := by rfl

/-- Entrywise evaluation of `parityOp13`. -/
@[simp] lemma parityOp13_apply (n₁ n₂ n₃ : ℕ) (x y : Grid3D n₁ n₂ n₃) :
    parityOp13 n₁ n₂ n₃ x y = if x = y then paritySign13 x else 0 := by
  rw [parityOp13_def, Matrix.diagonal_apply]

/-- Lifted velocity parity operator `Γ₁₂^{(v)} = I₃ ⊗ Γ₁₂`. -/
def velParityOp12 (n₁ n₂ n₃ : ℕ) :
    Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ :=
  (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ parityOp12 n₁ n₂ n₃

/-- Definitional unfolding of `velParityOp12`. -/
lemma velParityOp12_def (n₁ n₂ n₃ : ℕ) :
    velParityOp12 n₁ n₂ n₃ =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ parityOp12 n₁ n₂ n₃ := by rfl

/-- Lifted velocity parity operator `Γ₁₃^{(v)} = I₃ ⊗ Γ₁₃`. -/
def velParityOp13 (n₁ n₂ n₃ : ℕ) :
    Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ :=
  (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ parityOp13 n₁ n₂ n₃

/-- Definitional unfolding of `velParityOp13`. -/
lemma velParityOp13_def (n₁ n₂ n₃ : ℕ) :
    velParityOp13 n₁ n₂ n₃ =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ parityOp13 n₁ n₂ n₃ := by rfl

/-- Lifted Voigt stress/strain parity operator `Γ₁₂^{(e)} = I₆ ⊗ Γ₁₂`. -/
def stressParityOp12 (n₁ n₂ n₃ : ℕ) :
    Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ :=
  (1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ parityOp12 n₁ n₂ n₃

/-- Definitional unfolding of `stressParityOp12`. -/
lemma stressParityOp12_def (n₁ n₂ n₃ : ℕ) :
    stressParityOp12 n₁ n₂ n₃ =
      (1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ parityOp12 n₁ n₂ n₃ := by rfl

/-- Lifted Voigt stress/strain parity operator `Γ₁₃^{(e)} = I₆ ⊗ Γ₁₃`. -/
def stressParityOp13 (n₁ n₂ n₃ : ℕ) :
    Matrix (StressIdx n₁ n₂ n₃) (StressIdx n₁ n₂ n₃) ℂ :=
  (1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ parityOp13 n₁ n₂ n₃

/-- Definitional unfolding of `stressParityOp13`. -/
lemma stressParityOp13_def (n₁ n₂ n₃ : ℕ) :
    stressParityOp13 n₁ n₂ n₃ =
      (1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ parityOp13 n₁ n₂ n₃ := by rfl

/-- Orthogonal projector `P_σ = (1/4) (I + σ₁₂ Γ₁₂^{(v)}) (I + σ₁₃ Γ₁₃^{(v)})` onto `𝒱_σ`. -/
noncomputable def parityProjector (n₁ n₂ n₃ : ℕ) (σ : ParityPair) :
    Matrix (VelIdx n₁ n₂ n₃) (VelIdx n₁ n₂ n₃) ℂ :=
  (1 / 4 : ℂ) •
    ((1 + σ.1.toSign • velParityOp12 n₁ n₂ n₃) *
      (1 + σ.2.toSign • velParityOp13 n₁ n₂ n₃))

/-- Definitional unfolding of `parityProjector`. -/
lemma parityProjector_def (n₁ n₂ n₃ : ℕ) (σ : ParityPair) :
    parityProjector n₁ n₂ n₃ σ = (1 / 4 : ℂ) •
      ((1 + σ.1.toSign • velParityOp12 n₁ n₂ n₃) *
        (1 + σ.2.toSign • velParityOp13 n₁ n₂ n₃)) := by rfl

/-- Parity invariant subspace `𝒱_{σ₁₂, σ₁₃}` of `ℂ^{3n}` consisting of common
eigenvectors of `(Γ₁₂^{(v)}, Γ₁₃^{(v)})` with eigenvalues `(σ₁₂, σ₁₃)`. -/
def paritySubspace (n₁ n₂ n₃ : ℕ) (σ : ParityPair) :
    Submodule ℂ (VelIdx n₁ n₂ n₃ → ℂ) where
  carrier := { v |
    velParityOp12 n₁ n₂ n₃ *ᵥ v = σ.1.toSign • v ∧
    velParityOp13 n₁ n₂ n₃ *ᵥ v = σ.2.toSign • v }
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.mulVec_add, hu.1, hv.1, smul_add]
    · rw [Matrix.mulVec_add, hu.2, hv.2, smul_add]
  smul_mem' c {v} hv := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.mulVec_smul, hv.1, smul_comm]
    · rw [Matrix.mulVec_smul, hv.2, smul_comm]

/-- Membership characterization for `paritySubspace`. -/
@[simp] lemma mem_paritySubspace_iff (n₁ n₂ n₃ : ℕ) (σ : ParityPair)
    (v : VelIdx n₁ n₂ n₃ → ℂ) :
    v ∈ paritySubspace n₁ n₂ n₃ σ ↔
      velParityOp12 n₁ n₂ n₃ *ᵥ v = σ.1.toSign • v ∧
      velParityOp13 n₁ n₂ n₃ *ᵥ v = σ.2.toSign • v := by rfl

/-- A matrix on `(c × ι)` is a nodewise local multiplication matrix when all off-diagonal
spatial couplings vanish (`x ≠ y → M (a, x) (b, y) = 0`). -/
def IsNodewiseLocal {c ι R : Type*} [Zero R] (M : Matrix (c × ι) (c × ι) R) : Prop :=
  ∀ (a b : c) (x y : ι), x ≠ y → M (a, x) (b, y) = 0

/-- Definitional unfolding of `IsNodewiseLocal`. -/
lemma isNodewiseLocal_def {c ι R : Type*} [Zero R] (M : Matrix (c × ι) (c × ι) R) :
    IsNodewiseLocal M ↔ ∀ (a b : c) (x y : ι), x ≠ y → M (a, x) (b, y) = 0 := by rfl

/-- Characterization of `IsNodewiseLocal` by off-diagonal spatial vanishing. -/
@[simp] lemma isNodewiseLocal_iff {c ι R : Type*} [Zero R] (M : Matrix (c × ι) (c × ι) R) :
    IsNodewiseLocal M ↔ ∀ (a b : c) (x y : ι), x ≠ y → M (a, x) (b, y) = 0 := by rfl

/-- Generalized eigenpair predicate `A *ᵥ v = lam • (M *ᵥ v)` with `v ≠ 0`, reusing the
canonical Hermitian pencil eigenpair predicate `Matrix.IsHermitianPencilEigenpair`. -/
abbrev IsGeneralizedEigenpair {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (A M : Matrix ι ι 𝕜) (lam : 𝕜) (v : ι → 𝕜) : Prop :=
  Matrix.IsHermitianPencilEigenpair A M lam v

/-- Definitional unfolding of `IsGeneralizedEigenpair`. -/
lemma isGeneralizedEigenpair_def {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (A M : Matrix ι ι 𝕜) (lam : 𝕜) (v : ι → 𝕜) :
    IsGeneralizedEigenpair A M lam v ↔ v ≠ 0 ∧ A *ᵥ v = lam • (M *ᵥ v) :=
  Matrix.isHermitianPencilEigenpair_iff

/-- Characterization of `IsGeneralizedEigenpair` via `A *ᵥ v = lam • (M *ᵥ v)`. -/
lemma isGeneralizedEigenpair_iff {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (A M : Matrix ι ι 𝕜) (lam : 𝕜) (v : ι → 𝕜) :
    IsGeneralizedEigenpair A M lam v ↔ v ≠ 0 ∧ A *ᵥ v = lam • (M *ᵥ v) :=
  Matrix.isHermitianPencilEigenpair_iff

/-- Unified selector distinguishing the full Fourier space from the four parity sectors. -/
inductive BlockMode : Type | full : BlockMode | sector (σ : ParityPair) : BlockMode
  deriving DecidableEq, Repr

/-- Finite enumeration of the five block modes (`full` and four parity sectors). -/
instance instFintypeBlockMode : Fintype BlockMode where
  elems := {.full, .sector (.pos, .pos), .sector (.pos, .neg),
    .sector (.neg, .pos), .sector (.neg, .neg)}
  complete x := by
    cases x with
    | full => simp
    | sector σ => rcases σ with ⟨a, b⟩; cases a <;> cases b <;> simp

/-- High-symmetry points along the FCC irreducible Brillouin zone path. -/
inductive FCCHighSymmetryPoint : Type | Gamma | X | W | K | L | U
  deriving DecidableEq, Repr

/-- Finite enumeration of the six FCC high-symmetry points. -/
instance : Fintype FCCHighSymmetryPoint where
  elems := {.Gamma, .X, .W, .K, .L, .U}
  complete p := by cases p <;> simp

end ParityOperators

end Papers.arxiv_2606_03599
