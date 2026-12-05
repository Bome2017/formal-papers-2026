module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Juan Vidal Alegría, Bruno
   Clerckx, "Can Reciprocal RIS Perform as Non-Reciprocal RIS?", arXiv:2610.30896 (v1),
   https://arxiv.org/abs/2610.30896. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TakagiFactorization.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Scattering Matrices of Diagonal, Reciprocal, and Non-Reciprocal RIS

This module formalizes Sections I and II of Matteo Nerini, Juan Vidal Alegría, and Bruno Clerckx,
*"Can Reciprocal RIS Perform as Non-Reciprocal RIS?"* (`arXiv:2610.30896v1`), including:

1. **RIS-aided MIMO channel model and scattering-matrix feasible sets**:
   - The end-to-end wireless channel $\mathbf{H} = \mathbf{H}_{RT} + \mathbf{H}_R \mathbf{\Theta}
     \mathbf{H}_T$ (`risChannel`, Equation `\eqref{eq:H}` and Figure 1(a)).
   - The diagonal RIS (D-RIS) feasible set $\mathcal{D}$ of diagonal unit-modulus phase-shift
     matrices $\mathrm{diag}(e^{j\theta_1}, \ldots, e^{j\theta_M})$ (`diagonalRIS`,
     Equation `\eqref{eq:T-D}`).
   - The lossless reciprocal RIS feasible set $\mathcal{S} = \{\mathbf{\Theta} \in
     \mathbb{C}^{M \times M} : \mathbf{\Theta}^H \mathbf{\Theta} = \mathbf{I}_M,\;
     \mathbf{\Theta} = \mathbf{\Theta}^T\}$ (`reciprocalRIS`, an abbreviation for
     `Matrix.complexSymmetricUnitarySet (Fin M)`, Equation `\eqref{eq:T-R}`).
   - The lossless non-reciprocal RIS feasible set $\mathcal{U} = \{\mathbf{\Theta} \in
     \mathbb{C}^{M \times M} : \mathbf{\Theta}^H \mathbf{\Theta} = \mathbf{I}_M\}$
     (`nonReciprocalRIS`, an abbreviation for the underlying set of
     `Matrix.unitaryGroup (Fin M) ℂ`, Equation `\eqref{eq:T-NR}`).
   - The inclusion hierarchy $\mathcal{D} \subseteq \mathcal{S} \subseteq \mathcal{U}$, closure of
     $\mathcal{U}$ and $\mathcal{S}$ under transposition and conjugate transposition, receiver-side
     channel transposition duality $\mathbf{H}_R \mathbf{\Theta} =
     (\mathbf{\Theta}^T \mathbf{H}_R^T)^T$, and compactness/nonemptiness of $\mathcal{U}$ and
     $\mathcal{S}$ (reusing `TauCeti.Matrix.isCompact_unitaryGroup`).
2. **Performance equivalence definition (`Definition 1`, )**:
   - Optimality of a non-reciprocal RIS scattering matrix (`IsOptimalNonReciprocal`), the predicate
     that reciprocal RIS performs as non-reciprocal RIS (`ReciprocalPerformsAsNonReciprocal`), the
     supremum value `maxNonReciprocalMetric`, equivalence with the supremum formulation
     $f(\mathbf{\Theta}^\star \mathbf{H}_T) = \max_{\mathbf{\Theta} \in \mathcal{U}}
     f(\mathbf{\Theta} \mathbf{H}_T)$ when the maximum over $\mathcal{U}$ is attained, and existence
     of optimal scattering matrices for arbitrary continuous performance metrics.
3. **Unitary and symmetric-unitary matrix mapping characterizations (`Lemma 1` and `Lemma 2`)**:
   - **Lemma 1**: For $\mathbf{X}, \mathbf{Y} \in \mathbb{C}^{M \times K}$, there
     exists $\mathbf{\Theta} \in \mathcal{U}$ with $\mathbf{\Theta} \mathbf{X} = \mathbf{Y}$ if and
     only if $\mathbf{X}^H \mathbf{X} = \mathbf{Y}^H \mathbf{Y}$
     (`exists_mem_nonReciprocalRIS_mul_eq_iff`, recalling
     `TauCeti.conjTranspose_mul_self_eq_iff_exists_unitary_mul`), together with the single-vector
     ($K = 1$) norm characterization and the orthogonal-column specialization.
   - **Lemma 2**: For $\mathbf{X}, \mathbf{Y} \in \mathbb{C}^{M \times K}$, there
     exists $\mathbf{\Theta} \in \mathcal{S}$ with $\mathbf{\Theta} \mathbf{X} = \mathbf{Y}$ if and
     only if $\mathbf{X}^H \mathbf{X} = \mathbf{Y}^H \mathbf{Y}$ and
     $\mathbf{X}^T \mathbf{Y} = (\mathbf{X}^T \mathbf{Y})^T$
     (`exists_mem_reciprocalRIS_mul_eq_iff`), together with the single-vector ($K = 1$) norm
     characterization and an explicit $K = 2$ orthonormal-column witness where a unitary map exists
     in $\mathcal{U}$ but no symmetric unitary map exists in $\mathcal{S}$.

## Main declarations

- `Papers.arxiv_2610_30896.risChannel`
- `Papers.arxiv_2610_30896.diagonalRIS`
- `Papers.arxiv_2610_30896.nonReciprocalRIS`
- `Papers.arxiv_2610_30896.reciprocalRIS`
- `Papers.arxiv_2610_30896.diagonalRIS_subset_reciprocalRIS`
- `Papers.arxiv_2610_30896.reciprocalRIS_subset_nonReciprocalRIS`
- `Papers.arxiv_2610_30896.isCompact_nonReciprocalRIS`
- `Papers.arxiv_2610_30896.isCompact_reciprocalRIS`
- `Papers.arxiv_2610_30896.IsOptimalNonReciprocal`
- `Papers.arxiv_2610_30896.ReciprocalPerformsAsNonReciprocal`
- `Papers.arxiv_2610_30896.maxNonReciprocalMetric`
- `Papers.arxiv_2610_30896.reciprocalPerformsAsNonReciprocal_iff_exists_eq_maxNonReciprocalMetric`
- `Papers.arxiv_2610_30896.exists_isOptimalNonReciprocal_of_continuous`
- `Papers.arxiv_2610_30896.exists_mem_nonReciprocalRIS_mul_eq_iff`
- `Papers.arxiv_2610_30896.exists_mem_reciprocalRIS_mul_eq_iff`
- `Papers.arxiv_2610_30896.exists_orthogonal_cols_nonReciprocal_not_reciprocal`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.30896v1`), Sections I–II:
-  & (a): `risChannel`, `risChannel_def`, `risChannel_apply`,
  `mul_ris_eq_transpose_mul_transpose`.
- : `diagonalPhaseMatrix`, `diagonalRIS`, `mem_diagonalRIS_iff`,
  `diagonalRIS_subset_reciprocalRIS`, `sSup_image_diagonalRIS_le_reciprocalRIS`.
- : `reciprocalRIS`, `mem_reciprocalRIS_iff`, `mem_reciprocalRIS_iff_eq_transpose`,
  `reciprocalRIS_subset_nonReciprocalRIS`, `sSup_image_reciprocalRIS_le_nonReciprocalRIS`,
  `transpose_mem_reciprocalRIS_iff`, `isCompact_reciprocalRIS`.
- : `nonReciprocalRIS`, `mem_nonReciprocalRIS_iff`,
  `mem_nonReciprocalRIS_iff_mem_unitaryGroup`, `transpose_mem_nonReciprocalRIS_iff`,
  `isCompact_nonReciprocalRIS`.
-  & : `IsOptimalNonReciprocal`,
  `ReciprocalPerformsAsNonReciprocal`, `maxNonReciprocalMetric`,
  `reciprocalPerformsAsNonReciprocal_iff_exists_eq_maxNonReciprocalMetric`,
  `exists_isOptimalNonReciprocal_of_continuous`.
-  & : `exists_mem_nonReciprocalRIS_mul_eq_iff`,
  `exists_mem_nonReciprocalRIS_mulVec_eq_iff`, `exists_mem_nonReciprocalRIS_mulVec_eq_iff_norm_eq`,
  `exists_mem_nonReciprocalRIS_mul_eq_of_orthogonal_cols_iff`.
- , , , & :
  `exists_mem_reciprocalRIS_mul_eq_iff`, `exists_mem_reciprocalRIS_mulVec_eq_iff`,
  `exists_mem_reciprocalRIS_mulVec_eq_iff_norm_eq`,
  `exists_orthogonal_cols_nonReciprocal_not_reciprocal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_30896

open scoped Matrix ComplexInnerProductSpace

/-! ### Section 1: RIS-Aided Wireless Channel Model and Feasible Scattering Sets -/

section SystemModel

variable {M N_R N_T K : ℕ}

/-- The end-to-end $N_R \times N_T$ wireless channel matrix
$\mathbf{H} = \mathbf{H}_{RT} + \mathbf{H}_R \mathbf{\Theta} \mathbf{H}_T$ of an $M$-element
RIS-aided MIMO system (, Figure 1(a)). -/
def risChannel (H_RT : Matrix (Fin N_R) (Fin N_T) ℂ) (H_R : Matrix (Fin N_R) (Fin M) ℂ)
    (Θ : Matrix (Fin M) (Fin M) ℂ) (H_T : Matrix (Fin M) (Fin N_T) ℂ) :
    Matrix (Fin N_R) (Fin N_T) ℂ :=
  H_RT + H_R * Θ * H_T

/-- Unfolded definition of `risChannel`. -/
theorem risChannel_def (H_RT : Matrix (Fin N_R) (Fin N_T) ℂ) (H_R : Matrix (Fin N_R) (Fin M) ℂ)
    (Θ : Matrix (Fin M) (Fin M) ℂ) (H_T : Matrix (Fin M) (Fin N_T) ℂ) :
    risChannel H_RT H_R Θ H_T = H_RT + H_R * Θ * H_T := by
  rfl

@[simp, grind =]
theorem risChannel_apply (H_RT : Matrix (Fin N_R) (Fin N_T) ℂ) (H_R : Matrix (Fin N_R) (Fin M) ℂ)
    (Θ : Matrix (Fin M) (Fin M) ℂ) (H_T : Matrix (Fin M) (Fin N_T) ℂ)
    (i : Fin N_R) (j : Fin N_T) :
    risChannel H_RT H_R Θ H_T i j = H_RT i j + (H_R * Θ * H_T) i j := by
  rfl

/-- Receiver-side channel transposition identity $\mathbf{H}_R \mathbf{\Theta} =
(\mathbf{\Theta}^T \mathbf{H}_R^T)^T$ relating metrics of the form $f(\mathbf{H}_R \mathbf{\Theta})$
to metrics of the form $f(\mathbf{\Theta} \mathbf{H}_T)$ with $\mathbf{H}_T = \mathbf{H}_R^T$. -/
theorem mul_ris_eq_transpose_mul_transpose (H_R : Matrix (Fin N_R) (Fin M) ℂ)
    (Θ : Matrix (Fin M) (Fin M) ℂ) :
    H_R * Θ = (Θᵀ * H_Rᵀ)ᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]

/-- The diagonal unit-modulus scattering matrix
$\mathbf{\Theta} = \mathrm{diag}(e^{j\theta_1}, \ldots, e^{j\theta_M})$ of a lossless diagonal RIS
(D-RIS) with phase shifts $\theta : \mathrm{Fin}\, M \to \mathbb{R}$. -/
noncomputable def diagonalPhaseMatrix (θ : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal fun m ↦ Complex.exp (Complex.I * (θ m : ℂ))

/-- Unfolded definition of `diagonalPhaseMatrix`. -/
theorem diagonalPhaseMatrix_def (θ : Fin M → ℝ) :
    diagonalPhaseMatrix θ = Matrix.diagonal fun m ↦ Complex.exp (Complex.I * (θ m : ℂ)) := by
  rfl

@[simp]
theorem diagonalPhaseMatrix_transpose (θ : Fin M → ℝ) :
    (diagonalPhaseMatrix θ)ᵀ = diagonalPhaseMatrix θ :=
  Matrix.diagonal_transpose _

/-- Every diagonal phase-shift matrix is symmetric. -/
theorem diagonalPhaseMatrix_isSymm (θ : Fin M → ℝ) :
    (diagonalPhaseMatrix θ).IsSymm :=
  diagonalPhaseMatrix_transpose θ

@[simp]
theorem diagonalPhaseMatrix_conjTranspose_mul_self (θ : Fin M → ℝ) :
    (diagonalPhaseMatrix θ)ᴴ * diagonalPhaseMatrix θ = 1 := by
  rw [diagonalPhaseMatrix_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with m
  change star (Complex.exp (Complex.I * (θ m : ℂ))) * Complex.exp (Complex.I * (θ m : ℂ)) = 1
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have h : (starRingEnd ℂ) (Complex.I * (θ m : ℂ)) + Complex.I * (θ m : ℂ) = 0 := by
    simp [Complex.conj_I, Complex.conj_ofReal]
  rw [h, Complex.exp_zero]

/-- The feasible set $\mathcal{D}$ of lossless diagonal RIS (D-RIS) scattering matrices
$\mathbf{\Theta} = \mathrm{diag}(e^{j\theta_1}, \ldots, e^{j\theta_M})$ with
$\theta_m \in [0, 2\pi)$. -/
def diagonalRIS (M : ℕ) : Set (Matrix (Fin M) (Fin M) ℂ) :=
  {Θ | ∃ θ : Fin M → ℝ, (∀ m, θ m ∈ Set.Ico 0 (2 * Real.pi)) ∧ Θ = diagonalPhaseMatrix θ}

/-- Unfolded membership characterization for `diagonalRIS`. -/
@[simp, grind =]
theorem mem_diagonalRIS_iff {Θ : Matrix (Fin M) (Fin M) ℂ} :
    Θ ∈ diagonalRIS M ↔
      ∃ θ : Fin M → ℝ, (∀ m, θ m ∈ Set.Ico 0 (2 * Real.pi)) ∧ Θ = diagonalPhaseMatrix θ :=
  Iff.rfl

/-- The identity matrix $\mathbf{I}_M$ belongs to $\mathcal{D}$ (taking all phase shifts
$\theta_m = 0 \in [0, 2\pi)$). -/
theorem one_mem_diagonalRIS : (1 : Matrix (Fin M) (Fin M) ℂ) ∈ diagonalRIS M := by
  refine ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, mul_pos two_pos Real.pi_pos⟩, ?_⟩
  simp [diagonalPhaseMatrix_def, Matrix.diagonal_one]

/-- The feasible set $\mathcal{D}$ of diagonal RIS scattering matrices is nonempty. -/
theorem diagonalRIS_nonempty : (diagonalRIS M).Nonempty :=
  ⟨1, one_mem_diagonalRIS⟩

/-- The feasible set $\mathcal{U} = \{\mathbf{\Theta} \in \mathbb{C}^{M \times M} :
\mathbf{\Theta}^H \mathbf{\Theta} = \mathbf{I}_M\}$ of lossless non-reciprocal RIS scattering
matrices, represented by the canonical unitary group
`Matrix.unitaryGroup (Fin M) ℂ`. -/
abbrev nonReciprocalRIS (M : ℕ) : Set (Matrix (Fin M) (Fin M) ℂ) :=
  (Matrix.unitaryGroup (Fin M) ℂ : Set (Matrix (Fin M) (Fin M) ℂ))

/-- Membership characterization for `nonReciprocalRIS` matching Equation `\eqref{eq:T-NR}`:
$\mathbf{\Theta} \in \mathcal{U} \iff \mathbf{\Theta}^H \mathbf{\Theta} = \mathbf{I}_M$. -/
theorem mem_nonReciprocalRIS_iff {Θ : Matrix (Fin M) (Fin M) ℂ} :
    Θ ∈ nonReciprocalRIS M ↔ Θᴴ * Θ = 1 := by
  rw [SetLike.mem_coe, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]

/-- A square complex matrix lies in $\mathcal{U}$ if and only if it belongs to
`Matrix.unitaryGroup (Fin M) ℂ`. -/
theorem mem_nonReciprocalRIS_iff_mem_unitaryGroup {Θ : Matrix (Fin M) (Fin M) ℂ} :
    Θ ∈ nonReciprocalRIS M ↔ Θ ∈ Matrix.unitaryGroup (Fin M) ℂ :=
  Iff.rfl

/-- If $\mathbf{\Theta} \in \mathcal{U}$, then
$\mathbf{\Theta} \mathbf{\Theta}^H = \mathbf{I}_M$. -/
theorem mul_conjTranspose_of_mem_nonReciprocalRIS {Θ : Matrix (Fin M) (Fin M) ℂ}
    (hΘ : Θ ∈ nonReciprocalRIS M) : Θ * Θᴴ = 1 :=
  mul_eq_one_comm.mp (mem_nonReciprocalRIS_iff.mp hΘ)

/-- The identity matrix $\mathbf{I}_M$ belongs to $\mathcal{U}$. -/
theorem one_mem_nonReciprocalRIS : (1 : Matrix (Fin M) (Fin M) ℂ) ∈ nonReciprocalRIS M :=
  (Matrix.unitaryGroup (Fin M) ℂ).one_mem

/-- The feasible set $\mathcal{U}$ of non-reciprocal RIS scattering matrices is nonempty. -/
theorem nonReciprocalRIS_nonempty : (nonReciprocalRIS M).Nonempty :=
  ⟨1, one_mem_nonReciprocalRIS⟩

/-- The feasible set $\mathcal{U}$ is closed under matrix multiplication. -/
theorem mul_mem_nonReciprocalRIS {Θ₁ Θ₂ : Matrix (Fin M) (Fin M) ℂ}
    (h₁ : Θ₁ ∈ nonReciprocalRIS M) (h₂ : Θ₂ ∈ nonReciprocalRIS M) :
    Θ₁ * Θ₂ ∈ nonReciprocalRIS M :=
  (Matrix.unitaryGroup (Fin M) ℂ).mul_mem h₁ h₂

/-- The feasible set $\mathcal{U}$ is closed under conjugate transposition. -/
theorem conjTranspose_mem_nonReciprocalRIS_iff {Θ : Matrix (Fin M) (Fin M) ℂ} :
    Θᴴ ∈ nonReciprocalRIS M ↔ Θ ∈ nonReciprocalRIS M := by
  simp only [mem_nonReciprocalRIS_iff, Matrix.conjTranspose_conjTranspose]
  exact mul_eq_one_comm

/-- The feasible set $\mathcal{U}$ is closed under transposition. -/
theorem transpose_mem_nonReciprocalRIS_iff {Θ : Matrix (Fin M) (Fin M) ℂ} :
    Θᵀ ∈ nonReciprocalRIS M ↔ Θ ∈ nonReciprocalRIS M := by
  have h : ∀ A : Matrix (Fin M) (Fin M) ℂ, A ∈ nonReciprocalRIS M → Aᵀ ∈ nonReciprocalRIS M := by
    intro A hA
    rw [mem_nonReciprocalRIS_iff]
    have hA' : A * Aᴴ = 1 := mul_conjTranspose_of_mem_nonReciprocalRIS hA
    have htr := congrArg Matrix.transpose hA'
    rw [Matrix.transpose_mul, Matrix.transpose_one] at htr
    exact htr
  exact ⟨fun hT ↦ by simpa using h Θᵀ hT, h Θ⟩

/-- The feasible set $\mathcal{S} = \{\mathbf{\Theta} \in \mathcal{U} :
\mathbf{\Theta} = \mathbf{\Theta}^T\}$ of lossless reciprocal RIS scattering matrices,
represented by the canonical carrier
`Matrix.complexSymmetricUnitarySet (Fin M)`. -/
abbrev reciprocalRIS (M : ℕ) : Set (Matrix (Fin M) (Fin M) ℂ) :=
  Matrix.complexSymmetricUnitarySet (Fin M)

/-- Membership characterization for `reciprocalRIS`:
$\mathbf{\Theta} \in \mathcal{S} \iff \mathbf{\Theta}^H \mathbf{\Theta} = \mathbf{I}_M \land
\mathbf{\Theta}.\mathrm{IsSymm}$. -/
theorem mem_reciprocalRIS_iff {Θ : Matrix (Fin M) (Fin M) ℂ} :
    Θ ∈ reciprocalRIS M ↔ Θᴴ * Θ = 1 ∧ Θ.IsSymm := by
  rw [Matrix.mem_complexSymmetricUnitarySet_iff, Matrix.IsSymm, and_comm]

/-- Characterization of `reciprocalRIS` matching Equation `\eqref{eq:T-R}` verbatim:
$\mathbf{\Theta}^H \mathbf{\Theta} = \mathbf{I}_M$ and $\mathbf{\Theta} = \mathbf{\Theta}^T$. -/
theorem mem_reciprocalRIS_iff_eq_transpose {Θ : Matrix (Fin M) (Fin M) ℂ} :
    Θ ∈ reciprocalRIS M ↔ Θᴴ * Θ = 1 ∧ Θ = Θᵀ := by
  rw [mem_reciprocalRIS_iff, Matrix.IsSymm, eq_comm (a := Θᵀ)]

/-- Every reciprocal RIS scattering matrix is symmetric. -/
theorem isSymm_of_mem_reciprocalRIS {Θ : Matrix (Fin M) (Fin M) ℂ}
    (hΘ : Θ ∈ reciprocalRIS M) : Θ.IsSymm :=
  (mem_reciprocalRIS_iff.mp hΘ).2

/-- The identity matrix $\mathbf{I}_M$ belongs to $\mathcal{S}$. -/
theorem one_mem_reciprocalRIS : (1 : Matrix (Fin M) (Fin M) ℂ) ∈ reciprocalRIS M :=
  mem_reciprocalRIS_iff.mpr ⟨by simp, Matrix.isSymm_one⟩

/-- The feasible set $\mathcal{S}$ of reciprocal RIS scattering matrices is nonempty. -/
theorem reciprocalRIS_nonempty : (reciprocalRIS M).Nonempty :=
  ⟨1, one_mem_reciprocalRIS⟩

/-- Every reciprocal RIS scattering matrix is a non-reciprocal RIS scattering matrix:
$\mathcal{S} \subseteq \mathcal{U}$. -/
theorem reciprocalRIS_subset_nonReciprocalRIS :
    reciprocalRIS M ⊆ nonReciprocalRIS M := fun _ hΘ ↦
  (Matrix.mem_complexSymmetricUnitarySet_iff_mem_unitaryGroup _).mp hΘ |>.2

/-- Every diagonal phase-shift matrix $\mathrm{diag}(e^{j\theta_1}, \ldots, e^{j\theta_M})$ belongs
to $\mathcal{S}$. -/
theorem diagonalPhaseMatrix_mem_reciprocalRIS (θ : Fin M → ℝ) :
    diagonalPhaseMatrix θ ∈ reciprocalRIS M :=
  mem_reciprocalRIS_iff.mpr
    ⟨diagonalPhaseMatrix_conjTranspose_mul_self θ, diagonalPhaseMatrix_isSymm θ⟩

/-- Every lossless diagonal RIS (D-RIS) scattering matrix is a lossless reciprocal RIS scattering
matrix: $\mathcal{D} \subseteq \mathcal{S}$. -/
theorem diagonalRIS_subset_reciprocalRIS :
    diagonalRIS M ⊆ reciprocalRIS M := by
  rintro _ ⟨θ, _, rfl⟩
  exact diagonalPhaseMatrix_mem_reciprocalRIS θ

/-- The feasible set $\mathcal{S}$ is closed under transposition. -/
theorem transpose_mem_reciprocalRIS_iff {Θ : Matrix (Fin M) (Fin M) ℂ} :
    Θᵀ ∈ reciprocalRIS M ↔ Θ ∈ reciprocalRIS M := by
  have h : ∀ A : Matrix (Fin M) (Fin M) ℂ, A ∈ reciprocalRIS M → Aᵀ ∈ reciprocalRIS M := by
    intro A hA
    obtain ⟨hA₁, hA₂⟩ := mem_reciprocalRIS_iff.mp hA
    exact mem_reciprocalRIS_iff.mpr
      ⟨mem_nonReciprocalRIS_iff.mp
        (transpose_mem_nonReciprocalRIS_iff.mpr (mem_nonReciprocalRIS_iff.mpr hA₁)),
        hA₂.transpose⟩
  exact ⟨fun hT ↦ by simpa using h Θᵀ hT, h Θ⟩

/-- The feasible set $\mathcal{S}$ is closed under conjugate transposition (entrywise complex
conjugation). -/
theorem conjTranspose_mem_reciprocalRIS_iff {Θ : Matrix (Fin M) (Fin M) ℂ} :
    Θᴴ ∈ reciprocalRIS M ↔ Θ ∈ reciprocalRIS M := by
  have h : ∀ A : Matrix (Fin M) (Fin M) ℂ, A ∈ reciprocalRIS M → Aᴴ ∈ reciprocalRIS M := by
    intro A hA
    obtain ⟨hA₁, hA₂⟩ := mem_reciprocalRIS_iff.mp hA
    refine mem_reciprocalRIS_iff.mpr
      ⟨mem_nonReciprocalRIS_iff.mp
        (conjTranspose_mem_nonReciprocalRIS_iff.mpr (mem_nonReciprocalRIS_iff.mpr hA₁)), ?_⟩
    change Aᵀᴴ = Aᴴ
    rw [hA₂.eq]
  exact ⟨fun hH ↦ by simpa using h Θᴴ hH, h Θ⟩

end SystemModel

/-! ### Section 2: Compactness of $\mathcal{U}$ and $\mathcal{S}$ and Performance Equivalence -/

section CompactnessAndPerformance

variable {M N_T : ℕ}

/-- Every entry of a unitary matrix $\mathbf{\Theta} \in \mathcal{U}$ has norm at most $1$. -/
theorem norm_entry_le_one_of_mem_nonReciprocalRIS {Θ : Matrix (Fin M) (Fin M) ℂ}
    (hΘ : Θ ∈ nonReciprocalRIS M) (i j : Fin M) : ‖Θ i j‖ ≤ 1 := by
  have hΘ' : Θᴴ * Θ = 1 := mem_nonReciprocalRIS_iff.mp hΘ
  have hdiag : (Θᴴ * Θ) j j = 1 := by rw [hΘ', Matrix.one_apply_eq]
  have hre := congrArg Complex.re hdiag
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.one_re,
    Complex.re_sum] at hre
  have hterm : ∀ k : Fin M, (star (Θ k j) * Θ k j).re = ‖Θ k j‖ ^ 2 := by
    intro k
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  simp_rw [hterm] at hre
  have hle : ‖Θ i j‖ ^ 2 ≤ 1 := by
    rw [← hre]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖Θ k j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (Θ i j)]

/-- The feasible set $\mathcal{U}$ of non-reciprocal RIS scattering matrices is closed. -/
theorem isClosed_nonReciprocalRIS : IsClosed (nonReciprocalRIS M) := by
  have heq : nonReciprocalRIS M = {Θ : Matrix (Fin M) (Fin M) ℂ | Θᴴ * Θ = 1} := by
    ext Θ
    exact mem_nonReciprocalRIS_iff
  rw [heq]
  have hconj : Continuous fun Θ : Matrix (Fin M) (Fin M) ℂ ↦ Θᴴ :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  exact isClosed_eq (hconj.matrix_mul continuous_id) continuous_const

/-- The feasible set $\mathcal{U}$ of non-reciprocal RIS scattering matrices is compact. -/
theorem isCompact_nonReciprocalRIS : IsCompact (nonReciprocalRIS M) := by
  have hbox : IsCompact
      (Set.univ.pi fun _ : Fin M ↦ Set.univ.pi fun _ : Fin M ↦ Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1
  refine hbox.of_isClosed_subset isClosed_nonReciprocalRIS ?_
  intro Θ hΘ i _ j _
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact norm_entry_le_one_of_mem_nonReciprocalRIS hΘ i j

/-- The feasible set $\mathcal{S}$ of reciprocal RIS scattering matrices is closed. -/
theorem isClosed_reciprocalRIS : IsClosed (reciprocalRIS M) := by
  have heq : reciprocalRIS M = nonReciprocalRIS M ∩ {Θ | Θᵀ = Θ} := by
    ext Θ
    exact (Matrix.mem_complexSymmetricUnitarySet_iff_mem_unitaryGroup Θ).trans and_comm
  rw [heq]
  exact isClosed_nonReciprocalRIS.inter (isClosed_eq continuous_id.matrix_transpose continuous_id)

/-- The feasible set $\mathcal{S}$ of reciprocal RIS scattering matrices is compact. -/
theorem isCompact_reciprocalRIS : IsCompact (reciprocalRIS M) :=
  isCompact_nonReciprocalRIS.of_isClosed_subset isClosed_reciprocalRIS
    reciprocalRIS_subset_nonReciprocalRIS

/-- A scattering matrix $\mathbf{\Theta}^\star \in \mathcal{U}$ is an optimal non-reciprocal RIS for
metric $f : \mathbb{C}^{M \times N_T} \to \mathbb{R}$ and channel $\mathbf{H}_T \in
\mathbb{C}^{M \times N_T}$ if $\mathbf{\Theta}^\star \in \mathcal{U}$ and
$f(\mathbf{\Theta} \mathbf{H}_T) \le f(\mathbf{\Theta}^\star \mathbf{H}_T)$ for all
$\mathbf{\Theta} \in \mathcal{U}$. -/
def IsOptimalNonReciprocal (f : Matrix (Fin M) (Fin N_T) ℂ → ℝ)
    (H_T : Matrix (Fin M) (Fin N_T) ℂ) (Θ_star : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  Θ_star ∈ nonReciprocalRIS M ∧ ∀ Θ ∈ nonReciprocalRIS M, f (Θ * H_T) ≤ f (Θ_star * H_T)

/-- Unfolded definition of `IsOptimalNonReciprocal`. -/
@[simp, grind =]
theorem isOptimalNonReciprocal_iff (f : Matrix (Fin M) (Fin N_T) ℂ → ℝ)
    (H_T : Matrix (Fin M) (Fin N_T) ℂ) (Θ_star : Matrix (Fin M) (Fin M) ℂ) :
    IsOptimalNonReciprocal f H_T Θ_star ↔
      Θ_star ∈ nonReciprocalRIS M ∧ ∀ Θ ∈ nonReciprocalRIS M, f (Θ * H_T) ≤ f (Θ_star * H_T) :=
  Iff.rfl

/-- **Definition 1 (, `\eqref{eq:perf}`)**: Reciprocal RIS performs as
non-reciprocal RIS for metric $f$ and channel $\mathbf{H}_T$ when there exists a reciprocal RIS
scattering matrix $\mathbf{\Theta}^\star \in \mathcal{S}$ that achieves the maximum performance of
non-reciprocal RIS over $\mathcal{U}$. -/
def ReciprocalPerformsAsNonReciprocal (f : Matrix (Fin M) (Fin N_T) ℂ → ℝ)
    (H_T : Matrix (Fin M) (Fin N_T) ℂ) : Prop :=
  ∃ Θ_star ∈ reciprocalRIS M, ∀ Θ ∈ nonReciprocalRIS M, f (Θ * H_T) ≤ f (Θ_star * H_T)

/-- Unfolded definition of `ReciprocalPerformsAsNonReciprocal`. -/
@[simp, grind =]
theorem reciprocalPerformsAsNonReciprocal_iff_def (f : Matrix (Fin M) (Fin N_T) ℂ → ℝ)
    (H_T : Matrix (Fin M) (Fin N_T) ℂ) :
    ReciprocalPerformsAsNonReciprocal f H_T ↔
      ∃ Θ_star ∈ reciprocalRIS M, ∀ Θ ∈ nonReciprocalRIS M, f (Θ * H_T) ≤ f (Θ_star * H_T) :=
  Iff.rfl

/-- The supremum $\sup_{\mathbf{\Theta} \in \mathcal{U}} f(\mathbf{\Theta} \mathbf{H}_T)$ of the
performance metric over all non-reciprocal RIS scattering matrices (`\eqref{eq:perf}`). -/
noncomputable def maxNonReciprocalMetric (f : Matrix (Fin M) (Fin N_T) ℂ → ℝ)
    (H_T : Matrix (Fin M) (Fin N_T) ℂ) : ℝ :=
  sSup ((fun Θ ↦ f (Θ * H_T)) '' nonReciprocalRIS M)

/-- Unfolded definition of `maxNonReciprocalMetric`. -/
theorem maxNonReciprocalMetric_def (f : Matrix (Fin M) (Fin N_T) ℂ → ℝ)
    (H_T : Matrix (Fin M) (Fin N_T) ℂ) :
    maxNonReciprocalMetric f H_T = sSup ((fun Θ ↦ f (Θ * H_T)) '' nonReciprocalRIS M) := by
  rfl

/-- Section I dominance (line 75): since $\mathcal{D} \subseteq \mathcal{S}$, for any metric
bounded above on $\mathcal{S}$, a reciprocal RIS performs at least as well as a diagonal RIS. -/
theorem sSup_image_diagonalRIS_le_reciprocalRIS (f : Matrix (Fin M) (Fin N_T) ℂ → ℝ)
    (H_T : Matrix (Fin M) (Fin N_T) ℂ)
    (hbdd : BddAbove ((fun Θ ↦ f (Θ * H_T)) '' reciprocalRIS M)) :
    sSup ((fun Θ ↦ f (Θ * H_T)) '' diagonalRIS M) ≤
      sSup ((fun Θ ↦ f (Θ * H_T)) '' reciprocalRIS M) :=
  csSup_le_csSup hbdd (diagonalRIS_nonempty.image _)
    (Set.image_mono diagonalRIS_subset_reciprocalRIS)

/-- Section I & II dominance (lines 84, 132): since $\mathcal{S} \subseteq \mathcal{U}$, for any
metric bounded above on $\mathcal{U}$, a non-reciprocal RIS performs at least as well as a
reciprocal RIS. -/
theorem sSup_image_reciprocalRIS_le_nonReciprocalRIS (f : Matrix (Fin M) (Fin N_T) ℂ → ℝ)
    (H_T : Matrix (Fin M) (Fin N_T) ℂ)
    (hbdd : BddAbove ((fun Θ ↦ f (Θ * H_T)) '' nonReciprocalRIS M)) :
    sSup ((fun Θ ↦ f (Θ * H_T)) '' reciprocalRIS M) ≤ maxNonReciprocalMetric f H_T :=
  csSup_le_csSup hbdd (reciprocalRIS_nonempty.image _)
    (Set.image_mono reciprocalRIS_subset_nonReciprocalRIS)

/-- Any optimal non-reciprocal RIS $\mathbf{\Theta}^\star \in \mathcal{U}$ attains
`maxNonReciprocalMetric f H_T`. -/
theorem IsOptimalNonReciprocal.metric_eq_maxNonReciprocalMetric
    {f : Matrix (Fin M) (Fin N_T) ℂ → ℝ} {H_T : Matrix (Fin M) (Fin N_T) ℂ}
    {Θ_star : Matrix (Fin M) (Fin M) ℂ} (h : IsOptimalNonReciprocal f H_T Θ_star) :
    f (Θ_star * H_T) = maxNonReciprocalMetric f H_T := by
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨Θ_star, h.1, rfl⟩, ?_⟩
  rintro _ ⟨Θ, hΘ, rfl⟩
  exact h.2 Θ hΘ

/-- Under the standing assumption that the maximum of $f(\mathbf{\Theta} \mathbf{H}_T)$ over
$\mathcal{U}$ is attained, `ReciprocalPerformsAsNonReciprocal f H_T` is equivalent to the verbatim
equation $\exists \mathbf{\Theta}^\star \in \mathcal{S},\; f(\mathbf{\Theta}^\star \mathbf{H}_T) =
\max_{\mathbf{\Theta} \in \mathcal{U}} f(\mathbf{\Theta} \mathbf{H}_T)$ of Definition 1
(`\eqref{eq:perf}`). -/
theorem reciprocalPerformsAsNonReciprocal_iff_exists_eq_maxNonReciprocalMetric
    (f : Matrix (Fin M) (Fin N_T) ℂ → ℝ) (H_T : Matrix (Fin M) (Fin N_T) ℂ)
    (h_att : ∃ Θ_U, IsOptimalNonReciprocal f H_T Θ_U) :
    ReciprocalPerformsAsNonReciprocal f H_T ↔
      ∃ Θ_star ∈ reciprocalRIS M, f (Θ_star * H_T) = maxNonReciprocalMetric f H_T := by
  obtain ⟨Θ_U, hΘ_U⟩ := h_att
  have hmax := hΘ_U.metric_eq_maxNonReciprocalMetric
  constructor
  · rintro ⟨Θ_S, hΘ_S, hle⟩
    refine ⟨Θ_S, hΘ_S, ?_⟩
    have h1 : f (Θ_S * H_T) ≤ f (Θ_U * H_T) :=
      hΘ_U.2 Θ_S (reciprocalRIS_subset_nonReciprocalRIS hΘ_S)
    have h2 : f (Θ_U * H_T) ≤ f (Θ_S * H_T) := hle Θ_U hΘ_U.1
    linarith
  · rintro ⟨Θ_S, hΘ_S, heq⟩
    refine ⟨Θ_S, hΘ_S, fun Θ hΘ ↦ ?_⟩
    rw [heq, ← hmax]
    exact hΘ_U.2 Θ hΘ

/-- Whenever the performance metric $f : \mathbb{C}^{M \times N_T} \to \mathbb{R}$ is continuous,
its maximum over the compact nonempty set $\mathcal{U}$ is attained (verifying the paper's remark
preceding Definition 1). -/
theorem exists_isOptimalNonReciprocal_of_continuous {f : Matrix (Fin M) (Fin N_T) ℂ → ℝ}
    (hf : Continuous f) (H_T : Matrix (Fin M) (Fin N_T) ℂ) :
    ∃ Θ_star, IsOptimalNonReciprocal f H_T Θ_star := by
  have hcont : Continuous fun Θ : Matrix (Fin M) (Fin M) ℂ ↦ f (Θ * H_T) :=
    hf.comp (continuous_id.matrix_mul continuous_const)
  obtain ⟨Θ_star, hmem, hmax⟩ :=
    isCompact_nonReciprocalRIS.exists_isMaxOn nonReciprocalRIS_nonempty hcont.continuousOn
  exact ⟨Θ_star, hmem, fun Θ hΘ ↦ hmax hΘ⟩

end CompactnessAndPerformance

/-! ### Section 3: Lemma 1 and Lemma 2 (Unitary and Symmetric-Unitary Matrix Equations) -/

section MatrixCharacterizationLemmas

variable {M K : ℕ}

private noncomputable def colVec (X : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) :
    EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun i ↦ X i k

private lemma inner_colVec (X Y : Matrix (Fin M) (Fin K) ℂ) (k₁ k₂ : Fin K) :
    ⟪colVec X k₁, colVec Y k₂⟫ = (Xᴴ * Y) k₁ k₂ := by
  simp [colVec, PiLp.inner_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]

private lemma colVec_eq_sum_single (X : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) :
    colVec X k = ∑ i : Fin M, X i k • EuclideanSpace.single i (1 : ℂ) := by
  ext i
  simp [colVec, WithLp.ofLp_sum, EuclideanSpace.single, Pi.single_apply]

private lemma orthogonal_decomp_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W : Submodule ℂ E) [W.HasOrthogonalProjection] (x y : E) :
    ⟪(W.orthogonalProjectionOnto x : E), (W.orthogonalProjectionOnto y : E)⟫ +
      ⟪(Wᗮ.orthogonalProjectionOnto x : E), (Wᗮ.orthogonalProjectionOnto y : E)⟫ = ⟪x, y⟫ := by
  have hx := (W.starProjection_add_starProjection_orthogonal x).symm
  have hy := (W.starProjection_add_starProjection_orthogonal y).symm
  conv_rhs => rw [hx, hy]
  have h1 : ⟪W.starProjection x, Wᗮ.starProjection y⟫ = 0 :=
    (W.mem_orthogonal _).1 (Wᗮ.starProjection_apply_mem y) _ (W.starProjection_apply_mem x)
  have h2 : ⟪Wᗮ.starProjection x, W.starProjection y⟫ = 0 :=
    inner_eq_zero_symm.mp <|
      (W.mem_orthogonal _).1 (Wᗮ.starProjection_apply_mem x) _ (W.starProjection_apply_mem y)
  simp only [inner_add_left, inner_add_right, h1, h2, add_zero, zero_add,
    Submodule.coe_orthogonalProjectionOnto_apply]

private lemma sum_star_ofLp_mul_ofLp (x y : EuclideanSpace ℂ (Fin M)) :
    ∑ r : Fin M, star (x.ofLp r) * y.ofLp r = ⟪x, y⟫ := by
  simp [PiLp.inner_apply, mul_comm]

private lemma inner_single_one_left (i : Fin M) (x : EuclideanSpace ℂ (Fin M)) :
    ⟪EuclideanSpace.single i (1 : ℂ), x⟫ = x.ofLp i := by
  simp [EuclideanSpace.inner_single_left]

private lemma inner_single_one_single_one (i j : Fin M) :
    ⟪EuclideanSpace.single i (1 : ℂ), EuclideanSpace.single j (1 : ℂ)⟫ =
      (1 : Matrix (Fin M) (Fin M) ℂ) i j := by
  rw [inner_single_one_left]
  simp [EuclideanSpace.single, Matrix.one_apply]

private lemma ofLp_sum_smul (c : Fin M → ℂ) (g : Fin M → EuclideanSpace ℂ (Fin M)) (i : Fin M) :
    (∑ r : Fin M, c r • g r).ofLp i = ∑ r : Fin M, (g r).ofLp i * c r := by
  simp [WithLp.ofLp_sum, mul_comm]

/-- **Lemma 1 (, `\eqref{eq:u}`)**: For any $\mathbf{X}, \mathbf{Y} \in
\mathbb{C}^{M \times K}$, there exists a non-reciprocal RIS scattering matrix
$\mathbf{\Theta} \in \mathcal{U}$ such that $\mathbf{\Theta} \mathbf{X} = \mathbf{Y}$ if and only if
$\mathbf{X}^H \mathbf{X} = \mathbf{Y}^H \mathbf{Y}$ (Horn & Johnson, Theorem 7.3.11). -/
theorem exists_mem_nonReciprocalRIS_mul_eq_iff (X Y : Matrix (Fin M) (Fin K) ℂ) :
    (∃ Θ ∈ nonReciprocalRIS M, Θ * X = Y) ↔ Xᴴ * X = Yᴴ * Y := by
  constructor
  · rintro ⟨Θ, hΘ, rfl⟩
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Xᴴ,
      mem_nonReciprocalRIS_iff.mp hΘ, Matrix.mul_one]
  · intro hXY
    classical
    let a : Fin K → EuclideanSpace ℂ (Fin M) := colVec X
    let b : Fin K → EuclideanSpace ℂ (Fin M) := colVec Y
    have hinner_ab : ∀ k₁ k₂ : Fin K, ⟪a k₁, a k₂⟫ = ⟪b k₁, b k₂⟫ := by
      intro k₁ k₂
      rw [inner_colVec, inner_colVec, hXY]
    have hinner_sum : ∀ c d : Fin K → ℂ,
        ⟪∑ p, c p • a p, ∑ q, d q • a q⟫ = ⟪∑ p, c p • b p, ∑ q, d q • b q⟫ := by
      intro c d
      simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hinner_ab]
    have hwd : ∀ c d : Fin K → ℂ,
        ∑ p, c p • a p = ∑ p, d p • a p → ∑ p, c p • b p = ∑ p, d p • b p := by
      intro c d hcd
      rw [← sub_eq_zero] at hcd ⊢
      rw [← Finset.sum_sub_distrib] at hcd ⊢
      simp_rw [← sub_smul] at hcd ⊢
      rw [← @inner_self_eq_zero ℂ] at hcd ⊢
      rw [← hinner_sum (fun p ↦ c p - d p) (fun p ↦ c p - d p), hcd]
    let W₁ : Submodule ℂ (EuclideanSpace ℂ (Fin M)) := Submodule.span ℂ (Set.range a)
    let W₂ : Submodule ℂ (EuclideanSpace ℂ (Fin M)) := Submodule.span ℂ (Set.range b)
    have hb_mem : ∀ p : Fin K, b p ∈ W₂ := fun p ↦ Submodule.subset_span ⟨p, rfl⟩
    have hsum_b_mem : ∀ c : Fin K → ℂ, ∑ p, c p • b p ∈ W₂ :=
      fun c ↦ Submodule.sum_mem W₂ fun p _ ↦ W₂.smul_mem (c p) (hb_mem p)
    have hmem_W₁ : ∀ w : W₁, ∃ c : Fin K → ℂ, ∑ p, c p • a p = w.1 :=
      fun w ↦ Submodule.mem_span_range_iff_exists_fun ℂ |>.mp w.2
    let U_W : W₁ → W₂ := fun w ↦ ⟨∑ p, (hmem_W₁ w).choose p • b p, hsum_b_mem _⟩
    have hU_W_spec : ∀ (w : W₁) (c : Fin K → ℂ), ∑ p, c p • a p = w.1 →
        (U_W w).1 = ∑ p, c p • b p :=
      fun w c hc ↦ hwd _ _ ((hmem_W₁ w).choose_spec.trans hc.symm)
    have hU_W_add : ∀ w₁ w₂ : W₁, U_W (w₁ + w₂) = U_W w₁ + U_W w₂ := by
      intro w₁ w₂
      apply Subtype.ext
      have h₁ := (hmem_W₁ w₁).choose_spec
      have h₂ := (hmem_W₁ w₂).choose_spec
      rw [hU_W_spec (w₁ + w₂) (fun p ↦ (hmem_W₁ w₁).choose p + (hmem_W₁ w₂).choose p)]
      · simp only [add_smul, Finset.sum_add_distrib]
        rfl
      · simp only [add_smul, Finset.sum_add_distrib, h₁, h₂, Submodule.coe_add]
    have hU_W_smul : ∀ (α : ℂ) (w : W₁), U_W (α • w) = α • U_W w := by
      intro α w
      apply Subtype.ext
      have h₁ := (hmem_W₁ w).choose_spec
      rw [hU_W_spec (α • w) (fun p ↦ α * (hmem_W₁ w).choose p)]
      · simp only [mul_smul, ← Finset.smul_sum]
        rfl
      · simp only [mul_smul, ← Finset.smul_sum, h₁, Submodule.coe_smul]
    have hU_W_inner : ∀ w₁ w₂ : W₁,
        ⟪(U_W w₁ : EuclideanSpace ℂ (Fin M)), (U_W w₂ : EuclideanSpace ℂ (Fin M))⟫ =
          ⟪(w₁ : EuclideanSpace ℂ (Fin M)), (w₂ : EuclideanSpace ℂ (Fin M))⟫ := by
      intro w₁ w₂
      have hw₁ : (w₁ : EuclideanSpace ℂ (Fin M)) = ∑ p, (hmem_W₁ w₁).choose p • a p :=
        (hmem_W₁ w₁).choose_spec.symm
      have hw₂ : (w₂ : EuclideanSpace ℂ (Fin M)) = ∑ p, (hmem_W₁ w₂).choose p • a p :=
        (hmem_W₁ w₂).choose_spec.symm
      rw [hw₁, hw₂]
      exact (hinner_sum _ _).symm
    have hU_W_gen : ∀ k : Fin K,
        (U_W ⟨a k, Submodule.subset_span ⟨k, rfl⟩⟩).1 = b k := by
      intro k
      let w : W₁ := ⟨a k, Submodule.subset_span ⟨k, rfl⟩⟩
      have hsingle : ∑ p : Fin K, (Pi.single k (1 : ℂ) : Fin K → ℂ) p • a p = w.1 := by
        rw [Finset.sum_eq_single k]
        · simp [w]
        · intro p _ hp; simp [Pi.single_eq_of_ne hp]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hU_W_spec w _ hsingle, Finset.sum_eq_single k]
      · simp
      · intro p _ hp; simp [Pi.single_eq_of_ne hp]
      · intro h; exact (h (Finset.mem_univ _)).elim
    let U_W_lin : W₁ →ₗ[ℂ] W₂ := ⟨⟨U_W, hU_W_add⟩, hU_W_smul⟩
    have hU_W_inj : Function.Injective U_W_lin := by
      rw [injective_iff_map_eq_zero]
      intro w hw
      have h0 : ⟪(U_W w : EuclideanSpace ℂ (Fin M)), (U_W w : EuclideanSpace ℂ (Fin M))⟫ = 0 := by
        have hval : (U_W w : EuclideanSpace ℂ (Fin M)) = 0 := congrArg Subtype.val hw
        simp [hval]
      rw [hU_W_inner, inner_self_eq_zero] at h0
      exact Subtype.ext h0
    have hU_W_surj : Function.Surjective U_W_lin := by
      intro y
      obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.mp y.2
      have ha_mem : ∑ p, c p • a p ∈ W₁ :=
        Submodule.sum_mem W₁ fun p _ ↦ W₁.smul_mem (c p) (Submodule.subset_span ⟨p, rfl⟩)
      refine ⟨⟨_, ha_mem⟩, Subtype.ext ?_⟩
      exact (hU_W_spec ⟨_, ha_mem⟩ c rfl).trans hc
    have hfin_W : Module.finrank ℂ W₁ = Module.finrank ℂ W₂ :=
      (LinearEquiv.ofBijective U_W_lin ⟨hU_W_inj, hU_W_surj⟩).finrank_eq
    have hdim : Module.finrank ℂ W₁ᗮ = Module.finrank ℂ W₂ᗮ := by
      have h1 := W₁.finrank_add_finrank_orthogonal
      have h2 := W₂.finrank_add_finrank_orthogonal
      omega
    let e₁ : W₁ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W₁ᗮ)) :=
      (stdOrthonormalBasis ℂ W₁ᗮ).repr
    let e₂ : W₂ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ W₂ᗮ)) :=
      (stdOrthonormalBasis ℂ W₂ᗮ).repr
    let castVec : EuclideanSpace ℂ (Fin (Module.finrank ℂ W₁ᗮ)) →
        EuclideanSpace ℂ (Fin (Module.finrank ℂ W₂ᗮ)) :=
      fun z ↦ WithLp.toLp 2 fun i ↦ z.ofLp (Fin.cast hdim.symm i)
    let U_orth : W₁ᗮ → W₂ᗮ := fun z ↦ e₂.symm (castVec (e₁ z))
    have hU_orth_add : ∀ z₁ z₂ : W₁ᗮ, U_orth (z₁ + z₂) = U_orth z₁ + U_orth z₂ := by
      intro z₁ z₂
      have hcast : castVec (e₁ z₁ + e₁ z₂) = castVec (e₁ z₁) + castVec (e₁ z₂) := by
        ext i; simp [castVec]
      simp only [U_orth, map_add, hcast]
    have hU_orth_smul : ∀ (α : ℂ) (z : W₁ᗮ), U_orth (α • z) = α • U_orth z := by
      intro α z
      have hcast : castVec (α • e₁ z) = α • castVec (e₁ z) := by
        ext i; simp [castVec]
      simp only [U_orth, map_smul, hcast]
    have hU_orth_inner : ∀ z₁ z₂ : W₁ᗮ,
        ⟪(U_orth z₁ : EuclideanSpace ℂ (Fin M)), (U_orth z₂ : EuclideanSpace ℂ (Fin M))⟫ =
          ⟪(z₁ : EuclideanSpace ℂ (Fin M)), (z₂ : EuclideanSpace ℂ (Fin M))⟫ := by
      intro z₁ z₂
      change ⟪U_orth z₁, U_orth z₂⟫ = ⟪z₁, z₂⟫
      dsimp only [U_orth]
      rw [e₂.symm.inner_map_map]
      simp only [castVec, PiLp.inner_apply]
      rw [← e₁.inner_map_map z₁ z₂, PiLp.inner_apply]
      exact Fintype.sum_equiv (Fin.castOrderIso hdim.symm).toEquiv _ _ fun _ ↦ rfl
    let U : EuclideanSpace ℂ (Fin M) → EuclideanSpace ℂ (Fin M) := fun x ↦
      (U_W (W₁.orthogonalProjectionOnto x) : EuclideanSpace ℂ (Fin M)) +
        (U_orth (W₁ᗮ.orthogonalProjectionOnto x) : EuclideanSpace ℂ (Fin M))
    have hU_add : ∀ x y : EuclideanSpace ℂ (Fin M), U (x + y) = U x + U y := by
      intro x y
      simp only [U, map_add, hU_W_add, hU_orth_add, Submodule.coe_add]
      abel
    have hU_smul : ∀ (α : ℂ) (x : EuclideanSpace ℂ (Fin M)), U (α • x) = α • U x := by
      intro α x
      simp only [U, map_smul, hU_W_smul, hU_orth_smul, Submodule.coe_smul, smul_add]
    have hU_sum : ∀ (s : Finset (Fin M)) (f : Fin M → ℂ)
        (g : Fin M → EuclideanSpace ℂ (Fin M)),
        U (∑ r ∈ s, f r • g r) = ∑ r ∈ s, f r • U (g r) := by
      intro s f g
      induction s using Finset.cons_induction with
      | empty =>
        have h0 : U 0 = 0 := by simpa using hU_smul 0 0
        simp [h0]
      | cons r s hr ih =>
        rw [Finset.sum_cons, Finset.sum_cons, hU_add, hU_smul, ih]
    have hU_inner : ∀ x y : EuclideanSpace ℂ (Fin M), ⟪U x, U y⟫ = ⟪x, y⟫ := by
      intro x y
      dsimp only [U]
      have horth₁ : ⟪(U_W (W₁.orthogonalProjectionOnto x) : EuclideanSpace ℂ (Fin M)),
          (U_orth (W₁ᗮ.orthogonalProjectionOnto y) : EuclideanSpace ℂ (Fin M))⟫ = 0 :=
        (W₂.mem_orthogonal _).1 (U_orth _).2 _ (U_W _).2
      have horth₂ : ⟪(U_orth (W₁ᗮ.orthogonalProjectionOnto x) : EuclideanSpace ℂ (Fin M)),
          (U_W (W₁.orthogonalProjectionOnto y) : EuclideanSpace ℂ (Fin M))⟫ = 0 :=
        inner_eq_zero_symm.mp <| (W₂.mem_orthogonal _).1 (U_orth _).2 _ (U_W _).2
      simp only [inner_add_left, inner_add_right, horth₁, horth₂, add_zero, zero_add]
      rw [hU_W_inner, hU_orth_inner]
      exact orthogonal_decomp_inner W₁ x y
    have hU_a : ∀ k : Fin K, U (a k) = b k := by
      intro k
      have hmem : a k ∈ W₁ := Submodule.subset_span ⟨k, rfl⟩
      dsimp only [U]
      have hp₁ : W₁.orthogonalProjectionOnto (a k) = ⟨a k, hmem⟩ :=
        W₁.orthogonalProjectionOnto_mem_subspace_eq_self ⟨a k, hmem⟩
      have hp₂ : W₁ᗮ.orthogonalProjectionOnto (a k) = 0 :=
        Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hmem
      have h0 : U_orth 0 = 0 := by simpa using hU_orth_smul 0 0
      rw [hp₁, hp₂, h0, Submodule.coe_zero, add_zero]
      exact hU_W_gen k
    let δ : Fin M → EuclideanSpace ℂ (Fin M) := fun j ↦ EuclideanSpace.single j (1 : ℂ)
    let Θ : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun i j ↦ (U (δ j)).ofLp i
    refine ⟨Θ, mem_nonReciprocalRIS_iff.mpr ?_, ?_⟩
    · ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Θ, Matrix.of_apply]
      rw [sum_star_ofLp_mul_ofLp, hU_inner, inner_single_one_single_one]
    · ext i k
      have hk := congrArg (fun w : EuclideanSpace ℂ (Fin M) ↦ w.ofLp i) (hU_a k)
      dsimp only [a, b] at hk
      rw [colVec_eq_sum_single X k, hU_sum] at hk
      simp only [colVec] at hk
      rw [ofLp_sum_smul (fun r ↦ X r k) (fun r ↦ U (δ r)) i] at hk
      exact hk

/-- Single-vector ($K = 1$) specialization of Lemma 1: for vectors $\mathbf{x}, \mathbf{y} \in
\mathbb{C}^M$, there exists $\mathbf{\Theta} \in \mathcal{U}$ with $\mathbf{\Theta} \mathbf{x} =
\mathbf{y}$ if and only if $\mathbf{x}^H \mathbf{x} = \mathbf{y}^H \mathbf{y}$. -/
theorem exists_mem_nonReciprocalRIS_mulVec_eq_iff (x y : Fin M → ℂ) :
    (∃ Θ ∈ nonReciprocalRIS M, Θ *ᵥ x = y) ↔ star x ⬝ᵥ x = star y ⬝ᵥ y := by
  let X : Matrix (Fin M) (Fin 1) ℂ := Matrix.of fun i _ ↦ x i
  let Y : Matrix (Fin M) (Fin 1) ℂ := Matrix.of fun i _ ↦ y i
  have hiff := exists_mem_nonReciprocalRIS_mul_eq_iff X Y
  have hmul : ∀ Θ : Matrix (Fin M) (Fin M) ℂ, Θ * X = Y ↔ Θ *ᵥ x = y := by
    intro Θ
    simp [X, Y, ← Matrix.ext_iff, funext_iff, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hgram : Xᴴ * X = Yᴴ * Y ↔ star x ⬝ᵥ x = star y ⬝ᵥ y := by
    simp [X, Y, ← Matrix.ext_iff, Matrix.mul_apply, dotProduct]
  simpa [hmul, hgram] using hiff

private lemma star_dotProduct_self_eq_iff_norm_eq (x y : Fin M → ℂ) :
    star x ⬝ᵥ x = star y ⬝ᵥ y ↔ ‖WithLp.toLp 2 x‖ = ‖WithLp.toLp 2 y‖ := by
  have hnorm : ∀ z : Fin M → ℂ, star z ⬝ᵥ z = ((‖WithLp.toLp 2 z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_sum,
      Complex.ofReal_pow]
  rw [hnorm x, hnorm y, Complex.ofReal_inj, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- Euclidean-norm form of the $K = 1$ specialization of Lemma 1 (line 211): a unitary
$\mathbf{\Theta} \in \mathcal{U}$ maps $\mathbf{x}$ to $\mathbf{y}$ if and only if
$\|\mathbf{x}\| = \|\mathbf{y}\|$. -/
theorem exists_mem_nonReciprocalRIS_mulVec_eq_iff_norm_eq (x y : Fin M → ℂ) :
    (∃ Θ ∈ nonReciprocalRIS M, Θ *ᵥ x = y) ↔ ‖WithLp.toLp 2 x‖ = ‖WithLp.toLp 2 y‖ :=
  (exists_mem_nonReciprocalRIS_mulVec_eq_iff x y).trans (star_dotProduct_self_eq_iff_norm_eq x y)

/-- Orthogonal-columns specialization of Lemma 1 (lines 213–215 of the paper): if the columns of
$\mathbf{X}$ are pairwise orthogonal (so $\mathbf{X}^H \mathbf{X}$ is diagonal), there exists
$\mathbf{\Theta} \in \mathcal{U}$ with $\mathbf{\Theta} \mathbf{X} = \mathbf{Y}$ if and only if
the columns of $\mathbf{Y}$ are pairwise orthogonal and each column of $\mathbf{Y}$ has the same
squared Euclidean norm as the corresponding column of $\mathbf{X}$. -/
theorem exists_mem_nonReciprocalRIS_mul_eq_of_orthogonal_cols_iff
    {X Y : Matrix (Fin M) (Fin K) ℂ}
    (hX_orth : ∀ k₁ k₂ : Fin K, k₁ ≠ k₂ → (Xᴴ * X) k₁ k₂ = 0) :
    (∃ Θ ∈ nonReciprocalRIS M, Θ * X = Y) ↔
      (∀ k₁ k₂ : Fin K, k₁ ≠ k₂ → (Yᴴ * Y) k₁ k₂ = 0) ∧
        ∀ k : Fin K, (Xᴴ * X) k k = (Yᴴ * Y) k k := by
  rw [exists_mem_nonReciprocalRIS_mul_eq_iff]
  constructor
  · intro hXY
    exact ⟨fun k₁ k₂ hne ↦ by rw [← hXY, hX_orth k₁ k₂ hne], fun k ↦ by rw [hXY]⟩
  · rintro ⟨hY_orth, hdiag⟩
    ext k₁ k₂
    by_cases h : k₁ = k₂
    · subst h; exact hdiag k₁
    · rw [hX_orth k₁ k₂ h, hY_orth k₁ k₂ h]

/-! #### Proof Infrastructure for Lemma 2 -/

private noncomputable def conjColVec (X : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) :
    EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun i ↦ star (X i k)

private lemma inner_conjColVec_colVec (X Y : Matrix (Fin M) (Fin K) ℂ) (k₁ k₂ : Fin K) :
    ⟪conjColVec X k₁, colVec Y k₂⟫ = (Xᵀ * Y) k₁ k₂ := by
  simp [conjColVec, colVec, PiLp.inner_apply, Matrix.mul_apply, Matrix.transpose_apply, mul_comm]

private lemma inner_colVec_conjColVec (X Y : Matrix (Fin M) (Fin K) ℂ) (k₁ k₂ : Fin K) :
    ⟪colVec Y k₁, conjColVec X k₂⟫ = star ((Xᵀ * Y) k₂ k₁) := by
  rw [← inner_conj_symm, inner_conjColVec_colVec]
  rfl

private lemma inner_conjColVec (X Y : Matrix (Fin M) (Fin K) ℂ) (k₁ k₂ : Fin K) :
    ⟪conjColVec X k₁, conjColVec Y k₂⟫ = (Yᴴ * X) k₂ k₁ := by
  simp [conjColVec, PiLp.inner_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

private lemma conjColVec_eq_sum_single (X : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) :
    conjColVec X k = ∑ i : Fin M, star (X i k) • EuclideanSpace.single i (1 : ℂ) := by
  ext i
  simp [conjColVec, WithLp.ofLp_sum, EuclideanSpace.single, Pi.single_apply]

private lemma inner_sum_conj_smul_eq_of_inner_swap {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u v : ι → E} (hinner : ∀ p q, ⟪u p, u q⟫ = ⟪v q, v p⟫)
    (c d : ι → ℂ) :
    ⟪∑ p, star (c p) • v p, ∑ q, star (d q) • v q⟫ =
      ⟪∑ q, d q • u q, ∑ p, c p • u p⟫ := by
  simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.star_def,
    RingHomCompTriple.comp_apply, RingHom.id_apply, ← hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  ring

private lemma sum_conj_smul_eq_of_sum_smul_eq {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u v : ι → E} (hinner : ∀ p q, ⟪u p, u q⟫ = ⟪v q, v p⟫)
    {c d : ι → ℂ} (hcd : ∑ p, c p • u p = ∑ p, d p • u p) :
    ∑ p, star (c p) • v p = ∑ p, star (d p) • v p := by
  rw [← sub_eq_zero] at hcd ⊢
  rw [← Finset.sum_sub_distrib] at hcd ⊢
  simp_rw [← sub_smul, ← star_sub] at hcd ⊢
  rw [← @inner_self_eq_zero ℂ] at hcd ⊢
  rw [inner_sum_conj_smul_eq_of_inner_swap hinner (fun p ↦ c p - d p) (fun p ↦ c p - d p), hcd]

private noncomputable def euclidConj {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun i ↦ star (z.ofLp i)

private lemma euclidConj_add {d : ℕ} (z₁ z₂ : EuclideanSpace ℂ (Fin d)) :
    euclidConj (z₁ + z₂) = euclidConj z₁ + euclidConj z₂ := by
  ext i
  simp [euclidConj]

private lemma euclidConj_smul {d : ℕ} (α : ℂ) (z : EuclideanSpace ℂ (Fin d)) :
    euclidConj (α • z) = star α • euclidConj z := by
  ext i
  simp [euclidConj]

private lemma inner_euclidConj_euclidConj {d : ℕ} (z₁ z₂ : EuclideanSpace ℂ (Fin d)) :
    ⟪euclidConj z₁, euclidConj z₂⟫ = ⟪z₂, z₁⟫ := by
  simp [euclidConj, PiLp.inner_apply, mul_comm]

private lemma inner_euclidConj_symm {d : ℕ} (z₁ z₂ : EuclideanSpace ℂ (Fin d)) :
    ⟪z₁, euclidConj z₂⟫ = ⟪z₂, euclidConj z₁⟫ := by
  simp [euclidConj, PiLp.inner_apply, mul_comm]

/-- **Lemma 2 (, `\eqref{eq:s}`, `\eqref{eq:sa}`, `\eqref{eq:sb}`)**: For any
$\mathbf{X}, \mathbf{Y} \in \mathbb{C}^{M \times K}$, there exists a reciprocal RIS scattering
matrix $\mathbf{\Theta} \in \mathcal{S}$ such that $\mathbf{\Theta} \mathbf{X} = \mathbf{Y}$ if and
only if $\mathbf{X}^H \mathbf{X} = \mathbf{Y}^H \mathbf{Y}$ and
$\mathbf{X}^T \mathbf{Y} = (\mathbf{X}^T \mathbf{Y})^T$. -/
theorem exists_mem_reciprocalRIS_mul_eq_iff (X Y : Matrix (Fin M) (Fin K) ℂ) :
    (∃ Θ ∈ reciprocalRIS M, Θ * X = Y) ↔
      Xᴴ * X = Yᴴ * Y ∧ (Xᵀ * Y).IsSymm := by
  constructor
  · rintro ⟨Θ, hΘ, rfl⟩
    obtain ⟨hΘ_unit, hΘ_symm⟩ := mem_reciprocalRIS_iff.mp hΘ
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Xᴴ, hΘ_unit,
        Matrix.mul_one]
    · rw [Matrix.IsSymm, ← Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hΘ_symm.eq, Matrix.mul_assoc]
  · rintro ⟨hXY_gram, hXY_symm⟩
    classical
    let a : Fin K → EuclideanSpace ℂ (Fin M) := conjColVec X
    let b : Fin K → EuclideanSpace ℂ (Fin M) := colVec Y
    let u : Fin K ⊕ Fin K → EuclideanSpace ℂ (Fin M) := Sum.elim a b
    let v : Fin K ⊕ Fin K → EuclideanSpace ℂ (Fin M) := Sum.elim b a
    have hinner_swap : ∀ p q : Fin K ⊕ Fin K, ⟪u p, u q⟫ = ⟪v q, v p⟫ := by
      rintro (k₁ | k₁) (k₂ | k₂)
      · simp only [u, v, Sum.elim_inl]
        rw [inner_conjColVec, inner_colVec, hXY_gram]
      · simp only [u, v, Sum.elim_inl, Sum.elim_inr]
        rw [inner_conjColVec_colVec, inner_conjColVec_colVec]
        exact (congrFun (congrFun hXY_symm.eq k₁) k₂).symm
      · simp only [u, v, Sum.elim_inl, Sum.elim_inr]
        rw [inner_colVec_conjColVec, inner_colVec_conjColVec]
        exact congrArg star (congrFun (congrFun hXY_symm.eq k₁) k₂)
      · simp only [u, v, Sum.elim_inr]
        rw [inner_colVec, inner_conjColVec, hXY_gram]
    have hinner_uv_symm : ∀ p q : Fin K ⊕ Fin K, ⟪u p, v q⟫ = ⟪u q, v p⟫ := by
      rintro (k₁ | k₁) (k₂ | k₂)
      · simp only [u, v, Sum.elim_inl]
        rw [inner_conjColVec_colVec, inner_conjColVec_colVec]
        exact (congrFun (congrFun hXY_symm.eq k₁) k₂).symm
      · simp only [u, v, Sum.elim_inl, Sum.elim_inr]
        rw [inner_conjColVec, inner_colVec, hXY_gram]
      · simp only [u, v, Sum.elim_inl, Sum.elim_inr]
        rw [inner_colVec, inner_conjColVec, hXY_gram]
      · simp only [u, v, Sum.elim_inr]
        rw [inner_colVec_conjColVec, inner_colVec_conjColVec]
        exact congrArg star (congrFun (congrFun hXY_symm.eq k₁) k₂)
    let W : Submodule ℂ (EuclideanSpace ℂ (Fin M)) := Submodule.span ℂ (Set.range u)
    have hv_mem : ∀ p : Fin K ⊕ Fin K, v p ∈ W := by
      rintro (k | k)
      · exact Submodule.subset_span ⟨Sum.inr k, rfl⟩
      · exact Submodule.subset_span ⟨Sum.inl k, rfl⟩
    have hsum_v_mem : ∀ c : Fin K ⊕ Fin K → ℂ, ∑ p, star (c p) • v p ∈ W :=
      fun c ↦ Submodule.sum_mem W fun p _ ↦ W.smul_mem (star (c p)) (hv_mem p)
    have hmem_W : ∀ w : W, ∃ c : Fin K ⊕ Fin K → ℂ, ∑ p, c p • u p = w.1 :=
      fun w ↦ Submodule.mem_span_range_iff_exists_fun ℂ |>.mp w.2
    let σ_W : W → W := fun w ↦ ⟨∑ p, star ((hmem_W w).choose p) • v p, hsum_v_mem _⟩
    have hσ_W_spec : ∀ (w : W) (c : Fin K ⊕ Fin K → ℂ), ∑ p, c p • u p = w.1 →
        (σ_W w).1 = ∑ p, star (c p) • v p := by
      intro w c hc
      exact sum_conj_smul_eq_of_sum_smul_eq hinner_swap
        ((hmem_W w).choose_spec.trans hc.symm)
    have hσ_W_add : ∀ w₁ w₂ : W, σ_W (w₁ + w₂) = σ_W w₁ + σ_W w₂ := by
      intro w₁ w₂
      apply Subtype.ext
      have h₁ := (hmem_W w₁).choose_spec
      have h₂ := (hmem_W w₂).choose_spec
      rw [hσ_W_spec (w₁ + w₂) (fun p ↦ (hmem_W w₁).choose p + (hmem_W w₂).choose p)]
      · simp only [star_add, add_smul, Finset.sum_add_distrib]
        rfl
      · simp only [add_smul, Finset.sum_add_distrib, h₁, h₂, Submodule.coe_add]
    have hσ_W_smul : ∀ (α : ℂ) (w : W), σ_W (α • w) = star α • σ_W w := by
      intro α w
      apply Subtype.ext
      have h₁ := (hmem_W w).choose_spec
      rw [hσ_W_spec (α • w) (fun p ↦ α * (hmem_W w).choose p)]
      · simp only [star_mul', mul_smul, ← Finset.smul_sum]
        rfl
      · simp only [mul_smul, ← Finset.smul_sum, h₁, Submodule.coe_smul]
    have hσ_W_inner : ∀ w₁ w₂ : W,
        ⟪(σ_W w₁ : EuclideanSpace ℂ (Fin M)), (σ_W w₂ : EuclideanSpace ℂ (Fin M))⟫ =
          ⟪(w₂ : EuclideanSpace ℂ (Fin M)), (w₁ : EuclideanSpace ℂ (Fin M))⟫ := by
      intro w₁ w₂
      let c₁ := (hmem_W w₁).choose
      let c₂ := (hmem_W w₂).choose
      have hc₁ : (σ_W w₁ : EuclideanSpace ℂ (Fin M)) = ∑ p, star (c₁ p) • v p := rfl
      have hc₂ : (σ_W w₂ : EuclideanSpace ℂ (Fin M)) = ∑ p, star (c₂ p) • v p := rfl
      have hw₁ : (w₁ : EuclideanSpace ℂ (Fin M)) = ∑ p, c₁ p • u p :=
        (hmem_W w₁).choose_spec.symm
      have hw₂ : (w₂ : EuclideanSpace ℂ (Fin M)) = ∑ p, c₂ p • u p :=
        (hmem_W w₂).choose_spec.symm
      rw [hc₁, hc₂, hw₁, hw₂, inner_sum_conj_smul_eq_of_inner_swap hinner_swap]
    have hσ_W_symm : ∀ w₁ w₂ : W,
        ⟪(w₁ : EuclideanSpace ℂ (Fin M)), (σ_W w₂ : EuclideanSpace ℂ (Fin M))⟫ =
          ⟪(w₂ : EuclideanSpace ℂ (Fin M)), (σ_W w₁ : EuclideanSpace ℂ (Fin M))⟫ := by
      intro w₁ w₂
      let c₁ := (hmem_W w₁).choose
      let c₂ := (hmem_W w₂).choose
      have hc₁ : (σ_W w₁ : EuclideanSpace ℂ (Fin M)) = ∑ p, star (c₁ p) • v p := rfl
      have hc₂ : (σ_W w₂ : EuclideanSpace ℂ (Fin M)) = ∑ p, star (c₂ p) • v p := rfl
      have hw₁ : (w₁ : EuclideanSpace ℂ (Fin M)) = ∑ p, c₁ p • u p :=
        (hmem_W w₁).choose_spec.symm
      have hw₂ : (w₂ : EuclideanSpace ℂ (Fin M)) = ∑ p, c₂ p • u p :=
        (hmem_W w₂).choose_spec.symm
      rw [hc₁, hc₂, hw₁, hw₂]
      simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.star_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hinner_uv_symm p q]
      ring
    have hσ_W_gen : ∀ k : Fin K,
        (σ_W ⟨a k, Submodule.subset_span ⟨Sum.inl k, rfl⟩⟩).1 = b k := by
      intro k
      let w : W := ⟨a k, Submodule.subset_span ⟨Sum.inl k, rfl⟩⟩
      have hsingle : ∑ p : Fin K ⊕ Fin K,
          (Pi.single (Sum.inl k) (1 : ℂ) : Fin K ⊕ Fin K → ℂ) p • u p = w.1 := by
        rw [Finset.sum_eq_single (Sum.inl k)]
        · simp [w, u]
        · intro p _ hp; simp [Pi.single_eq_of_ne hp]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hσ_W_spec w _ hsingle]
      rw [Finset.sum_eq_single (Sum.inl k)]
      · simp [v]
      · intro p _ hp; simp [Pi.single_eq_of_ne hp]
      · intro h; exact (h (Finset.mem_univ _)).elim
    let e_orth : Wᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ Wᗮ)) :=
      (stdOrthonormalBasis ℂ Wᗮ).repr
    let σ_orth : Wᗮ → Wᗮ := fun z ↦ e_orth.symm (euclidConj (e_orth z))
    have hσ_orth_add : ∀ z₁ z₂ : Wᗮ, σ_orth (z₁ + z₂) = σ_orth z₁ + σ_orth z₂ := by
      intro z₁ z₂
      simp [σ_orth, euclidConj_add]
    have hσ_orth_smul : ∀ (α : ℂ) (z : Wᗮ), σ_orth (α • z) = star α • σ_orth z := by
      intro α z
      simp [σ_orth, euclidConj_smul]
    have hσ_orth_inner : ∀ z₁ z₂ : Wᗮ,
        ⟪(σ_orth z₁ : EuclideanSpace ℂ (Fin M)), (σ_orth z₂ : EuclideanSpace ℂ (Fin M))⟫ =
          ⟪(z₂ : EuclideanSpace ℂ (Fin M)), (z₁ : EuclideanSpace ℂ (Fin M))⟫ := by
      intro z₁ z₂
      change ⟪σ_orth z₁, σ_orth z₂⟫ = ⟪z₂, z₁⟫
      simp [σ_orth, inner_euclidConj_euclidConj]
    have hσ_orth_symm : ∀ z₁ z₂ : Wᗮ,
        ⟪(z₁ : EuclideanSpace ℂ (Fin M)), (σ_orth z₂ : EuclideanSpace ℂ (Fin M))⟫ =
          ⟪(z₂ : EuclideanSpace ℂ (Fin M)), (σ_orth z₁ : EuclideanSpace ℂ (Fin M))⟫ := by
      intro z₁ z₂
      change ⟪z₁, σ_orth z₂⟫ = ⟪z₂, σ_orth z₁⟫
      have h₁ : ⟪z₁, e_orth.symm (euclidConj (e_orth z₂))⟫ =
          ⟪e_orth z₁, euclidConj (e_orth z₂)⟫ := by
        rw [← e_orth.inner_map_map, e_orth.apply_symm_apply]
      have h₂ : ⟪z₂, e_orth.symm (euclidConj (e_orth z₁))⟫ =
          ⟪e_orth z₂, euclidConj (e_orth z₁)⟫ := by
        rw [← e_orth.inner_map_map, e_orth.apply_symm_apply]
      rw [h₁, h₂, inner_euclidConj_symm]
    let σ : EuclideanSpace ℂ (Fin M) → EuclideanSpace ℂ (Fin M) := fun x ↦
      (σ_W (W.orthogonalProjectionOnto x) : EuclideanSpace ℂ (Fin M)) +
        (σ_orth (Wᗮ.orthogonalProjectionOnto x) : EuclideanSpace ℂ (Fin M))
    have hσ_add : ∀ x y : EuclideanSpace ℂ (Fin M), σ (x + y) = σ x + σ y := by
      intro x y
      simp only [σ, map_add, hσ_W_add, hσ_orth_add, Submodule.coe_add]
      abel
    have hσ_smul : ∀ (α : ℂ) (x : EuclideanSpace ℂ (Fin M)), σ (α • x) = star α • σ x := by
      intro α x
      simp only [σ, map_smul, hσ_W_smul, hσ_orth_smul, Submodule.coe_smul, smul_add]
    have hσ_sum : ∀ (s : Finset (Fin M)) (f : Fin M → ℂ)
        (g : Fin M → EuclideanSpace ℂ (Fin M)),
        σ (∑ r ∈ s, f r • g r) = ∑ r ∈ s, star (f r) • σ (g r) := by
      intro s f g
      induction s using Finset.cons_induction with
      | empty =>
        have h0 : σ 0 = 0 := by simpa using hσ_smul 0 0
        simp [h0]
      | cons r s hr ih =>
        rw [Finset.sum_cons, Finset.sum_cons, hσ_add, hσ_smul, ih]
    have hσ_inner : ∀ x y : EuclideanSpace ℂ (Fin M), ⟪σ x, σ y⟫ = ⟪y, x⟫ := by
      intro x y
      dsimp only [σ]
      have horth₁ : ⟪(σ_W (W.orthogonalProjectionOnto x) : EuclideanSpace ℂ (Fin M)),
          (σ_orth (Wᗮ.orthogonalProjectionOnto y) : EuclideanSpace ℂ (Fin M))⟫ = 0 :=
        (W.mem_orthogonal _).1 (σ_orth _).2 _ (σ_W _).2
      have horth₂ : ⟪(σ_orth (Wᗮ.orthogonalProjectionOnto x) : EuclideanSpace ℂ (Fin M)),
          (σ_W (W.orthogonalProjectionOnto y) : EuclideanSpace ℂ (Fin M))⟫ = 0 :=
        inner_eq_zero_symm.mp <| (W.mem_orthogonal _).1 (σ_orth _).2 _ (σ_W _).2
      simp only [inner_add_left, inner_add_right, horth₁, horth₂, add_zero, zero_add]
      rw [hσ_W_inner, hσ_orth_inner]
      exact orthogonal_decomp_inner W y x
    have hσ_symm : ∀ x y : EuclideanSpace ℂ (Fin M), ⟪x, σ y⟫ = ⟪y, σ x⟫ := by
      intro x y
      have hdecomp : ∀ u v : EuclideanSpace ℂ (Fin M),
          ⟪u, σ v⟫ =
            ⟪(W.orthogonalProjectionOnto u : EuclideanSpace ℂ (Fin M)),
              (σ_W (W.orthogonalProjectionOnto v) : EuclideanSpace ℂ (Fin M))⟫ +
            ⟪(Wᗮ.orthogonalProjectionOnto u : EuclideanSpace ℂ (Fin M)),
              (σ_orth (Wᗮ.orthogonalProjectionOnto v) : EuclideanSpace ℂ (Fin M))⟫ := by
        intro u v
        conv_lhs => rw [(W.starProjection_add_starProjection_orthogonal u).symm]
        dsimp only [σ]
        have h1 : ⟪W.starProjection u,
            (σ_orth (Wᗮ.orthogonalProjectionOnto v) : EuclideanSpace ℂ (Fin M))⟫ = 0 :=
          (W.mem_orthogonal _).1 (σ_orth _).2 _ (W.starProjection_apply_mem u)
        have h2 : ⟪Wᗮ.starProjection u,
            (σ_W (W.orthogonalProjectionOnto v) : EuclideanSpace ℂ (Fin M))⟫ = 0 :=
          inner_eq_zero_symm.mp <|
            (W.mem_orthogonal _).1 (Wᗮ.starProjection_apply_mem u) _ (σ_W _).2
        simp only [inner_add_left, inner_add_right, h1, h2, add_zero, zero_add,
          Submodule.coe_orthogonalProjectionOnto_apply]
      rw [hdecomp x y, hdecomp y x, hσ_W_symm, hσ_orth_symm]
    have hσ_a : ∀ k : Fin K, σ (a k) = b k := by
      intro k
      have hmem : a k ∈ W := Submodule.subset_span ⟨Sum.inl k, rfl⟩
      dsimp only [σ]
      have hp₁ : W.orthogonalProjectionOnto (a k) = ⟨a k, hmem⟩ :=
        W.orthogonalProjectionOnto_mem_subspace_eq_self ⟨a k, hmem⟩
      have hp₂ : Wᗮ.orthogonalProjectionOnto (a k) = 0 :=
        Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hmem
      have h0 : σ_orth 0 = 0 := by simpa using hσ_orth_smul 0 0
      rw [hp₁, hp₂, h0, Submodule.coe_zero, add_zero]
      exact hσ_W_gen k
    let δ : Fin M → EuclideanSpace ℂ (Fin M) := fun j ↦ EuclideanSpace.single j (1 : ℂ)
    let Θ : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun i j ↦ (σ (δ j)).ofLp i
    have hΘ_entry : ∀ i j : Fin M, Θ i j = ⟪δ i, σ (δ j)⟫ := by
      intro i j
      rw [inner_single_one_left]
      rfl
    refine ⟨Θ, mem_reciprocalRIS_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Θ, Matrix.of_apply]
      rw [sum_star_ofLp_mul_ofLp, hσ_inner, inner_single_one_single_one]
      simp [Matrix.one_apply, eq_comm]
    · ext i j
      rw [Matrix.transpose_apply, hΘ_entry j i, hΘ_entry i j, hσ_symm]
    · ext i k
      have hk := congrArg (fun w : EuclideanSpace ℂ (Fin M) ↦ w.ofLp i) (hσ_a k)
      dsimp only [a, b] at hk
      rw [conjColVec_eq_sum_single X k, hσ_sum] at hk
      simp only [star_star, colVec] at hk
      rw [ofLp_sum_smul (fun r ↦ X r k) (fun r ↦ σ (δ r)) i] at hk
      exact hk

/-- Single-vector ($K = 1$) specialization of Lemma 2 (lines 307–308 of the paper): for vectors
$\mathbf{x}, \mathbf{y} \in \mathbb{C}^M$, the symmetry condition $\mathbf{x}^T \mathbf{y} =
(\mathbf{x}^T \mathbf{y})^T$ holds automatically, so there exists $\mathbf{\Theta} \in \mathcal{S}$
with $\mathbf{\Theta} \mathbf{x} = \mathbf{y}$ if and only if
$\mathbf{x}^H \mathbf{x} = \mathbf{y}^H \mathbf{y}$ (exactly as for $\mathcal{U}$). -/
theorem exists_mem_reciprocalRIS_mulVec_eq_iff (x y : Fin M → ℂ) :
    (∃ Θ ∈ reciprocalRIS M, Θ *ᵥ x = y) ↔ star x ⬝ᵥ x = star y ⬝ᵥ y := by
  let X : Matrix (Fin M) (Fin 1) ℂ := Matrix.of fun i _ ↦ x i
  let Y : Matrix (Fin M) (Fin 1) ℂ := Matrix.of fun i _ ↦ y i
  have hiff := exists_mem_reciprocalRIS_mul_eq_iff X Y
  have hmul : ∀ Θ : Matrix (Fin M) (Fin M) ℂ, Θ * X = Y ↔ Θ *ᵥ x = y := by
    intro Θ
    simp [X, Y, ← Matrix.ext_iff, funext_iff, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hgram : Xᴴ * X = Yᴴ * Y ↔ star x ⬝ᵥ x = star y ⬝ᵥ y := by
    simp [X, Y, ← Matrix.ext_iff, Matrix.mul_apply, dotProduct]
  have hsymm : (Xᵀ * Y).IsSymm := by
    ext i j
    fin_cases i; fin_cases j
    rfl
  simpa [hmul, hgram, hsymm] using hiff

/-- Euclidean-norm form of the $K = 1$ specialization of Lemma 2 (lines 307–308): a symmetric
unitary $\mathbf{\Theta} \in \mathcal{S}$ maps $\mathbf{x}$ to $\mathbf{y}$ if and only if
$\|\mathbf{x}\| = \|\mathbf{y}\|$. -/
theorem exists_mem_reciprocalRIS_mulVec_eq_iff_norm_eq (x y : Fin M → ℂ) :
    (∃ Θ ∈ reciprocalRIS M, Θ *ᵥ x = y) ↔ ‖WithLp.toLp 2 x‖ = ‖WithLp.toLp 2 y‖ :=
  (exists_mem_reciprocalRIS_mulVec_eq_iff x y).trans (star_dotProduct_self_eq_iff_norm_eq x y)

/-- Explicit $2 \times 2$ witness for the discussion following Lemma 2 (lines 309–310 of the paper):
for $M = K = 2$, there exist matrices $\mathbf{X}, \mathbf{Y} \in \mathbb{C}^{2 \times 2}$ whose
columns are orthonormal ($\mathbf{X}^H \mathbf{X} = \mathbf{Y}^H \mathbf{Y} = \mathbf{I}_2$), so
that a non-reciprocal RIS $\mathbf{\Theta} \in \mathcal{U}$ satisfies
$\mathbf{\Theta} \mathbf{X} = \mathbf{Y}$, yet $\mathbf{X}^T \mathbf{Y}$ is not symmetric and hence
no reciprocal RIS $\mathbf{\Theta} \in \mathcal{S}$ can satisfy
$\mathbf{\Theta} \mathbf{X} = \mathbf{Y}$. -/
theorem exists_orthogonal_cols_nonReciprocal_not_reciprocal :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      Xᴴ * X = 1 ∧ Yᴴ * Y = 1 ∧
      (∃ Θ ∈ nonReciprocalRIS 2, Θ * X = Y) ∧
      ¬(∃ Θ ∈ reciprocalRIS 2, Θ * X = Y) := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Y : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  have hX : Xᴴ * X = 1 := by simp [X]
  have hY : Yᴴ * Y = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Y, Matrix.mul_apply]
  have hnot_symm : ¬(Xᵀ * Y).IsSymm := by
    intro h
    have h01 := congrFun (congrFun h.eq 0) 1
    simp [X, Y, Matrix.transpose_one] at h01
    norm_num at h01
  refine ⟨X, Y, hX, hY, ?_, ?_⟩
  · rw [exists_mem_nonReciprocalRIS_mul_eq_iff, hX, hY]
  · rw [exists_mem_reciprocalRIS_mul_eq_iff]
    exact fun h ↦ hnot_symm h.2

end MatrixCharacterizationLemmas

end Papers.arxiv_2610_30896
