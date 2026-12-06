module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangpu Guo, Xiang-Gen Xia, "Moving Target
   SAR Imaging Using Planar Arrays And Multidimensional Chinese Remainder Theorem (MD-CRT)--Part
   II: Two Subarray Designs", arXiv:2606.14911 (v1), https://arxiv.org/abs/2606.14911v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Definitions for Two-Subarray Planar SAR MD-CRT

This module defines the mathematical objects from Sections II and III of Guo and Xia
(`arXiv:2606.14911v1`): fundamental parallelepipeds $\mathcal{N}(\mathbf{A})$ of nonsingular
matrices, integer matrix congruences, left divisibility, least common right multiples
($\mathrm{lcrm}$), greatest common left divisors ($\mathrm{gcld}$), lattice minimum nonzero
$\ell_\infty$-distance $\lambda_{\mathcal{L}(\mathbf{G})}$, componentwise nearest-integer
rounding, the two-subarray planar SAR signal model, matrix moduli $\mathbf{N}_j$, scaling
factors $\beta_j$, quantization and noisy remainder error vectors, and the common-scaling
condition $\beta_1 = \beta_2$.

## Main declarations

- `Papers.arxiv_2606_14911.fpdSet`, `Papers.arxiv_2606_14911.fpdIntSet`: fundamental
  parallelepipeds of real and integer square matrices.
- `Papers.arxiv_2606_14911.MatrixCongruent`: vector congruence modulo an integer matrix.
- `Papers.arxiv_2606_14911.LeftMatrixDvd`, `Papers.arxiv_2606_14911.IsLcrm`,
  `Papers.arxiv_2606_14911.IsGcld`: left matrix divisibility, least common right multiple,
  and greatest common left divisor over $\mathbb{Z}$.
- `Papers.arxiv_2606_14911.intLatticeSet`, `Papers.arxiv_2606_14911.minLatticeLinfDist`:
  integer matrix column lattice and its minimum nonzero $\ell_\infty$-distance.
- `Papers.arxiv_2606_14911.vecRound`, `Papers.arxiv_2606_14911.quantError`: componentwise
  nearest-integer rounding and quantization residual.
- `Papers.arxiv_2606_14911.sarSignal2D`, `Papers.arxiv_2606_14911.targetParamVec`,
  `Papers.arxiv_2606_14911.subarrayModulus`, `Papers.arxiv_2606_14911.freqVec`,
  `Papers.arxiv_2606_14911.scalingFactor`, `Papers.arxiv_2606_14911.CommonScalingCondition`:
  two-subarray planar SAR signal, moduli, scaling factors, and common-scaling condition.

## Source correspondence

- `part2.tex`: Section II (`part2.tex:124–435`, Eq. (1)–(30)) and Section III
  (`part2.tex:436–580`, Eq. (31)–(42)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_14911

open Matrix

section LatticeAndMatrixDefs

variable {n : ℕ}

/-- Real-coordinate embedding of an integer vector in `Fin n → ℤ`. -/
@[nolint defsWithUnderscore]
def intVecToReal (k : Fin n → ℤ) : Fin n → ℝ := fun i ↦ (k i : ℝ)

/-- Fundamental parallelepiped $\mathcal{N}(\mathbf{A}) = \{\mathbf{k} \in \mathbb{Z}^n :
\mathbf{k} = \mathbf{A}\mathbf{x},\, \mathbf{x} \in [0,1)^n\}$ of a real square matrix. -/
@[nolint defsWithUnderscore]
def fpdSet (A : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℤ) :=
  {k | ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i < 1) ∧ intVecToReal k = A *ᵥ x}

/-- Fundamental parallelepiped $\mathcal{N}(\mathbf{N})$ of an integer square matrix. -/
@[nolint defsWithUnderscore]
def fpdIntSet (N : Matrix (Fin n) (Fin n) ℤ) : Set (Fin n → ℤ) :=
  fpdSet (N.map Int.cast)

/-- Integer vector congruence $\mathbf{a} \equiv \mathbf{b} \pmod{\mathbf{N}}$, meaning
$\mathbf{a} - \mathbf{b} = \mathbf{N}\mathbf{m}$ for some $\mathbf{m} \in \mathbb{Z}^n$. -/
@[nolint defsWithUnderscore]
def MatrixCongruent (N : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n → ℤ) : Prop :=
  ∃ m : Fin n → ℤ, a - b = N *ᵥ m

/-- Left divisibility $\mathbf{A} \mid_L \mathbf{B}$ of integer square matrices, meaning
$\mathbf{B} = \mathbf{A}\mathbf{Q}$ for some $\mathbf{Q} \in \mathbb{Z}^{n \times n}$. -/
@[nolint defsWithUnderscore]
def LeftMatrixDvd (A B : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ Q : Matrix (Fin n) (Fin n) ℤ, B = A * Q

/-- Predicate asserting that $\mathbf{R} \in \mathbb{Z}^{n \times n}$ is a least common right
multiple ($\mathrm{lcrm}$) of $\mathbf{N}_1$ and $\mathbf{N}_2$ with $\det(\mathbf{R}) \ne 0$. -/
@[nolint defsWithUnderscore]
def IsLcrm (N₁ N₂ R : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  R.det ≠ 0 ∧ LeftMatrixDvd N₁ R ∧ LeftMatrixDvd N₂ R ∧
    ∀ M : Matrix (Fin n) (Fin n) ℤ, LeftMatrixDvd N₁ M → LeftMatrixDvd N₂ M → LeftMatrixDvd R M

/-- Predicate asserting that $\mathbf{G} \in \mathbb{Z}^{n \times n}$ is a greatest common left
divisor ($\mathrm{gcld}$) of $\mathbf{N}_1$ and $\mathbf{N}_2$ with $\det(\mathbf{G}) \ne 0$. -/
@[nolint defsWithUnderscore]
def IsGcld (N₁ N₂ G : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  G.det ≠ 0 ∧ LeftMatrixDvd G N₁ ∧ LeftMatrixDvd G N₂ ∧
    ∀ D : Matrix (Fin n) (Fin n) ℤ, LeftMatrixDvd D N₁ → LeftMatrixDvd D N₂ → LeftMatrixDvd D G

/-- Integer lattice $\mathcal{L}(\mathbf{G}) = \{\mathbf{G}\mathbf{m} :
\mathbf{m} \in \mathbb{Z}^n\}$ generated by the columns of $\mathbf{G}$. -/
@[nolint defsWithUnderscore]
def intLatticeSet (G : Matrix (Fin n) (Fin n) ℤ) : Set (Fin n → ℤ) :=
  {v | ∃ m : Fin n → ℤ, v = G *ᵥ m}

/-- Minimum nonzero $\ell_\infty$-distance $\lambda_{\mathcal{L}(\mathbf{G})} =
\inf \{ \|\mathbf{v}\|_\infty : \mathbf{v} \in \mathcal{L}(\mathbf{G}),\, \mathbf{v} \ne 0 \}$
of the lattice generated by $\mathbf{G}$. -/
@[nolint defsWithUnderscore]
noncomputable def minLatticeLinfDist (G : Matrix (Fin n) (Fin n) ℤ) : ℝ :=
  sInf {r : ℝ | ∃ v ∈ intLatticeSet G, v ≠ 0 ∧ r = ‖intVecToReal v‖}

/-- Componentwise nearest-integer rounding $[\mathbf{v}] \in \mathbb{Z}^n$ of a real vector. -/
@[nolint defsWithUnderscore]
noncomputable def vecRound (v : Fin n → ℝ) : Fin n → ℤ :=
  fun i ↦ round (v i)

/-- Componentwise quantization residual $[\mathbf{v}] - \mathbf{v} \in \mathbb{R}^n$. -/
@[nolint defsWithUnderscore]
noncomputable def quantError (v : Fin n → ℝ) : Fin n → ℝ :=
  intVecToReal (vecRound v) - v

theorem intVecToReal_def (k : Fin n → ℤ) :
    intVecToReal k = fun i ↦ (k i : ℝ) := by
  rfl

@[simp]
theorem intVecToReal_apply (k : Fin n → ℤ) (i : Fin n) :
    intVecToReal k i = (k i : ℝ) := by
  rfl

@[simp]
theorem intVecToReal_zero : intVecToReal (0 : Fin n → ℤ) = 0 := by
  ext i
  simp

@[simp]
theorem intVecToReal_add (a b : Fin n → ℤ) :
    intVecToReal (a + b) = intVecToReal a + intVecToReal b := by
  ext i
  simp

@[simp]
theorem intVecToReal_sub (a b : Fin n → ℤ) :
    intVecToReal (a - b) = intVecToReal a - intVecToReal b := by
  ext i
  simp

@[simp]
theorem intVecToReal_neg (a : Fin n → ℤ) :
    intVecToReal (-a) = -intVecToReal a := by
  ext i
  simp

theorem intVecToReal_smul (c : ℤ) (a : Fin n → ℤ) :
    intVecToReal (c • a) = (c : ℝ) • intVecToReal a := by
  ext i
  simp

theorem intVecToReal_mulVec (A : Matrix (Fin n) (Fin n) ℤ) (m : Fin n → ℤ) :
    intVecToReal (A *ᵥ m) = (A.map Int.cast) *ᵥ intVecToReal m := by
  ext i
  simp [mulVec, dotProduct]

theorem fpdSet_def (A : Matrix (Fin n) (Fin n) ℝ) :
    fpdSet A = {k | ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i < 1) ∧ intVecToReal k = A *ᵥ x} := by
  rfl

@[simp]
theorem mem_fpdSet_iff {A : Matrix (Fin n) (Fin n) ℝ} {k : Fin n → ℤ} :
    k ∈ fpdSet A ↔ ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i < 1) ∧ intVecToReal k = A *ᵥ x := by
  rfl

theorem fpdIntSet_def (N : Matrix (Fin n) (Fin n) ℤ) :
    fpdIntSet N = fpdSet (N.map Int.cast) := by
  rfl

@[simp]
theorem mem_fpdIntSet_iff {N : Matrix (Fin n) (Fin n) ℤ} {k : Fin n → ℤ} :
    k ∈ fpdIntSet N ↔
      ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i < 1) ∧ intVecToReal k = (N.map Int.cast) *ᵥ x := by
  rfl

theorem matrixCongruent_def (N : Matrix (Fin n) (Fin n) ℤ) (a b : Fin n → ℤ) :
    MatrixCongruent N a b ↔ ∃ m : Fin n → ℤ, a - b = N *ᵥ m := by
  rfl

@[simp]
theorem matrixCongruent_refl (N : Matrix (Fin n) (Fin n) ℤ) (a : Fin n → ℤ) :
    MatrixCongruent N a a :=
  ⟨0, by simp⟩

theorem matrixCongruent_symm {N : Matrix (Fin n) (Fin n) ℤ} {a b : Fin n → ℤ}
    (h : MatrixCongruent N a b) : MatrixCongruent N b a := by
  rcases h with ⟨m, hm⟩
  refine ⟨-m, ?_⟩
  rw [← neg_sub, hm, mulVec_neg]

theorem matrixCongruent_trans {N : Matrix (Fin n) (Fin n) ℤ} {a b c : Fin n → ℤ}
    (hab : MatrixCongruent N a b) (hbc : MatrixCongruent N b c) :
    MatrixCongruent N a c := by
  rcases hab with ⟨m₁, hm₁⟩
  rcases hbc with ⟨m₂, hm₂⟩
  refine ⟨m₁ + m₂, ?_⟩
  have hsub : a - c = (a - b) + (b - c) := by abel
  rw [hsub, hm₁, hm₂, mulVec_add]

theorem leftMatrixDvd_def (A B : Matrix (Fin n) (Fin n) ℤ) :
    LeftMatrixDvd A B ↔ ∃ Q : Matrix (Fin n) (Fin n) ℤ, B = A * Q := by
  rfl

@[simp]
theorem leftMatrixDvd_refl (A : Matrix (Fin n) (Fin n) ℤ) :
    LeftMatrixDvd A A :=
  ⟨1, by simp⟩

theorem leftMatrixDvd_trans {A B C : Matrix (Fin n) (Fin n) ℤ}
    (hAB : LeftMatrixDvd A B) (hBC : LeftMatrixDvd B C) :
    LeftMatrixDvd A C := by
  rcases hAB with ⟨Q₁, rfl⟩
  rcases hBC with ⟨Q₂, rfl⟩
  exact ⟨Q₁ * Q₂, Matrix.mul_assoc A Q₁ Q₂⟩

theorem isLcrm_def (N₁ N₂ R : Matrix (Fin n) (Fin n) ℤ) :
    IsLcrm N₁ N₂ R ↔
      R.det ≠ 0 ∧ LeftMatrixDvd N₁ R ∧ LeftMatrixDvd N₂ R ∧
        ∀ M : Matrix (Fin n) (Fin n) ℤ,
          LeftMatrixDvd N₁ M → LeftMatrixDvd N₂ M → LeftMatrixDvd R M := by
  rfl

theorem isGcld_def (N₁ N₂ G : Matrix (Fin n) (Fin n) ℤ) :
    IsGcld N₁ N₂ G ↔
      G.det ≠ 0 ∧ LeftMatrixDvd G N₁ ∧ LeftMatrixDvd G N₂ ∧
        ∀ D : Matrix (Fin n) (Fin n) ℤ,
          LeftMatrixDvd D N₁ → LeftMatrixDvd D N₂ → LeftMatrixDvd D G := by
  rfl

theorem intLatticeSet_def (G : Matrix (Fin n) (Fin n) ℤ) :
    intLatticeSet G = {v | ∃ m : Fin n → ℤ, v = G *ᵥ m} := by
  rfl

@[simp]
theorem mem_intLatticeSet_iff {G : Matrix (Fin n) (Fin n) ℤ} {v : Fin n → ℤ} :
    v ∈ intLatticeSet G ↔ ∃ m : Fin n → ℤ, v = G *ᵥ m := by
  rfl

theorem zero_mem_intLatticeSet (G : Matrix (Fin n) (Fin n) ℤ) :
    (0 : Fin n → ℤ) ∈ intLatticeSet G :=
  ⟨0, by simp⟩

theorem add_mem_intLatticeSet {G : Matrix (Fin n) (Fin n) ℤ} {u v : Fin n → ℤ}
    (hu : u ∈ intLatticeSet G) (hv : v ∈ intLatticeSet G) :
    u + v ∈ intLatticeSet G := by
  rcases hu with ⟨m₁, rfl⟩
  rcases hv with ⟨m₂, rfl⟩
  exact ⟨m₁ + m₂, (mulVec_add G m₁ m₂).symm⟩

theorem sub_mem_intLatticeSet {G : Matrix (Fin n) (Fin n) ℤ} {u v : Fin n → ℤ}
    (hu : u ∈ intLatticeSet G) (hv : v ∈ intLatticeSet G) :
    u - v ∈ intLatticeSet G := by
  rcases hu with ⟨m₁, rfl⟩
  rcases hv with ⟨m₂, rfl⟩
  exact ⟨m₁ - m₂, (mulVec_sub G m₁ m₂).symm⟩

theorem minLatticeLinfDist_def (G : Matrix (Fin n) (Fin n) ℤ) :
    minLatticeLinfDist G =
      sInf {r : ℝ | ∃ v ∈ intLatticeSet G, v ≠ 0 ∧ r = ‖intVecToReal v‖} := by
  rfl

theorem vecRound_def (v : Fin n → ℝ) :
    vecRound v = fun i ↦ round (v i) := by
  rfl

@[simp]
theorem vecRound_apply (v : Fin n → ℝ) (i : Fin n) :
    vecRound v i = round (v i) := by
  rfl

theorem quantError_def (v : Fin n → ℝ) :
    quantError v = intVecToReal (vecRound v) - v := by
  rfl

@[simp]
theorem quantError_apply (v : Fin n → ℝ) (i : Fin n) :
    quantError v i = (round (v i) : ℝ) - v i := by
  rfl

end LatticeAndMatrixDefs

section PlanarSARDefs

/-- Antenna position $\mathbf{M}_j \mathbf{u} \in \mathbb{R}^2$ of the $\mathbf{u}$-th element
of the $j$-th planar subarray with generator matrix $\mathbf{M}_j \in \mathbb{R}^{2\times 2}$. -/
@[nolint defsWithUnderscore]
def antennaPosition (M : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℤ) : Fin 2 → ℝ :=
  M *ᵥ intVecToReal u

/-- Compensated subarray SAR signal $S_{\mathbf{u},j}(n) =
C_0 \exp(i \frac{2\pi}{R\lambda} (\mathbf{M}_j^\top \mathbf{g})^\top \mathbf{u})$ at the
shifted range-Doppler cell (`part2.tex:135–144`, Eq. (1)). -/
@[nolint defsWithUnderscore]
noncomputable def sarSignal2D (C₀ : ℂ) (R lam : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (g : Fin 2 → ℝ) (u : Fin 2 → ℤ) : ℂ :=
  C₀ * Complex.exp
    (Complex.I * ((2 * Real.pi / (R * lam) *
      dotProduct (Mᵀ *ᵥ g) (intVecToReal u) : ℝ) : ℂ))

/-- Unknown 2D parameter vector $\mathbf{g} = [-\Delta_{\mathrm{shift}}\Delta_x,\, z_0]^\top$
combining cross-range shift and target height (`part2.tex:156–163`, Eq. (2)). -/
@[nolint defsWithUnderscore]
def targetParamVec (deltaShift deltaX z₀ : ℝ) : Fin 2 → ℝ :=
  ![-deltaShift * deltaX, z₀]

/-- Associated 2D-DFT matrix modulus $\mathbf{N}_j = \alpha_j \mathrm{adj}(\mathbf{M}_j^\top)$
for subarray generator matrix $\mathbf{M}_j$ and scale $\alpha_j$ (`part2.tex:168–173`, Eq. (3)). -/
@[nolint defsWithUnderscore]
def subarrayModulus (alpha : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  alpha • Mᵀ.adjugate

/-- Normalized frequency vector
$\mathbf{f}_j = \frac{\alpha_j \det(\mathbf{M}_j)}{R\lambda}\mathbf{g}$ for the $j$-th planar
subarray (`part2.tex:176–181`, Eq. (4)). -/
@[nolint defsWithUnderscore]
noncomputable def freqVec (alpha R lam : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (g : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ((alpha * M.det) / (R * lam)) • g

/-- Subarray scaling factor $\beta_j = \frac{R\lambda}{\alpha_j \det(\mathbf{M}_j)}$ relating
$\mathbf{g} = \beta_j \mathbf{f}_j$ (`part2.tex:183–188`, Eq. (5)). -/
@[nolint defsWithUnderscore]
noncomputable def scalingFactor (alpha R lam : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (R * lam) / (alpha * M.det)

/-- Scaled integer matrix modulus $\mathbf{A}_j = k \beta_j \mathbf{N}_j$
(`part2.tex:283–288`, Eq. (14)). -/
@[nolint defsWithUnderscore]
def scaledModulus (k beta : ℝ) (N : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (k * beta) • N

/-- Scaled remainder vector $\mathbf{b}_j = k \beta_j \mathbf{r}_j$
(`part2.tex:289–293`, Eq. (14)). -/
@[nolint defsWithUnderscore]
def scaledRemainder (k beta : ℝ) (r : Fin 2 → ℤ) : Fin 2 → ℝ :=
  (k * beta) • intVecToReal r

/-- Rounded scaled parameter vector $\mathbf{x} = [k \mathbf{g}] \in \mathbb{Z}^2$
(`part2.tex:296–300`, Eq. (15)). -/
@[nolint defsWithUnderscore]
noncomputable def scaledTargetInt (k : ℝ) (g : Fin 2 → ℝ) : Fin 2 → ℤ :=
  vecRound (k • g)

/-- Rounding residual $\boldsymbol{\delta} = [k \mathbf{g}] - k \mathbf{g}$
(`part2.tex:301–304`, Eq. (15)). -/
@[nolint defsWithUnderscore]
noncomputable def targetQuantErr (k : ℝ) (g : Fin 2 → ℝ) : Fin 2 → ℝ :=
  quantError (k • g)

/-- Combined noiseless residual $\boldsymbol{\eta}_j = \boldsymbol{\delta} - k \beta_j \mathbf{e}_j$
(`part2.tex:317–321`, Eq. (18)). -/
@[nolint defsWithUnderscore]
noncomputable def combinedErrNoiseless (k beta : ℝ) (g e : Fin 2 → ℝ) : Fin 2 → ℝ :=
  targetQuantErr k g - (k * beta) • e

/-- Combined noisy residual $\tilde{\boldsymbol{\eta}}_j = \boldsymbol{\delta} -
k \beta_j \mathbf{e}_j - k \beta_j \Delta \mathbf{r}_j$ (`part2.tex:395–399`, Eq. (27)). -/
@[nolint defsWithUnderscore]
noncomputable def combinedErrNoisy (k beta : ℝ) (g e dr : Fin 2 → ℝ) : Fin 2 → ℝ :=
  targetQuantErr k g - (k * beta) • e - (k * beta) • dr

/-- Maximum absolute scaling factor $\beta_{\max} = \max\{|\beta_1|, |\beta_2|\}$
(`part2.tex:340–344`, Eq. (21)). -/
@[nolint defsWithUnderscore]
def betaMax (beta₁ beta₂ : ℝ) : ℝ :=
  max |beta₁| |beta₂|

/-- Common-scaling condition $\beta_1 = \beta_2$ for two planar subarrays
(`part2.tex:448–450`, Eq. (31)). -/
@[nolint defsWithUnderscore]
def CommonScalingCondition (alpha₁ alpha₂ R lam : ℝ)
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  scalingFactor alpha₁ R lam M₁ = scalingFactor alpha₂ R lam M₂

/-- Planar Euclidean distance between two points in $\mathbb{R}^2$. -/
@[nolint defsWithUnderscore]
noncomputable def planarDist (p q : Fin 2 → ℝ) : ℝ :=
  Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)

theorem antennaPosition_def (M : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℤ) :
    antennaPosition M u = M *ᵥ intVecToReal u := by
  rfl

theorem sarSignal2D_def (C₀ : ℂ) (R lam : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (g : Fin 2 → ℝ) (u : Fin 2 → ℤ) :
    sarSignal2D C₀ R lam M g u =
      C₀ * Complex.exp
        (Complex.I * ((2 * Real.pi / (R * lam) *
          dotProduct (Mᵀ *ᵥ g) (intVecToReal u) : ℝ) : ℂ)) := by
  rfl

theorem targetParamVec_def (deltaShift deltaX z₀ : ℝ) :
    targetParamVec deltaShift deltaX z₀ = ![-deltaShift * deltaX, z₀] := by
  rfl

@[simp]
theorem targetParamVec_zero (deltaShift deltaX z₀ : ℝ) :
    targetParamVec deltaShift deltaX z₀ 0 = -deltaShift * deltaX := by
  rfl

@[simp]
theorem targetParamVec_one (deltaShift deltaX z₀ : ℝ) :
    targetParamVec deltaShift deltaX z₀ 1 = z₀ := by
  rfl

theorem subarrayModulus_def (alpha : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    subarrayModulus alpha M = alpha • Mᵀ.adjugate := by
  rfl

theorem freqVec_def (alpha R lam : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ) :
    freqVec alpha R lam M g = ((alpha * M.det) / (R * lam)) • g := by
  rfl

theorem scalingFactor_def (alpha R lam : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    scalingFactor alpha R lam M = (R * lam) / (alpha * M.det) := by
  rfl

theorem scaledModulus_def (k beta : ℝ) (N : Matrix (Fin 2) (Fin 2) ℝ) :
    scaledModulus k beta N = (k * beta) • N := by
  rfl

theorem scaledRemainder_def (k beta : ℝ) (r : Fin 2 → ℤ) :
    scaledRemainder k beta r = (k * beta) • intVecToReal r := by
  rfl

theorem scaledTargetInt_def (k : ℝ) (g : Fin 2 → ℝ) :
    scaledTargetInt k g = vecRound (k • g) := by
  rfl

theorem targetQuantErr_def (k : ℝ) (g : Fin 2 → ℝ) :
    targetQuantErr k g = quantError (k • g) := by
  rfl

theorem combinedErrNoiseless_def (k beta : ℝ) (g e : Fin 2 → ℝ) :
    combinedErrNoiseless k beta g e = targetQuantErr k g - (k * beta) • e := by
  rfl

theorem combinedErrNoisy_def (k beta : ℝ) (g e dr : Fin 2 → ℝ) :
    combinedErrNoisy k beta g e dr = targetQuantErr k g - (k * beta) • e - (k * beta) • dr := by
  rfl

theorem betaMax_def (beta₁ beta₂ : ℝ) :
    betaMax beta₁ beta₂ = max |beta₁| |beta₂| := by
  rfl

theorem commonScalingCondition_def (alpha₁ alpha₂ R lam : ℝ)
    (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    CommonScalingCondition alpha₁ alpha₂ R lam M₁ M₂ ↔
      scalingFactor alpha₁ R lam M₁ = scalingFactor alpha₂ R lam M₂ := by
  rfl

theorem planarDist_def (p q : Fin 2 → ℝ) :
    planarDist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rfl

end PlanarSARDefs

end Papers.arxiv_2606_14911
