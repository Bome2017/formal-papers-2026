module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Semrl, "Order embeddings of real
   matrix domains", arXiv:2606.20126, https://arxiv.org/abs/2606.20126. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.PosDef

/-!
# Core Definitions for Order Embeddings of Real Matrix Domains

Canonical carriers and basic definitions for real symmetric matrices `S_n`, Loewner order,
strict positive-definite intervals, matrix domains, Möbius domains `W_A` and `U_A`, rank-one
projections `P_n^1`, and the extremal rank-one function `alpha(A, P; B)`.

## Main declarations

* `SymmetricMatrix`, `symmOf`: real symmetric `n × n` matrices
  `selfAdjoint (Matrix (Fin n) (Fin n) ℝ)`.
* `StrictlyLoewnerLT`, `OpenMatrixInterval`, `OpenUpperMatrixRay`, `OpenLowerMatrixRay`:
  positive-definite strict Loewner order `A < B` and open matrix intervals.
* `IsOrderEmbeddingOn`, `IsOrderIsoOn`, `IsMatrixDomain`: order embeddings, order isomorphisms,
  and open connected matrix domains.
* `domainW`, `domainU`, `eigCountBelowNegOne`, `psiMat`, `psiSymm`: the Möbius domain `W_A`,
  its zero component `U_A`, the eigenvalue stratification `Z_k` of `W_I`, and `ψ_A`.
* `IsRankOneProj`, `RankOneProj`, `rankOneProjOfUnitVec`, `alpha`: rank-one projections and
  the maximal rank-one step `α(A, P; B)`.
* `congruenceMat`, `mobiusMat`, `phiGLMat`: congruence and Möbius matrix actions.

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`):
* Section 1 (`Introduction`, lines 91–124): `SymmetricMatrix`, `StrictlyLoewnerLT`,
  `IsOrderEmbeddingOn`, `IsOrderIsoOn`, `IsMatrixDomain`, `domainW`, `domainU`,
  `eigCountBelowNegOne`, `psiMat`, `psiSymm`.
* Section 2 (`Preliminary results`, lines 148–220): `OpenMatrixInterval`,
  `OpenUpperMatrixRay`, `OpenLowerMatrixRay`, `IsRankOneProj`, `RankOneProj`,
  `rankOneProjOfUnitVec`, `alpha`.
* Section 2 & Section 3 (lines 964–975, 1159–1162): `congruenceMat`, `mobiusMat`, `phiGLMat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_20126

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace

section SymmetricMatrices

/-- The real vector space and Loewner-ordered space `S_n` of `n × n` real symmetric matrices,
realized as `selfAdjoint (Matrix (Fin n) (Fin n) ℝ)`. -/
abbrev SymmetricMatrix (n : ℕ) : Type :=
  selfAdjoint (Matrix (Fin n) (Fin n) ℝ)

/-- `SymmetricMatrix n` inherits the real normed-space structure from `Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable scoped instance instNormedSpaceSymmetricMatrix {n : ℕ} :
    NormedSpace ℝ (SymmetricMatrix n) where
  norm_smul_le a X := norm_smul_le a (X : Matrix (Fin n) (Fin n) ℝ)

/-- Construct an element of `SymmetricMatrix n` from a Hermitian real matrix. -/
def symmOf {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) : SymmetricMatrix n :=
  ⟨M, hM⟩

@[simp]
theorem coe_symmOf {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) :
    ((symmOf M hM : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) = M :=
  rfl

@[simp]
theorem symmOf_coe {n : ℕ} (A : SymmetricMatrix n) :
    symmOf (A : Matrix (Fin n) (Fin n) ℝ) A.2 = A :=
  Subtype.ext rfl

theorem ext_symm {n : ℕ} {A B : SymmetricMatrix n}
    (h : (A : Matrix (Fin n) (Fin n) ℝ) = (B : Matrix (Fin n) (Fin n) ℝ)) : A = B :=
  Subtype.ext h

@[simp]
theorem coe_one_symm {n : ℕ} :
    ((1 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  rfl

@[simp]
theorem coe_zero_symm {n : ℕ} :
    ((0 : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) = 0 :=
  rfl

@[simp]
theorem coe_add_symm {n : ℕ} (A B : SymmetricMatrix n) :
    ((A + B : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) = A + B :=
  rfl

@[simp]
theorem coe_sub_symm {n : ℕ} (A B : SymmetricMatrix n) :
    ((A - B : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) = A - B :=
  rfl

@[simp]
theorem coe_neg_symm {n : ℕ} (A : SymmetricMatrix n) :
    ((-A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) = -A :=
  rfl

@[simp]
theorem coe_smul_symm {n : ℕ} (c : ℝ) (A : SymmetricMatrix n) :
    ((c • A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
      c • (A : Matrix (Fin n) (Fin n) ℝ) :=
  rfl

theorem symm_isHermitian {n : ℕ} (A : SymmetricMatrix n) :
    (A : Matrix (Fin n) (Fin n) ℝ).IsHermitian :=
  A.2

theorem symm_isSymm {n : ℕ} (A : SymmetricMatrix n) :
    (A : Matrix (Fin n) (Fin n) ℝ).IsSymm :=
  (symm_isHermitian A).isSymm

theorem symm_le_iff {n : ℕ} {A B : SymmetricMatrix n} :
    A ≤ B ↔ ((B : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef :=
  Iff.rfl

/-- Strict Loewner order `A < B` in the sense of positive definiteness of `B - A`. -/
def StrictlyLoewnerLT {n : ℕ} (A B : SymmetricMatrix n) : Prop :=
  ((B : Matrix (Fin n) (Fin n) ℝ) - A).PosDef

theorem strictlyLoewnerLT_def {n : ℕ} (A B : SymmetricMatrix n) :
    StrictlyLoewnerLT A B = ((B : Matrix (Fin n) (Fin n) ℝ) - A).PosDef :=
  rfl

@[simp, grind =]
theorem strictlyLoewnerLT_iff {n : ℕ} {A B : SymmetricMatrix n} :
    StrictlyLoewnerLT A B ↔ ((B : Matrix (Fin n) (Fin n) ℝ) - A).PosDef :=
  Iff.rfl

theorem StrictlyLoewnerLT.le {n : ℕ} {A B : SymmetricMatrix n} (h : StrictlyLoewnerLT A B) :
    A ≤ B :=
  h.posSemidef

theorem StrictlyLoewnerLT.trans {n : ℕ} {A B C : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (hBC : StrictlyLoewnerLT B C) :
    StrictlyLoewnerLT A C := by
  rw [strictlyLoewnerLT_iff]
  have hsub : (C : Matrix (Fin n) (Fin n) ℝ) - A =
      ((C : Matrix (Fin n) (Fin n) ℝ) - B) + ((B : Matrix (Fin n) (Fin n) ℝ) - A) :=
    (sub_add_sub_cancel _ _ _).symm
  rw [hsub]
  exact hBC.add hAB

theorem StrictlyLoewnerLT.trans_le {n : ℕ} {A B C : SymmetricMatrix n}
    (hAB : StrictlyLoewnerLT A B) (hBC : B ≤ C) :
    StrictlyLoewnerLT A C := by
  rw [strictlyLoewnerLT_iff]
  have hsub : (C : Matrix (Fin n) (Fin n) ℝ) - A =
      ((C : Matrix (Fin n) (Fin n) ℝ) - B) + ((B : Matrix (Fin n) (Fin n) ℝ) - A) :=
    (sub_add_sub_cancel _ _ _).symm
  rw [hsub]
  exact Matrix.PosDef.posSemidef_add hBC hAB

theorem StrictlyLoewnerLT.le_trans {n : ℕ} {A B C : SymmetricMatrix n}
    (hAB : A ≤ B) (hBC : StrictlyLoewnerLT B C) :
    StrictlyLoewnerLT A C := by
  rw [strictlyLoewnerLT_iff]
  have hsub : (C : Matrix (Fin n) (Fin n) ℝ) - A =
      ((C : Matrix (Fin n) (Fin n) ℝ) - B) + ((B : Matrix (Fin n) (Fin n) ℝ) - A) :=
    (sub_add_sub_cancel _ _ _).symm
  rw [hsub]
  exact Matrix.PosDef.add_posSemidef hBC hAB

theorem StrictlyLoewnerLT.add_left {n : ℕ} {A B : SymmetricMatrix n}
    (h : StrictlyLoewnerLT A B) (C : SymmetricMatrix n) :
    StrictlyLoewnerLT (C + A) (C + B) := by
  simpa [strictlyLoewnerLT_iff, add_sub_add_left_eq_sub] using h

theorem StrictlyLoewnerLT.add_right {n : ℕ} {A B : SymmetricMatrix n}
    (h : StrictlyLoewnerLT A B) (C : SymmetricMatrix n) :
    StrictlyLoewnerLT (A + C) (B + C) := by
  simpa [strictlyLoewnerLT_iff, add_sub_add_right_eq_sub] using h

theorem StrictlyLoewnerLT.smul_pos {n : ℕ} {A B : SymmetricMatrix n}
    (h : StrictlyLoewnerLT A B) {c : ℝ} (hc : 0 < c) :
    StrictlyLoewnerLT (c • A) (c • B) := by
  rw [strictlyLoewnerLT_iff]
  have hsub : ((c • B : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) -
      ((c • A : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
      c • ((B : Matrix (Fin n) (Fin n) ℝ) - (A : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [coe_smul_symm, coe_smul_symm, smul_sub]
  rw [hsub]
  exact h.smul hc

theorem strictlyLoewnerLT_zero_one {n : ℕ} :
    StrictlyLoewnerLT (0 : SymmetricMatrix n) 1 := by
  rw [strictlyLoewnerLT_iff, coe_one_symm, coe_zero_symm, sub_zero]
  exact Matrix.PosDef.one

theorem isOpen_strictlyLoewnerLT_left {n : ℕ} (A : SymmetricMatrix n) :
    IsOpen {X : SymmetricMatrix n | StrictlyLoewnerLT A X} := by
  have hopen := Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin n) (𝕜 := ℝ)
  have hcont : Continuous (fun X : SymmetricMatrix n ↦ X - A) := continuous_id.sub continuous_const
  exact hopen.preimage hcont

theorem isOpen_strictlyLoewnerLT_right {n : ℕ} (B : SymmetricMatrix n) :
    IsOpen {X : SymmetricMatrix n | StrictlyLoewnerLT X B} := by
  have hopen := Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin n) (𝕜 := ℝ)
  have hcont : Continuous (fun X : SymmetricMatrix n ↦ B - X) := continuous_const.sub continuous_id
  exact hopen.preimage hcont

/-- Open matrix interval `(A, B) = {X ∈ S_n : A < X < B}` in the strict Loewner order. -/
def OpenMatrixInterval {n : ℕ} (A B : SymmetricMatrix n) : Set (SymmetricMatrix n) :=
  {X | StrictlyLoewnerLT A X ∧ StrictlyLoewnerLT X B}

theorem openMatrixInterval_def {n : ℕ} (A B : SymmetricMatrix n) :
    OpenMatrixInterval A B = {X | StrictlyLoewnerLT A X ∧ StrictlyLoewnerLT X B} :=
  rfl

@[simp, grind =]
theorem mem_openMatrixInterval_iff {n : ℕ} {A B X : SymmetricMatrix n} :
    X ∈ OpenMatrixInterval A B ↔ StrictlyLoewnerLT A X ∧ StrictlyLoewnerLT X B :=
  Iff.rfl

theorem isOpen_openMatrixInterval {n : ℕ} (A B : SymmetricMatrix n) :
    IsOpen (OpenMatrixInterval A B) :=
  (isOpen_strictlyLoewnerLT_left A).inter (isOpen_strictlyLoewnerLT_right B)

theorem openMatrixInterval_subset_Icc {n : ℕ} (A B : SymmetricMatrix n) :
    OpenMatrixInterval A B ⊆ Set.Icc A B :=
  fun _ hX ↦ ⟨hX.1.le, hX.2.le⟩

theorem nonempty_openMatrixInterval_iff {n : ℕ} {A B : SymmetricMatrix n} :
    (OpenMatrixInterval A B).Nonempty ↔ StrictlyLoewnerLT A B := by
  refine ⟨fun ⟨X, hAX, hXB⟩ ↦ hAX.trans hXB, fun hAB ↦ ?_⟩
  refine ⟨(1 / 2 : ℝ) • (A + B), ?_, ?_⟩
  · have h1 : (((1 / 2 : ℝ) • (A + B) : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) - A =
        (1 / 2 : ℝ) • ((B : Matrix (Fin n) (Fin n) ℝ) - A) := by
      ext i j; simp; ring
    rw [strictlyLoewnerLT_iff, h1]
    exact hAB.smul (by norm_num)
  · have h2 : (B : Matrix (Fin n) (Fin n) ℝ) -
        (((1 / 2 : ℝ) • (A + B) : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
        (1 / 2 : ℝ) • ((B : Matrix (Fin n) (Fin n) ℝ) - A) := by
      ext i j; simp; ring
    rw [strictlyLoewnerLT_iff, h2]
    exact hAB.smul (by norm_num)

/-- Open upper matrix ray `(A, ∞) = {X ∈ S_n : A < X}`. -/
def OpenUpperMatrixRay {n : ℕ} (A : SymmetricMatrix n) : Set (SymmetricMatrix n) :=
  {X | StrictlyLoewnerLT A X}

/-- Open lower matrix ray `(-∞, A) = {X ∈ S_n : X < A}`. -/
def OpenLowerMatrixRay {n : ℕ} (A : SymmetricMatrix n) : Set (SymmetricMatrix n) :=
  {X | StrictlyLoewnerLT X A}

@[simp, grind =]
theorem mem_openUpperMatrixRay_iff {n : ℕ} {A X : SymmetricMatrix n} :
    X ∈ OpenUpperMatrixRay A ↔ StrictlyLoewnerLT A X :=
  Iff.rfl

@[simp, grind =]
theorem mem_openLowerMatrixRay_iff {n : ℕ} {A X : SymmetricMatrix n} :
    X ∈ OpenLowerMatrixRay A ↔ StrictlyLoewnerLT X A :=
  Iff.rfl

end SymmetricMatrices

section OrderEmbeddingsAndDomains

/-- A map `φ : M → S_n` on a subset `M ⊂ S_n` is an **order embedding** if
`X ≤ Y ↔ φ X ≤ φ Y` for all `X, Y ∈ M`. -/
def IsOrderEmbeddingOn {n : ℕ} (M : Set (SymmetricMatrix n))
    (φ : M → SymmetricMatrix n) : Prop :=
  ∀ X Y : M, X ≤ Y ↔ φ X ≤ φ Y

theorem isOrderEmbeddingOn_def {n : ℕ} (M : Set (SymmetricMatrix n))
    (φ : M → SymmetricMatrix n) :
    IsOrderEmbeddingOn M φ = ∀ X Y : M, X ≤ Y ↔ φ X ≤ φ Y :=
  rfl

@[simp, grind =]
theorem isOrderEmbeddingOn_iff {n : ℕ} {M : Set (SymmetricMatrix n)}
    {φ : M → SymmetricMatrix n} :
    IsOrderEmbeddingOn M φ ↔ ∀ X Y : M, X ≤ Y ↔ φ X ≤ φ Y :=
  Iff.rfl

theorem IsOrderEmbeddingOn.injective {n : ℕ} {M : Set (SymmetricMatrix n)}
    {φ : M → SymmetricMatrix n} (hφ : IsOrderEmbeddingOn M φ) :
    Function.Injective φ := fun X Y hXY ↦
  le_antisymm ((hφ X Y).mpr hXY.le) ((hφ Y X).mpr hXY.ge)

/-- A map `φ : M → N` between subsets `M, N ⊂ S_n` is an **order isomorphism** if it is
bijective and preserves and reflects the Loewner order. -/
def IsOrderIsoOn {n : ℕ} (M N : Set (SymmetricMatrix n)) (φ : M → N) : Prop :=
  Function.Bijective φ ∧ ∀ X Y : M, X ≤ Y ↔ φ X ≤ φ Y

theorem isOrderIsoOn_def {n : ℕ} (M N : Set (SymmetricMatrix n)) (φ : M → N) :
    IsOrderIsoOn M N φ = (Function.Bijective φ ∧ ∀ X Y : M, X ≤ Y ↔ φ X ≤ φ Y) :=
  rfl

@[simp, grind =]
theorem isOrderIsoOn_iff {n : ℕ} {M N : Set (SymmetricMatrix n)} {φ : M → N} :
    IsOrderIsoOn M N φ ↔ Function.Bijective φ ∧ ∀ X Y : M, X ≤ Y ↔ φ X ≤ φ Y :=
  Iff.rfl

/-- A subset `U ⊂ S_n` is a **matrix domain** if it is open and connected (hence nonempty). -/
def IsMatrixDomain {n : ℕ} (U : Set (SymmetricMatrix n)) : Prop :=
  IsOpen U ∧ IsConnected U

theorem isMatrixDomain_def {n : ℕ} (U : Set (SymmetricMatrix n)) :
    IsMatrixDomain U = (IsOpen U ∧ IsConnected U) :=
  rfl

@[simp, grind =]
theorem isMatrixDomain_iff {n : ℕ} {U : Set (SymmetricMatrix n)} :
    IsMatrixDomain U ↔ IsOpen U ∧ IsConnected U :=
  Iff.rfl

theorem IsMatrixDomain.isOpen {n : ℕ} {U : Set (SymmetricMatrix n)} (hU : IsMatrixDomain U) :
    IsOpen U :=
  hU.1

theorem IsMatrixDomain.isConnected {n : ℕ} {U : Set (SymmetricMatrix n)} (hU : IsMatrixDomain U) :
    IsConnected U :=
  hU.2

theorem IsMatrixDomain.nonempty {n : ℕ} {U : Set (SymmetricMatrix n)} (hU : IsMatrixDomain U) :
    U.Nonempty :=
  hU.2.nonempty

theorem IsMatrixDomain.isPathConnected {n : ℕ} {U : Set (SymmetricMatrix n)}
    (hU : IsMatrixDomain U) : IsPathConnected U :=
  (hU.1.isConnected_iff_isPathConnected).mp hU.2

end OrderEmbeddingsAndDomains

section MobiusDomains

/-- For `A ∈ S_n`, `domainW A` is `W_A = {X ∈ S_n : X * A + 1 is invertible}`. -/
def domainW {n : ℕ} (A : SymmetricMatrix n) : Set (SymmetricMatrix n) :=
  {X : SymmetricMatrix n | IsUnit ((X : Matrix (Fin n) (Fin n) ℝ) * A + 1)}

theorem domainW_def {n : ℕ} (A : SymmetricMatrix n) :
    domainW A = {X : SymmetricMatrix n | IsUnit ((X : Matrix (Fin n) (Fin n) ℝ) * A + 1)} :=
  rfl

@[simp, grind =]
theorem mem_domainW_iff {n : ℕ} {A X : SymmetricMatrix n} :
    X ∈ domainW A ↔ IsUnit ((X : Matrix (Fin n) (Fin n) ℝ) * A + 1) :=
  Iff.rfl

theorem zero_mem_domainW {n : ℕ} (A : SymmetricMatrix n) :
    (0 : SymmetricMatrix n) ∈ domainW A := by
  simp

theorem isOpen_domainW {n : ℕ} (A : SymmetricMatrix n) :
    IsOpen (domainW A) := by
  have heq : domainW A =
      {X : SymmetricMatrix n |
        ((X : Matrix (Fin n) (Fin n) ℝ) * (A : Matrix (Fin n) (Fin n) ℝ) + 1).det ≠ 0} := by
    ext X
    simp [mem_domainW_iff, Matrix.isUnit_iff_isUnit_det]
  rw [heq]
  have hcont : Continuous (fun X : SymmetricMatrix n ↦
      ((X : Matrix (Fin n) (Fin n) ℝ) * (A : Matrix (Fin n) (Fin n) ℝ) + 1).det) :=
    Continuous.matrix_det ((continuous_subtype_val.mul continuous_const).add continuous_const)
  exact isOpen_ne.preimage hcont

/-- For `A ∈ S_n`, `domainU A` is `U_A`, the connected component of `0` in `W_A`. -/
noncomputable def domainU {n : ℕ} (A : SymmetricMatrix n) : Set (SymmetricMatrix n) :=
  connectedComponentIn (domainW A) 0

theorem domainU_def {n : ℕ} (A : SymmetricMatrix n) :
    domainU A = connectedComponentIn (domainW A) 0 :=
  rfl

theorem zero_mem_domainU {n : ℕ} (A : SymmetricMatrix n) :
    (0 : SymmetricMatrix n) ∈ domainU A :=
  mem_connectedComponentIn (zero_mem_domainW A)

theorem domainU_subset_domainW {n : ℕ} (A : SymmetricMatrix n) :
    domainU A ⊆ domainW A :=
  connectedComponentIn_subset (domainW A) 0

theorem isOpen_domainU {n : ℕ} (A : SymmetricMatrix n) :
    IsOpen (domainU A) :=
  (isOpen_domainW A).connectedComponentIn

theorem isMatrixDomain_domainU {n : ℕ} (A : SymmetricMatrix n) :
    IsMatrixDomain (domainU A) :=
  ⟨isOpen_domainU A, ⟨⟨0, zero_mem_domainU A⟩, isPreconnected_connectedComponentIn⟩⟩

@[simp]
theorem domainW_zero {n : ℕ} :
    domainW (0 : SymmetricMatrix n) = Set.univ := by
  ext X; simp

@[simp]
theorem domainU_zero {n : ℕ} :
    domainU (0 : SymmetricMatrix n) = Set.univ := by
  rw [domainU_def, domainW_zero, connectedComponentIn_univ]
  exact PreconnectedSpace.connectedComponent_eq_univ _

/-- The subset `Z_k ⊂ S_n` of symmetric matrices having exactly `k` eigenvalues strictly less
than `-1` and `n - k` eigenvalues strictly greater than `-1`. -/
def eigCountBelowNegOne (n k : ℕ) : Set (SymmetricMatrix n) :=
  {X : SymmetricMatrix n | (∀ i : Fin n, (symm_isHermitian X).eigenvalues i ≠ -1) ∧
    Nat.card {i : Fin n // (symm_isHermitian X).eigenvalues i < -1} = k}

theorem mem_domainW_one_iff_eigenvalues_ne_neg_one {n : ℕ} (X : SymmetricMatrix n) :
    X ∈ domainW (1 : SymmetricMatrix n) ↔
      ∀ i : Fin n, (symm_isHermitian X).eigenvalues i ≠ -1 := by
  rw [mem_domainW_iff, coe_one_symm, mul_one, Matrix.isUnit_iff_isUnit_det]
  have hdet : ((X : Matrix (Fin n) (Fin n) ℝ) + 1).det =
      ∏ i : Fin n, ((symm_isHermitian X).eigenvalues i + 1) := by
    have hspec := (symm_isHermitian X).spectral_theorem
    have hconj : ((X : Matrix (Fin n) (Fin n) ℝ) + 1) =
        Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)
          (symm_isHermitian X).eigenvectorUnitary
          (Matrix.diagonal (fun i ↦ (symm_isHermitian X).eigenvalues i + 1)) := by
      conv_lhs => rw [hspec]
      rw [← map_one (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)
            (symm_isHermitian X).eigenvectorUnitary), ← map_add]
      congr 1
      ext i j
      simp [Matrix.diagonal, Matrix.one_apply]
      split_ifs <;> ring
    rw [hconj, Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul, mul_comm,
      ← mul_assoc]
    have hunit : ((star (symm_isHermitian X).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        ((symm_isHermitian X).eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)).det = 1 := by
      simp
    rw [← Matrix.det_mul, hunit, one_mul, Matrix.det_diagonal]
  rw [hdet, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i _ hi ↦ ?_⟩
  · exact h i (Finset.mem_univ i) (add_eq_zero_iff_eq_neg.mpr hi)
  · exact h i (add_eq_zero_iff_eq_neg.mp hi)

theorem domainW_one_eq_iUnion {n : ℕ} :
    domainW (1 : SymmetricMatrix n) = ⋃ k ∈ Finset.range (n + 1), eigCountBelowNegOne n k := by
  ext X
  simp only [mem_domainW_one_iff_eigenvalues_ne_neg_one, Set.mem_iUnion, Finset.mem_range,
    eigCountBelowNegOne, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨Nat.card {i : Fin n // (symm_isHermitian X).eigenvalues i < -1},
      ?_, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  have hle : Nat.card {i : Fin n // (symm_isHermitian X).eigenvalues i < -1} ≤ n := by
    simpa using Finite.card_subtype_le (fun i : Fin n ↦ (symm_isHermitian X).eigenvalues i < -1)
  omega

/-- Raw matrix formula `ψ_A(X) = (X * A + 1)⁻¹ * X`. -/
noncomputable def psiMat {n : ℕ} (A : SymmetricMatrix n)
    (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (X * (A : Matrix (Fin n) (Fin n) ℝ) + 1)⁻¹ * X

theorem psiMat_def {n : ℕ} (A : SymmetricMatrix n) (X : Matrix (Fin n) (Fin n) ℝ) :
    psiMat A X = (X * (A : Matrix (Fin n) (Fin n) ℝ) + 1)⁻¹ * X :=
  rfl

theorem isUnit_mul_add_one_comm {n : ℕ} {X A : Matrix (Fin n) (Fin n) ℝ}
    (h : IsUnit (X * A + 1)) : IsUnit (A * X + 1) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨⟨A * X + 1, 1 - A * (u.inv : Matrix (Fin n) (Fin n) ℝ) * X, ?_, ?_⟩, rfl⟩
  · have hcomm : (A * X + 1) * A = A * (X * A + 1) := by noncomm_ring
    calc (A * X + 1) * (1 - A * (u.inv : Matrix (Fin n) (Fin n) ℝ) * X)
      _ = (A * X + 1) - (A * X + 1) * A * (u.inv : Matrix (Fin n) (Fin n) ℝ) * X := by
          noncomm_ring
      _ = (A * X + 1) - A * (X * A + 1) * (u.inv : Matrix (Fin n) (Fin n) ℝ) * X := by
          rw [hcomm]
      _ = (A * X + 1) - A * ((u : Matrix (Fin n) (Fin n) ℝ) * u.inv) * X := by
          rw [hu]; noncomm_ring
      _ = 1 := by simp
  · calc (1 - A * (u.inv : Matrix (Fin n) (Fin n) ℝ) * X) * (A * X + 1)
      _ = (A * X + 1) - A * (u.inv : Matrix (Fin n) (Fin n) ℝ) * (X * A + 1) * X := by
          noncomm_ring
      _ = (A * X + 1) - A * ((u.inv : Matrix (Fin n) (Fin n) ℝ) * u) * X := by
          rw [hu]; noncomm_ring
      _ = 1 := by simp

theorem psiMat_eq_mul_inv {n : ℕ} {A X : SymmetricMatrix n} (hX : X ∈ domainW A) :
    psiMat A X = (X : Matrix (Fin n) (Fin n) ℝ) * ((A : Matrix (Fin n) (Fin n) ℝ) * X + 1)⁻¹ := by
  have h1 : IsUnit ((X : Matrix (Fin n) (Fin n) ℝ) * A + 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hX
  have h2 : IsUnit ((A : Matrix (Fin n) (Fin n) ℝ) * X + 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_add_one_comm hX)
  have hcomm : (X : Matrix (Fin n) (Fin n) ℝ) * ((A : Matrix (Fin n) (Fin n) ℝ) * X + 1) =
      ((X : Matrix (Fin n) (Fin n) ℝ) * A + 1) * X := by noncomm_ring
  calc psiMat A X
    _ = ((X : Matrix (Fin n) (Fin n) ℝ) * A + 1)⁻¹ *
          ((X : Matrix (Fin n) (Fin n) ℝ) * ((A : Matrix (Fin n) (Fin n) ℝ) * X + 1) *
          ((A : Matrix (Fin n) (Fin n) ℝ) * X + 1)⁻¹) := by
        rw [psiMat_def, Matrix.mul_nonsing_inv_cancel_right _ _ h2]
    _ = ((X : Matrix (Fin n) (Fin n) ℝ) * A + 1)⁻¹ *
          (((X : Matrix (Fin n) (Fin n) ℝ) * A + 1) * X) *
          ((A : Matrix (Fin n) (Fin n) ℝ) * X + 1)⁻¹ := by
        rw [hcomm, ← mul_assoc]
    _ = (X : Matrix (Fin n) (Fin n) ℝ) * ((A : Matrix (Fin n) (Fin n) ℝ) * X + 1)⁻¹ := by
        rw [Matrix.nonsing_inv_mul_cancel_left _ _ h1]

theorem isHermitian_psiMat {n : ℕ} {A X : SymmetricMatrix n} (hX : X ∈ domainW A) :
    (psiMat A X).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  calc (psiMat A X)ᵀ
    _ = (X : Matrix (Fin n) (Fin n) ℝ)ᵀ *
          ((X : Matrix (Fin n) (Fin n) ℝ) * (A : Matrix (Fin n) (Fin n) ℝ) + 1)⁻¹ᵀ := by
        rw [psiMat_def, Matrix.transpose_mul]
    _ = (X : Matrix (Fin n) (Fin n) ℝ) *
          ((X : Matrix (Fin n) (Fin n) ℝ) * (A : Matrix (Fin n) (Fin n) ℝ) + 1)ᵀ⁻¹ := by
        rw [(symm_isSymm X).eq, Matrix.transpose_nonsing_inv]
    _ = (X : Matrix (Fin n) (Fin n) ℝ) * ((A : Matrix (Fin n) (Fin n) ℝ) * X + 1)⁻¹ := by
        rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_one,
          (symm_isSymm A).eq, (symm_isSymm X).eq]
    _ = psiMat A X := (psiMat_eq_mul_inv hX).symm

/-- The symmetric-matrix-valued Möbius map `ψ_A : W_A → S_n`. -/
noncomputable def psiSymm {n : ℕ} (A : SymmetricMatrix n) (X : domainW A) : SymmetricMatrix n :=
  symmOf (psiMat A X.1) (isHermitian_psiMat X.2)

@[simp]
theorem coe_psiSymm {n : ℕ} (A : SymmetricMatrix n) (X : domainW A) :
    ((psiSymm A X : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) = psiMat A X.1 :=
  rfl

end MobiusDomains

section RankOneAndAlpha

/-- Predicate characterizing rank-one orthogonal projections `P ∈ P_n^1` in `S_n`. -/
def IsRankOneProj {n : ℕ} (P : SymmetricMatrix n) : Prop :=
  (P : Matrix (Fin n) (Fin n) ℝ) * P = P ∧ (P : Matrix (Fin n) (Fin n) ℝ).rank = 1

theorem isRankOneProj_def {n : ℕ} (P : SymmetricMatrix n) :
    IsRankOneProj P =
      ((P : Matrix (Fin n) (Fin n) ℝ) * P = P ∧ (P : Matrix (Fin n) (Fin n) ℝ).rank = 1) :=
  rfl

@[simp, grind =]
theorem isRankOneProj_iff {n : ℕ} {P : SymmetricMatrix n} :
    IsRankOneProj P ↔
      (P : Matrix (Fin n) (Fin n) ℝ) * P = P ∧ (P : Matrix (Fin n) (Fin n) ℝ).rank = 1 :=
  Iff.rfl

/-- The set `P_n^1` of all `n × n` real symmetric rank-one projections. -/
abbrev RankOneProj (n : ℕ) : Type :=
  {P : SymmetricMatrix n // IsRankOneProj P}

theorem IsRankOneProj.posSemidef {n : ℕ} {P : SymmetricMatrix n} (hP : IsRankOneProj P) :
    (P : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
  have h1 : (P : Matrix (Fin n) (Fin n) ℝ) =
      (P : Matrix (Fin n) (Fin n) ℝ)ᴴ * (P : Matrix (Fin n) (Fin n) ℝ) := by
    rw [(symm_isHermitian P).eq, hP.1]
  rw [h1]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem IsRankOneProj.nonneg {n : ℕ} {P : SymmetricMatrix n} (hP : IsRankOneProj P) :
    0 ≤ P :=
  hP.posSemidef.nonneg

theorem IsRankOneProj.le_one {n : ℕ} {P : SymmetricMatrix n} (hP : IsRankOneProj P) :
    P ≤ 1 := by
  rw [symm_le_iff, coe_one_symm]
  let PM : Matrix (Fin n) (Fin n) ℝ := P
  have hidem : (1 - PM) * (1 - PM) = 1 - PM := by
    calc (1 - PM) * (1 - PM)
      _ = 1 - PM - PM + PM * PM := by noncomm_ring
      _ = 1 - PM := by rw [hP.1]; abel
  have hsym : (1 - PM).IsHermitian :=
    Matrix.isHermitian_one.sub (symm_isHermitian P)
  have h2 : (1 : Matrix (Fin n) (Fin n) ℝ) - PM = (1 - PM)ᴴ * (1 - PM) := by
    rw [hsym.eq, hidem]
  change ((1 : Matrix (Fin n) (Fin n) ℝ) - PM).PosSemidef
  rw [h2]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem IsRankOneProj.ne_zero {n : ℕ} {P : SymmetricMatrix n} (hP : IsRankOneProj P) :
    P ≠ 0 := by
  intro h0
  have hr := hP.2
  rw [h0, coe_zero_symm, Matrix.rank_zero] at hr
  omega

/-- Construct the rank-one projection `x xᵀ ∈ P_n^1` from a unit vector `x ∈ ℝ^n`. -/
def rankOneProjOfUnitVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    RankOneProj n :=
  ⟨symmOf (Matrix.vecMulVec x.ofLp x.ofLp) (by
      ext i j
      simp [Matrix.vecMulVec, mul_comm]),
    by
      have hnorm : ∑ k : Fin n, x.ofLp k * x.ofLp k = 1 := by
        have h1 : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
        simpa [dotProduct] using h1
      refine ⟨?_, ?_⟩
      · ext i j
        simp only [coe_symmOf, Matrix.mul_apply, Matrix.vecMulVec_apply]
        calc ∑ k : Fin n, (x.ofLp i * x.ofLp k) * (x.ofLp k * x.ofLp j)
          _ = x.ofLp i * (∑ k : Fin n, x.ofLp k * x.ofLp k) * x.ofLp j := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = x.ofLp i * x.ofLp j := by rw [hnorm, mul_one]
      · rw [coe_symmOf]
        have hx0 : x.ofLp ≠ 0 := by
          intro h0
          have : x = 0 := PiLp.ext fun i ↦ congr_fun h0 i
          rw [this, norm_zero] at hx
          norm_num at hx
        have hmulVec : ∀ w : Fin n → ℝ,
            Matrix.vecMulVec x.ofLp x.ofLp *ᵥ w = (x.ofLp ⬝ᵥ w) • x.ofLp := by
          intro w; ext i
          simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
            smul_eq_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        have hrange : LinearMap.range (Matrix.vecMulVec x.ofLp x.ofLp).mulVecLin =
            Submodule.span ℝ {x.ofLp} := by
          refine le_antisymm ?_ ?_
          · rintro y ⟨w, rfl⟩
            rw [Matrix.mulVecLin_apply, hmulVec]
            exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
          · rw [Submodule.span_singleton_le_iff_mem]
            refine ⟨x.ofLp, ?_⟩
            rw [Matrix.mulVecLin_apply, hmulVec, dotProduct, hnorm, one_smul]
        change Module.finrank ℝ (LinearMap.range (Matrix.vecMulVec x.ofLp x.ofLp).mulVecLin) = 1
        rw [hrange]
        exact finrank_span_singleton hx0⟩

@[simp]
theorem coe_rankOneProjOfUnitVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    ((rankOneProjOfUnitVec x hx : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.vecMulVec x.ofLp x.ofLp :=
  rfl

/-- Two rank-one projections `P, Q ∈ P_n^1` are orthogonal (`P ⊥ Q`) if `P * Q = 0`. -/
def AreOrthogonalProj {n : ℕ} (P Q : RankOneProj n) : Prop :=
  (P.1 : Matrix (Fin n) (Fin n) ℝ) * Q.1 = 0

@[simp, grind =]
theorem areOrthogonalProj_iff {n : ℕ} {P Q : RankOneProj n} :
    AreOrthogonalProj P Q ↔ (P.1 : Matrix (Fin n) (Fin n) ℝ) * Q.1 = 0 :=
  Iff.rfl

/-- For `A ≤ B` in `S_n` and `P ∈ P_n^1`, `α(A, P; B) = sup {t ∈ ℝ : A + t • P ≤ B}`. -/
noncomputable def alpha {n : ℕ} (A : SymmetricMatrix n) (P : RankOneProj n)
    (B : SymmetricMatrix n) : ℝ :=
  sSup {t : ℝ | A + t • P.1 ≤ B}

theorem alpha_def {n : ℕ} (A : SymmetricMatrix n) (P : RankOneProj n) (B : SymmetricMatrix n) :
    alpha A P B = sSup {t : ℝ | A + t • P.1 ≤ B} :=
  rfl

theorem alpha_eq_alpha_sub {n : ℕ} (A : SymmetricMatrix n) (P : RankOneProj n)
    (B : SymmetricMatrix n) :
    alpha A P B = alpha 0 P (B - A) := by
  simp only [alpha_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, zero_add]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := sub_le_sub_right h A
    simpa [add_sub_cancel_left] using h'
  · have h' := add_le_add_right h A
    simpa [sub_add_cancel, add_comm] using h'

end RankOneAndAlpha

section MatrixActions

/-- Congruence action `T * X * Tᵀ` on `Matrix (Fin n) (Fin n) ℝ`. -/
def congruenceMat {n : ℕ} (T X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  T * X * Tᵀ

/-- Möbius action `ψ_{T,A}(X) = T * (X * A + 1)⁻¹ * X * Tᵀ` on `Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def mobiusMat {n : ℕ} (T A X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  T * (X * A + 1)⁻¹ * X * Tᵀ

/-- Standard `GL(n, ℝ)` order automorphism formula
`φ_T(X) = T * (X * (Tᵀ * T - 1) + 1)⁻¹ * X * Tᵀ` on `[0, I]`. -/
noncomputable def phiGLMat {n : ℕ} (T X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  mobiusMat T (Tᵀ * T - 1) X

theorem congruenceMat_def {n : ℕ} (T X : Matrix (Fin n) (Fin n) ℝ) :
    congruenceMat T X = T * X * Tᵀ :=
  rfl

theorem mobiusMat_def {n : ℕ} (T A X : Matrix (Fin n) (Fin n) ℝ) :
    mobiusMat T A X = T * (X * A + 1)⁻¹ * X * Tᵀ :=
  rfl

theorem phiGLMat_def {n : ℕ} (T X : Matrix (Fin n) (Fin n) ℝ) :
    phiGLMat T X = mobiusMat T (Tᵀ * T - 1) X :=
  rfl

end MatrixActions

end Papers.arxiv_2606_20126
