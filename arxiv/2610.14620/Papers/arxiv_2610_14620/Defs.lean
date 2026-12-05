module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Hajlasz, Christopher Musco,
   Jonathan Weare, Robert J. Webber, "Dimension-independent eigenvalue approximation for sparse
   matrices", arXiv:2610.14620, https://arxiv.org/abs/2610.14620. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Definitions: Sparsity, Principal Submatrices, and Eigensystems

Core notation, vector/matrix sparsity counts, subvector and principal submatrix embeddings,
and Hermitian magnitude-ordered eigensystems used across `arXiv:2610.14620`.

## Main declarations

- **Sparsity**: `vecSupport`, `vecNnz`, `HasMaxColRowNnz`.
- **Subvectors & principal submatrices**: `subvec`, `embedVec`, `embedColsMat`,
  `Matrix.finsetPrincipalSubmatrix`, `embedPrincipalSubmatrix`,
  `IsHermitian.finsetPrincipalSubmatrix`, `embedPrincipalSubmatrix_isHermitian`.
- **Eigensystems**: `IsEigenpair`, `IsLeadingEigenpair`, `IsEigenSystem`.

## Source correspondence

- `paper.tex` (`arXiv:2610.14620`):
  - Section 1.1 (`sec:introduction`, L125--137): `vecSupport`, `vecNnz`, `subvec`, `embedVec`,
    `embedColsMat`, `Matrix.finsetPrincipalSubmatrix`, `embedPrincipalSubmatrix`, `IsEigenpair`,
    `IsLeadingEigenpair`, `IsEigenSystem`.

## Formalization notes

None.
-/

public section

namespace Matrix

def finsetPrincipalSubmatrix {n R : Type*} (A : Matrix n n R) (s : Finset n) : Matrix s s R :=
  A.submatrix Subtype.val Subtype.val

theorem finsetPrincipalSubmatrix_apply {n R : Type*} (A : Matrix n n R) (s : Finset n)
    (i j : s) : A.finsetPrincipalSubmatrix s i j = A i.1 j.1 := by
  rfl

theorem IsHermitian.finsetPrincipalSubmatrix {n R : Type*} [Star R] {A : Matrix n n R}
    (hA : A.IsHermitian) (s : Finset n) :
    (A.finsetPrincipalSubmatrix s).IsHermitian := by
  ext i j
  exact congr_fun (congr_fun hA.eq i.1) j.1

end Matrix

namespace Papers.arxiv_2610_14620

open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Vector Support, Nonzero Counts, and Matrix Sparsity -/

section Sparsity

variable {ι 𝕜 : Type*}

/-- The support `{i | x i ≠ 0}` of a Euclidean vector `x : EuclideanSpace 𝕜 ι`. -/
noncomputable def vecSupport [Fintype ι] [Zero 𝕜] (x : EuclideanSpace 𝕜 ι) : Finset ι :=
  @Finset.filter ι (fun i ↦ x.ofLp i ≠ 0) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `vecSupport`. -/
theorem vecSupport_def [Fintype ι] [Zero 𝕜] (x : EuclideanSpace 𝕜 ι) :
    vecSupport x =
      @Finset.filter ι (fun i ↦ x.ofLp i ≠ 0) (Classical.decPred _) Finset.univ := by
  rfl

/-- Membership characterization for `vecSupport`. -/
@[simp, grind =]
theorem mem_vecSupport_iff [Fintype ι] [Zero 𝕜] (x : EuclideanSpace 𝕜 ι) (i : ι) :
    i ∈ vecSupport x ↔ x.ofLp i ≠ 0 := by
  classical
  simp [vecSupport_def]

/-- The support of the zero vector is empty. -/
@[simp, grind =]
theorem vecSupport_zero [Fintype ι] [RCLike 𝕜] :
    vecSupport (0 : EuclideanSpace 𝕜 ι) = ∅ := by
  ext i
  simp

/-- The support of a nonzero scalar multiple coincides with the original support. -/
theorem vecSupport_smul_of_ne_zero [Fintype ι] [RCLike 𝕜] {c : 𝕜} (hc : c ≠ 0)
    (x : EuclideanSpace 𝕜 ι) : vecSupport (c • x) = vecSupport x := by
  ext i
  simp [hc]

/-- The number of nonzero entries `nnz(x)` of a Euclidean vector `x : EuclideanSpace 𝕜 ι`. -/
noncomputable def vecNnz [Fintype ι] [Zero 𝕜] (x : EuclideanSpace 𝕜 ι) : ℕ :=
  (vecSupport x).card

/-- Definitional expansion of `vecNnz`. -/
theorem vecNnz_def [Fintype ι] [Zero 𝕜] (x : EuclideanSpace 𝕜 ι) :
    vecNnz x = (vecSupport x).card := by
  rfl

/-- `vecNnz x` agrees with the cardinality of `Function.support x.ofLp`. -/
theorem vecNnz_eq_ncard_support [Fintype ι] [Zero 𝕜] (x : EuclideanSpace 𝕜 ι) :
    vecNnz x = (Function.support x.ofLp).ncard := by
  classical
  rw [vecNnz_def, ← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

/-- The zero vector has zero nonzero entries. -/
@[simp, grind =]
theorem vecNnz_zero [Fintype ι] [RCLike 𝕜] : vecNnz (0 : EuclideanSpace 𝕜 ι) = 0 := by
  simp [vecNnz_def]

/-- `vecNnz x = 0` if and only if `x = 0`. -/
@[simp, grind =]
theorem vecNnz_eq_zero_iff [Fintype ι] [RCLike 𝕜] (x : EuclideanSpace 𝕜 ι) :
    vecNnz x = 0 ↔ x = 0 := by
  rw [vecNnz_def, Finset.card_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext i
  by_contra hne
  have hmem : i ∈ vecSupport x := (mem_vecSupport_iff x i).mpr hne
  rw [h] at hmem
  exact Finset.notMem_empty i hmem

/-- A nonzero vector has at least one nonzero entry. -/
theorem vecNnz_pos_of_ne_zero [Fintype ι] [RCLike 𝕜] {x : EuclideanSpace 𝕜 ι} (hx : x ≠ 0) :
    0 < vecNnz x :=
  Nat.pos_of_ne_zero (mt (vecNnz_eq_zero_iff x).mp hx)

/-- Scalar multiplication does not increase `vecNnz`. -/
theorem vecNnz_smul_le [Fintype ι] [RCLike 𝕜] (c : 𝕜) (x : EuclideanSpace 𝕜 ι) :
    vecNnz (c • x) ≤ vecNnz x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · simp [vecNnz_def, vecSupport_smul_of_ne_zero hc]

/-- `vecNnz x` is bounded above by the ambient dimension `Fintype.card ι`. -/
theorem vecNnz_le_card [Fintype ι] [Zero 𝕜] (x : EuclideanSpace 𝕜 ι) :
    vecNnz x ≤ Fintype.card ι :=
  Finset.card_le_univ _

/-- `A` has at most `s` nonzero entries in every column and in every row. -/
def HasMaxColRowNnz [Fintype ι] [Zero 𝕜] (A : Matrix ι ι 𝕜) (s : ℕ) : Prop :=
  (∀ j : ι,
    (@Finset.filter ι (fun i ↦ A i j ≠ 0) (Classical.decPred _) Finset.univ).card ≤ s) ∧
  (∀ i : ι,
    (@Finset.filter ι (fun j ↦ A i j ≠ 0) (Classical.decPred _) Finset.univ).card ≤ s)

/-- Definitional expansion of `HasMaxColRowNnz`. -/
theorem hasMaxColRowNnz_def [Fintype ι] [Zero 𝕜] (A : Matrix ι ι 𝕜) (s : ℕ) :
    HasMaxColRowNnz A s ↔
      (∀ j : ι,
        (@Finset.filter ι (fun i ↦ A i j ≠ 0) (Classical.decPred _) Finset.univ).card ≤ s) ∧
      (∀ i : ι,
        (@Finset.filter ι (fun j ↦ A i j ≠ 0) (Classical.decPred _) Finset.univ).card ≤ s) := by
  rfl

/-- For a Hermitian matrix, bounding column sparsity by `s` bounds row sparsity by `s`. -/
theorem hasMaxColRowNnz_of_col_of_isHermitian [Fintype ι] [RCLike 𝕜] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) {s : ℕ}
    (hcol : ∀ j : ι,
      (@Finset.filter ι (fun i ↦ A i j ≠ 0) (Classical.decPred _) Finset.univ).card ≤ s) :
    HasMaxColRowNnz A s := by
  classical
  rw [hasMaxColRowNnz_def]
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · convert hcol j
  · have heq : (@Finset.filter ι (fun j ↦ A i j ≠ 0) (Classical.decPred _) Finset.univ) =
        (@Finset.filter ι (fun j ↦ A j i ≠ 0) (Classical.decPred _) Finset.univ) := by
      ext j
      have hconj := congr_fun (congr_fun hA.eq j) i
      simp only [Matrix.conjTranspose_apply] at hconj
      simp [← hconj]
    rw [heq]
    convert hcol i

end Sparsity

/-! ### 2. Subvectors, Coordinate Embeddings, and Principal Submatrices -/

section Submatrices

variable {ι 𝕜 : Type*}

/-- Restriction `x(T)` of a vector `x : EuclideanSpace 𝕜 ι` to a subset `T : Finset ι`. -/
def subvec (x : EuclideanSpace 𝕜 ι) (T : Finset ι) : EuclideanSpace 𝕜 T :=
  WithLp.toLp 2 fun i : T ↦ x.ofLp i.1

/-- Definitional expansion of `subvec`. -/
theorem subvec_def (x : EuclideanSpace 𝕜 ι) (T : Finset ι) :
    subvec x T = WithLp.toLp 2 fun i : T ↦ x.ofLp i.1 := by
  rfl

/-- Entrywise evaluation of `subvec`. -/
@[simp, grind =]
theorem subvec_apply (x : EuclideanSpace 𝕜 ι) (T : Finset ι) (i : T) :
    (subvec x T).ofLp i = x.ofLp i.1 := by
  rfl

/-- Coordinate embedding `I(·, T) y` placing entries of `y : EuclideanSpace 𝕜 T` at `T` and zeros
elsewhere. -/
def embedVec [DecidableEq ι] [Zero 𝕜] (T : Finset ι) (y : EuclideanSpace 𝕜 T) :
    EuclideanSpace 𝕜 ι :=
  WithLp.toLp 2 fun i : ι ↦ if h : i ∈ T then y.ofLp ⟨i, h⟩ else 0

/-- Definitional expansion of `embedVec`. -/
theorem embedVec_def [DecidableEq ι] [Zero 𝕜] (T : Finset ι) (y : EuclideanSpace 𝕜 T) :
    embedVec T y =
      WithLp.toLp 2 (fun i : ι ↦ if h : i ∈ T then y.ofLp ⟨i, h⟩ else 0) := by
  rfl

/-- Entrywise evaluation of `embedVec` at an index inside `T`. -/
@[simp, grind =]
theorem embedVec_apply_mem [DecidableEq ι] [Zero 𝕜] {T : Finset ι} (y : EuclideanSpace 𝕜 T)
    {i : ι} (hi : i ∈ T) : (embedVec T y).ofLp i = y.ofLp ⟨i, hi⟩ := by
  simp [embedVec_def, hi]

/-- Entrywise evaluation of `embedVec` at an index outside `T`. -/
@[simp, grind =]
theorem embedVec_apply_notMem [DecidableEq ι] [Zero 𝕜] {T : Finset ι} (y : EuclideanSpace 𝕜 T)
    {i : ι} (hi : i ∉ T) : (embedVec T y).ofLp i = 0 := by
  simp [embedVec_def, hi]

/-- Restriction after embedding recovers the original subvector. -/
@[simp, grind =]
theorem subvec_embedVec [DecidableEq ι] [Zero 𝕜] (T : Finset ι) (y : EuclideanSpace 𝕜 T) :
    subvec (embedVec T y) T = y := by
  ext i
  rw [subvec_apply, embedVec_apply_mem y i.2]

/-- Embedding after restriction recovers `x` whenever `vecSupport x ⊆ T`. -/
theorem embedVec_subvec_of_support_subset [Fintype ι] [DecidableEq ι] [Zero 𝕜]
    {x : EuclideanSpace 𝕜 ι} {T : Finset ι} (hx : vecSupport x ⊆ T) :
    embedVec T (subvec x T) = x := by
  ext i
  by_cases hi : i ∈ T
  · simp [hi]
  · have hzero : x.ofLp i = 0 := by
      by_contra hne
      exact hi (hx ((mem_vecSupport_iff x i).mpr hne))
    simp [hi, hzero]

/-- The support of `embedVec T y` is contained in `T`. -/
theorem vecSupport_embedVec_subset [Fintype ι] [DecidableEq ι] [Zero 𝕜] (T : Finset ι)
    (y : EuclideanSpace 𝕜 T) : vecSupport (embedVec T y) ⊆ T := by
  intro i hi
  by_contra hnot
  rw [mem_vecSupport_iff, embedVec_apply_notMem y hnot] at hi
  exact hi rfl

/-- `embedVec T` coincides with `LinearIsometry.piLpExtendByZero` along
`Function.Embedding.subtype`. -/
theorem embedVec_eq_piLpExtendByZero [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (T : Finset ι) (y : EuclideanSpace 𝕜 T) :
    embedVec T y =
      LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Function.Embedding.subtype (· ∈ T)) y := by
  ext i
  by_cases hi : i ∈ T
  · rw [embedVec_apply_mem y hi]
    change _ = LinearIsometry.piLpExtendByZero 2 𝕜 𝕜
      (Function.Embedding.subtype (· ∈ T)) y ((Function.Embedding.subtype (· ∈ T)) ⟨i, hi⟩)
    rw [LinearIsometry.piLpExtendByZero_apply_apply]
  · rw [embedVec_apply_notMem y hi]
    have hnot : i ∉ Set.range (Function.Embedding.subtype (· ∈ T)) := by
      rintro ⟨⟨j, hj⟩, rfl⟩
      exact hi hj
    exact (LinearIsometry.piLpExtendByZero_apply_eq_zero hnot y).symm

/-- `embedVec T` preserves Euclidean inner products. -/
@[simp, grind =]
theorem inner_embedVec [Fintype ι] [DecidableEq ι] [RCLike 𝕜] (T : Finset ι)
    (y₁ y₂ : EuclideanSpace 𝕜 T) :
    ⟪embedVec T y₁, embedVec T y₂⟫_𝕜 = ⟪y₁, y₂⟫_𝕜 := by
  rw [embedVec_eq_piLpExtendByZero T y₁, embedVec_eq_piLpExtendByZero T y₂]
  exact LinearIsometry.inner_map_map _ y₁ y₂

/-- `embedVec T` preserves Euclidean norms. -/
@[simp, grind =]
theorem norm_embedVec [Fintype ι] [DecidableEq ι] [RCLike 𝕜] (T : Finset ι)
    (y : EuclideanSpace 𝕜 T) : ‖embedVec T y‖ = ‖y‖ := by
  rw [embedVec_eq_piLpExtendByZero T y]
  exact LinearIsometry.norm_map _ y

/-- `embedVec T` commutes with scalar multiplication. -/
@[simp, grind =]
theorem embedVec_smul [DecidableEq ι] [Zero 𝕜] [SMulZeroClass 𝕜 𝕜] (T : Finset ι) (c : 𝕜)
    (y : EuclideanSpace 𝕜 T) : embedVec T (c • y) = c • embedVec T y := by
  ext i
  by_cases hi : i ∈ T <;> simp [hi]

/-- `embedVec T 0 = 0`. -/
@[simp, grind =]
theorem embedVec_zero [DecidableEq ι] [RCLike 𝕜] (T : Finset ι) :
    embedVec T (0 : EuclideanSpace 𝕜 T) = 0 := by
  ext i
  by_cases hi : i ∈ T <;> simp [hi]

/-- The column-selection matrix `I(·, S) : Matrix ι S 𝕜`. -/
def embedColsMat [DecidableEq ι] [Zero 𝕜] [One 𝕜] (S : Finset ι) : Matrix ι S 𝕜 :=
  Matrix.of fun i k ↦ if i = k.1 then 1 else 0

/-- Definitional expansion of `embedColsMat`. -/
theorem embedColsMat_def [DecidableEq ι] [Zero 𝕜] [One 𝕜] (S : Finset ι) :
    embedColsMat (𝕜 := 𝕜) S = Matrix.of (fun i k ↦ if i = k.1 then 1 else 0) := by
  rfl

/-- Entrywise evaluation of `embedColsMat`. -/
@[simp, grind =]
theorem embedColsMat_apply [DecidableEq ι] [Zero 𝕜] [One 𝕜] (S : Finset ι) (i : ι) (k : S) :
    embedColsMat (𝕜 := 𝕜) S i k = if i = k.1 then 1 else 0 := by
  rfl

/-- Matrix-vector multiplication by `I(·, S)` implements `embedVec S`. -/
theorem embedColsMat_mulVec [DecidableEq ι] [Semiring 𝕜] (S : Finset ι)
    (y : EuclideanSpace 𝕜 S) : embedColsMat (𝕜 := 𝕜) S *ᵥ y.ofLp = (embedVec S y).ofLp := by
  ext i
  simp only [Matrix.mulVec, dotProduct, embedColsMat_apply]
  by_cases hi : i ∈ S
  · rw [embedVec_apply_mem y hi]
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro k _ hk
      have hne : i ≠ k.1 := fun h ↦ hk (Subtype.ext h.symm)
      simp [hne]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  · rw [embedVec_apply_notMem y hi]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : i ≠ k.1 := fun h ↦ hi (h ▸ k.2)
    simp [hne]

/-- The zero-padded principal submatrix `I(·, S) A(S, S) I(S, ·) : Matrix ι ι 𝕜`. -/
def embedPrincipalSubmatrix [DecidableEq ι] [Zero 𝕜] (A : Matrix ι ι 𝕜) (S : Finset ι) :
    Matrix ι ι 𝕜 :=
  Matrix.of fun i j ↦ if i ∈ S ∧ j ∈ S then A i j else 0

/-- Definitional expansion of `embedPrincipalSubmatrix`. -/
theorem embedPrincipalSubmatrix_def [DecidableEq ι] [Zero 𝕜] (A : Matrix ι ι 𝕜) (S : Finset ι) :
    embedPrincipalSubmatrix A S =
      Matrix.of (fun i j ↦ if i ∈ S ∧ j ∈ S then A i j else 0) := by
  rfl

/-- Entrywise evaluation of `embedPrincipalSubmatrix`. -/
@[simp, grind =]
theorem embedPrincipalSubmatrix_apply [DecidableEq ι] [Zero 𝕜] (A : Matrix ι ι 𝕜) (S : Finset ι)
    (i j : ι) :
    embedPrincipalSubmatrix A S i j = if i ∈ S ∧ j ∈ S then A i j else 0 := by
  rfl

/-- Exact matrix factorization
`I(·, S) A.finsetPrincipalSubmatrix S I(S, ·) = embedPrincipalSubmatrix A S`. -/
theorem embedColsMat_mul_finsetPrincipalSubmatrix_mul_conjTranspose [DecidableEq ι] [RCLike 𝕜]
    (A : Matrix ι ι 𝕜) (S : Finset ι) :
    embedColsMat (𝕜 := 𝕜) S * A.finsetPrincipalSubmatrix S * (embedColsMat (𝕜 := 𝕜) S)ᴴ =
      embedPrincipalSubmatrix A S := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedColsMat_apply,
    Matrix.finsetPrincipalSubmatrix_apply, embedPrincipalSubmatrix_apply, RCLike.star_def]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · simp only [hi, hj, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro k _ hk; have hne : i ≠ k.1 := fun h ↦ hk (Subtype.ext h.symm); simp [hne]
      · intro hk; exact absurd (Finset.mem_univ _) hk
    · intro l _ hl; have hne : j ≠ l.1 := fun h ↦ hl (Subtype.ext h.symm); simp [hne]
    · intro hl; exact absurd (Finset.mem_univ _) hl
  · simp only [hi, hj, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hne : j ≠ l.1 := fun h ↦ hj (h ▸ l.2)
    simp [hne]
  · simp only [hi, hj, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hzero : ∑ x : S, (if i = x.1 then (1 : 𝕜) else 0) * A x.1 l.1 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hne : i ≠ k.1 := fun h ↦ hi (h ▸ k.2)
        simp [hne]
    rw [hzero, zero_mul]
  · simp only [hi, hj, and_self, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hne : j ≠ l.1 := fun h ↦ hj (h ▸ l.2)
    simp [hne]

/-- Zero-padded principal submatrices of Hermitian matrices are Hermitian. -/
theorem embedPrincipalSubmatrix_isHermitian [DecidableEq ι] [AddMonoid 𝕜] [StarAddMonoid 𝕜]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (S : Finset ι) :
    (embedPrincipalSubmatrix A S).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, embedPrincipalSubmatrix_apply]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · simp only [hi, hj, and_self, ↓reduceIte]
    exact congr_fun (congr_fun hA.eq i) j
  · simp [hj]
  · simp [hi]
  · simp [hi]

/-- Intertwining of `embedPrincipalSubmatrix` and `Matrix.finsetPrincipalSubmatrix`
on `embedVec`. -/
theorem toEuclideanLin_embedPrincipalSubmatrix_embedVec [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (A : Matrix ι ι 𝕜) (S : Finset ι) (y : EuclideanSpace 𝕜 S) :
    (embedPrincipalSubmatrix A S).toEuclideanLin (embedVec S y) =
      embedVec S ((A.finsetPrincipalSubmatrix S).toEuclideanLin y) := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    embedPrincipalSubmatrix_apply]
  by_cases hi : i ∈ S
  · rw [embedVec_apply_mem _ hi]
    calc
      ∑ j : ι, (if i ∈ S ∧ j ∈ S then A i j else 0) * (embedVec S y).ofLp j
          = ∑ j ∈ S, (if i ∈ S ∧ j ∈ S then A i j else 0) * (embedVec S y).ofLp j := by
            refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
            intro j _ hj; simp [hj]
      _ = ∑ j ∈ S.attach, A i j.1 * y.ofLp j := by
            rw [← Finset.sum_attach (s := S)]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [hi, j.2]
      _ = ((A.finsetPrincipalSubmatrix S).toEuclideanLin y).ofLp ⟨i, hi⟩ := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
              Matrix.finsetPrincipalSubmatrix_apply]
  · rw [embedVec_apply_notMem _ hi]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]

/-- Inner product identity for `embedPrincipalSubmatrix` against vectors in ambient space. -/
theorem inner_toEuclideanLin_embedPrincipalSubmatrix [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (A : Matrix ι ι 𝕜) (S : Finset ι) (x : EuclideanSpace 𝕜 ι) :
    ⟪x, (embedPrincipalSubmatrix A S).toEuclideanLin x⟫_𝕜 =
      ⟪subvec x S, (A.finsetPrincipalSubmatrix S).toEuclideanLin (subvec x S)⟫_𝕜 := by
  have hx : (embedPrincipalSubmatrix A S).toEuclideanLin x =
      embedVec S ((A.finsetPrincipalSubmatrix S).toEuclideanLin (subvec x S)) := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      embedPrincipalSubmatrix_apply]
    by_cases hi : i ∈ S
    · rw [embedVec_apply_mem _ hi]
      calc
        ∑ j : ι, (if i ∈ S ∧ j ∈ S then A i j else 0) * x.ofLp j
            = ∑ j ∈ S, A i j * x.ofLp j := by
              rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by simp [hj])]
              refine Finset.sum_congr rfl fun j hj ↦ by simp [hi, hj]
        _ = ∑ j ∈ S.attach, A i j.1 * (subvec x S).ofLp j := by
              rw [← Finset.sum_attach (s := S)]
              refine Finset.sum_congr rfl fun j _ ↦ by simp
        _ = ((A.finsetPrincipalSubmatrix S).toEuclideanLin (subvec x S)).ofLp ⟨i, hi⟩ := by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
                Matrix.finsetPrincipalSubmatrix_apply]
    · rw [embedVec_apply_notMem _ hi]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  rw [hx, PiLp.inner_apply, PiLp.inner_apply]
  calc
    ∑ i : ι, ⟪x.ofLp i,
        (embedVec S ((A.finsetPrincipalSubmatrix S).toEuclideanLin (subvec x S))).ofLp i⟫_𝕜
        = ∑ i ∈ S, ⟪x.ofLp i,
            (embedVec S
              ((A.finsetPrincipalSubmatrix S).toEuclideanLin (subvec x S))).ofLp i⟫_𝕜 := by
          refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
          intro i _ hi
          simp [hi]
    _ = ∑ i ∈ S.attach, ⟪(subvec x S).ofLp i,
          ((A.finsetPrincipalSubmatrix S).toEuclideanLin (subvec x S)).ofLp i⟫_𝕜 := by
          rw [← Finset.sum_attach (s := S)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [embedVec_apply_mem]
    _ = ∑ i : S, ⟪(subvec x S).ofLp i,
          ((A.finsetPrincipalSubmatrix S).toEuclideanLin (subvec x S)).ofLp i⟫_𝕜 := rfl

/-- When `vecSupport x ⊆ S`, `⟪x, (embedPrincipalSubmatrix A S).toEuclideanLin x⟫_𝕜 =
⟪x, A.toEuclideanLin x⟫_𝕜`. -/
theorem inner_toEuclideanLin_embedPrincipalSubmatrix_eq_of_support [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] (A : Matrix ι ι 𝕜) {S : Finset ι} {x : EuclideanSpace 𝕜 ι}
    (hx : vecSupport x ⊆ S) :
    ⟪x, (embedPrincipalSubmatrix A S).toEuclideanLin x⟫_𝕜 = ⟪x, A.toEuclideanLin x⟫_𝕜 := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, embedPrincipalSubmatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ S
    · simp [hi, hj]
    · have hxj : x.ofLp j = 0 := by
        by_contra hne
        exact hj (hx ((mem_vecSupport_iff x j).mpr hne))
      simp [hxj]
  · have hxi : x.ofLp i = 0 := by
      by_contra hne
      exact hi (hx ((mem_vecSupport_iff x i).mpr hne))
    simp [hxi]

end Submatrices

/-! ### 3. Eigenpairs, Leading Eigenpairs, and Magnitude-Ordered Eigensystems -/

section Eigensystems

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- `(μ, v)` is a normalized eigenpair of `A` (`‖v‖ = 1` and `A v = μ v`). -/
def IsEigenpair (A : Matrix ι ι 𝕜) (μ : ℝ) (v : EuclideanSpace 𝕜 ι) : Prop :=
  ‖v‖ = 1 ∧ A.toEuclideanLin v = (μ : 𝕜) • v

/-- Definitional expansion of `IsEigenpair`. -/
theorem isEigenpair_def (A : Matrix ι ι 𝕜) (μ : ℝ) (v : EuclideanSpace 𝕜 ι) :
    IsEigenpair A μ v ↔ ‖v‖ = 1 ∧ A.toEuclideanLin v = (μ : 𝕜) • v := by
  rfl

/-- `(l₁, v₁)` is a leading eigenpair of a Hermitian matrix `A`: a normalized eigenpair whose
eigenvalue maximizes magnitude over the spectrum of `A`. -/
def IsLeadingEigenpair (A : Matrix ι ι 𝕜) (hA : A.IsHermitian) (l₁ : ℝ)
    (v₁ : EuclideanSpace 𝕜 ι) : Prop :=
  IsEigenpair A l₁ v₁ ∧ ∀ i : ι, |hA.eigenvalues i| ≤ |l₁|

/-- Definitional expansion of `IsLeadingEigenpair`. -/
theorem isLeadingEigenpair_def (A : Matrix ι ι 𝕜) (hA : A.IsHermitian) (l₁ : ℝ)
    (v₁ : EuclideanSpace 𝕜 ι) :
    IsLeadingEigenpair A hA l₁ v₁ ↔
      IsEigenpair A l₁ v₁ ∧ ∀ i : ι, |hA.eigenvalues i| ≤ |l₁| := by
  rfl

/-- An orthonormal eigenbasis `(v₁, ..., v_n)` of `A` with eigenvalues `(λ₁, ..., λ_n)` ordered
by non-increasing magnitude `|λ₁| ≥ |λ₂| ≥ ... ≥ |λ_n|`. -/
def IsEigenSystem (A : Matrix ι ι 𝕜) (n : ℕ) (lam : Fin n → ℝ)
    (v : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 ι)) : Prop :=
  (∀ i : Fin n, A.toEuclideanLin (v i) = (lam i : 𝕜) • v i) ∧ Antitone fun i ↦ |lam i|

/-- Definitional expansion of `IsEigenSystem`. -/
theorem isEigenSystem_def (A : Matrix ι ι 𝕜) (n : ℕ) (lam : Fin n → ℝ)
    (v : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 ι)) :
    IsEigenSystem A n lam v ↔
      (∀ i : Fin n, A.toEuclideanLin (v i) = (lam i : 𝕜) • v i) ∧ Antitone fun i ↦ |lam i| := by
  rfl

end Eigensystems

end Papers.arxiv_2610_14620
