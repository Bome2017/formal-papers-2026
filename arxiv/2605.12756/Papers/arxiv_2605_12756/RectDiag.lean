module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhehang Du, Hangfeng He, Weijie Su,
   "Uncovering Symmetry Transfer in Large Language Models via Layer-Peeled Optimization",
   arXiv:2605.12756 (v1), https://arxiv.org/abs/2605.12756. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Rectangular Diagonal Matrices and Full-SVD Helpers

Rectangular diagonal matrices `rectDiag`, full-SVD bridge lemmas, orthogonal extension,
and singular-value invariance under orthogonal transformations.

## Main declarations

* `rectDiag`, `rectDiag_def`, `rectDiag_apply`, `rectDiag_apply_same`, `rectDiag_apply_ne`,
  `rectDiag_zero`, `rectDiag_transpose`, `rectDiag_eq_diagonal`, `rectDiag_eq_sigmaMatrix`,
  `isFullSVD_iff_rectDiag`, `singularValues_eq_of_rectDiag`,
  `submatrix_one_transpose_mul_self`, `rectDiag_eq_submatrix_one_mul_diagonal`,
  `nuclearNorm_rectDiag`, `trace_transpose_rectDiag_mul_rectDiag`,
  `exists_orthogonal_extension`, `mul_rectDiag_mul_transpose_of_submatrix`,
  `rank_le_of_transpose_mul_self_eq_one`, `singularValues_orth_mul_orth`,
  `sq_singularValues_eq_eigenvalues₀_transpose_mul_self`.

## Source correspondence

Auxiliary rectangular diagonal and SVD infrastructure supporting
`main.tex` (`arXiv:2605.12756`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_12756

open Matrix
open scoped Matrix InnerProductSpace ComplexOrder

section RectDiag

/-- The `m × n` rectangular diagonal matrix carrying `s : Fin (min m n) → ℝ` on its leading
main diagonal `(i, i)` (`i < min m n`) and zeros elsewhere. -/
def rectDiag {m n : ℕ} (s : Fin (min m n) → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if h : i.1 = j.1 then s ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ else 0

/-- Definitional expansion of `Matrix.rectDiag`. -/
theorem rectDiag_def {m n : ℕ} (s : Fin (min m n) → ℝ) :
    rectDiag s =
      Matrix.of fun i j ↦ if h : i.1 = j.1 then s ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ else 0 :=
  rfl

@[simp, grind =]
theorem rectDiag_apply {m n : ℕ} (s : Fin (min m n) → ℝ) (i : Fin m) (j : Fin n) :
    rectDiag s i j = if h : i.1 = j.1 then s ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ else 0 := rfl

/-- Diagonal evaluation of `Matrix.rectDiag` when `i.1 = j.1`. -/
theorem rectDiag_apply_same {m n : ℕ} {s : Fin (min m n) → ℝ} {i : Fin m} {j : Fin n}
    (hij : i.1 = j.1) : rectDiag s i j = s ⟨i.1, Nat.lt_min.2 ⟨i.2, hij ▸ j.2⟩⟩ := by
  rw [rectDiag_apply, dite_eq_left hij]

/-- Off-diagonal evaluation of `Matrix.rectDiag` when `i.1 ≠ j.1`. -/
theorem rectDiag_apply_ne {m n : ℕ} {s : Fin (min m n) → ℝ} {i : Fin m} {j : Fin n}
    (hij : i.1 ≠ j.1) : rectDiag s i j = 0 := by
  rw [rectDiag_apply, dite_eq_right hij]

@[simp, grind =]
theorem rectDiag_zero {m n : ℕ} : rectDiag (0 : Fin (min m n) → ℝ) = 0 := by
  ext i j; by_cases h : i.1 = j.1 <;> simp [rectDiag_apply, h]

@[simp, grind =]
theorem rectDiag_transpose {m n : ℕ} (s : Fin (min m n) → ℝ) :
    (rectDiag s)ᵀ = rectDiag (s ∘ Fin.cast (min_comm n m)) := by
  ext j i
  simp only [transpose_apply, rectDiag_apply, Function.comp_apply]
  by_cases h : i.1 = j.1
  · rw [dite_eq_left h, dite_eq_left h.symm]
    congr 1; exact Fin.ext h
  · rw [dite_eq_right h, dite_eq_right (Ne.symm h)]

/-- Square specialization identifying `rectDiag s` with `Matrix.diagonal`. -/
theorem rectDiag_eq_diagonal {n : ℕ} (s : Fin (min n n) → ℝ) :
    rectDiag s = Matrix.diagonal (s ∘ Fin.cast (min_self n).symm) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [rectDiag_apply_same rfl, Matrix.diagonal_apply_eq]
    congr 1
  · rw [rectDiag_apply_ne (Fin.val_ne_of_ne hij), Matrix.diagonal_apply_ne _ hij]

/-- Identification of `Matrix.rectDiag` with `FullSVD.sigmaMatrix`. -/
theorem rectDiag_eq_sigmaMatrix {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (s : Fin (min m n) → ℝ) :
    rectDiag s = (⟨U, s, V⟩ : FullSVD m n).sigmaMatrix := by
  ext i j
  rw [rectDiag_apply, FullSVD.sigmaMatrix_apply]

/-- Unfolded characterization of `FullSVD.IsFullSVD` in terms of `Matrix.rectDiag`. -/
theorem isFullSVD_iff_rectDiag {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (s : Fin (min m n) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (⟨U, s, V⟩ : FullSVD m n).IsFullSVD A ↔
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 ≤ s i) ∧ Antitone s ∧ A = U * rectDiag s * Vᵀ := by
  rw [FullSVD.isFullSVD_iff, FullSVD.eval_def, rectDiag_eq_sigmaMatrix U V s,
    Matrix.mem_orthogonalGroup_iff', Matrix.mem_orthogonalGroup_iff']

/-- Any full SVD `A = U * rectDiag s * Vᵀ` with `s ≥ 0` and `Antitone s` recovers the operator
singular values `(toEuclideanLin A).singularValues`. -/
theorem singularValues_eq_of_rectDiag {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} {s : Fin (min m n) → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hs : ∀ i, 0 ≤ s i) (hanti : Antitone s)
    (hA : A = U * rectDiag s * Vᵀ) (i : Fin (min m n)) :
    (toEuclideanLin A).singularValues i = s i :=
  (((isFullSVD_iff_rectDiag U V s A).mpr ⟨hU, hV, hs, hanti, hA⟩).singularValues_eq i).symm

/-- The leading `r` columns of the `p × p` identity matrix (`r ≤ p`) are orthonormal. -/
theorem submatrix_one_transpose_mul_self {p r : ℕ} (hr : r ≤ p) :
    ((1 : Matrix (Fin p) (Fin p) ℝ).submatrix id (Fin.castLE hr))ᵀ *
      (1 : Matrix (Fin p) (Fin p) ℝ).submatrix id (Fin.castLE hr) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.castLE hr i)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : Fin.castLE hr i ≠ Fin.castLE hr j := fun e ↦ hij (Fin.castLE_injective hr e)
      simp [hij, hne]
  · intro k _ hk; simp [hk]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Factorization of `rectDiag s` through leading-column submatrices of the identity matrices and
`Matrix.diagonal s`. -/
theorem rectDiag_eq_submatrix_one_mul_diagonal {m n : ℕ} (s : Fin (min m n) → ℝ) :
    rectDiag s =
      (1 : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE (min_le_left m n)) *
        Matrix.diagonal s *
        ((1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE (min_le_right m n)))ᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply]
  by_cases h : i.1 = j.1
  · have himin : i.1 < min m n := Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩
    rw [rectDiag_apply_same h, Finset.sum_eq_single ⟨i.1, himin⟩]
    · have hi' : Fin.castLE (min_le_left m n) ⟨i.1, himin⟩ = i := Fin.ext rfl
      have hj' : Fin.castLE (min_le_right m n) ⟨i.1, himin⟩ = j := Fin.ext h
      simp only [hi', hj', ↓reduceIte, one_mul, mul_one]
    · intro k _ hk
      have hne : i ≠ Fin.castLE (min_le_left m n) k := fun e ↦
        hk (Fin.ext (congrArg Fin.val e).symm)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [rectDiag_apply_ne h]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = Fin.castLE (min_le_left m n) k
    · have hjk : j ≠ Fin.castLE (min_le_right m n) k := fun e ↦
        h ((congrArg Fin.val hik).trans (congrArg Fin.val e).symm)
      simp [hjk]
    · simp [hik]

/-- Nuclear norm of a nonnegative rectangular diagonal matrix `rectDiag s`. -/
theorem nuclearNorm_rectDiag {m n : ℕ} {s : Fin (min m n) → ℝ} (hs : ∀ i, 0 ≤ s i) :
    nuclearNorm (rectDiag s) = ∑ i : Fin (min m n), s i := by
  rw [rectDiag_eq_submatrix_one_mul_diagonal s]
  exact nuclearNorm_of_svd (submatrix_one_transpose_mul_self (min_le_left m n))
    (submatrix_one_transpose_mul_self (min_le_right m n)) hs

/-- Trace pairing of two rectangular diagonal matrices:
`((rectDiag a)ᵀ * rectDiag b).trace = ∑ i, a i * b i`. -/
theorem trace_transpose_rectDiag_mul_rectDiag {m n : ℕ} (a b : Fin (min m n) → ℝ) :
    ((rectDiag a)ᵀ * rectDiag b).trace = ∑ i : Fin (min m n), a i * b i := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, transpose_apply]
  have hcol : ∀ j : Fin n, ∑ i : Fin m, rectDiag a i j * rectDiag b i j =
      if hj : j.1 < min m n then a ⟨j.1, hj⟩ * b ⟨j.1, hj⟩ else 0 := fun j ↦ by
    split_ifs with hj
    · have hjm : j.1 < m := lt_of_lt_of_le hj (min_le_left m n)
      rw [Finset.sum_eq_single ⟨j.1, hjm⟩]
      · rw [rectDiag_apply_same (i := ⟨j.1, hjm⟩) (j := j) rfl,
          rectDiag_apply_same (i := ⟨j.1, hjm⟩) (j := j) rfl]
      · intro i _ hi
        have hne : i.1 ≠ j.1 := fun e ↦ hi (Fin.ext e)
        rw [rectDiag_apply_ne hne, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : i.1 ≠ j.1 := fun e ↦ hj (Nat.lt_min.2 ⟨e ▸ i.2, j.2⟩)
      rw [rectDiag_apply_ne hne, zero_mul]
  simp_rw [hcol]
  rw [← Finset.sum_filter_of_ne (p := fun j : Fin n ↦ j.1 < min m n)
    (fun j _ hj ↦ by by_contra hlt; exact hj (dite_eq_right hlt))]
  refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (min m n) → ℕ) h))
    (fun k _ ↦ ⟨Fin.castLE (min_le_right m n) k,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩)
    (fun j hj ↦ dite_eq_left (Finset.mem_filter.mp hj).2)

/-- Every matrix `A : Matrix (Fin p) (Fin r) ℝ` with orthonormal columns (`Aᵀ * A = 1`, `r ≤ p`)
extends to a square orthogonal matrix `U : Matrix (Fin p) (Fin p) ℝ` whose leading `r` columns
are `A`. -/
theorem exists_orthogonal_extension {p r : ℕ} (hr : r ≤ p)
    {A : Matrix (Fin p) (Fin r) ℝ} (hA : Aᵀ * A = 1) :
    ∃ U : Matrix (Fin p) (Fin p) ℝ, Uᵀ * U = 1 ∧ U.submatrix id (Fin.castLE hr) = A := by
  let s : Set (Fin p) := {j | (j : ℕ) < r}
  let u : Fin p → EuclideanSpace ℝ (Fin p) :=
    fun j ↦ if h : (j : ℕ) < r then WithLp.toLp 2 (fun i ↦ A i ⟨j.1, h⟩) else 0
  have hs : Orthonormal ℝ (s.domRestrict u) := by
    rw [orthonormal_iff_ite]
    intro a b
    change ⟪u a.1, u b.1⟫_ℝ = if a = b then 1 else 0
    have ha : (a.1 : ℕ) < r := a.2
    have hb : (b.1 : ℕ) < r := b.2
    simp only [u, ha, hb, ↓reduceDIte, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hab := congrFun (congrFun hA ⟨a.1, ha⟩) ⟨b.1, hb⟩
    simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply, Fin.ext_iff] at hab
    rw [Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
    convert hab using 2
    simp [Subtype.ext_iff, Fin.ext_iff]
  obtain ⟨w, hw⟩ := hs.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let U : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦ (w j).ofLp i
  refine ⟨U, ?_, ?_⟩
  · ext j₁ j₂
    simp only [U, Matrix.mul_apply, transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have hdot := orthonormal_iff_ite.mp w.orthonormal j₁ j₂
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hdot
  · ext i k
    have hk : Fin.castLE hr k ∈ s := k.isLt
    have hwk := hw (Fin.castLE hr k) hk
    simp [U, submatrix_apply, hwk, u, k.isLt]

/-- Truncating a full-SVD product with a zero-padded diagonal `σ : Fin r → ℝ` (`r ≤ m`, `r ≤ n`)
gives the leading `r`-column submatrix product `U₀ * Matrix.diagonal σ * V₀ᵀ`. -/
theorem mul_rectDiag_mul_transpose_of_submatrix {m n r : ℕ}
    (hr_m : r ≤ m) (hr_n : r ≤ n)
    (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (σ : Fin r → ℝ) :
    U * rectDiag (fun i : Fin (min m n) ↦ if h : i.1 < r then σ ⟨i.1, h⟩ else 0) * Vᵀ =
      U.submatrix id (Fin.castLE hr_m) * Matrix.diagonal σ *
        (V.submatrix id (Fin.castLE hr_n))ᵀ := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hinner : ∀ b : Fin n,
      (U * rectDiag (fun i : Fin (min m n) ↦ if h : i.1 < r then σ ⟨i.1, h⟩ else 0)) i b =
        if hb : b.1 < r then
          U i ⟨b.1, lt_of_lt_of_le hb hr_m⟩ * σ ⟨b.1, hb⟩
        else 0 := fun b ↦ by
    rw [Matrix.mul_apply]
    split_ifs with hb
    · rw [Finset.sum_eq_single ⟨b.1, lt_of_lt_of_le hb hr_m⟩]
      · rw [rectDiag_apply_same (i := ⟨b.1, lt_of_lt_of_le hb hr_m⟩) (j := b) rfl]
        simp [hb]
      · intro a _ ha
        have hne : a.1 ≠ b.1 := fun e ↦ ha (Fin.ext e)
        rw [rectDiag_apply_ne hne, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hab : a.1 = b.1
      · rw [rectDiag_apply_same hab]
        simp [hab, hb]
      · rw [rectDiag_apply_ne hab, mul_zero]
  simp_rw [hinner]
  rw [← Finset.sum_filter_of_ne (p := fun x : Fin n ↦ x.1 < r)
    (fun x _ hx ↦ by by_contra hlt; exact hx (by simp [hlt]))]
  refine Finset.sum_bij (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
    (fun k _ ↦ ⟨Fin.castLE hr_n k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩)
    (fun x hx ↦ ?_)
  have hxr : x.1 < r := (Finset.mem_filter.mp hx).2
  simp [hxr, Matrix.mul_diagonal, transpose_apply, submatrix_apply]

/-- An orthonormal-column matrix `U : Matrix (Fin p) (Fin r) ℝ` (`Uᵀ * U = 1`) satisfies `r ≤ p`.
-/
theorem rank_le_of_transpose_mul_self_eq_one {p r : ℕ}
    {U : Matrix (Fin p) (Fin r) ℝ} (hU : Uᵀ * U = 1) : r ≤ p :=
  (isOrthonormalCols_iff.mpr hU).le_of_fin

private lemma singularValues_eq_zero_of_min_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {k : ℕ} (hk : min m n ≤ k) : (toEuclideanLin A).singularValues k = 0 := by
  rcases min_cases m n with ⟨heq, _⟩ | ⟨heq, _⟩
  · exact LinearMap.singularValues_of_finrank_le_right _
      (by rw [finrank_euclideanSpace]; simp [heq ▸ hk])
  · exact LinearMap.singularValues_of_finrank_le _
      (by rw [finrank_euclideanSpace]; simp [heq ▸ hk])

/-- Left and right orthogonal multiplication (`Uᵀ * U = 1`, `Vᵀ * V = 1`) preserves operator
singular values `(toEuclideanLin A).singularValues`. -/
theorem singularValues_orth_mul_orth {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (toEuclideanLin (U * A * Vᵀ)).singularValues = (toEuclideanLin A).singularValues := by
  let D := canonicalFullSVD A
  have hD : D.IsFullSVD A := isFullSVD_canonicalFullSVD A
  have hUmem : U * D.U ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mpr <| by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul,
        (Matrix.mem_orthogonalGroup_iff' _ _).mp hD.1]
  have hVmem : V * D.V ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mpr <| by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, hV, Matrix.one_mul,
        (Matrix.mem_orthogonalGroup_iff' _ _).mp hD.2.1]
  let D' : FullSVD m n := ⟨U * D.U, D.s, V * D.V⟩
  have hD' : D'.IsFullSVD (U * A * Vᵀ) := by
    refine ⟨hUmem, hVmem, hD.2.2.1, hD.2.2.2.1, ?_⟩
    have hsig : D'.sigmaMatrix = D.sigmaMatrix := by
      ext i j; rw [FullSVD.sigmaMatrix_apply, FullSVD.sigmaMatrix_apply]
    rw [FullSVD.eval_def, hsig, hD.2.2.2.2, FullSVD.eval_def, transpose_mul]
    simp only [D', Matrix.mul_assoc]
  ext k
  rcases lt_or_ge k (min m n) with hk | hk
  · exact (hD'.singularValues_eq ⟨k, hk⟩).symm.trans (hD.singularValues_eq ⟨k, hk⟩)
  · rw [singularValues_eq_zero_of_min_le _ hk, singularValues_eq_zero_of_min_le _ hk]

/-- Squared operator singular values of `A` match the sorted eigenvalues of `Aᴴ * A`. -/
theorem sq_singularValues_eq_eigenvalues₀_transpose_mul_self {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin n) :
    (toEuclideanLin A).singularValues k ^ 2 =
      (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues₀ ⟨k.1, by simp⟩ := by
  let hG := posSemidef_conjTranspose_mul_self A
  have hT := isSymmetric_toEuclideanLin_iff.mpr hG.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have hb (i : Fin (Fintype.card (Fin n))) :
      (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) (b i) =
        ((hG.isHermitian.eigenvalues₀ i : ℝ) : ℝ) • b i := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]
    have hcomp : Aᴴ.toEuclideanLin ∘ₗ A.toEuclideanLin = (Aᴴ * A).toEuclideanLin :=
      (toLpLin_mul_same (p := 2) Aᴴ A).symm
    rw [hcomp]
    exact hT.apply_eigenvectorBasis finrank_euclideanSpace i
  exact A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    b hG.isHermitian.eigenvalues₀_antitone hb ⟨k.1, by simp⟩

end RectDiag

end Papers.arxiv_2605_12756
