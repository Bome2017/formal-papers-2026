module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincenzo Citro, Davide Palitta, "Residual
   Recombination Methods as Anderson-like Acceleration: An Algebraic Interpretation of
   BoostConv", arXiv:2603.20749 (v2), https://arxiv.org/abs/2603.20749. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20749.Defs

/-!
# Givens QR Downdating and Upper-Triangular Append Infrastructure

This module formalizes the Givens QR downdating procedure and triangular column-append operations
for stabilized `BoostConv` (`alg:stabilizedBoostConv`, Section 3.1) and the diagonal/column-norm
estimates needed for `lemma_kappa` (Section 3.2) of `arXiv:2603.20749v2` under standard Lean
axioms.

## Main declarations

- `toEuclideanLin_mul_apply`, `isUnit_of_isUpperTriangular_of_diag_pos`: Euclidean matrix-product
  action and invertibility of positive-diagonal upper-triangular matrices.
- `givensDowndatePrefix`, `givensDowndateRot`, `downdateR`, `downdateQ`: sequential product of
  `N - 1` planar Givens rotations annihilating the subdiagonal of `dropFirstCol R`, together with
  the downdated factors `R̃` and `Q̃ = Q Pᵀ [e_1, ..., e_{N-1}]`.
- `givensDowndateRot_mem_unitaryGroup`, `givensDowndateRot_transpose_mul_self`,
  `givensDowndateRot_mul_transpose_self`, `givensDowndateRot_mul_dropFirstCol_last_row_zero`,
  `downdateR_isUpperTriangular`, `downdateR_diag_pos`, `isUnit_downdateR`,
  `downdateQ_isUnitaryCols`, `downdateQ_mul_downdateR`: orthogonality, upper-triangular structure,
  positive diagonal preservation, and skinny QR factorization
  `dropFirstCol V = downdateQ Q R * downdateR R`.
- `le_downdateR_diag`, `norm_col_downdateR`: diagonal monotonicity
  `R (j + 1, j + 1) ≤ downdateR R j j` and Euclidean column-norm preservation
  `‖(downdateR R).col j‖₂ = ‖R.col (j + 1)‖₂` (`lemma_kappa`, `main.tex:750`).
- `appendUpperTriang`, `appendUpperTriang_isUpperTriangular`, `appendUpperTriang_diag_pos`,
  `appendCol_mul_appendUpperTriang`, `appendCol_isUnitaryCols`: upper-triangular column append and
  orthonormal column extension helpers.
-/

public section

namespace Papers.arxiv_2603_20749

open Matrix

/-- Action of a matrix product `(A * C).toEuclideanLin` via composition on `EuclideanSpace`. -/
theorem toEuclideanLin_mul_apply {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (A * C).toEuclideanLin v = A.toEuclideanLin (C.toEuclideanLin v) := by
  simp [Matrix.toEuclideanLin, toLpLin_mul_same]

/-- Every upper-triangular square real matrix with strictly positive diagonal entries is a unit. -/
theorem isUnit_of_isUpperTriangular_of_diag_pos {d : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsUpperTriangular)
    (hdiag : ∀ j : Fin d, 0 < R j j) : IsUnit R := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hR]
  exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hdiag j).ne')

/-! ### 1. QR downdating via `N - 1` Givens rotations -/

section GivensDowndating

private lemma givensMatrix_mul_apply_left {N m : ℕ} {p q : Fin N} (hpq : p ≠ q)
    (c s : ℝ) (M : Matrix (Fin N) (Fin m) ℝ) (j : Fin m) :
    (Matrix.givensMatrix p q c s * M) p j = c * M p j + s * M q j := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
  have hrest :
      ∑ x ∈ (Finset.univ.erase p).erase q, Matrix.givensMatrix p q c s p x * M x j = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxq : x ≠ q := (Finset.mem_erase.mp hx).1
    have hxp : x ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    rw [Matrix.givensMatrix_apply_of_ne_col hxp hxq,
      ite_eq_right_iff.mpr fun h ↦ absurd h hxp.symm, zero_mul]
  simp [hpq, hrest]

private lemma givensMatrix_mul_apply_right {N m : ℕ} {p q : Fin N} (hpq : p ≠ q)
    (c s : ℝ) (M : Matrix (Fin N) (Fin m) ℝ) (j : Fin m) :
    (Matrix.givensMatrix p q c s * M) q j = -s * M p j + c * M q j := by
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
  have hrest :
      ∑ x ∈ (Finset.univ.erase p).erase q, Matrix.givensMatrix p q c s q x * M x j = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxq : x ≠ q := (Finset.mem_erase.mp hx).1
    have hxp : x ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    rw [Matrix.givensMatrix_apply_of_ne_col hxp hxq,
      ite_eq_right_iff.mpr fun h ↦ absurd h hxq.symm, zero_mul]
  simp [hpq, hrest]

private lemma givensMatrix_mul_apply_of_ne {N m : ℕ} {p q i : Fin N}
    (hip : i ≠ p) (hiq : i ≠ q) (c s : ℝ) (M : Matrix (Fin N) (Fin m) ℝ) (j : Fin m) :
    (Matrix.givensMatrix p q c s * M) i j = M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.givensMatrix_apply_of_ne_row hip hiq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      one_mul]
  · intro x _ hxi
    rw [Matrix.givensMatrix_apply_of_ne_row hip hiq, ite_eq_right_iff.mpr fun h ↦ absurd h hxi.symm,
      zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Prefix product `G_{k-1} * ... * G_0` of the first `k` planar Givens rotations annihilating
subdiagonal entries `(0, 1), ..., (k - 1, k)` of `dropFirstCol R` from top to bottom. -/
noncomputable def givensDowndatePrefix {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) :
    ℕ → Matrix (Fin N) (Fin N) ℝ
  | 0 => 1
  | k + 1 =>
    if hk : k + 1 < N then
      let M := givensDowndatePrefix R k * dropFirstCol R
      let p : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
      let q : Fin N := ⟨k + 1, hk⟩
      let col : Fin (N - 1) := ⟨k, Nat.lt_sub_of_add_lt hk⟩
      let a := M p col
      let b := M q col
      Matrix.givensMatrix p q (Matrix.givensCos a b) (Matrix.givensSin a b) *
        givensDowndatePrefix R k
    else
      givensDowndatePrefix R k

/-- Orthogonal matrix `P ∈ ℝ^{N × N}` formed as the product of `N - 1` planar Givens rotations
triangularizing the upper-Hessenberg matrix `dropFirstCol R` (`main.tex:540--550`). -/
noncomputable def givensDowndateRot {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  givensDowndatePrefix R (N - 1)

/-- Definitional unfolding of `givensDowndateRot`. -/
theorem givensDowndateRot_def {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) :
    givensDowndateRot R = givensDowndatePrefix R (N - 1) := by
  unfold givensDowndateRot; rfl

/-- Top `(N - 1) × (N - 1)` upper-triangular block `R̃` of `givensDowndateRot R * dropFirstCol R`
(`main.tex:542--550`). -/
noncomputable def downdateR {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  (givensDowndateRot R * dropFirstCol R).submatrix (fun i : Fin (N - 1) ↦ ⟨i.1, by omega⟩) id

/-- Definitional unfolding of `downdateR`. -/
theorem downdateR_def {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) :
    downdateR R =
      (givensDowndateRot R * dropFirstCol R).submatrix
        (fun i : Fin (N - 1) ↦ ⟨i.1, by omega⟩) id := by
  unfold downdateR; rfl

@[simp, grind =]
theorem downdateR_apply {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) (i j : Fin (N - 1)) :
    downdateR R i j = (givensDowndateRot R * dropFirstCol R) ⟨i.1, by omega⟩ j := by
  unfold downdateR; rfl

/-- Updated `n × (N - 1)` matrix `Q̃ = Q Pᵀ [e_1, ..., e_{N-1}]` with orthonormal columns obtained
by Givens QR downdating (`main.tex:551`, `alg:stabilizedBoostConv`). -/
noncomputable def downdateQ {n N : ℕ} (Q : Matrix (Fin n) (Fin N) ℝ)
    (R : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin n) (Fin (N - 1)) ℝ :=
  (Q * (givensDowndateRot R)ᵀ).submatrix id (fun j : Fin (N - 1) ↦ ⟨j.1, by omega⟩)

/-- Definitional unfolding of `downdateQ`. -/
theorem downdateQ_def {n N : ℕ} (Q : Matrix (Fin n) (Fin N) ℝ)
    (R : Matrix (Fin N) (Fin N) ℝ) :
    downdateQ Q R =
      (Q * (givensDowndateRot R)ᵀ).submatrix id (fun j : Fin (N - 1) ↦ ⟨j.1, by omega⟩) := by
  unfold downdateQ; rfl

@[simp, grind =]
theorem downdateQ_apply {n N : ℕ} (Q : Matrix (Fin n) (Fin N) ℝ)
    (R : Matrix (Fin N) (Fin N) ℝ) (i : Fin n) (j : Fin (N - 1)) :
    downdateQ Q R i j = (Q * (givensDowndateRot R)ᵀ) i ⟨j.1, by omega⟩ := by
  unfold downdateQ; rfl

private theorem givensDowndatePrefix_mem_unitaryGroup {N : ℕ}
    (R : Matrix (Fin N) (Fin N) ℝ) (k : ℕ) :
    givensDowndatePrefix R k ∈ unitaryGroup (Fin N) ℝ := by
  induction k with
  | zero => exact Submonoid.one_mem _
  | succ k ih =>
    dsimp [givensDowndatePrefix]
    split_ifs with hk
    · have hpq : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin N) ≠ ⟨k + 1, hk⟩ := by
        simp [Fin.ext_iff]
      exact Submonoid.mul_mem _
        (Matrix.givensMatrix_mem_unitaryGroup hpq
          (Matrix.norm_sq_givensCos_add_norm_sq_givensSin _ _)) ih
    · exact ih

/-- The sequential Givens downdating matrix `givensDowndateRot R` belongs to
`unitaryGroup (Fin N) ℝ`. -/
theorem givensDowndateRot_mem_unitaryGroup {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) :
    givensDowndateRot R ∈ unitaryGroup (Fin N) ℝ :=
  givensDowndatePrefix_mem_unitaryGroup R (N - 1)

/-- Left orthogonality `(givensDowndateRot R)ᵀ * givensDowndateRot R = 1`. -/
theorem givensDowndateRot_transpose_mul_self {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) :
    (givensDowndateRot R)ᵀ * givensDowndateRot R = 1 := by
  have h := mem_unitaryGroup_iff'.mp (givensDowndateRot_mem_unitaryGroup R)
  simpa [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Right orthogonality `givensDowndateRot R * (givensDowndateRot R)ᵀ = 1`. -/
theorem givensDowndateRot_mul_transpose_self {N : ℕ} (R : Matrix (Fin N) (Fin N) ℝ) :
    givensDowndateRot R * (givensDowndateRot R)ᵀ = 1 := by
  have h := mem_unitaryGroup_iff.mp (givensDowndateRot_mem_unitaryGroup R)
  simpa [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private theorem givensDowndatePrefix_mul_dropFirstCol_spec {N : ℕ}
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.IsUpperTriangular)
    (k : ℕ) (hkN : k ≤ N - 1) :
    let M := givensDowndatePrefix R k * dropFirstCol R
    (∀ j : Fin (N - 1), j.1 < k → ∀ i : Fin N, j.1 < i.1 → M i j = 0) ∧
    (∀ j : Fin (N - 1), k ≤ j.1 → ∀ i : Fin N, j.1 + 1 < i.1 → M i j = 0) ∧
    (∀ j : Fin (N - 1), (hj : k ≤ j.1) →
      M ⟨j.1 + 1, by omega⟩ j = R ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩) ∧
    ((∀ r : Fin N, 0 < R r r) → ∀ j : Fin (N - 1), j.1 < k → 0 < M ⟨j.1, by omega⟩ j) ∧
    ((∀ r : Fin N, 0 < R r r) → ∀ j : Fin (N - 1), j.1 < k →
      R ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ ≤ M ⟨j.1, by omega⟩ j) := by
  induction k with
  | zero =>
    dsimp [givensDowndatePrefix]
    rw [Matrix.one_mul]
    refine ⟨fun j hj ↦ by omega, fun j _ i hi ↦ ?_, fun j _ ↦ rfl,
      fun _ j hj ↦ by omega, fun _ j hj ↦ by omega⟩
    rw [dropFirstCol_apply]
    exact hR (Fin.mk_lt_mk.mpr hi)
  | succ k ih =>
    obtain ⟨ih_tri, ih_hess, ih_sub, ih_pos, ih_le⟩ := ih (by omega)
    have hk : k + 1 < N := by omega
    let M₀ := givensDowndatePrefix R k * dropFirstCol R
    let p : Fin N := ⟨k, Nat.lt_of_succ_lt hk⟩
    let q : Fin N := ⟨k + 1, hk⟩
    let col : Fin (N - 1) := ⟨k, Nat.lt_sub_of_add_lt hk⟩
    let a := M₀ p col
    let b := M₀ q col
    let c := Matrix.givensCos a b
    let s := Matrix.givensSin a b
    let G := Matrix.givensMatrix p q c s
    have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
    have hM : givensDowndatePrefix R (k + 1) * dropFirstCol R = G * M₀ := by
      simp [givensDowndatePrefix, hk, M₀, p, q, col, a, b, c, s, G, Matrix.mul_assoc]
    dsimp only
    rw [hM]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hjk i hij
      by_cases hjlt : j.1 < k
      · have hMp : M₀ p j = 0 := ih_tri j hjlt p (by simp [p]; omega)
        have hMq : M₀ q j = 0 := ih_tri j hjlt q (by simp [q]; omega)
        by_cases hip : i = p
        · subst hip; rw [givensMatrix_mul_apply_left hpq, hMp, hMq, mul_zero, mul_zero, add_zero]
        · by_cases hiq : i = q
          · subst hiq; rw [givensMatrix_mul_apply_right hpq, hMp, hMq, mul_zero, mul_zero, add_zero]
          · rw [givensMatrix_mul_apply_of_ne hip hiq]
            exact ih_tri j hjlt i hij
      · have hjk_eq : j.1 = k := by omega
        have hjcol : j = col := Fin.ext hjk_eq
        subst hjcol
        by_cases hiq : i = q
        · subst hiq
          rw [givensMatrix_mul_apply_right hpq]
          simpa [a, b, c, s, star_trivial] using
            Matrix.neg_star_givensSin_mul_add_star_givensCos_mul a b
        · have hip : i ≠ p := by
            intro h; subst h; simp [p, col] at hij
          rw [givensMatrix_mul_apply_of_ne hip hiq]
          apply ih_hess col (by simp [col]) i
          have hi_ne : i.1 ≠ k + 1 := fun h ↦ hiq (Fin.ext h)
          simp [col] at hij ⊢
          omega
    · intro j hkj i hij
      have hip : i ≠ p := fun h ↦ by subst h; simp [p] at hij; omega
      have hiq : i ≠ q := fun h ↦ by subst h; simp [q] at hij; omega
      rw [givensMatrix_mul_apply_of_ne hip hiq]
      exact ih_hess j (by omega) i hij
    · intro j hkj
      let r : Fin N := ⟨j.1 + 1, by omega⟩
      have hrp : r ≠ p := fun h ↦ by
        have := congrArg Fin.val h; simp [r, p] at this; omega
      have hrq : r ≠ q := fun h ↦ by
        have := congrArg Fin.val h; simp [r, q] at this; omega
      change (G * M₀) r j = R r r
      rw [givensMatrix_mul_apply_of_ne hrp hrq]
      exact ih_sub j (by omega)
    · intro hdiag j hjk
      by_cases hjlt : j.1 < k
      · let r : Fin N := ⟨j.1, by omega⟩
        have hrp : r ≠ p := fun h ↦ by
          have := congrArg Fin.val h; simp [r, p] at this; omega
        have hrq : r ≠ q := fun h ↦ by
          have := congrArg Fin.val h; simp [r, q] at this; omega
        change 0 < (G * M₀) r j
        rw [givensMatrix_mul_apply_of_ne hrp hrq]
        exact ih_pos hdiag j hjlt
      · have hjk_eq : j.1 = k := by omega
        have hjcol : j = col := Fin.ext hjk_eq
        subst hjcol
        have hrp : (⟨col.1, by omega⟩ : Fin N) = p := by ext; rfl
        rw [hrp, givensMatrix_mul_apply_left hpq]
        have hcomp : c * a + s * b = Real.sqrt (a ^ 2 + b ^ 2) := by
          simp [c, s]
        rw [hcomp, Real.sqrt_pos]
        have hb : b = R q q := ih_sub col (by simp [col])
        have hbpos : 0 < b := hb ▸ hdiag q
        positivity
    · intro hdiag j hjk
      by_cases hjlt : j.1 < k
      · let r : Fin N := ⟨j.1, by omega⟩
        have hrp : r ≠ p := fun h ↦ by
          have := congrArg Fin.val h; simp [r, p] at this; omega
        have hrq : r ≠ q := fun h ↦ by
          have := congrArg Fin.val h; simp [r, q] at this; omega
        change R ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ ≤ (G * M₀) r j
        rw [givensMatrix_mul_apply_of_ne hrp hrq]
        exact ih_le hdiag j hjlt
      · have hjk_eq : j.1 = k := by omega
        have hjcol : j = col := Fin.ext hjk_eq
        subst hjcol
        have hrp : (⟨col.1, by omega⟩ : Fin N) = p := by ext; rfl
        have hrq : (⟨col.1 + 1, by omega⟩ : Fin N) = q := by ext; rfl
        rw [hrp, hrq, givensMatrix_mul_apply_left hpq]
        have hcomp : c * a + s * b = Real.sqrt (a ^ 2 + b ^ 2) := by
          simp [c, s]
        rw [hcomp]
        have hb : b = R q q := ih_sub col (by simp [col])
        have hbnonneg : 0 ≤ b := hb ▸ (hdiag q).le
        rw [← hb]
        calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hbnonneg).symm
          _ ≤ Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg a))

/-- When `0 < N` and `R` is upper triangular, the bottom row `N - 1` of
`givensDowndateRot R * dropFirstCol R` is identically zero (`main.tex:542--550`). -/
theorem givensDowndateRot_mul_dropFirstCol_last_row_zero {N : ℕ} (hN : 0 < N)
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.IsUpperTriangular) (j : Fin (N - 1)) :
    (givensDowndateRot R * dropFirstCol R) ⟨N - 1, by omega⟩ j = 0 := by
  have hspec := (givensDowndatePrefix_mul_dropFirstCol_spec hR (N - 1) le_rfl).1
  exact hspec j j.2 ⟨N - 1, by omega⟩ j.2

/-- The downdated `(N - 1) × (N - 1)` matrix `downdateR R` is upper triangular. -/
theorem downdateR_isUpperTriangular {N : ℕ}
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.IsUpperTriangular) :
    (downdateR R).IsUpperTriangular := by
  intro i j hji
  rw [downdateR_apply]
  have hspec := (givensDowndatePrefix_mul_dropFirstCol_spec hR (N - 1) le_rfl).1
  exact hspec j j.2 ⟨i.1, by omega⟩ (Fin.mk_lt_mk.mp hji)

/-- If `R` is upper triangular with strictly positive diagonal entries, then `downdateR R` also
has strictly positive diagonal entries. -/
theorem downdateR_diag_pos {N : ℕ}
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.IsUpperTriangular)
    (hdiag : ∀ j : Fin N, 0 < R j j) (j : Fin (N - 1)) :
    0 < downdateR R j j := by
  rw [downdateR_apply]
  have hspec := (givensDowndatePrefix_mul_dropFirstCol_spec hR (N - 1) le_rfl).2.2.2.1
  exact hspec hdiag j j.2

/-- Diagonal monotonicity under Givens QR downdating (`lemma_kappa`, `main.tex:750`):
if `R` is upper triangular with strictly positive diagonal entries, then
`R (j + 1, j + 1) ≤ downdateR R j j`. -/
theorem le_downdateR_diag {N : ℕ}
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.IsUpperTriangular)
    (hdiag : ∀ r : Fin N, 0 < R r r) (j : Fin (N - 1)) :
    R ⟨j.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ ≤ downdateR R j j := by
  rw [downdateR_apply]
  have hspec := (givensDowndatePrefix_mul_dropFirstCol_spec hR (N - 1) le_rfl).2.2.2.2
  exact hspec hdiag j j.2

/-- If `R` is upper triangular with strictly positive diagonal entries, then `downdateR R` is
invertible (`IsUnit`). -/
theorem isUnit_downdateR {N : ℕ}
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.IsUpperTriangular)
    (hdiag : ∀ j : Fin N, 0 < R j j) :
    IsUnit (downdateR R) :=
  isUnit_of_isUpperTriangular_of_diag_pos (downdateR_isUpperTriangular hR)
    (downdateR_diag_pos hR hdiag)

/-- If `Q` has orthonormal columns, then `downdateQ Q R` also has orthonormal columns. -/
theorem downdateQ_isUnitaryCols {n N : ℕ}
    {Q : Matrix (Fin n) (Fin N) ℝ} (hQ : Q.IsUnitaryCols) (R : Matrix (Fin N) (Fin N) ℝ) :
    (downdateQ Q R).IsUnitaryCols := by
  let P := givensDowndateRot R
  let E : Matrix (Fin N) (Fin (N - 1)) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  have hQP : (Q * Pᵀ).IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Qᵀ Q Pᵀ]
    have hQT : Qᵀ * Q = 1 := by
      simpa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
    rw [hQT, Matrix.one_mul]
    exact givensDowndateRot_mul_transpose_self R
  have hE : E.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i.1, by omega⟩]
    · by_cases hij : i = j
      · subst hij; simp [E]
      · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        simp [E, hne, hij]
    · intro x _ hx
      have hxne : x.1 ≠ i.1 := fun h ↦ hx (Fin.ext h)
      simp [E, hxne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hfac : downdateQ Q R = (Q * Pᵀ) * E := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j.1, by omega⟩]
    · simp [downdateQ_apply, P, E]
    · intro x _ hx
      have hxne : x.1 ≠ j.1 := fun h ↦ hx (Fin.ext h)
      simp [E, hxne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hfac]
  exact hQP.mul hE

/-- Skinny QR factorization of the column-downdated matrix `dropFirstCol V`: if `V = Q * R` and
`R` is upper triangular, then `dropFirstCol V = downdateQ Q R * downdateR R` (`main.tex:551`). -/
theorem downdateQ_mul_downdateR {n N : ℕ}
    {V : Matrix (Fin n) (Fin N) ℝ} {Q : Matrix (Fin n) (Fin N) ℝ}
    {R : Matrix (Fin N) (Fin N) ℝ} (hV : V = Q * R) (hR : R.IsUpperTriangular) :
    dropFirstCol V = downdateQ Q R * downdateR R := by
  let P := givensDowndateRot R
  have hstep : dropFirstCol V = (Q * Pᵀ) * (P * dropFirstCol R) := by
    calc dropFirstCol V
        = dropFirstCol (Q * R) := by rw [hV]
      _ = Q * dropFirstCol R := (mul_dropFirstCol Q R).symm
      _ = Q * ((Pᵀ * P) * dropFirstCol R) := by
          rw [givensDowndateRot_transpose_mul_self R, Matrix.one_mul]
      _ = (Q * Pᵀ) * (P * dropFirstCol R) := by simp only [Matrix.mul_assoc]
  rw [hstep]
  cases N with
  | zero =>
    ext i j
    exact Fin.elim0 j
  | succ m =>
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.mul_apply]
    have hlast : (P * dropFirstCol R) (Fin.last m) j = 0 :=
      givensDowndateRot_mul_dropFirstCol_last_row_zero (Nat.succ_pos m) hR j
    rw [hlast, mul_zero, add_zero]
    refine Finset.sum_bij (fun (x : Fin m) _ ↦ (⟨x.1, by omega⟩ : Fin (m + 1 - 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun l _ ↦ ⟨⟨l.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun x _ ↦ ?_)
    simp only [downdateQ_apply, downdateR_apply, P]
    rfl

/-- Euclidean column-norm preservation under Givens QR downdating (`lemma_kappa`,
`main.tex:750`): if `R` is upper triangular, then
`‖(downdateR R).col j‖₂ = ‖R.col (j + 1)‖₂`. -/
theorem norm_col_downdateR {N : ℕ}
    {R : Matrix (Fin N) (Fin N) ℝ} (hR : R.IsUpperTriangular) (j : Fin (N - 1)) :
    ‖WithLp.toLp 2 ((downdateR R).col j)‖ =
      ‖WithLp.toLp 2 (R.col ⟨j.1 + 1, by omega⟩)‖ := by
  have hfac : dropFirstCol R = downdateQ (1 : Matrix (Fin N) (Fin N) ℝ) R * downdateR R :=
    downdateQ_mul_downdateR (Matrix.one_mul R).symm hR
  have hQ : (downdateQ (1 : Matrix (Fin N) (Fin N) ℝ) R).IsUnitaryCols :=
    downdateQ_isUnitaryCols Matrix.isUnitaryCols_one R
  have hGram : (dropFirstCol R)ᵀ * dropFirstCol R = (downdateR R)ᵀ * downdateR R := by
    rw [hfac]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQ.conjTranspose_mul_self_mul (downdateR R)
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hdiag := congrFun (congrFun hGram j) j
  have hlhs : ((downdateR R)ᵀ * downdateR R) j j = ‖WithLp.toLp 2 ((downdateR R).col j)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Matrix.mul_apply]
    simp [Matrix.col_apply, Real.norm_eq_abs, sq]
  have hrhs : ((dropFirstCol R)ᵀ * dropFirstCol R) j j =
      ‖WithLp.toLp 2 (R.col ⟨j.1 + 1, by omega⟩)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Matrix.mul_apply]
    simp [Matrix.col_apply, dropFirstCol_apply, Real.norm_eq_abs, sq]
  rw [← hlhs, ← hrhs, hdiag]

end GivensDowndating

/-! ### 2. Upper-triangular column append and Gram-Schmidt helpers -/

section AppendUpperTriang

/-- Append a right column `u` and positive diagonal entry `ρ` to a `d × d` upper-triangular
matrix `R₀`, forming the `(d + 1) × (d + 1)` matrix `[[R₀, u], [0, ρ]]` (`main.tex:577--580`). -/
def appendUpperTriang {d : ℕ} (R₀ : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases ρ (fun _ ↦ 0) j)
      (fun i' ↦ Fin.lastCases (u i') (fun j' ↦ R₀ i' j') j)
      i

/-- Definitional unfolding of `appendUpperTriang`. -/
theorem appendUpperTriang_def {d : ℕ} (R₀ : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    appendUpperTriang R₀ u ρ =
      Matrix.of fun i j ↦
        Fin.lastCases
          (Fin.lastCases ρ (fun _ ↦ 0) j)
          (fun i' ↦ Fin.lastCases (u i') (fun j' ↦ R₀ i' j') j)
          i := by
  unfold appendUpperTriang; rfl

@[simp, grind =]
theorem appendUpperTriang_apply_castSucc_castSucc {d : ℕ} (R₀ : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (i j : Fin d) :
    appendUpperTriang R₀ u ρ i.castSucc j.castSucc = R₀ i j := by
  simp [appendUpperTriang]

@[simp, grind =]
theorem appendUpperTriang_apply_castSucc_last {d : ℕ} (R₀ : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (i : Fin d) :
    appendUpperTriang R₀ u ρ i.castSucc (Fin.last d) = u i := by
  simp [appendUpperTriang]

@[simp, grind =]
theorem appendUpperTriang_apply_last_castSucc {d : ℕ} (R₀ : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (j : Fin d) :
    appendUpperTriang R₀ u ρ (Fin.last d) j.castSucc = 0 := by
  simp [appendUpperTriang]

@[simp, grind =]
theorem appendUpperTriang_apply_last_last {d : ℕ} (R₀ : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    appendUpperTriang R₀ u ρ (Fin.last d) (Fin.last d) = ρ := by
  simp [appendUpperTriang]

/-- Appending a right column and diagonal entry preserves upper triangularity. -/
theorem appendUpperTriang_isUpperTriangular {d : ℕ}
    {R₀ : Matrix (Fin d) (Fin d) ℝ} (hR₀ : R₀.IsUpperTriangular)
    (u : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    (appendUpperTriang R₀ u ρ).IsUpperTriangular := by
  intro i j hji
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => exact absurd hji (lt_irrefl _)
    | cast j' => simp
  | cast i' =>
    cases j using Fin.lastCases with
    | last =>
      exfalso
      have hi' : i'.1 < d := i'.2
      simp [Fin.lt_def] at hji
      omega
    | cast j' =>
      simp only [appendUpperTriang_apply_castSucc_castSucc]
      exact hR₀ (Fin.mk_lt_mk.mp (Fin.mk_lt_mk.mp hji))

/-- Appending a strictly positive entry `ρ` preserves strict positivity of the diagonal. -/
theorem appendUpperTriang_diag_pos {d : ℕ}
    {R₀ : Matrix (Fin d) (Fin d) ℝ} (hdiag : ∀ j : Fin d, 0 < R₀ j j)
    (u : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) (j : Fin (d + 1)) :
    0 < appendUpperTriang R₀ u ρ j j := by
  cases j using Fin.lastCases with
  | last => simpa using hρ
  | cast j' => simpa using hdiag j'

/-- Block multiplication rule for `appendCol Q₀ q * appendUpperTriang R₀ u ρ`. -/
theorem appendCol_mul_appendUpperTriang {n d : ℕ}
    (Q₀ : Matrix (Fin n) (Fin d) ℝ) (q : EuclideanSpace ℝ (Fin n))
    (R₀ : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    appendCol Q₀ q * appendUpperTriang R₀ u ρ =
      appendCol (Q₀ * R₀) (Q₀.toEuclideanLin u + ρ • q) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  cases j using Fin.lastCases with
  | last =>
    simp [Matrix.toEuclideanLin, toLpLin_apply, mulVec, dotProduct, add_comm, mul_comm]
  | cast j' =>
    simp [Matrix.mul_apply]

/-- Appending a unit vector orthogonal to all columns of `Q₀` preserves orthonormal columns. -/
theorem appendCol_isUnitaryCols {n d : ℕ}
    {Q₀ : Matrix (Fin n) (Fin d) ℝ} (hQ₀ : Q₀.IsUnitaryCols)
    {q : EuclideanSpace ℝ (Fin n)} (horth : Q₀ᵀ.toEuclideanLin q = 0)
    (hnorm : ‖q‖ = 1) :
    (appendCol Q₀ q).IsUnitaryCols := by
  have hQT : Q₀ᵀ * Q₀ = 1 := by
    simpa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ₀
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  rw [Matrix.mul_apply]
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last =>
      have hn2 : ‖q‖ ^ 2 = 1 := by rw [hnorm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn2
      have hsq : ∑ x : Fin n, q x * q x = 1 := by
        simpa [Real.norm_eq_abs, sq_abs, sq] using hn2
      simpa using hsq
    | cast j' =>
      have hcross : ∑ x : Fin n, q x * Q₀ x j' = 0 := by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j') horth
        simp only [Matrix.toEuclideanLin, toLpLin_apply, mulVec, dotProduct,
          Matrix.transpose_apply, WithLp.ofLp_zero, Pi.zero_apply] at h0
        simpa [mul_comm] using h0
      simp only [appendCol_apply_last, appendCol_apply_castSucc, Matrix.transpose_apply,
        Matrix.one_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt (Fin.castSucc_lt_last j'))]
      exact hcross
  | cast i' =>
    cases j using Fin.lastCases with
    | last =>
      have hcross : ∑ x : Fin n, Q₀ x i' * q x = 0 := by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i') horth
        simpa [Matrix.toEuclideanLin, toLpLin_apply, mulVec, dotProduct, mul_comm] using h0
      simpa using hcross
    | cast j' =>
      have hij : (Q₀ᵀ * Q₀) i' j' = (1 : Matrix (Fin d) (Fin d) ℝ) i' j' :=
        congrFun (congrFun hQT i') j'
      simpa [Matrix.mul_apply, Matrix.one_apply] using hij

end AppendUpperTriang

end Papers.arxiv_2603_20749
