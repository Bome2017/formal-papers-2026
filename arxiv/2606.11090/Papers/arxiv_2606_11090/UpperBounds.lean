module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sheshadri, "A short proof of a
   quadratic lower bound on the border determinantal complexity of $x_1^n+\cdots+x_n^n$ over
   $\mathbb{C}$: A simple human exposition", arXiv:2606.11090 (v2),
   https://arxiv.org/abs/2606.11090. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2606_11090.Defs

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Explicit Quadratic Determinantal Upper Bounds for Power Sums (Section 8)

This module formalizes Section 8 (`\label{sec:upper}`) of Karthik Sheshadri, *"A short proof of a
quadratic lower bound on the border determinantal complexity of $x_1^n+\cdots+x_n^n$ over
$\mathbb{C}$: A simple human exposition"* (`arXiv:2606.11090v2`):

1. **Nilpotent shift and unit upper-triangular blocks**:
   - `superdiagShift`: the $r \times r$ superdiagonal shift matrix $J$ satisfying $J^r = 0$.
   - `upperShiftUnit` and `upperShiftInv`: $T(t) = I_r - t J$ with $\det T(t) = 1$, explicit
     inverse $T(t)^{-1} = \sum_{k=0}^{r-1} t^k J^k$, and top-right entry
     $e_1^{\mathsf T} T(t)^{-1} e_r = t^{r-1}$ (`main.tex:857-872`).
2. **Section 8.1 & Section 8.3 — Ordinary determinantal upper bound of size $1 + N(d-1)$**:
   - `ordinaryPowerSumMatrix`: $M(X) = \begin{pmatrix} 0 & b^{\mathsf T} \\ -c & D \end{pmatrix}$
     of size $1 + N(d-1)$ (with $r = d - 1$) satisfying $\det M(X) = F_{N,d}$ over every
     commutative ring `K` for all $d \ge 1$.
   - `hasDetRep_diagonalPowerSum`, `detComplexity_diagonalPowerSum_le`,
     `hasDetRep_fermatPowerSum`, and `detComplexity_fermatPowerSum_le`
     ($\dc(F_n) \le 1 + n(n-1)$ and $\dc(F_{N,d}) \le 1 + N(d-1)$, `main.tex:899`, `main.tex:974`).
3. **Section 8.2 & Section 8.3 — Symmetric determinantal upper bound of size $1 + 2N(d-1)$**:
   - `symmPowerSumMatrix`: $M_{\mathrm{sym}}(X) = \begin{pmatrix} 0 & w^{\mathsf T} \\ w & C
     \end{pmatrix}$ of size $1 + 2N(d-1)$ over any commutative ring `K` with `IsUnit (2 : K)`
     (incorporating the parity sign $\mp \frac{1}{2}$ of $\det C = (-1)^{N(d-1)}$,
     `main.tex:946` and `main.tex:1009-1010`), satisfying $\det M_{\mathrm{sym}}(X) = F_{N,d}$.
   - `hasSymmDetRep_diagonalPowerSum`, `symmDetComplexity_diagonalPowerSum_le`,
     `hasSymmDetRep_fermatPowerSum`, and `symmDetComplexity_fermatPowerSum_le`
     ($\sdc(F_n) \le 1 + 2n(n-1)$ and $\sdc(F_{N,d}) \le 1 + 2N(d-1)$,
     `main.tex:956-958`, `main.tex:977`).
-/

public section

namespace Papers.arxiv_2606_11090

open Matrix MvPolynomial

/-! ### 1. Nilpotent superdiagonal shift and unit upper-triangular blocks -/

section ShiftBlocks

/-- The $r \times r$ superdiagonal nilpotent shift matrix $J$ with $1$ at $(a, b)$ when
$a + 1 = b$ and $0$ elsewhere (`main.tex:857-858`). -/
def superdiagShift (R : Type*) [Zero R] [One R] (r : ℕ) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun a b ↦ if a.1 + 1 = b.1 then 1 else 0

@[simp]
theorem superdiagShift_apply (R : Type*) [Zero R] [One R] (r : ℕ) (a b : Fin r) :
    superdiagShift R r a b = if a.1 + 1 = b.1 then 1 else 0 := by
  unfold superdiagShift
  rfl

/-- Entrywise formula for $J^k$: $1$ on the $k$-th superdiagonal ($a + k = b$) and $0$ elsewhere. -/
theorem pow_superdiagShift_apply {R : Type*} [Semiring R] (r k : ℕ) (a b : Fin r) :
    (superdiagShift R r ^ k) a b = if a.1 + k = b.1 then 1 else 0 := by
  induction k generalizing a b with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    simp only [add_zero, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, superdiagShift_apply]
    by_cases h : a.1 + (k + 1) = b.1
    · simp only [h, ↓reduceIte]
      have hlt : a.1 + k < r := by omega
      have h' : a.1 + k + 1 = b.1 := by omega
      rw [Finset.sum_eq_single ⟨a.1 + k, hlt⟩]
      · simp [h']
      · intro c _ hc
        have hne : a.1 + k ≠ c.1 := fun heq ↦ hc (Fin.ext heq.symm)
        simp [hne]
      · intro hc
        exact (hc (Finset.mem_univ _)).elim
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hac : a.1 + k = c.1
      · have hcb : c.1 + 1 ≠ b.1 := by omega
        simp [hcb]
      · simp [hac]

/-- Nilpotency of $J$: $J^k = 0$ whenever $r \le k$ (`main.tex:864`). -/
theorem pow_superdiagShift_eq_zero {R : Type*} [Semiring R] {r k : ℕ} (hk : r ≤ k) :
    superdiagShift R r ^ k = 0 := by
  ext a b
  rw [pow_superdiagShift_apply, Matrix.zero_apply]
  have hne : a.1 + k ≠ b.1 := by omega
  simp [hne]

/-- The $(m + 1) \times (m + 1)$ unit upper-triangular matrix $T(t) = I_{m+1} - t J$
(`main.tex:861`). -/
def upperShiftUnit {R : Type*} [Ring R] (m : ℕ) (t : R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  1 - t • superdiagShift R (m + 1)

@[simp]
theorem upperShiftUnit_apply {R : Type*} [Ring R] (m : ℕ) (t : R) (a b : Fin (m + 1)) :
    upperShiftUnit m t a b =
      (if a = b then 1 else 0) - t * (if a.1 + 1 = b.1 then 1 else 0) := by
  simp [upperShiftUnit, Matrix.one_apply]

@[simp]
theorem upperShiftUnit_zero (R : Type*) [Ring R] (m : ℕ) :
    upperShiftUnit m (0 : R) = 1 := by
  simp [upperShiftUnit]

/-- The explicit inverse $T(t)^{-1} = \sum_{k=0}^m t^k J^k$ of `upperShiftUnit m t`
(`main.tex:866`). -/
def upperShiftInv {R : Type*} [Semiring R] (m : ℕ) (t : R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  ∑ k ∈ Finset.range (m + 1), t ^ k • superdiagShift R (m + 1) ^ k

@[simp]
theorem upperShiftUnit_mul_upperShiftInv {R : Type*} [CommRing R] (m : ℕ) (t : R) :
    upperShiftUnit m t * upperShiftInv m t = 1 := by
  rw [upperShiftUnit, upperShiftInv, sub_mul, one_mul, Finset.mul_sum]
  have hstep :
      ∑ k ∈ Finset.range (m + 1),
          (t • superdiagShift R (m + 1)) * (t ^ k • superdiagShift R (m + 1) ^ k) =
        ∑ k ∈ Finset.range (m + 1),
          t ^ (k + 1) • superdiagShift R (m + 1) ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_mul_smul_comm, ← pow_succ', ← pow_succ']
  rw [hstep, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun k ↦ t ^ k • superdiagShift R (m + 1) ^ k) (m + 1),
    pow_zero, pow_zero, one_smul, pow_superdiagShift_eq_zero le_rfl, smul_zero, sub_zero]

@[simp]
theorem upperShiftInv_mul_upperShiftUnit {R : Type*} [CommRing R] (m : ℕ) (t : R) :
    upperShiftInv m t * upperShiftUnit m t = 1 := by
  rw [upperShiftUnit, upperShiftInv, mul_sub, mul_one, Finset.sum_mul]
  have hstep :
      ∑ k ∈ Finset.range (m + 1),
          (t ^ k • superdiagShift R (m + 1) ^ k) * (t • superdiagShift R (m + 1)) =
        ∑ k ∈ Finset.range (m + 1),
          t ^ (k + 1) • superdiagShift R (m + 1) ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_mul_smul_comm, ← pow_succ, ← pow_succ]
  rw [hstep, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun k ↦ t ^ k • superdiagShift R (m + 1) ^ k) (m + 1),
    pow_zero, pow_zero, one_smul, pow_superdiagShift_eq_zero le_rfl, smul_zero, sub_zero]

theorem isUpperTriangular_upperShiftUnit {R : Type*} [Ring R] (m : ℕ) (t : R) :
    (upperShiftUnit m t).IsUpperTriangular := by
  intro a b hab
  have h1 : a ≠ b := ne_of_gt hab
  have h2 : a.1 + 1 ≠ b.1 := by
    have : b.1 < a.1 := hab
    omega
  simp [upperShiftUnit_apply, h1, h2]

@[simp]
theorem det_upperShiftUnit {R : Type*} [CommRing R] (m : ℕ) (t : R) :
    (upperShiftUnit m t).det = 1 := by
  rw [det_of_isUpperTriangular (isUpperTriangular_upperShiftUnit m t)]
  refine Finset.prod_eq_one fun a _ ↦ ?_
  simp [upperShiftUnit_apply]

/-- Top-right entry identity $e_1^{\mathsf T} T(t)^{-1} e_{m+1} = t^m$ (`main.tex:871`). -/
@[simp]
theorem upperShiftInv_zero_last {R : Type*} [Semiring R] (m : ℕ) (t : R) :
    upperShiftInv m t 0 (Fin.last m) = t ^ m := by
  rw [upperShiftInv, Matrix.sum_apply, Finset.sum_eq_single m]
  · simp [Matrix.smul_apply, pow_superdiagShift_apply, Fin.last]
  · intro k _ hkm
    simp [Matrix.smul_apply, pow_superdiagShift_apply, Fin.last, hkm]
  · intro hm
    exact (hm (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim

private lemma totalDegree_neg_eq {K σ : Type*} [CommRing K] (p : MvPolynomial σ K) :
    (-p).totalDegree = p.totalDegree := by
  have h : (-p).support = p.support := by
    ext s
    simp
  simp [totalDegree, h]

private lemma totalDegree_upperShiftUnit_X_le {K : Type*} [CommRing K] {N : ℕ} (m : ℕ)
    (i : Fin N) (a b : Fin (m + 1)) :
    (upperShiftUnit m (X i : MvPolynomial (Fin N) K) a b).totalDegree ≤ 1 := by
  rw [upperShiftUnit_apply]
  by_cases hab : a = b
  · subst hab
    simp
  · simp only [hab, ↓reduceIte, zero_sub]
    split_ifs
    · rw [mul_one, totalDegree_neg_eq]
      exact totalDegree_X_le_one i
    · simp

end ShiftBlocks

/-! ### 2. Ordinary representation of size $1 + N(d-1)$ (Section 8.1 & Section 8.3) -/

section OrdinaryUpperBound

/-- The block-indexed ordinary matrix $M(X) = \begin{pmatrix} 0 & b^{\mathsf T} \\ -c & D
\end{pmatrix}$ on `Unit ⊕ (Fin (m + 1) × Fin N)` representing $F_{N, m+2}$ (`main.tex:886-890`). -/
noncomputable def ordinaryPowerSumBlockMatrix (K : Type*) [CommRing K] (N m : ℕ) :
    Matrix (Unit ⊕ (Fin (m + 1) × Fin N)) (Unit ⊕ (Fin (m + 1) × Fin N))
      (MvPolynomial (Fin N) K) :=
  Matrix.fromBlocks 0
    (Matrix.of fun _ (p : Fin (m + 1) × Fin N) ↦ if p.1 = 0 then X p.2 else 0)
    (Matrix.of fun (p : Fin (m + 1) × Fin N) _ ↦ if p.1 = Fin.last m then -X p.2 else 0)
    (Matrix.blockDiagonal fun i : Fin N ↦ upperShiftUnit m (X i))

private lemma det_ordinaryPowerSumBlockMatrix (K : Type*) [CommRing K] (N m : ℕ) :
    (ordinaryPowerSumBlockMatrix K N m).det = diagonalPowerSum K N (m + 2) := by
  let D := Matrix.blockDiagonal fun i : Fin N ↦ upperShiftUnit m (X i : MvPolynomial (Fin N) K)
  let D_inv := Matrix.blockDiagonal fun i : Fin N ↦ upperShiftInv m (X i : MvPolynomial (Fin N) K)
  have hDD : D * D_inv = 1 := by
    dsimp [D, D_inv]
    rw [← blockDiagonal_mul]
    simp only [upperShiftUnit_mul_upperShiftInv]
    exact blockDiagonal_one
  have hD_invD : D_inv * D = 1 := by
    dsimp [D, D_inv]
    rw [← blockDiagonal_mul]
    simp only [upperShiftInv_mul_upperShiftUnit]
    exact blockDiagonal_one
  let _ : Invertible D := ⟨D_inv, hD_invD, hDD⟩
  have hdetD : D.det = 1 := by
    dsimp [D]
    rw [det_blockDiagonal]
    simp
  rw [ordinaryPowerSumBlockMatrix, det_fromBlocks₂₂, hdetD, one_mul]
  let B : Matrix Unit (Fin (m + 1) × Fin N) (MvPolynomial (Fin N) K) :=
    Matrix.of fun _ p ↦ if p.1 = 0 then X p.2 else 0
  let C_col : Matrix (Fin (m + 1) × Fin N) Unit (MvPolynomial (Fin N) K) :=
    Matrix.of fun p _ ↦ if p.1 = Fin.last m then -X p.2 else 0
  change (0 - B * D_inv * C_col).det = diagonalPowerSum K N (m + 2)
  rw [det_unique, Matrix.sub_apply, Matrix.zero_apply, zero_sub, Matrix.mul_assoc]
  have hentry : (B * (D_inv * C_col)) default default = -diagonalPowerSum K N (m + 2) := by
    simp only [B, C_col, D_inv, Matrix.mul_apply, of_apply, Fintype.sum_prod_type_right]
    rw [diagonalPowerSum_eq_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single (Fin.last m)]
        · simp only [blockDiagonal_apply, ↓reduceIte, upperShiftInv_zero_last]
          ring
        · intro b _ hbm
          simp [hbm]
        · intro h
          exact (h (Finset.mem_univ _)).elim
      · intro j _ hji
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [blockDiagonal_apply_ne _ _ _ (Ne.symm hji), zero_mul]
      · intro h
        exact (h (Finset.mem_univ i)).elim
    · intro a _ ha0
      simp [ha0]
    · intro h
      exact (h (Finset.mem_univ 0)).elim
  rw [hentry, neg_neg]

private lemma totalDegree_ordinaryPowerSumBlockMatrix_le (K : Type*) [CommRing K] (N m : ℕ)
    (r c : Unit ⊕ (Fin (m + 1) × Fin N)) :
    (ordinaryPowerSumBlockMatrix K N m r c).totalDegree ≤ 1 := by
  rcases r with (⟨⟩ | ⟨a, i⟩) <;> rcases c with (⟨⟩ | ⟨b, j⟩)
  · simp [ordinaryPowerSumBlockMatrix]
  · simp only [ordinaryPowerSumBlockMatrix, fromBlocks_apply₁₂, of_apply]
    split_ifs
    · exact totalDegree_X_le_one _
    · simp
  · simp only [ordinaryPowerSumBlockMatrix, fromBlocks_apply₂₁, of_apply]
    split_ifs
    · rw [totalDegree_neg_eq]
      exact totalDegree_X_le_one _
    · simp
  · simp only [ordinaryPowerSumBlockMatrix, fromBlocks_apply₂₂, blockDiagonal_apply]
    split_ifs
    · exact totalDegree_upperShiftUnit_X_le m i a b
    · simp

/-- **Section 8.1 & Section 8.3 (Ordinary determinantal representation of $F_{N,d}$)**: over every
commutative ring `K`, for all `N : ℕ` and `1 ≤ d`, the diagonal power sum $F_{N,d}$ admits an
ordinary affine-linear determinantal representation of size `1 + N * (d - 1)`
(`main.tex:899`, `main.tex:974`). -/
theorem hasDetRep_diagonalPowerSum (K : Type*) [CommRing K] (N : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    HasDetRep (diagonalPowerSum K N d) (1 + N * (d - 1)) := by
  by_cases hd1 : d = 1
  · subst hd1
    simp only [Nat.sub_self, mul_zero, add_zero]
    refine ⟨Matrix.of fun (_ _ : Fin 1) ↦ ∑ i : Fin N, (X i : MvPolynomial (Fin N) K),
      fun _ _ ↦ ?_, ?_⟩
    · simp only [of_apply]
      exact totalDegree_finsetSum_le fun i _ ↦ totalDegree_X_le_one i
    · simp [det_unique, diagonalPowerSum_one]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 2 := ⟨d - 2, by omega⟩
    have hcard : 1 + ((m + 1) * N) = 1 + N * (m + 2 - 1) := by
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hsub]
      ring
    let e : Unit ⊕ (Fin (m + 1) × Fin N) ≃ Fin (1 + N * (m + 2 - 1)) :=
      ((Equiv.sumCongr finOneEquiv.symm finProdFinEquiv).trans finSumFinEquiv).trans
        (finCongr hcard)
    refine ⟨Matrix.reindex e e (ordinaryPowerSumBlockMatrix K N m), fun r c ↦ ?_, ?_⟩
    · simpa using totalDegree_ordinaryPowerSumBlockMatrix_le K N m (e.symm r) (e.symm c)
    · rw [det_reindex_self, det_ordinaryPowerSumBlockMatrix]

/-- **Ordinary determinantal complexity upper bound for $F_{N,d}$**: over every commutative ring
`K`, for all `N : ℕ` and `1 ≤ d`, `\dc(F_{N,d}) ≤ 1 + N(d - 1)` (`main.tex:974`). -/
theorem detComplexity_diagonalPowerSum_le (K : Type*) [CommRing K] (N : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    detComplexity (diagonalPowerSum K N d) ≤ (1 + N * (d - 1) : ℕ) :=
  Cslib.Circuits.Arithmetic.determinantalComplexity_le (hasDetRep_diagonalPowerSum K N hd)

/-- **Ordinary determinantal representation of $F_n$ of size $1 + n(n-1)$** (`main.tex:899`). -/
theorem hasDetRep_fermatPowerSum (K : Type*) [CommRing K] {n : ℕ} (hn : 1 ≤ n) :
    HasDetRep (fermatPowerSum K n) (1 + n * (n - 1)) :=
  hasDetRep_diagonalPowerSum K n hn

/-- **Ordinary determinantal complexity upper bound `\dc(F_n) ≤ 1 + n(n - 1)`** (`main.tex:899`). -/
theorem detComplexity_fermatPowerSum_le (K : Type*) [CommRing K] {n : ℕ} (hn : 1 ≤ n) :
    detComplexity (fermatPowerSum K n) ≤ (1 + n * (n - 1) : ℕ) :=
  detComplexity_diagonalPowerSum_le K n hn

end OrdinaryUpperBound

/-! ### 3. Symmetric representation of size $1 + 2N(d-1)$ (Section 8.2 & Section 8.3) -/

section SymmetricUpperBound

/-- The symmetric $2(m+1) \times 2(m+1)$ block $C(t) = \begin{pmatrix} 0 & T(t)^{\mathsf T} \\
T(t) & 0 \end{pmatrix}$ (`main.tex:909-913`). -/
def symmShiftPairBlock {R : Type*} [Ring R] (m : ℕ) (t : R) :
    Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) R :=
  Matrix.fromBlocks 0 (upperShiftUnit m t)ᵀ (upperShiftUnit m t) 0

/-- Explicit inverse $C(t)^{-1} = \begin{pmatrix} 0 & T(t)^{-1} \\ (T(t)^{-1})^{\mathsf T} & 0
\end{pmatrix}$ (`main.tex:921-925`). -/
def symmShiftPairBlockInv {R : Type*} [Semiring R] (m : ℕ) (t : R) :
    Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) R :=
  Matrix.fromBlocks 0 (upperShiftInv m t) (upperShiftInv m t)ᵀ 0

theorem isSymm_symmShiftPairBlock {R : Type*} [Ring R] (m : ℕ) (t : R) :
    (symmShiftPairBlock m t).IsSymm := by
  rw [IsSymm, symmShiftPairBlock, fromBlocks_transpose, transpose_zero, transpose_transpose]

@[simp]
theorem symmShiftPairBlock_mul_inv {R : Type*} [CommRing R] (m : ℕ) (t : R) :
    symmShiftPairBlock m t * symmShiftPairBlockInv m t = 1 := by
  rw [symmShiftPairBlock, symmShiftPairBlockInv, fromBlocks_multiply]
  have h1 : (upperShiftUnit m t)ᵀ * (upperShiftInv m t)ᵀ = 1 := by
    rw [← transpose_mul, upperShiftInv_mul_upperShiftUnit, transpose_one]
  simp [h1, upperShiftUnit_mul_upperShiftInv]

@[simp]
theorem symmShiftPairBlockInv_mul {R : Type*} [CommRing R] (m : ℕ) (t : R) :
    symmShiftPairBlockInv m t * symmShiftPairBlock m t = 1 := by
  rw [symmShiftPairBlock, symmShiftPairBlockInv, fromBlocks_multiply]
  have h1 : (upperShiftInv m t)ᵀ * (upperShiftUnit m t)ᵀ = 1 := by
    rw [← transpose_mul, upperShiftUnit_mul_upperShiftInv, transpose_one]
  simp [h1, upperShiftInv_mul_upperShiftUnit]

private lemma det_symmShiftPairBlock_eq_zero_eval {R : Type*} [CommRing R] (m : ℕ) (t : R) :
    (symmShiftPairBlock m t).det = (symmShiftPairBlock m (0 : R)).det := by
  have hfact :
      symmShiftPairBlock m t =
        symmShiftPairBlock m (0 : R) *
          fromBlocks (upperShiftUnit m t) 0 0 (upperShiftUnit m t)ᵀ := by
    rw [symmShiftPairBlock, symmShiftPairBlock, upperShiftUnit_zero, transpose_one,
      fromBlocks_multiply]
    simp
  rw [hfact, det_mul, det_fromBlocks_zero₁₂, det_transpose, det_upperShiftUnit, mul_one, mul_one]

private lemma det_symmShiftPairBlock_sq {R : Type*} [CommRing R] (m : ℕ) (t : R) :
    (symmShiftPairBlock m t).det ^ 2 = 1 := by
  rw [det_symmShiftPairBlock_eq_zero_eval, sq, ← det_mul]
  have hmul : symmShiftPairBlock m (0 : R) * symmShiftPairBlock m (0 : R) = 1 := by
    rw [symmShiftPairBlock, upperShiftUnit_zero, transpose_one, fromBlocks_multiply]
    simp
  rw [hmul, det_one]

private lemma map_det_symmShiftPairBlock_zero {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (m : ℕ) :
    f (symmShiftPairBlock m (0 : R)).det = (symmShiftPairBlock m (0 : S)).det := by
  have hmap : (symmShiftPairBlock m (0 : R)).map f = symmShiftPairBlock m (0 : S) := by
    rw [symmShiftPairBlock, symmShiftPairBlock, upperShiftUnit_zero, upperShiftUnit_zero,
      transpose_one, fromBlocks_map]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap]

/-- The block-indexed symmetric matrix $M_{\mathrm{sym}}(X) = \begin{pmatrix} 0 & w^{\mathsf T} \\
w & C \end{pmatrix}$ on `Unit ⊕ ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin N)` with scaling scalar
`tau : K` (`main.tex:949-951` and `main.tex:1009-1010`). -/
noncomputable def symmPowerSumBlockMatrix {K : Type*} [CommRing K] (N m : ℕ) (tau : K) :
    Matrix (Unit ⊕ ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin N))
      (Unit ⊕ ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin N)) (MvPolynomial (Fin N) K) :=
  let w : (Fin (m + 1) ⊕ Fin (m + 1)) × Fin N → MvPolynomial (Fin N) K := fun p ↦
    match p.1 with
    | Sum.inl a => if a = 0 then C tau * X p.2 else 0
    | Sum.inr a => if a = Fin.last m then X p.2 else 0
  Matrix.fromBlocks 0
    (Matrix.of fun _ p ↦ w p)
    (Matrix.of fun p _ ↦ w p)
    (Matrix.blockDiagonal fun i : Fin N ↦ symmShiftPairBlock m (X i))

private lemma isSymm_symmPowerSumBlockMatrix {K : Type*} [CommRing K] (N m : ℕ) (tau : K) :
    (symmPowerSumBlockMatrix N m tau).IsSymm := by
  rw [IsSymm, symmPowerSumBlockMatrix, fromBlocks_transpose, transpose_zero,
    blockDiagonal_transpose]
  have hC :
      (fun i : Fin N ↦ (symmShiftPairBlock m (X i : MvPolynomial (Fin N) K))ᵀ) =
        fun i : Fin N ↦ symmShiftPairBlock m (X i) := by
    funext i
    exact isSymm_symmShiftPairBlock m (X i)
  rw [hC]
  rfl

private lemma totalDegree_symmPowerSumBlockMatrix_le {K : Type*} [CommRing K] (N m : ℕ)
    (tau : K) (r c : Unit ⊕ ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin N)) :
    (symmPowerSumBlockMatrix N m tau r c).totalDegree ≤ 1 := by
  rcases r with (⟨⟩ | ⟨a | a, i⟩) <;> rcases c with (⟨⟩ | ⟨b | b, j⟩)
  · simp [symmPowerSumBlockMatrix]
  · simp only [symmPowerSumBlockMatrix, fromBlocks_apply₁₂, of_apply]
    split_ifs
    · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X_le_one])
    · simp
  · simp only [symmPowerSumBlockMatrix, fromBlocks_apply₁₂, of_apply]
    split_ifs
    · exact totalDegree_X_le_one _
    · simp
  · simp only [symmPowerSumBlockMatrix, fromBlocks_apply₂₁, of_apply]
    split_ifs
    · exact (totalDegree_mul _ _).trans (by simp [totalDegree_X_le_one])
    · simp
  · simp [symmPowerSumBlockMatrix, fromBlocks_apply₂₂, blockDiagonal_apply, symmShiftPairBlock]
  · simp only [symmPowerSumBlockMatrix, fromBlocks_apply₂₂, blockDiagonal_apply]
    split_ifs
    · simpa [symmShiftPairBlock] using totalDegree_upperShiftUnit_X_le m i b a
    · simp
  · simp only [symmPowerSumBlockMatrix, fromBlocks_apply₂₁, of_apply]
    split_ifs
    · exact totalDegree_X_le_one _
    · simp
  · simp only [symmPowerSumBlockMatrix, fromBlocks_apply₂₂, blockDiagonal_apply]
    split_ifs
    · simpa [symmShiftPairBlock] using totalDegree_upperShiftUnit_X_le m i a b
    · simp
  · simp [symmPowerSumBlockMatrix, fromBlocks_apply₂₂, blockDiagonal_apply, symmShiftPairBlock]

private lemma det_symmPowerSumBlockMatrix {K : Type*} [CommRing K] (N m : ℕ) (tau : K) :
    (symmPowerSumBlockMatrix N m tau).det =
      C (-(((symmShiftPairBlock m (0 : K)).det) ^ N) * (2 * tau)) *
        diagonalPowerSum K N (m + 2) := by
  let C_mat :=
    Matrix.blockDiagonal fun i : Fin N ↦ symmShiftPairBlock m (X i : MvPolynomial (Fin N) K)
  let C_inv :=
    Matrix.blockDiagonal fun i : Fin N ↦ symmShiftPairBlockInv m (X i : MvPolynomial (Fin N) K)
  have hCC : C_mat * C_inv = 1 := by
    dsimp [C_mat, C_inv]
    rw [← blockDiagonal_mul]
    simp only [symmShiftPairBlock_mul_inv]
    exact blockDiagonal_one
  have hC_invC : C_inv * C_mat = 1 := by
    dsimp [C_mat, C_inv]
    rw [← blockDiagonal_mul]
    simp only [symmShiftPairBlockInv_mul]
    exact blockDiagonal_one
  let _ : Invertible C_mat := ⟨C_inv, hC_invC, hCC⟩
  let sig : K := ((symmShiftPairBlock m (0 : K)).det) ^ N
  have hdetC : C_mat.det = C sig := by
    dsimp [C_mat, sig]
    rw [det_blockDiagonal, map_pow]
    simp_rw [det_symmShiftPairBlock_eq_zero_eval,
      ← map_det_symmShiftPairBlock_zero (C : K →+* MvPolynomial (Fin N) K) m]
    simp [Finset.prod_const]
  rw [symmPowerSumBlockMatrix]
  let w : (Fin (m + 1) ⊕ Fin (m + 1)) × Fin N → MvPolynomial (Fin N) K := fun p ↦
    match p.1 with
    | Sum.inl a => if a = 0 then C tau * X p.2 else 0
    | Sum.inr a => if a = Fin.last m then X p.2 else 0
  let W_row : Matrix Unit ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin N) (MvPolynomial (Fin N) K) :=
    Matrix.of fun _ p ↦ w p
  let W_col : Matrix ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin N) Unit (MvPolynomial (Fin N) K) :=
    Matrix.of fun p _ ↦ w p
  change (Matrix.fromBlocks 0 W_row W_col C_mat).det = _
  rw [det_fromBlocks₂₂, hdetC]
  change C sig * (0 - W_row * C_inv * W_col).det = _
  rw [det_unique, Matrix.sub_apply, Matrix.zero_apply, zero_sub, Matrix.mul_assoc]
  have hquad : (W_row * (C_inv * W_col)) default default =
      C (2 * tau) * diagonalPowerSum K N (m + 2) := by
    simp only [W_row, W_col, C_inv, Matrix.mul_apply, of_apply, Fintype.sum_prod_type_right]
    rw [diagonalPowerSum_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner :
        ∀ p : Fin (m + 1) ⊕ Fin (m + 1),
          (∑ j : Fin N, ∑ q : Fin (m + 1) ⊕ Fin (m + 1),
              (if i = j then symmShiftPairBlockInv m (X i) p q else 0) * w (q, j)) =
            ∑ q : Fin (m + 1) ⊕ Fin (m + 1),
              symmShiftPairBlockInv m (X i) p q * w (q, i) := fun p ↦ by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · intro h
        exact (h (Finset.mem_univ i)).elim
    simp only [blockDiagonal_apply]
    simp_rw [hinner]
    rw [Fintype.sum_sum_type]
    have hleft :
        (∑ a : Fin (m + 1),
            w (Sum.inl a, i) *
              ∑ q : Fin (m + 1) ⊕ Fin (m + 1),
                symmShiftPairBlockInv m (X i) (Sum.inl a) q * w (q, i)) =
          C tau * (X i : MvPolynomial (Fin N) K) ^ (m + 2) := by
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · rw [Fintype.sum_sum_type]
        have hl0 :
            (∑ b : Fin (m + 1),
                symmShiftPairBlockInv m (X i) (Sum.inl 0) (Sum.inl b) * w (Sum.inl b, i)) = 0 := by
          simp [symmShiftPairBlockInv]
        rw [hl0, zero_add, Finset.sum_eq_single (Fin.last m)]
        · simp only [w, ↓reduceIte, symmShiftPairBlockInv, fromBlocks_apply₁₂,
            upperShiftInv_zero_last]
          ring
        · intro b _ hbm
          simp [w, hbm]
        · intro h
          exact (h (Finset.mem_univ _)).elim
      · intro a _ ha0
        simp [w, ha0]
      · intro h
        exact (h (Finset.mem_univ 0)).elim
    have hright :
        (∑ a : Fin (m + 1),
            w (Sum.inr a, i) *
              ∑ q : Fin (m + 1) ⊕ Fin (m + 1),
                symmShiftPairBlockInv m (X i) (Sum.inr a) q * w (q, i)) =
          C tau * (X i : MvPolynomial (Fin N) K) ^ (m + 2) := by
      rw [Finset.sum_eq_single (Fin.last m)]
      · rw [Fintype.sum_sum_type]
        have hr0 :
            (∑ b : Fin (m + 1),
                symmShiftPairBlockInv m (X i) (Sum.inr (Fin.last m)) (Sum.inr b) *
                  w (Sum.inr b, i)) = 0 := by
          simp [symmShiftPairBlockInv]
        rw [hr0, add_zero, Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp only [w, ↓reduceIte, symmShiftPairBlockInv, fromBlocks_apply₂₁, transpose_apply,
            upperShiftInv_zero_last]
          ring
        · intro b _ hb0
          simp [w, hb0]
        · intro h
          exact (h (Finset.mem_univ 0)).elim
      · intro a _ hal
        simp [w, hal]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    rw [hleft, hright, map_mul, map_ofNat]
    ring
  rw [hquad]
  simp only [map_mul, map_neg]
  ring

/-- **Section 8.2 & Section 8.3 (Symmetric determinantal representation of $F_{N,d}$)**: over any
commutative ring `K` in which `2` is a unit, for all `N : ℕ` and `1 ≤ d`, the diagonal power sum
$F_{N,d}$ admits a transpose-symmetric affine-linear determinantal representation of size
`1 + 2 * N * (d - 1)` (`main.tex:956-958`, `main.tex:977`, `main.tex:1008-1010`). -/
theorem hasSymmDetRep_diagonalPowerSum {K : Type*} [CommRing K] (h2 : IsUnit (2 : K))
    (N : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    HasSymmDetRep (diagonalPowerSum K N d) (1 + 2 * N * (d - 1)) := by
  by_cases hd1 : d = 1
  · subst hd1
    simp only [Nat.sub_self, mul_zero, add_zero]
    refine ⟨Matrix.of fun (_ _ : Fin 1) ↦ ∑ i : Fin N, (X i : MvPolynomial (Fin N) K),
      Matrix.ext fun i j ↦ by rw [Subsingleton.elim i j]; rfl, fun _ _ ↦ ?_, ?_⟩
    · simp only [of_apply]
      exact totalDegree_finsetSum_le fun i _ ↦ totalDegree_X_le_one i
    · simp [det_unique, diagonalPowerSum_one]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 2 := ⟨d - 2, by omega⟩
    let sig : K := ((symmShiftPairBlock m (0 : K)).det) ^ N
    have hsig_sq : sig ^ 2 = 1 := by
      dsimp [sig]
      rw [← pow_mul, mul_comm N 2, pow_mul, det_symmShiftPairBlock_sq m (0 : K), one_pow]
    let tau : K := -sig * (↑h2.unit⁻¹ : K)
    have h2tau : 2 * tau = -sig := by
      dsimp [tau]
      calc
        (2 : K) * (-sig * (↑h2.unit⁻¹ : K)) = -sig * ((2 : K) * (↑h2.unit⁻¹ : K)) := by ring
        _ = -sig * 1 := by rw [IsUnit.mul_val_inv h2]
        _ = -sig := mul_one _
    have hcard : 1 + ((m + 1 + (m + 1)) * N) = 1 + 2 * N * (m + 2 - 1) := by
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hsub]
      ring
    let e : Unit ⊕ ((Fin (m + 1) ⊕ Fin (m + 1)) × Fin N) ≃ Fin (1 + 2 * N * (m + 2 - 1)) :=
      ((Equiv.sumCongr finOneEquiv.symm
          ((Equiv.prodCongrLeft fun _ ↦ finSumFinEquiv).trans finProdFinEquiv)).trans
        finSumFinEquiv).trans (finCongr hcard)
    refine ⟨Matrix.reindex e e (symmPowerSumBlockMatrix N m tau), ?_, fun r c ↦ ?_, ?_⟩
    · rw [isSymm_reindex_iff]
      exact isSymm_symmPowerSumBlockMatrix N m tau
    · simpa using totalDegree_symmPowerSumBlockMatrix_le N m tau (e.symm r) (e.symm c)
    · rw [det_reindex_self, det_symmPowerSumBlockMatrix, h2tau]
      have hcoef : -sig * -sig = 1 := by
        calc
          -sig * -sig = sig ^ 2 := by ring
          _ = 1 := hsig_sq
      rw [hcoef, map_one, one_mul]

/-- **Symmetric determinantal complexity upper bound for $F_{N,d}$**: over any commutative ring `K`
in which `2` is a unit, for all `N : ℕ` and `1 ≤ d`, `\sdc(F_{N,d}) ≤ 1 + 2N(d - 1)`
(`main.tex:977`). -/
theorem symmDetComplexity_diagonalPowerSum_le {K : Type*} [CommRing K] (h2 : IsUnit (2 : K))
    (N : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    symmDetComplexity (diagonalPowerSum K N d) ≤ (1 + 2 * N * (d - 1) : ℕ) :=
  symmDetComplexity_le (hasSymmDetRep_diagonalPowerSum h2 N hd)

/-- **Symmetric determinantal representation of $F_n$ of size $1 + 2n(n-1)$**
(`main.tex:956-958`). -/
theorem hasSymmDetRep_fermatPowerSum {K : Type*} [CommRing K] (h2 : IsUnit (2 : K))
    {n : ℕ} (hn : 1 ≤ n) :
    HasSymmDetRep (fermatPowerSum K n) (1 + 2 * n * (n - 1)) :=
  hasSymmDetRep_diagonalPowerSum h2 n hn

/-- **Symmetric determinantal complexity upper bound `\sdc(F_n) ≤ 1 + 2n(n - 1)`**
(`main.tex:956-958`). -/
theorem symmDetComplexity_fermatPowerSum_le {K : Type*} [CommRing K] (h2 : IsUnit (2 : K))
    {n : ℕ} (hn : 1 ≤ n) :
    symmDetComplexity (fermatPowerSum K n) ≤ (1 + 2 * n * (n - 1) : ℕ) :=
  symmDetComplexity_diagonalPowerSum_le h2 n hn

end SymmetricUpperBound

end Papers.arxiv_2606_11090
