module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Pellegrino, Anselmo Raposo,
   "Hilbertian Kahane--Salem--Zygmund Inequalities: Extremizers and Quantitative Gaps",
   arXiv:2608.08246, https://arxiv.org/abs/2608.08246. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08246.Defs

import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Hadamard Orders, Hurwitz--Radon Families, and the Geramita--Pullman Theorem

This module establishes the algebraic theory of Hadamard orders and real/integral Hurwitz--Radon
matrix families required for the exact and asymptotic Hilbertian Kahane--Salem--Zygmund
constructions and square-dimension classifications:

1. Closure of `IsHadamardOrder` under multiplication (via Kronecker products) and powers, together
   with explicit Hadamard matrices of orders $1$, $2$, $2^a$, $4$, $8$, $12$ (the Paley order-$12$
   construction), and $4^u 12^v$.
2. Preservation of `IsSignMatrix` under right multiplication by integral orthogonal matrices
   (signed permutation matrices).
3. The Geramita--Pullman existence theorem: for every $n > 0$, there exists an integral
   Hurwitz--Radon family of $\rho(n) - 1$ matrices in $M_n(\mathbb{Z})$.
4. The classical real Hurwitz--Radon upper bound: any real (and hence any integral) Hurwitz--Radon
   family of order $n > 0$ has cardinality at most $\rho(n) - 1$.

## Main declarations

* `Papers.arxiv_2608_08246.isHadamardOrder_one`,
  `Papers.arxiv_2608_08246.isHadamardOrder_two`,
  `Papers.arxiv_2608_08246.IsHadamardOrder.mul`,
  `Papers.arxiv_2608_08246.IsHadamardOrder.pow`,
  `Papers.arxiv_2608_08246.isHadamardOrder_two_pow`,
  `Papers.arxiv_2608_08246.isHadamardOrder_four`,
  `Papers.arxiv_2608_08246.isHadamardOrder_eight`,
  `Papers.arxiv_2608_08246.isHadamardOrder_twelve`,
  `Papers.arxiv_2608_08246.isHadamardOrder_four_pow_mul_twelve_pow`,
  `Papers.arxiv_2608_08246.isHadamardOrder_of_mem_one_two_four_eight`: base cases and
  multiplicative closure of Hadamard orders.
* `Papers.arxiv_2608_08246.isSignMatrix_mul_int_orthogonal`,
  `Papers.arxiv_2608_08246.isSignMatrix_mul_int_orthogonal_of_mul_transpose`: right multiplication
  of a sign matrix by an integral orthogonal matrix preserves the sign-matrix property.
* `Papers.arxiv_2608_08246.exists_isIntegralHurwitzRadonFamily`,
  `Papers.arxiv_2608_08246.exists_isIntegralHurwitzRadonFamily_of_le`: Geramita--Pullman existence
  of integral Hurwitz--Radon families of size $\rho(n) - 1$ (and any $s \le \rho(n) - 1$).
* `Papers.arxiv_2608_08246.card_le_hurwitzRadon_sub_one_of_isHurwitzRadonFamily`,
  `Papers.arxiv_2608_08246.card_le_hurwitzRadon_sub_one_of_isIntegralHurwitzRadonFamily`,
  `Papers.arxiv_2608_08246.isHurwitzRadonFamily_iff_tauCeti`:
  Hurwitz--Radon upper bound $s \le \rho(n) - 1$ for real and integral families (using the
  canonical `TauCeti.radonHurwitz` function) and equivalence with `TauCeti.IsHurwitzRadonFamily`.

## Source correspondence

* Section 2.2: Hadamard orders in powers of $2$, order $12$, and Kronecker products; real and
  integral Hurwitz--Radon theorem (Geramita--Pullman); preservation of sign matrices under right
  multiplication by integral orthogonal matrices.
* Section 3.2 (Corollary on $\Lambda(n, n, n) = \sqrt{n}$): uses `TauCeti.radonHurwitz_le_self`
  and `TauCeti.radonHurwitz_eq_self_iff` from `PaperLib.AlgebraicTopology.Sphere.RadonHurwitz`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Kronecker Quaternion

namespace Papers.arxiv_2608_08246

/-! ### 1. Hadamard orders: base cases and Kronecker closure -/

section HadamardOrders

/-- Order $1$ is a Hadamard order, witnessed by the $1 \times 1$ identity matrix. -/
theorem isHadamardOrder_one : IsHadamardOrder 1 := by
  rw [isHadamardOrder_iff]
  refine ⟨Nat.zero_lt_one, 1, ?_⟩
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · fin_cases i; fin_cases j; simp
  · ext i j; fin_cases i; fin_cases j; simp
  · ext i j; fin_cases i; fin_cases j; simp

/-- Order $2$ is a Hadamard order, witnessed by Sylvester's $2 \times 2$ matrix
$\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$. -/
theorem isHadamardOrder_two : IsHadamardOrder 2 := by
  rw [isHadamardOrder_iff]
  let H : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
  refine ⟨by decide, H, ?_⟩
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Hadamard orders are closed under multiplication, via the Kronecker product of Hadamard
matrices. -/
theorem IsHadamardOrder.mul {s t : ℕ} (hs : IsHadamardOrder s) (ht : IsHadamardOrder t) :
    IsHadamardOrder (s * t) := by
  rw [isHadamardOrder_iff] at hs ht ⊢
  rcases hs with ⟨hs0, H, hH⟩
  rcases ht with ⟨ht0, K, hK⟩
  exact ⟨Nat.mul_pos hs0 ht0, (H ⊗ₖ K).reindex finProdFinEquiv finProdFinEquiv,
    (hH.kronecker hK).reindex finProdFinEquiv finProdFinEquiv⟩

/-- Natural-number powers of a Hadamard order are Hadamard orders. -/
theorem IsHadamardOrder.pow {n : ℕ} (hn : IsHadamardOrder n) :
    ∀ k : ℕ, IsHadamardOrder (n ^ k)
  | 0 => by simpa using isHadamardOrder_one
  | k + 1 => by rw [pow_succ]; exact (hn.pow k).mul hn

/-- Every power of two $2^a$ is a Hadamard order. -/
theorem isHadamardOrder_two_pow (a : ℕ) : IsHadamardOrder (2 ^ a) :=
  isHadamardOrder_two.pow a

/-- Order $4$ is a Hadamard order. -/
theorem isHadamardOrder_four : IsHadamardOrder 4 := by
  simpa using isHadamardOrder_two_pow 2

/-- Order $8$ is a Hadamard order. -/
theorem isHadamardOrder_eight : IsHadamardOrder 8 := by
  simpa using isHadamardOrder_two_pow 3

/-- Entry function for the Paley Hadamard matrix of order $12$, constructed by bordering the
$11 \times 11$ quadratic-residue tournament matrix modulo $11$ (with nonzero squares
$\{1, 3, 4, 5, 9\} \bmod 11$). -/
private def paley12Entry (i j : Fin 12) : ℤ :=
  if i.val = 0 then 1
  else if j.val = 0 then -1
  else if i = j then 1
  else
    let d := (i.val + 11 - j.val) % 11
    if d = 1 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 9 then 1 else -1

private theorem paley12Entry_pm_one :
    ∀ i j : Fin 12, paley12Entry i j = 1 ∨ paley12Entry i j = -1 := by decide

private theorem paley12Entry_row_orth :
    ∀ i j : Fin 12, (∑ k : Fin 12, paley12Entry i k * paley12Entry j k) =
      if i = j then 12 else 0 := by decide

private theorem paley12Entry_col_orth :
    ∀ i j : Fin 12, (∑ k : Fin 12, paley12Entry k i * paley12Entry k j) =
      if i = j then 12 else 0 := by decide

/-- Order $12$ is a Hadamard order, witnessed by the Paley order-$12$ Hadamard matrix. -/
theorem isHadamardOrder_twelve : IsHadamardOrder 12 := by
  rw [isHadamardOrder_iff]
  refine ⟨by decide, Matrix.of paley12Entry, ?_⟩
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    exact paley12Entry_pm_one i j
  · ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply] using paley12Entry_row_orth i j
  · ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply] using paley12Entry_col_orth i j

/-- Every product $4^u 12^v$ ($u, v \in \mathbb{N}$) is a Hadamard order. -/
theorem isHadamardOrder_four_pow_mul_twelve_pow (u v : ℕ) :
    IsHadamardOrder (4 ^ u * 12 ^ v) :=
  (isHadamardOrder_four.pow u).mul (isHadamardOrder_twelve.pow v)

/-- Each of the four Hurwitz--Radon fixed-point dimensions $1, 2, 4, 8$ is a Hadamard order. -/
theorem isHadamardOrder_of_mem_one_two_four_eight {n : ℕ}
    (hn : n ∈ ({1, 2, 4, 8} : Finset ℕ)) : IsHadamardOrder n := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact isHadamardOrder_one
  · exact isHadamardOrder_two
  · exact isHadamardOrder_four
  · exact isHadamardOrder_eight

end HadamardOrders

/-! ### 2. Integral orthogonal matrices preserve sign matrices -/

section SignMatrixOrthogonal

/-- Right multiplication of a real sign matrix $H$ by an integral matrix $E$ satisfying
$E^T E = I$ produces a real sign matrix, since each column of $E$ has a single nonzero entry
equal to $\pm 1$. -/
theorem isSignMatrix_mul_int_orthogonal {m n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix m n ℝ} (hH : IsSignMatrix H) {E : Matrix n n ℤ} (hE : Eᵀ * E = 1) :
    IsSignMatrix (H * E.map (Int.castRingHom ℝ)) := by
  rw [isSignMatrix_iff] at hH ⊢
  intro i j
  have hsum : ∑ k : n, E k j * E k j = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hE j) j
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : n, E k₀ j ≠ 0 := by
    by_contra! h0
    simp [h0] at hsum
  have hge1 : ∀ k : n, E k j ≠ 0 → 1 ≤ E k j * E k j := fun k hk ↦ by
    have hsplit : E k j ≤ -1 ∨ 1 ≤ E k j := by omega
    rcases hsplit with h | h <;> nlinarith
  have hzero : ∀ k : n, k ≠ k₀ → E k j = 0 := by
    intro k hk
    by_contra hknz
    have hle : ∑ x ∈ ({k₀, k} : Finset n), E x j * E x j ≤ ∑ x : n, E x j * E x j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ mul_self_nonneg _
    rw [Finset.sum_pair hk.symm, hsum] at hle
    linarith [hge1 k₀ hk₀, hge1 k hknz]
  have hk₀_sq : E k₀ j * E k₀ j = 1 := by
    rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [hzero k hk]) (by simp)] at hsum
    exact hsum
  have hk₀_pm : E k₀ j = 1 ∨ E k₀ j = -1 := mul_self_eq_one_iff.mp hk₀_sq
  have hentry : (H * E.map (Int.castRingHom ℝ)) i j = H i k₀ * (E k₀ j : ℝ) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single k₀ (fun k _ hk ↦ ?_) (by simp)
    simp [hzero k hk]
  rw [hentry]
  rcases hH i k₀ with hHi | hHi <;> rcases hk₀_pm with hEk | hEk <;> simp [hHi, hEk]

/-- Variant of `isSignMatrix_mul_int_orthogonal` assuming $E E^T = I$ instead of $E^T E = I$. -/
theorem isSignMatrix_mul_int_orthogonal_of_mul_transpose {m n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix m n ℝ} (hH : IsSignMatrix H) {E : Matrix n n ℤ} (hE : E * Eᵀ = 1) :
    IsSignMatrix (H * E.map (Int.castRingHom ℝ)) :=
  isSignMatrix_mul_int_orthogonal hH (mul_eq_one_comm.mp hE)

end SignMatrixOrthogonal

/-! ### 3. Geramita--Pullman existence theorem over $\mathbb{Z}$ -/

section GeramitaPullman

/-- Reindexed Kronecker product of square integer matrices on `Fin (m * k)`. -/
private def kronFin {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (B : Matrix (Fin k) (Fin k) ℤ) :
    Matrix (Fin (m * k)) (Fin (m * k)) ℤ :=
  (A ⊗ₖ B).reindex finProdFinEquiv finProdFinEquiv

private theorem kronFin_mul {m k : ℕ} (A₁ A₂ : Matrix (Fin m) (Fin m) ℤ)
    (B₁ B₂ : Matrix (Fin k) (Fin k) ℤ) :
    kronFin A₁ B₁ * kronFin A₂ B₂ = kronFin (A₁ * A₂) (B₁ * B₂) := by
  simp [kronFin, Matrix.submatrix_mul_equiv, Matrix.mul_kronecker_mul]

private theorem kronFin_transpose {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (B : Matrix (Fin k) (Fin k) ℤ) :
    (kronFin A B)ᵀ = kronFin Aᵀ Bᵀ := by
  ext i j
  simp [kronFin]

private theorem kronFin_neg_left {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (B : Matrix (Fin k) (Fin k) ℤ) :
    kronFin (-A) B = -kronFin A B := by
  ext i j
  simp [kronFin]

private theorem kronFin_neg_right {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (B : Matrix (Fin k) (Fin k) ℤ) :
    kronFin A (-B) = -kronFin A B := by
  ext i j
  simp [kronFin]

private theorem kronFin_one_one (m k : ℕ) :
    kronFin (1 : Matrix (Fin m) (Fin m) ℤ) (1 : Matrix (Fin k) (Fin k) ℤ) = 1 := by
  simp [kronFin]

/-- Helper constructor for `IsIntegralHurwitzRadonFamily` from skew-symmetry, square equal to
$-I$, and pairwise anticommutation. -/
private theorem isIntegralHurwitzRadonFamily_of_sq_eq_neg_one {n s : ℕ}
    {E : Fin s → Matrix (Fin n) (Fin n) ℤ}
    (htr : ∀ i, (E i)ᵀ = -E i)
    (hsq : ∀ i, E i * E i = -1)
    (hanti : ∀ ⦃i j⦄, i ≠ j → E i * E j = -(E j * E i)) :
    IsIntegralHurwitzRadonFamily E where
  transpose_eq_neg := htr
  transpose_mul_self i := by rw [htr i, Matrix.neg_mul, hsq i, neg_neg]
  mul_anticomm := hanti

/-- Cast an integral Hurwitz--Radon family across equal matrix orders and cardinalities. -/
private theorem IsIntegralHurwitzRadonFamily.castDims {n n' s s' : ℕ} (hn : n = n') (hs : s = s')
    {E : Fin s → Matrix (Fin n) (Fin n) ℤ} (hE : IsIntegralHurwitzRadonFamily E) :
    ∃ E' : Fin s' → Matrix (Fin n') (Fin n') ℤ, IsIntegralHurwitzRadonFamily E' := by
  subst hn; subst hs; exact ⟨E, hE⟩

/-- Skew-symmetric $2 \times 2$ integer block
$J_2 = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ satisfying $J_2^T = -J_2$ and
$J_2^2 = -I_2$. -/
private def pauliJ : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0

/-- Symmetric $2 \times 2$ integer involution
$X_2 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
private def pauliX : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i ≠ j then 1 else 0

/-- Symmetric $2 \times 2$ integer involution
$Z_2 = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
private def pauliZ : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

private theorem pauliJ_transpose : pauliJᵀ = -pauliJ := by decide
private theorem pauliX_transpose : pauliXᵀ = pauliX := by decide
private theorem pauliZ_transpose : pauliZᵀ = pauliZ := by decide
private theorem pauliJ_sq : pauliJ * pauliJ = -1 := by decide
private theorem pauliX_sq : pauliX * pauliX = 1 := by decide
private theorem pauliZ_sq : pauliZ * pauliZ = 1 := by decide
private theorem pauliJ_mul_pauliX : pauliJ * pauliX = -(pauliX * pauliJ) := by decide
private theorem pauliX_mul_pauliJ : pauliX * pauliJ = -(pauliJ * pauliX) := by decide
private theorem pauliJ_mul_pauliZ : pauliJ * pauliZ = -(pauliZ * pauliJ) := by decide
private theorem pauliZ_mul_pauliJ : pauliZ * pauliJ = -(pauliJ * pauliZ) := by decide
private theorem pauliX_mul_pauliZ : pauliX * pauliZ = -(pauliZ * pauliX) := by decide
private theorem pauliZ_mul_pauliX : pauliZ * pauliX = -(pauliX * pauliZ) := by decide

/-- Left-quaternion family of $3$ skew-symmetric orthogonal anticommuting matrices in
$M_4(\mathbb{Z})$. -/
private def quatLeft : Fin 3 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => kronFin pauliJ (1 : Matrix (Fin 2) (Fin 2) ℤ)
  | 1 => kronFin pauliX pauliJ
  | 2 => kronFin pauliZ pauliJ

/-- Right-quaternion family of $3$ skew-symmetric orthogonal anticommuting matrices in
$M_4(\mathbb{Z})$, commuting elementwise with `quatLeft`. -/
private def quatRight : Fin 3 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => kronFin (1 : Matrix (Fin 2) (Fin 2) ℤ) pauliJ
  | 1 => kronFin pauliJ pauliX
  | 2 => kronFin pauliJ pauliZ

private theorem isIntegralHurwitzRadonFamily_quatLeft :
    IsIntegralHurwitzRadonFamily quatLeft :=
  ⟨by decide, by decide, by decide⟩

private theorem isIntegralHurwitzRadonFamily_quatRight :
    IsIntegralHurwitzRadonFamily quatRight :=
  ⟨by decide, by decide, by decide⟩

private theorem quatLeft_comm_quatRight :
    ∀ i j : Fin 3, quatLeft i * quatRight j = quatRight j * quatLeft i := by decide

/-- Doubling construction combining two elementwise-commuting integral Hurwitz--Radon families of
sizes $s_1, s_2$ in $M_m(\mathbb{Z})$ into an integral Hurwitz--Radon family of size
$s_1 + 1 + s_2$ in $M_{2m}(\mathbb{Z})$. -/
private def combineCommutingHR {m s₁ s₂ : ℕ}
    (P : Fin s₁ → Matrix (Fin m) (Fin m) ℤ) (Q : Fin s₂ → Matrix (Fin m) (Fin m) ℤ) :
    Fin ((s₁ + 1) + s₂) → Matrix (Fin (m * 2)) (Fin (m * 2)) ℤ :=
  fun k ↦
    Sum.elim
      (fun r : Fin (s₁ + 1) ↦
        if hr : r.val < s₁ then kronFin (P ⟨r.val, hr⟩) pauliX else kronFin 1 pauliJ)
      (fun j : Fin s₂ ↦ kronFin (Q j) pauliZ)
      (finSumFinEquiv.symm k)

private theorem isIntegralHurwitzRadonFamily_combineCommutingHR {m s₁ s₂ : ℕ}
    {P : Fin s₁ → Matrix (Fin m) (Fin m) ℤ} {Q : Fin s₂ → Matrix (Fin m) (Fin m) ℤ}
    (hP : IsIntegralHurwitzRadonFamily P) (hQ : IsIntegralHurwitzRadonFamily Q)
    (hcomm : ∀ i j, P i * Q j = Q j * P i) :
    IsIntegralHurwitzRadonFamily (combineCommutingHR P Q) := by
  refine isIntegralHurwitzRadonFamily_of_sq_eq_neg_one (fun k ↦ ?_) (fun k ↦ ?_)
    (fun k₁ k₂ hk ↦ ?_)
  · dsimp only [combineCommutingHR]
    rcases finSumFinEquiv.symm k with r | j <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    · split_ifs with hr
      · rw [kronFin_transpose, hP.transpose_eq_neg, pauliX_transpose, kronFin_neg_left]
      · rw [kronFin_transpose, Matrix.transpose_one, pauliJ_transpose, kronFin_neg_right]
    · rw [kronFin_transpose, hQ.transpose_eq_neg, pauliZ_transpose, kronFin_neg_left]
  · dsimp only [combineCommutingHR]
    rcases finSumFinEquiv.symm k with r | j <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    · split_ifs with hr
      · rw [kronFin_mul, hP.sq_eq_neg_one, pauliX_sq, kronFin_neg_left, kronFin_one_one]
      · rw [kronFin_mul, Matrix.mul_one, pauliJ_sq, kronFin_neg_right, kronFin_one_one]
    · rw [kronFin_mul, hQ.sq_eq_neg_one, pauliZ_sq, kronFin_neg_left, kronFin_one_one]
  · have hsymm : finSumFinEquiv.symm k₁ ≠ finSumFinEquiv.symm k₂ :=
      fun heq ↦ hk (finSumFinEquiv.symm.injective heq)
    dsimp only [combineCommutingHR]
    rcases h₁ : finSumFinEquiv.symm k₁ with r₁ | j₁ <;>
      rcases h₂ : finSumFinEquiv.symm k₂ with r₂ | j₂ <;>
      dsimp only [Sum.elim_inl, Sum.elim_inr]
    · have hrne : r₁ ≠ r₂ := fun heq ↦ hsymm (by rw [h₁, h₂, heq])
      split_ifs with hr₁ hr₂ hr₂'
      · have hidx : (⟨r₁.val, hr₁⟩ : Fin s₁) ≠ ⟨r₂.val, hr₂⟩ :=
          fun heq ↦ hrne (Fin.ext (Fin.mk.inj heq))
        rw [kronFin_mul, kronFin_mul, hP.mul_anticomm hidx, pauliX_sq, kronFin_neg_left]
      · rw [kronFin_mul, kronFin_mul, Matrix.mul_one, Matrix.one_mul, pauliX_mul_pauliJ,
          kronFin_neg_right]
      · rw [kronFin_mul, kronFin_mul, Matrix.mul_one, Matrix.one_mul, pauliJ_mul_pauliX,
          kronFin_neg_right]
      · exfalso; omega
    · split_ifs with hr₁
      · rw [kronFin_mul, kronFin_mul, hcomm, pauliX_mul_pauliZ, kronFin_neg_right]
      · rw [kronFin_mul, kronFin_mul, Matrix.one_mul, Matrix.mul_one, pauliJ_mul_pauliZ,
          kronFin_neg_right]
    · split_ifs with hr₂
      · rw [kronFin_mul, kronFin_mul, ← hcomm, pauliZ_mul_pauliX, kronFin_neg_right]
      · rw [kronFin_mul, kronFin_mul, Matrix.one_mul, Matrix.mul_one, pauliZ_mul_pauliJ,
          kronFin_neg_right]
    · have hjne : j₁ ≠ j₂ := fun heq ↦ hsymm (by rw [h₁, h₂, heq])
      rw [kronFin_mul, kronFin_mul, hQ.mul_anticomm hjne, pauliZ_sq, kronFin_neg_left]

/-- Integral Hurwitz--Radon family of $7$ matrices in $M_8(\mathbb{Z})$. -/
private theorem exists_hr_eight :
    ∃ E : Fin 7 → Matrix (Fin 8) (Fin 8) ℤ, IsIntegralHurwitzRadonFamily E :=
  (isIntegralHurwitzRadonFamily_combineCommutingHR
    isIntegralHurwitzRadonFamily_quatLeft
    isIntegralHurwitzRadonFamily_quatRight
    quatLeft_comm_quatRight).castDims (by decide) (by decide)

/-- A family of $t$ pairwise anticommuting symmetric orthogonal involutions in $M_d(\mathbb{Z})$. -/
private structure IsSymmInvolutionFamily {d t : ℕ}
    (Y : Fin t → Matrix (Fin d) (Fin d) ℤ) : Prop where
  transpose_eq : ∀ r, (Y r)ᵀ = Y r
  sq_eq_one : ∀ r, Y r * Y r = 1
  mul_anticomm : ∀ ⦃r₁ r₂⦄, r₁ ≠ r₂ → Y r₁ * Y r₂ = -(Y r₂ * Y r₁)

private theorem IsSymmInvolutionFamily.castDims {d d' t t' : ℕ} (hd : d = d') (ht : t = t')
    {Y : Fin t → Matrix (Fin d) (Fin d) ℤ} (hY : IsSymmInvolutionFamily Y) :
    ∃ Y' : Fin t' → Matrix (Fin d') (Fin d') ℤ, IsSymmInvolutionFamily Y' := by
  subst hd; subst ht; exact ⟨Y, hY⟩

/-- From an integral Hurwitz--Radon family of size $s$ in $M_m(\mathbb{Z})$, construct $s + 2$
pairwise anticommuting symmetric involutions in $M_{2m}(\mathbb{Z})$. -/
private def symmInvolutionsOfHR {m s : ℕ} (E : Fin s → Matrix (Fin m) (Fin m) ℤ) :
    Fin (2 + s) → Matrix (Fin (m * 2)) (Fin (m * 2)) ℤ :=
  fun k ↦
    Sum.elim
      (fun r : Fin 2 ↦ if r.val = 0 then kronFin 1 pauliX else kronFin 1 pauliZ)
      (fun i : Fin s ↦ kronFin (E i) pauliJ)
      (finSumFinEquiv.symm k)

private theorem isSymmInvolutionFamily_symmInvolutionsOfHR {m s : ℕ}
    {E : Fin s → Matrix (Fin m) (Fin m) ℤ} (hE : IsIntegralHurwitzRadonFamily E) :
    IsSymmInvolutionFamily (symmInvolutionsOfHR E) where
  transpose_eq k := by
    dsimp only [symmInvolutionsOfHR]
    rcases finSumFinEquiv.symm k with r | i <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    · split_ifs
      · rw [kronFin_transpose, Matrix.transpose_one, pauliX_transpose]
      · rw [kronFin_transpose, Matrix.transpose_one, pauliZ_transpose]
    · rw [kronFin_transpose, hE.transpose_eq_neg, pauliJ_transpose, kronFin_neg_left,
        kronFin_neg_right, neg_neg]
  sq_eq_one k := by
    dsimp only [symmInvolutionsOfHR]
    rcases finSumFinEquiv.symm k with r | i <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    · split_ifs
      · rw [kronFin_mul, Matrix.mul_one, pauliX_sq, kronFin_one_one]
      · rw [kronFin_mul, Matrix.mul_one, pauliZ_sq, kronFin_one_one]
    · rw [kronFin_mul, hE.sq_eq_neg_one, pauliJ_sq, kronFin_neg_left, kronFin_neg_right,
        neg_neg, kronFin_one_one]
  mul_anticomm k₁ k₂ hk := by
    have hsymm : finSumFinEquiv.symm k₁ ≠ finSumFinEquiv.symm k₂ :=
      fun heq ↦ hk (finSumFinEquiv.symm.injective heq)
    dsimp only [symmInvolutionsOfHR]
    rcases h₁ : finSumFinEquiv.symm k₁ with r₁ | i₁ <;>
      rcases h₂ : finSumFinEquiv.symm k₂ with r₂ | i₂ <;>
      dsimp only [Sum.elim_inl, Sum.elim_inr]
    · have hrne : r₁ ≠ r₂ := fun heq ↦ hsymm (by rw [h₁, h₂, heq])
      fin_cases r₁ <;> fin_cases r₂ <;> (try contradiction)
      · change kronFin 1 pauliX * kronFin 1 pauliZ = -(kronFin 1 pauliZ * kronFin 1 pauliX)
        rw [kronFin_mul, kronFin_mul, Matrix.mul_one, pauliX_mul_pauliZ, kronFin_neg_right]
      · change kronFin 1 pauliZ * kronFin 1 pauliX = -(kronFin 1 pauliX * kronFin 1 pauliZ)
        rw [kronFin_mul, kronFin_mul, Matrix.mul_one, pauliZ_mul_pauliX, kronFin_neg_right]
    · fin_cases r₁
      · change kronFin 1 pauliX * kronFin (E i₂) pauliJ =
            -(kronFin (E i₂) pauliJ * kronFin 1 pauliX)
        rw [kronFin_mul, kronFin_mul, Matrix.one_mul, Matrix.mul_one, pauliX_mul_pauliJ,
          kronFin_neg_right]
      · change kronFin 1 pauliZ * kronFin (E i₂) pauliJ =
            -(kronFin (E i₂) pauliJ * kronFin 1 pauliZ)
        rw [kronFin_mul, kronFin_mul, Matrix.one_mul, Matrix.mul_one, pauliZ_mul_pauliJ,
          kronFin_neg_right]
    · fin_cases r₂
      · change kronFin (E i₁) pauliJ * kronFin 1 pauliX =
            -(kronFin 1 pauliX * kronFin (E i₁) pauliJ)
        rw [kronFin_mul, kronFin_mul, Matrix.mul_one, Matrix.one_mul, pauliJ_mul_pauliX,
          kronFin_neg_right]
      · change kronFin (E i₁) pauliJ * kronFin 1 pauliZ =
            -(kronFin 1 pauliZ * kronFin (E i₁) pauliJ)
        rw [kronFin_mul, kronFin_mul, Matrix.mul_one, Matrix.one_mul, pauliJ_mul_pauliZ,
          kronFin_neg_right]
    · have hine : i₁ ≠ i₂ := fun heq ↦ hsymm (by rw [h₁, h₂, heq])
      rw [kronFin_mul, kronFin_mul, hE.mul_anticomm hine, pauliJ_sq, kronFin_neg_left,
        kronFin_neg_right]

/-- Radix-$16$ (and general symmetric-involution) step: given $t + 1$ pairwise anticommuting
symmetric involutions in $M_d(\mathbb{Z})$ and an integral Hurwitz--Radon family of size $s$ in
$M_m(\mathbb{Z})$, build an integral Hurwitz--Radon family of size $t + s$ in
$M_{d m}(\mathbb{Z})$. -/
private def hrStepOfSymmInvolutions {d t m s : ℕ}
    (Y : Fin (t + 1) → Matrix (Fin d) (Fin d) ℤ)
    (A : Fin s → Matrix (Fin m) (Fin m) ℤ) :
    Fin (t + s) → Matrix (Fin (d * m)) (Fin (d * m)) ℤ :=
  fun k ↦
    Sum.elim
      (fun r : Fin t ↦ kronFin (Y 0 * Y r.succ) 1)
      (fun i : Fin s ↦ kronFin (Y 0) (A i))
      (finSumFinEquiv.symm k)

private theorem isIntegralHurwitzRadonFamily_hrStepOfSymmInvolutions {d t m s : ℕ}
    {Y : Fin (t + 1) → Matrix (Fin d) (Fin d) ℤ} (hY : IsSymmInvolutionFamily Y)
    {A : Fin s → Matrix (Fin m) (Fin m) ℤ} (hA : IsIntegralHurwitzRadonFamily A) :
    IsIntegralHurwitzRadonFamily (hrStepOfSymmInvolutions Y A) := by
  have hY0_anti : ∀ r : Fin t, Y r.succ * Y 0 = -(Y 0 * Y r.succ) :=
    fun r ↦ hY.mul_anticomm (Fin.succ_ne_zero r)
  have hY0_prod_sq : ∀ r : Fin t, (Y 0 * Y r.succ) * (Y 0 * Y r.succ) = -1 := fun r ↦ by
    calc (Y 0 * Y r.succ) * (Y 0 * Y r.succ)
        = Y 0 * (Y r.succ * Y 0) * Y r.succ := by simp [Matrix.mul_assoc]
      _ = -(Y 0 * Y 0 * Y r.succ) * Y r.succ := by rw [hY0_anti r, Matrix.mul_neg, Matrix.mul_assoc]
      _ = -1 := by rw [hY.sq_eq_one 0, Matrix.one_mul, Matrix.neg_mul, hY.sq_eq_one r.succ]
  have hY0_prod_mul_Y0 : ∀ r : Fin t, (Y 0 * Y r.succ) * Y 0 = -Y r.succ := fun r ↦ by
    rw [Matrix.mul_assoc, hY0_anti r, Matrix.mul_neg, ← Matrix.mul_assoc, hY.sq_eq_one 0,
      Matrix.one_mul]
  have hY0_mul_prod : ∀ r : Fin t, Y 0 * (Y 0 * Y r.succ) = Y r.succ := fun r ↦ by
    rw [← Matrix.mul_assoc, hY.sq_eq_one 0, Matrix.one_mul]
  refine isIntegralHurwitzRadonFamily_of_sq_eq_neg_one (fun k ↦ ?_) (fun k ↦ ?_)
    (fun k₁ k₂ hk ↦ ?_)
  · dsimp only [hrStepOfSymmInvolutions]
    rcases finSumFinEquiv.symm k with r | i <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    · rw [kronFin_transpose, Matrix.transpose_mul, Matrix.transpose_one, hY.transpose_eq,
        hY.transpose_eq, hY0_anti r, kronFin_neg_left]
    · rw [kronFin_transpose, hY.transpose_eq, hA.transpose_eq_neg, kronFin_neg_right]
  · dsimp only [hrStepOfSymmInvolutions]
    rcases finSumFinEquiv.symm k with r | i <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    · rw [kronFin_mul, hY0_prod_sq r, Matrix.mul_one, kronFin_neg_left, kronFin_one_one]
    · rw [kronFin_mul, hY.sq_eq_one 0, hA.sq_eq_neg_one i, kronFin_neg_right, kronFin_one_one]
  · have hsymm : finSumFinEquiv.symm k₁ ≠ finSumFinEquiv.symm k₂ :=
      fun heq ↦ hk (finSumFinEquiv.symm.injective heq)
    dsimp only [hrStepOfSymmInvolutions]
    rcases h₁ : finSumFinEquiv.symm k₁ with r₁ | i₁ <;>
      rcases h₂ : finSumFinEquiv.symm k₂ with r₂ | i₂ <;>
      dsimp only [Sum.elim_inl, Sum.elim_inr]
    · have hrne : r₁.succ ≠ r₂.succ := fun heq ↦
        hsymm (by rw [h₁, h₂, Fin.succ_inj.mp heq])
      have hprod : ∀ a b : Fin t, (Y 0 * Y a.succ) * (Y 0 * Y b.succ) = -(Y a.succ * Y b.succ) :=
        fun a b ↦ by rw [← Matrix.mul_assoc, hY0_prod_mul_Y0 a, Matrix.neg_mul]
      rw [kronFin_mul, kronFin_mul, Matrix.mul_one, hprod r₁ r₂, hprod r₂ r₁,
        hY.mul_anticomm hrne, neg_neg, kronFin_neg_left, neg_neg]
    · rw [kronFin_mul, kronFin_mul, hY0_prod_mul_Y0 r₁, hY0_mul_prod r₁, Matrix.one_mul,
        Matrix.mul_one, kronFin_neg_left]
    · rw [kronFin_mul, kronFin_mul, hY0_mul_prod r₂, hY0_prod_mul_Y0 r₂, Matrix.mul_one,
        Matrix.one_mul, kronFin_neg_left, neg_neg]
    · have hine : i₁ ≠ i₂ := fun heq ↦ hsymm (by rw [h₁, h₂, heq])
      rw [kronFin_mul, kronFin_mul, hY.sq_eq_one 0, hA.mul_anticomm hine, kronFin_neg_right]

/-- Nine pairwise anticommuting symmetric involutions in $M_{16}(\mathbb{Z})$. -/
private theorem exists_symmInvolutions_sixteen :
    ∃ Y : Fin 9 → Matrix (Fin 16) (Fin 16) ℤ, IsSymmInvolutionFamily Y := by
  obtain ⟨E8, hE8⟩ := exists_hr_eight
  exact (isSymmInvolutionFamily_symmInvolutionsOfHR hE8).castDims (by decide) (by decide)

/-- Base integral Hurwitz--Radon families in orders $2^b$ ($b < 4$) of size $2^b - 1$. -/
private theorem exists_hr_two_pow_base {b : ℕ} (hb : b < 4) :
    ∃ E : Fin (2 ^ b - 1) → Matrix (Fin (2 ^ b)) (Fin (2 ^ b)) ℤ,
      IsIntegralHurwitzRadonFamily E := by
  interval_cases b
  · exact ⟨Fin.elim0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  · refine ⟨fun _ ↦ pauliJ, isIntegralHurwitzRadonFamily_of_sq_eq_neg_one
      (fun _ ↦ pauliJ_transpose) (fun _ ↦ pauliJ_sq) (fun i j hij ↦ ?_)⟩
    exfalso; fin_cases i; fin_cases j; exact hij rfl
  · exact ⟨quatLeft, isIntegralHurwitzRadonFamily_quatLeft⟩
  · exact exists_hr_eight

/-- Integral Hurwitz--Radon families in all powers of two $2^{4a+b}$ ($b < 4$) of size
$8a + 2^b - 1$. -/
private theorem exists_hr_two_pow (a : ℕ) {b : ℕ} (hb : b < 4) :
    ∃ E : Fin (8 * a + 2 ^ b - 1) →
        Matrix (Fin (2 ^ (4 * a + b))) (Fin (2 ^ (4 * a + b))) ℤ,
      IsIntegralHurwitzRadonFamily E := by
  induction a with
  | zero =>
    obtain ⟨E, hE⟩ := exists_hr_two_pow_base hb
    exact hE.castDims (by simp) (by simp)
  | succ a ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨Y, hY⟩ := exists_symmInvolutions_sixteen
    have hstep := isIntegralHurwitzRadonFamily_hrStepOfSymmInvolutions (t := 8) hY hA
    have hd : 16 * 2 ^ (4 * a + b) = 2 ^ (4 * (a + 1) + b) := by ring
    have hpow : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
    have hs : 8 + (8 * a + 2 ^ b - 1) = 8 * (a + 1) + 2 ^ b - 1 := by omega
    exact hstep.castDims hd hs

/-- Geramita--Pullman theorem: for every positive integer $n$, there exists an integral
Hurwitz--Radon family of $\rho(n) - 1$ matrices in $M_n(\mathbb{Z})$. -/
theorem exists_isIntegralHurwitzRadonFamily {n : ℕ} (hn : 0 < n) :
    ∃ E : Fin (TauCeti.radonHurwitz n - 1) → Matrix (Fin n) (Fin n) ℤ,
      IsIntegralHurwitzRadonFamily E := by
  obtain ⟨k, u, hu, hnu⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  set a := k / 4
  set b := k % 4
  have hb : b < 4 := Nat.mod_lt k (by decide)
  have hk : 4 * a + b = k := Nat.div_add_mod k 4
  have hn_eq : 2 ^ (4 * a + b) * u = n := by rw [hk, ← hnu]
  have hrho : TauCeti.radonHurwitz n = 8 * a + 2 ^ b := by
    rw [← hn_eq, radonHurwitz_eq_of_two_pow_mul_odd hb hu]
  obtain ⟨E0, hE0⟩ := exists_hr_two_pow a hb
  let Eu : Fin (8 * a + 2 ^ b - 1) →
      Matrix (Fin (2 ^ (4 * a + b) * u)) (Fin (2 ^ (4 * a + b) * u)) ℤ :=
    fun i ↦ kronFin (E0 i) (1 : Matrix (Fin u) (Fin u) ℤ)
  have hEu : IsIntegralHurwitzRadonFamily Eu := by
    refine isIntegralHurwitzRadonFamily_of_sq_eq_neg_one (fun i ↦ ?_) (fun i ↦ ?_)
      (fun i j hij ↦ ?_)
    · simp [Eu, kronFin_transpose, hE0.transpose_eq_neg, kronFin_neg_left]
    · simp [Eu, kronFin_mul, hE0.sq_eq_neg_one, kronFin_neg_left, kronFin_one_one]
    · simp [Eu, kronFin_mul, hE0.mul_anticomm hij, kronFin_neg_left]
  exact hEu.castDims hn_eq (by rw [hrho])

/-- Corollary of `exists_isIntegralHurwitzRadonFamily`: for any $n > 0$ and
$s \le \rho(n) - 1$, there exists an integral Hurwitz--Radon family of $s$ matrices in
$M_n(\mathbb{Z})$. -/
theorem exists_isIntegralHurwitzRadonFamily_of_le {n s : ℕ} (hn : 0 < n)
    (hs : s ≤ TauCeti.radonHurwitz n - 1) :
    ∃ E : Fin s → Matrix (Fin n) (Fin n) ℤ, IsIntegralHurwitzRadonFamily E := by
  obtain ⟨E, hE⟩ := exists_isIntegralHurwitzRadonFamily hn
  refine ⟨fun i ↦ E (Fin.castLE hs i), ?_⟩
  exact
    { transpose_eq_neg := fun i ↦ hE.transpose_eq_neg (Fin.castLE hs i)
      transpose_mul_self := fun i ↦ hE.transpose_mul_self (Fin.castLE hs i)
      mul_anticomm := fun _ _ hij ↦
        hE.mul_anticomm (fun h ↦ hij (Fin.castLE_injective hs h)) }

end GeramitaPullman

/-! ### 4. Real Hurwitz--Radon upper bound -/

section HurwitzRadonUpperBound

/-- Existence of pairwise anticommuting real $n \times n$ matrices $A_1, \dots, A_p$ and
$B_1, \dots, B_q$ with $A_i^2 = I_n$ and $B_j^2 = -I_n$. -/
private def HasCliffPair (n p q : ℕ) : Prop :=
  ∃ (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (B : Fin q → Matrix (Fin n) (Fin n) ℝ),
    (∀ i, A i * A i = 1) ∧
    (∀ j, B j * B j = -1) ∧
    (∀ ⦃i₁ i₂⦄, i₁ ≠ i₂ → A i₁ * A i₂ = -(A i₂ * A i₁)) ∧
    (∀ ⦃j₁ j₂⦄, j₁ ≠ j₂ → B j₁ * B j₂ = -(B j₂ * B j₁)) ∧
    (∀ i j, A i * B j = -(B j * A i))

private theorem anticomm_symm {R : Type*} [Ring R] {x y : R} (h : x * y = -(y * x)) :
    y * x = -(x * y) := by
  rw [← neg_neg (y * x), ← h]

private theorem prod_sq_eq_neg_one_of_anticomm {R : Type*} [Ring R] {x y : R}
    (hx : x * x = -1) (hy : y * y = -1) (hxy : y * x = -(x * y)) :
    (x * y) * (x * y) = -1 := by
  calc (x * y) * (x * y)
      = x * (y * x) * y := by simp [mul_assoc]
    _ = -((x * x) * (y * y)) := by rw [hxy]; simp [mul_assoc]
    _ = -1 := by rw [hx, hy]; simp

private theorem prod_sq_eq_one_of_anticomm {R : Type*} [Ring R] {x y : R}
    (hx : x * x = 1) (hy : y * y = -1) (hxy : y * x = -(x * y)) :
    (x * y) * (x * y) = 1 := by
  calc (x * y) * (x * y)
      = x * (y * x) * y := by simp [mul_assoc]
    _ = -((x * x) * (y * y)) := by rw [hxy]; simp [mul_assoc]
    _ = 1 := by rw [hx, hy]; simp

private theorem comm_prod_of_anticomm {R : Type*} [Ring R] {u x y : R}
    (hux : u * x = -(x * u)) (huy : u * y = -(y * u)) :
    u * (x * y) = (x * y) * u := by
  calc u * (x * y)
      = (u * x) * y := by simp [mul_assoc]
    _ = -(x * (u * y)) := by rw [hux]; simp [mul_assoc]
    _ = (x * y) * u := by rw [huy]; simp [mul_assoc]

private theorem anticomm_left_prod_self {R : Type*} [Ring R] {x y : R}
    (hx : x * x = -1) (hxy : y * x = -(x * y)) :
    x * (x * y) = -((x * y) * x) := by
  have h1 : x * (x * y) = -y := by rw [← mul_assoc, hx, neg_one_mul]
  have h2 : (x * y) * x = y := by
    rw [mul_assoc, hxy, mul_neg, ← mul_assoc, hx, neg_one_mul, neg_neg]
  rw [h1, h2]

private theorem anticomm_right_prod_self {R : Type*} [Ring R] {x y : R}
    (hy : y * y = -1) (hxy : y * x = -(x * y)) :
    y * (x * y) = -((x * y) * y) := by
  have h1 : y * (x * y) = x := by
    rw [← mul_assoc, hxy, neg_mul, mul_assoc, hy, mul_neg, mul_one, neg_neg]
  have h2 : (x * y) * y = -x := by rw [mul_assoc, hy, mul_neg, mul_one]
  rw [h1, h2, neg_neg]

/-- Rule B (shift $(p, q + 4) \mapsto (p + 4, q)$ at fixed order $n$): given four anticommuting
square roots $b_0, b_1, b_2, b_3$ of $-I_n$ with volume element $\Omega = b_0 b_1 b_2 b_3$, the
four triple products $C_r = \Omega b_r$ square to $+I_n$, pairwise anticommute, and anticommute
with all remaining generators. -/
private theorem HasCliffPair.shift_q_four {n p q : ℕ} (h : HasCliffPair n p (q + 4)) :
    HasCliffPair n (p + 4) q := by
  rcases h with ⟨A, B, hAsq, hBsq, hAanti, hBanti, hAB⟩
  let b : Fin 4 → Matrix (Fin n) (Fin n) ℝ := fun r ↦ B (Fin.natAdd q r)
  have hbsq : ∀ r, b r * b r = -1 := fun r ↦ hBsq _
  have hbanti : ∀ ⦃r₁ r₂⦄, r₁ ≠ r₂ → b r₁ * b r₂ = -(b r₂ * b r₁) :=
    fun r₁ r₂ hr ↦ hBanti (fun heq ↦ hr (Fin.natAdd_injective 4 q heq))
  let P := b 0 * b 1
  let Q := b 2 * b 3
  let Ω := P * Q
  have hPsq : P * P = -1 :=
    prod_sq_eq_neg_one_of_anticomm (hbsq 0) (hbsq 1) (hbanti (by decide : (1 : Fin 4) ≠ 0))
  have hQsq : Q * Q = -1 :=
    prod_sq_eq_neg_one_of_anticomm (hbsq 2) (hbsq 3) (hbanti (by decide : (3 : Fin 4) ≠ 2))
  have hPQ : P * Q = Q * P := by
    have hb2P : b 2 * P = P * b 2 :=
      comm_prod_of_anticomm (hbanti (by decide : (2 : Fin 4) ≠ 0))
        (hbanti (by decide : (2 : Fin 4) ≠ 1))
    have hb3P : b 3 * P = P * b 3 :=
      comm_prod_of_anticomm (hbanti (by decide : (3 : Fin 4) ≠ 0))
        (hbanti (by decide : (3 : Fin 4) ≠ 1))
    calc P * Q = P * b 2 * b 3 := by simp [Q, mul_assoc]
      _ = b 2 * (P * b 3) := by rw [← hb2P, mul_assoc]
      _ = Q * P := by rw [← hb3P]; simp [Q, mul_assoc]
  have hΩsq : Ω * Ω = 1 := by
    calc Ω * Ω = P * (Q * P) * Q := by simp [Ω, mul_assoc]
      _ = (P * P) * (Q * Q) := by rw [← hPQ]; simp [mul_assoc]
      _ = 1 := by rw [hPsq, hQsq]; simp
  have hΩb : ∀ r : Fin 4, b r * Ω = -(Ω * b r) := by
    intro r
    fin_cases r
    · have hPb : b 0 * P = -(P * b 0) :=
        anticomm_left_prod_self (hbsq 0) (hbanti (by decide : (1 : Fin 4) ≠ 0))
      have hQb : b 0 * Q = Q * b 0 :=
        comm_prod_of_anticomm (hbanti (by decide : (0 : Fin 4) ≠ 2))
          (hbanti (by decide : (0 : Fin 4) ≠ 3))
      calc b 0 * Ω = (b 0 * P) * Q := by simp [Ω, mul_assoc]
        _ = -(P * (b 0 * Q)) := by rw [hPb]; simp [mul_assoc]
        _ = -(Ω * b 0) := by rw [hQb]; simp [Ω, mul_assoc]
    · have hPb : b 1 * P = -(P * b 1) :=
        anticomm_right_prod_self (hbsq 1) (hbanti (by decide : (1 : Fin 4) ≠ 0))
      have hQb : b 1 * Q = Q * b 1 :=
        comm_prod_of_anticomm (hbanti (by decide : (1 : Fin 4) ≠ 2))
          (hbanti (by decide : (1 : Fin 4) ≠ 3))
      calc b 1 * Ω = (b 1 * P) * Q := by simp [Ω, mul_assoc]
        _ = -(P * (b 1 * Q)) := by rw [hPb]; simp [mul_assoc]
        _ = -(Ω * b 1) := by rw [hQb]; simp [Ω, mul_assoc]
    · have hPb : b 2 * P = P * b 2 :=
        comm_prod_of_anticomm (hbanti (by decide : (2 : Fin 4) ≠ 0))
          (hbanti (by decide : (2 : Fin 4) ≠ 1))
      have hQb : b 2 * Q = -(Q * b 2) :=
        anticomm_left_prod_self (hbsq 2) (hbanti (by decide : (3 : Fin 4) ≠ 2))
      calc b 2 * Ω = (b 2 * P) * Q := by simp [Ω, mul_assoc]
        _ = P * (b 2 * Q) := by rw [hPb, mul_assoc]
        _ = -(Ω * b 2) := by rw [hQb]; simp [Ω, mul_assoc]
    · have hPb : b 3 * P = P * b 3 :=
        comm_prod_of_anticomm (hbanti (by decide : (3 : Fin 4) ≠ 0))
          (hbanti (by decide : (3 : Fin 4) ≠ 1))
      have hQb : b 3 * Q = -(Q * b 3) :=
        anticomm_right_prod_self (hbsq 3) (hbanti (by decide : (3 : Fin 4) ≠ 2))
      calc b 3 * Ω = (b 3 * P) * Q := by simp [Ω, mul_assoc]
        _ = P * (b 3 * Q) := by rw [hPb, mul_assoc]
        _ = -(Ω * b 3) := by rw [hQb]; simp [Ω, mul_assoc]
  let C : Fin 4 → Matrix (Fin n) (Fin n) ℝ := fun r ↦ Ω * b r
  have hCsq : ∀ r : Fin 4, C r * C r = 1 := fun r ↦
    prod_sq_eq_one_of_anticomm hΩsq (hbsq r) (hΩb r)
  have hCanti : ∀ ⦃r₁ r₂ : Fin 4⦄, r₁ ≠ r₂ → C r₁ * C r₂ = -(C r₂ * C r₁) := fun r₁ r₂ hr ↦ by
    have hprod : ∀ x y : Fin 4, C x * C y = -(b x * b y) := fun x y ↦ by
      calc (Ω * b x) * (Ω * b y)
          = Ω * (b x * Ω) * b y := by simp [mul_assoc]
        _ = -((Ω * Ω) * (b x * b y)) := by rw [hΩb x]; simp [mul_assoc]
        _ = -(b x * b y) := by rw [hΩsq, one_mul]
    rw [hprod r₁ r₂, hprod r₂ r₁, hbanti hr, neg_neg]
  have hU_anti_C : ∀ {U : Matrix (Fin n) (Fin n) ℝ},
      (∀ r : Fin 4, U * b r = -(b r * U)) → ∀ r : Fin 4, U * C r = -(C r * U) :=
    fun {U} hUb r ↦ by
      have hUP : U * P = P * U := comm_prod_of_anticomm (hUb 0) (hUb 1)
      have hUQ : U * Q = Q * U := comm_prod_of_anticomm (hUb 2) (hUb 3)
      have hUΩ : U * Ω = Ω * U := by
        calc U * Ω = (U * P) * Q := by simp [Ω, mul_assoc]
          _ = P * (U * Q) := by rw [hUP, mul_assoc]
          _ = Ω * U := by rw [hUQ]; simp [Ω, mul_assoc]
      calc U * (Ω * b r) = (U * Ω) * b r := by simp [mul_assoc]
        _ = Ω * (U * b r) := by rw [hUΩ, mul_assoc]
        _ = -(C r * U) := by rw [hUb r]; simp [C, mul_assoc]
  let A' : Fin (p + 4) → Matrix (Fin n) (Fin n) ℝ := fun k ↦
    Sum.elim A C (finSumFinEquiv.symm k)
  let B' : Fin q → Matrix (Fin n) (Fin n) ℝ := fun j ↦ B (Fin.castAdd 4 j)
  refine ⟨A', B', fun k ↦ ?_, fun _ ↦ hBsq _, fun k₁ k₂ hk ↦ ?_, fun _ _ hj ↦ ?_,
    fun k j ↦ ?_⟩
  · dsimp only [A']
    rcases finSumFinEquiv.symm k with i | r
    · exact hAsq i
    · exact hCsq r
  · have hsymm : finSumFinEquiv.symm k₁ ≠ finSumFinEquiv.symm k₂ :=
      fun heq ↦ hk (finSumFinEquiv.symm.injective heq)
    dsimp only [A']
    rcases h₁ : finSumFinEquiv.symm k₁ with i₁ | r₁ <;>
      rcases h₂ : finSumFinEquiv.symm k₂ with i₂ | r₂ <;>
      dsimp only [Sum.elim_inl, Sum.elim_inr]
    · exact hAanti (fun heq ↦ hsymm (by rw [h₁, h₂, heq]))
    · exact hU_anti_C (fun r ↦ hAB i₁ _) r₂
    · exact anticomm_symm (hU_anti_C (fun r ↦ hAB i₂ _) r₁)
    · exact hCanti (fun heq ↦ hsymm (by rw [h₁, h₂, heq]))
  · exact hBanti (fun heq ↦ hj (Fin.castAdd_injective q 4 heq))
  · dsimp only [A', B']
    rcases finSumFinEquiv.symm k with i | r <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    · exact hAB i _
    · have hBj : ∀ s : Fin 4, B (Fin.castAdd 4 j) * b s = -(b s * B (Fin.castAdd 4 j)) :=
        fun s ↦ hBanti (fun heq ↦ by
          have hv := congrArg Fin.val heq
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
          omega)
      exact anticomm_symm (hU_anti_C hBj r)

/-- Rule A (reduction $(n; p + 2, q) \mapsto (n / 2; q, p)$): using two anticommuting involutions
$A_0, A_1$, the $+1$ and $-1$ eigenspaces of $A_0$ decompose $\mathbb{R}^n$ into two isomorphic
halves exchanged by $A_1$, and restricting $A_1 B_j$ and $A_1 A_{i+2}$ to the $+1$ eigenspace
produces $q$ involutions and $p$ anti-involutions. -/
private theorem HasCliffPair.reduce_p_two {n p q : ℕ} (h : HasCliffPair n (p + 2) q) :
    ∃ m : ℕ, n = 2 * m ∧ HasCliffPair m q p := by
  rcases h with ⟨A, B, hAsq, hBsq, hAanti, hBanti, hAB⟩
  let eEnd : Matrix (Fin n) (Fin n) ℝ ≃ₐ[ℝ] Module.End ℝ (Fin n → ℝ) := Matrix.toLinAlgEquiv'
  let a : Fin (p + 2) → Module.End ℝ (Fin n → ℝ) := fun i ↦ eEnd (A i)
  let b : Fin q → Module.End ℝ (Fin n → ℝ) := fun j ↦ eEnd (B j)
  have hasq : ∀ i, a i * a i = 1 := fun i ↦ by rw [← map_mul, hAsq i, map_one]
  have hbsq : ∀ j, b j * b j = -1 := fun j ↦ by rw [← map_mul, hBsq j, map_neg, map_one]
  have haanti : ∀ ⦃i₁ i₂⦄, i₁ ≠ i₂ → a i₁ * a i₂ = -(a i₂ * a i₁) :=
    fun i₁ i₂ hi ↦ by rw [← map_mul, hAanti hi, map_neg, map_mul]
  have hbanti : ∀ ⦃j₁ j₂⦄, j₁ ≠ j₂ → b j₁ * b j₂ = -(b j₂ * b j₁) :=
    fun j₁ j₂ hj ↦ by rw [← map_mul, hBanti hj, map_neg, map_mul]
  have hab : ∀ i j, a i * b j = -(b j * a i) :=
    fun i j ↦ by rw [← map_mul, hAB i j, map_neg, map_mul]
  let a₀ := a 0
  let a₁ := a 1
  have ha₀_apply : ∀ v, a₀ (a₀ v) = v := fun v ↦
    congrFun (congrArg DFunLike.coe (hasq 0)) v
  have ha₁_apply : ∀ v, a₁ (a₁ v) = v := fun v ↦
    congrFun (congrArg DFunLike.coe (hasq 1)) v
  have ha₀₁_ne : (0 : Fin (p + 2)) ≠ 1 := by simp
  have ha₀₁_apply : ∀ v, a₀ (a₁ v) = -a₁ (a₀ v) := fun v ↦
    congrFun (congrArg DFunLike.coe (haanti ha₀₁_ne)) v
  let Vpos : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (a₀ - 1)
  let Vneg : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (a₀ + 1)
  have hmem_pos : ∀ {v}, v ∈ Vpos ↔ a₀ v = v := fun {v} ↦ by
    simp [Vpos, LinearMap.mem_ker, sub_eq_zero]
  have hmem_neg : ∀ {v}, v ∈ Vneg ↔ a₀ v = -v := fun {v} ↦ by
    simp [Vneg, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]
  let splitEquiv : (Fin n → ℝ) ≃ₗ[ℝ] Vpos × Vneg :=
    { toFun := fun v ↦
        (⟨(1 / 2 : ℝ) • (v + a₀ v), hmem_pos.mpr (by simp [ha₀_apply, add_comm])⟩,
         ⟨(1 / 2 : ℝ) • (v - a₀ v), hmem_neg.mpr (by
            rw [map_smul, map_sub, ha₀_apply, ← smul_neg, neg_sub])⟩)
      map_add' := fun u v ↦ by
        ext1 <;> apply Subtype.ext <;> simp only [Prod.fst_add, Prod.snd_add,
          Submodule.coe_add, map_add] <;> module
      map_smul' := fun r v ↦ by
        ext1 <;> apply Subtype.ext <;> simp only [Prod.smul_fst, Prod.smul_snd,
          Submodule.coe_smul, map_smul, RingHom.id_apply] <;> module
      invFun := fun xy ↦ xy.1.1 + xy.2.1
      left_inv := fun v ↦ by dsimp; module
      right_inv := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦ by
        have hx' := hmem_pos.mp hx
        have hy' := hmem_neg.mp hy
        ext1 <;> apply Subtype.ext <;> dsimp <;> rw [map_add, hx', hy'] <;> module }
  let swapEquiv : Vpos ≃ₗ[ℝ] Vneg :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨a₁ x, hmem_neg.mpr (by rw [ha₀₁_apply, hmem_pos.mp hx])⟩
      map_add' := fun x y ↦ Subtype.ext (map_add a₁ x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul a₁ r x.1)
      invFun := fun ⟨y, hy⟩ ↦ ⟨a₁ y, hmem_pos.mpr (by rw [ha₀₁_apply, hmem_neg.mp hy,
        map_neg, neg_neg])⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (ha₁_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (ha₁_apply y) }
  let m := Module.finrank ℝ Vpos
  have hn_eq : n = 2 * m := by
    have h1 := splitEquiv.finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_prod, ← swapEquiv.finrank_eq] at h1
    dsimp [m]; omega
  refine ⟨m, hn_eq, ?_⟩
  have hinv_pos : ∀ {u : Module.End ℝ (Fin n → ℝ)}, a₀ * u = -(u * a₀) →
      ∀ x ∈ Vpos, (a₁ * u) x ∈ Vpos := fun {u} hu x hx ↦ by
    rw [hmem_pos]
    have hu_apply : ∀ w, a₀ (u w) = -u (a₀ w) := fun w ↦
      congrFun (congrArg DFunLike.coe hu) w
    change a₀ (a₁ (u x)) = a₁ (u x)
    rw [ha₀₁_apply, hu_apply, hmem_pos.mp hx, map_neg, neg_neg]
  let A_end : Fin q → Module.End ℝ Vpos := fun j ↦
    (a₁ * b j).restrict (hinv_pos (hab 0 j))
  let B_end : Fin p → Module.End ℝ Vpos := fun i ↦
    (a₁ * a (i.addNat 2)).restrict
      (hinv_pos (haanti (by intro heq; have hv := congrArg Fin.val heq; simp at hv)))
  have ha₁_b_anti : ∀ j, b j * a₁ = -(a₁ * b j) := fun j ↦ anticomm_symm (hab 1 j)
  have ha₁_a_anti : ∀ i : Fin p, a (i.addNat 2) * a₁ = -(a₁ * a (i.addNat 2)) := fun i ↦
    haanti (by intro heq; have hv := congrArg Fin.val heq; simp at hv)
  have hA_end_sq : ∀ j, A_end j * A_end j = 1 := fun j ↦
    LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext <|
      congrFun (congrArg DFunLike.coe
        (prod_sq_eq_one_of_anticomm (hasq 1) (hbsq j) (ha₁_b_anti j))) x
  have hB_end_sq : ∀ i, B_end i * B_end i = -1 := fun i ↦
    LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext <| by
      have hcalc : (a₁ * a (i.addNat 2)) * (a₁ * a (i.addNat 2)) =
          (-1 : Module.End ℝ (Fin n → ℝ)) := by
        calc (a₁ * a (i.addNat 2)) * (a₁ * a (i.addNat 2))
            = a₁ * (a (i.addNat 2) * a₁) * a (i.addNat 2) := by simp [mul_assoc]
          _ = -((a₁ * a₁) * (a (i.addNat 2) * a (i.addNat 2))) := by
              rw [ha₁_a_anti i]; simp [mul_assoc]
          _ = -1 := by rw [hasq 1, hasq (i.addNat 2)]; simp
      exact congrFun (congrArg DFunLike.coe hcalc) x
  have h_pair_anticomm : ∀ {u v : Module.End ℝ (Fin n → ℝ)},
      u * a₁ = -(a₁ * u) → v * a₁ = -(a₁ * v) → u * v = -(v * u) →
      (a₁ * u) * (a₁ * v) = -((a₁ * v) * (a₁ * u)) := fun {u v} hu hv huv ↦ by
    have h1 : (a₁ * u) * (a₁ * v) = -(u * v) := by
      calc (a₁ * u) * (a₁ * v) = a₁ * (u * a₁) * v := by simp [mul_assoc]
        _ = -((a₁ * a₁) * (u * v)) := by rw [hu]; simp [mul_assoc]
        _ = -(u * v) := by rw [hasq 1, one_mul]
    have h2 : (a₁ * v) * (a₁ * u) = -(v * u) := by
      calc (a₁ * v) * (a₁ * u) = a₁ * (v * a₁) * u := by simp [mul_assoc]
        _ = -((a₁ * a₁) * (v * u)) := by rw [hv]; simp [mul_assoc]
        _ = -(v * u) := by rw [hasq 1, one_mul]
    rw [h1, h2, huv, neg_neg]
  have hA_end_anti : ∀ ⦃j₁ j₂⦄, j₁ ≠ j₂ → A_end j₁ * A_end j₂ = -(A_end j₂ * A_end j₁) :=
    fun j₁ j₂ hj ↦
      LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext <|
        congrFun (congrArg DFunLike.coe
          (h_pair_anticomm (ha₁_b_anti j₁) (ha₁_b_anti j₂) (hbanti hj))) x
  have hB_end_anti : ∀ ⦃i₁ i₂⦄, i₁ ≠ i₂ → B_end i₁ * B_end i₂ = -(B_end i₂ * B_end i₁) :=
    fun i₁ i₂ hi ↦
      LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext <| by
        have hi' : i₁.addNat 2 ≠ i₂.addNat 2 := fun heq ↦
          hi (Fin.ext (by
            have hv := congrArg Fin.val heq
            simp only [Fin.val_addNat, add_left_inj] at hv
            exact hv))
        exact congrFun (congrArg DFunLike.coe
          (h_pair_anticomm (ha₁_a_anti i₁) (ha₁_a_anti i₂) (haanti hi'))) x
  have hAB_end : ∀ j i, A_end j * B_end i = -(B_end i * A_end j) := fun j i ↦
    LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext <|
      congrFun (congrArg DFunLike.coe
        (h_pair_anticomm (ha₁_b_anti j) (ha₁_a_anti i) (anticomm_symm (hab (i.addNat 2) j)))) x
  let isoV : Vpos ≃ₗ[ℝ] (Fin m → ℝ) :=
    LinearEquiv.ofFinrankEq Vpos (Fin m → ℝ) (by simp [m])
  let Φ : Module.End ℝ Vpos ≃ₐ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    (LinearEquiv.conjAlgEquiv ℝ isoV).trans Matrix.toLinAlgEquiv'.symm
  refine ⟨fun j ↦ Φ (A_end j), fun i ↦ Φ (B_end i), fun j ↦ ?_, fun i ↦ ?_,
    fun _ _ hj ↦ ?_, fun _ _ hi ↦ ?_, fun j i ↦ ?_⟩
  · rw [← map_mul, hA_end_sq j, map_one]
  · rw [← map_mul, hB_end_sq i, map_neg, map_one]
  · rw [← map_mul, hA_end_anti hj, map_neg, map_mul]
  · rw [← map_mul, hB_end_anti hi, map_neg, map_mul]
  · rw [← map_mul, hAB_end j i, map_neg, map_mul]

/-- Base obstruction $(m; 0, 1) \implies 2 \mid m$: if $B_0^2 = -I_m$ over $\mathbb{R}$, then
$(\det B_0)^2 = (-1)^m$, forcing $m$ to be even. -/
private theorem HasCliffPair.two_dvd_of_zero_one {m : ℕ} (h : HasCliffPair m 0 1) :
    2 ∣ m := by
  rcases h with ⟨_, B, _, hBsq, _, _, _⟩
  have hdet := congrArg Matrix.det (hBsq 0)
  have hneg : (-1 : Matrix (Fin m) (Fin m) ℝ).det = (-1 : ℝ) ^ m := by
    have h1 : (-1 : Matrix (Fin m) (Fin m) ℝ) = (-1 : ℝ) • 1 := by simp
    rw [h1, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  rw [Matrix.det_mul, hneg] at hdet
  by_contra hnot
  have hodd : Odd m := (Nat.even_or_odd m).resolve_left fun he ↦ hnot he.two_dvd
  rw [hodd.neg_one_pow] at hdet
  linarith [mul_self_nonneg (B 0).det]

/-- Wrapper type equipping $\mathbb{R}^m$ with the left $\mathbb{H}[\mathbb{R}]$-module structure
induced by an $\mathbb{R}$-algebra homomorphism
$\varphi : \mathbb{H}[\mathbb{R}] \to \mathrm{End}_{\mathbb{R}}(\mathbb{R}^m)$. -/
private structure QuatMod {m : ℕ} (φ : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ (Fin m → ℝ)) where
  vec : Fin m → ℝ

private def quatModEquiv {m : ℕ} (φ : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ (Fin m → ℝ)) :
    QuatMod φ ≃ (Fin m → ℝ) where
  toFun := QuatMod.vec
  invFun := QuatMod.mk
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv := fun _ ↦ rfl

private instance {m : ℕ} (φ : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ (Fin m → ℝ)) :
    AddCommGroup (QuatMod φ) := (quatModEquiv φ).addCommGroup

private instance {m : ℕ} (φ : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ (Fin m → ℝ)) :
    Module ℝ (QuatMod φ) where
  smul r x := ⟨r • x.vec⟩
  one_smul x := congrArg QuatMod.mk (one_smul ℝ x.vec)
  mul_smul r s x := congrArg QuatMod.mk (mul_smul r s x.vec)
  smul_zero r := congrArg QuatMod.mk (smul_zero r)
  smul_add r x y := congrArg QuatMod.mk (smul_add r x.vec y.vec)
  add_smul r s x := congrArg QuatMod.mk (add_smul r s x.vec)
  zero_smul x := congrArg QuatMod.mk (zero_smul ℝ x.vec)

private instance {m : ℕ} (φ : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ (Fin m → ℝ)) :
    Module ℍ[ℝ] (QuatMod φ) where
  smul q x := ⟨φ q x.vec⟩
  one_smul x := congrArg QuatMod.mk (by rw [map_one]; rfl)
  mul_smul q₁ q₂ x := congrArg QuatMod.mk (by rw [map_mul]; rfl)
  smul_zero q := congrArg QuatMod.mk (map_zero (φ q))
  smul_add q x y := congrArg QuatMod.mk (map_add (φ q) x.vec y.vec)
  add_smul q₁ q₂ x := congrArg QuatMod.mk (by rw [map_add]; rfl)
  zero_smul x := congrArg QuatMod.mk (by rw [map_zero]; rfl)

private instance {m : ℕ} (φ : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ (Fin m → ℝ)) :
    IsScalarTower ℝ ℍ[ℝ] (QuatMod φ) :=
  ⟨fun r q x ↦ congrArg QuatMod.mk (by
    change φ (r • q) x.vec = r • (φ q x.vec)
    rw [map_smul, LinearMap.smul_apply])⟩

/-- Base obstruction $(m; 0, 2) \implies 4 \mid m$: two anticommuting real matrices $B_0, B_1$
squaring to $-I_m$ make $\mathbb{R}^m$ a module over the division ring $\mathbb{H}[\mathbb{R}]$,
whose real dimension $4$ divides $m$. -/
private theorem HasCliffPair.four_dvd_of_zero_two {m : ℕ} (h : HasCliffPair m 0 2) :
    4 ∣ m := by
  rcases h with ⟨_, B, _, hBsq, _, hBanti, _⟩
  let eEnd : Matrix (Fin m) (Fin m) ℝ ≃ₐ[ℝ] Module.End ℝ (Fin m → ℝ) := Matrix.toLinAlgEquiv'
  let Iop : Module.End ℝ (Fin m → ℝ) := eEnd (B 0)
  let Jop : Module.End ℝ (Fin m → ℝ) := eEnd (B 1)
  have hIsq : ∀ v, Iop (Iop v) = -v := fun v ↦ by
    have h1 : Iop * Iop = -1 := by rw [← map_mul, hBsq 0, map_neg, map_one]
    exact congrFun (congrArg DFunLike.coe h1) v
  have hJsq : ∀ v, Jop (Jop v) = -v := fun v ↦ by
    have h1 : Jop * Jop = -1 := by rw [← map_mul, hBsq 1, map_neg, map_one]
    exact congrFun (congrArg DFunLike.coe h1) v
  have hJI : ∀ v, Jop (Iop v) = -Iop (Jop v) := fun v ↦ by
    have h1 : Jop * Iop = -(Iop * Jop) := by
      rw [← map_mul, hBanti (by decide : (1 : Fin 2) ≠ 0), map_neg, map_mul]
    exact congrFun (congrArg DFunLike.coe h1) v
  let φ : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ (Fin m → ℝ) :=
    { toFun := fun q ↦ q.re • 1 + q.imI • Iop + q.imJ • Jop + q.imK • (Iop * Jop)
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [add_smul]; abel
      map_mul' := fun x y ↦ LinearMap.ext fun v ↦ by
        change (x * y).re • v + (x * y).imI • Iop v + (x * y).imJ • Jop v +
            (x * y).imK • Iop (Jop v) =
          x.re • (y.re • v + y.imI • Iop v + y.imJ • Jop v + y.imK • Iop (Jop v)) +
          x.imI • Iop (y.re • v + y.imI • Iop v + y.imJ • Jop v + y.imK • Iop (Jop v)) +
          x.imJ • Jop (y.re • v + y.imI • Iop v + y.imJ • Jop v + y.imK • Iop (Jop v)) +
          x.imK • Iop (Jop (y.re • v + y.imI • Iop v + y.imJ • Jop v + y.imK • Iop (Jop v)))
        simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
          map_add, map_smul, map_neg, hIsq, hJsq, hJI]
        module
      commutes' := fun r ↦ by simp [Algebra.algebraMap_eq_smul_one] }
  let equivR : QuatMod φ ≃ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := QuatMod.vec
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := QuatMod.mk
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hdvd : Module.finrank ℝ ℍ[ℝ] ∣ Module.finrank ℝ (QuatMod φ) :=
    Module.finrank_dvd_finrank_right ℝ ℍ[ℝ] (QuatMod φ)
  rwa [Quaternion.finrank_eq_four, equivR.finrank_eq, Module.finrank_fin_fun] at hdvd

/-- Eightfold Bott periodicity step: $(16 n_0; 0, q_0 + 8) \implies (n_0; 0, q_0)$ by one
application of Rule B followed by four applications of Rule A. -/
private theorem HasCliffPair.step_sixteen {n₀ q₀ : ℕ}
    (h : HasCliffPair (16 * n₀) 0 (q₀ + 8)) : HasCliffPair n₀ 0 q₀ := by
  obtain ⟨m₁, hm₁, h2⟩ := h.shift_q_four.reduce_p_two
  obtain rfl : m₁ = 8 * n₀ := by omega
  obtain ⟨m₂, hm₂, h3⟩ := h2.reduce_p_two
  obtain rfl : m₂ = 4 * n₀ := by omega
  obtain ⟨m₃, hm₃, h4⟩ := h3.reduce_p_two
  obtain rfl : m₃ = 2 * n₀ := by omega
  obtain ⟨m₄, hm₄, h5⟩ := h4.reduce_p_two
  obtain rfl : m₄ = n₀ := by omega
  exact h5

/-- Base impossibility for $a = 0$: for $b < 4$ and odd $u$, no Clifford pair of signature
$(0, 2^b)$ exists in dimension $2^b u$. -/
private theorem not_hasCliffPair_base {b u : ℕ} (hb : b < 4) (hu : Odd u) :
    ¬ HasCliffPair (2 ^ b * u) 0 (2 ^ b) := by
  intro h
  interval_cases b
  · simp only [pow_zero, one_mul] at h
    exact hu.not_two_dvd_nat h.two_dvd_of_zero_one
  · simp only [pow_one] at h
    have h4 := h.four_dvd_of_zero_two
    exact hu.not_two_dvd_nat (by omega)
  · have h' : HasCliffPair (4 * u) 0 (0 + 4) := by simpa using h
    obtain ⟨m₁, hm₁, h2⟩ := h'.shift_q_four.reduce_p_two
    obtain rfl : m₁ = 2 * u := by omega
    have h4 := h2.four_dvd_of_zero_two
    exact hu.not_two_dvd_nat (by omega)
  · have h' : HasCliffPair (8 * u) 0 (4 + 4) := by simpa using h
    obtain ⟨m₁, hm₁, h2⟩ := h'.shift_q_four.reduce_p_two
    obtain rfl : m₁ = 4 * u := by omega
    obtain ⟨m₂, hm₂, h3⟩ := h2.reduce_p_two
    obtain rfl : m₂ = 2 * u := by omega
    obtain ⟨m₃, hm₃, h4⟩ := h3.reduce_p_two
    obtain rfl : m₃ = u := by omega
    obtain ⟨m₄, hm₄, _⟩ := h4.reduce_p_two
    exact hu.not_two_dvd_nat ⟨m₄, hm₄⟩

/-- No Clifford pair of signature $(0, 8a + 2^b)$ exists in dimension $2^{4a+b} u$ when $b < 4$
and $u$ is odd. -/
private theorem not_hasCliffPair_two_pow_mul_odd (a : ℕ) {b u : ℕ} (hb : b < 4) (hu : Odd u) :
    ¬ HasCliffPair (2 ^ (4 * a + b) * u) 0 (8 * a + 2 ^ b) := by
  induction a with
  | zero => simpa using not_hasCliffPair_base hb hu
  | succ a ih =>
    intro h
    have hn_eq : 2 ^ (4 * (a + 1) + b) * u = 16 * (2 ^ (4 * a + b) * u) := by ring
    have hq_eq : 8 * (a + 1) + 2 ^ b = (8 * a + 2 ^ b) + 8 := by ring
    rw [hn_eq, hq_eq] at h
    exact ih h.step_sixteen

/-- Decomposition $n = 2^{4a+b} u$ ($b < 4$, $u$ odd) with $\rho(n) = 8a + 2^b$ for $n > 0$. -/
private theorem exists_two_pow_four_mul_add_decomp {n : ℕ} (hn : 0 < n) :
    ∃ a b u : ℕ, b < 4 ∧ Odd u ∧ n = 2 ^ (4 * a + b) * u ∧
      TauCeti.radonHurwitz n = 8 * a + 2 ^ b := by
  obtain ⟨k, u, hu, hnu⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hn_eq : n = 2 ^ (4 * (k / 4) + k % 4) * u := by rw [Nat.div_add_mod, ← hnu]
  refine ⟨k / 4, k % 4, u, Nat.mod_lt k (by decide), hu, hn_eq, ?_⟩
  rw [hn_eq, radonHurwitz_eq_of_two_pow_mul_odd (Nat.mod_lt k (by decide)) hu]

/-- Classical real Hurwitz--Radon theorem: any real Hurwitz--Radon family of $n \times n$ matrices
($n > 0$) has cardinality at most $\rho(n) - 1$. -/
theorem card_le_hurwitzRadon_sub_one_of_isHurwitzRadonFamily {n s : ℕ} (hn : 0 < n)
    {E : Fin s → Matrix (Fin n) (Fin n) ℝ} (hE : IsHurwitzRadonFamily E) :
    s ≤ TauCeti.radonHurwitz n - 1 := by
  by_contra! hgt
  have hpos : 0 < TauCeti.radonHurwitz n := TauCeti.one_le_radonHurwitz hn
  have hle : TauCeti.radonHurwitz n ≤ s := by omega
  let B : Fin (TauCeti.radonHurwitz n) → Matrix (Fin n) (Fin n) ℝ :=
    fun j ↦ E (Fin.castLE hle j)
  have hcliff : HasCliffPair n 0 (TauCeti.radonHurwitz n) :=
    ⟨Fin.elim0, B, fun i ↦ i.elim0, fun _ ↦ hE.sq_eq_neg_one _,
      fun i ↦ i.elim0,
      fun _ _ hj ↦ hE.mul_anticomm (fun heq ↦ hj (Fin.castLE_injective hle heq)),
      fun i ↦ i.elim0⟩
  obtain ⟨a, b, u, hb, hu, hn_eq, hrho⟩ := exists_two_pow_four_mul_add_decomp hn
  rw [hrho, hn_eq] at hcliff
  exact not_hasCliffPair_two_pow_mul_odd a hb hu hcliff

/-- Integral Hurwitz--Radon upper bound: any integral Hurwitz--Radon family of $n \times n$
matrices ($n > 0$) has cardinality at most $\rho(n) - 1$. -/
theorem card_le_hurwitzRadon_sub_one_of_isIntegralHurwitzRadonFamily {n s : ℕ} (hn : 0 < n)
    {E : Fin s → Matrix (Fin n) (Fin n) ℤ} (hE : IsIntegralHurwitzRadonFamily E) :
    s ≤ TauCeti.radonHurwitz n - 1 :=
  card_le_hurwitzRadon_sub_one_of_isHurwitzRadonFamily hn hE.toReal

end HurwitzRadonUpperBound

section TauCetiBridge

open scoped InnerProductSpace

/-- A real matrix family `E : Fin s → Matrix (Fin n) (Fin n) ℝ` is a Hurwitz--Radon matrix
family if and only if the induced Euclidean linear operators `Matrix.toEuclideanLin (E i)` form a
`TauCeti.IsHurwitzRadonFamily`. -/
theorem isHurwitzRadonFamily_iff_tauCeti {n s : ℕ} (E : Fin s → Matrix (Fin n) (Fin n) ℝ) :
    IsHurwitzRadonFamily E ↔
      TauCeti.IsHurwitzRadonFamily s (fun i ↦ Matrix.toEuclideanLin (𝕜 := ℝ) (E i)) := by
  have hadj : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      LinearMap.adjoint (Matrix.toEuclideanLin (𝕜 := ℝ) A) = Matrix.toEuclideanLin Aᵀ := by
    intro A
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [isHurwitzRadonFamily_iff, TauCeti.isHurwitzRadonFamily_iff]
  constructor
  · rintro ⟨hskew, horth, hanti⟩
    have hsq : ∀ i : Fin s, E i * E i = -1 := fun i ↦ by
      have h := horth i
      rw [hskew i, Matrix.neg_mul] at h
      exact neg_eq_iff_eq_neg.mp h
    refine ⟨fun i x y ↦ ?_, fun i x ↦ ?_, fun i j hij x ↦ ?_⟩
    · calc ⟪Matrix.toEuclideanLin (E i) x, y⟫_ℝ
          = ⟪x, LinearMap.adjoint (Matrix.toEuclideanLin (𝕜 := ℝ) (E i)) y⟫_ℝ :=
              (LinearMap.adjoint_inner_right _ x y).symm
        _ = ⟪x, Matrix.toEuclideanLin (E i)ᵀ y⟫_ℝ := by rw [hadj]
        _ = ⟪x, Matrix.toEuclideanLin (-E i) y⟫_ℝ := by rw [hskew i]
        _ = -⟪x, Matrix.toEuclideanLin (E i) y⟫_ℝ := by
              rw [map_neg, LinearMap.neg_apply, inner_neg_right]
    · calc Matrix.toEuclideanLin (E i) (Matrix.toEuclideanLin (E i) x)
          = Matrix.toEuclideanLin (E i * E i) x := by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        _ = Matrix.toEuclideanLin (-1 : Matrix (Fin n) (Fin n) ℝ) x := by rw [hsq i]
        _ = -x := by simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    · calc Matrix.toEuclideanLin (E i) (Matrix.toEuclideanLin (E j) x) +
            Matrix.toEuclideanLin (E j) (Matrix.toEuclideanLin (E i) x)
          = Matrix.toEuclideanLin (E i * E j + E j * E i) x := by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        _ = 0 := by rw [hanti hij, neg_add_cancel, map_zero, LinearMap.zero_apply]
  · rintro ⟨hskew, hsq, hanti⟩
    have hskew' : ∀ i : Fin s, (E i)ᵀ = -E i := fun i ↦ by
      apply (Matrix.toEuclideanLin (𝕜 := ℝ)).injective
      refine LinearMap.ext fun x ↦ sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)
      set d := Matrix.toEuclideanLin (E i)ᵀ x - Matrix.toEuclideanLin (-E i) x
      have hsk := hskew i x d
      calc ⟪d, d⟫_ℝ
          = ⟪Matrix.toEuclideanLin (E i)ᵀ x, d⟫_ℝ -
              ⟪Matrix.toEuclideanLin (-E i) x, d⟫_ℝ := inner_sub_left _ _ _
        _ = ⟪LinearMap.adjoint (Matrix.toEuclideanLin (𝕜 := ℝ) (E i)) x, d⟫_ℝ -
              (-⟪Matrix.toEuclideanLin (E i) x, d⟫_ℝ) := by
                rw [hadj, map_neg, LinearMap.neg_apply, inner_neg_left]
        _ = ⟪x, Matrix.toEuclideanLin (E i) d⟫_ℝ + ⟪Matrix.toEuclideanLin (E i) x, d⟫_ℝ := by
                rw [LinearMap.adjoint_inner_left, sub_neg_eq_add]
        _ = 0 := by linarith
    refine ⟨hskew', fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hsqM : E i * E i = -1 := by
        apply (Matrix.toEuclideanLin (𝕜 := ℝ)).injective
        refine LinearMap.ext fun x ↦ ?_
        have hx := hsq i x
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_one] using hx
      rw [hskew' i, Matrix.neg_mul, hsqM, neg_neg]
    · have hsum : E i * E j + E j * E i = 0 := by
        apply (Matrix.toEuclideanLin (𝕜 := ℝ)).injective
        refine LinearMap.ext fun x ↦ ?_
        have hx := hanti i j hij x
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same] using hx
      exact eq_neg_of_add_eq_zero_left hsum

end TauCetiBridge

end Papers.arxiv_2608_08246
