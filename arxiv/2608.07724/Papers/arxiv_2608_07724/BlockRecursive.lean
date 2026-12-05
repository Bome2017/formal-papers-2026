module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioanna Evtushevskaya-Konovalova, Alexander
   Tiskin, "Communication-efficient parallel Bruhat decomposition", arXiv:2608.07724,
   https://arxiv.org/abs/2608.07724. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2608_07724.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Block-Recursive $LEU$ and Bruhat Decomposition Algorithm

This module formalizes Section 4.1 (block-recursive $LEU$-decomposition scheme,
`main.tex:190-285`), proves the existence of normalized $LEU$-decompositions for every square
matrix over a field (Section 2, `main.tex:70`), proves existence and uniqueness of the classical
Bruhat decomposition (Section 1, `main.tex:47-54`), and provides compiling counterexamples to the
four formula discrepancies in Section 4.1 (`main.tex:224, 241, 256, 282`).

## Main definitions

- `IsRectLeftRightLEU`: rectangular generalization of normalized left-right $LEU$-decomposition
  $L B U = E$ for $r \times c$ matrices (carrying the exact Malaschonok normalization invariant
  needed by Steps 3 and 5 of Section 4.1).
- `blockRecursiveStep`: the 5-step block-recursive reduction combining four sub-decompositions into
  a decomposition of a $(r_0 + r_1) \times (c_0 + c_1)$ block matrix (`main.tex:196-285`).

## Main results

- `blockRecursiveStep_spec`: complete correctness of the 5-step block-recursive scheme
  ($L = L_3 L'' L_2 L' L_1$, $U = U_1 U' U_2 U'' U_3$, $L B U = E$, triangularity, invertibility,
  subpermutation property, and Malaschonok normalization).
- `exists_isRectLeftRightLEU`, `exists_isLeftRightLEU`, `exists_isLEUDecomposition`: every square
  matrix over a field admits a normalized $LEU$-decomposition (`main.tex:70`).
- `exists_isStrongLeftRightLEU`: strengthened normalization keeping zero rows of `A` equal to the
  identity in `L` and zero columns of `A` equal to the identity in `U`.
- `exists_bruhat_of_isUnit`, `existsUnique_classicalBruhat_perm`: nonsingular matrices reduce to
  permutation matrices (`main.tex:284`) and admit a classical Bruhat decomposition with uniquely
  determined permutation matrix (`main.tex:47`).
- `counterexample_step2_literal_uPrime`, `counterexample_step3_literal_U2`,
  `counterexample_step4_literal_simultaneous`, `counterexample_summary_literal_order`:
  explicit counterexamples to the literal formulas at `main.tex:224, 241, 256, 282`.
-/

public section

namespace Papers.arxiv_2608_07724

open Matrix Finset

/-! ### Rectangular Normalized Left-Right $LEU$-Decomposition -/

/-- Rectangular left-right $LEU$-decomposition $L B U = E$ for an $r \times c$ matrix `B` over
a field `K`: `L` is nonsingular $r \times r$ lower-triangular, `U` is nonsingular $c \times c$
upper-triangular, `E` is an $r \times c$ subpermutation matrix, and `L` (resp. `U`) coincides with
the identity on columns indexed by zero rows of `E` (resp. rows indexed by zero columns of `E`). -/
def IsRectLeftRightLEU {r c : ℕ} {K : Type*} [Field K]
    (B : Matrix (Fin r) (Fin c) K) (L : Matrix (Fin r) (Fin r) K)
    (E : Matrix (Fin r) (Fin c) K) (U : Matrix (Fin c) (Fin c) K) : Prop :=
  IsUnit L ∧ L.IsLowerTriangular ∧
  IsUnit U ∧ U.IsUpperTriangular ∧
  IsSubpermutation E ∧
  L * B * U = E ∧
  (∀ i, IsZeroRow E i → ∀ a, L a i = (1 : Matrix (Fin r) (Fin r) K) a i) ∧
  (∀ j, IsZeroCol E j → ∀ b, U j b = (1 : Matrix (Fin c) (Fin c) K) j b)

private lemma mul_subperm_eq_self_of_col_norm {r c m : ℕ} {K : Type*} [Field K]
    {L : Matrix (Fin r) (Fin r) K} {E : Matrix (Fin r) (Fin c) K}
    {F : Matrix (Fin r) (Fin m) K}
    (hLnorm : ∀ i, IsZeroRow E i → ∀ a, L a i = (1 : Matrix (Fin r) (Fin r) K) a i)
    (hdisj : ∀ i j, F i j ≠ 0 → IsZeroRow E i) :
    L * F = F := by
  ext a j
  rw [Matrix.mul_apply]
  have hterm : ∀ i : Fin r, L a i * F i j = if i = a then F a j else 0 := by
    intro i
    by_cases hF : F i j = 0
    · by_cases hia : i = a
      · subst hia; simp [hF]
      · simp [hF, hia]
    · have hzero : IsZeroRow E i := hdisj i j hF
      rw [hLnorm i hzero a]
      by_cases hia : i = a
      · subst hia; simp
      · simp [Matrix.one_apply_ne (Ne.symm hia), hia]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp

private lemma subperm_mul_eq_self_of_row_norm {r c m : ℕ} {K : Type*} [Field K]
    {U : Matrix (Fin c) (Fin c) K} {E : Matrix (Fin m) (Fin c) K}
    {F : Matrix (Fin r) (Fin c) K}
    (hUnorm : ∀ j, IsZeroCol E j → ∀ b, U j b = (1 : Matrix (Fin c) (Fin c) K) j b)
    (hdisj : ∀ i j, F i j ≠ 0 → IsZeroCol E j) :
    F * U = F := by
  ext i b
  rw [Matrix.mul_apply]
  have hterm : ∀ j : Fin c, F i j * U j b = if j = b then F i b else 0 := by
    intro j
    by_cases hF : F i j = 0
    · by_cases hjb : j = b
      · subst hjb; simp [hF]
      · simp [hF, hjb]
    · have hzero : IsZeroCol E j := hdisj i j hF
      rw [hUnorm j hzero b]
      by_cases hjb : j = b
      · subst hjb; simp
      · simp [Matrix.one_apply_ne hjb, hjb]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  simp

private lemma isZeroRow_of_rectLeftRightLEU {r c : ℕ} {K : Type*} [Field K]
    {B : Matrix (Fin r) (Fin c) K} {L : Matrix (Fin r) (Fin r) K}
    {E : Matrix (Fin r) (Fin c) K} {U : Matrix (Fin c) (Fin c) K}
    (h : IsRectLeftRightLEU B L E U) {i : Fin r} (hi : IsZeroRow B i) : IsZeroRow E i := by
  rw [isZeroRow_iff] at hi ⊢
  rcases h with ⟨hLu, hL, _, _, hE, hEq, _, _⟩
  have hLdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det _).1 hLu
  have hLinv : L⁻¹.IsLowerTriangular := isLowerTriangular_inv hLu hL
  have hLinv_diag : ∀ k, L⁻¹ k k ≠ 0 :=
    hLinv.det_ne_zero_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_inv hLu)).ne_zero
  have hBU : B * U = L⁻¹ * E := by
    calc B * U = (L⁻¹ * L) * (B * U) := by rw [Matrix.nonsing_inv_mul _ hLdet, Matrix.one_mul]
      _ = L⁻¹ * (L * B * U) := by simp [Matrix.mul_assoc]
      _ = L⁻¹ * E := by rw [hEq]
  intro j
  by_contra hne
  have h0 : (B * U) i j = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hi k, zero_mul]
  rw [hBU, Matrix.mul_apply] at h0
  rw [Finset.sum_eq_single i] at h0
  · rw [hE.eq_one_of_ne_zero hne, mul_one] at h0
    exact hLinv_diag i h0
  · intro k _ hki
    have hEk : E k j = 0 := by by_contra hk; exact hki (hE.col_unique hk hne)
    simp [hEk]
  · intro hm; exact (hm (Finset.mem_univ i)).elim

private lemma isZeroCol_of_rectLeftRightLEU {r c : ℕ} {K : Type*} [Field K]
    {B : Matrix (Fin r) (Fin c) K} {L : Matrix (Fin r) (Fin r) K}
    {E : Matrix (Fin r) (Fin c) K} {U : Matrix (Fin c) (Fin c) K}
    (h : IsRectLeftRightLEU B L E U) {j : Fin c} (hj : IsZeroCol B j) : IsZeroCol E j := by
  rcases h with ⟨hLu, hL, hUu, hU, hE, hEq, hLn, hUn⟩
  have hUt : Uᵀ.IsLowerTriangular := fun a b hab ↦ hU hab
  have hLt : Lᵀ.IsUpperTriangular := fun a b hab ↦ hL hab
  have hUut : IsUnit Uᵀ :=
    (Matrix.isUnit_iff_isUnit_det _).2
      (Matrix.isUnit_det_transpose _ ((Matrix.isUnit_iff_isUnit_det _).1 hUu))
  have hLut : IsUnit Lᵀ :=
    (Matrix.isUnit_iff_isUnit_det _).2
      (Matrix.isUnit_det_transpose _ ((Matrix.isUnit_iff_isUnit_det _).1 hLu))
  have hEqT : Uᵀ * Bᵀ * Lᵀ = Eᵀ := by
    calc Uᵀ * Bᵀ * Lᵀ = (L * B * U)ᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Eᵀ := by rw [hEq]
  have hT : IsRectLeftRightLEU Bᵀ Uᵀ Eᵀ Lᵀ :=
    ⟨hUut, hUt, hLut, hLt, hE.transpose, hEqT,
     fun k hk a ↦ by
       have hk' : IsZeroCol E k := (isZeroCol_iff _ _).2 fun r ↦ (isZeroRow_iff _ _).1 hk r
       simpa [Matrix.transpose_apply, Matrix.one_apply, eq_comm] using hUn k hk' a,
     fun k hk b ↦ by
       have hk' : IsZeroRow E k := (isZeroRow_iff _ _).2 fun r ↦ (isZeroCol_iff _ _).1 hk r
       simpa [Matrix.transpose_apply, Matrix.one_apply, eq_comm] using hLn k hk' b⟩
  have hjT : IsZeroRow Bᵀ j := (isZeroRow_iff _ _).2 fun k ↦ (isZeroCol_iff _ _).1 hj k
  have hres := isZeroRow_of_rectLeftRightLEU hT hjT
  exact (isZeroCol_iff _ _).2 fun i ↦ (isZeroRow_iff _ _).1 hres i

private lemma elim_row_by_subperm {r c m : ℕ} {K : Type*} [Field K]
    {E : Matrix (Fin r) (Fin c) K} (hE : IsSubpermutation E)
    (M : Matrix (Fin r) (Fin m) K) {i : Fin r} (hi : ∃ j, E i j ≠ 0) :
    IsZeroRow (M - E * Eᵀ * M) i := by
  rw [isZeroRow_iff]
  intro k
  rw [Matrix.sub_apply, Matrix.mul_apply]
  have hsum : ∑ a : Fin r, (E * Eᵀ) i a * M a k = M i k := by
    rw [Finset.sum_eq_single i]
    · rw [hE.mul_transpose_apply_self_of_exists hi, one_mul]
    · intro a _ hai; rw [hE.mul_transpose_apply_of_ne hai.symm, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ i)).elim
  rw [hsum, sub_self]

private lemma elim_col_by_subperm {r c m : ℕ} {K : Type*} [Field K]
    {E : Matrix (Fin r) (Fin c) K} (hE : IsSubpermutation E)
    (M : Matrix (Fin m) (Fin c) K) {j : Fin c} (hj : ∃ i, E i j ≠ 0) :
    IsZeroCol (M - M * (Eᵀ * E)) j := by
  rw [isZeroCol_iff]
  intro k
  rw [Matrix.sub_apply, Matrix.mul_apply]
  have hsum : ∑ a : Fin c, M k a * (Eᵀ * E) a j = M k j := by
    rw [Finset.sum_eq_single j]
    · rw [hE.transpose_mul_apply_self_of_exists hj, mul_one]
    · intro a _ haj; rw [hE.transpose_mul_apply_of_ne haj, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ j)).elim
  rw [hsum, sub_self]

private lemma zero_mul_transpose_of_disjoint_rows {r c₁ c₂ : ℕ} {K : Type*} [Field K]
    {E₁ : Matrix (Fin r) (Fin c₁) K} {E₂ : Matrix (Fin r) (Fin c₂) K}
    (hdisj : ∀ i j₁ j₂, E₁ i j₁ ≠ 0 → E₂ i j₂ = 0) :
    E₂ᵀ * E₁ = 0 := by
  ext j₂ j₁
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases h1 : E₁ i j₁ = 0
  · simp [h1]
  · simp [Matrix.transpose_apply, hdisj i j₁ j₂ h1]

private lemma zero_mul_transpose_of_disjoint_cols {r₁ r₂ c : ℕ} {K : Type*} [Field K]
    {E₁ : Matrix (Fin r₁) (Fin c) K} {E₂ : Matrix (Fin r₂) (Fin c) K}
    (hdisj : ∀ i₁ i₂ j, E₁ i₁ j ≠ 0 → E₂ i₂ j = 0) :
    E₁ * E₂ᵀ = 0 := by
  ext i₁ i₂
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases h1 : E₁ i₁ j = 0
  · simp [h1]
  · simp [Matrix.transpose_apply, hdisj i₁ i₂ j h1]

/-! ### Block Reindexing Utilities -/

/-- Reindex a $2 \times 2$ block matrix indexed by `Fin r₀ ⊕ Fin r₁` and `Fin c₀ ⊕ Fin c₁` to
`Fin (r₀ + r₁)` and `Fin (c₀ + c₁)` via `finSumFinEquiv`. -/
def reindexBlocks {r₀ r₁ c₀ c₁ : ℕ} {R : Type*}
    (M : Matrix (Fin r₀ ⊕ Fin r₁) (Fin c₀ ⊕ Fin c₁) R) :
    Matrix (Fin (r₀ + r₁)) (Fin (c₀ + c₁)) R :=
  M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm

lemma reindexBlocks_apply {r₀ r₁ c₀ c₁ : ℕ} {R : Type*}
    (M : Matrix (Fin r₀ ⊕ Fin r₁) (Fin c₀ ⊕ Fin c₁) R)
    (i : Fin (r₀ + r₁)) (j : Fin (c₀ + c₁)) :
    reindexBlocks M i j = M (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by
  rfl

private lemma reindexBlocks_mul {r₀ r₁ k₀ k₁ c₀ c₁ : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin r₀ ⊕ Fin r₁) (Fin k₀ ⊕ Fin k₁) R)
    (N : Matrix (Fin k₀ ⊕ Fin k₁) (Fin c₀ ⊕ Fin c₁) R) :
    reindexBlocks M * reindexBlocks N = reindexBlocks (M * N) := by
  ext i j
  simp only [reindexBlocks_apply, Matrix.mul_apply]
  exact Equiv.sum_comp finSumFinEquiv.symm
    (fun k ↦ M (finSumFinEquiv.symm i) k * N k (finSumFinEquiv.symm j))

private lemma finSumFinEquiv_symm_lt {m₀ m₁ : ℕ} {i j : Fin (m₀ + m₁)} (hij : i < j) :
    (∃ a b : Fin m₀, finSumFinEquiv.symm i = Sum.inl a ∧
      finSumFinEquiv.symm j = Sum.inl b ∧ a < b) ∨
    (∃ (a : Fin m₀) (b : Fin m₁), finSumFinEquiv.symm i = Sum.inl a ∧
      finSumFinEquiv.symm j = Sum.inr b) ∨
    (∃ a b : Fin m₁, finSumFinEquiv.symm i = Sum.inr a ∧
      finSumFinEquiv.symm j = Sum.inr b ∧ a < b) := by
  cases hi : finSumFinEquiv.symm i with
  | inl a =>
    cases hj : finSumFinEquiv.symm j with
    | inl b =>
      left
      refine ⟨a, b, rfl, rfl, ?_⟩
      have hi' : i = finSumFinEquiv (Sum.inl a) := (Equiv.symm_apply_eq _).1 hi
      have hj' : j = finSumFinEquiv (Sum.inl b) := (Equiv.symm_apply_eq _).1 hj
      rw [hi', hj'] at hij
      have hval : a.val < b.val := by
        simpa only [finSumFinEquiv_apply_left, Fin.lt_def, Fin.val_castAdd] using hij
      exact Fin.lt_def.2 hval
    | inr b =>
      right; left; exact ⟨a, b, rfl, rfl⟩
  | inr a =>
    cases hj : finSumFinEquiv.symm j with
    | inl b =>
      exfalso
      have hi' : i = finSumFinEquiv (Sum.inr a) := (Equiv.symm_apply_eq _).1 hi
      have hj' : j = finSumFinEquiv (Sum.inl b) := (Equiv.symm_apply_eq _).1 hj
      rw [hi', hj'] at hij
      have hval : m₀ + a.val < b.val := by
        simpa only [finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.lt_def,
          Fin.val_natAdd, Fin.val_castAdd] using hij
      omega
    | inr b =>
      right; right
      refine ⟨a, b, rfl, rfl, ?_⟩
      have hi' : i = finSumFinEquiv (Sum.inr a) := (Equiv.symm_apply_eq _).1 hi
      have hj' : j = finSumFinEquiv (Sum.inr b) := (Equiv.symm_apply_eq _).1 hj
      rw [hi', hj'] at hij
      have hval : m₀ + a.val < m₀ + b.val := by
        simpa only [finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_natAdd] using hij
      exact Fin.lt_def.2 (by omega)

private lemma isLowerTriangular_reindexBlocks_fromBlocks {m₀ m₁ : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin m₀) (Fin m₀) R} {C : Matrix (Fin m₁) (Fin m₀) R}
    {D : Matrix (Fin m₁) (Fin m₁) R}
    (hA : A.IsLowerTriangular) (hD : D.IsLowerTriangular) :
    (reindexBlocks (Matrix.fromBlocks A 0 C D)).IsLowerTriangular := by
  intro i j hij
  have hij' : i < j := hij
  rw [reindexBlocks, Matrix.submatrix_apply]
  rcases finSumFinEquiv_symm_lt hij' with
    ⟨a, b, hi, hj, hab⟩ | ⟨a, b, hi, hj⟩ | ⟨a, b, hi, hj, hab⟩
  · rw [hi, hj, Matrix.fromBlocks_apply₁₁]; exact hA hab
  · rw [hi, hj, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  · rw [hi, hj, Matrix.fromBlocks_apply₂₂]; exact hD hab

private lemma isUpperTriangular_reindexBlocks_fromBlocks {m₀ m₁ : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin m₀) (Fin m₀) R} {B : Matrix (Fin m₀) (Fin m₁) R}
    {D : Matrix (Fin m₁) (Fin m₁) R}
    (hA : A.IsUpperTriangular) (hD : D.IsUpperTriangular) :
    (reindexBlocks (Matrix.fromBlocks A B 0 D)).IsUpperTriangular := by
  intro i j hij
  have hji : j < i := hij
  rw [reindexBlocks, Matrix.submatrix_apply]
  rcases finSumFinEquiv_symm_lt hji with
    ⟨a, b, hj, hi, hab⟩ | ⟨a, b, hj, hi⟩ | ⟨a, b, hj, hi, hab⟩
  · rw [hi, hj, Matrix.fromBlocks_apply₁₁]; exact hA hab
  · rw [hi, hj, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  · rw [hi, hj, Matrix.fromBlocks_apply₂₂]; exact hD hab

private lemma isUnit_reindexBlocks_fromBlocks_lower {m₀ m₁ : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin m₀) (Fin m₀) K} {C : Matrix (Fin m₁) (Fin m₀) K}
    {D : Matrix (Fin m₁) (Fin m₁) K}
    (hAu : IsUnit A) (hA : A.IsLowerTriangular)
    (hDu : IsUnit D) (hD : D.IsLowerTriangular) :
    IsUnit (reindexBlocks (Matrix.fromBlocks A 0 C D)) := by
  have htri := isLowerTriangular_reindexBlocks_fromBlocks (C := C) hA hD
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, htri.det_ne_zero_iff]
  intro i
  rw [Matrix.diag_apply, reindexBlocks, Matrix.submatrix_apply]
  cases hi : finSumFinEquiv.symm i with
  | inl a =>
    rw [Matrix.fromBlocks_apply₁₁]
    exact hA.det_ne_zero_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 hAu).ne_zero a
  | inr b =>
    rw [Matrix.fromBlocks_apply₂₂]
    exact hD.det_ne_zero_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 hDu).ne_zero b

private lemma isUnit_reindexBlocks_fromBlocks_upper {m₀ m₁ : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin m₀) (Fin m₀) K} {B : Matrix (Fin m₀) (Fin m₁) K}
    {D : Matrix (Fin m₁) (Fin m₁) K}
    (hAu : IsUnit A) (hA : A.IsUpperTriangular)
    (hDu : IsUnit D) (hD : D.IsUpperTriangular) :
    IsUnit (reindexBlocks (Matrix.fromBlocks A B 0 D)) := by
  have htri := isUpperTriangular_reindexBlocks_fromBlocks (B := B) hA hD
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, htri.det_ne_zero_iff]
  intro i
  rw [Matrix.diag_apply, reindexBlocks, Matrix.submatrix_apply]
  cases hi : finSumFinEquiv.symm i with
  | inl a =>
    rw [Matrix.fromBlocks_apply₁₁]
    exact hA.det_ne_zero_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 hAu).ne_zero a
  | inr b =>
    rw [Matrix.fromBlocks_apply₂₂]
    exact hD.det_ne_zero_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 hDu).ne_zero b

private lemma isSubpermutation_reindexBlocks_fromBlocks {r₀ r₁ c₀ c₁ : ℕ} {R : Type*}
    [Zero R] [One R]
    {e00 : Matrix (Fin r₀) (Fin c₀) R} {e01 : Matrix (Fin r₀) (Fin c₁) R}
    {e10 : Matrix (Fin r₁) (Fin c₀) R} {e11 : Matrix (Fin r₁) (Fin c₁) R}
    (h00 : IsSubpermutation e00) (h01 : IsSubpermutation e01)
    (h10 : IsSubpermutation e10) (h11 : IsSubpermutation e11)
    (hrow0 : ∀ i j₀ j₁, e00 i j₀ ≠ 0 → e01 i j₁ = 0)
    (hrow1 : ∀ i j₀ j₁, e10 i j₀ ≠ 0 → e11 i j₁ = 0)
    (hcol0 : ∀ i₀ i₁ j, e00 i₀ j ≠ 0 → e10 i₁ j = 0)
    (hcol1 : ∀ i₀ i₁ j, e01 i₀ j ≠ 0 → e11 i₁ j = 0) :
    IsSubpermutation (reindexBlocks (Matrix.fromBlocks e00 e01 e10 e11)) := by
  rw [isSubpermutation_iff]
  refine ⟨fun i j ↦ ?_, fun i j₁ j₂ h₁ h₂ ↦ ?_, fun i₁ i₂ j h₁ h₂ ↦ ?_⟩
  · rw [reindexBlocks_apply]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j
    · exact h00.entry_eq_zero_or_one _ _
    · exact h01.entry_eq_zero_or_one _ _
    · exact h10.entry_eq_zero_or_one _ _
    · exact h11.entry_eq_zero_or_one _ _
  · rw [reindexBlocks, Matrix.submatrix_apply] at h₁ h₂
    apply finSumFinEquiv.symm.injective
    cases hi : finSumFinEquiv.symm i <;>
      cases hj₁ : finSumFinEquiv.symm j₁ <;> cases hj₂ : finSumFinEquiv.symm j₂ <;>
      rw [hi, hj₁] at h₁ <;> rw [hi, hj₂] at h₂
    · exact congrArg Sum.inl (h00.row_unique h₁ h₂)
    · exact (h₂ (hrow0 _ _ _ h₁)).elim
    · exact (h₁ (hrow0 _ _ _ h₂)).elim
    · exact congrArg Sum.inr (h01.row_unique h₁ h₂)
    · exact congrArg Sum.inl (h10.row_unique h₁ h₂)
    · exact (h₂ (hrow1 _ _ _ h₁)).elim
    · exact (h₁ (hrow1 _ _ _ h₂)).elim
    · exact congrArg Sum.inr (h11.row_unique h₁ h₂)
  · rw [reindexBlocks, Matrix.submatrix_apply] at h₁ h₂
    apply finSumFinEquiv.symm.injective
    cases hj : finSumFinEquiv.symm j <;>
      cases hi₁ : finSumFinEquiv.symm i₁ <;> cases hi₂ : finSumFinEquiv.symm i₂ <;>
      rw [hi₁, hj] at h₁ <;> rw [hi₂, hj] at h₂
    · exact congrArg Sum.inl (h00.col_unique h₁ h₂)
    · exact (h₂ (hcol0 _ _ _ h₁)).elim
    · exact (h₁ (hcol0 _ _ _ h₂)).elim
    · exact congrArg Sum.inr (h10.col_unique h₁ h₂)
    · exact congrArg Sum.inl (h01.col_unique h₁ h₂)
    · exact (h₂ (hcol1 _ _ _ h₁)).elim
    · exact (h₁ (hcol1 _ _ _ h₂)).elim
    · exact congrArg Sum.inr (h11.col_unique h₁ h₂)

/-! ### Section 4.1: The 5-Step Block-Recursive Scheme (`main.tex:190-285`) -/

/-- **5-Step Block-Recursive Reduction** (`main.tex:196-285`, with the repaired formulas for
`u'`, `U₂`, `u''`, and factor order): given normalized $LEU$-decompositions of the four recursive
subproblems $b_{00}$, $b^*_{01}$, $b^*_{10}$, and $b^*_{11}$, the combined factors
$L = L_3 L'' L_2 L' L_1$ and $U = U_1 U' U_2 U'' U_3$ form a normalized left-right
$LEU$-decomposition $L B U = E$ of the $2 \times 2$ block matrix $B$. -/
theorem blockRecursiveStep_spec {r₀ r₁ c₀ c₁ : ℕ} {K : Type*} [Field K]
    (b00 : Matrix (Fin r₀) (Fin c₀) K) (b01 : Matrix (Fin r₀) (Fin c₁) K)
    (b10 : Matrix (Fin r₁) (Fin c₀) K) (b11 : Matrix (Fin r₁) (Fin c₁) K)
    {l00 : Matrix (Fin r₀) (Fin r₀) K} {e00 : Matrix (Fin r₀) (Fin c₀) K}
    {u00 : Matrix (Fin c₀) (Fin c₀) K}
    (h00 : IsRectLeftRightLEU b00 l00 e00 u00)
    -- Step 3 recursive decompositions on the updated blocks:
    {l01s : Matrix (Fin r₀) (Fin r₀) K} {e01 : Matrix (Fin r₀) (Fin c₁) K}
    {u01s : Matrix (Fin c₁) (Fin c₁) K}
    (h01 :
      let b01' := l00 * b01
      let u' := -(e00ᵀ * b01')
      IsRectLeftRightLEU (b01' + e00 * u') l01s e01 u01s)
    {l10s : Matrix (Fin r₁) (Fin r₁) K} {e10 : Matrix (Fin r₁) (Fin c₀) K}
    {u10s : Matrix (Fin c₀) (Fin c₀) K}
    (h10 :
      let b10' := b10 * u00
      let l' := -(b10' * e00ᵀ)
      IsRectLeftRightLEU (b10' + l' * e00) l10s e10 u10s)
    -- Step 5 recursive decomposition on the twice-updated bottom-right block:
    {l11s : Matrix (Fin r₁) (Fin r₁) K} {e11 : Matrix (Fin r₁) (Fin c₁) K}
    {u11s : Matrix (Fin c₁) (Fin c₁) K}
    (h11 :
      let b01' := l00 * b01
      let b10' := b10 * u00
      let l' := -(b10' * e00ᵀ)
      let u' := -(e00ᵀ * b01')
      let b11' := l' * e00 * u' + l' * b01' + b10' * u' + b11
      let b11'' := l10s * b11' * u01s
      let l'' := -(b11'' * e01ᵀ)
      let b11_mid := b11'' + l'' * e01
      let u'' := -(e10ᵀ * b11_mid)
      IsRectLeftRightLEU (b11_mid + e10 * u'') l11s e11 u11s) :
    let b01' := l00 * b01
    let b10' := b10 * u00
    let l' := -(b10' * e00ᵀ)
    let u' := -(e00ᵀ * b01')
    let b11' := l' * e00 * u' + l' * b01' + b10' * u' + b11
    let b11'' := l10s * b11' * u01s
    let l'' := -(b11'' * e01ᵀ)
    let b11_mid := b11'' + l'' * e01
    let u'' := -(e10ᵀ * b11_mid)
    let B := reindexBlocks (Matrix.fromBlocks b00 b01 b10 b11)
    let L1 := reindexBlocks (Matrix.fromBlocks l00 0 0 1)
    let U1 := reindexBlocks (Matrix.fromBlocks u00 0 0 1)
    let L' := reindexBlocks (Matrix.fromBlocks 1 0 l' 1)
    let U' := reindexBlocks (Matrix.fromBlocks 1 u' 0 1)
    let L2 := reindexBlocks (Matrix.fromBlocks l01s 0 0 l10s)
    let U2 := reindexBlocks (Matrix.fromBlocks u10s 0 0 u01s)
    let L'' := reindexBlocks (Matrix.fromBlocks 1 0 l'' 1)
    let U'' := reindexBlocks (Matrix.fromBlocks 1 u'' 0 1)
    let L3 := reindexBlocks (Matrix.fromBlocks 1 0 0 l11s)
    let U3 := reindexBlocks (Matrix.fromBlocks 1 0 0 u11s)
    let L := L3 * L'' * L2 * L' * L1
    let U := U1 * U' * U2 * U'' * U3
    let E := reindexBlocks (Matrix.fromBlocks e00 e01 e10 e11)
    IsRectLeftRightLEU B L E U := by
  intro b01' b10' l' u' b11' b11'' l'' b11_mid u'' B L1 U1 L' U' L2 U2 L'' U'' L3 U3 L U E
  let b01s := b01' + e00 * u'
  let b10s := b10' + l' * e00
  let b11s := b11_mid + e10 * u''
  -- Extract properties of the four recursive decompositions
  rcases h00 with ⟨hl00u, hl00t, hu00u, hu00t, he00, hEq00, hl00n, hu00n⟩
  have h01' : IsRectLeftRightLEU b01s l01s e01 u01s := h01
  have h10' : IsRectLeftRightLEU b10s l10s e10 u10s := h10
  have h11' : IsRectLeftRightLEU b11s l11s e11 u11s := h11
  rcases h01' with ⟨hl01u, hl01t, hu01u, hu01t, he01, hEq01, hl01n, hu01n⟩
  rcases h10' with ⟨hl10u, hl10t, hu10u, hu10t, he10, hEq10, hl10n, hu10n⟩
  rcases h11' with ⟨hl11u, hl11t, hu11u, hu11t, he11, hEq11, hl11n, hu11n⟩
  -- Step 1: B1 = L1 * B * U1
  have hB1 : L1 * B * U1 = reindexBlocks (Matrix.fromBlocks e00 b01' b10' b11) := by
    simp only [L1, B, U1, reindexBlocks_mul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      Matrix.one_mul, hEq00, b01', b10']
  -- Step 2: B2 = L' * B1 * U'
  have hB2 : L' * (L1 * B * U1) * U' = reindexBlocks (Matrix.fromBlocks e00 b01s b10s b11') := by
    rw [hB1]
    simp only [L', U', reindexBlocks_mul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_one, Matrix.one_mul]
    congr 1
    have h01_eq : e00 * u' + b01' = b01s := add_comm _ _
    have h10_eq : l' * e00 + b10' = b10s := add_comm _ _
    have h11_eq : (l' * e00 + b10') * u' + (l' * b01' + b11) = b11' := by
      simp only [b11', Matrix.add_mul]
      abel
    rw [h11_eq, h01_eq, h10_eq]
  -- Step 2 zeroing properties
  have hb01s_zero : ∀ i, (∃ j, e00 i j ≠ 0) → IsZeroRow b01s i := by
    intro i hi
    have hsub : b01s = b01' - e00 * e00ᵀ * b01' := by
      simp [b01s, u', sub_eq_add_neg, Matrix.mul_assoc]
    rw [hsub]
    exact elim_row_by_subperm he00 b01' hi
  have hb10s_zero : ∀ j, (∃ i, e00 i j ≠ 0) → IsZeroCol b10s j := by
    intro j hj
    have hsub : b10s = b10' - b10' * (e00ᵀ * e00) := by
      simp [b10s, l', sub_eq_add_neg, Matrix.mul_assoc]
    rw [hsub]
    exact elim_col_by_subperm he00 b10' hj
  -- Disjointness between e00 and e01 (rows), and between e00 and e10 (cols)
  have he01_zero : ∀ i, (∃ j, e00 i j ≠ 0) → IsZeroRow e01 i := fun i hi ↦
    isZeroRow_of_rectLeftRightLEU h01 (hb01s_zero i hi)
  have he10_zero : ∀ j, (∃ i, e00 i j ≠ 0) → IsZeroCol e10 j := fun j hj ↦
    isZeroCol_of_rectLeftRightLEU h10 (hb10s_zero j hj)
  have hrow0 : ∀ i j₀ j₁, e00 i j₀ ≠ 0 → e01 i j₁ = 0 := fun i j₀ j₁ h ↦
    (isZeroRow_iff _ _).1 (he01_zero i ⟨j₀, h⟩) j₁
  have hcol0 : ∀ i₀ i₁ j, e00 i₀ j ≠ 0 → e10 i₁ j = 0 := fun i₀ i₁ j h ↦
    (isZeroCol_iff _ _).1 (he10_zero j ⟨i₀, h⟩) i₁
  -- Preservation of e00 under Step 3: l01s * e00 * u10s = e00
  have hl01_e00 : l01s * e00 = e00 :=
    mul_subperm_eq_self_of_col_norm hl01n (fun i j h ↦ he01_zero i ⟨j, h⟩)
  have he00_u10 : e00 * u10s = e00 :=
    subperm_mul_eq_self_of_row_norm hu10n (fun i j h ↦ he10_zero j ⟨i, h⟩)
  -- Step 3: B3 = L2 * B2 * U2
  have hB3 : L2 * (L' * (L1 * B * U1) * U') * U2 =
      reindexBlocks (Matrix.fromBlocks e00 e01 e10 b11'') := by
    rw [hB2]
    simp only [L2, U2, reindexBlocks_mul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hl01_e00, he00_u10,
      hEq01, hEq10, b11'']
  -- Step 4 orthogonality: l'' * e00 = 0 and e00 * u'' = 0
  have hl''_e00 : l'' * e00 = 0 := by
    simp only [l'', Matrix.neg_mul, Matrix.mul_assoc,
      zero_mul_transpose_of_disjoint_rows hrow0, Matrix.mul_zero, neg_zero]
  have he00_u'' : e00 * u'' = 0 := by
    simp only [u'', Matrix.mul_neg, ← Matrix.mul_assoc,
      zero_mul_transpose_of_disjoint_cols hcol0, Matrix.zero_mul, neg_zero]
  -- Step 4: B3' = L'' * B3 * U''
  have hB3' : L'' * (L2 * (L' * (L1 * B * U1) * U') * U2) * U'' =
      reindexBlocks (Matrix.fromBlocks e00 e01 e10 b11s) := by
    rw [hB3]
    simp only [L'', U'', reindexBlocks_mul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      Matrix.one_mul, hl''_e00, he00_u'']
    congr 1
    have hbr : e10 * u'' + (l'' * e01 + b11'') = b11s := by
      simp only [b11s, b11_mid]
      abel
    rw [hbr]
  -- Step 4 zeroing properties on b11s
  have hb11_mid_col : ∀ j, (∃ i, e01 i j ≠ 0) → IsZeroCol b11_mid j := by
    intro j hj
    have hsub : b11_mid = b11'' - b11'' * (e01ᵀ * e01) := by
      simp [b11_mid, l'', sub_eq_add_neg, Matrix.mul_assoc]
    rw [hsub]
    exact elim_col_by_subperm he01 b11'' hj
  have hb11s_row : ∀ i, (∃ j, e10 i j ≠ 0) → IsZeroRow b11s i := by
    intro i hi
    have hsub : b11s = b11_mid - e10 * e10ᵀ * b11_mid := by
      simp [b11s, u'', sub_eq_add_neg, Matrix.mul_assoc]
    rw [hsub]
    exact elim_row_by_subperm he10 b11_mid hi
  have hb11s_col : ∀ j, (∃ i, e01 i j ≠ 0) → IsZeroCol b11s j := by
    intro j hj
    rw [isZeroCol_iff]
    intro k
    have hmid0 : b11_mid k j = 0 := (isZeroCol_iff _ _).1 (hb11_mid_col j hj) k
    have hu''0 : ∀ a, u'' a j = 0 := by
      intro a
      simp only [u'', Matrix.neg_apply, Matrix.mul_apply]
      have hsum : ∑ i : Fin r₁, e10ᵀ a i * b11_mid i j = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [(isZeroCol_iff _ _).1 (hb11_mid_col j hj) i, mul_zero]
      rw [hsum, neg_zero]
    simp only [b11s, Matrix.add_apply, hmid0, zero_add, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun a _ ↦ by rw [hu''0 a, mul_zero]
  -- Disjointness between e10/e11 (rows) and e01/e11 (cols)
  have he11_row : ∀ i, (∃ j, e10 i j ≠ 0) → IsZeroRow e11 i := fun i hi ↦
    isZeroRow_of_rectLeftRightLEU h11 (hb11s_row i hi)
  have he11_col : ∀ j, (∃ i, e01 i j ≠ 0) → IsZeroCol e11 j := fun j hj ↦
    isZeroCol_of_rectLeftRightLEU h11 (hb11s_col j hj)
  have hrow1 : ∀ i j₀ j₁, e10 i j₀ ≠ 0 → e11 i j₁ = 0 := fun i j₀ j₁ h ↦
    (isZeroRow_iff _ _).1 (he11_row i ⟨j₀, h⟩) j₁
  have hcol1 : ∀ i₀ i₁ j, e01 i₀ j ≠ 0 → e11 i₁ j = 0 := fun i₀ i₁ j h ↦
    (isZeroCol_iff _ _).1 (he11_col j ⟨i₀, h⟩) i₁
  -- Preservation of e10 and e01 under Step 5
  have hl11_e10 : l11s * e10 = e10 :=
    mul_subperm_eq_self_of_col_norm hl11n (fun i j h ↦ he11_row i ⟨j, h⟩)
  have he01_u11 : e01 * u11s = e01 :=
    subperm_mul_eq_self_of_row_norm hu11n (fun i j h ↦ he11_col j ⟨i, h⟩)
  -- Step 5: L * B * U = E
  have hEq : L * B * U = E := by
    have hassoc : L * B * U =
        L3 * (L'' * (L2 * (L' * (L1 * B * U1) * U') * U2) * U'') * U3 := by
      simp only [L, U, Matrix.mul_assoc]
    rw [hassoc, hB3']
    simp only [L3, U3, E, reindexBlocks_mul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      Matrix.one_mul, hl11_e10, he01_u11, hEq11]
  -- Triangularity and invertibility of L and U
  have hL1t : L1.IsLowerTriangular :=
    isLowerTriangular_reindexBlocks_fromBlocks hl00t Matrix.blockTriangular_one
  have hL't : L'.IsLowerTriangular :=
    isLowerTriangular_reindexBlocks_fromBlocks Matrix.blockTriangular_one
      Matrix.blockTriangular_one
  have hL2t : L2.IsLowerTriangular :=
    isLowerTriangular_reindexBlocks_fromBlocks hl01t hl10t
  have hL''t : L''.IsLowerTriangular :=
    isLowerTriangular_reindexBlocks_fromBlocks Matrix.blockTriangular_one
      Matrix.blockTriangular_one
  have hL3t : L3.IsLowerTriangular :=
    isLowerTriangular_reindexBlocks_fromBlocks Matrix.blockTriangular_one hl11t
  have hLt : L.IsLowerTriangular := (((hL3t.mul hL''t).mul hL2t).mul hL't).mul hL1t
  have hL1u : IsUnit L1 :=
    isUnit_reindexBlocks_fromBlocks_lower hl00u hl00t isUnit_one Matrix.blockTriangular_one
  have hL'u : IsUnit L' :=
    isUnit_reindexBlocks_fromBlocks_lower isUnit_one Matrix.blockTriangular_one
      isUnit_one Matrix.blockTriangular_one
  have hL2u : IsUnit L2 :=
    isUnit_reindexBlocks_fromBlocks_lower hl01u hl01t hl10u hl10t
  have hL''u : IsUnit L'' :=
    isUnit_reindexBlocks_fromBlocks_lower isUnit_one Matrix.blockTriangular_one
      isUnit_one Matrix.blockTriangular_one
  have hL3u : IsUnit L3 :=
    isUnit_reindexBlocks_fromBlocks_lower isUnit_one Matrix.blockTriangular_one hl11u hl11t
  have hLu : IsUnit L := (((hL3u.mul hL''u).mul hL2u).mul hL'u).mul hL1u
  have hU1t : U1.IsUpperTriangular :=
    isUpperTriangular_reindexBlocks_fromBlocks hu00t Matrix.blockTriangular_one
  have hU't : U'.IsUpperTriangular :=
    isUpperTriangular_reindexBlocks_fromBlocks Matrix.blockTriangular_one
      Matrix.blockTriangular_one
  have hU2t : U2.IsUpperTriangular :=
    isUpperTriangular_reindexBlocks_fromBlocks hu10t hu01t
  have hU''t : U''.IsUpperTriangular :=
    isUpperTriangular_reindexBlocks_fromBlocks Matrix.blockTriangular_one
      Matrix.blockTriangular_one
  have hU3t : U3.IsUpperTriangular :=
    isUpperTriangular_reindexBlocks_fromBlocks Matrix.blockTriangular_one hu11t
  have hUt : U.IsUpperTriangular := (((hU1t.mul hU't).mul hU2t).mul hU''t).mul hU3t
  have hU1u : IsUnit U1 :=
    isUnit_reindexBlocks_fromBlocks_upper hu00u hu00t isUnit_one Matrix.blockTriangular_one
  have hU'u : IsUnit U' :=
    isUnit_reindexBlocks_fromBlocks_upper isUnit_one Matrix.blockTriangular_one
      isUnit_one Matrix.blockTriangular_one
  have hU2u : IsUnit U2 :=
    isUnit_reindexBlocks_fromBlocks_upper hu10u hu10t hu01u hu01t
  have hU''u : IsUnit U'' :=
    isUnit_reindexBlocks_fromBlocks_upper isUnit_one Matrix.blockTriangular_one
      isUnit_one Matrix.blockTriangular_one
  have hU3u : IsUnit U3 :=
    isUnit_reindexBlocks_fromBlocks_upper isUnit_one Matrix.blockTriangular_one hu11u hu11t
  have hUu : IsUnit U := (((hU1u.mul hU'u).mul hU2u).mul hU''u).mul hU3u
  -- Subpermutation property of E
  have hE : IsSubpermutation E :=
    isSubpermutation_reindexBlocks_fromBlocks he00 he01 he10 he11 hrow0 hrow1 hcol0 hcol1
  -- Helper: if M₁, M₂ preserve basis column i (M₁ eᵢ = eᵢ, M₂ eᵢ = eᵢ), so does M₁ * M₂
  have hcol_mul : ∀ {m : ℕ} {M₁ M₂ : Matrix (Fin m) (Fin m) K} {i : Fin m},
      (∀ a, M₁ a i = (1 : Matrix (Fin m) (Fin m) K) a i) →
      (∀ a, M₂ a i = (1 : Matrix (Fin m) (Fin m) K) a i) →
      ∀ a, (M₁ * M₂) a i = (1 : Matrix (Fin m) (Fin m) K) a i := by
    intro m M₁ M₂ i h1 h2 a
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [h2 i, Matrix.one_apply_eq, mul_one, h1 a]
    · intro k _ hki; rw [h2 k, Matrix.one_apply_ne hki, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ i)).elim
  have hrow_mul : ∀ {m : ℕ} {M₁ M₂ : Matrix (Fin m) (Fin m) K} {j : Fin m},
      (∀ b, M₁ j b = (1 : Matrix (Fin m) (Fin m) K) j b) →
      (∀ b, M₂ j b = (1 : Matrix (Fin m) (Fin m) K) j b) →
      ∀ b, (M₁ * M₂) j b = (1 : Matrix (Fin m) (Fin m) K) j b := by
    intro m M₁ M₂ j h1 h2 b
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [h1 j, Matrix.one_apply_eq, one_mul, h2 b]
    · intro k _ hkj; rw [h1 k, Matrix.one_apply_ne hkj.symm, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ j)).elim
  -- Helper: column i of reindexBlocks (fromBlocks A 0 C D) equals column i of 1
  have hblock_col_inl : ∀ {A : Matrix (Fin r₀) (Fin r₀) K} {C : Matrix (Fin r₁) (Fin r₀) K}
      {D : Matrix (Fin r₁) (Fin r₁) K} {i : Fin (r₀ + r₁)} {i₀ : Fin r₀},
      finSumFinEquiv.symm i = Sum.inl i₀ →
      (∀ a, A a i₀ = (1 : Matrix (Fin r₀) (Fin r₀) K) a i₀) →
      (∀ a, C a i₀ = 0) →
      ∀ a, reindexBlocks (Matrix.fromBlocks A 0 C D) a i =
        (1 : Matrix (Fin (r₀ + r₁)) (Fin (r₀ + r₁)) K) a i := by
    intro A C D i i₀ hi hA hC a
    rw [reindexBlocks, Matrix.submatrix_apply, hi]
    cases ha : finSumFinEquiv.symm a with
    | inl a₀ =>
      rw [Matrix.fromBlocks_apply₁₁, hA a₀]
      have hiff : a = i ↔ a₀ = i₀ := by
        rw [← finSumFinEquiv.symm.injective.eq_iff, ha, hi, Sum.inl.injEq]
      simp [Matrix.one_apply, hiff]
    | inr a₁ =>
      rw [Matrix.fromBlocks_apply₂₁, hC a₁]
      have hne : a ≠ i := by
        intro heq; rw [heq, hi] at ha; cases ha
      rw [Matrix.one_apply_ne hne]
  have hblock_col_inr : ∀ {A : Matrix (Fin r₀) (Fin r₀) K} {C : Matrix (Fin r₁) (Fin r₀) K}
      {D : Matrix (Fin r₁) (Fin r₁) K} {i : Fin (r₀ + r₁)} {i₁ : Fin r₁},
      finSumFinEquiv.symm i = Sum.inr i₁ →
      (∀ a, D a i₁ = (1 : Matrix (Fin r₁) (Fin r₁) K) a i₁) →
      ∀ a, reindexBlocks (Matrix.fromBlocks A 0 C D) a i =
        (1 : Matrix (Fin (r₀ + r₁)) (Fin (r₀ + r₁)) K) a i := by
    intro A C D i i₁ hi hD a
    rw [reindexBlocks, Matrix.submatrix_apply, hi]
    cases ha : finSumFinEquiv.symm a with
    | inl a₀ =>
      rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hne : a ≠ i := by
        intro heq; rw [heq, hi] at ha; cases ha
      rw [Matrix.one_apply_ne hne]
    | inr a₁ =>
      rw [Matrix.fromBlocks_apply₂₂, hD a₁]
      have hiff : a = i ↔ a₁ = i₁ := by
        rw [← finSumFinEquiv.symm.injective.eq_iff, ha, hi, Sum.inr.injEq]
      simp [Matrix.one_apply, hiff]
  have hblock_row_inl : ∀ {A : Matrix (Fin c₀) (Fin c₀) K} {B' : Matrix (Fin c₀) (Fin c₁) K}
      {D : Matrix (Fin c₁) (Fin c₁) K} {j : Fin (c₀ + c₁)} {j₀ : Fin c₀},
      finSumFinEquiv.symm j = Sum.inl j₀ →
      (∀ b, A j₀ b = (1 : Matrix (Fin c₀) (Fin c₀) K) j₀ b) →
      (∀ b, B' j₀ b = 0) →
      ∀ b, reindexBlocks (Matrix.fromBlocks A B' 0 D) j b =
        (1 : Matrix (Fin (c₀ + c₁)) (Fin (c₀ + c₁)) K) j b := by
    intro A B' D j j₀ hj hA hB' b
    rw [reindexBlocks, Matrix.submatrix_apply, hj]
    cases hb : finSumFinEquiv.symm b with
    | inl b₀ =>
      rw [Matrix.fromBlocks_apply₁₁, hA b₀]
      have hiff : j = b ↔ j₀ = b₀ := by
        rw [← finSumFinEquiv.symm.injective.eq_iff, hj, hb, Sum.inl.injEq]
      simp [Matrix.one_apply, hiff]
    | inr b₁ =>
      rw [Matrix.fromBlocks_apply₁₂, hB' b₁]
      have hne : j ≠ b := by
        intro heq; rw [heq, hb] at hj; cases hj
      rw [Matrix.one_apply_ne hne]
  have hblock_row_inr : ∀ {A : Matrix (Fin c₀) (Fin c₀) K} {B' : Matrix (Fin c₀) (Fin c₁) K}
      {D : Matrix (Fin c₁) (Fin c₁) K} {j : Fin (c₀ + c₁)} {j₁ : Fin c₁},
      finSumFinEquiv.symm j = Sum.inr j₁ →
      (∀ b, D j₁ b = (1 : Matrix (Fin c₁) (Fin c₁) K) j₁ b) →
      ∀ b, reindexBlocks (Matrix.fromBlocks A B' 0 D) j b =
        (1 : Matrix (Fin (c₀ + c₁)) (Fin (c₀ + c₁)) K) j b := by
    intro A B' D j j₁ hj hD b
    rw [reindexBlocks, Matrix.submatrix_apply, hj]
    cases hb : finSumFinEquiv.symm b with
    | inl b₀ =>
      rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hne : j ≠ b := by
        intro heq; rw [heq, hb] at hj; cases hj
      rw [Matrix.one_apply_ne hne]
    | inr b₁ =>
      rw [Matrix.fromBlocks_apply₂₂, hD b₁]
      have hiff : j = b ↔ j₁ = b₁ := by
        rw [← finSumFinEquiv.symm.injective.eq_iff, hj, hb, Sum.inr.injEq]
      simp [Matrix.one_apply, hiff]
  -- Malaschonok normalization on L for zero rows of E
  have hLnorm : ∀ i, IsZeroRow E i → ∀ a,
      L a i = (1 : Matrix (Fin (r₀ + r₁)) (Fin (r₀ + r₁)) K) a i := by
    intro i hi
    have hi' := (isZeroRow_iff _ _).1 hi
    cases his : finSumFinEquiv.symm i with
    | inl i₀ =>
      have h00z : IsZeroRow e00 i₀ := (isZeroRow_iff _ _).2 fun j₀ ↦ by
        have := hi' (finSumFinEquiv (Sum.inl j₀))
        simpa [E, reindexBlocks_apply, his] using this
      have h01z : IsZeroRow e01 i₀ := (isZeroRow_iff _ _).2 fun j₁ ↦ by
        have := hi' (finSumFinEquiv (Sum.inr j₁))
        simpa [E, reindexBlocks_apply, his] using this
      have hl'z : ∀ a, l' a i₀ = 0 := fun a ↦ by
        simp only [l', Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply]
        have : ∑ k : Fin c₀, b10' a k * e00 i₀ k = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [(isZeroRow_iff _ _).1 h00z k, mul_zero]
        rw [this, neg_zero]
      have hl''z : ∀ a, l'' a i₀ = 0 := fun a ↦ by
        simp only [l'', Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply]
        have : ∑ k : Fin c₁, b11'' a k * e01 i₀ k = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [(isZeroRow_iff _ _).1 h01z k, mul_zero]
        rw [this, neg_zero]
      have h1 := hblock_col_inl his (hl00n i₀ h00z) (C := 0) (D := 1) (fun _ ↦ rfl)
      have h2 := hblock_col_inl his (A := 1) (D := 1) (fun _ ↦ rfl) hl'z
      have h3 := hblock_col_inl his (hl01n i₀ h01z) (C := 0) (D := l10s) (fun _ ↦ rfl)
      have h4 := hblock_col_inl his (A := 1) (D := 1) (fun _ ↦ rfl) hl''z
      have h5 := hblock_col_inl his (A := 1) (C := 0) (D := l11s) (fun _ ↦ rfl) (fun _ ↦ rfl)
      exact hcol_mul (hcol_mul (hcol_mul (hcol_mul h5 h4) h3) h2) h1
    | inr i₁ =>
      have h10z : IsZeroRow e10 i₁ := (isZeroRow_iff _ _).2 fun j₀ ↦ by
        have := hi' (finSumFinEquiv (Sum.inl j₀))
        simpa [E, reindexBlocks_apply, his] using this
      have h11z : IsZeroRow e11 i₁ := (isZeroRow_iff _ _).2 fun j₁ ↦ by
        have := hi' (finSumFinEquiv (Sum.inr j₁))
        simpa [E, reindexBlocks_apply, his] using this
      have h1 := hblock_col_inr his (fun _ ↦ rfl) (A := l00) (C := 0)
      have h2 := hblock_col_inr his (fun _ ↦ rfl) (A := 1) (C := l')
      have h3 := hblock_col_inr his (hl10n i₁ h10z) (A := l01s) (C := 0)
      have h4 := hblock_col_inr his (fun _ ↦ rfl) (A := 1) (C := l'')
      have h5 := hblock_col_inr his (hl11n i₁ h11z) (A := 1) (C := 0)
      exact hcol_mul (hcol_mul (hcol_mul (hcol_mul h5 h4) h3) h2) h1
  -- Malaschonok normalization on U for zero columns of E
  have hUnorm : ∀ j, IsZeroCol E j → ∀ b,
      U j b = (1 : Matrix (Fin (c₀ + c₁)) (Fin (c₀ + c₁)) K) j b := by
    intro j hj
    have hj' := (isZeroCol_iff _ _).1 hj
    cases hjs : finSumFinEquiv.symm j with
    | inl j₀ =>
      have h00z : IsZeroCol e00 j₀ := (isZeroCol_iff _ _).2 fun i₀ ↦ by
        have := hj' (finSumFinEquiv (Sum.inl i₀))
        simpa [E, reindexBlocks_apply, hjs] using this
      have h10z : IsZeroCol e10 j₀ := (isZeroCol_iff _ _).2 fun i₁ ↦ by
        have := hj' (finSumFinEquiv (Sum.inr i₁))
        simpa [E, reindexBlocks_apply, hjs] using this
      have hu'z : ∀ b, u' j₀ b = 0 := fun b ↦ by
        simp only [u', Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply]
        have : ∑ k : Fin r₀, e00 k j₀ * b01' k b = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [(isZeroCol_iff _ _).1 h00z k, zero_mul]
        rw [this, neg_zero]
      have hu''z : ∀ b, u'' j₀ b = 0 := fun b ↦ by
        simp only [u'', Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply]
        have : ∑ k : Fin r₁, e10 k j₀ * b11_mid k b = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [(isZeroCol_iff _ _).1 h10z k, zero_mul]
        rw [this, neg_zero]
      have h1 := hblock_row_inl hjs (hu00n j₀ h00z) (B' := 0) (D := 1) (fun _ ↦ rfl)
      have h2 := hblock_row_inl hjs (A := 1) (D := 1) (fun _ ↦ rfl) hu'z
      have h3 := hblock_row_inl hjs (hu10n j₀ h10z) (B' := 0) (D := u01s) (fun _ ↦ rfl)
      have h4 := hblock_row_inl hjs (A := 1) (D := 1) (fun _ ↦ rfl) hu''z
      have h5 := hblock_row_inl hjs (A := 1) (B' := 0) (D := u11s) (fun _ ↦ rfl) (fun _ ↦ rfl)
      exact hrow_mul (hrow_mul (hrow_mul (hrow_mul h1 h2) h3) h4) h5
    | inr j₁ =>
      have h01z : IsZeroCol e01 j₁ := (isZeroCol_iff _ _).2 fun i₀ ↦ by
        have := hj' (finSumFinEquiv (Sum.inl i₀))
        simpa [E, reindexBlocks_apply, hjs] using this
      have h11z : IsZeroCol e11 j₁ := (isZeroCol_iff _ _).2 fun i₁ ↦ by
        have := hj' (finSumFinEquiv (Sum.inr i₁))
        simpa [E, reindexBlocks_apply, hjs] using this
      have h1 := hblock_row_inr hjs (fun _ ↦ rfl) (A := u00) (B' := 0)
      have h2 := hblock_row_inr hjs (fun _ ↦ rfl) (A := 1) (B' := u')
      have h3 := hblock_row_inr hjs (hu01n j₁ h01z) (A := u10s) (B' := 0)
      have h4 := hblock_row_inr hjs (fun _ ↦ rfl) (A := 1) (B' := u'')
      have h5 := hblock_row_inr hjs (hu11n j₁ h11z) (A := 1) (B' := 0)
      exact hrow_mul (hrow_mul (hrow_mul (hrow_mul h1 h2) h3) h4) h5
  exact ⟨hLu, hLt, hUu, hUt, hE, hEq, hLnorm, hUnorm⟩

/-! ### Existence of Normalized $LEU$ and Classical Bruhat Decomposition -/

private lemma exists_isRectLeftRightLEU_aux :
    ∀ (s r c : ℕ), r + c ≤ s → ∀ (K : Type*) [Field K] (B : Matrix (Fin r) (Fin c) K),
      ∃ L E U, IsRectLeftRightLEU B L E U := by
  intro s
  induction s with
  | zero =>
    intro r c hrc K _ B
    have hr : r = 0 := by omega
    have hc : c = 0 := by omega
    subst hr; subst hc
    exact ⟨1, 0, 1, isUnit_one, Matrix.blockTriangular_one, isUnit_one,
      Matrix.blockTriangular_one, isSubpermutation_zero,
      by ext i; exact Fin.elim0 i, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
  | succ s ih =>
    intro r c hrc K _ B
    by_cases hr0 : r = 0
    · subst hr0
      exact ⟨1, 0, 1, isUnit_one, Matrix.blockTriangular_one, isUnit_one,
        Matrix.blockTriangular_one, isSubpermutation_zero,
        by ext i; exact Fin.elim0 i, fun i ↦ Fin.elim0 i, fun _ _ _ ↦ rfl⟩
    · by_cases hc0 : c = 0
      · subst hc0
        exact ⟨1, 0, 1, isUnit_one, Matrix.blockTriangular_one, isUnit_one,
          Matrix.blockTriangular_one, isSubpermutation_zero,
          by ext _ j; exact Fin.elim0 j, fun _ _ _ ↦ rfl, fun j ↦ Fin.elim0 j⟩
      · by_cases h11 : r = 1 ∧ c = 1
        · rcases h11 with ⟨rfl, rfl⟩
          by_cases h0 : B 0 0 = 0
          · refine ⟨1, 0, 1, isUnit_one, Matrix.blockTriangular_one, isUnit_one,
              Matrix.blockTriangular_one, isSubpermutation_zero, ?_,
              fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
            ext i j; fin_cases i; fin_cases j; simp [h0]
          · let L : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ (B 0 0)⁻¹
            let E : Matrix (Fin 1) (Fin 1) K := 1
            have hLtri : L.IsLowerTriangular := fun i j hij ↦ by
              fin_cases i; fin_cases j; exact (lt_irrefl _ hij).elim
            have hLu : IsUnit L := by
              rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
              exact isUnit_iff_ne_zero.2 (inv_ne_zero h0)
            refine ⟨L, E, 1, hLu, hLtri, isUnit_one, Matrix.blockTriangular_one,
              isSubpermutation_one, ?_, ?_, ?_⟩
            · ext i j; fin_cases i; fin_cases j
              simp [L, E, Matrix.mul_apply, inv_mul_cancel₀ h0]
            · intro i hi; fin_cases i; exfalso; exact one_ne_zero ((isZeroRow_iff _ _).1 hi 0)
            · intro j hj; fin_cases j; exfalso; exact one_ne_zero ((isZeroCol_iff _ _).1 hj 0)
        · -- Recursive split into four strictly smaller blocks
          let r₀ := if 2 ≤ r then r / 2 else r
          let r₁ := r - r₀
          let c₀ := if 2 ≤ c then c / 2 else c
          let c₁ := c - c₀
          have hr_eq : r₀ + r₁ = r := by dsimp only [r₀, r₁]; split_ifs <;> omega
          have hc_eq : c₀ + c₁ = c := by dsimp only [c₀, c₁]; split_ifs <;> omega
          have h00_lt : r₀ + c₀ ≤ s := by dsimp only [r₀, c₀]; split_ifs <;> omega
          have h01_lt : r₀ + c₁ ≤ s := by dsimp only [r₀, c₀, c₁]; split_ifs <;> omega
          have h10_lt : r₁ + c₀ ≤ s := by dsimp only [r₀, r₁, c₀]; split_ifs <;> omega
          have h11_lt : r₁ + c₁ ≤ s := by dsimp only [r₀, r₁, c₀, c₁]; split_ifs <;> omega
          let B' : Matrix (Fin (r₀ + r₁)) (Fin (c₀ + c₁)) K :=
            B.submatrix (Fin.cast hr_eq) (Fin.cast hc_eq)
          let b00 : Matrix (Fin r₀) (Fin c₀) K :=
            (B'.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₁
          let b01 : Matrix (Fin r₀) (Fin c₁) K :=
            (B'.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₁₂
          let b10 : Matrix (Fin r₁) (Fin c₀) K :=
            (B'.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁
          let b11 : Matrix (Fin r₁) (Fin c₁) K :=
            (B'.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂
          have hB'_eq : reindexBlocks (Matrix.fromBlocks b00 b01 b10 b11) = B' := by
            rw [Matrix.fromBlocks_toBlocks]
            ext i j
            simp [reindexBlocks]
          obtain ⟨l00, e00, u00, h00⟩ := ih r₀ c₀ h00_lt K b00
          let b01' := l00 * b01
          let b10' := b10 * u00
          let l' := -(b10' * e00ᵀ)
          let u' := -(e00ᵀ * b01')
          let b01s := b01' + e00 * u'
          let b10s := b10' + l' * e00
          let b11' := l' * e00 * u' + l' * b01' + b10' * u' + b11
          obtain ⟨l01s, e01, u01s, h01⟩ := ih r₀ c₁ h01_lt K b01s
          obtain ⟨l10s, e10, u10s, h10⟩ := ih r₁ c₀ h10_lt K b10s
          let b11'' := l10s * b11' * u01s
          let l'' := -(b11'' * e01ᵀ)
          let b11_mid := b11'' + l'' * e01
          let u'' := -(e10ᵀ * b11_mid)
          let b11s := b11_mid + e10 * u''
          obtain ⟨l11s, e11, u11s, h11⟩ := ih r₁ c₁ h11_lt K b11s
          have hstep := blockRecursiveStep_spec b00 b01 b10 b11 h00 h01 h10 h11
          rw [hB'_eq] at hstep
          have hcast : ∀ {r' c' : ℕ} (hr' : r' = r) (hc' : c' = c),
              (∃ L E U, IsRectLeftRightLEU (B.submatrix (Fin.cast hr') (Fin.cast hc')) L E U) →
              ∃ L E U, IsRectLeftRightLEU B L E U := by
            intro r' c' hr' hc' h
            subst hr'; subst hc'; simpa using h
          exact hcast hr_eq hc_eq ⟨_, _, _, hstep⟩

/-- Every rectangular matrix over a field admits a normalized left-right $LEU$-decomposition
via the block-recursive algorithm of Section 4.1. -/
theorem exists_isRectLeftRightLEU {r c : ℕ} {K : Type*} [Field K]
    (B : Matrix (Fin r) (Fin c) K) :
    ∃ L E U, IsRectLeftRightLEU B L E U :=
  exists_isRectLeftRightLEU_aux (r + c) r c le_rfl K B

/-- Every square matrix over a field admits a normalized left-right $LEU$-decomposition
$L A U = E$ (`main.tex:70, 284`). -/
theorem exists_isLeftRightLEU {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) :
    ∃ L E U, IsLeftRightLEU A L E U := by
  obtain ⟨L, E, U, hLu, hLt, hUu, hUt, hE, hEq, hLn, hUn⟩ := exists_isRectLeftRightLEU A
  have hrank : E.rank = A.rank := by
    rw [← hEq, rank_mul_left_right_triangular hLu hLt hUu hUt]
  refine ⟨L, E, U, (isLeftRightLEU_iff A L E U).2 ⟨hLu, hLt, hUu, hUt, hE, hEq, hrank,
    fun i hi ↦ isZeroRow_of_leftRightLEU hLu hLt hE hEq hi,
    fun j hj ↦ isZeroCol_of_leftRightLEU hUu hUt hE hEq hj,
    hLn, hUn⟩⟩

/-- **Existence of $LEU$-decomposition** (`main.tex:70`): every square $n \times n$ matrix over
a field has a normalized $LEU$-decomposition $A = L E U$ (Malaschonok normalization on the zero
rows and columns of $E$). -/
theorem exists_isLEUDecomposition {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) :
    ∃ L E U, IsLEUDecomposition A L E U := by
  obtain ⟨L, E, U, h⟩ := exists_isLeftRightLEU A
  exact ⟨L⁻¹, E, U⁻¹, (isLeftRightLEU_iff_isLEUDecomposition A L E U).1 h⟩

/-- Every square matrix over a field admits a strengthened left-right $LEU$-decomposition in which
both row `i` and column `i` of `L` coincide with `1` for every zero row `i` of `A`, and both row
`j` and column `j` of `U` coincide with `1` for every zero column `j` of `A`. -/
theorem exists_isStrongLeftRightLEU {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) :
    ∃ L E U, IsStrongLeftRightLEU A L E U := by
  classical
  obtain ⟨L, E, U, hLEU⟩ := exists_isLeftRightLEU A
  rcases (isLeftRightLEU_iff A L E U).1 hLEU with
    ⟨hLu, hLt, hUu, hUt, hE, hEq, hrank, hzr, hzc, hLn, hUn⟩
  let L' : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i c ↦ if IsZeroRow A i then (1 : Matrix (Fin n) (Fin n) K) i c else L i c
  let U' : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun r j ↦ if IsZeroCol A j then (1 : Matrix (Fin n) (Fin n) K) r j else U r j
  have hL't : L'.IsLowerTriangular := by
    intro i j hij
    simp only [L', Matrix.of_apply]
    split_ifs
    · exact Matrix.blockTriangular_one hij
    · exact hLt hij
  have hU't : U'.IsUpperTriangular := by
    intro i j hij
    simp only [U', Matrix.of_apply]
    split_ifs
    · exact Matrix.blockTriangular_one hij
    · exact hUt hij
  have hL'u : IsUnit L' := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hL't.det_ne_zero_iff]
    intro i
    simp only [Matrix.diag_apply, L', Matrix.of_apply]
    split_ifs
    · simp
    · exact hLt.det_ne_zero_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 hLu).ne_zero i
  have hU'u : IsUnit U' := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hU't.det_ne_zero_iff]
    intro i
    simp only [Matrix.diag_apply, U', Matrix.of_apply]
    split_ifs
    · simp
    · exact hUt.det_ne_zero_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 hUu).ne_zero i
  have hLA_zero : ∀ i, IsZeroRow A i → ∀ j, (L * A) i j = 0 := by
    intro i hi j
    have hUdet := (Matrix.isUnit_iff_isUnit_det _).1 hUu
    have hLA : L * A = E * U⁻¹ := by
      calc L * A = (L * A * U) * U⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hUdet, Matrix.mul_one]
        _ = E * U⁻¹ := by rw [hEq]
    rw [hLA, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [(isZeroRow_iff _ _).1 (hzr i hi) k, zero_mul]
  have hL'A : L' * A = L * A := by
    ext i j
    by_cases hi : IsZeroRow A i
    · rw [hLA_zero i hi j, Matrix.mul_apply]
      have hrow : ∑ k : Fin n, L' i k * A k j = A i j := by
        rw [Finset.sum_eq_single i]
        · simp [L', hi]
        · intro k _ hki; simp [L', hi, Matrix.one_apply_ne (Ne.symm hki)]
        · intro hm; exact (hm (Finset.mem_univ i)).elim
      rw [hrow, (isZeroRow_iff _ _).1 hi j]
    · rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [L', hi]
  have hAU_zero : ∀ j, IsZeroCol A j → ∀ i, (A * U) i j = 0 := by
    intro j hj i
    have hLdet := (Matrix.isUnit_iff_isUnit_det _).1 hLu
    have hAU : A * U = L⁻¹ * E := by
      calc A * U = L⁻¹ * (L * A * U) := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hLdet,
                Matrix.one_mul]
        _ = L⁻¹ * E := by rw [hEq]
    rw [hAU, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [(isZeroCol_iff _ _).1 (hzc j hj) k, mul_zero]
  have hAU' : A * U' = A * U := by
    ext i j
    by_cases hj : IsZeroCol A j
    · rw [hAU_zero j hj i, Matrix.mul_apply]
      have hcol : ∑ k : Fin n, A i k * U' k j = A i j := by
        rw [Finset.sum_eq_single j]
        · simp [U', hj]
        · intro k _ hkj; simp [U', hj, Matrix.one_apply_ne hkj]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
      rw [hcol, (isZeroCol_iff _ _).1 hj i]
    · rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [U', hj]
  have hEq' : L' * A * U' = E := by
    calc L' * A * U' = L' * (A * U') := Matrix.mul_assoc _ _ _
      _ = L' * (A * U) := by rw [hAU']
      _ = (L' * A) * U := (Matrix.mul_assoc _ _ _).symm
      _ = L * A * U := by rw [hL'A]
      _ = E := hEq
  have hL'n : ∀ i, IsZeroRow E i → ∀ r, L' r i = (1 : Matrix (Fin n) (Fin n) K) r i := by
    intro i hi r
    simp only [L', Matrix.of_apply]
    split_ifs
    · rfl
    · exact hLn i hi r
  have hU'n : ∀ j, IsZeroCol E j → ∀ c, U' j c = (1 : Matrix (Fin n) (Fin n) K) j c := by
    intro j hj c
    simp only [U', Matrix.of_apply]
    split_ifs
    · rfl
    · exact hUn j hj c
  exact ⟨L', E, U', (isStrongLeftRightLEU_iff A L' E U').2
    ⟨(isLeftRightLEU_iff A L' E U').2
      ⟨hL'u, hL't, hU'u, hU't, hE, hEq', hrank, hzr, hzc, hL'n, hU'n⟩,
     fun i hi c ↦ by simp [L', hi], fun j hj r ↦ by simp [U', hj]⟩⟩

/-- If `A` is nonsingular, its left-right $LEU$-decomposition yields a permutation matrix
$L A U = P_\sigma$ (`main.tex:284`). -/
theorem exists_lau_perm_of_isUnit {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A) :
    ∃ (L U : Matrix (Fin n) (Fin n) K) (σ : Equiv.Perm (Fin n)),
      IsUnit L ∧ L.IsLowerTriangular ∧
      IsUnit U ∧ U.IsUpperTriangular ∧
      L * A * U = σ.permMatrix K := by
  obtain ⟨L, E, U, hLEU⟩ := exists_isLeftRightLEU A
  rcases (isLeftRightLEU_iff A L E U).1 hLEU with
    ⟨hLu, hLt, hUu, hUt, hE, hEq, _, _, _, _, _⟩
  have hEu : IsUnit E := hEq ▸ (hLu.mul hA).mul hUu
  obtain ⟨σ, rfl⟩ := hE.isUnit_iff_exists_permMatrix.1 hEu
  exact ⟨L, U, σ, hLu, hLt, hUu, hUt, hEq⟩

private lemma submatrix_mul_upperTriangular_bottomLeft {n : ℕ} {K : Type*} [Field K]
    {U M V : Matrix (Fin n) (Fin n) K}
    (hU : U.IsUpperTriangular) (hV : V.IsUpperTriangular) (i j : Fin n) :
    (U * M * V).submatrix (fun r : { r : Fin n // i ≤ r } ↦ r.1)
        (fun c : { c : Fin n // c ≤ j } ↦ c.1) =
      U.submatrix (fun r : { r : Fin n // i ≤ r } ↦ r.1)
        (fun r : { r : Fin n // i ≤ r } ↦ r.1) *
      M.submatrix (fun r : { r : Fin n // i ≤ r } ↦ r.1)
        (fun c : { c : Fin n // c ≤ j } ↦ c.1) *
      V.submatrix (fun c : { c : Fin n // c ≤ j } ↦ c.1)
        (fun c : { c : Fin n // c ≤ j } ↦ c.1) := by
  ext r c
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∀ k : Fin n,
      (U * M) r.1 k * V k c.1 = if k ≤ j then (U * M) r.1 k * V k c.1 else 0 := by
    intro k
    split_ifs with hk
    · rfl
    · rw [hV (lt_of_le_of_lt c.2 (lt_of_not_ge hk)), mul_zero]
  rw [Finset.sum_congr rfl fun k _ ↦ h1 k, ← Finset.sum_filter]
  have hsub1 : (∑ k ∈ Finset.univ.filter fun k : Fin n ↦ k ≤ j, (U * M) r.1 k * V k c.1) =
      ∑ k : { k : Fin n // k ≤ j }, (U * M) r.1 k.1 * V k.1 c.1 :=
    Finset.sum_subtype (Finset.univ.filter fun k : Fin n ↦ k ≤ j)
      (p := fun k : Fin n ↦ k ≤ j) (fun _ ↦ by simp) (fun k ↦ (U * M) r.1 k * V k c.1)
  rw [hsub1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  have h2 : ∀ l : Fin n, U r.1 l * M l k.1 = if i ≤ l then U r.1 l * M l k.1 else 0 := by
    intro l
    split_ifs with hl
    · rfl
    · rw [hU (lt_of_lt_of_le (lt_of_not_ge hl) r.2), zero_mul]
  rw [Finset.sum_congr rfl fun l _ ↦ h2 l, ← Finset.sum_filter]
  have hsub2 : (∑ l ∈ Finset.univ.filter fun l : Fin n ↦ i ≤ l, U r.1 l * M l k.1) =
      ∑ l : { l : Fin n // i ≤ l }, U r.1 l.1 * M l.1 k.1 :=
    Finset.sum_subtype (Finset.univ.filter fun l : Fin n ↦ i ≤ l)
      (p := fun l : Fin n ↦ i ≤ l) (fun _ ↦ by simp) (fun l ↦ U r.1 l * M l k.1)
  rw [hsub2]
  rfl

private lemma rank_mul_left_right_upper_submatrix {n : ℕ} {K : Type*} [Field K]
    {U M V : Matrix (Fin n) (Fin n) K}
    (hUu : IsUnit U) (hU : U.IsUpperTriangular)
    (hVu : IsUnit V) (hV : V.IsUpperTriangular) (i j : Fin n) :
    ((U * M * V).submatrix (fun r : { r : Fin n // i ≤ r } ↦ r.1)
      (fun c : { c : Fin n // c ≤ j } ↦ c.1)).rank =
    (M.submatrix (fun r : { r : Fin n // i ≤ r } ↦ r.1)
      (fun c : { c : Fin n // c ≤ j } ↦ c.1)).rank := by
  rw [submatrix_mul_upperTriangular_bottomLeft hU hV i j]
  let U' := U.submatrix (fun r : { r : Fin n // i ≤ r } ↦ r.1)
    (fun r : { r : Fin n // i ≤ r } ↦ r.1)
  let M' := M.submatrix (fun r : { r : Fin n // i ≤ r } ↦ r.1)
    (fun c : { c : Fin n // c ≤ j } ↦ c.1)
  let V' := V.submatrix (fun c : { c : Fin n // c ≤ j } ↦ c.1)
    (fun c : { c : Fin n // c ≤ j } ↦ c.1)
  have hU' : U'.IsUpperTriangular := fun a b hab ↦ hU hab
  have hV' : V'.IsUpperTriangular := fun a b hab ↦ hV hab
  have hUdiag : ∀ a, U'.diag a ≠ 0 := fun a ↦
    hU.det_ne_zero_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 hUu).ne_zero a.1
  have hVdiag : ∀ a, V'.diag a ≠ 0 := fun a ↦
    hV.det_ne_zero_iff.1 ((Matrix.isUnit_iff_isUnit_det _).1 hVu).ne_zero a.1
  change (U' * M' * V').rank = M'.rank
  have h1 : (U' * M' * V').rank = (U' * M').rank := by
    rw [← Matrix.rank_transpose (U' * M' * V'), Matrix.transpose_mul]
    have hV't : V'ᵀ.IsLowerTriangular := fun a b hab ↦ hV' hab
    rw [Matrix.rank_mul_eq_right_of_isLowerTriangular V'ᵀ (U' * M')ᵀ hV't hVdiag,
      Matrix.rank_transpose]
  rw [h1, Matrix.rank_mul_eq_right_of_isUpperTriangular U' M' hU' hUdiag]

/-- Uniqueness of the permutation matrix in the classical Bruhat decomposition $A = U_1 P U_2$
(`main.tex:47`): if $U_1 P_\sigma U_2 = V_1 P_\tau V_2$ with nonsingular upper-triangular
$U_1, U_2, V_1, V_2$, then $\sigma = \tau$. -/
theorem classicalBruhat_perm_unique {n : ℕ} {K : Type*} [Field K]
    {A U₁ U₂ V₁ V₂ : Matrix (Fin n) (Fin n) K} {σ τ : Equiv.Perm (Fin n)}
    (hU₁u : IsUnit U₁) (hU₁t : U₁.IsUpperTriangular)
    (hU₂u : IsUnit U₂) (hU₂t : U₂.IsUpperTriangular)
    (hV₁u : IsUnit V₁) (hV₁t : V₁.IsUpperTriangular)
    (hV₂u : IsUnit V₂) (hV₂t : V₂.IsUpperTriangular)
    (hA₁ : A = U₁ * σ.permMatrix K * U₂) (hA₂ : A = V₁ * τ.permMatrix K * V₂) :
    σ = τ := by
  classical
  have hU₁det := (Matrix.isUnit_iff_isUnit_det _).1 hU₁u
  have hU₂det := (Matrix.isUnit_iff_isUnit_det _).1 hU₂u
  let U := U₁⁻¹ * V₁
  let V := V₂ * U₂⁻¹
  have hUu : IsUnit U := (isUnit_inv hU₁u).mul hV₁u
  have hUt : U.IsUpperTriangular := (isUpperTriangular_inv hU₁u hU₁t).mul hV₁t
  have hVu : IsUnit V := hV₂u.mul (isUnit_inv hU₂u)
  have hVt : V.IsUpperTriangular := hV₂t.mul (isUpperTriangular_inv hU₂u hU₂t)
  have hrel : σ.permMatrix K = U * τ.permMatrix K * V := by
    calc σ.permMatrix K
        = (U₁⁻¹ * U₁) * σ.permMatrix K * (U₂ * U₂⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hU₁det, Matrix.mul_nonsing_inv _ hU₂det,
            Matrix.one_mul, Matrix.mul_one]
      _ = U₁⁻¹ * (U₁ * σ.permMatrix K * U₂) * U₂⁻¹ := by simp [Matrix.mul_assoc]
      _ = U₁⁻¹ * (V₁ * τ.permMatrix K * V₂) * U₂⁻¹ := by rw [← hA₁, hA₂]
      _ = U * τ.permMatrix K * V := by simp [U, V, Matrix.mul_assoc]
  have hcount : ∀ (π : Equiv.Perm (Fin n)) (i j : Fin n),
      ((π.permMatrix K).submatrix (fun r : { r : Fin n // i ≤ r } ↦ r.1)
        (fun c : { c : Fin n // c ≤ j } ↦ c.1)).rank =
      (Finset.univ.filter fun r : Fin n ↦ i ≤ r ∧ π r ≤ j).card := by
    intro π i j
    let S := (π.permMatrix K).submatrix (fun r : { r : Fin n // i ≤ r } ↦ r.1)
      (fun c : { c : Fin n // c ≤ j } ↦ c.1)
    have hS : IsSubpermutation S := by
      have hπ := isSubpermutation_permMatrix (R := K) π
      exact (isSubpermutation_iff S).2 ⟨fun r c ↦ hπ.entry_eq_zero_or_one r.1 c.1,
        fun r c₁ c₂ h₁ h₂ ↦ Subtype.ext (hπ.row_unique h₁ h₂),
        fun r₁ r₂ c h₁ h₂ ↦ Subtype.ext (hπ.col_unique h₁ h₂)⟩
    rw [hS.rank_eq_card_nonzero_rows]
    refine Finset.card_bij (fun r _ ↦ r.1) ?_ ?_ ?_
    · intro r hr
      rcases (Finset.mem_filter.1 hr).2 with ⟨c, hc⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨r.2, ?_⟩
      simp only [S, Matrix.submatrix_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq] at hc
      have hrc : π r.1 = c.1 := by by_contra hne; exact hc (by simp [hne])
      exact hrc ▸ c.2
    · intro r₁ _ r₂ _ h; exact Subtype.ext h
    · intro r hr
      rcases (Finset.mem_filter.1 hr).2 with ⟨hir, hπr⟩
      refine ⟨⟨r, hir⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨π r, hπr⟩, ?_⟩
      simp [S, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  have hrank_eq : ∀ i j : Fin n,
      (Finset.univ.filter fun r : Fin n ↦ i ≤ r ∧ σ r ≤ j).card =
      (Finset.univ.filter fun r : Fin n ↦ i ≤ r ∧ τ r ≤ j).card := by
    intro i j
    rw [← hcount σ i j, ← hcount τ i j, hrel]
    exact rank_mul_left_right_upper_submatrix hUu hUt hVu hVt i j
  have hle_iff : ∀ i j : Fin n, σ i ≤ j ↔ τ i ≤ j := by
    intro i j
    have hcard_split : ∀ (π : Equiv.Perm (Fin n)),
        (Finset.univ.filter fun r : Fin n ↦ i ≤ r ∧ π r ≤ j).card =
        (if π i ≤ j then 1 else 0) +
        (Finset.univ.filter fun r : Fin n ↦ i < r ∧ π r ≤ j).card := by
      intro π
      have hdisj : Disjoint
          (Finset.univ.filter fun r : Fin n ↦ r = i ∧ π r ≤ j)
          (Finset.univ.filter fun r : Fin n ↦ i < r ∧ π r ≤ j) := by
        rw [Finset.disjoint_filter]
        intro r _ h1 h2; exact ne_of_gt h2.1 h1.1
      have hunion :
          (Finset.univ.filter fun r : Fin n ↦ i ≤ r ∧ π r ≤ j) =
          (Finset.univ.filter fun r : Fin n ↦ r = i ∧ π r ≤ j) ∪
          (Finset.univ.filter fun r : Fin n ↦ i < r ∧ π r ≤ j) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hle, hπ⟩
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inl ⟨rfl, hπ⟩
          · exact Or.inr ⟨hlt, hπ⟩
        · rintro (⟨rfl, hπ⟩ | ⟨hlt, hπ⟩)
          · exact ⟨le_rfl, hπ⟩
          · exact ⟨hlt.le, hπ⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      congr 1
      by_cases hπ : π i ≤ j
      · simp only [hπ, ↓reduceIte]
        have hsing : (Finset.univ.filter fun r : Fin n ↦ r = i ∧ π r ≤ j) = {i} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hπ⟩⟩
        rw [hsing, Finset.card_singleton]
      · simp only [hπ, ↓reduceIte]
        have hemp : (Finset.univ.filter fun r : Fin n ↦ r = i ∧ π r ≤ j) = ∅ := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro hr; subst hr; exact hπ
        rw [hemp, Finset.card_empty]
    have hgt_eq :
        (Finset.univ.filter fun r : Fin n ↦ i < r ∧ σ r ≤ j).card =
        (Finset.univ.filter fun r : Fin n ↦ i < r ∧ τ r ≤ j).card := by
      by_cases hhi : i.val + 1 < n
      · let i' : Fin n := ⟨i.val + 1, hhi⟩
        have hlt_iff : ∀ r : Fin n, i < r ↔ i' ≤ r := fun r ↦ by
          change i.val < r.val ↔ i.val + 1 ≤ r.val; omega
        simp_rw [hlt_iff]
        exact hrank_eq i' j
      · have hno : ∀ r : Fin n, ¬ (i < r) := fun r h ↦ by
          have : r.val < n := r.isLt; have : i.val < r.val := h; omega
        simp [hno]
    have h1 := hrank_eq i j
    rw [hcard_split σ, hcard_split τ, hgt_eq] at h1
    have hite : (if σ i ≤ j then (1 : ℕ) else 0) = if τ i ≤ j then 1 else 0 := by omega
    by_cases hσ : σ i ≤ j <;> by_cases hτ : τ i ≤ j <;> simp [hσ, hτ] at hite ⊢
  ext i
  exact le_antisymm ((hle_iff i (τ i)).2 le_rfl) ((hle_iff i (σ i)).1 le_rfl)

/-- Existence and uniqueness of the classical Bruhat decomposition $A = U_1 P_\sigma U_2$ for
every nonsingular square matrix over a field (`main.tex:47, 50-54`). -/
theorem existsUnique_classicalBruhat_perm {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A) :
    ∃! σ : Equiv.Perm (Fin n),
      ∃ U₁ U₂ : Matrix (Fin n) (Fin n) K,
        IsClassicalBruhat A U₁ (σ.permMatrix K) U₂ := by
  have hJA : IsUnit (antiDiagMatrix n K * A) := (isUnit_antiDiagMatrix n K).mul hA
  obtain ⟨L, U, τ, hLu, hLt, hUu, hUt, hEq⟩ := exists_lau_perm_of_isUnit _ hJA
  have hcb := classicalBruhat_of_lau hLu hLt hUu hUt hEq
  refine ⟨τ * Fin.revPerm, ⟨_, _, hcb⟩, ?_⟩
  rintro σ ⟨U₁, U₂, hcb₁⟩
  rcases (isClassicalBruhat_iff _ _ _ _).1 hcb₁ with ⟨hU₁u, hU₁t, hU₂u, hU₂t, _, hA₁⟩
  rcases (isClassicalBruhat_iff _ _ _ _).1 hcb with ⟨hV₁u, hV₁t, hV₂u, hV₂t, _, hA₂⟩
  exact classicalBruhat_perm_unique hU₁u hU₁t hU₂u hU₂t hV₁u hV₁t hV₂u hV₂t hA₁ hA₂

/-! ### Case 1 Counterexamples for Section 4.1 Literal Formulas (`main.tex:224, 241, 256, 282`) -/

/-- Counterexample to the literal Step 2 formula $u' = -b'_{01} e_{00}^\top$ (`main.tex:224`):
for $e_{00} = \bigl(\begin{smallmatrix}0 & 1\\ 0 & 0\end{smallmatrix}\bigr)$ and
$b'_{01} = \bigl(\begin{smallmatrix}1 & 0\\ 0 & 0\end{smallmatrix}\bigr)$, the literal formula
leaves entry $(0, 0)$ of $e_{00} u' + b'_{01}$ equal to $1 \neq 0$, failing to eliminate row $0$
(whereas the repaired formula $u' = -e_{00}^\top b'_{01}$ eliminates it completely). -/
theorem counterexample_step2_literal_uPrime (K : Type*) [Field K] :
    let e00 : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let b01' : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let uLit := -(b01' * e00ᵀ)
    let uRep := -(e00ᵀ * b01')
    IsSubpermutation e00 ∧
    (e00 * uLit + b01') 0 0 = 1 ∧
    (e00 * uRep + b01') = 0 := by
  intro e00 b01' uLit uRep
  refine ⟨?_, ?_, ?_⟩
  · rw [isSubpermutation_iff]
    refine ⟨fun i j ↦ ?_, fun i j₁ j₂ h₁ h₂ ↦ ?_, fun i₁ i₂ j h₁ h₂ ↦ ?_⟩
    · simp only [e00, Matrix.of_apply]; split_ifs <;> simp
    · fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [e00] at h₁ h₂ ⊢
    · fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j <;> simp [e00] at h₁ h₂ ⊢
  · simp [uLit, e00, b01', Matrix.mul_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [uRep, e00, b01', Matrix.mul_apply]

/-- Counterexample to the literal Step 3 matrix $U_2 = \mathrm{diag}(u^*_{01}, u^*_{10})$
(`main.tex:241`): when $b^*_{01} = (2)$, $b^*_{10} = (1)$, $u^*_{01} = (2^{-1})$, $u^*_{10} = (1)$
over $\mathbb{Q}$, the literal $(0, 1)$ block of $L_2 B_2 U_2$ is $2 \neq 1 = e^*_{01}$
(whereas $U_2 = \mathrm{diag}(u^*_{10}, u^*_{01})$ gives $1 = e^*_{01}$). -/
theorem counterexample_step3_literal_U2 :
    let B2 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ :=
      Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ 2) (Matrix.of fun _ _ ↦ 1) 0
    let L2 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ := Matrix.fromBlocks 1 0 0 1
    let U2Lit : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ :=
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ (2 : ℚ)⁻¹) 0 0 1
    let U2Rep : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ :=
      Matrix.fromBlocks 1 0 0 (Matrix.of fun _ _ ↦ (2 : ℚ)⁻¹)
    (L2 * B2 * U2Lit).toBlocks₁₂ 0 0 = 2 ∧
    (L2 * B2 * U2Rep).toBlocks₁₂ 0 0 = 1 := by
  intro B2 L2 U2Lit U2Rep
  constructor <;>
    simp [B2, L2, U2Lit, U2Rep, Matrix.fromBlocks_multiply, Matrix.mul_apply]

/-- Counterexample to the literal Step 4 simultaneous elimination $l'' = -b''_{11} e_{01}^\top$,
$u'' = -e_{10}^\top b''_{11}$ (`main.tex:256`, even after fixing the multiplication order in $u''$):
on $B_3 = \bigl(\begin{smallmatrix}0 & 1\\ 1 & 1\end{smallmatrix}\bigr)$, simultaneous subtraction
double-subtracts the intersection and produces bottom-right entry $-1 \neq 0$ (whereas the
sequential update $u'' = -e_{10}^\top (b''_{11} + l'' e_{01})$ produces $0$). -/
theorem counterexample_step4_literal_simultaneous (K : Type*) [Field K] :
    let B3 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K := Matrix.fromBlocks 0 1 1 1
    let L'' : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K := Matrix.fromBlocks 1 0 (-1) 1
    let U''Sim : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K := Matrix.fromBlocks 1 (-1) 0 1
    let U''Seq : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K := Matrix.fromBlocks 1 0 0 1
    (L'' * B3 * U''Sim).toBlocks₂₂ 0 0 = -1 ∧
    (L'' * B3 * U''Seq).toBlocks₂₂ 0 0 = 0 := by
  intro B3 L'' U''Sim U''Seq
  constructor <;>
    simp [B3, L'', U''Sim, U''Seq, Matrix.fromBlocks_multiply]

/-- Counterexample to the reversed factor order $L_1 L' B U' U_1$ written in the Section 4.1
Summary (`main.tex:282`): when $L_1 = \mathrm{diag}(2, 1)$ and
$L' = \bigl(\begin{smallmatrix}1 & 0\\ -1 & 1\end{smallmatrix}\bigr)$ are applied sequentially as
$L' (L_1 B)$, reversing them to $L_1 L' B$ yields $(1, 0)$ entry $-1 \neq 0$ on
$B = \bigl(\begin{smallmatrix}2^{-1} & 0\\ 1 & 0\end{smallmatrix}\bigr)$. -/
theorem counterexample_summary_literal_order :
    let B : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (2 : ℚ)⁻¹ else if i = 1 ∧ j = 0 then 1 else 0
    let L1 : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
    let L' : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then -1 else 0
    (L' * L1 * B) 1 0 = 0 ∧ (L1 * L' * B) 1 0 ≠ 0 := by
  intro B L1 L'
  constructor
  · simp [B, L1, L', Matrix.mul_apply, Fin.sum_univ_two]
  · simp [B, L1, L', Matrix.mul_apply, Fin.sum_univ_two]
    norm_num

/-- Non-degenerate $4 \times 4$ witness over `ℚ` verifying `exists_isLEUDecomposition` on a
rank-deficient matrix and `existsUnique_classicalBruhat_perm` on a nonsingular non-triangular
matrix (`Fin 4` with non-identity Bruhat permutation). -/
theorem witness_blockRecursive_nondegenerate :
    let A : Matrix (Fin 4) (Fin 4) ℚ :=
      Matrix.of fun i j ↦ if i.val + j.val = 3 ∨ (i = 0 ∧ j = 0) then 1 else 0
    let S : Matrix (Fin 4) (Fin 4) ℚ :=
      Matrix.of fun i j ↦ if i.val < 2 ∧ j.val < 2 then 1 else if i = 2 ∧ j = 3 then 1 else 0
    IsUnit A ∧
    (∃! σ : Equiv.Perm (Fin 4), ∃ U₁ U₂, IsClassicalBruhat A U₁ (σ.permMatrix ℚ) U₂) ∧
    (∃ L E U, IsLEUDecomposition S L E U ∧ E ≠ 0) := by
  intro A S
  let B : Matrix (Fin 4) (Fin 4) ℚ :=
    Matrix.of fun i j ↦
      if i = 3 ∧ j = 3 then -1 else if i.val + j.val = 3 then 1 else 0
  have hAB : A * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_four]
  have hBA : B * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_four]
  have hA_unit : IsUnit A := isUnit_iff_exists.2 ⟨B, hAB, hBA⟩
  refine ⟨hA_unit, existsUnique_classicalBruhat_perm A hA_unit, ?_⟩
  obtain ⟨L, E, U, hLEU⟩ := exists_isLEUDecomposition S
  refine ⟨L, E, U, hLEU, ?_⟩
  intro hE0
  rcases (isLEUDecomposition_iff S L E U).1 hLEU with ⟨_, _, _, _, _, hEq, _, _, _⟩
  rw [hE0, Matrix.mul_zero, Matrix.zero_mul] at hEq
  have h00 : S 0 0 = 0 := by rw [hEq]; rfl
  norm_num [S] at h00

end Papers.arxiv_2608_07724
