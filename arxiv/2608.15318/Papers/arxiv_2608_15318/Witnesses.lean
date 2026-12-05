module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjit Singh Mehat, "A proper Euler magic
   matrix of order 6", arXiv:2608.15318 (v1), https://arxiv.org/abs/2608.15318. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15318.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Explicit Proper Euler Magic Matrices of Order 6

Formalizes the two explicit `6 × 6` proper Euler magic matrices from Sections 1 and 2 of
Sanjit Singh Mehat, *A proper Euler magic matrix of order 6* (`arXiv:2608.15318v1`):

## Main declarations

- `witnessM`: the explicit `6 × 6` integer matrix with constant `γ = 18500`.
- `witnessM_isEulerMagic`, `witnessM_isProper`, `witnessM_isPrimitive`, `witnessM_det`:
  verification that `witnessM` is a primitive proper Euler magic matrix with `γ = 18500` and
  `det witnessM = -6331625000000`.
- `exists_proper_eulerMagic_six`: existence of a proper Euler magic matrix of order `6`.
- `witnessM'`: the second explicit `6 × 6` integer matrix with constant `γ = 43290`.
- `witnessM'_isEulerMagic`, `witnessM'_isProper`, `witnessM'_isPrimitive`, `witnessM'_det`:
  verification that `witnessM'` is a primitive proper Euler magic matrix with `γ = 43290` and
  `det witnessM' = 81126503289000`.
- `witnessM_absMultiset_ne_witnessM'`, `witnessM'_not_smul_witnessM`,
  `witnessM'_not_signed_perm_witnessM`: proof that `witnessM` and `witnessM'` are independent
  (not related by scaling, signing, or row/column permutation).

## Source correspondence

- `order6_euler_magic.tex`: Theorem (`thm:main`), Remark (primitivity and determinant of `M`),
  Proposition (`prop:second`), and Section (`sec:verif`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15318

open Matrix

private lemma det_of_upperTriangular :
    ∀ {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ),
      (∀ i j : Fin n, j < i → U i j = 0) → U.det = ∏ i : Fin n, U i i
  | 0, _, _ => by simp
  | n + 1, U, hU => by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hrest : ∀ i : Fin n, U i.succ 0 = 0 := fun i ↦ hU i.succ 0 (Fin.succ_pos i)
    simp only [hrest, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero,
      pow_zero, one_mul, Fin.prod_univ_succ, Fin.succAbove_zero]
    congr 1
    exact det_of_upperTriangular (U.submatrix Fin.succ Fin.succ) fun i j hij ↦
      hU i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)

private lemma det_of_lowerTriangular {n : ℕ} (L : Matrix (Fin n) (Fin n) ℤ)
    (hL : ∀ i j : Fin n, i < j → L i j = 0) :
    L.det = ∏ i : Fin n, L i i := by
  rw [← Matrix.det_transpose]
  exact det_of_upperTriangular Lᵀ fun i j hij ↦ hL j i hij

private lemma det_eq_of_smul_eq_lu {n : ℕ} (c : ℤ)
    (A L U : Matrix (Fin n) (Fin n) ℤ)
    (hL : ∀ i j : Fin n, i < j → L i j = 0)
    (hU : ∀ i j : Fin n, j < i → U i j = 0)
    (hLU : c • A = L * U) :
    c ^ n * A.det = (∏ i : Fin n, L i i) * (∏ i : Fin n, U i i) := by
  have hdet := congrArg Matrix.det hLU
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul,
    det_of_lowerTriangular L hL, det_of_upperTriangular U hU] at hdet
  exact hdet

/-- The explicit `6 × 6` integer matrix `M` with constant `γ = 18500` from Theorem 1.2. -/
def witnessM : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -55 | 0, 1 => -52 | 0, 2 => -89 | 0, 3 => -53 | 0, 4 => -21 | 0, 5 =>  40
    | 1, 0 => -30 | 1, 1 => -83 | 1, 2 =>  49 | 1, 3 =>  -2 | 1, 4 =>  91 | 1, 5 =>   5
    | 2, 0 =>  69 | 2, 1 => -71 | 2, 2 => -42 | 2, 3 =>  81 | 2, 4 => -18 | 2, 5 =>   7
    | 3, 0 =>  90 | 3, 1 =>   9 | 3, 2 => -37 | 3, 3 => -74 | 3, 4 =>  57 | 3, 5 => -15
    | 4, 0 => -33 | 4, 1 =>  -8 | 4, 2 => -41 | 4, 3 =>  13 | 4, 4 =>  11 | 4, 5 => -124
    | 5, 0 =>  25 | 5, 1 => -61 | 5, 2 =>  58 | 5, 3 => -59 | 5, 4 => -78 | 5, 5 => -35

/-- Entrywise evaluation of `witnessM`. -/
@[simp]
theorem witnessM_apply (i j : Fin 6) :
    witnessM i j = match i, j with
      | 0, 0 => -55 | 0, 1 => -52 | 0, 2 => -89 | 0, 3 => -53 | 0, 4 => -21 | 0, 5 =>  40
      | 1, 0 => -30 | 1, 1 => -83 | 1, 2 =>  49 | 1, 3 =>  -2 | 1, 4 =>  91 | 1, 5 =>   5
      | 2, 0 =>  69 | 2, 1 => -71 | 2, 2 => -42 | 2, 3 =>  81 | 2, 4 => -18 | 2, 5 =>   7
      | 3, 0 =>  90 | 3, 1 =>   9 | 3, 2 => -37 | 3, 3 => -74 | 3, 4 =>  57 | 3, 5 => -15
      | 4, 0 => -33 | 4, 1 =>  -8 | 4, 2 => -41 | 4, 3 =>  13 | 4, 4 =>  11 | 4, 5 => -124
      | 5, 0 =>  25 | 5, 1 => -61 | 5, 2 =>  58 | 5, 3 => -59 | 5, 4 => -78 | 5, 5 => -35 := by
  unfold witnessM
  rfl

/-- `witnessM` is an Euler magic matrix of order `6` with constant `γ = 18500`. -/
theorem witnessM_isEulerMagic : IsEulerMagic witnessM 18500 where
  order_pos := by decide
  constant_ne_zero := by decide
  mul_transpose := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  diag_sq_sum := by decide
  antiDiag_sq_sum := by decide

/-- `witnessM` is proper: its `36` squared entries are pairwise distinct. -/
theorem witnessM_isProper : IsProper witnessM := by
  rw [isProper_def]
  have hcard : (Finset.univ.image fun p : Fin 6 × Fin 6 ↦ (witnessM p.1 p.2) ^ 2).card =
      (Finset.univ : Finset (Fin 6 × Fin 6)).card := by
    decide
  simpa using (Finset.card_image_iff (s := (Finset.univ : Finset (Fin 6 × Fin 6)))).mp hcard

/-- `witnessM` is primitive: the greatest common divisor of its entries is `1`. -/
theorem witnessM_isPrimitive : IsPrimitive witnessM := by
  apply isPrimitive_of_dvd_all
  intro d hd
  have h00 : (d : ℤ) ∣ -55 := hd 0 0
  have h01 : (d : ℤ) ∣ -52 := hd 0 1
  have h1 : (d : ℤ) ∣ (-55) * 17 + (-52) * (-18) :=
    dvd_add (dvd_mul_of_dvd_left h00 17) (dvd_mul_of_dvd_left h01 (-18))
  norm_num at h1
  exact Int.ofNat_dvd.mp h1

private def witnessML : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 =>  55 | 0, 1 =>     0 | 0, 2 =>      0 | 0, 3 =>     0 | 0, 4 =>    0 | 0, 5 => 0
    | 1, 0 =>  30 | 1, 1 =>  3005 | 1, 2 =>      0 | 1, 3 =>     0 | 1, 4 =>    0 | 1, 5 => 0
    | 2, 0 => -69 | 2, 1 =>  7493 | 2, 2 => 119264 | 2, 3 =>     0 | 2, 4 =>    0 | 2, 5 => 0
    | 3, 0 => -90 | 3, 1 =>  4185 | 3, 2 =>  95705 | 3, 3 => 10057 | 3, 4 =>    0 | 3, 5 => 0
    | 4, 0 =>  33 | 4, 1 => -1276 | 4, 2 => -16173 | 4, 3 => -3165 | 4, 4 =>   35 | 4, 5 => 0
    | 5, 0 => -25 | 5, 1 =>  4655 | 5, 2 =>  40135 | 5, 3 =>  6903 | 5, 4 => -124 | 5, 5 => 1

private def witnessMU : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -138765986368240 | 0, 1 => -131196932566336 | 0, 2 => -224548596123152
    | 0, 3 => -133719950500304 | 0, 4 => -52983376613328  | 0, 5 => 100920717358720
    | 1, 0 => 0 | 1, 1 => -2523017933968 | 1, 2 => 4504489589264
    | 1, 3 => 1242617817728 | 1, 4 => 4731183380336 | 1, 5 => -776636136080
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => -461783648480
    | 2, 3 => -61188346835 | 2, 4 => -348842884775 | 2, 5 => 115325881825
    | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0
    | 3, 3 => -2152511024125 | 3, 4 => 1663235872375 | 3, 5 => -78121360625
    | 4, 0 => 0 | 4, 1 => 0 | 4, 2 => 0
    | 4, 3 => 0 | 4, 4 => 255262080920000 | 4, 5 => -568869780336000
    | 5, 0 => 0 | 5, 1 => 0 | 5, 2 => 0
    | 5, 3 => 0 | 5, 4 => 0 | 5, 5 => -73347735651784000

/-- The determinant of `witnessM` equals `-6331625000000`. -/
theorem witnessM_det : witnessM.det = -6331625000000 := by
  have h := det_eq_of_smul_eq_lu 138765986368240
    witnessM witnessML witnessMU
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> decide)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> decide)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)
  norm_num [Fin.prod_univ_succ, witnessML, witnessMU] at h
  linarith

/-- Existence of a proper Euler magic matrix of order `6` (Theorem 1.2). -/
theorem exists_proper_eulerMagic_six :
    ∃ (M : Matrix (Fin 6) (Fin 6) ℤ) (γ : ℤ), IsEulerMagic M γ ∧ IsProper M :=
  ⟨witnessM, 18500, witnessM_isEulerMagic, witnessM_isProper⟩

/-- The second explicit `6 × 6` integer matrix `M'` with constant `γ = 43290` from Proposition
2.1. -/
def witnessM' : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -68 | 0, 1 => -58 | 0, 2 =>   23 | 0, 3 => -175 | 0, 4 => -52 | 0, 5 =>  -38
    | 1, 0 => -75 | 1, 1 => 150 | 1, 2 =>   36 | 1, 3 =>    6 | 1, 4 =>  12 | 1, 5 => -117
    | 2, 0 =>  93 | 2, 1 => 100 | 2, 2 =>   18 | 2, 3 => -108 | 2, 4 =>  82 | 2, 5 =>   77
    | 3, 0 => -10 | 3, 1 => -84 | 3, 2 =>   79 | 3, 3 =>    7 | 3, 4 => 162 | 3, 5 =>  -60
    | 4, 0 =>  24 | 4, 1 =>  -9 | 4, 2 => -180 | 4, 3 =>  -30 | 4, 4 =>  57 | 4, 5 =>  -78
    | 5, 0 => 154 | 5, 1 => -17 | 5, 2 =>   50 | 5, 3 =>   -4 | 5, 4 => -65 | 5, 5 => -112

/-- Entrywise evaluation of `witnessM'`. -/
@[simp]
theorem witnessM'_apply (i j : Fin 6) :
    witnessM' i j = match i, j with
      | 0, 0 => -68 | 0, 1 => -58 | 0, 2 =>   23 | 0, 3 => -175 | 0, 4 => -52 | 0, 5 =>  -38
      | 1, 0 => -75 | 1, 1 => 150 | 1, 2 =>   36 | 1, 3 =>    6 | 1, 4 =>  12 | 1, 5 => -117
      | 2, 0 =>  93 | 2, 1 => 100 | 2, 2 =>   18 | 2, 3 => -108 | 2, 4 =>  82 | 2, 5 =>   77
      | 3, 0 => -10 | 3, 1 => -84 | 3, 2 =>   79 | 3, 3 =>    7 | 3, 4 => 162 | 3, 5 =>  -60
      | 4, 0 =>  24 | 4, 1 =>  -9 | 4, 2 => -180 | 4, 3 =>  -30 | 4, 4 =>  57 | 4, 5 =>  -78
      | 5, 0 => 154 | 5, 1 => -17 | 5, 2 =>   50 | 5, 3 =>   -4 | 5, 4 => -65 | 5, 5 => -112 := by
  unfold witnessM'
  rfl

/-- `witnessM'` is an Euler magic matrix of order `6` with constant `γ = 43290`. -/
theorem witnessM'_isEulerMagic : IsEulerMagic witnessM' 43290 where
  order_pos := by decide
  constant_ne_zero := by decide
  mul_transpose := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  diag_sq_sum := by decide
  antiDiag_sq_sum := by decide

/-- `witnessM'` is proper: its `36` squared entries are pairwise distinct. -/
theorem witnessM'_isProper : IsProper witnessM' := by
  rw [isProper_def]
  have hcard : (Finset.univ.image fun p : Fin 6 × Fin 6 ↦ (witnessM' p.1 p.2) ^ 2).card =
      (Finset.univ : Finset (Fin 6 × Fin 6)).card := by
    decide
  simpa using (Finset.card_image_iff (s := (Finset.univ : Finset (Fin 6 × Fin 6)))).mp hcard

/-- `witnessM'` is primitive: the greatest common divisor of its entries is `1`. -/
theorem witnessM'_isPrimitive : IsPrimitive witnessM' := by
  apply isPrimitive_of_dvd_all
  intro d hd
  have h02 : (d : ℤ) ∣ 23 := hd 0 2
  have h04 : (d : ℤ) ∣ -52 := hd 0 4
  have h1 : (d : ℤ) ∣ 23 * (-9) + (-52) * (-4) :=
    dvd_add (dvd_mul_of_dvd_left h02 (-9)) (dvd_mul_of_dvd_left h04 (-4))
  norm_num at h1
  exact Int.ofNat_dvd.mp h1

private def witnessM'L : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 =>   68 | 0, 1 =>     0 | 0, 2 =>      0 | 0, 3 =>     0 | 0, 4 =>   0 | 0, 5 => 0
    | 1, 0 =>   75 | 1, 1 =>  7275 | 1, 2 =>      0 | 1, 3 =>     0 | 1, 4 =>   0 | 1, 5 => 0
    | 2, 0 =>  -93 | 2, 1 =>   703 | 2, 2 => 234878 | 2, 3 =>     0 | 2, 4 =>   0 | 2, 5 => 0
    | 3, 0 =>   10 | 3, 1 => -2566 | 3, 2 => 384934 | 3, 3 =>  1909 | 3, 4 =>   0 | 3, 5 => 0
    | 4, 0 =>  -24 | 4, 1 => -1002 | 4, 2 => -826527 | 4, 3 => -3674 | 4, 4 =>  56 | 4, 5 => 0
    | 5, 0 => -154 | 5, 1 => -5044 | 5, 2 => 530881 | 5, 3 =>  1536 | 5, 4 => -39 | 5, 5 => 1

private def witnessM'U : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -73938208619800 | 0, 1 => -63064942646300 | 0, 2 => 25008511739050
    | 0, 3 => -190282154536250 | 0, 4 => -56540983062200 | 0, 5 => -41318410699300
    | 1, 0 => 0 | 1, 1 => 2174653194700 | 1, 2 => 108060086582
    | 1, 3 => 2022651662122 | 1, 4 => 704856664344 | 1, 5 => -763146337604
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 15244991468
    | 2, 3 => -115393910972 | 2, 4 => 1316034056 | 2, 5 => 10163241104
    | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 0
    | 3, 3 => 27254873178000 | 3, 4 => 7252737336000 | 3, 5 => -5182566246000
    | 4, 0 => 0 | 4, 1 => 0 | 4, 2 => 0
    | 4, 3 => 0 | 4, 4 => 558893845146000 | 4, 5 => -324358035129375
    | 5, 0 => 0 | 5, 1 => 0 | 5, 2 => 0
    | 5, 3 => 0 | 5, 4 => 0 | 5, 5 => -28578437956706625

/-- The determinant of `witnessM'` equals `81126503289000`. -/
theorem witnessM'_det : witnessM'.det = 81126503289000 := by
  have h := det_eq_of_smul_eq_lu 73938208619800
    witnessM' witnessM'L witnessM'U
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> decide)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> decide)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)
  norm_num [Fin.prod_univ_succ, witnessM'L, witnessM'U] at h
  linarith

/-- `witnessM` and `witnessM'` have distinct multisets of entrywise absolute values (`2` occurs
in `witnessM` at `(1, 3)` but not in `witnessM'`). -/
theorem witnessM_absMultiset_ne_witnessM' :
    absMultiset witnessM ≠ absMultiset witnessM' := by
  intro heq
  have hmem : 2 ∈ absMultiset witnessM := by
    rw [absMultiset_def, Multiset.mem_map]
    exact ⟨((1 : Fin 6), (3 : Fin 6)), Finset.mem_univ ((1 : Fin 6), (3 : Fin 6)), by decide⟩
  rw [heq, absMultiset_def, Multiset.mem_map] at hmem
  rcases hmem with ⟨p, _, hp⟩
  fin_cases p <;> simp at hp

/-- `witnessM'` is not an integer scalar multiple of `witnessM`. -/
theorem witnessM'_not_smul_witnessM : ¬ ∃ c : ℤ, witnessM' = c • witnessM := by
  rintro ⟨c, hc⟩
  have h00 := congrFun (congrFun hc 0) 0
  simp only [Matrix.smul_apply, smul_eq_mul, witnessM'_apply, witnessM_apply] at h00
  omega

/-- Neither `witnessM` nor `witnessM'` is a signed and row/column-permuted copy of the other. -/
theorem witnessM'_not_signed_perm_witnessM :
    ¬ ∃ (σ τ : Equiv.Perm (Fin 6)) (ε : Fin 6 → Fin 6 → ℤ),
      (∀ i j, ε i j = 1 ∨ ε i j = -1) ∧ ∀ i j, witnessM' i j = ε i j * witnessM (σ i) (τ j) := by
  rintro ⟨σ, τ, ε, hε, hM'⟩
  exact witnessM_absMultiset_ne_witnessM'
    (absMultiset_signed_submatrix witnessM witnessM' σ τ ε hε hM').symm

/-- Both `1` and `Fin.revPerm` are good permutations for `witnessM` (Section 4). -/
theorem witnessM_goodPerms :
    IsGoodPerm witnessM 18500 1 ∧ IsGoodPerm witnessM 18500 Fin.revPerm := by
  rw [isGoodPerm_def, isGoodPerm_def]
  exact ⟨witnessM_isEulerMagic.diag_sq_sum, witnessM_isEulerMagic.antiDiag_sq_sum⟩

/-- Both `1` and `Fin.revPerm` are good permutations for `witnessM'` (Section 4). -/
theorem witnessM'_goodPerms :
    IsGoodPerm witnessM' 43290 1 ∧ IsGoodPerm witnessM' 43290 Fin.revPerm := by
  rw [isGoodPerm_def, isGoodPerm_def]
  exact ⟨witnessM'_isEulerMagic.diag_sq_sum, witnessM'_isEulerMagic.antiDiag_sq_sum⟩

end Papers.arxiv_2608_15318
