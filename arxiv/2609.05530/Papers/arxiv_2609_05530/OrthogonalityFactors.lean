module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjit Singh Mehat, "Tensor constructions
   for Euler magic matrices and proper examples of orders 9, 27, 81 and 243", arXiv:2609.05530
   (v1), https://arxiv.org/abs/2609.05530. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05530.Basic

import Mathlib.Algebra.Order.Star.Rat
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orthogonality Factors, Quaternion Parametrization, and Tensor Composition

Formalization of Section 2 and Sections 3.2, 3.6–3.7 of S. S. Mehat, *Tensor constructions for
Euler magic matrices and proper examples of orders 9, 27, 81 and 243* (`arXiv:2609.05530v1`).

## Main declarations

- `Papers.«arxiv-2609.05530».IsOrthogonalityFactor.transpose_mul_self`,
  `Papers.«arxiv-2609.05530».IsOrthogonalityFactor.isSemiMagic_entrySquareArray`: semi-magic
  property of entry-square arrays (Lemma 2.2).
- `Papers.«arxiv-2609.05530».quaternionRotation`,
  `Papers.«arxiv-2609.05530».isOrthogonalityFactor_quaternionRotation`,
  `Papers.«arxiv-2609.05530».IsOrthogonalityFactor.isSquare_const_of_three`: quaternion
  parametrization and squareness of $3 \times 3$ constants (Lemma 2.4).
- `Papers.«arxiv-2609.05530».IsOrthogonalityFactor.reindexedTensorProd`: orthogonality of
  $M_L(A_1, \dots, A_k)$ for any $L \in GL_k(\mathbb{F}_p)$ (Lemma 3.2).
- `Papers.«arxiv-2609.05530».reindexedTensorProd_directSumGL`,
  `Papers.«arxiv-2609.05530».satisfiesSupportCriterion_directSumGL_iff`: direct sums of
  reindexings (Lemma 3.12).
- `Papers.«arxiv-2609.05530».IsEulerMagic.lexKronecker`: preservation of the Euler magic
  property under the lexicographic Kronecker product (Lemma 3.13).

## Source correspondence

- `lem:semimagic` (Section 2): `IsOrthogonalityFactor.isSemiMagic_entrySquareArray`.
- `lem:quaternion` (Section 2): `quaternionRotation`,
  `isOrthogonalityFactor_quaternionRotation`,
  `IsOrthogonalityFactor.isSquare_const_of_three`.
- `lem:orth` (Section 3.2): `IsOrthogonalityFactor.reindexedTensorProd`.
- `lem:dsum` (Section 3.6): `reindexedTensorProd_directSumGL`,
  `satisfiesSupportCriterion_directSumGL_iff`.
- `lem:compose` (Section 3.7): `IsEulerMagic.lexKronecker`.
-/

@[expose] public section

namespace Papers.arxiv_2609_05530

open Matrix
open scoped Kronecker

/-- If `A ∈ Matrix (Fin n) (Fin n) ℤ` satisfies `A * Aᵀ = γ • 1` with `γ ≠ 0`, then over `ℚ`
it has right-and-left inverse `γ⁻¹ • Aᵀ`, so `Aᵀ * A = γ • 1`. -/
theorem IsOrthogonalityFactor.transpose_mul_self {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} {γ : ℤ}
    (hA : IsOrthogonalityFactor A γ) :
    Aᵀ * A = γ • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  rcases isOrthogonalityFactor_iff A γ |>.mp hA with ⟨hγ, hmul⟩
  have hγQ : (γ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hγ
  let AQ : Matrix (Fin n) (Fin n) ℚ := A.map Int.cast
  let BQ : Matrix (Fin n) (Fin n) ℚ := (γ : ℚ)⁻¹ • AQᵀ
  have hAB : AQ * BQ = 1 := by
    ext i j
    have hij := congrFun (congrFun hmul i) j
    have hijZ : (∑ k : Fin n, A i k * A j k) = γ * (if i = j then 1 else 0) := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] using hij
    have hijQ : (∑ k : Fin n, (A i k : ℚ) * (A j k : ℚ)) = (γ : ℚ) * (if i = j then 1 else 0) := by
      exact_mod_cast hijZ
    have hLHS : (AQ * BQ) i j = (γ : ℚ)⁻¹ * ∑ k : Fin n, (A i k : ℚ) * (A j k : ℚ) := by
      simp only [AQ, BQ, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.map_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hLHS, hijQ]
    simp only [Matrix.one_apply]
    split_ifs <;> simp [hγQ]
  have hBA : BQ * AQ = 1 := mul_eq_one_comm.mp hAB
  ext i j
  apply Int.cast_injective (α := ℚ)
  have hij := congrFun (congrFun hBA i) j
  have hLHS : (BQ * AQ) i j = (γ : ℚ)⁻¹ * ∑ k : Fin n, (A k i : ℚ) * (A k j : ℚ) := by
    simp only [AQ, BQ, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.map_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hLHS, Matrix.one_apply] at hij
  have hmul_eq : (∑ k : Fin n, (A k i : ℚ) * (A k j : ℚ)) = (γ : ℚ) * (if i = j then 1 else 0) := by
    have h1 := congrArg (fun x : ℚ ↦ (γ : ℚ) * x) hij
    simp only [← mul_assoc, mul_inv_cancel₀ hγQ, one_mul] at h1
    exact h1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero]
  exact hmul_eq

/-- **Lemma 2.2 (`lem:semimagic`)**: The entry-square array of an integer orthogonality factor
with constant `γ` is semi-magic with line sum `γ`. -/
theorem IsOrthogonalityFactor.isSemiMagic_entrySquareArray {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} {γ : ℤ}
    (hA : IsOrthogonalityFactor A γ) :
    IsSemiMagic (entrySquareArray A) γ := by
  have h1 := (isOrthogonalityFactor_iff A γ).mp hA |>.2
  have h2 := hA.transpose_mul_self
  rw [isSemiMagic_iff]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · have hx := congrFun (congrFun h1 x) x
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul, mul_one, ← sq] at hx
    simpa [entrySquareArray_apply] using hx
  · have hy := congrFun (congrFun h2 y) y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul, mul_one, ← sq] at hy
    simpa [entrySquareArray_apply] using hy

/-- The $3 \times 3$ integer quaternion rotation matrix `R(w, x, y, z)`. -/
def quaternionRotation (w x y z : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2
    | 0, 1 => 2 * (x * y - w * z)
    | 0, 2 => 2 * (x * z + w * y)
    | 1, 0 => 2 * (x * y + w * z)
    | 1, 1 => w ^ 2 - x ^ 2 + y ^ 2 - z ^ 2
    | 1, 2 => 2 * (y * z - w * x)
    | 2, 0 => 2 * (x * z - w * y)
    | 2, 1 => 2 * (y * z + w * x)
    | 2, 2 => w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2

/-- Identity `R(w,x,y,z) * R(w,x,y,z)ᵀ = (w^2 + x^2 + y^2 + z^2)^2 • 1`. -/
theorem quaternionRotation_mul_transpose (w x y z : ℤ) :
    quaternionRotation w x y z * (quaternionRotation w x y z)ᵀ =
      (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionRotation, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

/-- **Lemma 2.4 (`lem:quaternion`, forward direction)**: Whenever `(w, x, y, z) ≠ (0, 0, 0, 0)`,
`R(w, x, y, z)` is an orthogonality factor with constant `(w^2 + x^2 + y^2 + z^2)^2`. -/
theorem isOrthogonalityFactor_quaternionRotation {w x y z : ℤ}
    (hne : w ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    IsOrthogonalityFactor (quaternionRotation w x y z) ((w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) ^ 2) := by
  rw [isOrthogonalityFactor_iff]
  refine ⟨?_, quaternionRotation_mul_transpose w x y z⟩
  have hpos : 0 < w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 := by
    have hw : 0 ≤ w ^ 2 := sq_nonneg w
    have hx : 0 ≤ x ^ 2 := sq_nonneg x
    have hy : 0 ≤ y ^ 2 := sq_nonneg y
    have hz : 0 ≤ z ^ 2 := sq_nonneg z
    rcases hne with h | h | h | h
    · have : 0 < w ^ 2 := sq_pos_of_ne_zero h
      linarith
    · have : 0 < x ^ 2 := sq_pos_of_ne_zero h
      linarith
    · have : 0 < y ^ 2 := sq_pos_of_ne_zero h
      linarith
    · have : 0 < z ^ 2 := sq_pos_of_ne_zero h
      linarith
  exact pow_ne_zero 2 (ne_of_gt hpos)

/-- **Lemma 2.4 (`lem:quaternion`, converse)**: Every $3 \times 3$ integer orthogonality factor
has a positive square constant `γ = c^2`. -/
theorem IsOrthogonalityFactor.isSquare_const_of_three
    {A : Matrix (Fin 3) (Fin 3) ℤ} {γ : ℤ}
    (hA : IsOrthogonalityFactor A γ) :
    0 < γ ∧ ∃ c : ℤ, γ = c ^ 2 := by
  rcases isOrthogonalityFactor_iff A γ |>.mp hA with ⟨hγ, hmul⟩
  have hdet : A.det ^ 2 = γ ^ 3 := by
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one] at h1
    exact h1
  have hγ_pos : 0 < γ := by
    by_contra hle
    push Not at hle
    have hlt : γ < 0 := lt_of_le_of_ne hle hγ
    have h3 : γ ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) hlt
    have h2 : 0 ≤ A.det ^ 2 := sq_nonneg A.det
    linarith
  refine ⟨hγ_pos, ?_⟩
  let q : ℚ := (A.det : ℚ) / (γ : ℚ)
  have hγQ : (γ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hγ
  have hq2 : q ^ 2 = (γ : ℚ) := by
    simp only [q, div_pow]
    have hdetQ : (A.det : ℚ) ^ 2 = (γ : ℚ) ^ 3 := by exact_mod_cast hdet
    rw [hdetQ]
    field_simp [hγQ]
  have hnum_den : q.num ^ 2 = γ * (q.den : ℤ) ^ 2 := by
    have hq_eq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    have hdenQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hrat : (q.num : ℚ) ^ 2 = (γ : ℚ) * (q.den : ℚ) ^ 2 := by
      have hsq : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = (γ : ℚ) := by rw [hq_eq, hq2]
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hdenQ)] at hsq
      exact hsq
    exact_mod_cast hrat
  have hdvd_sq : (q.den : ℕ) ^ 2 ∣ q.num.natAbs ^ 2 := by
    refine ⟨γ.natAbs, ?_⟩
    have habs := congrArg Int.natAbs hnum_den
    simpa [Int.natAbs_mul, Int.natAbs_pow, mul_comm] using habs
  have hdvd : q.den ∣ q.num.natAbs := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdvd_sq
  have hden1 : q.den = 1 := Nat.eq_one_of_dvd_coprimes q.reduced.symm (dvd_refl q.den) hdvd
  refine ⟨q.num, ?_⟩
  rw [hden1] at hnum_den
  simpa using hnum_den.symm

/-- Transposing an integer orthogonality factor yields an orthogonality factor with the same
constant. -/
theorem IsOrthogonalityFactor.transpose {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} {γ : ℤ}
    (hA : IsOrthogonalityFactor A γ) :
    IsOrthogonalityFactor Aᵀ γ := by
  rw [isOrthogonalityFactor_iff] at hA ⊢
  refine ⟨hA.1, ?_⟩
  rw [Matrix.transpose_transpose]
  exact (isOrthogonalityFactor_iff A γ |>.mpr hA).transpose_mul_self

/-- Permuting rows and columns preserves `IsOrthogonalityFactor` with the same constant. -/
theorem IsOrthogonalityFactor.permRowsCols {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} {γ : R}
    (hA : IsOrthogonalityFactor A γ) (σ τ : Equiv.Perm (Fin n)) :
    IsOrthogonalityFactor (A.submatrix σ τ) γ := by
  rw [isOrthogonalityFactor_iff] at hA ⊢
  refine ⟨hA.1, ?_⟩
  ext i j
  have hij := congrFun (congrFun hA.2 (σ i)) (σ j)
  have hsum :
      (∑ k : Fin n, A (σ i) (τ k) * A (σ j) (τ k)) =
        ∑ k : Fin n, A (σ i) k * A (σ j) k :=
    Equiv.sum_comp τ (fun k ↦ A (σ i) k * A (σ j) k)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, σ.injective.eq_iff] at hij ⊢
  rw [hsum]
  exact hij

/-- Multiplying rows and columns by `±1` preserves `IsOrthogonalityFactor` with the same
constant. -/
theorem IsOrthogonalityFactor.signRowsCols {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} {γ : R}
    (hA : IsOrthogonalityFactor A γ) {ε δ : Fin n → R}
    (hε : ∀ i, ε i ^ 2 = 1) (hδ : ∀ j, δ j ^ 2 = 1) :
    IsOrthogonalityFactor (Matrix.of fun i j ↦ ε i * δ j * A i j) γ := by
  rw [isOrthogonalityFactor_iff] at hA ⊢
  refine ⟨hA.1, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hsum :
      (∑ k : Fin n, ε i * δ k * A i k * (ε j * δ k * A j k)) =
        ε i * ε j * ∑ k : Fin n, A i k * A j k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc
      ε i * δ k * A i k * (ε j * δ k * A j k) = ε i * ε j * (δ k ^ 2 * (A i k * A j k)) := by
        ring
      _ = ε i * ε j * (A i k * A j k) := by rw [hδ k, one_mul]
  rw [hsum]
  have hij := congrFun (congrFun hA.2 i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at hij
  rw [hij]
  split_ifs with heq
  · subst heq
    calc
      ε i * ε i * (γ * 1) = ε i ^ 2 * γ := by ring
      _ = γ * 1 := by rw [hε i, one_mul, mul_one]
  · simp

/-- **Lemma 3.2 (`lem:orth`)**: If `A_1, ..., A_k` are `p × p` orthogonality factors over a
commutative domain `R` with constants `γ_1, ..., γ_k` whose product `γ = ∏ i, γ_i` is nonzero,
then `M_L(A_1, ..., A_k)` is an orthogonality factor of order `p^k` with constant `γ` for every
`L ∈ GL_k(𝔽_p)`. -/
theorem IsOrthogonalityFactor.reindexedTensorProd {p k : ℕ} [NeZero p]
    {R : Type*} [CommRing R] [IsDomain R]
    (L : Matrix.GeneralLinearGroup (Fin k) (ZMod p))
    {A : Fin k → Matrix (Fin p) (Fin p) R} {γ : Fin k → R}
    (hA : ∀ i : Fin k, IsOrthogonalityFactor (A i) (γ i)) :
    IsOrthogonalityFactor (reindexedTensorProd L A) (∏ i : Fin k, γ i) := by
  rw [isOrthogonalityFactor_iff]
  refine ⟨Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hA i).1, ?_⟩
  ext r r'
  let v : Fin k → ZMod p := (baseDigitsEquiv p k).symm r
  let v' : Fin k → ZMod p := (baseDigitsEquiv p k).symm r'
  have hr : baseDigitsEquiv p k v = r := (baseDigitsEquiv p k).apply_symm_apply r
  have hr' : baseDigitsEquiv p k v' = r' := (baseDigitsEquiv p k).apply_symm_apply r'
  rw [← hr, ← hr']
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, (baseDigitsEquiv p k).injective.eq_iff]
  rw [← Equiv.sum_comp (baseDigitsEquiv p k)]
  have hprod :
      (∑ w : Fin k → ZMod p,
        Papers.arxiv_2609_05530.reindexedTensorProd L A
            (baseDigitsEquiv p k v) (baseDigitsEquiv p k w) *
          Papers.arxiv_2609_05530.reindexedTensorProd L A
            (baseDigitsEquiv p k v') (baseDigitsEquiv p k w)) =
      ∑ w : Fin k → ZMod p,
        ∏ i : Fin k,
          A i (zmodFinEquiv p ((L.val *ᵥ v) i)) (zmodFinEquiv p (w i)) *
            A i (zmodFinEquiv p ((L.val *ᵥ v') i)) (zmodFinEquiv p (w i)) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [reindexedTensorProd_apply_digits, reindexedTensorProd_apply_digits,
      ← Finset.prod_mul_distrib]
  rw [hprod]
  have hswap :
      (∑ w : Fin k → ZMod p,
        ∏ i : Fin k,
          A i (zmodFinEquiv p ((L.val *ᵥ v) i)) (zmodFinEquiv p (w i)) *
            A i (zmodFinEquiv p ((L.val *ᵥ v') i)) (zmodFinEquiv p (w i))) =
      ∏ i : Fin k,
        ∑ y : Fin p,
          A i (zmodFinEquiv p ((L.val *ᵥ v) i)) y *
            A i (zmodFinEquiv p ((L.val *ᵥ v') i)) y := by
    rw [← Fintype.prod_sum fun i y ↦
      A i (zmodFinEquiv p ((L.val *ᵥ v) i)) (zmodFinEquiv p y) *
        A i (zmodFinEquiv p ((L.val *ᵥ v') i)) (zmodFinEquiv p y)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp (zmodFinEquiv p).symm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Equiv.apply_symm_apply]
  rw [hswap]
  have hfactor :
      (∏ i : Fin k,
        ∑ y : Fin p,
          A i (zmodFinEquiv p ((L.val *ᵥ v) i)) y *
            A i (zmodFinEquiv p ((L.val *ᵥ v') i)) y) =
      ∏ i : Fin k,
        if (L.val *ᵥ v) i = (L.val *ᵥ v') i then γ i else 0 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi := congrFun (congrFun (hA i).2 (zmodFinEquiv p ((L.val *ᵥ v) i)))
      (zmodFinEquiv p ((L.val *ᵥ v') i))
    have hi' :
        (∑ y : Fin p,
          A i (zmodFinEquiv p ((L.val *ᵥ v) i)) y *
            A i (zmodFinEquiv p ((L.val *ᵥ v') i)) y) =
        γ i * (if zmodFinEquiv p ((L.val *ᵥ v) i) = zmodFinEquiv p ((L.val *ᵥ v') i)
          then 1 else 0) := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] using hi
    simp only [hi', (zmodFinEquiv p).injective.eq_iff]
    split_ifs <;> simp
  rw [hfactor]
  by_cases hvv : v = v'
  · rw [hvv]
    simp
  · have hLv : L.val *ᵥ v ≠ L.val *ᵥ v' := by
      intro heq
      have hinv := congrArg (fun u ↦ L.inv *ᵥ u) heq
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Units.inv_val, Matrix.one_mulVec,
        Matrix.one_mulVec] at hinv
      exact hvv hinv
    have hex : ∃ i : Fin k, (L.val *ᵥ v) i ≠ (L.val *ᵥ v') i := by
      by_contra hall
      push Not at hall
      exact hLv (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    have hprod0 : (∏ i : Fin k, if (L.val *ᵥ v) i = (L.val *ᵥ v') i then γ i else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hi₀)
    simp [hvv, hprod0]

/-- Index bridge identifying `(baseDigitsEquiv p (k + m) (Fin.addCases x y))` with
`finProdFinEquiv (baseDigitsEquiv p k x, baseDigitsEquiv p m y)` under `pow_add p k m`. -/
theorem baseDigitsEquiv_addCases_finProd {p k m : ℕ} [NeZero p]
    (x : Fin k → ZMod p) (y : Fin m → ZMod p) :
    (baseDigitsEquiv p (k + m) (Fin.addCases (motive := fun _ ↦ ZMod p) x y)).cast
        (pow_add p k m) =
      finProdFinEquiv (baseDigitsEquiv p k x, baseDigitsEquiv p m y) := by
  apply Fin.ext
  rw [Fin.val_cast]
  change (baseDigitsEquiv p (k + m) (Fin.addCases (motive := fun _ ↦ ZMod p) x y)).val =
    (baseDigitsEquiv p m y).val + p ^ m * (baseDigitsEquiv p k x).val
  rw [baseDigitsEquiv_addCases p k m x y, add_comm, mul_comm]

/-- **Lemma 3.12 (`lem:dsum`, tensor-product identity)**: Under the lexicographic identification
`Fin (p^(k + m)) ≃ Fin (p^k * p^m)`, `M_{L ⊕ L'}(A, B) = M_L(A) ⊗_lex M_{L'}(B)`. -/
theorem reindexedTensorProd_directSumGL {p k m : ℕ} [NeZero p] {R : Type*} [CommRing R]
    (L : Matrix.GeneralLinearGroup (Fin k) (ZMod p))
    (L' : Matrix.GeneralLinearGroup (Fin m) (ZMod p))
    (A : Fin k → Matrix (Fin p) (Fin p) R)
    (B : Fin m → Matrix (Fin p) (Fin p) R) :
    (reindexedTensorProd (directSumGL L L')
        (Fin.addCases (motive := fun _ ↦ Matrix (Fin p) (Fin p) R) A B)).reindex
      (finCongr (pow_add p k m)) (finCongr (pow_add p k m)) =
      lexKronecker (reindexedTensorProd L A) (reindexedTensorProd L' B) := by
  ext r c
  rcases hr : finProdFinEquiv.symm r with ⟨r₁, r₂⟩
  rcases hc : finProdFinEquiv.symm c with ⟨c₁, c₂⟩
  have hr' : r = finProdFinEquiv (r₁, r₂) := by
    rw [← finProdFinEquiv.symm.injective.eq_iff, hr, Equiv.symm_apply_apply]
  have hc' : c = finProdFinEquiv (c₁, c₂) := by
    rw [← finProdFinEquiv.symm.injective.eq_iff, hc, Equiv.symm_apply_apply]
  subst hr' hc'
  let x := (baseDigitsEquiv p k).symm r₁
  let y := (baseDigitsEquiv p m).symm r₂
  let u := (baseDigitsEquiv p k).symm c₁
  let z := (baseDigitsEquiv p m).symm c₂
  have hx : baseDigitsEquiv p k x = r₁ := (baseDigitsEquiv p k).apply_symm_apply r₁
  have hy : baseDigitsEquiv p m y = r₂ := (baseDigitsEquiv p m).apply_symm_apply r₂
  have hu : baseDigitsEquiv p k u = c₁ := (baseDigitsEquiv p k).apply_symm_apply c₁
  have hz : baseDigitsEquiv p m z = c₂ := (baseDigitsEquiv p m).apply_symm_apply c₂
  rw [← hx, ← hy, ← hu, ← hz, lexKronecker_apply_prod]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply]
  have hrow :
      (finProdFinEquiv (baseDigitsEquiv p k x, baseDigitsEquiv p m y)).cast (pow_add p k m).symm =
        baseDigitsEquiv p (k + m) (Fin.addCases (motive := fun _ ↦ ZMod p) x y) := by
    apply Fin.ext
    simp only [Fin.val_cast]
    exact congrArg Fin.val (baseDigitsEquiv_addCases_finProd x y).symm
  have hcol :
      (finProdFinEquiv (baseDigitsEquiv p k u, baseDigitsEquiv p m z)).cast (pow_add p k m).symm =
        baseDigitsEquiv p (k + m) (Fin.addCases (motive := fun _ ↦ ZMod p) u z) := by
    apply Fin.ext
    simp only [Fin.val_cast]
    exact congrArg Fin.val (baseDigitsEquiv_addCases_finProd u z).symm
  rw [hrow, hcol, reindexedTensorProd_apply_digits, reindexedTensorProd_apply_digits,
    reindexedTensorProd_apply_digits, directSumGL_val_mulVec_addCases, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Fin.addCases_left]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [Fin.addCases_right]

/-- **Lemma 3.12 (`lem:dsum`, support criterion)**: `L ⊕ L'` satisfies `(\star)` if and only if
both `L` and `L'` satisfy `(\star)`. -/
theorem satisfiesSupportCriterion_directSumGL_iff {p k m : ℕ}
    (L : Matrix.GeneralLinearGroup (Fin k) (ZMod p))
    (L' : Matrix.GeneralLinearGroup (Fin m) (ZMod p)) :
    satisfiesSupportCriterion (directSumGL L L') ↔
      satisfiesSupportCriterion L ∧ satisfiesSupportCriterion L' := by
  rw [satisfiesSupportCriterion_iff, satisfiesSupportCriterion_iff, satisfiesSupportCriterion_iff]
  constructor
  · intro h
    refine ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩
    · let st : Fin (k + m) → ZMod p := Fin.addCases (motive := fun _ ↦ ZMod p) s 0
      have hst : st ≠ 0 := fun h0 ↦ hs (funext fun i ↦ by
        have := congrFun h0 (Fin.castAdd m i)
        simpa [st, Fin.addCases_left] using this)
      intro heq
      apply h st hst
      ext idx
      refine Fin.addCases (motive := fun idx ↦
          idx ∈ vecSupport ((directSumGL L L').valᵀ *ᵥ st) ↔ idx ∈ vecSupport st)
        (fun i ↦ ?_) (fun j ↦ ?_) idx
      · have hleft := congrArg (fun S : Set (Fin k) ↦ i ∈ S) heq
        simpa [st, directSumGL_transpose_mulVec_addCases, Fin.addCases_left] using hleft
      · simp [st, directSumGL_transpose_mulVec_addCases, Fin.addCases_right]
    · let st : Fin (k + m) → ZMod p := Fin.addCases (motive := fun _ ↦ ZMod p) 0 t
      have hst : st ≠ 0 := fun h0 ↦ ht (funext fun j ↦ by
        have := congrFun h0 (Fin.natAdd k j)
        simpa [st, Fin.addCases_right] using this)
      intro heq
      apply h st hst
      ext idx
      refine Fin.addCases (motive := fun idx ↦
          idx ∈ vecSupport ((directSumGL L L').valᵀ *ᵥ st) ↔ idx ∈ vecSupport st)
        (fun i ↦ ?_) (fun j ↦ ?_) idx
      · simp [st, directSumGL_transpose_mulVec_addCases, Fin.addCases_left]
      · have hright := congrArg (fun S : Set (Fin m) ↦ j ∈ S) heq
        simpa [st, directSumGL_transpose_mulVec_addCases, Fin.addCases_right] using hright
  · rintro ⟨hL, hL'⟩ st hst heq
    let s : Fin k → ZMod p := fun i ↦ st (Fin.castAdd m i)
    let t : Fin m → ZMod p := fun j ↦ st (Fin.natAdd k j)
    have hst_eq : st = Fin.addCases (motive := fun _ ↦ ZMod p) s t := by
      ext idx
      refine Fin.addCases (motive := fun idx ↦
          st idx = Fin.addCases (motive := fun _ ↦ ZMod p) s t idx)
        (fun i ↦ by simp [s, Fin.addCases_left])
        (fun j ↦ by simp [t, Fin.addCases_right]) idx
    have hs_supp : vecSupport (L.valᵀ *ᵥ s) = vecSupport s := by
      ext i
      have hi := congrArg (fun S : Set (Fin (k + m)) ↦ Fin.castAdd m i ∈ S) heq
      rw [hst_eq] at hi
      simpa [directSumGL_transpose_mulVec_addCases, Fin.addCases_left] using hi
    have ht_supp : vecSupport (L'.valᵀ *ᵥ t) = vecSupport t := by
      ext j
      have hj := congrArg (fun S : Set (Fin (k + m)) ↦ Fin.natAdd k j ∈ S) heq
      rw [hst_eq] at hj
      simpa [directSumGL_transpose_mulVec_addCases, Fin.addCases_right] using hj
    by_cases hs0 : s = 0
    · have ht0 : t ≠ 0 := fun ht0 ↦ hst (by
        rw [hst_eq, hs0, ht0]
        ext idx
        refine Fin.addCases (motive := fun idx ↦
            Fin.addCases (motive := fun _ ↦ ZMod p) 0 0 idx = (0 : Fin (k + m) → ZMod p) idx)
          (fun _ ↦ by simp [Fin.addCases_left])
          (fun _ ↦ by simp [Fin.addCases_right]) idx)
      exact hL' t ht0 ht_supp
    · exact hL s hs0 hs_supp

private theorem fin_rev_finProdFinEquiv {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.rev (finProdFinEquiv (i, j)) = finProdFinEquiv (Fin.rev i, Fin.rev j) := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Fin.pos i).ne'
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Fin.pos j).ne'
  apply Fin.ext
  rw [Fin.val_rev]
  change m * n - ((j.val + n * i.val) + 1) = (Fin.rev j).val + n * (Fin.rev i).val
  rw [Fin.val_rev, Fin.val_rev]
  have hi : i.val ≤ m - 1 := Nat.le_sub_one_of_lt i.2
  have hj : j.val ≤ n - 1 := Nat.le_sub_one_of_lt j.2
  have h1 : n * (m - (i.val + 1)) = n * (m - 1) - n * i.val := by
    have : m - (i.val + 1) = m - 1 - i.val := by omega
    rw [this, Nat.mul_sub]
  have h2 : m * n = n * (m - 1) + n := by
    rw [Nat.mul_sub, mul_one, mul_comm m n, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hm)]
  have h3 : n * i.val ≤ n * (m - 1) := Nat.mul_le_mul_left _ hi
  rw [h1, h2]
  omega

/-- **Lemma 3.13 (`lem:compose`, Kominers)**: If `M` and `N` are Euler magic matrices of
orders `m, n` with constants `γ_M, γ_N`, then `lexKronecker M N` is an Euler magic matrix of
order `m * n` with constant `γ_M * γ_N`. -/
theorem IsEulerMagic.lexKronecker {m n : ℕ}
    {M : Matrix (Fin m) (Fin m) ℤ} {N : Matrix (Fin n) (Fin n) ℤ}
    {γM γN : ℤ}
    (hM : IsEulerMagic M γM) (hN : IsEulerMagic N γN) :
    IsEulerMagic (lexKronecker M N) (γM * γN) := by
  rcases isEulerMagic_iff M γM |>.mp hM with ⟨hγM, hM_orth, hM_main, hM_anti⟩
  rcases isEulerMagic_iff N γN |>.mp hN with ⟨hγN, hN_orth, hN_main, hN_anti⟩
  rw [isEulerMagic_iff]
  refine ⟨mul_ne_zero hγM hγN, ?_, ?_, ?_⟩
  · ext r c
    rcases hr : finProdFinEquiv.symm r with ⟨i₁, j₁⟩
    rcases hc : finProdFinEquiv.symm c with ⟨i₂, j₂⟩
    have hr' : r = finProdFinEquiv (i₁, j₁) := by
      rw [← finProdFinEquiv.symm.injective.eq_iff, hr, Equiv.symm_apply_apply]
    have hc' : c = finProdFinEquiv (i₂, j₂) := by
      rw [← finProdFinEquiv.symm.injective.eq_iff, hc, Equiv.symm_apply_apply]
    subst hr' hc'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [lexKronecker_apply_prod]
    have hfactor :
        (∑ x : Fin m, ∑ y : Fin n, M i₁ x * N j₁ y * (M i₂ x * N j₂ y)) =
          (∑ x : Fin m, M i₁ x * M i₂ x) * (∑ y : Fin n, N j₁ y * N j₂ y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    rw [hfactor]
    have hMi := congrFun (congrFun hM_orth i₁) i₂
    have hNj := congrFun (congrFun hN_orth j₁) j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at hMi hNj
    rw [hMi, hNj]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
  · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [lexKronecker_apply_prod, mul_pow]
    rw [← Finset.sum_mul_sum, hM_main, hN_main]
  · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [fin_rev_finProdFinEquiv, lexKronecker_apply_prod, mul_pow]
    rw [← Finset.sum_mul_sum, hM_anti, hN_anti]

end Papers.arxiv_2609_05530
