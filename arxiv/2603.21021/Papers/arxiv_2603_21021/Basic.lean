module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Theresia Eisenkölbl, Ilse
   Fischer, Moritz Gangl, Mona Gatzweiler, Álvaro Gutiérrez, Christian Krattenthaler, Nishu
   Kumari, Markus Reibnegger, Marcus Schönfelder, Atsuro Yoshida, "More minor summation
   formulae", arXiv:2603.21021, https://arxiv.org/abs/2603.21021. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GaleRyser.Basic
public import PaperLib.LinearAlgebra.Determinant.PfaffianPath

import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Cayley
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Basic Matrix Blocks, Even-Size Pfaffians, Minor Sums, and Interlacing Chains

Foundational definitions and structural APIs for Chern et al., *More minor summation formulae*
(`minorsum.tex`):

1. **Strict upper-ones and all-ones (`strictUpperOnes`, `allOnesMatrix`)**:
   `U_n`, `U_n - U_nᵀ = Matrix.upperOnesAlt`, `𝒥`, `𝒥 - U_nᵀ = U_n + 1`,
   `𝒥 - (U_n + 1)ᵀ = U_n`, and `B * 𝒥 * Aᵀ = vecMulVec B.rowSum A.rowSum`.
2. **Even-size Pfaffians (`evenPfaffian`)**: `Classical.choose`-free Pfaffian via
   `EvenFinset.univEven`, agreement with `Matrix.pfaffian`, base change, congruence,
   permutation equivariance, Proposition 7 (`\label{prop:0}`), and antidiagonal block Pfaffian
   (`\label{thm:main2}`).
3. **Column submatrices, concatenations, and bordered determinants (`subCols`,
   `colConcat`, `prependOnesCol`)**: `A^I`, `A^I B^J`, and `𝟏 M` with column-`0`
   Laplace expansion.
4. **Minor-sum polynomials (`minorSumF`, `symMinorSumF`, `minorSumG`)**:
   `f_{A,B}(X)`, `f_A(X)`, and `g_{A,B}(X)` (`\label{thm:main1}`, `\label{thm:main2}`),
   naturality, and `g_{B,A}(𝒥 - Xᵀ) = (-1)^((m - 1) / 2) * g_{B,A}(Xᵀ)`.
5. **Interlacing chains (`IsWeakStrictChain`, `IsStrictWeakChain`,
   `altCols`)**: order-preserving bijections and column-shuffle sign lemmas for
   `\label{thm:AB}`, `\label{thm:AB2}`, `\label{thm:Okada}`, and `\label{thm:Byun}`.

## Main declarations

* `strictUpperOnes`, `strictUpperOnes_sub_transpose_eq_upperOnesAlt`,
  `allOnesMatrix`, `allOnesMatrix_sub_strictUpperOnes_transpose`,
  `allOnesMatrix_sub_strictUpperOnes_add_one_transpose`,
  `mul_allOnesMatrix_mul_transpose`.
* `EvenFinset.eraseSingle`, `EvenFinset.univEven`, `evenPfaffian`,
  `evenPfaffian_eq_pfaffian`, `evenPfaffian_zero`, `map_evenPfaffian`,
  `evenPfaffian_smul`, `evenPfaffian_neg`, `evenPfaffian_transpose`,
  `evenPfaffian_congr`, `evenPfaffian_submatrix_perm`,
  `IsAlternating.evenPfaffian_sq_eq_det`, `evenPfaffian_blockAntiDiag`.
* `subCols`, `colConcat`, `prependOnesCol`, `det_prependOnesCol_eq_sum`.
* `minorSumF`, `symMinorSumF`, `minorSumG`, `map_minorSumF`,
  `map_minorSumG`, `minorSumG_allOnes_sub_transpose`.
* `IsWeakStrictChain`, `IsStrictWeakChain`, `altCols`,
  `IsWeakStrictPair`, `IsStrictWeakPair`, `interleavePair`,
  `weakStrictChainEquiv`, `strictWeakChainEquiv`, `colShufflePerm`,
  `sign_colShufflePerm`, `det_altCols_eq_neg_one_pow_det_colConcat`.

## Source correspondence

* `minorsum.tex`: `\label{prop:0}`, `\label{thm:main1}`,
  `\label{thm:main2}`, `\label{thm:Okada}`, `\label{thm:Byun}`, `\label{thm:AB}`, `\label{thm:AB2}`.

-/

@[expose] public section

namespace Papers.arxiv_2603_21021

open Matrix

/-! ### 1. Strict Upper-Ones and All-Ones Matrices -/

section UpperAndAllOnes

/-- The `n × n` strictly upper-triangular matrix `U_n` with `1` for `i < j` and `0` otherwise. -/
def strictUpperOnes (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i < j then 1 else 0
theorem strictUpperOnes_def (n : ℕ) (R : Type*) [Zero R] [One R] :
    strictUpperOnes n R = Matrix.of fun i j ↦ if i < j then 1 else 0 := rfl
@[simp, grind =]
theorem strictUpperOnes_apply (n : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin n) :
    strictUpperOnes n R i j = if i < j then 1 else 0 := rfl
/-- `strictUpperOnes` minus its transpose equals `Matrix.upperOnesAlt`. -/
@[simp]
theorem strictUpperOnes_sub_transpose_eq_upperOnesAlt (n : ℕ) (R : Type*) [Ring R] :
    strictUpperOnes n R - (strictUpperOnes n R)ᵀ = upperOnesAlt R n := by
  ext i j; rcases lt_trichotomy i j with hij | rfl | hji <;> simp [*, lt_asymm]
@[simp]
theorem map_strictUpperOnes {n : ℕ} {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) : (strictUpperOnes n R).map f = strictUpperOnes n S := by
  ext i j; simp only [Matrix.map_apply, strictUpperOnes_apply]; split_ifs <;> simp

/-- The `m × n` all-ones matrix `𝒥` with every entry equal to `1`. -/
def allOnesMatrix (m n : ℕ) (R : Type*) [One R] : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun _ _ ↦ 1
theorem allOnesMatrix_def (m n : ℕ) (R : Type*) [One R] :
    allOnesMatrix m n R = Matrix.of fun _ _ ↦ 1 := rfl
@[simp, grind =]
theorem allOnesMatrix_apply (m n : ℕ) (R : Type*) [One R] (i : Fin m) (j : Fin n) :
    allOnesMatrix m n R i j = 1 := rfl
@[simp]
theorem transpose_allOnesMatrix (m n : ℕ) (R : Type*) [One R] :
    (allOnesMatrix m n R)ᵀ = allOnesMatrix n m R := rfl
@[simp]
theorem map_allOnesMatrix {m n : ℕ} {R S F : Type*} [One R] [One S] [FunLike F R S]
    [OneHomClass F R S] (f : F) : (allOnesMatrix m n R).map f = allOnesMatrix m n S := by
  ext i j; simp
/-- Complement identity `𝒥 - U_nᵀ = U_n + 1`. -/
@[simp]
theorem allOnesMatrix_sub_strictUpperOnes_transpose (n : ℕ) (R : Type*) [Ring R] :
    allOnesMatrix n n R - (strictUpperOnes n R)ᵀ = strictUpperOnes n R + 1 := by
  ext i j; rcases lt_trichotomy i j with hij | rfl | hji <;> simp [*, lt_asymm, ne_of_lt, ne_of_gt]
/-- Complement identity `𝒥 - (U_n + 1)ᵀ = U_n`. -/
theorem allOnesMatrix_sub_strictUpperOnes_add_one_transpose (n : ℕ) (R : Type*) [Ring R] :
    allOnesMatrix n n R - (strictUpperOnes n R + 1)ᵀ = strictUpperOnes n R := by
  ext i j; rcases lt_trichotomy i j with hij | rfl | hji <;> simp [*, lt_asymm, ne_of_lt, ne_of_gt]
/-- Simp-normal complement identity `𝒥 - (U_nᵀ + 1) = U_n`. -/
@[simp]
theorem allOnesMatrix_sub_strictUpperOnes_transpose_add_one (n : ℕ) (R : Type*) [Ring R] :
    allOnesMatrix n n R - ((strictUpperOnes n R)ᵀ + 1) = strictUpperOnes n R := by
  simpa only [transpose_add, transpose_one] using
    allOnesMatrix_sub_strictUpperOnes_add_one_transpose n R
/-- Rank-1 factorization of `B * 𝒥 * Aᵀ` as the outer product of the row sums of `B` and `A`. -/
theorem mul_allOnesMatrix_mul_transpose {m n k p : ℕ} {R : Type*} [Semiring R]
    (B : Matrix (Fin m) (Fin n) R) (A : Matrix (Fin p) (Fin k) R) :
    B * allOnesMatrix n k R * Aᵀ = vecMulVec B.rowSum A.rowSum := by
  ext i j; rw [vecMulVec_apply, rowSum_apply, rowSum_apply]
  simp only [Matrix.mul_apply, allOnesMatrix_apply, mul_one, transpose_apply]; rw [← Finset.mul_sum]

end UpperAndAllOnes

/-! ### 2. Canonical Even-Size Pfaffians -/

section EvenPfaffian

namespace EvenFinset

/-- Removes a single element `i` from `Fin m` when `m` is odd, giving an `EvenFinset m`. -/
def eraseSingle {m : ℕ} (hm : Odd m) (i : Fin m) : EvenFinset m :=
  ⟨Finset.univ.erase i, by
    obtain ⟨k, rfl⟩ := hm
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    exact ⟨k, by omega⟩⟩
theorem val_eraseSingle {m : ℕ} (hm : Odd m) (i : Fin m) :
    (eraseSingle hm i).1 = Finset.univ.erase i := rfl
@[simp, grind =]
theorem mem_eraseSingle_iff {m : ℕ} (hm : Odd m) (i j : Fin m) :
    j ∈ (eraseSingle hm i).1 ↔ j ≠ i := by simp [val_eraseSingle]
@[simp, grind =]
theorem card_eraseSingle {m : ℕ} (hm : Odd m) (i : Fin m) :
    (eraseSingle hm i).1.card = m - 1 := by
  rw [val_eraseSingle, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]
/-- The full subset `Finset.univ : Finset (Fin m)` as an `EvenFinset m` when `Even m`. -/
def univEven {m : ℕ} (hm : Even m) : EvenFinset m := ⟨Finset.univ, by simpa using hm⟩
@[simp, grind =]
theorem val_univEven {m : ℕ} (hm : Even m) : (univEven hm).1 = Finset.univ := rfl
/-- Every `i : Fin m` belongs to `EvenFinset.univEven hm`. -/
theorem mem_univEven {m : ℕ} (hm : Even m) (i : Fin m) : i ∈ (univEven hm).1 := Finset.mem_univ i

end EvenFinset

variable {R : Type*} [CommRing R]

/-- The canonical **even-size Pfaffian** of `A : Matrix (Fin m) (Fin m) R` for `hm : Even m`,
defined without `Classical.choose` via `EvenFinset.univEven`. -/
noncomputable def evenPfaffian {m : ℕ} (hm : Even m) (A : Matrix (Fin m) (Fin m) R) : R :=
  A.principalSubPfaffian (EvenFinset.univEven hm)
theorem evenPfaffian_def {m : ℕ} (hm : Even m) (A : Matrix (Fin m) (Fin m) R) :
    evenPfaffian hm A = A.principalSubPfaffian (EvenFinset.univEven hm) := rfl
/-- Evaluating `evenPfaffian` along a strictly increasing bijection `Fin (2 * k) → Fin m`.
-/
theorem evenPfaffian_eq_of_strictMono {k m : ℕ} (hm : Even m) (A : Matrix (Fin m) (Fin m) R)
    {f : Fin (2 * k) → Fin m} (hf : StrictMono f) (hk : m = 2 * k) :
    evenPfaffian hm A = (A.submatrix f f).pfaffian :=
  principalSubPfaffian_eq_of_strictMono A (EvenFinset.univEven hm) hf
    (fun _ ↦ Finset.mem_univ _) (by simp [hk])
@[simp, grind =]
theorem evenPfaffian_eq_pfaffian {k : ℕ} (hm : Even (2 * k))
    (A : Matrix (Fin (2 * k)) (Fin (2 * k)) R) :
    evenPfaffian hm A = A.pfaffian := by
  simpa using evenPfaffian_eq_of_strictMono hm A (f := id) strictMono_id rfl
@[simp, grind =]
theorem evenPfaffian_zero (hm : Even 0) (A : Matrix (Fin 0) (Fin 0) R) :
    evenPfaffian hm A = 1 := by
  rw [evenPfaffian_eq_of_strictMono hm A (k := 0) (f := Fin.elim0) (fun a _ _ ↦ Fin.elim0 a) rfl]
  exact pfaffian_zero_dim _

@[simp]
theorem map_evenPfaffian {S : Type*} [CommRing S] (φ : R →+* S) {m : ℕ} (hm : Even m)
    (A : Matrix (Fin m) (Fin m) R) : φ (evenPfaffian hm A) = evenPfaffian hm (A.map φ) :=
  φ.map_principalSubPfaffian A (EvenFinset.univEven hm)
@[simp]
theorem evenPfaffian_smul {m : ℕ} (hm : Even m) (c : R) (A : Matrix (Fin m) (Fin m) R) :
    evenPfaffian hm (c • A) = c ^ (m / 2) * evenPfaffian hm A := by
  have hk : m = 2 * (m / 2) := (Nat.mul_div_cancel' (even_iff_two_dvd.mp hm)).symm
  let e : Fin (2 * (m / 2)) ≃ Fin m := finCongr hk.symm
  rw [evenPfaffian_eq_of_strictMono hm (c • A) (f := e) (fun _ _ h ↦ h) hk,
    evenPfaffian_eq_of_strictMono hm A (f := e) (fun _ _ h ↦ h) hk,
    show (c • A).submatrix e e = c • A.submatrix e e from rfl, pfaffian_smul]
@[simp]
theorem evenPfaffian_neg {m : ℕ} (hm : Even m) (A : Matrix (Fin m) (Fin m) R) :
    evenPfaffian hm (-A) = (-1 : R) ^ (m / 2) * evenPfaffian hm A := by
  rw [← neg_one_smul R A, evenPfaffian_smul]
/-- Transpose sign of `evenPfaffian` for skew-symmetric matrices (`Aᵀ = -A`). -/
theorem evenPfaffian_transpose {m : ℕ} (hm : Even m) {A : Matrix (Fin m) (Fin m) R}
    (hA : Aᵀ = -A) : evenPfaffian hm Aᵀ = (-1 : R) ^ (m / 2) * evenPfaffian hm A := by
  rw [hA, evenPfaffian_neg]
/-- Congruence equivariance of `evenPfaffian` for alternating matrices. -/
theorem evenPfaffian_congr {m : ℕ} (hm : Even m) {A : Matrix (Fin m) (Fin m) R}
    (hA : A.IsAlternating) (P : Matrix (Fin m) (Fin m) R) :
    evenPfaffian hm (Pᵀ * A * P) = P.det * evenPfaffian hm A := by
  have hk : m = 2 * (m / 2) := (Nat.mul_div_cancel' (even_iff_two_dvd.mp hm)).symm
  let e : Fin (2 * (m / 2)) ≃ Fin m := finCongr hk.symm
  have hAe : (A.submatrix e e).IsAlternating := hA.submatrix e
  have hcong : (Pᵀ * A * P).submatrix e e =
      (P.submatrix e e)ᵀ * (A.submatrix e e) * (P.submatrix e e) := by
    ext i j; simp only [submatrix_apply, Matrix.mul_apply, transpose_apply]
    rw [← e.sum_comp]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← e.sum_comp]
  rw [evenPfaffian_eq_of_strictMono hm (Pᵀ * A * P) (f := e) (fun _ _ h ↦ h) hk,
    evenPfaffian_eq_of_strictMono hm A (f := e) (fun _ _ h ↦ h) hk, hcong,
    pfaffian_transpose_mul_mul hAe.transpose_eq_neg hAe.diag_eq_zero, det_submatrix_equiv_self]
/-- Permutation equivariance of `evenPfaffian` for alternating matrices. -/
theorem evenPfaffian_submatrix_perm {m : ℕ} (hm : Even m) {A : Matrix (Fin m) (Fin m) R}
    (hA : A.IsAlternating) (σ : Equiv.Perm (Fin m)) :
    evenPfaffian hm (A.submatrix σ σ) = (Equiv.Perm.sign σ : R) * evenPfaffian hm A := by
  have hk : m = 2 * (m / 2) := (Nat.mul_div_cancel' (even_iff_two_dvd.mp hm)).symm
  let e : Fin (2 * (m / 2)) ≃ Fin m := finCongr hk.symm
  have hAe : (A.submatrix e e).IsAlternating := hA.submatrix e
  let τ : Equiv.Perm (Fin (2 * (m / 2))) := e.symm.permCongr σ
  have hsub : (A.submatrix σ σ).submatrix e e = (A.submatrix e e).submatrix τ τ := by
    ext i j; simp [τ, Equiv.permCongr_apply]
  rw [evenPfaffian_eq_of_strictMono hm (A.submatrix σ σ) (f := e) (fun _ _ h ↦ h) hk,
    evenPfaffian_eq_of_strictMono hm A (f := e) (fun _ _ h ↦ h) hk, hsub,
    pfaffian_submatrix_perm_of_isAlt hAe.transpose_eq_neg hAe.diag_eq_zero τ]; simp [τ]
/-- **Cayley's identity for even-size alternating matrices**: `(evenPfaffian hm A) ^ 2 = A.det`.
-/
theorem IsAlternating.evenPfaffian_sq_eq_det {m : ℕ} {A : Matrix (Fin m) (Fin m) R}
    (hA : A.IsAlternating) (hm : Even m) : evenPfaffian hm A ^ 2 = A.det := by
  have hk : m = 2 * (m / 2) := (Nat.mul_div_cancel' (even_iff_two_dvd.mp hm)).symm
  let e : Fin (2 * (m / 2)) ≃ Fin m := finCongr hk.symm
  have hAe : (A.submatrix e e).IsAlternating := hA.submatrix e
  rw [evenPfaffian_eq_of_strictMono hm A (f := e) (fun _ _ h ↦ h) hk,
    Matrix.pfaffian_sq_eq_det hAe.transpose_eq_neg hAe.diag_eq_zero, det_submatrix_equiv_self]
/-- **Antidiagonal block Pfaffian**: reindexing `fromBlocks 0 X (-Xᵀ) 0` from `Fin k ⊕ Fin k` to
`Fin (k + k)` via `finSumFinEquiv` has Pfaffian `(-1 : R) ^ k.choose 2 * X.det`. -/
theorem evenPfaffian_blockAntiDiag {k : ℕ} (hm : Even (k + k)) (X : Matrix (Fin k) (Fin k) R) :
    evenPfaffian hm (reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (0 : Matrix (Fin k) (Fin k) R) X (-Xᵀ) 0)) =
      (-1 : R) ^ k.choose 2 * X.det := by
  let e : Fin (2 * k) ≃ Fin (k + k) := finCongr (two_mul k)
  let J₀ : Matrix (Fin (k + k)) (Fin (k + k)) R :=
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 1 (-1) 0)
  let P : Matrix (Fin (k + k)) (Fin (k + k)) R :=
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 0 0 X)
  have hJ₀_alt : J₀.IsAlternating :=
    IsAlternating.reindex (M := fromBlocks (0 : Matrix (Fin k) (Fin k) R) 1 (-1) 0)
      (isAlternating_iff.mpr
        ⟨by simp [fromBlocks_transpose, fromBlocks_neg], by rintro (a | a) <;> simp⟩)
      finSumFinEquiv
  have hcong : reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (0 : Matrix (Fin k) (Fin k) R) X (-Xᵀ) 0) = Pᵀ * J₀ * P := by
    have hblk : fromBlocks (0 : Matrix (Fin k) (Fin k) R) X (-Xᵀ) 0 =
        (fromBlocks (1 : Matrix (Fin k) (Fin k) R) 0 0 X)ᵀ *
          fromBlocks (0 : Matrix (Fin k) (Fin k) R) 1 (-1) 0 *
          fromBlocks (1 : Matrix (Fin k) (Fin k) R) 0 0 X := by
      simp [fromBlocks_transpose, fromBlocks_multiply]
    rw [hblk]; simp [P, J₀, reindex_apply, submatrix_mul_equiv, transpose_submatrix]
  have hJ₀_eq : J₀.submatrix e e = splitSymplectic R k := by
    ext i j; rw [splitSymplectic_def]
    simp only [J₀, submatrix_apply, reindex_apply, e, finCongr_apply, Equiv.symm_trans_apply,
      finCongr_symm, Matrix.J, Matrix.fromBlocks_neg, neg_zero, neg_neg]
  have hP_det : P.det = X.det := by rw [det_reindex_self, det_fromBlocks_zero₂₁, det_one, one_mul]
  rw [hcong, evenPfaffian_congr hm hJ₀_alt P, hP_det,
    evenPfaffian_eq_of_strictMono hm J₀ (f := e) (fun _ _ h ↦ h) (two_mul k).symm,
    hJ₀_eq, pfaffian_splitSymplectic, mul_comm]

end EvenPfaffian

/-! ### 3. Column Submatrices, Concatenations, and Bordered Matrices -/

section SubColsAndPrepend

/-- Column submatrix `A^I` of `A : Matrix α (Fin n) R` on a `k`-subset `I` in increasing order. -/
def subCols {α : Type*} {n k : ℕ} {R : Type*} (A : Matrix α (Fin n) R)
    (I : Set.powersetCard (Fin n) k) : Matrix α (Fin k) R :=
  Matrix.of fun i j ↦ A i (I.val.orderEmbOfFin I.prop j)
theorem subCols_def {α : Type*} {n k : ℕ} {R : Type*} (A : Matrix α (Fin n) R)
    (I : Set.powersetCard (Fin n) k) :
    subCols A I = Matrix.of fun i j ↦ A i (I.val.orderEmbOfFin I.prop j) := rfl
@[simp, grind =]
theorem subCols_apply {α : Type*} {n k : ℕ} {R : Type*} (A : Matrix α (Fin n) R)
    (I : Set.powersetCard (Fin n) k) (i : α) (j : Fin k) :
    subCols A I i j = A i (I.val.orderEmbOfFin I.prop j) := rfl
@[simp]
theorem map_subCols {α : Type*} {n k : ℕ} {R S : Type*} (f : R → S) (A : Matrix α (Fin n) R)
    (I : Set.powersetCard (Fin n) k) : (subCols A I).map f = subCols (A.map f) I := rfl

/-- Horizontal concatenation `A^I B^J` of `A^I` and `B^J` into an `m × m` matrix (`p + q = m`). -/
def colConcat {m n p q : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin n) R)
    (I : Set.powersetCard (Fin n) p) (J : Set.powersetCard (Fin n) q) (hpq : p + q = m) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i (c : Fin m) ↦
    if hc : c.1 < p then A i (I.val.orderEmbOfFin I.prop ⟨c.1, hc⟩)
    else B i (J.val.orderEmbOfFin J.prop ⟨c.1 - p, by omega⟩)
theorem colConcat_def {m n p q : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin n) R)
    (I : Set.powersetCard (Fin n) p) (J : Set.powersetCard (Fin n) q) (hpq : p + q = m) :
    colConcat A B I J hpq = Matrix.of fun i (c : Fin m) ↦
      if hc : c.1 < p then A i (I.val.orderEmbOfFin I.prop ⟨c.1, hc⟩)
      else B i (J.val.orderEmbOfFin J.prop ⟨c.1 - p, by omega⟩) := rfl
@[simp, grind =]
theorem colConcat_apply {m n p q : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin n) R)
    (I : Set.powersetCard (Fin n) p) (J : Set.powersetCard (Fin n) q) (hpq : p + q = m)
    (i c : Fin m) :
    colConcat A B I J hpq i c =
      if hc : c.1 < p then A i (I.val.orderEmbOfFin I.prop ⟨c.1, hc⟩)
      else B i (J.val.orderEmbOfFin J.prop ⟨c.1 - p, by omega⟩) := rfl
theorem colConcat_apply_castAdd {m n p q : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin n) R)
    (I : Set.powersetCard (Fin n) p) (J : Set.powersetCard (Fin n) q) (hpq : p + q = m)
    (i : Fin m) (a : Fin p) :
    colConcat A B I J hpq i (Fin.cast hpq (Fin.castAdd q a)) = subCols A I i a := by simp [a.isLt]
theorem colConcat_apply_natAdd {m n p q : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin n) R)
    (I : Set.powersetCard (Fin n) p) (J : Set.powersetCard (Fin n) q) (hpq : p + q = m)
    (i : Fin m) (b : Fin q) :
    colConcat A B I J hpq i (Fin.cast hpq (Fin.natAdd p b)) = subCols B J i b := by
  simp [show ¬ (p + (b : ℕ) < p) by omega]
@[simp]
theorem map_colConcat {m n p q : ℕ} {R S : Type*} (f : R → S)
    (A B : Matrix (Fin m) (Fin n) R) (I : Set.powersetCard (Fin n) p)
    (J : Set.powersetCard (Fin n) q) (hpq : p + q = m) :
    (colConcat A B I J hpq).map f = colConcat (A.map f) (B.map f) I J hpq := by
  ext i c; simp only [Matrix.map_apply, colConcat_apply]; split_ifs <;> rfl

/-- Prepends a column `𝟏` of all `1`s to an `(l + 1) × l` matrix `M`, forming `(𝟏 M)`. -/
def prependOnesCol {l : ℕ} {R : Type*} [One R] (M : Matrix (Fin (l + 1)) (Fin l) R) :
    Matrix (Fin (l + 1)) (Fin (l + 1)) R :=
  Matrix.of fun i j ↦ Fin.cases 1 (M i) j
theorem prependOnesCol_def {l : ℕ} {R : Type*} [One R] (M : Matrix (Fin (l + 1)) (Fin l) R) :
    prependOnesCol M = Matrix.of fun i j ↦ Fin.cases 1 (M i) j := rfl
@[simp, grind =]
theorem prependOnesCol_apply_zero {l : ℕ} {R : Type*} [One R]
    (M : Matrix (Fin (l + 1)) (Fin l) R) (i : Fin (l + 1)) : prependOnesCol M i 0 = 1 := rfl
@[simp, grind =]
theorem prependOnesCol_apply_succ {l : ℕ} {R : Type*} [One R]
    (M : Matrix (Fin (l + 1)) (Fin l) R) (i : Fin (l + 1)) (j : Fin l) :
    prependOnesCol M i j.succ = M i j := rfl
@[simp]
theorem map_prependOnesCol {l : ℕ} {R S F : Type*} [One R] [One S] [FunLike F R S]
    [OneHomClass F R S] (f : F) (M : Matrix (Fin (l + 1)) (Fin l) R) :
    (prependOnesCol M).map f = prependOnesCol (M.map f) := by
  ext i j; cases j using Fin.cases <;> simp

/-- **Laplace expansion of `det (𝟏 M)` along column `0`**:
`det (prependOnesCol M) = ∑ i : Fin (l + 1), (-1) ^ i * det (M.submatrix i.succAbove id)`. -/
theorem det_prependOnesCol_eq_sum {l : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (l + 1)) (Fin l) R) :
    (prependOnesCol M).det =
      ∑ i : Fin (l + 1), (-1 : R) ^ (i : ℕ) * (M.submatrix i.succAbove id).det := by
  rw [det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [prependOnesCol_apply_zero, mul_one]; congr 2

private lemma det_prependOnesCol_neg {l : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (l + 1)) (Fin l) R) :
    (prependOnesCol (-M)).det = (-1 : R) ^ l * (prependOnesCol M).det := by
  rw [det_prependOnesCol_eq_sum, det_prependOnesCol_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (-M).submatrix i.succAbove id = -(M.submatrix i.succAbove id) from rfl, det_neg,
    Fintype.card_fin]; ring

private lemma det_prependOnesCol_allOnesMatrix_sub {l : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (l + 1)) (Fin l) R) :
    (prependOnesCol (allOnesMatrix (l + 1) l R - M)).det =
      (-1 : R) ^ l * (prependOnesCol M).det := by
  let T : Matrix (Fin (l + 1)) (Fin (l + 1)) R := Matrix.of fun a b ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ -1) b)
      (fun r ↦ Fin.cases 0 (fun c ↦ if r = c then 1 else 0) b) a
  have hT_upper : T.IsUpperTriangular := fun a b hab ↦ by
    cases a using Fin.cases with
    | zero => cases b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _) | succ b => simp at hab
    | succ a => cases b using Fin.cases with
      | zero => simp [T]
      | succ b =>
        have hne : a ≠ b := fun h ↦ by subst h; exact absurd hab (lt_irrefl _)
        simp [T, hne]
  have hT_det : T.det = 1 := by
    rw [det_of_isUpperTriangular hT_upper]
    exact Finset.prod_eq_one fun a _ ↦ by cases a using Fin.cases <;> simp [T]
  have hmul : prependOnesCol (allOnesMatrix (l + 1) l R - M) * T = prependOnesCol (-M) := by
    ext i b; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    cases b using Fin.cases with
    | zero =>
      simp only [prependOnesCol_apply_zero, Fin.cases_zero, mul_one, T, of_apply,
        Fin.cases_succ, mul_zero, Finset.sum_const_zero, add_zero]
    | succ b =>
      simp only [prependOnesCol_apply_zero, Fin.cases_zero, T, of_apply, Fin.cases_succ,
        prependOnesCol_apply_succ, Matrix.sub_apply, allOnesMatrix_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.neg_apply]
      ring
  have hdet := congrArg Matrix.det hmul
  rw [det_mul, hT_det, mul_one] at hdet; rw [hdet, det_prependOnesCol_neg]

end SubColsAndPrepend

/-! ### 4. Minor-Sum Polynomials `f_{A,B}`, `f_A`, and `g_{A,B}` -/

section MinorSums

variable {m n : ℕ} {R : Type*} [CommRing R]

/-- The even-size minor sum `f_{A,B}(X)`:
`∑_{I,J} det X_{I,J} * det (A^I B^J)` over `(m / 2)`-subsets `I, J ⊆ Fin n`. -/
noncomputable def minorSumF (A B : Matrix (Fin m) (Fin n) R) (X : Matrix (Fin n) (Fin n) R)
    (hm : Even m) : R :=
  ∑ I : Set.powersetCard (Fin n) (m / 2), ∑ J : Set.powersetCard (Fin n) (m / 2),
    (X.submatrix (I.val.orderEmbOfFin I.prop) (J.val.orderEmbOfFin J.prop)).det *
      (colConcat A B I J (by obtain ⟨k, rfl⟩ := hm; omega)).det
theorem minorSumF_def (A B : Matrix (Fin m) (Fin n) R) (X : Matrix (Fin n) (Fin n) R)
    (hm : Even m) : minorSumF A B X hm = ∑ I : Set.powersetCard (Fin n) (m / 2),
      ∑ J : Set.powersetCard (Fin n) (m / 2),
        (X.submatrix (I.val.orderEmbOfFin I.prop) (J.val.orderEmbOfFin J.prop)).det *
          (colConcat A B I J (by obtain ⟨k, rfl⟩ := hm; omega)).det := rfl

/-- The symmetric specialization `f_A(X) = f_{A,A}(X)`. -/
noncomputable def symMinorSumF (A : Matrix (Fin m) (Fin n) R) (X : Matrix (Fin n) (Fin n) R)
    (hm : Even m) : R := minorSumF A A X hm
@[simp, grind =]
theorem symMinorSumF_def (A : Matrix (Fin m) (Fin n) R) (X : Matrix (Fin n) (Fin n) R)
    (hm : Even m) : symMinorSumF A X hm = minorSumF A A X hm := rfl

/-- The odd-size minor sum `g_{A,B}(X)`:
`∑_{I,J} det (𝟏 X_{I,J}) * det (A^I B^J)` over `((m - 1) / 2 + 1)`-subsets `I` and
`((m - 1) / 2)`-subsets `J` of `Fin n`. -/
noncomputable def minorSumG (A B : Matrix (Fin m) (Fin n) R) (X : Matrix (Fin n) (Fin n) R)
    (hm : Odd m) : R :=
  ∑ I : Set.powersetCard (Fin n) ((m - 1) / 2 + 1),
    ∑ J : Set.powersetCard (Fin n) ((m - 1) / 2),
      (prependOnesCol (X.submatrix (I.val.orderEmbOfFin I.prop) (J.val.orderEmbOfFin J.prop))).det *
        (colConcat A B I J (by obtain ⟨k, rfl⟩ := hm; omega)).det
theorem minorSumG_def (A B : Matrix (Fin m) (Fin n) R) (X : Matrix (Fin n) (Fin n) R)
    (hm : Odd m) : minorSumG A B X hm = ∑ I : Set.powersetCard (Fin n) ((m - 1) / 2 + 1),
      ∑ J : Set.powersetCard (Fin n) ((m - 1) / 2),
        (prependOnesCol
            (X.submatrix (I.val.orderEmbOfFin I.prop) (J.val.orderEmbOfFin J.prop))).det *
          (colConcat A B I J (by obtain ⟨k, rfl⟩ := hm; omega)).det := rfl

@[simp]
theorem map_minorSumF {S : Type*} [CommRing S] (φ : R →+* S)
    (A B : Matrix (Fin m) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) (hm : Even m) :
    φ (minorSumF A B X hm) = minorSumF (A.map φ) (B.map φ) (X.map φ) hm := by
  simp only [minorSumF_def, map_sum, map_mul, RingHom.map_det, RingHom.mapMatrix_apply,
    submatrix_map, map_colConcat]
/-- Base change commutes with `symMinorSumF`. -/
theorem map_symMinorSumF {S : Type*} [CommRing S] (φ : R →+* S)
    (A : Matrix (Fin m) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) (hm : Even m) :
    φ (symMinorSumF A X hm) = symMinorSumF (A.map φ) (X.map φ) hm := map_minorSumF φ A A X hm
@[simp]
theorem map_minorSumG {S : Type*} [CommRing S] (φ : R →+* S)
    (A B : Matrix (Fin m) (Fin n) R) (X : Matrix (Fin n) (Fin n) R) (hm : Odd m) :
    φ (minorSumG A B X hm) = minorSumG (A.map φ) (B.map φ) (X.map φ) hm := by
  simp only [minorSumG_def, map_sum, map_mul, RingHom.map_det, RingHom.mapMatrix_apply,
    map_prependOnesCol, submatrix_map, map_colConcat]

/-- Complement sign identity for `minorSumG`:
`g_{B,A}(𝒥 - Xᵀ) = (-1) ^ ((m - 1) / 2) * g_{B,A}(Xᵀ)`. -/
theorem minorSumG_allOnes_sub_transpose (B A : Matrix (Fin m) (Fin n) R)
    (X : Matrix (Fin n) (Fin n) R) (hm : Odd m) :
    minorSumG B A (allOnesMatrix n n R - Xᵀ) hm =
      (-1 : R) ^ ((m - 1) / 2) * minorSumG B A Xᵀ hm := by
  simp only [minorSumG_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
  have hsub : (allOnesMatrix n n R - Xᵀ).submatrix (I.val.orderEmbOfFin I.prop)
      (J.val.orderEmbOfFin J.prop) = allOnesMatrix ((m - 1) / 2 + 1) ((m - 1) / 2) R -
        Xᵀ.submatrix (I.val.orderEmbOfFin I.prop) (J.val.orderEmbOfFin J.prop) := by ext r c; simp
  rw [hsub, det_prependOnesCol_allOnesMatrix_sub]; ring

end MinorSums

/-! ### 5. Interlacing Chains, Alternating-Column Matrices, and Shuffle Bijections -/

section InterlacingChains

/-- Weak-then-strict interlacing chain `idx 0 ≤ idx 1 < idx 2 ≤ idx 3 < ⋯`. -/
def IsWeakStrictChain {m n : ℕ} (idx : Fin m → Fin n) : Prop :=
  ∀ (c : Fin m) (hc : c.1 + 1 < m),
    if Even c.1 then idx c ≤ idx ⟨c.1 + 1, hc⟩ else idx c < idx ⟨c.1 + 1, hc⟩
theorem isWeakStrictChain_def {m n : ℕ} (idx : Fin m → Fin n) :
    IsWeakStrictChain idx = (∀ (c : Fin m) (hc : c.1 + 1 < m),
      if Even c.1 then idx c ≤ idx ⟨c.1 + 1, hc⟩ else idx c < idx ⟨c.1 + 1, hc⟩) := rfl
@[simp, grind =]
theorem isWeakStrictChain_iff {m n : ℕ} {idx : Fin m → Fin n} :
    IsWeakStrictChain idx ↔ ∀ (c : Fin m) (hc : c.1 + 1 < m),
      if Even c.1 then idx c ≤ idx ⟨c.1 + 1, hc⟩ else idx c < idx ⟨c.1 + 1, hc⟩ := Iff.rfl
instance instDecidablePredIsWeakStrictChain {m n : ℕ} :
    DecidablePred (IsWeakStrictChain (m := m) (n := n)) := fun idx ↦ by
  rw [isWeakStrictChain_def]; infer_instance

/-- Strict-then-weak interlacing chain `idx 0 < idx 1 ≤ idx 2 < idx 3 ≤ ⋯`. -/
def IsStrictWeakChain {m n : ℕ} (idx : Fin m → Fin n) : Prop :=
  ∀ (c : Fin m) (hc : c.1 + 1 < m),
    if Even c.1 then idx c < idx ⟨c.1 + 1, hc⟩ else idx c ≤ idx ⟨c.1 + 1, hc⟩
theorem isStrictWeakChain_def {m n : ℕ} (idx : Fin m → Fin n) :
    IsStrictWeakChain idx = (∀ (c : Fin m) (hc : c.1 + 1 < m),
      if Even c.1 then idx c < idx ⟨c.1 + 1, hc⟩ else idx c ≤ idx ⟨c.1 + 1, hc⟩) := rfl
@[simp, grind =]
theorem isStrictWeakChain_iff {m n : ℕ} {idx : Fin m → Fin n} :
    IsStrictWeakChain idx ↔ ∀ (c : Fin m) (hc : c.1 + 1 < m),
      if Even c.1 then idx c < idx ⟨c.1 + 1, hc⟩ else idx c ≤ idx ⟨c.1 + 1, hc⟩ := Iff.rfl
instance instDecidablePredIsStrictWeakChain {m n : ℕ} :
    DecidablePred (IsStrictWeakChain (m := m) (n := n)) := fun idx ↦ by
  rw [isStrictWeakChain_def]; infer_instance

/-- Alternating-column matrix `A^{idx 0} B^{idx 1} A^{idx 2} B^{idx 3} ⋯`. -/
def altCols {m n : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin n) R) (idx : Fin m → Fin n) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun r c ↦ if Even c.1 then A r (idx c) else B r (idx c)
theorem altCols_def {m n : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin n) R) (idx : Fin m → Fin n) :
    altCols A B idx = Matrix.of fun r c ↦ if Even c.1 then A r (idx c) else B r (idx c) := rfl
@[simp, grind =]
theorem altCols_apply {m n : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin n) R) (idx : Fin m → Fin n)
    (r c : Fin m) : altCols A B idx r c = if Even c.1 then A r (idx c) else B r (idx c) := rfl
@[simp]
theorem map_altCols {m n : ℕ} {R S : Type*} (f : R → S) (A B : Matrix (Fin m) (Fin n) R)
    (idx : Fin m → Fin n) : (altCols A B idx).map f = altCols (A.map f) (B.map f) idx := by
  ext r c; simp only [Matrix.map_apply, altCols_apply]; split_ifs <;> rfl

/-- Weak-strict interlacing predicate on `(I, J)`: `i_0 ≤ j_0 < i_1 ≤ j_1 < ⋯`. -/
def IsWeakStrictPair {n p q : ℕ} (I : Set.powersetCard (Fin n) p)
    (J : Set.powersetCard (Fin n) q) : Prop :=
  (∀ (r : Fin q) (hr : r.1 < p),
    I.val.orderEmbOfFin I.prop ⟨r.1, hr⟩ ≤ J.val.orderEmbOfFin J.prop r) ∧
  (∀ (r : Fin q) (hr : r.1 + 1 < p),
    J.val.orderEmbOfFin J.prop r < I.val.orderEmbOfFin I.prop ⟨r.1 + 1, hr⟩)
theorem isWeakStrictPair_def {n p q : ℕ} (I : Set.powersetCard (Fin n) p)
    (J : Set.powersetCard (Fin n) q) :
    IsWeakStrictPair I J = ((∀ (r : Fin q) (hr : r.1 < p),
      I.val.orderEmbOfFin I.prop ⟨r.1, hr⟩ ≤ J.val.orderEmbOfFin J.prop r) ∧
      (∀ (r : Fin q) (hr : r.1 + 1 < p),
        J.val.orderEmbOfFin J.prop r < I.val.orderEmbOfFin I.prop ⟨r.1 + 1, hr⟩)) := rfl
@[simp, grind =]
theorem isWeakStrictPair_iff {n p q : ℕ} {I : Set.powersetCard (Fin n) p}
    {J : Set.powersetCard (Fin n) q} :
    IsWeakStrictPair I J ↔ (∀ (r : Fin q) (hr : r.1 < p),
      I.val.orderEmbOfFin I.prop ⟨r.1, hr⟩ ≤ J.val.orderEmbOfFin J.prop r) ∧
      (∀ (r : Fin q) (hr : r.1 + 1 < p),
        J.val.orderEmbOfFin J.prop r < I.val.orderEmbOfFin I.prop ⟨r.1 + 1, hr⟩) := Iff.rfl
instance instDecidableIsWeakStrictPair {n p q : ℕ} (I : Set.powersetCard (Fin n) p)
    (J : Set.powersetCard (Fin n) q) : Decidable (IsWeakStrictPair I J) := by
  rw [isWeakStrictPair_def]; infer_instance

/-- Strict-weak interlacing predicate on `(I, J)`: `i_0 < j_0 ≤ i_1 < j_1 ≤ ⋯`. -/
def IsStrictWeakPair {n p q : ℕ} (I : Set.powersetCard (Fin n) p)
    (J : Set.powersetCard (Fin n) q) : Prop :=
  (∀ (r : Fin q) (hr : r.1 < p),
    I.val.orderEmbOfFin I.prop ⟨r.1, hr⟩ < J.val.orderEmbOfFin J.prop r) ∧
  (∀ (r : Fin q) (hr : r.1 + 1 < p),
    J.val.orderEmbOfFin J.prop r ≤ I.val.orderEmbOfFin I.prop ⟨r.1 + 1, hr⟩)
theorem isStrictWeakPair_def {n p q : ℕ} (I : Set.powersetCard (Fin n) p)
    (J : Set.powersetCard (Fin n) q) :
    IsStrictWeakPair I J = ((∀ (r : Fin q) (hr : r.1 < p),
      I.val.orderEmbOfFin I.prop ⟨r.1, hr⟩ < J.val.orderEmbOfFin J.prop r) ∧
      (∀ (r : Fin q) (hr : r.1 + 1 < p),
        J.val.orderEmbOfFin J.prop r ≤ I.val.orderEmbOfFin I.prop ⟨r.1 + 1, hr⟩)) := rfl
@[simp, grind =]
theorem isStrictWeakPair_iff {n p q : ℕ} {I : Set.powersetCard (Fin n) p}
    {J : Set.powersetCard (Fin n) q} :
    IsStrictWeakPair I J ↔ (∀ (r : Fin q) (hr : r.1 < p),
      I.val.orderEmbOfFin I.prop ⟨r.1, hr⟩ < J.val.orderEmbOfFin J.prop r) ∧
      (∀ (r : Fin q) (hr : r.1 + 1 < p),
        J.val.orderEmbOfFin J.prop r ≤ I.val.orderEmbOfFin I.prop ⟨r.1 + 1, hr⟩) := Iff.rfl
instance instDecidableIsStrictWeakPair {n p q : ℕ} (I : Set.powersetCard (Fin n) p)
    (J : Set.powersetCard (Fin n) q) : Decidable (IsStrictWeakPair I J) := by
  rw [isStrictWeakPair_def]; infer_instance

/-- Interleaves the increasing enumerations of `I` and `J` into `Fin m → Fin n` (`p + q = m`,
`q ≤ p ≤ q + 1`). -/
def interleavePair {m n p q : ℕ} (hpq : p + q = m) (hqp : q ≤ p) (hpq1 : p ≤ q + 1)
    (I : Set.powersetCard (Fin n) p) (J : Set.powersetCard (Fin n) q) : Fin m → Fin n := fun c ↦
  if hc : Even c.1 then
    I.val.orderEmbOfFin I.prop ⟨c.1 / 2, by obtain ⟨t, ht⟩ := hc; have := c.isLt; omega⟩
  else J.val.orderEmbOfFin J.prop ⟨c.1 / 2, by
    rw [Nat.not_even_iff_odd] at hc; obtain ⟨t, ht⟩ := hc; have := c.isLt; omega⟩
theorem interleavePair_def {m n p q : ℕ} (hpq : p + q = m) (hqp : q ≤ p) (hpq1 : p ≤ q + 1)
    (I : Set.powersetCard (Fin n) p) (J : Set.powersetCard (Fin n) q) :
    interleavePair hpq hqp hpq1 I J = fun c ↦
      if hc : Even c.1 then
        I.val.orderEmbOfFin I.prop ⟨c.1 / 2, by obtain ⟨t, ht⟩ := hc; have := c.isLt; omega⟩
      else J.val.orderEmbOfFin J.prop ⟨c.1 / 2, by
        rw [Nat.not_even_iff_odd] at hc; obtain ⟨t, ht⟩ := hc; have := c.isLt; omega⟩ := rfl
@[simp, grind =]
theorem interleavePair_even {m n p q : ℕ} (hpq : p + q = m) (hqp : q ≤ p) (hpq1 : p ≤ q + 1)
    (I : Set.powersetCard (Fin n) p) (J : Set.powersetCard (Fin n) q) (r : Fin p) :
    interleavePair hpq hqp hpq1 I J ⟨2 * r.1, by have := r.isLt; omega⟩ =
      I.val.orderEmbOfFin I.prop r := by
  have hev : Even (2 * r.1) := ⟨r.1, by omega⟩
  simp only [interleavePair_def, hev, ↓reduceDIte]; congr 1; ext; simp
@[simp, grind =]
theorem interleavePair_odd {m n p q : ℕ} (hpq : p + q = m) (hqp : q ≤ p) (hpq1 : p ≤ q + 1)
    (I : Set.powersetCard (Fin n) p) (J : Set.powersetCard (Fin n) q) (s : Fin q) :
    interleavePair hpq hqp hpq1 I J ⟨2 * s.1 + 1, by have := s.isLt; omega⟩ =
      J.val.orderEmbOfFin J.prop s := by
  have hodd : ¬ Even (2 * s.1 + 1) := Nat.not_even_bit1 s.1
  simp only [interleavePair_def, hodd, ↓reduceDIte]; congr 1; ext; simp; omega

/-- Strict monotonicity of the even and odd subsequences of an alternating `(R₁, R₂)` chain. -/
theorem chain_step_mono {m n p q : ℕ} (hpq : p + q = m) (hqp : q ≤ p) (hpq1 : p ≤ q + 1)
    {R₁ R₂ : Fin n → Fin n → Prop} {idx : Fin m → Fin n}
    (hidx : ∀ (c : Fin m) (hc : c.1 + 1 < m),
      if Even c.1 then R₁ (idx c) (idx ⟨c.1 + 1, hc⟩) else R₂ (idx c) (idx ⟨c.1 + 1, hc⟩))
    (h12 : ∀ {a b c : Fin n}, R₁ a b → R₂ b c → a < c)
    (h21 : ∀ {a b c : Fin n}, R₂ a b → R₁ b c → a < c) :
    StrictMono (fun r : Fin p ↦ idx ⟨2 * r.1, by have := r.isLt; omega⟩) ∧
      StrictMono (fun s : Fin q ↦ idx ⟨2 * s.1 + 1, by have := s.isLt; omega⟩) := by
  have mkMono {k : ℕ} {f : Fin k → Fin n}
      (hs : ∀ (i : Fin k) (hi : i.1 + 1 < k), f i < f ⟨i.1 + 1, hi⟩) : StrictMono f := by
    intro a b hab
    have hrec : ∀ (d : ℕ) (a : Fin k) (hd : a.1 + d + 1 < k), f a < f ⟨a.1 + d + 1, hd⟩ := by
      intro d; induction d with
      | zero => intro a hd; exact hs a hd
      | succ d ih =>
        intro a hd; have hd' : a.1 + d + 1 < k := by omega
        exact lt_trans (ih a hd') (by simpa [Nat.add_assoc] using hs ⟨a.1 + d + 1, hd'⟩ hd)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (hab : a.1 < b.1)
    have hb : a.1 + d + 1 < k := by rw [← hd]; exact b.isLt
    rw [show b = ⟨a.1 + d + 1, hb⟩ from Fin.ext (by omega)]; exact hrec d a hb
  refine ⟨mkMono fun r hr ↦ ?_, mkMono fun s hs ↦ ?_⟩
  · have hr1 : 2 * r.1 + 1 < m := by omega
    have h1 := hidx ⟨2 * r.1, by have := r.isLt; omega⟩ hr1
    have h2 := hidx ⟨2 * r.1 + 1, hr1⟩ (by dsimp; omega)
    simp only [even_two, Even.mul_right, ↓reduceIte, Nat.not_even_bit1] at h1 h2
    exact h12 h1 h2
  · have hs1 : (2 * s.1 + 1) + 1 < m := by have := s.isLt; omega
    have h1 := hidx ⟨2 * s.1 + 1, by have := s.isLt; omega⟩ hs1
    have h2 := hidx ⟨2 * s.1 + 2, hs1⟩ (by dsimp; omega)
    simp only [Nat.not_even_bit1, ↓reduceIte, show Even (2 * s.1 + 2) from ⟨s.1 + 1, by omega⟩]
      at h1 h2
    exact h21 h1 h2

/-- Characterization of alternating `(R₁, R₂)` chain conditions on `interleavePair`. -/
theorem altChain_interleavePair_iff {m n p q : ℕ} (hpq : p + q = m) (hqp : q ≤ p)
    (hpq1 : p ≤ q + 1) {R₁ R₂ : Fin n → Fin n → Prop}
    (I : Set.powersetCard (Fin n) p) (J : Set.powersetCard (Fin n) q) :
    (∀ (c : Fin m) (hc : c.1 + 1 < m),
      if Even c.1 then R₁ (interleavePair hpq hqp hpq1 I J c)
          (interleavePair hpq hqp hpq1 I J ⟨c.1 + 1, hc⟩)
      else R₂ (interleavePair hpq hqp hpq1 I J c)
          (interleavePair hpq hqp hpq1 I J ⟨c.1 + 1, hc⟩)) ↔
      (∀ (r : Fin q) (hr : r.1 < p),
        R₁ (I.val.orderEmbOfFin I.prop ⟨r.1, hr⟩) (J.val.orderEmbOfFin J.prop r)) ∧
      (∀ (r : Fin q) (hr : r.1 + 1 < p),
        R₂ (J.val.orderEmbOfFin J.prop r) (I.val.orderEmbOfFin I.prop ⟨r.1 + 1, hr⟩)) := by
  constructor
  · intro h; refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · have hrlt := r.isLt; have h1 := h ⟨2 * r.1, by omega⟩ (by dsimp; omega)
      simp only [even_two, Even.mul_right, ↓reduceIte] at h1
      simpa [interleavePair_even hpq hqp hpq1 I J ⟨r.1, hr⟩,
        interleavePair_odd hpq hqp hpq1 I J r] using h1
    · have hrlt := r.isLt; have h1 := h ⟨2 * r.1 + 1, by omega⟩ (by dsimp; omega)
      simp only [Nat.not_even_bit1, ↓reduceIte] at h1
      have hcast : (⟨(⟨2 * r.1 + 1, by omega⟩ : Fin m).1 + 1, by dsimp; omega⟩ : Fin m) =
          ⟨2 * (r.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [interleavePair_odd hpq hqp hpq1 I J r, hcast,
        interleavePair_even hpq hqp hpq1 I J ⟨r.1 + 1, hr⟩] at h1
      exact h1
  · rintro ⟨h1, h2⟩ c hc
    by_cases hev : Even c.1
    · rw [ite_eq_left hev]; obtain ⟨t, ht⟩ := hev
      have htq : t < q := by have := hc; omega
      have hL : interleavePair hpq hqp hpq1 I J c = I.val.orderEmbOfFin I.prop ⟨t, by omega⟩ := by
        simp only [interleavePair_def, show Even c.1 from ⟨t, ht⟩, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      have hnot : ¬ Even (c.1 + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨t, by omega⟩
      have hR : interleavePair hpq hqp hpq1 I J ⟨c.1 + 1, hc⟩ =
          J.val.orderEmbOfFin J.prop ⟨t, htq⟩ := by
        simp only [interleavePair_def, hnot, ↓reduceDIte]; congr 1; ext; dsimp; omega
      rw [hL, hR]; exact h1 ⟨t, htq⟩ (by omega)
    · rw [ite_eq_right hev]; rw [Nat.not_even_iff_odd] at hev; obtain ⟨t, ht⟩ := hev
      have htq : t < q := by have := hc; omega
      have htp1 : t + 1 < p := by have := hc; omega
      have hL : interleavePair hpq hqp hpq1 I J c = J.val.orderEmbOfFin J.prop ⟨t, htq⟩ := by
        simp only [interleavePair_def, Nat.not_even_iff_odd.mpr ⟨t, ht⟩, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      have hR : interleavePair hpq hqp hpq1 I J ⟨c.1 + 1, hc⟩ =
          I.val.orderEmbOfFin I.prop ⟨t + 1, htp1⟩ := by
        simp only [interleavePair_def, show Even (c.1 + 1) from ⟨t + 1, by omega⟩, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      rw [hL, hR]; exact h2 ⟨t, htq⟩ htp1

/-- Parametric bijection between alternating `(R₁, R₂)` chains and `(I, J)` pairs of
`Set.powersetCard (Fin n)`. -/
noncomputable def altChainEquiv {m n p q : ℕ} (hpq : p + q = m) (hqp : q ≤ p) (hpq1 : p ≤ q + 1)
    {R₁ R₂ : Fin n → Fin n → Prop}
    (h12 : ∀ {a b c : Fin n}, R₁ a b → R₂ b c → a < c)
    (h21 : ∀ {a b c : Fin n}, R₂ a b → R₁ b c → a < c) :
    {idx : Fin m → Fin n // ∀ (c : Fin m) (hc : c.1 + 1 < m),
      if Even c.1 then R₁ (idx c) (idx ⟨c.1 + 1, hc⟩) else R₂ (idx c) (idx ⟨c.1 + 1, hc⟩)} ≃
      {pIJ : Set.powersetCard (Fin n) p × Set.powersetCard (Fin n) q //
        (∀ (r : Fin q) (hr : r.1 < p), R₁ (pIJ.1.val.orderEmbOfFin pIJ.1.prop ⟨r.1, hr⟩)
          (pIJ.2.val.orderEmbOfFin pIJ.2.prop r)) ∧
        (∀ (r : Fin q) (hr : r.1 + 1 < p), R₂ (pIJ.2.val.orderEmbOfFin pIJ.2.prop r)
          (pIJ.1.val.orderEmbOfFin pIJ.1.prop ⟨r.1 + 1, hr⟩))} where
  toFun idx :=
    ⟨(Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono _
        (chain_step_mono hpq hqp hpq1 idx.2 h12 h21).1),
      Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono _
        (chain_step_mono hpq hqp hpq1 idx.2 h12 h21).2)), by
        refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
        · have hrlt := r.isLt
          simpa [← Set.powersetCard.ofFinEmbEquiv_symm_apply, even_two, Even.mul_right] using
            idx.2 ⟨2 * r.1, by omega⟩ (by dsimp; omega)
        · have hrlt := r.isLt
          have hstep := idx.2 ⟨2 * r.1 + 1, by omega⟩ (by dsimp; omega)
          simp only [Nat.not_even_bit1, ↓reduceIte] at hstep
          have hcast : (⟨(⟨2 * r.1 + 1, by omega⟩ : Fin m).1 + 1, by dsimp; omega⟩ : Fin m) =
              ⟨2 * (r.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          simpa [← Set.powersetCard.ofFinEmbEquiv_symm_apply, hcast] using hstep⟩
  invFun pIJ := ⟨interleavePair hpq hqp hpq1 pIJ.1.1 pIJ.1.2,
    (altChain_interleavePair_iff hpq hqp hpq1 pIJ.1.1 pIJ.1.2).mpr pIJ.2⟩
  left_inv idx := Subtype.ext <| funext fun c ↦ by
    dsimp only; by_cases hev : Even c.1
    · obtain ⟨t, ht⟩ := hev
      rw [show c = ⟨2 * t, by have := c.isLt; omega⟩ from Fin.ext (by dsimp; omega),
        interleavePair_even hpq hqp hpq1 _ _ ⟨t, by have := c.isLt; omega⟩]
      simp [← Set.powersetCard.ofFinEmbEquiv_symm_apply]
    · rw [Nat.not_even_iff_odd] at hev; obtain ⟨t, ht⟩ := hev
      rw [show c = ⟨2 * t + 1, by have := c.isLt; omega⟩ from Fin.ext (by dsimp; omega),
        interleavePair_odd hpq hqp hpq1 _ _ ⟨t, by have := c.isLt; omega⟩]
      simp [← Set.powersetCard.ofFinEmbEquiv_symm_apply]
  right_inv pIJ := Subtype.ext <| Prod.ext
    (Set.powersetCard.ofFinEmbEquiv.symm.injective <| by
      ext r; simp [Set.powersetCard.ofFinEmbEquiv_symm_apply, interleavePair_even])
    (Set.powersetCard.ofFinEmbEquiv.symm.injective <| by
      ext s; simp [Set.powersetCard.ofFinEmbEquiv_symm_apply, interleavePair_odd])

/-- Order-preserving bijection between weak-strict chains and `IsWeakStrictPair` pairs `(I, J)`.
-/
noncomputable def weakStrictChainEquiv {m n p q : ℕ} (hpq : p + q = m) (hqp : q ≤ p)
    (hpq1 : p ≤ q + 1) : {idx : Fin m → Fin n // IsWeakStrictChain idx} ≃
      {pIJ : Set.powersetCard (Fin n) p × Set.powersetCard (Fin n) q //
        IsWeakStrictPair pIJ.1 pIJ.2} :=
  altChainEquiv hpq hqp hpq1 (R₁ := (· ≤ ·)) (R₂ := (· < ·)) lt_of_le_of_lt lt_of_lt_of_le
@[simp]
theorem weakStrictChainEquiv_symm_apply {m n p q : ℕ} (hpq : p + q = m) (hqp : q ≤ p)
    (hpq1 : p ≤ q + 1) (pIJ : {pIJ : Set.powersetCard (Fin n) p ×
      Set.powersetCard (Fin n) q // IsWeakStrictPair pIJ.1 pIJ.2}) :
    ((weakStrictChainEquiv hpq hqp hpq1).symm pIJ).1 =
      interleavePair hpq hqp hpq1 pIJ.1.1 pIJ.1.2 := rfl

/-- Order-preserving bijection between strict-weak chains and `IsStrictWeakPair` pairs `(I, J)`.
-/
noncomputable def strictWeakChainEquiv {m n p q : ℕ} (hpq : p + q = m) (hqp : q ≤ p)
    (hpq1 : p ≤ q + 1) : {idx : Fin m → Fin n // IsStrictWeakChain idx} ≃
      {pIJ : Set.powersetCard (Fin n) p × Set.powersetCard (Fin n) q //
        IsStrictWeakPair pIJ.1 pIJ.2} :=
  altChainEquiv hpq hqp hpq1 (R₁ := (· < ·)) (R₂ := (· ≤ ·)) lt_of_lt_of_le lt_of_le_of_lt
@[simp]
theorem strictWeakChainEquiv_symm_apply {m n p q : ℕ} (hpq : p + q = m) (hqp : q ≤ p)
    (hpq1 : p ≤ q + 1) (pIJ : {pIJ : Set.powersetCard (Fin n) p ×
      Set.powersetCard (Fin n) q // IsStrictWeakPair pIJ.1 pIJ.2}) :
    ((strictWeakChainEquiv hpq hqp hpq1).symm pIJ).1 =
      interleavePair hpq hqp hpq1 pIJ.1.1 pIJ.1.2 := rfl

/-- Column-shuffle permutation mapping alternating column `c : Fin m` to the concatenated column
in `A^I B^J`: `c / 2` if `Even c.1` and `p + c / 2` if `Odd c.1`. -/
def colShufflePerm {m p q : ℕ} (hpq : p + q = m) (hqp : q ≤ p) (hpq1 : p ≤ q + 1) :
    Equiv.Perm (Fin m) where
  toFun c :=
    if hc : Even c.1 then ⟨c.1 / 2, by obtain ⟨t, ht⟩ := hc; have := c.isLt; omega⟩
    else ⟨p + c.1 / 2, by
      rw [Nat.not_even_iff_odd] at hc; obtain ⟨t, ht⟩ := hc; have := c.isLt; omega⟩
  invFun k := if hk : k.1 < p then ⟨2 * k.1, by have := k.isLt; omega⟩
    else ⟨2 * (k.1 - p) + 1, by have := k.isLt; omega⟩
  left_inv c := by
    dsimp only; split_ifs with hc hk₁ hk₂
    · exact Fin.ext (by obtain ⟨t, ht⟩ := hc; dsimp; omega)
    · exfalso; obtain ⟨t, ht⟩ := hc; have := c.isLt; dsimp only at hk₁; omega
    · exfalso; dsimp only at hk₂; omega
    · exact Fin.ext (by rw [Nat.not_even_iff_odd] at hc; obtain ⟨t, ht⟩ := hc; dsimp; omega)
  right_inv k := by
    dsimp only; split_ifs with hk hev₁ hev₂
    · exact Fin.ext (by dsimp; omega)
    · exfalso; exact hev₁ ⟨k.1, by dsimp; omega⟩
    · exfalso; exact Nat.not_even_bit1 (k.1 - p) hev₂
    · exact Fin.ext (by dsimp; omega)

/-- Sign of `colShufflePerm`: equals `(-1 : ℤˣ) ^ p.choose 2`. -/
theorem sign_colShufflePerm {m p q : ℕ} (hpq : p + q = m) (hqp : q ≤ p) (hpq1 : p ≤ q + 1) :
    Equiv.Perm.sign (colShufflePerm hpq hqp hpq1) = (-1 : ℤˣ) ^ p.choose 2 := by
  rw [TauCeti.sign_eq_neg_one_pow_card_inversion, Finset.inversions_univ]
  have hodd_even (x : Fin m × Fin m)
      (hx : x.1 < x.2 ∧ colShufflePerm hpq hqp hpq1 x.2 < colShufflePerm hpq hqp hpq1 x.1) :
      ¬ Even x.1.1 ∧ Even x.2.1 := by
    by_cases h1 : Even x.1.1 <;> by_cases h2 : Even x.2.1
    · exfalso; have hinv := hx.2; have : x.1.1 < x.2.1 := hx.1
      simp only [colShufflePerm, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte, Fin.lt_def] at hinv; omega
    · exfalso; have hinv := hx.2; obtain ⟨t, ht⟩ := h1; have := x.1.isLt
      simp only [colShufflePerm, Equiv.coe_fn_mk, show Even x.1.1 from ⟨t, ht⟩, h2,
        ↓reduceDIte, Fin.lt_def] at hinv; omega
    · exact ⟨h1, h2⟩
    · exfalso; have hinv := hx.2; have : x.1.1 < x.2.1 := hx.1
      simp only [colShufflePerm, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte, Fin.lt_def] at hinv; omega
  have hcard : (Finset.univ.filter fun x : Fin m × Fin m ↦
        x.1 < x.2 ∧ colShufflePerm hpq hqp hpq1 x.2 < colShufflePerm hpq hqp hpq1 x.1).card =
      (Finset.univ.filter fun y : Fin p × Fin p ↦ y.1 < y.2).card := by
    refine Finset.card_bij (fun x _ ↦ (⟨x.1.1 / 2, by have := x.1.isLt; omega⟩,
        ⟨x.2.1 / 2, by have := x.2.isLt; omega⟩)) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
      (fun y hy ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨ho1, he2⟩ := hodd_even x hx; rw [Nat.not_even_iff_odd] at ho1
      obtain ⟨t₁, ht₁⟩ := ho1; obtain ⟨t₂, ht₂⟩ := he2; have : x.1.1 < x.2.1 := hx.1
      change x.1.1 / 2 < x.2.1 / 2; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      obtain ⟨ho1, he1⟩ := hodd_even x₁ hx₁; obtain ⟨ho2, he2⟩ := hodd_even x₂ hx₂
      have hv1 := congrArg (fun p : Fin p × Fin p ↦ p.1.1) heq
      have hv2 := congrArg (fun p : Fin p × Fin p ↦ p.2.1) heq
      rw [Nat.not_even_iff_odd] at ho1 ho2; obtain ⟨t₁, ht₁⟩ := ho1; obtain ⟨t₂, ht₂⟩ := ho2
      obtain ⟨s₁, hs₁⟩ := he1; obtain ⟨s₂, hs₂⟩ := he2
      exact Prod.ext (Fin.ext (by dsimp at hv1; omega)) (Fin.ext (by dsimp at hv2; omega))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hy1 : 2 * y.1.1 + 1 < m := by have := y.2.isLt; have : y.1.1 < y.2.1 := hy; omega
      have hy2 : 2 * y.2.1 < m := by have := y.2.isLt; omega
      refine ⟨(⟨2 * y.1.1 + 1, hy1⟩, ⟨2 * y.2.1, hy2⟩), ?_,
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by change 2 * y.1.1 + 1 < 2 * y.2.1; have : y.1.1 < y.2.1 := hy; omega, ?_⟩
      simp only [colShufflePerm, Equiv.coe_fn_mk, Nat.not_even_bit1 y.1.1,
        show Even (2 * y.2.1) from ⟨y.2.1, by omega⟩, ↓reduceDIte, Fin.lt_def]; omega
  rw [hcard, Fintype.card_product_filter_lt, Fintype.card_fin]

/-- Relating `altCols` on an interleaved `(I, J)` pair to a column permutation of `colConcat`. -/
theorem altCols_interleavePair_eq_submatrix {m n p q : ℕ} {R : Type*}
    (hpq : p + q = m) (hqp : q ≤ p) (hpq1 : p ≤ q + 1)
    (A B : Matrix (Fin m) (Fin n) R) (I : Set.powersetCard (Fin n) p)
    (J : Set.powersetCard (Fin n) q) :
    altCols A B (interleavePair hpq hqp hpq1 I J) =
      (colConcat A B I J hpq).submatrix id (colShufflePerm hpq hqp hpq1) := by
  ext r c; simp only [altCols_apply, submatrix_apply, id_eq, colConcat_apply, colShufflePerm,
    Equiv.coe_fn_mk, interleavePair_def]
  by_cases hc : Even c.1
  · have hc' : c.1 / 2 < p := by obtain ⟨t, ht⟩ := hc; have := c.isLt; omega
    simp [hc, hc']
  · have hc' : ¬ (p + c.1 / 2 < p) := by omega
    simp [hc, hc']

/-- Determinant relation: `det (altCols A B (interleavePair ...))` equals
`(-1)^p.choose 2 * det (colConcat A B I J hpq)`. -/
theorem det_altCols_eq_neg_one_pow_det_colConcat {m n p q : ℕ} {R : Type*} [CommRing R]
    (hpq : p + q = m) (hqp : q ≤ p) (hpq1 : p ≤ q + 1)
    (A B : Matrix (Fin m) (Fin n) R) (I : Set.powersetCard (Fin n) p)
    (J : Set.powersetCard (Fin n) q) :
    (altCols A B (interleavePair hpq hqp hpq1 I J)).det =
      (-1 : R) ^ p.choose 2 * (colConcat A B I J hpq).det := by
  rw [altCols_interleavePair_eq_submatrix, det_permute', sign_colShufflePerm,
    Units.val_pow_eq_pow_val]; simp

/-- Inverse determinant relation:
`det (colConcat A B I J hpq) = (-1) ^ p.choose 2 * det (altCols A B (interleavePair ... I J))`. -/
theorem det_colConcat_eq_neg_one_pow_det_altCols {m n p q : ℕ} {R : Type*} [CommRing R]
    (hpq : p + q = m) (hqp : q ≤ p) (hpq1 : p ≤ q + 1)
    (A B : Matrix (Fin m) (Fin n) R) (I : Set.powersetCard (Fin n) p)
    (J : Set.powersetCard (Fin n) q) :
    (colConcat A B I J hpq).det =
      (-1 : R) ^ p.choose 2 * (altCols A B (interleavePair hpq hqp hpq1 I J)).det := by
  rw [det_altCols_eq_neg_one_pow_det_colConcat, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul]

end InterlacingChains

/-! ### 6. Concrete Non-Vacuity and Separation Checks -/

section ConcreteChecks

/-- Positive and negative `[Nontrivial]` checks for `strictUpperOnes`, `allOnesMatrix`, and
`evenPfaffian` on `2 × 2` matrices. -/
theorem strictUpperOnes_and_evenPfaffian_nontrivial_fin_two
    {R : Type*} [CommRing R] [Nontrivial R] :
    strictUpperOnes 2 R ≠ 0 ∧
      allOnesMatrix 2 2 R - (strictUpperOnes 2 R)ᵀ = strictUpperOnes 2 R + 1 ∧
      evenPfaffian (even_two_mul 1) (upperOnesAlt R 2) = 1 ∧
      evenPfaffian (even_two_mul 1) (upperOnesAlt R 2) ≠ 0 := by
  refine ⟨fun h0 ↦ one_ne_zero (α := R) ?_, allOnesMatrix_sub_strictUpperOnes_transpose 2 R, ?_, ?_⟩
  · have h01 : strictUpperOnes 2 R 0 1 = 0 := by rw [h0]; rfl
    simp [strictUpperOnes_apply] at h01
  · rw [evenPfaffian_eq_pfaffian, ← (isAlternating_upperOnesAlt R (2 * 1)).pfaffian_eq_pfaffian,
      pfaffian_upperOnesAlt]
  · rw [evenPfaffian_eq_pfaffian, ← (isAlternating_upperOnesAlt R (2 * 1)).pfaffian_eq_pfaffian,
      pfaffian_upperOnesAlt]; exact one_ne_zero
/-- Concrete `[Nontrivial]` separation between `IsWeakStrictChain` and `IsStrictWeakChain` on
`Fin 3 → Fin 2`, plus non-zero `prependOnesCol` and `altCols` evaluation. -/
theorem interlacing_and_prependOnesCol_nontrivial {R : Type*} [CommRing R] [Nontrivial R] :
    IsWeakStrictChain (![(0 : Fin 2), 0, 1] : Fin 3 → Fin 2) ∧
      ¬ IsStrictWeakChain (![(0 : Fin 2), 0, 1] : Fin 3 → Fin 2) ∧
      IsStrictWeakChain (![(0 : Fin 2), 1, 1] : Fin 3 → Fin 2) ∧
      ¬ IsWeakStrictChain (![(0 : Fin 2), 1, 1] : Fin 3 → Fin 2) ∧
      (prependOnesCol (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦
        if i = 0 then (0 : R) else 1)).det = 1 ∧
      (altCols (1 : Matrix (Fin 2) (Fin 2) R) 1 ![0, 1]).det = 1 ∧
      (altCols (1 : Matrix (Fin 2) (Fin 2) R) 1 ![0, 1]).det ≠ 0 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rw [det_prependOnesCol_eq_sum, Fin.sum_univ_two]; simp [Matrix.det_unique]
  · have halt : altCols (1 : Matrix (Fin 2) (Fin 2) R) 1 ![0, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [altCols_apply, Matrix.one_apply]
    rw [halt, det_one]
  · have halt : altCols (1 : Matrix (Fin 2) (Fin 2) R) 1 ![0, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [altCols_apply, Matrix.one_apply]
    rw [halt, det_one]; exact one_ne_zero
end ConcreteChecks
end Papers.arxiv_2603_21021
