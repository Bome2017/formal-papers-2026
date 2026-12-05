module

public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import PaperLib.LinearAlgebra.Matrix.Substochastic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Symmetric Tridiagonal Spectral Properties (`arXiv:2609.08480`)

This module establishes foundational matrix-analytic properties of real symmetric tridiagonal
matrices (`Matrix.symTridiag`) used in K. Castillo, *Symmetric products of Laguerre zeros*
(`arXiv:2609.08480`, CC0 1.0 public domain, `ProductLaguerre.tex`):
1. The three-term characteristic-polynomial recurrence for `Matrix.symTridiag` (`0 × 0`, `1 × 1`,
   and `(n + 2) × (n + 2)`).
2. Shifted-negation spectral reversal and Loewner-order eigenvalue monotonicity for real Hermitian
   matrices, together with the checkerboard conjugation `checkerboardDiag` and the general
   symmetric tridiagonal pair-sum bound `λ_j(J) + λ_{k+1-j}(J) ≤ 2 max_i d_i`.
3. Irreducibility, primitivity, nonvanishing of the first coordinate of eigenvectors, strict
   monotonicity of ascending eigenvalues, and root simplicity (`Nodup`) for `Matrix.symTridiag`
   with nonzero off-diagonal entries.

## Main declarations

* `charpoly_symTridiag_zero`, `charpoly_symTridiag_one`, `charpoly_symTridiag_succ_succ`:
  three-term characteristic polynomial recurrence for `Matrix.symTridiag`.
* `eigenvaluesInc_smul_one_sub`, `eigenvaluesInc_mono_of_sub_posSemidef`, `checkerboardDiag`,
  `checkerboardDiag_def`, `checkerboardDiag_apply`, `checkerboardDiag_transpose`,
  `checkerboardDiag_mul_self`, `checkerboardDiag_mul_symTridiag_mul`,
  `symTridiag_eigenvaluesInc_add_rev_le`: general symmetric tridiagonal pair-sum inequality via
  checkerboard conjugation and Loewner monotonicity.
* `isIrreducible_symTridiag`, `isPrimitive_symTridiag`, `symTridiag_eigenvector_zero_ne_zero`,
  `strictMono_eigenvaluesInc_symTridiag`, `nodup_roots_charpoly_symTridiag`: irreducibility,
  primitivity, and simplicity of eigenvalues and characteristic roots for symmetric tridiagonal
  matrices.

## Source correspondence

`ProductLaguerre.tex`:

* Section 2, three-term determinant expansion of `det(x I_k - \mathcal J_k)`:
  `charpoly_symTridiag_zero`, `charpoly_symTridiag_one`, `charpoly_symTridiag_succ_succ`.
* `\label{eq:general-pair-sum}`: `checkerboardDiag`, `eigenvaluesInc_smul_one_sub`,
  `eigenvaluesInc_mono_of_sub_posSemidef`, `symTridiag_eigenvaluesInc_add_rev_le`.
* Section 2 eigenvector nonvanishing, simplicity, and primitivity:
  `symTridiag_eigenvector_zero_ne_zero`, `strictMono_eigenvaluesInc_symTridiag`,
  `nodup_roots_charpoly_symTridiag`, `isIrreducible_symTridiag`, `isPrimitive_symTridiag`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_08480

open Matrix
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Characteristic Polynomial Recurrence for `symTridiag` -/

section CharpolyRecurrence

private lemma symTridiag_submatrix_castSucc (n : ℕ) (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    (symTridiag (n + 1) a b).submatrix Fin.castSucc Fin.castSucc =
      symTridiag n (fun i ↦ a i.castSucc) (fun i ↦ b ⟨i.1, by omega⟩) := by
  ext i j
  rw [submatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases h1 : i.1 + 1 = j.1
    · have hs1 := symTridiag_succ a b ⟨i.1, by omega⟩
      have hs2 := symTridiag_succ (fun r : Fin n ↦ a r.castSucc)
        (fun r : Fin (n - 1) ↦ b ⟨r.1, by omega⟩) ⟨i.1, by omega⟩
      have hi1 : (⟨i.1, by omega⟩ : Fin (n + 1)) = i.castSucc := rfl
      have hj1 : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) = j.castSucc := Fin.ext (by simp [h1])
      have hj2 : (⟨i.1 + 1, by omega⟩ : Fin n) = j := Fin.ext h1
      rw [hi1, hj1] at hs1
      rw [show (⟨i.1, by omega⟩ : Fin n) = i from rfl, hj2] at hs2
      exact hs1.trans hs2.symm
    · by_cases h2 : j.1 + 1 = i.1
      · have hp1 := symTridiag_pred a b ⟨j.1, by omega⟩
        have hp2 := symTridiag_pred (fun r : Fin n ↦ a r.castSucc)
          (fun r : Fin (n - 1) ↦ b ⟨r.1, by omega⟩) ⟨j.1, by omega⟩
        have hi1 : (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) = i.castSucc := Fin.ext (by simp [h2])
        have hj1 : (⟨j.1, by omega⟩ : Fin (n + 1)) = j.castSucc := rfl
        have hi2 : (⟨j.1 + 1, by omega⟩ : Fin n) = i := Fin.ext h2
        rw [hi1, hj1] at hp1
        rw [hi2, show (⟨j.1, by omega⟩ : Fin n) = j from rfl] at hp2
        exact hp1.trans hp2.symm
      · have hne : i.castSucc ≠ j.castSucc := fun h ↦ hij (Fin.castSucc_injective _ h)
        rw [symTridiag_eq_zero_of_dist_gt_one _ _ hne h1 h2,
          symTridiag_eq_zero_of_dist_gt_one _ _ hij h1 h2]

private lemma charmatrix_submatrix_castSucc (n : ℕ) (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    (charmatrix (symTridiag (n + 1) a b)).submatrix Fin.castSucc Fin.castSucc =
      charmatrix (symTridiag n (fun i ↦ a i.castSucc) (fun i ↦ b ⟨i.1, by omega⟩)) := by
  ext i j : 2
  rw [submatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [charmatrix_apply_eq, charmatrix_apply_eq]
    simp
  · have hne : i.castSucc ≠ j.castSucc := fun h ↦ hij (Fin.castSucc_injective _ h)
    rw [charmatrix_apply_ne _ _ _ hne, charmatrix_apply_ne _ _ _ hij]
    have hsub := congrFun (congrFun (symTridiag_submatrix_castSucc n a b) i) j
    rw [submatrix_apply] at hsub
    rw [hsub]

/-- Characteristic polynomial of the `0 × 0` symmetric tridiagonal matrix is `1`. -/
theorem charpoly_symTridiag_zero (a : Fin 0 → ℝ) (b : Fin (0 - 1) → ℝ) :
    (symTridiag 0 a b).charpoly = 1 :=
  charpoly_isEmpty

/-- Characteristic polynomial of the `1 × 1` symmetric tridiagonal matrix is `X - C (a 0)`. -/
theorem charpoly_symTridiag_one (a : Fin 1 → ℝ) (b : Fin (1 - 1) → ℝ) :
    (symTridiag 1 a b).charpoly = Polynomial.X - Polynomial.C (a 0) := by
  rw [charpoly, det_fin_one, charmatrix_apply_eq, symTridiag_apply_self]

/-- Three-term recurrence for the characteristic polynomial of a symmetric tridiagonal matrix. -/
theorem charpoly_symTridiag_succ_succ (n : ℕ) (a : Fin (n + 2) → ℝ) (b : Fin (n + 1) → ℝ) :
    (symTridiag (n + 2) a b).charpoly =
      (Polynomial.X - Polynomial.C (a (Fin.last (n + 1)))) *
        (symTridiag (n + 1) (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc)).charpoly -
      Polynomial.C (b (Fin.last n) ^ 2) *
        (symTridiag n (fun i ↦ a i.castSucc.castSucc) (fun i ↦ b ⟨i.1, by omega⟩)).charpoly := by
  let jL : Fin (n + 2) := Fin.last (n + 1)
  let jP : Fin (n + 2) := (Fin.last n).castSucc
  have hjP_ne : jP ≠ jL := Fin.castSucc_ne_last _
  have hrow_zero : ∀ j : Fin (n + 2), j ≠ jL → j ≠ jP →
      charmatrix (symTridiag (n + 2) a b) jL j = 0 := fun j hjL hjP ↦ by
    rw [charmatrix_apply_ne _ _ _ hjL.symm]
    have h1 : jL.1 + 1 ≠ j.1 := by simp [jL]; omega
    have h2 : j.1 + 1 ≠ jL.1 := fun h ↦ hjP (Fin.ext (by simp [jP, jL] at h ⊢; omega))
    rw [symTridiag_eq_zero_of_dist_gt_one a b hjL.symm h1 h2, map_zero, neg_zero]
  have hML : charmatrix (symTridiag (n + 2) a b) jL jL = Polynomial.X - Polynomial.C (a jL) := by
    rw [charmatrix_apply_eq, symTridiag_apply_self]
  have hMP : charmatrix (symTridiag (n + 2) a b) jL jP = -Polynomial.C (b (Fin.last n)) := by
    rw [charmatrix_apply_ne _ _ _ hjP_ne.symm]
    have hpred := symTridiag_pred a b (Fin.last n)
    have hL : (⟨(Fin.last n).1 + 1, by omega⟩ : Fin (n + 2)) = jL := by ext; simp [jL]
    have hP : (⟨(Fin.last n).1, by omega⟩ : Fin (n + 2)) = jP := by ext; simp [jP]
    rw [hL, hP] at hpred
    rw [hpred]
  have hminor_L : ((charmatrix (symTridiag (n + 2) a b)).submatrix jL.succAbove jL.succAbove).det =
      (symTridiag (n + 1) (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc)).charpoly := by
    rw [show jL.succAbove = Fin.castSucc from Fin.succAbove_last]
    have hcm : (charmatrix (symTridiag (n + 2) a b)).submatrix Fin.castSucc Fin.castSucc =
        charmatrix (symTridiag (n + 1) (fun i ↦ a i.castSucc) (fun i ↦ b i.castSucc)) :=
      charmatrix_submatrix_castSucc (n + 1) a b
    rw [hcm, charpoly]
  let N := (charmatrix (symTridiag (n + 2) a b)).submatrix jL.succAbove jP.succAbove
  have hN_last_col : ∀ i : Fin (n + 1), i ≠ Fin.last n → N i (Fin.last n) = 0 := fun i hi ↦ by
    have hrow : jL.succAbove i = i.castSucc := by rw [Fin.succAbove_last]
    have hcol : jP.succAbove (Fin.last n) = jL := by simp [jP, jL]
    dsimp only [N]
    rw [submatrix_apply, hrow, hcol]
    have hne : i.castSucc ≠ jL := Fin.castSucc_ne_last i
    rw [charmatrix_apply_ne _ _ _ hne]
    have h1 : i.castSucc.1 + 1 ≠ jL.1 := fun h ↦ hi (Fin.ext (by
      rw [Fin.val_castSucc, Fin.val_last] at h
      rw [Fin.val_last]
      omega))
    have h2 : jL.1 + 1 ≠ i.castSucc.1 := by simp [jL]; omega
    rw [symTridiag_eq_zero_of_dist_gt_one a b hne h1 h2, map_zero, neg_zero]
  have hN_last_entry : N (Fin.last n) (Fin.last n) = -Polynomial.C (b (Fin.last n)) := by
    have hrow : jL.succAbove (Fin.last n) = (Fin.last n).castSucc := by rw [Fin.succAbove_last]
    have hcol : jP.succAbove (Fin.last n) = jL := by simp [jP, jL]
    dsimp only [N]
    rw [submatrix_apply, hrow, hcol, charmatrix_apply_ne _ _ _ (Fin.castSucc_ne_last _)]
    have hsucc := symTridiag_succ a b (Fin.last n)
    have h1 : (⟨(Fin.last n).1, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc := by ext; simp
    have h2 : (⟨(Fin.last n).1 + 1, by omega⟩ : Fin (n + 2)) = jL := by ext; simp [jL]
    rw [h1, h2] at hsucc
    rw [hsucc]
  have hN_det : N.det = -Polynomial.C (b (Fin.last n)) *
      (symTridiag n (fun i ↦ a i.castSucc.castSucc) (fun i ↦ b ⟨i.1, by omega⟩)).charpoly := by
    rw [det_succ_column N (Fin.last n), Finset.sum_eq_single (Fin.last n)]
    · have hsign : ((-1 : Polynomial ℝ) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ))) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      have hsubN : N.submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
          charmatrix (symTridiag n (fun i ↦ a i.castSucc.castSucc)
            (fun i ↦ b ⟨i.1, by omega⟩)) := by
        refine Matrix.ext fun r c ↦ ?_
        dsimp only [N, jL, jP]
        rw [submatrix_apply, submatrix_apply]
        simp only [Fin.succAbove_last, Fin.castSucc_succAbove_castSucc]
        have h1 := congrFun (congrFun (charmatrix_submatrix_castSucc (n + 1) a b) r.castSucc)
          c.castSucc
        have h2 := congrFun (congrFun (charmatrix_submatrix_castSucc n
          (fun i ↦ a i.castSucc) (fun i ↦ b ⟨i.1, by omega⟩)) r) c
        rw [submatrix_apply] at h1 h2
        exact h1.trans h2
      rw [hsign, one_mul, hN_last_entry, hsubN, charpoly]
    · intro i _ hi
      rw [hN_last_col i hi, mul_zero, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [charpoly, det_succ_row (charmatrix (symTridiag (n + 2) a b)) jL]
  have hsum : (∑ j : Fin (n + 2), (-1 : Polynomial ℝ) ^ (jL + j : ℕ) *
        charmatrix (symTridiag (n + 2) a b) jL j *
        ((charmatrix (symTridiag (n + 2) a b)).submatrix jL.succAbove j.succAbove).det) =
      (-1 : Polynomial ℝ) ^ (jL + jL : ℕ) * charmatrix (symTridiag (n + 2) a b) jL jL *
        ((charmatrix (symTridiag (n + 2) a b)).submatrix jL.succAbove jL.succAbove).det +
      (-1 : Polynomial ℝ) ^ (jL + jP : ℕ) * charmatrix (symTridiag (n + 2) a b) jL jP *
        N.det := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jL),
      ← Finset.add_sum_erase (Finset.univ.erase jL) _
        (Finset.mem_erase.mpr ⟨hjP_ne, Finset.mem_univ jP⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase jL).erase jP,
        (-1 : Polynomial ℝ) ^ (jL + j : ℕ) * charmatrix (symTridiag (n + 2) a b) jL j *
          ((charmatrix (symTridiag (n + 2) a b)).submatrix jL.succAbove j.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjP : j ≠ jP := (Finset.mem_erase.mp hj).1
      have hjL : j ≠ jL := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      rw [hrow_zero j hjL hjP, mul_zero, zero_mul]
    rw [hrest, add_zero]
  rw [hsum]
  have hsLL : ((-1 : Polynomial ℝ) ^ (jL + jL : ℕ)) = 1 := by
    rw [← two_mul, pow_mul]; norm_num
  have hsLP : ((-1 : Polynomial ℝ) ^ (jL + jP : ℕ)) = -1 := by
    have hval : (jL : ℕ) + (jP : ℕ) = 2 * n + 1 := by simp [jL, jP]; omega
    rw [hval, pow_add, pow_mul]; norm_num
  rw [hsLL, one_mul, hsLP, hML, hMP, hminor_L, hN_det, map_pow]
  ring

end CharpolyRecurrence

/-! ### 2. Checkerboard Conjugation, Loewner Monotonicity, and Pair-Sum Inequality -/

section LoewnerAndPairSum

private lemma toEuclideanLin_smul_one_sub {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) :
    (c • (1 : Matrix (Fin k) (Fin k) ℝ) - A).toEuclideanLin =
      c • LinearMap.id - A.toEuclideanLin := by
  ext x i
  simp [toLpLin_apply]

/-- Reversal of ascending eigenvalues under `c • 1 - A` for a real Hermitian matrix `A`. -/
theorem eigenvaluesInc_smul_one_sub {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsHermitian) (c : ℝ)
    (hCA : (c • (1 : Matrix (Fin k) (Fin k) ℝ) - A).IsHermitian)
    (j : Fin (Fintype.card (Fin k))) :
    hCA.eigenvaluesInc j = c - hA.eigenvaluesInc j.rev := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))
  set w := hA.eigenvectorBasis.reindex (e.symm.trans Fin.revPerm)
  set μ : Fin (Fintype.card (Fin k)) → ℝ := fun r ↦ c - hA.eigenvaluesInc r
  have hw : ∀ r, (c • (1 : Matrix (Fin k) (Fin k) ℝ) - A).toEuclideanLin (w r) =
      (μ r : ℝ) • w r := fun r ↦ by
    have hwr : w r = hA.eigenvectorBasis (e r.rev) := by
      simp [w, e]
    have hAw_mat : A *ᵥ (w r).ofLp = hA.eigenvaluesInc r • (w r).ofLp := by
      have hmul := hA.mulVec_eigenvectorBasis (e r.rev)
      rw [hA.eigenvalues_apply_equivOfCardEq, ← IsHermitian.eigenvaluesInc_def] at hmul
      rwa [hwr]
    have hAw : A.toEuclideanLin (w r) = hA.eigenvaluesInc r • w r :=
      WithLp.ofLp_injective 2 (by simpa only [toLpLin_apply, WithLp.ofLp_smul] using hAw_mat)
    rw [toEuclideanLin_smul_one_sub]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hAw, μ, sub_smul]
  have hμ : Antitone μ := fun _ _ hrs ↦ sub_le_sub_left (hA.eigenvaluesInc_mono hrs) c
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr hCA) finrank_euclideanSpace w hμ hw
  simpa only [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues₀, μ, Fin.rev_rev] using
    congrFun heq j.rev

/-- Monotonicity of ascending eigenvalues under the Loewner order `(B - A).PosSemidef`. -/
theorem eigenvaluesInc_mono_of_sub_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : (B - A).PosSemidef) (j : Fin (Fintype.card ι)) :
    hA.eigenvaluesInc j ≤ hB.eigenvaluesInc j := by
  have hq : ∀ x : EuclideanSpace ℝ ι,
      RCLike.re ⟪A.toEuclideanLin x, x⟫_ℝ ≤ RCLike.re ⟪B.toEuclideanLin x, x⟫_ℝ := fun x ↦ by
    have hnonneg : 0 ≤ x.ofLp ⬝ᵥ (B - A) *ᵥ x.ofLp := by
      simpa only [star_trivial] using hAB.dotProduct_mulVec_nonneg x.ofLp
    rw [sub_mulVec, dotProduct_sub, sub_nonneg] at hnonneg
    have hinner : ∀ M : Matrix ι ι ℝ,
        RCLike.re ⟪M.toEuclideanLin x, x⟫_ℝ = x.ofLp ⬝ᵥ M *ᵥ x.ofLp := fun M ↦ by
      simp only [RCLike.re_to_real, PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply,
        conj_trivial, dotProduct]
    rw [hinner A, hinner B]
    exact hnonneg
  have hle := LinearMap.IsSymmetric.eigenvalue_mono
    (isSymmetric_toEuclideanLin_iff.mpr hA) (isSymmetric_toEuclideanLin_iff.mpr hB)
    finrank_euclideanSpace hq j.rev
  simpa only [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues₀] using hle

/-- Checkerboard sign diagonal matrix `diag (1, -1, 1, -1, ...)`. -/
def checkerboardDiag (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  diagonal (fun i : Fin k ↦ (-1 : ℝ) ^ i.val)

/-- Definitional expansion of `checkerboardDiag`. -/
theorem checkerboardDiag_def (k : ℕ) :
    checkerboardDiag k = diagonal (fun i : Fin k ↦ (-1 : ℝ) ^ i.val) := rfl

@[simp, grind =] theorem checkerboardDiag_apply {k : ℕ} (i j : Fin k) :
    checkerboardDiag k i j = if i = j then (-1 : ℝ) ^ i.val else 0 := rfl

@[simp, grind =] theorem checkerboardDiag_transpose (k : ℕ) :
    (checkerboardDiag k)ᵀ = checkerboardDiag k := by
  rw [checkerboardDiag_def, diagonal_transpose]

@[simp, grind =] theorem checkerboardDiag_mul_self (k : ℕ) :
    checkerboardDiag k * checkerboardDiag k = 1 := by
  rw [checkerboardDiag_def, diagonal_mul_diagonal]
  ext i j
  rw [diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · rw [← pow_add, ← two_mul, pow_mul]; norm_num
  · rfl

private lemma neg_one_pow_mul_succ (m : ℕ) : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1) = -1 := by
  rw [pow_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num

/-- Conjugating a symmetric tridiagonal matrix by `checkerboardDiag k` negates all off-diagonal
entries while fixing the diagonal. -/
theorem checkerboardDiag_mul_symTridiag_mul {k : ℕ} (a : Fin k → ℝ) (b : Fin (k - 1) → ℝ) :
    checkerboardDiag k * symTridiag k a b * checkerboardDiag k = symTridiag k a (-b) := by
  ext i j
  rw [checkerboardDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst hij
    rw [symTridiag_apply_self, symTridiag_apply_self, mul_comm ((-1 : ℝ) ^ i.1) (a i), mul_assoc,
      ← pow_add, ← two_mul, pow_mul]
    norm_num
  · by_cases h1 : i.1 + 1 = j.1
    · have hi : (⟨i.1, by omega⟩ : Fin k) = i := rfl
      have hj : (⟨i.1 + 1, by omega⟩ : Fin k) = j := Fin.ext h1
      have hs1 := symTridiag_succ a b ⟨i.1, by omega⟩
      have hs2 := symTridiag_succ a (-b) ⟨i.1, by omega⟩
      rw [hi, hj] at hs1 hs2
      rw [hs1, hs2, Pi.neg_apply, ← h1, mul_assoc, mul_comm (b ⟨i.1, by omega⟩) ((-1 : ℝ) ^ _),
        ← mul_assoc, neg_one_pow_mul_succ]
      ring
    · by_cases h2 : j.1 + 1 = i.1
      · have hi : (⟨j.1 + 1, by omega⟩ : Fin k) = i := Fin.ext h2
        have hj : (⟨j.1, by omega⟩ : Fin k) = j := rfl
        have hp1 := symTridiag_pred a b ⟨j.1, by omega⟩
        have hp2 := symTridiag_pred a (-b) ⟨j.1, by omega⟩
        rw [hi, hj] at hp1 hp2
        rw [hp1, hp2, Pi.neg_apply, ← h2, mul_assoc, mul_comm (b ⟨j.1, by omega⟩) ((-1 : ℝ) ^ _),
          ← mul_assoc, mul_comm ((-1 : ℝ) ^ (j.1 + 1)) ((-1 : ℝ) ^ j.1), neg_one_pow_mul_succ]
        ring
      · rw [symTridiag_eq_zero_of_dist_gt_one a b hij h1 h2,
          symTridiag_eq_zero_of_dist_gt_one a (-b) hij h1 h2, mul_zero, zero_mul]

/-- General symmetric tridiagonal pair-sum inequality: for any `k × k` real symmetric tridiagonal
matrix (`k ≥ 1`), the sum of its `j`-th smallest and `j`-th largest eigenvalues is at most twice
its maximum diagonal entry. -/
theorem symTridiag_eigenvaluesInc_add_rev_le {k : ℕ} [NeZero k] (a : Fin k → ℝ)
    (b : Fin (k - 1) → ℝ) (j : Fin (Fintype.card (Fin k))) :
    (isHermitian_symTridiag k a b).eigenvaluesInc j +
      (isHermitian_symTridiag k a b).eigenvaluesInc j.rev ≤
      2 * Finset.univ.sup' Finset.univ_nonempty a := by
  let E := checkerboardDiag k
  let d := Finset.univ.sup' Finset.univ_nonempty a
  have hJ : (symTridiag k a b).IsHermitian := isHermitian_symTridiag k a b
  have hEJE_eq : E * symTridiag k a b * E = symTridiag k a (-b) :=
    checkerboardDiag_mul_symTridiag_mul a b
  have hEJE : (E * symTridiag k a b * E).IsHermitian := by
    rw [hEJE_eq]
    exact isHermitian_symTridiag k a (-b)
  have hB : ((2 * d) • (1 : Matrix (Fin k) (Fin k) ℝ) - E * symTridiag k a b * E).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, star_trivial,
      hEJE.eq]
  have hPSD :
      (((2 * d) • (1 : Matrix (Fin k) (Fin k) ℝ) - E * symTridiag k a b * E) -
        symTridiag k a b).PosSemidef := by
    have hdiag : ((2 * d) • (1 : Matrix (Fin k) (Fin k) ℝ) - E * symTridiag k a b * E) -
        symTridiag k a b = diagonal (fun i : Fin k ↦ 2 * (d - a i)) := by
      ext i r
      rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        hEJE_eq, diagonal_apply]
      by_cases hir : i = r
      · subst hir
        simp only [↓reduceIte, symTridiag_apply_self]
        ring
      · simp only [hir, ↓reduceIte, mul_zero, zero_sub]
        by_cases h1 : i.1 + 1 = r.1
        · have hi : (⟨i.1, by omega⟩ : Fin k) = i := rfl
          have hr : (⟨i.1 + 1, by omega⟩ : Fin k) = r := Fin.ext h1
          have hs1 := symTridiag_succ a (-b) ⟨i.1, by omega⟩
          have hs2 := symTridiag_succ a b ⟨i.1, by omega⟩
          rw [hi, hr] at hs1 hs2
          rw [hs1, hs2, Pi.neg_apply]
          ring
        · by_cases h2 : r.1 + 1 = i.1
          · have hi : (⟨r.1 + 1, by omega⟩ : Fin k) = i := Fin.ext h2
            have hr : (⟨r.1, by omega⟩ : Fin k) = r := rfl
            have hp1 := symTridiag_pred a (-b) ⟨r.1, by omega⟩
            have hp2 := symTridiag_pred a b ⟨r.1, by omega⟩
            rw [hi, hr] at hp1 hp2
            rw [hp1, hp2, Pi.neg_apply]
            ring
          · rw [symTridiag_eq_zero_of_dist_gt_one a (-b) hir h1 h2,
              symTridiag_eq_zero_of_dist_gt_one a b hir h1 h2]
            ring
    rw [hdiag, posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_diagonal _, fun x ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec_diagonal]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hle := Finset.le_sup' a (Finset.mem_univ i)
    calc 0 ≤ 2 * (d - a i) * (x i * x i) := mul_nonneg (by linarith) (mul_self_nonneg (x i))
      _ = x i * (2 * (d - a i) * x i) := by ring
  have hmono := eigenvaluesInc_mono_of_sub_posSemidef hJ hB hPSD j
  have hrev := eigenvaluesInc_smul_one_sub hEJE (2 * d) hB j
  have hU : Eᴴ * E = 1 := by
    rw [conjTranspose_eq_transpose_of_trivial, checkerboardDiag_transpose]
    exact checkerboardDiag_mul_self k
  have hunit := hJ.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hU j.rev
  have hE_conj : Eᴴ * symTridiag k a b * E = E * symTridiag k a b * E := by
    rw [conjTranspose_eq_transpose_of_trivial, checkerboardDiag_transpose]
  have hcongr := IsHermitian.eigenvaluesInc_congr hE_conj
    (isHermitian_conjTranspose_mul_mul E hJ) hEJE
  have hEJE_eig : hEJE.eigenvaluesInc j.rev = hJ.eigenvaluesInc j.rev := by
    rw [← hunit]
    exact congrFun hcongr.symm j.rev
  linarith

end LoewnerAndPairSum

/-! ### 3. Irreducibility, Primitivity, and Simplicity of `symTridiag` -/

section IrreducibilityAndSimplicity

private lemma symTridiag_nonneg {k : ℕ} (a : Fin k → ℝ) (b : Fin (k - 1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (i j : Fin k) : 0 ≤ symTridiag k a b i j := by
  by_cases hij : i = j
  · subst hij; rw [symTridiag_apply_self]; exact ha i
  · by_cases h1 : i.1 + 1 = j.1
    · have hi : (⟨i.1, by omega⟩ : Fin k) = i := rfl
      have hj : (⟨i.1 + 1, by omega⟩ : Fin k) = j := Fin.ext h1
      have hs := symTridiag_succ a b ⟨i.1, by omega⟩
      rw [hi, hj] at hs
      rw [hs]; exact hb _
    · by_cases h2 : j.1 + 1 = i.1
      · have hi : (⟨j.1 + 1, by omega⟩ : Fin k) = i := Fin.ext h2
        have hj : (⟨j.1, by omega⟩ : Fin k) = j := rfl
        have hp := symTridiag_pred a b ⟨j.1, by omega⟩
        rw [hi, hj] at hp
        rw [hp]; exact hb _
      · rw [symTridiag_eq_zero_of_dist_gt_one a b hij h1 h2]

private lemma symTridiag_quiver_succ {k : ℕ} (a : Fin k → ℝ) (b : Fin (k - 1) → ℝ)
    (hb : ∀ i, 0 < b i) (i j : Fin k) (h1 : i.1 + 1 = j.1) :
    0 < symTridiag k a b i j := by
  have hi : (⟨i.1, by omega⟩ : Fin k) = i := rfl
  have hj : (⟨i.1 + 1, by omega⟩ : Fin k) = j := Fin.ext h1
  have hs := symTridiag_succ a b ⟨i.1, by omega⟩
  rw [hi, hj] at hs
  rw [hs]; exact hb _

private lemma symTridiag_quiver_pred {k : ℕ} (a : Fin k → ℝ) (b : Fin (k - 1) → ℝ)
    (hb : ∀ i, 0 < b i) (i j : Fin k) (h2 : j.1 + 1 = i.1) :
    0 < symTridiag k a b i j := by
  have hi : (⟨j.1 + 1, by omega⟩ : Fin k) = i := Fin.ext h2
  have hj : (⟨j.1, by omega⟩ : Fin k) = j := rfl
  have hp := symTridiag_pred a b ⟨j.1, by omega⟩
  rw [hi, hj] at hp
  rw [hp]; exact hb _

private lemma symTridiag_path_up {k : ℕ} (a : Fin k → ℝ) (b : Fin (k - 1) → ℝ)
    (hb : ∀ i, 0 < b i) : ∀ (d : ℕ) (i j : Fin k), i.1 + d = j.1 →
      ∃ p : @Quiver.Path (Fin k) (symTridiag k a b).toQuiver i j,
        @Quiver.Path.length (Fin k) (symTridiag k a b).toQuiver i j p = d := by
  let _ : Quiver (Fin k) := (symTridiag k a b).toQuiver
  intro d
  induction d with
  | zero =>
    intro i j hd
    have hij : i = j := Fin.ext (by omega)
    subst hij
    exact ⟨Quiver.Path.nil, rfl⟩
  | succ d ih =>
    intro i j hd
    let m : Fin k := ⟨i.1 + d, by omega⟩
    obtain ⟨p, hp⟩ := ih i m rfl
    have hedge : m ⟶ j := PLift.up (symTridiag_quiver_succ a b hb m j (by simp [m]; omega))
    exact ⟨p.cons hedge, by rw [Quiver.Path.length_cons, hp]⟩

private lemma symTridiag_path_down {k : ℕ} (a : Fin k → ℝ) (b : Fin (k - 1) → ℝ)
    (hb : ∀ i, 0 < b i) : ∀ (d : ℕ) (i j : Fin k), j.1 + d = i.1 →
      ∃ p : @Quiver.Path (Fin k) (symTridiag k a b).toQuiver i j,
        @Quiver.Path.length (Fin k) (symTridiag k a b).toQuiver i j p = d := by
  let _ : Quiver (Fin k) := (symTridiag k a b).toQuiver
  intro d
  induction d with
  | zero =>
    intro i j hd
    have hij : i = j := Fin.ext (by omega)
    subst hij
    exact ⟨Quiver.Path.nil, rfl⟩
  | succ d ih =>
    intro i j hd
    let m : Fin k := ⟨j.1 + 1, by omega⟩
    obtain ⟨p, hp⟩ := ih i m (by simp [m]; omega)
    have hedge : m ⟶ j := PLift.up (symTridiag_quiver_pred a b hb m j (by simp [m]))
    exact ⟨p.cons hedge, by rw [Quiver.Path.length_cons, hp]⟩

/-- A nonnegative `k × k` symmetric tridiagonal matrix (`k ≥ 2`) with strictly positive
off-diagonal entries is irreducible. -/
theorem isIrreducible_symTridiag {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℝ) (b : Fin (k - 1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) : (symTridiag k a b).IsIrreducible := by
  let _ : Quiver (Fin k) := (symTridiag k a b).toQuiver
  refine ⟨symTridiag_nonneg a b ha (fun i ↦ (hb i).le), fun i j ↦ ?_⟩
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · obtain ⟨p, hp⟩ := symTridiag_path_up a b hb (j.1 - i.1) i j (by omega)
    exact ⟨p, by omega⟩
  · have hij : i = j := Fin.ext heq
    subst hij
    by_cases hi : i.1 + 1 < k
    · let m : Fin k := ⟨i.1 + 1, hi⟩
      have e1 : i ⟶ m := PLift.up (symTridiag_quiver_succ a b hb i m rfl)
      have e2 : m ⟶ i := PLift.up (symTridiag_quiver_pred a b hb m i rfl)
      exact ⟨(Quiver.Path.nil.cons e1).cons e2, by simp⟩
    · have hi0 : 0 < i.1 := by omega
      let m : Fin k := ⟨i.1 - 1, by omega⟩
      have e1 : i ⟶ m := PLift.up (symTridiag_quiver_pred a b hb i m (by simp [m]; omega))
      have e2 : m ⟶ i := PLift.up (symTridiag_quiver_succ a b hb m i (by simp [m]; omega))
      exact ⟨(Quiver.Path.nil.cons e1).cons e2, by simp⟩
  · obtain ⟨p, hp⟩ := symTridiag_path_down a b hb (i.1 - j.1) i j (by omega)
    exact ⟨p, by omega⟩

/-- A nonnegative symmetric tridiagonal matrix with strictly positive off-diagonal entries and
at least one strictly positive diagonal entry is primitive. -/
theorem isPrimitive_symTridiag {k : ℕ} (a : Fin k → ℝ) (b : Fin (k - 1) → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hdiag : ∃ i, 0 < a i) :
    (symTridiag k a b).IsPrimitive := by
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · obtain ⟨i, _⟩ := hdiag
    have hk_eq : k = 0 := by omega
    subst hk_eq
    exact i.elim0
  · obtain ⟨i₀, hi₀⟩ := hdiag
    refine ⟨symTridiag_nonneg a b ha (fun i ↦ (hb i).le), 1, Nat.one_pos, fun i j ↦ ?_⟩
    rw [pow_one, Subsingleton.elim i i₀, Subsingleton.elim j i₀, symTridiag_apply_self]
    exact hi₀
  · have hirr := isIrreducible_symTridiag hk2 a b ha hb
    obtain ⟨i, hi⟩ := hdiag
    exact isPrimitive_of_isIrreducible_of_pos_diag hirr
      ⟨i, by simpa only [symTridiag_apply_self] using hi⟩

/-- Any nonzero eigenvector of a symmetric tridiagonal matrix with nonzero off-diagonal entries
has a nonzero first coordinate. -/
theorem symTridiag_eigenvector_zero_ne_zero {k : ℕ} [NeZero k] {a : Fin k → ℝ}
    {b : Fin (k - 1) → ℝ} (hb : ∀ i, b i ≠ 0) {μ : ℝ} {v : Fin k → ℝ} (hv : v ≠ 0)
    (heig : symTridiag k a b *ᵥ v = μ • v) : v ⟨0, NeZero.pos k⟩ ≠ 0 := by
  intro hv0
  have hall : ∀ m : ℕ, ∀ hm : m < k, v ⟨m, hm⟩ = 0 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      cases m with
      | zero => exact hv0
      | succ m' =>
        let i₀ : Fin k := ⟨m', by omega⟩
        have hrow := congrFun heig i₀
        have hi₀ : v i₀ = 0 := ih m' (Nat.lt_succ_self m') (by omega)
        simp only [Pi.smul_apply, smul_eq_mul, hi₀, mul_zero, mulVec, dotProduct] at hrow
        have hsingle : (∑ j : Fin k, symTridiag k a b i₀ j * v j) =
            symTridiag k a b i₀ ⟨m' + 1, hm⟩ * v ⟨m' + 1, hm⟩ := by
          refine Finset.sum_eq_single (⟨m' + 1, hm⟩ : Fin k) (fun j _ hj ↦ ?_)
            (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
          by_cases hjle : j.1 ≤ m'
          · have hj0 : v j = 0 := by
              simpa using ih j.1 (Nat.lt_succ_of_le hjle) j.2
            rw [hj0, mul_zero]
          · have h1 : i₀.1 + 1 ≠ j.1 := fun h ↦ hj (Fin.ext (by simp only [i₀] at h; exact h.symm))
            have h2 : j.1 + 1 ≠ i₀.1 := fun h ↦ hjle (by simp only [i₀] at h; omega)
            have hne : i₀ ≠ j := fun h ↦ hjle (by rw [← h])
            rw [symTridiag_eq_zero_of_dist_gt_one a b hne h1 h2, zero_mul]
        rw [hsingle] at hrow
        have hs := symTridiag_succ a b ⟨m', by omega⟩
        have hs' : symTridiag k a b i₀ ⟨m' + 1, hm⟩ = b ⟨m', by omega⟩ := hs
        rw [hs'] at hrow
        exact (mul_eq_zero.mp hrow).resolve_left (hb ⟨m', by omega⟩)
  exact hv (funext fun j ↦ hall j.1 j.2)

/-- Ascending eigenvalues of a symmetric tridiagonal matrix with nonzero off-diagonal entries are
strictly increasing (in particular, all eigenvalues are simple). -/
theorem strictMono_eigenvaluesInc_symTridiag {k : ℕ} {a : Fin k → ℝ} {b : Fin (k - 1) → ℝ}
    (hb : ∀ i, b i ≠ 0) : StrictMono (isHermitian_symTridiag k a b).eigenvaluesInc := by
  cases k with
  | zero => exact fun i ↦ i.elim0
  | succ m =>
    have hJ : (symTridiag (m + 1) a b).IsHermitian := isHermitian_symTridiag (m + 1) a b
    intro i j hij
    refine lt_of_le_of_ne (hJ.eigenvaluesInc_mono hij.le) fun heq ↦ ?_
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
    set b₁ := hJ.eigenvectorBasis (e i.rev)
    set b₂ := hJ.eigenvectorBasis (e j.rev)
    set v₁ : Fin (m + 1) → ℝ := b₁.ofLp
    set v₂ : Fin (m + 1) → ℝ := b₂.ofLp
    have hv₁_eig : symTridiag (m + 1) a b *ᵥ v₁ = hJ.eigenvaluesInc i • v₁ := by
      have hmul := hJ.mulVec_eigenvectorBasis (e i.rev)
      rwa [hJ.eigenvalues_apply_equivOfCardEq, ← IsHermitian.eigenvaluesInc_def] at hmul
    have hv₂_eig : symTridiag (m + 1) a b *ᵥ v₂ = hJ.eigenvaluesInc i • v₂ := by
      have hmul := hJ.mulVec_eigenvectorBasis (e j.rev)
      rwa [hJ.eigenvalues_apply_equivOfCardEq, ← IsHermitian.eigenvaluesInc_def, ← heq] at hmul
    have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ by
      have hn := hJ.eigenvectorBasis.norm_eq_one (e j.rev)
      have hb2_zero : hJ.eigenvectorBasis (e j.rev) = 0 := WithLp.ofLp_injective 2 h0
      rw [hb2_zero, norm_zero] at hn
      exact zero_ne_one hn
    have hv₂_zero : v₂ ⟨0, Nat.succ_pos m⟩ ≠ 0 :=
      symTridiag_eigenvector_zero_ne_zero hb hv₂_ne hv₂_eig
    set c₁ : ℝ := v₂ ⟨0, Nat.succ_pos m⟩
    set c₂ : ℝ := v₁ ⟨0, Nat.succ_pos m⟩
    set w_eucl : EuclideanSpace ℝ (Fin (m + 1)) := c₁ • b₁ - c₂ • b₂
    set w : Fin (m + 1) → ℝ := w_eucl.ofLp
    have hne_idx : e i.rev ≠ e j.rev :=
      e.injective.ne (Fin.rev_injective.ne hij.ne)
    have hinner_w : ⟪b₁, w_eucl⟫_ℝ = c₁ := by
      have h11 : ⟪b₁, b₁⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hJ.eigenvectorBasis.norm_eq_one, one_pow]
      have h12 : ⟪b₁, b₂⟫_ℝ = 0 := hJ.eigenvectorBasis.orthonormal.2 hne_idx
      simp only [w_eucl, inner_sub_right, inner_smul_right, h11, h12, mul_one, mul_zero, sub_zero]
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have hw0 : w_eucl = 0 := WithLp.ofLp_injective 2 h0
      rw [hw0, inner_zero_right] at hinner_w
      exact hv₂_zero hinner_w.symm
    have hw_eq : w = c₁ • v₁ - c₂ • v₂ := rfl
    have hw_eig : symTridiag (m + 1) a b *ᵥ w = hJ.eigenvaluesInc i • w := by
      rw [hw_eq, mulVec_sub, mulVec_smul, mulVec_smul, hv₁_eig, hv₂_eig, smul_sub,
        smul_comm c₁, smul_comm c₂]
    have hw_zero : w ⟨0, Nat.succ_pos m⟩ = 0 := by
      simp only [hw_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c₁, c₂]
      ring
    exact symTridiag_eigenvector_zero_ne_zero hb hw_ne hw_eig hw_zero

/-- The characteristic polynomial of a symmetric tridiagonal matrix with nonzero off-diagonal
entries has no repeated roots. -/
theorem nodup_roots_charpoly_symTridiag {k : ℕ} {a : Fin k → ℝ} {b : Fin (k - 1) → ℝ}
    (hb : ∀ i, b i ≠ 0) : (symTridiag k a b).charpoly.roots.Nodup := by
  have hJ : (symTridiag k a b).IsHermitian := isHermitian_symTridiag k a b
  rw [hJ.roots_charpoly_eq_eigenvalues₀]
  refine Multiset.Nodup.map ?_ Finset.univ.nodup
  intro i j hij
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] at hij
  have hij_inc : hJ.eigenvaluesInc i.rev = hJ.eigenvaluesInc j.rev := by
    simpa only [IsHermitian.eigenvaluesInc_def, Fin.rev_rev] using hij
  exact Fin.rev_injective ((strictMono_eigenvaluesInc_symTridiag hb).injective hij_inc)

end IrreducibilityAndSimplicity

end Papers.arxiv_2609_08480
