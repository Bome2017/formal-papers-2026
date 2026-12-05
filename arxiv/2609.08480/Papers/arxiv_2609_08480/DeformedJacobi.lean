module

public import Papers.arxiv_2609_08480.LaguerreJacobi

import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Deformed Laguerre Polynomials, Jacobi Matrices, and Extreme-Zero Branches (`arXiv:2609.08480`)

Formalizes the deformed Laguerre polynomial and tridiagonal matrix setup from K. Castillo,
*Symmetric products of Laguerre zeros* (`arXiv:2609.08480`, CC0 1.0 public domain,
`ProductLaguerre.tex`):
1. Deformed monic Laguerre polynomials `deformedLaguerrePolyS α n s` (`F(x, s)`) and
   `deformedLaguerrePoly α n t` (`\widehat L_{n+1}^{(\alpha)}(x, t) = F(x, t^2)`).
2. Deformed `(n + 1) × (n + 1)` symmetric tridiagonal Jacobi matrix `deformedLaguerreJacobi α n t`
   (`\mathcal J_{n+1}(t)`), its characteristic polynomial `F(x, t^2)`, positive definiteness for
   `-1 < α` and `0 ≤ t ≤ 1`, irreducibility, primitivity, and root simplicity for `0 < t`.
3. Canonical smallest and largest extreme-zero branches `deformedLaguerreSmallestZeroS` (`u(s)`)
   and `deformedLaguerreLargestZeroS` (`v(s)`), their products `deformedLaguerreExtremeProdS`
   (`G(s)`) and `deformedLaguerreExtremeProd` (`g_{n,\alpha}(t)`), `a`-localization
   `0 < u(s) < 2n + α + 1 < v(s)` for `-1 < α` and `5 ≤ n`, endpoint identifications at `0` and
   `1`, auxiliary functions `deformedLaguerreU`, `deformedLaguerreV`, `deformedLaguerrePhi`, and
   continuity on `[0, 1]`.

## Main declarations

* `deformedLaguerrePolyS`, `deformedLaguerrePoly`: deformed Laguerre polynomials in `s` and `t`.
* `deformedLaguerreJacobiOffDiag`, `deformedLaguerreJacobi`, `charpoly_deformedLaguerreJacobi`,
  `posDef_deformedLaguerreJacobi`, `isIrreducible_deformedLaguerreJacobi`,
  `isPrimitive_deformedLaguerreJacobi`, `strictMono_eigenvaluesInc_deformedLaguerreJacobi`,
  `nodup_roots_charpoly_deformedLaguerreJacobi`, `deformedLaguerreJacobi_eigenvaluesInc_pos`:
  deformed Jacobi matrix and spectral properties.
* `deformedLaguerreSmallestZeroS`, `deformedLaguerreLargestZeroS`,
  `deformedLaguerreExtremeProdS`, `deformedLaguerreExtremeProd`,
  `deformedLaguerreSmallestZeroS_eq_eigenvaluesInc`,
  `deformedLaguerreLargestZeroS_eq_eigenvaluesInc`, `deformedLaguerreExtremeProdS_zero`,
  `deformedLaguerreExtremeProdS_one`, `deformedLaguerreExtremeProd_zero`,
  `deformedLaguerreExtremeProd_one`: extreme-zero branches and endpoint values.
* `genLaguerreZero_zero_lt`, `lt_genLaguerreZero_last`, `deformedLaguerreSmallestZeroS_lt`,
  `lt_deformedLaguerreLargestZeroS`: `a`-localization (`-1 < α`, `5 ≤ n`).
* `deformedLaguerreU`, `deformedLaguerreV`, `deformedLaguerrePhi`,
  `continuousOn_deformedLaguerreSmallestZeroS`, `continuousOn_deformedLaguerreLargestZeroS`,
  `continuousOn_deformedLaguerreExtremeProdS`, `continuousOn_deformedLaguerreExtremeProd`,
  `continuousOn_deformedLaguerrePhi`: auxiliary functions and continuity on `[0, 1]`.

## Source correspondence

`ProductLaguerre.tex`, Section 1 & Section 2:

* `\label{eq:F-def}`, `\label{eq:deformed-Jacobi}`: `deformedLaguerrePolyS`,
  `deformedLaguerrePoly`, `deformedLaguerreJacobi`, `charpoly_deformedLaguerreJacobi`,
  `posDef_deformedLaguerreJacobi`.
* Section 2 `a`-localization, Cauchy interlacing, and continuity on `[0, 1]`:
  `genLaguerreZero_zero_lt`, `lt_genLaguerreZero_last`, `deformedLaguerreSmallestZeroS_lt`,
  `lt_deformedLaguerreLargestZeroS`, `continuousOn_deformedLaguerreSmallestZeroS`,
  `continuousOn_deformedLaguerreLargestZeroS`, `continuousOn_deformedLaguerreExtremeProdS`,
  `continuousOn_deformedLaguerreExtremeProd`, `continuousOn_deformedLaguerrePhi`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_08480

open Finset Filter Matrix Polynomial Topology
open scoped Matrix

/-! ### 1. Deformed Laguerre Polynomials -/

/-- Deformed Laguerre polynomial `F(x, s) = (x - (2n + α + 1)) p_n(x) - n(n + α) s p_{n-1}(x)`. -/
noncomputable def deformedLaguerrePolyS (α : ℝ) (n : ℕ) (s : ℝ) : ℝ[X] :=
  (X - C (2 * (n : ℝ) + α + 1)) * monicGenLaguerre α n -
    C ((n : ℝ) * ((n : ℝ) + α) * s) * monicGenLaguerre α (n - 1)

/-- Definitional expansion of `deformedLaguerrePolyS`. -/
theorem deformedLaguerrePolyS_def (α : ℝ) (n : ℕ) (s : ℝ) :
    deformedLaguerrePolyS α n s =
      (X - C (2 * (n : ℝ) + α + 1)) * monicGenLaguerre α n -
        C ((n : ℝ) * ((n : ℝ) + α) * s) * monicGenLaguerre α (n - 1) := rfl

@[simp]
theorem deformedLaguerrePolyS_zero (α : ℝ) (n : ℕ) :
    deformedLaguerrePolyS α n 0 = (X - C (2 * (n : ℝ) + α + 1)) * monicGenLaguerre α n := by
  simp [deformedLaguerrePolyS_def]

@[simp]
theorem deformedLaguerrePolyS_one (α : ℝ) (n : ℕ) :
    deformedLaguerrePolyS α n 1 = monicGenLaguerre α (n + 1) := by
  cases n with
  | zero => simp [deformedLaguerrePolyS_def, monicGenLaguerre_one]
  | succ k => rw [deformedLaguerrePolyS_def, mul_one, ← monicGenLaguerre_recurrence α (by omega)]

private lemma degree_deformedLaguerrePolyS_lead (α : ℝ) (n : ℕ) :
    ((X - C (2 * (n : ℝ) + α + 1)) * monicGenLaguerre α n).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
  have h1 : (X - C (2 * (n : ℝ) + α + 1)).Monic := monic_X_sub_C _
  have h2 : (monicGenLaguerre α n).Monic := monicGenLaguerre_monic α n
  rw [degree_mul' (by rw [h1.leadingCoeff, h2.leadingCoeff, one_mul]; exact one_ne_zero),
    degree_X_sub_C, degree_monicGenLaguerre, add_comm, ← Nat.cast_one, ← Nat.cast_add]

private lemma degree_deformedLaguerrePolyS_tail_lt (α : ℝ) (n : ℕ) (s : ℝ) :
    (C ((n : ℝ) * ((n : ℝ) + α) * s) * monicGenLaguerre α (n - 1)).degree <
      ((X - C (2 * (n : ℝ) + α + 1)) * monicGenLaguerre α n).degree := by
  rw [degree_deformedLaguerrePolyS_lead]
  by_cases hc : (n : ℝ) * ((n : ℝ) + α) * s = 0
  · rw [hc, map_zero, zero_mul, degree_zero]; exact WithBot.bot_lt_coe (n + 1)
  · rw [degree_C_mul hc, degree_monicGenLaguerre]; exact Nat.cast_lt.mpr (by omega)

/-- Every `deformedLaguerrePolyS α n s` is monic. -/
theorem deformedLaguerrePolyS_monic (α : ℝ) (n : ℕ) (s : ℝ) :
    (deformedLaguerrePolyS α n s).Monic := by
  rw [deformedLaguerrePolyS_def]
  exact ((monic_X_sub_C _).mul (monicGenLaguerre_monic α n)).sub_of_left
    (degree_deformedLaguerrePolyS_tail_lt α n s)

@[simp]
theorem degree_deformedLaguerrePolyS (α : ℝ) (n : ℕ) (s : ℝ) :
    (deformedLaguerrePolyS α n s).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
  rw [deformedLaguerrePolyS_def,
    degree_sub_eq_left_of_degree_lt (degree_deformedLaguerrePolyS_tail_lt α n s),
    degree_deformedLaguerrePolyS_lead]

@[simp]
theorem natDegree_deformedLaguerrePolyS (α : ℝ) (n : ℕ) (s : ℝ) :
    (deformedLaguerrePolyS α n s).natDegree = n + 1 :=
  natDegree_eq_of_degree_eq_some (degree_deformedLaguerrePolyS α n s)

/-- Every `deformedLaguerrePolyS α n s` is nonzero. -/
theorem deformedLaguerrePolyS_ne_zero (α : ℝ) (n : ℕ) (s : ℝ) :
    deformedLaguerrePolyS α n s ≠ 0 := (deformedLaguerrePolyS_monic α n s).ne_zero

/-- Deformed Laguerre polynomial `\widehat L_{n+1}^{(α)}(x, t) = F(x, t^2)`. -/
noncomputable def deformedLaguerrePoly (α : ℝ) (n : ℕ) (t : ℝ) : ℝ[X] :=
  deformedLaguerrePolyS α n (t ^ 2)

/-- Definitional expansion of `deformedLaguerrePoly`. -/
theorem deformedLaguerrePoly_def (α : ℝ) (n : ℕ) (t : ℝ) :
    deformedLaguerrePoly α n t = deformedLaguerrePolyS α n (t ^ 2) := rfl

@[simp]
theorem deformedLaguerrePoly_zero (α : ℝ) (n : ℕ) :
    deformedLaguerrePoly α n 0 = (X - C (2 * (n : ℝ) + α + 1)) * monicGenLaguerre α n := by
  rw [deformedLaguerrePoly_def, zero_pow two_ne_zero, deformedLaguerrePolyS_zero]

@[simp]
theorem deformedLaguerrePoly_one (α : ℝ) (n : ℕ) :
    deformedLaguerrePoly α n 1 = monicGenLaguerre α (n + 1) := by
  rw [deformedLaguerrePoly_def, one_pow, deformedLaguerrePolyS_one]

/-- Every `deformedLaguerrePoly α n t` is monic. -/
theorem deformedLaguerrePoly_monic (α : ℝ) (n : ℕ) (t : ℝ) : (deformedLaguerrePoly α n t).Monic :=
  deformedLaguerrePoly_def α n t ▸ deformedLaguerrePolyS_monic α n (t ^ 2)

@[simp]
theorem degree_deformedLaguerrePoly (α : ℝ) (n : ℕ) (t : ℝ) :
    (deformedLaguerrePoly α n t).degree = ((n + 1 : ℕ) : WithBot ℕ) :=
  deformedLaguerrePoly_def α n t ▸ degree_deformedLaguerrePolyS α n (t ^ 2)

@[simp]
theorem natDegree_deformedLaguerrePoly (α : ℝ) (n : ℕ) (t : ℝ) :
    (deformedLaguerrePoly α n t).natDegree = n + 1 :=
  deformedLaguerrePoly_def α n t ▸ natDegree_deformedLaguerrePolyS α n (t ^ 2)

/-! ### 2. Deformed Laguerre Jacobi Matrix -/

/-- Off-diagonal entries of `deformedLaguerreJacobi`, with the last entry scaled by `t`. -/
noncomputable def deformedLaguerreJacobiOffDiag (α : ℝ) (n : ℕ) (t : ℝ) : Fin n → ℝ :=
  fun i ↦ if i.1 + 1 = n then t * laguerreJacobiOffDiag α (n + 1) i
    else laguerreJacobiOffDiag α (n + 1) i

/-- Definitional expansion of `deformedLaguerreJacobiOffDiag`. -/
theorem deformedLaguerreJacobiOffDiag_def (α : ℝ) (n : ℕ) (t : ℝ) :
    deformedLaguerreJacobiOffDiag α n t = fun i ↦
      if i.1 + 1 = n then t * laguerreJacobiOffDiag α (n + 1) i
      else laguerreJacobiOffDiag α (n + 1) i := rfl

@[simp, grind =]
theorem deformedLaguerreJacobiOffDiag_apply (α : ℝ) (n : ℕ) (t : ℝ) (i : Fin n) :
    deformedLaguerreJacobiOffDiag α n t i =
      if i.1 + 1 = n then t * laguerreJacobiOffDiag α (n + 1) i
      else laguerreJacobiOffDiag α (n + 1) i := rfl

@[simp]
theorem deformedLaguerreJacobiOffDiag_one (α : ℝ) (n : ℕ) :
    deformedLaguerreJacobiOffDiag α n 1 = laguerreJacobiOffDiag α (n + 1) := by
  ext i; simp [deformedLaguerreJacobiOffDiag_apply]

/-- For `-1 < α` and `0 < t`, every entry of `deformedLaguerreJacobiOffDiag α n t` is positive. -/
theorem deformedLaguerreJacobiOffDiag_pos {α : ℝ} (hα : -1 < α) (n : ℕ) {t : ℝ} (ht : 0 < t)
    (i : Fin n) : 0 < deformedLaguerreJacobiOffDiag α n t i := by
  rw [deformedLaguerreJacobiOffDiag_apply]; split_ifs
  · exact mul_pos ht (laguerreJacobiOffDiag_pos hα (k := n + 1) i)
  · exact laguerreJacobiOffDiag_pos hα (k := n + 1) i

/-- Deformed `(n + 1) × (n + 1)` symmetric tridiagonal Laguerre Jacobi matrix
`\mathcal J_{n+1}(t)`, whose last off-diagonal pair is scaled by `t`. -/
noncomputable def deformedLaguerreJacobi (α : ℝ) (n : ℕ) (t : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  symTridiag (n + 1) (laguerreJacobiDiag α (n + 1)) (deformedLaguerreJacobiOffDiag α n t)

/-- Definitional expansion of `deformedLaguerreJacobi`. -/
theorem deformedLaguerreJacobi_def (α : ℝ) (n : ℕ) (t : ℝ) :
    deformedLaguerreJacobi α n t =
      symTridiag (n + 1) (laguerreJacobiDiag α (n + 1)) (deformedLaguerreJacobiOffDiag α n t) := rfl

@[simp, grind =]
theorem deformedLaguerreJacobi_apply_self (α : ℝ) (n : ℕ) (t : ℝ) (i : Fin (n + 1)) :
    deformedLaguerreJacobi α n t i i = laguerreJacobiDiag α (n + 1) i :=
  symTridiag_apply_self (laguerreJacobiDiag α (n + 1)) (deformedLaguerreJacobiOffDiag α n t) i

@[simp, grind =]
theorem deformedLaguerreJacobi_succ (α : ℝ) (n : ℕ) (t : ℝ) (i : Fin n) :
    deformedLaguerreJacobi α n t ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ =
      deformedLaguerreJacobiOffDiag α n t i :=
  symTridiag_succ (laguerreJacobiDiag α (n + 1)) (deformedLaguerreJacobiOffDiag α n t) i

@[simp, grind =]
theorem deformedLaguerreJacobi_pred (α : ℝ) (n : ℕ) (t : ℝ) (i : Fin n) :
    deformedLaguerreJacobi α n t ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ =
      deformedLaguerreJacobiOffDiag α n t i :=
  symTridiag_pred (laguerreJacobiDiag α (n + 1)) (deformedLaguerreJacobiOffDiag α n t) i

/-- Entries of `deformedLaguerreJacobi` outside the tridiagonal band vanish. -/
theorem deformedLaguerreJacobi_eq_zero_of_dist_gt_one (α : ℝ) (n : ℕ) (t : ℝ)
    {i j : Fin (n + 1)} (hij : i ≠ j) (h1 : i.1 + 1 ≠ j.1) (h2 : j.1 + 1 ≠ i.1) :
    deformedLaguerreJacobi α n t i j = 0 :=
  symTridiag_eq_zero_of_dist_gt_one (laguerreJacobiDiag α (n + 1))
    (deformedLaguerreJacobiOffDiag α n t) hij h1 h2

@[simp, grind =]
theorem deformedLaguerreJacobi_transpose (α : ℝ) (n : ℕ) (t : ℝ) :
    (deformedLaguerreJacobi α n t)ᵀ = deformedLaguerreJacobi α n t :=
  symTridiag_transpose (laguerreJacobiDiag α (n + 1)) (deformedLaguerreJacobiOffDiag α n t)

/-- Every `deformedLaguerreJacobi α n t` is symmetric. -/
theorem isSymm_deformedLaguerreJacobi (α : ℝ) (n : ℕ) (t : ℝ) :
    (deformedLaguerreJacobi α n t).IsSymm :=
  isSymm_symTridiag (n + 1) (laguerreJacobiDiag α (n + 1)) (deformedLaguerreJacobiOffDiag α n t)

/-- Every `deformedLaguerreJacobi α n t` is Hermitian over `ℝ`. -/
theorem isHermitian_deformedLaguerreJacobi (α : ℝ) (n : ℕ) (t : ℝ) :
    (deformedLaguerreJacobi α n t).IsHermitian :=
  isHermitian_symTridiag (n + 1) (laguerreJacobiDiag α (n + 1))
    (deformedLaguerreJacobiOffDiag α n t)

@[simp]
theorem deformedLaguerreJacobi_one (α : ℝ) (n : ℕ) :
    deformedLaguerreJacobi α n 1 = laguerreJacobi α (n + 1) := by
  rw [deformedLaguerreJacobi_def, laguerreJacobi_def, deformedLaguerreJacobiOffDiag_one]

/-- The leading `n × n` principal submatrix of `deformedLaguerreJacobi α n t` equals
`laguerreJacobi α n`. -/
theorem deformedLaguerreJacobi_submatrix_castSucc (α : ℝ) (n : ℕ) (t : ℝ) :
    (deformedLaguerreJacobi α n t).submatrix Fin.castSucc Fin.castSucc = laguerreJacobi α n := by
  ext i j; rw [submatrix_apply]
  wlog hij_le : i.1 ≤ j.1 generalizing i j
  · exact ((isSymm_deformedLaguerreJacobi α n t).apply i.castSucc j.castSucc).symm.trans
      ((this j i (by omega)).trans ((isSymm_laguerreJacobi α n).apply i j))
  by_cases hij : i = j
  · subst hij; rw [deformedLaguerreJacobi_apply_self, laguerreJacobi_apply_self,
      laguerreJacobiDiag_apply, laguerreJacobiDiag_apply]; rfl
  · by_cases h1 : i.1 + 1 = j.1
    · have hs := deformedLaguerreJacobi_succ α n t ⟨i.1, by omega⟩
      have hs' := laguerreJacobi_succ α n ⟨i.1, by omega⟩
      rw [show (⟨i.1, by omega⟩ : Fin (n + 1)) = i.castSucc from rfl,
        show (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) = j.castSucc from Fin.ext (by simp [h1]),
        deformedLaguerreJacobiOffDiag_apply, ite_eq_right (by dsimp; omega),
        laguerreJacobiOffDiag_apply] at hs
      rw [show (⟨i.1, by omega⟩ : Fin n) = i from rfl,
        show (⟨i.1 + 1, by omega⟩ : Fin n) = j from Fin.ext h1, laguerreJacobiOffDiag_apply] at hs'
      exact hs.trans hs'.symm
    · have h2 : j.1 + 1 ≠ i.1 := by omega
      exact (deformedLaguerreJacobi_eq_zero_of_dist_gt_one α n t
        (fun h ↦ hij (Fin.castSucc_injective _ h)) h1 h2).trans
        (laguerreJacobi_eq_zero_of_dist_gt_one α hij h1 h2).symm

private lemma laguerreJacobiOffDiag_sq {α : ℝ} (hα : -1 < α) (k : ℕ) (i : Fin (k - 1)) :
    laguerreJacobiOffDiag α k i ^ 2 = ((i : ℝ) + 1) * ((i : ℝ) + 1 + α) := by
  rw [laguerreJacobiOffDiag_apply, Real.sq_sqrt]
  exact mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i.1])

private lemma symTridiag_deformed_sub1 (α : ℝ) (m : ℕ) (t : ℝ) :
    symTridiag (m + 1) (fun i ↦ laguerreJacobiDiag α (m + 2) i.castSucc)
      (fun i : Fin ((m + 1) - 1) ↦ deformedLaguerreJacobiOffDiag α (m + 1) t i.castSucc) =
      laguerreJacobi α (m + 1) := by
  rw [laguerreJacobi_def]; congr 1
  ext i
  have hi : (i.castSucc : Fin (m + 1)).1 + 1 ≠ m + 1 := by have := i.isLt; simp; omega
  rw [deformedLaguerreJacobiOffDiag_apply, ite_eq_right (fun h ↦ absurd h hi),
    laguerreJacobiOffDiag_apply, laguerreJacobiOffDiag_apply]; rfl

private lemma symTridiag_deformed_sub2 (α : ℝ) (m : ℕ) (t : ℝ) :
    symTridiag m (fun i ↦ laguerreJacobiDiag α (m + 2) i.castSucc.castSucc)
      (fun i : Fin (m - 1) ↦ deformedLaguerreJacobiOffDiag α (m + 1) t ⟨i.1, by omega⟩) =
      laguerreJacobi α m := by
  rw [laguerreJacobi_def]; congr 1
  ext i
  have hi : (⟨i.1, by omega⟩ : Fin (m + 1)).1 + 1 ≠ m + 1 := by have := i.isLt; dsimp; omega
  rw [deformedLaguerreJacobiOffDiag_apply, ite_eq_right (fun h ↦ absurd h hi),
    laguerreJacobiOffDiag_apply, laguerreJacobiOffDiag_apply]

/-- For `-1 < α`, the characteristic polynomial of `deformedLaguerreJacobi α n t` is
`deformedLaguerrePoly α n t`. -/
theorem charpoly_deformedLaguerreJacobi {α : ℝ} (hα : -1 < α) (n : ℕ) (t : ℝ) :
    (deformedLaguerreJacobi α n t).charpoly = deformedLaguerrePoly α n t := by
  cases n with
  | zero =>
    rw [deformedLaguerreJacobi_def, charpoly_symTridiag_one, laguerreJacobiDiag_apply,
      deformedLaguerrePoly_def, deformedLaguerrePolyS_def]; simp
  | succ m =>
    rw [deformedLaguerreJacobi_def, charpoly_symTridiag_succ_succ,
      symTridiag_deformed_sub1 α m t, symTridiag_deformed_sub2 α m t,
      charpoly_laguerreJacobi hα (m + 1), charpoly_laguerreJacobi hα m,
      deformedLaguerreJacobiOffDiag_apply, ite_eq_left (by simp), mul_pow,
      laguerreJacobiOffDiag_sq hα (m + 2) (Fin.last m), Fin.val_last,
      laguerreJacobiDiag_apply, Fin.val_last, deformedLaguerrePoly_def,
      deformedLaguerrePolyS_def, Nat.add_sub_cancel]
    push_cast; ring_nf

private lemma deformedLaguerreJacobi_entry_decomp (α : ℝ) (n : ℕ) (t : ℝ) (i j : Fin (n + 1)) :
    let d : Fin (n + 1) → ℝ := fun r ↦ if r = Fin.last n then t else 1
    let a : ℝ := 2 * (n : ℝ) + α + 1
    deformedLaguerreJacobi α n t i j =
      d i * laguerreJacobi α (n + 1) i j * d j +
        if i = Fin.last n ∧ j = Fin.last n then a * (1 - t ^ 2) else 0 := by
  intro d a
  wlog hij_le : i.1 ≤ j.1 generalizing i j
  · have hsym1 := (isSymm_deformedLaguerreJacobi α n t).apply i j
    have hsym2 := (isSymm_laguerreJacobi α (n + 1)).apply i j
    have heq := this j i (by omega)
    rw [hsym1, hsym2] at heq; rw [heq, mul_comm (d i)]; simp only [and_comm]; ring
  by_cases hij : i = j
  · subst hij; rw [deformedLaguerreJacobi_apply_self, laguerreJacobi_apply_self]
    by_cases hi : i = Fin.last n
    · subst hi; simp only [d, a, ↓reduceIte, and_self, laguerreJacobiDiag_apply, Fin.val_last]; ring
    · simp [d, hi]
  · by_cases h1 : i.1 + 1 = j.1
    · have hs := deformedLaguerreJacobi_succ α n t ⟨i.1, by omega⟩
      have hs' := laguerreJacobi_succ α (n + 1) ⟨i.1, by omega⟩
      rw [show (⟨i.1, by omega⟩ : Fin (n + 1)) = i from rfl,
        show (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) = j from Fin.ext h1] at hs hs'
      have hi_ne : i ≠ Fin.last n := fun h ↦ by
        have := congrArg Fin.val h; simp only [Fin.val_last] at this; omega
      rw [hs, hs', deformedLaguerreJacobiOffDiag_apply]
      by_cases hj_last : j = Fin.last n
      · have hin : i.1 + 1 = n := by
          have := congrArg Fin.val hj_last; simpa [Fin.val_last] using h1.trans this
        rw [ite_eq_left hin]; simp only [d, hi_ne, hj_last, ↓reduceIte, one_mul, false_and,
          add_zero]; ring
      · have hin : i.1 + 1 ≠ n := fun h ↦ hj_last (Fin.ext (by simp [← h1, h]))
        rw [ite_eq_right hin]; simp [d, hi_ne, hj_last]
    · have hij_ne : ¬ (i = Fin.last n ∧ j = Fin.last n) := fun ⟨hi, hj⟩ ↦ hij (hi.trans hj.symm)
      rw [deformedLaguerreJacobi_eq_zero_of_dist_gt_one α n t hij h1 (by omega),
        laguerreJacobi_eq_zero_of_dist_gt_one α hij h1 (by omega), ite_eq_right hij_ne, mul_zero,
        zero_mul, add_zero]

/-- For `-1 < α` and `0 ≤ t ≤ 1`, the deformed Jacobi matrix `deformedLaguerreJacobi α n t` is
positive definite. -/
theorem posDef_deformedLaguerreJacobi {α : ℝ} (hα : -1 < α) (n : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (deformedLaguerreJacobi α n t).PosDef := by
  let d : Fin (n + 1) → ℝ := fun r ↦ if r = Fin.last n then t else 1
  let a : ℝ := 2 * (n : ℝ) + α + 1
  have hJpd : (laguerreJacobi α (n + 1)).PosDef := posDef_laguerreJacobi hα
  have ha_pos : 0 < a := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_deformedLaguerreJacobi α n t, fun x hx ↦ ?_⟩
  let y : Fin (n + 1) → ℝ := fun i ↦ d i * x i
  have hquad : star x ⬝ᵥ deformedLaguerreJacobi α n t *ᵥ x =
      y ⬝ᵥ laguerreJacobi α (n + 1) *ᵥ y + a * (1 - t ^ 2) * (x (Fin.last n)) ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
    have hsum : (∑ i, ∑ j, x i * (deformedLaguerreJacobi α n t i j * x j)) =
        (∑ i, ∑ j, y i * (laguerreJacobi α (n + 1) i j * y j)) +
          ∑ i, ∑ j, (if i = Fin.last n ∧ j = Fin.last n then a * (1 - t ^ 2) * (x i * x j)
            else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [deformedLaguerreJacobi_entry_decomp α n t i j]; split_ifs <;> dsimp only [y] <;> ring
    rw [hsum]; congr 1
    rw [Finset.sum_eq_single (Fin.last n) (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
        (fun h ↦ absurd (Finset.mem_univ _) h), Finset.sum_eq_single (Fin.last n)
        (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [sq]
  rw [hquad]
  have hy_nn : 0 ≤ y ⬝ᵥ laguerreJacobi α (n + 1) *ᵥ y := by
    simpa only [star_trivial] using hJpd.posSemidef.dotProduct_mulVec_nonneg y
  by_cases hy0 : y = 0
  · have hxn : x (Fin.last n) ≠ 0 := fun hx0 ↦ hx <| funext fun i ↦ by
      by_cases hi : i = Fin.last n
      · exact hi ▸ hx0
      · simpa [y, d, hi] using congrFun hy0 i
    have ht_lt : t < 1 := lt_of_le_of_ne ht1 fun h ↦ by
      have hn := congrFun hy0 (Fin.last n); simp only [h, y, d, ↓reduceIte, one_mul] at hn
      exact hxn hn
    have ht2_pos : 0 < 1 - t ^ 2 := by nlinarith
    linarith [mul_pos (mul_pos ha_pos ht2_pos) (sq_pos_of_ne_zero hxn)]
  · have hy_pos : 0 < y ⬝ᵥ laguerreJacobi α (n + 1) *ᵥ y := by
      simpa only [star_trivial] using hJpd.dotProduct_mulVec_pos hy0
    linarith [mul_nonneg (mul_nonneg ha_pos.le ht2) (sq_nonneg (x (Fin.last n)))]

/-- For `-1 < α`, `1 ≤ n`, and `0 < t`, `deformedLaguerreJacobi α n t` is irreducible. -/
theorem isIrreducible_deformedLaguerreJacobi {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) : (deformedLaguerreJacobi α n t).IsIrreducible :=
  deformedLaguerreJacobi_def α n t ▸ isIrreducible_symTridiag (by omega)
    (laguerreJacobiDiag α (n + 1)) (deformedLaguerreJacobiOffDiag α n t)
    (fun i ↦ (laguerreJacobiDiag_pos hα i).le) (deformedLaguerreJacobiOffDiag_pos hα n ht)

/-- For `-1 < α` and `0 < t`, `deformedLaguerreJacobi α n t` is primitive. -/
theorem isPrimitive_deformedLaguerreJacobi {α : ℝ} (hα : -1 < α) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (deformedLaguerreJacobi α n t).IsPrimitive :=
  deformedLaguerreJacobi_def α n t ▸ isPrimitive_symTridiag (laguerreJacobiDiag α (n + 1))
    (deformedLaguerreJacobiOffDiag α n t) (fun i ↦ (laguerreJacobiDiag_pos hα i).le)
    (deformedLaguerreJacobiOffDiag_pos hα n ht) ⟨0, laguerreJacobiDiag_pos hα 0⟩

/-- For `-1 < α` and `0 < t`, eigenvalues of `deformedLaguerreJacobi α n t` strictly increase. -/
theorem strictMono_eigenvaluesInc_deformedLaguerreJacobi {α : ℝ} (hα : -1 < α) (n : ℕ)
    {t : ℝ} (ht : 0 < t) :
    StrictMono (isHermitian_deformedLaguerreJacobi α n t).eigenvaluesInc := by
  rw [IsHermitian.eigenvaluesInc_congr (deformedLaguerreJacobi_def α n t) _ _]
  exact strictMono_eigenvaluesInc_symTridiag
    (fun i ↦ (deformedLaguerreJacobiOffDiag_pos hα n ht i).ne')

/-- For `-1 < α` and `0 < t`, `(deformedLaguerreJacobi α n t).charpoly` has simple roots. -/
theorem nodup_roots_charpoly_deformedLaguerreJacobi {α : ℝ} (hα : -1 < α) (n : ℕ)
    {t : ℝ} (ht : 0 < t) : (deformedLaguerreJacobi α n t).charpoly.roots.Nodup :=
  deformedLaguerreJacobi_def α n t ▸ nodup_roots_charpoly_symTridiag
    (fun i ↦ (deformedLaguerreJacobiOffDiag_pos hα n ht i).ne')

/-- For `-1 < α` and `0 ≤ t ≤ 1`, all eigenvalues of `deformedLaguerreJacobi α n t` are `> 0`. -/
theorem deformedLaguerreJacobi_eigenvaluesInc_pos {α : ℝ} (hα : -1 < α) (n : ℕ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (j : Fin (Fintype.card (Fin (n + 1)))) :
    0 < (isHermitian_deformedLaguerreJacobi α n t).eigenvaluesInc j := by
  have hJ := isHermitian_deformedLaguerreJacobi α n t
  rw [IsHermitian.eigenvaluesInc_def, ← hJ.eigenvalues_apply_equivOfCardEq]
  exact (hJ.posDef_iff_eigenvalues_pos.mp (posDef_deformedLaguerreJacobi hα n ht0 ht1)) _

/-! ### 3. Canonical Extreme-Zero Branches, `a`-Localization, and Continuity -/

/-- Canonical smallest real zero `u(s)` of `deformedLaguerrePolyS α n s` (and `0` if empty). -/
noncomputable def deformedLaguerreSmallestZeroS (α : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  if h : (deformedLaguerrePolyS α n s).roots.toFinset.Nonempty then
    (deformedLaguerrePolyS α n s).roots.toFinset.min' h
  else 0

/-- Definitional expansion of `deformedLaguerreSmallestZeroS`. -/
theorem deformedLaguerreSmallestZeroS_def (α : ℝ) (n : ℕ) (s : ℝ) :
    deformedLaguerreSmallestZeroS α n s =
      if h : (deformedLaguerrePolyS α n s).roots.toFinset.Nonempty then
        (deformedLaguerrePolyS α n s).roots.toFinset.min' h
      else 0 := rfl

/-- Canonical largest real zero `v(s)` of `deformedLaguerrePolyS α n s` (and `0` if empty). -/
noncomputable def deformedLaguerreLargestZeroS (α : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  if h : (deformedLaguerrePolyS α n s).roots.toFinset.Nonempty then
    (deformedLaguerrePolyS α n s).roots.toFinset.max' h
  else 0

/-- Definitional expansion of `deformedLaguerreLargestZeroS`. -/
theorem deformedLaguerreLargestZeroS_def (α : ℝ) (n : ℕ) (s : ℝ) :
    deformedLaguerreLargestZeroS α n s =
      if h : (deformedLaguerrePolyS α n s).roots.toFinset.Nonempty then
        (deformedLaguerrePolyS α n s).roots.toFinset.max' h
      else 0 := rfl

/-- Product `G(s) = u(s) * v(s)` of the extreme real zeros of `deformedLaguerrePolyS α n s`. -/
noncomputable def deformedLaguerreExtremeProdS (α : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  deformedLaguerreSmallestZeroS α n s * deformedLaguerreLargestZeroS α n s

/-- Definitional expansion of `deformedLaguerreExtremeProdS`. -/
theorem deformedLaguerreExtremeProdS_def (α : ℝ) (n : ℕ) (s : ℝ) :
    deformedLaguerreExtremeProdS α n s =
      deformedLaguerreSmallestZeroS α n s * deformedLaguerreLargestZeroS α n s := rfl

/-- Product `g_{n,α}(t) = G(t^2)` of the extreme real zeros of `deformedLaguerrePoly α n t`. -/
noncomputable def deformedLaguerreExtremeProd (α : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  deformedLaguerreExtremeProdS α n (t ^ 2)

/-- Definitional expansion of `deformedLaguerreExtremeProd`. -/
theorem deformedLaguerreExtremeProd_def (α : ℝ) (n : ℕ) (t : ℝ) :
    deformedLaguerreExtremeProd α n t = deformedLaguerreExtremeProdS α n (t ^ 2) := rfl

private lemma mem_roots_deformedLaguerrePolyS_iff_exists_eigenvaluesInc {α : ℝ} (hα : -1 < α)
    (n : ℕ) {s : ℝ} (hs : 0 ≤ s) {x : ℝ} :
    x ∈ (deformedLaguerrePolyS α n s).roots.toFinset ↔
      ∃ i : Fin (Fintype.card (Fin (n + 1))),
        (isHermitian_deformedLaguerreJacobi α n (Real.sqrt s)).eigenvaluesInc i = x := by
  have hchar : (deformedLaguerreJacobi α n (Real.sqrt s)).charpoly =
      deformedLaguerrePolyS α n s := by
    rw [charpoly_deformedLaguerreJacobi hα, deformedLaguerrePoly_def, Real.sq_sqrt hs]
  have hJ := isHermitian_deformedLaguerreJacobi α n (Real.sqrt s)
  rw [Multiset.mem_toFinset, ← hchar, hJ.roots_charpoly_eq_eigenvalues₀]
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
    Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
  exact ⟨fun ⟨i, hi⟩ ↦
      ⟨i.rev, by rw [IsHermitian.eigenvaluesInc_def, Fin.rev_rev]; exact hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨i.rev, by rw [← hi, IsHermitian.eigenvaluesInc_def]⟩⟩

/-- For `-1 < α` and `0 ≤ s`, `u(s)` equals the smallest eigenvalue of
`deformedLaguerreJacobi α n (Real.sqrt s)`. -/
theorem deformedLaguerreSmallestZeroS_eq_eigenvaluesInc {α : ℝ} (hα : -1 < α) (n : ℕ)
    {s : ℝ} (hs : 0 ≤ s) :
    deformedLaguerreSmallestZeroS α n s =
      (isHermitian_deformedLaguerreJacobi α n (Real.sqrt s)).eigenvaluesInc
        ⟨0, Fintype.card_pos⟩ := by
  have hJ := isHermitian_deformedLaguerreJacobi α n (Real.sqrt s)
  have hmem : hJ.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ∈
      (deformedLaguerrePolyS α n s).roots.toFinset :=
    (mem_roots_deformedLaguerrePolyS_iff_exists_eigenvaluesInc hα n hs).mpr ⟨_, rfl⟩
  have hne : (deformedLaguerrePolyS α n s).roots.toFinset.Nonempty := ⟨_, hmem⟩
  rw [deformedLaguerreSmallestZeroS_def, dite_eq_left hne]
  refine (Finset.min'_eq_iff _ hne _).mpr ⟨hmem, fun y hy ↦ ?_⟩
  obtain ⟨i, rfl⟩ := (mem_roots_deformedLaguerrePolyS_iff_exists_eigenvaluesInc hα n hs).mp hy
  exact hJ.eigenvaluesInc_mono (Fin.zero_le i)

/-- For `-1 < α` and `0 ≤ s`, `v(s)` equals the largest eigenvalue of
`deformedLaguerreJacobi α n (Real.sqrt s)`. -/
theorem deformedLaguerreLargestZeroS_eq_eigenvaluesInc {α : ℝ} (hα : -1 < α) (n : ℕ)
    {s : ℝ} (hs : 0 ≤ s) :
    deformedLaguerreLargestZeroS α n s =
      (isHermitian_deformedLaguerreJacobi α n (Real.sqrt s)).eigenvaluesInc
        (Fin.cast (Fintype.card_fin (n + 1)).symm (Fin.last n)) := by
  have hJ := isHermitian_deformedLaguerreJacobi α n (Real.sqrt s)
  have hmem : hJ.eigenvaluesInc (Fin.cast (Fintype.card_fin (n + 1)).symm (Fin.last n)) ∈
      (deformedLaguerrePolyS α n s).roots.toFinset :=
    (mem_roots_deformedLaguerrePolyS_iff_exists_eigenvaluesInc hα n hs).mpr ⟨_, rfl⟩
  have hne : (deformedLaguerrePolyS α n s).roots.toFinset.Nonempty := ⟨_, hmem⟩
  rw [deformedLaguerreLargestZeroS_def, dite_eq_left hne]
  refine (Finset.max'_eq_iff _ hne _).mpr ⟨hmem, fun y hy ↦ ?_⟩
  obtain ⟨i, rfl⟩ := (mem_roots_deformedLaguerrePolyS_iff_exists_eigenvaluesInc hα n hs).mp hy
  exact hJ.eigenvaluesInc_mono (by
    simp only [Fin.le_def, Fin.val_cast, Fin.val_last]
    have hi := i.isLt; simp only [Fintype.card_fin] at hi; omega)

@[simp]
theorem eval_deformedLaguerreSmallestZeroS {α : ℝ} (hα : -1 < α) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (deformedLaguerrePolyS α n s).eval (deformedLaguerreSmallestZeroS α n s) = 0 :=
  (mem_roots (deformedLaguerrePolyS_ne_zero α n s)).mp <| by
    rw [deformedLaguerreSmallestZeroS_eq_eigenvaluesInc hα n hs, ← Multiset.mem_toFinset,
      mem_roots_deformedLaguerrePolyS_iff_exists_eigenvaluesInc hα n hs]; exact ⟨_, rfl⟩

@[simp]
theorem eval_deformedLaguerreLargestZeroS {α : ℝ} (hα : -1 < α) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (deformedLaguerrePolyS α n s).eval (deformedLaguerreLargestZeroS α n s) = 0 :=
  (mem_roots (deformedLaguerrePolyS_ne_zero α n s)).mp <| by
    rw [deformedLaguerreLargestZeroS_eq_eigenvaluesInc hα n hs, ← Multiset.mem_toFinset,
      mem_roots_deformedLaguerrePolyS_iff_exists_eigenvaluesInc hα n hs]; exact ⟨_, rfl⟩

/-- For `-1 < α` and `0 ≤ s ≤ 1`, `u(s)` is strictly positive. -/
theorem deformedLaguerreSmallestZeroS_pos {α : ℝ} (hα : -1 < α) (n : ℕ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 < deformedLaguerreSmallestZeroS α n s :=
  (deformedLaguerreSmallestZeroS_eq_eigenvaluesInc hα n hs0).symm ▸
    deformedLaguerreJacobi_eigenvaluesInc_pos hα n (Real.sqrt_nonneg s)
      (Real.sqrt_le_one.mpr hs1) _

/-- For `-1 < α` and `0 ≤ s ≤ 1`, `v(s)` is strictly positive. -/
theorem deformedLaguerreLargestZeroS_pos {α : ℝ} (hα : -1 < α) (n : ℕ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 < deformedLaguerreLargestZeroS α n s :=
  (deformedLaguerreLargestZeroS_eq_eigenvaluesInc hα n hs0).symm ▸
    deformedLaguerreJacobi_eigenvaluesInc_pos hα n (Real.sqrt_nonneg s)
      (Real.sqrt_le_one.mpr hs1) _

/-- For `-1 < α` and `0 ≤ s ≤ 1`, `G(s) = u(s) * v(s)` is strictly positive. -/
theorem deformedLaguerreExtremeProdS_pos {α : ℝ} (hα : -1 < α) (n : ℕ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 < deformedLaguerreExtremeProdS α n s :=
  mul_pos (deformedLaguerreSmallestZeroS_pos hα n hs0 hs1)
    (deformedLaguerreLargestZeroS_pos hα n hs0 hs1)

/-- For `-1 < α` and `2 ≤ n`, `genLaguerreZero α n ⟨0, _⟩ < 2n + α + 1`. -/
theorem genLaguerreZero_zero_lt {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 2 ≤ n) :
    genLaguerreZero α n ⟨0, by omega⟩ < 2 * (n : ℝ) + α + 1 := by
  have hlt1 : ∀ (m : ℕ) (hm : 2 ≤ m), genLaguerreZero α m ⟨0, by omega⟩ < α + 1 := fun m hm ↦ by
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hm with h2 | hgt
      · have hk : k = 1 := by omega
        subst hk
        have h1 : genLaguerreZero α 1 ⟨0, Nat.one_pos⟩ = α + 1 := by
          simpa [genLaguerreSmallestZero_def] using genLaguerreSmallestZero_one hα
        exact h1 ▸ (genLaguerreZero_interlace hα 1 ⟨0, Nat.one_pos⟩).1
      · exact (genLaguerreZero_interlace hα k ⟨0, by omega⟩).1.trans (ih (by omega))
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact (hlt1 n hn).trans (by linarith)

/-- For `-1 < α` and `5 ≤ n`, `2n + α + 1 < genLaguerreZero α n ⟨n - 1, _⟩`. -/
theorem lt_genLaguerreZero_last {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n) :
    2 * (n : ℝ) + α + 1 < genLaguerreZero α n ⟨n - 1, by omega⟩ := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let i₀ : Fin n := ⟨n - 2, by omega⟩
  let i₁ : Fin n := ⟨n - 1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp only [i₀, i₁] at this; omega
  let w : Fin n → ℝ := Pi.single i₀ 1 + Pi.single i₁ 1
  have hw_ne : w ≠ 0 := fun h ↦ by
    have := congrFun h i₁; simp [w, hi₀₁.symm] at this
  have hdot_ww : w ⬝ᵥ w = 2 := by
    simp only [w, dotProduct_add, dotProduct_single, mul_one, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hi₀₁, Pi.single_eq_of_ne hi₀₁.symm]; norm_num
  let J := laguerreJacobi α n
  have hsym : J i₁ i₀ = J i₀ i₁ := by simpa using (isSymm_laguerreJacobi α n).apply i₀ i₁
  have hsingle (a b : Fin n) : Pi.single a (1 : ℝ) ⬝ᵥ J *ᵥ Pi.single b (1 : ℝ) = J a b := by
    simp [mulVec_single]
  have hdot_Jw : w ⬝ᵥ J *ᵥ w = J i₀ i₀ + 2 * J i₀ i₁ + J i₁ i₁ := by
    simp only [w, mulVec_add, dotProduct_add, add_dotProduct, hsingle, hsym]; ring
  have hJ00 : J i₀ i₀ = 2 * ((n : ℝ) - 2) + α + 1 := by
    dsimp only [J]; rw [laguerreJacobi_apply_self, laguerreJacobiDiag_apply]
    simp only [i₀]; rw [Nat.cast_sub (by omega), Nat.cast_two]
  have hJ11 : J i₁ i₁ = 2 * ((n : ℝ) - 1) + α + 1 := by
    dsimp only [J]; rw [laguerreJacobi_apply_self, laguerreJacobiDiag_apply]
    simp only [i₁]; rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hJ01 : J i₀ i₁ = Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) - 1 + α)) := by
    have hs := laguerreJacobi_succ α n ⟨n - 2, by omega⟩
    rw [show (⟨n - 2, by omega⟩ : Fin n) = i₀ from rfl,
      show (⟨(n - 2) + 1, by omega⟩ : Fin n) = i₁ from Fin.ext (by simp [i₁]; omega),
      laguerreJacobiOffDiag_apply,
      show ((⟨n - 2, by omega⟩ : Fin (n - 1)) : ℝ) + 1 = (n : ℝ) - 1 by
        rw [Nat.cast_sub (by omega), Nat.cast_two]; ring] at hs
    exact hs
  have hsqrt : (3 : ℝ) < J i₀ i₁ := by
    rw [hJ01, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [show (4 : ℝ) ≤ (n : ℝ) - 1 by linarith, show (3 : ℝ) < (n : ℝ) - 1 + α by linarith]
  have hray_gt : 2 * (n : ℝ) + α + 1 < rayleighQuotient J w := by
    rw [rayleighQuotient_def, lt_div_iff₀ (by rw [hdot_ww]; norm_num), hdot_ww, hdot_Jw,
      hJ00, hJ11]; linarith
  have hray_le := (isHermitian_laguerreJacobi α n).rayleighQuotient_le_eigenvaluesInc_last hw_ne
  rw [eigenvaluesInc_laguerreJacobi hα,
    show Fin.cast (Fintype.card_fin n) ⟨Fintype.card (Fin n) - 1, Nat.sub_lt Fintype.card_pos
      Nat.one_pos⟩ = (⟨n - 1, by omega⟩ : Fin n) from by ext; simp [Fintype.card_fin]] at hray_le
  exact hray_gt.trans_le hray_le

private lemma interlaces_laguerreJacobi_deformed (α : ℝ) (n : ℕ) (t : ℝ) :
    Interlaces (isHermitian_laguerreJacobi α n)
      (isHermitian_deformedLaguerreJacobi α n t) := by
  let f : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
  have hinter := Interlaces.submatrix (isHermitian_deformedLaguerreJacobi α n t) f
  have hcongr := IsHermitian.eigenvaluesInc_congr
    (deformedLaguerreJacobi_submatrix_castSucc α n t)
    ((isHermitian_deformedLaguerreJacobi α n t).submatrix f)
    (isHermitian_laguerreJacobi α n)
  exact ⟨hinter.card_le, fun i ↦
    ⟨hcongr ▸ hinter.le_eigenvaluesInc i, hcongr ▸ hinter.eigenvaluesInc_le i⟩⟩

/-- For `-1 < α`, `5 ≤ n`, and `0 ≤ s`, `u(s) < 2n + α + 1`. -/
theorem deformedLaguerreSmallestZeroS_lt {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n)
    {s : ℝ} (hs0 : 0 ≤ s) :
    deformedLaguerreSmallestZeroS α n s < 2 * (n : ℝ) + α + 1 := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hle := (interlaces_laguerreJacobi_deformed α n (Real.sqrt s)).le_eigenvaluesInc
    ⟨0, Fintype.card_pos⟩
  rw [eigenvaluesInc_laguerreJacobi hα] at hle
  rw [deformedLaguerreSmallestZeroS_eq_eigenvaluesInc hα n hs0]
  exact hle.trans_lt (genLaguerreZero_zero_lt hα (by omega))

/-- For `-1 < α`, `5 ≤ n`, and `0 ≤ s`, `2n + α + 1 < v(s)`. -/
theorem lt_deformedLaguerreLargestZeroS {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n)
    {s : ℝ} (hs0 : 0 ≤ s) :
    2 * (n : ℝ) + α + 1 < deformedLaguerreLargestZeroS α n s := by
  have hge := (interlaces_laguerreJacobi_deformed α n (Real.sqrt s)).eigenvaluesInc_le
    (Fin.cast (Fintype.card_fin n).symm ⟨n - 1, by omega⟩)
  rw [eigenvaluesInc_laguerreJacobi hα] at hge
  have hlast_idx : (⟨(Fin.cast (Fintype.card_fin n).symm ⟨n - 1, by omega⟩ :
        Fin (Fintype.card (Fin n))).1 +
        (Fintype.card (Fin (n + 1)) - Fintype.card (Fin n)), by
      simp only [Fin.val_cast, Fintype.card_fin]; omega⟩ :
        Fin (Fintype.card (Fin (n + 1)))) =
      Fin.cast (Fintype.card_fin (n + 1)).symm (Fin.last n) := by
    ext; simp only [Fin.val_cast, Fintype.card_fin, Fin.val_last]; omega
  rw [hlast_idx, show Fin.cast (Fintype.card_fin n)
      (Fin.cast (Fintype.card_fin n).symm (⟨n - 1, by omega⟩ : Fin n)) =
      ⟨n - 1, by omega⟩ from by ext; simp] at hge
  rw [deformedLaguerreLargestZeroS_eq_eigenvaluesInc hα n hs0]
  exact (lt_genLaguerreZero_last hα hn).trans_le hge

private lemma mem_roots_deformedLaguerrePolyS_zero_iff {α : ℝ} (hα : -1 < α) (n : ℕ) (x : ℝ) :
    x ∈ (deformedLaguerrePolyS α n 0).roots.toFinset ↔
      x = 2 * (n : ℝ) + α + 1 ∨ ∃ k : Fin n, genLaguerreZero α n k = x := by
  have hfac : (-1 : ℝ) ^ n * (Nat.factorial n : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  rw [Multiset.mem_toFinset, mem_roots (deformedLaguerrePolyS_ne_zero α n 0), IsRoot.def,
    deformedLaguerrePolyS_zero, eval_mul, eval_sub, eval_X, eval_C, eval_monicGenLaguerre,
    mul_eq_zero, sub_eq_zero, mul_eq_zero, or_iff_right_of_imp (fun h ↦ absurd h hfac),
    ← IsRoot.def, ← mem_roots (genLaguerre_ne_zero ℝ α n),
    mem_roots_genLaguerre_iff_exists_genLaguerreZero hα n]

/-- For `-1 < α` and `5 ≤ n`, `u(0)` equals the smallest zero of `L_n^{(α)}`. -/
theorem deformedLaguerreSmallestZeroS_zero {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n) :
    deformedLaguerreSmallestZeroS α n 0 = genLaguerreZero α n ⟨0, by omega⟩ := by
  have hx0 : genLaguerreZero α n ⟨0, by omega⟩ ∈
      (deformedLaguerrePolyS α n 0).roots.toFinset :=
    (mem_roots_deformedLaguerrePolyS_zero_iff hα n _).mpr (Or.inr ⟨⟨0, by omega⟩, rfl⟩)
  have hne : (deformedLaguerrePolyS α n 0).roots.toFinset.Nonempty := ⟨_, hx0⟩
  rw [deformedLaguerreSmallestZeroS_def, dite_eq_left hne]
  refine (Finset.min'_eq_iff _ hne _).mpr ⟨hx0, fun y hy ↦ ?_⟩
  rcases (mem_roots_deformedLaguerrePolyS_zero_iff hα n y).mp hy with rfl | ⟨k, rfl⟩
  · exact (genLaguerreZero_zero_lt hα (by omega)).le
  · exact (strictMono_genLaguerreZero hα n).monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.1))

/-- For `-1 < α` and `5 ≤ n`, `v(0)` equals the largest zero of `L_n^{(α)}`. -/
theorem deformedLaguerreLargestZeroS_zero {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n) :
    deformedLaguerreLargestZeroS α n 0 = genLaguerreZero α n ⟨n - 1, by omega⟩ := by
  have hxlast : genLaguerreZero α n ⟨n - 1, by omega⟩ ∈
      (deformedLaguerrePolyS α n 0).roots.toFinset :=
    (mem_roots_deformedLaguerrePolyS_zero_iff hα n _).mpr (Or.inr ⟨⟨n - 1, by omega⟩, rfl⟩)
  have hne : (deformedLaguerrePolyS α n 0).roots.toFinset.Nonempty := ⟨_, hxlast⟩
  rw [deformedLaguerreLargestZeroS_def, dite_eq_left hne]
  refine (Finset.max'_eq_iff _ hne _).mpr ⟨hxlast, fun y hy ↦ ?_⟩
  rcases (mem_roots_deformedLaguerrePolyS_zero_iff hα n y).mp hy with rfl | ⟨k, rfl⟩
  · exact (lt_genLaguerreZero_last hα hn).le
  · exact (strictMono_genLaguerreZero hα n).monotone (by simp only [Fin.le_def]; omega)

private lemma mem_roots_deformedLaguerrePolyS_one_iff {α : ℝ} (hα : -1 < α) (n : ℕ) (x : ℝ) :
    x ∈ (deformedLaguerrePolyS α n 1).roots.toFinset ↔
      ∃ k : Fin (n + 1), genLaguerreZero α (n + 1) k = x := by
  rw [Multiset.mem_toFinset, deformedLaguerrePolyS_one, roots_monicGenLaguerre,
    mem_roots_genLaguerre_iff_exists_genLaguerreZero hα (n + 1)]

/-- For `-1 < α`, `u(1)` equals the smallest zero of `L_{n+1}^{(α)}`. -/
theorem deformedLaguerreSmallestZeroS_one {α : ℝ} (hα : -1 < α) (n : ℕ) :
    deformedLaguerreSmallestZeroS α n 1 = genLaguerreZero α (n + 1) ⟨0, Nat.succ_pos n⟩ := by
  have hx0 : genLaguerreZero α (n + 1) ⟨0, Nat.succ_pos n⟩ ∈
      (deformedLaguerrePolyS α n 1).roots.toFinset :=
    (mem_roots_deformedLaguerrePolyS_one_iff hα n _).mpr ⟨_, rfl⟩
  have hne : (deformedLaguerrePolyS α n 1).roots.toFinset.Nonempty := ⟨_, hx0⟩
  rw [deformedLaguerreSmallestZeroS_def, dite_eq_left hne]
  refine (Finset.min'_eq_iff _ hne _).mpr ⟨hx0, fun y hy ↦ ?_⟩
  obtain ⟨k, rfl⟩ := (mem_roots_deformedLaguerrePolyS_one_iff hα n y).mp hy
  exact (strictMono_genLaguerreZero hα (n + 1)).monotone (Fin.zero_le k)

/-- For `-1 < α`, `v(1)` equals the largest zero of `L_{n+1}^{(α)}`. -/
theorem deformedLaguerreLargestZeroS_one {α : ℝ} (hα : -1 < α) (n : ℕ) :
    deformedLaguerreLargestZeroS α n 1 = genLaguerreZero α (n + 1) ⟨n, Nat.lt_succ_self n⟩ := by
  have hxlast : genLaguerreZero α (n + 1) ⟨n, Nat.lt_succ_self n⟩ ∈
      (deformedLaguerrePolyS α n 1).roots.toFinset :=
    (mem_roots_deformedLaguerrePolyS_one_iff hα n _).mpr ⟨_, rfl⟩
  have hne : (deformedLaguerrePolyS α n 1).roots.toFinset.Nonempty := ⟨_, hxlast⟩
  rw [deformedLaguerreLargestZeroS_def, dite_eq_left hne]
  refine (Finset.max'_eq_iff _ hne _).mpr ⟨hxlast, fun y hy ↦ ?_⟩
  obtain ⟨k, rfl⟩ := (mem_roots_deformedLaguerrePolyS_one_iff hα n y).mp hy
  exact (strictMono_genLaguerreZero hα (n + 1)).monotone (by simp only [Fin.le_def]; omega)

/-- At `s = 0` (`-1 < α`, `5 ≤ n`), `G(0) = laguerreExtremeZeroProduct α n`. -/
theorem deformedLaguerreExtremeProdS_zero {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n) :
    deformedLaguerreExtremeProdS α n 0 = laguerreExtremeZeroProduct α n := by
  rw [deformedLaguerreExtremeProdS_def, deformedLaguerreSmallestZeroS_zero hα hn,
    deformedLaguerreLargestZeroS_zero hα hn, laguerreExtremeZeroProduct_of_pos α (by omega)]

/-- At `s = 1` (`-1 < α`), `G(1) = laguerreExtremeZeroProduct α (n + 1)`. -/
theorem deformedLaguerreExtremeProdS_one {α : ℝ} (hα : -1 < α) (n : ℕ) :
    deformedLaguerreExtremeProdS α n 1 = laguerreExtremeZeroProduct α (n + 1) := by
  rw [deformedLaguerreExtremeProdS_def, deformedLaguerreSmallestZeroS_one hα n,
    deformedLaguerreLargestZeroS_one hα n, laguerreExtremeZeroProduct_of_pos α (Nat.succ_pos n)]
  rfl

/-- At `t = 0` (`-1 < α`, `5 ≤ n`), `g_{n,α}(0) = laguerreExtremeZeroProduct α n`. -/
theorem deformedLaguerreExtremeProd_zero {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 5 ≤ n) :
    deformedLaguerreExtremeProd α n 0 = laguerreExtremeZeroProduct α n := by
  rw [deformedLaguerreExtremeProd_def, zero_pow two_ne_zero,
    deformedLaguerreExtremeProdS_zero hα hn]

/-- At `t = 1` (`-1 < α`), `g_{n,α}(1) = laguerreExtremeZeroProduct α (n + 1)`. -/
theorem deformedLaguerreExtremeProd_one {α : ℝ} (hα : -1 < α) (n : ℕ) :
    deformedLaguerreExtremeProd α n 1 = laguerreExtremeZeroProduct α (n + 1) := by
  rw [deformedLaguerreExtremeProd_def, one_pow, deformedLaguerreExtremeProdS_one hα n]

/-- Shifted lower extreme-zero distance `U(s) = (2n + α + 1) - u(s)`. -/
noncomputable def deformedLaguerreU (α : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  2 * (n : ℝ) + α + 1 - deformedLaguerreSmallestZeroS α n s

/-- Definitional expansion of `deformedLaguerreU`. -/
theorem deformedLaguerreU_def (α : ℝ) (n : ℕ) (s : ℝ) :
    deformedLaguerreU α n s = 2 * (n : ℝ) + α + 1 - deformedLaguerreSmallestZeroS α n s := rfl

/-- Shifted upper extreme-zero distance `V(s) = v(s) - (2n + α + 1)`. -/
noncomputable def deformedLaguerreV (α : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  deformedLaguerreLargestZeroS α n s - (2 * (n : ℝ) + α + 1)

/-- Definitional expansion of `deformedLaguerreV`. -/
theorem deformedLaguerreV_def (α : ℝ) (n : ℕ) (s : ℝ) :
    deformedLaguerreV α n s = deformedLaguerreLargestZeroS α n s - (2 * (n : ℝ) + α + 1) := rfl

/-- Crossing function `Φ(s) = (1 - s) U(s) V(s) - a s - b^2 s^2` governing the sign of `G'(s)`. -/
noncomputable def deformedLaguerrePhi (α : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (1 - s) * deformedLaguerreU α n s * deformedLaguerreV α n s -
    (2 * (n : ℝ) + α + 1) * s - (n : ℝ) * ((n : ℝ) + α) * s ^ 2

/-- Definitional expansion of `deformedLaguerrePhi`. -/
theorem deformedLaguerrePhi_def (α : ℝ) (n : ℕ) (s : ℝ) :
    deformedLaguerrePhi α n s =
      (1 - s) * deformedLaguerreU α n s * deformedLaguerreV α n s -
        (2 * (n : ℝ) + α + 1) * s - (n : ℝ) * ((n : ℝ) + α) * s ^ 2 := rfl

private lemma continuous_deformedLaguerreJacobi_eig (α : ℝ) (n : ℕ)
    (j : Fin (Fintype.card (Fin (n + 1)))) :
    Continuous (fun s : ℝ ↦
      (isHermitian_deformedLaguerreJacobi α n (Real.sqrt s)).eigenvaluesInc j) := by
  have hsub : Continuous (fun s : ℝ ↦
      (⟨deformedLaguerreJacobi α n (Real.sqrt s),
        isHermitian_deformedLaguerreJacobi α n (Real.sqrt s)⟩ :
          {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ // A.IsHermitian})) := by
    refine Continuous.subtype_mk ?_ _
    simp_rw [deformedLaguerreJacobi_def]
    refine (continuous_symTridiag (n + 1)).comp
      (f := fun s : ℝ ↦ (laguerreJacobiDiag α (n + 1),
        deformedLaguerreJacobiOffDiag α n (Real.sqrt s)))
      (continuous_const.prodMk (continuous_pi fun i ↦ ?_))
    simp only [deformedLaguerreJacobiOffDiag_apply]
    split_ifs
    · exact Real.continuous_sqrt.mul continuous_const
    · exact continuous_const
  simpa only [Function.comp_def, IsHermitian.eigenvaluesInc_def] using
    (continuous_apply j.rev).comp (continuous_eigenvalues₀.comp hsub)

/-- For `-1 < α`, `u(s)` is continuous on `[0, 1]`. -/
theorem continuousOn_deformedLaguerreSmallestZeroS {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ContinuousOn (deformedLaguerreSmallestZeroS α n) (Set.Icc 0 1) :=
  (continuous_deformedLaguerreJacobi_eig α n ⟨0, Fintype.card_pos⟩).continuousOn.congr
    fun _ hs ↦ deformedLaguerreSmallestZeroS_eq_eigenvaluesInc hα n hs.1

/-- For `-1 < α`, `v(s)` is continuous on `[0, 1]`. -/
theorem continuousOn_deformedLaguerreLargestZeroS {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ContinuousOn (deformedLaguerreLargestZeroS α n) (Set.Icc 0 1) :=
  (continuous_deformedLaguerreJacobi_eig α n
    (Fin.cast (Fintype.card_fin (n + 1)).symm (Fin.last n))).continuousOn.congr
    fun _ hs ↦ deformedLaguerreLargestZeroS_eq_eigenvaluesInc hα n hs.1

/-- For `-1 < α`, `G(s)` is continuous on `[0, 1]`. -/
theorem continuousOn_deformedLaguerreExtremeProdS {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ContinuousOn (deformedLaguerreExtremeProdS α n) (Set.Icc 0 1) :=
  (continuousOn_deformedLaguerreSmallestZeroS hα n).mul
    (continuousOn_deformedLaguerreLargestZeroS hα n)

/-- For `-1 < α`, `g_{n,α}(t)` is continuous on `[0, 1]`. -/
theorem continuousOn_deformedLaguerreExtremeProd {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ContinuousOn (deformedLaguerreExtremeProd α n) (Set.Icc 0 1) :=
  (continuousOn_deformedLaguerreExtremeProdS hα n).comp (continuous_pow 2).continuousOn
    fun t ht ↦ ⟨sq_nonneg t, by nlinarith [ht.1, ht.2]⟩

/-- For `-1 < α`, `Φ(s)` is continuous on `[0, 1]`. -/
theorem continuousOn_deformedLaguerrePhi {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ContinuousOn (deformedLaguerrePhi α n) (Set.Icc 0 1) :=
  ((((continuousOn_const.sub continuousOn_id).mul
      (continuousOn_const.sub (continuousOn_deformedLaguerreSmallestZeroS hα n))).mul
    ((continuousOn_deformedLaguerreLargestZeroS hα n).sub continuousOn_const)).sub
    (continuousOn_const.mul continuousOn_id)).sub
    (continuousOn_const.mul (continuousOn_id.pow 2))

end Papers.arxiv_2609_08480
