module

public import Papers.arxiv_2609_08480.PolynomialSetup
public import Papers.arxiv_2609_08480.TridiagonalSpectrum

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Laguerre Jacobi Matrix and Pair-Sum Eigenvalue Bound (`arXiv:2609.08480`)

Specializes the symmetric tridiagonal spectral theory of `TridiagonalSpectrum` to the order-`k`
Laguerre Jacobi matrix `laguerreJacobi α k` (`\mathcal J_k`) from K. Castillo,
*Symmetric products of Laguerre zeros* (`arXiv:2609.08480`, CC0 1.0 public domain,
`ProductLaguerre.tex`):
1. Entry definitions and basic matrix symmetries (`laguerreJacobiDiag`, `laguerreJacobiOffDiag`,
   `laguerreJacobi`).
2. Strict positivity of entries and positive definiteness via explicit lower-bidiagonal Cholesky
   factorization (`posDef_laguerreJacobi`), irreducibility, primitivity, and simplicity of
   eigenvalues (`-1 < α`).
3. Identification of `(laguerreJacobi α k).charpoly` with `monicGenLaguerre α k` and of its
   ascending eigenvalues with `genLaguerreZero α k`.
4. The Laguerre zero symmetric pair-sum upper bound:
   `x_{j, k}^{(\alpha)} + x_{k + 1 - j, k}^{(\alpha)} ≤ 2(α + 2k - 1)`.

## Main declarations

* `laguerreJacobiDiag`, `laguerreJacobiDiag_def`, `laguerreJacobiDiag_apply`,
  `laguerreJacobiOffDiag`, `laguerreJacobiOffDiag_def`, `laguerreJacobiOffDiag_apply`,
  `laguerreJacobi`, `laguerreJacobi_def`, `laguerreJacobi_apply_self`, `laguerreJacobi_succ`,
  `laguerreJacobi_pred`, `laguerreJacobi_eq_zero_of_dist_gt_one`, `laguerreJacobi_transpose`,
  `isSymm_laguerreJacobi`, `isHermitian_laguerreJacobi`: Laguerre Jacobi matrix and entry APIs.
* `laguerreJacobiOffDiag_pos`, `laguerreJacobiDiag_pos`, `laguerreJacobiDiag_le`,
  `laguerreJacobi_eigenvaluesInc_add_rev_le`, `posDef_laguerreJacobi`,
  `laguerreJacobi_eigenvaluesInc_pos`, `isIrreducible_laguerreJacobi`,
  `isPrimitive_laguerreJacobi`, `strictMono_eigenvaluesInc_laguerreJacobi`,
  `nodup_roots_charpoly_laguerreJacobi`: spectral positivity, pair-sum bound, primitivity, and
  simplicity.
* `charpoly_laguerreJacobi`, `eigenvaluesInc_laguerreJacobi`, `genLaguerreZero_add_symm_le`:
  characteristic polynomial and ordered-eigenvalue identification with `genLaguerreZero`, and
  the Laguerre zero pair-sum bound.

## Source correspondence

`ProductLaguerre.tex`:

* `\label{eq:Jacobi-entries}`: `laguerreJacobiDiag`, `laguerreJacobiOffDiag`, `laguerreJacobi`,
  `charpoly_laguerreJacobi`.
* `\label{eq:Laguerre-pair-sum}`: `laguerreJacobiDiag_le`,
  `laguerreJacobi_eigenvaluesInc_add_rev_le`, `genLaguerreZero_add_symm_le`.
* Section 2 positive definiteness, irreducibility, primitivity, and simplicity of `J_k`:
  `posDef_laguerreJacobi`, `laguerreJacobi_eigenvaluesInc_pos`, `isIrreducible_laguerreJacobi`,
  `isPrimitive_laguerreJacobi`, `strictMono_eigenvaluesInc_laguerreJacobi`,
  `nodup_roots_charpoly_laguerreJacobi`, `eigenvaluesInc_laguerreJacobi`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_08480

open Matrix Polynomial
open scoped Matrix

/-! ### 1. Laguerre Jacobi Matrix and Entry APIs -/

/-- Diagonal entries `2i + α + 1` of the order-`k` Laguerre Jacobi matrix. -/
noncomputable def laguerreJacobiDiag (α : ℝ) (k : ℕ) : Fin k → ℝ :=
  fun (i : Fin k) ↦ 2 * (i : ℝ) + α + 1

/-- Definitional expansion of `laguerreJacobiDiag`. -/
theorem laguerreJacobiDiag_def (α : ℝ) (k : ℕ) :
    laguerreJacobiDiag α k = fun (i : Fin k) ↦ 2 * (i : ℝ) + α + 1 := rfl

@[simp, grind =] theorem laguerreJacobiDiag_apply (α : ℝ) {k : ℕ} (i : Fin k) :
    laguerreJacobiDiag α k i = 2 * (i : ℝ) + α + 1 := rfl

/-- Off-diagonal entries `√((i + 1)(i + 1 + α))` of the order-`k` Laguerre Jacobi matrix. -/
noncomputable def laguerreJacobiOffDiag (α : ℝ) (k : ℕ) : Fin (k - 1) → ℝ :=
  fun (i : Fin (k - 1)) ↦ Real.sqrt (((i : ℝ) + 1) * ((i : ℝ) + 1 + α))

/-- Definitional expansion of `laguerreJacobiOffDiag`. -/
theorem laguerreJacobiOffDiag_def (α : ℝ) (k : ℕ) :
    laguerreJacobiOffDiag α k =
      fun (i : Fin (k - 1)) ↦ Real.sqrt (((i : ℝ) + 1) * ((i : ℝ) + 1 + α)) := rfl

@[simp, grind =] theorem laguerreJacobiOffDiag_apply (α : ℝ) (k : ℕ) (i : Fin (k - 1)) :
    laguerreJacobiOffDiag α k i = Real.sqrt (((i : ℝ) + 1) * ((i : ℝ) + 1 + α)) := rfl

/-- The order-`k` symmetric tridiagonal Laguerre Jacobi matrix `\mathcal J_k` for parameter `α`. -/
noncomputable def laguerreJacobi (α : ℝ) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  symTridiag k (laguerreJacobiDiag α k) (laguerreJacobiOffDiag α k)

/-- Definitional expansion of `laguerreJacobi`. -/
theorem laguerreJacobi_def (α : ℝ) (k : ℕ) :
    laguerreJacobi α k = symTridiag k (laguerreJacobiDiag α k) (laguerreJacobiOffDiag α k) := rfl

@[simp, grind =] theorem laguerreJacobi_apply_self (α : ℝ) {k : ℕ} (i : Fin k) :
    laguerreJacobi α k i i = laguerreJacobiDiag α k i :=
  symTridiag_apply_self (laguerreJacobiDiag α k) (laguerreJacobiOffDiag α k) i

@[simp, grind =] theorem laguerreJacobi_succ (α : ℝ) (k : ℕ) (i : Fin (k - 1)) :
    laguerreJacobi α k ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = laguerreJacobiOffDiag α k i :=
  symTridiag_succ (laguerreJacobiDiag α k) (laguerreJacobiOffDiag α k) i

@[simp, grind =] theorem laguerreJacobi_pred (α : ℝ) (k : ℕ) (i : Fin (k - 1)) :
    laguerreJacobi α k ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ = laguerreJacobiOffDiag α k i :=
  symTridiag_pred (laguerreJacobiDiag α k) (laguerreJacobiOffDiag α k) i

/-- Entries of `laguerreJacobi` outside the tridiagonal band vanish. -/
theorem laguerreJacobi_eq_zero_of_dist_gt_one (α : ℝ) {k : ℕ} {i j : Fin k}
    (hij : i ≠ j) (h1 : i.1 + 1 ≠ j.1) (h2 : j.1 + 1 ≠ i.1) :
    laguerreJacobi α k i j = 0 :=
  symTridiag_eq_zero_of_dist_gt_one (laguerreJacobiDiag α k) (laguerreJacobiOffDiag α k)
    hij h1 h2

@[simp, grind =] theorem laguerreJacobi_transpose (α : ℝ) (k : ℕ) :
    (laguerreJacobi α k)ᵀ = laguerreJacobi α k :=
  symTridiag_transpose (laguerreJacobiDiag α k) (laguerreJacobiOffDiag α k)

/-- Every `laguerreJacobi α k` is symmetric. -/
theorem isSymm_laguerreJacobi (α : ℝ) (k : ℕ) : (laguerreJacobi α k).IsSymm :=
  isSymm_symTridiag k (laguerreJacobiDiag α k) (laguerreJacobiOffDiag α k)

/-- Every `laguerreJacobi α k` is Hermitian over `ℝ`. -/
theorem isHermitian_laguerreJacobi (α : ℝ) (k : ℕ) : (laguerreJacobi α k).IsHermitian :=
  isHermitian_symTridiag k (laguerreJacobiDiag α k) (laguerreJacobiOffDiag α k)

/-! ### 2. Positivity, Pair-Sum Bound, Primitivity, and Simplicity -/

/-- For `α > -1`, every off-diagonal entry of `laguerreJacobi α k` is strictly positive. -/
theorem laguerreJacobiOffDiag_pos {α : ℝ} (hα : -1 < α) {k : ℕ} (i : Fin (k - 1)) :
    0 < laguerreJacobiOffDiag α k i := by
  rw [laguerreJacobiOffDiag_apply]
  refine Real.sqrt_pos.mpr (mul_pos ?_ ?_)
  · linarith [Nat.cast_nonneg (α := ℝ) i.1]
  · linarith [Nat.cast_nonneg (α := ℝ) i.1]

/-- For `α > -1`, every diagonal entry of `laguerreJacobi α k` is strictly positive. -/
theorem laguerreJacobiDiag_pos {α : ℝ} (hα : -1 < α) {k : ℕ} (i : Fin k) :
    0 < laguerreJacobiDiag α k i := by
  rw [laguerreJacobiDiag_apply]
  linarith [Nat.cast_nonneg (α := ℝ) i.1]

/-- For `k > 0`, every diagonal entry of `laguerreJacobi α k` is at most `α + 2 * k - 1`. -/
theorem laguerreJacobiDiag_le {k : ℕ} (hk : 0 < k) (α : ℝ) (i : Fin k) :
    laguerreJacobiDiag α k i ≤ α + 2 * (k : ℝ) - 1 := by
  have hi : (i : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt i.2
  rw [Nat.cast_sub hk, Nat.cast_one] at hi
  rw [laguerreJacobiDiag_apply]
  linarith

/-- Pair-sum upper bound for the Laguerre Jacobi matrix (`k ≥ 1`):
`λ_j(J_k) + λ_{k+1-j}(J_k) ≤ 2 * (α + 2 * k - 1)`. -/
theorem laguerreJacobi_eigenvaluesInc_add_rev_le {k : ℕ} [NeZero k] (α : ℝ)
    (j : Fin (Fintype.card (Fin k))) :
    (isHermitian_laguerreJacobi α k).eigenvaluesInc j +
      (isHermitian_laguerreJacobi α k).eigenvaluesInc j.rev ≤
      2 * (α + 2 * (k : ℝ) - 1) := by
  have hle := symTridiag_eigenvaluesInc_add_rev_le (laguerreJacobiDiag α k)
    (laguerreJacobiOffDiag α k) j
  have hsup : Finset.univ.sup' Finset.univ_nonempty (laguerreJacobiDiag α k) ≤
      α + 2 * (k : ℝ) - 1 :=
    Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ laguerreJacobiDiag_le (NeZero.pos k) α i
  have hcongr : (isHermitian_laguerreJacobi α k).eigenvaluesInc =
      (isHermitian_symTridiag k
        (laguerreJacobiDiag α k) (laguerreJacobiOffDiag α k)).eigenvaluesInc :=
    IsHermitian.eigenvaluesInc_congr (laguerreJacobi_def α k) _ _
  rw [hcongr]
  linarith

/-- For `α > -1`, the Laguerre Jacobi matrix `laguerreJacobi α k` is positive definite
(via its explicit lower-bidiagonal Cholesky factorization). -/
theorem posDef_laguerreJacobi {k : ℕ} {α : ℝ} (hα : -1 < α) :
    (laguerreJacobi α k).PosDef := by
  let L : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦
    if i = j then Real.sqrt ((i : ℝ) + 1 + α)
    else if j.1 + 1 = i.1 then Real.sqrt ((j : ℝ) + 1)
    else 0
  have hL_lower : L.IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    have hne : i ≠ j := Fin.ne_of_lt hij'
    have h2 : j.1 + 1 ≠ i.1 := by have : i.1 < j.1 := hij'; omega
    simp [L, hne, h2]
  have hL_diag : ∀ i : Fin k, 0 < L i i := fun i ↦ by
    simp only [L, Matrix.of_apply, ↓reduceIte]
    exact Real.sqrt_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) i.1])
  have hL_det : L.det ≠ 0 := by
    rw [det_of_isLowerTriangular L hL_lower]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hL_diag i).ne'
  have hLT_unit : IsUnit Lᵀ := (Matrix.isUnit_iff_isUnit_det Lᵀ).mpr (by
    rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hL_det)
  have hfac : laguerreJacobi α k = L * Lᵀ := by
    have hL_apply : ∀ u v : Fin k, L u v =
        if u = v then Real.sqrt ((u : ℝ) + 1 + α)
        else if v.1 + 1 = u.1 then Real.sqrt ((v : ℝ) + 1)
        else 0 := fun _ _ ↦ rfl
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [transpose_apply, hL_apply]
    by_cases hij : i = j
    · subst hij
      rw [laguerreJacobi_apply_self, laguerreJacobiDiag_apply]
      by_cases hi0 : i.1 = 0
      · rw [Finset.sum_eq_single i]
        · have h0 : (i : ℝ) = 0 := by simp [hi0]
          simp only [↓reduceIte, h0, zero_add]
          rw [Real.mul_self_sqrt (by linarith)]
          ring
        · intro m _ hm
          have hm1 : m.1 + 1 ≠ i.1 := by omega
          simp [Ne.symm hm, hm1]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · let p : Fin k := ⟨i.1 - 1, by omega⟩
        have hpi : p ≠ i := fun h ↦ by have := congrArg Fin.val h; simp [p] at this; omega
        have hp1 : p.1 + 1 = i.1 := by simp [p]; omega
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨hpi, Finset.mem_univ p⟩)]
        have hrest : ∑ m ∈ (Finset.univ.erase i).erase p,
            (if i = m then Real.sqrt ((i : ℝ) + 1 + α)
              else if m.1 + 1 = i.1 then Real.sqrt ((m : ℝ) + 1) else 0) *
            (if i = m then Real.sqrt ((i : ℝ) + 1 + α)
              else if m.1 + 1 = i.1 then Real.sqrt ((m : ℝ) + 1) else 0) = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hmp : m ≠ p := (Finset.mem_erase.mp hm).1
          have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          have hm1 : m.1 + 1 ≠ i.1 := fun h ↦ hmp (Fin.ext (by simp [p]; omega))
          simp [Ne.symm hmi, hm1]
        have hp_val : (p : ℝ) + 1 = (i : ℝ) := by
          have hpnat : p.1 + 1 = i.1 := hp1
          exact_mod_cast hpnat
        rw [hrest, add_zero]
        simp only [↓reduceIte, Ne.symm hpi, hp1, hp_val]
        rw [Real.mul_self_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) i.1]),
          Real.mul_self_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) i.1])]
        ring
    · by_cases h1 : i.1 + 1 = j.1
      · have hi : (⟨i.1, by omega⟩ : Fin k) = i := rfl
        have hj : (⟨i.1 + 1, by omega⟩ : Fin k) = j := Fin.ext h1
        have hs := laguerreJacobi_succ α k ⟨i.1, by omega⟩
        rw [hi, hj] at hs
        rw [hs, laguerreJacobiOffDiag_apply, Finset.sum_eq_single i]
        · simp only [↓reduceIte, Ne.symm hij, h1,
            ← Real.sqrt_mul (by linarith [Nat.cast_nonneg (α := ℝ) i.1] : 0 ≤ (i : ℝ) + 1 + α)]
          congr 1; ring
        · intro m _ hm
          by_cases hm1 : m.1 + 1 = i.1
          · have hmj1 : m.1 + 1 ≠ j.1 := by omega
            have hmj : j ≠ m := fun h ↦ by simp [← h] at hm1; omega
            simp [hmj, hmj1]
          · simp [Ne.symm hm, hm1]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · by_cases h2 : j.1 + 1 = i.1
        · have hi : (⟨j.1 + 1, by omega⟩ : Fin k) = i := Fin.ext h2
          have hj : (⟨j.1, by omega⟩ : Fin k) = j := rfl
          have hp := laguerreJacobi_pred α k ⟨j.1, by omega⟩
          rw [hi, hj] at hp
          rw [hp, laguerreJacobiOffDiag_apply, Finset.sum_eq_single j]
          · simp only [↓reduceIte, hij, h2, mul_comm (Real.sqrt ((j : ℝ) + 1)),
              ← Real.sqrt_mul (by linarith [Nat.cast_nonneg (α := ℝ) j.1] : 0 ≤ (j : ℝ) + 1 + α)]
            congr 1; ring
          · intro m _ hm
            by_cases hm1 : m.1 + 1 = j.1
            · have hmi1 : m.1 + 1 ≠ i.1 := by omega
              have hmi : i ≠ m := fun h ↦ by simp [← h] at hm1; omega
              simp [hmi, hmi1]
            · simp [Ne.symm hm, hm1]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · rw [laguerreJacobi_eq_zero_of_dist_gt_one α hij h1 h2]
          symm
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          by_cases hmi : i = m
          · subst hmi; simp [Ne.symm hij, h1]
          · by_cases hm1 : m.1 + 1 = i.1
            · have hmj : j ≠ m := fun h ↦ by subst h; exact h2 hm1
              have hmj1 : m.1 + 1 ≠ j.1 := fun h ↦ hij (Fin.ext (by omega))
              simp [hmj, hmj1]
            · simp [hmi, hm1]
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_laguerreJacobi α k, fun x hx ↦ ?_⟩
  rw [hfac, star_trivial, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hLTx : Lᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx (by
    have hinv := congrArg (Lᵀ⁻¹ *ᵥ ·) h0
    rwa [mulVec_mulVec, nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hLT_unit),
      one_mulVec, mulVec_zero] at hinv)
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hLTx
  exact lt_of_lt_of_le (mul_self_pos.mpr hr)
    (Finset.single_le_sum (fun m _ ↦ mul_self_nonneg ((Lᵀ *ᵥ x) m)) (Finset.mem_univ r))

/-- For `α > -1`, every eigenvalue of `laguerreJacobi α k` is strictly positive. -/
theorem laguerreJacobi_eigenvaluesInc_pos {k : ℕ} {α : ℝ} (hα : -1 < α)
    (j : Fin (Fintype.card (Fin k))) :
    0 < (isHermitian_laguerreJacobi α k).eigenvaluesInc j := by
  have hJ := isHermitian_laguerreJacobi α k
  rw [IsHermitian.eigenvaluesInc_def, ← hJ.eigenvalues_apply_equivOfCardEq]
  exact (hJ.posDef_iff_eigenvalues_pos.mp (posDef_laguerreJacobi hα)) _

/-- For `α > -1` and `k ≥ 2`, `laguerreJacobi α k` is irreducible. -/
theorem isIrreducible_laguerreJacobi {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : -1 < α) :
    (laguerreJacobi α k).IsIrreducible := by
  rw [laguerreJacobi_def]
  exact isIrreducible_symTridiag hk (laguerreJacobiDiag α k) (laguerreJacobiOffDiag α k)
    (fun i ↦ (laguerreJacobiDiag_pos hα i).le) (fun i ↦ laguerreJacobiOffDiag_pos hα i)

/-- For `α > -1` and `k ≥ 1`, `laguerreJacobi α k` is primitive. -/
theorem isPrimitive_laguerreJacobi {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : -1 < α) :
    (laguerreJacobi α k).IsPrimitive := by
  rw [laguerreJacobi_def]
  exact isPrimitive_symTridiag (laguerreJacobiDiag α k) (laguerreJacobiOffDiag α k)
    (fun i ↦ (laguerreJacobiDiag_pos hα i).le) (fun i ↦ laguerreJacobiOffDiag_pos hα i)
    ⟨⟨0, hk⟩, laguerreJacobiDiag_pos hα ⟨0, hk⟩⟩

/-- For `α > -1`, the ascending eigenvalues of `laguerreJacobi α k` are strictly increasing. -/
theorem strictMono_eigenvaluesInc_laguerreJacobi {k : ℕ} {α : ℝ} (hα : -1 < α) :
    StrictMono (isHermitian_laguerreJacobi α k).eigenvaluesInc := by
  have hcongr : (isHermitian_laguerreJacobi α k).eigenvaluesInc =
      (isHermitian_symTridiag k
        (laguerreJacobiDiag α k) (laguerreJacobiOffDiag α k)).eigenvaluesInc :=
    IsHermitian.eigenvaluesInc_congr (laguerreJacobi_def α k) _ _
  rw [hcongr]
  exact strictMono_eigenvaluesInc_symTridiag (fun i ↦ (laguerreJacobiOffDiag_pos hα i).ne')

/-- For `α > -1`, the characteristic polynomial of `laguerreJacobi α k` has no repeated roots. -/
theorem nodup_roots_charpoly_laguerreJacobi {k : ℕ} {α : ℝ} (hα : -1 < α) :
    (laguerreJacobi α k).charpoly.roots.Nodup := by
  rw [laguerreJacobi_def]
  exact nodup_roots_charpoly_symTridiag (fun i ↦ (laguerreJacobiOffDiag_pos hα i).ne')

/-! ### 3. Characteristic Polynomial and Laguerre Zero Pair-Sum Bound -/

private lemma laguerreJacobiOffDiag_sq {α : ℝ} (hα : -1 < α) (k : ℕ) (i : Fin (k - 1)) :
    laguerreJacobiOffDiag α k i ^ 2 = ((i : ℝ) + 1) * ((i : ℝ) + 1 + α) := by
  rw [laguerreJacobiOffDiag_apply, Real.sq_sqrt]
  exact mul_nonneg (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i.1])

private lemma symTridiag_laguerre_sub1 (α : ℝ) (m : ℕ) :
    symTridiag (m + 1) (fun i ↦ laguerreJacobiDiag α (m + 2) i.castSucc)
      (fun i : Fin ((m + 1) - 1) ↦ laguerreJacobiOffDiag α (m + 2) i.castSucc) =
      laguerreJacobi α (m + 1) := by
  rw [laguerreJacobi_def]; congr 1

private lemma symTridiag_laguerre_sub2 (α : ℝ) (m : ℕ) :
    symTridiag m (fun i ↦ laguerreJacobiDiag α (m + 2) i.castSucc.castSucc)
      (fun i : Fin (m - 1) ↦ laguerreJacobiOffDiag α (m + 2) ⟨i.1, by omega⟩) =
      laguerreJacobi α m := by
  rw [laguerreJacobi_def]; congr 1

/-- For `-1 < α`, the characteristic polynomial of `laguerreJacobi α k` is
`monicGenLaguerre α k`. -/
theorem charpoly_laguerreJacobi {α : ℝ} (hα : -1 < α) (k : ℕ) :
    (laguerreJacobi α k).charpoly = monicGenLaguerre α k := by
  induction k using Nat.twoStepInduction with
  | zero => rw [laguerreJacobi_def, charpoly_symTridiag_zero, monicGenLaguerre_zero]
  | one =>
    rw [laguerreJacobi_def, charpoly_symTridiag_one, laguerreJacobiDiag_apply,
      monicGenLaguerre_one]; simp
  | more m ih0 ih1 =>
    rw [laguerreJacobi_def, charpoly_symTridiag_succ_succ,
      symTridiag_laguerre_sub1, symTridiag_laguerre_sub2, ih1, ih0,
      laguerreJacobiDiag_apply, Fin.val_last,
      laguerreJacobiOffDiag_sq hα (m + 2) (Fin.last m), Fin.val_last,
      monicGenLaguerre_recurrence α (k := m + 1) (by omega)]
    push_cast; ring_nf

/-- For `-1 < α`, the ascending eigenvalues of `laguerreJacobi α k` coincide with
`genLaguerreZero α k`. -/
theorem eigenvaluesInc_laguerreJacobi {α : ℝ} (hα : -1 < α) (k : ℕ)
    (i : Fin (Fintype.card (Fin k))) :
    (isHermitian_laguerreJacobi α k).eigenvaluesInc i =
      genLaguerreZero α k (Fin.cast (Fintype.card_fin k) i) := by
  have hJ := isHermitian_laguerreJacobi α k
  let f : Fin k → ℝ := fun j ↦ hJ.eigenvaluesInc (Fin.cast (Fintype.card_fin k).symm j)
  have hmem : ∀ j : Fin k, f j ∈ (genLaguerre ℝ α k).roots.toFinset := fun j ↦ by
    rw [Multiset.mem_toFinset, ← roots_monicGenLaguerre, ← charpoly_laguerreJacobi hα k,
      hJ.roots_charpoly_eq_eigenvalues₀]
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
      Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
    exact ⟨(Fin.cast (Fintype.card_fin k).symm j).rev,
      by simp [f, IsHermitian.eigenvaluesInc_def]⟩
  have hf_mono : StrictMono f := fun a b hab ↦
    strictMono_eigenvaluesInc_laguerreJacobi hα (Fin.mk_lt_mk.mpr hab)
  have hcard := card_roots_toFinset_genLaguerre hα k
  have huniq := Finset.orderEmbOfFin_unique hcard hmem hf_mono
  simpa [f, genLaguerreZero_def, hcard] using congrFun huniq (Fin.cast (Fintype.card_fin k) i)

/-- **Laguerre zero pair-sum bound**: for `-1 < α`, `1 ≤ k`,
and `1 ≤ j ≤ k`, `x_{j, k}^{(\alpha)} + x_{k + 1 - j, k}^{(\alpha)} ≤ 2(α + 2k - 1)`. -/
theorem genLaguerreZero_add_symm_le {α : ℝ} (hα : -1 < α) {k j : ℕ}
    (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hj2 : j ≤ k) :
    genLaguerreZero α k ⟨j - 1, by omega⟩ + genLaguerreZero α k ⟨k - j, by omega⟩ ≤
      2 * (α + 2 * (k : ℝ) - 1) := by
  have : NeZero k := ⟨by omega⟩
  let idx : Fin (Fintype.card (Fin k)) := ⟨j - 1, by simp only [Fintype.card_fin]; omega⟩
  have hbound := laguerreJacobi_eigenvaluesInc_add_rev_le α idx
  rw [eigenvaluesInc_laguerreJacobi hα k idx, eigenvaluesInc_laguerreJacobi hα k idx.rev] at hbound
  have hidx1 : Fin.cast (Fintype.card_fin k) idx = ⟨j - 1, by omega⟩ := by ext; simp [idx]
  have hidx2 : Fin.cast (Fintype.card_fin k) idx.rev = ⟨k - j, by omega⟩ := by
    ext; simp [idx, Fin.rev]; omega
  rwa [hidx1, hidx2] at hbound

end Papers.arxiv_2609_08480
