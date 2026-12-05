module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph D. Lakey, "Towards direct
   $L^2$-bounds for maximal partial sums of Walsh--Fourier series: The case of dyadic partial
   sums", arXiv:2602.17627, https://arxiv.org/abs/2602.17627. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17627.WalshSystem
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Level Matrix $M_N$, Collatz–Wielandt Bounds, and Eigenvector Recurrences

This module formalizes the symmetric $(N + 1) \times (N + 1)$ level matrix $M_N$ associated with
the standard truncated Walsh–Hadamard matrix $W_N^{\mathrm{opt}}$, Collatz–Wielandt Euclidean
operator norm bounds for symmetric entrywise nonnegative matrices, the universal strict upper
bound $\|M_N\| < 1 + \sqrt{2}/2$ and asymptotic convergence $\|M_N\| \to 1 + \sqrt{2}/2$, exact
and certified bounds for $N \in \{1, 4, 7, 8\}$, and the left-half action and polynomial
recurrences for eigenvectors of $M_N$.

## Main declarations

* `Papers.arxiv_2602_17627.levelWeight`, `Papers.arxiv_2602_17627.levelUpperTri`,
  `Papers.arxiv_2602_17627.levelMatrix`, `Papers.arxiv_2602_17627.isSymm_levelMatrix`,
  `Papers.arxiv_2602_17627.levelMatrix_nonneg`,
  `Papers.arxiv_2602_17627.levelMatrix_mulVec_apply`,
  `Papers.arxiv_2602_17627.levelVectorL1Norm`,
  `Papers.arxiv_2602_17627.levelVectorL1Norm_eq_of_eigenvector`: level matrix $M_N$, row-sum
  eigenvalue identity, and $\ell^1$-norm correspondence.
* `Papers.arxiv_2602_17627.opNorm_le_of_mulVec_le_of_isSymm_nonneg`,
  `Papers.arxiv_2602_17627.opNorm_lt_of_mulVec_lt_of_isSymm_nonneg`,
  `Papers.arxiv_2602_17627.le_opNorm_of_le_mulVec`: Collatz–Wielandt operator norm bounds.
* `Papers.arxiv_2602_17627.levelTestVec`, `Papers.arxiv_2602_17627.opNorm_levelMatrix_lt`,
  `Papers.arxiv_2602_17627.opNorm_levelMatrix_ge_sub`,
  `Papers.arxiv_2602_17627.tendsto_opNorm_levelMatrix`: universal strict bound
  $\|M_N\| < 1 + \sqrt{2}/2$ and convergence as $N \to \infty$.
* `Papers.arxiv_2602_17627.opNorm_levelMatrix_one`,
  `Papers.arxiv_2602_17627.opNorm_levelMatrix_four_gt`,
  `Papers.arxiv_2602_17627.opNorm_levelMatrix_four_lt`,
  `Papers.arxiv_2602_17627.opNorm_levelMatrix_seven_gt`,
  `Papers.arxiv_2602_17627.opNorm_levelMatrix_seven_lt`,
  `Papers.arxiv_2602_17627.opNorm_levelMatrix_eight_gt`,
  `Papers.arxiv_2602_17627.opNorm_levelMatrix_eight_lt`: exact and certified norms.
* `Papers.arxiv_2602_17627.levelMatrix_left_half_apply`,
  `Papers.arxiv_2602_17627.eigenvector_recurrence_mu`,
  `Papers.arxiv_2602_17627.levelPolyCoeffC`, `Papers.arxiv_2602_17627.levelPolyCoeffD`,
  `Papers.arxiv_2602_17627.eigenvector_poly_expansion`: left-half approximate eigenvector
  identity and polynomial expansion in $\mu = (\sqrt{2}\lambda)^{-1}$.

## Source correspondence

* `\label{eq:level_matrix}`: `levelWeight`, `levelUpperTri`, `levelMatrix`, `isSymm_levelMatrix`,
  `levelMatrix_nonneg`.
* `\label{eq:m-eigenvector}`: `levelExponent`, `levelMatrix_mulVec_apply`.
* `\label{eq:level_correspondence}`: `levelVectorL1Norm`, `levelVectorL1Norm_eq_of_eigenvector`.
* `\label{fig:optnorms}`: `levelTestVec`, `opNorm_levelMatrix_lt`, `opNorm_levelMatrix_ge_sub`,
  `tendsto_opNorm_levelMatrix`, `opNorm_levelMatrix_one`, `opNorm_levelMatrix_four_gt`,
  `opNorm_levelMatrix_four_lt`, `opNorm_levelMatrix_seven_gt`, `opNorm_levelMatrix_seven_lt`,
  `opNorm_levelMatrix_eight_gt`, `opNorm_levelMatrix_eight_lt`.
* `\label{eq:m-eigen-left}`: `levelMatrix_left_half_apply`.
* `\label{eq:m-eigenvector2}`: `eigenvector_recurrence_mu`.
* `\label{eq:m-eigenvector-coefficient-expansion}` and
  `\label{eq:m-eigenvector-coefficient-expansion-recursion}`: `levelPolyCoeffC`,
  `levelPolyCoeffD`, `eigenvector_poly_expansion`.

## Formalization Notes

None.
-/

public section

open Filter Topology WithLp
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2602_17627

/-! ### Section 4.1: Level Matrix $M_N$ and Row-Sum Formula -/

/-- Diagonal weights `1, 1, 2, 4, …, 2^{N-1}` of `D_N` in the level matrix factorization. -/
def levelWeight (i : ℕ) : ℕ :=
  if i = 0 then 1 else 2 ^ (i - 1)

/-- Unfolding lemma for `levelWeight`. -/
theorem levelWeight_def (i : ℕ) :
    levelWeight i = if i = 0 then 1 else 2 ^ (i - 1) := by
  rw [levelWeight]

/-- Value of `levelWeight` at `0`. -/
@[simp, grind =]
theorem levelWeight_zero : levelWeight 0 = 1 := by
  rw [levelWeight_def]; simp

/-- Value of `levelWeight` at `k + 1`. -/
@[simp, grind =]
theorem levelWeight_succ (k : ℕ) : levelWeight (k + 1) = 2 ^ k := by
  rw [levelWeight_def]; simp

/-- Every diagonal weight `levelWeight i` is strictly positive. -/
theorem levelWeight_pos (i : ℕ) : 0 < levelWeight i := by
  rw [levelWeight_def]; split_ifs <;> positivity

/-- Anti-diagonal indicator matrix `C_N(i, j) = 1` if `i + j ≤ N` and `0` otherwise. -/
noncomputable def levelUpperTri (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦ if i.val + j.val ≤ N then 1 else 0

/-- Unfolding lemma for `levelUpperTri`. -/
theorem levelUpperTri_def (N : ℕ) :
    levelUpperTri N = Matrix.of fun i j ↦ if i.val + j.val ≤ N then 1 else 0 := by
  rw [levelUpperTri]

/-- Entrywise evaluation of `levelUpperTri`. -/
@[simp, grind =]
theorem levelUpperTri_apply (N : ℕ) (i j : Fin (N + 1)) :
    levelUpperTri N i j = if i.val + j.val ≤ N then 1 else 0 := by
  rw [levelUpperTri, Matrix.of_apply]

/-- The symmetric `(N + 1) × (N + 1)` level matrix `M_N = 2^{-N/2} D_N^{1/2} C_N D_N^{1/2}`. -/
noncomputable def levelMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.val + j.val ≤ N then
      ((2 : ℝ) ^ N)⁻¹.sqrt * ((levelWeight i.val * levelWeight j.val : ℕ) : ℝ).sqrt
    else 0

/-- Unfolding lemma for `levelMatrix`. -/
theorem levelMatrix_def (N : ℕ) :
    levelMatrix N = Matrix.of fun i j ↦
      if i.val + j.val ≤ N then
        ((2 : ℝ) ^ N)⁻¹.sqrt * ((levelWeight i.val * levelWeight j.val : ℕ) : ℝ).sqrt
      else 0 := by
  rw [levelMatrix]

/-- Entrywise evaluation of `levelMatrix`. -/
@[simp, grind =]
theorem levelMatrix_apply (N : ℕ) (i j : Fin (N + 1)) :
    levelMatrix N i j =
      if i.val + j.val ≤ N then
        ((2 : ℝ) ^ N)⁻¹.sqrt * ((levelWeight i.val * levelWeight j.val : ℕ) : ℝ).sqrt
      else 0 := by
  rw [levelMatrix, Matrix.of_apply]

/-- The level matrix `levelMatrix N` is symmetric (`M_Nᵀ = M_N`). -/
theorem isSymm_levelMatrix (N : ℕ) : (levelMatrix N).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, levelMatrix_apply, Nat.add_comm i.val j.val,
    Nat.mul_comm (levelWeight i.val) (levelWeight j.val)]

/-- Every entry of `levelMatrix N` is nonnegative. -/
theorem levelMatrix_nonneg (N : ℕ) (i j : Fin (N + 1)) : 0 ≤ levelMatrix N i j := by
  rw [levelMatrix_apply]; split_ifs <;> positivity

/-- Level exponent `q(k)` in the row-sum formula for `M_N`: `-N/2` at `k = 0` and
`(k - 1 - N)/2` for `k ≥ 1`. -/
noncomputable def levelExponent (N k : ℕ) : ℝ :=
  if k = 0 then -(N : ℝ) / 2 else ((k : ℝ) - 1 - N) / 2

/-- Unfolding lemma for `levelExponent`. -/
theorem levelExponent_def (N k : ℕ) :
    levelExponent N k = if k = 0 then -(N : ℝ) / 2 else ((k : ℝ) - 1 - N) / 2 := by
  rw [levelExponent]

/-- Value of `levelExponent` at `0`. -/
@[simp, grind =]
theorem levelExponent_zero (N : ℕ) : levelExponent N 0 = -(N : ℝ) / 2 := by
  rw [levelExponent_def]; simp

/-- Value of `levelExponent` for `1 ≤ k`. -/
theorem levelExponent_of_pos (N k : ℕ) (hk : 1 ≤ k) :
    levelExponent N k = ((k : ℝ) - 1 - N) / 2 := by
  rw [levelExponent_def, ite_eq_right_iff]; intro h; omega

private theorem inv_two_pow_sqrt_eq_rpow (N : ℕ) :
    ((2 : ℝ) ^ N)⁻¹.sqrt = (2 : ℝ) ^ (-(N : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity),
    ← Real.rpow_mul (by positivity)]
  ring_nf

private theorem sqrt_levelWeight_of_pos {m : ℕ} (hm : 1 ≤ m) :
    ((levelWeight m : ℕ) : ℝ).sqrt = (2 : ℝ) ^ (((m : ℝ) - 1) / 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [levelWeight_succ, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  push_cast; ring_nf

private theorem two_rpow_levelExponent_mul_sqrt_weight (N k : ℕ) :
    ((2 : ℝ) ^ N)⁻¹.sqrt * ((levelWeight k : ℕ) : ℝ).sqrt = (2 : ℝ) ^ levelExponent N k := by
  rw [inv_two_pow_sqrt_eq_rpow]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [sqrt_levelWeight_of_pos hk, levelExponent_of_pos N k hk, ← Real.rpow_add zero_lt_two]
    congr 1; ring

private theorem fin_ofNat_eq_mk {N j : ℕ} (hj : j ≤ N) :
    Fin.ofNat (N + 1) j = ⟨j, Nat.lt_succ_of_le hj⟩ :=
  Fin.ext (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj))

/-- Explicit row-sum formula for `M_N *ᵥ c`. -/
theorem levelMatrix_mulVec_apply (N : ℕ) (c : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    (levelMatrix N *ᵥ c) k =
      (2 : ℝ) ^ levelExponent N k.val *
        (c 0 + ∑ j ∈ Finset.Icc 1 (N - k.val),
          (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) j)) := by
  have huniv : ∑ i : Fin (N + 1), levelMatrix N k i * c i =
      ∑ j ∈ Finset.range (N + 1),
        levelMatrix N k (Fin.ofNat (N + 1) j) * c (Fin.ofNat (N + 1) j) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : Fin.ofNat (N + 1) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [hi]
  rw [Matrix.mulVec, dotProduct, huniv, Finset.sum_range_succ']
  have hzero : levelMatrix N k (Fin.ofNat (N + 1) 0) * c (Fin.ofNat (N + 1) 0) =
      (2 : ℝ) ^ levelExponent N k.val * c 0 := by
    have h0 : Fin.ofNat (N + 1) 0 = 0 := rfl
    have hk0 : k.val + (0 : Fin (N + 1)).val ≤ N := by simp only [Fin.val_zero, add_zero]; omega
    rw [h0, levelMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk0)),
      Fin.val_zero, levelWeight_zero, mul_one, two_rpow_levelExponent_mul_sqrt_weight]
  rw [add_comm, hzero, mul_add]
  congr 1
  have hsplit : ∑ i ∈ Finset.range N,
      levelMatrix N k (Fin.ofNat (N + 1) (i + 1)) * c (Fin.ofNat (N + 1) (i + 1)) =
      ∑ j ∈ Finset.Icc 1 (N - k.val),
        (2 : ℝ) ^ levelExponent N k.val *
          ((2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) j)) := by
    have hicc : ∑ j ∈ Finset.Icc 1 (N - k.val),
        (2 : ℝ) ^ levelExponent N k.val *
          ((2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) j)) =
        ∑ i ∈ Finset.range (N - k.val),
          (2 : ℝ) ^ levelExponent N k.val *
            ((2 : ℝ) ^ ((((i + 1 : ℕ) : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) (i + 1))) := by
      have h1 : Finset.Icc 1 (N - k.val) = Finset.Ico 1 (N - k.val + 1) := rfl
      rw [h1, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.add_comm 1 i]
    rw [hicc]
    have hle : N - k.val ≤ N := Nat.sub_le N k.val
    rw [← Finset.sum_subset (Finset.range_mono hle)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hiN : i + 1 ≤ N := by omega
      have hik : k.val + (i + 1) ≤ N := by omega
      have hval : (Fin.ofNat (N + 1) (i + 1)).val = i + 1 :=
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le hiN)
      rw [levelMatrix_apply, hval, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hik)),
        Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc,
        two_rpow_levelExponent_mul_sqrt_weight,
        sqrt_levelWeight_of_pos (by omega : 1 ≤ i + 1), mul_assoc]
    · intro i hi hni
      rw [Finset.mem_range] at hi hni
      have hiN : i + 1 ≤ N := by omega
      have hik : ¬ (k.val + (i + 1) ≤ N) := by omega
      have hval : (Fin.ofNat (N + 1) (i + 1)).val = i + 1 :=
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le hiN)
      rw [levelMatrix_apply, hval,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hik h)), zero_mul]
  rw [← Finset.mul_sum] at hsplit
  exact hsplit

/-- Weighted `ℓ¹`-norm functional `c 0 + ∑_{j=1}^N 2^{(j-1)/2} c j` of a level vector `c`. -/
noncomputable def levelVectorL1Norm (N : ℕ) (c : Fin (N + 1) → ℝ) : ℝ :=
  c 0 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) j)

/-- Unfolding lemma for `levelVectorL1Norm`. -/
theorem levelVectorL1Norm_def (N : ℕ) (c : Fin (N + 1) → ℝ) :
    levelVectorL1Norm N c =
      c 0 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) j) := by
  rw [levelVectorL1Norm]

/-- Eigenvector `ℓ¹`-norm identity: if `M_N c = λ c`, then
`c 0 + ∑_{j=1}^N 2^{(j-1)/2} c j = 2^{N/2} λ c 0`. -/
theorem levelVectorL1Norm_eq_of_eigenvector {N : ℕ} {c : Fin (N + 1) → ℝ} {lam : ℝ}
    (hc : levelMatrix N *ᵥ c = lam • c) :
    levelVectorL1Norm N c = (2 : ℝ) ^ ((N : ℝ) / 2) * lam * c 0 := by
  have h0 := congrFun hc 0
  simp only [Pi.smul_apply, smul_eq_mul, levelMatrix_mulVec_apply, Fin.val_zero,
    levelExponent_zero, Nat.sub_zero] at h0
  have h0' := congrArg ((2 : ℝ) ^ ((N : ℝ) / 2) * ·) h0
  rw [← mul_assoc, ← Real.rpow_add zero_lt_two,
    show (N : ℝ) / 2 + -(N : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul] at h0'
  rw [levelVectorL1Norm_def, h0', ← mul_assoc]

/-! ### Section 4.2: Collatz–Wielandt Operator Norm Bounds -/

private theorem row_mulVec_sq_le_weighted {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hNonneg : ∀ i j, 0 ≤ M i j) {v : Fin m → ℝ} (hv : ∀ i, 0 < v i)
    (x : Fin m → ℝ) (i : Fin m) :
    ((M *ᵥ x) i) ^ 2 ≤ (M *ᵥ v) i * ∑ j : Fin m, M i j * (x j ^ 2 / v j) := by
  have hMv_nonneg : 0 ≤ (M *ᵥ v) i := by
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hNonneg i j) (hv j).le
  rcases eq_or_lt_of_le hMv_nonneg with hs0 | hspos
  · have hzero : (M *ᵥ x) i = 0 := by
      rw [Matrix.mulVec, dotProduct] at hs0 ⊢
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hterm : M i j * v j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          mul_nonneg (hNonneg i k) (hv k).le).mp hs0.symm j (Finset.mem_univ j)
      rcases mul_eq_zero.mp hterm with hM0 | hv0
      · simp [hM0]
      · exact False.elim ((hv j).ne' hv0)
    rw [hzero, ← hs0]; norm_num
  · set s := (M *ᵥ v) i
    set t := (M *ᵥ x) i
    have hsos : 0 ≤ ∑ j : Fin m, M i j * v j * (x j / v j - t / s) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hNonneg i j) (hv j).le) (sq_nonneg _)
    have hexpand : ∑ j : Fin m, M i j * v j * (x j / v j - t / s) ^ 2 =
        (∑ j : Fin m, M i j * (x j ^ 2 / v j)) - t ^ 2 / s := by
      have hterm : ∀ j : Fin m, M i j * v j * (x j / v j - t / s) ^ 2 =
          M i j * (x j ^ 2 / v j) - 2 * (t / s) * (M i j * x j) +
            (t / s) ^ 2 * (M i j * v j) := fun j ↦ by
        have hvj : v j ≠ 0 := (hv j).ne'
        field_simp; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have ht_eq : ∑ j : Fin m, M i j * x j = t := rfl
      have hs_eq : ∑ j : Fin m, M i j * v j = s := rfl
      rw [ht_eq, hs_eq]
      have hsne : s ≠ 0 := hspos.ne'
      field_simp; ring
    rw [hexpand, sub_nonneg, div_le_iff₀ hspos] at hsos
    linarith

/-- **Collatz–Wielandt upper bound**: if `M` is symmetric with nonnegative entries and `M v ≤ R v`
entrywise for an entrywise strictly positive vector `v` and `0 ≤ R`, then `‖M‖ ≤ R`. -/
theorem opNorm_le_of_mulVec_le_of_isSymm_nonneg {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hSymm : M.IsSymm) (hNonneg : ∀ i j, 0 ≤ M i j) {v : Fin m → ℝ} (hv : ∀ i, 0 < v i)
    {R : ℝ} (hR : 0 ≤ R) (hMv : ∀ i, (M *ᵥ v) i ≤ R * v i) : ‖M‖ ≤ R := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hR fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hstep1 : ∑ i : Fin m, ((Matrix.toEuclideanCLM (𝕜 := ℝ) M x).ofLp i) ^ 2 ≤
      ∑ i : Fin m, (R * v i) * ∑ j : Fin m, M i j * (x.ofLp j ^ 2 / v j) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrow := row_mulVec_sq_le_weighted hNonneg hv x.ofLp i
    have hsum_nn : 0 ≤ ∑ j : Fin m, M i j * (x.ofLp j ^ 2 / v j) :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hNonneg i j) (div_nonneg (sq_nonneg _) (hv j).le)
    exact hrow.trans (mul_le_mul_of_nonneg_right (hMv i) hsum_nn)
  have hswap : ∑ i : Fin m, (R * v i) * ∑ j : Fin m, M i j * (x.ofLp j ^ 2 / v j) =
      ∑ j : Fin m, R * (x.ofLp j ^ 2 / v j * (M *ᵥ v) j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hji : M j i = M i j := congrFun (congrFun hSymm i) j
    rw [← hji]; ring
  have hstep2 : ∑ j : Fin m, R * (x.ofLp j ^ 2 / v j * (M *ᵥ v) j) ≤
      R ^ 2 * ∑ j : Fin m, x.ofLp j ^ 2 := by
    rw [sq, mul_assoc]
    have hsum_le : ∑ j ∈ (Finset.univ : Finset (Fin m)), R * (x.ofLp j ^ 2 / v j * (M *ᵥ v) j) ≤
        ∑ j ∈ (Finset.univ : Finset (Fin m)), R * (R * x.ofLp j ^ 2) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hvj : v j ≠ 0 := (hv j).ne'
      calc R * (x.ofLp j ^ 2 / v j * (M *ᵥ v) j) ≤ R * (x.ofLp j ^ 2 / v j * (R * v j)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hMv j) (div_nonneg (sq_nonneg _) (hv j).le)) hR
        _ = R * (R * x.ofLp j ^ 2) := by field_simp
    simpa only [Finset.mul_sum] using hsum_le
  exact hstep1.trans ((le_of_eq hswap).trans hstep2)

/-- Strict **Collatz–Wielandt upper bound**: for `0 < m`, if `M` is symmetric with nonnegative
entries and `(M *ᵥ v) i < R * v i` for all `i` with `0 < v i`, then `‖M‖ < R`. -/
theorem opNorm_lt_of_mulVec_lt_of_isSymm_nonneg {m : ℕ} (hm : 0 < m)
    {M : Matrix (Fin m) (Fin m) ℝ} (hSymm : M.IsSymm) (hNonneg : ∀ i j, 0 ≤ M i j)
    {v : Fin m → ℝ} (hv : ∀ i, 0 < v i) {R : ℝ} (hMv : ∀ i, (M *ᵥ v) i < R * v i) :
    ‖M‖ < R := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let R' : ℝ := Finset.sup' Finset.univ hne fun i ↦ (M *ᵥ v) i / v i
  have hR'_nonneg : 0 ≤ R' := by
    refine le_trans ?_ (Finset.le_sup' (fun i ↦ (M *ᵥ v) i / v i) (Finset.mem_univ ⟨0, hm⟩))
    have hMv0 : 0 ≤ (M *ᵥ v) ⟨0, hm⟩ := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hNonneg _ j) (hv j).le
    exact div_nonneg hMv0 (hv _).le
  have hR'_lt : R' < R := by
    rw [Finset.sup'_lt_iff]
    intro i _
    exact (div_lt_iff₀ (hv i)).mpr (hMv i)
  have hMv' : ∀ i, (M *ᵥ v) i ≤ R' * v i := fun i ↦
    (div_le_iff₀ (hv i)).mp (Finset.le_sup' (fun j ↦ (M *ᵥ v) j / v j) (Finset.mem_univ i))
  exact (opNorm_le_of_mulVec_le_of_isSymm_nonneg hSymm hNonneg hv hR'_nonneg hMv').trans_lt hR'_lt

/-- **Collatz–Wielandt lower bound**: if `v ≠ 0` is entrywise nonnegative and `r * v i ≤ (M *ᵥ v) i`
for all `i` with `0 ≤ r`, then `r ≤ ‖M‖`. -/
theorem le_opNorm_of_le_mulVec {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {v : Fin m → ℝ} (hv0 : v ≠ 0) (hv : ∀ i, 0 ≤ v i) {r : ℝ} (hr : 0 ≤ r)
    (hMv : ∀ i, r * v i ≤ (M *ᵥ v) i) : r ≤ ‖M‖ := by
  let x : EuclideanSpace ℝ (Fin m) := toLp 2 v
  have hx0 : x ≠ 0 := by
    intro hx
    apply hv0; ext i; exact congrFun (congrArg WithLp.ofLp hx) i
  have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hsq : (r * ‖x‖) ^ 2 ≤ (‖M‖ * ‖x‖) ^ 2 := by
    calc (r * ‖x‖) ^ 2 = ∑ i : Fin m, (r * v i) ^ 2 := by
          rw [mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [x, Real.norm_eq_abs, sq_abs]
          ring
      _ ≤ ∑ i : Fin m, ((M *ᵥ v) i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          nlinarith [hMv i, mul_nonneg hr (hv i)]
      _ = ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ x.ofLp)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [x, Real.norm_eq_abs, sq_abs]
      _ ≤ (‖M‖ * ‖x‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg x))).mpr
            (M.l2_opNorm_mulVec x)
  have hlin : r * ‖x‖ ≤ ‖M‖ * ‖x‖ :=
    (sq_le_sq₀ (mul_nonneg hr hx_norm_pos.le) (mul_nonneg (norm_nonneg M) hx_norm_pos.le)).mp hsq
  exact le_of_mul_le_mul_right hlin hx_norm_pos

/-! ### Section 4.3: Universal Bound `‖M_N‖ < 1 + √2 / 2` and Asymptotic Limit -/

/-- Entrywise strictly positive Collatz–Wielandt test vector `[√2, 1, …, 1, 1/√2]` for `M_N`. -/
noncomputable def levelTestVec (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  if k.val = 0 then Real.sqrt 2 else if k.val = N then (Real.sqrt 2)⁻¹ else 1

/-- Unfolding lemma for `levelTestVec`. -/
theorem levelTestVec_def (N : ℕ) (k : Fin (N + 1)) :
    levelTestVec N k =
      if k.val = 0 then Real.sqrt 2 else if k.val = N then (Real.sqrt 2)⁻¹ else 1 := by
  rw [levelTestVec]

/-- Every entry of `levelTestVec N` is strictly positive. -/
theorem levelTestVec_pos (N : ℕ) (k : Fin (N + 1)) : 0 < levelTestVec N k := by
  rw [levelTestVec_def]; split_ifs <;> positivity

/-- Value of `levelTestVec N` at index `0`. -/
@[simp, grind =]
theorem levelTestVec_zero (N : ℕ) : levelTestVec N 0 = Real.sqrt 2 := by
  rw [levelTestVec_def]; simp

/-- Value of `levelTestVec N` at index `N` for `1 ≤ N`. -/
theorem levelTestVec_last {N : ℕ} (hN : 1 ≤ N) :
    levelTestVec N ⟨N, Nat.lt_succ_self N⟩ = (Real.sqrt 2)⁻¹ := by
  rw [levelTestVec_def]
  simp [Nat.ne_of_gt hN]

/-- Value of `levelTestVec N` at interior indices `1 ≤ k < N`. -/
theorem levelTestVec_interior {N : ℕ} (k : Fin (N + 1)) (hk0 : 1 ≤ k.val) (hkN : k.val < N) :
    levelTestVec N k = 1 := by
  rw [levelTestVec_def, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

private theorem geom_sum_rpow_half (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (2 : ℝ) ^ (((j : ℝ) - 1) / 2) =
      (2 : ℝ) ^ (((m : ℝ) + 1) / 2) + (2 : ℝ) ^ ((m : ℝ) / 2) - Real.sqrt 2 - 1 := by
  induction m with
  | zero =>
    have hemp : Finset.Icc (1 : ℕ) 0 = ∅ := by simp
    rw [hemp, Finset.sum_empty]
    simp only [CharP.cast_eq_zero, zero_add, zero_div, Real.rpow_zero]
    rw [← Real.sqrt_eq_rpow]
    ring
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
    have h1 : (2 : ℝ) ^ ((((m + 1 : ℕ) : ℝ) - 1) / 2) = (2 : ℝ) ^ ((m : ℝ) / 2) := by
      push_cast; congr 1; ring
    have h2 : (2 : ℝ) ^ ((((m + 1 : ℕ) : ℝ) + 1) / 2) = 2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
      have hexp : (((m + 1 : ℕ) : ℝ) + 1) / 2 = 1 + (m : ℝ) / 2 := by push_cast; ring
      rw [hexp, Real.rpow_add zero_lt_two, Real.rpow_one]
    have h3 : (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) = (2 : ℝ) ^ (((m : ℝ) + 1) / 2) := by
      push_cast; congr 1
    rw [h1, h2, h3]; ring

/-- Action of `M_0` on `levelTestVec 0`. -/
theorem levelMatrix_zero_mulVec_levelTestVec :
    (levelMatrix 0 *ᵥ levelTestVec 0) 0 = Real.sqrt 2 := by
  simp [levelMatrix_mulVec_apply]

/-- Exact action of `M_N` on `levelTestVec N` at row `0` (`1 ≤ N`). -/
theorem levelMatrix_mulVec_levelTestVec_zero {N : ℕ} (hN : 1 ≤ N) :
    (levelMatrix N *ᵥ levelTestVec N) 0 =
      3 / 2 + (Real.sqrt 2)⁻¹ - (2 : ℝ) ^ (-(N : ℝ) / 2) := by
  rw [levelMatrix_mulVec_apply, Fin.val_zero, levelExponent_zero, Nat.sub_zero, levelTestVec_zero]
  have hsum_top : ∑ j ∈ Finset.Icc 1 N,
      (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * levelTestVec N (Fin.ofNat (N + 1) j) =
      (∑ j ∈ Finset.Icc 1 (N - 1),
        (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * levelTestVec N (Fin.ofNat (N + 1) j)) +
      (2 : ℝ) ^ (((N : ℝ) - 1) / 2) * levelTestVec N (Fin.ofNat (N + 1) N) := by
    conv_lhs => arg 1; rw [show N = (N - 1) + 1 by omega]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ (N - 1) + 1), show (N - 1) + 1 = N by omega]
  rw [hsum_top]
  have hsum : ∑ j ∈ Finset.Icc 1 (N - 1),
      (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * levelTestVec N (Fin.ofNat (N + 1) j) =
      ∑ j ∈ Finset.Icc 1 (N - 1), (2 : ℝ) ^ (((j : ℝ) - 1) / 2) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
    rw [fin_ofNat_eq_mk (by omega : j ≤ N)]
    have hval : levelTestVec N ⟨j, Nat.lt_succ_of_le (by omega)⟩ = 1 :=
      levelTestVec_interior _ hj1 (Nat.lt_of_le_of_lt hjN (Nat.sub_lt hN zero_lt_one))
    rw [hval, mul_one]
  rw [hsum, geom_sum_rpow_half (N - 1), fin_ofNat_eq_mk (le_refl N), levelTestVec_last hN]
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
  have hN2 : ((N : ℝ) - 1 + 1) / 2 = (N : ℝ) / 2 := by ring
  rw [hcast, hN2, mul_add, mul_add]
  have ht1 : (2 : ℝ) ^ (-(N : ℝ) / 2) * (2 : ℝ) ^ ((N : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add zero_lt_two, show -(N : ℝ) / 2 + (N : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have ht2 : (2 : ℝ) ^ (-(N : ℝ) / 2) * (2 : ℝ) ^ (((N : ℝ) - 1) / 2) = (Real.sqrt 2)⁻¹ := by
    rw [← Real.rpow_add zero_lt_two,
      show -(N : ℝ) / 2 + ((N : ℝ) - 1) / 2 = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  have ht3 : (2 : ℝ) ^ (-(N : ℝ) / 2) * ((2 : ℝ) ^ (((N : ℝ) - 1) / 2) * (Real.sqrt 2)⁻¹) =
      1 / 2 := by
    rw [← mul_assoc, ht2, ← mul_inv, Real.mul_self_sqrt zero_le_two]
    norm_num
  have hfact : (2 : ℝ) ^ (-(N : ℝ) / 2) * Real.sqrt 2 +
      ((2 : ℝ) ^ (-(N : ℝ) / 2) * ((2 : ℝ) ^ ((N : ℝ) / 2) +
        (2 : ℝ) ^ (((N : ℝ) - 1) / 2) - Real.sqrt 2 - 1) +
      (2 : ℝ) ^ (-(N : ℝ) / 2) * ((2 : ℝ) ^ (((N : ℝ) - 1) / 2) * (Real.sqrt 2)⁻¹)) =
      (2 : ℝ) ^ (-(N : ℝ) / 2) * (2 : ℝ) ^ ((N : ℝ) / 2) +
      (2 : ℝ) ^ (-(N : ℝ) / 2) * (2 : ℝ) ^ (((N : ℝ) - 1) / 2) +
      (2 : ℝ) ^ (-(N : ℝ) / 2) * ((2 : ℝ) ^ (((N : ℝ) - 1) / 2) * (Real.sqrt 2)⁻¹) -
      (2 : ℝ) ^ (-(N : ℝ) / 2) * 1 := by ring
  rw [hfact, ht1, ht2, ht3, mul_one]
  ring

/-- Exact action of `M_N` on `levelTestVec N` at interior rows `1 ≤ k < N`. -/
theorem levelMatrix_mulVec_levelTestVec_interior {N : ℕ} (k : Fin (N + 1))
    (hk0 : 1 ≤ k.val) (hkN : k.val < N) :
    (levelMatrix N *ᵥ levelTestVec N) k =
      1 + Real.sqrt 2 / 2 - (2 : ℝ) ^ (((k.val : ℝ) - 1 - N) / 2) := by
  rw [levelMatrix_mulVec_apply, levelExponent_of_pos N k.val hk0, levelTestVec_zero]
  have hsum : ∑ j ∈ Finset.Icc 1 (N - k.val),
      (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * levelTestVec N (Fin.ofNat (N + 1) j) =
      ∑ j ∈ Finset.Icc 1 (N - k.val), (2 : ℝ) ^ (((j : ℝ) - 1) / 2) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hjNk⟩ := Finset.mem_Icc.mp hj
    rw [fin_ofNat_eq_mk (by omega : j ≤ N)]
    have hval : levelTestVec N ⟨j, Nat.lt_succ_of_le (by omega)⟩ = 1 :=
      levelTestVec_interior _ hj1 (Nat.lt_of_le_of_lt hjNk (Nat.sub_lt_self hk0 hkN.le))
    rw [hval, mul_one]
  rw [hsum, geom_sum_rpow_half (N - k.val)]
  have hcast : ((N - k.val : ℕ) : ℝ) = (N : ℝ) - k.val := Nat.cast_sub hkN.le
  rw [hcast]
  have hcancel : Real.sqrt 2 + ((2 : ℝ) ^ (((N : ℝ) - k.val + 1) / 2) +
      (2 : ℝ) ^ (((N : ℝ) - k.val) / 2) - Real.sqrt 2 - 1) =
      (2 : ℝ) ^ (((N : ℝ) - k.val + 1) / 2) + (2 : ℝ) ^ (((N : ℝ) - k.val) / 2) - 1 := by ring
  rw [hcancel, mul_sub, mul_add]
  have ht1 : (2 : ℝ) ^ (((k.val : ℝ) - 1 - N) / 2) *
      (2 : ℝ) ^ (((N : ℝ) - k.val + 1) / 2) = 1 := by
    rw [← Real.rpow_add zero_lt_two,
      show ((k.val : ℝ) - 1 - N) / 2 + ((N : ℝ) - k.val + 1) / 2 = 0 by ring, Real.rpow_zero]
  have ht2 : (2 : ℝ) ^ (((k.val : ℝ) - 1 - N) / 2) *
      (2 : ℝ) ^ (((N : ℝ) - k.val) / 2) = Real.sqrt 2 / 2 := by
    rw [← Real.rpow_add zero_lt_two,
      show ((k.val : ℝ) - 1 - N) / 2 + ((N : ℝ) - k.val) / 2 = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    calc Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ hne
      _ = Real.sqrt 2 * (Real.sqrt 2 / 2) := by linarith
  rw [ht1, ht2, mul_one]

/-- Exact action of `M_N` on `levelTestVec N` at the final row `k = N` (`1 ≤ N`). -/
theorem levelMatrix_mulVec_levelTestVec_last {N : ℕ} (hN : 1 ≤ N) :
    (levelMatrix N *ᵥ levelTestVec N) ⟨N, Nat.lt_succ_self N⟩ = 1 := by
  rw [levelMatrix_mulVec_apply, levelExponent_of_pos N N hN, Nat.sub_self, levelTestVec_zero]
  have hemp : Finset.Icc (1 : ℕ) 0 = ∅ := by simp
  rw [hemp, Finset.sum_empty, add_zero,
    show ((N : ℝ) - 1 - N) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, inv_mul_cancel₀ (by positivity)]

/-- `‖M_0‖ = 1`. -/
theorem opNorm_levelMatrix_zero : ‖levelMatrix 0‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine opNorm_le_of_mulVec_le_of_isSymm_nonneg (isSymm_levelMatrix 0) (levelMatrix_nonneg 0)
      (levelTestVec_pos 0) zero_le_one fun k ↦ ?_
    fin_cases k
    exact le_of_eq (by
      dsimp only
      have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
      rw [h0, levelMatrix_zero_mulVec_levelTestVec, levelTestVec_zero, one_mul])
  · refine le_opNorm_of_le_mulVec (v := levelTestVec 0)
      (fun h ↦ (levelTestVec_pos 0 0).ne' (congrFun h 0))
      (fun k ↦ (levelTestVec_pos 0 k).le) zero_le_one fun k ↦ ?_
    fin_cases k
    exact le_of_eq (by
      dsimp only
      have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
      rw [h0, levelMatrix_zero_mulVec_levelTestVec, levelTestVec_zero, one_mul])

/-- Universal strict upper bound `‖M_N‖ < 1 + √2 / 2` for all `N : ℕ`. -/
theorem opNorm_levelMatrix_lt (N : ℕ) : ‖levelMatrix N‖ < 1 + Real.sqrt 2 / 2 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hsqrt_gt1 : 1 < Real.sqrt 2 := by nlinarith
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [opNorm_levelMatrix_zero]; linarith
  · refine opNorm_lt_of_mulVec_lt_of_isSymm_nonneg (Nat.succ_pos N) (isSymm_levelMatrix N)
      (levelMatrix_nonneg N) (levelTestVec_pos N) fun k ↦ ?_
    rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
    · have hk_eq : k = 0 := Fin.ext hk0
      subst hk_eq
      rw [levelMatrix_mulVec_levelTestVec_zero hN, levelTestVec_zero]
      have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
        have hne : Real.sqrt 2 ≠ 0 := hsqrt_pos.ne'
        field_simp; linarith
      have hrpow_pos : 0 < (2 : ℝ) ^ (-(N : ℝ) / 2) := Real.rpow_pos_of_pos zero_lt_two _
      have hrhs : (1 + Real.sqrt 2 / 2) * Real.sqrt 2 = Real.sqrt 2 + 1 := by
        calc (1 + Real.sqrt 2 / 2) * Real.sqrt 2 =
              Real.sqrt 2 + (Real.sqrt 2 * Real.sqrt 2) / 2 := by ring
          _ = Real.sqrt 2 + 1 := by rw [hsqrt_sq]; ring
      rw [hinv, hrhs]; linarith
    · by_cases hkN : k.val = N
      · have hk_eq : k = ⟨N, Nat.lt_succ_self N⟩ := Fin.ext hkN
        subst hk_eq
        rw [levelMatrix_mulVec_levelTestVec_last hN, levelTestVec_last hN]
        have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
          have hne : Real.sqrt 2 ≠ 0 := hsqrt_pos.ne'
          field_simp; linarith
        rw [hinv]
        nlinarith
      · have hk_lt : k.val < N := by omega
        rw [levelMatrix_mulVec_levelTestVec_interior k hkpos hk_lt,
          levelTestVec_interior k hkpos hk_lt, mul_one]
        have hrpow_pos : 0 < (2 : ℝ) ^ (((k.val : ℝ) - 1 - N) / 2) :=
          Real.rpow_pos_of_pos zero_lt_two _
        linarith

private theorem geom_inv_sqrt2_sum_le (M : ℕ) :
    ∑ m ∈ Finset.range M, ((Real.sqrt 2)⁻¹) ^ m ≤ 2 + Real.sqrt 2 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hsqrt_gt1 : 1 < Real.sqrt 2 := by nlinarith
  have hr_lt : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt1
  have hr_ne : (Real.sqrt 2)⁻¹ ≠ 1 := hr_lt.ne
  rw [geom_sum_eq hr_ne]
  have hnum : ((Real.sqrt 2)⁻¹) ^ M - 1 ≤ 0 :=
    sub_nonpos.mpr (pow_le_one₀ (by positivity) hr_lt.le)
  have hden : (Real.sqrt 2)⁻¹ - 1 < 0 := sub_neg.mpr hr_lt
  rw [div_le_iff_of_neg hden]
  have hprod : (2 + Real.sqrt 2) * ((Real.sqrt 2)⁻¹ - 1) = -1 := by
    have hne : Real.sqrt 2 ≠ 0 := hsqrt_pos.ne'
    field_simp; nlinarith
  nlinarith [pow_nonneg (inv_nonneg.mpr hsqrt_pos.le) M]

/-- Lower bound `1 + √2 / 2 - 6 / N ≤ ‖M_N‖` for `1 ≤ N` via the Rayleigh quotient of
`levelTestVec N`. -/
theorem opNorm_levelMatrix_ge_sub (N : ℕ) (hN : 1 ≤ N) :
    1 + Real.sqrt 2 / 2 - 6 / (N : ℝ) ≤ ‖levelMatrix N‖ := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hsqrt_gt1 : 1 < Real.sqrt 2 := by nlinarith
  have hsqrt_lt2 : Real.sqrt 2 < 2 := by nlinarith
  let x : EuclideanSpace ℝ (Fin (N + 1)) := toLp 2 (levelTestVec N)
  have hx_norm_sq : ‖x‖ ^ 2 = (N : ℝ) + 3 / 2 := by
    have huniv : ∑ k : Fin (N + 1), ‖x.ofLp k‖ ^ 2 =
        ∑ k ∈ Finset.range (N + 1), ‖x.ofLp (Fin.ofNat (N + 1) k)‖ ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : Fin.ofNat (N + 1) k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
      rw [hk]
    rw [EuclideanSpace.norm_sq_eq, huniv, Finset.sum_range_succ]
    conv_lhs => arg 1; arg 1; rw [show N = (N - 1) + 1 by omega]
    rw [Finset.sum_range_succ']
    have h0 : ‖x.ofLp (Fin.ofNat (N + 1) 0)‖ ^ 2 = 2 := by
      simp [x, levelTestVec_zero, Real.norm_eq_abs, sq, hsqrt_sq]
    have hlast : ‖x.ofLp (Fin.ofNat (N + 1) N)‖ ^ 2 = 1 / 2 := by
      rw [fin_ofNat_eq_mk (le_refl N)]
      simp only [x, levelTestVec_last hN, Real.norm_eq_abs, abs_inv,
        abs_of_pos hsqrt_pos, sq, ← mul_inv, hsqrt_sq]
      norm_num
    have hmid : ∑ k ∈ Finset.range (N - 1), ‖x.ofLp (Fin.ofNat (N + 1) (k + 1))‖ ^ 2 =
        ((N - 1 : ℕ) : ℝ) := by
      have hterm : ∀ k ∈ Finset.range (N - 1),
          ‖x.ofLp (Fin.ofNat (N + 1) (k + 1))‖ ^ 2 = 1 := fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [fin_ofNat_eq_mk (by omega : k + 1 ≤ N)]
        have hv : levelTestVec N ⟨k + 1, Nat.lt_succ_of_le (by omega)⟩ = 1 :=
          levelTestVec_interior (N := N) ⟨k + 1, Nat.lt_succ_of_le (by omega)⟩
            (by simp only; omega) (by simp only; omega)
        simp [x, hv]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [h0, hlast, hmid, Nat.cast_sub hN]
    push_cast; ring
  have htail_bound : ∑ k ∈ Finset.range (N - 1),
      (2 : ℝ) ^ ((((k + 1 : ℕ) : ℝ) - 1 - N) / 2) ≤ 1 + Real.sqrt 2 / 2 := by
    have hterm : ∀ k ∈ Finset.range (N - 1),
        (2 : ℝ) ^ ((((k + 1 : ℕ) : ℝ) - 1 - N) / 2) =
          (1 / 2) * ((Real.sqrt 2)⁻¹) ^ (N - 1 - 1 - k) := fun k hk ↦ by
      rw [Finset.mem_range] at hk
      have hexp : (((k + 1 : ℕ) : ℝ) - 1 - N) / 2 =
          (-1 : ℝ) + (-(1 / 2 : ℝ)) * ((N - 1 - 1 - k : ℕ) : ℝ) := by
        have hcast : ((N - 1 - 1 - k : ℕ) : ℝ) = (N : ℝ) - 1 - 1 - k := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub hN]
          push_cast; ring
        rw [hcast]; push_cast; ring
      rw [hexp, Real.rpow_add zero_lt_two, Real.rpow_neg_one, Real.rpow_mul (by positivity),
        Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.rpow_natCast]
      norm_num
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      Finset.sum_range_reflect (fun j ↦ ((Real.sqrt 2)⁻¹) ^ j) (N - 1)]
    calc (1 / 2) * ∑ j ∈ Finset.range (N - 1), ((Real.sqrt 2)⁻¹) ^ j
        ≤ (1 / 2) * (2 + Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left (geom_inv_sqrt2_sum_le (N - 1)) (by norm_num)
      _ = 1 + Real.sqrt 2 / 2 := by ring
  have hinner_ge : ((N : ℝ) + 3 / 2) * (1 + Real.sqrt 2 / 2) - 6 ≤
      ⟪x, (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (levelMatrix N *ᵥ x.ofLp)⟫_ℝ := by
    have huniv : ∑ k : Fin (N + 1),
        ⟪x.ofLp k,
          ((EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (levelMatrix N *ᵥ x.ofLp)).ofLp k⟫_ℝ =
        ∑ k ∈ Finset.range (N + 1),
          ⟪x.ofLp (Fin.ofNat (N + 1) k),
            ((EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (levelMatrix N *ᵥ x.ofLp)).ofLp
              (Fin.ofNat (N + 1) k)⟫_ℝ := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : Fin.ofNat (N + 1) k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
      rw [hk]
    rw [PiLp.inner_apply, huniv, Finset.sum_range_succ]
    conv_rhs => arg 1; arg 1; rw [show N = (N - 1) + 1 by omega]
    rw [Finset.sum_range_succ']
    have h0 : ⟪x.ofLp (Fin.ofNat (N + 1) 0),
        ((EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (levelMatrix N *ᵥ x.ofLp)).ofLp
          (Fin.ofNat (N + 1) 0)⟫_ℝ ≥ 1 := by
      have h0fin : Fin.ofNat (N + 1) 0 = 0 := rfl
      rw [h0fin]
      simp only [RCLike.inner_apply, conj_trivial, x]
      change (levelMatrix N *ᵥ levelTestVec N) 0 * levelTestVec N 0 ≥ 1
      rw [levelMatrix_mulVec_levelTestVec_zero hN, levelTestVec_zero]
      have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have hrpow_le : (2 : ℝ) ^ (-(N : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
      have hinv_mul : (Real.sqrt 2)⁻¹ * Real.sqrt 2 = 1 := inv_mul_cancel₀ hsqrt_pos.ne'
      nlinarith
    have hlast : ⟪x.ofLp (Fin.ofNat (N + 1) N),
        ((EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (levelMatrix N *ᵥ x.ofLp)).ofLp
          (Fin.ofNat (N + 1) N)⟫_ℝ ≥ 0 := by
      rw [fin_ofNat_eq_mk (le_refl N)]
      simp only [RCLike.inner_apply, conj_trivial, x]
      change (levelMatrix N *ᵥ levelTestVec N) ⟨N, Nat.lt_succ_self N⟩ *
        levelTestVec N ⟨N, Nat.lt_succ_self N⟩ ≥ 0
      rw [levelMatrix_mulVec_levelTestVec_last hN, levelTestVec_last hN]; positivity
    have hmid : ∑ k ∈ Finset.range (N - 1),
        ⟪x.ofLp (Fin.ofNat (N + 1) (k + 1)),
          ((EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (levelMatrix N *ᵥ x.ofLp)).ofLp
            (Fin.ofNat (N + 1) (k + 1))⟫_ℝ =
        ((N - 1 : ℕ) : ℝ) * (1 + Real.sqrt 2 / 2) -
          ∑ k ∈ Finset.range (N - 1), (2 : ℝ) ^ ((((k + 1 : ℕ) : ℝ) - 1 - N) / 2) := by
      have hterm : ∀ k ∈ Finset.range (N - 1),
          ⟪x.ofLp (Fin.ofNat (N + 1) (k + 1)),
            ((EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (levelMatrix N *ᵥ x.ofLp)).ofLp
              (Fin.ofNat (N + 1) (k + 1))⟫_ℝ =
          (1 + Real.sqrt 2 / 2) - (2 : ℝ) ^ ((((k + 1 : ℕ) : ℝ) - 1 - N) / 2) := fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [fin_ofNat_eq_mk (by omega : k + 1 ≤ N)]
        simp only [RCLike.inner_apply, conj_trivial, x]
        change (levelMatrix N *ᵥ levelTestVec N) ⟨k + 1, Nat.lt_succ_of_le (by omega)⟩ *
          levelTestVec N ⟨k + 1, Nat.lt_succ_of_le (by omega)⟩ = _
        rw [levelMatrix_mulVec_levelTestVec_interior (N := N) _
              (by simp only; omega) (by simp only; omega),
          levelTestVec_interior (N := N) _ (by simp only; omega) (by simp only; omega), mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    have hcastN : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
    rw [hmid, hcastN]
    calc ((N : ℝ) + 3 / 2) * (1 + Real.sqrt 2 / 2) - 6
        ≤ ((N : ℝ) - 1) * (1 + Real.sqrt 2 / 2) - (1 + Real.sqrt 2 / 2) + 1 + 0 := by
          ring_nf; linarith
      _ ≤ ((N : ℝ) - 1) * (1 + Real.sqrt 2 / 2) -
            (∑ k ∈ Finset.range (N - 1), (2 : ℝ) ^ ((((k + 1 : ℕ) : ℝ) - 1 - N) / 2)) +
            ⟪x.ofLp (Fin.ofNat (N + 1) 0),
              ((EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (levelMatrix N *ᵥ x.ofLp)).ofLp
                (Fin.ofNat (N + 1) 0)⟫_ℝ +
            ⟪x.ofLp (Fin.ofNat (N + 1) N),
              ((EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (levelMatrix N *ᵥ x.ofLp)).ofLp
                (Fin.ofNat (N + 1) N)⟫_ℝ :=
          add_le_add (add_le_add (sub_le_sub_left htail_bound _) h0) hlast
  have hinner_le : ⟪x, (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (levelMatrix N *ᵥ x.ofLp)⟫_ℝ ≤
      ‖levelMatrix N‖ * ‖x‖ ^ 2 := by
    calc ⟪x, (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (levelMatrix N *ᵥ x.ofLp)⟫_ℝ
        ≤ ‖x‖ * ‖(EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (levelMatrix N *ᵥ x.ofLp)‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖levelMatrix N‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((levelMatrix N).l2_opNorm_mulVec x) (norm_nonneg x)
      _ = ‖levelMatrix N‖ * ‖x‖ ^ 2 := by ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden_pos : 0 < (N : ℝ) + 3 / 2 := by linarith
  have hfrac : 6 / ((N : ℝ) + 3 / 2) ≤ 6 / (N : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hN_pos (by linarith)
  have hdiv : 1 + Real.sqrt 2 / 2 - 6 / ((N : ℝ) + 3 / 2) ≤ ‖levelMatrix N‖ := by
    have htrans := hinner_ge.trans hinner_le
    rw [hx_norm_sq] at htrans
    have h6 : (1 + Real.sqrt 2 / 2 - ‖levelMatrix N‖) * ((N : ℝ) + 3 / 2) ≤ 6 := by
      have hexp : (1 + Real.sqrt 2 / 2 - ‖levelMatrix N‖) * ((N : ℝ) + 3 / 2) =
          ((N : ℝ) + 3 / 2) * (1 + Real.sqrt 2 / 2) - ‖levelMatrix N‖ * ((N : ℝ) + 3 / 2) := by
        ring
      rw [hexp]; linarith [htrans]
    exact sub_le_comm.mp ((le_div_iff₀ hden_pos).mpr h6)
  linarith [hdiv, hfrac]

/-- Convergence of the level matrix operator norm `‖M_N‖ → 1 + √2 / 2` as `N → ∞`. -/
theorem tendsto_opNorm_levelMatrix :
    Filter.Tendsto (fun N ↦ ‖levelMatrix N‖) Filter.atTop (nhds (1 + Real.sqrt 2 / 2)) := by
  have hlo : Filter.Tendsto (fun N : ℕ ↦ 1 + Real.sqrt 2 / 2 - 6 / (N : ℝ)) Filter.atTop
      (nhds (1 + Real.sqrt 2 / 2)) := by
    simpa using (tendsto_const_nhds (x := 1 + Real.sqrt 2 / 2)).sub
      ((tendsto_const_nhds (x := (6 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN; exact opNorm_levelMatrix_ge_sub N hN
  · filter_upwards with N; exact (opNorm_levelMatrix_lt N).le

/-! ### Section 4.4: Exact and Certified Norms for $N = 1, 4, 7, 8$ -/

/-- Exact operator norm `‖M_1‖ = (1 + √5) / (2 √2)`. -/
theorem opNorm_levelMatrix_one :
    ‖levelMatrix 1‖ = (1 + Real.sqrt 5) / (2 * Real.sqrt 2) := by
  let lam : ℝ := (1 + Real.sqrt 5) / (2 * Real.sqrt 2)
  let v : Fin 2 → ℝ := ![lam, (Real.sqrt 2)⁻¹]
  have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have h2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have h5_sq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hv0 : v 0 = lam := rfl
  have hv1 : v 1 = (Real.sqrt 2)⁻¹ := rfl
  have hv_pos : ∀ i : Fin 2, 0 < v i := fun i ↦ by
    fin_cases i
    · change 0 < v 0; rw [hv0]; dsimp only [lam]; positivity
    · change 0 < v 1; rw [hv1]; positivity
  have h00 : levelMatrix 1 0 0 = (Real.sqrt 2)⁻¹ := by
    rw [levelMatrix_apply]; simp
  have h01 : levelMatrix 1 0 1 = (Real.sqrt 2)⁻¹ := by
    rw [levelMatrix_apply]; simp
  have h10 : levelMatrix 1 1 0 = (Real.sqrt 2)⁻¹ := by
    rw [levelMatrix_apply]; simp
  have h11 : levelMatrix 1 1 1 = 0 := by
    rw [levelMatrix_apply]; simp
  have hv_eig : ∀ i : Fin 2, (levelMatrix 1 *ᵥ v) i = lam * v i := fun i ↦ by
    fin_cases i
    · change (levelMatrix 1 *ᵥ v) 0 = lam * v 0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv0, hv1, h00, h01]
      have h2_ne : Real.sqrt 2 ≠ 0 := h2_pos.ne'
      dsimp only [lam]
      field_simp
      nlinarith
    · change (levelMatrix 1 *ᵥ v) 1 = lam * v 1
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv0, hv1, h10, h11]
      ring
  refine le_antisymm ?_ ?_
  · exact opNorm_le_of_mulVec_le_of_isSymm_nonneg (isSymm_levelMatrix 1) (levelMatrix_nonneg 1)
      hv_pos (by positivity) fun i ↦ le_of_eq (hv_eig i)
  · exact le_opNorm_of_le_mulVec (v := v)
      (fun h ↦ (hv_pos 0).ne' (congrFun h 0))
      (fun i ↦ (hv_pos i).le) (by positivity) fun i ↦ ge_of_eq (hv_eig i)

private theorem sqrt_two_gt_1414213 : (1414213 : ℝ) / 1000000 < Real.sqrt 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414213 / 1000000)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private theorem sqrt_two_lt_1414214 : Real.sqrt 2 < (1414214 : ℝ) / 1000000 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414214 / 1000000)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private theorem sqrt_natCast_two_pow_even (m : ℕ) :
    ((2 ^ (2 * m) : ℕ) : ℝ).sqrt = (2 : ℝ) ^ m := by
  rw [Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ m) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

private theorem sqrt_natCast_two_pow_odd (m : ℕ) :
    ((2 ^ (2 * m + 1) : ℕ) : ℝ).sqrt = (2 : ℝ) ^ m * Real.sqrt 2 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ, Real.sqrt_mul (by positivity),
    show (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ m) ^ 2 by ring, Real.sqrt_sq (by positivity)]

private theorem sqrt_4_eq : Real.sqrt 4 = 2 := by
  simpa [show (4 : ℕ) = 2 ^ (2 * 1) by rfl] using sqrt_natCast_two_pow_even 1

private theorem sqrt_8_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  simpa [show (8 : ℕ) = 2 ^ (2 * 1 + 1) by rfl] using sqrt_natCast_two_pow_odd 1

private theorem sqrt_16_eq : Real.sqrt 16 = 4 := by
  simpa [show (16 : ℕ) = 2 ^ (2 * 2) by rfl] using
    (sqrt_natCast_two_pow_even 2).trans (by norm_num)

private theorem sqrt_32_eq : Real.sqrt 32 = 4 * Real.sqrt 2 := by
  simpa [show (32 : ℕ) = 2 ^ (2 * 2 + 1) by rfl] using
    (sqrt_natCast_two_pow_odd 2).trans (by norm_num)

private theorem sqrt_64_eq : Real.sqrt 64 = 8 := by
  simpa [show (64 : ℕ) = 2 ^ (2 * 3) by rfl] using
    (sqrt_natCast_two_pow_even 3).trans (by norm_num)

private theorem sqrt_128_eq : Real.sqrt 128 = 8 * Real.sqrt 2 := by
  simpa [show (128 : ℕ) = 2 ^ (2 * 3 + 1) by rfl] using
    (sqrt_natCast_two_pow_odd 3).trans (by norm_num)

private theorem sqrt_inv_16 : (Real.sqrt 16)⁻¹ = 1 / 4 := by
  rw [sqrt_16_eq]; norm_num

private theorem sqrt_inv_128 : (Real.sqrt 128)⁻¹ = (1 / 16) * Real.sqrt 2 := by
  have h2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have h2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [sqrt_128_eq]; field_simp; linarith

private theorem sqrt_inv_256 : (Real.sqrt 256)⁻¹ = 1 / 16 := by
  have h256 : Real.sqrt 256 = 16 := by
    simpa [show (256 : ℕ) = 2 ^ (2 * 4) by rfl] using
      (sqrt_natCast_two_pow_even 4).trans (by norm_num)
  rw [h256]; norm_num

private def certVec4 : Fin 5 → ℝ := ![1000, 732, 707, 634, 518]

/-- Certified lower bound `1.365 < ‖M_4‖`. -/
theorem opNorm_levelMatrix_four_gt : (1365 : ℝ) / 1000 < ‖levelMatrix 4‖ := by
  have hlo := sqrt_two_gt_1414213
  have hhi := sqrt_two_lt_1414214
  suffices h : (1365001 : ℝ) / 1000000 ≤ ‖levelMatrix 4‖ by linarith
  refine le_opNorm_of_le_mulVec (v := certVec4)
    (fun h ↦ by have := congrFun h 0; simp [certVec4] at this)
    (fun i ↦ by fin_cases i <;> norm_num [certVec4]) (by norm_num) fun i ↦ ?_
  fin_cases i <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
        levelMatrix_apply, levelWeight, certVec4, Matrix.cons_val_zero, Matrix.cons_val_succ]
     norm_num [sqrt_inv_16, sqrt_4_eq, sqrt_8_eq, sqrt_16_eq])
  all_goals linarith

/-- Certified upper bound `‖M_4‖ < 1.367`. -/
theorem opNorm_levelMatrix_four_lt : ‖levelMatrix 4‖ < (1367 : ℝ) / 1000 := by
  have hlo := sqrt_two_gt_1414213
  have hhi := sqrt_two_lt_1414214
  refine opNorm_lt_of_mulVec_lt_of_isSymm_nonneg (v := certVec4) (Nat.succ_pos 4)
    (isSymm_levelMatrix 4) (levelMatrix_nonneg 4)
    (fun i ↦ by fin_cases i <;> norm_num [certVec4]) fun i ↦ ?_
  fin_cases i <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
        levelMatrix_apply, levelWeight, certVec4, Matrix.cons_val_zero, Matrix.cons_val_succ]
     norm_num [sqrt_inv_16, sqrt_4_eq, sqrt_8_eq, sqrt_16_eq])
  all_goals linarith

private def certVec7 : Fin 8 → ℝ := ![10000, 7699, 8007, 7985, 7631, 6961, 6004, 4797]

/-- Certified lower bound `1.4738 < ‖M_7‖`. -/
theorem opNorm_levelMatrix_seven_gt : (14738 : ℝ) / 10000 < ‖levelMatrix 7‖ := by
  have hlo := sqrt_two_gt_1414213
  have hhi := sqrt_two_lt_1414214
  have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  suffices h : (14739 : ℝ) / 10000 ≤ ‖levelMatrix 7‖ by linarith
  refine le_opNorm_of_le_mulVec (v := certVec7)
    (fun h ↦ by have := congrFun h 0; simp [certVec7] at this)
    (fun i ↦ by fin_cases i <;> norm_num [certVec7]) (by norm_num) fun i ↦ ?_
  fin_cases i <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
        levelMatrix_apply, levelWeight, certVec7, Matrix.cons_val_zero, Matrix.cons_val_succ]
     norm_num [sqrt_inv_128, sqrt_4_eq, sqrt_8_eq, sqrt_16_eq, sqrt_32_eq, sqrt_64_eq, h2sq])
  all_goals linarith

/-- Certified upper bound `‖M_7‖ < 1.4741`. -/
theorem opNorm_levelMatrix_seven_lt : ‖levelMatrix 7‖ < (14741 : ℝ) / 10000 := by
  have hlo := sqrt_two_gt_1414213
  have hhi := sqrt_two_lt_1414214
  have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  refine opNorm_lt_of_mulVec_lt_of_isSymm_nonneg (v := certVec7) (Nat.succ_pos 7)
    (isSymm_levelMatrix 7) (levelMatrix_nonneg 7)
    (fun i ↦ by fin_cases i <;> norm_num [certVec7]) fun i ↦ ?_
  fin_cases i <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
        levelMatrix_apply, levelWeight, certVec7, Matrix.cons_val_zero, Matrix.cons_val_succ]
     norm_num [sqrt_inv_128, sqrt_4_eq, sqrt_8_eq, sqrt_16_eq, sqrt_32_eq, sqrt_64_eq, h2sq])
  all_goals linarith

private def certVec8 : Fin 9 → ℝ := ![2000, 1555, 1639, 1664, 1629, 1535, 1386, 1186, 944]

/-- Certified lower bound `1.497 < ‖M_8‖`. -/
theorem opNorm_levelMatrix_eight_gt : (1497 : ℝ) / 1000 < ‖levelMatrix 8‖ := by
  have hlo := sqrt_two_gt_1414213
  have hhi := sqrt_two_lt_1414214
  suffices h : (1498 : ℝ) / 1000 ≤ ‖levelMatrix 8‖ by linarith
  refine le_opNorm_of_le_mulVec (v := certVec8)
    (fun h ↦ by have := congrFun h 0; simp [certVec8] at this)
    (fun i ↦ by fin_cases i <;> norm_num [certVec8]) (by norm_num) fun i ↦ ?_
  fin_cases i <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
        levelMatrix_apply, levelWeight, certVec8, Matrix.cons_val_zero, Matrix.cons_val_succ]
     norm_num [sqrt_inv_256, sqrt_4_eq, sqrt_8_eq, sqrt_16_eq, sqrt_32_eq, sqrt_64_eq,
       sqrt_128_eq])
  all_goals linarith

/-- Certified upper bound `‖M_8‖ < 1.500`. -/
theorem opNorm_levelMatrix_eight_lt : ‖levelMatrix 8‖ < (1500 : ℝ) / 1000 := by
  have hlo := sqrt_two_gt_1414213
  have hhi := sqrt_two_lt_1414214
  refine opNorm_lt_of_mulVec_lt_of_isSymm_nonneg (v := certVec8) (Nat.succ_pos 8)
    (isSymm_levelMatrix 8) (levelMatrix_nonneg 8)
    (fun i ↦ by fin_cases i <;> norm_num [certVec8]) fun i ↦ ?_
  fin_cases i <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue,
        levelMatrix_apply, levelWeight, certVec8, Matrix.cons_val_zero, Matrix.cons_val_succ]
     norm_num [sqrt_inv_256, sqrt_4_eq, sqrt_8_eq, sqrt_16_eq, sqrt_32_eq, sqrt_64_eq,
       sqrt_128_eq])
  all_goals linarith

/-! ### Section 4.5: Left-Half Action and Eigenvector Polynomial Expansion -/

private theorem eigenvector_last_eq_mu {N : ℕ} (hN : 1 ≤ N) {c : Fin (N + 1) → ℝ} {lam : ℝ}
    (hc : levelMatrix N *ᵥ c = lam • c) (hlam : lam ≠ 0) :
    c ⟨N, Nat.lt_succ_self N⟩ = (Real.sqrt 2 * lam)⁻¹ * c 0 := by
  have hlast := congrFun hc ⟨N, Nat.lt_succ_self N⟩
  simp only [Pi.smul_apply, smul_eq_mul, levelMatrix_mulVec_apply,
    levelExponent_of_pos N N hN, Nat.sub_self] at hlast
  have hemp : Finset.Icc (1 : ℕ) 0 = ∅ := by simp
  rw [hemp, Finset.sum_empty, add_zero,
    show ((N : ℝ) - 1 - N) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow] at hlast
  have h2_ne : Real.sqrt 2 ≠ 0 := by positivity
  rw [mul_inv, mul_comm (Real.sqrt 2)⁻¹ lam⁻¹]
  apply mul_left_cancel₀ hlam
  rw [← hlast]
  field_simp

/-- Left-half action `M_{N-1} c_L` of an eigenvector `c` of `M_N` with eigenvalue `lam ≠ 0`. -/
theorem levelMatrix_left_half_apply {N : ℕ} (hN : 1 ≤ N) {c : Fin (N + 1) → ℝ} {lam : ℝ}
    (hc : levelMatrix N *ᵥ c = lam • c) (hlam : lam ≠ 0) (k : Fin ((N - 1) + 1)) :
    (levelMatrix (N - 1) *ᵥ fun j : Fin ((N - 1) + 1) ↦ c ⟨j.val, by omega⟩) k =
      if k.val = 0 then
        Real.sqrt 2 * lam * c 0 - c 0 / (Real.sqrt 2 * lam)
      else
        Real.sqrt 2 * lam * c ⟨k.val, by omega⟩ - c ⟨N - k.val, by omega⟩ / Real.sqrt 2 := by
  have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have h2_ne : Real.sqrt 2 ≠ 0 := h2_pos.ne'
  have h2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  rcases k with ⟨_ | k, hklt⟩
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    have hc0 : c ⟨(0 : Fin ((N - 1) + 1)).val, by omega⟩ = c 0 := rfl
    rw [levelMatrix_mulVec_apply, hc0]
    simp only [levelExponent_zero, Nat.sub_zero]
    have hsum_cast : ∑ j ∈ Finset.Icc 1 (N - 1),
        (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c ⟨(Fin.ofNat ((N - 1) + 1) j).val, by omega⟩ =
        ∑ j ∈ Finset.Icc 1 (N - 1),
          (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN := (Finset.mem_Icc.mp hj).2
      congr 2; ext
      simp [Nat.mod_eq_of_lt (by omega : j < N - 1 + 1), Nat.mod_eq_of_lt (by omega : j < N + 1)]
    rw [hsum_cast]
    have hfull := levelVectorL1Norm_eq_of_eigenvector hc
    have hsum_full0 : ∑ j ∈ Finset.Icc 1 N,
        (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) j) =
        (∑ j ∈ Finset.Icc 1 (N - 1),
          (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) j)) +
        (2 : ℝ) ^ (((N : ℝ) - 1) / 2) * c ⟨N, Nat.lt_succ_self N⟩ := by
      conv_lhs => arg 1; rw [show N = (N - 1) + 1 by omega]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ (N - 1) + 1),
        show (N - 1) + 1 = N by omega, fin_ofNat_eq_mk (le_refl N)]
    rw [levelVectorL1Norm_def, hsum_full0, eigenvector_last_eq_mu hN hc hlam] at hfull
    have hsub_sum : c 0 + ∑ j ∈ Finset.Icc 1 (N - 1),
        (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) j) =
        (2 : ℝ) ^ ((N : ℝ) / 2) * lam * c 0 -
          (2 : ℝ) ^ (((N : ℝ) - 1) / 2) * ((Real.sqrt 2 * lam)⁻¹ * c 0) := by
      linarith
    rw [hsub_sum]
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
    rw [hcast]
    have hexp_pref : (2 : ℝ) ^ (-((N : ℝ) - 1) / 2) =
        Real.sqrt 2 * (2 : ℝ) ^ (-(N : ℝ) / 2) := by
      have hexp : -((N : ℝ) - 1) / 2 = (1 / 2 : ℝ) + -(N : ℝ) / 2 := by ring
      rw [hexp, Real.rpow_add zero_lt_two, ← Real.sqrt_eq_rpow]
    rw [hexp_pref, mul_sub]
    have ht1 : Real.sqrt 2 * (2 : ℝ) ^ (-(N : ℝ) / 2) * ((2 : ℝ) ^ ((N : ℝ) / 2) * lam * c 0) =
        Real.sqrt 2 * lam * c 0 := by
      have hcancel : (2 : ℝ) ^ (-(N : ℝ) / 2) * (2 : ℝ) ^ ((N : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add zero_lt_two,
          show -(N : ℝ) / 2 + (N : ℝ) / 2 = 0 by ring, Real.rpow_zero]
      calc Real.sqrt 2 * (2 : ℝ) ^ (-(N : ℝ) / 2) * ((2 : ℝ) ^ ((N : ℝ) / 2) * lam * c 0) =
            Real.sqrt 2 * ((2 : ℝ) ^ (-(N : ℝ) / 2) * (2 : ℝ) ^ ((N : ℝ) / 2)) * lam * c 0 := by
              ring
        _ = Real.sqrt 2 * lam * c 0 := by rw [hcancel]; ring
    have ht2 : Real.sqrt 2 * (2 : ℝ) ^ (-(N : ℝ) / 2) *
        ((2 : ℝ) ^ (((N : ℝ) - 1) / 2) * ((Real.sqrt 2 * lam)⁻¹ * c 0)) =
        c 0 / (Real.sqrt 2 * lam) := by
      have hcancel : (2 : ℝ) ^ (-(N : ℝ) / 2) * (2 : ℝ) ^ (((N : ℝ) - 1) / 2) =
          (Real.sqrt 2)⁻¹ := by
        rw [← Real.rpow_add zero_lt_two,
          show -(N : ℝ) / 2 + ((N : ℝ) - 1) / 2 = -(1 / 2 : ℝ) by ring,
          Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
      calc Real.sqrt 2 * (2 : ℝ) ^ (-(N : ℝ) / 2) *
            ((2 : ℝ) ^ (((N : ℝ) - 1) / 2) * ((Real.sqrt 2 * lam)⁻¹ * c 0)) =
            (Real.sqrt 2 * ((2 : ℝ) ^ (-(N : ℝ) / 2) * (2 : ℝ) ^ (((N : ℝ) - 1) / 2))) *
              ((Real.sqrt 2 * lam)⁻¹ * c 0) := by ring
        _ = (Real.sqrt 2 * (Real.sqrt 2)⁻¹) * ((Real.sqrt 2 * lam)⁻¹ * c 0) := by rw [hcancel]
        _ = c 0 / (Real.sqrt 2 * lam) := by rw [mul_inv_cancel₀ h2_ne, one_mul, div_eq_inv_mul]
    rw [ht1, ht2]
  · have hkpos : 1 ≤ k + 1 := Nat.succ_pos k
    have hkN1 : k + 1 ≤ N - 1 := Nat.lt_succ_iff.mp hklt
    rw [levelMatrix_mulVec_apply]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [levelExponent_of_pos (N - 1) (k + 1) hkpos]
    have hNk : N - (k + 1) = (N - 1 - (k + 1)) + 1 := by omega
    have hk_full := congrFun hc ⟨k + 1, by omega⟩
    simp only [Pi.smul_apply, smul_eq_mul, levelMatrix_mulVec_apply,
      levelExponent_of_pos N (k + 1) hkpos] at hk_full
    have hsum_full : ∑ j ∈ Finset.Icc 1 (N - (k + 1)),
        (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) j) =
        (∑ j ∈ Finset.Icc 1 (N - 1 - (k + 1)),
          (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) j)) +
        (2 : ℝ) ^ ((((N - (k + 1) : ℕ) : ℝ) - 1) / 2) * c ⟨N - (k + 1), by omega⟩ := by
      conv_lhs => rw [hNk]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ (N - 1 - (k + 1)) + 1), ← hNk,
        fin_ofNat_eq_mk (by omega : N - (k + 1) ≤ N)]
    have hsum_cast : ∑ j ∈ Finset.Icc 1 (N - 1 - (k + 1)),
        (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c ⟨(Fin.ofNat ((N - 1) + 1) j).val, by omega⟩ =
        ∑ j ∈ Finset.Icc 1 (N - 1 - (k + 1)),
          (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN := (Finset.mem_Icc.mp hj).2
      congr 2; ext
      simp [Nat.mod_eq_of_lt (by omega : j < N - 1 + 1), Nat.mod_eq_of_lt (by omega : j < N + 1)]
    rw [hsum_cast]
    have hcastN : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
    have hcastNk : ((N - (k + 1) : ℕ) : ℝ) = (N : ℝ) - (k + 1 : ℕ) := Nat.cast_sub (by omega)
    rw [hcastN]
    have hexp_pref : (2 : ℝ) ^ ((((k + 1 : ℕ) : ℝ) - 1 - ((N : ℝ) - 1)) / 2) =
        Real.sqrt 2 * (2 : ℝ) ^ ((((k + 1 : ℕ) : ℝ) - 1 - N) / 2) := by
      have hexp : (((k + 1 : ℕ) : ℝ) - 1 - ((N : ℝ) - 1)) / 2 =
          (1 / 2 : ℝ) + (((k + 1 : ℕ) : ℝ) - 1 - N) / 2 := by ring
      rw [hexp, Real.rpow_add zero_lt_two, ← Real.sqrt_eq_rpow]
    have hbase0 : c ⟨(0 : Fin ((N - 1) + 1)).val, by omega⟩ = c 0 := rfl
    have hsub_sum : c 0 + ∑ j ∈ Finset.Icc 1 (N - 1 - (k + 1)),
        (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) j) =
        (c 0 + ∑ j ∈ Finset.Icc 1 (N - (k + 1)),
          (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) j)) -
        (2 : ℝ) ^ ((((N - (k + 1) : ℕ) : ℝ) - 1) / 2) * c ⟨N - (k + 1), by omega⟩ := by
      linarith [hsum_full]
    rw [hbase0, hsub_sum, hexp_pref, mul_sub]
    have ht1 : Real.sqrt 2 * (2 : ℝ) ^ ((((k + 1 : ℕ) : ℝ) - 1 - N) / 2) *
        (c 0 + ∑ j ∈ Finset.Icc 1 (N - (k + 1)),
          (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) j)) =
        Real.sqrt 2 * lam * c ⟨k + 1, by omega⟩ := by
      rw [mul_assoc, hk_full]; ring
    have ht2 : Real.sqrt 2 * (2 : ℝ) ^ ((((k + 1 : ℕ) : ℝ) - 1 - N) / 2) *
        ((2 : ℝ) ^ ((((N - (k + 1) : ℕ) : ℝ) - 1) / 2) * c ⟨N - (k + 1), by omega⟩) =
        c ⟨N - (k + 1), by omega⟩ / Real.sqrt 2 := by
      rw [hcastNk]
      have hcancel : (2 : ℝ) ^ ((((k + 1 : ℕ) : ℝ) - 1 - N) / 2) *
          (2 : ℝ) ^ (((N : ℝ) - ((k + 1 : ℕ) : ℝ) - 1) / 2) = 1 / 2 := by
        rw [← Real.rpow_add zero_lt_two,
          show (((k + 1 : ℕ) : ℝ) - 1 - N) / 2 + ((N : ℝ) - ((k + 1 : ℕ) : ℝ) - 1) / 2 =
            (-1 : ℝ) by ring,
          Real.rpow_neg_one]
        norm_num
      calc Real.sqrt 2 * (2 : ℝ) ^ ((((k + 1 : ℕ) : ℝ) - 1 - N) / 2) *
            ((2 : ℝ) ^ (((N : ℝ) - ((k + 1 : ℕ) : ℝ) - 1) / 2) *
              c ⟨N - (k + 1), by omega⟩) =
            Real.sqrt 2 * ((2 : ℝ) ^ ((((k + 1 : ℕ) : ℝ) - 1 - N) / 2) *
              (2 : ℝ) ^ (((N : ℝ) - ((k + 1 : ℕ) : ℝ) - 1) / 2)) *
              c ⟨N - (k + 1), by omega⟩ := by ring
        _ = Real.sqrt 2 * (1 / 2) * c ⟨N - (k + 1), by omega⟩ := by rw [hcancel]
        _ = c ⟨N - (k + 1), by omega⟩ / Real.sqrt 2 := by
            have h2_sq' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
            field_simp; rw [h2_sq']
    rw [ht1, ht2]

/-- Eigenvector forward recurrence in `μ = (√2 λ)⁻¹`:
`c 1 = c 0 - μ c N` and `c (k + 1) = √2 c k - μ c (N - k)` for `1 ≤ k ≤ N - 1`. -/
theorem eigenvector_recurrence_mu {N : ℕ} {c : Fin (N + 1) → ℝ} {lam : ℝ}
    (hc : levelMatrix N *ᵥ c = lam • c) (hlam : lam ≠ 0) :
    (∀ (hN : 1 ≤ N),
      c ⟨1, by omega⟩ = c 0 - (Real.sqrt 2 * lam)⁻¹ * c ⟨N, Nat.lt_succ_self N⟩) ∧
    (∀ (k : ℕ) (hk1 : 1 ≤ k) (hkN : k + 1 ≤ N),
      c ⟨k + 1, Nat.lt_succ_of_le hkN⟩ =
        Real.sqrt 2 * c ⟨k, by omega⟩ - (Real.sqrt 2 * lam)⁻¹ * c ⟨N - k, by omega⟩) := by
  have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have h2_ne : Real.sqrt 2 ≠ 0 := h2_pos.ne'
  refine ⟨fun hN ↦ ?_, fun k hk1 hkN ↦ ?_⟩
  · have h0 := congrFun hc 0
    have h1 := congrFun hc ⟨1, by omega⟩
    simp only [Pi.smul_apply, smul_eq_mul, levelMatrix_mulVec_apply, Fin.val_zero,
      levelExponent_zero, Nat.sub_zero, levelExponent_of_pos N 1 (le_refl 1), Nat.cast_one] at h0 h1
    have hexp1 : ((1 : ℝ) - 1 - (N : ℝ)) / 2 = -(N : ℝ) / 2 := by ring
    rw [hexp1] at h1
    have hsum0 : ∑ j ∈ Finset.Icc 1 N,
        (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) j) =
        (∑ j ∈ Finset.Icc 1 (N - 1),
          (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) j)) +
        (2 : ℝ) ^ (((N : ℝ) - 1) / 2) * c ⟨N, Nat.lt_succ_self N⟩ := by
      conv_lhs => arg 1; rw [show N = (N - 1) + 1 by omega]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ (N - 1) + 1),
        show (N - 1) + 1 = N by omega, fin_ofNat_eq_mk (le_refl N)]
    rw [hsum0] at h0
    have h0' : (2 : ℝ) ^ (-(N : ℝ) / 2) *
        (c 0 + ∑ j ∈ Finset.Icc 1 (N - 1),
          (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) j)) =
        lam * c 0 - (2 : ℝ) ^ (-(N : ℝ) / 2) *
          ((2 : ℝ) ^ (((N : ℝ) - 1) / 2) * c ⟨N, Nat.lt_succ_self N⟩) := by
      linarith [h0]
    rw [h0'] at h1
    have hcancel : (2 : ℝ) ^ (-(N : ℝ) / 2) *
        ((2 : ℝ) ^ (((N : ℝ) - 1) / 2) * c ⟨N, Nat.lt_succ_self N⟩) =
        (Real.sqrt 2)⁻¹ * c ⟨N, Nat.lt_succ_self N⟩ := by
      rw [← mul_assoc, ← Real.rpow_add zero_lt_two,
        show -(N : ℝ) / 2 + ((N : ℝ) - 1) / 2 = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    apply mul_left_cancel₀ hlam
    calc lam * c ⟨1, by omega⟩ =
          lam * c 0 - (Real.sqrt 2)⁻¹ * c ⟨N, Nat.lt_succ_self N⟩ := by linarith [h1, hcancel]
      _ = lam * (c 0 - (Real.sqrt 2 * lam)⁻¹ * c ⟨N, Nat.lt_succ_self N⟩) := by
          field_simp
  · have hk := congrFun hc ⟨k, by omega⟩
    have hk_next := congrFun hc ⟨k + 1, Nat.lt_succ_of_le hkN⟩
    simp only [Pi.smul_apply, smul_eq_mul, levelMatrix_mulVec_apply,
      levelExponent_of_pos N k hk1, levelExponent_of_pos N (k + 1) (by omega)] at hk hk_next
    have hNk : N - k = (N - (k + 1)) + 1 := by omega
    rw [hNk, Finset.sum_Icc_succ_top (by omega : 1 ≤ (N - (k + 1)) + 1), ← hNk,
      fin_ofNat_eq_mk (by omega : N - k ≤ N)] at hk
    have hexp_next : (((k + 1 : ℕ) : ℝ) - 1 - N) / 2 =
        (1 / 2 : ℝ) + ((k : ℝ) - 1 - N) / 2 := by push_cast; ring
    rw [hexp_next, Real.rpow_add zero_lt_two, ← Real.sqrt_eq_rpow] at hk_next
    have hcastNk : ((N - k : ℕ) : ℝ) = (N : ℝ) - k := Nat.cast_sub (by omega)
    have hcancel : Real.sqrt 2 * (2 : ℝ) ^ (((k : ℝ) - 1 - N) / 2) *
        ((2 : ℝ) ^ ((((N - k : ℕ) : ℝ) - 1) / 2) * c ⟨N - k, by omega⟩) =
        (Real.sqrt 2)⁻¹ * c ⟨N - k, by omega⟩ := by
      rw [hcastNk, ← mul_assoc, mul_assoc (Real.sqrt 2), ← Real.rpow_add zero_lt_two,
        show ((k : ℝ) - 1 - N) / 2 + ((N : ℝ) - k - 1) / 2 = (-1 : ℝ) by ring,
        Real.rpow_neg_one]
      have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      field_simp; rw [h2_sq]
    apply mul_left_cancel₀ hlam
    have hk_mul := congrArg (Real.sqrt 2 * ·) hk
    calc lam * c ⟨k + 1, Nat.lt_succ_of_le hkN⟩ =
          Real.sqrt 2 * (2 : ℝ) ^ (((k : ℝ) - 1 - N) / 2) *
            (c 0 + ∑ j ∈ Finset.Icc 1 (N - (k + 1)),
              (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) j)) := hk_next.symm
      _ = Real.sqrt 2 * (lam * c ⟨k, by omega⟩) - (Real.sqrt 2)⁻¹ * c ⟨N - k, by omega⟩ := by
          linarith [hk_mul, hcancel]
      _ = lam * (Real.sqrt 2 * c ⟨k, by omega⟩ -
            (Real.sqrt 2 * lam)⁻¹ * c ⟨N - k, by omega⟩) := by
          field_simp

private theorem eigenvector_backward_recurrence {N : ℕ} {c : Fin (N + 1) → ℝ} {lam : ℝ}
    (hc : levelMatrix N *ᵥ c = lam • c) (hlam : lam ≠ 0) {k : ℕ} (hkN : k + 1 < N) :
    c ⟨N - (k + 1), by omega⟩ =
      (Real.sqrt 2)⁻¹ * (c ⟨N - k, by omega⟩ + (Real.sqrt 2 * lam)⁻¹ * c ⟨k + 1, by omega⟩) := by
  have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have h2_ne : Real.sqrt 2 ≠ 0 := h2_pos.ne'
  have h2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have h1 := congrFun hc ⟨N - k, by omega⟩
  have h2 := congrFun hc ⟨N - (k + 1), by omega⟩
  simp only [Pi.smul_apply, smul_eq_mul, levelMatrix_mulVec_apply,
    levelExponent_of_pos N (N - k) (by omega),
    levelExponent_of_pos N (N - (k + 1)) (by omega)] at h1 h2
  have hsub1 : N - (N - k) = k := by omega
  have hsub2 : N - (N - (k + 1)) = k + 1 := by omega
  rw [hsub1] at h1
  rw [hsub2, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
    fin_ofNat_eq_mk (by omega : k + 1 ≤ N)] at h2
  have hcast1 : ((N - k : ℕ) : ℝ) = (N : ℝ) - k := Nat.cast_sub (by omega)
  have hcast2 : ((N - (k + 1) : ℕ) : ℝ) = (N : ℝ) - k - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast1] at h1
  rw [hcast2] at h2
  have hexp2 : ((N : ℝ) - k - 1 - 1 - N) / 2 =
      -(1 / 2 : ℝ) + ((N : ℝ) - k - 1 - N) / 2 := by ring
  rw [hexp2, Real.rpow_add zero_lt_two, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow] at h2
  have hcancel : (Real.sqrt 2)⁻¹ * (2 : ℝ) ^ (((N : ℝ) - k - 1 - N) / 2) *
      ((2 : ℝ) ^ ((((k + 1 : ℕ) : ℝ) - 1) / 2) * c ⟨k + 1, by omega⟩) =
      (1 / 2) * c ⟨k + 1, by omega⟩ := by
    rw [← mul_assoc, mul_assoc (Real.sqrt 2)⁻¹, ← Real.rpow_add zero_lt_two,
      show ((N : ℝ) - k - 1 - N) / 2 + (((k + 1 : ℕ) : ℝ) - 1) / 2 = -(1 / 2 : ℝ) by
        push_cast; ring,
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← mul_inv, h2_sq]
    norm_num
  apply mul_left_cancel₀ hlam
  calc lam * c ⟨N - (k + 1), by omega⟩ =
        (Real.sqrt 2)⁻¹ * (2 : ℝ) ^ (((N : ℝ) - k - 1 - N) / 2) *
          (c 0 + ∑ j ∈ Finset.Icc 1 k,
            (2 : ℝ) ^ (((j : ℝ) - 1) / 2) * c (Fin.ofNat (N + 1) j)) +
          (1 / 2) * c ⟨k + 1, by omega⟩ := by
        rw [← h2, ← hcancel]; ring
    _ = (Real.sqrt 2)⁻¹ * (lam * c ⟨N - k, by omega⟩) + (1 / 2) * c ⟨k + 1, by omega⟩ := by
        rw [mul_assoc, h1]
    _ = lam * ((Real.sqrt 2)⁻¹ *
          (c ⟨N - k, by omega⟩ + (Real.sqrt 2 * lam)⁻¹ * c ⟨k + 1, by omega⟩)) := by
        have hterm1 : (Real.sqrt 2)⁻¹ * (lam * c ⟨N - k, by omega⟩) =
            lam * ((Real.sqrt 2)⁻¹ * c ⟨N - k, by omega⟩) := by ring
        have hterm2 : lam * ((Real.sqrt 2)⁻¹ * ((Real.sqrt 2 * lam)⁻¹ * c ⟨k + 1, by omega⟩)) =
            (1 / 2) * c ⟨k + 1, by omega⟩ := by
          rw [mul_inv, mul_comm (Real.sqrt 2)⁻¹ lam⁻¹]
          calc lam * ((Real.sqrt 2)⁻¹ * (lam⁻¹ * (Real.sqrt 2)⁻¹ * c ⟨k + 1, by omega⟩)) =
                (lam * lam⁻¹) * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * c ⟨k + 1, by omega⟩ := by
                  ring
            _ = 1 * (2 : ℝ)⁻¹ * c ⟨k + 1, by omega⟩ := by
                rw [mul_inv_cancel₀ hlam, ← mul_inv, h2_sq]
            _ = (1 / 2) * c ⟨k + 1, by omega⟩ := by ring
        rw [hterm1, ← hterm2, ← mul_add]; ring

private noncomputable def levelPolyCoeffPair : ℕ → ℕ → ℝ × ℝ
  | 0, l => (if l = 0 then 1 else 0, if l = 0 then 1 else 0)
  | 1, l =>
    let c1 := if l = 0 then 1 else if l = 1 then -1 else 0
    let d0 := if l = 0 then 1 else 0
    (c1, (Real.sqrt 2)⁻¹ * (d0 + c1))
  | k + 2, l =>
    let cPrev := (levelPolyCoeffPair (k + 1) l).1
    let dPrev := (levelPolyCoeffPair (k + 1) l).2
    let dPrevShift := if l = 0 then 0 else (levelPolyCoeffPair (k + 1) (l - 1)).2
    let cNext := Real.sqrt 2 * cPrev - dPrevShift
    let dNext := (Real.sqrt 2)⁻¹ * (dPrev + cNext)
    (cNext, dNext)

/-- Polynomial expansion coefficients `c_{k, l}` in `c_k = c_0 ∑_{l=0}^k c_{k, l} μ^{2l}`. -/
noncomputable def levelPolyCoeffC (k l : ℕ) : ℝ :=
  (levelPolyCoeffPair k l).1

/-- Polynomial expansion coefficients `d_{k, l}` in `c_{N-k} = c_0 ∑_{l=0}^k d_{k, l} μ^{2l+1}`. -/
noncomputable def levelPolyCoeffD (k l : ℕ) : ℝ :=
  (levelPolyCoeffPair k l).2

/-- Base values `c_{0, l}` (`1` for `l = 0`, `0` otherwise). -/
@[simp, grind =]
theorem levelPolyCoeffC_zero (l : ℕ) : levelPolyCoeffC 0 l = if l = 0 then 1 else 0 := by
  rw [levelPolyCoeffC, levelPolyCoeffPair]

/-- Base values `d_{0, l}` (`1` for `l = 0`, `0` otherwise). -/
@[simp, grind =]
theorem levelPolyCoeffD_zero (l : ℕ) : levelPolyCoeffD 0 l = if l = 0 then 1 else 0 := by
  rw [levelPolyCoeffD, levelPolyCoeffPair]

/-- First-level values `c_{1, l}` (`1` at `l = 0`, `-1` at `l = 1`, `0` otherwise). -/
@[simp, grind =]
theorem levelPolyCoeffC_one (l : ℕ) :
    levelPolyCoeffC 1 l = if l = 0 then 1 else if l = 1 then -1 else 0 := by
  rw [levelPolyCoeffC, levelPolyCoeffPair]

/-- Recursive step for `c_{k+1, l}` (`k ≥ 1`). -/
theorem levelPolyCoeffC_succ {k : ℕ} (hk : 1 ≤ k) (l : ℕ) :
    levelPolyCoeffC (k + 1) l =
      Real.sqrt 2 * levelPolyCoeffC k l - if l = 0 then 0 else levelPolyCoeffD k (l - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [levelPolyCoeffC, levelPolyCoeffPair, levelPolyCoeffC, levelPolyCoeffD]

/-- Recursive step for `d_{k+1, l}` (`k ≥ 0`). -/
theorem levelPolyCoeffD_succ (k l : ℕ) :
    levelPolyCoeffD (k + 1) l =
      (Real.sqrt 2)⁻¹ * (levelPolyCoeffD k l + levelPolyCoeffC (k + 1) l) := by
  cases k <;> simp only [levelPolyCoeffD, levelPolyCoeffC, levelPolyCoeffPair]

private theorem levelPolyCoeff_support :
    ∀ (k l : ℕ), k < l → levelPolyCoeffC k l = 0 ∧ levelPolyCoeffD k l = 0
  | 0, l, hl => by
    have hl0 : l ≠ 0 := by omega
    simp [levelPolyCoeffC_zero, levelPolyCoeffD_zero, hl0]
  | 1, l, hl => by
    have hl0 : l ≠ 0 := by omega
    have hl1 : l ≠ 1 := by omega
    have hc1 : levelPolyCoeffC 1 l = 0 := by simp [levelPolyCoeffC_one, hl0, hl1]
    refine ⟨hc1, ?_⟩
    rw [levelPolyCoeffD_succ 0 l, levelPolyCoeffD_zero,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hl0 h)), hc1]
    ring
  | k + 2, l, hl => by
    have ih1 := levelPolyCoeff_support (k + 1) l (by omega)
    have ih2 : (if l = 0 then 0 else levelPolyCoeffD (k + 1) (l - 1)) = 0 := by
      split_ifs with hl0
      · rfl
      · exact (levelPolyCoeff_support (k + 1) (l - 1) (by omega)).2
    have hc : levelPolyCoeffC (k + 2) l = 0 := by
      rw [levelPolyCoeffC_succ (by omega : 1 ≤ k + 1) l, ih1.1, ih2]; ring
    refine ⟨hc, ?_⟩
    rw [levelPolyCoeffD_succ (k + 1) l, ih1.2, hc]; ring

/-- Polynomial expansion of eigenvector coordinates `c_k` (`k ≤ N`) and `c_{N-k}` (`k < N`)
in powers of `μ = (√2 λ)⁻¹`. -/
theorem eigenvector_poly_expansion {N : ℕ} (hN : 1 ≤ N) {c : Fin (N + 1) → ℝ} {lam : ℝ}
    (hc : levelMatrix N *ᵥ c = lam • c) (hlam : lam ≠ 0) :
    (∀ (k : ℕ) (hk : k ≤ N),
      c ⟨k, Nat.lt_succ_of_le hk⟩ =
        c 0 * ∑ l ∈ Finset.range (k + 1),
          levelPolyCoeffC k l * ((Real.sqrt 2 * lam)⁻¹) ^ (2 * l)) ∧
    (∀ (k : ℕ) (hk : k < N),
      c ⟨N - k, by omega⟩ =
        c 0 * ∑ l ∈ Finset.range (k + 1),
          levelPolyCoeffD k l * ((Real.sqrt 2 * lam)⁻¹) ^ (2 * l + 1)) := by
  set mu : ℝ := (Real.sqrt 2 * lam)⁻¹
  have hrec := eigenvector_recurrence_mu hc hlam
  have hmain : ∀ k : ℕ,
      (∀ hk : k ≤ N, c ⟨k, Nat.lt_succ_of_le hk⟩ =
        c 0 * ∑ l ∈ Finset.range (k + 1), levelPolyCoeffC k l * mu ^ (2 * l)) ∧
      (∀ hk : k < N, c ⟨N - k, by omega⟩ =
        c 0 * ∑ l ∈ Finset.range (k + 1), levelPolyCoeffD k l * mu ^ (2 * l + 1)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
      · simp
      · have hlast := eigenvector_last_eq_mu hN hc hlam
        have hN_eq : (⟨N - 0, by omega⟩ : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ := by
          ext; simp
        rw [hN_eq, hlast]
        simp [mu]; ring
    | succ k ih =>
      have hc_succ : ∀ hk : k + 1 ≤ N, c ⟨k + 1, Nat.lt_succ_of_le hk⟩ =
          c 0 * ∑ l ∈ Finset.range (k + 2), levelPolyCoeffC (k + 1) l * mu ^ (2 * l) := by
        intro hk
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · have hN0 : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)) = ⟨N - 0, by omega⟩ := by
            ext; simp
          rw [hrec.1 hN, hN0, ih.2 hN]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, levelPolyCoeffC_one,
            levelPolyCoeffD_zero, ↓reduceIte, Nat.reduceEqDiff, mul_zero, mul_one,
            pow_zero, pow_one]
          ring
        · have hmu_eq : (Real.sqrt 2 * lam)⁻¹ = mu := rfl
          rw [hrec.2 k hkpos hk, hmu_eq, ih.1 (by omega), ih.2 (by omega)]
          rw [Finset.sum_range_succ (fun l ↦ levelPolyCoeffC (k + 1) l * mu ^ (2 * l)) (k + 1)]
          have htop : levelPolyCoeffC (k + 1) (k + 1) * mu ^ (2 * (k + 1)) =
              -levelPolyCoeffD k k * mu ^ (2 * (k + 1)) := by
            rw [levelPolyCoeffC_succ hkpos (k + 1),
              (levelPolyCoeff_support k (k + 1) (Nat.lt_succ_self k)).1]
            simp
          rw [htop, Finset.sum_range_succ' (fun l ↦ levelPolyCoeffC (k + 1) l * mu ^ (2 * l)) k]
          have h0_term : levelPolyCoeffC (k + 1) 0 * mu ^ (2 * 0) =
              Real.sqrt 2 * (levelPolyCoeffC k 0 * mu ^ (2 * 0)) := by
            rw [levelPolyCoeffC_succ hkpos 0]; simp
          have hmid_term : ∑ l ∈ Finset.range k,
              levelPolyCoeffC (k + 1) (l + 1) * mu ^ (2 * (l + 1)) =
              ∑ l ∈ Finset.range k, Real.sqrt 2 * (levelPolyCoeffC k (l + 1) * mu ^ (2 * (l + 1))) -
              ∑ l ∈ Finset.range k, levelPolyCoeffD k l * mu ^ (2 * (l + 1)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            have hne : l + 1 ≠ 0 := Nat.succ_ne_zero l
            rw [levelPolyCoeffC_succ hkpos (l + 1),
              ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), Nat.add_sub_cancel]
            ring
          rw [h0_term, hmid_term,
            Finset.sum_range_succ' (fun l ↦ levelPolyCoeffC k l * mu ^ (2 * l)) k,
            Finset.sum_range_succ (fun l ↦ levelPolyCoeffD k l * mu ^ (2 * l + 1)) k]
          have hshift_sum : ∑ l ∈ Finset.range k, levelPolyCoeffD k l * mu ^ (2 * (l + 1)) =
              mu * ∑ l ∈ Finset.range k, levelPolyCoeffD k l * mu ^ (2 * l + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [show 2 * (l + 1) = (2 * l + 1) + 1 by ring, pow_succ']; ring
          have htop_shift : -levelPolyCoeffD k k * mu ^ (2 * (k + 1)) =
              -(mu * (levelPolyCoeffD k k * mu ^ (2 * k + 1))) := by
            rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ']; ring
          have hpull : ∑ x ∈ Finset.range k,
              Real.sqrt 2 * (levelPolyCoeffC k (x + 1) * mu ^ (2 * (x + 1))) =
              Real.sqrt 2 * ∑ x ∈ Finset.range k,
                levelPolyCoeffC k (x + 1) * mu ^ (2 * (x + 1)) := by
            rw [Finset.mul_sum]
          rw [hshift_sum, htop_shift, hpull]
          ring
      refine ⟨hc_succ, fun hk ↦ ?_⟩
      rw [eigenvector_backward_recurrence hc hlam hk, ih.2 (by omega), hc_succ (by omega)]
      have hd_pad : ∑ l ∈ Finset.range (k + 1), levelPolyCoeffD k l * mu ^ (2 * l + 1) =
          ∑ l ∈ Finset.range (k + 2), levelPolyCoeffD k l * mu ^ (2 * l + 1) := by
        rw [Finset.sum_range_succ (fun l ↦ levelPolyCoeffD k l * mu ^ (2 * l + 1)) (k + 1),
          (levelPolyCoeff_support k (k + 1) (Nat.lt_succ_self k)).2, zero_mul, add_zero]
      rw [hd_pad]
      have hmul_sum : mu * ∑ l ∈ Finset.range (k + 2), levelPolyCoeffC (k + 1) l * mu ^ (2 * l) =
          ∑ l ∈ Finset.range (k + 2), levelPolyCoeffC (k + 1) l * mu ^ (2 * l + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [pow_succ']; ring
      have hmu_eq : (Real.sqrt 2 * lam)⁻¹ = mu := rfl
      calc (Real.sqrt 2)⁻¹ *
            (c 0 * ∑ l ∈ Finset.range (k + 2), levelPolyCoeffD k l * mu ^ (2 * l + 1) +
              (Real.sqrt 2 * lam)⁻¹ *
                (c 0 * ∑ l ∈ Finset.range (k + 2), levelPolyCoeffC (k + 1) l * mu ^ (2 * l))) =
            c 0 * ((Real.sqrt 2)⁻¹ *
              (∑ l ∈ Finset.range (k + 2), levelPolyCoeffD k l * mu ^ (2 * l + 1) +
                mu * ∑ l ∈ Finset.range (k + 2), levelPolyCoeffC (k + 1) l * mu ^ (2 * l))) := by
            rw [hmu_eq]; ring
        _ = c 0 * ∑ l ∈ Finset.range (k + 2), levelPolyCoeffD (k + 1) l * mu ^ (2 * l + 1) := by
            rw [hmul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [levelPolyCoeffD_succ k l]; ring
  exact ⟨fun k hk ↦ (hmain k).1 hk, fun k hk ↦ (hmain k).2 hk⟩

end Papers.arxiv_2602_17627
