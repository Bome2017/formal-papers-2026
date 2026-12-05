module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Grimmer, Sunghyeon Jo, Chanwoo
   Park, "On Minimax Optimality and Uniqueness of Fixed-Step First-Order Methods for Smooth
   Convex Optimization", arXiv:2609.07671, https://arxiv.org/abs/2609.07671. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07671.MMatrixFactor

import Mathlib.Tactic.Positivity

/-!
# Singular $M$-Matrix Inverse-Entry Bounds and Upper-Triangular Linear Systems

Quadratic-form decompositions, kernel/range symmetry, inverse-entry comparison bounds (including
principal submatrices), and canonical/dominated backward-substitution solvers for upper-triangular
factors of singular $M$-matrices from `arXiv:2609.07671`:

1. **Quadratic form and kernel/range symmetry**: sum-of-squares decomposition of `xᵀ (sym A) x`,
   nonnegativity of `xᵀ A x`, and equalities `ker A = ker Aᵀ` and `range A = range Aᵀ` for
   matrices with nonpositive off-diagonal entries and nonnegative row and column sums.
2. **Inverse-entry comparison bounds**: whenever `A * u = e_i` and `A * v = e_j` are solvable,
   `0 ≤ u j ≤ min (u i) (v j)`, together with corollaries for arbitrary principal submatrices and
   trailing principal blocks `A_{i:N, i:N}`.
3. **Upper-triangular linear system solvers**: zero-column propagation at vanishing diagonal
   entries, backward-substitution nonnegativity and uniqueness, canonical nonnegative backward
   substitution for `v ∈ range T`, and dominated backward substitution for `0 ≤ v ≤ T * y`
   (including `T * b = e_N` with `0 ≤ b ≤ 1`).

## Main declarations

* `Papers.arxiv_2609_07671.dotProduct_symMatrix_mulVec_eq`,
  `Papers.arxiv_2609_07671.dotProduct_mulVec_nonneg`,
  `Papers.arxiv_2609_07671.ker_mulVecLin_eq_ker_transpose`,
  `Papers.arxiv_2609_07671.range_mulVecLin_eq_range_transpose`.
* `Papers.arxiv_2609_07671.mulVec_eq_single_bound`,
  `Papers.arxiv_2609_07671.ker_submatrix_principal_eq_ker_transpose`,
  `Papers.arxiv_2609_07671.range_submatrix_principal_eq_range_transpose`,
  `Papers.arxiv_2609_07671.mulVec_submatrix_principal_eq_single_bound`,
  `Papers.arxiv_2609_07671.mulVec_submatrix_Ici_eq_single_bound`.
* `Papers.arxiv_2609_07671.col_eq_zero_of_colSum_nonneg`,
  `Papers.arxiv_2609_07671.col_eq_zero_of_diag_eq_zero`,
  `Papers.arxiv_2609_07671.nonneg_of_isUpperTriangular_mulVec_nonneg`,
  `Papers.arxiv_2609_07671.mulVec_eq_unique_of_diag_zero`,
  `Papers.arxiv_2609_07671.exists_unique_mulVec_eq_of_mem_range`,
  `Papers.arxiv_2609_07671.exists_mulVec_eq_of_le_mulVec`,
  `Papers.arxiv_2609_07671.exists_mulVec_eq_stdBasis_last_of_le`.

## Source correspondence

Formalizes inverse-entry bounds and upper-triangular backward-substitution lemmas from
`arXiv:2609.07671`:
* `contents/preliminaries.tex` and
  `appendix/matrix_factorizations.tex`: `dotProduct_symMatrix_mulVec_eq`,
  `dotProduct_mulVec_nonneg`, `ker_mulVecLin_eq_ker_transpose`,
  `range_mulVecLin_eq_range_transpose`, `mulVec_eq_single_bound`,
  `mulVec_submatrix_principal_eq_single_bound`, `mulVec_submatrix_Ici_eq_single_bound`.
* `contents/ogm.tex`,
  `contents/ogmg.tex`, and
  `contents/lemniscate.tex`:
  `col_eq_zero_of_diag_eq_zero`, `exists_unique_mulVec_eq_of_mem_range`,
  `exists_mulVec_eq_stdBasis_last_of_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07671

open Matrix

/-! ### 1. Quadratic form, kernel/range symmetry, and inverse-entry bounds -/

section InverseBound

variable {ι : Type*} [Fintype ι]

/-- Quadratic-form decomposition of `symMatrix A` into a weighted sum of squares plus a weighted
sum of squared pairwise differences. -/
theorem dotProduct_symMatrix_mulVec_eq [DecidableEq ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    dotProduct x ((symMatrix A).mulVec x) =
      ∑ i, (∑ j, symMatrix A i j) * x i ^ 2 +
        (1 / 2 : ℝ) *
          ∑ i, ∑ j, (if i ≠ j then -symMatrix A i j else 0) * (x i - x j) ^ 2 := by
  let H := symMatrix A
  have hHsym : ∀ i j, H i j = H j i := fun i j ↦ (symMatrix_isSymm A).apply j i
  have hite : ∀ i j,
      (if i ≠ j then -H i j else 0) * (x i - x j) ^ 2 = -H i j * (x i - x j) ^ 2 := by
    intro i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hexpand :
      ∑ i, ∑ j, (if i ≠ j then -H i j else 0) * (x i - x j) ^ 2 =
        -(∑ i, ∑ j, H i j * x i ^ 2) + 2 * (∑ i, ∑ j, H i j * x i * x j) -
          (∑ i, ∑ j, H i j * x j ^ 2) := by
    simp_rw [hite]
    have hterm : ∀ i j,
        -H i j * (x i - x j) ^ 2 =
          -(H i j * x i ^ 2) + 2 * (H i j * x i * x j) - H i j * x j ^ 2 := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
  have hswap : ∑ i, ∑ j, H i j * x j ^ 2 = ∑ i, ∑ j, H i j * x i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hHsym j i]
  have hquad : dotProduct x (H.mulVec x) = ∑ i, ∑ j, H i j * x i * x j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrow : ∑ i, (∑ j, H i j) * x i ^ 2 = ∑ i, ∑ j, H i j * x i ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
  change dotProduct x (H.mulVec x) =
    ∑ i, (∑ j, H i j) * x i ^ 2 +
      (1 / 2 : ℝ) * ∑ i, ∑ j, (if i ≠ j then -H i j else 0) * (x i - x j) ^ 2
  rw [hexpand, hswap, hquad, hrow]
  ring

/-- A matrix with nonpositive off-diagonal entries and nonnegative row and column sums has a
nonnegative quadratic form. -/
theorem dotProduct_mulVec_nonneg {A : Matrix ι ι ℝ}
    (hOff : HasNonposOffDiag A) (hSum : IsRowColSumNonneg A) (x : ι → ℝ) :
    0 ≤ dotProduct x (A.mulVec x) := by
  classical
  rw [← dotProduct_symMatrix_mulVec, dotProduct_symMatrix_mulVec_eq]
  have hHOff := hasNonposOffDiag_iff.mp hOff.symMatrix
  have hHRow := (isRowColSumNonneg_iff.mp hSum.symMatrix).1
  have h1 : 0 ≤ ∑ i, (∑ j, symMatrix A i j) * x i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hHRow i) (sq_nonneg _)
  have h2 : 0 ≤ ∑ i, ∑ j, (if i ≠ j then -symMatrix A i j else 0) * (x i - x j) ^ 2 := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    refine mul_nonneg ?_ (sq_nonneg _)
    split_ifs with h
    · linarith [hHOff i j h]
    · exact le_rfl
  linarith

private theorem mulVec_eq_zero_of_dotProduct_eq_zero {A : Matrix ι ι ℝ}
    (hOff : HasNonposOffDiag A) (hSum : IsRowColSumNonneg A) {x : ι → ℝ}
    (hx : dotProduct x (A.mulVec x) = 0) : A.mulVec x = 0 := by
  classical
  have hOffA := hasNonposOffDiag_iff.mp hOff
  obtain ⟨hRowA, hColA⟩ := isRowColSumNonneg_iff.mp hSum
  have hHOff := hasNonposOffDiag_iff.mp hOff.symMatrix
  have hHRow := (isRowColSumNonneg_iff.mp hSum.symMatrix).1
  rw [← dotProduct_symMatrix_mulVec, dotProduct_symMatrix_mulVec_eq] at hx
  have hterm1_nonneg : ∀ i, 0 ≤ (∑ j, symMatrix A i j) * x i ^ 2 :=
    fun i ↦ mul_nonneg (hHRow i) (sq_nonneg _)
  have hterm2_nonneg : ∀ i j,
      0 ≤ (if i ≠ j then -symMatrix A i j else 0) * (x i - x j) ^ 2 := by
    intro i j
    refine mul_nonneg ?_ (sq_nonneg _)
    split_ifs with h
    · linarith [hHOff i j h]
    · exact le_rfl
  have hsum1_nonneg : 0 ≤ ∑ i, (∑ j, symMatrix A i j) * x i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ hterm1_nonneg i
  have hsum2_nonneg :
      0 ≤ ∑ i, ∑ j, (if i ≠ j then -symMatrix A i j else 0) * (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm2_nonneg i j
  have hsum1_zero : ∑ i, (∑ j, symMatrix A i j) * x i ^ 2 = 0 := by linarith
  have hsum2_zero :
      ∑ i, ∑ j, (if i ≠ j then -symMatrix A i j else 0) * (x i - x j) ^ 2 = 0 := by linarith
  have hdiag_zero : ∀ i, (∑ j, symMatrix A i j) * x i ^ 2 = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hterm1_nonneg k)).mp hsum1_zero i
      (Finset.mem_univ i)
  have hedge_zero : ∀ i j, i ≠ j → (-symMatrix A i j) * (x i - x j) ^ 2 = 0 := by
    intro i j hij
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hterm2_nonneg k l)).mp hsum2_zero i
      (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ ↦ hterm2_nonneg i l)).mp hi j (Finset.mem_univ j)
    rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hij h)] at hj
  ext i
  simp only [Pi.zero_apply, mulVec, dotProduct]
  have hsplit : ∑ j, A i j * x j = (∑ j, A i j) * x i + ∑ j, A i j * (x j - x i) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit]
  have hfirst : (∑ j, A i j) * x i = 0 := by
    by_cases hxi : x i = 0
    · simp [hxi]
    · have hHrow : ∑ j, symMatrix A i j = 0 :=
        (mul_eq_zero.mp (hdiag_zero i)).resolve_right (pow_ne_zero 2 hxi)
      have hsum_eq : (∑ j, A i j) + ∑ j, A j i = 0 := by
        simp only [symMatrix_apply, ← Finset.sum_div, Finset.sum_add_distrib] at hHrow
        linarith
      have hrow0 : ∑ j, A i j = 0 := by linarith [hRowA i, hColA i]
      simp [hrow0]
  have hsecond : ∑ j, A i j * (x j - x i) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hxeq : x j = x i
      · simp [hxeq]
      · have hdiff : (x i - x j) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hxeq))
        have hH0 : symMatrix A i j = 0 := by
          have := (mul_eq_zero.mp (hedge_zero i j hij)).resolve_right hdiff
          linarith
        rw [symMatrix_apply] at hH0
        have hA0 : A i j = 0 := by linarith [hOffA i j hij, hOffA j i (Ne.symm hij)]
        simp [hA0]
  rw [hfirst, hsecond, add_zero]

/-- For a matrix with nonpositive off-diagonal entries and nonnegative row and column sums, the
right kernel equals the left kernel (`ker A = ker Aᵀ`). -/
theorem ker_mulVecLin_eq_ker_transpose {A : Matrix ι ι ℝ}
    (hOff : HasNonposOffDiag A) (hSum : IsRowColSumNonneg A) :
    LinearMap.ker A.mulVecLin = LinearMap.ker Aᵀ.mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  constructor
  · intro hx
    have hq : dotProduct x (Aᵀ.mulVec x) = 0 := by
      rw [dotProduct_transpose_mulVec, hx, dotProduct_zero]
    exact mulVec_eq_zero_of_dotProduct_eq_zero hOff.transpose hSum.transpose hq
  · intro hx
    have hq : dotProduct x (A.mulVec x) = 0 := by
      rw [← dotProduct_transpose_mulVec, hx, dotProduct_zero]
    exact mulVec_eq_zero_of_dotProduct_eq_zero hOff hSum hq

/-- For a matrix with nonpositive off-diagonal entries and nonnegative row and column sums, the
column space equals the row space (`range A = range Aᵀ`). -/
theorem range_mulVecLin_eq_range_transpose {A : Matrix ι ι ℝ}
    (hOff : HasNonposOffDiag A) (hSum : IsRowColSumNonneg A) :
    LinearMap.range A.mulVecLin = LinearMap.range Aᵀ.mulVecLin := by
  let K : Submodule ℝ (ι → ℝ) := LinearMap.ker A.mulVecLin
  have hK : K = LinearMap.ker Aᵀ.mulVecLin := ker_mulVecLin_eq_ker_transpose hOff hSum
  let Korth : Submodule ℝ (ι → ℝ) :=
    { carrier := {y | ∀ z ∈ K, dotProduct z y = 0}
      zero_mem' := fun z _ ↦ dotProduct_zero z
      add_mem' := fun ha hb z hz ↦ by rw [dotProduct_add, ha z hz, hb z hz, add_zero]
      smul_mem' := fun c _ ha z hz ↦ by rw [dotProduct_smul, ha z hz, smul_zero] }
  have hdisj : K ⊓ Korth = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hzz : dotProduct z z = 0 := hz.2 z hz.1
    rw [Submodule.mem_bot]
    ext i
    have hsum : ∑ k, z k * z k = 0 := hzz
    have hi : z i * z i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_self_nonneg (z k))).mp hsum i
        (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  have hdim_le : Module.finrank ℝ K + Module.finrank ℝ Korth ≤ Module.finrank ℝ (ι → ℝ) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq K Korth
    rw [hdisj, finrank_bot, add_zero] at h1
    rw [← h1]
    exact Submodule.finrank_le (K ⊔ Korth)
  have hrange_eq : ∀ {M : Matrix ι ι ℝ},
      LinearMap.ker M.mulVecLin = K → LinearMap.ker Mᵀ.mulVecLin = K →
      LinearMap.range M.mulVecLin = Korth := by
    intro M hMK hMtK
    have hle : LinearMap.range M.mulVecLin ≤ Korth := by
      rintro y ⟨x, rfl⟩ z hz
      rw [← hMtK, LinearMap.mem_ker, mulVecLin_apply] at hz
      calc
        dotProduct z (M.mulVec x) = dotProduct (z ᵥ* M) x := dotProduct_mulVec z M x
        _ = dotProduct (Mᵀ.mulVec z) x := by rw [← mulVec_transpose]
        _ = 0 := by rw [hz, zero_dotProduct]
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [hMK] at hrn
    exact Submodule.eq_of_le_of_finrank_le hle (by omega)
  rw [hrange_eq rfl hK.symm, hrange_eq hK.symm (by rw [transpose_transpose])]

private theorem dotProduct_mulVec_nonpos_of_disjoint {A : Matrix ι ι ℝ}
    (hOff : HasNonposOffDiag A) {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hdisj : ∀ i, a i * b i = 0) :
    dotProduct a (A.mulVec b) ≤ 0 := by
  classical
  have hOffA := hasNonposOffDiag_iff.mp hOff
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    have h0 : a i * (A i i * b i) = (a i * b i) * A i i := by ring
    rw [h0, hdisj i, zero_mul]
  · have hab : 0 ≤ a i * b j := mul_nonneg (ha i) (hb j)
    have h1 : a i * (A i j * b j) = (a i * b j) * A i j := by ring
    rw [h1]
    exact mul_nonpos_of_nonneg_of_nonpos hab (hOffA i j hij)

private theorem nonneg_of_mulVec_eq_single [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hOff : HasNonposOffDiag A) (hSum : IsRowColSumNonneg A)
    {i j : ι} {u v : ι → ℝ} (hu : A.mulVec u = stdBasis i) (hv : A.mulVec v = stdBasis j) :
    0 ≤ u j := by
  let p : ι → ℝ := fun k ↦ max (u k) 0
  let q : ι → ℝ := fun k ↦ max (-u k) 0
  have hp : ∀ k, 0 ≤ p k := fun k ↦ le_max_right _ _
  have hq : ∀ k, 0 ≤ q k := fun k ↦ le_max_right _ _
  have hu_eq : u = p - q := by
    ext k
    simp only [Pi.sub_apply, p, q]
    rcases le_total 0 (u k) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  have hdisj : ∀ k, q k * p k = 0 := by
    intro k
    simp only [p, q]
    rcases le_total 0 (u k) with h | h
    · rw [max_eq_right (by linarith), zero_mul]
    · rw [max_eq_right h, mul_zero]
  have hlhs : 0 ≤ dotProduct q (A.mulVec u) := by
    rw [hu, dotProduct_stdBasis_right]
    exact hq i
  have hdecomp : dotProduct q (A.mulVec u) =
      dotProduct q (A.mulVec p) - dotProduct q (A.mulVec q) := by
    rw [hu_eq, mulVec_sub, dotProduct_sub]
  have hcross : dotProduct q (A.mulVec p) ≤ 0 :=
    dotProduct_mulVec_nonpos_of_disjoint hOff hq hp hdisj
  have hqq_nonneg : 0 ≤ dotProduct q (A.mulVec q) := dotProduct_mulVec_nonneg hOff hSum q
  have hqq_zero : dotProduct q (A.mulVec q) = 0 := by linarith
  have hAtq : Aᵀ.mulVec q = 0 := by
    rw [← dotProduct_transpose_mulVec] at hqq_zero
    exact mulVec_eq_zero_of_dotProduct_eq_zero hOff.transpose hSum.transpose hqq_zero
  have hqj : q j = 0 := by
    calc
      q j = dotProduct q (stdBasis j) := (dotProduct_stdBasis_right q j).symm
      _ = dotProduct q (A.mulVec v) := by rw [hv]
      _ = dotProduct (q ᵥ* A) v := dotProduct_mulVec q A v
      _ = dotProduct (Aᵀ.mulVec q) v := by rw [← mulVec_transpose]
      _ = 0 := by rw [hAtq, zero_dotProduct]
  have hle : -u j ≤ 0 := hqj ▸ le_max_left (-u j) 0
  linarith

private theorem le_diag_of_mulVec_eq_single [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hOff : HasNonposOffDiag A) (hSum : IsRowColSumNonneg A)
    {i j : ι} {u v : ι → ℝ} (hu : A.mulVec u = stdBasis i) (hv : A.mulVec v = stdBasis j) :
    u j ≤ u i := by
  have hRowA := (isRowColSumNonneg_iff.mp hSum).1
  have hui : 0 ≤ u i := nonneg_of_mulVec_eq_single hOff hSum hu hu
  let z : ι → ℝ := fun k ↦ max (u k - u i) 0
  let r : ι → ℝ := fun k ↦ max (u i - u k) 0
  have hz : ∀ k, 0 ≤ z k := fun k ↦ le_max_right _ _
  have hr : ∀ k, 0 ≤ r k := fun k ↦ le_max_right _ _
  have hu_eq : u = u i • onesVec ι + z - r := by
    ext k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one,
      z, r]
    rcases le_total (u i) (u k) with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hdisj : ∀ k, z k * r k = 0 := by
    intro k
    simp only [z, r]
    rcases le_total (u i) (u k) with h | h
    · rw [max_eq_right (by linarith : u i - u k ≤ 0), mul_zero]
    · rw [max_eq_right (by linarith : u k - u i ≤ 0), zero_mul]
  have hzi : z i = 0 := by simp [z]
  have hzero : dotProduct z (A.mulVec u) = 0 := by
    rw [hu, dotProduct_stdBasis_right, hzi]
  have hdecomp : dotProduct z (A.mulVec u) =
      u i * dotProduct z (A.mulVec (onesVec ι)) +
        dotProduct z (A.mulVec z) - dotProduct z (A.mulVec r) := by
    calc
      dotProduct z (A.mulVec u) = dotProduct z (A.mulVec (u i • onesVec ι + z - r)) := by
        rw [← hu_eq]
      _ = u i * dotProduct z (A.mulVec (onesVec ι)) +
            dotProduct z (A.mulVec z) - dotProduct z (A.mulVec r) := by
        rw [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_sub, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
  have hterm1 : 0 ≤ u i * dotProduct z (A.mulVec (onesVec ι)) := by
    refine mul_nonneg hui ?_
    simp only [dotProduct, mulVec_onesVec]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hz k) (hRowA k)
  have hterm2 : 0 ≤ dotProduct z (A.mulVec z) := dotProduct_mulVec_nonneg hOff hSum z
  have hterm3 : dotProduct z (A.mulVec r) ≤ 0 :=
    dotProduct_mulVec_nonpos_of_disjoint hOff hz hr hdisj
  have hzz_zero : dotProduct z (A.mulVec z) = 0 := by linarith
  have hAtz : Aᵀ.mulVec z = 0 := by
    rw [← dotProduct_transpose_mulVec] at hzz_zero
    exact mulVec_eq_zero_of_dotProduct_eq_zero hOff.transpose hSum.transpose hzz_zero
  have hzj : z j = 0 := by
    calc
      z j = dotProduct z (stdBasis j) := (dotProduct_stdBasis_right z j).symm
      _ = dotProduct z (A.mulVec v) := by rw [hv]
      _ = dotProduct (z ᵥ* A) v := dotProduct_mulVec z A v
      _ = dotProduct (Aᵀ.mulVec z) v := by rw [← mulVec_transpose]
      _ = 0 := by rw [hAtz, zero_dotProduct]
  have hle : u j - u i ≤ 0 := hzj ▸ le_max_left (u j - u i) 0
  linarith

/-- Inverse-entry comparison bound for matrices with nonpositive off-diagonal entries and
nonnegative row and column sums: whenever `A * u = e_i` and `A * v = e_j`, we have
`0 ≤ u j ≤ min (u i) (v j)`. -/
theorem mulVec_eq_single_bound [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hOff : HasNonposOffDiag A) (hSum : IsRowColSumNonneg A)
    {i j : ι} {u v : ι → ℝ} (hu : A.mulVec u = stdBasis i) (hv : A.mulVec v = stdBasis j) :
    0 ≤ u j ∧ u j ≤ min (u i) (v j) := by
  have hnonneg : 0 ≤ u j := nonneg_of_mulVec_eq_single hOff hSum hu hv
  have hle_ui : u j ≤ u i := le_diag_of_mulVec_eq_single hOff hSum hu hv
  have hrange := range_mulVecLin_eq_range_transpose hOff hSum
  have hi_mem : stdBasis i ∈ LinearMap.range Aᵀ.mulVecLin := hrange ▸ ⟨u, hu⟩
  have hj_mem : stdBasis j ∈ LinearMap.range Aᵀ.mulVecLin := hrange ▸ ⟨v, hv⟩
  obtain ⟨w', hw'⟩ := hi_mem
  obtain ⟨w, hw⟩ := hj_mem
  have hwi_le_wj : w i ≤ w j :=
    le_diag_of_mulVec_eq_single hOff.transpose hSum.transpose hw hw'
  have hwi : w i = u j := by
    calc
      w i = dotProduct w (stdBasis i) := (dotProduct_stdBasis_right w i).symm
      _ = dotProduct w (A.mulVec u) := by rw [hu]
      _ = dotProduct (w ᵥ* A) u := dotProduct_mulVec w A u
      _ = dotProduct (Aᵀ.mulVec w) u := by rw [← mulVec_transpose]
      _ = dotProduct (stdBasis j) u := by rw [mulVecLin_apply] at hw; rw [hw]
      _ = u j := dotProduct_stdBasis_left j u
  have hwj : w j = v j := by
    calc
      w j = dotProduct w (stdBasis j) := (dotProduct_stdBasis_right w j).symm
      _ = dotProduct w (A.mulVec v) := by rw [hv]
      _ = dotProduct (w ᵥ* A) v := dotProduct_mulVec w A v
      _ = dotProduct (Aᵀ.mulVec w) v := by rw [← mulVec_transpose]
      _ = dotProduct (stdBasis j) v := by rw [mulVecLin_apply] at hw; rw [hw]
      _ = v j := dotProduct_stdBasis_left j v
  exact ⟨hnonneg, le_min hle_ui (by linarith)⟩

/-- Right-left kernel equality inherited by every principal submatrix `A.submatrix f f`. -/
theorem ker_submatrix_principal_eq_ker_transpose {κ : Type*} [Fintype κ] {A : Matrix ι ι ℝ}
    (hOff : HasNonposOffDiag A) (hSum : IsRowColSumNonneg A)
    {f : κ → ι} (hf : Function.Injective f) :
    LinearMap.ker (A.submatrix f f).mulVecLin = LinearMap.ker (A.submatrix f f)ᵀ.mulVecLin :=
  ker_mulVecLin_eq_ker_transpose
    (hasNonposOffDiag_submatrix_principal hOff hf)
    (isRowColSumNonneg_submatrix_principal hOff hSum hf)

/-- Column-row range equality inherited by every principal submatrix `A.submatrix f f`. -/
theorem range_submatrix_principal_eq_range_transpose {κ : Type*} [Fintype κ] {A : Matrix ι ι ℝ}
    (hOff : HasNonposOffDiag A) (hSum : IsRowColSumNonneg A)
    {f : κ → ι} (hf : Function.Injective f) :
    LinearMap.range (A.submatrix f f).mulVecLin =
      LinearMap.range (A.submatrix f f)ᵀ.mulVecLin :=
  range_mulVecLin_eq_range_transpose
    (hasNonposOffDiag_submatrix_principal hOff hf)
    (isRowColSumNonneg_submatrix_principal hOff hSum hf)

/-- Inverse-entry comparison bound for every principal submatrix `A.submatrix f f` induced by an
injective index map `f : κ → ι`: whenever `(A.submatrix f f) * u = e_i` and
`(A.submatrix f f) * v = e_j`, we have `0 ≤ u j ≤ min (u i) (v j)`. -/
theorem mulVec_submatrix_principal_eq_single_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (hOff : HasNonposOffDiag A) (hSum : IsRowColSumNonneg A)
    {f : κ → ι} (hf : Function.Injective f)
    {i j : κ} {u v : κ → ℝ}
    (hu : (A.submatrix f f).mulVec u = stdBasis i)
    (hv : (A.submatrix f f).mulVec v = stdBasis j) :
    0 ≤ u j ∧ u j ≤ min (u i) (v j) :=
  mulVec_eq_single_bound
    (hasNonposOffDiag_submatrix_principal hOff hf)
    (isRowColSumNonneg_submatrix_principal hOff hSum hf)
    hu hv

/-- Inverse-entry comparison bound specialized to the trailing principal block indexed by
`{k : ι // idx ≤ k}` (for example, `A_{idx:N, idx:N}` on `Fin (N + 1)`). -/
theorem mulVec_submatrix_Ici_eq_single_bound [DecidableEq ι] [Preorder ι] [DecidableLE ι]
    {A : Matrix ι ι ℝ} (hOff : HasNonposOffDiag A) (hSum : IsRowColSumNonneg A) (idx : ι)
    {i j : {k : ι // idx ≤ k}} {u v : {k : ι // idx ≤ k} → ℝ}
    (hu : (A.submatrix Subtype.val Subtype.val).mulVec u = stdBasis i)
    (hv : (A.submatrix Subtype.val Subtype.val).mulVec v = stdBasis j) :
    0 ≤ u j ∧ u j ≤ min (u i) (v j) :=
  mulVec_submatrix_principal_eq_single_bound hOff hSum Subtype.val_injective hu hv

end InverseBound

/-! ### 2. Upper-triangular zero-column and backward-substitution lemmas -/

section UpperTriangularSystems

/-- If an upper-triangular matrix `T` has nonpositive superdiagonal entries, nonnegative `k`-th
column sum `0 ≤ ∑ i, T i k`, and `T k k = 0`, then its entire `k`-th column vanishes. -/
theorem col_eq_zero_of_colSum_nonneg {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hTu : T.IsUpperTriangular) (hTn : ∀ i j, i < j → T i j ≤ 0)
    {k : Fin n} (hCol : 0 ≤ ∑ i, T i k) (hk : T k k = 0) (i : Fin n) :
    T i k = 0 := by
  have hle : ∀ r : Fin n, T r k ≤ 0 := fun r ↦ by
    rcases lt_trichotomy r k with hrk | rfl | hkr
    · exact hTn r k hrk
    · exact hk.le
    · exact (hTu hkr).le
  have hsum0 : ∑ r, T r k = 0 := le_antisymm (Finset.sum_nonpos fun r _ ↦ hle r) hCol
  exact (Finset.sum_eq_zero_iff_of_nonpos fun r _ ↦ hle r).mp hsum0 i (Finset.mem_univ i)

/-- If an upper-triangular matrix `T` has nonpositive superdiagonal entries,
`0 ≤ (Tᵀ.mulVec (onesVec (Fin n))) k`, and `T k k = 0`, then its entire `k`-th column vanishes. -/
theorem col_eq_zero_of_diag_eq_zero {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hTu : T.IsUpperTriangular) (hTn : ∀ i j, i < j → T i j ≤ 0)
    {k : Fin n} (hCol : 0 ≤ (Tᵀ.mulVec (onesVec (Fin n))) k) (hk : T k k = 0) (i : Fin n) :
    T i k = 0 := by
  rw [transpose_mulVec_onesVec] at hCol
  exact col_eq_zero_of_colSum_nonneg hTu hTn hCol hk i

private theorem mulVec_succ_of_isUpperTriangular {m : ℕ}
    {T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hTu : T.IsUpperTriangular)
    (x : Fin (m + 1) → ℝ) (j : Fin m) :
    ((T.submatrix Fin.succ Fin.succ).mulVec (x ∘ Fin.succ)) j = (T.mulVec x) j.succ := by
  have hT0 : T j.succ 0 = 0 := hTu (Fin.succ_pos j)
  change ∑ k : Fin m, T j.succ k.succ * x k.succ = ∑ k : Fin (m + 1), T j.succ k * x k
  rw [Fin.sum_univ_succ, hT0, zero_mul, zero_add]

/-- Backward-substitution nonnegativity: if `T` is upper triangular with nonnegative diagonal and
nonpositive superdiagonal entries, `T * b ≥ 0`, and `b i = 0` whenever `T i i = 0`, then
`b ≥ 0`. -/
theorem nonneg_of_isUpperTriangular_mulVec_nonneg {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hTu : T.IsUpperTriangular) (hTd : ∀ i, 0 ≤ T i i) (hTn : ∀ i j, i < j → T i j ≤ 0)
    {b : Fin n → ℝ} (hb_nonneg : ∀ i, 0 ≤ (T.mulVec b) i)
    (hb_zero : ∀ i, T i i = 0 → b i = 0) :
    ∀ i, 0 ≤ b i := by
  induction n with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ m ih =>
    have hb_succ : ∀ j : Fin m, 0 ≤ b j.succ :=
      ih (fun _ _ hij ↦ hTu (Fin.succ_lt_succ_iff.mpr hij)) (fun j ↦ hTd j.succ)
        (fun i j hij ↦ hTn i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
        (fun j ↦ (mulVec_succ_of_isUpperTriangular hTu b j).symm ▸ hb_nonneg j.succ)
        (fun j hj ↦ hb_zero j.succ hj)
    have hb0 : 0 ≤ b 0 := by
      by_cases h00 : T 0 0 = 0
      · exact (hb_zero 0 h00).ge
      · have hpos : 0 < T 0 0 := lt_of_le_of_ne (hTd 0) (Ne.symm h00)
        have hrow0 : 0 ≤ T 0 0 * b 0 + ∑ j : Fin m, T 0 j.succ * b j.succ := by
          simpa only [mulVec, dotProduct, Fin.sum_univ_succ] using hb_nonneg 0
        have htail : ∑ j : Fin m, T 0 j.succ * b j.succ ≤ 0 :=
          Finset.sum_nonpos fun j _ ↦
            mul_nonpos_of_nonpos_of_nonneg (hTn 0 j.succ (Fin.succ_pos j)) (hb_succ j)
        exact nonneg_of_mul_nonneg_right (by linarith) hpos
    exact Fin.cases hb0 hb_succ

/-- Uniqueness of canonical solutions to `T * b = v` vanishing where `T i i = 0` for any
upper-triangular matrix `T`. -/
theorem mulVec_eq_unique_of_diag_zero {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hTu : T.IsUpperTriangular) {b₁ b₂ : Fin n → ℝ}
    (hEq : T.mulVec b₁ = T.mulVec b₂)
    (hb₁ : ∀ i, T i i = 0 → b₁ i = 0) (hb₂ : ∀ i, T i i = 0 → b₂ i = 0) :
    b₁ = b₂ := by
  induction n with
  | zero => ext i; exact Fin.elim0 i
  | succ m ih =>
    have hEq_succ : (T.submatrix Fin.succ Fin.succ).mulVec (b₁ ∘ Fin.succ) =
        (T.submatrix Fin.succ Fin.succ).mulVec (b₂ ∘ Fin.succ) := by
      ext j
      rw [mulVec_succ_of_isUpperTriangular hTu, mulVec_succ_of_isUpperTriangular hTu, hEq]
    have hsucc := ih (fun _ _ hij ↦ hTu (Fin.succ_lt_succ_iff.mpr hij)) hEq_succ
      (fun j hj ↦ hb₁ j.succ hj) (fun j hj ↦ hb₂ j.succ hj)
    have h0 : b₁ 0 = b₂ 0 := by
      by_cases h00 : T 0 0 = 0
      · rw [hb₁ 0 h00, hb₂ 0 h00]
      · have hr : T 0 0 * b₁ 0 + ∑ j : Fin m, T 0 j.succ * b₁ j.succ =
            T 0 0 * b₂ 0 + ∑ j : Fin m, T 0 j.succ * b₂ j.succ := by
          simpa only [mulVec, dotProduct, Fin.sum_univ_succ] using congrFun hEq 0
        have htail : ∑ j : Fin m, T 0 j.succ * b₁ j.succ =
            ∑ j : Fin m, T 0 j.succ * b₂ j.succ :=
          Finset.sum_congr rfl fun j _ ↦ by
            have hj : b₁ j.succ = b₂ j.succ := congrFun hsucc j
            rw [hj]
        exact mul_left_cancel₀ h00 (by linarith)
    ext i
    exact Fin.cases h0 (congrFun hsucc) i

private theorem mulVec_mask_diag_zero {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hCol0 : ∀ k, T k k = 0 → ∀ i, T i k = 0) (x : Fin n → ℝ) :
    T.mulVec (fun k ↦ if T k k = 0 then 0 else x k) = T.mulVec x := by
  ext i
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : T k k = 0
  · simp [hk, hCol0 k hk i]
  · simp [hk]

/-- Canonical backward-substitution solution: if `T` is upper triangular with nonnegative
diagonal, nonpositive superdiagonal entries, and vanishing columns at zero diagonal entries, and
`v ≥ 0` lies in the column space of `T`, then there exists a unique `b` satisfying `T * b = v`
and `b i = 0` whenever `T i i = 0`; moreover, `b ≥ 0`. -/
theorem exists_unique_mulVec_eq_of_mem_range {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hTu : T.IsUpperTriangular) (hTd : ∀ i, 0 ≤ T i i) (hTn : ∀ i j, i < j → T i j ≤ 0)
    (hCol0 : ∀ k, T k k = 0 → ∀ i, T i k = 0)
    {v : Fin n → ℝ} (hv_range : v ∈ LinearMap.range T.mulVecLin) (hv_nonneg : ∀ i, 0 ≤ v i) :
    ∃ b : Fin n → ℝ,
      T.mulVec b = v ∧
      (∀ i, T i i = 0 → b i = 0) ∧
      (∀ i, 0 ≤ b i) ∧
      ∀ b' : Fin n → ℝ, T.mulVec b' = v → (∀ i, T i i = 0 → b' i = 0) → b' = b := by
  obtain ⟨x, hx⟩ := hv_range
  rw [mulVecLin_apply] at hx
  let b : Fin n → ℝ := fun k ↦ if T k k = 0 then 0 else x k
  have hb_eq : T.mulVec b = v := (mulVec_mask_diag_zero hCol0 x).trans hx
  have hb_zero : ∀ i, T i i = 0 → b i = 0 := fun i hi ↦ by simp [b, hi]
  have hb_nonneg : ∀ i, 0 ≤ b i :=
    nonneg_of_isUpperTriangular_mulVec_nonneg hTu hTd hTn (hb_eq.symm ▸ hv_nonneg) hb_zero
  exact ⟨b, hb_eq, hb_zero, hb_nonneg,
    fun b' hb'_eq hb'_zero ↦ mulVec_eq_unique_of_diag_zero hTu (hb'_eq.trans hb_eq.symm)
      hb'_zero hb_zero⟩

private theorem exists_mulVec_eq_of_le_nonneg {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hTu : T.IsUpperTriangular) (hTd : ∀ i, 0 ≤ T i i) (hTn : ∀ i j, i < j → T i j ≤ 0)
    {v yBar : Fin n → ℝ} (hy_nonneg : ∀ i, 0 ≤ yBar i)
    (hv_nonneg : ∀ i, 0 ≤ v i) (hv_le : ∀ i, v i ≤ (T.mulVec yBar) i) :
    ∃ b : Fin n → ℝ, T.mulVec b = v ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, b i ≤ yBar i) := by
  induction n with
  | zero =>
    exact ⟨0, funext fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    let T' : Matrix (Fin m) (Fin m) ℝ := T.submatrix Fin.succ Fin.succ
    obtain ⟨b', hb'_eq, hb'_nonneg, hb'_le⟩ :=
      ih (fun _ _ hij ↦ hTu (Fin.succ_lt_succ_iff.mpr hij)) (fun j ↦ hTd j.succ)
        (fun i j hij ↦ hTn i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
        (fun j ↦ hy_nonneg j.succ) (fun j ↦ hv_nonneg j.succ)
        (fun j ↦ (mulVec_succ_of_isUpperTriangular hTu yBar j).symm ▸ hv_le j.succ)
    let τ₀ : ℝ := ∑ j : Fin m, T 0 j.succ * b' j
    let σ₀ : ℝ := ∑ j : Fin m, T 0 j.succ * yBar j.succ
    have hτ_nonpos : τ₀ ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦
        mul_nonpos_of_nonpos_of_nonneg (hTn 0 j.succ (Fin.succ_pos j)) (hb'_nonneg j)
    have hσ_le_τ : σ₀ ≤ τ₀ :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonpos_left (hb'_le j) (hTn 0 j.succ (Fin.succ_pos j))
    have hy0_row : (T.mulVec yBar) 0 = T 0 0 * yBar 0 + σ₀ := by
      simp [mulVec, dotProduct, Fin.sum_univ_succ, σ₀]
    have hcons_zero : ∀ b₀ : ℝ, (T.mulVec (Fin.cons b₀ b')) 0 = T 0 0 * b₀ + τ₀ := fun b₀ ↦ by
      simp [mulVec, dotProduct, Fin.sum_univ_succ, τ₀]
    have hcons_succ : ∀ (b₀ : ℝ) (j : Fin m), (T.mulVec (Fin.cons b₀ b')) j.succ = v j.succ := by
      intro b₀ j
      rw [← mulVec_succ_of_isUpperTriangular hTu (Fin.cons b₀ b') j]
      have hcomp : Fin.cons b₀ b' ∘ Fin.succ = b' := by ext k; simp
      rw [hcomp]
      exact congrFun hb'_eq j
    by_cases h00 : T 0 0 = 0
    · refine ⟨Fin.cons 0 b', ?_, Fin.cases le_rfl hb'_nonneg, Fin.cases (hy_nonneg 0) hb'_le⟩
      ext i
      refine Fin.cases ?_ (hcons_succ 0) i
      rw [hcons_zero, mul_zero, zero_add]
      have hv0 := hv_le 0
      rw [hy0_row, h00, zero_mul, zero_add] at hv0
      linarith [hv_nonneg 0]
    · have hpos : 0 < T 0 0 := lt_of_le_of_ne (hTd 0) (Ne.symm h00)
      let b₀ : ℝ := (T 0 0)⁻¹ * (v 0 - τ₀)
      have hb₀_nonneg : 0 ≤ b₀ :=
        mul_nonneg (inv_nonneg.mpr hpos.le) (by linarith [hv_nonneg 0])
      have hb₀_le : b₀ ≤ yBar 0 := by
        have hv0 : v 0 - τ₀ ≤ T 0 0 * yBar 0 := by linarith [hv_le 0]
        calc
          b₀ = (T 0 0)⁻¹ * (v 0 - τ₀) := rfl
          _ ≤ (T 0 0)⁻¹ * (T 0 0 * yBar 0) :=
            mul_le_mul_of_nonneg_left hv0 (inv_nonneg.mpr hpos.le)
          _ = yBar 0 := inv_mul_cancel_left₀ h00 (yBar 0)
      refine ⟨Fin.cons b₀ b', ?_, Fin.cases hb₀_nonneg hb'_nonneg, Fin.cases hb₀_le hb'_le⟩
      ext i
      refine Fin.cases ?_ (hcons_succ b₀) i
      rw [hcons_zero]
      dsimp only [b₀]
      rw [mul_inv_cancel_left₀ h00]
      exact sub_add_cancel (v 0) τ₀

/-- Dominated backward-substitution solution: if `T` is upper triangular with nonnegative
diagonal, nonpositive superdiagonal entries, and vanishing columns at zero diagonal entries, and
`0 ≤ v ≤ T * y`, then there exists `b` solving `T * b = v` with `0 ≤ b`, `b i = 0` whenever
`T i i = 0`, and `b i ≤ y i` whenever `T i i ≠ 0`. -/
theorem exists_mulVec_eq_of_le_mulVec {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hTu : T.IsUpperTriangular) (hTd : ∀ i, 0 ≤ T i i) (hTn : ∀ i j, i < j → T i j ≤ 0)
    (hCol0 : ∀ k, T k k = 0 → ∀ i, T i k = 0)
    {v y : Fin n → ℝ} (hv_nonneg : ∀ i, 0 ≤ v i) (hv_le : ∀ i, v i ≤ (T.mulVec y) i) :
    ∃ b : Fin n → ℝ,
      T.mulVec b = v ∧
      (∀ i, 0 ≤ b i) ∧
      (∀ i, T i i ≠ 0 → b i ≤ y i) ∧
      (∀ i, T i i = 0 → b i = 0) := by
  let yBar : Fin n → ℝ := fun k ↦ if T k k = 0 then 0 else y k
  have hyBar_mul : T.mulVec yBar = T.mulVec y := mulVec_mask_diag_zero hCol0 y
  have hv_le' : ∀ i, v i ≤ (T.mulVec yBar) i := fun i ↦ hyBar_mul.symm ▸ hv_le i
  have hyBar_nonneg : ∀ i, 0 ≤ yBar i :=
    nonneg_of_isUpperTriangular_mulVec_nonneg hTu hTd hTn
      (fun i ↦ (hv_nonneg i).trans (hv_le' i)) (fun i hi ↦ by simp [yBar, hi])
  obtain ⟨b, hb_eq, hb_nonneg, hb_le⟩ :=
    exists_mulVec_eq_of_le_nonneg hTu hTd hTn hyBar_nonneg hv_nonneg hv_le'
  refine ⟨b, hb_eq, hb_nonneg, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hyi : yBar i = y i := by simp [yBar, hi]
    exact hyi ▸ hb_le i
  · have hyi : yBar i = 0 := by simp [yBar, hi]
    exact le_antisymm (hyi ▸ hb_le i) (hb_nonneg i)

/-- Dominated backward-substitution solution for `T * b = e_N`: if `T` is upper triangular with
nonnegative diagonal, nonpositive superdiagonal entries, and vanishing columns at zero diagonal
entries, and `y ≤ 1` satisfies `e_N ≤ T * y`, then there exists `b` solving `T * b = e_N` with
`0 ≤ b ≤ 1` and `b i = 0` whenever `T i i = 0`. -/
theorem exists_mulVec_eq_stdBasis_last_of_le {N : ℕ}
    {T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hTu : T.IsUpperTriangular) (hTd : ∀ i, 0 ≤ T i i) (hTn : ∀ i j, i < j → T i j ≤ 0)
    (hCol0 : ∀ k, T k k = 0 → ∀ i, T i k = 0)
    {y : Fin (N + 1) → ℝ} (hy_mul : ∀ i, stdBasis (Fin.last N) i ≤ (T.mulVec y) i)
    (hy_le : ∀ i, y i ≤ 1) :
    ∃ b : Fin (N + 1) → ℝ,
      T.mulVec b = stdBasis (Fin.last N) ∧
      (∀ i, 0 ≤ b i) ∧
      (∀ i, b i ≤ 1) ∧
      (∀ i, T i i = 0 → b i = 0) := by
  have he_nonneg : ∀ i : Fin (N + 1), 0 ≤ stdBasis (Fin.last N) i := fun i ↦ by
    rw [stdBasis_apply]; split_ifs <;> norm_num
  obtain ⟨b, hb_eq, hb_nonneg, hb_le_y, hb_zero⟩ :=
    exists_mulVec_eq_of_le_mulVec hTu hTd hTn hCol0 he_nonneg hy_mul
  refine ⟨b, hb_eq, hb_nonneg, fun i ↦ ?_, hb_zero⟩
  by_cases hi : T i i = 0
  · rw [hb_zero i hi]; exact zero_le_one
  · exact (hb_le_y i hi).trans (hy_le i)

end UpperTriangularSystems

end Papers.arxiv_2609_07671
