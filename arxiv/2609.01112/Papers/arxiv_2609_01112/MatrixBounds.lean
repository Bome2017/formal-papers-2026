module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibsankar Das, "Generalized
   Tan-Arlery-Rabaste-Lehmann-Ovarlez Lower Bound on Ambiguity Function of a Set of Sequences
   With Mismatched Filters", arXiv:2609.01112 (v1), https://arxiv.org/abs/2609.01112. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_01112.Defs
public import TauCeti.Analysis.Matrix.Frobenius
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Frobenius Norm Upper and Lower Bounds for Weighted Mismatched Filter Matrices

This module establishes the trace-rank-Frobenius inequality for complex square matrices together
with the rank bound, trace identity, and squared Frobenius norm upper and lower bounds for the
weighted circulant-block product $\mathbf{X}\mathbf{Y}^H$.

## Main declarations

* `Papers.«arxiv-2609.01112».norm_trace_sq_le_rank_mul_frobenius_sq`: the trace-rank-Frobenius
  inequality $|\mathrm{tr}(A)|^2 \le \mathrm{rank}(A)\,\|A\|_F^2$ for complex square matrices.
* `Papers.«arxiv-2609.01112».weightedProd_apply`,
  `Papers.«arxiv-2609.01112».norm_weightedProd_apply_sq`: entrywise and squared-modulus
  expansions of $\mathbf{X}\mathbf{Y}^H$.
* `Papers.«arxiv-2609.01112».rank_weightedProd_le`: rank upper bound
  $\mathrm{rank}(\mathbf{X}\mathbf{Y}^H) \le l_{Z_x, Z_y}^{L_x, L_y}$.
* `Papers.«arxiv-2609.01112».trace_weightedProd_eq`: trace identity
  $\mathrm{tr}(\mathbf{X}\mathbf{Y}^H) = \sum_{m=0}^{M-1} \boldsymbol{\phi}^{m,m}(0,0)$ under
  normalized weight vectors.
* `Papers.«arxiv-2609.01112».frobenius_sq_weightedProd_ge`: squared Frobenius norm lower bound on
  $\mathbf{X}\mathbf{Y}^H$.
* `Papers.«arxiv-2609.01112».frobenius_sq_weightedProd_le`: squared Frobenius norm upper bound on
  $\mathbf{X}\mathbf{Y}^H$ in terms of zero-delay and LAZ sidelobe maxima.

## Source correspondence

* Section III-B (`\label{Sec:Proposed:Lower:Bound}`), eqs. (13)–(20) of `arXiv:2609.01112v1`:
  - Eq. (16) (`\label{lower:bound:norm:XYH}`): `norm_trace_sq_le_rank_mul_frobenius_sq`.
  - Eq. (18) (`\label{rank:XYH}`): `rank_weightedProd_le`.
  - Eq. (19) (`\label{trace:XYH}`): `trace_weightedProd_eq`.
  - Lemma 3 (`\label{Lemma:Lower:Bound:XYH}`, eq. (15)): `frobenius_sq_weightedProd_ge`.
  - Lemma 2 (`\label{Lemma:Upper:Bound:XYH}`, eq. (13)): `frobenius_sq_weightedProd_le`.
-/

public section

namespace Papers.arxiv_2609_01112

open scoped BigOperators Matrix Matrix.Norms.Frobenius InnerProductSpace

section TraceRankFrobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma toEuclideanLin_single_apply (A : Matrix n n ℂ) (i j : n) :
    Matrix.toEuclideanLin A (EuclideanSpace.single j 1) i = A i j := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma euclideanSpace_eq_sum_single (v : EuclideanSpace ℂ n) :
    v = ∑ j : n, v j • EuclideanSpace.single j (1 : ℂ) := by
  ext i
  simp [Pi.single_apply]

private lemma inner_basis_toEuclideanLin_basis (A : Matrix n n ℂ)
    (v : EuclideanSpace ℂ n) :
    ⟪v, Matrix.toEuclideanLin A v⟫_ℂ =
      ∑ j : n, v j * ⟪v, Matrix.toEuclideanLin A (EuclideanSpace.single j 1)⟫_ℂ := by
  have hTv : Matrix.toEuclideanLin A v =
      ∑ j : n, v j • Matrix.toEuclideanLin A (EuclideanSpace.single j 1) := by
    conv_lhs => rw [euclideanSpace_eq_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
  rw [hTv, inner_sum]
  refine Finset.sum_congr rfl fun j _ => inner_smul_right _ _ _

private lemma trace_eq_sum_range_basis (A : Matrix n n ℂ) :
    let T := Matrix.toEuclideanLin A
    let b := stdOrthonormalBasis ℂ (LinearMap.range T)
    A.trace = ∑ k, ⟪(b k : EuclideanSpace ℂ n), T (b k : EuclideanSpace ℂ n)⟫_ℂ := by
  intro T b
  have hcol (j : n) :
      T (EuclideanSpace.single j 1) =
        ∑ k, ⟪(b k : EuclideanSpace ℂ n), T (EuclideanSpace.single j 1)⟫_ℂ •
          (b k : EuclideanSpace ℂ n) := by
    let y : LinearMap.range T := ⟨T (EuclideanSpace.single j 1), LinearMap.mem_range_self T _⟩
    have hy := congrArg Subtype.val (b.sum_repr y)
    simpa [y, OrthonormalBasis.repr_apply_apply] using hy.symm
  have hdiag (j : n) :
      A j j = ∑ k, (b k : EuclideanSpace ℂ n) j *
        ⟪(b k : EuclideanSpace ℂ n), T (EuclideanSpace.single j 1)⟫_ℂ := by
    have hj : A j j = ⟪EuclideanSpace.single j (1 : ℂ), T (EuclideanSpace.single j 1)⟫_ℂ := by
      rw [EuclideanSpace.inner_single_left, map_one, one_mul, toEuclideanLin_single_apply]
    rw [hj]
    conv_lhs => rw [hcol j]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right, EuclideanSpace.inner_single_left, map_one, one_mul, mul_comm]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, hdiag]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (inner_basis_toEuclideanLin_basis A (b k : EuclideanSpace ℂ n)).symm

private lemma frobenius_sq_eq_sum_range_basis (A : Matrix n n ℂ) :
    let T := Matrix.toEuclideanLin A
    let b := stdOrthonormalBasis ℂ (LinearMap.range T)
    ‖A‖ ^ 2 =
      ∑ k, ∑ j : n, ‖⟪(b k : EuclideanSpace ℂ n), T (EuclideanSpace.single j 1)⟫_ℂ‖ ^ 2 := by
  intro T b
  have hcol_norm (j : n) :
      ‖T (EuclideanSpace.single j 1)‖ ^ 2 =
        ∑ k,
          ‖⟪(b k : EuclideanSpace ℂ n), T (EuclideanSpace.single j 1)⟫_ℂ‖ ^ 2 := by
    let y : LinearMap.range T :=
      ⟨T (EuclideanSpace.single j 1), LinearMap.mem_range_self T _⟩
    have hy1 : ‖T (EuclideanSpace.single j 1)‖ ^ 2 = ‖b.repr y‖ ^ 2 := by
      rw [b.repr.norm_map]
      rfl
    rw [hy1, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [OrthonormalBasis.repr_apply_apply]
    rfl
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]
  have hsum_j :
      (∑ j : n, ∑ i : n, Complex.normSq (A i j)) =
        ∑ j : n, ‖T (EuclideanSpace.single j 1)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toEuclideanLin_single_apply, Complex.normSq_eq_norm_sq]
  rw [hsum_j]
  simp only [hcol_norm]
  exact Finset.sum_comm

private lemma norm_inner_range_basis_sq_le (A : Matrix n n ℂ) :
    let T := Matrix.toEuclideanLin A
    let b := stdOrthonormalBasis ℂ (LinearMap.range T)
    ∀ k, ‖⟪(b k : EuclideanSpace ℂ n), T (b k : EuclideanSpace ℂ n)⟫_ℂ‖ ^ 2 ≤
      ∑ j : n, ‖⟪(b k : EuclideanSpace ℂ n), T (EuclideanSpace.single j 1)⟫_ℂ‖ ^ 2 := by
  intro T b k
  have htri : ‖⟪(b k : EuclideanSpace ℂ n), T (b k : EuclideanSpace ℂ n)⟫_ℂ‖ ≤
      ∑ j : n, ‖(b k : EuclideanSpace ℂ n) j‖ *
        ‖⟪(b k : EuclideanSpace ℂ n), T (EuclideanSpace.single j 1)⟫_ℂ‖ := by
    rw [inner_basis_toEuclideanLin_basis]
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ => norm_mul _ _
  have hsq1 : ‖⟪(b k : EuclideanSpace ℂ n), T (b k : EuclideanSpace ℂ n)⟫_ℂ‖ ^ 2 ≤
      (∑ j : n, ‖(b k : EuclideanSpace ℂ n) j‖ *
        ‖⟪(b k : EuclideanSpace ℂ n), T (EuclideanSpace.single j 1)⟫_ℂ‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs :
      (∑ j : n, ‖(b k : EuclideanSpace ℂ n) j‖ *
        ‖⟪(b k : EuclideanSpace ℂ n), T (EuclideanSpace.single j 1)⟫_ℂ‖) ^ 2 ≤
      (∑ j : n, ‖(b k : EuclideanSpace ℂ n) j‖ ^ 2) *
        (∑ j : n, ‖⟪(b k : EuclideanSpace ℂ n), T (EuclideanSpace.single j 1)⟫_ℂ‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hunit : ∑ j : n, ‖(b k : EuclideanSpace ℂ n) j‖ ^ 2 = 1 := by
    have hnorm1 : ‖(b k : EuclideanSpace ℂ n)‖ = 1 := b.orthonormal.1 k
    have hsq : ‖(b k : EuclideanSpace ℂ n)‖ ^ 2 = 1 := by rw [hnorm1, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  calc
    ‖⟪(b k : EuclideanSpace ℂ n), T (b k : EuclideanSpace ℂ n)⟫_ℂ‖ ^ 2
        ≤ (∑ j : n, ‖(b k : EuclideanSpace ℂ n) j‖ *
            ‖⟪(b k : EuclideanSpace ℂ n), T (EuclideanSpace.single j 1)⟫_ℂ‖) ^ 2 := hsq1
    _ ≤ (∑ j : n, ‖(b k : EuclideanSpace ℂ n) j‖ ^ 2) *
          (∑ j : n, ‖⟪(b k : EuclideanSpace ℂ n), T (EuclideanSpace.single j 1)⟫_ℂ‖ ^ 2) := hcs
    _ = ∑ j : n, ‖⟪(b k : EuclideanSpace ℂ n), T (EuclideanSpace.single j 1)⟫_ℂ‖ ^ 2 := by
          rw [hunit, one_mul]

/-- The trace-rank-Frobenius inequality `‖A.trace‖ ^ 2 ≤ (A.rank : ℝ) * ‖A‖ ^ 2` for any complex
square matrix `A`. -/
theorem norm_trace_sq_le_rank_mul_frobenius_sq (A : Matrix n n ℂ) :
    ‖A.trace‖ ^ 2 ≤ (A.rank : ℝ) * ‖A‖ ^ 2 := by
  let T := Matrix.toEuclideanLin A
  let b := stdOrthonormalBasis ℂ (LinearMap.range T)
  have htr : A.trace = ∑ k, ⟪(b k : EuclideanSpace ℂ n), T (b k : EuclideanSpace ℂ n)⟫_ℂ :=
    trace_eq_sum_range_basis A
  have hfrob :
      ‖A‖ ^ 2 = ∑ k, ∑ j : n, ‖⟪(b k : EuclideanSpace ℂ n), T (EuclideanSpace.single j 1)⟫_ℂ‖ ^ 2 :=
    frobenius_sq_eq_sum_range_basis A
  have htri : ‖A.trace‖ ≤
      ∑ k, ‖⟪(b k : EuclideanSpace ℂ n), T (b k : EuclideanSpace ℂ n)⟫_ℂ‖ := by
    rw [htr]
    exact norm_sum_le _ _
  have hsq : ‖A.trace‖ ^ 2 ≤
      (∑ k, ‖⟪(b k : EuclideanSpace ℂ n), T (b k : EuclideanSpace ℂ n)⟫_ℂ‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs :
      (∑ k, ‖⟪(b k : EuclideanSpace ℂ n), T (b k : EuclideanSpace ℂ n)⟫_ℂ‖) ^ 2 ≤
      (Finset.univ.card : ℝ) *
        ∑ k, ‖⟪(b k : EuclideanSpace ℂ n), T (b k : EuclideanSpace ℂ n)⟫_ℂ‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcard : (Finset.univ (α := Fin (Module.finrank ℂ (LinearMap.range T))).card : ℝ) =
      (A.rank : ℝ) := by
    rw [Finset.card_univ, Fintype.card_fin, Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hsum_le :
      ∑ k, ‖⟪(b k : EuclideanSpace ℂ n), T (b k : EuclideanSpace ℂ n)⟫_ℂ‖ ^ 2 ≤
        ∑ k, ∑ j : n, ‖⟪(b k : EuclideanSpace ℂ n), T (EuclideanSpace.single j 1)⟫_ℂ‖ ^ 2 :=
    Finset.sum_le_sum fun k _ => norm_inner_range_basis_sq_le A k
  calc
    ‖A.trace‖ ^ 2
        ≤ (∑ k, ‖⟪(b k : EuclideanSpace ℂ n), T (b k : EuclideanSpace ℂ n)⟫_ℂ‖) ^ 2 := hsq
    _ ≤ (Finset.univ.card : ℝ) *
          ∑ k, ‖⟪(b k : EuclideanSpace ℂ n), T (b k : EuclideanSpace ℂ n)⟫_ℂ‖ ^ 2 := hcs
    _ = (A.rank : ℝ) *
          ∑ k, ‖⟪(b k : EuclideanSpace ℂ n), T (b k : EuclideanSpace ℂ n)⟫_ℂ‖ ^ 2 := by
          rw [hcard]
    _ ≤ (A.rank : ℝ) *
          ∑ k, ∑ j : n, ‖⟪(b k : EuclideanSpace ℂ n), T (EuclideanSpace.single j 1)⟫_ℂ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
    _ = (A.rank : ℝ) * ‖A‖ ^ 2 := by rw [← hfrob]

end TraceRankFrobenius

section WeightedProductBounds

/-- Entrywise expansion of the weighted circulant-block product `X * Yᴴ` at row `r = (m, u, p)` and
column `s = (n, v, q)`. -/
lemma weightedProd_apply {M Lx Ly Zx Zy : ℕ} (Ls : ℕ) (hLs : Ls ≤ Ly)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ)
    (α : Fin Zx → ℝ) (β : Fin Zy → ℝ) (hZx : Zx ≤ Lx + Ly - 1)
    (r s : Fin M × Fin Zy × Fin Zx) :
    (weightedSeqMatrix Ls x α β hZx * (weightedFilterMatrix Ls hLs y α β hZx)ᴴ) r s =
      ((Real.sqrt (α r.2.2) * Real.sqrt (α s.2.2) *
        (Real.sqrt (β r.2.1) * Real.sqrt (β s.2.1)) : ℝ) : ℂ) *
      ((rightCirculant (dopplerSeq Ly Ls (x r.1) r.2.1)) *
        (rightCirculant (dopplerFilter Lx Ls hLs (y s.1) s.2.1))ᴴ)
        ⟨r.2.2, lt_of_lt_of_le r.2.2.2 hZx⟩ ⟨s.2.2, lt_of_lt_of_le s.2.2.2 hZx⟩ := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hterm (k : Fin (Lx + Ly - 1)) :
      weightedSeqMatrix Ls x α β hZx r k *
        (weightedFilterMatrix Ls hLs y α β hZx)ᴴ k s =
      ((Real.sqrt (α r.2.2) * Real.sqrt (α s.2.2) *
        (Real.sqrt (β r.2.1) * Real.sqrt (β s.2.1)) : ℝ) : ℂ) *
        (rightCirculant (dopplerSeq Ly Ls (x r.1) r.2.1)
            ⟨r.2.2, lt_of_lt_of_le r.2.2.2 hZx⟩ k *
          (rightCirculant (dopplerFilter Lx Ls hLs (y s.1) s.2.1))ᴴ k
            ⟨s.2.2, lt_of_lt_of_le s.2.2.2 hZx⟩) := by
    simp only [weightedSeqMatrix_apply, Matrix.conjTranspose_apply,
      weightedFilterMatrix_apply, star_mul, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  simp_rw [hterm, ← Finset.mul_sum]

/-- Squared modulus of the `(r, s)` entry of `X * Yᴴ` for valid weight vectors `α` and `β`. -/
lemma norm_weightedProd_apply_sq {M Lx Ly Zx Zy : ℕ} (Ls : ℕ) (hLs : Ls ≤ Ly)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ)
    {α : Fin Zx → ℝ} {β : Fin Zy → ℝ} (hZx : Zx ≤ Lx + Ly - 1)
    (hα : IsWeightVector α) (hβ : IsWeightVector β)
    (r s : Fin M × Fin Zy × Fin Zx) :
    ‖(weightedSeqMatrix Ls x α β hZx * (weightedFilterMatrix Ls hLs y α β hZx)ᴴ) r s‖ ^ 2 =
      α r.2.2 * α s.2.2 * β r.2.1 * β s.2.1 *
        ‖((rightCirculant (dopplerSeq Ly Ls (x r.1) r.2.1)) *
          (rightCirculant (dopplerFilter Lx Ls hLs (y s.1) s.2.1))ᴴ)
          ⟨r.2.2, lt_of_lt_of_le r.2.2.2 hZx⟩ ⟨s.2.2, lt_of_lt_of_le s.2.2.2 hZx⟩‖ ^ 2 := by
  have hα_nonneg : ∀ p : Fin Zx, 0 ≤ α p := ((isWeightVector_iff α).mp hα).1
  have hβ_nonneg : ∀ u : Fin Zy, 0 ≤ β u := ((isWeightVector_iff β).mp hβ).1
  rw [weightedProd_apply Ls hLs x y α β hZx r s, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  have hwt :
      (Real.sqrt (α r.2.2) * Real.sqrt (α s.2.2) *
        (Real.sqrt (β r.2.1) * Real.sqrt (β s.2.1))) ^ 2 =
      α r.2.2 * α s.2.2 * β r.2.1 * β s.2.1 := by
    calc
      (Real.sqrt (α r.2.2) * Real.sqrt (α s.2.2) *
          (Real.sqrt (β r.2.1) * Real.sqrt (β s.2.1))) ^ 2
          = (Real.sqrt (α r.2.2) ^ 2) * (Real.sqrt (α s.2.2) ^ 2) *
              (Real.sqrt (β r.2.1) ^ 2) * (Real.sqrt (β s.2.1) ^ 2) := by ring
      _ = α r.2.2 * α s.2.2 * β r.2.1 * β s.2.1 := by
          rw [Real.sq_sqrt (hα_nonneg _), Real.sq_sqrt (hα_nonneg _),
            Real.sq_sqrt (hβ_nonneg _), Real.sq_sqrt (hβ_nonneg _)]
  rw [hwt]

/-- The rank of `X * Yᴴ` is bounded above by
`lazRankBound M Zx Zy Lx Ly = min(M * Zx * Zy, Lx + Ly - 1)`. -/
theorem rank_weightedProd_le {M Lx Ly Zx Zy : ℕ} (Ls : ℕ) (hLs : Ls ≤ Ly)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ)
    (α : Fin Zx → ℝ) (β : Fin Zy → ℝ) (hZx : Zx ≤ Lx + Ly - 1) :
    (weightedSeqMatrix Ls x α β hZx * (weightedFilterMatrix Ls hLs y α β hZx)ᴴ).rank ≤
      lazRankBound M Zx Zy Lx Ly := by
  let X := weightedSeqMatrix Ls x α β hZx
  let Y := weightedFilterMatrix Ls hLs y α β hZx
  have h1 : (X * Yᴴ).rank ≤ X.rank := Matrix.rank_mul_le_left X Yᴴ
  have h2 : X.rank ≤ M * Zx * Zy := by
    calc
      X.rank ≤ Fintype.card (Fin M × Fin Zy × Fin Zx) := Matrix.rank_le_card_height X
      _ = M * (Zy * Zx) := by simp [Fintype.card_prod]
      _ = M * Zx * Zy := by ring
  have h3 : X.rank ≤ Lx + Ly - 1 := by
    simpa using Matrix.rank_le_card_width X
  rw [lazRankBound_def]
  exact le_min (le_trans h1 h2) (le_trans h1 h3)

/-- Under normalized weight vectors `α` and `β`, if each diagonal `(p, p)` entry of the
block-circulant product equals `aperiodicMismatchedCAF Ls x y m m 0 0`, then the trace of `X * Yᴴ`
equals `∑ m : Fin M, aperiodicMismatchedCAF Ls x y m m 0 0`. -/
theorem trace_weightedProd_eq {M Lx Ly Zx Zy : ℕ} (Ls : ℕ) (hLs : Ls ≤ Ly)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ)
    {α : Fin Zx → ℝ} {β : Fin Zy → ℝ} (hZx : Zx ≤ Lx + Ly - 1)
    (hα : IsWeightVector α) (hβ : IsWeightVector β)
    (h_diag : ∀ m : Fin M, ∀ p : Fin Zx, ∀ u : Fin Zy,
      ((rightCirculant (dopplerSeq Ly Ls (x m) u.1)) *
        (rightCirculant (dopplerFilter Lx Ls hLs (y m) u.1))ᴴ)
        ⟨p, lt_of_lt_of_le p.2 hZx⟩ ⟨p, lt_of_lt_of_le p.2 hZx⟩ =
        aperiodicMismatchedCAF Ls x y m m 0 0) :
    (weightedSeqMatrix Ls x α β hZx * (weightedFilterMatrix Ls hLs y α β hZx)ᴴ).trace =
      ∑ m : Fin M, aperiodicMismatchedCAF Ls x y m m 0 0 := by
  obtain ⟨hα_nonneg, hα_sum⟩ := (isWeightVector_iff α).mp hα
  obtain ⟨hβ_nonneg, hβ_sum⟩ := (isWeightVector_iff β).mp hβ
  rw [Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_prod_type]
  have hterm (u : Fin Zy) (p : Fin Zx) :
      (weightedSeqMatrix Ls x α β hZx * (weightedFilterMatrix Ls hLs y α β hZx)ᴴ)
        (m, u, p) (m, u, p) =
      ((α p * β u : ℝ) : ℂ) * aperiodicMismatchedCAF Ls x y m m 0 0 := by
    rw [weightedProd_apply Ls hLs x y α β hZx (m, u, p) (m, u, p), h_diag m p u]
    congr 2
    calc
      Real.sqrt (α p) * Real.sqrt (α p) * (Real.sqrt (β u) * Real.sqrt (β u))
          = (Real.sqrt (α p) * Real.sqrt (α p)) * (Real.sqrt (β u) * Real.sqrt (β u)) := by ring
      _ = α p * β u := by rw [Real.mul_self_sqrt (hα_nonneg p), Real.mul_self_sqrt (hβ_nonneg u)]
  simp only [Matrix.diag_apply]
  simp_rw [hterm, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  have hsum_wt :
      (∑ p : Fin Zx, ∑ u : Fin Zy, ((α p * β u : ℝ) : ℂ)) =
        (((∑ p : Fin Zx, α p) * (∑ u : Fin Zy, β u) : ℝ) : ℂ) := by
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
  rw [hsum_wt, hα_sum, hβ_sum]
  simp

/-- Squared Frobenius norm lower bound on `X * Yᴴ` when `0 < lazRankBound M Zx Zy Lx Ly`. -/
theorem frobenius_sq_weightedProd_ge {M Lx Ly Zx Zy : ℕ} (Ls : ℕ) (hLs : Ls ≤ Ly)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ)
    {α : Fin Zx → ℝ} {β : Fin Zy → ℝ} (hZx : Zx ≤ Lx + Ly - 1)
    (hα : IsWeightVector α) (hβ : IsWeightVector β)
    (hl : 0 < lazRankBound M Zx Zy Lx Ly)
    (h_diag : ∀ m : Fin M, ∀ p : Fin Zx, ∀ u : Fin Zy,
      ((rightCirculant (dopplerSeq Ly Ls (x m) u.1)) *
        (rightCirculant (dopplerFilter Lx Ls hLs (y m) u.1))ᴴ)
        ⟨p, lt_of_lt_of_le p.2 hZx⟩ ⟨p, lt_of_lt_of_le p.2 hZx⟩ =
        aperiodicMismatchedCAF Ls x y m m 0 0) :
    ‖∑ m : Fin M, aperiodicMismatchedCAF Ls x y m m 0 0‖ ^ 2 /
        (lazRankBound M Zx Zy Lx Ly : ℝ) ≤
      ‖weightedSeqMatrix Ls x α β hZx * (weightedFilterMatrix Ls hLs y α β hZx)ᴴ‖ ^ 2 := by
  let P := weightedSeqMatrix Ls x α β hZx * (weightedFilterMatrix Ls hLs y α β hZx)ᴴ
  have hl_pos : (0 : ℝ) < (lazRankBound M Zx Zy Lx Ly : ℝ) := Nat.cast_pos.mpr hl
  rw [div_le_iff₀ hl_pos]
  have htr : P.trace = ∑ m : Fin M, aperiodicMismatchedCAF Ls x y m m 0 0 :=
    trace_weightedProd_eq Ls hLs x y hZx hα hβ h_diag
  have hrk : (P.rank : ℝ) ≤ (lazRankBound M Zx Zy Lx Ly : ℝ) :=
    Nat.cast_le.mpr (rank_weightedProd_le Ls hLs x y α β hZx)
  calc
    ‖∑ m : Fin M, aperiodicMismatchedCAF Ls x y m m 0 0‖ ^ 2
        = ‖P.trace‖ ^ 2 := by rw [htr]
    _ ≤ (P.rank : ℝ) * ‖P‖ ^ 2 := norm_trace_sq_le_rank_mul_frobenius_sq P
    _ ≤ (lazRankBound M Zx Zy Lx Ly : ℝ) * ‖P‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hrk (sq_nonneg _)
    _ = ‖P‖ ^ 2 * (lazRankBound M Zx Zy Lx Ly : ℝ) := mul_comm _ _

private lemma sum_weight_prod_const {M Zx Zy : ℕ}
    {α : Fin Zx → ℝ} {β : Fin Zy → ℝ}
    (hα : IsWeightVector α) (hβ : IsWeightVector β) (c : ℝ) :
    ∑ r : Fin M × Fin Zy × Fin Zx, ∑ s : Fin M × Fin Zy × Fin Zx,
      α r.2.2 * α s.2.2 * β r.2.1 * β s.2.1 * c =
    (M : ℝ) ^ 2 * c := by
  have hα_sum : ∑ p : Fin Zx, α p = 1 := ((isWeightVector_iff α).mp hα).2
  have hβ_sum : ∑ u : Fin Zy, β u = 1 := ((isWeightVector_iff β).mp hβ).2
  have h1 :
      ∑ r : Fin M × Fin Zy × Fin Zx, α r.2.2 * β r.2.1 = (M : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum, hα_sum, hβ_sum]
    simp
  have hfact (r s : Fin M × Fin Zy × Fin Zx) :
      α r.2.2 * α s.2.2 * β r.2.1 * β s.2.1 * c =
        (α r.2.2 * β r.2.1) * ((α s.2.2 * β s.2.1) * c) := by ring
  simp_rw [hfact, ← Finset.mul_sum, ← Finset.sum_mul, h1]
  ring

private lemma sum_weight_prod_diag {M Zx Zy : ℕ}
    (α : Fin Zx → ℝ) (β : Fin Zy → ℝ) (f : Fin M → ℝ) :
    ∑ r : Fin M × Fin Zy × Fin Zx, ∑ s : Fin M × Fin Zy × Fin Zx,
      α r.2.2 * α s.2.2 * β r.2.1 * β s.2.1 *
        (if (r.1, r.2.2, r.2.1) = (s.1, s.2.2, s.2.1) then f r.1 else 0) =
    ∑ m : Fin M, ∑ p : Fin Zx, ∑ u : Fin Zy, f m * α p ^ 2 * β u ^ 2 := by
  have hinner (r : Fin M × Fin Zy × Fin Zx) :
      (∑ s : Fin M × Fin Zy × Fin Zx,
        α r.2.2 * α s.2.2 * β r.2.1 * β s.2.1 *
          (if (r.1, r.2.2, r.2.1) = (s.1, s.2.2, s.2.1) then f r.1 else 0)) =
      f r.1 * α r.2.2 ^ 2 * β r.2.1 ^ 2 := by
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte]
      ring
    · intro s _ hsr
      have hne : ¬((r.1, r.2.2, r.2.1) = (s.1, s.2.2, s.2.1)) := by
        intro heq
        apply hsr
        rcases r with ⟨m, u, p⟩
        rcases s with ⟨n, v, q⟩
        cases heq
        rfl
      simp [hne]
    · intro hr
      exact False.elim (hr (Finset.mem_univ r))
  simp_rw [hinner]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- Squared Frobenius norm upper bound on `X * Yᴴ` in terms of the zero-delay auto-ambiguity
maxima `zeroDelayMaxAFSq` and the LAZ sidelobe maximum `mismatchedMaxAFSq`. -/
theorem frobenius_sq_weightedProd_le {M Lx Ly Zx Zy : ℕ} (Ls : ℕ) (hLs : Ls ≤ Ly)
    (x : Fin M → Fin Lx → ℂ) (y : Fin M → Fin Ly → ℂ)
    {α : Fin Zx → ℝ} {β : Fin Zy → ℝ} (hZx : Zx ≤ Lx + Ly - 1)
    (hα : IsWeightVector α) (hβ : IsWeightVector β)
    (h_entry : ∀ m n : Fin M, ∀ p q : Fin Zx, ∀ u v : Fin Zy,
      ‖((rightCirculant (dopplerSeq Ly Ls (x m) u.1)) *
        (rightCirculant (dopplerFilter Lx Ls hLs (y n) v.1))ᴴ)
        ⟨p, lt_of_lt_of_le p.2 hZx⟩ ⟨q, lt_of_lt_of_le q.2 hZx⟩‖ ^ 2 ≤
        if (m, p, u) = (n, q, v) then zeroDelayMaxAFSq Ls x y Zy m
        else mismatchedMaxAFSq Ls x y Zx Zy) :
    ‖weightedSeqMatrix Ls x α β hZx * (weightedFilterMatrix Ls hLs y α β hZx)ᴴ‖ ^ 2 ≤
      (∑ m : Fin M, ∑ p : Fin Zx, ∑ u : Fin Zy,
        (zeroDelayMaxAFSq Ls x y Zy m - mismatchedMaxAFSq Ls x y Zx Zy) *
          α p ^ 2 * β u ^ 2) +
      (M : ℝ) ^ 2 * mismatchedMaxAFSq Ls x y Zx Zy := by
  let P := weightedSeqMatrix Ls x α β hZx * (weightedFilterMatrix Ls hLs y α β hZx)ᴴ
  let B := mismatchedMaxAFSq Ls x y Zx Zy
  let f : Fin M → ℝ := fun m => zeroDelayMaxAFSq Ls x y Zy m - B
  have hα_nonneg : ∀ p : Fin Zx, 0 ≤ α p := ((isWeightVector_iff α).mp hα).1
  have hβ_nonneg : ∀ u : Fin Zy, 0 ≤ β u := ((isWeightVector_iff β).mp hβ).1
  have hentry_bound (r s : Fin M × Fin Zy × Fin Zx) :
      ‖P r s‖ ^ 2 ≤
        α r.2.2 * α s.2.2 * β r.2.1 * β s.2.1 * B +
        α r.2.2 * α s.2.2 * β r.2.1 * β s.2.1 *
          (if (r.1, r.2.2, r.2.1) = (s.1, s.2.2, s.2.1) then f r.1 else 0) := by
    rw [norm_weightedProd_apply_sq Ls hLs x y hZx hα hβ r s]
    have hwt_nonneg : 0 ≤ α r.2.2 * α s.2.2 * β r.2.1 * β s.2.1 :=
      mul_nonneg (mul_nonneg (mul_nonneg (hα_nonneg _) (hα_nonneg _)) (hβ_nonneg _)) (hβ_nonneg _)
    have h_if :
        (if (r.1, r.2.2, r.2.1) = (s.1, s.2.2, s.2.1) then zeroDelayMaxAFSq Ls x y Zy r.1
          else B) =
        B + (if (r.1, r.2.2, r.2.1) = (s.1, s.2.2, s.2.1) then f r.1 else 0) := by
      split_ifs <;> simp [f]
    calc
      α r.2.2 * α s.2.2 * β r.2.1 * β s.2.1 *
          ‖((rightCirculant (dopplerSeq Ly Ls (x r.1) r.2.1)) *
            (rightCirculant (dopplerFilter Lx Ls hLs (y s.1) s.2.1))ᴴ)
            ⟨r.2.2, lt_of_lt_of_le r.2.2.2 hZx⟩ ⟨s.2.2, lt_of_lt_of_le s.2.2.2 hZx⟩‖ ^ 2
          ≤ α r.2.2 * α s.2.2 * β r.2.1 * β s.2.1 *
              (if (r.1, r.2.2, r.2.1) = (s.1, s.2.2, s.2.1) then zeroDelayMaxAFSq Ls x y Zy r.1
                else B) :=
            mul_le_mul_of_nonneg_left (h_entry r.1 s.1 r.2.2 s.2.2 r.2.1 s.2.1) hwt_nonneg
      _ = α r.2.2 * α s.2.2 * β r.2.1 * β s.2.1 *
            (B + (if (r.1, r.2.2, r.2.1) = (s.1, s.2.2, s.2.1) then f r.1 else 0)) := by
            rw [h_if]
      _ = α r.2.2 * α s.2.2 * β r.2.1 * β s.2.1 * B +
            α r.2.2 * α s.2.2 * β r.2.1 * β s.2.1 *
              (if (r.1, r.2.2, r.2.1) = (s.1, s.2.2, s.2.1) then f r.1 else 0) := by ring
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Complex.normSq_eq_norm_sq]
  calc
    ∑ r : Fin M × Fin Zy × Fin Zx, ∑ s : Fin M × Fin Zy × Fin Zx, ‖P r s‖ ^ 2
        ≤ ∑ r : Fin M × Fin Zy × Fin Zx, ∑ s : Fin M × Fin Zy × Fin Zx,
            (α r.2.2 * α s.2.2 * β r.2.1 * β s.2.1 * B +
              α r.2.2 * α s.2.2 * β r.2.1 * β s.2.1 *
                (if (r.1, r.2.2, r.2.1) = (s.1, s.2.2, s.2.1) then f r.1 else 0)) :=
          Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => hentry_bound r s
    _ = (∑ r : Fin M × Fin Zy × Fin Zx, ∑ s : Fin M × Fin Zy × Fin Zx,
          α r.2.2 * α s.2.2 * β r.2.1 * β s.2.1 * B) +
        (∑ r : Fin M × Fin Zy × Fin Zx, ∑ s : Fin M × Fin Zy × Fin Zx,
          α r.2.2 * α s.2.2 * β r.2.1 * β s.2.1 *
            (if (r.1, r.2.2, r.2.1) = (s.1, s.2.2, s.2.1) then f r.1 else 0)) := by
          simp_rw [Finset.sum_add_distrib]
    _ = (M : ℝ) ^ 2 * B +
        (∑ m : Fin M, ∑ p : Fin Zx, ∑ u : Fin Zy, f m * α p ^ 2 * β u ^ 2) := by
          rw [sum_weight_prod_const hα hβ B, sum_weight_prod_diag α β f]
    _ = (∑ m : Fin M, ∑ p : Fin Zx, ∑ u : Fin Zy,
          (zeroDelayMaxAFSq Ls x y Zy m - mismatchedMaxAFSq Ls x y Zx Zy) *
            α p ^ 2 * β u ^ 2) +
        (M : ℝ) ^ 2 * mismatchedMaxAFSq Ls x y Zx Zy := by
          rw [add_comm]

end WeightedProductBounds

end Papers.arxiv_2609_01112
