module

/- Source paper attribution (adapted work):
   Adapted from: George Henderson-Walshe (G. Henderson-Walshe), "The Buckyball Spectrum",
   arXiv:2609.03292v1 (2026-09-03), https://arxiv.org/abs/2609.03292v1.
   Copyright (c) 2026 George Henderson-Walshe, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Newton's Formula for Characteristic Polynomials and Power-Sum Traces

This module formalizes the characteristic-polynomial, elementary-symmetric, and Newton-recurrence
identities relating the eigenvalues (characteristic roots) of a square matrix or finite-dimensional
endomorphism to the traces of its powers, together with constructive recovery of the characteristic
polynomial from power-sum traces in characteristic zero. All declarations live in
`namespace Papers.arxiv_2609_03292`.

## Main declarations

* `matrix_charpoly_eq_multiset_prod_roots`: factored form of a split matrix characteristic
  polynomial over its multiset of roots.
* `matrix_coeff_charpoly_eq_neg_one_pow_mul_esymm`, `matrix_charpoly_eq_sum_esymm`: Vieta expansion
  of a split matrix characteristic polynomial in terms of the elementary symmetric functions of its
  characteristic roots.
* `matrix_trace_pow_eq_sum_roots_pow`, `linearMap_trace_pow_eq_sum_roots_pow`: the trace of the
  `k`-th power equals the `k`-th power sum of the characteristic roots when the characteristic
  polynomial splits.
* `matrix_mul_esymm_roots_charpoly_eq_sum`, `linearMap_mul_esymm_roots_charpoly_eq_sum`: Newton's
  recurrence expressing `r * e_r` of the characteristic roots in terms of power-sum traces and lower
  elementary symmetric functions.
* `newtonEsymm`, `newtonEsymm_zero`, `newtonEsymm_succ`, `newtonEsymm_congr`: constructive
  recursive recovery of elementary symmetric scalars from a power-sum sequence over a field.
* `newtonCharpoly`, `newtonSignedCharpoly` (with `_def`, `_zero`, `coeff_`, `eval_`, `_monic`, and
  `natDegree_` API lemmas): the monic and signed characteristic polynomials reconstructed from
  power sums.
* `linearMap_newtonEsymm_trace_pow_eq_coeff_reverse`,
  `linearMap_newtonCharpoly_trace_pow_eq_charpoly`,
  `linearMap_newtonSignedCharpoly_trace_pow_eq`,
  `linearMap_newtonEsymm_trace_pow_eq_esymm_roots`: recovery of the characteristic polynomial (and
  elementary symmetric functions of its roots when it splits) from power-sum traces of an
  endomorphism over a field of characteristic zero.
* `matrix_newtonEsymm_trace_pow_eq_coeff_charpolyRev`,
  `matrix_newtonEsymm_trace_pow_eq_esymm_roots`,
  `matrix_newtonCharpoly_trace_pow_eq_charpoly`,
  `matrix_newtonSignedCharpoly_trace_pow_eq`,
  `matrix_eval_newtonSignedCharpoly_eq_det_sub`: recovery of the characteristic polynomial of a
  matrix and of `det (M - t • 1)` from the power-sum traces `tr (M ^ r)`.

## Source correspondence

* Section 4 ("Newton's Formula", `buckyball_collated.tex`,
  lines 208–238, Equations (13)–(16)):
  - Factored and elementary-symmetric forms of the characteristic polynomial:
    `matrix_charpoly_eq_multiset_prod_roots`, `matrix_coeff_charpoly_eq_neg_one_pow_mul_esymm`,
    `matrix_charpoly_eq_sum_esymm`.
  - Power-sum trace formula: `matrix_trace_pow_eq_sum_roots_pow`,
    `linearMap_trace_pow_eq_sum_roots_pow`.
  - Newton's recurrence: `matrix_mul_esymm_roots_charpoly_eq_sum`,
    `linearMap_mul_esymm_roots_charpoly_eq_sum`.
  - Constructive trace-to-characteristic-polynomial recovery: `newtonEsymm`, `newtonCharpoly`,
    `newtonSignedCharpoly`, `linearMap_newtonEsymm_trace_pow_eq_coeff_reverse`,
    `linearMap_newtonCharpoly_trace_pow_eq_charpoly`,
    `linearMap_newtonSignedCharpoly_trace_pow_eq`,
    `linearMap_newtonEsymm_trace_pow_eq_esymm_roots`,
    `matrix_newtonEsymm_trace_pow_eq_coeff_charpolyRev`,
    `matrix_newtonEsymm_trace_pow_eq_esymm_roots`,
    `matrix_newtonCharpoly_trace_pow_eq_charpoly`,
    `matrix_newtonSignedCharpoly_trace_pow_eq`,
    `matrix_eval_newtonSignedCharpoly_eq_det_sub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_03292

open Finset Polynomial

private lemma neg_one_pow_eq_neg_mul {R : Type*} [Ring R] {m k : ℕ} (hk : k < m) :
    (-1 : R) ^ k = -((-1) ^ m * (-1) ^ (m - (k + 1))) := by
  conv_rhs =>
    rw [← pow_add, ← neg_one_mul, ← pow_succ']
    rw [show m + (m - (k + 1)) + 1 = 2 * (m - (k + 1)) + 2 + k by omega]
  simp [pow_add, pow_mul]

section MatrixSplits

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- When the characteristic polynomial of a square matrix `M` splits, it factors as the product of
`X - C μ` over the characteristic roots `μ` counted with algebraic multiplicity. -/
theorem matrix_charpoly_eq_multiset_prod_roots {M : Matrix n n K} (hM : M.charpoly.Splits) :
    M.charpoly = (M.charpoly.roots.map fun μ ↦ X - C μ).prod :=
  hM.eq_prod_roots_of_monic M.charpoly_monic

/-- Vieta's formula for a matrix whose characteristic polynomial splits: for `i ≤ Fintype.card n`,
the `i`-th coefficient of `M.charpoly` is `(-1) ^ (d - i)` times the `(d - i)`-th elementary
symmetric function of the characteristic roots, where `d = Fintype.card n`. -/
theorem matrix_coeff_charpoly_eq_neg_one_pow_mul_esymm {M : Matrix n n K} (hM : M.charpoly.Splits)
    {i : ℕ} (hi : i ≤ Fintype.card n) :
    M.charpoly.coeff i =
      (-1) ^ (Fintype.card n - i) * M.charpoly.roots.esymm (Fintype.card n - i) := by
  have hi' : i ≤ M.charpoly.natDegree := by simpa [Matrix.charpoly_natDegree_eq_dim] using hi
  have hcoeff := Polynomial.coeff_eq_esymm_roots_of_splits hM hi'
  simpa [Matrix.charpoly_natDegree_eq_dim, M.charpoly_monic.leadingCoeff] using hcoeff

/-- Elementary symmetric expansion of a split matrix characteristic polynomial: `M.charpoly` is
`∑ i ∈ range (d + 1), C ((-1) ^ (d - i) * e_{d - i}(roots)) * X ^ i` for `d = Fintype.card n`. -/
theorem matrix_charpoly_eq_sum_esymm {M : Matrix n n K} (hM : M.charpoly.Splits) :
    M.charpoly = ∑ i ∈ Finset.range (Fintype.card n + 1),
      C ((-1) ^ (Fintype.card n - i) * M.charpoly.roots.esymm (Fintype.card n - i)) * X ^ i := by
  conv_lhs =>
    rw [Polynomial.as_sum_range_C_mul_X_pow M.charpoly, Matrix.charpoly_natDegree_eq_dim]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [matrix_coeff_charpoly_eq_neg_one_pow_mul_esymm hM
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- When `M.charpoly` splits, the trace of `M ^ k` equals the `k`-th power sum of the
characteristic roots of `M`. -/
theorem matrix_trace_pow_eq_sum_roots_pow {M : Matrix n n K} (hM : M.charpoly.Splits) (k : ℕ) :
    (M ^ k).trace = (M.charpoly.roots.map (· ^ k)).sum := by
  simpa using Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits hM (X ^ k)

/-- **Newton's recurrence for characteristic roots of a matrix.** When `M.charpoly` splits, the
elementary symmetric functions `e_r` of its characteristic roots satisfy
`r * e_r = ∑ j ∈ Icc 1 r, (-1) ^ (j - 1) * tr (M ^ j) * e_{r - j}`. -/
theorem matrix_mul_esymm_roots_charpoly_eq_sum {M : Matrix n n K} (hM : M.charpoly.Splits)
    (r : ℕ) :
    (r : K) * M.charpoly.roots.esymm r =
      ∑ j ∈ Finset.Icc 1 r,
        (-1) ^ (j - 1) * (M ^ j).trace * M.charpoly.roots.esymm (r - j) := by
  have hmul := congrArg ((-1 : K) ^ r * ·) (M.mul_coeff_charpolyRev_eq_neg_sum r)
  simp only [Matrix.coeff_charpolyRev_eq_esymm_roots_charpoly_of_splits hM] at hmul
  have hlhs : (-1 : K) ^ r * ((r : K) * ((-1) ^ r * M.charpoly.roots.esymm r)) =
      (r : K) * M.charpoly.roots.esymm r := by
    calc
      (-1 : K) ^ r * ((r : K) * ((-1) ^ r * M.charpoly.roots.esymm r))
        = (r : K) * ((-1 : K) ^ (2 * r) * M.charpoly.roots.esymm r) := by
          rw [two_mul, pow_add]
          ring
      _ = (r : K) * M.charpoly.roots.esymm r := by
          simp [pow_mul]
  have hIcc : Finset.Icc 1 r = Finset.Ico 1 (r + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hlhs] at hmul
  rw [hmul, hIcc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, mul_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j < r := Finset.mem_range.mp hj
  rw [Nat.add_sub_cancel_left, show 1 + j = j + 1 by omega, neg_one_pow_eq_neg_mul hj']
  ring

end MatrixSplits

section LinearMapSplits

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- When `f.charpoly` splits, the trace of `f ^ k` equals the `k`-th power sum of the
characteristic roots of `f`. -/
theorem linearMap_trace_pow_eq_sum_roots_pow {f : Module.End K V} (hf : f.charpoly.Splits)
    (k : ℕ) :
    LinearMap.trace K V (f ^ k) = (f.charpoly.roots.map (· ^ k)).sum := by
  classical
  let b := Module.Free.chooseBasis K V
  rw [LinearMap.trace_eq_matrix_trace K b, ← LinearMap.toMatrix_pow,
    ← LinearMap.charpoly_toMatrix f b]
  exact matrix_trace_pow_eq_sum_roots_pow (by rwa [LinearMap.charpoly_toMatrix]) k

/-- **Newton's recurrence for characteristic roots of an endomorphism.** When `f.charpoly` splits,
the elementary symmetric functions `e_r` of its characteristic roots satisfy
`r * e_r = ∑ j ∈ Icc 1 r, (-1) ^ (j - 1) * tr (f ^ j) * e_{r - j}`. -/
theorem linearMap_mul_esymm_roots_charpoly_eq_sum {f : Module.End K V} (hf : f.charpoly.Splits)
    (r : ℕ) :
    (r : K) * f.charpoly.roots.esymm r =
      ∑ j ∈ Finset.Icc 1 r,
        (-1) ^ (j - 1) * LinearMap.trace K V (f ^ j) * f.charpoly.roots.esymm (r - j) := by
  classical
  let b := Module.Free.chooseBasis K V
  simp_rw [LinearMap.trace_eq_matrix_trace K b, ← LinearMap.toMatrix_pow]
  rw [← LinearMap.charpoly_toMatrix f b]
  exact matrix_mul_esymm_roots_charpoly_eq_sum (by rwa [LinearMap.charpoly_toMatrix]) r

end LinearMapSplits

section NewtonPoly

variable {F : Type*} [Field F]

/-- Constructive Newton elementary symmetric sequence associated to a power-sum sequence `p` over
a field `F`: `e₀ = 1` and `e_{n+1} = (n + 1)⁻¹ * ∑_{r=1}^{n+1} (-1)^{r-1} p_r e_{n+1-r}`. -/
@[expose]
def newtonEsymm (p : ℕ → F) : ℕ → F
  | 0 => 1
  | n + 1 =>
    ((n + 1 : F))⁻¹ *
      ∑ k ∈ Finset.range (n + 1), (-1) ^ k * p (k + 1) * newtonEsymm p (n - k)

/-- The `0`-th Newton elementary symmetric value is `1`. -/
@[simp]
theorem newtonEsymm_zero (p : ℕ → F) : newtonEsymm p 0 = 1 := by
  simp [newtonEsymm]

/-- Successor recurrence for `newtonEsymm` indexed over `Finset.Icc 1 (n + 1)`. -/
theorem newtonEsymm_succ (p : ℕ → F) (n : ℕ) :
    newtonEsymm p (n + 1) =
      ((n + 1 : F))⁻¹ *
        ∑ r ∈ Finset.Icc 1 (n + 1), (-1) ^ (r - 1) * p r * newtonEsymm p (n + 1 - r) := by
  have hIcc : Finset.Icc 1 (n + 1) = Finset.Ico 1 (n + 2) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [newtonEsymm, hIcc, Finset.sum_Ico_eq_sum_range, show n + 2 - 1 = n + 1 by omega]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.add_sub_cancel_left, add_comm 1 k, Nat.add_sub_add_right]

/-- `newtonEsymm p n` depends only on `p r` for `1 ≤ r ≤ n`. -/
theorem newtonEsymm_congr {p q : ℕ → F} {n : ℕ} (hpq : ∀ r ∈ Finset.Icc 1 n, p r = q r) :
    newtonEsymm p n = newtonEsymm q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [newtonEsymm_succ, newtonEsymm_succ]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr' := Finset.mem_Icc.mp hr
      rw [hpq r hr, ih (m + 1 - r) (by omega) fun j hj ↦ ?_]
      have hj' := Finset.mem_Icc.mp hj
      exact hpq j (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩)

/-- Monic degree-`d` characteristic polynomial reconstructed from a power-sum sequence `p` via
Newton's recurrence `newtonEsymm`. -/
@[expose]
noncomputable def newtonCharpoly (d : ℕ) (p : ℕ → F) : F[X] :=
  ∑ i ∈ Finset.range (d + 1), C ((-1) ^ (d - i) * newtonEsymm p (d - i)) * X ^ i

/-- Definitional expansion of `newtonCharpoly`. -/
theorem newtonCharpoly_def (d : ℕ) (p : ℕ → F) :
    newtonCharpoly d p =
      ∑ i ∈ Finset.range (d + 1), C ((-1) ^ (d - i) * newtonEsymm p (d - i)) * X ^ i :=
  rfl

/-- For `d = 0`, `newtonCharpoly 0 p` is `1`. -/
@[simp]
theorem newtonCharpoly_zero (p : ℕ → F) : newtonCharpoly 0 p = 1 := by
  simp [newtonCharpoly_def]

/-- For `i ≤ d`, the `i`-th coefficient of `newtonCharpoly d p` is
`(-1) ^ (d - i) * newtonEsymm p (d - i)`. -/
theorem coeff_newtonCharpoly_of_le (d : ℕ) (p : ℕ → F) {i : ℕ} (hi : i ≤ d) :
    (newtonCharpoly d p).coeff i = (-1) ^ (d - i) * newtonEsymm p (d - i) := by
  rw [newtonCharpoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji.symm]
  · intro hi'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hi'

/-- Coefficient formula for `newtonCharpoly d p` in every degree. -/
theorem coeff_newtonCharpoly (d : ℕ) (p : ℕ → F) (i : ℕ) :
    (newtonCharpoly d p).coeff i = if i ≤ d then (-1) ^ (d - i) * newtonEsymm p (d - i) else 0 := by
  split_ifs with hi
  · exact coeff_newtonCharpoly_of_le d p hi
  · rw [newtonCharpoly_def, finsetSum_coeff]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' : j ≠ i := by
      have := Finset.mem_range.mp hj
      omega
    rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hj')]

/-- Evaluation of `newtonCharpoly d p` at `t`. -/
theorem eval_newtonCharpoly (d : ℕ) (p : ℕ → F) (t : F) :
    (newtonCharpoly d p).eval t =
      ∑ i ∈ Finset.range (d + 1), (-1) ^ (d - i) * newtonEsymm p (d - i) * t ^ i := by
  simp [newtonCharpoly_def, eval_finsetSum]

private lemma degree_newtonCharpoly_init_lt (d : ℕ) (p : ℕ → F) :
    (∑ i ∈ Finset.range d, C ((-1) ^ (d - i) * newtonEsymm p (d - i)) * X ^ i).degree <
      (d : WithBot ℕ) := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun i hi ↦ ?_)
  exact (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.mpr (Finset.mem_range.mp hi))

/-- `newtonCharpoly d p` is monic of degree `d`. -/
theorem newtonCharpoly_monic (d : ℕ) (p : ℕ → F) : (newtonCharpoly d p).Monic := by
  rw [newtonCharpoly_def, Finset.sum_range_succ, Nat.sub_self, pow_zero, newtonEsymm_zero,
    mul_one, map_one, one_mul, add_comm]
  exact monic_X_pow_add (degree_newtonCharpoly_init_lt d p)

/-- The natural degree of `newtonCharpoly d p` is `d`. -/
theorem natDegree_newtonCharpoly (d : ℕ) (p : ℕ → F) : (newtonCharpoly d p).natDegree = d := by
  rw [newtonCharpoly_def, Finset.sum_range_succ, Nat.sub_self, pow_zero, newtonEsymm_zero,
    mul_one, map_one, one_mul]
  have hlt := degree_newtonCharpoly_init_lt d p
  rw [← degree_X_pow (R := F) d] at hlt
  rw [natDegree_add_eq_right_of_degree_lt hlt, natDegree_X_pow]

/-- Signed characteristic polynomial `(-1) ^ d * newtonCharpoly d p`, matching `det (M - t • 1)`. -/
@[expose]
noncomputable def newtonSignedCharpoly (d : ℕ) (p : ℕ → F) : F[X] :=
  (-1 : F[X]) ^ d * newtonCharpoly d p

/-- Definitional expansion of `newtonSignedCharpoly`. -/
theorem newtonSignedCharpoly_def (d : ℕ) (p : ℕ → F) :
    newtonSignedCharpoly d p = (-1 : F[X]) ^ d * newtonCharpoly d p :=
  rfl

/-- For `d = 0`, `newtonSignedCharpoly 0 p` is `1`. -/
@[simp]
theorem newtonSignedCharpoly_zero (p : ℕ → F) : newtonSignedCharpoly 0 p = 1 := by
  simp [newtonSignedCharpoly_def]

/-- Evaluation of `newtonSignedCharpoly d p` at `t`. -/
theorem eval_newtonSignedCharpoly (d : ℕ) (p : ℕ → F) (t : F) :
    (newtonSignedCharpoly d p).eval t = (-1) ^ d * (newtonCharpoly d p).eval t := by
  simp [newtonSignedCharpoly_def]

end NewtonPoly

section NewtonRecovery

variable {F : Type*} [Field F] [CharZero F]

section LinearMapRecovery

variable {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- Over a field of characteristic zero, `newtonEsymm` applied to the power-sum traces
`r ↦ tr (f ^ r)` recovers `(-1) ^ r` times the `r`-th coefficient of the reverse characteristic
polynomial `f.charpoly.reverse` in every degree `r`. -/
theorem linearMap_newtonEsymm_trace_pow_eq_coeff_reverse (f : Module.End F V) (r : ℕ) :
    newtonEsymm (fun j ↦ LinearMap.trace F V (f ^ j)) r =
      (-1) ^ r * f.charpoly.reverse.coeff r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    cases r with
    | zero =>
      simp [Polynomial.coeff_reverse, f.charpoly_monic.leadingCoeff]
    | succ n =>
      have hmul := LinearMap.mul_coeff_reverse_charpoly_eq_neg_sum f (n + 1)
      have hne : ((n + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
      have hsum :
          ∑ j ∈ Finset.range (n + 1),
            (-1) ^ j * LinearMap.trace F V (f ^ (j + 1)) *
              newtonEsymm (fun k ↦ LinearMap.trace F V (f ^ k)) (n - j) =
            ((n + 1 : ℕ) : F) * ((-1) ^ (n + 1) * f.charpoly.reverse.coeff (n + 1)) := by
        calc
          ∑ j ∈ Finset.range (n + 1),
              (-1) ^ j * LinearMap.trace F V (f ^ (j + 1)) *
                newtonEsymm (fun k ↦ LinearMap.trace F V (f ^ k)) (n - j)
            = ∑ j ∈ Finset.range (n + 1),
                (-1) ^ j * LinearMap.trace F V (f ^ (j + 1)) *
                  ((-1) ^ (n - j) * f.charpoly.reverse.coeff (n - j)) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [ih (n - j) (by have := Finset.mem_range.mp hj; omega)]
          _ = (-1) ^ (n + 1) * (-∑ j ∈ Finset.range (n + 1),
                f.charpoly.reverse.coeff (n + 1 - (j + 1)) *
                  LinearMap.trace F V (f ^ (j + 1))) := by
              rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hj' := Finset.mem_range.mp hj
              have hsq : (-1 : F) ^ (n - j) * (-1) ^ (n - j) = 1 := by
                rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
              rw [neg_one_pow_eq_neg_mul hj', Nat.succ_sub_succ]
              calc
                -((-1 : F) ^ (n + 1) * (-1) ^ (n - j)) * LinearMap.trace F V (f ^ (j + 1)) *
                    ((-1) ^ (n - j) * f.charpoly.reverse.coeff (n - j))
                  = -((-1 : F) ^ (n + 1) * (f.charpoly.reverse.coeff (n - j) *
                      LinearMap.trace F V (f ^ (j + 1)))) *
                      ((-1) ^ (n - j) * (-1) ^ (n - j)) := by
                    ring
                _ = -((-1 : F) ^ (n + 1) * (f.charpoly.reverse.coeff (n - j) *
                      LinearMap.trace F V (f ^ (j + 1)))) := by
                    rw [hsq, mul_one]
          _ = (-1) ^ (n + 1) * (((n + 1 : ℕ) : F) * f.charpoly.reverse.coeff (n + 1)) := by
              rw [← hmul]
          _ = ((n + 1 : ℕ) : F) * ((-1) ^ (n + 1) * f.charpoly.reverse.coeff (n + 1)) := by
              ring
      rw [newtonEsymm, hsum]
      push_cast
      rw [inv_mul_cancel_left₀ (by exact_mod_cast hne)]

/-- Over a field of characteristic zero, `newtonCharpoly d` applied to the power-sum traces
`r ↦ tr (f ^ r)` equals `f.charpoly` whenever `Module.finrank F V = d`. -/
theorem linearMap_newtonCharpoly_trace_pow_eq_charpoly (f : Module.End F V) {d : ℕ}
    (hd : Module.finrank F V = d) :
    newtonCharpoly d (fun r ↦ LinearMap.trace F V (f ^ r)) = f.charpoly := by
  have hdeg : f.charpoly.natDegree = d := by rw [LinearMap.charpoly_natDegree, hd]
  rw [newtonCharpoly_def]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow f.charpoly, hdeg]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [linearMap_newtonEsymm_trace_pow_eq_coeff_reverse, ← mul_assoc, ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_mul, Polynomial.coeff_reverse,
    Polynomial.revAt_le (hdeg ▸ Nat.sub_le d i), hdeg, Nat.sub_sub_self hid]

/-- Over a field of characteristic zero, `newtonSignedCharpoly d` applied to the power-sum traces
`r ↦ tr (f ^ r)` equals `(-1 : F[X]) ^ d * f.charpoly` whenever `Module.finrank F V = d`. -/
theorem linearMap_newtonSignedCharpoly_trace_pow_eq (f : Module.End F V) {d : ℕ}
    (hd : Module.finrank F V = d) :
    newtonSignedCharpoly d (fun r ↦ LinearMap.trace F V (f ^ r)) =
      (-1 : F[X]) ^ d * f.charpoly := by
  rw [newtonSignedCharpoly_def, linearMap_newtonCharpoly_trace_pow_eq_charpoly f hd]

/-- Over a field of characteristic zero, if `f.charpoly` splits, then `newtonEsymm` applied to the
power-sum traces `j ↦ tr (f ^ j)` equals the elementary symmetric function
`f.charpoly.roots.esymm r`. -/
theorem linearMap_newtonEsymm_trace_pow_eq_esymm_roots {f : Module.End F V} (hf : f.charpoly.Splits)
    (r : ℕ) :
    newtonEsymm (fun j ↦ LinearMap.trace F V (f ^ j)) r = f.charpoly.roots.esymm r := by
  classical
  let b := Module.Free.chooseBasis F V
  rw [linearMap_newtonEsymm_trace_pow_eq_coeff_reverse, ← LinearMap.charpoly_toMatrix f b,
    Matrix.reverse_charpoly,
    Matrix.coeff_charpolyRev_eq_esymm_roots_charpoly_of_splits
      (by rwa [LinearMap.charpoly_toMatrix]),
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

end LinearMapRecovery

section MatrixRecovery

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Over a field of characteristic zero, `newtonEsymm` applied to `j ↦ tr (M ^ j)` recovers
`(-1) ^ r` times the `r`-th coefficient of `M.charpolyRev`. -/
theorem matrix_newtonEsymm_trace_pow_eq_coeff_charpolyRev (M : Matrix n n F) (r : ℕ) :
    newtonEsymm (fun j ↦ (M ^ j).trace) r = (-1) ^ r * M.charpolyRev.coeff r := by
  have h := linearMap_newtonEsymm_trace_pow_eq_coeff_reverse (V := n → F) M.toLin' r
  simpa [← Matrix.toLin'_pow, Matrix.trace_toLin'_eq, Matrix.charpoly_toLin',
    Matrix.reverse_charpoly] using h

/-- Over a field of characteristic zero, if `M.charpoly` splits, then `newtonEsymm` applied to
`j ↦ tr (M ^ j)` equals `M.charpoly.roots.esymm r`. -/
theorem matrix_newtonEsymm_trace_pow_eq_esymm_roots {M : Matrix n n F} (hM : M.charpoly.Splits)
    (r : ℕ) :
    newtonEsymm (fun j ↦ (M ^ j).trace) r = M.charpoly.roots.esymm r := by
  rw [matrix_newtonEsymm_trace_pow_eq_coeff_charpolyRev,
    Matrix.coeff_charpolyRev_eq_esymm_roots_charpoly_of_splits hM, ← mul_assoc, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_mul]

/-- Over a field of characteristic zero, `newtonCharpoly (Fintype.card n)` applied to the
power-sum traces `r ↦ tr (M ^ r)` equals `M.charpoly`. -/
theorem matrix_newtonCharpoly_trace_pow_eq_charpoly (M : Matrix n n F) :
    newtonCharpoly (Fintype.card n) (fun r ↦ (M ^ r).trace) = M.charpoly := by
  have h := linearMap_newtonCharpoly_trace_pow_eq_charpoly (V := n → F) M.toLin'
    (Module.finrank_fintype_fun_eq_card F)
  simpa [← Matrix.toLin'_pow, Matrix.trace_toLin'_eq, Matrix.charpoly_toLin'] using h

/-- Over a field of characteristic zero, `newtonSignedCharpoly (Fintype.card n)` applied to the
power-sum traces `r ↦ tr (M ^ r)` equals `(-1 : F[X]) ^ Fintype.card n * M.charpoly`. -/
theorem matrix_newtonSignedCharpoly_trace_pow_eq (M : Matrix n n F) :
    newtonSignedCharpoly (Fintype.card n) (fun r ↦ (M ^ r).trace) =
      (-1 : F[X]) ^ Fintype.card n * M.charpoly := by
  rw [newtonSignedCharpoly_def, matrix_newtonCharpoly_trace_pow_eq_charpoly]

/-- Evaluating `newtonSignedCharpoly (Fintype.card n)` on the power-sum traces `r ↦ tr (M ^ r)`
at `t` computes `det (M - t • 1)`. -/
theorem matrix_eval_newtonSignedCharpoly_eq_det_sub (M : Matrix n n F) (t : F) :
    (newtonSignedCharpoly (Fintype.card n) (fun r ↦ (M ^ r).trace)).eval t = (M - t • 1).det := by
  rw [matrix_newtonSignedCharpoly_trace_pow_eq, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_neg, Polynomial.eval_one, Matrix.eval_charpoly, ← Matrix.det_neg, neg_sub,
    Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

end MatrixRecovery

end NewtonRecovery

end Papers.arxiv_2609_03292
