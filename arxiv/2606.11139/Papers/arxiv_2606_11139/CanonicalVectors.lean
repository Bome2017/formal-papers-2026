module

/- Source paper attribution (adapted work):
   Adapted from: Zichao Dong, Minghui Ouyang, and Lan Wei, "Sharp bounds on k-wise
   generalizations of oddtowns and eventowns", arXiv:2606.11139 (2026-06-09),
   https://arxiv.org/abs/2606.11139. Copyright (c) 2026 Zichao Dong, Minghui Ouyang,
   and Lan Wei, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Canonical Vectors, Basis Theorem, Shift Identities, Level, and Grade

This module formalizes the linear-algebraic preliminaries for $k$-wise oddtown and eventown
bounds over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$, covering extended binomial coefficients, the
infinite canonical sequences $\gamma^1, \gamma^2, \dots$, their truncation basis theorem, the
top-even coordinate property, left-shift identities, canonical decomposition, level, grade, the
$k = 3$ classification table, and level-counting.

Indexing uses 0-based coordinates throughout: `canonicalVec p j` represents the $(j + 1)$-th
coordinate of $\gamma^{p + 1}$, so `canonicalVec (2 * m)` represents $\gamma^{2m + 1}$ and
`canonicalVec (2 * m + 1)` represents $\gamma^{2m + 2}$.

## Main declarations

- **Extended binomials and canonical vectors**: `extendedBinom`, `canonicalVec`,
  `truncVec`, `shiftSeq`, `shiftVec`, `shiftVec_truncVec`.
- **Canonical basis theorem**: `sum_neg_one_pow_mul_choose_mul_extendedBinom`,
  `extendedBinom_zmod_two_eq_sum_Icc`, `binomWindowMat`,
  `isUnit_det_binomWindowMat_of_nonpos`, `permWindowEquiv`,
  `linearIndependent_canonicalVec`, `canonicalBasis`.
- **Top-even coordinate replacement**: `canonicalBasis_repr_canonicalVec_two_mul`,
  `linearIndependent_canonicalVec_top_even`, `span_canonicalVec_top_even`.
- **Shift identities**: `Papers.arxiv_2606_11139.sum_range_choose_eq_choose_succ`,
  `shiftSeq_canonicalVec_two_mul`, `shiftSeq_canonicalVec_two_mul_add_one`,
  `Papers.arxiv_2606_11139.shiftSeq_canonicalVec_mem_span`.
- **Canonical decomposition, level, grade, table, and counting**: `canonicalCoeff`,
  `canonicalLevel`, `canonicalGrade`, `canonicalLevel_trunc`,
  `canonicalGrade_trunc`, `canonicalLevel_trunc_sharp`,
  `canonicalTable_finThree`, `card_filter_canonicalLevel_le`.

## Source correspondence

From `odd_even_town.tex` (arXiv:2606.11139):
- Section 1 (lines 184–274): `canonicalVec`, `truncVec`, `shiftSeq`,
  `canonicalCoeff`, `canonicalLevel`, `canonicalGrade`, and the $k = 3$
  illustration table (`Papers.arxiv_2606_11139.canonicalTable_finThree`).
- Section 2 (`\label{sec:la_pre}`, lines 310–396):
  - Lemma 2 (`\label{lem:canonical}`, lines 213–215 and 318–365):
    `linearIndependent_canonicalVec`, `canonicalBasis`.
  - Corollary 5 (`\label{lem:top-even-coordinate}`, lines 367–373):
    `Papers.arxiv_2606_11139.canonicalBasis_repr_canonicalVec_two_mul`,
    `linearIndependent_canonicalVec_top_even`, `span_canonicalVec_top_even`.
  - Lemma 6 (`\label{lem:shift}`, lines 377–391): `shiftSeq_canonicalVec_two_mul`,
    `shiftSeq_canonicalVec_two_mul_add_one`, `shiftSeq_canonicalVec_mem_span`,
    `Papers.arxiv_2606_11139.shiftVec_truncVec`.
-/

@[expose] public section

namespace Papers.arxiv_2606_11139

/-! ### 1. Extended Binomial Coefficients and Canonical Vectors -/

section ExtendedBinom

/-- Extended integer binomial coefficient $\binom{x}{j}$ for `x : ℤ` and `j : ℕ`. -/
def extendedBinom (x : ℤ) (j : ℕ) : ℤ := Ring.choose x j
theorem extendedBinom_def (x : ℤ) (j : ℕ) : extendedBinom x j = Ring.choose x j := rfl
@[simp, grind =] theorem extendedBinom_natCast (n j : ℕ) :
    extendedBinom (n : ℤ) j = (n.choose j : ℤ) := Ring.choose_natCast n j
@[simp, grind =] theorem extendedBinom_zero_right (x : ℤ) : extendedBinom x 0 = 1 :=
  Ring.choose_zero_right x
@[simp, grind =] theorem extendedBinom_one_right (x : ℤ) : extendedBinom x 1 = x :=
  Ring.choose_one_right x
/-- Upper negation identity for `extendedBinom` at negated natural numbers:
`extendedBinom (-(i : ℤ)) j = (-1) ^ j * ((i + j - 1).choose j : ℤ)`. -/
theorem extendedBinom_neg (i j : ℕ) :
    extendedBinom (-(i : ℤ)) j = (-1) ^ j * ((i + j - 1).choose j : ℤ) := by
  rcases i with _ | i
  · cases j <;> simp [extendedBinom]
  · rw [extendedBinom, Ring.choose_neg, Units.smul_def, Int.coe_negOnePow_natCast, smul_eq_mul,
      show ((i + 1 : ℕ) : ℤ) + (j : ℤ) - 1 = ((i + j : ℕ) : ℤ) by omega,
      Ring.choose_natCast, show i + 1 + j - 1 = i + j by omega]
/-- Upper negation identity for `extendedBinom` at `-1 - (m : ℤ)`. -/
theorem extendedBinom_neg_one_sub (m j : ℕ) :
    extendedBinom (-1 - (m : ℤ)) j = (-1) ^ j * ((m + j).choose j : ℤ) := by
  rw [show (-1 : ℤ) - (m : ℤ) = -((m + 1 : ℕ) : ℤ) by omega, extendedBinom_neg,
    show m + 1 + j - 1 = m + j by omega]
/-- Upper negation identity for `extendedBinom` at `-(m : ℤ) - 1`. -/
theorem extendedBinom_neg_sub_one (m j : ℕ) :
    extendedBinom (-(m : ℤ) - 1) j = (-1) ^ j * ((m + j).choose j : ℤ) := by
  rw [show -(m : ℤ) - 1 = (-1 : ℤ) - (m : ℤ) by omega, extendedBinom_neg_one_sub]
/-- Pascal's identity for `extendedBinom`. -/
theorem extendedBinom_succ_succ (x : ℤ) (j : ℕ) :
    extendedBinom (x + 1) (j + 1) = extendedBinom x j + extendedBinom x (j + 1) :=
  Ring.choose_succ_succ x j

end ExtendedBinom

section CanonicalVec

/-- Infinite sequence of canonical vectors over `ZMod 2`. With 0-based indices `p` and `j`,
`canonicalVec p j` is the `(j + 1)`-th coordinate of `γ^{p + 1}`: `((m + j).choose j : ZMod 2)`
for `p = 2 * m`, and `(m.choose j : ZMod 2)` for `p = 2 * m + 1`. -/
def canonicalVec (p j : ℕ) : ZMod 2 :=
  if p % 2 = 0 then ((p / 2 + j).choose j : ZMod 2) else ((p / 2).choose j : ZMod 2)
/-- Definitional unfolding of `canonicalVec`. -/
theorem canonicalVec_def (p j : ℕ) : canonicalVec p j =
    if p % 2 = 0 then ((p / 2 + j).choose j : ZMod 2) else ((p / 2).choose j : ZMod 2) := rfl
@[simp, grind =] theorem canonicalVec_two_mul (m j : ℕ) :
    canonicalVec (2 * m) j = ((m + j).choose j : ZMod 2) := by simp [canonicalVec]
@[simp, grind =] theorem canonicalVec_two_mul_add_one (m j : ℕ) :
    canonicalVec (2 * m + 1) j = (m.choose j : ZMod 2) := by simp [canonicalVec, Nat.add_div]
@[simp, grind =] theorem canonicalVec_zero_eq_one (j : ℕ) : canonicalVec 0 j = 1 := by
  simpa using canonicalVec_two_mul 0 j
@[simp, grind =] theorem canonicalVec_one_eq (j : ℕ) :
    canonicalVec 1 j = if j = 0 then 1 else 0 := by
  have h := canonicalVec_two_mul_add_one 0 j; simp only [mul_zero, zero_add] at h
  cases j with | zero => simpa using h | succ j => simp [h]
/-- Expression of `canonicalVec (2 * m)` via `extendedBinom`. -/
theorem canonicalVec_two_mul_eq_extendedBinom (m j : ℕ) :
    canonicalVec (2 * m) j = (extendedBinom (-(m : ℤ) - 1) j : ZMod 2) := by
  rw [canonicalVec_two_mul, extendedBinom_neg_sub_one, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, ZMod.neg_eq_self_mod_two, one_pow, one_mul, Int.cast_natCast]
/-- Expression of `canonicalVec (2 * m + 1)` via `extendedBinom`. -/
theorem canonicalVec_two_mul_add_one_eq_extendedBinom (m j : ℕ) :
    canonicalVec (2 * m + 1) j = (extendedBinom (m : ℤ) j : ZMod 2) := by
  rw [canonicalVec_two_mul_add_one, extendedBinom_natCast, Int.cast_natCast]
/-- Unified expression of `canonicalVec` via `extendedBinom`. -/
theorem canonicalVec_eq_extendedBinom (p j : ℕ) : canonicalVec p j =
    if p % 2 = 0 then (extendedBinom (-(p / 2 : ℤ) - 1) j : ZMod 2)
    else (extendedBinom ((p / 2 : ℕ) : ℤ) j : ZMod 2) := by
  rcases Nat.even_or_odd' p with ⟨m, rfl | rfl⟩
  · simpa [Nat.mul_div_right _ zero_lt_two] using canonicalVec_two_mul_eq_extendedBinom m j
  · rw [ite_eq_right (by omega), show (2 * m + 1) / 2 = m by omega]
    exact canonicalVec_two_mul_add_one_eq_extendedBinom m j

/-- Truncate an infinite binary sequence `v : ℕ → ZMod 2` to its first `k` coordinates. -/
def truncVec (k : ℕ) (v : ℕ → ZMod 2) : Fin k → ZMod 2 := fun j ↦ v j.1
/-- Definitional unfolding of `truncVec`. -/
theorem truncVec_def (k : ℕ) (v : ℕ → ZMod 2) : truncVec k v = fun j ↦ v j.1 := rfl
@[simp, grind =] theorem truncVec_apply (k : ℕ) (v : ℕ → ZMod 2) (j : Fin k) :
    truncVec k v j = v j.1 := rfl
@[simp, grind =] theorem truncVec_zero (k : ℕ) : truncVec k 0 = 0 := rfl
@[simp, grind =] theorem truncVec_add (k : ℕ) (u v : ℕ → ZMod 2) :
    truncVec k (u + v) = truncVec k u + truncVec k v := rfl
@[simp, grind =] theorem truncVec_smul (k : ℕ) (c : ZMod 2) (v : ℕ → ZMod 2) :
    truncVec k (c • v) = c • truncVec k v := rfl
@[simp] theorem truncVec_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → ℕ → ZMod 2) :
    truncVec k (∑ i ∈ s, f i) = ∑ i ∈ s, truncVec k (f i) := by ext j; simp

/-- Left shift of an infinite binary sequence `v : ℕ → ZMod 2`. -/
def shiftSeq (v : ℕ → ZMod 2) : ℕ → ZMod 2 := fun j ↦ v (j + 1)
/-- Definitional unfolding of `shiftSeq`. -/
theorem shiftSeq_def (v : ℕ → ZMod 2) : shiftSeq v = fun j ↦ v (j + 1) := rfl
@[simp, grind =] theorem shiftSeq_apply (v : ℕ → ZMod 2) (j : ℕ) : shiftSeq v j = v (j + 1) := rfl
@[simp, grind =] theorem shiftSeq_zero : shiftSeq 0 = 0 := rfl
@[simp, grind =] theorem shiftSeq_add (u v : ℕ → ZMod 2) :
    shiftSeq (u + v) = shiftSeq u + shiftSeq v := rfl
@[simp, grind =] theorem shiftSeq_smul (c : ZMod 2) (v : ℕ → ZMod 2) :
    shiftSeq (c • v) = c • shiftSeq v := rfl
@[simp] theorem shiftSeq_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ZMod 2) :
    shiftSeq (∑ i ∈ s, f i) = ∑ i ∈ s, shiftSeq (f i) := by ext j; simp

/-- Left shift of a finite binary vector `v : Fin (k + 1) → ZMod 2` to `Fin k → ZMod 2`. -/
def shiftVec {k : ℕ} (v : Fin (k + 1) → ZMod 2) : Fin k → ZMod 2 := fun j ↦ v j.succ
/-- Definitional unfolding of `shiftVec`. -/
theorem shiftVec_def {k : ℕ} (v : Fin (k + 1) → ZMod 2) : shiftVec v = fun j ↦ v j.succ := rfl
@[simp, grind =] theorem shiftVec_apply {k : ℕ} (v : Fin (k + 1) → ZMod 2) (j : Fin k) :
    shiftVec v j = v j.succ := rfl
@[simp, grind =] theorem shiftVec_zero (k : ℕ) :
    shiftVec (0 : Fin (k + 1) → ZMod 2) = 0 := rfl
@[simp, grind =] theorem shiftVec_add {k : ℕ} (u v : Fin (k + 1) → ZMod 2) :
    shiftVec (u + v) = shiftVec u + shiftVec v := rfl
@[simp, grind =] theorem shiftVec_smul {k : ℕ} (c : ZMod 2) (v : Fin (k + 1) → ZMod 2) :
    shiftVec (c • v) = c • shiftVec v := rfl
@[simp] theorem shiftVec_sum {ι : Type*} {k : ℕ} (s : Finset ι) (f : ι → Fin (k + 1) → ZMod 2) :
    shiftVec (∑ i ∈ s, f i) = ∑ i ∈ s, shiftVec (f i) := by ext j; simp
/-- Shifting a `(k + 1)`-truncation agrees with truncating the shifted sequence to length `k`. -/
@[simp, grind =] theorem shiftVec_truncVec (k : ℕ) (v : ℕ → ZMod 2) :
    shiftVec (truncVec (k + 1) v) = truncVec k (shiftSeq v) := rfl

end CanonicalVec

/-! ### 2. Finite Differences, Window Matrices, and the Canonical Basis -/

section CanonicalBasis

private def fwdDiff (f : ℤ → ℤ) (a : ℤ) : ℤ := f (a + 1) - f a

private lemma sum_range_succ_choose_mul (k : ℕ) (g : ℕ → ℤ) :
    (∑ s ∈ Finset.range (k + 2), (-1 : ℤ) ^ (k + 1 - s) * ((k + 1).choose s : ℤ) * g s) =
      (∑ s ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - s) * (k.choose s : ℤ) * g (s + 1)) +
        ∑ s ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k + 1 - s) * (k.choose s : ℤ) * g s := by
  rw [Finset.sum_range_succ']; nth_rw 3 [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero]
  have hmid : (∑ s ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k + 1 - (s + 1)) * ((k + 1).choose (s + 1) : ℤ) * g (s + 1)) =
      (∑ s ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - s) * (k.choose s : ℤ) * g (s + 1)) +
        ∑ s ∈ Finset.range k, (-1 : ℤ) ^ (k - s) * (k.choose (s + 1) : ℤ) * g (s + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]; simp_rw [Nat.succ_sub_succ]
    simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero, one_mul]
    have hsplit : (∑ s ∈ Finset.range k,
          (-1 : ℤ) ^ (k - s) * ((k + 1).choose (s + 1) : ℤ) * g (s + 1)) =
        (∑ s ∈ Finset.range k, (-1 : ℤ) ^ (k - s) * (k.choose s : ℤ) * g (s + 1)) +
          ∑ s ∈ Finset.range k, (-1 : ℤ) ^ (k - s) * (k.choose (s + 1) : ℤ) * g (s + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [hsplit]; ring
  rw [hmid]; simp_rw [Nat.succ_sub_succ]; ring

private lemma fwdDiff_iter_eq_sum (k : ℕ) (f : ℤ → ℤ) (a : ℤ) : (fwdDiff^[k] f) a =
    ∑ s ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - s) * (k.choose s : ℤ) * f (a + s) := by
  induction k generalizing f a with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (fwdDiff f) a, sum_range_succ_choose_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hpow : (-1 : ℤ) ^ (k + 1 - s) = -((-1 : ℤ) ^ (k - s)) := by
      rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)), pow_succ]; ring
    simp only [fwdDiff, Nat.cast_add, Nat.cast_one, add_assoc]; rw [hpow]; ring

private lemma fwdDiff_iter_extendedBinom_eq_zero {j k : ℕ} (hjk : j < k) :
    (fwdDiff^[k] (fun x ↦ extendedBinom x j)) = 0 := by
  induction j generalizing k with
  | zero =>
    rcases k with _ | k; · omega
    have hiter : ∀ n, (fwdDiff^[n] (0 : ℤ → ℤ)) = 0 := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ihn => rw [Function.iterate_succ_apply,
          show fwdDiff 0 = 0 from funext fun _ ↦ by simp [fwdDiff], ihn]
    rw [Function.iterate_succ_apply,
      show fwdDiff (fun x ↦ extendedBinom x 0) = 0 from funext fun _ ↦ by simp [fwdDiff], hiter]
  | succ j ih =>
    rcases k with _ | k; · omega
    rw [Function.iterate_succ_apply,
      show fwdDiff (fun x ↦ extendedBinom x (j + 1)) = fun x ↦ extendedBinom x j from
        funext fun _ ↦ by simp [fwdDiff, extendedBinom_succ_succ]]
    exact ih (Nat.succ_lt_succ_iff.mp hjk)

/-- Finite-difference vanishing for `extendedBinom`: the `k`-th forward difference of
`fun x ↦ extendedBinom x j` vanishes identically whenever `j < k`. -/
theorem sum_neg_one_pow_mul_choose_mul_extendedBinom {j k : ℕ} (hjk : j < k) (a : ℤ) :
    ∑ s ∈ Finset.range (k + 1),
      (-1 : ℤ) ^ (k - s) * (k.choose s : ℤ) * extendedBinom (a + s) j = 0 := by
  rw [← fwdDiff_iter_eq_sum k (fun x ↦ extendedBinom x j) a]
  exact congrFun (fwdDiff_iter_extendedBinom_eq_zero hjk) a

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∑ s ∈ Finset.Icc 1 k, f s = ∑ i ∈ Finset.range k, f (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Finset.Ico_add_one_right_eq_Icc 1 (k + 1), Finset.sum_Ico_succ_top (Nat.succ_pos k)]
    simp [Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc, ih, Finset.sum_range_succ]

/-- Modulo `2`, `extendedBinom a j` is a linear combination of `extendedBinom (a + s) j` for
`1 ≤ s ≤ k` whenever `j < k`, with coefficient `1` at `s = k`. -/
theorem extendedBinom_zmod_two_eq_sum_Icc {j k : ℕ} (hjk : j < k) (a : ℤ) :
    (extendedBinom a j : ZMod 2) =
      ∑ s ∈ Finset.Icc 1 k, (k.choose s : ZMod 2) * (extendedBinom (a + s) j : ZMod 2) := by
  have hcast :
      ((∑ s ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k - s) * (k.choose s : ℤ) * extendedBinom (a + s) j : ℤ) : ZMod 2) = 0 := by
    rw [sum_neg_one_pow_mul_choose_mul_extendedBinom hjk a, Int.cast_zero]
  push_cast at hcast
  simp only [ZMod.neg_eq_self_mod_two 1, one_pow, one_mul] at hcast
  rw [Finset.sum_range_succ', ← sum_Icc_one_eq_sum_range k
    (fun s ↦ (k.choose s : ZMod 2) * (extendedBinom (a + s) j : ZMod 2))] at hcast
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_zero, add_zero] at hcast
  rwa [add_comm, add_eq_zero_iff_eq_neg, ZMod.neg_eq_self_mod_two] at hcast

/-- The `k × k` binary matrix with `(i, j)`-th entry `(extendedBinom (a + i.1) j.1 : ZMod 2)`. -/
def binomWindowMat (k : ℕ) (a : ℤ) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  Matrix.of fun i j ↦ (extendedBinom (a + i.1) j.1 : ZMod 2)
/-- Definitional unfolding of `binomWindowMat`. -/
theorem binomWindowMat_def (k : ℕ) (a : ℤ) :
    binomWindowMat k a = Matrix.of fun i j ↦ (extendedBinom (a + i.1) j.1 : ZMod 2) := rfl
@[simp, grind =] theorem binomWindowMat_apply (k : ℕ) (a : ℤ) (i j : Fin k) :
    binomWindowMat k a i j = (extendedBinom (a + i.1) j.1 : ZMod 2) := rfl
private lemma isLowerTriangular_binomWindowMat_zero (k : ℕ) :
    Matrix.IsLowerTriangular (binomWindowMat k 0) := by
  intro i j hij; rw [OrderDual.toDual_lt_toDual] at hij; change i.1 < j.1 at hij
  rw [binomWindowMat_apply, zero_add, extendedBinom_natCast, Int.cast_natCast,
    Nat.choose_eq_zero_of_lt hij, Nat.cast_zero]
/-- `binomWindowMat k 0` has determinant `1` over `ZMod 2`. -/
theorem det_binomWindowMat_zero (k : ℕ) : (binomWindowMat k 0).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_binomWindowMat_zero k)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [binomWindowMat_apply, zero_add, extendedBinom_natCast, Int.cast_natCast, Nat.choose_self,
    Nat.cast_one]
private def cyclicShiftDownEquiv (k : ℕ) : Equiv.Perm (Fin k) where
  toFun i := if h : i.1 = 0 then ⟨k - 1, Nat.sub_lt (Fin.pos i) Nat.one_pos⟩
    else ⟨i.1 - 1, by omega⟩
  invFun i := if h : i.1 + 1 = k then ⟨0, Fin.pos i⟩ else ⟨i.1 + 1, by omega⟩
  left_inv i := by
    ext; dsimp; by_cases h : i.1 = 0
    · simp [h, Nat.sub_add_cancel (Fin.pos i)]
    · simp [h, show i.1 - 1 + 1 ≠ k by omega]; omega
  right_inv i := by
    ext; dsimp; by_cases h : i.1 + 1 = k
    · simp [h]; omega
    · simp [h]
private lemma det_binomWindowMat_sub_one {k : ℕ} (a : ℤ) :
    (binomWindowMat k (a - 1)).det = (binomWindowMat k a).det := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Matrix.det_isEmpty]
  let last : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  let B := (binomWindowMat k a).updateRow last (fun j ↦ (extendedBinom (a - 1) j.1 : ZMod 2))
  have hrow : (fun j : Fin k ↦ (extendedBinom (a - 1) j.1 : ZMod 2)) =
      ∑ i : Fin k, (k.choose (i.1 + 1) : ZMod 2) • binomWindowMat k a i := by
    ext j; rw [Finset.sum_apply, extendedBinom_zmod_two_eq_sum_Icc j.2 (a - 1),
      sum_Icc_one_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun i ↦
        (k.choose (i + 1) : ZMod 2) * (extendedBinom (a - 1 + (i + 1 : ℕ)) j.1 : ZMod 2)) k]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Pi.smul_apply, smul_eq_mul, binomWindowMat_apply,
        show a - 1 + ((i.1 + 1 : ℕ) : ℤ) = a + (i.1 : ℤ) by omega]
  have hBdet : B.det = (binomWindowMat k a).det := by
    dsimp [B]; rw [hrow, Matrix.det_updateRow_sum, Nat.sub_add_cancel hk, Nat.choose_self,
      Nat.cast_one, one_smul]
  have hsub : binomWindowMat k (a - 1) = B.submatrix (cyclicShiftDownEquiv k) id := by
    ext i j; rw [Matrix.submatrix_apply, id_eq]
    by_cases hi : i.1 = 0
    · rw [show cyclicShiftDownEquiv k i = last by ext; simp [cyclicShiftDownEquiv, hi, last],
        binomWindowMat_apply, hi]; simp [B]
    · have hne : (⟨i.1 - 1, by omega⟩ : Fin k) ≠ last := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp [last] at this; omega
      rw [show cyclicShiftDownEquiv k i = ⟨i.1 - 1, by omega⟩ by
        ext; simp [cyclicShiftDownEquiv, hi]]
      simp only [B, Matrix.updateRow_ne hne, binomWindowMat_apply]
      rw [show a - 1 + (i.1 : ℤ) = a + ((i.1 - 1 : ℕ) : ℤ) by omega]
  rw [hsub, Matrix.det_permute, hBdet]
  have hsign : ((Equiv.Perm.sign (cyclicShiftDownEquiv k) : ℤˣ) : ZMod 2) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (cyclicShiftDownEquiv k)) with h | h <;>
      simp [h, ZMod.neg_eq_self_mod_two]
  rw [hsign, one_mul]
private lemma det_binomWindowMat_neg (k n : ℕ) : (binomWindowMat k (-(n : ℤ))).det = 1 := by
  induction n with
  | zero => simpa using det_binomWindowMat_zero k
  | succ n ih => rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by omega,
      det_binomWindowMat_sub_one, ih]
/-- For every nonpositive integer `a`, `binomWindowMat k a` has determinant `1` over `ZMod 2`. -/
theorem det_binomWindowMat_of_nonpos (k : ℕ) {a : ℤ} (ha : a ≤ 0) :
    (binomWindowMat k a).det = 1 := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.neg_nonneg.mpr ha)
  rw [show a = -(n : ℤ) by omega]; exact det_binomWindowMat_neg k n
/-- For every nonpositive integer `a`, `(binomWindowMat k a).det` is a unit in `ZMod 2`. -/
theorem isUnit_det_binomWindowMat_of_nonpos (k : ℕ) {a : ℤ} (ha : a ≤ 0) :
    IsUnit (binomWindowMat k a).det := by rw [det_binomWindowMat_of_nonpos k ha]; exact isUnit_one
/-- Row permutation matching `canonicalVec p.1` to row `-((k + 1) / 2) + i.1` of `binomWindowMat`.
Even indices `p = 2 * m` map to `(k + 1) / 2 - 1 - m`, and odd indices `p = 2 * m + 1` map to
`(k + 1) / 2 + m`. -/
def permWindowEquiv (k : ℕ) : Fin k ≃ Fin k where
  toFun p := if hp : p.1 % 2 = 0 then ⟨(k + 1) / 2 - 1 - p.1 / 2, by omega⟩
    else ⟨(k + 1) / 2 + p.1 / 2, by omega⟩
  invFun i := if hi : i.1 < (k + 1) / 2 then ⟨2 * ((k + 1) / 2 - 1 - i.1), by omega⟩
    else ⟨2 * (i.1 - (k + 1) / 2) + 1, by omega⟩
  left_inv p := by
    ext; dsimp; by_cases hp : p.1 % 2 = 0
    · simp [hp, show (k + 1) / 2 - 1 - p.1 / 2 < (k + 1) / 2 by omega]; omega
    · simp [hp, show ¬ ((k + 1) / 2 + p.1 / 2 < (k + 1) / 2) by omega]; omega
  right_inv i := by
    ext; dsimp; by_cases hi : i.1 < (k + 1) / 2
    · simp [hi, show (2 * ((k + 1) / 2 - 1 - i.1)) % 2 = 0 by omega]; omega
    · simp [hi]; omega
/-- `permWindowEquiv k` identifies `canonicalVec p.1 j.1` with the `(permWindowEquiv k p, j)`
entry of `binomWindowMat k (-(((k + 1) / 2 : ℕ) : ℤ))`. -/
theorem permWindowEquiv_apply (k : ℕ) (p j : Fin k) : canonicalVec p.1 j.1 =
    binomWindowMat k (-(((k + 1) / 2 : ℕ) : ℤ)) (permWindowEquiv k p) j := by
  rw [binomWindowMat_apply, canonicalVec_eq_extendedBinom]
  by_cases hp : p.1 % 2 = 0
  · rw [ite_eq_left hp, show -(((k + 1) / 2 : ℕ) : ℤ) + ((permWindowEquiv k p).1 : ℤ) =
      -(p.1 / 2 : ℤ) - 1 by simp [permWindowEquiv, hp]; omega]
  · rw [ite_eq_right hp, show -(((k + 1) / 2 : ℕ) : ℤ) + ((permWindowEquiv k p).1 : ℤ) =
      ((p.1 / 2 : ℕ) : ℤ) by simp [permWindowEquiv, hp]]
/-- Canonical linear independence (`\label{lem:canonical}`): for every `k`, the truncated canonical
vectors `truncVec k (canonicalVec 0), ..., truncVec k (canonicalVec (k - 1))` are linearly
independent over `ZMod 2`. -/
theorem linearIndependent_canonicalVec (k : ℕ) :
    LinearIndependent (ZMod 2) (fun p : Fin k ↦ truncVec k (canonicalVec p.1)) := by
  have hdet : (binomWindowMat k (-(((k + 1) / 2 : ℕ) : ℤ))).det ≠ 0 := by
    rw [det_binomWindowMat_of_nonpos k (by omega)]; exact one_ne_zero
  have hcomp : (fun p : Fin k ↦ truncVec k (canonicalVec p.1)) =
      (fun i : Fin k ↦ binomWindowMat k (-(((k + 1) / 2 : ℕ) : ℤ)) i) ∘ permWindowEquiv k := by
    ext p j; exact permWindowEquiv_apply k p j
  rw [hcomp]; exact (Matrix.linearIndependent_rows_of_det_ne_zero hdet).comp _
    (permWindowEquiv k).injective
/-- The canonical basis of `Fin k → ZMod 2` formed by the first `k` truncated canonical
vectors. -/
noncomputable def canonicalBasis (k : ℕ) : Module.Basis (Fin k) (ZMod 2) (Fin k → ZMod 2) :=
  Module.Basis.mk (linearIndependent_canonicalVec k) <| by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
    · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      exact ((linearIndependent_canonicalVec k).span_eq_top_of_card_eq_finrank
        (by simp [Module.finrank_fintype_fun_eq_card])).ge
@[simp] theorem canonicalBasis_apply (k : ℕ) (p : Fin k) :
    canonicalBasis k p = truncVec k (canonicalVec p.1) := Module.Basis.mk_apply _ _ p

end CanonicalBasis

/-! ### 3. Top-Even Coordinate Replacement -/

section TopEven

private lemma permWindowEquiv_two_mul_sub_one (t : ℕ) (ht : 1 ≤ t) :
    permWindowEquiv (2 * t) ⟨2 * t - 1, by omega⟩ = ⟨2 * t - 1, by omega⟩ := by
  ext; simp [permWindowEquiv, show (2 * t - 1) % 2 ≠ 0 by omega]; omega

/-- For `1 ≤ t`, expanding `truncVec (2 * t) (canonicalVec (2 * t))` (`γ^{2t + 1}_{[2t]}`) in
`canonicalBasis (2 * t)` gives coefficient `1` at `⟨2 * t - 1, _⟩` (`γ^{2t}_{[2t]}`). -/
theorem canonicalBasis_repr_canonicalVec_two_mul (t : ℕ) (ht : 1 ≤ t) :
    (canonicalBasis (2 * t)).repr (truncVec (2 * t) (canonicalVec (2 * t)))
      ⟨2 * t - 1, by omega⟩ = 1 := by
  let c : Fin (2 * t) → ZMod 2 :=
    fun p ↦ ((2 * t).choose ((permWindowEquiv (2 * t) p).1 + 1) : ZMod 2)
  have hexp : truncVec (2 * t) (canonicalVec (2 * t)) =
      ∑ p : Fin (2 * t), c p • canonicalBasis (2 * t) p := by
    ext j; rw [truncVec_apply, canonicalVec_two_mul_eq_extendedBinom,
      extendedBinom_zmod_two_eq_sum_Icc j.2 (-(t : ℤ) - 1), sum_Icc_one_eq_sum_range]
    have hsum1 : (∑ i ∈ Finset.range (2 * t), ((2 * t).choose (i + 1) : ZMod 2) *
          (extendedBinom (-(t : ℤ) - 1 + ((i + 1 : ℕ) : ℤ)) j.1 : ZMod 2)) =
        ∑ i : Fin (2 * t), ((2 * t).choose (i.1 + 1) : ZMod 2) *
          binomWindowMat (2 * t) (-(((2 * t + 1) / 2 : ℕ) : ℤ)) i j := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ ((2 * t).choose (i + 1) : ZMod 2) *
        (extendedBinom (-(t : ℤ) - 1 + ((i + 1 : ℕ) : ℤ)) j.1 : ZMod 2)) (2 * t)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [binomWindowMat_apply, show -(((2 * t + 1) / 2 : ℕ) : ℤ) + (i.1 : ℤ) =
          -(t : ℤ) - 1 + ((i.1 + 1 : ℕ) : ℤ) by omega]
    rw [hsum1, ← Equiv.sum_comp (permWindowEquiv (2 * t)), Finset.sum_apply]
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp [canonicalBasis_apply, truncVec_apply, permWindowEquiv_apply, c]
  rw [hexp, (canonicalBasis (2 * t)).repr_sum_self c]
  have hperm := congrArg Fin.val (permWindowEquiv_two_mul_sub_one t ht)
  dsimp at hperm; change c ⟨2 * t - 1, _⟩ = 1; dsimp [c]
  rw [hperm, Nat.sub_add_cancel (by omega), Nat.choose_self, Nat.cast_one]
/-- Replacing `γ^{2t}_{[2t]}` by `γ^{x}_{[2t]}` for `x ∈ {2 * t - 1, 2 * t}` preserves linear
independence over `ZMod 2`. -/
theorem linearIndependent_canonicalVec_top_even (t : ℕ) (ht : 1 ≤ t) {x : ℕ}
    (hx : x = 2 * t - 1 ∨ x = 2 * t) :
    LinearIndependent (ZMod 2) (fun p : Fin (2 * t) ↦
      if p.1 + 1 = 2 * t then truncVec (2 * t) (canonicalVec x)
      else truncVec (2 * t) (canonicalVec p.1)) := by
  rcases hx with rfl | rfl
  · convert linearIndependent_canonicalVec (2 * t) using 2 with p
    split_ifs with hp <;> [rw [show p.1 = 2 * t - 1 by omega]; rfl]
  · rw [Fintype.linearIndependent_iff]; intro g hg
    let last : Fin (2 * t) := ⟨2 * t - 1, by omega⟩
    have hcoeff : g last = 0 := by
      have hrepr := congrArg ((canonicalBasis (2 * t)).coord last) hg
      rw [map_sum, map_zero] at hrepr
      have hsingle : (∑ p : Fin (2 * t), (canonicalBasis (2 * t)).coord last
            (g p • if p.1 + 1 = 2 * t then truncVec (2 * t) (canonicalVec (2 * t))
              else truncVec (2 * t) (canonicalVec p.1))) = g last := by
        rw [Finset.sum_eq_single last]
        · simp only [show last.1 + 1 = 2 * t by simp [last]; omega, ↓reduceIte, map_smul,
            smul_eq_mul, Module.Basis.coord_apply]
          rw [canonicalBasis_repr_canonicalVec_two_mul t ht, mul_one]
        · intro p _ hpne
          have hp : p.1 + 1 ≠ 2 * t := fun heq ↦ hpne (Fin.ext (by dsimp [last]; omega))
          simp only [hp, ↓reduceIte, map_smul, smul_eq_mul, ← canonicalBasis_apply,
            Module.Basis.coord_apply, Module.Basis.repr_self_apply]
          rw [ite_eq_right hpne, mul_zero]
        · intro hmem; exact (hmem (Finset.mem_univ last)).elim
      rwa [hsingle] at hrepr
    have hg0 : ∑ p : Fin (2 * t), g p • truncVec (2 * t) (canonicalVec p.1) = 0 := by
      rw [← hg]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p = last
      · simp [hp, hcoeff]
      · simp [show p.1 + 1 ≠ 2 * t from fun heq ↦ hp (Fin.ext (by dsimp [last]; omega))]
    exact (Fintype.linearIndependent_iff.mp (linearIndependent_canonicalVec (2 * t))) g hg0
/-- Top-even coordinate spanning property (`\label{lem:top-even-coordinate}`): for `1 ≤ t` and
`x ∈ {2 * t - 1, 2 * t}`, the vectors `γ^1_{[2t]}, ..., γ^{2t - 1}_{[2t]}, γ^{x + 1}_{[2t]}`
span `Fin (2 * t) → ZMod 2`. -/
theorem span_canonicalVec_top_even (t : ℕ) (ht : 1 ≤ t) {x : ℕ}
    (hx : x = 2 * t - 1 ∨ x = 2 * t) :
    Submodule.span (ZMod 2) (Set.range fun p : Fin (2 * t) ↦
      if p.1 + 1 = 2 * t then truncVec (2 * t) (canonicalVec x)
      else truncVec (2 * t) (canonicalVec p.1)) = ⊤ := by
  have : Nonempty (Fin (2 * t)) := ⟨⟨0, by omega⟩⟩
  exact (linearIndependent_canonicalVec_top_even t ht hx).span_eq_top_of_card_eq_finrank
    (by simp [Module.finrank_fintype_fun_eq_card])

end TopEven

/-! ### 4. Shift Identities -/
section Shift

/-- Hockey-stick identity in `ℕ` (`range` form): `∑ l ∈ range m, l.choose j = m.choose (j + 1)`. -/
theorem sum_range_choose_eq_choose_succ (m j : ℕ) :
    ∑ l ∈ Finset.range m, l.choose j = m.choose (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, add_comm, Nat.choose_succ_succ]
/-- Odd-index shift identity (`γ^{2m + 1}`): left shift of `canonicalVec (2 * m)` equals
`∑ l ∈ range (m + 1), canonicalVec (2 * l)`. -/
theorem shiftSeq_canonicalVec_two_mul (m : ℕ) :
    shiftSeq (canonicalVec (2 * m)) = ∑ l ∈ Finset.range (m + 1), canonicalVec (2 * l) := by
  ext j; rw [shiftSeq_apply, canonicalVec_two_mul, Finset.sum_apply]
  have hcast : ((m + j + 1).choose (j + 1) : ZMod 2) =
      ∑ l ∈ Finset.range (m + 1), ((l + j).choose j : ZMod 2) := by
    rw [← Nat.sum_range_add_choose m j, Nat.cast_sum]
  rw [show m + (j + 1) = m + j + 1 by omega, hcast]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [canonicalVec_two_mul]
/-- Even-index shift identity (`γ^{2m + 2}`): left shift of `canonicalVec (2 * m + 1)` equals
`∑ l ∈ range m, canonicalVec (2 * l + 1)`. -/
theorem shiftSeq_canonicalVec_two_mul_add_one (m : ℕ) :
    shiftSeq (canonicalVec (2 * m + 1)) = ∑ l ∈ Finset.range m, canonicalVec (2 * l + 1) := by
  ext j; rw [shiftSeq_apply, canonicalVec_two_mul_add_one, Finset.sum_apply,
    ← sum_range_choose_eq_choose_succ m j, Nat.cast_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [canonicalVec_two_mul_add_one]
/-- Left shift of `canonicalVec p` lies in the `ZMod 2`-span of `canonicalVec 0, ..., p`. -/
theorem shiftSeq_canonicalVec_mem_span_succ (p : ℕ) :
    shiftSeq (canonicalVec p) ∈
      Submodule.span (ZMod 2) (Set.image canonicalVec (Finset.range (p + 1))) := by
  rcases Nat.even_or_odd' p with ⟨m, rfl | rfl⟩
  · rw [shiftSeq_canonicalVec_two_mul]; refine Submodule.sum_mem _ fun l hl ↦
      Submodule.subset_span ⟨2 * l, by rw [Finset.mem_coe, Finset.mem_range]; simp_all, rfl⟩
  · rw [shiftSeq_canonicalVec_two_mul_add_one]; refine Submodule.sum_mem _ fun l hl ↦
      Submodule.subset_span ⟨2 * l + 1, by
        rw [Finset.mem_range] at hl; rw [Finset.mem_coe, Finset.mem_range]; omega, rfl⟩
/-- Left shift of `canonicalVec (2 * m + 1)` lies strictly in the `ZMod 2`-span of
`canonicalVec 0, ..., canonicalVec (2 * m)`. -/
theorem shiftSeq_canonicalVec_two_mul_add_one_mem_span (m : ℕ) :
    shiftSeq (canonicalVec (2 * m + 1)) ∈
      Submodule.span (ZMod 2) (Set.image canonicalVec (Finset.range (2 * m + 1))) := by
  rw [shiftSeq_canonicalVec_two_mul_add_one]; refine Submodule.sum_mem _ fun l hl ↦
    Submodule.subset_span ⟨2 * l + 1, by
      rw [Finset.mem_range] at hl; rw [Finset.mem_coe, Finset.mem_range]; omega, rfl⟩
/-- Left-shift span consequence (`\label{lem:shift}`): for `1 ≤ k`,
`shiftSeq (canonicalVec (k - 1))` lies in the `ZMod 2`-span of
`canonicalVec 0, ..., canonicalVec (k - 1)`. -/
theorem shiftSeq_canonicalVec_mem_span (k : ℕ) (hk : 1 ≤ k) :
    shiftSeq (canonicalVec (k - 1)) ∈
      Submodule.span (ZMod 2) (Set.image canonicalVec (Finset.range k)) := by
  simpa [Nat.sub_add_cancel hk] using shiftSeq_canonicalVec_mem_span_succ (k - 1)

end Shift

/-! ### 5. Canonical Decomposition, Level, Grade, Table, and Level-Counting -/

section CanonicalDecomp

/-- The `p`-th coefficient of `α : Fin k → ZMod 2` in `canonicalBasis k`. -/
noncomputable def canonicalCoeff {k : ℕ} (α : Fin k → ZMod 2) (p : Fin k) : ZMod 2 :=
  (canonicalBasis k).repr α p
/-- Definitional unfolding of `canonicalCoeff`. -/
theorem canonicalCoeff_def {k : ℕ} (α : Fin k → ZMod 2) (p : Fin k) :
    canonicalCoeff α p = (canonicalBasis k).repr α p := rfl
/-- Canonical decomposition of `α : Fin k → ZMod 2` in `canonicalBasis k`. -/
theorem sum_canonicalCoeff_smul_canonicalVec {k : ℕ} (α : Fin k → ZMod 2) :
    ∑ p : Fin k, canonicalCoeff α p • truncVec k (canonicalVec p.1) = α := by
  simpa [canonicalCoeff] using (canonicalBasis k).sum_repr α
@[simp, grind =] theorem canonicalCoeff_zero {k : ℕ} (p : Fin k) :
    canonicalCoeff (0 : Fin k → ZMod 2) p = 0 := by simp [canonicalCoeff]
@[simp, grind =] theorem canonicalCoeff_add {k : ℕ} (α β : Fin k → ZMod 2) (p : Fin k) :
    canonicalCoeff (α + β) p = canonicalCoeff α p + canonicalCoeff β p := by simp [canonicalCoeff]
@[simp, grind =] theorem canonicalCoeff_smul {k : ℕ} (c : ZMod 2) (α : Fin k → ZMod 2)
    (p : Fin k) : canonicalCoeff (c • α) p = c * canonicalCoeff α p := by simp [canonicalCoeff]
theorem canonicalCoeff_sum {ι : Type*} {k : ℕ} (s : Finset ι) (f : ι → Fin k → ZMod 2)
    (p : Fin k) : canonicalCoeff (∑ i ∈ s, f i) p = ∑ i ∈ s, canonicalCoeff (f i) p := by
  simp [canonicalCoeff]
@[simp, grind =] theorem canonicalCoeff_canonicalVec {k : ℕ} (p q : Fin k) :
    canonicalCoeff (truncVec k (canonicalVec p.1)) q = if p = q then 1 else 0 := by
  simpa [canonicalCoeff] using (canonicalBasis k).repr_self_apply p q

/-- Uniqueness of the canonical decomposition coefficients. -/
theorem canonicalCoeff_unique {k : ℕ} {c : Fin k → ZMod 2} {α : Fin k → ZMod 2}
    (hc : ∑ p : Fin k, c p • truncVec k (canonicalVec p.1) = α) : c = canonicalCoeff α := by
  funext q
  have hrepr := congrArg (fun v ↦ (canonicalBasis k).repr v q)
    (show ∑ p : Fin k, c p • canonicalBasis k p = α by simpa [canonicalBasis_apply] using hc)
  rw [(canonicalBasis k).repr_sum_self c] at hrepr
  exact (by simpa [canonicalCoeff] using hrepr : c q = canonicalCoeff α q)
/-- Two vectors in `Fin k → ZMod 2` are equal if and only if their canonical coefficients agree. -/
theorem canonicalCoeff_eq_iff {k : ℕ} {α β : Fin k → ZMod 2} :
    canonicalCoeff α = canonicalCoeff β ↔ α = β :=
  ⟨fun h ↦ by
    rw [← sum_canonicalCoeff_smul_canonicalVec α, ← sum_canonicalCoeff_smul_canonicalVec β, h],
   fun h ↦ h ▸ rfl⟩

/-- The level of `α : Fin k → ZMod 2`: `max { (p + 1) / 2 : canonicalCoeff α p ≠ 0 }` (and `0`
when the support is empty). -/
noncomputable def canonicalLevel {k : ℕ} (α : Fin k → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun p : Fin k ↦ canonicalCoeff α p ≠ 0)).sup (fun p ↦ (p.1 + 1) / 2)
/-- Definitional unfolding of `canonicalLevel`. -/
theorem canonicalLevel_def {k : ℕ} (α : Fin k → ZMod 2) : canonicalLevel α =
    (Finset.univ.filter (fun p : Fin k ↦ canonicalCoeff α p ≠ 0)).sup (fun p ↦ (p.1 + 1) / 2) :=
  rfl
@[simp, grind =] theorem canonicalLevel_zero (k : ℕ) :
    canonicalLevel (0 : Fin k → ZMod 2) = 0 := by simp [canonicalLevel]
@[simp, grind =] theorem canonicalLevel_canonicalVec {k : ℕ} (p : Fin k) :
    canonicalLevel (truncVec k (canonicalVec p.1)) = (p.1 + 1) / 2 := by
  have hfilt : Finset.univ.filter
      (fun q : Fin k ↦ canonicalCoeff (truncVec k (canonicalVec p.1)) q ≠ 0) = {p} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, canonicalCoeff_canonicalVec,
      Finset.mem_singleton]; split_ifs with h <;> simp [eq_comm, *]
  rw [canonicalLevel, hfilt, Finset.sup_singleton]
/-- Characterization of `canonicalLevel α ≤ m` in terms of vanishing canonical coefficients. -/
theorem canonicalLevel_le_iff {k : ℕ} (α : Fin k → ZMod 2) (m : ℕ) :
    canonicalLevel α ≤ m ↔ ∀ p : Fin k, m < (p.1 + 1) / 2 → canonicalCoeff α p = 0 := by
  rw [canonicalLevel, Finset.sup_le_iff]; refine ⟨fun h p hgt ↦ ?_, fun h p hp ↦ ?_⟩
  · by_contra hne; have hp := h p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩); omega
  · by_contra hgt; exact (Finset.mem_filter.mp hp).2 (h p (Nat.lt_of_not_ge hgt))
/-- Alternate characterization of `canonicalLevel α ≤ m`: all coefficients with `2 * m + 1 ≤ p.1`
vanish. -/
theorem canonicalLevel_le_iff_two_mul_add_one_le {k : ℕ} (α : Fin k → ZMod 2) (m : ℕ) :
    canonicalLevel α ≤ m ↔ ∀ p : Fin k, 2 * m + 1 ≤ p.1 → canonicalCoeff α p = 0 := by
  rw [canonicalLevel_le_iff]; exact ⟨fun h p hp ↦ h p (by omega), fun h p hp ↦ h p (by omega)⟩

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma exists_mem_canonicalLevel_eq {k : ℕ} {α : Fin k → ZMod 2}
    (hpos : 0 < canonicalLevel α) :
    ∃ p : Fin k, canonicalCoeff α p ≠ 0 ∧ canonicalLevel α = (p.1 + 1) / 2 := by
  let S := Finset.univ.filter (fun p : Fin k ↦ canonicalCoeff α p ≠ 0)
  have hS : S.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : canonicalLevel α = 0 := by
      dsimp [canonicalLevel]; change S.sup (fun p ↦ (p.1 + 1) / 2) = 0
      rw [hempty, Finset.sup_empty]; rfl
    omega
  obtain ⟨p, hp, hmax⟩ := S.exists_mem_eq_sup' hS (fun p ↦ (p.1 + 1) / 2)
  exact ⟨p, (Finset.mem_filter.mp hp).2, by
    dsimp [canonicalLevel]; change S.sup (fun p ↦ (p.1 + 1) / 2) = _
    rw [← Finset.sup'_eq_sup hS, ← hmax]⟩
private lemma sum_fin_eq_sum_fin_castLE {M : Type*} [AddCommMonoid M] {d k : ℕ} (h : d ≤ k)
    (f : Fin k → M) (hf : ∀ p : Fin k, d ≤ p.1 → f p = 0) :
    ∑ p : Fin k, f p = ∑ i : Fin d, f (Fin.castLE h i) := by
  change ∑ p : Fin k, f p = ∑ i : Fin d, f (Fin.castLEEmb h i)
  rw [← Finset.sum_map _ (Fin.castLEEmb h) f]
  refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ hf p ?_).symm
  by_contra hlt
  exact hp (Finset.mem_map.mpr ⟨⟨p.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)

/-- A vector `α : Fin k → ZMod 2` has level `0` if and only if `α = 0` or `α = fun _ ↦ 1`. -/
theorem canonicalLevel_eq_zero_iff {k : ℕ} (α : Fin k → ZMod 2) :
    canonicalLevel α = 0 ↔ α = 0 ∨ α = (fun _ ↦ 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨fun _ ↦ Or.inl (Subsingleton.elim α 0), fun _ ↦ by
      rw [Subsingleton.elim α 0, canonicalLevel_zero]⟩
  · constructor
    · intro h; have hle := (canonicalLevel_le_iff_two_mul_add_one_le α 0).mp h.le
      let p0 : Fin k := ⟨0, hk⟩
      have hexp : α = canonicalCoeff α p0 • truncVec k (canonicalVec 0) := by
        nth_rw 1 [← sum_canonicalCoeff_smul_canonicalVec α]
        exact Finset.sum_eq_single p0 (fun p _ hpne ↦ by
          rw [hle p (by by_contra hp0; exact hpne (Fin.ext (by dsimp [p0]; omega))), zero_smul])
          (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)
      rcases zmod_two_eq_zero_or_one (canonicalCoeff α p0) with hc | hc
      · left; rw [hexp, hc, zero_smul]
      · right; rw [hexp, hc, one_smul]; ext i; simp
    · rintro (rfl | rfl)
      · exact canonicalLevel_zero k
      · rw [show (fun _ : Fin k ↦ (1 : ZMod 2)) = truncVec k (canonicalVec 0) by ext i; simp]
        simpa using canonicalLevel_canonicalVec (⟨0, hk⟩ : Fin k)
/-- Twice the canonical level of `α : Fin k → ZMod 2` never exceeds `k`. -/
theorem two_mul_canonicalLevel_le {k : ℕ} (α : Fin k → ZMod 2) : 2 * canonicalLevel α ≤ k := by
  rcases Nat.eq_zero_or_pos (canonicalLevel α) with h0 | hpos
  · rw [h0, mul_zero]; exact Nat.zero_le k
  · obtain ⟨p, _, hsup⟩ := exists_mem_canonicalLevel_eq hpos; rw [hsup]; have hpk := p.2; omega
/-- Subadditivity of `canonicalLevel`. -/
theorem canonicalLevel_add_le {k : ℕ} (α β : Fin k → ZMod 2) :
    canonicalLevel (α + β) ≤ max (canonicalLevel α) (canonicalLevel β) := by
  rw [canonicalLevel_le_iff]; intro p hp
  have h1 := (canonicalLevel_le_iff α _).mp (le_max_left _ _) p hp
  have h2 := (canonicalLevel_le_iff β _).mp (le_max_right _ _) p hp
  rw [canonicalCoeff_add, h1, h2, add_zero]
/-- If `canonicalLevel β < canonicalLevel α`, then `canonicalLevel (α + β) = canonicalLevel α`. -/
theorem canonicalLevel_add_eq_of_lt {k : ℕ} {α β : Fin k → ZMod 2}
    (h : canonicalLevel β < canonicalLevel α) : canonicalLevel (α + β) = canonicalLevel α := by
  refine le_antisymm ((canonicalLevel_add_le α β).trans (max_le le_rfl h.le)) ?_
  obtain ⟨p, hap, hsup⟩ := exists_mem_canonicalLevel_eq (Nat.lt_of_le_of_lt (Nat.zero_le _) h)
  have hbp : canonicalCoeff β p = 0 :=
    (canonicalLevel_le_iff β (canonicalLevel β)).mp le_rfl p (hsup ▸ h)
  have hmem : p ∈ Finset.univ.filter (fun q : Fin k ↦ canonicalCoeff (α + β) q ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ p, by rw [canonicalCoeff_add, hbp, add_zero]; exact hap⟩
  rw [hsup]; exact Finset.le_sup (f := fun q : Fin k ↦ (q.1 + 1) / 2) hmem
/-- Truncating a vector whose canonical coefficients above `k₁` vanish preserves
`canonicalCoeff` on `Fin k₁`. -/
theorem canonicalCoeff_trunc_of_forall_eq_zero {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    {α : Fin k₂ → ZMod 2} (hz : ∀ p : Fin k₂, k₁ ≤ p.1 → canonicalCoeff α p = 0)
    (p : Fin k₁) :
    canonicalCoeff (fun i : Fin k₁ ↦ α (Fin.castLE h i)) p =
      canonicalCoeff α (Fin.castLE h p) := by
  let c : Fin k₁ → ZMod 2 := fun q ↦ canonicalCoeff α (Fin.castLE h q)
  have hsum : ∑ q : Fin k₁, c q • truncVec k₁ (canonicalVec q.1) =
      fun i : Fin k₁ ↦ α (Fin.castLE h i) := by
    ext i; have hi := congrFun (sum_canonicalCoeff_smul_canonicalVec α) (Fin.castLE h i)
    rw [Finset.sum_apply, ← hi, Finset.sum_apply]
    exact (sum_fin_eq_sum_fin_castLE h
      (fun q ↦ (canonicalCoeff α q • truncVec k₂ (canonicalVec q.1)) (Fin.castLE h i))
      fun q hq ↦ by simp [hz q hq]).symm
  exact (congrFun (canonicalCoeff_unique hsum) p).symm
/-- Truncating `α : Fin k₂ → ZMod 2` to `k₁ ≤ k₂` preserves `canonicalCoeff` on `Fin k₁`
whenever `canonicalLevel α = 0 ∨ 2 * canonicalLevel α < k₁`. -/
theorem canonicalCoeff_trunc {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {α : Fin k₂ → ZMod 2}
    (ht : canonicalLevel α = 0 ∨ 2 * canonicalLevel α < k₁) (p : Fin k₁) :
    canonicalCoeff (fun i : Fin k₁ ↦ α (Fin.castLE h i)) p =
      canonicalCoeff α (Fin.castLE h p) := by
  rcases ht with h0 | hlt
  · rcases (canonicalLevel_eq_zero_iff α).mp h0 with rfl | rfl
    · change canonicalCoeff (0 : Fin k₁ → ZMod 2) p = canonicalCoeff (0 : Fin k₂ → ZMod 2) _; simp
    · have hk1 : 1 ≤ k₁ := Nat.succ_le_of_lt p.pos
      have hk2 : 1 ≤ k₂ := hk1.trans h
      rw [show (fun _ : Fin k₁ ↦ (1 : ZMod 2)) = truncVec k₁ (canonicalVec 0) by ext i; simp,
        show (fun _ : Fin k₂ ↦ (1 : ZMod 2)) = truncVec k₂ (canonicalVec 0) by ext i; simp]
      change canonicalCoeff (truncVec k₁ (canonicalVec (⟨0, hk1⟩ : Fin k₁).1)) p =
        canonicalCoeff (truncVec k₂ (canonicalVec (⟨0, hk2⟩ : Fin k₂).1)) (Fin.castLE h p)
      rw [canonicalCoeff_canonicalVec, canonicalCoeff_canonicalVec]; simp [Fin.ext_iff]
  · refine canonicalCoeff_trunc_of_forall_eq_zero h (fun q hq ↦ ?_) p
    exact (canonicalLevel_le_iff_two_mul_add_one_le α (canonicalLevel α)).mp le_rfl q (by omega)
/-- Truncating `α : Fin k₂ → ZMod 2` to `k₁ ≤ k₂` preserves `canonicalLevel` whenever
`canonicalLevel α = 0 ∨ 2 * canonicalLevel α < k₁`. -/
theorem canonicalLevel_trunc {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {α : Fin k₂ → ZMod 2}
    (ht : canonicalLevel α = 0 ∨ 2 * canonicalLevel α < k₁) :
    canonicalLevel (fun i : Fin k₁ ↦ α (Fin.castLE h i)) = canonicalLevel α := by
  rcases ht with h0 | hlt
  · rw [h0]; rcases (canonicalLevel_eq_zero_iff α).mp h0 with rfl | rfl
    · exact canonicalLevel_zero k₁
    · exact (canonicalLevel_eq_zero_iff _).mpr (Or.inr rfl)
  · refine le_antisymm ?_ ?_
    · rw [canonicalLevel_le_iff]; intro p hp; rw [canonicalCoeff_trunc h (Or.inr hlt) p]
      exact (canonicalLevel_le_iff α (canonicalLevel α)).mp le_rfl (Fin.castLE h p) hp
    · rcases Nat.eq_zero_or_pos (canonicalLevel α) with h0 | hpos
      · rw [h0]; exact Nat.zero_le _
      · obtain ⟨p, hpne, hsup⟩ := exists_mem_canonicalLevel_eq hpos
        let p₁ : Fin k₁ := ⟨p.1, by omega⟩
        have hne : canonicalCoeff (fun i : Fin k₁ ↦ α (Fin.castLE h i)) p₁ ≠ 0 := by
          rw [canonicalCoeff_trunc h (Or.inr hlt) p₁]; exact hpne
        rw [hsup]; exact Finset.le_sup (f := fun q : Fin k₁ ↦ (q.1 + 1) / 2)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ p₁, hne⟩)

/-- The grade of `α : Fin k → ZMod 2`: `0` when `canonicalLevel α = 0`, `2` when
`0 < canonicalLevel α`, `2 * canonicalLevel α < k`, and both `2 * t - 1` and `2 * t` have
coefficient `1`, and `1` otherwise when `0 < canonicalLevel α`. -/
noncomputable def canonicalGrade {k : ℕ} (α : Fin k → ZMod 2) : ℕ :=
  let t := canonicalLevel α
  if t = 0 then 0
  else if hlt : 2 * t < k then
    if canonicalCoeff α ⟨2 * t - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hlt⟩ = 1 ∧
        canonicalCoeff α ⟨2 * t, hlt⟩ = 1 then 2 else 1
  else 1
/-- Definitional unfolding of `canonicalGrade`. -/
theorem canonicalGrade_def {k : ℕ} (α : Fin k → ZMod 2) : canonicalGrade α =
    if canonicalLevel α = 0 then 0
    else if hlt : 2 * canonicalLevel α < k then
      if canonicalCoeff α
            ⟨2 * canonicalLevel α - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hlt⟩ = 1 ∧
          canonicalCoeff α ⟨2 * canonicalLevel α, hlt⟩ = 1 then 2 else 1
    else 1 := rfl
/-- `canonicalGrade α = 0` when `canonicalLevel α = 0`. -/
theorem canonicalGrade_eq_zero_of_level_zero {k : ℕ} {α : Fin k → ZMod 2}
    (h : canonicalLevel α = 0) : canonicalGrade α = 0 := by simp [canonicalGrade, h]
@[simp, grind =] theorem canonicalGrade_zero (k : ℕ) :
    canonicalGrade (0 : Fin k → ZMod 2) = 0 :=
  canonicalGrade_eq_zero_of_level_zero (canonicalLevel_zero k)
/-- `canonicalGrade α = 0` if and only if `canonicalLevel α = 0`. -/
theorem canonicalGrade_eq_zero_iff {k : ℕ} (α : Fin k → ZMod 2) :
    canonicalGrade α = 0 ↔ canonicalLevel α = 0 := by
  rw [canonicalGrade_def]; split_ifs <;> simp_all
/-- When `0 < canonicalLevel α`, `canonicalGrade α` is `1` or `2`. -/
theorem canonicalGrade_eq_one_or_two_of_pos {k : ℕ} {α : Fin k → ZMod 2}
    (h : 0 < canonicalLevel α) : canonicalGrade α = 1 ∨ canonicalGrade α = 2 := by
  rw [canonicalGrade_def, ite_eq_right h.ne']; split_ifs <;> simp
/-- Characterization of `canonicalGrade α = 2`. -/
theorem canonicalGrade_eq_two_iff {k : ℕ} (α : Fin k → ZMod 2) :
    canonicalGrade α = 2 ↔ 0 < canonicalLevel α ∧ ∃ hlt : 2 * canonicalLevel α < k,
      canonicalCoeff α ⟨2 * canonicalLevel α - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hlt⟩ = 1 ∧
        canonicalCoeff α ⟨2 * canonicalLevel α, hlt⟩ = 1 := by
  rw [canonicalGrade_def]; by_cases h0 : canonicalLevel α = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, Nat.pos_of_ne_zero h0, true_and]
    by_cases hlt : 2 * canonicalLevel α < k
    · simp only [hlt, ↓reduceDIte, exists_true_left]; split_ifs with hc <;> simp [hc]
    · simp [hlt]
/-- Characterization of `canonicalGrade α = 1`. -/
theorem canonicalGrade_eq_one_iff {k : ℕ} (α : Fin k → ZMod 2) :
    canonicalGrade α = 1 ↔ 0 < canonicalLevel α ∧ ∀ hlt : 2 * canonicalLevel α < k,
      canonicalCoeff α ⟨2 * canonicalLevel α - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hlt⟩ = 0 ∨
        canonicalCoeff α ⟨2 * canonicalLevel α, hlt⟩ = 0 := by
  rw [canonicalGrade_def]; by_cases h0 : canonicalLevel α = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, Nat.pos_of_ne_zero h0, true_and]
    by_cases hlt : 2 * canonicalLevel α < k
    · simp only [hlt, ↓reduceDIte, forall_true_left]
      rcases zmod_two_eq_zero_or_one (canonicalCoeff α ⟨2 * canonicalLevel α - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hlt⟩) with h1 | h1 <;>
        rcases zmod_two_eq_zero_or_one (canonicalCoeff α ⟨2 * canonicalLevel α, hlt⟩)
          with h2 | h2 <;> simp [h1, h2]
    · simp [hlt]
/-- Truncating `α : Fin k₂ → ZMod 2` to `k₁ ≤ k₂` preserves `canonicalGrade` whenever
`canonicalLevel α = 0 ∨ 2 * canonicalLevel α < k₁`. -/
theorem canonicalGrade_trunc {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {α : Fin k₂ → ZMod 2}
    (ht : canonicalLevel α = 0 ∨ 2 * canonicalLevel α < k₁) :
    canonicalGrade (fun i : Fin k₁ ↦ α (Fin.castLE h i)) = canonicalGrade α := by
  let α₁ : Fin k₁ → ZMod 2 := fun i ↦ α (Fin.castLE h i)
  have hlev : canonicalLevel α₁ = canonicalLevel α := canonicalLevel_trunc h ht
  by_cases h0 : canonicalLevel α = 0
  · rw [canonicalGrade_eq_zero_of_level_zero (hlev.trans h0),
      canonicalGrade_eq_zero_of_level_zero h0]
  · have hlt : 2 * canonicalLevel α < k₁ := ht.resolve_left h0
    have hpos : 0 < canonicalLevel α := Nat.pos_of_ne_zero h0
    have hpos1 : 0 < canonicalLevel α₁ := hlev.symm ▸ hpos
    have hlt2 : 2 * canonicalLevel α < k₂ := lt_of_lt_of_le hlt h
    have hlt1 : 2 * canonicalLevel α₁ < k₁ := hlev.symm ▸ hlt
    have hiff2 : canonicalGrade α₁ = 2 ↔ canonicalGrade α = 2 := by
      rw [canonicalGrade_eq_two_iff, canonicalGrade_eq_two_iff]
      have hc1 : canonicalCoeff α₁ ⟨2 * canonicalLevel α₁ - 1,
            Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hlt1⟩ =
          canonicalCoeff α ⟨2 * canonicalLevel α - 1,
            Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hlt2⟩ := by
        convert canonicalCoeff_trunc h (Or.inr hlt)
          ⟨2 * canonicalLevel α₁ - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hlt1⟩ using 2
        ext; simp [hlev]
      have hc2 : canonicalCoeff α₁ ⟨2 * canonicalLevel α₁, hlt1⟩ =
          canonicalCoeff α ⟨2 * canonicalLevel α, hlt2⟩ := by
        convert canonicalCoeff_trunc h (Or.inr hlt) ⟨2 * canonicalLevel α₁, hlt1⟩ using 2
        ext; simp [hlev]
      simp [hpos, hpos1, hlt1, hlt2, hc1, hc2]
    change canonicalGrade α₁ = canonicalGrade α
    rcases canonicalGrade_eq_one_or_two_of_pos hpos1 with g1 | g1 <;>
      rcases canonicalGrade_eq_one_or_two_of_pos hpos with g2 | g2
    · rw [g1, g2]
    · exfalso; simp [g1, g2] at hiff2
    · exfalso; simp [g1, g2] at hiff2
    · rw [g1, g2]

private lemma truncVec_three_basis :
    truncVec 3 (canonicalVec 0) = ![1, 1, 1] ∧ truncVec 3 (canonicalVec 1) = ![1, 0, 0] ∧
      truncVec 3 (canonicalVec 2) = ![1, 0, 1] :=
  ⟨by ext i; fin_cases i <;> decide, by ext i; fin_cases i <;> decide,
    by ext i; fin_cases i <;> decide⟩
private lemma canonicalCoeff_finThree (c0 c1 c2 : ZMod 2) :
    canonicalCoeff (c0 • truncVec 3 (canonicalVec 0) + c1 • truncVec 3 (canonicalVec 1) +
        c2 • truncVec 3 (canonicalVec 2)) = ![c0, c1, c2] := by
  let c : Fin 3 → ZMod 2 := ![c0, c1, c2]
  exact (canonicalCoeff_unique (α := c0 • truncVec 3 (canonicalVec 0) +
    c1 • truncVec 3 (canonicalVec 1) + c2 • truncVec 3 (canonicalVec 2))
    (by rw [Fin.sum_univ_three]; rfl)).symm
private lemma canonicalLevel_and_grade_finThree (c0 c1 c2 : ZMod 2) :
    let v := c0 • truncVec 3 (canonicalVec 0) + c1 • truncVec 3 (canonicalVec 1) +
      c2 • truncVec 3 (canonicalVec 2)
    canonicalLevel v = (if c1 = 0 ∧ c2 = 0 then 0 else 1) ∧
      canonicalGrade v = (if c1 = 0 ∧ c2 = 0 then 0 else if c1 = 1 ∧ c2 = 1 then 2 else 1) := by
  intro v
  have hlev : canonicalLevel v = if c1 = 0 ∧ c2 = 0 then 0 else 1 := by
    by_cases h0 : c1 = 0 ∧ c2 = 0
    · rw [ite_eq_left h0, canonicalLevel_eq_zero_iff]
      have hv : v = c0 • truncVec 3 (canonicalVec 0) := by simp [v, h0.1, h0.2]
      rcases zmod_two_eq_zero_or_one c0 with rfl | rfl
      · left; simp [hv]
      · right; rw [hv, one_smul]; ext i; simp
    · rw [ite_eq_right h0]
      refine le_antisymm ((canonicalLevel_le_iff v 1).mpr fun p hp ↦ by
        fin_cases p <;> simp at hp) ?_
      rcases not_and_or.mp h0 with hc1 | hc2
      · have hm : (1 : Fin 3) ∈ Finset.univ.filter (fun p : Fin 3 ↦ canonicalCoeff v p ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [canonicalCoeff_finThree]; simpa using hc1⟩
        exact Finset.le_sup (f := fun p : Fin 3 ↦ (p.1 + 1) / 2) hm
      · have hm : (2 : Fin 3) ∈ Finset.univ.filter (fun p : Fin 3 ↦ canonicalCoeff v p ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [canonicalCoeff_finThree]; simpa using hc2⟩
        exact Finset.le_sup (f := fun p : Fin 3 ↦ (p.1 + 1) / 2) hm
  refine ⟨hlev, ?_⟩
  by_cases h0 : c1 = 0 ∧ c2 = 0
  · rw [ite_eq_left h0]; exact canonicalGrade_eq_zero_of_level_zero (hlev.trans (ite_eq_left h0))
  · have hlev1 : canonicalLevel v = 1 := hlev.trans (ite_eq_right h0)
    rw [ite_eq_right h0]
    by_cases h2 : c1 = 1 ∧ c2 = 1
    · rw [ite_eq_left h2, canonicalGrade_eq_two_iff]
      have hlt : 2 * canonicalLevel v < 3 := by omega
      have hp1 : (⟨2 * canonicalLevel v - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hlt⟩ : Fin 3) = 1 := Fin.ext (by simp [hlev1])
      have hp2 : (⟨2 * canonicalLevel v, hlt⟩ : Fin 3) = 2 := Fin.ext (by simp [hlev1])
      exact ⟨by omega, hlt, by rw [hp1, canonicalCoeff_finThree]; exact h2.1,
        by rw [hp2, canonicalCoeff_finThree]; exact h2.2⟩
    · rw [ite_eq_right h2, canonicalGrade_eq_one_iff]; refine ⟨by omega, fun hlt ↦ ?_⟩
      have hp1 : (⟨2 * canonicalLevel v - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hlt⟩ : Fin 3) = 1 := Fin.ext (by simp [hlev1])
      have hp2 : (⟨2 * canonicalLevel v, hlt⟩ : Fin 3) = 2 := Fin.ext (by simp [hlev1])
      rw [hp1, hp2, canonicalCoeff_finThree]
      rcases zmod_two_eq_zero_or_one c1 with hc1 | hc1 <;>
        rcases zmod_two_eq_zero_or_one c2 with hc2 | hc2 <;> simp_all

/-- Sharpness witness for `canonicalLevel_trunc`: for `k₁ = 2`, `k₂ = 3`, and `α = ![0, 0, 1]`,
`2 * canonicalLevel α = 2 ≤ 2` and `canonicalGrade α = 2`, yet truncating `α` to `Fin 2` drops
the canonical level from `1` to `0`. -/
theorem canonicalLevel_trunc_sharp :
    let α : Fin 3 → ZMod 2 := ![0, 0, 1]
    canonicalLevel α = 1 ∧ canonicalGrade α = 2 ∧
      canonicalLevel (fun i : Fin 2 ↦ α (Fin.castLE (by omega) i)) = 0 := by
  obtain ⟨hg0, hg1, hg2⟩ := truncVec_three_basis
  have h001 : (![0, 0, 1] : Fin 3 → ZMod 2) = (0 : ZMod 2) • truncVec 3 (canonicalVec 0) +
      (1 : ZMod 2) • truncVec 3 (canonicalVec 1) + (1 : ZMod 2) • truncVec 3 (canonicalVec 2) := by
    rw [hg0, hg1, hg2]; ext i; fin_cases i <;> decide
  have hspec := canonicalLevel_and_grade_finThree 0 1 1; dsimp at hspec; rw [← h001] at hspec
  exact ⟨by simpa using hspec.1, by simpa using hspec.2,
    (canonicalLevel_eq_zero_iff _).mpr (Or.inl (by ext i; fin_cases i <;> rfl))⟩

/-- Verification of the `k = 3` table (`odd_even_town.tex` lines 250–272) for all 8 vectors in
`Fin 3 → ZMod 2`: canonical decomposition, level, and grade. -/
theorem canonicalTable_finThree :
    let g0 := truncVec 3 (canonicalVec 0)
    let g1 := truncVec 3 (canonicalVec 1)
    let g2 := truncVec 3 (canonicalVec 2)
    (![0, 0, 0] = (0 : ZMod 2) • g0 + (0 : ZMod 2) • g1 + (0 : ZMod 2) • g2 ∧
        canonicalLevel ![0, 0, 0] = 0 ∧ canonicalGrade ![0, 0, 0] = 0) ∧
    (![1, 1, 1] = (1 : ZMod 2) • g0 + (0 : ZMod 2) • g1 + (0 : ZMod 2) • g2 ∧
        canonicalLevel ![1, 1, 1] = 0 ∧ canonicalGrade ![1, 1, 1] = 0) ∧
    (![1, 0, 0] = (0 : ZMod 2) • g0 + (1 : ZMod 2) • g1 + (0 : ZMod 2) • g2 ∧
        canonicalLevel ![1, 0, 0] = 1 ∧ canonicalGrade ![1, 0, 0] = 1) ∧
    (![0, 1, 1] = (1 : ZMod 2) • g0 + (1 : ZMod 2) • g1 + (0 : ZMod 2) • g2 ∧
        canonicalLevel ![0, 1, 1] = 1 ∧ canonicalGrade ![0, 1, 1] = 1) ∧
    (![1, 0, 1] = (0 : ZMod 2) • g0 + (0 : ZMod 2) • g1 + (1 : ZMod 2) • g2 ∧
        canonicalLevel ![1, 0, 1] = 1 ∧ canonicalGrade ![1, 0, 1] = 1) ∧
    (![0, 1, 0] = (1 : ZMod 2) • g0 + (0 : ZMod 2) • g1 + (1 : ZMod 2) • g2 ∧
        canonicalLevel ![0, 1, 0] = 1 ∧ canonicalGrade ![0, 1, 0] = 1) ∧
    (![0, 0, 1] = (0 : ZMod 2) • g0 + (1 : ZMod 2) • g1 + (1 : ZMod 2) • g2 ∧
        canonicalLevel ![0, 0, 1] = 1 ∧ canonicalGrade ![0, 0, 1] = 2) ∧
    (![1, 1, 0] = (1 : ZMod 2) • g0 + (1 : ZMod 2) • g1 + (1 : ZMod 2) • g2 ∧
        canonicalLevel ![1, 1, 0] = 1 ∧ canonicalGrade ![1, 1, 0] = 2) := by
  obtain ⟨hg0, hg1, hg2⟩ := truncVec_three_basis
  have hrow : ∀ (v : Fin 3 → ZMod 2) (c0 c1 c2 : ZMod 2),
      v = c0 • ![1, 1, 1] + c1 • ![1, 0, 0] + c2 • ![1, 0, 1] →
      v = c0 • truncVec 3 (canonicalVec 0) + c1 • truncVec 3 (canonicalVec 1) +
        c2 • truncVec 3 (canonicalVec 2) ∧
      canonicalLevel v = (if c1 = 0 ∧ c2 = 0 then 0 else 1) ∧
      canonicalGrade v = (if c1 = 0 ∧ c2 = 0 then 0 else if c1 = 1 ∧ c2 = 1 then 2 else 1) := by
    intro v c0 c1 c2 hv; rw [hg0, hg1, hg2]
    have hspec := canonicalLevel_and_grade_finThree c0 c1 c2; rw [hg0, hg1, hg2] at hspec
    exact ⟨hv, hv ▸ hspec.1, hv ▸ hspec.2⟩
  exact ⟨by simpa using hrow ![0, 0, 0] 0 0 0 (by ext i; fin_cases i <;> decide),
    by simpa using hrow ![1, 1, 1] 1 0 0 (by ext i; fin_cases i <;> decide),
    by simpa using hrow ![1, 0, 0] 0 1 0 (by ext i; fin_cases i <;> decide),
    by simpa using hrow ![0, 1, 1] 1 1 0 (by ext i; fin_cases i <;> decide),
    by simpa using hrow ![1, 0, 1] 0 0 1 (by ext i; fin_cases i <;> decide),
    by simpa using hrow ![0, 1, 0] 1 0 1 (by ext i; fin_cases i <;> decide),
    by simpa using hrow ![0, 0, 1] 0 1 1 (by ext i; fin_cases i <;> decide),
    by simpa using hrow ![1, 1, 0] 1 1 1 (by ext i; fin_cases i <;> decide)⟩

/-- The number of vectors `α : Fin k → ZMod 2` with `canonicalLevel α ≤ m` equals
`2 ^ min k (2 * m + 1)`. -/
theorem card_filter_canonicalLevel_le (k m : ℕ) :
    (Finset.univ.filter (fun α : Fin k → ZMod 2 ↦ canonicalLevel α ≤ m)).card =
      2 ^ min k (2 * m + 1) := by
  let d := min k (2 * m + 1)
  have hd_le_k : d ≤ k := min_le_left _ _
  have hsum_cast : ∀ c : Fin d → ZMod 2, (∑ i : Fin d, c i • truncVec k (canonicalVec i.1)) =
      ∑ p : Fin k, (if hp : p.1 < d then c ⟨p.1, hp⟩ else 0) • truncVec k (canonicalVec p.1) := by
    intro c; rw [sum_fin_eq_sum_fin_castLE hd_le_k _ fun p hp ↦ by simp [not_lt.mpr hp]]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
  let e : {α : Fin k → ZMod 2 // canonicalLevel α ≤ m} ≃ (Fin d → ZMod 2) :=
    { toFun α i := canonicalCoeff α.1 ⟨i.1, lt_of_lt_of_le i.2 hd_le_k⟩
      invFun c := ⟨∑ i : Fin d, c i • truncVec k (canonicalVec i.1), by
        rw [canonicalLevel_le_iff_two_mul_add_one_le]; intro p hp
        rw [(congrFun (canonicalCoeff_unique (hsum_cast c).symm) p).symm]
        simp [show ¬ (p.1 < d) by omega]⟩
      left_inv α := by
        ext j; dsimp
        have h := congrFun (sum_canonicalCoeff_smul_canonicalVec α.1) j
        rw [Finset.sum_apply, ← h, Finset.sum_apply]
        exact (sum_fin_eq_sum_fin_castLE hd_le_k
          (fun p ↦ (canonicalCoeff α.1 p • truncVec k (canonicalVec p.1)) j) fun p hp ↦ by
            simp [(canonicalLevel_le_iff_two_mul_add_one_le α.1 m).mp α.2 p (by omega)]).symm
      right_inv c := by
        ext i; dsimp
        rw [← congrFun (canonicalCoeff_unique (hsum_cast c).symm)
          ⟨i.1, lt_of_lt_of_le i.2 hd_le_k⟩]; simp [i.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]

end CanonicalDecomp

end Papers.arxiv_2606_11139

end
