module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier Gutiérrez, Lorenzo Laneve, Mikel
   Sanz, "Quantum Eigenvalue Transformations for Arbitrary Matrices", arXiv:2604.19688,
   https://arxiv.org/abs/2604.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19688.QuantumCircuit
public import PaperLib.LinearAlgebra.Matrix.JordanForm.Basic
public import PaperLib.LinearAlgebra.Matrix.JordanForm.Canonical
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jordan Block Polynomial Transformations, Taylor Series Convergence, and Examples

This module formalizes the remaining sections of Gutiérrez, Laneve, and Sanz, *"Quantum Eigenvalue
Transformations for Arbitrary Matrices"* (`arXiv:2604.19688`):

1. **Polynomial transformation of Jordan blocks** (`main.tex:460, 589-613`, eq.
   `polynomial_Jordan`), reusing `PaperLib.LinearAlgebra.Matrix.JordanForm.{Basic,Canonical}`.
2. **Theorem 4 (`thm:taylor-series-convergence`)** (`main.tex:487-498`, proof `main.tex:577-587`).
3. **Examples 1 and 2**: shifted inverse `f(z) = (c - z)⁻¹` (`main.tex:462-472`, including a
   compiling counterexample to the literal `|c|^{N+2}` display typo at `main.tex:470` alongside the
   repaired `|c|^{N+1}` bound and verbatim line-472 threshold) and matrix exponential `e^z` /
   `e^z / 3` (`main.tex:474-482`).
4. **Joint non-vacuity witness**: explicit non-diagonalizable `2 × 2` matrix with an exact
   `1`-ancilla unitary block-encoding satisfying Theorem 3.

## Main definitions

* `taylorCoeff`, `taylorPoly`: Taylor coefficients `f^{(k)}(0) / k!` and truncated Taylor
  polynomials.
* `shiftedInversePoly`, `expTaylorPoly`: truncated Taylor polynomials for Examples 1 and 2.

## Main results

* `aeval_elemJordanBlock_apply`: upper triangular Toeplitz formula `(P(J))_{i,j} =
  P^{(j-i)}(λ) / (j - i)!` (`main.tex:604-612`).
* `exists_jordan_poly_transform_complex`, `aeval_diagonalizable`: complex Jordan and diagonalizable
  polynomial transformation theorems (`main.tex:460, 591-612`).
* `taylor_series_convergence`: Theorem 4 (`main.tex:487-498`).
* `shiftedInverse_truncation_le`, `shiftedInverse_truncation_le_eps`,
  `shiftedInverse_literal_exponent_false`: Example 1 (`main.tex:462-472`).
* `exp_div_three_norm_lt_one`, `exp_truncation_le`, `exp_truncation_le_eps`: Example 2
  (`main.tex:474-482`).
* `nonDiagBlockEncoding_qet_witness`: joint non-vacuity witness on a non-diagonalizable `2 × 2`
  matrix.
-/

open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2604_19688

public section

/-! ### Polynomial Transformation of Jordan Blocks (`main.tex:460, 589-613`) -/

/-- Similarity invariance of matrix polynomial evaluation: if `S` is invertible and
`A = S * J * S⁻¹`, then `P(A) = S * P(J) * S⁻¹` (`main.tex:460, 603`). -/
theorem aeval_conj_of_isUnit {n : ℕ} {S A J : Matrix (Fin n) (Fin n) ℂ}
    (hS : IsUnit S) (hA : A = S * J * S⁻¹) (P : Polynomial ℂ) :
    Polynomial.aeval A P = S * Polynomial.aeval J P * S⁻¹ := by
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hmul : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
  have hmul' : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdet
  have hpow : ∀ k : ℕ, A ^ k = S * J ^ k * S⁻¹ := by
    intro k
    induction k with
    | zero => simp [hmul]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, hA]
      calc
        S * J ^ k * S⁻¹ * (S * J * S⁻¹)
          = S * J ^ k * (S⁻¹ * S) * J * S⁻¹ := by simp [Matrix.mul_assoc]
        _ = S * (J ^ k * J) * S⁻¹ := by rw [hmul']; simp [Matrix.mul_assoc]
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hpow k, Matrix.mul_smul, Matrix.smul_mul]

/-- Explicit entry formula for powers of `TauCeti.superdiagonalShift`. -/
theorem superdiagonalShift_pow_apply (d m : ℕ) (i j : Fin d) :
    ((TauCeti.superdiagonalShift d : Matrix (Fin d) (Fin d) ℂ) ^ m) i j =
      if (j : ℕ) = (i : ℕ) + m then 1 else 0 := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, add_zero]
    have hiff : (i = j) ↔ ((j : ℕ) = (i : ℕ)) := ⟨fun h ↦ by rw [h], fun h ↦ Fin.ext h.symm⟩
    simp [hiff]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [TauCeti.superdiagonalShift_apply, ih]
    by_cases hi : (i : ℕ) + 1 < d
    · let k₀ : Fin d := ⟨(i : ℕ) + 1, hi⟩
      rw [Finset.sum_eq_single k₀]
      · simp only [k₀, ↓reduceIte, one_mul]
        have heq : ((j : ℕ) = (i : ℕ) + 1 + m) ↔ ((j : ℕ) = (i : ℕ) + (m + 1)) := by omega
        simp [heq]
      · intro k _ hk
        have hne : (k : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hk (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    · have hfalse : ¬ ((j : ℕ) = (i : ℕ) + (m + 1)) := by omega
      simp only [hfalse, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : (k : ℕ) ≠ (i : ℕ) + 1 := by omega
      simp [hne]

private lemma elemJordanBlock_pow_apply (d : ℕ) (μ : ℂ) (k : ℕ) (i j : Fin d) :
    ((Matrix.elemJordanBlock d μ) ^ k) i j =
      if (i : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) - (i : ℕ) ≤ k then
        ((k.choose ((j : ℕ) - (i : ℕ)) : ℕ) : ℂ) * μ ^ (k - ((j : ℕ) - (i : ℕ)))
      else 0 := by
  rw [Matrix.elemJordanBlock_def]
  have hdiag : Matrix.diagonal (fun _ : Fin d ↦ μ) = μ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext r c; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiag, add_comm]
  have hcomm : Commute (TauCeti.superdiagonalShift d : Matrix (Fin d) (Fin d) ℂ)
      (μ • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
    simp [Commute, SemiconjBy]
  rw [hcomm.add_pow, Matrix.sum_apply]
  have hterm : ∀ m ∈ Finset.range (k + 1),
      ((TauCeti.superdiagonalShift d : Matrix (Fin d) (Fin d) ℂ) ^ m *
          (μ • (1 : Matrix (Fin d) (Fin d) ℂ)) ^ (k - m) *
          (k.choose m : Matrix (Fin d) (Fin d) ℂ)) i j =
      if (j : ℕ) = (i : ℕ) + m then
        ((k.choose m : ℕ) : ℂ) * μ ^ (k - m)
      else 0 := by
    intro m _
    have hnat : (k.choose m : Matrix (Fin d) (Fin d) ℂ) =
        ((k.choose m : ℕ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [← nsmul_one, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [smul_pow, one_pow, Matrix.mul_smul, Matrix.mul_one, hnat, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      superdiagonalShift_pow_apply]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  by_cases h : (i : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) - (i : ℕ) ≤ k
  · simp only [h]
    rw [Finset.sum_eq_single ((j : ℕ) - (i : ℕ))]
    · have heq : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) := by omega
      exact ite_eq_left_iff.mpr fun hne ↦ absurd heq hne
    · intro m _ hm
      have hne : (j : ℕ) ≠ (i : ℕ) + m := by omega
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le h.2)) hnot
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hne : (j : ℕ) ≠ (i : ℕ) + m := by omega
    simp [hne]

/-- **Polynomial transformation of a single Jordan block** (`main.tex:604-612`, eq.
`polynomial_Jordan`): `P(J_d(λ))` is the upper triangular Toeplitz matrix whose `(i, j)` entry for
`i ≤ j` is `P^{(j - i)}(λ) / (j - i)!`, and `0` for `j < i`. -/
theorem aeval_elemJordanBlock_apply (d : ℕ) (μ : ℂ) (P : Polynomial ℂ) (i j : Fin d) :
    Polynomial.aeval (Matrix.elemJordanBlock d μ) P i j =
      if (i : ℕ) ≤ (j : ℕ) then
        ((Polynomial.derivative^[((j : ℕ) - (i : ℕ))] P).eval μ) /
          ((((j : ℕ) - (i : ℕ)).factorial : ℕ) : ℂ)
      else 0 := by
  rw [Polynomial.aeval_eq_sum_range, Matrix.sum_apply]
  simp_rw [Matrix.smul_apply, smul_eq_mul, elemJordanBlock_pow_apply]
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · simp only [hij, ↓reduceIte, true_and]
    set r := (j : ℕ) - (i : ℕ)
    have hfact_ne : ((r.factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hhasse : ((Polynomial.derivative^[r] P).eval μ) / ((r.factorial : ℕ) : ℂ) =
        (Polynomial.hasseDeriv r P).eval μ := by
      have h1 : (Polynomial.derivative^[r] P) = r.factorial • Polynomial.hasseDeriv r P := by
        have h := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℂ) (k := r)) P
        simpa using h.symm
      rw [h1, Polynomial.eval_smul, nsmul_eq_mul, mul_div_cancel_left₀ _ hfact_ne]
    rw [hhasse]
    by_cases hr : r ≤ P.natDegree
    · have hdeg_le : (Polynomial.hasseDeriv r P).natDegree ≤ P.natDegree - r := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
        rw [Polynomial.hasseDeriv_coeff]
        have hzero : P.coeff (m + r) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hzero, mul_zero]
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le)]
      have hsplit : ∑ k ∈ Finset.range (P.natDegree + 1),
            P.coeff k * (if r ≤ k then ((k.choose r : ℕ) : ℂ) * μ ^ (k - r) else 0) =
          ∑ m ∈ Finset.range (P.natDegree - r + 1),
            P.coeff (m + r) * (((m + r).choose r : ℕ) : ℂ) * μ ^ m := by
        have hsub : Finset.Ico r (P.natDegree + 1) ⊆ Finset.range (P.natDegree + 1) :=
          fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
        have hIco : ∑ k ∈ Finset.range (P.natDegree + 1),
              P.coeff k * (if r ≤ k then ((k.choose r : ℕ) : ℂ) * μ ^ (k - r) else 0) =
            ∑ k ∈ Finset.Ico r (P.natDegree + 1),
              P.coeff k * (((k.choose r : ℕ) : ℂ) * μ ^ (k - r)) := by
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hrk : r ≤ k := (Finset.mem_Ico.mp hk).1
            simp [hrk]
          · intro k hk hnot
            have hlt : k < P.natDegree + 1 := Finset.mem_range.mp hk
            have hnr : ¬ (r ≤ k) := fun hrk ↦ hnot (Finset.mem_Ico.mpr ⟨hrk, hlt⟩)
            simp [hnr]
        rw [hIco]
        refine Finset.sum_bij (fun k _ ↦ k - r) ?_ ?_ ?_ ?_
        · intro k hk
          rcases Finset.mem_Ico.mp hk with ⟨h1, h2⟩
          exact Finset.mem_range.mpr (by omega)
        · intro k₁ hk₁ k₂ hk₂ heq
          rcases Finset.mem_Ico.mp hk₁ with ⟨h1, _⟩
          rcases Finset.mem_Ico.mp hk₂ with ⟨h2, _⟩
          omega
        · intro m hm
          have hmlt : m < P.natDegree - r + 1 := Finset.mem_range.mp hm
          refine ⟨m + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rcases Finset.mem_Ico.mp hk with ⟨h1, _⟩
          have hkr : k - r + r = k := Nat.sub_add_cancel h1
          rw [hkr, mul_assoc]
      rw [hsplit]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Polynomial.hasseDeriv_coeff]
      ring
    · have hzero_h : Polynomial.hasseDeriv r P = 0 := by
        ext m
        rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_zero]
        have hzero : P.coeff (m + r) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hzero, mul_zero]
      rw [hzero_h, Polynomial.eval_zero]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hklt : k < P.natDegree + 1 := Finset.mem_range.mp hk
      have hnr : ¬ (r ≤ k) := by omega
      simp [hnr]
  · simp only [hij, ↓reduceIte, false_and, mul_zero, Finset.sum_const_zero]

private lemma pow_jordanBlockMatrix_apply {k n : ℕ} (sizes : Fin k → ℕ) (eigs : Fin k → ℂ)
    (hsum : ∑ b, sizes b = n) (m : ℕ) :
    (∀ (b : Fin k) (r₁ r₂ : Fin (sizes b)),
      (Matrix.jordanBlockMatrix sizes eigs hsum ^ m)
        (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b, r₁⟩)
        (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b, r₂⟩) =
      (Matrix.elemJordanBlock (sizes b) (eigs b) ^ m) r₁ r₂) ∧
    (∀ {b₁ b₂ : Fin k}, b₁ ≠ b₂ → ∀ (r₁ : Fin (sizes b₁)) (r₂ : Fin (sizes b₂)),
      (Matrix.jordanBlockMatrix sizes eigs hsum ^ m)
        (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b₁, r₁⟩)
        (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b₂, r₂⟩) = 0) := by
  let e := Matrix.jordanBlockIndexEquiv sizes hsum
  induction m with
  | zero =>
    constructor
    · intro b r₁ r₂
      have heq : (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b, r₁⟩ =
          Matrix.jordanBlockIndexEquiv sizes hsum ⟨b, r₂⟩) ↔ (r₁ = r₂) := by
        rw [(Matrix.jordanBlockIndexEquiv sizes hsum).injective.eq_iff]
        simp
      simp [pow_zero, Matrix.one_apply, heq]
    · intro b₁ b₂ hb r₁ r₂
      have hne : Matrix.jordanBlockIndexEquiv sizes hsum ⟨b₁, r₁⟩ ≠
          Matrix.jordanBlockIndexEquiv sizes hsum ⟨b₂, r₂⟩ :=
        fun h ↦ hb (congrArg Sigma.fst ((Matrix.jordanBlockIndexEquiv sizes hsum).injective h))
      simp [pow_zero, hne]
  | succ m ih =>
    rcases ih with ⟨ih_eq, ih_ne⟩
    constructor
    · intro b r₁ r₂
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      rw [Fintype.sum_equiv e.symm _
        (fun x ↦ (Matrix.jordanBlockMatrix sizes eigs hsum ^ m) (e ⟨b, r₁⟩) (e x) *
          Matrix.jordanBlockMatrix sizes eigs hsum (e x) (e ⟨b, r₂⟩))
        (fun y ↦ by simp [e])]
      rw [Fintype.sum_sigma]
      rw [Finset.sum_eq_single b]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [ih_eq b r₁ r, Matrix.jordanBlockMatrix_apply_block_eq]
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [ih_ne hb'.symm r₁ r, zero_mul]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro b₁ b₂ hb r₁ r₂
      rw [pow_succ, Matrix.mul_apply]
      rw [Fintype.sum_equiv e.symm _
        (fun x ↦ (Matrix.jordanBlockMatrix sizes eigs hsum ^ m) (e ⟨b₁, r₁⟩) (e x) *
          Matrix.jordanBlockMatrix sizes eigs hsum (e x) (e ⟨b₂, r₂⟩))
        (fun y ↦ by simp [e])]
      rw [Fintype.sum_sigma]
      refine Finset.sum_eq_zero fun b' _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hb1 : b₁ = b'
      · subst hb1
        rw [Matrix.jordanBlockMatrix_apply_block_ne sizes eigs hsum hb, mul_zero]
      · rw [ih_ne hb1 r₁ r, zero_mul]

/-- Block-diagonal action of `Polynomial.aeval` on a Jordan block matrix (`main.tex:460, 603`):
inside block `b`, `P(J)` equals `P(J_{sizes b}(eigs b))`. -/
theorem aeval_jordanBlockMatrix_apply_block_eq {k n : ℕ} (sizes : Fin k → ℕ) (eigs : Fin k → ℂ)
    (hsum : ∑ b, sizes b = n) (P : Polynomial ℂ) (b : Fin k) (r₁ r₂ : Fin (sizes b)) :
    Polynomial.aeval (Matrix.jordanBlockMatrix sizes eigs hsum) P
      (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b, r₁⟩)
      (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b, r₂⟩) =
    Polynomial.aeval (Matrix.elemJordanBlock (sizes b) (eigs b)) P r₁ r₂ := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range,
    Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, (pow_jordanBlockMatrix_apply sizes eigs hsum m).1]

/-- Off-block entries of `Polynomial.aeval (jordanBlockMatrix ...)` vanish (`main.tex:460, 603`). -/
theorem aeval_jordanBlockMatrix_apply_block_ne {k n : ℕ} (sizes : Fin k → ℕ) (eigs : Fin k → ℂ)
    (hsum : ∑ b, sizes b = n) (P : Polynomial ℂ) {b₁ b₂ : Fin k} (hb : b₁ ≠ b₂)
    (r₁ : Fin (sizes b₁)) (r₂ : Fin (sizes b₂)) :
    Polynomial.aeval (Matrix.jordanBlockMatrix sizes eigs hsum) P
      (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b₁, r₁⟩)
      (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b₂, r₂⟩) = 0 := by
  rw [Polynomial.aeval_eq_sum_range, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul,
    (pow_jordanBlockMatrix_apply sizes eigs hsum m).2 hb r₁ r₂, mul_zero]

/-- **Jordan polynomial transformation theorem** (`main.tex:460, 591-612`): every complex square
matrix `A` admits a Jordan decomposition `A = S * J * S⁻¹` (from
`PaperLib.LinearAlgebra.Matrix.JordanForm.Canonical`) such that for every polynomial `P`,
`P(A) = S * P(J) * S⁻¹`, where `P(J)` is block-diagonal with `(r₁, r₂)` entry
`P^{(r₂ - r₁)}(λ_b) / (r₂ - r₁)!` for `r₁ ≤ r₂` in block `b`, and `0` elsewhere. -/
theorem exists_jordan_poly_transform_complex {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (k : ℕ) (sizes : Fin k → ℕ) (hsum : ∑ b, sizes b = n) (eigs : Fin k → ℂ)
      (S : Matrix (Fin n) (Fin n) ℂ),
      (∀ b, 0 < sizes b) ∧ IsUnit S ∧
      A = S * Matrix.jordanBlockMatrix sizes eigs hsum * S⁻¹ ∧
      ∀ P : Polynomial ℂ,
        Polynomial.aeval A P =
          S * Polynomial.aeval (Matrix.jordanBlockMatrix sizes eigs hsum) P * S⁻¹ ∧
        (∀ (b : Fin k) (r₁ r₂ : Fin (sizes b)),
          Polynomial.aeval (Matrix.jordanBlockMatrix sizes eigs hsum) P
            (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b, r₁⟩)
            (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b, r₂⟩) =
          if (r₁ : ℕ) ≤ (r₂ : ℕ) then
            ((Polynomial.derivative^[((r₂ : ℕ) - (r₁ : ℕ))] P).eval (eigs b)) /
              ((((r₂ : ℕ) - (r₁ : ℕ)).factorial : ℕ) : ℂ)
          else 0) ∧
        (∀ {b₁ b₂ : Fin k}, b₁ ≠ b₂ → ∀ (r₁ : Fin (sizes b₁)) (r₂ : Fin (sizes b₂)),
          Polynomial.aeval (Matrix.jordanBlockMatrix sizes eigs hsum) P
            (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b₁, r₁⟩)
            (Matrix.jordanBlockIndexEquiv sizes hsum ⟨b₂, r₂⟩) = 0) := by
  obtain ⟨k, sizes, hsum, eigs, S, hpos, hS, hA⟩ := Matrix.exists_jordanBlockMatrix_complex A
  refine ⟨k, sizes, hsum, eigs, S, hpos, hS, hA, fun P ↦ ⟨aeval_conj_of_isUnit hS hA P, ?_, ?_⟩⟩
  · intro b r₁ r₂
    rw [aeval_jordanBlockMatrix_apply_block_eq, aeval_elemJordanBlock_apply]
  · intro b₁ b₂ hb r₁ r₂
    exact aeval_jordanBlockMatrix_apply_block_ne sizes eigs hsum P hb r₁ r₂

/-- Diagonalizable specialization (`main.tex:460, 601`): if `A = S * diag(d) * S⁻¹` with `S`
invertible, then `P(A) = S * diag(P ∘ d) * S⁻¹`. -/
theorem aeval_diagonalizable {n : ℕ} {S A : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℂ}
    (hS : IsUnit S) (hA : A = S * Matrix.diagonal d * S⁻¹) (P : Polynomial ℂ) :
    Polynomial.aeval A P = S * Matrix.diagonal (fun i ↦ P.eval (d i)) * S⁻¹ := by
  rw [aeval_conj_of_isUnit hS hA P]
  congr 2
  rw [Polynomial.aeval_eq_sum_range]
  ext i j
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  simp_rw [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_pow, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [Pi.pow_apply]
  · simp [hij]

/-! ### Theorem 4: Taylor Series Convergence (`thm:taylor-series-convergence`, `main.tex:487-498`)
-/

/-- The `k`-th Taylor coefficient `a_k = f^{(k)}(0) / k!` centered at `0`. -/
noncomputable def taylorCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k f 0 / (k.factorial : ℂ)

/-- Degree-`N` truncated Taylor polynomial `∑_{k=0}^N a_k z^k` of `f` centered at `0`. -/
noncomputable def taylorPoly (f : ℂ → ℂ) (N : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (N + 1), Polynomial.C (taylorCoeff f k) * Polynomial.X ^ k

/-- Evaluation formula for `taylorPoly f N`. -/
theorem taylorPoly_eval (f : ℂ → ℂ) (N : ℕ) (z : ℂ) :
    (taylorPoly f N).eval z = ∑ k ∈ Finset.range (N + 1), taylorCoeff f k * z ^ k := by
  change (Polynomial.evalRingHom z) (taylorPoly f N) = _
  rw [taylorPoly, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by simp

/-- Cauchy coefficient estimate (`main.tex:582`): if `f` is holomorphic on `ball 0 R` (`R > 0`)
and bounded by `M` there, then `|a_k| ≤ M / R^k` for every `k : ℕ`. -/
theorem taylorCoeff_norm_le {f : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hM : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖f z‖ ≤ M) (k : ℕ) :
    ‖taylorCoeff f k‖ ≤ M / R ^ k := by
  have hle_r : ∀ r : ℝ, 0 < r → r < R → ‖taylorCoeff f k‖ ≤ M / r ^ k := by
    intro r hr0 hrR
    have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) R :=
      Metric.closedBall_subset_ball hrR
    have hdiff : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) r) := by
      have hcb : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) r) := hf.mono hsub
      exact ⟨hcb.mono Metric.ball_subset_closedBall,
        hcb.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
    have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖f z‖ ≤ M :=
      fun z hz ↦ hM z (hsub (Metric.sphere_subset_closedBall hz))
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr0 hdiff hsphere
    have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [taylorCoeff, norm_div, Complex.norm_natCast]
    rw [div_le_iff₀ hfact_pos]
    calc
      ‖iteratedDeriv k f 0‖ ≤ (k.factorial : ℝ) * M / r ^ k := hcauchy
      _ = M / r ^ k * (k.factorial : ℝ) := by ring
  have htend : Filter.Tendsto (fun r : ℝ ↦ M / r ^ k) (nhdsWithin R (Set.Iio R))
      (nhds (M / R ^ k)) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ M / r ^ k) R :=
      continuousAt_const.div (continuousAt_id.pow k) (pow_ne_zero k hR.ne')
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r : ℝ in nhdsWithin R (Set.Iio R), ‖taylorCoeff f k‖ ≤ M / r ^ k := by
    filter_upwards [Ioo_mem_nhdsLT hR] with r hr
    exact hle_r r hr.1 hr.2
  exact ge_of_tendsto htend hev

/-- Power series convergence on `ball 0 R` (`main.tex:491`). -/
theorem taylor_series_hasSum_on_ball {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    HasSum (fun k : ℕ ↦ taylorCoeff f k * z ^ k) (f z) := by
  have h := Complex.hasSum_taylorSeries_on_ball hf hz
  convert h using 1
  ext k
  simp only [taylorCoeff, sub_zero, smul_eq_mul]
  ring

/-- Uniform truncation bound on the closed unit disk `‖z‖ ≤ 1` (`main.tex:584-586`):
`|(taylorPoly f N).eval z - f z| ≤ M / (R^N * (R - 1))`. -/
theorem taylor_series_truncation_le {f : ℂ → ℂ} {R M : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hM : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖f z‖ ≤ M) (N : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(taylorPoly f N).eval z - f z‖ ≤ M / (R ^ N * (R - 1)) := by
  have hR0 : 0 < R := by linarith
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (f 0)) (hM 0 (Metric.mem_ball_self hR0))
  have hz_ball : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hsum : HasSum (fun k : ℕ ↦ taylorCoeff f k * z ^ k) (f z) :=
    taylor_series_hasSum_on_ball hf hz_ball
  have htail : HasSum (fun j : ℕ ↦ taylorCoeff f (j + (N + 1)) * z ^ (j + (N + 1)))
      (f z - ∑ k ∈ Finset.range (N + 1), taylorCoeff f k * z ^ k) :=
    (hasSum_nat_add_iff' (N + 1)).mpr hsum
  have hgeom : HasSum (fun j : ℕ ↦ M * (R⁻¹) ^ (N + 1) * (R⁻¹) ^ j)
      (M * (R⁻¹) ^ (N + 1) * (1 - R⁻¹)⁻¹) := by
    have hinv_lt : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
    exact (hasSum_geometric_of_lt_one (inv_nonneg.mpr hR0.le) hinv_lt).mul_left _
  have hterm_le : ∀ j : ℕ,
      ‖taylorCoeff f (j + (N + 1)) * z ^ (j + (N + 1))‖ ≤
        M * (R⁻¹) ^ (N + 1) * (R⁻¹) ^ j := by
    intro j
    rw [norm_mul, norm_pow]
    have hzpow : ‖z‖ ^ (j + (N + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
    have hc := taylorCoeff_norm_le hR0 hf hM (j + (N + 1))
    calc
      ‖taylorCoeff f (j + (N + 1))‖ * ‖z‖ ^ (j + (N + 1))
        ≤ ‖taylorCoeff f (j + (N + 1))‖ * 1 :=
            mul_le_mul_of_nonneg_left hzpow (norm_nonneg _)
      _ = ‖taylorCoeff f (j + (N + 1))‖ := mul_one _
      _ ≤ M / R ^ (j + (N + 1)) := hc
      _ = M * (R⁻¹) ^ (N + 1) * (R⁻¹) ^ j := by
            rw [div_eq_mul_inv, ← inv_pow, pow_add]; ring
  have hnorm_le : ‖f z - ∑ k ∈ Finset.range (N + 1), taylorCoeff f k * z ^ k‖ ≤
      M * (R⁻¹) ^ (N + 1) * (1 - R⁻¹)⁻¹ := by
    have hsumm : Summable (fun j : ℕ ↦ ‖taylorCoeff f (j + (N + 1)) * z ^ (j + (N + 1))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom.summable
    calc
      ‖f z - ∑ k ∈ Finset.range (N + 1), taylorCoeff f k * z ^ k‖
        = ‖∑' j : ℕ, taylorCoeff f (j + (N + 1)) * z ^ (j + (N + 1))‖ := by
            rw [htail.tsum_eq]
      _ ≤ ∑' j : ℕ, ‖taylorCoeff f (j + (N + 1)) * z ^ (j + (N + 1))‖ :=
            norm_tsum_le_tsum_norm hsumm
      _ ≤ ∑' j : ℕ, M * (R⁻¹) ^ (N + 1) * (R⁻¹) ^ j :=
            hsumm.tsum_le_tsum hterm_le hgeom.summable
      _ = M * (R⁻¹) ^ (N + 1) * (1 - R⁻¹)⁻¹ := hgeom.tsum_eq
  rw [taylorPoly_eval, norm_sub_rev]
  have hsimp : M * (R⁻¹) ^ (N + 1) * (1 - R⁻¹)⁻¹ = M / (R ^ N * (R - 1)) := by
    have hRne : R ≠ 0 := hR0.ne'
    have hR1ne : R - 1 ≠ 0 := sub_ne_zero.mpr hR.ne'
    have h1inv : 1 - R⁻¹ = (R - 1) / R := by field_simp [hRne]
    rw [h1inv, inv_div, inv_pow, pow_succ]
    field_simp [hRne, hR1ne]
  rwa [hsimp] at hnorm_le

/-- **Theorem 4 (`thm:taylor-series-convergence`)** (`main.tex:487-498`):
if `f` extends analytically to `ball 0 R` (`R > 1`) with `|f(z)| ≤ M` there, then for every
`ε > 0` and every `N` with `N ≥ log_R (M / ((R - 1) * ε))`, the degree-`N` Taylor polynomial
approximates `f` to within `ε` on the closed unit disk `‖z‖ ≤ 1`. -/
theorem taylor_series_convergence {f : ℂ → ℂ} {R M ε : ℝ} (hR : 1 < R) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R))
    (hM : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖f z‖ ≤ M) {N : ℕ}
    (hN : Real.logb R (M / ((R - 1) * ε)) ≤ (N : ℝ)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(taylorPoly f N).eval z - f z‖ ≤ ε := by
  have htrunc := taylor_series_truncation_le hR hf hM N hz
  have hR0 : 0 < R := by linarith
  have hR1 : 0 < R - 1 := by linarith
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (f 0)) (hM 0 (Metric.mem_ball_self hR0))
  by_cases hMeq : M = 0
  · rw [hMeq, zero_div] at htrunc
    linarith
  · have hMpos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hMeq)
    have harg_pos : 0 < M / ((R - 1) * ε) := div_pos hMpos (mul_pos hR1 hε)
    have hrpow : M / ((R - 1) * ε) ≤ R ^ N := by
      have h1 : R ^ Real.logb R (M / ((R - 1) * ε)) ≤ R ^ (N : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hR.le hN
      rw [Real.rpow_logb hR0 hR.ne' harg_pos, Real.rpow_natCast] at h1
      exact h1
    have hle : M / (R ^ N * (R - 1)) ≤ ε := by
      rw [div_le_iff₀ (mul_pos (pow_pos hR0 N) hR1)]
      have h2 := (div_le_iff₀ (mul_pos hR1 hε)).mp hrpow
      linarith
    exact htrunc.trans hle

/-! ### Example 1: Shifted Inverse `(c - z)⁻¹` (`main.tex:462-472`) -/

/-- Degree-`N` truncated geometric series polynomial `(1 / c) ∑_{k=0}^N (z / c)^k` for
`f(z) = (c - z)⁻¹` (`main.tex:464-468`). -/
noncomputable def shiftedInversePoly (c : ℂ) (N : ℕ) : Polynomial ℂ :=
  Polynomial.C c⁻¹ * ∑ k ∈ Finset.range (N + 1), Polynomial.C (c⁻¹ ^ k) * Polynomial.X ^ k

/-- Evaluation formula for `shiftedInversePoly`. -/
theorem shiftedInversePoly_eval (c : ℂ) (N : ℕ) (z : ℂ) :
    (shiftedInversePoly c N).eval z = c⁻¹ * ∑ k ∈ Finset.range (N + 1), (z / c) ^ k := by
  change (Polynomial.evalRingHom z) (shiftedInversePoly c N) = _
  rw [shiftedInversePoly, map_mul, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    div_eq_mul_inv, mul_pow]
  ring

/-- Uniform upper bound `|(c - z)⁻¹| ≤ 1 / η` on `‖z‖ ≤ 1` when `‖c‖ = 1 + η` (`main.tex:466`). -/
theorem shiftedInverse_norm_le {c : ℂ} {η : ℝ} (hη : 0 < η) (hc : ‖c‖ = 1 + η)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(c - z)⁻¹‖ ≤ 1 / η := by
  have hcz : η ≤ ‖c - z‖ := by
    have htri : ‖c‖ - ‖z‖ ≤ ‖c - z‖ := norm_sub_norm_le c z
    linarith
  rw [norm_inv, one_div]
  exact inv_anti₀ hη hcz

/-- Geometric series identity `(c - z)⁻¹ = (1 / c) ∑_{k=0}^∞ (z / c)^k` on `‖z‖ ≤ 1`
(`main.tex:464`). -/
theorem shiftedInverse_hasSum {c : ℂ} {η : ℝ} (hη : 0 < η) (hc : ‖c‖ = 1 + η)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun k : ℕ ↦ c⁻¹ * (z / c) ^ k) (c - z)⁻¹ := by
  have hc_pos : 0 < ‖c‖ := by linarith
  have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
  have hlt : ‖z / c‖ < 1 := by
    rw [norm_div, div_lt_one hc_pos]
    linarith
  have hgeom := (hasSum_geometric_of_norm_lt_one hlt).mul_left c⁻¹
  have heq : c⁻¹ * (1 - z / c)⁻¹ = (c - z)⁻¹ := by
    have h1 : 1 - z / c = (c - z) / c := by field_simp [hc_ne]
    rw [h1, inv_div]
    field_simp [hc_ne]
  rwa [heq] at hgeom

/-- Exact algebraic remainder identity for `shiftedInversePoly` (`main.tex:468`). -/
theorem shiftedInversePoly_eval_sub (c : ℂ) (N : ℕ) {z : ℂ} (hc : c ≠ 0) (hcz : c - z ≠ 0) :
    (shiftedInversePoly c N).eval z - (c - z)⁻¹ = -((z / c) ^ (N + 1) / (c - z)) := by
  rw [shiftedInversePoly_eval]
  have hgeom : (∑ k ∈ Finset.range (N + 1), (z / c) ^ k) * (1 - z / c) = 1 - (z / c) ^ (N + 1) := by
    have h := geom_sum_mul_neg (z / c) (N + 1)
    simpa [mul_comm] using h
  have h1zc : 1 - z / c = (c - z) / c := by field_simp [hc]
  have h1zc_ne : 1 - z / c ≠ 0 := by rw [h1zc]; exact div_ne_zero hcz hc
  have hsum_eq : ∑ k ∈ Finset.range (N + 1), (z / c) ^ k = (1 - (z / c) ^ (N + 1)) / (1 - z / c) :=
    eq_div_of_mul_eq h1zc_ne hgeom
  rw [hsum_eq, h1zc]
  field_simp [hc, hcz]
  ring

/-- Sharp repaired truncation bound for Example 1 (`main.tex:468-470`):
`|(shiftedInversePoly c N).eval z - (c - z)⁻¹| ≤ 1 / (η * ‖c‖^(N + 1))` on `‖z‖ ≤ 1`.
(The display at `main.tex:470` prints exponent `N + 2`, which is refuted by
`shiftedInverse_literal_exponent_false`; the sharp exponent is `N + 1`.) -/
theorem shiftedInverse_truncation_le {c : ℂ} {η : ℝ} (hη : 0 < η) (hc : ‖c‖ = 1 + η) (N : ℕ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(shiftedInversePoly c N).eval z - (c - z)⁻¹‖ ≤ 1 / (η * ‖c‖ ^ (N + 1)) := by
  have hc_pos : 0 < ‖c‖ := by linarith
  have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
  have hcz_ge : η ≤ ‖c - z‖ := by linarith [norm_sub_norm_le c z]
  have hcz_ne : c - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hη hcz_ge)
  rw [shiftedInversePoly_eval_sub c N hc_ne hcz_ne, norm_neg, norm_div, norm_pow, norm_div,
    div_pow, div_div, mul_comm (‖c‖ ^ (N + 1))]
  have hzpow : ‖z‖ ^ (N + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  exact div_le_div₀ zero_le_one hzpow (mul_pos hη (pow_pos hc_pos (N + 1)))
    (mul_le_mul_of_nonneg_right hcz_ge (pow_nonneg hc_pos.le (N + 1)))

/-- Verbatim degree threshold for Example 1 (`main.tex:472`): the shifted-inverse truncation error
is at most `ε` on `‖z‖ ≤ 1` whenever `N ≥ log_{|c|}(1 / (η ε))`. -/
theorem shiftedInverse_truncation_le_eps {c : ℂ} {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (hc : ‖c‖ = 1 + η) {N : ℕ} (hN : Real.logb ‖c‖ (1 / (η * ε)) ≤ (N : ℝ))
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(shiftedInversePoly c N).eval z - (c - z)⁻¹‖ ≤ ε := by
  have htrunc := shiftedInverse_truncation_le hη hc N hz
  have hc_gt : 1 < ‖c‖ := by linarith
  have hc_pos : 0 < ‖c‖ := by linarith
  have harg_pos : 0 < 1 / (η * ε) := div_pos zero_lt_one (mul_pos hη hε)
  have hrpow : 1 / (η * ε) ≤ ‖c‖ ^ N := by
    have h1 : ‖c‖ ^ Real.logb ‖c‖ (1 / (η * ε)) ≤ ‖c‖ ^ (N : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hc_gt.le hN
    rw [Real.rpow_logb hc_pos hc_gt.ne' harg_pos, Real.rpow_natCast] at h1
    exact h1
  have hpow_le : ‖c‖ ^ N ≤ ‖c‖ ^ (N + 1) := by
    rw [pow_succ]; nlinarith [pow_pos hc_pos N]
  have hle : 1 / (η * ‖c‖ ^ (N + 1)) ≤ ε := by
    rw [div_le_iff₀ (mul_pos hη (pow_pos hc_pos (N + 1)))]
    have h2 := (div_le_iff₀ (mul_pos hη hε)).mp (hrpow.trans hpow_le)
    linarith
  exact htrunc.trans hle

/-- Case-1 counterexample to the literal display `(1 / η) * (1 / |c|^{N+2})` at `main.tex:470`:
at `c = 2`, `η = 1`, `N = 0`, and `z = 3 / 4 ∈ 𝔻`, the actual truncation error is `3 / 10 = 0.3`,
strictly larger than `1 / (1 * 2^2) = 1 / 4 = 0.25`. -/
theorem shiftedInverse_literal_exponent_false :
    ∃ (c z : ℂ) (η : ℝ) (N : ℕ),
      0 < η ∧ ‖c‖ = 1 + η ∧ ‖z‖ < 1 ∧
      1 / (η * ‖c‖ ^ (N + 2)) < ‖(shiftedInversePoly c N).eval z - (c - z)⁻¹‖ := by
  refine ⟨2, (3 : ℂ) / 4, 1, 0, zero_lt_one, by norm_num, by norm_num, ?_⟩
  rw [shiftedInversePoly_eval]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
    Complex.norm_ofNat]
  have hsub : ((2 : ℂ)⁻¹ - (2 - (3 : ℂ) / 4)⁻¹) = -((3 : ℂ) / 10) := by norm_num
  rw [hsub, norm_neg, norm_div]
  norm_num

/-- Matrix remainder identity for Example 1 (`main.tex:462-472`). -/
theorem shiftedInverse_matrix_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (hc : c ≠ 0) (N : ℕ) (A : Matrix ι ι ℂ) :
    (c • (1 : Matrix ι ι ℂ) - A) * Polynomial.aeval A (shiftedInversePoly c N) =
      1 - (c⁻¹ • A) ^ (N + 1) := by
  have hpoly : (Polynomial.C c - Polynomial.X) * shiftedInversePoly c N =
      1 - Polynomial.C (c⁻¹ ^ (N + 1)) * Polynomial.X ^ (N + 1) := by
    rw [shiftedInversePoly]
    have h1 : (Polynomial.C c - Polynomial.X) * Polynomial.C c⁻¹ =
        1 - Polynomial.C c⁻¹ * Polynomial.X := by
      rw [sub_mul, ← Polynomial.C_mul, mul_inv_cancel₀ hc, map_one, mul_comm Polynomial.X]
    rw [← mul_assoc, h1]
    have h2 : (1 - Polynomial.C c⁻¹ * Polynomial.X) *
        ∑ k ∈ Finset.range (N + 1), (Polynomial.C c⁻¹ * Polynomial.X) ^ k =
        1 - (Polynomial.C c⁻¹ * Polynomial.X) ^ (N + 1) := by
      rw [mul_comm]
      exact geom_sum_mul_neg (Polynomial.C c⁻¹ * Polynomial.X) (N + 1)
    have hsum : (∑ k ∈ Finset.range (N + 1), Polynomial.C (c⁻¹ ^ k) * Polynomial.X ^ k) =
        ∑ k ∈ Finset.range (N + 1), (Polynomial.C c⁻¹ * Polynomial.X) ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow, map_pow]
    rw [hsum, h2, mul_pow, map_pow]
  have heval := congrArg (Polynomial.aeval A) hpoly
  simp only [map_mul, map_sub, map_one, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one] at heval
  rw [heval, smul_pow, one_pow, Matrix.smul_mul, Matrix.one_mul, smul_pow]

/-! ### Example 2: Matrix Exponential `e^z` and `e^z / 3` (`main.tex:474-482`) -/

/-- Degree-`N` Taylor polynomial `∑_{k=0}^N z^k / k!` of `exp z` (`main.tex:476`). -/
noncomputable def expTaylorPoly (N : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (N + 1), Polynomial.C (((k.factorial : ℕ) : ℂ)⁻¹) * Polynomial.X ^ k

/-- Evaluation formula for `expTaylorPoly`. -/
theorem expTaylorPoly_eval (N : ℕ) (z : ℂ) :
    (expTaylorPoly N).eval z = ∑ k ∈ Finset.range (N + 1), z ^ k / (k.factorial : ℂ) := by
  change (Polynomial.evalRingHom z) (expTaylorPoly N) = _
  rw [expTaylorPoly, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, div_eq_inv_mul]

/-- Bound `|e^z / 3| ≤ e / 3 < 1` on the closed unit disk `‖z‖ ≤ 1` (`main.tex:474`). -/
theorem exp_div_three_norm_lt_one {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z / 3‖ ≤ Real.exp 1 / 3 ∧ Real.exp 1 / 3 < 1 := by
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  refine ⟨?_, by linarith⟩
  rw [norm_div, Complex.norm_ofNat, Complex.norm_exp]
  have hre : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hre) (by norm_num)

/-- Factorial truncation bound for `exp z` on `‖z‖ ≤ 1` (`main.tex:474-476`):
`|e^z - ∑_{k=0}^N z^k / k!| ≤ e / (N + 1)!`. -/
theorem exp_truncation_le (N : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - (expTaylorPoly N).eval z‖ ≤ Real.exp 1 / ((N + 1).factorial : ℝ) := by
  rw [expTaylorPoly_eval]
  have hbound : ‖Complex.exp z - ∑ k ∈ Finset.range (N + 1), z ^ k / (k.factorial : ℂ)‖ ≤
      ‖z‖ ^ (N + 1) * (((N + 1).succ : ℝ) * (((N + 1).factorial : ℝ) * (N + 1 : ℝ))⁻¹) := by
    simpa [Nat.succ_eq_add_one] using Complex.exp_bound hz (Nat.succ_pos N)
  have hzpow : ‖z‖ ^ (N + 1) ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
  have hfact_pos : (0 : ℝ) < ((N + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (N + 1))
  have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hfrac : (((N + 1).succ : ℝ) * (((N + 1).factorial : ℝ) * (N + 1 : ℝ))⁻¹) ≤
      Real.exp 1 / ((N + 1).factorial : ℝ) := by
    have h2 : ((N + 1).succ : ℝ) / (N + 1 : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hN1_pos]
      push_cast
      linarith
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hrew : ((N + 1).succ : ℝ) * (((N + 1).factorial : ℝ) * (N + 1 : ℝ))⁻¹ =
        (((N + 1).succ : ℝ) / (N + 1 : ℝ)) / ((N + 1).factorial : ℝ) := by
      field_simp [hfact_pos.ne', hN1_pos.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right (h2.trans he2) hfact_pos.le
  calc
    ‖Complex.exp z - ∑ k ∈ Finset.range (N + 1), z ^ k / (k.factorial : ℂ)‖
      ≤ ‖z‖ ^ (N + 1) * (((N + 1).succ : ℝ) * (((N + 1).factorial : ℝ) * (N + 1 : ℝ))⁻¹) := hbound
    _ ≤ 1 * (((N + 1).succ : ℝ) * (((N + 1).factorial : ℝ) * (N + 1 : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_right hzpow (by positivity)
    _ ≤ Real.exp 1 / ((N + 1).factorial : ℝ) := by rw [one_mul]; exact hfrac

/-- Explicit `O(log(1/ε) / log log(1/ε))` degree sufficiency for Example 2 (`main.tex:476-481`):
for every `0 < ε ≤ e⁻²` and every `N ≥ 3 * log(1/ε) / log(log(1/ε))`,
`|e^z - ∑_{k=0}^N z^k / k!| ≤ ε` uniformly on `‖z‖ ≤ 1`. -/
theorem exp_truncation_le_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ Real.exp (-2)) {N : ℕ}
    (hN : 3 * (Real.log ε⁻¹ / Real.log (Real.log ε⁻¹)) ≤ (N : ℝ)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - (expTaylorPoly N).eval z‖ ≤ ε := by
  have htrunc := exp_truncation_le N hz
  set L := Real.log ε⁻¹
  have hL_ge2 : 2 ≤ L := by
    have hinv : Real.exp 2 ≤ ε⁻¹ := by
      have h1 := inv_anti₀ hε0 hε1
      rwa [← Real.exp_neg, neg_neg] at h1
    have hlog := Real.log_le_log (Real.exp_pos 2) hinv
    rwa [Real.log_exp] at hlog
  have hL_pos : 0 < L := by linarith
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have hlog_lt_sqrt : Real.log L < Real.sqrt L := by
    have hs_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
    have h1 := Real.log_le_sub_one_of_pos (div_pos hs_pos zero_lt_two)
    rw [Real.log_div hs_pos.ne' two_ne_zero] at h1
    have hlog2 : Real.log 2 < 1 := by
      have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hl := Real.log_lt_log zero_lt_two h2e
      rwa [Real.log_exp] at hl
    have hsq : Real.log L = 2 * Real.log (Real.sqrt L) := by
      have hsq' : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt hL_pos.le
      calc
        Real.log L = Real.log ((Real.sqrt L) ^ 2) := by rw [hsq']
        _ = 2 * Real.log (Real.sqrt L) := by rw [Real.log_pow]; norm_num
    linarith
  set m : ℕ := N + 1
  have hm_ge : 3 * (L / Real.log L) ≤ (m : ℝ) := by
    have : (N : ℝ) ≤ (m : ℝ) := by simp [m]
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge
  have he_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hm_gt_esqrt : Real.exp 1 * Real.sqrt L < (m : ℝ) := by
    have h1 : Real.exp 1 * Real.sqrt L < 3 * (L / Real.log L) := by
      rw [← mul_div_assoc, lt_div_iff₀ hlogL_pos]
      have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
      have hstep1 : Real.exp 1 * Real.sqrt L * Real.log L <
          Real.exp 1 * Real.sqrt L * Real.sqrt L :=
        mul_lt_mul_of_pos_left hlog_lt_sqrt (mul_pos (Real.exp_pos 1) (Real.sqrt_pos.mpr hL_pos))
      have hstep2 : Real.exp 1 * (Real.sqrt L * Real.sqrt L) < 3 * L := by
        rw [hsq]; nlinarith
      linarith
    linarith
  have hlogm : 1 + Real.log L / 2 < Real.log (m : ℝ) := by
    have hlog := Real.log_lt_log (mul_pos (Real.exp_pos 1) (Real.sqrt_pos.mpr hL_pos)) hm_gt_esqrt
    rw [Real.log_mul (Real.exp_pos 1).ne' (Real.sqrt_pos.mpr hL_pos).ne', Real.log_exp,
      Real.log_sqrt hL_pos.le] at hlog
    exact hlog
  have hfact_lb : (m : ℝ) ^ m / Real.exp (m : ℝ) ≤ (m.factorial : ℝ) := by
    have hterm : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg hm_pos.le (m + 1)
      have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
      have hsingle : (m : ℝ) ^ m / (m.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i : ℕ ↦ (m : ℝ) ^ i / (i.factorial : ℝ))
          (fun i _ ↦ by positivity) hmem
      exact hsingle.trans hsum
    have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    rw [div_le_iff₀ (Real.exp_pos _)]
    have h1 := (div_le_iff₀ hfact_pos).mp hterm
    linarith
  have hexp_ge : Real.exp (L + 1) ≤ (m : ℝ) ^ m / Real.exp (m : ℝ) := by
    have hpow : (m : ℝ) ^ m / Real.exp (m : ℝ) =
        Real.exp ((m : ℝ) * (Real.log (m : ℝ) - 1)) := by
      rw [mul_sub, mul_one, Real.exp_sub, mul_comm (m : ℝ) (Real.log (m : ℝ)),
        ← Real.rpow_def_of_pos hm_pos, Real.rpow_natCast]
    rw [hpow]
    apply Real.exp_le_exp.mpr
    have hprod : (3 / 2 : ℝ) * L ≤ (m : ℝ) * (Real.log (m : ℝ) - 1) := by
      have h1 : (3 / 2 : ℝ) * L = (3 * (L / Real.log L)) * (Real.log L / 2) := by
        field_simp [hlogL_pos.ne']
      rw [h1]
      exact mul_le_mul hm_ge (by linarith) (by positivity) hm_pos.le
    linarith
  have hfact_ge : Real.exp 1 / ε ≤ (m.factorial : ℝ) := by
    have hL_exp : Real.exp (L + 1) = Real.exp 1 / ε := by
      rw [Real.exp_add, Real.exp_log (inv_pos.mpr hε0), inv_eq_one_div]
      ring
    linarith
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hdiv : Real.exp 1 / (m.factorial : ℝ) ≤ ε := by
    rw [div_le_iff₀ hfact_pos]
    have h1 := (div_le_iff₀ hε0).mp hfact_ge
    linarith
  exact htrunc.trans hdiv

/-! ### Joint Non-Vacuity Witness on a Non-Diagonalizable `2 × 2` Matrix (`docs/CHECKLIST.md`) -/

/-- Explicit non-diagonalizable `2 × 2` matrix `A = !![0, 1/2; 0, 0]` (`‖A‖ ≤ 1`), its exact
`1`-ancilla unitary block-encoding `U_A`, and degree-2 polynomial `P(z) = (1 + z + z^2) / 3`,
jointly witnessing all hypotheses and non-trivial conclusions of Theorem 3
(`quantum_eigenvalue_transformation_exact`) without assuming diagonalizability (`main.tex:460`). -/
theorem nonDiagBlockEncoding_qet_witness :
    ∃ (U : Matrix.unitaryGroup ((Fin 1 → Bool) × Fin 2) ℂ)
      (A : Matrix (Fin 2) (Fin 2) ℂ) (P : Polynomial ℂ),
      A ≠ 0 ∧
      (¬ ∃ (S : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ),
        IsUnit S ∧ A = S * Matrix.diagonal d * S⁻¹) ∧
      IsBlockEncoding 1 0 U A ∧
      ‖A‖ ≤ 1 ∧
      P.natDegree ≤ 2 ∧
      (∀ z : ℂ, ‖z‖ < 1 → ‖P.eval z‖ ≤ 1) ∧
      Polynomial.aeval A P ≠ 0 ∧
      ∃ R : Fin 3 → TauCeti.SU2,
        IsBlockEncoding (1 + (qetCounterBits 2 + 1)) 0
          (gqspComposedUnitary R (regularizedUnitary (qetCounterBits 2) 1 U))
          (Polynomial.aeval A P) := by
  let s : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)
  have hs_sq : s * s = (3 : ℂ) / 4 := by
    simp only [s, ← Complex.ofReal_mul]
    have hr : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    rw [hr]; push_cast; ring
  have hs_conj : starRingEnd ℂ s = s := Complex.conj_ofReal _
  let rawU : Matrix ((Fin 1 → Bool) × Fin 2) ((Fin 1 → Bool) × Fin 2) ℂ :=
    Matrix.of fun p q ↦
      match p.1 0, p.2, q.1 0, q.2 with
      | false, 0, false, 1 => (2 : ℂ)⁻¹
      | false, 0, true, 0 => s
      | false, 1, true, 1 => 1
      | true, 0, false, 0 => 1
      | true, 1, false, 1 => s
      | true, 1, true, 0 => -((2 : ℂ)⁻¹)
      | _, _, _, _ => 0
  have hrawU_unit : rawU ∈ Matrix.unitaryGroup ((Fin 1 → Bool) × Fin 2) ℂ := by
    have hsum1 : ∀ f : (Fin 1 → Bool) → ℂ,
        (∑ b : Fin 1 → Bool, f b) = f (fun _ ↦ false) + f (fun _ ↦ true) := by
      intro f
      let e : (Fin 1 → Bool) ≃ Bool :=
        { toFun := fun b ↦ b 0
          invFun := fun x _ ↦ x
          left_inv := fun b ↦ by ext k; fin_cases k; rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.sum_equiv e _ (fun x : Bool ↦ f (fun _ ↦ x)) (fun b ↦ by
        congr 1; ext k; fin_cases k; rfl)]
      simp [add_comm]
    rw [Matrix.mem_unitaryGroup_iff']
    ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
    have hb₁ : b₁ = fun _ ↦ b₁ 0 := by ext k; fin_cases k; rfl
    have hb₂ : b₂ = fun _ ↦ b₂ 0 := by ext k; fin_cases k; rfl
    rw [hb₁, hb₂, Matrix.mul_apply, Fintype.sum_prod_type, hsum1]
    simp only [Fin.sum_univ_two, Matrix.star_apply, Complex.star_def, Matrix.one_apply,
      Prod.mk.injEq, rawU, Matrix.of_apply]
    have hft : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
      have h0 := congrFun h 0; cases h0
    cases b₁ 0 <;> cases b₂ 0 <;> fin_cases i₁ <;> fin_cases i₂ <;>
      simp [hft, hft.symm, hs_conj, map_ofNat, hs_sq] <;> ring
  let U : Matrix.unitaryGroup ((Fin 1 → Bool) × Fin 2) ℂ := ⟨rawU, hrawU_unit⟩
  let A : Matrix (Fin 2) (Fin 2) ℂ := topLeftBlock 1 U.1
  have hA_entries : A = Matrix.of ![![(0 : ℂ), (2 : ℂ)⁻¹], ![0, 0]] := by
    ext i j
    rw [show A i j = rawU (ancZero 1, i) (ancZero 1, j) from topLeftBlock_apply 1 rawU i j]
    simp only [rawU, Matrix.of_apply, ancZero_apply]
    fin_cases i <;> fin_cases j <;> rfl
  have hA_ne : A ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    rw [hA_entries] at h01
    norm_num at h01
  have hA_sq : A ^ 2 = 0 := by
    rw [hA_entries, sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hA_nondiag : ¬ ∃ (S : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ),
      IsUnit S ∧ A = S * Matrix.diagonal d * S⁻¹ := by
    rintro ⟨S, d, hS, hEq⟩
    have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
    have h1 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdet
    have hD2 : (Matrix.diagonal d) ^ 2 = 0 := by
      have hconj := aeval_conj_of_isUnit hS hEq (Polynomial.X ^ 2)
      simp only [map_pow, Polynomial.aeval_X, hA_sq] at hconj
      calc
        (Matrix.diagonal d) ^ 2
          = (S⁻¹ * S) * (Matrix.diagonal d) ^ 2 * (S⁻¹ * S) := by rw [h1, one_mul, mul_one]
        _ = S⁻¹ * (S * (Matrix.diagonal d) ^ 2 * S⁻¹) * S := by simp [Matrix.mul_assoc]
        _ = S⁻¹ * 0 * S := by rw [← hconj]
        _ = 0 := by simp
    have hd0 : d = fun _ ↦ 0 := by
      ext i
      have hi := congrFun (congrFun hD2 i) i
      simp only [Matrix.diagonal_pow, Matrix.diagonal_apply_eq, Matrix.zero_apply] at hi
      exact sq_eq_zero_iff.mp hi
    rw [hd0, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul] at hEq
    exact hA_ne hEq
  have hU_be : IsBlockEncoding 1 0 U A := by
    rw [isBlockEncoding_iff]; simp [A]
  have hA_norm : ‖A‖ ≤ 1 := hU_be.norm_le_one_of_zero
  let P : Polynomial ℂ := Polynomial.C ((3 : ℂ)⁻¹) * (1 + Polynomial.X + Polynomial.X ^ 2)
  have hP_deg : P.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (Polynomial.natDegree_X_pow_le 2))
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_X_le.trans (by norm_num)))
  have hP_disk : ∀ z : ℂ, ‖z‖ < 1 → ‖P.eval z‖ ≤ 1 := by
    intro z hz
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X, norm_mul, norm_inv,
      Complex.norm_ofNat]
    have htri : ‖1 + z + z ^ 2‖ ≤ 3 := by
      have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      calc
        ‖1 + z + z ^ 2‖ ≤ ‖1 + z‖ + ‖z ^ 2‖ := norm_add_le _ _
        _ ≤ ‖(1 : ℂ)‖ + ‖z‖ + ‖z‖ ^ 2 := by linarith [norm_add_le (1 : ℂ) z, norm_pow z 2]
        _ ≤ 3 := by rw [norm_one]; linarith
    linarith
  have hPA_ne : Polynomial.aeval A P ≠ 0 := by
    intro h0
    have hPA_eq : Polynomial.aeval A P = ((3 : ℂ)⁻¹) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + A) := by
      simp only [P, map_mul, map_add, map_one, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, hA_sq, add_zero]
    rw [hPA_eq] at h0
    have h00 := congrFun (congrFun h0 0) 0
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.zero_apply,
      smul_eq_mul, hA_entries, Matrix.of_apply, Matrix.cons_val_zero] at h00
    norm_num at h00
  obtain ⟨R, hR, _, _⟩ := quantum_eigenvalue_transformation_exact hP_deg hP_disk hU_be
  exact ⟨U, A, P, hA_ne, hA_nondiag, hU_be, hA_norm, hP_deg, hP_disk, hPA_ne, R, hR⟩

end

end Papers.arxiv_2604_19688
