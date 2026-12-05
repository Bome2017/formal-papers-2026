module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Fauber, Alireza Moradzadeh, "Structure
   of the Circular-Dyadic Convolution Error", arXiv:2607.15293 (v1),
   https://arxiv.org/abs/2607.15293v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2607_15293.Defs
public import Papers.arxiv_2607_15293.NullSpaceAndRank
public import Papers.arxiv_2607_15293.ZeroErrorAndMatching

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expected Substitution Error and Alignment Quadratic Form

This module formalizes Section 4.4 (Expected Error) and Appendix D (Quadratic Form Analysis)
of Fauber and Moradzadeh, *Structure of the Circular--Dyadic Convolution Error*
(`arXiv:2607.15293v1`), for real signals of length $N = 2^m$ on `Fin (2 ^ m) → ℝ`.

## Main declarations

- **Euclidean norm, Frobenius norm, alignment scalar, and Frobenius expansion**:
  `vecNormSq`, `frobeniusNormSq`, `alignmentScalar`, `frobeniusNormSq_circMatrix`,
  `frobeniusNormSq_dyadicMatrix`, `frobeniusNormSq_errorMatrix`.
- **Total matching index pairs**:
  `totalMatchingPairs`, `totalMatchingPairs_eq` ($M = 4 \cdot 3^{m-1}$ for $m \ge 1$).
- **Expected squared substitution error and energy ratio**:
  `expected_fixed_filter_error_sq`, `thm_expected_error_sq`, `expected_circConv_normSq`,
  `cor_error_output_energy_ratio`, `tendsto_error_output_energy_ratio`.
- **Alignment transition matrix, symmetrized quadratic form, and eigenspace characterization**:
  `transitionCountMatrix`, `transitionSymMatrix`, `alignmentScalar_eq_quadratic`,
  `alignmentScalar_eq_quadratic_sym`, `transitionCountMatrix_row_sum`,
  `transitionCountMatrix_col_sum`, `transitionSymMatrix_mulVec_ones`,
  `transitionCountMatrix_diag`, `transitionCountMatrix_diag_eq_two_pow`,
  `thm_alignment_range_and_eigenspace`.

## Source correspondence

- Equation `(13)`: `alignmentScalar`, `alignmentScalar_def`.
- Equation `(14)`: `frobeniusNormSq_errorMatrix`.
- Equations `(15)`–`(16)`:
  `expected_fixed_filter_error_sq_of_uncorrelated`, `expected_fixed_filter_error_sq`.
- Theorem `7` (`\label{thm:expected-error}`, Equations `(17)`–`(18)`):
  `totalMatchingPairs_eq`, `expected_alignmentScalar`, `thm_expected_error_sq`.
- Corollary `8` (`\label{cor:ratio}`, Equation `(19)`):
  `expected_circConv_normSq`, `cor_error_output_energy_ratio`,
  `tendsto_error_output_energy_ratio`.
- Theorem `9` (`\label{thm:lambda-max}`, Equations `(20)`–`(21)`) and Appendix `D`
  (`\label{app:quadratic-form}`, Equation `(22)` / `\label{eq:T-def}`):
  `transitionCountMatrix`, `transitionSymMatrix`, `alignmentScalar_eq_quadratic`,
  `alignmentScalar_eq_quadratic_sym`, `transitionCountMatrix_row_sum`,
  `transitionCountMatrix_col_sum`, `transitionSymMatrix_mulVec_ones`,
  `transitionCountMatrix_diag`, `transitionCountMatrix_diag_eq_two_pow`,
  `neg_two_pow_mul_vecNormSq_le_alignmentScalar`,
  `alignmentScalar_le_two_pow_mul_vecNormSq`, `alignmentScalar_eq_upper_iff`,
  `transitionSymMatrix_mulVec_eq_iff`, `thm_alignment_range_and_eigenspace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_15293

open scoped BigOperators Matrix ProbabilityTheory MeasureTheory

/-! ### Norms, Alignment Scalar, and Frobenius Expansion -/

section NormsAndFrobenius

variable {m : ℕ}

/-- Squared Euclidean $\ell^2$-norm $\|u\|_2^2 = \sum_{k=0}^{2^m - 1} u[k]^2$. -/
def vecNormSq (u : Fin (2 ^ m) → ℝ) : ℝ :=
  ∑ k : Fin (2 ^ m), u k ^ 2

/-- Definitional unfolding of `vecNormSq`. -/
theorem vecNormSq_def (u : Fin (2 ^ m) → ℝ) :
    vecNormSq u = ∑ k : Fin (2 ^ m), u k ^ 2 := rfl

/-- Nonnegativity of `vecNormSq`. -/
theorem vecNormSq_nonneg (u : Fin (2 ^ m) → ℝ) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg fun k _ ↦ sq_nonneg (u k)

/-- Vanishing characterization `vecNormSq u = 0 ↔ u = 0`. -/
theorem vecNormSq_eq_zero_iff (u : Fin (2 ^ m) → ℝ) : vecNormSq u = 0 ↔ u = 0 := by
  rw [vecNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (u k))]
  constructor
  · intro h
    ext k
    exact sq_eq_zero_iff.mp (h k (Finset.mem_univ k))
  · rintro rfl k _
    simp

/-- Inner-product form `vecNormSq u = dotProduct u u`. -/
theorem vecNormSq_eq_dotProduct (u : Fin (2 ^ m) → ℝ) : vecNormSq u = dotProduct u u := by
  rw [vecNormSq_def, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Squared Frobenius norm $\|A\|_F^2 = \sum_{n,k} A_{n,k}^2$. -/
def frobeniusNormSq (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ) : ℝ :=
  ∑ n : Fin (2 ^ m), ∑ k : Fin (2 ^ m), A n k ^ 2

/-- Definitional unfolding of `frobeniusNormSq`. -/
theorem frobeniusNormSq_def (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ) :
    frobeniusNormSq A = ∑ n : Fin (2 ^ m), ∑ k : Fin (2 ^ m), A n k ^ 2 := rfl

/-- Nonnegativity of `frobeniusNormSq`. -/
theorem frobeniusNormSq_nonneg (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg (A n k)

/-- Vanishing characterization `frobeniusNormSq A = 0 ↔ A = 0`. -/
theorem frobeniusNormSq_eq_zero_iff (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ) :
    frobeniusNormSq A = 0 ↔ A = 0 := by
  rw [frobeniusNormSq_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun n _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg (A n k))]
  constructor
  · intro h
    ext n k
    have hn := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (A n j))
      |>.mp (h n (Finset.mem_univ n))
    exact sq_eq_zero_iff.mp (hn k (Finset.mem_univ k))
  · rintro rfl n _
    simp

/-- Alignment scalar $Q(u) = \sum_{n,k} u[(n-k)\bmod 2^m]\,u[n \oplus k]$ measuring Frobenius
inner-product alignment between $\mathbf{C}^u$ and $\mathbf{H}^u$. -/
def alignmentScalar (u : Fin (2 ^ m) → ℝ) : ℝ :=
  ∑ n : Fin (2 ^ m), ∑ k : Fin (2 ^ m), u (n - k) * u (finXor n k)

/-- Definitional unfolding of `alignmentScalar`. -/
theorem alignmentScalar_def (u : Fin (2 ^ m) → ℝ) :
    alignmentScalar u = ∑ n : Fin (2 ^ m), ∑ k : Fin (2 ^ m), u (n - k) * u (finXor n k) := rfl

/-- Squared Frobenius norm of the circular convolution matrix:
$\|\mathbf{C}^u\|_F^2 = 2^m \|u\|_2^2$. -/
theorem frobeniusNormSq_circMatrix (u : Fin (2 ^ m) → ℝ) :
    frobeniusNormSq (circMatrix u) = (2 ^ m : ℝ) * vecNormSq u := by
  rw [frobeniusNormSq_def]
  have hrow : ∀ n : Fin (2 ^ m), ∑ k : Fin (2 ^ m), circMatrix u n k ^ 2 = vecNormSq u := by
    intro n
    simp only [circMatrix_apply, vecNormSq_def]
    exact Fintype.sum_equiv (Equiv.subLeft n) (fun k ↦ u (n - k) ^ 2) (fun j ↦ u j ^ 2)
      fun _ ↦ rfl
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]

/-- Squared Frobenius norm of the dyadic convolution matrix:
$\|\mathbf{H}^u\|_F^2 = 2^m \|u\|_2^2$. -/
theorem frobeniusNormSq_dyadicMatrix (u : Fin (2 ^ m) → ℝ) :
    frobeniusNormSq (dyadicMatrix u) = (2 ^ m : ℝ) * vecNormSq u := by
  rw [frobeniusNormSq_def]
  have hrow : ∀ n : Fin (2 ^ m), ∑ k : Fin (2 ^ m), dyadicMatrix u n k ^ 2 = vecNormSq u := by
    intro n
    simp only [dyadicMatrix_apply, vecNormSq_def]
    exact Fintype.sum_equiv (finXorEquiv n) (fun k ↦ u (finXor n k) ^ 2) (fun j ↦ u j ^ 2)
      fun _ ↦ rfl
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]

/-- Squared Frobenius norm of the substitution error operator:
$\|\mathbf{C}^u - \mathbf{H}^u\|_F^2 = 2 \cdot 2^m \|u\|_2^2 - 2 Q(u)$. -/
theorem frobeniusNormSq_errorMatrix (u : Fin (2 ^ m) → ℝ) :
    frobeniusNormSq (errorMatrix u) = 2 * (2 ^ m : ℝ) * vecNormSq u - 2 * alignmentScalar u := by
  have hexp : frobeniusNormSq (errorMatrix u) =
      frobeniusNormSq (circMatrix u) + frobeniusNormSq (dyadicMatrix u) -
        2 * alignmentScalar u := by
    simp only [frobeniusNormSq_def, errorMatrix_apply, circMatrix_apply, dyadicMatrix_apply,
      alignmentScalar_def, Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hexp, frobeniusNormSq_circMatrix, frobeniusNormSq_dyadicMatrix]
  ring

/-- Squared Frobenius norm of the sum $\mathbf{C}^u + \mathbf{H}^u$:
$\|\mathbf{C}^u + \mathbf{H}^u\|_F^2 = 2 \cdot 2^m \|u\|_2^2 + 2 Q(u)$. -/
theorem frobeniusNormSq_circMatrix_add_dyadicMatrix (u : Fin (2 ^ m) → ℝ) :
    frobeniusNormSq (circMatrix u + dyadicMatrix u) =
      2 * (2 ^ m : ℝ) * vecNormSq u + 2 * alignmentScalar u := by
  have hexp : frobeniusNormSq (circMatrix u + dyadicMatrix u) =
      frobeniusNormSq (circMatrix u) + frobeniusNormSq (dyadicMatrix u) +
        2 * alignmentScalar u := by
    simp only [frobeniusNormSq_def, Matrix.add_apply, circMatrix_apply, dyadicMatrix_apply,
      alignmentScalar_def, Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hexp, frobeniusNormSq_circMatrix, frobeniusNormSq_dyadicMatrix]
  ring

end NormsAndFrobenius

/-! ### Total Number of Matching Index Pairs -/

section MatchingPairCount

/-- Total count $M(m) = |\{(n,k) \in \{0,\ldots,2^m-1\}^2 : (n-k)\bmod 2^m = n \oplus k\}|$
of matching index pairs across all output and filter positions. -/
def totalMatchingPairs (m : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin (2 ^ m) × Fin (2 ^ m) ↦ p.1 - p.2 = finXor p.1 p.2).card

/-- Definitional unfolding of `totalMatchingPairs`. -/
theorem totalMatchingPairs_def (m : ℕ) :
    totalMatchingPairs m =
      (Finset.univ.filter fun p : Fin (2 ^ m) × Fin (2 ^ m) ↦
        p.1 - p.2 = finXor p.1 p.2).card := rfl

/-- Decomposition of total matching index pairs into row-wise matching set cardinalities:
$M(m) = \sum_{n=0}^{2^m-1} |S_n|$. -/
theorem totalMatchingPairs_eq_sum_card_matchingSet (m : ℕ) :
    totalMatchingPairs m = ∑ n : Fin (2 ^ m), (matchingSet n).card := by
  rw [totalMatchingPairs_def, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [matchingSet_def, Finset.card_filter]

private lemma popCount_two_mul_add_bit_aux (x b : ℕ) (hb : b < 2) :
    popCount (2 * x + b) = popCount x + b := by
  interval_cases b
  · simp only [add_zero]
    by_cases hx : x = 0
    · subst hx; rfl
    · simp [popCount_def, Nat.bit0_bits x hx]
  · simp [popCount_def]

private lemma sum_two_pow_popCount (k : ℕ) :
    ∑ ν ∈ Finset.range (2 ^ k), 2 ^ popCount ν = 3 ^ k := by
  induction k with
  | zero =>
    have h0 : popCount 0 = 0 := by simp [popCount_def]
    simp [h0]
  | succ k ih =>
    let S := Finset.range (2 ^ k)
    let f0 : ℕ → ℕ := fun q ↦ 2 * q
    let f1 : ℕ → ℕ := fun q ↦ 2 * q + 1
    have hf0_inj : Set.InjOn f0 (S : Set ℕ) := fun x _ y _ h ↦ by dsimp [f0] at h; omega
    have hf1_inj : Set.InjOn f1 (S : Set ℕ) := fun x _ y _ h ↦ by dsimp [f1] at h; omega
    have hdisj : Disjoint (S.image f0) (S.image f1) := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      rcases Finset.mem_image.mp hx0 with ⟨q0, _, rfl⟩
      rcases Finset.mem_image.mp hx1 with ⟨q1, _, h⟩
      dsimp [f0, f1] at h
      omega
    have hunion : Finset.range (2 ^ (k + 1)) = S.image f0 ∪ S.image f1 := by
      ext ν
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image, S, f0, f1]
      constructor
      · intro hν
        by_cases hpar : ν % 2 = 0
        · left
          refine ⟨ν / 2, ?_, by omega⟩
          rw [pow_succ'] at hν
          omega
        · right
          refine ⟨ν / 2, ?_, by omega⟩
          rw [pow_succ'] at hν
          omega
      · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
        · rw [pow_succ']; omega
        · rw [pow_succ']; omega
    rw [hunion, Finset.sum_union hdisj, Finset.sum_image hf0_inj, Finset.sum_image hf1_inj,
      ← Finset.sum_add_distrib]
    have hterm : ∀ q ∈ S, 2 ^ popCount (f0 q) + 2 ^ popCount (f1 q) = 3 * 2 ^ popCount q := by
      intro q _
      have hp0 : popCount (f0 q) = popCount q := by
        simpa [f0] using popCount_two_mul_add_bit_aux q 0 (by omega)
      have hp1 : popCount (f1 q) = popCount q + 1 := by
        simpa [f1] using popCount_two_mul_add_bit_aux q 1 (by omega)
      rw [hp0, hp1, pow_succ']
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih, pow_succ']

/-- Closed-form count of matching index pairs:
$M(m) = 4 \cdot 3^{m-1}$ for all $m \ge 1$. -/
theorem totalMatchingPairs_eq {m : ℕ} (hm : 1 ≤ m) :
    totalMatchingPairs m = 4 * 3 ^ (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [totalMatchingPairs_eq_sum_card_matchingSet]
  simp_rw [card_matchingSet hm]
  simp only [Nat.add_sub_cancel]
  let eqv : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k + 1)) :=
    { toFun := fun q ↦ ⟨2 ^ k * q.2.val + q.1.val, by
        rcases q with ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
        rw [pow_succ']
        interval_cases q2 <;> simp <;> omega⟩
      invFun := fun n ↦ (⟨n.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩,
        ⟨n.val / 2 ^ k, by
          have hn2 : n.val < 2 ^ k * 2 := calc
            n.val < 2 ^ (k + 1) := n.isLt
            _ = 2 ^ k * 2 := pow_succ 2 k
          exact Nat.div_lt_of_lt_mul hn2⟩)
      left_inv := fun ⟨ν, c⟩ ↦ by
        have hν := ν.isLt
        ext <;> dsimp
        · rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hν]
        · rw [Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hν, add_zero]
      right_inv := fun n ↦ by
        ext; dsimp
        exact Nat.div_add_mod n.val (2 ^ k) }
  have hsum_eqv : ∑ n : Fin (2 ^ (k + 1)), 2 ^ (popCount (n.val % 2 ^ k) + 1) =
      ∑ q : Fin (2 ^ k) × Fin 2, 2 ^ (popCount ((eqv q).val % 2 ^ k) + 1) :=
    (Fintype.sum_equiv eqv
      (fun q : Fin (2 ^ k) × Fin 2 ↦ 2 ^ (popCount ((eqv q).val % 2 ^ k) + 1))
      (fun n : Fin (2 ^ (k + 1)) ↦ 2 ^ (popCount (n.val % 2 ^ k) + 1))
      fun _ ↦ rfl).symm
  rw [hsum_eqv, Fintype.sum_prod_type]
  have hinner : ∀ ν : Fin (2 ^ k),
      ∑ c : Fin 2, 2 ^ (popCount ((eqv (ν, c)).val % 2 ^ k) + 1) =
        4 * 2 ^ popCount ν.val := by
    intro ν
    have hmod : ∀ c : Fin 2, (eqv (ν, c)).val % 2 ^ k = ν.val := by
      intro c
      dsimp [eqv]
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt ν.isLt]
    simp_rw [hmod]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_succ']
    ring
  simp_rw [hinner, ← Finset.mul_sum]
  have hrange : ∑ ν : Fin (2 ^ k), 2 ^ popCount ν.val =
      ∑ ν ∈ Finset.range (2 ^ k), 2 ^ popCount ν :=
    Fin.sum_univ_eq_sum_range (fun ν ↦ 2 ^ popCount ν) (2 ^ k)
  rw [hrange, sum_two_pow_popCount]

end MatchingPairCount

/-! ### Expected Squared Error and Energy Ratio -/

section ExpectedError

open MeasureTheory

variable {Ω : Type*} [MeasureSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma integrable_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

omit [IsProbabilityMeasure P] in
/-- Distinct entries of an independent zero-mean second-moment random vector are uncorrelated:
$\mathbb{E}[X[k]\,X[\ell]] = 0$ for $k \neq \ell$. -/
theorem integral_mul_eq_zero_of_iIndepFun {ι : Type*} {X : Ω → ι → ℝ}
    (hX_indep : ProbabilityTheory.iIndepFun (fun k ω ↦ X ω k) P)
    (hX_memLp : ∀ k, MemLp (fun ω ↦ X ω k) 2 P)
    (hX_mean : ∀ k, ∫ ω, X ω k ∂P = 0) {k l : ι} (hkl : k ≠ l) :
    ∫ ω, X ω k * X ω l ∂P = 0 := by
  have hind := hX_indep.indepFun hkl
  rw [hind.integral_fun_mul_eq_mul_integral (hX_memLp k).aestronglyMeasurable
    (hX_memLp l).aestronglyMeasurable, hX_mean k, hX_mean l, mul_zero]

/-- Expected squared $\ell^2$-norm of $A v$ for a deterministic matrix $A$ and an uncorrelated
second-moment random vector $v$ with entrywise second moment $\sigma_v^2$:
$\mathbb{E}[\|A v\|_2^2] = \|A\|_F^2\,\sigma_v^2$. -/
theorem expected_matrix_mulVec_normSq {m : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ)
    (v : Ω → Fin (2 ^ m) → ℝ) (σ_v : ℝ)
    (hv_memLp : ∀ k, MemLp (fun ω ↦ v ω k) 2 P)
    (hv_var : ∀ k, ∫ ω, v ω k ^ 2 ∂P = σ_v ^ 2)
    (hv_uncorr : ∀ k l, k ≠ l → ∫ ω, v ω k * v ω l ∂P = 0) :
    ∫ ω, vecNormSq (A.mulVec (v ω)) ∂P = frobeniusNormSq A * σ_v ^ 2 := by
  have hint_prod : ∀ k l, Integrable (fun ω ↦ v ω k * v ω l) P :=
    fun k l ↦ (hv_memLp k).integrable_mul (hv_memLp l)
  have hexpand : ∀ ω, vecNormSq (A.mulVec (v ω)) =
      ∑ n : Fin (2 ^ m), ∑ k : Fin (2 ^ m), ∑ l : Fin (2 ^ m),
        A n k * A n l * (v ω k * v ω l) := by
    intro ω
    simp only [vecNormSq_def, Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  simp_rw [hexpand]
  rw [integral_finset_sum' _ _ fun n _ ↦
    integrable_finset_sum' _ _ fun k _ ↦
      integrable_finset_sum' _ _ fun l _ ↦ (hint_prod k l).const_mul (A n k * A n l)]
  simp_rw [integral_finset_sum' _ _ fun k _ ↦
    integrable_finset_sum' _ _ fun l _ ↦ (hint_prod k l).const_mul (A _ k * A _ l)]
  simp_rw [integral_finset_sum' _ _ fun l _ ↦ (hint_prod _ l).const_mul (A _ _ * A _ l)]
  simp_rw [integral_const_mul]
  rw [frobeniusNormSq_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · have hsq : (fun ω ↦ v ω k * v ω k) = (fun ω ↦ v ω k ^ 2) := funext fun ω ↦ (sq (v ω k)).symm
    rw [hsq, hv_var k]
    ring
  · intro l _ hlk
    rw [hv_uncorr k l hlk.symm, mul_zero]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- Fixed-filter expected squared error under uncorrelated second-moment inputs:
$\mathbb{E}_v[\|\mathbf{e}\|_2^2] = \bigl(2 \cdot 2^m \|u\|_2^2 - 2 Q(u)\bigr)\,\sigma_v^2$. -/
theorem expected_fixed_filter_error_sq_of_uncorrelated {m : ℕ}
    (u : Fin (2 ^ m) → ℝ) (v : Ω → Fin (2 ^ m) → ℝ) (σ_v : ℝ)
    (hv_memLp : ∀ k, MemLp (fun ω ↦ v ω k) 2 P)
    (hv_var : ∀ k, ∫ ω, v ω k ^ 2 ∂P = σ_v ^ 2)
    (hv_uncorr : ∀ k l, k ≠ l → ∫ ω, v ω k * v ω l ∂P = 0) :
    ∫ ω, vecNormSq (errorSignal u (v ω)) ∂P =
      (2 * (2 ^ m : ℝ) * vecNormSq u - 2 * alignmentScalar u) * σ_v ^ 2 := by
  simp_rw [← errorMatrix_mulVec u]
  rw [expected_matrix_mulVec_normSq (errorMatrix u) v σ_v hv_memLp hv_var hv_uncorr,
    frobeniusNormSq_errorMatrix]

/-- Fixed-filter expected squared error for independent zero-mean inputs with variance $\sigma_v^2$:
$\mathbb{E}_v[\|\mathbf{e}\|_2^2] = \bigl(2 \cdot 2^m \|u\|_2^2 - 2 Q(u)\bigr)\,\sigma_v^2$. -/
theorem expected_fixed_filter_error_sq {m : ℕ}
    (u : Fin (2 ^ m) → ℝ) (v : Ω → Fin (2 ^ m) → ℝ) (σ_v : ℝ)
    (hv_indep : ProbabilityTheory.iIndepFun (fun k ω ↦ v ω k) P)
    (hv_memLp : ∀ k, MemLp (fun ω ↦ v ω k) 2 P)
    (hv_mean : ∀ k, ∫ ω, v ω k ∂P = 0)
    (hv_var : ∀ k, ∫ ω, v ω k ^ 2 ∂P = σ_v ^ 2) :
    ∫ ω, vecNormSq (errorSignal u (v ω)) ∂P =
      (2 * (2 ^ m : ℝ) * vecNormSq u - 2 * alignmentScalar u) * σ_v ^ 2 :=
  expected_fixed_filter_error_sq_of_uncorrelated u v σ_v hv_memLp hv_var
    fun _ _ hkl ↦ integral_mul_eq_zero_of_iIndepFun hv_indep hv_memLp hv_mean hkl

/-- Expected squared norm of a random vector with entrywise second moment $\sigma_u^2$:
$\mathbb{E}[\|u\|_2^2] = 2^m \sigma_u^2$. -/
theorem expected_vecNormSq {m : ℕ}
    (u : Ω → Fin (2 ^ m) → ℝ) (σ_u : ℝ)
    (hu_memLp : ∀ k, MemLp (fun ω ↦ u ω k) 2 P)
    (hu_var : ∀ k, ∫ ω, u ω k ^ 2 ∂P = σ_u ^ 2) :
    ∫ ω, vecNormSq (u ω) ∂P = (2 ^ m : ℝ) * σ_u ^ 2 := by
  have hint_sq : ∀ k, Integrable (fun ω ↦ u ω k ^ 2) P := by
    intro k
    have hfun : (fun ω ↦ u ω k ^ 2) = fun ω ↦ u ω k * u ω k := funext fun ω ↦ sq (u ω k)
    rw [hfun]
    exact (hu_memLp k).integrable_mul (hu_memLp k)
  simp_rw [vecNormSq_def]
  rw [integral_finset_sum' _ _ fun k _ ↦ hint_sq k]
  simp_rw [hu_var]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]

/-- Expected alignment scalar for an i.i.d. centered filter of variance $\sigma_u^2$ ($m \ge 1$):
$\mathbb{E}[Q(u)] = 4 \cdot 3^{m-1} \sigma_u^2$. -/
theorem expected_alignmentScalar {m : ℕ} (hm : 1 ≤ m)
    (u : Ω → Fin (2 ^ m) → ℝ) (σ_u : ℝ)
    (hu_indep : ProbabilityTheory.iIndepFun (fun k ω ↦ u ω k) P)
    (hu_memLp : ∀ k, MemLp (fun ω ↦ u ω k) 2 P)
    (hu_mean : ∀ k, ∫ ω, u ω k ∂P = 0)
    (hu_var : ∀ k, ∫ ω, u ω k ^ 2 ∂P = σ_u ^ 2) :
    ∫ ω, alignmentScalar (u ω) ∂P = 4 * (3 : ℝ) ^ (m - 1) * σ_u ^ 2 := by
  have hint_prod : ∀ a b, Integrable (fun ω ↦ u ω a * u ω b) P :=
    fun a b ↦ (hu_memLp a).integrable_mul (hu_memLp b)
  simp_rw [alignmentScalar_def]
  rw [integral_finset_sum' _ _ fun n _ ↦
    integrable_finset_sum' _ _ fun k _ ↦ hint_prod (n - k) (finXor n k)]
  simp_rw [integral_finset_sum' _ _ fun k _ ↦ hint_prod _ (finXor _ k)]
  have hterm : ∀ n k : Fin (2 ^ m),
      ∫ ω, u ω (n - k) * u ω (finXor n k) ∂P =
        if n - k = finXor n k then σ_u ^ 2 else 0 := by
    intro n k
    by_cases h : n - k = finXor n k
    · simp only [h, ↓reduceIte]
      have hsq : (fun ω ↦ u ω (finXor n k) * u ω (finXor n k)) =
          (fun ω ↦ u ω (finXor n k) ^ 2) := funext fun ω ↦ (sq (u ω (finXor n k))).symm
      rw [hsq, hu_var]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
      exact integral_mul_eq_zero_of_iIndepFun hu_indep hu_memLp hu_mean h
  simp_rw [hterm]
  have hpair : ∑ n : Fin (2 ^ m), ∑ k : Fin (2 ^ m),
      (if n - k = finXor n k then σ_u ^ 2 else 0) =
      (totalMatchingPairs m : ℝ) * σ_u ^ 2 := by
    rw [← Fintype.sum_prod_type', totalMatchingPairs_def, Finset.sum_ite, Finset.sum_const,
      Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  rw [hpair, totalMatchingPairs_eq hm]
  push_cast
  ring

private lemma measurable_entry_mul_entry {m : ℕ}
    (M : (Fin (2 ^ m) → ℝ) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ)
    (hM : ∀ n k, Measurable fun u : Fin (2 ^ m) → ℝ ↦ M u n k)
    (n k l : Fin (2 ^ m)) :
    Measurable fun u : Fin (2 ^ m) → ℝ ↦ M u n k * M u n l :=
  (hM n k).mul (hM n l)

private lemma expected_random_matrix_mulVec_normSq {m : ℕ}
    (M : (Fin (2 ^ m) → ℝ) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ)
    (hM_meas : ∀ n k, Measurable fun u : Fin (2 ^ m) → ℝ ↦ M u n k)
    (u v : Ω → Fin (2 ^ m) → ℝ) (σ_v : ℝ)
    (huv : ProbabilityTheory.IndepFun u v P)
    (hu_aemeas : AEMeasurable u P)
    (hv_aemeas : AEMeasurable v P)
    (hu_entry_memLp : ∀ n k, MemLp (fun ω ↦ M (u ω) n k) 2 P)
    (hv_memLp : ∀ k, MemLp (fun ω ↦ v ω k) 2 P)
    (hv_var : ∀ k, ∫ ω, v ω k ^ 2 ∂P = σ_v ^ 2)
    (hv_uncorr : ∀ k l, k ≠ l → ∫ ω, v ω k * v ω l ∂P = 0) :
    ∫ ω, vecNormSq ((M (u ω)).mulVec (v ω)) ∂P =
      (∫ ω, frobeniusNormSq (M (u ω)) ∂P) * σ_v ^ 2 := by
  have hint_u : ∀ n k l, Integrable (fun ω ↦ M (u ω) n k * M (u ω) n l) P :=
    fun n k l ↦ (hu_entry_memLp n k).integrable_mul (hu_entry_memLp n l)
  have hint_v : ∀ k l, Integrable (fun ω ↦ v ω k * v ω l) P :=
    fun k l ↦ (hv_memLp k).integrable_mul (hv_memLp l)
  have hind_term : ∀ n k l,
      ProbabilityTheory.IndepFun (fun ω ↦ M (u ω) n k * M (u ω) n l)
        (fun ω ↦ v ω k * v ω l) P := by
    intro n k l
    exact huv.comp (measurable_entry_mul_entry M hM_meas n k l)
      ((measurable_pi_apply k).mul (measurable_pi_apply l))
  have hint_term : ∀ n k l,
      Integrable (fun ω ↦ (M (u ω) n k * M (u ω) n l) * (v ω k * v ω l)) P :=
    fun n k l ↦ (hind_term n k l).integrable_mul (hint_u n k l) (hint_v k l)
  have hexpand : ∀ ω, vecNormSq ((M (u ω)).mulVec (v ω)) =
      ∑ n : Fin (2 ^ m), ∑ k : Fin (2 ^ m), ∑ l : Fin (2 ^ m),
        (M (u ω) n k * M (u ω) n l) * (v ω k * v ω l) := by
    intro ω
    simp only [vecNormSq_def, Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  simp_rw [hexpand]
  rw [integral_finset_sum' _ _ fun n _ ↦
    integrable_finset_sum' _ _ fun k _ ↦ integrable_finset_sum' _ _ fun l _ ↦ hint_term n k l]
  simp_rw [integral_finset_sum' _ _ fun k _ ↦
    integrable_finset_sum' _ _ fun l _ ↦ hint_term _ k l]
  simp_rw [integral_finset_sum' _ _ fun l _ ↦ hint_term _ _ l]
  have hfactor : ∀ n k l,
      ∫ ω, (M (u ω) n k * M (u ω) n l) * (v ω k * v ω l) ∂P =
        (∫ ω, M (u ω) n k * M (u ω) n l ∂P) * (∫ ω, v ω k * v ω l ∂P) := by
    intro n k l
    have h1 := ((measurable_entry_mul_entry M hM_meas n k l).comp_aemeasurable hu_aemeas)
      |>.aestronglyMeasurable
    have h2 := (((measurable_pi_apply k).mul (measurable_pi_apply l)).comp_aemeasurable hv_aemeas)
      |>.aestronglyMeasurable
    exact (hind_term n k l).integral_fun_mul_eq_mul_integral h1 h2
  simp_rw [hfactor]
  have hsum_v : ∀ n k : Fin (2 ^ m),
      ∑ l : Fin (2 ^ m), (∫ ω, M (u ω) n k * M (u ω) n l ∂P) * (∫ ω, v ω k * v ω l ∂P) =
        (∫ ω, M (u ω) n k ^ 2 ∂P) * σ_v ^ 2 := by
    intro n k
    rw [Finset.sum_eq_single k]
    · have hsqv : (fun ω ↦ v ω k * v ω k) = (fun ω ↦ v ω k ^ 2) := funext fun ω ↦ (sq (v ω k)).symm
      have hsqu : (fun ω ↦ M (u ω) n k * M (u ω) n k) = (fun ω ↦ M (u ω) n k ^ 2) :=
        funext fun ω ↦ (sq (M (u ω) n k)).symm
      rw [hsqv, hsqu, hv_var k]
    · intro l _ hlk
      rw [hv_uncorr k l hlk.symm, mul_zero]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  simp_rw [hsum_v, ← Finset.sum_mul]
  congr 1
  simp_rw [frobeniusNormSq_def]
  have hint_sq : ∀ n k, Integrable (fun ω ↦ M (u ω) n k ^ 2) P := by
    intro n k
    have hfun : (fun ω ↦ M (u ω) n k ^ 2) = fun ω ↦ M (u ω) n k * M (u ω) n k :=
      funext fun ω ↦ sq (M (u ω) n k)
    rw [hfun]
    exact hint_u n k k
  rw [integral_finset_sum' _ _ fun n _ ↦ integrable_finset_sum' _ _ fun k _ ↦ hint_sq n k]
  simp_rw [integral_finset_sum' _ _ fun k _ ↦ hint_sq _ k]

/-- Expected squared circular-dyadic substitution error for mutually independent i.i.d.
centered filter $u$ and input $v$ ($m \ge 1$):
$\mathbb{E}[\|\mathbf{e}\|_2^2] = 2 \sigma_u^2 \sigma_v^2 \bigl((2^m)^2 - 4 \cdot 3^{m-1}\bigr)$. -/
theorem thm_expected_error_sq {m : ℕ} (hm : 1 ≤ m)
    (u v : Ω → Fin (2 ^ m) → ℝ) (σ_u σ_v : ℝ)
    (huv : ProbabilityTheory.IndepFun u v P)
    (hu_indep : ProbabilityTheory.iIndepFun (fun k ω ↦ u ω k) P)
    (hu_memLp : ∀ k, MemLp (fun ω ↦ u ω k) 2 P)
    (hu_mean : ∀ k, ∫ ω, u ω k ∂P = 0)
    (hu_var : ∀ k, ∫ ω, u ω k ^ 2 ∂P = σ_u ^ 2)
    (hv_indep : ProbabilityTheory.iIndepFun (fun k ω ↦ v ω k) P)
    (hv_memLp : ∀ k, MemLp (fun ω ↦ v ω k) 2 P)
    (hv_mean : ∀ k, ∫ ω, v ω k ∂P = 0)
    (hv_var : ∀ k, ∫ ω, v ω k ^ 2 ∂P = σ_v ^ 2) :
    ∫ ω, vecNormSq (errorSignal (u ω) (v ω)) ∂P =
      2 * σ_u ^ 2 * σ_v ^ 2 * (((2 ^ m : ℝ)) ^ 2 - 4 * (3 : ℝ) ^ (m - 1)) := by
  have hu_aemeas : AEMeasurable u P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hu_memLp k).aestronglyMeasurable.aemeasurable
  have hv_aemeas : AEMeasurable v P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hv_memLp k).aestronglyMeasurable.aemeasurable
  have herr_meas : ∀ n k, Measurable fun x : Fin (2 ^ m) → ℝ ↦ errorMatrix x n k := by
    intro n k
    simp_rw [errorMatrix_apply]
    exact (measurable_pi_apply (n - k)).sub (measurable_pi_apply (finXor n k))
  have herr_memLp : ∀ n k, MemLp (fun ω ↦ errorMatrix (u ω) n k) 2 P := by
    intro n k
    simp_rw [errorMatrix_apply]
    exact (hu_memLp (n - k)).sub (hu_memLp (finXor n k))
  simp_rw [← errorMatrix_mulVec]
  rw [expected_random_matrix_mulVec_normSq errorMatrix herr_meas u v σ_v huv hu_aemeas hv_aemeas
    herr_memLp hv_memLp hv_var
    (fun _ _ hkl ↦ integral_mul_eq_zero_of_iIndepFun hv_indep hv_memLp hv_mean hkl)]
  have hint_norm : Integrable (fun ω ↦ vecNormSq (u ω)) P := by
    simp_rw [vecNormSq_def]
    refine integrable_finset_sum' _ _ fun k _ ↦ ?_
    have hfun : (fun ω ↦ u ω k ^ 2) = fun ω ↦ u ω k * u ω k := funext fun ω ↦ sq (u ω k)
    rw [hfun]
    exact (hu_memLp k).integrable_mul (hu_memLp k)
  have hint_align : Integrable (fun ω ↦ alignmentScalar (u ω)) P := by
    simp_rw [alignmentScalar_def]
    exact integrable_finset_sum' _ _ fun n _ ↦ integrable_finset_sum' _ _ fun k _ ↦
      (hu_memLp (n - k)).integrable_mul (hu_memLp (finXor n k))
  have hfrob : ∫ ω, frobeniusNormSq (errorMatrix (u ω)) ∂P =
      2 * (2 ^ m : ℝ) * ((2 ^ m : ℝ) * σ_u ^ 2) - 2 * (4 * (3 : ℝ) ^ (m - 1) * σ_u ^ 2) := by
    simp_rw [frobeniusNormSq_errorMatrix]
    rw [integral_sub (hint_norm.const_mul _) (hint_align.const_mul _),
      integral_const_mul, integral_const_mul,
      expected_vecNormSq u σ_u hu_memLp hu_var,
      expected_alignmentScalar hm u σ_u hu_indep hu_memLp hu_mean hu_var]
  rw [hfrob]
  ring

/-- Expected squared output energy of circular convolution for mutually independent i.i.d.
centered filter $u$ and input $v$:
$\mathbb{E}[\|y_{\mathrm{C}}\|_2^2] = (2^m)^2 \sigma_u^2 \sigma_v^2$. -/
theorem expected_circConv_normSq {m : ℕ}
    (u v : Ω → Fin (2 ^ m) → ℝ) (σ_u σ_v : ℝ)
    (huv : ProbabilityTheory.IndepFun u v P)
    (hu_memLp : ∀ k, MemLp (fun ω ↦ u ω k) 2 P)
    (hu_var : ∀ k, ∫ ω, u ω k ^ 2 ∂P = σ_u ^ 2)
    (hv_indep : ProbabilityTheory.iIndepFun (fun k ω ↦ v ω k) P)
    (hv_memLp : ∀ k, MemLp (fun ω ↦ v ω k) 2 P)
    (hv_mean : ∀ k, ∫ ω, v ω k ∂P = 0)
    (hv_var : ∀ k, ∫ ω, v ω k ^ 2 ∂P = σ_v ^ 2) :
    ∫ ω, vecNormSq (circConv (u ω) (v ω)) ∂P =
      ((2 ^ m : ℝ)) ^ 2 * σ_u ^ 2 * σ_v ^ 2 := by
  have hu_aemeas : AEMeasurable u P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hu_memLp k).aestronglyMeasurable.aemeasurable
  have hv_aemeas : AEMeasurable v P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hv_memLp k).aestronglyMeasurable.aemeasurable
  have hcirc_meas : ∀ n k, Measurable fun x : Fin (2 ^ m) → ℝ ↦ circMatrix x n k := by
    intro n k
    simp_rw [circMatrix_apply]
    exact measurable_pi_apply (n - k)
  have hcirc_memLp : ∀ n k, MemLp (fun ω ↦ circMatrix (u ω) n k) 2 P := by
    intro n k
    simp_rw [circMatrix_apply]
    exact hu_memLp (n - k)
  simp_rw [← circMatrix_mulVec]
  rw [expected_random_matrix_mulVec_normSq circMatrix hcirc_meas u v σ_v huv hu_aemeas hv_aemeas
    hcirc_memLp hv_memLp hv_var
    (fun _ _ hkl ↦ integral_mul_eq_zero_of_iIndepFun hv_indep hv_memLp hv_mean hkl)]
  simp_rw [frobeniusNormSq_circMatrix]
  rw [integral_const_mul, expected_vecNormSq u σ_u hu_memLp hu_var]
  ring

/-- Error-to-output energy ratio for mutually independent i.i.d. centered signals ($m \ge 1$):
$\mathbb{E}[\|\mathbf{e}\|_2^2] / \mathbb{E}[\|y_{\mathrm{C}}\|_2^2] = 2(1 - (3/4)^{m-1})$. -/
theorem cor_error_output_energy_ratio {m : ℕ} (hm : 1 ≤ m)
    (u v : Ω → Fin (2 ^ m) → ℝ) (σ_u σ_v : ℝ)
    (hσ_u : σ_u ≠ 0) (hσ_v : σ_v ≠ 0)
    (huv : ProbabilityTheory.IndepFun u v P)
    (hu_indep : ProbabilityTheory.iIndepFun (fun k ω ↦ u ω k) P)
    (hu_memLp : ∀ k, MemLp (fun ω ↦ u ω k) 2 P)
    (hu_mean : ∀ k, ∫ ω, u ω k ∂P = 0)
    (hu_var : ∀ k, ∫ ω, u ω k ^ 2 ∂P = σ_u ^ 2)
    (hv_indep : ProbabilityTheory.iIndepFun (fun k ω ↦ v ω k) P)
    (hv_memLp : ∀ k, MemLp (fun ω ↦ v ω k) 2 P)
    (hv_mean : ∀ k, ∫ ω, v ω k ∂P = 0)
    (hv_var : ∀ k, ∫ ω, v ω k ^ 2 ∂P = σ_v ^ 2) :
    (∫ ω, vecNormSq (errorSignal (u ω) (v ω)) ∂P) /
        (∫ ω, vecNormSq (circConv (u ω) (v ω)) ∂P) =
      2 * (1 - ((3 : ℝ) / 4) ^ (m - 1)) := by
  rw [thm_expected_error_sq hm u v σ_u σ_v huv hu_indep hu_memLp hu_mean hu_var
      hv_indep hv_memLp hv_mean hv_var,
    expected_circConv_normSq u v σ_u σ_v huv hu_memLp hu_var hv_indep hv_memLp hv_mean hv_var]
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [pow_succ' (2 : ℝ) d]
  have h4 : (4 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
  have hsu : σ_u ^ 2 ≠ 0 := pow_ne_zero 2 hσ_u
  have hsv : σ_v ^ 2 ≠ 0 := pow_ne_zero 2 hσ_v
  have hpow4 : ((2 : ℝ) * (2 : ℝ) ^ d) ^ 2 = 4 * (4 : ℝ) ^ d := by
    calc
      ((2 : ℝ) * (2 : ℝ) ^ d) ^ 2 = 4 * ((2 : ℝ) ^ d * (2 : ℝ) ^ d) := by ring
      _ = 4 * ((2 : ℝ) * 2) ^ d := by rw [← mul_pow]
      _ = 4 * (4 : ℝ) ^ d := by norm_num
  rw [hpow4, div_pow]
  field_simp

/-- Asymptotic limit of the error-to-output energy ratio:
$\lim_{m \to \infty} 2(1 - (3/4)^{m-1}) = 2$. -/
theorem tendsto_error_output_energy_ratio :
    Filter.Tendsto (fun m : ℕ ↦ 2 * (1 - ((3 : ℝ) / 4) ^ (m - 1))) Filter.atTop (nhds 2) := by
  have hpow : Filter.Tendsto (fun m : ℕ ↦ ((3 : ℝ) / 4) ^ (m - 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Filter.tendsto_sub_atTop_nat 1)
  have hlim : Filter.Tendsto (fun m : ℕ ↦ 2 * (1 - ((3 : ℝ) / 4) ^ (m - 1)))
      Filter.atTop (nhds (2 * (1 - 0))) :=
    (tendsto_const_nhds.sub hpow).const_mul 2
  simpa using hlim

end ExpectedError

/-! ### Transition Matrix, Alignment Quadratic Form, and Eigenspace Characterization -/

section QuadraticFormAndEigenspace

/-- Transition-count matrix $T[a,b] = |\{n \in \{0,\ldots,2^m-1\} : \rho_n(a) = b\}|$. -/
def transitionCountMatrix (m : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
  Matrix.of fun a b ↦ ((Finset.univ.filter fun n : Fin (2 ^ m) ↦ rho n a = b).card : ℝ)

/-- Definitional unfolding of `transitionCountMatrix`. -/
theorem transitionCountMatrix_def (m : ℕ) :
    transitionCountMatrix m =
      Matrix.of fun a b ↦ ((Finset.univ.filter fun n : Fin (2 ^ m) ↦ rho n a = b).card : ℝ) := rfl

/-- Entrywise evaluation of `transitionCountMatrix`. -/
@[simp, grind =]
theorem transitionCountMatrix_apply (m : ℕ) (a b : Fin (2 ^ m)) :
    transitionCountMatrix m a b =
      ((Finset.univ.filter fun n : Fin (2 ^ m) ↦ rho n a = b).card : ℝ) := rfl

/-- Symmetrized transition matrix $T_{\mathrm{sym}} = \tfrac{1}{2}(T + T^\top)$. -/
noncomputable def transitionSymMatrix (m : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
  ((1 : ℝ) / 2) • (transitionCountMatrix m + (transitionCountMatrix m)ᵀ)

/-- Definitional unfolding of `transitionSymMatrix`. -/
theorem transitionSymMatrix_def (m : ℕ) :
    transitionSymMatrix m =
      ((1 : ℝ) / 2) • (transitionCountMatrix m + (transitionCountMatrix m)ᵀ) := rfl

/-- Entrywise evaluation of `transitionSymMatrix`. -/
@[simp, grind =]
theorem transitionSymMatrix_apply (m : ℕ) (a b : Fin (2 ^ m)) :
    transitionSymMatrix m a b =
      ((1 : ℝ) / 2) * (transitionCountMatrix m a b + transitionCountMatrix m b a) := rfl

/-- Symmetry of `transitionSymMatrix`: $T_{\mathrm{sym}}^\top = T_{\mathrm{sym}}$. -/
@[simp]
theorem transitionSymMatrix_transpose (m : ℕ) :
    (transitionSymMatrix m)ᵀ = transitionSymMatrix m := by
  ext a b
  simp [transitionSymMatrix_apply, add_comm]

/-- Quadratic-form identity $Q(u) = u^\top T u$. -/
theorem alignmentScalar_eq_quadratic {m : ℕ} (u : Fin (2 ^ m) → ℝ) :
    alignmentScalar u = dotProduct u ((transitionCountMatrix m).mulVec u) := by
  have hsub : alignmentScalar u = ∑ n : Fin (2 ^ m), ∑ a : Fin (2 ^ m), u a * u (rho n a) := by
    rw [alignmentScalar_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    refine Fintype.sum_equiv (Equiv.subLeft n)
      (fun k ↦ u (n - k) * u (finXor n k)) (fun a ↦ u a * u (rho n a)) fun k ↦ ?_
    simp [rho_apply]
  rw [hsub]
  have hfiber : ∀ n a : Fin (2 ^ m),
      u a * u (rho n a) = ∑ b : Fin (2 ^ m), (if rho n a = b then u a * u b else 0) := by
    intro n a
    rw [Finset.sum_eq_single (rho n a)]
    · simp
    · intro b _ hb
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hb
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  simp_rw [hfiber]
  rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec, transitionCountMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  ring

/-- Symmetric quadratic-form identity $Q(u) = u^\top T_{\mathrm{sym}} u$. -/
theorem alignmentScalar_eq_quadratic_sym {m : ℕ} (u : Fin (2 ^ m) → ℝ) :
    alignmentScalar u = dotProduct u ((transitionSymMatrix m).mulVec u) := by
  have htrans : dotProduct u ((transitionCountMatrix m)ᵀ.mulVec u) = alignmentScalar u := by
    rw [alignmentScalar_eq_quadratic]
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    have hcomm : ∑ x : Fin (2 ^ m), ∑ y : Fin (2 ^ m),
        u x * (transitionCountMatrix m y x * u y) =
        ∑ y : Fin (2 ^ m), ∑ x : Fin (2 ^ m),
        u x * (transitionCountMatrix m y x * u y) := Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hsym : dotProduct u ((transitionSymMatrix m).mulVec u) =
      ((1 : ℝ) / 2) * (dotProduct u ((transitionCountMatrix m).mulVec u) +
        dotProduct u ((transitionCountMatrix m)ᵀ.mulVec u)) := by
    rw [transitionSymMatrix_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
      dotProduct_add, smul_eq_mul]
  rw [hsym, ← alignmentScalar_eq_quadratic, htrans]
  ring

/-- Every row of $T$ sums to $2^m$: $\sum_b T[a,b] = 2^m$. -/
theorem transitionCountMatrix_row_sum {m : ℕ} (a : Fin (2 ^ m)) :
    ∑ b : Fin (2 ^ m), transitionCountMatrix m a b = (2 ^ m : ℝ) := by
  simp only [transitionCountMatrix_apply]
  rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (f := fun n : Fin (2 ^ m) ↦ rho n a)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

/-- Every column of $T$ sums to $2^m$: $\sum_a T[a,b] = 2^m$. -/
theorem transitionCountMatrix_col_sum {m : ℕ} (b : Fin (2 ^ m)) :
    ∑ a : Fin (2 ^ m), transitionCountMatrix m a b = (2 ^ m : ℝ) := by
  simp only [transitionCountMatrix_apply]
  rw [← Nat.cast_sum]
  have hfib : ∑ a : Fin (2 ^ m), (Finset.univ.filter fun n : Fin (2 ^ m) ↦ rho n a = b).card =
      ∑ n : Fin (2 ^ m), ∑ a : Fin (2 ^ m), (if rho n a = b then 1 else 0) := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hinner : ∀ n : Fin (2 ^ m),
      ∑ a : Fin (2 ^ m), (if rho n a = b then 1 else 0) = 1 := by
    intro n
    rw [Finset.sum_eq_single ((rho n).symm b)]
    · simp
    · intro a _ ha
      have hne : rho n a ≠ b := fun h ↦ ha (((rho n).symm_apply_eq).mpr h.symm).symm
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hfib]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat]

/-- The all-ones vector is a $2^m$-eigenvector of $T_{\mathrm{sym}}$:
$T_{\mathrm{sym}} \mathbf{1} = 2^m \mathbf{1}$. -/
theorem transitionSymMatrix_mulVec_ones (m : ℕ) :
    (transitionSymMatrix m).mulVec (fun _ ↦ 1) = (2 ^ m : ℝ) • (fun _ ↦ 1) := by
  ext a
  simp only [Matrix.mulVec, dotProduct, transitionSymMatrix_apply, mul_one, Pi.smul_apply,
    smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [transitionCountMatrix_row_sum a, transitionCountMatrix_col_sum a]
  ring

/-- Diagonal entries of $T$ equal the alignment scalar of standard basis vectors:
$T[a,a] = Q(\mathbf{b}_a)$. -/
theorem transitionCountMatrix_diag {m : ℕ} (a : Fin (2 ^ m)) :
    transitionCountMatrix m a a = alignmentScalar (Pi.single a 1) := by
  classical
  rw [alignmentScalar_eq_quadratic]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma popCount_two_mul_add_bit (x b : ℕ) (hb : b < 2) :
    popCount (2 * x + b) = popCount x + b := by
  interval_cases b
  · simp only [add_zero]
    by_cases hx : x = 0
    · subst hx; rfl
    · simp [popCount_def, Nat.bit0_bits x hx]
  · simp [popCount_def]

private lemma submask_super_count (k : ℕ) :
    ∀ a : ℕ, a < 2 ^ k →
      popCount a ≤ k ∧
        ((Finset.range (2 ^ k)).filter (fun n' ↦ isSubmask a n')).card =
          2 ^ (k - popCount a) := by
  induction k with
  | zero =>
    intro a ha
    have ha0 : a = 0 := by omega
    subst ha0
    have hpop0 : popCount 0 = 0 := by simp [popCount_def]
    refine ⟨by omega, ?_⟩
    have hfilt : (Finset.range (2 ^ 0)).filter (fun n' ↦ isSubmask 0 n') = {0} := by
      ext n'
      simp only [Finset.mem_filter, Finset.mem_range, Nat.pow_zero, Nat.lt_one_iff,
        Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl r
      simp
    rw [hfilt, Finset.card_singleton, hpop0]
    simp
  | succ k ih =>
    intro a ha
    have ha_div_lt : a / 2 < 2 ^ k := by rw [pow_succ'] at ha; omega
    have ha_mod_lt : a % 2 < 2 := Nat.mod_lt a Nat.zero_lt_two
    obtain ⟨hpop_ih, hcard_ih⟩ := ih (a / 2) ha_div_lt
    have ha_decomp : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
    have ha_pop : popCount a = popCount (a / 2) + a % 2 := by
      conv_lhs => rw [ha_decomp]
      exact popCount_two_mul_add_bit (a / 2) (a % 2) ha_mod_lt
    refine ⟨by omega, ?_⟩
    let S0 := (Finset.range (2 ^ k)).filter (fun q ↦ isSubmask (a / 2) q)
    let f0 : ℕ → ℕ := fun q ↦ 2 * q
    let f1 : ℕ → ℕ := fun q ↦ 2 * q + 1
    have hf0_inj : Set.InjOn f0 (S0 : Set ℕ) := fun x _ y _ h ↦ by dsimp [f0] at h; omega
    have hf1_inj : Set.InjOn f1 (S0 : Set ℕ) := fun x _ y _ h ↦ by dsimp [f1] at h; omega
    have hdisj : Disjoint (S0.image f0) (S0.image f1) := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      rcases Finset.mem_image.mp hx0 with ⟨q0, _, rfl⟩
      rcases Finset.mem_image.mp hx1 with ⟨q1, _, h⟩
      dsimp [f0, f1] at h
      omega
    have hsub_even : ∀ q : ℕ, isSubmask a (2 * q) ↔ a % 2 = 0 ∧ isSubmask (a / 2) q := by
      intro q
      simp only [isSubmask_def]
      constructor
      · intro h
        have h0 : a % 2 = 0 := by
          by_contra hne
          have htb : a.testBit 0 = true := by simp [Nat.testBit_zero]; omega
          have htb0 := h 0 htb
          simp [Nat.testBit_zero] at htb0
        refine ⟨h0, fun r hr ↦ ?_⟩
        have htb : a.testBit (r + 1) = true := by
          rw [Nat.testBit_succ]; exact hr
        have htbq := h (r + 1) htb
        rw [Nat.testBit_succ] at htbq
        have hdivq : (2 * q) / 2 = q := by omega
        rwa [hdivq] at htbq
      · rintro ⟨ha0, hq⟩ r hr
        cases r with
        | zero =>
          simp [Nat.testBit_zero] at hr
          omega
        | succ r =>
          rw [Nat.testBit_succ] at hr ⊢
          have hdivq : (2 * q) / 2 = q := by omega
          rw [hdivq]
          exact hq r hr
    have hsub_odd : ∀ q : ℕ, isSubmask a (2 * q + 1) ↔ isSubmask (a / 2) q := by
      intro q
      simp only [isSubmask_def]
      constructor
      · intro h r hr
        have htb : a.testBit (r + 1) = true := by
          rw [Nat.testBit_succ]; exact hr
        have htbq := h (r + 1) htb
        rw [Nat.testBit_succ] at htbq
        have hdivq : (2 * q + 1) / 2 = q := by omega
        rwa [hdivq] at htbq
      · intro hq r hr
        cases r with
        | zero =>
          simp [Nat.testBit_zero]
        | succ r =>
          rw [Nat.testBit_succ] at hr ⊢
          have hdivq : (2 * q + 1) / 2 = q := by omega
          rw [hdivq]
          exact hq r hr
    by_cases ha0 : a % 2 = 0
    · have hunion : (Finset.range (2 ^ (k + 1))).filter (fun n' ↦ isSubmask a n') =
          S0.image f0 ∪ S0.image f1 := by
        ext n'
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union,
          Finset.mem_image, S0, f0, f1]
        constructor
        · rintro ⟨hn_lt, hsub⟩
          by_cases hnpar : n' % 2 = 0
          · left
            have hn_eq : n' = 2 * (n' / 2) := by omega
            rw [hn_eq, hsub_even] at hsub
            refine ⟨n' / 2, ⟨?_, hsub.2⟩, hn_eq.symm⟩
            rw [pow_succ'] at hn_lt; omega
          · right
            have hn_eq : n' = 2 * (n' / 2) + 1 := by omega
            rw [hn_eq, hsub_odd] at hsub
            refine ⟨n' / 2, ⟨?_, hsub⟩, hn_eq.symm⟩
            rw [pow_succ'] at hn_lt; omega
        · rintro (⟨q, ⟨hq_lt, hsub⟩, rfl⟩ | ⟨q, ⟨hq_lt, hsub⟩, rfl⟩)
          · refine ⟨by rw [pow_succ']; omega, (hsub_even q).mpr ⟨ha0, hsub⟩⟩
          · refine ⟨by rw [pow_succ']; omega, (hsub_odd q).mpr hsub⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injOn hf0_inj, Finset.card_image_of_injOn hf1_inj,
        hcard_ih, ha_pop, ha0, add_zero]
      have hexp : k + 1 - popCount (a / 2) = (k - popCount (a / 2)) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    · have ha1 : a % 2 = 1 := by omega
      have hunion : (Finset.range (2 ^ (k + 1))).filter (fun n' ↦ isSubmask a n') =
          S0.image f1 := by
        ext n'
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, S0, f1]
        constructor
        · rintro ⟨hn_lt, hsub⟩
          have hnpar : n' % 2 = 1 := by
            by_contra hn0
            have hn_eq : n' = 2 * (n' / 2) := by omega
            rw [hn_eq, hsub_even] at hsub
            omega
          have hn_eq : n' = 2 * (n' / 2) + 1 := by omega
          rw [hn_eq, hsub_odd] at hsub
          refine ⟨n' / 2, ⟨?_, hsub⟩, hn_eq.symm⟩
          rw [pow_succ'] at hn_lt; omega
        · rintro ⟨q, ⟨hq_lt, hsub⟩, rfl⟩
          refine ⟨by rw [pow_succ']; omega, (hsub_odd q).mpr hsub⟩
      rw [hunion, Finset.card_image_of_injOn hf1_inj, hcard_ih, ha_pop, ha1]
      have hexp : k + 1 - (popCount (a / 2) + 1) = k - popCount (a / 2) := by omega
      rw [hexp]

/-- Exact closed form for diagonal entries of $T$ ($m \ge 1$):
$T[a,a] = 2^{m - \mathrm{popcount}(a \bmod 2^{m-1})}$. -/
theorem transitionCountMatrix_diag_eq_two_pow {m : ℕ} (hm : 1 ≤ m) (a : Fin (2 ^ m)) :
    transitionCountMatrix m a a = (2 : ℝ) ^ (m - popCount (a.val % 2 ^ (m - 1))) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [transitionCountMatrix_apply]
  simp only [Nat.add_sub_cancel]
  let lowSet := (Finset.range (2 ^ k)).filter (fun n' ↦ isSubmask (a.val % 2 ^ k) n')
  let highSet : Finset ℕ := {0, 1}
  have hbij : (Finset.univ.filter fun n : Fin (2 ^ (k + 1)) ↦ rho n a = a).card =
      (lowSet ×ˢ highSet).card := by
    refine Finset.card_bij (fun n _ ↦ (n.val % 2 ^ k, n.val / 2 ^ k)) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
      have hmem : a ∈ matchingSet n := (mem_matchingSet_iff_rho_fixed n a).mpr hn
      rw [mem_matchingSet_iff_submask hm] at hmem
      simp only [Nat.add_sub_cancel] at hmem
      simp only [Finset.mem_product, lowSet, highSet, Finset.mem_filter,
        Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      have hlt1 : n.val % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
      have hlt2 : n.val / 2 ^ k < 2 := by
        have hn2 : n.val < 2 ^ k * 2 := calc
          n.val < 2 ^ (k + 1) := n.isLt
          _ = 2 ^ k * 2 := pow_succ 2 k
        exact Nat.div_lt_of_lt_mul hn2
      have hmem2 : n.val / 2 ^ k = 0 ∨ n.val / 2 ^ k = 1 := by
        have hlt2' := hlt2
        generalize n.val / 2 ^ k = q at hlt2' ⊢
        interval_cases q <;> simp
      exact ⟨⟨hlt1, hmem⟩, hmem2⟩
    · intro n₁ _ n₂ _ heq
      ext
      have hmod : n₁.val % 2 ^ k = n₂.val % 2 ^ k := congrArg Prod.fst heq
      have hdiv : n₁.val / 2 ^ k = n₂.val / 2 ^ k := congrArg Prod.snd heq
      have hd1 := Nat.div_add_mod' n₁.val (2 ^ k)
      have hd2 := Nat.div_add_mod' n₂.val (2 ^ k)
      rw [← hd1, ← hd2, hmod, hdiv]
    · rintro ⟨n', cn⟩ hp
      simp only [Finset.mem_product, lowSet, highSet, Finset.mem_filter,
        Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with ⟨⟨hn'_lt, hsub⟩, hcn⟩
      have hlt : 2 ^ k * cn + n' < 2 ^ (k + 1) := by
        rw [pow_succ']
        rcases hcn with rfl | rfl <;> omega
      let n : Fin (2 ^ (k + 1)) := ⟨2 ^ k * cn + n', hlt⟩
      have hmod : n.val % 2 ^ k = n' := by
        dsimp [n]
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hn'_lt]
      have hdiv : n.val / 2 ^ k = cn := by
        dsimp [n]
        rw [Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hn'_lt, add_zero]
      refine ⟨n, ?_, Prod.ext hmod hdiv⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply (mem_matchingSet_iff_rho_fixed n a).mp
      rw [mem_matchingSet_iff_submask hm]
      simp only [Nat.add_sub_cancel, hmod]
      exact hsub
  have hhigh : highSet.card = 2 := by decide
  obtain ⟨hpop_le, hsub_card⟩ := submask_super_count k (a.val % 2 ^ k)
    (Nat.mod_lt _ (Nat.two_pow_pos k))
  rw [hbij, Finset.card_product, hsub_card, hhigh]
  have hexp : k + 1 - popCount (a.val % 2 ^ k) = (k - popCount (a.val % 2 ^ k)) + 1 := by omega
  have hp : (2 : ℝ) ^ ((k - popCount (a.val % 2 ^ k)) + 1) =
      (2 : ℝ) ^ (k - popCount (a.val % 2 ^ k)) * 2 := pow_succ (2 : ℝ) _
  rw [Nat.cast_mul, Nat.cast_pow, hexp, hp]
  push_cast
  ring

/-- Lower alignment bound: $-2^m \|u\|_2^2 \le Q(u)$. -/
theorem neg_two_pow_mul_vecNormSq_le_alignmentScalar {m : ℕ} (u : Fin (2 ^ m) → ℝ) :
    -(2 ^ m : ℝ) * vecNormSq u ≤ alignmentScalar u := by
  have hnonneg := frobeniusNormSq_nonneg (circMatrix u + dyadicMatrix u)
  rw [frobeniusNormSq_circMatrix_add_dyadicMatrix] at hnonneg
  linarith

/-- Upper alignment bound: $Q(u) \le 2^m \|u\|_2^2$. -/
theorem alignmentScalar_le_two_pow_mul_vecNormSq {m : ℕ} (u : Fin (2 ^ m) → ℝ) :
    alignmentScalar u ≤ (2 ^ m : ℝ) * vecNormSq u := by
  have hnonneg := frobeniusNormSq_nonneg (errorMatrix u)
  rw [frobeniusNormSq_errorMatrix] at hnonneg
  linarith

/-- Upper alignment equality holds if and only if the error operator vanishes:
$Q(u) = 2^m \|u\|_2^2 \iff \mathbf{C}^u - \mathbf{H}^u = 0$. -/
theorem alignmentScalar_eq_upper_iff_errorMatrix_eq_zero {m : ℕ} (u : Fin (2 ^ m) → ℝ) :
    alignmentScalar u = (2 ^ m : ℝ) * vecNormSq u ↔ errorMatrix u = 0 := by
  rw [← frobeniusNormSq_eq_zero_iff, frobeniusNormSq_errorMatrix]
  constructor <;> intro h <;> linarith

/-- Upper alignment equality holds if and only if $u$ lies in the universal zero-error subspace:
$Q(u) = 2^m \|u\|_2^2 \iff u \in \mathrm{span}\{\mathbf{b}_0, \mathbf{f}_0, \ldots,
\mathbf{f}_{m-1}\}$. -/
theorem alignmentScalar_eq_upper_iff {m : ℕ} (u : Fin (2 ^ m) → ℝ) :
    alignmentScalar u = (2 ^ m : ℝ) * vecNormSq u ↔ u ∈ zeroErrorSubspace m :=
  (alignmentScalar_eq_upper_iff_errorMatrix_eq_zero u).trans
    (errorMatrix_eq_zero_iff_mem_zeroErrorSubspace u)

/-- Top eigenspace characterization of $T_{\mathrm{sym}}$ via vanishing error operator:
$T_{\mathrm{sym}} u = 2^m u \iff \mathbf{C}^u - \mathbf{H}^u = 0$. -/
theorem transitionSymMatrix_mulVec_eq_iff_errorMatrix_eq_zero {m : ℕ} (u : Fin (2 ^ m) → ℝ) :
    (transitionSymMatrix m).mulVec u = (2 ^ m : ℝ) • u ↔ errorMatrix u = 0 := by
  constructor
  · intro heig
    rw [← alignmentScalar_eq_upper_iff_errorMatrix_eq_zero, alignmentScalar_eq_quadratic_sym,
      heig, dotProduct_smul, smul_eq_mul, vecNormSq_eq_dotProduct]
  · intro herr
    have horbit : ∀ n a : Fin (2 ^ m), u (rho n a) = u a := by
      intro n a
      have h := congrFun (congrFun herr n) (n - a)
      simp only [errorMatrix_apply, Matrix.zero_apply, sub_eq_zero, sub_sub_self] at h
      rw [rho_apply, h]
    ext a
    simp only [Matrix.mulVec, dotProduct, transitionSymMatrix_apply, Pi.smul_apply, smul_eq_mul]
    have hrow : ∑ b : Fin (2 ^ m), transitionCountMatrix m a b * u b =
        (2 ^ m : ℝ) * u a := by
      have hfib : ∀ n : Fin (2 ^ m),
          u (rho n a) = ∑ b : Fin (2 ^ m), (if rho n a = b then u b else 0) := by
        intro n
        rw [Finset.sum_eq_single (rho n a)]
        · simp
        · intro b _ hb
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hb
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      have hsum : ∑ b : Fin (2 ^ m), transitionCountMatrix m a b * u b =
          ∑ n : Fin (2 ^ m), u (rho n a) := by
        simp_rw [hfib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [transitionCountMatrix_apply, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hsum]
      simp_rw [horbit _ a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
    have hcol : ∑ b : Fin (2 ^ m), transitionCountMatrix m b a * u b =
        (2 ^ m : ℝ) * u a := by
      have hfib : ∀ n : Fin (2 ^ m),
          u ((rho n).symm a) = ∑ b : Fin (2 ^ m), (if rho n b = a then u b else 0) := by
        intro n
        rw [Finset.sum_eq_single ((rho n).symm a)]
        · simp
        · intro b _ hb
          have hne : rho n b ≠ a := fun h ↦ hb (((rho n).symm_apply_eq).mpr h.symm).symm
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      have hsum : ∑ b : Fin (2 ^ m), transitionCountMatrix m b a * u b =
          ∑ n : Fin (2 ^ m), u ((rho n).symm a) := by
        simp_rw [hfib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [transitionCountMatrix_apply, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
        ring
      have horbit_symm : ∀ n : Fin (2 ^ m), u ((rho n).symm a) = u a := by
        intro n
        have h := horbit n ((rho n).symm a)
        simpa using h.symm
      rw [hsum]
      simp_rw [horbit_symm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
    have hsplit : ∑ x : Fin (2 ^ m),
        1 / 2 * (transitionCountMatrix m a x + transitionCountMatrix m x a) * u x =
        1 / 2 * ((∑ x : Fin (2 ^ m), transitionCountMatrix m a x * u x) +
          (∑ x : Fin (2 ^ m), transitionCountMatrix m x a * u x)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hsplit, hrow, hcol]
    ring

/-- Top eigenspace characterization of $T_{\mathrm{sym}}$:
$T_{\mathrm{sym}} u = 2^m u \iff u \in \mathrm{span}\{\mathbf{b}_0, \mathbf{f}_0, \ldots,
\mathbf{f}_{m-1}\}$. -/
theorem transitionSymMatrix_mulVec_eq_iff {m : ℕ} (u : Fin (2 ^ m) → ℝ) :
    (transitionSymMatrix m).mulVec u = (2 ^ m : ℝ) • u ↔ u ∈ zeroErrorSubspace m :=
  (transitionSymMatrix_mulVec_eq_iff_errorMatrix_eq_zero u).trans
    (errorMatrix_eq_zero_iff_mem_zeroErrorSubspace u)

/-- Range and top eigenspace characterization of the alignment scalar:
$-2^m \|u\|_2^2 \le Q(u) \le 2^m \|u\|_2^2$, with equality at the upper bound if and only if
$u \in \mathrm{span}\{\mathbf{b}_0, \mathbf{f}_0, \ldots, \mathbf{f}_{m-1}\}$, equivalently
$T_{\mathrm{sym}} u = 2^m u$. -/
theorem thm_alignment_range_and_eigenspace {m : ℕ} (u : Fin (2 ^ m) → ℝ) :
    (-(2 ^ m : ℝ) * vecNormSq u ≤ alignmentScalar u ∧
      alignmentScalar u ≤ (2 ^ m : ℝ) * vecNormSq u) ∧
    (alignmentScalar u = (2 ^ m : ℝ) * vecNormSq u ↔ u ∈ zeroErrorSubspace m) ∧
    ((transitionSymMatrix m).mulVec u = (2 ^ m : ℝ) • u ↔ u ∈ zeroErrorSubspace m) :=
  ⟨⟨neg_two_pow_mul_vecNormSq_le_alignmentScalar u, alignmentScalar_le_two_pow_mul_vecNormSq u⟩,
    alignmentScalar_eq_upper_iff u, transitionSymMatrix_mulVec_eq_iff u⟩

end QuadraticFormAndEigenspace

end Papers.arxiv_2607_15293
