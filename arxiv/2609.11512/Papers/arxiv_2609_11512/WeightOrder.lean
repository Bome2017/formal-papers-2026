module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hidefumi Ohsugi, "Quadratic Gröbner bases
   for cut ideals of cycles and ring graphs", arXiv:2609.11512,
   https://arxiv.org/abs/2609.11512. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_11512.EvenSorting
public import TauCeti.RingTheory.MvPolynomial.MonomialOrder

/-!
# Weight order for parity-adjusted sorting

This module formalizes the auxiliary quadratic path weight $\Omega$, the explicit pairwise
subset weight $H$, their equivalence on fibers of the cycle cut map, and the resulting
weight-refined monomial order in which every parity-adjusted sorting binomial has its
unsorted quadratic monomial as leading term.

## Main declarations

* `Papers.arxiv_2609_11512.triNum`, `Papers.arxiv_2609_11512.weightModulus`,
  `Papers.arxiv_2609_11512.posWeight`, `Papers.arxiv_2609_11512.pairCoeff`,
  `Papers.arxiv_2609_11512.subsetWeightH`: the explicit pairwise weight function $H$ on
  `EvenSubset n`.
* `Papers.arxiv_2609_11512.pathSqSum`, `Papers.arxiv_2609_11512.pathSum`,
  `Papers.arxiv_2609_11512.auxWeightOmega`: the auxiliary prefix-path weight $\Omega$.
* `Papers.arxiv_2609_11512.evenSort_unique_minimizer_omega`: in every quadratic fiber, the
  even-sorted pair uniquely minimizes $\Omega(U) + \Omega(V)$.
* `Papers.arxiv_2609_11512.omega_diff_eq_two_mul_H_diff`,
  `Papers.arxiv_2609_11512.evenSort_unique_minimizer_H`: $\Omega$ and $2H$ agree up to a
  fiber-invariant linear functional, so even sorting uniquely minimizes $H(U) + H(V)$ in every
  quadratic fiber.
* `Papers.arxiv_2609_11512.cycleMonomialOrder`, `Papers.arxiv_2609_11512.sortingBinomial`,
  `Papers.arxiv_2609_11512.degree_sortingBinomial`,
  `Papers.arxiv_2609_11512.leadingTerm_sortingBinomial`: the weight-refined monomial order
  and leading term of every non-even-sorted quadratic sorting binomial.

## Source correspondence

* `arXiv:2609.11512v1`, Section 1 (`eq:cij`, `eq:H`) and Section 3 (`lem:quadraticminimum`,
  `prop:Hcomparison`, `def:order`, `eq:gAB`, `eq:LM`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_11512

open Finset Finsupp MvPolynomial
open scoped MonomialOrder

/-! ### Weight constants and the pairwise subset weight `H` -/

/-- The $n$-th triangular number $N = n(n + 1) / 2$. -/
def triNum (n : ℕ) : ℕ :=
  n * (n + 1) / 2

theorem triNum_def (n : ℕ) : triNum n = n * (n + 1) / 2 :=
  rfl

theorem two_mul_triNum (n : ℕ) : 2 * triNum n = n * (n + 1) := by
  rw [triNum_def]
  have heven : Even (n * (n + 1)) := Nat.even_mul_succ_self n
  obtain ⟨k, hk⟩ := heven
  omega

theorem sum_Icc_eq_triNum (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, k = triNum n := by
  induction n with
  | zero => simp [triNum_def]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
      simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    have h1 := two_mul_triNum m
    have h2 := two_mul_triNum (m + 1)
    have hmul : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    omega

theorem le_triNum (n : ℕ) : n ≤ triNum n := by
  have h := two_mul_triNum n
  nlinarith

/-- The modulus $M = 2 N^2 + 1$ used to separate quadratic and linear prefix-path terms. -/
def weightModulus (n : ℕ) : ℕ :=
  2 * (triNum n) ^ 2 + 1

theorem weightModulus_def (n : ℕ) : weightModulus n = 2 * (triNum n) ^ 2 + 1 :=
  rfl

theorem weightModulus_pos (n : ℕ) : 0 < weightModulus n := by
  rw [weightModulus_def]
  omega

/-- The position weight $w_i = n - i$ of `i : Fin n` (the $1$-indexed weight $n - i_1 + 1$). -/
def posWeight (n : ℕ) (i : Fin n) : ℕ :=
  n - (i : ℕ)

theorem posWeight_def (n : ℕ) (i : Fin n) : posWeight n i = n - (i : ℕ) :=
  rfl

theorem posWeight_pos {n : ℕ} (i : Fin n) : 0 < posWeight n i := by
  rw [posWeight_def]
  have := i.isLt
  omega

theorem posWeight_le {n : ℕ} (i : Fin n) : posWeight n i ≤ n := by
  rw [posWeight_def]
  omega

theorem posWeight_lt_weightModulus {n : ℕ} (i : Fin n) : posWeight n i < weightModulus n := by
  have h1 : posWeight n i ≤ triNum n := le_trans (posWeight_le i) (le_triNum n)
  rw [weightModulus_def]
  nlinarith

private theorem sum_Icc_lt_eq_posWeight {n : ℕ} (i : Fin n) :
    (∑ k ∈ Finset.Icc 1 n, if (i : ℕ) < k then 1 else 0) = posWeight n i := by
  rw [← Finset.card_filter, posWeight_def]
  have hfilt : (Finset.Icc 1 n).filter (fun k ↦ (i : ℕ) < k) = Finset.Icc ((i : ℕ) + 1) n := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt, Nat.card_Icc]
  omega

/-- The pairwise coefficient $c_{ij} = w_j (M - w_i)$ for `i, j : Fin n`. -/
def pairCoeff (n : ℕ) (i j : Fin n) : ℕ :=
  posWeight n j * (weightModulus n - posWeight n i)

theorem pairCoeff_def (n : ℕ) (i j : Fin n) :
    pairCoeff n i j = posWeight n j * (weightModulus n - posWeight n i) :=
  rfl

theorem pairCoeff_pos {n : ℕ} (i j : Fin n) : 0 < pairCoeff n i j := by
  rw [pairCoeff_def]
  have h1 := posWeight_pos j
  have h2 := posWeight_lt_weightModulus i
  exact Nat.mul_pos h1 (by omega)

/-- The subset weight $H(A) = \sum_{i < j \in A} c_{ij}$ on `EvenSubset n`. -/
def subsetWeightH (n : ℕ) (A : EvenSubset n) : ℕ :=
  ∑ i ∈ A.1, ∑ j ∈ A.1, if i < j then pairCoeff n i j else 0

theorem subsetWeightH_def (n : ℕ) (A : EvenSubset n) :
    subsetWeightH n A = ∑ i ∈ A.1, ∑ j ∈ A.1, if i < j then pairCoeff n i j else 0 :=
  rfl

@[simp]
theorem subsetWeightH_empty (n : ℕ) : subsetWeightH n ⟨∅, Even.zero⟩ = 0 := by
  simp [subsetWeightH_def]

/-! ### Auxiliary prefix-path weight `Omega` and quadratic minimization -/

/-- The sum of squares $P(U) = \sum_{k=1}^n F_k(U)^2$ along the prefix-count path. -/
def pathSqSum {n : ℕ} (U : Finset (Fin n)) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, (prefixCount U k) ^ 2

theorem pathSqSum_def {n : ℕ} (U : Finset (Fin n)) :
    pathSqSum U = ∑ k ∈ Finset.Icc 1 n, (prefixCount U k) ^ 2 :=
  rfl

/-- The linear sum $L(U) = \sum_{k=1}^n F_k(U)$ along the prefix-count path. -/
def pathSum {n : ℕ} (U : Finset (Fin n)) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, prefixCount U k

theorem pathSum_def {n : ℕ} (U : Finset (Fin n)) :
    pathSum U = ∑ k ∈ Finset.Icc 1 n, prefixCount U k :=
  rfl

/-- The auxiliary weight $\Omega(U) = M \cdot P(U) - L(U)^2 \in \mathbb{Z}$. -/
def auxWeightOmega (n : ℕ) (U : EvenSubset n) : ℤ :=
  (weightModulus n : ℤ) * (pathSqSum U.1 : ℤ) - (pathSum U.1 : ℤ) ^ 2

theorem auxWeightOmega_def (n : ℕ) (U : EvenSubset n) :
    auxWeightOmega n U = (weightModulus n : ℤ) * (pathSqSum U.1 : ℤ) - (pathSum U.1 : ℤ) ^ 2 :=
  rfl

private def pathDiff {n : ℕ} (U V : Finset (Fin n)) (k : ℕ) : ℤ :=
  (prefixCount U k : ℤ) - (prefixCount V k : ℤ)

private def quadDiffSum {n : ℕ} (U V : Finset (Fin n)) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, (pathDiff U V k) ^ 2

private def linDiffSum {n : ℕ} (U V : Finset (Fin n)) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, pathDiff U V k

private theorem sq_le_sq_of_nonneg_le_abs {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ |b|) :
    a ^ 2 ≤ b ^ 2 := by
  have h1 : a ^ 2 ≤ |b| ^ 2 := by nlinarith
  have h2 : |b| ^ 2 = b ^ 2 := by
    rcases le_total 0 b with hb | hb <;> simp [abs_of_nonneg, abs_of_nonpos, hb]
  linarith

private theorem abs_eq_of_sq_eq_of_nonneg {a b : ℤ} (ha : 0 ≤ a) (hsq : b ^ 2 = a ^ 2) :
    |b| = a := by
  have habs2 : |b| ^ 2 = a ^ 2 := by
    rcases le_total 0 b with hb | hb <;> simp [abs_of_nonneg, abs_of_nonpos, hb, hsq]
  have hcases : |b| = a ∨ |b| = -a := sq_eq_sq_iff_eq_or_eq_neg.mp habs2
  have hb0 : 0 ≤ |b| := abs_nonneg b
  omega

private theorem prefixCount_eq_sum_univ {n : ℕ} (Z : Finset (Fin n)) (k : ℕ) :
    prefixCount Z k = ∑ i : Fin n, if (i : ℕ) < k then (if i ∈ Z then 1 else 0) else 0 := by
  rw [prefixCount_def, Finset.card_filter,
    ← Finset.sum_subset (Finset.subset_univ Z) (fun _ _ h ↦ by simp [h])]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hik : (i : ℕ) < k <;> by_cases hiZ : i ∈ Z <;> simp_all

private theorem prefixCount_add_prefixCount_of_charVec_eq {n : ℕ} {U V A B : Finset (Fin n)}
    (h : charVec U + charVec V = charVec A + charVec B) (k : ℕ) :
    prefixCount U k + prefixCount V k = prefixCount A k + prefixCount B k := by
  have hsum (X Y : Finset (Fin n)) :
      prefixCount X k + prefixCount Y k =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k),
          (charVec X i + charVec Y i) := by
    rw [prefixCount_eq_sum_univ X k, prefixCount_eq_sum_univ Y k, ← Finset.sum_add_distrib,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [charVec_apply]
    by_cases hik : (i : ℕ) < k <;> by_cases hiX : i ∈ X <;> by_cases hiY : i ∈ Y <;>
      simp [hik, hiX, hiY]
  rw [hsum U V, hsum A B]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact DFunLike.congr_fun h i

private theorem two_mul_auxWeightOmega_add {n : ℕ} {A B U V : EvenSubset n}
    (h : charVec U.1 + charVec V.1 = charVec A.1 + charVec B.1) :
    2 * (auxWeightOmega n U + auxWeightOmega n V) =
      ((weightModulus n : ℤ) *
          (∑ k ∈ Finset.Icc 1 n, ((prefixCount A.1 k : ℤ) + (prefixCount B.1 k : ℤ)) ^ 2) -
        (∑ k ∈ Finset.Icc 1 n, ((prefixCount A.1 k : ℤ) + (prefixCount B.1 k : ℤ))) ^ 2) +
      (weightModulus n : ℤ) * quadDiffSum U.1 V.1 - (linDiffSum U.1 V.1) ^ 2 := by
  have hS (k : ℕ) :
      (prefixCount U.1 k : ℤ) + (prefixCount V.1 k : ℤ) =
        (prefixCount A.1 k : ℤ) + (prefixCount B.1 k : ℤ) := by
    exact_mod_cast prefixCount_add_prefixCount_of_charVec_eq h k
  have hP : 2 * ((pathSqSum U.1 : ℤ) + (pathSqSum V.1 : ℤ)) =
      (∑ k ∈ Finset.Icc 1 n, ((prefixCount A.1 k : ℤ) + (prefixCount B.1 k : ℤ)) ^ 2) +
        quadDiffSum U.1 V.1 := by
    simp only [pathSqSum_def, quadDiffSum, pathDiff, Nat.cast_sum, Nat.cast_pow,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hS k]
    ring
  have hLsum : (pathSum U.1 : ℤ) + (pathSum V.1 : ℤ) =
      ∑ k ∈ Finset.Icc 1 n, ((prefixCount A.1 k : ℤ) + (prefixCount B.1 k : ℤ)) := by
    simp only [pathSum_def, Nat.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hS k
  have hLdiff : (pathSum U.1 : ℤ) - (pathSum V.1 : ℤ) = linDiffSum U.1 V.1 := by
    simp only [pathSum_def, linDiffSum, pathDiff, Nat.cast_sum, ← Finset.sum_sub_distrib]
  have hL : 2 * ((pathSum U.1 : ℤ) ^ 2 + (pathSum V.1 : ℤ) ^ 2) =
      (∑ k ∈ Finset.Icc 1 n, ((prefixCount A.1 k : ℤ) + (prefixCount B.1 k : ℤ))) ^ 2 +
        (linDiffSum U.1 V.1) ^ 2 := by
    rw [← hLsum, ← hLdiff]
    ring
  simp only [auxWeightOmega_def]
  have hstep : 2 * ((weightModulus n : ℤ) * (pathSqSum U.1 : ℤ) - (pathSum U.1 : ℤ) ^ 2 +
      ((weightModulus n : ℤ) * (pathSqSum V.1 : ℤ) - (pathSum V.1 : ℤ) ^ 2)) =
      (weightModulus n : ℤ) * (2 * ((pathSqSum U.1 : ℤ) + (pathSqSum V.1 : ℤ))) -
      2 * ((pathSum U.1 : ℤ) ^ 2 + (pathSum V.1 : ℤ) ^ 2) := by ring
  rw [hstep, hP, hL]
  ring

private theorem abs_linDiffSum_le_triNum {n : ℕ} (U V : Finset (Fin n)) :
    |linDiffSum U V| ≤ (triNum n : ℤ) := by
  have h1 : |linDiffSum U V| ≤ ∑ k ∈ Finset.Icc 1 n, |pathDiff U V k| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ k ∈ Finset.Icc 1 n, |pathDiff U V k| ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℤ) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hU : (0 : ℤ) ≤ prefixCount U k ∧ (prefixCount U k : ℤ) ≤ k :=
      ⟨Nat.cast_nonneg _, Int.ofNat_le.mpr (prefixCount_le_self U k)⟩
    have hV : (0 : ℤ) ≤ prefixCount V k ∧ (prefixCount V k : ℤ) ≤ k :=
      ⟨Nat.cast_nonneg _, Int.ofNat_le.mpr (prefixCount_le_self V k)⟩
    dsimp only [pathDiff]
    rw [abs_le]
    constructor <;> linarith
  have h3 : (∑ k ∈ Finset.Icc 1 n, (k : ℤ)) = (triNum n : ℤ) := by
    rw [← Nat.cast_sum, sum_Icc_eq_triNum]
  linarith

private theorem abs_sq_eq (x : ℤ) : |x| ^ 2 = x ^ 2 := by
  rcases le_total 0 x with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h]

private theorem sq_linDiffSum_le_triNum_sq {n : ℕ} (U V : Finset (Fin n)) :
    (linDiffSum U V) ^ 2 ≤ (triNum n : ℤ) ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ (triNum n : ℤ) := Nat.cast_nonneg (triNum n)
  have habs : |linDiffSum U V| ≤ |(triNum n : ℤ)| := by
    rw [abs_of_nonneg hnonneg]
    exact abs_linDiffSum_le_triNum U V
  have hsq := sq_le_sq_of_nonneg_le_abs (abs_nonneg _) habs
  rwa [abs_sq_eq] at hsq

private theorem prefixCount_add_prefixCount_inter_symmDiff {n : ℕ}
    (U V : Finset (Fin n)) (k : ℕ) :
    prefixCount U k + prefixCount V k =
      2 * prefixCount (U ∩ V) k + prefixCount (symmDiff U V) k := by
  have h1 : prefixCount U k + prefixCount V k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k),
        (charVec U + charVec V) i := by
    rw [prefixCount_eq_sum_univ U k, prefixCount_eq_sum_univ V k, ← Finset.sum_add_distrib,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finsupp.add_apply, charVec_apply]
    by_cases hik : (i : ℕ) < k <;> by_cases hiU : i ∈ U <;> by_cases hiV : i ∈ V <;>
      simp [hik, hiU, hiV]
  have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k),
      (charVec U + charVec V) i) =
      2 * prefixCount (U ∩ V) k + prefixCount (symmDiff U V) k := by
    have hchar : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k),
        (charVec U + charVec V) i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k),
          ((2 • charVec (U ∩ V) + charVec (symmDiff U V)) i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact DFunLike.congr_fun (charVec_add_charVec U V) i
    rw [hchar, prefixCount_eq_sum_univ (U ∩ V) k, prefixCount_eq_sum_univ (symmDiff U V) k,
      Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, charVec_apply]
    by_cases hik : (i : ℕ) < k <;> by_cases hiU : i ∈ U <;> by_cases hiV : i ∈ V <;>
      simp [hik, hiU, hiV]
  exact h1.trans h2

private theorem pathDiff_parity {n : ℕ} (U V : Finset (Fin n)) (k : ℕ) :
    (pathDiff U V k + (prefixCount (symmDiff U V) k : ℤ)) % 2 = 0 := by
  have hsumZ : (prefixCount U k : ℤ) + (prefixCount V k : ℤ) =
      2 * (prefixCount (U ∩ V) k : ℤ) + (prefixCount (symmDiff U V) k : ℤ) := by
    exact_mod_cast prefixCount_add_prefixCount_inter_symmDiff U V k
  dsimp only [pathDiff]
  omega

private theorem eq_of_forall_Icc_pathDiff_eq {n : ℕ} {U V U' V' : EvenSubset n}
    (hchar : charVec U.1 + charVec V.1 = charVec U'.1 + charVec V'.1)
    (hdiff : ∀ k ∈ Finset.Icc 1 n, pathDiff U.1 V.1 k = pathDiff U'.1 V'.1 k) :
    U = U' ∧ V = V' := by
  have hpre : ∀ k ≤ n, prefixCount U.1 k = prefixCount U'.1 k := by
    intro k hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hkmem : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hk⟩
      have h1 : (prefixCount U.1 k : ℤ) + (prefixCount V.1 k : ℤ) =
          (prefixCount U'.1 k : ℤ) + (prefixCount V'.1 k : ℤ) := by
        exact_mod_cast prefixCount_add_prefixCount_of_charVec_eq hchar k
      have h2 := hdiff k hkmem
      dsimp only [pathDiff] at h2
      omega
  have hUeq : U.1 = U'.1 := by
    ext i
    have h1 := hpre i (le_of_lt i.isLt)
    have h2 := hpre ((i : ℕ) + 1) i.isLt
    rw [prefixCount_step, prefixCount_step, h1] at h2
    by_cases hiU : i ∈ U.1 <;> by_cases hiU' : i ∈ U'.1 <;> simp_all
  have hVeq : V.1 = V'.1 := by
    apply charVec_injective n
    have hUchar : charVec U.1 = charVec U'.1 := congrArg charVec hUeq
    ext i
    have hi := DFunLike.congr_fun hchar i
    have hiU := DFunLike.congr_fun hUchar i
    simp only [Finsupp.add_apply] at hi
    omega
  exact ⟨Subtype.ext hUeq, Subtype.ext hVeq⟩

private theorem pointwise_abs_pathDiff_ge {n : ℕ} {U V U' V' : EvenSubset n}
    (hchar : charVec U.1 + charVec V.1 = charVec U'.1 + charVec V'.1)
    (hdom : ∀ k ≤ n, prefixCount V'.1 k ≤ prefixCount U'.1 k)
    (hshape :
      (U'.1.card = V'.1.card ∧
        ∀ k ≤ n, prefixCount U'.1 k - prefixCount V'.1 k ∈ ({0, 1} : Set ℕ)) ∨
      (U'.1.card = V'.1.card + 2 ∧
        (∀ k ≤ n, prefixCount U'.1 k - prefixCount V'.1 k ∈ ({0, 1, 2} : Set ℕ)) ∧
        ∀ k l, k ≤ l → l ≤ n →
          prefixCount U'.1 k - prefixCount V'.1 k = 2 →
          prefixCount U'.1 l - prefixCount V'.1 l = 2)) :
    ∀ k ∈ Finset.Icc 1 n, pathDiff U'.1 V'.1 k ≤ |pathDiff U.1 V.1 k| := by
  have hD : symmDiff U.1 V.1 = symmDiff U'.1 V'.1 := by
    ext i
    have hi := DFunLike.congr_fun hchar i
    simp only [Finsupp.add_apply, charVec_apply, Finset.mem_symmDiff] at hi ⊢
    by_cases hU : i ∈ U.1 <;> by_cases hV : i ∈ V.1 <;>
      by_cases hU' : i ∈ U'.1 <;> by_cases hV' : i ∈ V'.1 <;> simp_all
  intro k hk
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  have hle' := hdom k hkn
  have hpar := pathDiff_parity U.1 V.1 k
  have hpar' := pathDiff_parity U'.1 V'.1 k
  rw [hD] at hpar
  rcases hshape with ⟨_, h01⟩ | ⟨hcard2, h012, hmono2⟩
  · have hmem := h01 k hkn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h0 | h1
    · have h0Z : pathDiff U'.1 V'.1 k = 0 := by
        dsimp only [pathDiff]
        omega
      rw [h0Z]
      exact abs_nonneg _
    · have h1Z : pathDiff U'.1 V'.1 k = 1 := by
        dsimp only [pathDiff]
        omega
      rw [h1Z]
      have hne0 : pathDiff U.1 V.1 k ≠ 0 := by
        intro hz
        omega
      exact Int.one_le_abs hne0
  · have hmem := h012 k hkn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h0 | h1 | h2
    · have h0Z : pathDiff U'.1 V'.1 k = 0 := by
        dsimp only [pathDiff]
        omega
      rw [h0Z]
      exact abs_nonneg _
    · have h1Z : pathDiff U'.1 V'.1 k = 1 := by
        dsimp only [pathDiff]
        omega
      rw [h1Z]
      have hne0 : pathDiff U.1 V.1 k ≠ 0 := by
        intro hz
        omega
      exact Int.one_le_abs hne0
    · have h2Z : pathDiff U'.1 V'.1 k = 2 := by
        dsimp only [pathDiff]
        omega
      rw [h2Z]
      have hDc : prefixCount (symmDiff U'.1 V'.1) k = (symmDiff U'.1 V'.1).card := by
        by_contra hlt
        have hlt' : prefixCount (symmDiff U'.1 V'.1) k < (symmDiff U'.1 V'.1).card :=
          lt_of_le_of_ne (Finset.card_filter_le _ _) hlt
        have hex : ∃ i ∈ symmDiff U'.1 V'.1, k ≤ (i : ℕ) := by
          by_contra hall
          push Not at hall
          have hsub : symmDiff U'.1 V'.1 ⊆
              (symmDiff U'.1 V'.1).filter (fun i : Fin n ↦ (i : ℕ) < k) := by
            intro i hi
            exact Finset.mem_filter.mpr ⟨hi, hall i hi⟩
          have := Finset.card_le_card hsub
          rw [← prefixCount_def] at this
          omega
        obtain ⟨i, hiD, hki⟩ := hex
        have hid2 := hmono2 k (i : ℕ) hki (le_of_lt i.isLt) h2
        have hisucc2 := hmono2 k ((i : ℕ) + 1) (by omega) i.isLt h2
        have hstepD := prefixCount_step (symmDiff U'.1 V'.1) i
        simp only [hiD, ↓reduceIte] at hstepD
        have hp1 := pathDiff_parity U'.1 V'.1 (i : ℕ)
        have hp2 := pathDiff_parity U'.1 V'.1 ((i : ℕ) + 1)
        dsimp only [pathDiff] at hp1 hp2
        omega
      have hUcard : (U.1.card : ℤ) + (V.1.card : ℤ) = (U'.1.card : ℤ) + (V'.1.card : ℤ) := by
        have h := prefixCount_add_prefixCount_of_charVec_eq hchar n
        rw [prefixCount_self, prefixCount_self, prefixCount_self, prefixCount_self] at h
        exact_mod_cast h
      obtain ⟨cU, hcU⟩ := U.2
      obtain ⟨cV, hcV⟩ := V.2
      obtain ⟨cV', hcV'⟩ := V'.2
      have hcUZ : (U.1.card : ℤ) = (cU : ℤ) + (cU : ℤ) := by exact_mod_cast hcU
      have hcVZ : (V.1.card : ℤ) = (cV : ℤ) + (cV : ℤ) := by exact_mod_cast hcV
      have hcV'Z : (V'.1.card : ℤ) = (cV' : ℤ) + (cV' : ℤ) := by exact_mod_cast hcV'
      have hcard_ne : (U.1.card : ℤ) ≠ (V.1.card : ℤ) := by omega
      have hdiff_n : pathDiff U.1 V.1 k = (U.1.card : ℤ) - (V.1.card : ℤ) := by
        have htail_mem : ∀ i : Fin n, k ≤ (i : ℕ) → (i ∈ U.1 ↔ i ∈ V.1) := by
          intro i hki
          have hnotD : i ∉ symmDiff U'.1 V'.1 := by
            intro hiD
            have hsub : insert i ((symmDiff U'.1 V'.1).filter (fun j : Fin n ↦ (j : ℕ) < k)) ⊆
                symmDiff U'.1 V'.1 := by
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hj'
              · exact hiD
              · exact (Finset.mem_filter.mp hj').1
            have hle := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_filter]; omega),
              ← prefixCount_def] at hle
            omega
          rw [← hD, Finset.mem_symmDiff] at hnotD
          by_cases hU : i ∈ U.1 <;> by_cases hV : i ∈ V.1 <;> simp_all
        have htail_eq :
            U.1.filter (fun i : Fin n ↦ ¬(i : ℕ) < k) =
            V.1.filter (fun i : Fin n ↦ ¬(i : ℕ) < k) := by
          ext i
          simp only [Finset.mem_filter, not_lt]
          exact and_congr_left (htail_mem i)
        have hpartU := Finset.card_filter_add_card_filter_not
          (s := U.1) (p := fun i : Fin n ↦ (i : ℕ) < k)
        have hpartV := Finset.card_filter_add_card_filter_not
          (s := V.1) (p := fun i : Fin n ↦ (i : ℕ) < k)
        rw [← prefixCount_def] at hpartU hpartV
        have htail_card :
            (U.1.filter (fun i : Fin n ↦ ¬(i : ℕ) < k)).card =
            (V.1.filter (fun i : Fin n ↦ ¬(i : ℕ) < k)).card :=
          congrArg Finset.card htail_eq
        dsimp only [pathDiff]
        omega
      rw [hdiff_n]
      let d : ℤ := (cU : ℤ) - (cV : ℤ)
      have hd0 : d ≠ 0 := by dsimp [d]; omega
      have habs_d : 1 ≤ |d| := Int.one_le_abs hd0
      have habs2 : |d + d| = 2 * |d| := by
        rcases le_total 0 d with hd_pos | hd_neg
        · simp [abs_of_nonneg, hd_pos]; ring
        · simp [abs_of_nonpos, hd_neg]; ring
      have hdiff_eq : (U.1.card : ℤ) - (V.1.card : ℤ) = d + d := by dsimp [d]; omega
      rw [hdiff_eq, habs2]
      omega

/-- In every quadratic fiber of the cycle cut map, the even-sorted pair uniquely minimizes
$\Omega(U) + \Omega(V)$. -/
theorem evenSort_unique_minimizer_omega {n : ℕ} {A B U V : EvenSubset n}
    (h : charVec U.1 + charVec V.1 = charVec A.1 + charVec B.1) :
    auxWeightOmega n (evenSortPair A B).1 + auxWeightOmega n (evenSortPair A B).2 ≤
      auxWeightOmega n U + auxWeightOmega n V ∧
    (auxWeightOmega n (evenSortPair A B).1 + auxWeightOmega n (evenSortPair A B).2 =
      auxWeightOmega n U + auxWeightOmega n V ↔ IsEvenSorted U V) := by
  obtain ⟨U', V', hsym2, hdom, hshape⟩ :=
    exists_prefixCount_ge_of_isEvenSorted (isEvenSorted_evenSortPair A B)
  have hpair : (U' = (evenSortPair A B).1 ∧ V' = (evenSortPair A B).2) ∨
      (U' = (evenSortPair A B).2 ∧ V' = (evenSortPair A B).1) :=
    Sym2.eq_iff.mp hsym2
  have homega' : auxWeightOmega n U' + auxWeightOmega n V' =
      auxWeightOmega n (evenSortPair A B).1 + auxWeightOmega n (evenSortPair A B).2 := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact add_comm _ _
  have hchar' : charVec U'.1 + charVec V'.1 = charVec A.1 + charVec B.1 := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact charVec_evenSortPair_add A B
    · rw [add_comm]
      exact charVec_evenSortPair_add A B
  have hcharUU' : charVec U.1 + charVec V.1 = charVec U'.1 + charVec V'.1 := h.trans hchar'.symm
  have hpt := pointwise_abs_pathDiff_ge hcharUU' hdom hshape
  have hQ_le : quadDiffSum U'.1 V'.1 ≤ quadDiffSum U.1 V.1 := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have h2 : (0 : ℤ) ≤ pathDiff U'.1 V'.1 k := by
      dsimp only [pathDiff]
      have := hdom k (Finset.mem_Icc.mp hk).2
      omega
    exact sq_le_sq_of_nonneg_le_abs h2 (hpt k hk)
  have h2_UV := two_mul_auxWeightOmega_add h
  have h2_U'V' := two_mul_auxWeightOmega_add hchar'
  have hM : (weightModulus n : ℤ) = 2 * (triNum n : ℤ) ^ 2 + 1 := by
    simp [weightModulus_def]
  rw [hM] at h2_UV h2_U'V'
  have hR_UV := sq_linDiffSum_le_triNum_sq U.1 V.1
  have hR_U'V' := sq_linDiffSum_le_triNum_sq U'.1 V'.1
  have hR'_nonneg : (0 : ℤ) ≤ (linDiffSum U'.1 V'.1) ^ 2 := sq_nonneg _
  have hR_nonneg : (0 : ℤ) ≤ (linDiffSum U.1 V.1) ^ 2 := sq_nonneg _
  have hN2 : (0 : ℤ) ≤ (triNum n : ℤ) ^ 2 := sq_nonneg _
  have hpt_of_Q_eq : quadDiffSum U.1 V.1 = quadDiffSum U'.1 V'.1 →
      ∀ k ∈ Finset.Icc 1 n, |pathDiff U.1 V.1 k| = pathDiff U'.1 V'.1 k := by
    intro hQ_eq k hk
    have h2 : (0 : ℤ) ≤ pathDiff U'.1 V'.1 k := by
      dsimp only [pathDiff]
      have := hdom k (Finset.mem_Icc.mp hk).2
      omega
    have hsq_eq : (pathDiff U.1 V.1 k) ^ 2 = (pathDiff U'.1 V'.1 k) ^ 2 := by
      by_contra hne
      have hle_k : (pathDiff U'.1 V'.1 k) ^ 2 ≤ (pathDiff U.1 V.1 k) ^ 2 :=
        sq_le_sq_of_nonneg_le_abs h2 (hpt k hk)
      have hlt_sum := Finset.sum_lt_sum
        (fun j hj ↦ show (pathDiff U'.1 V'.1 j) ^ 2 ≤ (pathDiff U.1 V.1 j) ^ 2 by
          have h2j : (0 : ℤ) ≤ pathDiff U'.1 V'.1 j := by
            dsimp only [pathDiff]
            have := hdom j (Finset.mem_Icc.mp hj).2
            omega
          exact sq_le_sq_of_nonneg_le_abs h2j (hpt j hj))
        ⟨k, hk, lt_of_le_of_ne hle_k (Ne.symm hne)⟩
      dsimp only [quadDiffSum] at hQ_eq
      linarith
    exact abs_eq_of_sq_eq_of_nonneg h2 hsq_eq
  have hle : auxWeightOmega n (evenSortPair A B).1 + auxWeightOmega n (evenSortPair A B).2 ≤
      auxWeightOmega n U + auxWeightOmega n V := by
    rw [← homega']
    rcases lt_or_eq_of_le hQ_le with hQ_lt | hQ_eq
    · have hQ_step : quadDiffSum U'.1 V'.1 + 1 ≤ quadDiffSum U.1 V.1 := by omega
      nlinarith
    · have hpt_eq := hpt_of_Q_eq hQ_eq.symm
      have habs_lin : |linDiffSum U.1 V.1| ≤ linDiffSum U'.1 V'.1 := by
        calc |linDiffSum U.1 V.1|
            ≤ ∑ k ∈ Finset.Icc 1 n, |pathDiff U.1 V.1 k| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k ∈ Finset.Icc 1 n, pathDiff U'.1 V'.1 k :=
              Finset.sum_congr rfl fun k hk ↦ hpt_eq k hk
          _ = linDiffSum U'.1 V'.1 := rfl
      have hlin_nonneg : (0 : ℤ) ≤ linDiffSum U'.1 V'.1 :=
        le_trans (abs_nonneg _) habs_lin
      have hR_le : (linDiffSum U.1 V.1) ^ 2 ≤ (linDiffSum U'.1 V'.1) ^ 2 := by
        have habs_le : |linDiffSum U.1 V.1| ≤ |linDiffSum U'.1 V'.1| := by
          rwa [abs_of_nonneg hlin_nonneg]
        have hsq := sq_le_sq_of_nonneg_le_abs (abs_nonneg _) habs_le
        rwa [abs_sq_eq] at hsq
      rw [hQ_eq] at h2_U'V'
      linarith
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    rw [← homega'] at heq
    have hQ_eq : quadDiffSum U.1 V.1 = quadDiffSum U'.1 V'.1 := by
      by_contra hne
      have hgt : quadDiffSum U'.1 V'.1 + 1 ≤ quadDiffSum U.1 V.1 := by omega
      nlinarith
    have hpt_eq := hpt_of_Q_eq hQ_eq
    have hR_eq : (linDiffSum U.1 V.1) ^ 2 = (linDiffSum U'.1 V'.1) ^ 2 := by
      nlinarith
    have hR_cases : linDiffSum U.1 V.1 = linDiffSum U'.1 V'.1 ∨
        linDiffSum U.1 V.1 = - linDiffSum U'.1 V'.1 := sq_eq_sq_iff_eq_or_eq_neg.mp hR_eq
    have hUV_cases : (U = U' ∧ V = V') ∨ (U = V' ∧ V = U') := by
      rcases hR_cases with hpos | hneg
      · left
        refine eq_of_forall_Icc_pathDiff_eq hcharUU' fun k hk ↦ ?_
        by_contra hne
        have hle_k : pathDiff U.1 V.1 k ≤ pathDiff U'.1 V'.1 k := by
          rw [← hpt_eq k hk]
          exact le_abs_self _
        have hlt_sum := Finset.sum_lt_sum
          (fun j hj ↦ show pathDiff U.1 V.1 j ≤ pathDiff U'.1 V'.1 j by
            rw [← hpt_eq j hj]
            exact le_abs_self _)
          ⟨k, hk, lt_of_le_of_ne hle_k hne⟩
        dsimp only [linDiffSum] at hpos
        linarith
      · right
        have hchar_swap : charVec U.1 + charVec V.1 = charVec V'.1 + charVec U'.1 := by
          rw [add_comm (charVec V'.1)]
          exact hcharUU'
        refine eq_of_forall_Icc_pathDiff_eq hchar_swap fun k hk ↦ ?_
        have hneg_k : pathDiff V'.1 U'.1 k = - pathDiff U'.1 V'.1 k := by
          simp only [pathDiff]
          ring
        rw [hneg_k]
        by_contra hne
        have hle_k : - pathDiff U'.1 V'.1 k ≤ pathDiff U.1 V.1 k := by
          rw [← hpt_eq k hk]
          exact neg_abs_le _
        have hlt_sum := Finset.sum_lt_sum
          (fun j hj ↦ show - pathDiff U'.1 V'.1 j ≤ pathDiff U.1 V.1 j by
            rw [← hpt_eq j hj]
            exact neg_abs_le _)
          ⟨k, hk, lt_of_le_of_ne hle_k (Ne.symm hne)⟩
        rw [Finset.sum_neg_distrib] at hlt_sum
        dsimp only [linDiffSum] at hneg
        linarith
    have hsym_UV : s(U, V) = s(U', V') :=
      Sym2.eq_iff.mpr hUV_cases
    rw [isEvenSorted_def, evenSort_def, evenSortPair_eq_of_charVec_add_eq h, ← hsym2, hsym_UV]
  · intro his
    have hsym_UV : s(U, V) = s((evenSortPair A B).1, (evenSortPair A B).2) := by
      rw [isEvenSorted_def, evenSort_def, evenSortPair_eq_of_charVec_add_eq h] at his
      exact his
    rcases Sym2.eq_iff.mp hsym_UV with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact add_comm _ _

/-! ### Comparison of `Omega` and `H` on fibers -/

private def linearPartLambda (n : ℕ) (U : EvenSubset n) : ℤ :=
  ∑ i ∈ U.1, (posWeight n i : ℤ) * ((weightModulus n : ℤ) - (posWeight n i : ℤ))

private theorem pathSum_eq_sum_posWeight {n : ℕ} (U : Finset (Fin n)) :
    pathSum U = ∑ i ∈ U, posWeight n i := by
  rw [pathSum_def]
  have hstep : ∀ k ∈ Finset.Icc 1 n,
      prefixCount U k = ∑ i ∈ U, if (i : ℕ) < k then 1 else 0 := by
    intro k _
    rw [prefixCount_def, Finset.card_filter]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ sum_Icc_lt_eq_posWeight i

private theorem pathSum_sq_decomp {n : ℕ} (U : Finset (Fin n)) :
    (pathSum U) ^ 2 = (∑ i ∈ U, (posWeight n i) ^ 2) +
      2 * ∑ i ∈ U, ∑ j ∈ U, if i < j then posWeight n i * posWeight n j else 0 := by
  rw [pathSum_eq_sum_posWeight, sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hsplit (i : Fin n) (hi : i ∈ U) :
      (∑ j ∈ U, posWeight n i * posWeight n j) =
        (posWeight n i) ^ 2 +
        (∑ j ∈ U, if i < j then posWeight n i * posWeight n j else 0) +
        (∑ j ∈ U, if j < i then posWeight n i * posWeight n j else 0) := by
    rw [← Finset.add_sum_erase _ _ hi, add_assoc]
    congr 1
    · ring
    · rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ hi]
      simp only [lt_irrefl, ↓reduceIte, add_zero, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, not_lt_of_gt hij]
      · exact absurd rfl hne
      · simp [hji, not_lt_of_gt hji]
  have hcomm : (∑ i ∈ U, ∑ j ∈ U, if j < i then posWeight n i * posWeight n j else 0) =
      ∑ i ∈ U, ∑ j ∈ U, if i < j then posWeight n i * posWeight n j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i < j <;> simp [h, Nat.mul_comm]
  have htotal : (∑ i ∈ U, ∑ j ∈ U, posWeight n i * posWeight n j) =
      (∑ i ∈ U, (posWeight n i) ^ 2) +
      (∑ i ∈ U, ∑ j ∈ U, if i < j then posWeight n i * posWeight n j else 0) +
      (∑ i ∈ U, ∑ j ∈ U, if j < i then posWeight n i * posWeight n j else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ hsplit i hi
  rw [htotal, hcomm, add_assoc, ← two_mul]
  simp_rw [Finset.mul_sum]

private theorem pathSqSum_decomp {n : ℕ} (U : Finset (Fin n)) :
    pathSqSum U = (∑ i ∈ U, posWeight n i) +
      2 * ∑ i ∈ U, ∑ j ∈ U, if i < j then posWeight n j else 0 := by
  rw [pathSqSum_def]
  have hterm (k : ℕ) : (prefixCount U k) ^ 2 =
      (∑ i ∈ U, if (i : ℕ) < k then 1 else 0) +
      2 * ∑ i ∈ U, ∑ j ∈ U, if i < j ∧ (i : ℕ) < k ∧ (j : ℕ) < k then 1 else 0 := by
    have hpc : prefixCount U k = ∑ i ∈ U, if (i : ℕ) < k then 1 else 0 := by
      rw [prefixCount_def, Finset.card_filter]
    rw [hpc, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hsplit (i : Fin n) (hi : i ∈ U) :
        (∑ j ∈ U, (if (i : ℕ) < k then 1 else 0) * (if (j : ℕ) < k then 1 else 0)) =
          (if (i : ℕ) < k then 1 else 0) +
          (∑ j ∈ U, if i < j ∧ (i : ℕ) < k ∧ (j : ℕ) < k then 1 else 0) +
          (∑ j ∈ U, if j < i ∧ (i : ℕ) < k ∧ (j : ℕ) < k then 1 else 0) := by
      rw [← Finset.add_sum_erase _ _ hi, add_assoc]
      congr 1
      · by_cases hik : (i : ℕ) < k <;> simp [hik]
      · rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ hi]
        simp only [lt_irrefl, false_and, ↓reduceIte, add_zero, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        rcases lt_trichotomy i j with hij | rfl | hji
        · by_cases hik : (i : ℕ) < k <;> by_cases hjk : (j : ℕ) < k <;>
            simp [hij, not_lt_of_gt hij, hik, hjk]
        · exact absurd rfl hne
        · by_cases hik : (i : ℕ) < k <;> by_cases hjk : (j : ℕ) < k <;>
            simp [hji, not_lt_of_gt hji, hik, hjk]
    have hcomm : (∑ i ∈ U, ∑ j ∈ U, if j < i ∧ (i : ℕ) < k ∧ (j : ℕ) < k then 1 else 0) =
        ∑ i ∈ U, ∑ j ∈ U, if i < j ∧ (i : ℕ) < k ∧ (j : ℕ) < k then 1 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : i < j <;> by_cases hik : (i : ℕ) < k <;> by_cases hjk : (j : ℕ) < k <;>
        simp [h, hik, hjk]
    have htotal :
        (∑ i ∈ U, ∑ j ∈ U, (if (i : ℕ) < k then 1 else 0) * (if (j : ℕ) < k then 1 else 0)) =
        (∑ i ∈ U, if (i : ℕ) < k then 1 else 0) +
        (∑ i ∈ U, ∑ j ∈ U, if i < j ∧ (i : ℕ) < k ∧ (j : ℕ) < k then 1 else 0) +
        (∑ i ∈ U, ∑ j ∈ U, if j < i ∧ (i : ℕ) < k ∧ (j : ℕ) < k then 1 else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ hsplit i hi
    rw [htotal, hcomm, add_assoc, ← two_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ sum_Icc_lt_eq_posWeight i
  · congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · have hij_val : (i : ℕ) < (j : ℕ) := hij
      have heq : (∑ k ∈ Finset.Icc 1 n, if i < j ∧ (i : ℕ) < k ∧ (j : ℕ) < k then 1 else 0) =
          ∑ k ∈ Finset.Icc 1 n, if (j : ℕ) < k then 1 else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hjk : (j : ℕ) < k
        · simp [hij, hjk, lt_trans hij_val hjk]
        · simp [hij, hjk]
      rw [heq]
      simp [hij, sum_Icc_lt_eq_posWeight j]
    · simp [hij]

private theorem auxWeightOmega_eq_linear_add_two_mul_H (n : ℕ) (U : EvenSubset n) :
    auxWeightOmega n U = linearPartLambda n U + 2 * (subsetWeightH n U : ℤ) := by
  have hP : (pathSqSum U.1 : ℤ) = (∑ i ∈ U.1, (posWeight n i : ℤ)) +
      2 * ∑ i ∈ U.1, ∑ j ∈ U.1, if i < j then (posWeight n j : ℤ) else 0 := by
    exact_mod_cast pathSqSum_decomp U.1
  have hL2 : ((pathSum U.1 : ℤ)) ^ 2 = (∑ i ∈ U.1, (posWeight n i : ℤ) ^ 2) +
      2 * ∑ i ∈ U.1, ∑ j ∈ U.1,
        if i < j then (posWeight n i : ℤ) * (posWeight n j : ℤ) else 0 := by
    exact_mod_cast pathSum_sq_decomp U.1
  have hlin : linearPartLambda n U =
      (weightModulus n : ℤ) * (∑ i ∈ U.1, (posWeight n i : ℤ)) -
        (∑ i ∈ U.1, (posWeight n i : ℤ) ^ 2) := by
    simp only [linearPartLambda, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hH : (subsetWeightH n U : ℤ) =
      ∑ i ∈ U.1, ∑ j ∈ U.1,
        if i < j then
          (posWeight n j : ℤ) * ((weightModulus n : ℤ) - (posWeight n i : ℤ))
        else 0 := by
    simp only [subsetWeightH_def, pairCoeff_def, Nat.cast_sum, Nat.cast_ite, Nat.cast_mul,
      Nat.cast_zero]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      have hlt : posWeight n i ≤ weightModulus n := le_of_lt (posWeight_lt_weightModulus i)
      rw [Nat.cast_sub hlt]
    · simp [hij]
  rw [auxWeightOmega_def, hP, hL2, hlin, hH]
  have hpair_diff :
      (weightModulus n : ℤ) *
          (∑ i ∈ U.1, ∑ j ∈ U.1, if i < j then (posWeight n j : ℤ) else 0) -
        (∑ i ∈ U.1, ∑ j ∈ U.1,
          if i < j then (posWeight n i : ℤ) * (posWeight n j : ℤ) else 0) =
      ∑ i ∈ U.1, ∑ j ∈ U.1,
        if i < j then
          (posWeight n j : ℤ) * ((weightModulus n : ℤ) - (posWeight n i : ℤ))
        else 0 := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i < j <;> simp [hij]; ring
  linarith

private theorem sum_linearPartLambda_eq_sum_rho {n : ℕ} (u : EvenSubset n →₀ ℕ) :
    u.sum (fun U c ↦ (c : ℤ) * linearPartLambda n U) =
      ∑ i : Fin n,
        (rho u i : ℤ) * ((posWeight n i : ℤ) * ((weightModulus n : ℤ) - (posWeight n i : ℤ))) := by
  simp only [linearPartLambda, Finsupp.sum, Finset.mul_sum]
  have hrewrite :
      (∑ U ∈ u.support, ∑ i ∈ U.1,
        (u U : ℤ) * ((posWeight n i : ℤ) * ((weightModulus n : ℤ) - (posWeight n i : ℤ)))) =
      ∑ U ∈ u.support, ∑ i : Fin n,
        (u U : ℤ) * (if i ∈ U.1 then 1 else 0) *
          ((posWeight n i : ℤ) * ((weightModulus n : ℤ) - (posWeight n i : ℤ))) := by
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ U.1)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [hi]
    · intro i _ hi
      simp [hi]
  rw [hrewrite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrho : (rho u i : ℤ) =
      ∑ U ∈ u.support, (u U : ℤ) * (if i ∈ U.1 then 1 else 0) := by
    rw [rho_apply]
    simp [Finsupp.sum]
  rw [hrho, Finset.sum_mul]

/-- On any two exponent vectors with the same incidence vector `rho u = rho v`, the difference
of total $\Omega$-weights equals twice the difference of total $H$-weights. -/
theorem omega_diff_eq_two_mul_H_diff {n : ℕ} {u v : EvenSubset n →₀ ℕ} (h : rho u = rho v) :
    u.sum (fun U c ↦ (c : ℤ) * auxWeightOmega n U) -
      v.sum (fun V c ↦ (c : ℤ) * auxWeightOmega n V) =
    2 * ((Finsupp.weight (subsetWeightH n) u : ℤ) -
      (Finsupp.weight (subsetWeightH n) v : ℤ)) := by
  have hsum (w : EvenSubset n →₀ ℕ) :
      w.sum (fun U c ↦ (c : ℤ) * auxWeightOmega n U) =
        w.sum (fun U c ↦ (c : ℤ) * linearPartLambda n U) +
          2 * (Finsupp.weight (subsetWeightH n) w : ℤ) := by
    simp only [Finsupp.sum, Finsupp.weight_apply, Nat.cast_sum, Nat.cast_mul, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [auxWeightOmega_eq_linear_add_two_mul_H]
    ring
  rw [hsum u, hsum v, sum_linearPartLambda_eq_sum_rho u, sum_linearPartLambda_eq_sum_rho v, h]
  ring

/-- On any fiber `rho u = rho v`, the auxiliary weight $\Omega$ and the pairwise weight $H$
induce the same strict comparisons. -/
theorem omega_lt_iff_subsetWeightH_lt {n : ℕ} {u v : EvenSubset n →₀ ℕ} (h : rho u = rho v) :
    u.sum (fun U c ↦ (c : ℤ) * auxWeightOmega n U) <
      v.sum (fun V c ↦ (c : ℤ) * auxWeightOmega n V) ↔
    Finsupp.weight (subsetWeightH n) u < Finsupp.weight (subsetWeightH n) v := by
  have hdiff := omega_diff_eq_two_mul_H_diff h
  omega

/-- In every quadratic fiber, the even-sorted pair strictly minimizes $H(U) + H(V)$ among all
non-even-sorted pairs. -/
theorem evenSort_unique_minimizer_H {n : ℕ} {A B : EvenSubset n} (h : ¬ IsEvenSorted A B) :
    subsetWeightH n (evenSortPair A B).1 + subsetWeightH n (evenSortPair A B).2 <
      subsetWeightH n A + subsetWeightH n B := by
  have homega := evenSort_unique_minimizer_omega
    (show charVec A.1 + charVec B.1 = charVec A.1 + charVec B.1 from rfl)
  have hlt_omega :
      auxWeightOmega n (evenSortPair A B).1 + auxWeightOmega n (evenSortPair A B).2 <
        auxWeightOmega n A + auxWeightOmega n B :=
    lt_of_le_of_ne homega.1 fun heq ↦ h (homega.2.mp heq)
  let u : EvenSubset n →₀ ℕ := Finsupp.single A 1 + Finsupp.single B 1
  let v : EvenSubset n →₀ ℕ :=
    Finsupp.single (evenSortPair A B).1 1 + Finsupp.single (evenSortPair A B).2 1
  have hrho : rho u = rho v := by
    simp only [u, v, rho_add, rho_single, one_smul]
    exact (charVec_evenSortPair_add A B).symm
  have hdiff := omega_diff_eq_two_mul_H_diff hrho
  have hu_omega : u.sum (fun U c ↦ (c : ℤ) * auxWeightOmega n U) =
      auxWeightOmega n A + auxWeightOmega n B := by
    by_cases hAB : A = B
    · subst hAB
      simp only [u, ← two_smul ℕ]
      rw [Finsupp.sum_smul_index' (by simp), Finsupp.sum_single_index (by simp)]
      norm_num
    · simp only [u]
      rw [Finsupp.sum_add_index (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by push_cast; ring),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      norm_num
  have hv_omega : v.sum (fun V c ↦ (c : ℤ) * auxWeightOmega n V) =
      auxWeightOmega n (evenSortPair A B).1 + auxWeightOmega n (evenSortPair A B).2 := by
    by_cases hAB : (evenSortPair A B).1 = (evenSortPair A B).2
    · simp only [v, hAB, ← two_smul ℕ]
      rw [Finsupp.sum_smul_index' (by simp), Finsupp.sum_single_index (by simp)]
      norm_num
    · simp only [v]
      rw [Finsupp.sum_add_index (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by push_cast; ring),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      norm_num
  have hu_H : Finsupp.weight (subsetWeightH n) u = subsetWeightH n A + subsetWeightH n B := by
    simp [u, Finsupp.weight_single]
  have hv_H : Finsupp.weight (subsetWeightH n) v =
      subsetWeightH n (evenSortPair A B).1 + subsetWeightH n (evenSortPair A B).2 := by
    simp [v, Finsupp.weight_single]
  rw [hu_omega, hv_omega, hu_H, hv_H] at hdiff
  omega

/-- In every quadratic fiber of the cycle cut map, the even-sorted pair uniquely minimizes
$H(U) + H(V)$. -/
theorem subsetWeightH_evenSortPair_le_and_eq_iff {n : ℕ} {A B U V : EvenSubset n}
    (h : charVec U.1 + charVec V.1 = charVec A.1 + charVec B.1) :
    subsetWeightH n (evenSortPair A B).1 + subsetWeightH n (evenSortPair A B).2 ≤
      subsetWeightH n U + subsetWeightH n V ∧
    (subsetWeightH n (evenSortPair A B).1 + subsetWeightH n (evenSortPair A B).2 =
      subsetWeightH n U + subsetWeightH n V ↔ IsEvenSorted U V) := by
  have hpair : evenSortPair U V = evenSortPair A B := evenSortPair_eq_of_charVec_add_eq h
  rw [← hpair]
  by_cases hUV : IsEvenSorted U V
  · rcases Sym2.eq_iff.mp hUV with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
      exact ⟨le_rfl, ⟨fun _ ↦ hUV, fun _ ↦ rfl⟩⟩
    · rw [← h1, ← h2]
      exact ⟨by omega, ⟨fun _ ↦ hUV, fun _ ↦ by omega⟩⟩
  · have hlt := evenSort_unique_minimizer_H hUV
    exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, fun hs ↦ absurd hs hUV⟩⟩

/-! ### Weight-refined monomial order and leading terms of sorting binomials -/

/-- The monomial order on `K[q_A : A ∈ E_n]` refining the weight `subsetWeightH n` by a base
monomial order `m₀`. -/
noncomputable def cycleMonomialOrder (n : ℕ) (m₀ : MonomialOrder (EvenSubset n)) :
    MonomialOrder (EvenSubset n) :=
  m₀.weightRefinement (subsetWeightH n)

theorem cycleMonomialOrder_def (n : ℕ) (m₀ : MonomialOrder (EvenSubset n)) :
    cycleMonomialOrder n m₀ = m₀.weightRefinement (subsetWeightH n) :=
  rfl

theorem cycleMonomialOrder_le_iff (n : ℕ) (m₀ : MonomialOrder (EvenSubset n))
    {a b : EvenSubset n →₀ ℕ} :
    a ≼[cycleMonomialOrder n m₀] b ↔
      Finsupp.weight (subsetWeightH n) a < Finsupp.weight (subsetWeightH n) b ∨
        Finsupp.weight (subsetWeightH n) a = Finsupp.weight (subsetWeightH n) b ∧ a ≼[m₀] b :=
  m₀.weightRefinement_le_iff (subsetWeightH n)

theorem cycleMonomialOrder_lt_iff (n : ℕ) (m₀ : MonomialOrder (EvenSubset n))
    {a b : EvenSubset n →₀ ℕ} :
    a ≺[cycleMonomialOrder n m₀] b ↔
      Finsupp.weight (subsetWeightH n) a < Finsupp.weight (subsetWeightH n) b ∨
        Finsupp.weight (subsetWeightH n) a = Finsupp.weight (subsetWeightH n) b ∧ a ≺[m₀] b :=
  m₀.weightRefinement_lt_iff (subsetWeightH n)

/-- The quadratic parity-adjusted sorting binomial
$g_{A, B} = q_A q_B - q_{A^\sharp} q_{B^\sharp}$. -/
noncomputable def sortingBinomial (K : Type*) [CommRing K] {n : ℕ} (A B : EvenSubset n) :
    MvPolynomial (EvenSubset n) K :=
  X A * X B - X (evenSortPair A B).1 * X (evenSortPair A B).2

theorem sortingBinomial_def (K : Type*) [CommRing K] {n : ℕ} (A B : EvenSubset n) :
    sortingBinomial K A B = X A * X B - X (evenSortPair A B).1 * X (evenSortPair A B).2 :=
  rfl

theorem sortingBinomial_eq_monomial_sub_monomial (K : Type*) [CommRing K] {n : ℕ}
    (A B : EvenSubset n) :
    sortingBinomial K A B =
      monomial (Finsupp.single A 1 + Finsupp.single B 1) 1 -
        monomial
          (Finsupp.single (evenSortPair A B).1 1 + Finsupp.single (evenSortPair A B).2 1) 1 := by
  simp only [sortingBinomial_def, X, monomial_mul_monomial, one_mul]

theorem sortingBinomial_mem_cycleCutIdeal (K : Type*) [CommRing K] {n : ℕ} (A B : EvenSubset n) :
    sortingBinomial K A B ∈ cycleCutIdeal K n :=
  sorting_binomial_mem_cycleCutIdeal K A B

/-- For any non-even-sorted pair `(A, B)`, the leading exponent of `sortingBinomial K A B` with
respect to `cycleMonomialOrder n m₀` is `single A 1 + single B 1`. -/
theorem degree_sortingBinomial (K : Type*) [CommRing K] [Nontrivial K] {n : ℕ}
    (m₀ : MonomialOrder (EvenSubset n)) {A B : EvenSubset n} (h : ¬ IsEvenSorted A B) :
    (cycleMonomialOrder n m₀).degree (sortingBinomial K A B) =
      Finsupp.single A 1 + Finsupp.single B 1 := by
  classical
  let u : EvenSubset n →₀ ℕ := Finsupp.single A 1 + Finsupp.single B 1
  let v : EvenSubset n →₀ ℕ :=
    Finsupp.single (evenSortPair A B).1 1 + Finsupp.single (evenSortPair A B).2 1
  have hwt : Finsupp.weight (subsetWeightH n) v < Finsupp.weight (subsetWeightH n) u := by
    simpa [u, v, Finsupp.weight_single] using evenSort_unique_minimizer_H h
  have hlt : v ≺[cycleMonomialOrder n m₀] u :=
    m₀.weightRefinement_lt_of_weight_lt (subsetWeightH n) hwt
  have huv_ne : u ≠ v := fun heq ↦ (lt_irrefl _) (heq ▸ hlt)
  have hf : sortingBinomial K A B = monomial u (1 : K) - monomial v 1 :=
    sortingBinomial_eq_monomial_sub_monomial K A B
  have hcoeff_u : (sortingBinomial K A B).coeff u = 1 := by
    simp only [hf, coeff_sub, coeff_monomial, ↓reduceIte, huv_ne.symm, sub_zero]
  have hmem_u : u ∈ (sortingBinomial K A B).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff_u]
    exact one_ne_zero
  apply (cycleMonomialOrder n m₀).toSyn.injective
  refine le_antisymm ((cycleMonomialOrder n m₀).degree_le_iff.2 fun w hw ↦ ?_)
    ((cycleMonomialOrder n m₀).le_degree hmem_u)
  rw [hf] at hw
  rcases Finset.mem_union.mp (support_sub _ _ _ hw) with hwu | hwv
  · rw [Finset.mem_singleton.mp (support_monomial_subset hwu)]
  · rw [Finset.mem_singleton.mp (support_monomial_subset hwv)]
    exact hlt.le

/-- For any non-even-sorted pair `(A, B)`, the leading term of `sortingBinomial K A B` with
respect to `cycleMonomialOrder n m₀` is `X A * X B`. -/
theorem leadingTerm_sortingBinomial (K : Type*) [CommRing K] [Nontrivial K] {n : ℕ}
    (m₀ : MonomialOrder (EvenSubset n)) {A B : EvenSubset n} (h : ¬ IsEvenSorted A B) :
    (cycleMonomialOrder n m₀).leadingTerm (sortingBinomial K A B) = X A * X B := by
  classical
  let u : EvenSubset n →₀ ℕ := Finsupp.single A 1 + Finsupp.single B 1
  let v : EvenSubset n →₀ ℕ :=
    Finsupp.single (evenSortPair A B).1 1 + Finsupp.single (evenSortPair A B).2 1
  have hwt : Finsupp.weight (subsetWeightH n) v < Finsupp.weight (subsetWeightH n) u := by
    simpa [u, v, Finsupp.weight_single] using evenSort_unique_minimizer_H h
  have hlt : v ≺[cycleMonomialOrder n m₀] u :=
    m₀.weightRefinement_lt_of_weight_lt (subsetWeightH n) hwt
  have huv_ne : u ≠ v := fun heq ↦ (lt_irrefl _) (heq ▸ hlt)
  have hdeg : (cycleMonomialOrder n m₀).degree (sortingBinomial K A B) = u :=
    degree_sortingBinomial K m₀ h
  rw [MonomialOrder.leadingTerm, MonomialOrder.leadingCoeff, hdeg,
    sortingBinomial_eq_monomial_sub_monomial]
  change monomial u ((monomial u (1 : K) - monomial v 1).coeff u) = X A * X B
  simp only [u, coeff_sub, coeff_monomial, ↓reduceIte, huv_ne.symm, sub_zero, X,
    monomial_mul_monomial, one_mul]

end Papers.arxiv_2609_11512
