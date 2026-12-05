module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxi Mao, "Eulerian triangle is totally
   positive of order 3", arXiv:2608.29224, https://arxiv.org/abs/2608.29224. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_29224/README.md.
-/

public import Papers.arxiv_2608_29224.OrderTwo
public import Papers.arxiv_2608_29224.LocalCoefficients
public import PaperLib.Combinatorics.SignedPermutation.EulerianPolynomial
public import PaperLib.Combinatorics.SignedPermutation.ColoredEulerian
public import PaperLib.Combinatorics.Permutation.StirlingPermutation.Generalized

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Extensions to Eulerian-Type Triangles

This module formalizes the extensions to Eulerian-type triangular matrices from Jianxi Mao,
*Eulerian triangle is totally positive of order 3* (`arXiv:2608.29224`), all inside
`namespace Papers.arxiv_2608_29224` and proved under standard Lean axioms.

## Main declarations

* **Liu–Wang differential-recurrence real-rootedness criterion (counterexample and sharp repair)**:
  `lemma_4_3_counterexample_without_base_splits`, `lemma_4_3_liu_wang_repaired`, and
  `lemma_4_3_repaired_nonvacuous`.
* **Uniform sufficient criterion for total positivity of order 3**: `theorem_4_1_uniform_tp3`.
* **Eulerian-type triangular matrices and total positivity of order 3**:
  - Type B Eulerian triangle: `eulerianTriangleB`, `isLowerTriangular_eulerianTriangleB`,
    `eulerianTriangleB_eq_card_signedPerm`, `corollary_4_2_typeB_tp3`.
  - Generalized `m`-Stirling Eulerian triangles: `stirlingEulerianTriangle`,
    `isLowerTriangular_stirlingEulerianTriangle`, `stirlingEulerianTriangle_eq_card_perm`,
    `corollary_4_2_stirling_tp3`.
  - Colored `r`-Eulerian triangles: `coloredEulerianTriangle`,
    `isLowerTriangular_coloredEulerianTriangle`, `coloredEulerianTriangle_eq_card_perm`,
    `corollary_4_2_colored_tp3`.
  - Combined corollary: `corollary_4_2_eulerian_type_tp3`.
-/

public section

open scoped BigOperators Matrix Polynomial
open PaperLib

namespace Papers.arxiv_2608_29224

/-! ### 1. Differential-Recurrence Real-Rootedness Criterion (Counterexample & Sharp Repair) -/

section DifferentialRecurrenceCriterion

/-- Counterexample showing that omitting the base-case splitting hypothesis `(P 0).Splits` makes the
differential-recurrence real-rootedness criterion false: there exists a polynomial sequence with
nonnegative coefficients and degree increasing by `1` at each step satisfying the recurrence with
`c (n + 1) ≤ 0` and `0 ≤ d (n + 1)` such that no `P n` splits over `ℝ`. -/
theorem lemma_4_3_counterexample_without_base_splits :
    ∃ (P : ℕ → ℝ[X]) (a b c d : ℕ → ℝ),
      (∀ n k, 0 ≤ (P n).coeff k) ∧
      (∀ n, (P (n + 1)).natDegree = (P n).natDegree + 1) ∧
      (∀ n, P (n + 1) =
        (Polynomial.C (a (n + 1)) * Polynomial.X + Polynomial.C (b (n + 1))) * P n +
          Polynomial.X * (Polynomial.C (c (n + 1)) * Polynomial.X + Polynomial.C (d (n + 1))) *
            (P n).derivative) ∧
      (∀ n, c (n + 1) ≤ 0) ∧
      (∀ n, 0 ≤ d (n + 1)) ∧
      ∀ n, ¬ (P n).Splits :=
  Polynomial.exists_differentialRecurrence_not_splits_without_base

/-- Repaired Liu–Wang differential-recurrence criterion: under the base-case splitting hypothesis
`(P 0).Splits`, every polynomial `P n` has nonpositive real roots and splits over `ℝ`. -/
theorem lemma_4_3_liu_wang_repaired
    {P : ℕ → ℝ[X]} {a b c d : ℕ → ℝ}
    (hP0 : (P 0).Splits)
    (hcoeff : ∀ n k, 0 ≤ (P n).coeff k)
    (hdeg : ∀ n, (P (n + 1)).natDegree = (P n).natDegree + 1)
    (hrec : ∀ n, P (n + 1) =
      (Polynomial.C (a (n + 1)) * Polynomial.X + Polynomial.C (b (n + 1))) * P n +
        Polynomial.X * (Polynomial.C (c (n + 1)) * Polynomial.X + Polynomial.C (d (n + 1))) *
          (P n).derivative)
    (hc : ∀ n, c (n + 1) ≤ 0)
    (hd : ∀ n, 0 ≤ d (n + 1)) :
    ∀ n, (P n).IsNonposRealRooted ∧ (P n).Splits := fun n ↦
  let h := Polynomial.isNonposRealRooted_of_differentialRecurrence
    hP0 hcoeff hdeg hrec hc hd n
  ⟨h, h.splits⟩

/-- Non-vacuity witness for `lemma_4_3_liu_wang_repaired`: the Eulerian polynomial sequence
`eulerianPoly` satisfies all hypotheses jointly and therefore is nonpositive real-rooted and splits
over `ℝ`. -/
theorem lemma_4_3_repaired_nonvacuous :
    ∃ (P : ℕ → ℝ[X]) (a b c d : ℕ → ℝ),
      (P 0).Splits ∧
      (∀ n k, 0 ≤ (P n).coeff k) ∧
      (∀ n, (P (n + 1)).natDegree = (P n).natDegree + 1) ∧
      (∀ n, P (n + 1) =
        (Polynomial.C (a (n + 1)) * Polynomial.X + Polynomial.C (b (n + 1))) * P n +
          Polynomial.X * (Polynomial.C (c (n + 1)) * Polynomial.X + Polynomial.C (d (n + 1))) *
            (P n).derivative) ∧
      (∀ n, c (n + 1) ≤ 0) ∧
      (∀ n, 0 ≤ d (n + 1)) ∧
      ∀ n, (P n).IsNonposRealRooted ∧ (P n).Splits := by
  let a : ℕ → ℝ := fun m ↦ (m : ℝ)
  let b : ℕ → ℝ := fun _ ↦ 1
  let c : ℕ → ℝ := fun _ ↦ -1
  let d : ℕ → ℝ := fun _ ↦ 1
  have hP0 : (eulerianPoly 0).Splits := by
    rw [eulerianPoly_zero]
    exact Polynomial.Splits.of_natDegree_le_one (by simp)
  have hcoeff : ∀ n k, 0 ≤ (eulerianPoly n).coeff k := by
    intro n k
    rw [coeff_eulerianPoly, eulerianEntry_apply]
    exact Nat.cast_nonneg _
  have hdeg : ∀ n, (eulerianPoly (n + 1)).natDegree = (eulerianPoly n).natDegree + 1 := by
    intro n
    simp [natDegree_eulerianPoly]
  have hrec : ∀ n, eulerianPoly (n + 1) =
      (Polynomial.C (a (n + 1)) * Polynomial.X + Polynomial.C (b (n + 1))) * eulerianPoly n +
        Polynomial.X * (Polynomial.C (c (n + 1)) * Polynomial.X + Polynomial.C (d (n + 1))) *
          (eulerianPoly n).derivative := by
    intro n
    rw [eulerianPoly_recurrence n]
    simp only [a, b, c, d, map_neg, map_one]
    ring
  have hc : ∀ n, c (n + 1) ≤ 0 := fun _ ↦ by norm_num [c]
  have hd : ∀ n, 0 ≤ d (n + 1) := fun _ ↦ by norm_num [d]
  exact ⟨eulerianPoly, a, b, c, d, hP0, hcoeff, hdeg, hrec, hc, hd,
    lemma_4_3_liu_wang_repaired hP0 hcoeff hdeg hrec hc hd⟩

end DifferentialRecurrenceCriterion

/-! ### 2. Uniform Sufficient Condition for Total Positivity of Order 3 -/

section UniformHelpers

variable {B : Matrix ℕ ℕ ℝ} {P : ℕ → ℝ[X]} {α : ℕ → ℝ} {β : ℝ}
variable (hB_lt : B.IsLowerTriangular)
variable (hP_eq : ∀ n, P n = ∑ k ∈ Finset.range (n + 1), Polynomial.C (B n k) * Polynomial.X ^ k)
variable (hP0 : P 0 = 1)
variable (hrec : ∀ n, P (n + 1) =
  (1 + Polynomial.C ((n : ℝ) * β + α n) * Polynomial.X) * P n +
    Polynomial.C β * Polynomial.X * (1 - Polynomial.X) * (P n).derivative)
variable (hβ : 0 < β) (hα : ∀ n, 0 < α n) (hcond : ∀ n, 0 ≤ α (n + 1) - α n + β)

include hB_lt hP_eq in
private lemma uniform_coeff_eq (n k : ℕ) : (P n).coeff k = B n k := by
  rw [hP_eq n]
  change Polynomial.lcoeff ℝ k
      (∑ j ∈ Finset.range (n + 1), Polynomial.C (B n j) * Polynomial.X ^ j) = B n k
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [Finset.mem_range, not_lt] at hk
    exact (hB_lt (by omega : n < k)).symm

include hB_lt hP_eq hP0 hrec in
private lemma uniform_entry_zero_right (n : ℕ) : B n 0 = 1 := by
  induction n with
  | zero => rw [← uniform_coeff_eq hB_lt hP_eq 0 0, hP0]; simp
  | succ n ih =>
    rw [← uniform_coeff_eq hB_lt hP_eq (n + 1) 0, hrec n]
    have hsplit :
        (1 + Polynomial.C ((n : ℝ) * β + α n) * Polynomial.X) * P n +
            Polynomial.C β * Polynomial.X * (1 - Polynomial.X) * (P n).derivative =
          P n + Polynomial.X * (Polynomial.C ((n : ℝ) * β + α n) * P n +
            Polynomial.C β * (1 - Polynomial.X) * (P n).derivative) := by ring
    rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero,
      uniform_coeff_eq hB_lt hP_eq n 0, ih]

include hB_lt hP_eq hrec in
private lemma uniform_entry_recurrence_succ (n k : ℕ) :
    B (n + 1) (k + 1) =
      (1 + β * ((k + 1 : ℕ) : ℝ)) * B n (k + 1) +
        (α n + β * ((n : ℝ) - (k : ℝ))) * B n k := by
  rw [← uniform_coeff_eq hB_lt hP_eq (n + 1) (k + 1), hrec n]
  have hsplit :
      (1 + Polynomial.C ((n : ℝ) * β + α n) * Polynomial.X) * P n +
          Polynomial.C β * Polynomial.X * (1 - Polynomial.X) * (P n).derivative =
        P n + Polynomial.C ((n : ℝ) * β + α n) * (Polynomial.X * P n) +
          Polynomial.C β * (Polynomial.X * (P n).derivative) -
          Polynomial.C β * (Polynomial.X * (Polynomial.X * (P n).derivative)) := by ring
  rw [hsplit, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul,
    Polynomial.coeff_derivative]
  have hlast : (Polynomial.X * (P n).derivative).coeff k = (k : ℝ) * (P n).coeff k := by
    cases k with
    | zero => simp
    | succ m => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
  rw [hlast, uniform_coeff_eq hB_lt hP_eq n (k + 1), uniform_coeff_eq hB_lt hP_eq n k]
  push_cast; ring

include hB_lt hP_eq hrec in
private lemma uniform_entry_recurrence_of_pos (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    B (n + 1) k =
      (1 + β * (k : ℝ)) * B n k +
        (α n + β * ((n : ℝ) + 1 - (k : ℝ))) * B n (k - 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := uniform_entry_recurrence_succ hB_lt hP_eq hrec n k'
  simp only [Nat.add_sub_cancel]
  rw [h]; push_cast; ring

include hB_lt hP_eq hP0 hrec hβ hα in
private lemma uniform_entry_pos : ∀ {n k : ℕ}, k ≤ n → 0 < B n k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [uniform_entry_zero_right hB_lt hP_eq hP0 hrec 0]; norm_num
  | succ n ih =>
    intro k hk
    cases k with
    | zero => rw [uniform_entry_zero_right hB_lt hP_eq hP0 hrec (n + 1)]; norm_num
    | succ j =>
      rw [uniform_entry_recurrence_succ hB_lt hP_eq hrec n j]
      have hj_le : j ≤ n := by omega
      have hB_prev : 0 < B n j := ih hj_le
      have hB_cur : 0 ≤ B n (j + 1) := by
        by_cases hj1 : j + 1 ≤ n
        · exact (ih hj1).le
        · rw [hB_lt (by omega : n < j + 1)]
      have hsub : (0 : ℝ) ≤ (n : ℝ) - (j : ℝ) := by
        have hle : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj_le
        linarith
      have hterm1 : 0 ≤ (1 + β * ((j + 1 : ℕ) : ℝ)) * B n (j + 1) :=
        mul_nonneg (by positivity) hB_cur
      have hterm2 : 0 < (α n + β * ((n : ℝ) - (j : ℝ))) * B n j := by
        have hαn := hα n
        have : 0 ≤ β * ((n : ℝ) - (j : ℝ)) := mul_nonneg hβ.le hsub
        exact mul_pos (by linarith) hB_prev
      linarith

include hB_lt hP_eq hP0 hrec hβ hα in
private lemma uniform_coeff_nonneg (n k : ℕ) : 0 ≤ (P n).coeff k := by
  rw [uniform_coeff_eq hB_lt hP_eq n k]
  by_cases hk : k ≤ n
  · exact (uniform_entry_pos hB_lt hP_eq hP0 hrec hβ hα hk).le
  · rw [hB_lt (by omega : n < k)]

include hB_lt hP_eq hP0 hrec hβ hα in
private lemma uniform_natDegree (n : ℕ) : (P n).natDegree = n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [uniform_coeff_eq hB_lt hP_eq n k, hB_lt hk]
  · rw [uniform_coeff_eq hB_lt hP_eq n n]
    exact ne_of_gt (uniform_entry_pos hB_lt hP_eq hP0 hrec hβ hα le_rfl)

include hB_lt hP_eq hP0 hrec in
private lemma uniform_eval_zero (n : ℕ) : (P n).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, uniform_coeff_eq hB_lt hP_eq n 0]
  exact uniform_entry_zero_right hB_lt hP_eq hP0 hrec n

include hB_lt hP_eq hP0 hrec hβ hα in
private lemma uniform_isNonposRealRooted (n : ℕ) : (P n).IsNonposRealRooted :=
  (lemma_4_3_liu_wang_repaired
    (P := P) (a := fun m ↦ ((m - 1 : ℕ) : ℝ) * β + α (m - 1))
    (b := fun _ ↦ 1) (c := fun _ ↦ -β) (d := fun _ ↦ β)
    (by rw [hP0]; exact Polynomial.Splits.of_natDegree_le_one (by simp))
    (uniform_coeff_nonneg hB_lt hP_eq hP0 hrec hβ hα)
    (fun m ↦ by
      rw [uniform_natDegree hB_lt hP_eq hP0 hrec hβ hα (m + 1),
        uniform_natDegree hB_lt hP_eq hP0 hrec hβ hα m])
    (fun m ↦ by rw [hrec m]; simp only [Nat.add_sub_cancel, map_neg, map_one]; ring)
    (fun _ ↦ by linarith) (fun _ ↦ hβ.le) n).1

include hB_lt hP_eq hP0 hrec hβ hα in
private lemma uniform_factorization (n : ℕ) :
    ∃ r : Fin n → ℝ, (∀ i, 0 < r i) ∧ P n = Polynomial.rootDeletionPoly r ∅ := by
  obtain ⟨r, hr, hfac⟩ :=
    Polynomial.exists_pos_factors_of_isNonposRealRooted_eval_zero_one
      (uniform_isNonposRealRooted hB_lt hP_eq hP0 hrec hβ hα n)
      (uniform_eval_zero hB_lt hP_eq hP0 hrec n)
  let e : Fin n ≃ Fin (P n).natDegree :=
    finCongr (uniform_natDegree hB_lt hP_eq hP0 hrec hβ hα n).symm
  refine ⟨fun i ↦ r (e i), fun i ↦ hr (e i), ?_⟩
  rw [Polynomial.rootDeletionPoly_empty]
  exact hfac.trans
    (Fintype.prod_equiv e (fun i ↦ 1 + Polynomial.C (r (e i)) * Polynomial.X)
      (fun j ↦ 1 + Polynomial.C (r j) * Polynomial.X) fun _ ↦ rfl).symm

include hB_lt hP_eq hP0 hrec hβ hα in
private lemma uniform_contiguous_two_pos {n k : ℕ} (hk : k ≤ n) :
    0 < B n k * B (n + 1) (k + 1) - B n (k + 1) * B (n + 1) k := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [uniform_entry_zero_right hB_lt hP_eq hP0 hrec n,
      uniform_entry_zero_right hB_lt hP_eq hP0 hrec (n + 1),
      one_mul, mul_one, uniform_entry_recurrence_succ hB_lt hP_eq hrec n 0,
      uniform_entry_zero_right hB_lt hP_eq hP0 hrec n, mul_one]
    have hB1 : 0 ≤ B n 1 := by
      rw [← uniform_coeff_eq hB_lt hP_eq n 1]
      exact uniform_coeff_nonneg hB_lt hP_eq hP0 hrec hβ hα n 1
    have hαn := hα n
    have hβB1 : 0 ≤ β * B n 1 := mul_nonneg hβ.le hB1
    have hβn : 0 ≤ β * (n : ℝ) := by positivity
    push_cast; linarith
  · by_cases hkn : k = n
    · subst k
      rw [hB_lt (Nat.lt_succ_self n), zero_mul, sub_zero,
        uniform_entry_recurrence_succ hB_lt hP_eq hrec n n,
        hB_lt (Nat.lt_succ_self n), mul_zero, zero_add, sub_self, mul_zero, add_zero]
      have hBnn : 0 < B n n := uniform_entry_pos hB_lt hP_eq hP0 hrec hβ hα le_rfl
      have hαn := hα n
      positivity
    · have hk1 : 1 ≤ k := by omega
      have hk2 : k + 1 ≤ n := by omega
      have hdeg : (P n).degree ≤ (n : WithBot ℕ) :=
        Polynomial.degree_le_natDegree.trans
          (by rw [uniform_natDegree hB_lt hP_eq hP0 hrec hβ hα n])
      have hnewt := newton_inequality_cleared hdeg
        (fun j _ ↦ uniform_coeff_nonneg hB_lt hP_eq hP0 hrec hβ hα n j)
        (uniform_isNonposRealRooted hB_lt hP_eq hP0 hrec hβ hα n).splits hk1 hk2
      simp only [uniform_coeff_eq hB_lt hP_eq n] at hnewt
      set m : ℕ := n - k with hm_def
      have hm1 : 1 ≤ m := by omega
      have hnk_cast : (n : ℝ) - (k : ℝ) = (m : ℝ) := by
        have h' : (m : ℝ) + (k : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : m + k = n)
        linarith
      have hnk1_cast : (n : ℝ) + 1 - (k : ℝ) = ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hB_prev : 0 < B n (k - 1) := uniform_entry_pos hB_lt hP_eq hP0 hrec hβ hα (by omega)
      have hB_cur : 0 < B n k := uniform_entry_pos hB_lt hP_eq hP0 hrec hβ hα hk
      have hB_next : 0 < B n (k + 1) := uniform_entry_pos hB_lt hP_eq hP0 hrec hβ hα hk2
      have hαn : 0 < α n := hα n
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hkm_pos : (0 : ℝ) < (k : ℝ) * (m : ℝ) := mul_pos hk_pos hm_pos
      have hcoef_pos : 0 < α n + β * (m : ℝ) := by positivity
      have hratio_lt :
          (α n + β * ((m + 1 : ℕ) : ℝ)) * ((k : ℝ) * (m : ℝ)) <
            (α n + β * (m : ℝ)) * (((k + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
        have hdiff :
            (α n + β * (m : ℝ)) * (((k + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) -
                (α n + β * ((m + 1 : ℕ) : ℝ)) * ((k : ℝ) * (m : ℝ)) =
              α n * ((k : ℝ) + (m : ℝ) + 1) + β * (m : ℝ) * ((m : ℝ) + 1) := by
          push_cast; ring
        have hpos : 0 < α n * ((k : ℝ) + (m : ℝ) + 1) + β * (m : ℝ) * ((m : ℝ) + 1) := by
          positivity
        linarith
      have hstep1 := mul_lt_mul_of_pos_right hratio_lt (mul_pos hB_prev hB_next)
      have hstep2 :
          (α n + β * (m : ℝ)) * (((k + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) *
              (B n (k - 1) * B n (k + 1)) ≤
            (α n + β * (m : ℝ)) * ((k : ℝ) * (m : ℝ) * (B n k) ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hnewt hcoef_pos.le
        linarith
      have hstrict :
          (α n + β * ((m + 1 : ℕ) : ℝ)) * B n (k - 1) * B n (k + 1) <
            (α n + β * (m : ℝ)) * (B n k) ^ 2 :=
        lt_of_mul_lt_mul_left (by linarith :
          ((k : ℝ) * (m : ℝ)) * ((α n + β * ((m + 1 : ℕ) : ℝ)) * B n (k - 1) * B n (k + 1)) <
            ((k : ℝ) * (m : ℝ)) * ((α n + β * (m : ℝ)) * (B n k) ^ 2)) hkm_pos.le
      have hexpand :
          B n k * B (n + 1) (k + 1) - B n (k + 1) * B (n + 1) k =
            β * B n k * B n (k + 1) + (α n + β * (m : ℝ)) * (B n k) ^ 2 -
              (α n + β * ((m + 1 : ℕ) : ℝ)) * B n (k - 1) * B n (k + 1) := by
        rw [uniform_entry_recurrence_succ hB_lt hP_eq hrec n k,
          uniform_entry_recurrence_of_pos hB_lt hP_eq hrec n hk1, hnk_cast, hnk1_cast]
        push_cast; ring
      rw [hexpand]
      have hlead : 0 < β * B n k * B n (k + 1) := mul_pos (mul_pos hβ hB_cur) hB_next
      linarith

private lemma one_sub_X_mul_deriv_rootDeletionSum_one {n : ℕ} (r : Fin n → ℝ) :
    (1 - Polynomial.X) * (Polynomial.rootDeletionSum r 1).derivative =
      Polynomial.C (2 : ℝ) * Polynomial.rootDeletionSum r 2 -
        Polynomial.C ((n : ℝ) - 1) * Polynomial.rootDeletionSum r 1 := by
  cases n with
  | zero =>
    rw [Polynomial.rootDeletionSum_of_gt r (by omega : 0 < 1),
      Polynomial.rootDeletionSum_of_gt r (by omega : 0 < 2)]
    simp
  | succ m =>
    have h := lemma_2_6_j1 r
    have hsub : ((m + 1 - 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - 1 := by simp
    rw [hsub] at h
    linear_combination -h

include hrec in
private lemma uniform_step_one_and_two
    {n : ℕ} (r : Fin n → ℝ) (hf : P n = Polynomial.rootDeletionPoly r ∅) :
    let f := Polynomial.rootDeletionPoly r ∅
    let G₁ := Polynomial.rootDeletionSum r 1
    let G₂ := Polynomial.rootDeletionSum r 2
    let V := Polynomial.C (α n) * f + Polynomial.C β * G₁
    let Q := Polynomial.C (α n * α (n + 1)) * f +
      Polynomial.C (β * (α n + α (n + 1) + β)) * G₁ + Polynomial.C (2 * β ^ 2) * G₂
    P (n + 1) = f + Polynomial.X * V ∧
      P (n + 2) = f + Polynomial.C (β + 2) * (Polynomial.X * V) +
        Polynomial.C (α (n + 1) - α n + β) * (Polynomial.X * f) + Polynomial.X ^ 2 * Q := by
  intro f G₁ G₂ V Q
  have hf' : (1 - Polynomial.X) * f.derivative = G₁ - Polynomial.C (n : ℝ) * f := by
    have h := lemma_2_6_j0 r
    linear_combination -h
  have hG1' : (1 - Polynomial.X) * G₁.derivative =
      Polynomial.C (2 : ℝ) * G₂ - Polynomial.C ((n : ℝ) - 1) * G₁ :=
    one_sub_X_mul_deriv_rootDeletionSum_one r
  have h1 : P (n + 1) = f + Polynomial.X * V := by
    rw [hrec n, hf]
    have hmul :
        Polynomial.C β * Polynomial.X * (1 - Polynomial.X) * f.derivative =
          Polynomial.C β * Polynomial.X * ((1 - Polynomial.X) * f.derivative) := by ring
    rw [hmul, hf']
    simp only [V, map_add, map_mul]; ring
  refine ⟨h1, ?_⟩
  rw [hrec (n + 1), h1]
  have hderiv :
      (f + Polynomial.X * V).derivative =
        f.derivative + V +
          Polynomial.X * (Polynomial.C (α n) * f.derivative + Polynomial.C β * G₁.derivative) := by
    simp only [V, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X,
      Polynomial.derivative_C, zero_mul, zero_add, one_mul]
    ring
  have hmul2 :
      Polynomial.C β * Polynomial.X * (1 - Polynomial.X) * (f + Polynomial.X * V).derivative =
        Polynomial.C β * Polynomial.X * ((1 - Polynomial.X) * f.derivative) +
          Polynomial.C β * Polynomial.X * (1 - Polynomial.X) * V +
          Polynomial.C β * Polynomial.X ^ 2 *
            (Polynomial.C (α n) * ((1 - Polynomial.X) * f.derivative) +
              Polynomial.C β * ((1 - Polynomial.X) * G₁.derivative)) := by
    rw [hderiv]; ring
  rw [hmul2, hf', hG1']
  simp only [V, Q, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
    Nat.cast_add, Nat.cast_one]
  ring

include hrec in
private lemma uniform_coeffMinor_split
    {n : ℕ} (r : Fin n → ℝ) (hf : P n = Polynomial.rootDeletionPoly r ∅)
    (K : Fin 3 → ℕ) :
    let f := Polynomial.rootDeletionPoly r ∅
    let G₁ := Polynomial.rootDeletionSum r 1
    let G₂ := Polynomial.rootDeletionSum r 2
    let V := Polynomial.C (α n) * f + Polynomial.C β * G₁
    let Q := Polynomial.C (α n * α (n + 1)) * f +
      Polynomial.C (β * (α n + α (n + 1) + β)) * G₁ + Polynomial.C (2 * β ^ 2) * G₂
    coeffMinor ![P n, P (n + 1), P (n + 2)] K =
      β * (α (n + 1) - α n + β) * coeffMinor ![f, Polynomial.X * G₁, Polynomial.X * f] K +
        coeffMinor ![f, Polynomial.X * V, Polynomial.X ^ 2 * Q] K := by
  intro f G₁ G₂ V Q
  obtain ⟨h1, h2⟩ := uniform_step_one_and_two hrec r hf
  have h1' : P (n + 1) = Polynomial.X * V + Polynomial.C (1 : ℝ) * f := by
    rw [h1, map_one, one_mul, add_comm]
  have h2' : P (n + 2) =
      (Polynomial.C (α (n + 1) - α n + β) * (Polynomial.X * f) + Polynomial.X ^ 2 * Q +
        Polynomial.C (β + 2) * (Polynomial.X * V)) + Polynomial.C (1 : ℝ) * f := by
    rw [h2, map_one, one_mul]; ring
  rw [hf, h1', h2', coeffMinor_three_add_smul_fst_to_snd 1,
    coeffMinor_three_add_smul_fst_to_thd 1, coeffMinor_three_add_smul_snd_to_thd (β + 2),
    coeffMinor_three_add_thd, coeffMinor_three_C_mul_thd]
  have hfirst :
      coeffMinor ![f, Polynomial.X * V, Polynomial.X * f] K =
        β * coeffMinor ![f, Polynomial.X * G₁, Polynomial.X * f] K := by
    have hXV : Polynomial.X * V =
        Polynomial.C β * (Polynomial.X * G₁) + Polynomial.C (α n) * (Polynomial.X * f) := by
      simp only [V]; ring
    rw [hXV, coeffMinor_three_add_snd, coeffMinor_three_C_mul_snd, coeffMinor_three_C_mul_snd,
      coeffMinor_three_snd_eq_thd_eq_zero, mul_zero, add_zero]
  rw [hfirst]; ring

include hB_lt hP_eq hP0 hrec hβ hα hcond in
private lemma uniform_contiguous_three_pos {n k : ℕ} (hk : k ≤ n) :
    0 < (B.submatrix (fun a : Fin 3 ↦ n + a.1) (fun b : Fin 3 ↦ k + b.1)).det := by
  have hdet_eq :
      (B.submatrix (fun a : Fin 3 ↦ n + a.1) (fun b : Fin 3 ↦ k + b.1)).det =
        coeffMinor ![P n, P (n + 1), P (n + 2)] ![k, k + 1, k + 2] := by
    rw [coeffMinor_eq_det]
    congr 1; ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.submatrix_apply, uniform_coeff_eq hB_lt hP_eq]
  rw [hdet_eq]
  obtain ⟨r, hr, hf⟩ := uniform_factorization hB_lt hP_eq hP0 hrec hβ hα n
  rw [uniform_coeffMinor_split hrec r hf ![k, k + 1, k + 2]]
  have hK : StrictMono (![k, k + 1, k + 2] : Fin 3 → ℕ) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have hfirst_nonneg :
      0 ≤ β * (α (n + 1) - α n + β) *
        coeffMinor ![Polynomial.rootDeletionPoly r ∅,
          Polynomial.X * Polynomial.rootDeletionSum r 1,
          Polynomial.X * Polynomial.rootDeletionPoly r ∅] ![k, k + 1, k + 2] :=
    mul_nonneg (mul_nonneg hβ.le (hcond n)) (coeffMinor_first_summand_nonneg hr hK)
  have hsecond_pos :
      0 < coeffMinor ![Polynomial.rootDeletionPoly r ∅,
        Polynomial.X * (Polynomial.C (α n) * Polynomial.rootDeletionPoly r ∅ +
          Polynomial.C β * Polynomial.rootDeletionSum r 1),
        Polynomial.X ^ 2 * (Polynomial.C (α n * α (n + 1)) * Polynomial.rootDeletionPoly r ∅ +
          Polynomial.C (β * (α n + α (n + 1) + β)) * Polynomial.rootDeletionSum r 1 +
          Polynomial.C (2 * β ^ 2) * Polynomial.rootDeletionSum r 2)] ![k, k + 1, k + 2] := by
    refine coeffMinor_second_summand_pos hr (hα n) hβ.le (mul_pos (hα n) (hα (n + 1))) ?_ ?_ ?_ hk
    · have h1 := hα n; have h2 := hα (n + 1); positivity
    · positivity
    · have hc := hcond n; have hsq : 0 ≤ β ^ 2 := sq_nonneg β; nlinarith
  linarith

end UniformHelpers

section UniformTheorem

/-- Uniform sufficient criterion for total positivity of order `3`: any lower-triangular matrix `B`
whose row generating polynomials `P n` satisfy `P 0 = 1` and the differential recurrence
`P (n + 1) = (1 + (n * β + α n) * X) * P n + β * X * (1 - X) * (P n)'` with `β > 0`, `α n > 0`,
and `α (n + 1) - α n + β ≥ 0` is totally nonnegative of order `3` with every admissible minor of
order at most `3` strictly positive. -/
theorem theorem_4_1_uniform_tp3
    {B : Matrix ℕ ℕ ℝ} {P : ℕ → ℝ[X]} {α : ℕ → ℝ} {β : ℝ}
    (hB_lt : B.IsLowerTriangular)
    (hP_eq : ∀ n, P n = ∑ k ∈ Finset.range (n + 1), Polynomial.C (B n k) * Polynomial.X ^ k)
    (hP0 : P 0 = 1)
    (hrec : ∀ n, P (n + 1) =
      (1 + Polynomial.C ((n : ℝ) * β + α n) * Polynomial.X) * P n +
        Polynomial.C β * Polynomial.X * (1 - Polynomial.X) * (P n).derivative)
    (hβ : 0 < β) (hα : ∀ n, 0 < α n) (hcond : ∀ n, 0 ≤ α (n + 1) - α n + β) :
    B.IsTotallyNonnegOfOrder 3 ∧
      ∀ ⦃s : ℕ⦄, s ≤ 3 → ∀ ⦃rows cols : Fin s → ℕ⦄,
        StrictMono rows → StrictMono cols → Matrix.IsAdmissibleMinor rows cols →
        0 < (B.submatrix rows cols).det := by
  have h := theorem_2_5_structural_fekete_nat (r := 3) hB_lt ?_
  · exact ⟨h.2, h.1⟩
  · intro s hs1 hs3 n₀ k₀ hk
    have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases hs_cases with rfl | rfl | rfl
    · rw [Matrix.det_fin_one]
      simp only [Matrix.submatrix_apply, Fin.val_zero, add_zero]
      exact uniform_entry_pos hB_lt hP_eq hP0 hrec hβ hα hk
    · rw [Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, Fin.val_zero, Fin.val_one, add_zero]
      exact uniform_contiguous_two_pos hB_lt hP_eq hP0 hrec hβ hα hk
    · exact uniform_contiguous_three_pos hB_lt hP_eq hP0 hrec hβ hα hcond hk

end UniformTheorem

/-! ### 3. Applications to Type B, Generalized `m`-Stirling, and `r`-Colored Eulerian Triangles -/

section Applications

/-- The infinite lower-triangular Eulerian matrix of type `B`, with `(n, k)`-entry equal to
`Nat.eulerianNumberB n k`. -/
def eulerianTriangleB : Matrix ℕ ℕ ℝ :=
  Matrix.of fun n k ↦ (Nat.eulerianNumberB n k : ℝ)

/-- Definitional equation for `eulerianTriangleB`. -/
theorem eulerianTriangleB_def :
    eulerianTriangleB = Matrix.of fun n k ↦ (Nat.eulerianNumberB n k : ℝ) := by
  rw [eulerianTriangleB]

/-- Entrywise evaluation of `eulerianTriangleB`. -/
@[simp, grind =]
theorem eulerianTriangleB_apply (n k : ℕ) :
    eulerianTriangleB n k = (Nat.eulerianNumberB n k : ℝ) := by
  rw [eulerianTriangleB_def, Matrix.of_apply]

/-- The type `B` Eulerian triangle is lower triangular. -/
theorem isLowerTriangular_eulerianTriangleB : eulerianTriangleB.IsLowerTriangular := by
  intro n k h
  have hlt : n < k := h
  rw [eulerianTriangleB_apply, Nat.eulerianNumberB_eq_zero_of_lt hlt, Nat.cast_zero]

/-- Combinatorial interpretation: `eulerianTriangleB n k` counts signed permutations of order `n`
with exactly `k` descents. -/
theorem eulerianTriangleB_eq_card_signedPerm (n k : ℕ) :
    eulerianTriangleB n k =
      ((Finset.univ.filter fun w : SignedPerm n ↦ w.descentCount = k).card : ℝ) := by
  rw [eulerianTriangleB_apply, SignedPerm.card_filter_descentCount_eq_eulerianNumberB]

/-- The Eulerian triangle of type `B` is totally nonnegative of order `3`, and every admissible
minor of order at most `3` is strictly positive. -/
theorem corollary_4_2_typeB_tp3 :
    eulerianTriangleB.IsTotallyNonnegOfOrder 3 ∧
      ∀ ⦃s : ℕ⦄, s ≤ 3 → ∀ ⦃rows cols : Fin s → ℕ⦄,
        StrictMono rows → StrictMono cols → Matrix.IsAdmissibleMinor rows cols →
        0 < (eulerianTriangleB.submatrix rows cols).det := by
  refine theorem_4_1_uniform_tp3 (P := fun n ↦ Polynomial.eulerianPolyB ℝ n)
    (α := fun _ ↦ 1) (β := 2) isLowerTriangular_eulerianTriangleB ?_ ?_ ?_
    (by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  · intro n
    rw [Polynomial.eulerianPolyB_def]
    simp [eulerianTriangleB_apply]
  · exact Polynomial.eulerianPolyB_zero ℝ
  · intro n
    rw [Polynomial.eulerianPolyB_succ ℝ n]
    have hC2 : Polynomial.C (2 : ℝ) = (2 : ℝ[X]) := map_ofNat Polynomial.C 2
    have hcoeff : (n : ℝ) * 2 + 1 = 2 * (n : ℝ) + 1 := by ring
    rw [hC2, hcoeff]; ring

/-- The infinite lower-triangular `m`-Stirling Eulerian matrix, with `(n, k)`-entry equal to
`Combinatorics.stirlingEulerianNumber m n k`. -/
def stirlingEulerianTriangle (m : ℕ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun n k ↦ (Combinatorics.stirlingEulerianNumber m n k : ℝ)

/-- Definitional equation for `stirlingEulerianTriangle`. -/
theorem stirlingEulerianTriangle_def (m : ℕ) :
    stirlingEulerianTriangle m =
      Matrix.of fun n k ↦ (Combinatorics.stirlingEulerianNumber m n k : ℝ) := by
  rw [stirlingEulerianTriangle]

/-- Entrywise evaluation of `stirlingEulerianTriangle`. -/
@[simp, grind =]
theorem stirlingEulerianTriangle_apply (m n k : ℕ) :
    stirlingEulerianTriangle m n k = (Combinatorics.stirlingEulerianNumber m n k : ℝ) := by
  rw [stirlingEulerianTriangle_def, Matrix.of_apply]

/-- Every `m`-Stirling Eulerian triangle is lower triangular. -/
theorem isLowerTriangular_stirlingEulerianTriangle (m : ℕ) :
    (stirlingEulerianTriangle m).IsLowerTriangular := by
  intro n k h
  have hlt : n < k := h
  rw [stirlingEulerianTriangle_apply, Combinatorics.stirlingEulerianNumber_eq_zero_of_lt hlt,
    Nat.cast_zero]

/-- Combinatorial interpretation: `stirlingEulerianTriangle m n k` counts `m`-Stirling permutations
of order `n + 1` with exactly `k + 1` descents. -/
theorem stirlingEulerianTriangle_eq_card_perm (m n k : ℕ) :
    stirlingEulerianTriangle m n k =
      ((Finset.univ.filter fun w : Combinatorics.GeneralizedStirlingPerm m (n + 1) ↦
        w.descentCount = k + 1).card : ℝ) := by
  rw [stirlingEulerianTriangle_apply, Combinatorics.stirlingEulerianNumber_def]

/-- For every `1 ≤ m`, the `m`-Stirling Eulerian triangle is totally nonnegative of order `3`, and
every admissible minor of order at most `3` is strictly positive. -/
theorem corollary_4_2_stirling_tp3 {m : ℕ} (hm : 1 ≤ m) :
    (stirlingEulerianTriangle m).IsTotallyNonnegOfOrder 3 ∧
      ∀ ⦃s : ℕ⦄, s ≤ 3 → ∀ ⦃rows cols : Fin s → ℕ⦄,
        StrictMono rows → StrictMono cols → Matrix.IsAdmissibleMinor rows cols →
        0 < ((stirlingEulerianTriangle m).submatrix rows cols).det := by
  refine theorem_4_1_uniform_tp3 (P := fun n ↦ Combinatorics.stirlingEulerianPoly ℝ m n)
    (α := fun n ↦ ((m - 1 : ℕ) : ℝ) * (n : ℝ) + (m : ℝ)) (β := 1)
    (isLowerTriangular_stirlingEulerianTriangle m) ?_ ?_ ?_ (by norm_num) ?_ ?_
  · intro n
    rw [Combinatorics.stirlingEulerianPoly_def]
    simp [stirlingEulerianTriangle_apply]
  · exact Combinatorics.stirlingEulerianPoly_zero ℝ hm
  · intro n
    rw [Combinatorics.stirlingEulerianPoly_succ (R := ℝ) hm n]
    have hcoeff :
        (n : ℝ) * 1 + (((m - 1 : ℕ) : ℝ) * (n : ℝ) + (m : ℝ)) = ((m * (n + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm]; push_cast; ring
    rw [hcoeff, map_one, one_mul]
  · intro n
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hnonneg : 0 ≤ ((m - 1 : ℕ) : ℝ) * (n : ℝ) := by positivity
    linarith
  · intro n
    push_cast
    have hnonneg : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith

/-- The infinite lower-triangular `r`-colored Eulerian matrix, with `(n, k)`-entry equal to
`Combinatorics.coloredEulerianNumber r n k`. -/
def coloredEulerianTriangle (r : ℕ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun n k ↦ (Combinatorics.coloredEulerianNumber r n k : ℝ)

/-- Definitional equation for `coloredEulerianTriangle`. -/
theorem coloredEulerianTriangle_def (r : ℕ) :
    coloredEulerianTriangle r =
      Matrix.of fun n k ↦ (Combinatorics.coloredEulerianNumber r n k : ℝ) := by
  rw [coloredEulerianTriangle]

/-- Entrywise evaluation of `coloredEulerianTriangle`. -/
@[simp, grind =]
theorem coloredEulerianTriangle_apply (r n k : ℕ) :
    coloredEulerianTriangle r n k = (Combinatorics.coloredEulerianNumber r n k : ℝ) := by
  rw [coloredEulerianTriangle_def, Matrix.of_apply]

/-- Every `r`-colored Eulerian triangle is lower triangular. -/
theorem isLowerTriangular_coloredEulerianTriangle (r : ℕ) :
    (coloredEulerianTriangle r).IsLowerTriangular := by
  intro n k h
  have hlt : n < k := h
  rw [coloredEulerianTriangle_apply, Combinatorics.coloredEulerianNumber_eq_zero_of_lt hlt,
    Nat.cast_zero]

/-- Combinatorial interpretation: `coloredEulerianTriangle r n k` counts `r`-colored permutations
of order `n` with exactly `k` descents. -/
theorem coloredEulerianTriangle_eq_card_perm (r n k : ℕ) :
    coloredEulerianTriangle r n k =
      ((Finset.univ.filter fun w : Combinatorics.ColoredPerm r n ↦
        w.descentCount = k).card : ℝ) := by
  rw [coloredEulerianTriangle_apply, Combinatorics.coloredEulerianNumber_def]

/-- For every `2 ≤ r`, the `r`-colored Eulerian triangle is totally nonnegative of order `3`, and
every admissible minor of order at most `3` is strictly positive. -/
theorem corollary_4_2_colored_tp3 {r : ℕ} (hr : 2 ≤ r) :
    (coloredEulerianTriangle r).IsTotallyNonnegOfOrder 3 ∧
      ∀ ⦃s : ℕ⦄, s ≤ 3 → ∀ ⦃rows cols : Fin s → ℕ⦄,
        StrictMono rows → StrictMono cols → Matrix.IsAdmissibleMinor rows cols →
        0 < ((coloredEulerianTriangle r).submatrix rows cols).det := by
  refine theorem_4_1_uniform_tp3 (P := fun n ↦ Combinatorics.coloredEulerianPoly ℝ r n)
    (α := fun _ ↦ (r : ℝ) - 1) (β := (r : ℝ))
    (isLowerTriangular_coloredEulerianTriangle r) ?_ ?_ ?_ ?_ ?_ ?_
  · intro n
    rw [Combinatorics.coloredEulerianPoly_def]
    simp [coloredEulerianTriangle_apply]
  · exact Combinatorics.coloredEulerianPoly_zero ℝ r
  · intro n
    rw [Combinatorics.coloredEulerianPoly_succ (R := ℝ) (by omega : 1 ≤ r) n]
    have h1 : 1 ≤ r * n + r := by omega
    have hcoeff :
        (n : ℝ) * (r : ℝ) + ((r : ℝ) - 1) = ((r * n + r - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub h1]; push_cast; ring
    rw [hcoeff]
  · exact_mod_cast (by omega : 0 < r)
  · intro _
    have hr' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  · intro _
    have hr' : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith

/-- Combined total positivity of order `3` for all three Eulerian-type families: the type `B`
Eulerian triangle, the `m`-Stirling Eulerian triangles (`1 ≤ m`), and the `r`-colored Eulerian
triangles (`2 ≤ r`), together with strict positivity of all admissible minors of order at most
`3`. -/
theorem corollary_4_2_eulerian_type_tp3 :
    (eulerianTriangleB.IsTotallyNonnegOfOrder 3 ∧
      ∀ ⦃s : ℕ⦄, s ≤ 3 → ∀ ⦃rows cols : Fin s → ℕ⦄,
        StrictMono rows → StrictMono cols → Matrix.IsAdmissibleMinor rows cols →
        0 < (eulerianTriangleB.submatrix rows cols).det) ∧
    (∀ {m : ℕ}, 1 ≤ m →
      (stirlingEulerianTriangle m).IsTotallyNonnegOfOrder 3 ∧
        ∀ ⦃s : ℕ⦄, s ≤ 3 → ∀ ⦃rows cols : Fin s → ℕ⦄,
          StrictMono rows → StrictMono cols → Matrix.IsAdmissibleMinor rows cols →
          0 < ((stirlingEulerianTriangle m).submatrix rows cols).det) ∧
    (∀ {r : ℕ}, 2 ≤ r →
      (coloredEulerianTriangle r).IsTotallyNonnegOfOrder 3 ∧
        ∀ ⦃s : ℕ⦄, s ≤ 3 → ∀ ⦃rows cols : Fin s → ℕ⦄,
          StrictMono rows → StrictMono cols → Matrix.IsAdmissibleMinor rows cols →
          0 < ((coloredEulerianTriangle r).submatrix rows cols).det) :=
  ⟨corollary_4_2_typeB_tp3, fun hm ↦ corollary_4_2_stirling_tp3 hm,
    fun hr ↦ corollary_4_2_colored_tp3 hr⟩

end Applications

end Papers.arxiv_2608_29224
