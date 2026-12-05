module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxi Mao, "Eulerian triangle is totally
   positive of order 3", arXiv:2608.29224, https://arxiv.org/abs/2608.29224. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_29224/README.md.
-/

public import PaperLib.Analysis.Interlacing.DifferentialRecurrence
public import PaperLib.Combinatorics.Enumerative.Touchard
public import Papers.arxiv_2608_29224.Defs

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Newton's Inequalities, Root Deletion, Real-Rootedness, and Order-2 Total Positivity

This module formalizes the remaining Section 2.2 results and the Section 3.1 order-2 total
positivity theorem of Jianxi Mao, *Eulerian triangle is totally positive of order 3*
(`arXiv:2608.29224`), all inside `namespace Papers.arxiv_2608_29224` and proved under standard
Lean axioms.

## Main declarations

* **Newton's inequalities**: `newton_inequality_cleared` and `newton_inequality_ratio`.
* **Lemma 2.6** (iterated root-deletion recurrence): `lemma_2_6_root_deletion`, `lemma_2_6_j0`,
  and `lemma_2_6_j1`.
* **Lemma 3.1** (negative real roots of Eulerian polynomials):
  `lemma_3_1_eulerianPoly_isNonposRealRooted`, `lemma_3_1_eulerianPoly_splits`,
  `lemma_3_1_eulerianPoly_roots_neg`, `lemma_3_1_eulerianPoly_mem_roots_neg`, and
  `lemma_3_1_eulerianPoly_factorization`.
* **Proposition 3.2** (total positivity of order 2 of the Eulerian triangle):
  `eulerianEntry_contiguous_two_pos`, `eulerianTriangle_contiguous_two_pos`, and
  `proposition_3_2_eulerianTriangle_tp2`.
-/

public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2608_29224

/-! ### 1. Newton's inequalities -/

section NewtonInequalities

private lemma choose_mul_choose_identity {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ n) :
    ((k + 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ) *
        ((n.choose (k - 1) : ℝ) * (n.choose (k + 1) : ℝ)) =
      (k : ℝ) * ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) ^ 2 := by
  have h1 : n.choose k * k = n.choose (k - 1) * (n - k + 1) := by
    have h := Nat.choose_succ_right_eq n (k - 1)
    have hk_sub : k - 1 + 1 = k := by omega
    have hn_sub : n - (k - 1) = n - k + 1 := by omega
    rw [hk_sub, hn_sub] at h
    exact h
  have h2 : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) :=
    Nat.choose_succ_right_eq n k
  have h1' : (n.choose k : ℝ) * (k : ℝ) =
      (n.choose (k - 1) : ℝ) * ((n - k + 1 : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h2' : (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
    exact_mod_cast h2
  calc
    ((k + 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ) *
        ((n.choose (k - 1) : ℝ) * (n.choose (k + 1) : ℝ))
      = ((n.choose (k - 1) : ℝ) * ((n - k + 1 : ℕ) : ℝ)) *
          ((n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by ring
    _ = ((n.choose k : ℝ) * (k : ℝ)) * ((n.choose k : ℝ) * ((n - k : ℕ) : ℝ)) := by
          rw [← h1', h2']
    _ = (k : ℝ) * ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) ^ 2 := by ring

/-- Cleared-denominator form of Newton's inequality for a real-rooted polynomial of degree at most
`n` with nonnegative coefficients up to degree `n`. -/
theorem newton_inequality_cleared {n k : ℕ} {p : ℝ[X]}
    (hdeg : p.degree ≤ n) (hnonneg : ∀ j ≤ n, 0 ≤ p.coeff j) (hsp : p.Splits)
    (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ n) :
    ((k + 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ) * p.coeff (k - 1) * p.coeff (k + 1) ≤
      (k : ℝ) * ((n - k : ℕ) : ℝ) * (p.coeff k) ^ 2 := by
  have hdiv := Polynomial.newton_inequality_div hdeg hnonneg hsp hk1 hk2
  have hc_sub : (0 : ℝ) < (n.choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n)
  have hc_cur : (0 : ℝ) < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have hc_add : (0 : ℝ) < (n.choose (k + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos hk2
  have hcross :
      p.coeff (k - 1) * p.coeff (k + 1) * (n.choose k : ℝ) ^ 2 ≤
        (p.coeff k) ^ 2 * ((n.choose (k - 1) : ℝ) * (n.choose (k + 1) : ℝ)) := by
    rw [div_mul_div_comm, div_pow,
      div_le_div_iff₀ (mul_pos hc_sub hc_add) (pow_pos hc_cur 2)] at hdiv
    exact hdiv
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have hknk_pos : (0 : ℝ) < (k : ℝ) * ((n - k : ℕ) : ℝ) := mul_pos hk_pos hnk_pos
  have hmul := mul_le_mul_of_nonneg_left hcross (le_of_lt hknk_pos)
  have hid := choose_mul_choose_identity hk1 hk2
  have hprod_pos : (0 : ℝ) < (n.choose (k - 1) : ℝ) * (n.choose (k + 1) : ℝ) :=
    mul_pos hc_sub hc_add
  have hscale :
      ((k + 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ) * p.coeff (k - 1) * p.coeff (k + 1) *
          ((n.choose (k - 1) : ℝ) * (n.choose (k + 1) : ℝ)) ≤
        (k : ℝ) * ((n - k : ℕ) : ℝ) * (p.coeff k) ^ 2 *
          ((n.choose (k - 1) : ℝ) * (n.choose (k + 1) : ℝ)) := by
    calc
      ((k + 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ) * p.coeff (k - 1) * p.coeff (k + 1) *
          ((n.choose (k - 1) : ℝ) * (n.choose (k + 1) : ℝ))
        = p.coeff (k - 1) * p.coeff (k + 1) *
            (((k + 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ) *
              ((n.choose (k - 1) : ℝ) * (n.choose (k + 1) : ℝ))) := by ring
      _ = p.coeff (k - 1) * p.coeff (k + 1) *
            ((k : ℝ) * ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) ^ 2) := by rw [hid]
      _ = (k : ℝ) * ((n - k : ℕ) : ℝ) *
            (p.coeff (k - 1) * p.coeff (k + 1) * (n.choose k : ℝ) ^ 2) := by ring
      _ ≤ (k : ℝ) * ((n - k : ℕ) : ℝ) *
            ((p.coeff k) ^ 2 * ((n.choose (k - 1) : ℝ) * (n.choose (k + 1) : ℝ))) := hmul
      _ = (k : ℝ) * ((n - k : ℕ) : ℝ) * (p.coeff k) ^ 2 *
            ((n.choose (k - 1) : ℝ) * (n.choose (k + 1) : ℝ)) := by ring
  exact le_of_mul_le_mul_right hscale hprod_pos

/-- Ratio form of Newton's inequality for a real-rooted polynomial of degree at most `n` with
nonnegative coefficients up to degree `n`:
`a_k^2 ≥ a_{k-1} a_{k+1} (1 + 1 / k) (1 + 1 / (n - k))`. -/
theorem newton_inequality_ratio {n k : ℕ} {p : ℝ[X]}
    (hdeg : p.degree ≤ n) (hnonneg : ∀ j ≤ n, 0 ≤ p.coeff j) (hsp : p.Splits)
    (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ n) :
    (p.coeff k) ^ 2 ≥
      p.coeff (k - 1) * p.coeff (k + 1) *
        (1 + 1 / (k : ℝ)) * (1 + 1 / ((n - k : ℕ) : ℝ)) := by
  have hcl := newton_inequality_cleared hdeg hnonneg hsp hk1 hk2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := ne_of_gt hnk_pos
  have h1 : (1 : ℝ) + 1 / (k : ℝ) = ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
    push_cast
    field_simp [hk_ne]
  have h2 : (1 : ℝ) + 1 / ((n - k : ℕ) : ℝ) = ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) := by
    push_cast
    field_simp [hnk_ne]
  change p.coeff (k - 1) * p.coeff (k + 1) *
      (1 + 1 / (k : ℝ)) * (1 + 1 / ((n - k : ℕ) : ℝ)) ≤ (p.coeff k) ^ 2
  rw [h1, h2]
  have hprod_pos : (0 : ℝ) < (k : ℝ) * ((n - k : ℕ) : ℝ) := mul_pos hk_pos hnk_pos
  have hrew :
      p.coeff (k - 1) * p.coeff (k + 1) *
          (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * (((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)) =
        (((k + 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ) * p.coeff (k - 1) * p.coeff (k + 1)) /
          ((k : ℝ) * ((n - k : ℕ) : ℝ)) := by
    ring
  rw [hrew, div_le_iff₀ hprod_pos]
  linarith

end NewtonInequalities

/-! ### 2. Iterated root-deletion recurrence -/

section RootDeletion

/-- Iterated root-deletion recurrence: for any commutative ring `R`, root parameters
`r : Fin n → R`, and `j : ℕ`,
`(j + 1) * G_{j+1}(x) = (n - j) * G_j(x) + (1 - x) * G_j'(x)`. -/
theorem lemma_2_6_root_deletion {R : Type*} [CommRing R] {n : ℕ} (r : Fin n → R) (j : ℕ) :
    Polynomial.C ((j + 1 : ℕ) : R) * Polynomial.rootDeletionSum r (j + 1) =
      Polynomial.C ((n - j : ℕ) : R) * Polynomial.rootDeletionSum r j +
        (1 - Polynomial.X) * (Polynomial.rootDeletionSum r j).derivative :=
  Polynomial.rootDeletionSum_succ_eq r j

/-- First-step (`j = 0`) specialization of the root-deletion recurrence:
`G_1(x) = n * f(x) + (1 - x) * f'(x)`. -/
theorem lemma_2_6_j0 {R : Type*} [CommRing R] {n : ℕ} (r : Fin n → R) :
    Polynomial.rootDeletionSum r 1 =
      Polynomial.C (n : R) * Polynomial.rootDeletionPoly r ∅ +
        (1 - Polynomial.X) * (Polynomial.rootDeletionPoly r ∅).derivative :=
  Polynomial.rootDeletionSum_one_eq r

/-- Second-step (`j = 1`) specialization of the root-deletion recurrence:
`2 * G_2(x) = (n - 1) * G_1(x) + (1 - x) * G_1'(x)`. -/
theorem lemma_2_6_j1 {R : Type*} [CommRing R] {n : ℕ} (r : Fin n → R) :
    Polynomial.C (2 : R) * Polynomial.rootDeletionSum r 2 =
      Polynomial.C ((n - 1 : ℕ) : R) * Polynomial.rootDeletionSum r 1 +
        (1 - Polynomial.X) * (Polynomial.rootDeletionSum r 1).derivative :=
  Polynomial.two_mul_rootDeletionSum_two_eq r

end RootDeletion

/-! ### 3. Real-rootedness and negative-root factorization of Eulerian polynomials -/

section EulerianRealRooted

/-- Every Eulerian polynomial `eulerianPoly n` has positive leading coefficient and only
nonpositive real roots, proved via the Liu–Wang differential-recurrence theorem. -/
theorem lemma_3_1_eulerianPoly_isNonposRealRooted (n : ℕ) :
    (eulerianPoly n).IsNonposRealRooted := by
  refine Polynomial.isNonposRealRooted_of_differentialRecurrence
    (P := eulerianPoly) (a := fun m ↦ (m : ℝ)) (b := fun _ ↦ (1 : ℝ))
    (c := fun _ ↦ (-1 : ℝ)) (d := fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_ ?_ ?_ n
  · rw [eulerianPoly_zero]
    exact Polynomial.Splits.of_natDegree_le_one (by simp)
  · intro m k
    rw [coeff_eulerianPoly, eulerianEntry_apply]
    exact Nat.cast_nonneg _
  · intro m
    simp [natDegree_eulerianPoly]
  · intro m
    rw [eulerianPoly_recurrence m]
    simp only [map_neg, map_one]
    ring
  · intro _
    norm_num
  · intro _
    norm_num

/-- Every Eulerian polynomial `eulerianPoly n` splits over `ℝ`. -/
theorem lemma_3_1_eulerianPoly_splits (n : ℕ) : (eulerianPoly n).Splits :=
  (lemma_3_1_eulerianPoly_isNonposRealRooted n).splits

/-- Every real root of `eulerianPoly n` is strictly negative (holding vacuously for `n = 0` and
for all `n ≥ 1`, since `eulerianPoly n` evaluates to `1` at `0`). -/
theorem lemma_3_1_eulerianPoly_roots_neg (n : ℕ) {x : ℝ}
    (hx : (eulerianPoly n).eval x = 0) : x < 0 := by
  have hNRR := lemma_3_1_eulerianPoly_isNonposRealRooted n
  have hmem : x ∈ (eulerianPoly n).roots := (Polynomial.mem_roots hNRR.ne_zero).mpr hx
  have hle : x ≤ 0 := hNRR.root_le_zero hmem
  have hne : x ≠ 0 := by
    intro h0
    subst h0
    rw [eval_zero_eulerianPoly] at hx
    exact one_ne_zero hx
  exact lt_of_le_of_ne hle hne

/-- Multiset-roots version of negative real-rootedness of `eulerianPoly n`: every element of
`(eulerianPoly n).roots` is strictly negative. -/
theorem lemma_3_1_eulerianPoly_mem_roots_neg (n : ℕ) {r : ℝ}
    (hr : r ∈ (eulerianPoly n).roots) : r < 0 :=
  lemma_3_1_eulerianPoly_roots_neg n (Polynomial.isRoot_of_mem_roots hr)

/-- Positive-parameter linear factorization of `eulerianPoly n`:
`A_n(x) = ∏_{i : Fin n} (1 + r_i x)` with `r_i > 0` for all `i`. -/
theorem lemma_3_1_eulerianPoly_factorization (n : ℕ) :
    ∃ r : Fin n → ℝ, (∀ i, 0 < r i) ∧
      eulerianPoly n = ∏ i : Fin n, (1 + Polynomial.C (r i) * Polynomial.X) := by
  obtain ⟨r, hr, hfac⟩ :=
    Polynomial.exists_pos_factors_of_isNonposRealRooted_eval_zero_one
      (lemma_3_1_eulerianPoly_isNonposRealRooted n) (eval_zero_eulerianPoly n)
  let e : Fin n ≃ Fin (eulerianPoly n).natDegree := finCongr (natDegree_eulerianPoly n).symm
  refine ⟨fun i ↦ r (e i), fun i ↦ hr (e i), ?_⟩
  exact hfac.trans
    (Fintype.prod_equiv e (fun i ↦ 1 + Polynomial.C (r (e i)) * Polynomial.X)
      (fun j ↦ 1 + Polynomial.C (r j) * Polynomial.X) fun _ ↦ rfl).symm

end EulerianRealRooted

/-! ### 4. Total positivity of order 2 of the Eulerian triangle -/

section OrderTwoPositivity

/-- Strict positivity of every admissible contiguous `2 × 2` Eulerian minor
`A(n, k) A(n + 1, k + 1) - A(n, k + 1) A(n + 1, k) > 0` for `0 ≤ k ≤ n`. -/
theorem eulerianEntry_contiguous_two_pos {n k : ℕ} (hk : k ≤ n) :
    0 < eulerianEntry n k * eulerianEntry (n + 1) (k + 1) -
      eulerianEntry n (k + 1) * eulerianEntry (n + 1) k := by
  by_cases hk0 : k = 0
  · subst hk0
    rw [eulerianEntry_zero_right, eulerianEntry_zero_right, one_mul, mul_one,
      eulerianEntry_recurrence n 0, eulerianEntry_zero_right, mul_one]
    have hnonneg : 0 ≤ eulerianEntry n 1 := by
      rw [eulerianEntry_apply]
      exact Nat.cast_nonneg _
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    push_cast at hn_pos ⊢
    linarith
  · by_cases hkn : k = n
    · subst hkn
      rw [eulerianEntry_self, eulerianEntry_self,
        eulerianEntry_eq_zero_of_lt (Nat.lt_succ_self _)]
      norm_num
    · have hk1 : 1 ≤ k := by omega
      have hk2 : k + 1 ≤ n := by omega
      have hdeg : (eulerianPoly n).degree ≤ (n : WithBot ℕ) :=
        Polynomial.degree_le_natDegree.trans (by rw [natDegree_eulerianPoly])
      have hnonneg : ∀ j ≤ n, 0 ≤ (eulerianPoly n).coeff j := by
        intro j _
        rw [coeff_eulerianPoly, eulerianEntry_apply]
        exact Nat.cast_nonneg _
      have hnewt := newton_inequality_cleared hdeg hnonneg (lemma_3_1_eulerianPoly_splits n)
        hk1 hk2
      simp only [coeff_eulerianPoly] at hnewt
      have hratio_lt :
          ((n - k + 2 : ℕ) : ℝ) * ((k : ℝ) * ((n - k : ℕ) : ℝ)) <
            ((n - k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ)) := by
        set m : ℕ := n - k with hm_def
        have hm1 : 1 ≤ m := by omega
        have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hcast1 : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
        have hcast2 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        have hcast3 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast1, hcast2, hcast3]
        nlinarith
      have hA_prev_pos : 0 < eulerianEntry n (k - 1) := eulerianEntry_pos (by omega)
      have hA_cur_pos : 0 < eulerianEntry n k := eulerianEntry_pos hk
      have hA_next_pos : 0 < eulerianEntry n (k + 1) := eulerianEntry_pos hk2
      have hprodA_pos : 0 < eulerianEntry n (k - 1) * eulerianEntry n (k + 1) :=
        mul_pos hA_prev_pos hA_next_pos
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
      have hnk1_pos : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := by positivity
      have hknk_pos : (0 : ℝ) < (k : ℝ) * ((n - k : ℕ) : ℝ) := mul_pos hk_pos hnk_pos
      have hstep1 :
          ((n - k + 2 : ℕ) : ℝ) * ((k : ℝ) * ((n - k : ℕ) : ℝ)) *
              (eulerianEntry n (k - 1) * eulerianEntry n (k + 1)) <
            ((n - k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ)) *
              (eulerianEntry n (k - 1) * eulerianEntry n (k + 1)) :=
        mul_lt_mul_of_pos_right hratio_lt hprodA_pos
      have hstep2 :
          ((n - k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * ((n - k + 1 : ℕ) : ℝ)) *
              (eulerianEntry n (k - 1) * eulerianEntry n (k + 1)) ≤
            ((n - k + 1 : ℕ) : ℝ) * ((k : ℝ) * ((n - k : ℕ) : ℝ) * (eulerianEntry n k) ^ 2) := by
        have h := mul_le_mul_of_nonneg_left hnewt (le_of_lt hnk1_pos)
        linarith
      have hstrict_scaled :
          ((k : ℝ) * ((n - k : ℕ) : ℝ)) *
              (((n - k + 2 : ℕ) : ℝ) * eulerianEntry n (k - 1) * eulerianEntry n (k + 1)) <
            ((k : ℝ) * ((n - k : ℕ) : ℝ)) *
              (((n - k + 1 : ℕ) : ℝ) * (eulerianEntry n k) ^ 2) := by
        linarith
      have hstrict :
          ((n - k + 2 : ℕ) : ℝ) * eulerianEntry n (k - 1) * eulerianEntry n (k + 1) <
            ((n - k + 1 : ℕ) : ℝ) * (eulerianEntry n k) ^ 2 :=
        lt_of_mul_lt_mul_left hstrict_scaled (le_of_lt hknk_pos)
      have hrec1 := eulerianEntry_recurrence n k
      have hrec2 := eulerianEntry_recurrence_of_pos n hk1
      have hsub : n + 2 - k = n - k + 2 := by omega
      rw [hsub] at hrec2
      have hexpand :
          eulerianEntry n k * eulerianEntry (n + 1) (k + 1) -
              eulerianEntry n (k + 1) * eulerianEntry (n + 1) k =
            eulerianEntry n k * eulerianEntry n (k + 1) +
              ((n - k + 1 : ℕ) : ℝ) * (eulerianEntry n k) ^ 2 -
              ((n - k + 2 : ℕ) : ℝ) * eulerianEntry n (k - 1) * eulerianEntry n (k + 1) := by
        rw [hrec1, hrec2]
        have hk_cast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hk_cast]
        ring
      rw [hexpand]
      have hprod_cur_next : 0 < eulerianEntry n k * eulerianEntry n (k + 1) :=
        mul_pos hA_cur_pos hA_next_pos
      linarith

/-- Matrix-determinant form of strict positivity for contiguous `2 × 2` admissible minors of the
Eulerian triangle. -/
theorem eulerianTriangle_contiguous_two_pos {n k : ℕ} (hk : k ≤ n) :
    0 < (eulerianTriangle.submatrix
      (fun a : Fin 2 ↦ n + a.1) (fun b : Fin 2 ↦ k + b.1)).det := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, eulerianTriangle_apply, Fin.val_zero, Fin.val_one, add_zero]
  exact eulerianEntry_contiguous_two_pos hk

/-- The Eulerian triangle is totally nonnegative of order `2`, and every admissible minor of order
at most `2` is strictly positive. -/
theorem proposition_3_2_eulerianTriangle_tp2 :
    eulerianTriangle.IsTotallyNonnegOfOrder 2 ∧
      ∀ ⦃s : ℕ⦄, s ≤ 2 → ∀ ⦃rows cols : Fin s → ℕ⦄,
        StrictMono rows → StrictMono cols → Matrix.IsAdmissibleMinor rows cols →
        0 < (eulerianTriangle.submatrix rows cols).det := by
  have h := theorem_2_5_structural_fekete_nat (r := 2) isLowerTriangular_eulerianTriangle ?_
  · exact ⟨h.2, h.1⟩
  · intro s hs1 hs2 n₀ k₀ hk
    have hs_cases : s = 1 ∨ s = 2 := by omega
    rcases hs_cases with rfl | rfl
    · rw [Matrix.det_fin_one]
      simp only [Matrix.submatrix_apply, eulerianTriangle_apply, Fin.val_zero, add_zero]
      exact eulerianEntry_pos hk
    · exact eulerianTriangle_contiguous_two_pos hk

end OrderTwoPositivity

end Papers.arxiv_2608_29224
