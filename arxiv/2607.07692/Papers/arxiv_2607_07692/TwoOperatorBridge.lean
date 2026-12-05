module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Arnal, F. Casas, J. L. Ruiz-Benito,
   "Error bounds for the truncated Baker--Campbell--Hausdorff and Zassenhaus formulas in unitary
   problems", arXiv:2607.07692 (v1), https://arxiv.org/abs/2607.07692. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07692.BCHTwoOperators
public import Papers.arxiv_2607_07692.LieExpressions
public import Papers.arxiv_2607_07692.MultiOperatorBCH

import all Papers.arxiv_2607_07692.BCHTwoOperators
import all Papers.arxiv_2607_07692.MultiOperatorBCH

import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-!
# Two-Operator Specialization of Theorem 2 and Leading Error Term

This module formalizes the `N = 2` reduction from Theorem 2 to Theorem 1 (`BBCHZ.tex:676-685`)
and the leading-term sharpening of Corollary 1 (`BBCHZ.tex:521-528`) from `arXiv:2607.07692v1`:

1. Proves that evaluating the `N`-operator BCH polynomials, truncations, derivatives, and
   residuals at `![B, A]` recovers `bchPhi`, `bchTrunc`, `bchTruncDeriv`, and `bchResidual`,
   deriving Theorem 1 (`bch_general_bound_of_multi`) directly from Theorem 2
   (`multi_bch_two_operators_bound`).
2. Isolates the unflattened leading error coefficient `C_{m+1}^[m](A, B) = bchLeadingCoeff m A B`
   at order `t ^ (m + 1)` in Corollary 1 (`bch_polynomial_bound_with_leading`).

## Main declarations

* `Papers.arxiv_2607_07692.multiBchPhi_pair_eq_bchPhi`,
  `Papers.arxiv_2607_07692.multiBchTrunc_pair_eq_bchTrunc`,
  `Papers.arxiv_2607_07692.multiBchTruncDeriv_pair_eq_bchTruncDeriv`,
  `Papers.arxiv_2607_07692.multiBchResidual_pair_eq_bchResidual`.
* `Papers.arxiv_2607_07692.bch_general_bound_of_multi`: Theorem 1 derived from Theorem 2.
* `Papers.arxiv_2607_07692.bch_polynomial_bound_with_leading`: Corollary 1 isolating
  `C_{m+1}^[m](A, B)`.

## Source correspondence

* `BBCHZ.tex:521-528` (leading term `C_{m+1}^[m]` of Corollary 1) and
  `BBCHZ.tex:676-685` (`N = 2` reduction of Theorem 2 to Theorem 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07692

open NormedSpace MeasureTheory intervalIntegral
open scoped Nat Interval

section TwoOperatorMultiBridge

private theorem sum_flatMap_eq_sum_map_sum {α M : Type*} [AddCommMonoid M]
    (l : List α) (g : α → List M) :
    (l.flatMap g).sum = (l.map fun x => (g x).sum).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [List.flatMap_cons, List.sum_append, ih]

private theorem list_range'_sum_eq_range {M : Type*} [AddCommMonoid M]
    (j N : ℕ) (hjN : j ≤ N) (f : ℕ → M) :
    ((List.range' 1 j).map f).sum =
      ∑ i ∈ Finset.range (N + 1), if 1 ≤ i ∧ i ≤ j then f i else 0 := by
  induction j with
  | zero =>
    simp only [List.range'_zero, List.map_nil, List.sum_nil]
    exact (Finset.sum_eq_zero fun x _ => ite_eq_right (by omega)).symm
  | succ j ih =>
    have hcat : List.range' 1 (j + 1) = List.range' 1 j ++ [j + 1] := by
      simpa [Nat.add_comm 1 j] using (@List.range'_append 1 j 1 1).symm
    rw [hcat, List.map_append, List.sum_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hsplit : ∀ i ∈ Finset.range (N + 1),
        (if 1 ≤ i ∧ i ≤ j + 1 then f i else 0) =
          (if 1 ≤ i ∧ i ≤ j then f i else 0) + (if i = j + 1 then f (j + 1) else 0) := by
      intro i _
      rcases eq_or_ne i (j + 1) with rfl | hne
      · simp
      · have hle : (i ≤ j + 1) ↔ (i ≤ j) := by omega
        simp [hle, hne]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
      Finset.sum_ite_eq' (Finset.range (N + 1)) (j + 1),
      ite_eq_left_iff.mpr fun h => absurd (Finset.mem_range.mpr (by omega)) h]

private theorem multiC_pair_eq {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    {j : ℕ} (hj : 1 ≤ j) (A B : 𝒜) :
    multiC ![B, A] j = ((1 : ℝ) / (j ! : ℝ)) • adPow A j B := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [multiC_succ_succ]
  have hfin : (Fin.init ![B, A] : Fin 1 → 𝒜) = ![B] := by
    ext i; fin_cases i; rfl
  rw [Finset.sum_eq_single (k + 1)]
  · simp [hfin, multiC_one_len]
  · intro r hr hne
    rw [Finset.mem_range] at hr
    simp [hfin, multiC_one_len, show k + 1 - r ≠ 0 by omega]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)))).elim

private theorem bchAllTuples_one_eq {j r : ℕ} (hr : r < j) :
    bchAllTuples j 1 (r + 1) = [ [r + 1] ] := by
  rw [bchAllTuples_succ]
  have hsplit : List.range' 1 j =
      List.range' 1 r ++ [r + 1] ++ List.range' (r + 2) (j - (r + 1)) := by
    have h1 := (@List.range'_append 1 r (j - r) 1).symm
    have h2 := (@List.range'_append (r + 1) 1 (j - r - 1) 1).symm
    rw [show 1 + 1 * r = r + 1 by ring, show r + (j - r) = j by omega] at h1
    rw [show r + 1 + 1 * 1 = r + 2 by ring, show 1 + (j - r - 1) = j - r by omega,
      List.range'_one] at h2
    rw [h1, h2, ← List.append_assoc, Nat.sub_sub]
  rw [hsplit, List.flatMap_append, List.flatMap_append]
  have hempty0 : ∀ S : ℕ, 1 ≤ S → bchAllTuples j 0 S = [] := by
    intro S hS
    rw [List.eq_nil_iff_forall_not_mem]
    intro is his
    rw [mem_bchAllTuples] at his
    obtain rfl := List.length_eq_zero_iff.mp his.1
    simp at his
    omega
  have hempty1 : ((List.range' 1 r).flatMap fun i =>
      if i ≤ r + 1 then (bchAllTuples j 0 (r + 1 - i)).map (i :: ·) else []) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    simp only [List.mem_flatMap, List.mem_range'_1]
    rintro is ⟨i, ⟨_, hir⟩, his⟩
    by_cases hle : i ≤ r + 1
    · rw [ite_eq_left hle, hempty0 (r + 1 - i) (by omega)] at his
      simp at his
    · rw [ite_eq_right hle] at his
      simp at his
  have hempty2 : ((List.range' (r + 2) (j - (r + 1))).flatMap fun i =>
      if i ≤ r + 1 then (bchAllTuples j 0 (r + 1 - i)).map (i :: ·) else []) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    simp only [List.mem_flatMap, List.mem_range'_1]
    rintro is ⟨i, ⟨hir, _⟩, his⟩
    rw [ite_eq_right (by omega)] at his
    simp at his
  rw [hempty1, hempty2, List.nil_append, List.append_nil]
  simp [bchAllTuples_self (by omega : 1 ≤ j) 0]

private theorem eval_iterCommPolyExpr_pair {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (j : ℕ) (Φ : ℕ → 𝒜) (A B : 𝒜)
    (hΦ : ∀ i, 1 ≤ i → i ≤ j → multiBchPhi ![B, A] i = Φ i) :
    ∀ k r : ℕ,
      evalMultiLieList (iterCommPolyExpr (truncExprF j (multiBchPhiExpr 2))
        (truncExprG j (multiBchPhiExpr 2)) k r) ![B, A] =
      ((bchAllTuples j (k + 1) (r + 1)).map fun is =>
        (is.getLastD 0 : ℝ) • bchNestedAd Φ is).sum
  | 0, r => by
    rw [iterCommPolyExpr, truncExprG]
    by_cases hr : r < j
    · simp [hr, eval_smulMultiLieList, ← multiBchPhi_apply, hΦ (r + 1) (by omega) hr,
        bchAllTuples_one_eq hr, bchNestedAd]
    · have hempty : bchAllTuples j 1 (r + 1) = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro is his
        rw [mem_bchAllTuples] at his
        rcases List.length_eq_one_iff.mp his.1 with ⟨a, rfl⟩
        have ha := his.2.1 a List.mem_cons_self
        simp at his
        omega
      simp [hr, evalMultiLieList_def, hempty]
  | k + 1, r => by
    rw [iterCommPolyExpr, eval_commPolyCoeffExpr, bchAllTuples_succ,
      List.map_flatMap, sum_flatMap_eq_sum_map_sum]
    have hcomm_list : ∀ (i : ℕ) (ts : List (List ℕ)),
        (∀ tl ∈ ts, tl ≠ []) →
        Φ i * (ts.map fun tl => (tl.getLastD 0 : ℝ) • bchNestedAd Φ tl).sum -
          (ts.map fun tl => (tl.getLastD 0 : ℝ) • bchNestedAd Φ tl).sum * Φ i =
        ((ts.map (i :: ·)).map fun is =>
          (is.getLastD 0 : ℝ) • bchNestedAd Φ is).sum := by
      intro i ts hne
      induction ts with
      | nil => simp
      | cons tl rest ih =>
        have htl := hne tl List.mem_cons_self
        obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil htl
        simp only [List.map_cons, List.sum_cons, List.getLastD_cons, mul_add, add_mul]
        rw [← sub_add_sub_comm, ih fun u hu => hne u (List.mem_cons_of_mem _ hu)]
        change Φ i * ((bs.getLastD b : ℝ) • bchNestedAd Φ (b :: bs)) -
            ((bs.getLastD b : ℝ) • bchNestedAd Φ (b :: bs)) * Φ i + _ =
          (bs.getLastD b : ℝ) • (Φ i * bchNestedAd Φ (b :: bs) - bchNestedAd Φ (b :: bs) * Φ i) + _
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
    let M := max j (r + 1)
    rw [list_range'_sum_eq_range j M (le_max_left j (r + 1))]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ M + 1))
      (fun i _ hnot => by
        rw [Finset.mem_range] at hnot
        rcases eq_or_ne i (r + 1) with rfl | hne
        · simp [bchAllTuples_eq_nil_of_lt (by omega : 0 < k + 1)]
        · have hlt : ¬(i ≤ r + 1) := by omega
          simp [hlt])]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hir : i ≤ r + 1 := by omega
    by_cases hij : 1 ≤ i ∧ i ≤ j
    · simp only [hij.1, hij.2, and_self, ↓reduceIte, hir, truncExprF, ← multiBchPhi_apply,
        hΦ i hij.1 hij.2, eval_iterCommPolyExpr_pair j Φ A B hΦ k (r - i),
        show r - i + 1 = r + 1 - i by omega]
      exact hcomm_list i (bchAllTuples j (k + 1) (r + 1 - i)) fun tl htl => by
        rw [mem_bchAllTuples] at htl
        exact List.ne_nil_of_length_pos (by omega)
    · simp [hij, truncExprF, evalMultiLieList_def]

/-- For two operators `![B, A]`, the `N`-operator BCH polynomial `multiBchPhi ![B, A] n` coincides
with `bchPhi n A B` for all `n`. -/
theorem multiBchPhi_pair_eq_bchPhi {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (n : ℕ) (A B : 𝒜) :
    multiBchPhi ![B, A] n = bchPhi n A B := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
    · obtain rfl : n = 0 := by omega
      have h0 : multiBchPhiExpr 2 0 = [] := by decide
      rw [multiBchPhi_apply, h0, evalMultiLieList_def]
      simp
    · have hrec := multiBchPhi_recurrence ![B, A] 0
      rw [eval_bchNonlinExpr, multiC_zero_deg, Fin.sum_univ_two] at hrec
      simpa [add_comm] using hrec
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hj1 : 1 ≤ j := by omega
      have hrec := multiBchPhi_recurrence ![B, A] j
      rw [multiC_pair_eq hj1, eval_bchNonlinExpr] at hrec
      have hnonlin :
          (∑ k ∈ Finset.range j,
            if 1 ≤ k then (1 / ((k + 1)! : ℝ)) •
              evalMultiLieList (iterCommPolyExpr (truncExprF j (multiBchPhiExpr 2))
                (truncExprG j (multiBchPhiExpr 2)) k j) ![B, A]
            else 0) =
          bchNonlinearF (j + 1) (fun i => bchPhi i A B) := by
        rw [bchNonlinearF_def, Nat.add_sub_cancel]
        have hbij : (∑ k ∈ Finset.range j,
              if 1 ≤ k then (1 / ((k + 1)! : ℝ)) •
                evalMultiLieList (iterCommPolyExpr (truncExprF j (multiBchPhiExpr 2))
                  (truncExprG j (multiBchPhiExpr 2)) k j) ![B, A]
              else 0) =
            ∑ ℓ ∈ Finset.Icc 2 j, (1 / (ℓ ! : ℝ)) •
              evalMultiLieList (iterCommPolyExpr (truncExprF j (multiBchPhiExpr 2))
                (truncExprG j (multiBchPhiExpr 2)) (ℓ - 1) j) ![B, A] := by
          rw [show Finset.range j = insert 0 (Finset.Icc 1 (j - 1)) by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
            Finset.sum_insert (by simp)]
          simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_add]
          refine Finset.sum_bij (fun k _ => k + 1)
            (fun k hk => by rw [Finset.mem_Icc] at hk ⊢; omega)
            (fun _ _ _ _ h => by omega)
            (fun ℓ hℓ => ⟨ℓ - 1, by rw [Finset.mem_Icc] at hℓ ⊢; omega, by
              rw [Finset.mem_Icc] at hℓ; omega⟩)
            (fun k hk => by rw [Finset.mem_Icc] at hk; simp [hk.1])
        rw [hbij]
        refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        rw [Finset.mem_Icc] at hℓ
        rw [eval_iterCommPolyExpr_pair j (fun i => bchPhi i A B) A B
          (fun i _ hij => ih i (by omega)) (ℓ - 1) j, show ℓ - 1 + 1 = ℓ by omega,
          sum_bchTuples_eq_sum_bchAllTuples]
      rw [hnonlin] at hrec
      have had := adPow_eq_bchPhi_add_bchNonlinearF (n := j + 1) hn2 A B
      rw [Nat.add_sub_cancel] at had
      have hsmul : ((j + 1 : ℕ) : ℝ) • multiBchPhi ![B, A] (j + 1) =
          ((j + 1 : ℕ) : ℝ) • bchPhi (j + 1) A B := by
        rw [hrec, had]; abel
      have hj0 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      exact (smul_right_inj hj0).mp hsmul

/-- For two operators `![B, A]`, `multiBchTrunc m t ![B, A]` equals `bchTrunc m t A B`. -/
theorem multiBchTrunc_pair_eq_bchTrunc {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (m : ℕ) (t : ℝ) (A B : 𝒜) :
    multiBchTrunc m t ![B, A] = bchTrunc m t A B := by
  rw [multiBchTrunc_apply, bchTrunc_def]
  exact Finset.sum_congr rfl fun j _ => by rw [multiBchPhi_pair_eq_bchPhi]

/-- For two operators `![B, A]`, `multiBchTruncDeriv m t ![B, A]` equals `bchTruncDeriv m t A B`. -/
theorem multiBchTruncDeriv_pair_eq_bchTruncDeriv {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (m : ℕ) (t : ℝ) (A B : 𝒜) :
    multiBchTruncDeriv m t ![B, A] = bchTruncDeriv m t A B := by
  rw [multiBchTruncDeriv_apply, bchTruncDeriv_def]
  exact Finset.sum_congr rfl fun j _ => by rw [multiBchPhi_pair_eq_bchPhi]

/-- For two operators `![B, A]` and `1 ≤ m`, `multiBchResidual m s ![B, A]` equals
`bchResidual m s A B`. -/
theorem multiBchResidual_pair_eq_bchResidual {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    {m : ℕ} (hm : 1 ≤ m) (s : ℝ) (A B : 𝒜) :
    multiBchResidual m s ![B, A] = bchResidual m s A B := by
  rw [multiBchResidual_apply, bchResidual_def,
    multiBchTrunc_pair_eq_bchTrunc, multiBchTruncDeriv_pair_eq_bchTruncDeriv]
  have hrange : Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hL : (∑ k ∈ Finset.range m, s ^ k • multiC ![B, A] k) =
      (B + A) + ∑ k ∈ Finset.Icc 1 (m - 1), s ^ k • multiC ![B, A] k := by
    rw [hrange, Finset.sum_insert (by simp)]
    simp [multiC_zero_deg, Fin.sum_univ_two]
  have hR : (A + ∑ k ∈ Finset.range m, (s ^ k / (k ! : ℝ)) • adPow A k B) =
      (B + A) + ∑ k ∈ Finset.Icc 1 (m - 1), s ^ k • multiC ![B, A] k := by
    rw [hrange, Finset.sum_insert (by simp)]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, adPow_zero]
    rw [add_comm B A, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun (k : ℕ) hk => ?_
    rw [multiC_pair_eq (j := k) (Finset.mem_Icc.mp hk).1, smul_smul, div_eq_mul_inv, one_div]
  rw [hL, hR]

/-- **Theorem 1 derived from
Theorem 2 (`multi_bch_two_operators_bound`)**: integral remainder bound for
`‖exp (t • A) * exp (t • B) - exp (bchTrunc m t A B)‖` (`m ≥ 2`). -/
theorem bch_general_bound_of_multi {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {m : ℕ} (hm : 2 ≤ m) {A B : 𝒜}
    (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • A) * exp (t • B) - exp (bchTrunc m t A B)‖ ≤
      (∫ s in (0 : ℝ)..t, ‖bchResidual m s A B‖) +
        (t ^ (m + 1) / ((m + 1)! : ℝ)) * ‖adPow A m B‖ +
        (1 / (m ! : ℝ)) *
          ∫ s in (0 : ℝ)..t, ‖adPow (bchTrunc m s A B) (m - 1) (bchTruncDeriv m s A B)‖ := by
  have h := multi_bch_two_operators_bound hA hB hm ht
  simpa only [multiBchTrunc_pair_eq_bchTrunc, multiBchTruncDeriv_pair_eq_bchTruncDeriv,
    multiBchResidual_pair_eq_bchResidual (by omega : 1 ≤ m)] using h

/-- **Sharpened Corollary 1 (`BBCHZ.tex:521-528`)**: isolates the unflattened leading error
coefficient `C_{m+1}^[m](A, B) = bchLeadingCoeff m A B` at `t ^ (m + 1)` in the polynomial BCH
bound (`m ≥ 2`). -/
theorem bch_polynomial_bound_with_leading {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {m : ℕ} (hm : 2 ≤ m) {A B : 𝒜}
    (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • A) * exp (t • B) - exp (bchTrunc m t A B)‖ ≤
      t ^ (m + 1) * bchLeadingCoeff m A B +
        ∑ j ∈ Finset.Icc (m + 2) (m ^ 2 - 1), t ^ j * bchBoundCoeff m j A B := by
  refine (bch_refined_polynomial_bound hm hA hB ht).trans ?_
  have hexp : ∀ j : ℕ, t ^ j * evalBinaryPolyNormComb (bchPolyNormCoeffList m j) A B =
      (if j ≤ (m - 1) * m - 1 then (t ^ j / (j : ℝ)) * ‖bchCoeffR m (j - 1) A B‖ else 0) +
      (if j = m + 1 then (t ^ (m + 1) / ((m + 1)! : ℝ)) * ‖adPow A m B‖ else 0) +
      (1 / (m ! : ℝ)) * ((t ^ j / (j : ℝ)) * ‖bchCoeffF m (m - 1) (j - 1) A B‖) := by
    intro j
    rw [bchPolyNormCoeffList_def, evalBinaryPolyNormComb_def]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_add]
    have h1 : t ^ j * (((1 / (j : ℚ) : ℚ) : ℝ) *
        ‖evalBinaryLieList (if j ≤ (m - 1) * m - 1 then
          bchCoeffRExpr m (j - 1) else []) A B‖) =
        if j ≤ (m - 1) * m - 1 then (t ^ j / (j : ℝ)) * ‖bchCoeffR m (j - 1) A B‖ else 0 := by
      split_ifs
      · rw [evalBinaryLieList_bchCoeffRExpr]; push_cast; ring
      · simp [evalBinaryLieList_def]
    have h2 : t ^ j * (((1 / ((m + 1)! : ℚ) : ℚ) : ℝ) * ‖evalBinaryLieList (if j = m + 1 then
          [(1, BinaryLieExpr.adPowExpr m .genA .genB)] else []) A B‖) =
        if j = m + 1 then (t ^ (m + 1) / ((m + 1)! : ℝ)) * ‖adPow A m B‖ else 0 := by
      split_ifs with hje
      · subst hje; simp [evalBinaryLieList_def, div_eq_mul_inv, mul_assoc]
      · simp [evalBinaryLieList_def]
    have h3 : t ^ j * (((1 / ((m ! : ℚ) * (j : ℚ)) : ℚ) : ℝ) * ‖evalBinaryLieList
          (bchCoeffFExpr m (m - 1) (j - 1)) A B‖) =
        (1 / (m ! : ℝ)) * ((t ^ j / (j : ℝ)) * ‖bchCoeffF m (m - 1) (j - 1) A B‖) := by
      rw [evalBinaryLieList_bchCoeffFExpr]; push_cast; ring
    rw [h1, h2, h3, add_assoc]
  have hsum : (∑ j ∈ Finset.Icc (m + 1) ((m - 1) * m - 1),
        (t ^ j / (j : ℝ)) * ‖bchCoeffR m (j - 1) A B‖) +
      (t ^ (m + 1) / ((m + 1)! : ℝ)) * ‖adPow A m B‖ +
      (1 / (m ! : ℝ)) * ∑ j ∈ Finset.Icc (m + 1) (m ^ 2 - 1),
        (t ^ j / (j : ℝ)) * ‖bchCoeffF m (m - 1) (j - 1) A B‖ =
      ∑ j ∈ Finset.Icc (m + 1) (m ^ 2 - 1),
        t ^ j * evalBinaryPolyNormComb (bchPolyNormCoeffList m j) A B := by
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1; congr 1
    · have hsub : Finset.Icc (m + 1) ((m - 1) * m - 1) ⊆ Finset.Icc (m + 1) (m ^ 2 - 1) :=
        Finset.Icc_subset_Icc_right (by
          have : (m - 1) * m ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right m (Nat.sub_le m 1)
          omega)
      rw [← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun j hj => by rw [Finset.mem_Icc] at hj; simp [hj.2]
      · intro j hj1 hjnot; rw [Finset.mem_Icc] at hj1
        simp only [Finset.mem_Icc, hj1.1, true_and] at hjnot; simp [hjnot]
    · have hm_mem : m + 1 ∈ Finset.Icc (m + 1) (m ^ 2 - 1) := by
        rw [Finset.mem_Icc]; have : m + 2 ≤ m ^ 2 := by nlinarith
        exact ⟨le_rfl, by omega⟩
      rw [Finset.sum_ite_eq' (Finset.Icc (m + 1) (m ^ 2 - 1)) (m + 1)
        (fun _ => (t ^ (m + 1) / ((m + 1)! : ℝ)) * ‖adPow A m B‖),
        ite_eq_left_iff.mpr fun h => absurd hm_mem h]
  have hIcc : Finset.Icc (m + 1) (m ^ 2 - 1) =
      insert (m + 1) (Finset.Icc (m + 2) (m ^ 2 - 1)) := by
    have : m + 2 ≤ m ^ 2 := by nlinarith
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsum, hIcc, Finset.sum_insert (by simp), evalBinaryPolyNormComb_leading hm A B]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_)
  rw [Finset.mem_Icc] at hj
  rw [bchBoundCoeff_def, bchBoundCoeffList_def]
  exact mul_le_mul_of_nonneg_left
    (evalBinaryPolyNormComb_le_flatten _
      (fun b hb => (bchPolyNormCoeffList_mem (by omega) b hb).1) A B)
    (pow_nonneg ht j)

end TwoOperatorMultiBridge

end Papers.arxiv_2607_07692
