module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Xiong, "Sharp Euler-factor positivity
   for the BG-rank-refined five-core crank", arXiv:2610.28186v1, https://arxiv.org/abs/2610.28186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28186.Defs
public import Papers.arxiv_2610_28186.SeriesTools
public import Papers.arxiv_2610_28186.AbacusCoordinates
public import Papers.arxiv_2610_28186.FayersAction
public import Papers.arxiv_2610_28186.LatticeFactorization
public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reciprocity, BG-Rank Support, Affine Quotient Symmetries, and Cumulative Crank Inequalities

Formalization of Sections 11.1, 11.2 (for the quotient polynomials $H_{n, j}$), and 11.3 of
`arXiv:2610.28186`:

- **Section 11.1 (Reciprocity and BG-rank support)**:
  - Corollary `cor:reciprocity` (`eq:reciprocity`, `eq:total-mass`): palindromic reciprocity
    $H_{n, j}(z) = H_{n, j}(z^{-1})$ and total mass $H_{n, j}(1) = p_j(5n + 4) / 5$ with exact
    divisibility $5 \mid p_j(5n + 4)$.
  - Corollary `cor:admissible` (`eq:BG-support`, `eq:mass-pairs`): exact support criterion
    $H_{n, j} \ne 0 \iff j \equiv n \pmod{2} \land j(2j - 1) \le 5n + 4$ and bipartition mass
    formula $H_{n, j}(1) = p^{(2)}((5n + 4 - j(2j - 1)) / 2) / 5$.
- **Section 11.2 (Affine symmetries for $H_{n, j}$)**:
  - Corollary `cor:bg-translation` (`eq:five-families`): $H_{n, r + 5k} = H_{n - \Delta, r}$ for
    $r \in \{-2, -1, 0, 1, 2\}$ and $\Delta = 10k^2 + (4r - 1)k$.
  - Corollary `cor:bg-reflections` (`eq:bg-reflection-distributions`,
    `eq:bg-three-representatives`): $H_{n, j} = H_{n + 3 - 2j, 3 - j}$,
    $H_{n, j} = H_{n + 2j + 2, -2 - j}$, $H_{n, 2} = H_{n - 1, 1}$,
    $H_{n, -2} = H_{n - 2, 0}$, and reduction of all BG-ranks to $\{-1, 0, 1\}$.
- **Section 11.3 (Cumulative crank inequalities)**:
  - Corollary `cor:cumulative` (`eq:cumulative`): finite cumulative alternating-sum formula
    $h_{n, j}(k) = \sum_{r \ge 0} (M_{n, j}(k - 5r) - M_{n, j}(k - 5r - 1)) \ge 0$.

## Main declarations

- `crankQuotient_reciprocity`, `coeff_crankQuotient_neg`, `five_mul_crankQuotient_eval_one`,
  `five_dvd_bgPartitionCount`, `crankQuotient_eval_one`: Corollary `cor:reciprocity`.
- `crankQuotient_ne_zero_iff`, `five_mul_crankQuotient_eval_one_of_admissible`,
  `crankQuotient_eval_one_of_admissible`, `crankQuotient_eval_one_of_not_admissible`,
  `crankQuotient_eval_one_eq_pairs`: Corollary `cor:admissible`.
- `crankQuotientZ`, `fiveCyclotomic_mul_crankQuotientZ`, `crankQuotientZ_translation`:
  Corollary `cor:bg-translation` for $H_{n, j}$.
- `crankQuotientZ_reflection_w0`, `crankQuotientZ_reflection_w1`, `crankQuotient_two`,
  `crankQuotient_neg_two`, `exists_three_representatives`: Corollary `cor:bg-reflections`
  for $H_{n, j}$ and reduction to three representatives $\{-1, 0, 1\}$.
- `crankCount`, `coeff_crankPoly_eq_crankCount`, `coeff_crankQuotient_sub_five`,
  `coeff_crankQuotient_sub_five_mul`, `coeff_crankQuotient_eq_sum_range`,
  `support_cumulative_term_finite`, `coeff_crankQuotient_eq_finsum`,
  `coeff_crankQuotient_nonneg`, `cumulative_crank_nonneg`: Corollary `cor:cumulative`.

## Source correspondence

- `bg_five_core_20261020.tex` (`arXiv:2610.28186`), Section 11.1
  (Corollaries `cor:reciprocity` and `cor:admissible`, Equations `eq:reciprocity`,
  `eq:total-mass`, `eq:BG-support`, `eq:mass-pairs`), Section 11.2 (Corollaries
  `cor:bg-translation` and `cor:bg-reflections`, Equations `eq:five-families`,
  `eq:bg-reflection-distributions`, `eq:bg-three-representatives`), and Section 11.3
  (Corollary `cor:cumulative`, Equation `eq:cumulative`).
-/

public section

namespace Papers.arxiv_2610_28186

open scoped BigOperators
open LaurentPolynomial

/-! ### 1. Reciprocity and total mass (Section 11.1, Corollary `cor:reciprocity`) -/

/-- **Corollary `cor:reciprocity`** (Equation `eq:reciprocity`, quotient part):
$H_{n, j}(z) = H_{n, j}(z^{-1})$ for all $n \in \mathbb{N}$ and $j \in \mathbb{Z}$. -/
theorem crankQuotient_reciprocity (n : ℕ) (j : ℤ) :
    crankQuotient n j = LaurentPolynomial.invert (crankQuotient n j) := by
  refine mul_left_cancel_fiveCyclotomic ?_
  rw [fiveCyclotomic_mul_crankQuotient]
  conv_lhs => rw [crankPoly_reciprocity n j]
  rw [← fiveCyclotomic_mul_crankQuotient n j, map_mul, ← mul_assoc, fiveCyclotomic_reciprocity]

/-- Palindromic coefficient symmetry for $H_{n, j}$:
$[z^{-k}] H_{n, j}(z) = [z^k] H_{n, j}(z)$. -/
theorem coeff_crankQuotient_neg (n : ℕ) (j k : ℤ) :
    (crankQuotient n j).coeff (-k) = (crankQuotient n j).coeff k := by
  have h := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff k) (crankQuotient_reciprocity n j)
  rw [LaurentPolynomial.invert_apply] at h
  exact h.symm

/-- **Corollary `cor:reciprocity`** (Equation `eq:total-mass`, multiplicative form):
$5 H_{n, j}(1) = p_j(5n + 4)$ for every $n \in \mathbb{N}$ and $j \in \mathbb{Z}$. -/
theorem five_mul_crankQuotient_eval_one (n : ℕ) (j : ℤ) :
    5 * laurentEvalOne (crankQuotient n j) = (bgPartitionCount (5 * n + 4) j : ℤ) := by
  have h := congrArg laurentEvalOne (fiveCyclotomic_mul_crankQuotient n j)
  rw [map_mul, laurentEvalOne_fiveCyclotomic, crankPoly_eval_one] at h
  exact h

/-- Nonnegativity of $H_{n, j}(1)$. -/
lemma laurentEvalOne_crankQuotient_nonneg (n : ℕ) (j : ℤ) :
    0 ≤ laurentEvalOne (crankQuotient n j) := by
  rw [laurentEvalOne_eq_sum_coeff]
  exact Finset.sum_nonneg fun k _ ↦
    isNonnegLaurent_iff.mp (isNonnegLaurent_crankQuotient n j) k

/-- Exact divisibility $5 \mid p_j(5n + 4)$ (Berndt–Garvan congruence refined by BG-rank). -/
theorem five_dvd_bgPartitionCount (n : ℕ) (j : ℤ) :
    5 ∣ bgPartitionCount (5 * n + 4) j := by
  have hmul := five_mul_crankQuotient_eval_one n j
  have hnn := laurentEvalOne_crankQuotient_nonneg n j
  refine ⟨(laurentEvalOne (crankQuotient n j)).toNat, ?_⟩
  omega

/-- **Corollary `cor:reciprocity`** (Equation `eq:total-mass`):
$H_{n, j}(1) = p_j(5n + 4) / 5$ (exact integer division, since $5 \mid p_j(5n + 4)$). -/
theorem crankQuotient_eval_one (n : ℕ) (j : ℤ) :
    laurentEvalOne (crankQuotient n j) = (bgPartitionCount (5 * n + 4) j : ℤ) / 5 := by
  have h := five_mul_crankQuotient_eval_one n j
  omega

/-! ### 2. BG-rank support and bipartition mass (Section 11.1, Corollary `cor:admissible`) -/

private lemma laurentEvalOne_eq_zero_iff_of_isNonneg {p : LaurentPolynomial ℤ}
    (hp : IsNonnegLaurent p) : laurentEvalOne p = 0 ↔ p = 0 := by
  constructor
  · intro h
    rw [laurentEvalOne_eq_sum_coeff] at h
    have hall : ∀ k ∈ p.coeff.support, p.coeff k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ isNonnegLaurent_iff.mp hp k).mp h
    refine LaurentPolynomial.ext fun k ↦ ?_
    by_cases hk : k ∈ p.coeff.support
    · rw [hall k hk]; simp
    · rw [Finsupp.notMem_support_iff.mp hk]; simp
  · rintro rfl; simp

private lemma natPartition_nonempty (k : ℕ) : Nonempty (Nat.Partition k) :=
  ⟨⟨Multiset.replicate k 1, fun ha ↦ by
      rw [Multiset.eq_of_mem_replicate ha]; norm_num,
    by simp⟩⟩

private lemma bipartitionTotalCount_pos (m : ℕ) : 0 < bipartitionTotalCount m := by
  rw [bipartitionTotalCount_def]
  have hmem : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ m)
  have h0 : 0 < Fintype.card (Nat.Partition 0) * Fintype.card (Nat.Partition (m - 0)) := by
    have : Nonempty (Nat.Partition 0) := natPartition_nonempty 0
    have : Nonempty (Nat.Partition (m - 0)) := natPartition_nonempty (m - 0)
    exact Nat.mul_pos Fintype.card_pos Fintype.card_pos
  exact lt_of_lt_of_le h0
    (Finset.single_le_sum (f := fun a ↦ Fintype.card (Nat.Partition a) *
      Fintype.card (Nat.Partition (m - a))) (fun _ _ ↦ Nat.zero_le _) hmem)

private lemma twoCore_size_mod_two (j : ℤ) : (j * (2 * j - 1)) % 2 = j % 2 := by
  have h : j * (2 * j - 1) = 2 * (j ^ 2 - j) + j := by ring
  rw [h, Int.mul_add_emod_self_left]

private lemma exists_bipartition_index_iff (n : ℕ) (j : ℤ) :
    (∃ m : ℕ, ((5 * n + 4 : ℕ) : ℤ) = j * (2 * j - 1) + 2 * (m : ℤ)) ↔
      j % 2 = (n : ℤ) % 2 ∧ j * (2 * j - 1) ≤ 5 * (n : ℤ) + 4 := by
  have hmod := twoCore_size_mod_two j
  set c : ℤ := j * (2 * j - 1)
  constructor
  · rintro ⟨m, hm⟩
    push_cast at hm
    exact ⟨by omega, by omega⟩
  · rintro ⟨hpar, hle⟩
    refine ⟨((5 * (n : ℤ) + 4 - c) / 2).toNat, ?_⟩
    push_cast
    omega

/-- **Corollary `cor:admissible`** (Equation `eq:BG-support`):
$H_{n, j} \ne 0$ if and only if $j \equiv n \pmod{2}$ and $j(2j - 1) \le 5n + 4$. -/
theorem crankQuotient_ne_zero_iff (n : ℕ) (j : ℤ) :
    crankQuotient n j ≠ 0 ↔
      j % 2 = (n : ℤ) % 2 ∧ j * (2 * j - 1) ≤ 5 * (n : ℤ) + 4 := by
  rw [ne_eq, ← (laurentEvalOne_eq_zero_iff_of_isNonneg (isNonnegLaurent_crankQuotient n j)).not,
    ← exists_bipartition_index_iff n j]
  have hmul := five_mul_crankQuotient_eval_one n j
  constructor
  · intro hne
    by_contra hnot
    have hzero := bgPartitionCount_eq_zero_of_not_exists (5 * n + 4) j hnot
    rw [hzero, Nat.cast_zero] at hmul
    exact hne (by omega)
  · rintro ⟨m, hm⟩
    have hp := bgPartitionCount_eq_pairs (5 * n + 4) j m hm
    have hpos := bipartitionTotalCount_pos m
    rw [hp] at hmul
    omega

/-- Parity-difference form of Corollary `cor:admissible` (Equation `eq:BG-support`). -/
theorem crankQuotient_ne_zero_iff_even (n : ℕ) (j : ℤ) :
    crankQuotient n j ≠ 0 ↔
      Even (j - (n : ℤ)) ∧ j * (2 * j - 1) ≤ 5 * (n : ℤ) + 4 := by
  rw [crankQuotient_ne_zero_iff]
  refine and_congr_left fun _ ↦ ?_
  rw [Int.even_iff]
  omega

/-- **Corollary `cor:admissible`** (Equation `eq:mass-pairs`, admissible multiplicative form):
when $j \equiv n \pmod{2}$ and $j(2j - 1) \le 5n + 4$,
$5 H_{n, j}(1) = p^{(2)}((5n + 4 - j(2j - 1)) / 2)$. -/
theorem five_mul_crankQuotient_eval_one_of_admissible {n : ℕ} {j : ℤ}
    (hpar : j % 2 = (n : ℤ) % 2) (hle : j * (2 * j - 1) ≤ 5 * (n : ℤ) + 4) :
    5 * laurentEvalOne (crankQuotient n j) =
      (bipartitionTotalCount ((5 * (n : ℤ) + 4 - j * (2 * j - 1)) / 2).toNat : ℤ) := by
  have hmod := twoCore_size_mod_two j
  have hN : ((5 * n + 4 : ℕ) : ℤ) =
      j * (2 * j - 1) + 2 * (((5 * (n : ℤ) + 4 - j * (2 * j - 1)) / 2).toNat : ℤ) := by
    set c : ℤ := j * (2 * j - 1)
    push_cast
    omega
  rw [five_mul_crankQuotient_eval_one, bgPartitionCount_eq_pairs (5 * n + 4) j _ hN]

/-- **Corollary `cor:admissible`** (Equation `eq:mass-pairs`, admissible case):
when $j \equiv n \pmod{2}$ and $j(2j - 1) \le 5n + 4$,
$H_{n, j}(1) = p^{(2)}((5n + 4 - j(2j - 1)) / 2) / 5$. -/
theorem crankQuotient_eval_one_of_admissible {n : ℕ} {j : ℤ}
    (hpar : j % 2 = (n : ℤ) % 2) (hle : j * (2 * j - 1) ≤ 5 * (n : ℤ) + 4) :
    laurentEvalOne (crankQuotient n j) =
      (bipartitionTotalCount ((5 * (n : ℤ) + 4 - j * (2 * j - 1)) / 2).toNat : ℤ) / 5 := by
  have h := five_mul_crankQuotient_eval_one_of_admissible hpar hle
  omega

/-- Outside the admissible support \eqref{eq:BG-support}, $H_{n, j}(1) = 0$. -/
theorem crankQuotient_eval_one_of_not_admissible {n : ℕ} {j : ℤ}
    (h : ¬ (j % 2 = (n : ℤ) % 2 ∧ j * (2 * j - 1) ≤ 5 * (n : ℤ) + 4)) :
    laurentEvalOne (crankQuotient n j) = 0 := by
  have hzero : crankQuotient n j = 0 := by
    by_contra hne
    exact h ((crankQuotient_ne_zero_iff n j).mp hne)
  rw [hzero, map_zero]

/-- **Corollary `cor:admissible`** (Equation `eq:mass-pairs`, unified piecewise form). -/
theorem crankQuotient_eval_one_eq_pairs (n : ℕ) (j : ℤ) :
    laurentEvalOne (crankQuotient n j) =
      if j % 2 = (n : ℤ) % 2 ∧ j * (2 * j - 1) ≤ 5 * (n : ℤ) + 4 then
        (bipartitionTotalCount ((5 * (n : ℤ) + 4 - j * (2 * j - 1)) / 2).toNat : ℤ) / 5
      else 0 := by
  split_ifs with h
  · exact crankQuotient_eval_one_of_admissible h.1 h.2
  · exact crankQuotient_eval_one_of_not_admissible h

/-! ### 3. Translation and reflection symmetries for $H_{n, j}$ (Section 11.2) -/

/-- Integer-indexed crank quotient polynomial $H_{n, j}(z)$, with negative first indices
interpreted as zero (Corollaries `cor:bg-translation` and `cor:bg-reflections`). -/
noncomputable def crankQuotientZ (n : ℤ) (j : ℤ) : LaurentPolynomial ℤ :=
  if 0 ≤ n then crankQuotient n.toNat j else 0

/-- Definitional formula for `crankQuotientZ`. -/
lemma crankQuotientZ_def (n : ℤ) (j : ℤ) :
    crankQuotientZ n j = if 0 ≤ n then crankQuotient n.toNat j else 0 := by rfl

@[simp]
lemma crankQuotientZ_natCast (n : ℕ) (j : ℤ) : crankQuotientZ (n : ℤ) j = crankQuotient n j := by
  simp [crankQuotientZ_def]

lemma crankQuotientZ_of_nonneg {n : ℤ} (hn : 0 ≤ n) (j : ℤ) :
    crankQuotientZ n j = crankQuotient n.toNat j := by
  simp [crankQuotientZ_def, hn]

lemma crankQuotientZ_of_neg {n : ℤ} (hn : n < 0) (j : ℤ) : crankQuotientZ n j = 0 := by
  have hnot : ¬ (0 ≤ n) := by omega
  simp [crankQuotientZ_def, hnot]

/-- Exact divisibility for integer-indexed polynomials:
$[5]_z H_{n, j}(z) = K_{n, j}(z)$ for all $n, j \in \mathbb{Z}$. -/
theorem fiveCyclotomic_mul_crankQuotientZ (n : ℤ) (j : ℤ) :
    fiveCyclotomic * crankQuotientZ n j = crankPolyZ n j := by
  by_cases hn : 0 ≤ n
  · rw [crankQuotientZ_of_nonneg hn, crankPolyZ_of_nonneg hn, fiveCyclotomic_mul_crankQuotient]
  · rw [crankQuotientZ_of_neg (by omega), crankPolyZ_of_neg (by omega), mul_zero]

/-- **Corollary `cor:bg-translation`** (Equation `eq:five-families`, quotient part):
for $r \in \{-2, -1, 0, 1, 2\}$ and $k \in \mathbb{Z}$,
$H_{n, r + 5k}(z) = H_{n - (10k^2 + (4r - 1)k), r}(z)$ with negative first indices zero. -/
theorem crankQuotientZ_translation (n : ℕ) {r k : ℤ} (hr : -2 ≤ r) (hr' : r ≤ 2) :
    crankQuotient n (r + 5 * k) =
      crankQuotientZ ((n : ℤ) - (10 * k ^ 2 + (4 * r - 1) * k)) r := by
  refine mul_left_cancel_fiveCyclotomic ?_
  rw [fiveCyclotomic_mul_crankQuotient, fiveCyclotomic_mul_crankQuotientZ]
  exact crankPolyZ_translation n hr hr'

/-- **Corollary `cor:bg-reflections`** (Equation `eq:bg-reflection-distributions`, first
reflection for $H_{n, j}$): $H_{n, j}(z) = H_{n + 3 - 2j, 3 - j}(z)$. -/
theorem crankQuotientZ_reflection_w0 (n : ℕ) (j : ℤ) :
    crankQuotient n j = crankQuotientZ ((n : ℤ) + 3 - 2 * j) (3 - j) := by
  refine mul_left_cancel_fiveCyclotomic ?_
  rw [fiveCyclotomic_mul_crankQuotient, fiveCyclotomic_mul_crankQuotientZ]
  exact crankPolyZ_reflection_w0 n j

/-- **Corollary `cor:bg-reflections`** (Equation `eq:bg-reflection-distributions`, second
reflection for $H_{n, j}$): $H_{n, j}(z) = H_{n + 2j + 2, -2 - j}(z)$. -/
theorem crankQuotientZ_reflection_w1 (n : ℕ) (j : ℤ) :
    crankQuotient n j = crankQuotientZ ((n : ℤ) + 2 * j + 2) (-2 - j) := by
  refine mul_left_cancel_fiveCyclotomic ?_
  rw [fiveCyclotomic_mul_crankQuotient, fiveCyclotomic_mul_crankQuotientZ]
  exact crankPolyZ_reflection_w1 n j

/-- **Corollary `cor:bg-reflections`** (Equation `eq:bg-three-representatives`, BG-rank $2$):
$H_{n, 2}(z) = H_{n - 1, 1}(z)$. -/
theorem crankQuotient_two (n : ℕ) : crankQuotient n 2 = crankQuotientZ ((n : ℤ) - 1) 1 := by
  simpa [sub_eq_add_neg, add_assoc] using crankQuotientZ_reflection_w0 n 2

/-- **Corollary `cor:bg-reflections`** (Equation `eq:bg-three-representatives`, BG-rank $-2$):
$H_{n, -2}(z) = H_{n - 2, 0}(z)$. -/
theorem crankQuotient_neg_two (n : ℕ) : crankQuotient n (-2) = crankQuotientZ ((n : ℤ) - 2) 0 := by
  simpa [sub_eq_add_neg, add_assoc] using crankQuotientZ_reflection_w1 n (-2)

private lemma crankPolyZ_two (m : ℤ) : crankPolyZ m 2 = crankPolyZ (m - 1) 1 := by
  by_cases hm : 0 ≤ m
  · rw [crankPolyZ_of_nonneg hm, crankPoly_two, Int.toNat_of_nonneg hm]
  · rw [crankPolyZ_of_neg (by omega), crankPolyZ_of_neg (by omega)]

private lemma crankPolyZ_neg_two (m : ℤ) : crankPolyZ m (-2) = crankPolyZ (m - 2) 0 := by
  by_cases hm : 0 ≤ m
  · rw [crankPolyZ_of_nonneg hm, crankPoly_neg_two, Int.toNat_of_nonneg hm]
  · rw [crankPolyZ_of_neg (by omega), crankPolyZ_of_neg (by omega)]

private lemma crankQuotientZ_two (m : ℤ) : crankQuotientZ m 2 = crankQuotientZ (m - 1) 1 := by
  refine mul_left_cancel_fiveCyclotomic ?_
  rw [fiveCyclotomic_mul_crankQuotientZ, fiveCyclotomic_mul_crankQuotientZ]
  exact crankPolyZ_two m

private lemma crankQuotientZ_neg_two (m : ℤ) :
    crankQuotientZ m (-2) = crankQuotientZ (m - 2) 0 := by
  refine mul_left_cancel_fiveCyclotomic ?_
  rw [fiveCyclotomic_mul_crankQuotientZ, fiveCyclotomic_mul_crankQuotientZ]
  exact crankPolyZ_neg_two m

/-- **Corollary `cor:bg-reflections`** (three-representatives reduction):
every BG-rank $j \in \mathbb{Z}$ reduces via translation and reflections to a representative
$r \in \{-1, 0, 1\}$, yielding an integer $m \in \mathbb{Z}$ with
$K_{n, j} = K_{m, r}$ and $H_{n, j} = H_{m, r}$. -/
theorem exists_three_representatives (n : ℕ) (j : ℤ) :
    ∃ r ∈ ({-1, 0, 1} : Set ℤ), ∃ m : ℤ,
      crankPoly n j = crankPolyZ m r ∧ crankQuotient n j = crankQuotientZ m r := by
  have hdecomp : ∃ r k : ℤ, -2 ≤ r ∧ r ≤ 2 ∧ j = r + 5 * k := by
    by_cases hle : j % 5 ≤ 2
    · exact ⟨j % 5, j / 5, by omega, hle, by omega⟩
    · exact ⟨j % 5 - 5, j / 5 + 1, by omega, by omega, by omega⟩
  obtain ⟨r, k, hr, hr', rfl⟩ := hdecomp
  set m₁ : ℤ := (n : ℤ) - (10 * k ^ 2 + (4 * r - 1) * k)
  have hK := crankPolyZ_translation (k := k) n hr hr'
  have hH := crankQuotientZ_translation (k := k) n hr hr'
  have hcases : r = -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · refine ⟨0, by simp, m₁ - 2, ?_, ?_⟩
    · rw [hK, crankPolyZ_neg_two]
    · rw [hH, crankQuotientZ_neg_two]
  · exact ⟨-1, by simp, m₁, hK, hH⟩
  · exact ⟨0, by simp, m₁, hK, hH⟩
  · exact ⟨1, by simp, m₁, hK, hH⟩
  · refine ⟨1, by simp, m₁ - 1, ?_, ?_⟩
    · rw [hK, crankPolyZ_two]
    · rw [hH, crankQuotientZ_two]

/-! ### 4. Cumulative crank inequalities (Section 11.3, Corollary `cor:cumulative`) -/

/-- Number $M_{n, j}(k)$ of partitions of $5n + 4$ with BG-rank $j$ and integer five-core crank
$k$ (Section 11.3). -/
def crankCount (n : ℕ) (j k : ℤ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition (5 * n + 4))).filter
    (fun p ↦ partBgRank p = j ∧ partFiveCoreCrank p = k)).card

/-- Definitional formula for `crankCount`. -/
lemma crankCount_def (n : ℕ) (j k : ℤ) :
    crankCount n j k =
      ((Finset.univ : Finset (Nat.Partition (5 * n + 4))).filter
        (fun p ↦ partBgRank p = j ∧ partFiveCoreCrank p = k)).card := by rfl

/-- The $z^k$-coefficient of $K_{n, j}(z)$ equals $M_{n, j}(k)$. -/
theorem coeff_crankPoly_eq_crankCount (n : ℕ) (j k : ℤ) :
    (crankPoly n j).coeff k = (crankCount n j k : ℤ) := by
  rw [crankPoly_def, laurent_coeff_sum_eq, crankCount_def]
  simp_rw [LaurentPolynomial.T_apply]
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h1 : partBgRank p = j <;> by_cases h2 : partFiveCoreCrank p = k <;> simp [h1, h2]

private lemma coeff_one_sub_T_mul (d : ℤ) (p : LaurentPolynomial ℤ) (k : ℤ) :
    ((1 - LaurentPolynomial.T d) * p).coeff k = p.coeff k - p.coeff (k - d) := by
  rw [sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    LaurentPolynomial.coeff_T_mul]

/-- Difference identity $(1 - z) K_{n, j}(z) = (1 - z^5) H_{n, j}(z)$
(proof of Corollary `cor:cumulative`). -/
lemma one_sub_T_mul_crankPoly (n : ℕ) (j : ℤ) :
    (1 - LaurentPolynomial.T 1) * crankPoly n j =
      (1 - LaurentPolynomial.T 5) * crankQuotient n j := by
  rw [← fiveCyclotomic_mul_crankQuotient, ← mul_assoc, fiveCyclotomic_mul_one_sub_T]

/-- Five-step coefficient recurrence $h_{n, j}(k) - h_{n, j}(k - 5) = M_{n, j}(k) - M_{n, j}(k - 1)$
(proof of Corollary `cor:cumulative`). -/
theorem coeff_crankQuotient_sub_five (n : ℕ) (j k : ℤ) :
    (crankQuotient n j).coeff k - (crankQuotient n j).coeff (k - 5) =
      (crankCount n j k : ℤ) - (crankCount n j (k - 1) : ℤ) := by
  have h := congrArg (fun p : LaurentPolynomial ℤ ↦ p.coeff k) (one_sub_T_mul_crankPoly n j)
  rw [coeff_one_sub_T_mul, coeff_one_sub_T_mul, coeff_crankPoly_eq_crankCount,
    coeff_crankPoly_eq_crankCount] at h
  exact h.symm

/-- Iterated five-step telescoping identity for $h_{n, j}(k)$ over $R$ steps. -/
theorem coeff_crankQuotient_sub_five_mul (n : ℕ) (j k : ℤ) (R : ℕ) :
    (crankQuotient n j).coeff k - (crankQuotient n j).coeff (k - 5 * (R : ℤ)) =
      ∑ r ∈ Finset.range R,
        ((crankCount n j (k - 5 * (r : ℤ)) : ℤ) -
          (crankCount n j (k - 5 * (r : ℤ) - 1) : ℤ)) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ← ih, ← coeff_crankQuotient_sub_five n j (k - 5 * (R : ℤ))]
    have hidx : k - 5 * ((R + 1 : ℕ) : ℤ) = k - 5 * (R : ℤ) - 5 := by push_cast; ring
    rw [hidx]
    ring

private lemma exists_laurent_lower_bound (p : LaurentPolynomial ℤ) :
    ∃ M : ℤ, ∀ m < M, p.coeff m = 0 := by
  by_cases hne : p.coeff.support.Nonempty
  · refine ⟨p.coeff.support.min' hne, fun m hm ↦ ?_⟩
    by_contra hnz
    have hmem : m ∈ p.coeff.support := Finsupp.mem_support_iff.mpr hnz
    exact not_lt_of_ge (Finset.min'_le _ _ hmem) hm
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, fun m _ ↦ ?_⟩
    by_contra hnz
    have hmem : m ∈ p.coeff.support := Finsupp.mem_support_iff.mpr hnz
    rw [hne] at hmem
    exact Finset.notMem_empty m hmem

/-- **Corollary `cor:cumulative`** (Equation `eq:cumulative`, finite-range form):
for any $R \in \mathbb{N}$ such that $h_{n, j}(k - 5R) = 0$,
$h_{n, j}(k) = \sum_{r = 0}^{R - 1} (M_{n, j}(k - 5r) - M_{n, j}(k - 5r - 1))$. -/
theorem coeff_crankQuotient_eq_sum_range (n : ℕ) (j k : ℤ) {R : ℕ}
    (hR : (crankQuotient n j).coeff (k - 5 * (R : ℤ)) = 0) :
    (crankQuotient n j).coeff k =
      ∑ r ∈ Finset.range R,
        ((crankCount n j (k - 5 * (r : ℤ)) : ℤ) -
          (crankCount n j (k - 5 * (r : ℤ) - 1) : ℤ)) := by
  have h := coeff_crankQuotient_sub_five_mul n j k R
  rw [hR, sub_zero] at h
  exact h

/-- Finiteness of support of the summand in Equation `eq:cumulative`. -/
theorem support_cumulative_term_finite (n : ℕ) (j k : ℤ) :
    (Function.support fun r : ℕ ↦
      (crankCount n j (k - 5 * (r : ℤ)) : ℤ) -
        (crankCount n j (k - 5 * (r : ℤ) - 1) : ℤ)).Finite := by
  obtain ⟨M, hM⟩ := exists_laurent_lower_bound (crankPoly n j)
  refine (Finset.range (k - M + 1).toNat).finite_toSet.subset fun r hr ↦ ?_
  rw [Function.mem_support] at hr
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  have hlt1 : k - 5 * (r : ℤ) < M := by omega
  have hlt2 : k - 5 * (r : ℤ) - 1 < M := by omega
  have h1 : (crankCount n j (k - 5 * (r : ℤ)) : ℤ) = 0 := by
    rw [← coeff_crankPoly_eq_crankCount]; exact hM _ hlt1
  have h2 : (crankCount n j (k - 5 * (r : ℤ) - 1) : ℤ) = 0 := by
    rw [← coeff_crankPoly_eq_crankCount]; exact hM _ hlt2
  exact hr (by rw [h1, h2, sub_self])

/-- **Corollary `cor:cumulative`** (Equation `eq:cumulative`, `finsum` form):
$h_{n, j}(k) = \sum_{r \ge 0} (M_{n, j}(k - 5r) - M_{n, j}(k - 5r - 1))$, where the sum has
finite support. -/
theorem coeff_crankQuotient_eq_finsum (n : ℕ) (j k : ℤ) :
    (crankQuotient n j).coeff k =
      ∑ᶠ r : ℕ, ((crankCount n j (k - 5 * (r : ℤ)) : ℤ) -
        (crankCount n j (k - 5 * (r : ℤ) - 1) : ℤ)) := by
  obtain ⟨M₁, hM₁⟩ := exists_laurent_lower_bound (crankQuotient n j)
  obtain ⟨M₂, hM₂⟩ := exists_laurent_lower_bound (crankPoly n j)
  set M : ℤ := min M₁ M₂
  set R : ℕ := (k - M + 1).toNat
  have hR_le : k - 5 * (R : ℤ) < M := by omega
  have hH0 : (crankQuotient n j).coeff (k - 5 * (R : ℤ)) = 0 :=
    hM₁ _ (lt_of_lt_of_le hR_le (min_le_left _ _))
  rw [coeff_crankQuotient_eq_sum_range n j k hH0]
  refine (finsum_eq_sum_of_support_subset _ fun r hr ↦ ?_).symm
  rw [Function.mem_support] at hr
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  have hlt1 : k - 5 * (r : ℤ) < M₂ := lt_of_lt_of_le (by omega) (min_le_right M₁ M₂)
  have hlt2 : k - 5 * (r : ℤ) - 1 < M₂ := by omega
  have h1 : (crankCount n j (k - 5 * (r : ℤ)) : ℤ) = 0 := by
    rw [← coeff_crankPoly_eq_crankCount]; exact hM₂ _ hlt1
  have h2 : (crankCount n j (k - 5 * (r : ℤ) - 1) : ℤ) = 0 := by
    rw [← coeff_crankPoly_eq_crankCount]; exact hM₂ _ hlt2
  exact hr (by rw [h1, h2, sub_self])

/-- Coefficientwise nonnegativity $h_{n, j}(k) \ge 0$ (Theorem `thm:main` /
Corollary `cor:cumulative`). -/
theorem coeff_crankQuotient_nonneg (n : ℕ) (j k : ℤ) :
    0 ≤ (crankQuotient n j).coeff k :=
  isNonnegLaurent_iff.mp (isNonnegLaurent_crankQuotient n j) k

/-- **Corollary `cor:cumulative`** (Equation `eq:cumulative`, nonnegativity inequality):
$\sum_{r \ge 0} (M_{n, j}(k - 5r) - M_{n, j}(k - 5r - 1)) \ge 0$. -/
theorem cumulative_crank_nonneg (n : ℕ) (j k : ℤ) :
    0 ≤ ∑ᶠ r : ℕ, ((crankCount n j (k - 5 * (r : ℤ)) : ℤ) -
      (crankCount n j (k - 5 * (r : ℤ) - 1) : ℤ)) := by
  rw [← coeff_crankQuotient_eq_finsum]
  exact coeff_crankQuotient_nonneg n j k

end Papers.arxiv_2610_28186
