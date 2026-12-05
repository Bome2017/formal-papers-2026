module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Marty, "Counting Successor-Closed
   Subsets of Functional Digraphs", arXiv:2608.27145, https://arxiv.org/abs/2608.27145. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27145.StarReduction

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Extremal Functional Digraphs for Fixed Vertex and Edge Counts

This module formalizes Section 5 and Theorem 1.1 of Mathias Marty, *Counting Successor-Closed
Subsets of Functional Digraphs* (`arXiv:2608.27145`), in Lean with standard Lean axioms:
- Exchange Lemma 5.3:
  `countingPoly (concentratedCycleRootedStar 2 a) * countingPoly (vertexRootedStar b) ≼
  countingPoly (vertexRootedStar (a + b + 2))`.
- Exchange Lemma 5.4:
  `countingPoly (cycleDigraph p) * countingPoly (vertexRootedStar 0) ≼
  countingPoly (vertexRootedPath p)` for `1 < p`.
- Merge Lemma 5.5:
  `countingPoly (cycleDigraph (a + b)) ≼
  countingPoly (cycleDigraph a) * countingPoly (cycleDigraph b)` for `1 ≤ a` and `1 ≤ b`.
- Merge Lemma 5.6:
  `countingPoly (vertexRootedPath (a + b)) ≼
  countingPoly (vertexRootedPath a) * countingPoly (vertexRootedPath b)` (as well as the
  vertex-preserving strengthening
  `countingPoly (vertexRootedStar 0) * countingPoly (vertexRootedPath (a + b)) ≼
  countingPoly (vertexRootedPath a) * countingPoly (vertexRootedPath b)`).
- Extremal functional digraphs `extremalUpperGraph n k` and `extremalLowerGraph n k`, their exact
  closed-form counting polynomials, vertex counts, arc counts, looplessness, and functionality.
- Theorem 5.1: for every finite loopless functional digraph `G` on `n = Fintype.card V` vertices
  with `k = G.arcCount < n`, `countingPoly G ≼ countingPoly (extremalUpperGraph n k)` with
  polynomial `(1 + X) ^ (n - k - 1) * (1 + X * (1 + X) ^ k)`, and when `1 < k`,
  `countingPoly (extremalLowerGraph n k) ≼ countingPoly G` with polynomial
  `(1 + X) ^ (n - k) * (1 + X ^ k)`.
- Remark 5.2 (`k = 0` and `k = 1` edge cases) and Theorem 1.1 giving the exact
  binomial-coefficient bounds on the number of successor-closed subsets of size `q`.

## Main declarations

- `coeffLe_vertexRootedStar_exchange`, `cycle_star_le_path`, `cycle_sum_le_cycle_mul`,
  `path_sum_le_path_mul`, `star_zero_mul_path_sum_le_path_mul`,
  `star_zero_mul_cycle_add_le_path_mul_cycle`
- `extremalUpperGraph`, `countingPoly_extremalUpperGraph`, `card_extremalUpperGraph`,
  `arcCount_extremalUpperGraph`, `isLoopless_extremalUpperGraph`, `isFunctional_extremalUpperGraph`
- `extremalLowerGraph`, `countingPoly_extremalLowerGraph`, `card_extremalLowerGraph`,
  `arcCount_extremalLowerGraph`, `isLoopless_extremalLowerGraph`, `isFunctional_extremalLowerGraph`
- `parameterizedGraph`, `parameterizedGraph_def`, `objective`, `objective_def`, `edgeCount`,
  `edgeCount_def`, `countingPoly_parameterizedGraph`, `edgeCount_eq_sub_card`,
  `objective_le_transfer`
- `countingPoly_le_extremalUpperGraph`, `extremalLowerGraph_le_countingPoly`,
  `extremal_digraph_bounds`
- `countingPoly_of_arcCount_eq_zero`, `countingPoly_of_arcCount_eq_one`,
  `successorClosed_card_bounds`
- `merging_path_card_ne`, `card_star_zero_sum_path_eq`,
  `not_cycle_one_mul_star_zero_le_path_one`

## Source correspondence

- `counting_successor_closed_subsets.tex` (`arXiv:2608.27145`):
  - Lemma 5.3: `coeffLe_vertexRootedStar_exchange`.
  - Lemma 5.4: `cycle_star_le_path`.
  - Lemma 5.5: `cycle_sum_le_cycle_mul`.
  - Lemma 5.6: `path_sum_le_path_mul`, `star_zero_mul_path_sum_le_path_mul`.
  - Equations (6) and (7): `parameterizedGraph`, `objective`, `edgeCount`, `edgeCount_eq_sub_card`,
    `objective_le_transfer`.
  - Theorem 5.1: `extremalUpperGraph`, `extremalLowerGraph`,
    `countingPoly_le_extremalUpperGraph`, `extremalLowerGraph_le_countingPoly`,
    `extremal_digraph_bounds`, `star_zero_mul_cycle_add_le_path_mul_cycle`.
  - Remark 5.2: `countingPoly_of_arcCount_eq_zero`, `countingPoly_of_arcCount_eq_one`.
  - Theorem 1.1: `successorClosed_card_bounds`.

## Formalization notes

Two Section 5 proof details in `counting_successor_closed_subsets.tex` (`arXiv:2608.27145`):
1. **Vertex-count remark in Lemma 5.6**: The polynomial inequality
   `A_{P_a} * A_{P_b} ⪰ A_{P_{a+b}}` (`path_sum_le_path_mul`) holds, whereas the accompanying note
   *"Note that the number of vertices and edges is preserved"* drops an isolated vertex
   (`|(a + 1) + (b + 1)| = a + b + 2 ≠ a + b + 1 = |V(P_{a+b})|`, verified at `a = b = 2` in
   `merging_path_card_ne`). Preserving vertex and arc counts retains `S_0` (`P_{a+b} ⊔ S_0`,
   verified in `card_star_zero_sum_path_eq`) and yields the sharper inequality
   `star_zero_mul_path_sum_le_path_mul`.
2. **Length-1 path case in the lower-bound proof of Theorem 5.1**: After merging paths into `P_p`,
   when `k > 1` arises with `p = 1` and a cycle `C_c` (`c ≥ 2`, e.g. `P_1 ⊔ C_2`), the path `P_1`
   is not a bare vertex `S_0 = P_0`, while Lemma 5.4 requires `p > 1` and fails at `p = 1`
   (`not_cycle_one_mul_star_zero_le_path_one`); instead, merging `P_p ⊔ C_c` into `S_0 ⊔ C_{p+c}`
   uses `star_zero_mul_cycle_add_le_path_mul_cycle`, leaving Theorem 5.1 unaffected.
-/

@[expose] public section
open Finset Function Relation
namespace Papers.arxiv_2608_27145

/-! ### Section 1: Exchange & Merge Lemmas (Lemmas 5.3–5.6) -/

section ExchangeLemmas

private lemma coeff_range_X_pow (n t : ℕ) :
    (∑ i ∈ Finset.range n, (Polynomial.X : Polynomial ℝ) ^ i).coeff t =
      if t < n then 1 else 0 := by
  rw [show (∑ i ∈ Finset.range n, (Polynomial.X : Polynomial ℝ) ^ i).coeff t =
      ∑ i ∈ Finset.range n, ((Polynomial.X : Polynomial ℝ) ^ i).coeff t from
    map_sum (Polynomial.lcoeff ℝ t) _ _]
  simp only [Polynomial.coeff_X_pow]
  split_ifs with ht
  · rw [Finset.sum_eq_single t]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro hm; exact (hm (Finset.mem_range.mpr ht)).elim
  · rw [Finset.sum_eq_zero]; intro k hk; rw [Finset.mem_range] at hk
    exact ite_eq_right (by omega)

/-- Breaking a concentrated 2-cycle star against a vertex-rooted star increases the counting
polynomial while preserving vertex and arc counts:
`countingPoly (concentratedCycleRootedStar 2 a) * countingPoly (vertexRootedStar b) ≼
countingPoly (vertexRootedStar (a + b + 2))`. -/
theorem coeffLe_vertexRootedStar_exchange (a b : ℕ) :
    countingPoly (concentratedCycleRootedStar 2 a) * countingPoly (vertexRootedStar b) ≼
      countingPoly (vertexRootedStar (a + b + 2)) := by
  rw [countingPoly_concentratedCycleRootedStar (by omega), countingPoly_vertexRootedStar,
    countingPoly_vertexRootedStar, ← coeffLe_sub_iff]
  induction a with
  | zero =>
    have hdiff : (1 + (Polynomial.X : Polynomial ℝ) * (1 + Polynomial.X) ^ (0 + b + 2)) -
        (1 + Polynomial.X ^ 2 * (1 + Polynomial.X) ^ 0) *
          (1 + Polynomial.X * (1 + Polynomial.X) ^ b) =
        Polynomial.X ^ 2 * (2 * (1 + Polynomial.X) ^ b - 1) := by
      simp only [zero_add, pow_zero, mul_one]; ring
    rw [hdiff]
    refine coeffLe_mul_of_nonneg (zero_coeffLe_X_pow 2) fun t ↦ ?_
    have h1 := one_coeffLe_one_add_X_pow b t
    have h0 := zero_coeffLe_one_add_X_pow b t
    rw [Polynomial.coeff_zero, Polynomial.coeff_sub,
      show (2 : Polynomial ℝ) * (1 + Polynomial.X) ^ b =
        Polynomial.C 2 * (1 + Polynomial.X) ^ b from rfl, Polynomial.coeff_C_mul]
    change 0 ≤ 2 * ((1 + Polynomial.X) ^ b).coeff t - (1 : Polynomial ℝ).coeff t
    change (1 : Polynomial ℝ).coeff t ≤ ((1 + Polynomial.X) ^ b).coeff t at h1
    change (0 : Polynomial ℝ).coeff t ≤ ((1 + Polynomial.X) ^ b).coeff t at h0
    rw [Polynomial.coeff_zero] at h0
    linarith
  | succ m ih =>
    have hstep : ((1 + (Polynomial.X : Polynomial ℝ) * (1 + Polynomial.X) ^ (m + 1 + b + 2)) -
          (1 + Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (m + 1)) *
            (1 + Polynomial.X * (1 + Polynomial.X) ^ b)) -
        ((1 + (Polynomial.X : Polynomial ℝ) * (1 + Polynomial.X) ^ (m + b + 2)) -
          (1 + Polynomial.X ^ 2 * (1 + Polynomial.X) ^ m) *
            (1 + Polynomial.X * (1 + Polynomial.X) ^ b)) =
        Polynomial.X ^ 2 * (1 + Polynomial.X) ^ m *
          ((1 + Polynomial.X) ^ b + Polynomial.X * (2 * (1 + Polynomial.X) ^ b - 1)) := by
      have h1 : (1 + (Polynomial.X : Polynomial ℝ)) ^ (m + 1 + b + 2) =
          (1 + Polynomial.X) ^ (m + b + 2) * (1 + Polynomial.X) := by
        rw [show m + 1 + b + 2 = (m + b + 2) + 1 by omega, pow_succ]
      have h2 : (1 + (Polynomial.X : Polynomial ℝ)) ^ (m + 1) =
          (1 + Polynomial.X) ^ m * (1 + Polynomial.X) := pow_succ _ _
      have hb2 : (1 + (Polynomial.X : Polynomial ℝ)) ^ (b + 2) =
          (1 + Polynomial.X) ^ b * ((1 + Polynomial.X) * (1 + Polynomial.X)) := by
        rw [pow_add, pow_two]
      have hmb : (1 + (Polynomial.X : Polynomial ℝ)) ^ (m + b + 2) =
          (1 + Polynomial.X) ^ m * (1 + Polynomial.X) ^ (b + 2) := by
        rw [show m + b + 2 = m + (b + 2) by omega, pow_add]
      rw [h1, h2, hmb, hb2]
      ring
    have hbase : (0 : Polynomial ℝ) ≼ 2 * (1 + Polynomial.X) ^ b - 1 := fun t ↦ by
      have h1 := one_coeffLe_one_add_X_pow b t
      have h0 := zero_coeffLe_one_add_X_pow b t
      rw [Polynomial.coeff_zero, Polynomial.coeff_sub,
        show (2 : Polynomial ℝ) * (1 + Polynomial.X) ^ b =
          Polynomial.C 2 * (1 + Polynomial.X) ^ b from rfl, Polynomial.coeff_C_mul]
      change 0 ≤ 2 * ((1 + Polynomial.X) ^ b).coeff t - (1 : Polynomial ℝ).coeff t
      change (1 : Polynomial ℝ).coeff t ≤ ((1 + Polynomial.X) ^ b).coeff t at h1
      change (0 : Polynomial ℝ).coeff t ≤ ((1 + Polynomial.X) ^ b).coeff t at h0
      rw [Polynomial.coeff_zero] at h0
      linarith
    have hinc : (0 : Polynomial ℝ) ≼
        Polynomial.X ^ 2 * (1 + Polynomial.X) ^ m *
          ((1 + Polynomial.X) ^ b + Polynomial.X * (2 * (1 + Polynomial.X) ^ b - 1)) := by
      refine coeffLe_mul_of_nonneg
        (coeffLe_mul_of_nonneg (zero_coeffLe_X_pow 2) (zero_coeffLe_one_add_X_pow m)) ?_
      simpa using Polynomial.CoeffLe.add (zero_coeffLe_one_add_X_pow b)
        (coeffLe_mul_of_nonneg zero_coeffLe_X hbase)
    intro t
    have hst := hinc t
    have hi := ih t
    rw [← hstep] at hst
    simp only [Polynomial.coeff_zero, Polynomial.coeff_sub] at hst hi ⊢
    linarith

/-- For `1 < p`, a cycle `C_p` plus an isolated vertex `S_0` is coefficient-wise dominated by the
path `P_p`:
`countingPoly (cycleDigraph p) * countingPoly (vertexRootedStar 0) ≼
countingPoly (vertexRootedPath p)`. -/
theorem cycle_star_le_path {p : ℕ} (hp : 1 < p) :
    countingPoly (cycleDigraph p) * countingPoly (vertexRootedStar 0) ≼
      countingPoly (vertexRootedPath p) := by
  rw [countingPoly_cycleDigraph (by omega), countingPoly_vertexRootedStar,
    countingPoly_vertexRootedPath, pow_zero, mul_one]
  have heq : (1 + (Polynomial.X : Polynomial ℝ) ^ p) * (1 + Polynomial.X) =
      1 + Polynomial.X + Polynomial.X ^ p + Polynomial.X ^ (p + 1) := by
    rw [pow_succ]; ring
  rw [heq]
  intro t
  rw [coeff_range_X_pow (p + 2) t]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  split_ifs <;> linarith

/-- Merging two cycles `C_a` and `C_b` (`1 ≤ a`, `1 ≤ b`) into `C_{a+b}` coefficient-wise lowers
the counting polynomial:
`countingPoly (cycleDigraph (a + b)) ≼
countingPoly (cycleDigraph a) * countingPoly (cycleDigraph b)`. -/
theorem cycle_sum_le_cycle_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    countingPoly (cycleDigraph (a + b)) ≼
      countingPoly (cycleDigraph a) * countingPoly (cycleDigraph b) := by
  rw [countingPoly_cycleDigraph (by omega), countingPoly_cycleDigraph ha,
    countingPoly_cycleDigraph hb, ← coeffLe_sub_iff]
  have hdiff : (1 + (Polynomial.X : Polynomial ℝ) ^ a) * (1 + Polynomial.X ^ b) -
      (1 + Polynomial.X ^ (a + b)) = Polynomial.X ^ a + Polynomial.X ^ b := by
    rw [pow_add]; ring
  rw [hdiff]
  simpa using Polynomial.CoeffLe.add (zero_coeffLe_X_pow a) (zero_coeffLe_X_pow b)

/-- Vertex-preserving path-merging inequality: merging two paths `P_a` and `P_b` into `P_{a+b}`
plus an isolated vertex `S_0` preserves both vertex and arc counts and coefficient-wise lowers the
counting polynomial:
`countingPoly (vertexRootedStar 0) * countingPoly (vertexRootedPath (a + b)) ≼
countingPoly (vertexRootedPath a) * countingPoly (vertexRootedPath b)`. -/
theorem star_zero_mul_path_sum_le_path_mul (a b : ℕ) :
    countingPoly (vertexRootedStar 0) * countingPoly (vertexRootedPath (a + b)) ≼
      countingPoly (vertexRootedPath a) * countingPoly (vertexRootedPath b) := by
  rw [countingPoly_vertexRootedStar, pow_zero, mul_one, countingPoly_vertexRootedPath,
    countingPoly_vertexRootedPath, countingPoly_vertexRootedPath]
  intro t
  have hlhs : ((1 + (Polynomial.X : Polynomial ℝ)) *
      ∑ i ∈ Finset.range (a + b + 2), Polynomial.X ^ i).coeff t =
      if t = 0 then 1 else if t ≤ a + b + 1 then 2 else if t = a + b + 2 then 1 else 0 := by
    rw [add_mul, one_mul, Polynomial.coeff_add, coeff_range_X_pow]
    cases t with
    | zero => simp
    | succ k =>
      rw [Polynomial.coeff_X_mul, coeff_range_X_pow]
      by_cases hk1 : k + 1 ≤ a + b + 1
      · have h1 : k + 1 < a + b + 2 := by omega
        have h2 : k < a + b + 2 := by omega
        simp [hk1, h1, h2]; norm_num
      · by_cases hk2 : k + 1 = a + b + 2
        · have h1 : ¬ k + 1 < a + b + 2 := by omega
          have h2 : k < a + b + 2 := by omega
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (by omega),
            ite_eq_right hk1, ite_eq_left hk2]; norm_num
        · have h1 : ¬ k + 1 < a + b + 2 := by omega
          have h2 : ¬ k < a + b + 2 := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega),
            ite_eq_right hk1, ite_eq_right hk2, add_zero]
  have hnonneg : ∀ p ∈ Finset.antidiagonal t,
      0 ≤ (∑ i ∈ Finset.range (a + 2), (Polynomial.X : Polynomial ℝ) ^ i).coeff p.1 *
        (∑ i ∈ Finset.range (b + 2), (Polynomial.X : Polynomial ℝ) ^ i).coeff p.2 := fun p _ ↦ by
    rw [coeff_range_X_pow, coeff_range_X_pow]
    split_ifs <;> norm_num
  rw [hlhs, Polynomial.coeff_mul]
  split_ifs with h0 hle heq
  · subst h0
    have hmem : (0, 0) ∈ Finset.antidiagonal 0 := Finset.mem_antidiagonal.mpr rfl
    have hterm : (1 : ℝ) ≤
        (∑ i ∈ Finset.range (a + 2), (Polynomial.X : Polynomial ℝ) ^ i).coeff 0 *
        (∑ i ∈ Finset.range (b + 2), (Polynomial.X : Polynomial ℝ) ^ i).coeff 0 := by
      rw [coeff_range_X_pow, coeff_range_X_pow]; simp
    exact hterm.trans (Finset.single_le_sum hnonneg hmem)
  · by_cases hta : t ≤ a + 1
    · have hmem1 : (t, 0) ∈ Finset.antidiagonal t := Finset.mem_antidiagonal.mpr (add_zero t)
      have hmem2 : (t - 1, 1) ∈ Finset.antidiagonal t := Finset.mem_antidiagonal.mpr (by omega)
      have hne : (t, 0) ≠ (t - 1, 1) := by intro h; exact absurd (congrArg Prod.snd h) (by omega)
      have hsub : {(t, 0), (t - 1, 1)} ⊆ Finset.antidiagonal t := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hpair : (2 : ℝ) = ∑ p ∈ ({(t, 0), (t - 1, 1)} : Finset (ℕ × ℕ)),
          (∑ i ∈ Finset.range (a + 2), (Polynomial.X : Polynomial ℝ) ^ i).coeff p.1 *
          (∑ i ∈ Finset.range (b + 2), (Polynomial.X : Polynomial ℝ) ^ i).coeff p.2 := by
        rw [Finset.sum_pair hne, coeff_range_X_pow, coeff_range_X_pow, coeff_range_X_pow,
          coeff_range_X_pow]
        have ht1 : t < a + 2 := by omega
        have ht2 : t - 1 < a + 2 := by omega
        have hb0 : 0 < b + 2 := by omega
        have hb1 : 1 < b + 2 := by omega
        simp [ht1, ht2, hb0, hb1]; norm_num
      rw [hpair]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ hnonneg p hp
    · have htb : t - (a + 1) ≤ b := by omega
      have hmem1 : (a + 1, t - (a + 1)) ∈ Finset.antidiagonal t :=
        Finset.mem_antidiagonal.mpr (by omega)
      have hmem2 : (a, t - a) ∈ Finset.antidiagonal t :=
        Finset.mem_antidiagonal.mpr (by omega)
      have hne : (a + 1, t - (a + 1)) ≠ (a, t - a) := by
        intro h; exact absurd (congrArg Prod.fst h) (by omega)
      have hsub : {(a + 1, t - (a + 1)), (a, t - a)} ⊆ Finset.antidiagonal t := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hpair : (2 : ℝ) = ∑ p ∈ ({(a + 1, t - (a + 1)), (a, t - a)} : Finset (ℕ × ℕ)),
          (∑ i ∈ Finset.range (a + 2), (Polynomial.X : Polynomial ℝ) ^ i).coeff p.1 *
          (∑ i ∈ Finset.range (b + 2), (Polynomial.X : Polynomial ℝ) ^ i).coeff p.2 := by
        rw [Finset.sum_pair hne, coeff_range_X_pow, coeff_range_X_pow, coeff_range_X_pow,
          coeff_range_X_pow]
        have ha1 : a + 1 < a + 2 := by omega
        have ha0 : a < a + 2 := by omega
        have hb1 : t - (a + 1) < b + 2 := by omega
        have hb0 : t - a < b + 2 := by omega
        simp [ha1, ha0, hb1, hb0]; norm_num
      rw [hpair]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ hnonneg p hp
  · subst heq
    have hmem : (a + 1, b + 1) ∈ Finset.antidiagonal (a + b + 2) :=
      Finset.mem_antidiagonal.mpr (by omega)
    have hterm : (1 : ℝ) ≤
        (∑ i ∈ Finset.range (a + 2), (Polynomial.X : Polynomial ℝ) ^ i).coeff (a + 1) *
        (∑ i ∈ Finset.range (b + 2), (Polynomial.X : Polynomial ℝ) ^ i).coeff (b + 1) := by
      rw [coeff_range_X_pow, coeff_range_X_pow]
      simp [show a + 1 < a + 2 by omega, show b + 1 < b + 2 by omega]
    exact hterm.trans (Finset.single_le_sum hnonneg hmem)
  · exact Finset.sum_nonneg hnonneg

/-- Merging two paths `P_a` and `P_b` into `P_{a+b}` coefficient-wise lowers the counting
polynomial:
`countingPoly (vertexRootedPath (a + b)) ≼
countingPoly (vertexRootedPath a) * countingPoly (vertexRootedPath b)`. -/
theorem path_sum_le_path_mul (a b : ℕ) :
    countingPoly (vertexRootedPath (a + b)) ≼
      countingPoly (vertexRootedPath a) * countingPoly (vertexRootedPath b) := by
  have h1 : countingPoly (vertexRootedPath (a + b)) ≼
      countingPoly (vertexRootedStar 0) * countingPoly (vertexRootedPath (a + b)) := by
    rw [countingPoly_vertexRootedStar, pow_zero, mul_one]
    have hone : (1 : Polynomial ℝ) ≼ 1 + Polynomial.X := by
      simpa using Polynomial.CoeffLe.add (Polynomial.CoeffLe.refl 1) zero_coeffLe_X
    have h := coeffLe_mul_right_of_nonneg
      (zero_coeffLe_countingPoly (vertexRootedPath (a + b))) hone
    simpa [one_mul] using h
  exact Polynomial.CoeffLe.trans h1 (star_zero_mul_path_sum_le_path_mul a b)

end ExchangeLemmas

/-! ### Section 2: Extremal Functional Digraphs for Fixed `(n, k)` -/

section ExtremalGraphs
/-- Upper-bound extremal functional digraph `S_k ⊔ (⨆_{i : Fin (n - k - 1)} S_0)` on
`Fin (k + 1) ⊕ (Fin (n - k - 1) × Fin 1)` (formalized via `Digraph.sum` and `Digraph.sigma`). -/
def extremalUpperGraph (n k : ℕ) :
    Digraph (Fin (k + 1) ⊕ (Σ _ : Fin (n - k - 1), Fin 1)) :=
  (vertexRootedStar k).sum (Digraph.sigma fun _ : Fin (n - k - 1) ↦ vertexRootedStar 0)

/-- Lower-bound extremal functional digraph `C_k ⊔ (⨆_{i : Fin (n - k)} S_0)` on
`Fin k ⊕ (Fin (n - k) × Fin 1)`. -/
def extremalLowerGraph (n k : ℕ) :
    Digraph (Fin k ⊕ (Σ _ : Fin (n - k), Fin 1)) :=
  (cycleDigraph k).sum (Digraph.sigma fun _ : Fin (n - k) ↦ vertexRootedStar 0)

/-- Vertex count of `extremalUpperGraph n k` when `k < n`. -/
theorem card_extremalUpperGraph {n k : ℕ} (hk : k < n) :
    Fintype.card (Fin (k + 1) ⊕ (Σ _ : Fin (n - k - 1), Fin 1)) = n := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one]
  omega

/-- Vertex count of `extremalLowerGraph n k` when `k ≤ n`. -/
theorem card_extremalLowerGraph {n k : ℕ} (hk : k ≤ n) :
    Fintype.card (Fin k ⊕ (Σ _ : Fin (n - k), Fin 1)) = n := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one]
  omega

/-- `extremalUpperGraph n k` is loopless. -/
theorem isLoopless_extremalUpperGraph (n k : ℕ) : (extremalUpperGraph n k).IsLoopless := by
  rintro (u | ⟨i, u⟩) h
  · exact isLoopless_vertexRootedStar k u h
  · exact isLoopless_vertexRootedStar 0 u h.2

/-- `extremalUpperGraph n k` is functional. -/
theorem isFunctional_extremalUpperGraph (n k : ℕ) : IsFunctional (extremalUpperGraph n k) := by
  rw [extremalUpperGraph, isFunctional_sum_iff, isFunctional_sigma_iff]
  exact ⟨isFunctional_vertexRootedStar k, fun _ ↦ isFunctional_vertexRootedStar 0⟩

/-- `extremalLowerGraph n k` is loopless. -/
theorem isLoopless_extremalLowerGraph (n k : ℕ) : (extremalLowerGraph n k).IsLoopless := by
  rintro (u | ⟨i, u⟩) h
  · exact isLoopless_cycleDigraph k u h
  · exact isLoopless_vertexRootedStar 0 u h.2

/-- `extremalLowerGraph n k` is functional. -/
theorem isFunctional_extremalLowerGraph (n k : ℕ) : IsFunctional (extremalLowerGraph n k) := by
  rw [extremalLowerGraph, isFunctional_sum_iff, isFunctional_sigma_iff]
  exact ⟨isFunctional_cycleDigraph k, fun _ ↦ isFunctional_vertexRootedStar 0⟩

/-- `extremalUpperGraph n k` has exactly `k` arcs. -/
@[simp] theorem arcCount_extremalUpperGraph (n k : ℕ) :
    (extremalUpperGraph n k).arcCount = k := by
  rw [extremalUpperGraph, Digraph.arcCount_sum, arcCount_sigma]
  simp

/-- `extremalLowerGraph n k` has `k` arcs whenever `2 ≤ k`. -/
theorem arcCount_extremalLowerGraph {n k : ℕ} (hk : 2 ≤ k) :
    (extremalLowerGraph n k).arcCount = k := by
  rw [extremalLowerGraph, Digraph.arcCount_sum, arcCount_sigma,
    arcCount_cycleDigraph_of_two_le hk]
  simp

/-- Closed-form counting polynomial of `extremalUpperGraph n k`:
`(1 + X) ^ (n - k - 1) * (1 + X * (1 + X) ^ k)`. -/
@[simp] theorem countingPoly_extremalUpperGraph (n k : ℕ) :
    countingPoly (extremalUpperGraph n k) =
      (1 + Polynomial.X) ^ (n - k - 1) * (1 + Polynomial.X * (1 + Polynomial.X) ^ k) := by
  rw [extremalUpperGraph, countingPoly_sum, countingPoly_sigma, countingPoly_vertexRootedStar,
    countingPoly_vertexRootedStar]
  simp [mul_comm]

/-- Closed-form counting polynomial of `extremalLowerGraph n k` when `1 ≤ k`:
`(1 + X) ^ (n - k) * (1 + X ^ k)`. -/
@[simp] theorem countingPoly_extremalLowerGraph {n k : ℕ} (hk : 1 ≤ k) :
    countingPoly (extremalLowerGraph n k) =
      (1 + Polynomial.X) ^ (n - k) * (1 + Polynomial.X ^ k) := by
  rw [extremalLowerGraph, countingPoly_sum, countingPoly_sigma, countingPoly_cycleDigraph hk,
    countingPoly_vertexRootedStar]
  simp [mul_comm]

end ExtremalGraphs

/-! ### Section 3: Theorem 5.1, Remark 5.2 & Theorem 1.1 -/

section Theorem51
/-- Eliminating all `s` concentrated 2-cycle-rooted stars against a family of vertex-rooted stars
`d : Fin m → ℕ` (`1 ≤ m`) yields a family of `m` vertex-rooted stars with the same total vertex
count and total arc count. -/
private lemma upper_eliminate_cycles :
    ∀ (s : ℕ) (a : Fin s → ℕ) (m : ℕ) (d : Fin m → ℕ),
      1 ≤ m → (∀ i, 1 ≤ d i) →
      ∃ d' : Fin m → ℕ,
        (∀ i, 1 ≤ d' i) ∧
        (∑ i, d' i) = (∑ j, (a j + 2)) + (∑ i, d i) ∧
        (∑ i, (d' i - 1)) = (∑ j, (a j + 2)) + (∑ i, (d i - 1)) ∧
        (∏ i : Fin m, countingPoly (vertexRootedStar (d i - 1))) *
            (∏ j : Fin s, countingPoly (concentratedCycleRootedStar 2 (a j))) ≼
          ∏ i : Fin m, countingPoly (vertexRootedStar (d' i - 1)) := by
  intro s
  induction s with
  | zero =>
    intro a m d _ hd
    refine ⟨d, hd, by simp, by simp, ?_⟩
    simp only [Fin.prod_univ_zero, mul_one]
    exact Polynomial.CoeffLe.refl _
  | succ s' ih =>
    intro a m d hm hd
    let a' : Fin s' → ℕ := fun j ↦ a j.succ
    obtain ⟨d₁, hd₁, hsum₁, harc₁, hpoly₁⟩ := ih a' m d hm hd
    let i₀ : Fin m := ⟨0, hm⟩
    let d' : Fin m → ℕ := fun i ↦ if i = i₀ then a 0 + d₁ i₀ + 2 else d₁ i
    have hd' : ∀ i, 1 ≤ d' i := fun i ↦ by
      dsimp only [d']; split_ifs; · omega
      exact hd₁ i
    have hsum' : (∑ i, d' i) = (∑ j, (a j + 2)) + (∑ i, d i) := by
      have hsplit_d' : ∑ i : Fin m, d' i = d' i₀ + ∑ i ∈ Finset.univ.erase i₀, d' i :=
        (Finset.add_sum_erase Finset.univ d' (Finset.mem_univ i₀)).symm
      have hsplit_d₁ : ∑ i : Fin m, d₁ i = d₁ i₀ + ∑ i ∈ Finset.univ.erase i₀, d₁ i :=
        (Finset.add_sum_erase Finset.univ d₁ (Finset.mem_univ i₀)).symm
      have hrest : ∑ i ∈ Finset.univ.erase i₀, d' i = ∑ i ∈ Finset.univ.erase i₀, d₁ i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        simp [d', hne]
      have hdi₀ : d' i₀ = a 0 + d₁ i₀ + 2 := by simp [d']
      rw [hsplit_d', hrest, hdi₀, Fin.sum_univ_succ]
      change a 0 + d₁ i₀ + 2 + ∑ i ∈ Finset.univ.erase i₀, d₁ i =
        (a 0 + 2 + ∑ j : Fin s', (a' j + 2)) + ∑ i, d i
      omega
    have harc' : (∑ i, (d' i - 1)) = (∑ j, (a j + 2)) + (∑ i, (d i - 1)) := by
      have hsub : ∀ {q : ℕ} (f : Fin q → ℕ), (∀ i, 1 ≤ f i) →
          (∑ i, (f i - 1)) + q = ∑ i, f i := fun {q} f hf ↦ by
        have : (∑ i : Fin q, (f i - 1)) + ∑ _ : Fin q, 1 = ∑ i : Fin q, f i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have := hf i; omega
        simpa using this
      have h1 := hsub d' hd'
      have h2 := hsub d hd
      omega
    have hpoly' : (∏ i : Fin m, countingPoly (vertexRootedStar (d i - 1))) *
          (∏ j : Fin (s' + 1), countingPoly (concentratedCycleRootedStar 2 (a j))) ≼
        ∏ i : Fin m, countingPoly (vertexRootedStar (d' i - 1)) := by
      rw [Fin.prod_univ_succ, show (∏ i : Fin m, countingPoly (vertexRootedStar (d i - 1))) *
            (countingPoly (concentratedCycleRootedStar 2 (a 0)) *
              ∏ j : Fin s', countingPoly (concentratedCycleRootedStar 2 (a' j))) =
            ((∏ i : Fin m, countingPoly (vertexRootedStar (d i - 1))) *
              ∏ j : Fin s', countingPoly (concentratedCycleRootedStar 2 (a' j))) *
            countingPoly (concentratedCycleRootedStar 2 (a 0)) by ring]
      have hmul₁ : ((∏ i : Fin m, countingPoly (vertexRootedStar (d i - 1))) *
            ∏ j : Fin s', countingPoly (concentratedCycleRootedStar 2 (a' j))) *
          countingPoly (concentratedCycleRootedStar 2 (a 0)) ≼
          (∏ i : Fin m, countingPoly (vertexRootedStar (d₁ i - 1))) *
            countingPoly (concentratedCycleRootedStar 2 (a 0)) :=
        coeffLe_mul_right_of_nonneg (zero_coeffLe_countingPoly _) hpoly₁
      refine Polynomial.CoeffLe.trans hmul₁ ?_
      rw [← Finset.mul_prod_erase Finset.univ
          (fun i ↦ countingPoly (vertexRootedStar (d₁ i - 1))) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ
          (fun i ↦ countingPoly (vertexRootedStar (d' i - 1))) (Finset.mem_univ i₀)]
      have hrest : (∏ i ∈ Finset.univ.erase i₀, countingPoly (vertexRootedStar (d₁ i - 1))) =
          ∏ i ∈ Finset.univ.erase i₀, countingPoly (vertexRootedStar (d' i - 1)) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        simp [d', hne]
      rw [hrest]
      have hmul_comm : (countingPoly (vertexRootedStar (d₁ i₀ - 1)) *
            ∏ i ∈ Finset.univ.erase i₀, countingPoly (vertexRootedStar (d' i - 1))) *
          countingPoly (concentratedCycleRootedStar 2 (a 0)) =
          (countingPoly (concentratedCycleRootedStar 2 (a 0)) *
            countingPoly (vertexRootedStar (d₁ i₀ - 1))) *
          ∏ i ∈ Finset.univ.erase i₀, countingPoly (vertexRootedStar (d' i - 1)) := by ring
      rw [hmul_comm]
      refine coeffLe_mul_right_of_nonneg
        (zero_coeffLe_prod fun _ _ ↦ zero_coeffLe_countingPoly _) ?_
      have hd'i₀ : d' i₀ - 1 = a 0 + (d₁ i₀ - 1) + 2 := by
        have := hd₁ i₀; dsimp only [d']; split_ifs <;> omega
      rw [hd'i₀]
      exact coeffLe_vertexRootedStar_exchange (a 0) (d₁ i₀ - 1)
    exact ⟨d', hd', hsum', harc', hpoly'⟩

/-- Parameterized disjoint union of vertex-rooted stars `⨆ i, S_{t i - 1}` for a tuple of
positive component sizes `t : Fin m → ℕ`. -/
def parameterizedGraph {m : ℕ} (t : Fin m → ℕ) :
    Digraph (Σ i : Fin m, Fin ((t i - 1) + 1)) :=
  Digraph.sigma fun i ↦ vertexRootedStar (t i - 1)

lemma parameterizedGraph_def {m : ℕ} (t : Fin m → ℕ) :
    parameterizedGraph t = Digraph.sigma fun i ↦ vertexRootedStar (t i - 1) := rfl

/-- Counting polynomial objective `∏ i, (1 + X * (1 + X) ^ (t i - 1))` of `parameterizedGraph t`.
-/
noncomputable def objective {m : ℕ} (t : Fin m → ℕ) : Polynomial ℝ :=
  ∏ i : Fin m, (1 + Polynomial.X * (1 + Polynomial.X) ^ (t i - 1))

lemma objective_def {m : ℕ} (t : Fin m → ℕ) :
    objective t = ∏ i : Fin m, (1 + Polynomial.X * (1 + Polynomial.X) ^ (t i - 1)) := rfl

/-- Closed-form counting polynomial of `parameterizedGraph t`. -/
@[simp] theorem countingPoly_parameterizedGraph {m : ℕ} (t : Fin m → ℕ) :
    countingPoly (parameterizedGraph t) = objective t := by
  rw [parameterizedGraph_def, countingPoly_sigma, objective_def]
  refine Finset.prod_congr rfl fun i _ ↦ countingPoly_vertexRootedStar _

/-- Total arc-count functional `∑ i, (t i - 1)` on component-size tuples `t : Fin m → ℕ`. -/
def edgeCount {m : ℕ} (t : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, (t i - 1)

lemma edgeCount_def {m : ℕ} (t : Fin m → ℕ) :
    edgeCount t = ∑ i : Fin m, (t i - 1) := rfl

/-- Exact arc-count equality `(parameterizedGraph t).arcCount = edgeCount t`. -/
@[simp] theorem arcCount_parameterizedGraph {m : ℕ} (t : Fin m → ℕ) :
    (parameterizedGraph t).arcCount = edgeCount t := by
  rw [parameterizedGraph_def, arcCount_sigma, edgeCount_def]
  refine Finset.sum_congr rfl fun i _ ↦ arcCount_vertexRootedStar _

/-- Number of parts identity: if `∀ i, 1 ≤ t i`, `∑ i, t i = n`, and `edgeCount t = k`, then
`m = n - k`. -/
theorem edgeCount_eq_sub_card {m n k : ℕ} {t : Fin m → ℕ}
    (ht : ∀ i, 1 ≤ t i) (hsum : ∑ i, t i = n) (hedge : edgeCount t = k) :
    m = n - k := by
  have hadd : edgeCount t + m = ∑ i, t i := by
    rw [edgeCount_def]
    have : (∑ i : Fin m, (t i - 1)) + ∑ _ : Fin m, 1 = ∑ i : Fin m, t i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have := ht i; omega
    simpa using this
  omega

/-- Shifting a unit from a smaller star `vertexRootedStar a` (`1 ≤ a ≤ b`) to a larger star
`vertexRootedStar b` increases the product of counting polynomials:
`countingPoly (vertexRootedStar a) * countingPoly (vertexRootedStar b) ≼
countingPoly (vertexRootedStar (a - 1)) * countingPoly (vertexRootedStar (b + 1))`. -/
private lemma coeffLe_vertexRootedStar_transfer {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    countingPoly (vertexRootedStar a) * countingPoly (vertexRootedStar b) ≼
      countingPoly (vertexRootedStar (a - 1)) * countingPoly (vertexRootedStar (b + 1)) := by
  rw [countingPoly_vertexRootedStar, countingPoly_vertexRootedStar,
    countingPoly_vertexRootedStar, countingPoly_vertexRootedStar, ← coeffLe_sub_iff]
  have ha1 : (1 + (Polynomial.X : Polynomial ℝ)) ^ a =
      (1 + Polynomial.X) ^ (a - 1) * (1 + Polynomial.X) := by
    conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
  have hba : (1 + (Polynomial.X : Polynomial ℝ)) ^ (a - 1) * (1 + Polynomial.X) ^ (b - a + 1) =
      (1 + Polynomial.X) ^ b := by
    rw [← pow_add]; congr 1; omega
  have hdiff : (1 + (Polynomial.X : Polynomial ℝ) * (1 + Polynomial.X) ^ (a - 1)) *
        (1 + Polynomial.X * (1 + Polynomial.X) ^ (b + 1)) -
      (1 + Polynomial.X * (1 + Polynomial.X) ^ a) *
        (1 + Polynomial.X * (1 + Polynomial.X) ^ b) =
      Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (a - 1) *
        ((1 + Polynomial.X) ^ (b - a + 1) - 1) := by
    rw [ha1, pow_succ (1 + Polynomial.X) b]
    have hmul_b : (1 + (Polynomial.X : Polynomial ℝ)) ^ (a - 1) *
          ((1 + Polynomial.X) ^ (b - a + 1) - (1 : Polynomial ℝ)) =
        (1 + Polynomial.X) ^ b - (1 + Polynomial.X) ^ (a - 1) := by
      rw [mul_sub, mul_one, hba]
    have hmul_c : Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (a - 1) *
          ((1 + Polynomial.X) ^ (b - a + 1) - (1 : Polynomial ℝ)) =
        Polynomial.X ^ 2 * ((1 + Polynomial.X) ^ b - (1 + Polynomial.X) ^ (a - 1)) := by
      rw [mul_assoc, hmul_b]
    rw [hmul_c]
    ring
  rw [hdiff]
  exact coeffLe_mul_of_nonneg
    (coeffLe_mul_of_nonneg (zero_coeffLe_X_pow 2) (zero_coeffLe_one_add_X_pow _))
    (coeffLe_sub_iff.mpr (one_coeffLe_one_add_X_pow _))

private lemma sum_sq_le_sq_sum :
    ∀ (q : ℕ) (g : Fin q → ℕ), ∑ r, g r ^ 2 ≤ (∑ r, g r) ^ 2 := fun q ↦ by
  induction q with
  | zero => intro g; simp
  | succ q ihq =>
    intro g
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, add_sq]
    have hq := ihq (fun r ↦ g r.succ)
    have hle : g 0 ^ 2 + ∑ i : Fin q, g i.succ ^ 2 ≤ g 0 ^ 2 + (∑ i : Fin q, g i.succ) ^ 2 :=
      Nat.add_le_add_left hq _
    omega

/-- Shifting a unit from coordinate `i` (`1 < t i`) to `j` (`i ≠ j`, `t i ≤ t j`)
coefficient-wise increases `objective t`. -/
theorem objective_le_transfer {m : ℕ} (t : Fin m → ℕ) {i j : Fin m}
    (hij : i ≠ j) (hti : 1 < t i) (hle : t i ≤ t j) :
    objective t ≼
      objective (Function.update (Function.update t i (t i - 1)) j (t j + 1)) := by
  classical
  let f' : Fin m → ℕ := Function.update (Function.update t i (t i - 1)) j (t j + 1)
  have hfi' : f' i - 1 = (t i - 1) - 1 := by
    dsimp only [f']; rw [Function.update_of_ne hij, Function.update_self]
  have hfj' : f' j - 1 = (t j - 1) + 1 := by
    dsimp only [f']; rw [Function.update_self]; omega
  rw [objective_def, objective_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    ← Finset.mul_prod_erase Finset.univ
      (fun r ↦ 1 + Polynomial.X * (1 + Polynomial.X) ^ (f' r - 1)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i)
      (fun r ↦ 1 + Polynomial.X * (1 + Polynomial.X) ^ (f' r - 1))
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : (∏ r ∈ (Finset.univ.erase i).erase j,
        (1 + (Polynomial.X : Polynomial ℝ) * (1 + Polynomial.X) ^ (t r - 1))) =
      ∏ r ∈ (Finset.univ.erase i).erase j,
        (1 + Polynomial.X * (1 + Polynomial.X) ^ (f' r - 1)) := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
    have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    dsimp only [f']; rw [Function.update_of_ne hrj, Function.update_of_ne hri]
  rw [hrest, ← mul_assoc, ← mul_assoc]
  refine coeffLe_mul_right_of_nonneg
    (zero_coeffLe_prod fun r _ ↦ ?_) ?_
  · rw [← countingPoly_vertexRootedStar]; exact zero_coeffLe_countingPoly _
  · rw [hfi', hfj', ← countingPoly_vertexRootedStar, ← countingPoly_vertexRootedStar,
      ← countingPoly_vertexRootedStar, ← countingPoly_vertexRootedStar]
    exact coeffLe_vertexRootedStar_transfer (by omega) (by omega)

private lemma transfer_sum_and_sq {m k : ℕ} (f : Fin m → ℕ) (hf : ∀ r, 1 ≤ f r)
    (hfk : ∑ r, (f r - 1) = k) {i j : Fin m} (hij : i ≠ j) (hfi : 1 < f i) (hle : f i ≤ f j) :
    let f' : Fin m → ℕ := fun r ↦ if r = i then f i - 1 else if r = j then f j + 1 else f r
    (∀ r, 1 ≤ f' r) ∧ (∑ r, (f' r - 1) = k) ∧
      (∑ r, (f r - 1) ^ 2 < ∑ r, (f' r - 1) ^ 2) ∧ (∑ r, (f' r - 1) ^ 2 ≤ k ^ 2) ∧
      ((∏ r : Fin m, countingPoly (vertexRootedStar (f r - 1))) ≼
        ∏ r : Fin m, countingPoly (vertexRootedStar (f' r - 1))) := by
  classical
  intro f'
  have hf' : ∀ r, 1 ≤ f' r := fun r ↦ by
    dsimp only [f']; split_ifs <;> try omega
    exact hf r
  have hfi' : f' i - 1 = (f i - 1) - 1 := by simp [f']
  have hfj' : f' j - 1 = (f j - 1) + 1 := by
    have := hf j; simp [f', hij.symm]; omega
  have hsum_er : ∀ (g : Fin m → ℕ), ∑ r : Fin m, g r =
      g i + (g j + ∑ r ∈ (Finset.univ.erase i).erase j, g r) := fun g ↦ by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i)]
    congr 1
    exact (Finset.add_sum_erase (Finset.univ.erase i) g
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).symm
  have hfk' : ∑ r, (f' r - 1) = k := by
    have hs1 := hsum_er (fun r ↦ f' r - 1)
    have hs2 := hsum_er (fun r ↦ f r - 1)
    have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, (f' r - 1) =
        ∑ r ∈ (Finset.univ.erase i).erase j, (f r - 1) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [f', hri, hrj]
    rw [hs1, hrest, hfi', hfj']
    have h1 : 1 ≤ f i - 1 := by omega
    omega
  have hsq_lt : ∑ r, (f r - 1) ^ 2 < ∑ r, (f' r - 1) ^ 2 := by
    have hs1 := hsum_er (fun r ↦ (f' r - 1) ^ 2)
    have hs2 := hsum_er (fun r ↦ (f r - 1) ^ 2)
    have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, (f' r - 1) ^ 2 =
        ∑ r ∈ (Finset.univ.erase i).erase j, (f r - 1) ^ 2 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [f', hri, hrj]
    rw [hs1, hs2, hrest, hfi', hfj']
    set a := f i - 1; set b := f j - 1
    have ha1 : 1 ≤ a := by omega
    have hab : a ≤ b := by omega
    have hsq : (a - 1) ^ 2 + (b + 1) ^ 2 = a ^ 2 + b ^ 2 + 2 * (b - a) + 2 := by
      zify [ha1, hab]; ring
    omega
  have hsq_le : ∑ r, (f' r - 1) ^ 2 ≤ k ^ 2 := by
    have := sum_sq_le_sq_sum m (fun r ↦ f' r - 1)
    rwa [hfk'] at this
  have hpoly : (∏ r : Fin m, countingPoly (vertexRootedStar (f r - 1))) ≼
      ∏ r : Fin m, countingPoly (vertexRootedStar (f' r - 1)) := by
    have heq : f' = Function.update (Function.update f i (f i - 1)) j (f j + 1) := by
      ext r; dsimp only [f']
      by_cases hri : r = i
      · subst hri; rw [Function.update_of_ne hij, Function.update_self, ite_eq_left rfl]
      · by_cases hrj : r = j
        · subst hrj; rw [Function.update_self, ite_eq_right hri, ite_eq_left rfl]
        · rw [Function.update_of_ne hrj, Function.update_of_ne hri, ite_eq_right hri,
            ite_eq_right hrj]
    have htrans := objective_le_transfer f hij hfi hle
    rw [← heq, ← countingPoly_parameterizedGraph f, ← countingPoly_parameterizedGraph f',
      parameterizedGraph_def, parameterizedGraph_def, countingPoly_sigma, countingPoly_sigma]
      at htrans
    exact htrans
  exact ⟨hf', hfk', hsq_lt, hsq_le, hpoly⟩

private lemma base_prod_le_extremal {m k : ℕ} (hm : 1 ≤ m) (f : Fin m → ℕ)
    (hf : ∀ i, 1 ≤ f i) (hfk : ∑ i, (f i - 1) = k)
    (htwo : ¬ ∃ i j : Fin m, i ≠ j ∧ 1 < f i ∧ 1 < f j) :
    (∏ i : Fin m, countingPoly (vertexRootedStar (f i - 1))) ≼
      (1 + Polynomial.X) ^ (m - 1) * (1 + Polynomial.X * (1 + Polynomial.X) ^ k) := by
  classical
  push Not at htwo
  by_cases hex1 : ∃ i : Fin m, 1 < f i
  · obtain ⟨i₀, hi₀⟩ := hex1
    have hother : ∀ j : Fin m, j ≠ i₀ → f j = 1 := fun j hj ↦ by
      have := htwo i₀ j hj.symm hi₀
      have := hf j; omega
    have hfk₀ : f i₀ - 1 = k := by
      have hsum_er := Finset.add_sum_erase Finset.univ (fun r ↦ f r - 1) (Finset.mem_univ i₀)
      have hzero : ∑ r ∈ Finset.univ.erase i₀, (f r - 1) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by rw [hother r (Finset.mem_erase.mp hr).1]; rfl
      omega
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hfk₀]
    have hprod1 : (∏ r ∈ Finset.univ.erase i₀, countingPoly (vertexRootedStar (f r - 1))) =
        (1 + Polynomial.X) ^ (m - 1) := by
      have heq : ∏ r ∈ Finset.univ.erase i₀, countingPoly (vertexRootedStar (f r - 1)) =
          ∏ _ ∈ Finset.univ.erase i₀, (1 + Polynomial.X) := by
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        rw [hother r (Finset.mem_erase.mp hr).1, Nat.sub_self, countingPoly_vertexRootedStar,
          pow_zero, mul_one]
      rw [heq, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin]
    rw [hprod1, countingPoly_vertexRootedStar, mul_comm]
  · push Not at hex1
    have hall1 : ∀ i : Fin m, f i = 1 := fun i ↦ by have := hex1 i; have := hf i; omega
    have hk0 : k = 0 := by
      rw [← hfk]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hall1 i]; rfl
    subst hk0
    have hprod : (∏ i : Fin m, countingPoly (vertexRootedStar (f i - 1))) =
        (1 + Polynomial.X) ^ m := by
      have heq : ∏ i : Fin m, countingPoly (vertexRootedStar (f i - 1)) =
          ∏ _ : Fin m, (1 + Polynomial.X) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [hall1 i, Nat.sub_self, countingPoly_vertexRootedStar, pow_zero, mul_one]
      rw [heq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow_m : (1 + (Polynomial.X : Polynomial ℝ)) ^ m =
        (1 + Polynomial.X) ^ (m - 1) * (1 + Polynomial.X) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    rw [hprod, pow_zero, mul_one, hpow_m]

/-- For any tuple `d : Fin m → ℕ` (`1 ≤ m`, `∀ i, 1 ≤ d i`) with `edgeCount d = k`,
`objective d` is coefficient-wise bounded above by
`(1 + X) ^ (m - 1) * (1 + X * (1 + X) ^ k)`. -/
theorem objective_le_extremal {m k : ℕ} (hm : 1 ≤ m) (d : Fin m → ℕ)
    (hd : ∀ i, 1 ≤ d i) (hk : edgeCount d = k) :
    objective d ≼
      (1 + Polynomial.X) ^ (m - 1) * (1 + Polynomial.X * (1 + Polynomial.X) ^ k) := by
  have haux : ∀ B : ℕ, ∀ f : Fin m → ℕ, (∀ i, 1 ≤ f i) → (∑ i, (f i - 1) = k) →
      (k ^ 2 - ∑ i, (f i - 1) ^ 2 ≤ B) →
      (∏ i : Fin m, countingPoly (vertexRootedStar (f i - 1))) ≼
        (1 + Polynomial.X) ^ (m - 1) * (1 + Polynomial.X * (1 + Polynomial.X) ^ k) := by
    intro B
    induction B using Nat.strong_induction_on with
    | ind B ih =>
      intro f hf hfk hbound
      by_cases htwo : ∃ i j : Fin m, i ≠ j ∧ 1 < f i ∧ 1 < f j
      · obtain ⟨i, j, hij, hfi, hfj⟩ := htwo
        by_cases hle : f i ≤ f j
        · obtain ⟨hf', hfk', hsq_lt, _, hpoly⟩ := transfer_sum_and_sq f hf hfk hij hfi hle
          set f' : Fin m → ℕ :=
            fun r ↦ if r = i then f i - 1 else if r = j then f j + 1 else f r
          have hB' : k ^ 2 - ∑ r, (f' r - 1) ^ 2 < B := by omega
          exact Polynomial.CoeffLe.trans hpoly (ih _ hB' f' hf' hfk' le_rfl)
        · obtain ⟨hf', hfk', hsq_lt, _, hpoly⟩ :=
            transfer_sum_and_sq f hf hfk hij.symm hfj (by omega)
          set f' : Fin m → ℕ :=
            fun r ↦ if r = j then f j - 1 else if r = i then f i + 1 else f r
          have hB' : k ^ 2 - ∑ r, (f' r - 1) ^ 2 < B := by omega
          exact Polynomial.CoeffLe.trans hpoly (ih _ hB' f' hf' hfk' le_rfl)
      · exact base_prod_le_extremal hm f hf hfk htwo
  rw [← countingPoly_parameterizedGraph d, parameterizedGraph_def, countingPoly_sigma]
  exact haux (k ^ 2) d hd hk (Nat.sub_le _ _)

/-- For any tuple `d : Fin m → ℕ` (`1 ≤ m`, `∀ i, 1 ≤ d i`) with `∑ i, (d i - 1) = k`,
the product `∏ i, countingPoly (vertexRootedStar (d i - 1))` is coefficient-wise bounded above by
`(1 + X) ^ (m - 1) * (1 + X * (1 + X) ^ k)`. -/
private lemma prod_vertexRootedStar_le_extremal {m k : ℕ} (hm : 1 ≤ m) (d : Fin m → ℕ)
    (hd : ∀ i, 1 ≤ d i) (hk : ∑ i, (d i - 1) = k) :
    (∏ i : Fin m, countingPoly (vertexRootedStar (d i - 1))) ≼
      (1 + Polynomial.X) ^ (m - 1) * (1 + Polynomial.X * (1 + Polynomial.X) ^ k) := by
  have h := objective_le_extremal hm d hd hk
  rwa [← countingPoly_parameterizedGraph d, parameterizedGraph_def, countingPoly_sigma] at h

/-- Upper-bound extremal inequality: for any finite loopless functional digraph `G` on
`n = Fintype.card V` vertices with `k = G.arcCount < n`,
`countingPoly G ≼ countingPoly (extremalUpperGraph n k)`. -/
theorem countingPoly_le_extremalUpperGraph {V : Type*} [Fintype V] {G : Digraph V}
    (hloop : G.IsLoopless) (hfunc : IsFunctional G) (hlt : G.arcCount < Fintype.card V) :
    countingPoly G ≼ countingPoly (extremalUpperGraph (Fintype.card V) G.arcCount) := by
  classical
  obtain ⟨sv, sc, nv, nc, ℓ, hnv, hℓ, hcardV, harcG, -, h_leH, -, -⟩ :=
    countingPoly_bounds_of_isFunctional hloop hfunc
  have hsv : 1 ≤ sv := by
    by_contra hsv0
    have hz : sv = 0 := by omega
    have hsumv : (∑ i : Fin sv, nv i) = 0 := by subst hz; simp
    have harcv : (∑ i : Fin sv, (nv i - 1)) = 0 := by subst hz; simp
    omega
  let ℓ₂ : CycleLengthSpace nc := fun j ↦ ⟨2, by omega, (hℓ j).1.trans (hℓ j).2⟩
  let ℓG : CycleLengthSpace nc := fun j ↦ ⟨ℓ j, by have := (hℓ j).1; omega, (hℓ j).2⟩
  have hle_space : ℓ₂ ≤ ℓG := fun j ↦ (hℓ j).1
  have hH_le_I₂ : countingPoly (graphI nv nc ℓG) ≼ countingPoly (graphI nv nc ℓ₂) :=
    countingPoly_graphI_antitone_coord nv nc hle_space
  rw [countingPoly_graphHOfSizes (fun j ↦ by have := (hℓ j).1; omega)] at h_leH
  rw [countingPoly_graphI, countingPoly_graphI] at hH_le_I₂
  have hG_eq : (∏ i : Fin sv, (1 + (Polynomial.X : Polynomial ℝ) *
          (1 + Polynomial.X) ^ (nv i - 1))) *
        (∏ j : Fin sc, (1 + Polynomial.X ^ (ℓG j).1 * (1 + Polynomial.X) ^ (nc j - (ℓG j).1))) =
      (∏ i : Fin sv, (1 + Polynomial.X * (1 + Polynomial.X) ^ (nv i - 1))) *
        (∏ j : Fin sc, (1 + Polynomial.X ^ ℓ j * (1 + Polynomial.X) ^ (nc j - ℓ j))) := rfl
  rw [hG_eq] at hH_le_I₂
  have hI₂_lhs : (∏ i : Fin sv, (1 + (Polynomial.X : Polynomial ℝ) *
        (1 + Polynomial.X) ^ (nv i - 1))) =
      ∏ i : Fin sv, countingPoly (vertexRootedStar (nv i - 1)) := by
    refine Finset.prod_congr rfl fun i _ ↦ (countingPoly_vertexRootedStar _).symm
  have hI₂_rhs : (∏ j : Fin sc, (1 + (Polynomial.X : Polynomial ℝ) ^ (ℓ₂ j).1 *
        (1 + Polynomial.X) ^ (nc j - (ℓ₂ j).1))) =
      ∏ j : Fin sc, countingPoly (concentratedCycleRootedStar 2 (nc j - 2)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change 1 + (Polynomial.X : Polynomial ℝ) ^ 2 * (1 + Polynomial.X) ^ (nc j - 2) = _
    rw [countingPoly_concentratedCycleRootedStar (by omega)]
  rw [hI₂_lhs] at h_leH
  rw [hI₂_lhs, hI₂_rhs] at hH_le_I₂
  obtain ⟨d', hd', hsum', harc', hpoly'⟩ :=
    upper_eliminate_cycles sc (fun j ↦ nc j - 2) sv nv hsv hnv
  have hsum_nc : (∑ j : Fin sc, (nc j - 2 + 2)) = ∑ j : Fin sc, nc j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have := (hℓ j).1; have := (hℓ j).2; omega
  have harc_d' : ∑ i : Fin sv, (d' i - 1) = G.arcCount := by omega
  have hsv_eq : sv - 1 = Fintype.card V - G.arcCount - 1 := by
    have hsub : (∑ i : Fin sv, (d' i - 1)) + sv = ∑ i : Fin sv, d' i := by
      have : (∑ i : Fin sv, (d' i - 1)) + ∑ _ : Fin sv, 1 = ∑ i : Fin sv, d' i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have := hd' i; omega
      simpa using this
    omega
  rw [countingPoly_extremalUpperGraph, ← hsv_eq]
  have hfinal := Polynomial.CoeffLe.trans hpoly'
    (prod_vertexRootedStar_le_extremal hsv d' hd' harc_d')
  exact Polynomial.CoeffLe.trans h_leH (Polynomial.CoeffLe.trans hH_le_I₂ hfinal)

/-- Merging `m` cycles `C_{nc j}` (`1 ≤ nc j`, `1 ≤ m`) gives
`countingPoly (cycleDigraph (∑ j, nc j)) ≼ ∏ j, countingPoly (cycleDigraph (nc j))`. -/
private lemma cycle_prod_ge_sum :
    ∀ (m : ℕ) (nc : Fin m → ℕ), 1 ≤ m → (∀ j, 1 ≤ nc j) →
      countingPoly (cycleDigraph (∑ j, nc j)) ≼
        ∏ j : Fin m, countingPoly (cycleDigraph (nc j)) := by
  intro m
  induction m with
  | zero => intro _ hm; omega
  | succ m' ih =>
    intro nc _ hnc
    cases m' with
    | zero =>
      rw [Fin.sum_univ_one, Fin.prod_univ_one]
    | succ q =>
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
      have hsum_pos : 1 ≤ ∑ j : Fin (q + 1), nc j.succ := by
        have h1 : 1 ≤ nc (Fin.succ (0 : Fin (q + 1))) := hnc _
        have h2 : nc (Fin.succ (0 : Fin (q + 1))) ≤ ∑ j : Fin (q + 1), nc j.succ :=
          Finset.single_le_sum (f := fun j : Fin (q + 1) ↦ nc j.succ)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (q + 1)))
        exact h1.trans h2
      have hmerge := cycle_sum_le_cycle_mul (hnc 0) hsum_pos
      have hih := ih (fun j ↦ nc j.succ) (by omega) (fun j ↦ hnc j.succ)
      exact Polynomial.CoeffLe.trans hmerge
        (coeffLe_mul_left_of_nonneg (zero_coeffLe_countingPoly _) hih)

/-- Vertex-preserving merge of `m` paths `P_{d i}` (`1 ≤ m`):
`(1 + X) ^ (m - 1) * countingPoly (vertexRootedPath (∑ i, d i)) ≼
∏ i, countingPoly (vertexRootedPath (d i))`. -/
private lemma star_pow_mul_path_prod_ge_sum :
    ∀ (m : ℕ) (d : Fin m → ℕ), 1 ≤ m →
      (1 + Polynomial.X) ^ (m - 1) * countingPoly (vertexRootedPath (∑ i, d i)) ≼
        ∏ i : Fin m, countingPoly (vertexRootedPath (d i)) := by
  intro m
  induction m with
  | zero => intro _ hm; omega
  | succ m' ih =>
    intro d _
    cases m' with
    | zero =>
      rw [Fin.sum_univ_one, Fin.prod_univ_one]
      simp only [Nat.sub_self, pow_zero, one_mul]
      exact Polynomial.CoeffLe.refl _
    | succ q =>
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
      have hm_eq : (1 + (Polynomial.X : Polynomial ℝ)) ^ (q + 2 - 1) *
          countingPoly (vertexRootedPath (d 0 + ∑ i : Fin (q + 1), d i.succ)) =
          (1 + Polynomial.X) ^ (q + 1 - 1) *
            (countingPoly (vertexRootedStar 0) *
              countingPoly (vertexRootedPath (d 0 + ∑ i : Fin (q + 1), d i.succ))) := by
        rw [countingPoly_vertexRootedStar, pow_zero, mul_one]
        conv_lhs => rw [show q + 2 - 1 = (q + 1 - 1) + 1 by omega, pow_succ]
        ring
      rw [hm_eq]
      have hstep1 : (1 + (Polynomial.X : Polynomial ℝ)) ^ (q + 1 - 1) *
            (countingPoly (vertexRootedStar 0) *
              countingPoly (vertexRootedPath (d 0 + ∑ i : Fin (q + 1), d i.succ))) ≼
          (1 + Polynomial.X) ^ (q + 1 - 1) *
            (countingPoly (vertexRootedPath (d 0)) *
              countingPoly (vertexRootedPath (∑ i : Fin (q + 1), d i.succ))) :=
        coeffLe_mul_left_of_nonneg (zero_coeffLe_one_add_X_pow _)
          (star_zero_mul_path_sum_le_path_mul _ _)
      have hcomm : (1 + (Polynomial.X : Polynomial ℝ)) ^ (q + 1 - 1) *
            (countingPoly (vertexRootedPath (d 0)) *
              countingPoly (vertexRootedPath (∑ i : Fin (q + 1), d i.succ))) =
          countingPoly (vertexRootedPath (d 0)) *
            ((1 + Polynomial.X) ^ (q + 1 - 1) *
              countingPoly (vertexRootedPath (∑ i : Fin (q + 1), d i.succ))) := by ring
      rw [hcomm] at hstep1
      exact Polynomial.CoeffLe.trans hstep1
        (coeffLe_mul_left_of_nonneg (zero_coeffLe_countingPoly _)
          (ih (fun i ↦ d i.succ) (by omega)))

/-- Merging a path `P_p` and a nonempty cycle `C_c` (`1 ≤ c`) into `S_0 ⊔ C_{p + c}` preserves
vertex and arc counts and lowers the counting polynomial:
`(1 + X) * countingPoly (cycleDigraph (p + c)) ≼
countingPoly (vertexRootedPath p) * countingPoly (cycleDigraph c)`. -/
theorem star_zero_mul_cycle_add_le_path_mul_cycle (p c : ℕ) (hc : 1 ≤ c) :
    (1 + Polynomial.X) * countingPoly (cycleDigraph (p + c)) ≼
      countingPoly (vertexRootedPath p) * countingPoly (cycleDigraph c) := by
  rw [countingPoly_cycleDigraph (by omega), countingPoly_vertexRootedPath,
    countingPoly_cycleDigraph hc]
  have hrhs : (∑ i ∈ Finset.range (p + 2), (Polynomial.X : Polynomial ℝ) ^ i) *
        (1 + Polynomial.X ^ c) =
      (∑ i ∈ Finset.range (p + 2), Polynomial.X ^ i) +
        ∑ i ∈ Finset.range (p + 2), Polynomial.X ^ (i + c) := by
    rw [mul_add, mul_one, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (pow_add Polynomial.X i c).symm
  rw [hrhs]
  have hlhs : (1 + (Polynomial.X : Polynomial ℝ)) * (1 + Polynomial.X ^ (p + c)) =
      (1 + Polynomial.X) + (Polynomial.X ^ (p + c) + Polynomial.X ^ (p + 1 + c)) := by
    rw [show p + 1 + c = (p + c) + 1 by omega, pow_succ Polynomial.X (p + c)]; ring
  rw [hlhs]
  refine Polynomial.CoeffLe.add ?_ ?_
  · have h01 : 1 + (Polynomial.X : Polynomial ℝ) = ∑ i ∈ Finset.range 2, Polynomial.X ^ i := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    rw [h01]
    intro t
    rw [coeff_range_X_pow, coeff_range_X_pow]
    split_ifs <;> linarith
  · intro t
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow,
      show (∑ i ∈ Finset.range (p + 2), (Polynomial.X : Polynomial ℝ) ^ (i + c)).coeff t =
        ∑ i ∈ Finset.range (p + 2), ((Polynomial.X : Polynomial ℝ) ^ (i + c)).coeff t from
      map_sum (Polynomial.lcoeff ℝ t) _ _]
    simp only [Polynomial.coeff_X_pow]
    have hnonneg : ∀ i ∈ Finset.range (p + 2), (0 : ℝ) ≤ if t = i + c then 1 else 0 := fun i _ ↦ by
      split_ifs <;> norm_num
    by_cases ht1 : t = p + c
    · subst ht1
      have hne : p + c ≠ p + 1 + c := by omega
      simp only [↓reduceIte, hne, add_zero]
      have hmem : p ∈ Finset.range (p + 2) := Finset.mem_range.mpr (by omega)
      have h1 : (1 : ℝ) = if p + c = p + c then 1 else 0 := by simp
      calc (1 : ℝ) = if p + c = p + c then 1 else 0 := h1
        _ ≤ ∑ i ∈ Finset.range (p + 2), if p + c = i + c then 1 else 0 :=
            Finset.single_le_sum hnonneg hmem
    · by_cases ht2 : t = p + 1 + c
      · subst ht2
        simp only [ht1, ↓reduceIte, zero_add]
        have hmem : p + 1 ∈ Finset.range (p + 2) := Finset.mem_range.mpr (by omega)
        have h1 : (1 : ℝ) = if p + 1 + c = p + 1 + c then 1 else 0 := by simp
        calc (1 : ℝ) = if p + 1 + c = p + 1 + c then 1 else 0 := h1
          _ ≤ ∑ i ∈ Finset.range (p + 2), if p + 1 + c = i + c then 1 else 0 :=
              Finset.single_le_sum hnonneg hmem
      · simp only [ht1, ht2, ↓reduceIte, add_zero]
        exact Finset.sum_nonneg hnonneg

/-- Lower-bound extremal inequality: for any finite loopless functional digraph `G` on
`n = Fintype.card V` vertices with `1 < G.arcCount` and `G.arcCount < n`,
`countingPoly (extremalLowerGraph n G.arcCount) ≼ countingPoly G`. -/
theorem extremalLowerGraph_le_countingPoly {V : Type*} [Fintype V] {G : Digraph V}
    (hloop : G.IsLoopless) (hfunc : IsFunctional G) (hgt : 1 < G.arcCount)
    (hlt : G.arcCount < Fintype.card V) :
    countingPoly (extremalLowerGraph (Fintype.card V) G.arcCount) ≼ countingPoly G := by
  classical
  obtain ⟨sv, sc, nv, nc, ℓ, hnv, hℓ, hcardV, harcG, hF_le, -, -, -⟩ :=
    countingPoly_bounds_of_isFunctional hloop hfunc
  have hsv : 1 ≤ sv := by
    by_contra hsv0
    have hz : sv = 0 := by omega
    have hsumv : (∑ i : Fin sv, nv i) = 0 := by subst hz; simp
    have harcv : (∑ i : Fin sv, (nv i - 1)) = 0 := by subst hz; simp
    omega
  rw [countingPoly_extremalLowerGraph (by omega)]
  have hF_rewrite : countingPoly (graphFOfSizes nv nc) =
      (∏ i : Fin sv, countingPoly (vertexRootedPath (nv i - 1))) *
      (∏ j : Fin sc, countingPoly (cycleDigraph (nc j))) := by
    rw [countingPoly_graphFOfSizes hnv fun j ↦ by have := (hℓ j).1; have := (hℓ j).2; omega]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [countingPoly_vertexRootedPath,
        show nv i - 1 + 2 = nv i + 1 by have := hnv i; omega]
    · refine Finset.prod_congr rfl fun j _ ↦
        (countingPoly_cycleDigraph (by have := (hℓ j).1; have := (hℓ j).2; omega)).symm
  rw [hF_rewrite] at hF_le
  refine Polynomial.CoeffLe.trans ?_ hF_le
  set p : ℕ := ∑ i : Fin sv, (nv i - 1)
  set c : ℕ := ∑ j : Fin sc, nc j
  have hpc : p + c = G.arcCount := harcG.symm
  have hsv_card : p + sv = ∑ i : Fin sv, nv i := by
    have : (∑ i : Fin sv, (nv i - 1)) + ∑ _ : Fin sv, 1 = ∑ i : Fin sv, nv i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have := hnv i; omega
    simpa [p] using this
  have hsv_eq : sv = Fintype.card V - G.arcCount := by omega
  have hpath_le : (1 + Polynomial.X) ^ (sv - 1) * countingPoly (vertexRootedPath p) ≼
      ∏ i : Fin sv, countingPoly (vertexRootedPath (nv i - 1)) :=
    star_pow_mul_path_prod_ge_sum sv (fun i ↦ nv i - 1) hsv
  by_cases hsc : sc = 0
  · subst hsc
    have hc0 : c = 0 := by simp [c]
    have hp_eq : p = G.arcCount := by omega
    have hprod_cyc : (∏ j : Fin 0, countingPoly (cycleDigraph (nc j))) = 1 := by simp
    rw [hprod_cyc, mul_one, ← hsv_eq, ← hp_eq]
    have heq_sv : (1 + (Polynomial.X : Polynomial ℝ)) ^ sv * (1 + Polynomial.X ^ p) =
        (1 + Polynomial.X) ^ (sv - 1) *
          (countingPoly (cycleDigraph p) * countingPoly (vertexRootedStar 0)) := by
      rw [countingPoly_cycleDigraph (by omega), countingPoly_vertexRootedStar, pow_zero, mul_one]
      conv_lhs => rw [show sv = (sv - 1) + 1 by omega, pow_succ]
      ring
    rw [heq_sv]
    exact Polynomial.CoeffLe.trans
      (coeffLe_mul_left_of_nonneg (zero_coeffLe_one_add_X_pow _) (cycle_star_le_path (by omega)))
      hpath_le
  · have hsc_pos : 1 ≤ sc := Nat.pos_of_ne_zero hsc
    have hnc_pos : ∀ j : Fin sc, 1 ≤ nc j := fun j ↦ by
      have := (hℓ j).1; have := (hℓ j).2; omega
    have hc_pos : 1 ≤ c := by
      calc 1 ≤ nc ⟨0, hsc_pos⟩ := hnc_pos _
        _ ≤ ∑ j : Fin sc, nc j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    have hcyc_le : countingPoly (cycleDigraph c) ≼
        ∏ j : Fin sc, countingPoly (cycleDigraph (nc j)) :=
      cycle_prod_ge_sum sc nc hsc_pos hnc_pos
    have hmul_le : ((1 + Polynomial.X) ^ (sv - 1) * countingPoly (vertexRootedPath p)) *
          countingPoly (cycleDigraph c) ≼
        (∏ i : Fin sv, countingPoly (vertexRootedPath (nv i - 1))) *
          (∏ j : Fin sc, countingPoly (cycleDigraph (nc j))) :=
      coeffLe_mul
        (coeffLe_mul_of_nonneg (zero_coeffLe_one_add_X_pow _) (zero_coeffLe_countingPoly _))
        (zero_coeffLe_countingPoly _) hpath_le hcyc_le
    refine Polynomial.CoeffLe.trans ?_ hmul_le
    have heq_sv : (1 + (Polynomial.X : Polynomial ℝ)) ^ (Fintype.card V - G.arcCount) *
          (1 + Polynomial.X ^ G.arcCount) =
        (1 + Polynomial.X) ^ (sv - 1) *
          ((1 + Polynomial.X) * countingPoly (cycleDigraph (p + c))) := by
      rw [← hsv_eq, ← hpc, countingPoly_cycleDigraph (by omega)]
      conv_lhs => rw [show sv = (sv - 1) + 1 by omega, pow_succ]
      ring
    have heq_rhs : ((1 + (Polynomial.X : Polynomial ℝ)) ^ (sv - 1) *
          countingPoly (vertexRootedPath p)) * countingPoly (cycleDigraph c) =
        (1 + Polynomial.X) ^ (sv - 1) *
          (countingPoly (vertexRootedPath p) * countingPoly (cycleDigraph c)) := by ring
    rw [heq_sv, heq_rhs]
    exact coeffLe_mul_left_of_nonneg (zero_coeffLe_one_add_X_pow _)
      (star_zero_mul_cycle_add_le_path_mul_cycle p c hc_pos)

/-- Combined extremal bounds for any finite loopless functional digraph `G` on
`n = Fintype.card V` vertices with `k = G.arcCount < n`. -/
theorem extremal_digraph_bounds {V : Type*} [Fintype V] {G : Digraph V}
    (hloop : G.IsLoopless) (hfunc : IsFunctional G) (hlt : G.arcCount < Fintype.card V) :
    countingPoly G ≼ countingPoly (extremalUpperGraph (Fintype.card V) G.arcCount) ∧
    countingPoly (extremalUpperGraph (Fintype.card V) G.arcCount) =
      (1 + Polynomial.X) ^ (Fintype.card V - G.arcCount - 1) *
        (1 + Polynomial.X * (1 + Polynomial.X) ^ G.arcCount) ∧
    (1 < G.arcCount →
      countingPoly (extremalLowerGraph (Fintype.card V) G.arcCount) ≼ countingPoly G ∧
      countingPoly (extremalLowerGraph (Fintype.card V) G.arcCount) =
        (1 + Polynomial.X) ^ (Fintype.card V - G.arcCount) *
          (1 + Polynomial.X ^ G.arcCount)) :=
  ⟨countingPoly_le_extremalUpperGraph hloop hfunc hlt,
   countingPoly_extremalUpperGraph (Fintype.card V) G.arcCount,
   fun hgt ↦ ⟨extremalLowerGraph_le_countingPoly hloop hfunc hgt hlt,
     countingPoly_extremalLowerGraph (by omega)⟩⟩

/-- Zero-arc boundary case: a finite functional digraph with `arcCount = 0` has `G = ⊥` and
counting polynomial `(1 + X) ^ (Fintype.card V)`. -/
theorem countingPoly_of_arcCount_eq_zero {V : Type*} [Fintype V] {G : Digraph V}
    (harc : G.arcCount = 0) :
    G = ⊥ ∧ countingPoly G = (1 + Polynomial.X) ^ Fintype.card V := by
  have hbot : G = ⊥ := Digraph.arcCount_eq_zero_iff.mp harc
  exact ⟨hbot, hbot ▸ countingPoly_bot⟩

/-- Single-arc boundary case: any finite loopless functional digraph with `arcCount = 1` is
isomorphic to `extremalUpperGraph (Fintype.card V) 1` (`S_1 ⊔ ⨆ S_0`) and has counting
polynomial `(1 + X + X ^ 2) * (1 + X) ^ (Fintype.card V - 2)`. -/
theorem countingPoly_of_arcCount_eq_one {V : Type*} [Fintype V] {G : Digraph V}
    (hloop : G.IsLoopless) (hfunc : IsFunctional G) (harc : G.arcCount = 1) :
    Nonempty (G.Iso (extremalUpperGraph (Fintype.card V) 1)) ∧
    countingPoly G = (1 + Polynomial.X + Polynomial.X ^ 2) *
      (1 + Polynomial.X) ^ (Fintype.card V - 2) := by
  classical
  have hcard1 : (outActiveFinset G).card = 1 := by
    rw [hfunc.card_outActiveFinset_eq_arcCount, harc]
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard1
  have hu_act : IsOutActive G u := mem_outActiveFinset_iff.mp (hu_eq ▸ Finset.mem_singleton_self u)
  obtain ⟨v, huv⟩ := hu_act
  have huv_ne : u ≠ v := fun h ↦ hloop u (h ▸ huv)
  have hG_adj : ∀ x y : V, G.Adj x y ↔ x = u ∧ y = v := fun x y ↦ by
    refine ⟨fun hxy ↦ ?_, ?_⟩
    · have hx : x ∈ outActiveFinset G := mem_outActiveFinset_iff.mpr ⟨y, hxy⟩
      rw [hu_eq, Finset.mem_singleton] at hx
      subst hx
      exact ⟨rfl, hfunc.eq_of_adj hxy huv⟩
    · rintro ⟨rfl, rfl⟩; exact huv
  have hcard_ge : 2 ≤ Fintype.card V := by
    have hle := Fintype.card_le_of_injective (fun b : Bool ↦ if b then u else v) fun b₁ b₂ h ↦ by
      cases b₁ <;> cases b₂ <;> simp_all [huv_ne.symm]
    simpa using hle
  let rest : Finset V := (Finset.univ.erase u).erase v
  have hrest_card : rest.card = Fintype.card V - 1 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  let e_rest : ↥rest ≃ Fin (Fintype.card V - 1 - 1) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrest_card])
  let e : V ≃ Fin (1 + 1) ⊕ (Σ _ : Fin (Fintype.card V - 1 - 1), Fin 1) :=
    { toFun := fun x ↦
        if hxv : x = v then Sum.inl 0
        else if hxu : x = u then Sum.inl 1
        else Sum.inr ⟨e_rest ⟨x, Finset.mem_erase.mpr
          ⟨hxv, Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ x⟩⟩⟩, 0⟩
      invFun := Sum.elim (Fin.cases v fun _ ↦ u) (fun p ↦ (e_rest.symm p.1).1)
      left_inv := fun x ↦ by
        by_cases hxv : x = v
        · subst hxv; simp
        · by_cases hxu : x = u
          · subst hxu
            dsimp only
            rw [dite_eq_right huv_ne, dite_eq_left rfl]
            rfl
          · simp [hxv, hxu]
      right_inv := by
        rintro (i | ⟨i, j⟩)
        · fin_cases i
          · simp
          · dsimp only [Sum.elim_inl]
            have h1 : Fin.cases v (fun _ : Fin 1 ↦ u) ⟨1, Nat.lt_succ_self 1⟩ = u := rfl
            rw [h1, dite_eq_right huv_ne, dite_eq_left rfl]; rfl
        · have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          have hmem := (e_rest.symm i).2
          have hne_v : (e_rest.symm i).1 ≠ v := (Finset.mem_erase.mp hmem).1
          have hne_u : (e_rest.symm i).1 ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
          simp [hne_v, hne_u] }
  have hiso : G.Iso (extremalUpperGraph (Fintype.card V) 1) :=
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by
        change (extremalUpperGraph (Fintype.card V) 1).Adj (e x) (e y) ↔ G.Adj x y
        rw [hG_adj]
        have hx_u : e u = Sum.inl 1 := by
          change (if hxv : (u : V) = v then Sum.inl 0
            else if hxu : u = u then Sum.inl 1 else _) = Sum.inl 1
          rw [dite_eq_right huv_ne, dite_eq_left rfl]
        have hx_v : e v = Sum.inl 0 := by simp [e]
        by_cases hxu : x = u <;> by_cases hyv : y = v
        · subst hxu; subst hyv; rw [hx_u, hx_v]
          simp [extremalUpperGraph, Digraph.sum_def, vertexRootedStar_adj]
        · subst hxu
          have hiff : ¬ (extremalUpperGraph (Fintype.card V) 1).Adj (Sum.inl 1) (e y) := by
            have hy_ne : e y ≠ Sum.inl 0 := fun heq ↦ hyv (e.injective (heq.trans hx_v.symm))
            cases he : e y with
            | inl j =>
              have hj : j = 1 := by
                fin_cases j
                · exact (hy_ne he).elim
                · rfl
              subst hj; simp [extremalUpperGraph, Digraph.sum_def, vertexRootedStar_adj]
            | inr p => simp [extremalUpperGraph, Digraph.sum_def]
          rw [hx_u]
          simp [hyv, hiff]
        · subst hyv
          have hiff : ¬ (extremalUpperGraph (Fintype.card V) 1).Adj (e x) (Sum.inl 0) := by
            have hx_ne : e x ≠ Sum.inl 1 := fun heq ↦ hxu (e.injective (heq.trans hx_u.symm))
            cases he : e x with
            | inl i =>
              have hi : i = 0 := by
                fin_cases i
                · rfl
                · exact (hx_ne he).elim
              subst hi; simp [extremalUpperGraph, Digraph.sum_def, vertexRootedStar_adj]
            | inr p => simp [extremalUpperGraph, Digraph.sum_def]
          rw [hx_v]
          simp [hxu, hiff]
        · have hiff : ¬ (extremalUpperGraph (Fintype.card V) 1).Adj (e x) (e y) := by
            have hy_ne : e y ≠ Sum.inl 0 := fun heq ↦ hyv (e.injective (heq.trans hx_v.symm))
            cases he₁ : e x with
            | inl i =>
              cases he₂ : e y with
              | inl j =>
                have hj : j = 1 := by
                  fin_cases j
                  · exact (hy_ne he₂).elim
                  · rfl
                subst hj; simp [extremalUpperGraph, Digraph.sum_def, vertexRootedStar_adj]
              | inr q => simp [extremalUpperGraph, Digraph.sum_def]
            | inr p =>
              cases he₂ : e y with
              | inl j => simp [extremalUpperGraph, Digraph.sum_def]
              | inr q =>
                have hp0 : p.2 = 0 := Subsingleton.elim p.2 0
                simp [extremalUpperGraph, Digraph.sum_def, Digraph.sigma_def,
                  vertexRootedStar_adj, hp0]
          simp [hxu, hiff] }
  have hpoly : countingPoly G = (1 + Polynomial.X + Polynomial.X ^ 2) *
      (1 + Polynomial.X) ^ (Fintype.card V - 2) := by
    rw [countingPoly_eq_of_iso hiso, countingPoly_extremalUpperGraph]
    have h1 : (1 + (Polynomial.X : Polynomial ℝ) * (1 + Polynomial.X) ^ 1) =
        1 + Polynomial.X + Polynomial.X ^ 2 := by ring
    rw [h1, show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega, mul_comm]
  exact ⟨⟨hiso⟩, hpoly⟩

private lemma coeff_one_add_X_pow (m t : ℕ) :
    ((1 + (Polynomial.X : Polynomial ℝ)) ^ m).coeff t = (m.choose t : ℝ) := by
  rw [add_comm 1 Polynomial.X, add_pow]
  simp only [one_pow, mul_one]
  rw [show (∑ x ∈ Finset.range (m + 1), (Polynomial.X : Polynomial ℝ) ^ x * ↑(m.choose x)).coeff t =
      ∑ x ∈ Finset.range (m + 1),
        ((Polynomial.X : Polynomial ℝ) ^ x * ↑(m.choose x)).coeff t from
    map_sum (Polynomial.lcoeff ℝ t) _ _]
  by_cases htm : t ≤ m
  · rw [Finset.sum_eq_single t]
    · simp [Polynomial.coeff_X_pow]
    · intro x _ hx; simp [Polynomial.coeff_X_pow, hx.symm]
    · intro hm; exact (hm (Finset.mem_range.mpr (by omega))).elim
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, Finset.sum_eq_zero]
    intro x hx; rw [Finset.mem_range] at hx
    rw [Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow, ite_eq_right (by omega), zero_mul]

/-- Cardinality bounds on successor-closed subsets of fixed size: for any finite loopless
functional digraph `G` on `n = Fintype.card V` vertices with `k = G.arcCount < n` and any
`q : ℕ`, the number of successor-closed subsets of `G` of size `q` is at most
`(n - k - 1).choose q + (n - 1).choose (q - 1)` (using `0` when `q = 0`), and when `1 < k`, at
least `(n - k).choose q + (n - k).choose (q - k)` (using `0` when `q < k`). -/
theorem successorClosed_card_bounds {V : Type*} [Fintype V] {G : Digraph V}
    (hloop : G.IsLoopless) (hfunc : IsFunctional G) (hlt : G.arcCount < Fintype.card V)
    (q : ℕ) :
    ((successorClosedFinset G).filter (fun U ↦ U.card = q)).card ≤
      (Fintype.card V - G.arcCount - 1).choose q +
        (if q = 0 then 0 else (Fintype.card V - 1).choose (q - 1)) ∧
    (1 < G.arcCount →
      (Fintype.card V - G.arcCount).choose q +
        (if q < G.arcCount then 0 else (Fintype.card V - G.arcCount).choose (q - G.arcCount)) ≤
      ((successorClosedFinset G).filter (fun U ↦ U.card = q)).card) := by
  have hub := countingPoly_le_extremalUpperGraph hloop hfunc hlt q
  rw [coeff_countingPoly, countingPoly_extremalUpperGraph] at hub
  have hub_rhs : ((1 + (Polynomial.X : Polynomial ℝ)) ^ (Fintype.card V - G.arcCount - 1) *
        (1 + Polynomial.X * (1 + Polynomial.X) ^ G.arcCount)).coeff q =
      ↑((Fintype.card V - G.arcCount - 1).choose q +
        (if q = 0 then 0 else (Fintype.card V - 1).choose (q - 1))) := by
    have hexpand : (1 + (Polynomial.X : Polynomial ℝ)) ^ (Fintype.card V - G.arcCount - 1) *
          (1 + Polynomial.X * (1 + Polynomial.X) ^ G.arcCount) =
        (1 + Polynomial.X) ^ (Fintype.card V - G.arcCount - 1) +
          Polynomial.X * (1 + Polynomial.X) ^ (Fintype.card V - 1) := by
      have hpow : (1 + (Polynomial.X : Polynomial ℝ)) ^ (Fintype.card V - G.arcCount - 1) *
            (1 + Polynomial.X) ^ G.arcCount = (1 + Polynomial.X) ^ (Fintype.card V - 1) := by
        rw [← pow_add]; congr 1; omega
      calc (1 + Polynomial.X) ^ (Fintype.card V - G.arcCount - 1) *
            (1 + Polynomial.X * (1 + Polynomial.X) ^ G.arcCount)
        _ = (1 + Polynomial.X) ^ (Fintype.card V - G.arcCount - 1) +
              Polynomial.X * ((1 + Polynomial.X) ^ (Fintype.card V - G.arcCount - 1) *
                (1 + Polynomial.X) ^ G.arcCount) := by ring
        _ = (1 + Polynomial.X) ^ (Fintype.card V - G.arcCount - 1) +
              Polynomial.X * (1 + Polynomial.X) ^ (Fintype.card V - 1) := by rw [hpow]
    rw [hexpand, Polynomial.coeff_add, coeff_one_add_X_pow]
    cases q with
    | zero => simp
    | succ r =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Polynomial.coeff_X_mul, coeff_one_add_X_pow, Nat.add_sub_cancel, Nat.cast_add]
  have hupper : ((successorClosedFinset G).filter (fun U ↦ U.card = q)).card ≤
      (Fintype.card V - G.arcCount - 1).choose q +
        (if q = 0 then 0 else (Fintype.card V - 1).choose (q - 1)) := by
    rw [hub_rhs] at hub; exact_mod_cast hub
  refine ⟨hupper, fun hgt ↦ ?_⟩
  have hlb := extremalLowerGraph_le_countingPoly hloop hfunc hgt hlt q
  rw [countingPoly_extremalLowerGraph (by omega), coeff_countingPoly] at hlb
  have hlb_lhs : ((1 + (Polynomial.X : Polynomial ℝ)) ^ (Fintype.card V - G.arcCount) *
        (1 + Polynomial.X ^ G.arcCount)).coeff q =
      ↑((Fintype.card V - G.arcCount).choose q +
        (if q < G.arcCount then 0 else (Fintype.card V - G.arcCount).choose (q - G.arcCount))) := by
    rw [mul_add, mul_one, Polynomial.coeff_add, coeff_one_add_X_pow, Polynomial.coeff_mul_X_pow']
    by_cases hq : q < G.arcCount
    · have hnot : ¬ G.arcCount ≤ q := by omega
      simp [hq, hnot]
    · have hge : G.arcCount ≤ q := by omega
      simp [hq, hge, coeff_one_add_X_pow]
  rw [hlb_lhs] at hlb
  exact_mod_cast hlb

end Theorem51

/-! ### Section 4: Section 5 Formalization Note Witnesses -/

section SourceErrataNotes
/-- Vertex-count discrepancy when merging two paths directly into a single path:
`P_2 ⊔ P_2` has `6` vertices while `P_{2 + 2}` has `5` vertices. -/
theorem merging_path_card_ne :
    Fintype.card (Fin (2 + 1) ⊕ Fin (2 + 1)) ≠ Fintype.card (Fin (2 + 2 + 1)) := by
  decide

/-- Preserving both vertex and arc counts when merging two paths `P_a` and `P_b` retains an
isolated vertex `S_0`, yielding `S_0 ⊔ P_{a + b}` with `(a + 1) + (b + 1)` vertices and `a + b`
arcs. -/
theorem card_star_zero_sum_path_eq (a b : ℕ) :
    Fintype.card (Fin (0 + 1) ⊕ Fin ((a + b) + 1)) =
      Fintype.card (Fin (a + 1) ⊕ Fin (b + 1)) ∧
    ((vertexRootedStar 0).sum (vertexRootedPath (a + b))).arcCount = a + b := by
  simp only [Fintype.card_sum, Fintype.card_fin, Digraph.arcCount_sum, arcCount_vertexRootedStar,
    arcCount_vertexRootedPath]
  omega

/-- Length-1 path counterexample to applying `C_p ⊔ S_0 ≼ P_p` at `p = 1`:
`countingPoly (cycleDigraph 1) * countingPoly (vertexRootedStar 0) = (1 + X)^2` exceeds
`countingPoly (vertexRootedPath 1) = 1 + X + X^2` at the coefficient of `X`. Meanwhile, the lower
bound `extremalLowerGraph_le_countingPoly` holds on `P_1 ⊔ C_2` via
`star_zero_mul_cycle_add_le_path_mul_cycle`. -/
theorem not_cycle_one_mul_star_zero_le_path_one :
    ¬ countingPoly (cycleDigraph 1) * countingPoly (vertexRootedStar 0) ≼
        countingPoly (vertexRootedPath 1) ∧
    countingPoly (extremalLowerGraph 4 3) ≼
      countingPoly ((vertexRootedPath 1).sum (cycleDigraph 2)) := by
  constructor
  · intro h
    have h1 := h 1
    rw [countingPoly_cycleDigraph le_rfl, countingPoly_vertexRootedStar,
      countingPoly_vertexRootedPath, pow_one, pow_zero, mul_one] at h1
    have hlhs : ((1 + (Polynomial.X : Polynomial ℝ)) * (1 + Polynomial.X)).coeff 1 = 2 := by
      rw [show (1 + (Polynomial.X : Polynomial ℝ)) * (1 + Polynomial.X) =
        1 + 2 * Polynomial.X + Polynomial.X ^ 2 by ring]
      simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
    have hrhs : (∑ i ∈ Finset.range (1 + 2), (Polynomial.X : Polynomial ℝ) ^ i).coeff 1 = 1 := by
      rw [coeff_range_X_pow]; simp
    linarith
  · let G : Digraph (Fin (1 + 1) ⊕ Fin 2) := (vertexRootedPath 1).sum (cycleDigraph 2)
    have hloop : G.IsLoopless := by
      rintro (u | v) h
      exacts [isLoopless_vertexRootedPath 1 u h, isLoopless_cycleDigraph 2 v h]
    have hfunc : IsFunctional G :=
      isFunctional_sum_iff.mpr ⟨isFunctional_vertexRootedPath 1, isFunctional_cycleDigraph 2⟩
    have harc : G.arcCount = 3 := by
      rw [Digraph.arcCount_sum, arcCount_vertexRootedPath, arcCount_cycleDigraph_of_two_le le_rfl]
    have hcard : Fintype.card (Fin (1 + 1) ⊕ Fin 2) = 4 := by simp
    have hlb := extremalLowerGraph_le_countingPoly hloop hfunc (by omega) (by omega)
    rwa [hcard, harc] at hlb

end SourceErrataNotes
end Papers.arxiv_2608_27145
