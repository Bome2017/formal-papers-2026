module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rethna Pulikkoonattu, "The Apple Pear
   Basket Problem: A Combinatorial Exploration", arXiv:2604.18619 (v1),
   https://arxiv.org/abs/2604.18619v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18619.Basic
public import Papers.arxiv_2604_18619.GeneralSolution

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Special Cases (`N = 60`, `N = 120`), Million-Scale Perfect Count, and Table 1 (`N = 1..100`)

This module formalizes the concrete instances, computational summary counts, and complete 100-row
tabulation from *The Apple–Pear Basket Problem: A Combinatorial Exploration* (`arXiv:2604.18619v1`,
Sections 1, 3, 4.3, 6, 7, and 8):

1. **Original Puzzle (`N = 60`, Sections 1, 3, 7, Figure 4 `closing_baskets.tex`)**:
   - `nMax 60 = 10`, `60 / nMax 60 = 6` apples per basket, pear surplus `surplus 60 10 = 15`,
     and canonical pear distribution `[0, 1, 2, 3, 4, 5, 6, 7, 8, 24]`.
2. **Highly Composite Example (`N = 120`, Section 4.3)**:
   - `nMax 120 = 15`, `pearBound 120 = 16`, `basketEfficiency 120 = 15 / 16`, and
     `IsNearPerfectBasketNumber 120`.
3. **Count of Perfect Values up to One Million (Section 6, Figure 3)**:
   - Exact count `706` of perfect values in `[1, 1000000]`, realized explicitly by
     `perfectBasketsLeMillion = (Finset.Icc 1 706).image (fun m ↦ (2 * m + 1) * (2 * m) / 2)`.
4. **Complete Tabulated Results (`N = 1` to `100`, Section 8, Table 1 `tab:full`)**:
   - Formalization and machine-checked verification of all 100 rows `(N, n_max, k, pears)` of
     Table 1, together with the classification of perfect rows `[3, 10, 21, 36, 55, 78]` and
     near-perfect rows `[18, 32, 50, 66, 72, 91, 98]` in `1..100`.

## Main declarations

- `Papers.arxiv_2604_18619.nMax_60`, `Papers.arxiv_2604_18619.applesPerBasket_60`,
  `Papers.arxiv_2604_18619.surplus_60`, `Papers.arxiv_2604_18619.canonicalPearList_60`, and
  `Papers.arxiv_2604_18619.validBasketAllocation_60`: original puzzle (`N = 60`) solution
- `Papers.arxiv_2604_18619.nMax_120`, `Papers.arxiv_2604_18619.basketEfficiency_120`, and
  `Papers.arxiv_2604_18619.isNearPerfect_120`: highly composite benchmark (`N = 120`)
- `Papers.arxiv_2604_18619.perfectBasketsLeMillion`,
  `Papers.arxiv_2604_18619.perfectBasketsLeMillion_card`, and
  `Papers.arxiv_2604_18619.mem_perfectBasketsLeMillion`: exact set and count (`706`) of perfect
  values in `[1, 1000000]`
- `Papers.arxiv_2604_18619.tableFullSpec`,
  `Papers.arxiv_2604_18619.tableFullSpec_length`,
  `Papers.arxiv_2604_18619.tableFullSpec_indices`, and
  `Papers.arxiv_2604_18619.tableFull_verified`: complete verification of Table 1 (`N = 1..100`)

## Source correspondence

- `basket_problem_nature.tex`, Section 1 (Remark), Section 3,
  Section 7, and `closing_baskets.tex`:
  original puzzle `N = 60`
- `basket_problem_nature.tex`, Section 4.3: highly composite
  examples `N = 60` and `N = 120`
- `basket_problem_nature.tex`, Section 6:
  `706` perfect values up to `1,000,000`
- `basket_problem_nature.tex`, Section 8:
  complete tabulation for `N = 1` to `100`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_18619

open Finset

/-! ### Original Puzzle (`N = 60`) and Highly Composite Example (`N = 120`) -/

/-- For the original puzzle `N = 60`, the maximum number of baskets is `nMax 60 = 10`. -/
theorem nMax_60 : nMax 60 = 10 := by
  decide

/-- For `N = 60` and `nMax 60 = 10` baskets, each basket receives `60 / 10 = 6` apples. -/
theorem applesPerBasket_60 : 60 / nMax 60 = 6 := by
  decide

/-- For `N = 60` and `10` baskets, the pear surplus is `surplus 60 10 = 15`. -/
theorem surplus_60 : surplus 60 10 = 15 := by
  decide

/-- For `N = 60` and `10` baskets, the canonical pear distribution is
`[0, 1, 2, 3, 4, 5, 6, 7, 8, 24]` (matching Figure 4 / `closing_baskets.tex`). -/
theorem canonicalPearList_60 :
    canonicalPearList 60 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 24] := by
  decide

/-- Concrete non-degenerate `ValidBasketAllocation 60 10` witnessing the solution of the original
`N = 60` puzzle (`6` apples per basket, canonical pear distribution). -/
def validBasketAllocation_60 : ValidBasketAllocation 60 10 where
  applesPerBasket := 6
  pears := canonicalPears 60 10
  apples_total := by decide
  pears_injective := canonicalPears_injective 60 10
  pears_total := sum_canonicalPears (by omega) (by decide)

/-- For the highly composite integer `N = 120`, `nMax 120 = 15`. -/
theorem nMax_120 : nMax 120 = 15 := by
  decide

/-- For `N = 120`, the real pear bound is `(1 + √961) / 2 = 16`. -/
theorem pearBound_120 : pearBound 120 = 16 := by
  rw [pearBound_def]
  have h961 : (1 : ℝ) + 8 * ((120 : ℕ) : ℝ) = (31 : ℝ) ^ 2 := by norm_num
  rw [h961, Real.sqrt_sq (by norm_num)]
  norm_num

/-- For `N = 120`, the basket-packing efficiency is `15 / 16 = 0.9375`. -/
theorem basketEfficiency_120 : basketEfficiency 120 = 15 / 16 := by
  rw [basketEfficiency_def, nMax_120, pearBound_120]
  norm_num

/-- `N = 120` is a near-perfect basket number (`basketEfficiency 120 = 15 / 16 > 9 / 10`). -/
theorem isNearPerfect_120 : IsNearPerfectBasketNumber 120 := by
  refine ⟨by omega, ?_⟩
  rw [basketEfficiency_120]
  norm_num

/-! ### Section 6: Exact Count of Perfect Values up to One Million -/

/-- The finite set of all perfect basket numbers in `[1, 1000000]`, generated by
`m ↦ (2m + 1)(2m) / 2` for `1 ≤ m ≤ 706`. -/
def perfectBasketsLeMillion : Finset ℕ :=
  (Finset.Icc 1 706).image fun m ↦ (2 * m + 1) * (2 * m) / 2

/-- Membership characterization: `N ∈ perfectBasketsLeMillion` if and only if
`1 ≤ N ≤ 1000000` and `IsPerfectBasketNumber N`. -/
theorem mem_perfectBasketsLeMillion (N : ℕ) :
    N ∈ perfectBasketsLeMillion ↔ 1 ≤ N ∧ N ≤ 1000000 ∧ IsPerfectBasketNumber N := by
  simp only [perfectBasketsLeMillion, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨m, ⟨hm1, hm706⟩, rfl⟩
    have hmul : (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) := by ring
    have hdiv : (2 * m + 1) * (2 * m) / 2 = (2 * m + 1) * m := by omega
    have hpos : 1 ≤ (2 * m + 1) * m := Nat.mul_pos (by omega) hm1
    have hle : (2 * m + 1) * m ≤ 1413 * 706 := Nat.mul_le_mul (by omega) hm706
    refine ⟨by omega, by omega, ?_⟩
    exact (isPerfectBasketNumber_iff_exists_odd (by omega)).mpr ⟨m, hm1, rfl⟩
  · rintro ⟨h1, h1m, hperf⟩
    obtain ⟨m, hm1, rfl⟩ := (isPerfectBasketNumber_iff_exists_odd h1).mp hperf
    have hmul : (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) := by ring
    have hdiv : (2 * m + 1) * (2 * m) / 2 = (2 * m + 1) * m := by omega
    have hm706 : m ≤ 706 := by
      by_contra hgt
      have h707 : 707 ≤ m := by omega
      have hbig : 1415 * 707 ≤ (2 * m + 1) * m := Nat.mul_le_mul (by omega) h707
      omega
    exact ⟨m, ⟨hm1, hm706⟩, rfl⟩

/-- Section 6 (`fig:scatter1m`): there are exactly `706` perfect values in `[1, 1000000]`
(`N_706 = 997578 ≤ 1000000 < 1000405 = N_707`). -/
theorem perfectBasketsLeMillion_card :
    perfectBasketsLeMillion.card = 706 := by
  rw [perfectBasketsLeMillion, Finset.card_image_of_injOn, Nat.card_Icc]
  intro m₁ hm₁ m₂ hm₂ heq
  rw [Finset.coe_Icc, Set.mem_Icc] at hm₁ hm₂
  dsimp only at heq
  have hmul1 : (2 * m₁ + 1) * (2 * m₁) = 2 * ((2 * m₁ + 1) * m₁) := by ring
  have hmul2 : (2 * m₂ + 1) * (2 * m₂) = 2 * ((2 * m₂ + 1) * m₂) := by ring
  have hprod : (2 * m₁ + 1) * m₁ = (2 * m₂ + 1) * m₂ := by omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (2 * m₁ + 1) * m₁ < (2 * m₂ + 1) * m₂ :=
      Nat.mul_lt_mul_of_lt_of_le' (by omega) hlt.le (by omega)
    omega
  · have : (2 * m₂ + 1) * m₂ < (2 * m₁ + 1) * m₁ :=
      Nat.mul_lt_mul_of_lt_of_le' (by omega) hgt.le (by omega)
    omega

/-! ### Section 8 (`tab:full`): Complete Tabulation for `N = 1` to `100` -/

/-- Rows `N = 1` to `25` of Table 1 (`tab:full`). -/
def tableFullSpec1To25 : List (ℕ × ℕ × ℕ × List ℕ) :=
  [ (1, 1, 1, [1]),
    (2, 2, 1, [0, 2]),
    (3, 3, 1, [0, 1, 2]),
    (4, 2, 2, [0, 4]),
    (5, 1, 5, [5]),
    (6, 3, 2, [0, 1, 5]),
    (7, 1, 7, [7]),
    (8, 4, 2, [0, 1, 2, 5]),
    (9, 3, 3, [0, 1, 8]),
    (10, 5, 2, [0, 1, 2, 3, 4]),
    (11, 1, 11, [11]),
    (12, 4, 3, [0, 1, 2, 9]),
    (13, 1, 13, [13]),
    (14, 2, 7, [0, 14]),
    (15, 5, 3, [0, 1, 2, 3, 9]),
    (16, 4, 4, [0, 1, 2, 13]),
    (17, 1, 17, [17]),
    (18, 6, 3, [0, 1, 2, 3, 4, 8]),
    (19, 1, 19, [19]),
    (20, 5, 4, [0, 1, 2, 3, 14]),
    (21, 7, 3, [0, 1, 2, 3, 4, 5, 6]),
    (22, 2, 11, [0, 22]),
    (23, 1, 23, [23]),
    (24, 6, 4, [0, 1, 2, 3, 4, 14]),
    (25, 5, 5, [0, 1, 2, 3, 19]) ]

/-- Rows `N = 26` to `50` of Table 1 (`tab:full`). -/
def tableFullSpec26To50 : List (ℕ × ℕ × ℕ × List ℕ) :=
  [ (26, 2, 13, [0, 26]),
    (27, 3, 9, [0, 1, 26]),
    (28, 7, 4, [0, 1, 2, 3, 4, 5, 13]),
    (29, 1, 29, [29]),
    (30, 6, 5, [0, 1, 2, 3, 4, 20]),
    (31, 1, 31, [31]),
    (32, 8, 4, [0, 1, 2, 3, 4, 5, 6, 11]),
    (33, 3, 11, [0, 1, 32]),
    (34, 2, 17, [0, 34]),
    (35, 7, 5, [0, 1, 2, 3, 4, 5, 20]),
    (36, 9, 4, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
    (37, 1, 37, [37]),
    (38, 2, 19, [0, 38]),
    (39, 3, 13, [0, 1, 38]),
    (40, 8, 5, [0, 1, 2, 3, 4, 5, 6, 19]),
    (41, 1, 41, [41]),
    (42, 7, 6, [0, 1, 2, 3, 4, 5, 27]),
    (43, 1, 43, [43]),
    (44, 4, 11, [0, 1, 2, 41]),
    (45, 9, 5, [0, 1, 2, 3, 4, 5, 6, 7, 17]),
    (46, 2, 23, [0, 46]),
    (47, 1, 47, [47]),
    (48, 8, 6, [0, 1, 2, 3, 4, 5, 6, 27]),
    (49, 7, 7, [0, 1, 2, 3, 4, 5, 34]),
    (50, 10, 5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 14]) ]

/-- Rows `N = 51` to `75` of Table 1 (`tab:full`). -/
def tableFullSpec51To75 : List (ℕ × ℕ × ℕ × List ℕ) :=
  [ (51, 3, 17, [0, 1, 50]),
    (52, 4, 13, [0, 1, 2, 49]),
    (53, 1, 53, [53]),
    (54, 9, 6, [0, 1, 2, 3, 4, 5, 6, 7, 26]),
    (55, 11, 5, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]),
    (56, 8, 7, [0, 1, 2, 3, 4, 5, 6, 35]),
    (57, 3, 19, [0, 1, 56]),
    (58, 2, 29, [0, 58]),
    (59, 1, 59, [59]),
    (60, 10, 6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 24]),
    (61, 1, 61, [61]),
    (62, 2, 31, [0, 62]),
    (63, 9, 7, [0, 1, 2, 3, 4, 5, 6, 7, 35]),
    (64, 8, 8, [0, 1, 2, 3, 4, 5, 6, 43]),
    (65, 5, 13, [0, 1, 2, 3, 59]),
    (66, 11, 6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 21]),
    (67, 1, 67, [67]),
    (68, 4, 17, [0, 1, 2, 65]),
    (69, 3, 23, [0, 1, 68]),
    (70, 10, 7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 34]),
    (71, 1, 71, [71]),
    (72, 12, 6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17]),
    (73, 1, 73, [73]),
    (74, 2, 37, [0, 74]),
    (75, 5, 15, [0, 1, 2, 3, 69]) ]

/-- Rows `N = 76` to `100` of Table 1 (`tab:full`). -/
def tableFullSpec76To100 : List (ℕ × ℕ × ℕ × List ℕ) :=
  [ (76, 4, 19, [0, 1, 2, 73]),
    (77, 11, 7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 32]),
    (78, 13, 6, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]),
    (79, 1, 79, [79]),
    (80, 10, 8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 44]),
    (81, 9, 9, [0, 1, 2, 3, 4, 5, 6, 7, 53]),
    (82, 2, 41, [0, 82]),
    (83, 1, 83, [83]),
    (84, 12, 7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 29]),
    (85, 5, 17, [0, 1, 2, 3, 79]),
    (86, 2, 43, [0, 86]),
    (87, 3, 29, [0, 1, 86]),
    (88, 11, 8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 43]),
    (89, 1, 89, [89]),
    (90, 10, 9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 54]),
    (91, 13, 7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 25]),
    (92, 4, 23, [0, 1, 2, 89]),
    (93, 3, 31, [0, 1, 92]),
    (94, 2, 47, [0, 94]),
    (95, 5, 19, [0, 1, 2, 3, 89]),
    (96, 12, 8, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 41]),
    (97, 1, 97, [97]),
    (98, 14, 7, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 20]),
    (99, 11, 9, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 54]),
    (100, 10, 10, [0, 1, 2, 3, 4, 5, 6, 7, 8, 64]) ]

/-- Verbatim 100-row specification of Table 1 (`tab:full`, `N = 1` to `100`): each entry is
`(N, n_max(N), k, canonicalPearList N (n_max(N)))` where `k = N / n_max(N)` is the number of
apples per basket. -/
def tableFullSpec : List (ℕ × ℕ × ℕ × List ℕ) :=
  tableFullSpec1To25 ++ tableFullSpec26To50 ++ tableFullSpec51To75 ++ tableFullSpec76To100

/-- `tableFullSpec` contains all `100` rows of Table 1 (`N = 1` to `100`). -/
theorem tableFullSpec_length : tableFullSpec.length = 100 := by
  decide

/-- The first coordinates of `tableFullSpec` are `[1, 2, ..., 100]` in exact order. -/
theorem tableFullSpec_indices : tableFullSpec.map Prod.fst = List.range' 1 100 := by
  decide

private theorem tableFullSpec1To25_verified :
    ∀ row ∈ tableFullSpec1To25,
      nMax row.1 = row.2.1 ∧
      row.1 / row.2.1 = row.2.2.1 ∧
      row.2.1 * row.2.2.1 = row.1 ∧
      canonicalPearList row.1 row.2.1 = row.2.2.2 := by
  decide

private theorem tableFullSpec26To50_verified :
    ∀ row ∈ tableFullSpec26To50,
      nMax row.1 = row.2.1 ∧
      row.1 / row.2.1 = row.2.2.1 ∧
      row.2.1 * row.2.2.1 = row.1 ∧
      canonicalPearList row.1 row.2.1 = row.2.2.2 := by
  decide

private theorem tableFullSpec51To75_verified :
    ∀ row ∈ tableFullSpec51To75,
      nMax row.1 = row.2.1 ∧
      row.1 / row.2.1 = row.2.2.1 ∧
      row.2.1 * row.2.2.1 = row.1 ∧
      canonicalPearList row.1 row.2.1 = row.2.2.2 := by
  decide

private theorem tableFullSpec76To100_verified :
    ∀ row ∈ tableFullSpec76To100,
      nMax row.1 = row.2.1 ∧
      row.1 / row.2.1 = row.2.2.1 ∧
      row.2.1 * row.2.2.1 = row.1 ∧
      canonicalPearList row.1 row.2.1 = row.2.2.2 := by
  decide

/-- Machine-checked verification of all `100` rows of Table 1 (`tab:full`, `N = 1` to `100`):
for every row `(N, n, k, pears)`, `nMax N = n`, `N / n = k`, `n * k = N`, and
`canonicalPearList N n = pears`. -/
theorem tableFull_verified :
    ∀ row ∈ tableFullSpec,
      nMax row.1 = row.2.1 ∧
      row.1 / row.2.1 = row.2.2.1 ∧
      row.2.1 * row.2.2.1 = row.1 ∧
      canonicalPearList row.1 row.2.1 = row.2.2.2 := by
  intro row hrow
  simp only [tableFullSpec, List.mem_append] at hrow
  rcases hrow with ((h | h) | h) | h
  · exact tableFullSpec1To25_verified row h
  · exact tableFullSpec26To50_verified row h
  · exact tableFullSpec51To75_verified row h
  · exact tableFullSpec76To100_verified row h

/-- The six perfect basket numbers in `[1, 100]` are `{3, 10, 21, 36, 55, 78}` (matching the
amber-shaded rows of Table 1). -/
theorem perfect_in_Icc_100 :
    ∀ N ∈ [3, 10, 21, 36, 55, 78], IsPerfectBasketNumber N := by
  intro N hN
  fin_cases hN
  · exact ⟨by omega, 3, by omega, by decide, dvd_refl 3⟩
  · exact ⟨by omega, 5, by omega, by decide, by decide⟩
  · exact ⟨by omega, 7, by omega, by decide, by decide⟩
  · exact ⟨by omega, 9, by omega, by decide, by decide⟩
  · exact ⟨by omega, 11, by omega, by decide, by decide⟩
  · exact ⟨by omega, 13, by omega, by decide, by decide⟩

/-- The seven near-perfect basket numbers in `[1, 100]` (`basketEfficiency N > 0.9`) are
`{18, 32, 50, 66, 72, 91, 98}` (matching the green-shaded rows of Table 1). -/
theorem nearPerfect_in_Icc_100 :
    ∀ N ∈ [18, 32, 50, 66, 72, 91, 98], IsNearPerfectBasketNumber N := by
  have hcrit : ∀ N : ℕ, 1 ≤ N →
      ((9 : ℝ) / 10 < basketEfficiency N ↔
        (10 * nMax N : ℕ) > 9 ∧
        (9 : ℕ) ^ 2 * (1 + 8 * N) < (20 * nMax N - 9) ^ 2) := by
    intro N hN
    rw [basketEfficiency_def, pearBound_def]
    have hpos : (0 : ℝ) < (1 + Real.sqrt (1 + 8 * (N : ℝ))) / 2 := by positivity
    rw [lt_div_iff₀ hpos]
    constructor
    · intro hlt
      have hn1 : 1 ≤ nMax N := one_le_nMax hN
      have h10 : 10 * nMax N > 9 := by omega
      have hlin : (9 : ℝ) * Real.sqrt (1 + 8 * (N : ℝ)) < 20 * (nMax N : ℝ) - 9 := by linarith
      have hsq :
          ((9 : ℝ) * Real.sqrt (1 + 8 * (N : ℝ))) ^ 2 < (20 * (nMax N : ℝ) - 9) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (1 + 8 * (N : ℝ))]
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      have hcastR :
          ((9 ^ 2 * (1 + 8 * N) : ℕ) : ℝ) < (((20 * nMax N - 9) ^ 2 : ℕ) : ℝ) := by
        have hsub : ((20 * nMax N - 9 : ℕ) : ℝ) = 20 * (nMax N : ℝ) - 9 := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          ring
        push_cast
        rw [hsub]
        linarith
      exact ⟨h10, Nat.cast_lt.mp hcastR⟩
    · rintro ⟨h10, hnat⟩
      have hcastR :
          ((9 ^ 2 * (1 + 8 * N) : ℕ) : ℝ) < (((20 * nMax N - 9) ^ 2 : ℕ) : ℝ) :=
        Nat.cast_lt.mpr hnat
      have hsub : ((20 * nMax N - 9 : ℕ) : ℝ) = 20 * (nMax N : ℝ) - 9 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      push_cast at hcastR
      rw [hsub] at hcastR
      have hsq :
          ((9 : ℝ) * Real.sqrt (1 + 8 * (N : ℝ))) ^ 2 < (20 * (nMax N : ℝ) - 9) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        linarith
      have hlin : (9 : ℝ) * Real.sqrt (1 + 8 * (N : ℝ)) < 20 * (nMax N : ℝ) - 9 := by
        have hrhs : (0 : ℝ) ≤ 20 * (nMax N : ℝ) - 9 := by
          have : (9 : ℝ) < 20 * (nMax N : ℝ) := by
            have : (1 : ℝ) ≤ (nMax N : ℝ) := Nat.one_le_cast.mpr (one_le_nMax hN)
            linarith
          linarith
        nlinarith [Real.sqrt_nonneg (1 + 8 * (N : ℝ))]
      linarith
  intro N hN
  fin_cases hN
  · exact ⟨by omega, (hcrit 18 (by omega)).mpr (by decide)⟩
  · exact ⟨by omega, (hcrit 32 (by omega)).mpr (by decide)⟩
  · exact ⟨by omega, (hcrit 50 (by omega)).mpr (by decide)⟩
  · exact ⟨by omega, (hcrit 66 (by omega)).mpr (by decide)⟩
  · exact ⟨by omega, (hcrit 72 (by omega)).mpr (by decide)⟩
  · exact ⟨by omega, (hcrit 91 (by omega)).mpr (by decide)⟩
  · exact ⟨by omega, (hcrit 98 (by omega)).mpr (by decide)⟩

end Papers.arxiv_2604_18619
