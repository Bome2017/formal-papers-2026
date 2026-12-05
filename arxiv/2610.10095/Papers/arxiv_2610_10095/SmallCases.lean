module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Lesmana, Theodore Tjugiarto, "Making
   Every Number from 1 to N Under a Fixed Cycle of $+$, $\times$, $-$, $\div$", arXiv:2610.10095,
   https://arxiv.org/abs/2610.10095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10095.Rules
import Papers.arxiv_2610_10095.MoveBudgets

/-!
# Small Cases, Base Sequences, and Exhaustive Checks for AMSD

Formalizes under standard Lean axioms the explicit perfect sequences and exhaustive finite
searches from `amsd_v2_revised.tex` (`arXiv:2610.10095v2`):
- Table 1 (`N = 9`),
- Appendix A base sequences (`P ∈ {10, 14, 18, 22, 26}`),
- Appendix D small cases (`9 ≤ N ≤ 33`, `N ≠ 30, 32`),
- Section 9 impossibility of AMSD for `2 ≤ N ≤ 8` and DMAS (`shift = 3`) witnesses and valid
  starting numbers,
- Section 12 uniqueness of starting number `s = 2` for `P = 10` and `P = 14`.

## Main declarations

- `Papers.arxiv_2610_10095.amsd_no_perfect_of_half_lt`: elimination of `N < 2 * s` for `2 ≤ N`.
- `Papers.arxiv_2610_10095.seq9`, `isPerfect_nine`: explicit sequence for `N = 9`.
- `Papers.arxiv_2610_10095.seq10`, `seq14`, `seq18`, `seq22`, `seq26`, `baseSeq`,
  `isPerfect_baseSeq`: Appendix A base sequences and verification.
- `Papers.arxiv_2610_10095.smallSeq`, `isPerfect_smallSeq`: explicit sequences for
  `9 ≤ N ≤ 33` (`N ≠ 30, 32`).
- `Papers.arxiv_2610_10095.no_perfect_amsd_le_eight`: nonexistence of AMSD perfect sequences
  from `2` for `2 ≤ N ≤ 8`.
- `Papers.arxiv_2610_10095.dmasValidStarts`, `dmas_valid_starts_le_eight`, `dmas_two_le_four`,
  `dmas_five`, `dmas_six`, `dmas_seven_eight`: DMAS classification and witnesses.
- `Papers.arxiv_2610_10095.amsd_ten_unique_start`, `amsd_fourteen_unique_start`: uniqueness of
  `s = 2` for `P = 10` and `P = 14`.

## Source correspondence

- Table 1: `seq9`, `isPerfect_nine`.
- Appendix A: `baseSeq`, `isPerfect_baseSeq`, `seq10`, `seq14`, `seq18`,
  `seq22`, `seq26`.
- Appendix D: `smallSeq`, `isPerfect_smallSeq`.
- Section 9: `no_perfect_amsd_le_eight`, `dmasValidStarts`,
  `dmas_valid_starts_le_eight`, `dmas_two_le_four`, `dmas_five`, `dmas_six`,
  `dmas_seven_eight`.
- Section 12: `amsd_ten_unique_start`, `amsd_fourteen_unique_start`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_10095

/-- Under AMSD (`shift = 0`), for `N ≥ 2` no perfect sequence can start from `s` with
`N < 2 * s`, because the mandatory opening addition from `{s}` can only produce `2 * s`. -/
theorem amsd_no_perfect_of_half_lt {s : ℤ} {N : ℕ} (hN2 : 2 ≤ N) (hN : (N : ℤ) < 2 * s) :
    ¬ ∃ moves, IsPerfect s N moves := by
  rintro ⟨moves, hperf⟩
  rw [isPerfect_eq, isPerfectCycle_iff_eq_Icc] at hperf
  rcases hperf with ⟨hs1, hsN, hlen, hrun⟩
  cases moves with
  | nil =>
    simp only [List.length_nil] at hlen
    omega
  | cons m ms =>
    have hsub : ({s} : Finset ℤ) ⊆ Finset.Icc 1 (N : ℤ) :=
      Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨hs1, hsN⟩)
    have hcard : ({s} : Finset ℤ).card + (m :: ms).length = (Finset.Icc (1 : ℤ) N).card := by
      rw [Finset.card_singleton, Int.card_Icc, hlen]
      omega
    obtain ⟨c, _, happly, hm1, hm2, _, hc_mem, _⟩ :=
      runMoves_tight_cons hsub hcard hrun Finset.Subset.rfl
    have hm1' : m.1 = s := Finset.mem_singleton.mp hm1
    have hm2' : m.2 = s := Finset.mem_singleton.mp hm2
    have hop : Op.cycle 0 0 = .add := Op.cycle_eq_add_of_mod (by decide)
    rw [hop, hm1', hm2', Op.apply?_add, Option.some.injEq] at happly
    have hc_le : c ≤ N := (Finset.mem_Icc.mp hc_mem).2
    omega

/-- Explicit AMSD perfect sequence from `2` for `N = 9`. -/
def seq9 : List (ℤ × ℤ) :=
  [(2, 2), (2, 4), (8, 2), (6, 2), (2, 3), (3, 3), (9, 2), (2, 2)]

/-- Verification that `seq9` is a perfect AMSD sequence from `2` for `N = 9`. -/
theorem isPerfect_nine : IsPerfect 2 9 seq9 := by
  rw [isPerfect_eq]
  exact isPerfectCycle_of_isPerfectListBool (by decide)

/-- Explicit AMSD base sequence from `2` for `P = 10`. -/
def seq10 : List (ℤ × ℤ) :=
  [(2, 2), (2, 4), (8, 2), (8, 8), (1, 4), (2, 5), (8, 1), (6, 2), (1, 8)]

/-- Explicit AMSD base sequence from `2` for `P = 14`. -/
def seq14 : List (ℤ × ℤ) :=
  [(2, 2), (2, 4), (8, 2), (8, 8), (1, 2), (2, 6), (12, 2), (10, 2), (2, 12), (3, 3), (12, 1),
    (14, 2), (1, 12)]

/-- Explicit AMSD base sequence from `2` for `P = 18`. -/
def seq18 : List (ℤ × ℤ) :=
  [(2, 2), (2, 4), (8, 2), (8, 8), (1, 2), (2, 6), (12, 2), (10, 2), (1, 10), (2, 8), (16, 2),
    (14, 2), (1, 12), (3, 6), (16, 1), (18, 2), (1, 16)]

/-- Explicit AMSD base sequence from `2` for `P = 22`. -/
def seq22 : List (ℤ × ℤ) :=
  [(2, 2), (2, 4), (8, 2), (8, 8), (1, 2), (2, 6), (12, 2), (10, 2), (1, 12), (2, 8), (16, 2),
    (14, 2), (1, 14), (2, 10), (20, 2), (18, 2), (2, 20), (3, 7), (18, 1), (22, 2), (1, 18)]

/-- Explicit AMSD base sequence from `2` for `P = 26`. -/
def seq26 : List (ℤ × ℤ) :=
  [(2, 2), (2, 4), (8, 2), (8, 8), (1, 2), (2, 6), (12, 2), (10, 2), (2, 12), (2, 8), (16, 1),
    (14, 2), (1, 16), (2, 10), (20, 2), (18, 2), (1, 18), (2, 12), (24, 2), (22, 2), (2, 24),
    (3, 7), (24, 1), (26, 2), (1, 24)]

/-- Base sequences for `P ∈ {10, 14, 18, 22, 26}` (empty otherwise). -/
def baseSeq (P : ℕ) : List (ℤ × ℤ) :=
  match P with
  | 10 => seq10
  | 14 => seq14
  | 18 => seq18
  | 22 => seq22
  | 26 => seq26
  | _ => []

@[simp]
theorem baseSeq_ten : baseSeq 10 = seq10 := rfl

@[simp]
theorem baseSeq_fourteen : baseSeq 14 = seq14 := rfl

@[simp]
theorem baseSeq_eighteen : baseSeq 18 = seq18 := rfl

@[simp]
theorem baseSeq_twentyTwo : baseSeq 22 = seq22 := rfl

@[simp]
theorem baseSeq_twentySix : baseSeq 26 = seq26 := rfl

/-- Verification that `seq10` is a perfect AMSD sequence from `2` for `P = 10`. -/
theorem isPerfect_ten : IsPerfect 2 10 seq10 := by
  rw [isPerfect_eq]
  exact isPerfectCycle_of_isPerfectListBool (by decide)

/-- Verification that `seq14` is a perfect AMSD sequence from `2` for `P = 14`. -/
theorem isPerfect_fourteen : IsPerfect 2 14 seq14 := by
  rw [isPerfect_eq]
  exact isPerfectCycle_of_isPerfectListBool (by decide)

/-- Verification that `seq18` is a perfect AMSD sequence from `2` for `P = 18`. -/
theorem isPerfect_eighteen : IsPerfect 2 18 seq18 := by
  rw [isPerfect_eq]
  exact isPerfectCycle_of_isPerfectListBool (by decide)

/-- Verification that `seq22` is a perfect AMSD sequence from `2` for `P = 22`. -/
theorem isPerfect_twentyTwo : IsPerfect 2 22 seq22 := by
  rw [isPerfect_eq]
  exact isPerfectCycle_of_isPerfectListBool (by decide)

/-- Verification that `seq26` is a perfect AMSD sequence from `2` for `P = 26`. -/
theorem isPerfect_twentySix : IsPerfect 2 26 seq26 := by
  rw [isPerfect_eq]
  exact isPerfectCycle_of_isPerfectListBool (by decide)

/-- Verification of all five base sequences `P ∈ {10, 14, 18, 22, 26}`. -/
theorem isPerfect_baseSeq {P : ℕ} (hP : P ∈ ([10, 14, 18, 22, 26] : List ℕ)) :
    IsPerfect 2 P (baseSeq P) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl
  · exact isPerfect_ten
  · exact isPerfect_fourteen
  · exact isPerfect_eighteen
  · exact isPerfect_twentyTwo
  · exact isPerfect_twentySix

/-- Explicit AMSD sequences from `2` for all `N ∈ {9, ..., 33} \ {30, 32}`. -/
def smallSeq (N : ℕ) : List (ℤ × ℤ) :=
  match N with
  | 9 => seq9
  | 10 => seq10
  | 11 =>
    [(2, 2), (2, 4), (8, 2), (6, 2), (4, 3), (3, 3), (8, 3), (2, 2), (2, 9), (2, 5)]
  | 12 =>
    [(2, 2), (2, 4), (8, 2), (2, 2), (2, 8), (2, 6), (4, 1), (10, 2), (2, 5), (3, 3), (12, 1)]
  | 13 =>
    [(2, 2), (2, 4), (8, 2), (6, 2), (8, 3), (2, 6), (12, 2), (10, 2), (2, 11), (3, 3), (11, 4),
      (2, 2)]
  | 14 => seq14
  | 15 =>
    [(2, 2), (2, 4), (8, 2), (2, 2), (8, 6), (2, 6), (14, 1), (14, 2), (2, 1), (3, 3), (14, 4),
      (10, 2), (2, 9), (3, 5)]
  | 16 =>
    [(2, 2), (4, 4), (16, 2), (14, 2), (2, 4), (2, 4), (7, 2), (2, 2), (7, 6), (2, 6), (16, 7),
      (6, 2), (2, 9), (5, 3), (16, 6)]
  | 17 =>
    [(2, 2), (4, 4), (16, 2), (14, 2), (4, 7), (2, 4), (14, 11), (2, 2), (16, 1), (3, 3), (16, 1),
      (15, 3), (4, 8), (2, 5), (16, 3), (12, 2)]
  | 18 => seq18
  | 19 =>
    [(2, 2), (4, 4), (16, 2), (2, 2), (2, 1), (3, 3), (16, 9), (16, 2), (16, 1), (4, 3), (14, 3),
      (12, 2), (2, 17), (2, 9), (16, 1), (15, 3), (2, 11), (2, 5)]
  | 20 =>
    [(2, 2), (4, 4), (16, 4), (2, 2), (2, 1), (3, 3), (12, 1), (16, 2), (2, 11), (2, 3), (16, 2),
      (14, 2), (4, 16), (2, 9), (20, 3), (20, 4), (2, 17), (2, 5), (16, 1)]
  | 21 =>
    [(2, 2), (4, 4), (16, 2), (14, 2), (2, 4), (2, 4), (7, 6), (6, 2), (14, 1), (6, 3), (16, 4),
      (15, 3), (7, 6), (4, 5), (18, 1), (18, 2), (2, 17), (7, 3), (16, 5), (20, 2)]
  | 22 => seq22
  | 23 =>
    [(2, 2), (4, 4), (16, 2), (2, 2), (2, 1), (4, 3), (16, 1), (14, 2), (2, 3), (3, 7), (16, 5),
      (16, 2), (14, 8), (3, 3), (16, 3), (12, 2), (2, 15), (4, 5), (21, 2), (20, 2), (2, 21),
      (2, 9)]
  | 24 =>
    [(2, 2), (4, 4), (16, 4), (12, 2), (4, 6), (2, 4), (16, 2), (2, 2), (4, 1), (2, 10), (16, 1),
      (12, 4), (4, 5), (2, 9), (20, 3), (14, 2), (2, 20), (3, 7), (20, 1), (22, 2), (2, 21),
      (2, 12), (16, 3)]
  | 25 =>
    [(2, 2), (4, 4), (16, 4), (12, 4), (2, 4), (3, 3), (9, 4), (16, 2), (16, 8), (5, 5), (24, 2),
      (2, 2), (4, 16), (3, 5), (16, 3), (20, 2), (3, 20), (2, 9), (16, 2), (14, 2), (4, 15),
      (3, 7), (24, 7), (22, 2)]
  | 26 => seq26
  | 27 =>
    [(2, 2), (2, 4), (8, 2), (2, 2), (2, 8), (2, 6), (12, 1), (10, 2), (8, 11), (2, 11), (19, 1),
      (6, 2), (4, 12), (5, 3), (19, 2), (18, 2), (2, 19), (2, 10), (19, 5), (21, 3), (8, 19),
      (2, 12), (27, 1), (26, 2), (2, 21), (5, 5)]
  | 28 =>
    [(2, 2), (4, 4), (16, 2), (14, 2), (4, 4), (2, 14), (14, 4), (2, 2), (14, 1), (2, 10),
      (28, 10), (18, 2), (2, 10), (2, 12), (28, 9), (12, 4), (2, 24), (9, 3), (24, 2), (26, 2),
      (2, 3), (5, 5), (20, 3), (18, 3), (4, 19), (7, 3), (16, 5)]
  | 29 =>
    [(2, 2), (4, 4), (16, 2), (16, 2), (2, 8), (2, 14), (28, 4), (10, 2), (10, 5), (5, 5), (24, 5),
      (24, 8), (2, 16), (2, 3), (25, 8), (24, 2), (8, 5), (2, 13), (28, 6), (22, 2), (4, 19),
      (3, 3), (28, 8), (2, 2), (4, 25), (3, 9), (24, 3), (14, 2)]
  | 31 =>
    [(2, 2), (4, 4), (16, 2), (16, 2), (14, 8), (2, 14), (16, 4), (12, 4), (2, 3), (3, 3), (16, 3),
      (14, 2), (2, 16), (3, 7), (28, 3), (22, 2), (4, 13), (2, 12), (28, 5), (12, 2), (2, 24),
      (5, 6), (22, 3), (30, 3), (14, 17), (3, 9), (22, 7), (2, 2), (2, 27), (2, 10)]
  | 33 =>
    [(2, 2), (4, 4), (16, 2), (14, 2), (4, 7), (2, 16), (16, 7), (2, 2), (32, 1), (2, 14), (32, 9),
      (16, 2), (2, 11), (2, 9), (33, 4), (33, 11), (4, 13), (2, 3), (32, 8), (24, 2), (2, 17),
      (2, 13), (32, 2), (30, 6), (2, 29), (5, 5), (33, 11), (30, 3), (2, 19), (9, 3), (32, 12),
      (30, 2)]
  | _ => []

@[simp]
theorem smallSeq_nine : smallSeq 9 = seq9 := rfl

@[simp]
theorem smallSeq_ten : smallSeq 10 = seq10 := rfl

@[simp]
theorem smallSeq_fourteen : smallSeq 14 = seq14 := rfl

@[simp]
theorem smallSeq_eighteen : smallSeq 18 = seq18 := rfl

@[simp]
theorem smallSeq_twentyTwo : smallSeq 22 = seq22 := rfl

@[simp]
theorem smallSeq_twentySix : smallSeq 26 = seq26 := rfl

private theorem isPerfectListBool_appD :
    ([11, 12, 13, 15, 16, 17, 19, 20, 21, 23, 24, 25, 27, 28, 29, 31, 33] : List ℕ).all
      (fun n => isPerfectListBool 0 2 n (smallSeq n)) = true := by
  decide

/-- Verification of all explicit AMSD sequences from `2` for `9 ≤ N ≤ 33` with `N ≠ 30, 32`. -/
theorem isPerfect_smallSeq {N : ℕ} (hlo : 9 ≤ N) (hhi : N ≤ 33) (hne30 : N ≠ 30) (hne32 : N ≠ 32) :
    IsPerfect 2 N (smallSeq N) := by
  by_cases h9 : N = 9
  · subst h9
    exact isPerfect_nine
  · by_cases hbase : N ∈ ([10, 14, 18, 22, 26] : List ℕ)
    · have hbase_eq : smallSeq N = baseSeq N := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbase
        rcases hbase with rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hbase_eq]
      exact isPerfect_baseSeq hbase
    · have hmem :
          N ∈ ([11, 12, 13, 15, 16, 17, 19, 20, 21, 23, 24, 25, 27, 28, 29, 31, 33] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbase ⊢
        omega
      rw [isPerfect_eq]
      exact isPerfectCycle_of_isPerfectListBool (List.all_eq_true.mp isPerfectListBool_appD N hmem)

private theorem not_isPerfect_of_not_hasPerfectBool {s : ℤ} {N : ℕ}
    (hbool : (!hasPerfectBool 0 s N) = true) : ¬ ∃ moves, IsPerfect s N moves := by
  intro ⟨moves, hperf⟩
  rw [isPerfect_eq] at hperf
  have htrue : hasPerfectBool 0 s N = true := (hasPerfectBool_iff 0 s N).mpr ⟨moves, hperf⟩
  rw [htrue] at hbool
  cases hbool

private theorem no_perfect_amsd_4_to_8 :
    ([4, 5, 6, 7, 8] : List ℕ).all (fun n => !hasPerfectBool 0 2 n) = true := by
  decide

/-- Exhaustive impossibility under AMSD starting from `2` for `2 ≤ N ≤ 8`. -/
theorem no_perfect_amsd_le_eight {N : ℕ} (hlo : 2 ≤ N) (hhi : N ≤ 8) :
    ¬ ∃ moves, IsPerfect 2 N moves := by
  by_cases hle3 : N ≤ 3
  · exact amsd_no_perfect_of_half_lt hlo (by omega)
  · have hmem : N ∈ ([4, 5, 6, 7, 8] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    exact not_isPerfect_of_not_hasPerfectBool (List.all_eq_true.mp no_perfect_amsd_4_to_8 N hmem)

/-- Valid starting numbers in `{1, ..., N}` for DMAS (`shift = 3`) perfect sequences with
`2 ≤ N ≤ 8` (empty outside `[2, 8]`). -/
def dmasValidStarts (N : ℕ) : Finset ℤ :=
  match N with
  | 2 => {2}
  | 3 => {2, 3}
  | 4 => {2, 3}
  | 5 => {5}
  | 6 => {6}
  | 7 => {6, 7}
  | 8 => {6, 7}
  | _ => ∅

@[simp]
theorem dmasValidStarts_two : dmasValidStarts 2 = {2} := rfl

@[simp]
theorem dmasValidStarts_three : dmasValidStarts 3 = {2, 3} := rfl

@[simp]
theorem dmasValidStarts_four : dmasValidStarts 4 = {2, 3} := rfl

@[simp]
theorem dmasValidStarts_five : dmasValidStarts 5 = {5} := rfl

@[simp]
theorem dmasValidStarts_six : dmasValidStarts 6 = {6} := rfl

@[simp]
theorem dmasValidStarts_seven : dmasValidStarts 7 = {6, 7} := rfl

@[simp]
theorem dmasValidStarts_eight : dmasValidStarts 8 = {6, 7} := rfl

private theorem dmas_valid_starts_bool :
    ([2, 3, 4, 5, 6, 7, 8] : List ℕ).all (fun n =>
      (List.range n).all (fun k =>
        hasPerfectBool 3 ((k : ℤ) + 1) n ==
          decide (((k : ℤ) + 1) ∈ dmasValidStarts n))) = true := by
  decide

/-- Complete classification of valid starting numbers `s ∈ {1, ..., N}` under the DMAS cycle
(`shift = 3`) for `2 ≤ N ≤ 8`. -/
theorem dmas_valid_starts_le_eight {N : ℕ} (hlo : 2 ≤ N) (hhi : N ≤ 8) (s : ℤ) (hs1 : 1 ≤ s)
    (hsN : s ≤ N) : (∃ moves, IsPerfectCycle 3 s N moves) ↔ s ∈ dmasValidStarts N := by
  have hNmem : N ∈ ([2, 3, 4, 5, 6, 7, 8] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hk : (s - 1).toNat ∈ List.range N := List.mem_range.mpr (by omega)
  have hcheck := List.all_eq_true.mp (List.all_eq_true.mp dmas_valid_starts_bool N hNmem)
    (s - 1).toNat hk
  have hs_eq : ((s - 1).toNat : ℤ) + 1 = s := by omega
  rw [hs_eq, beq_iff_eq] at hcheck
  rw [← hasPerfectBool_iff, hcheck, decide_eq_true_iff]

/-- Explicit DMAS (`shift = 3`) perfect sequences starting from `2` for `2 ≤ N ≤ 4`. -/
theorem dmas_two_le_four {N : ℕ} (hlo : 2 ≤ N) (hhi : N ≤ 4) :
    ∃ moves, IsPerfectCycle 3 2 N moves := by
  have hcases : N = 2 ∨ N = 3 ∨ N = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact ⟨[(2, 2)], isPerfectCycle_of_isPerfectListBool (by decide)⟩
  · exact ⟨[(2, 2), (2, 1)], isPerfectCycle_of_isPerfectListBool (by decide)⟩
  · exact ⟨[(2, 2), (2, 1), (2, 2)], isPerfectCycle_of_isPerfectListBool (by decide)⟩

/-- Explicit DMAS (`shift = 3`) perfect sequence starting from `5` for `N = 5`. -/
theorem dmas_five : ∃ moves, IsPerfectCycle 3 5 5 moves :=
  ⟨[(5, 5), (1, 1), (2, 2), (5, 2)], isPerfectCycle_of_isPerfectListBool (by decide)⟩

/-- Explicit DMAS (`shift = 3`) perfect sequence starting from `6` for `N = 6`. -/
theorem dmas_six : ∃ moves, IsPerfectCycle 3 6 6 moves :=
  ⟨[(6, 6), (1, 1), (2, 2), (6, 1), (6, 2)], isPerfectCycle_of_isPerfectListBool (by decide)⟩

/-- Explicit DMAS (`shift = 3`) perfect sequences starting from `6` or `7` for `N = 7, 8`. -/
theorem dmas_seven_eight {N : ℕ} (hlo : 7 ≤ N) (hhi : N ≤ 8) {s : ℤ} (hs : s = 6 ∨ s = 7) :
    ∃ moves, IsPerfectCycle 3 s N moves := by
  have hN : N = 7 ∨ N = 8 := by omega
  rcases hN with rfl | rfl <;> rcases hs with rfl | rfl
  · exact ⟨[(6, 6), (1, 1), (2, 2), (6, 1), (6, 2), (6, 1)],
      isPerfectCycle_of_isPerfectListBool (by decide)⟩
  · exact ⟨[(7, 7), (1, 1), (2, 2), (7, 1), (6, 2), (1, 4)],
      isPerfectCycle_of_isPerfectListBool (by decide)⟩
  · exact ⟨[(6, 6), (1, 1), (2, 2), (6, 1), (6, 2), (6, 1), (2, 4)],
      isPerfectCycle_of_isPerfectListBool (by decide)⟩
  · exact ⟨[(7, 7), (1, 1), (2, 2), (7, 1), (6, 2), (1, 4), (2, 4)],
      isPerfectCycle_of_isPerfectListBool (by decide)⟩

private theorem no_perfect_ten_other :
    ([1, 3, 4, 5] : List ℤ).all (fun s => !hasPerfectBool 0 s 10) = true := by
  decide

private theorem no_perfect_fourteen_other :
    ([1, 3, 4, 5, 6, 7] : List ℤ).all (fun s => !hasPerfectBool 0 s 14) = true := by
  decide

/-- Under AMSD, `s = 2` is the unique starting number in `{1, ..., 10}` admitting a perfect
sequence for `P = 10`. -/
theorem amsd_ten_unique_start {s : ℤ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10)
    (h : ∃ moves, IsPerfect s 10 moves) : s = 2 := by
  by_contra hs2
  by_cases hhalf : (10 : ℤ) < 2 * s
  · exact amsd_no_perfect_of_half_lt (N := 10) (by decide) (by omega) h
  · have hmem : s ∈ ([1, 3, 4, 5] : List ℤ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    exact not_isPerfect_of_not_hasPerfectBool (List.all_eq_true.mp no_perfect_ten_other s hmem) h

/-- Under AMSD, `s = 2` is the unique starting number in `{1, ..., 14}` admitting a perfect
sequence for `P = 14`. -/
theorem amsd_fourteen_unique_start {s : ℤ} (hs1 : 1 ≤ s) (hs14 : s ≤ 14)
    (h : ∃ moves, IsPerfect s 14 moves) : s = 2 := by
  by_contra hs2
  by_cases hhalf : (14 : ℤ) < 2 * s
  · exact amsd_no_perfect_of_half_lt (N := 14) (by decide) (by omega) h
  · have hmem : s ∈ ([1, 3, 4, 5, 6, 7] : List ℤ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    exact not_isPerfect_of_not_hasPerfectBool
      (List.all_eq_true.mp no_perfect_fourteen_other s hmem) h

end Papers.arxiv_2610_10095

end
