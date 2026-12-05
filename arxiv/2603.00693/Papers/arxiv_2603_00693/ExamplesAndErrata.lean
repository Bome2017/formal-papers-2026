module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bjorn Andreas Ager-Hart, Melissa Beerbower,
   Pamela E. Harris, Joakim Jakovleski, Matt McClinton, "Counting ℓ-Interval Fubini Rankings
   Through their Parking Outcomes", arXiv:2603.00693 (v1), https://arxiv.org/abs/2603.00693v1.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2603_00693.MaxRankAndRestricted
public import Papers.arxiv_2603_00693.PingalaFin5Witness

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm

/-!
# Worked Examples, Source Discrepancies, and Sharp Repairs

This module formalizes the remaining small worked examples from Section 2 (`arXiv:2603.00693v1`)
together with compiling counterexamples on genuine carriers and sharp repaired statements for
five source discrepancies in `Final.tex`:

1. **Introduction (`L268`)**: `F₁ = F₂ = 1` conflicts with `P₁(2) = |FR₂↑(1)| = 2` and with
   Section 3 (`L988`, `F₁ = 1, F₂ = 2`).
2. **Section 4 Example (`L1204`)**: for `π = 1342` and `ℓ = 2`, the run lengths are `3` and `1`,
   both `≤ ℓ + 1 = 3`, so Theorem 4.2 assigns `S_π = {3, 1}` and `B_π = ∅` rather than
   `B_π = {3}, S_π = {1}` (the product count `4` is unchanged).
3. **Corollary 4.1 proof display (`L1229`)**: the typographical exponent `2^{c₁ - 1}` (in place
   of `2^{cᵢ - 1}` from `L1215`) disagrees with `|FR_n(ℓ)|` already at `n = 3, ℓ = 1` (`14 ≠ 12`).
4. **Section 5.3 Lemma proof (`L1327–L1328`)**: removing the `n - m + 1` entries equal to `m`
   leaves `m - 1` entries (not `n - m + 1`), and Lemma 2.1 requires sorting the subtuple first
   (`α = (4, 2, 1, 2) ∈ MFR₄(4)` leaves `(2, 1, 2)` of length `3 ≠ 1`, which is a Fubini
   ranking violating the unsorted condition at indices `1` and `3`). The lemma statement
   `|MFR_n(m)| = \binom{n}{n - m + 1} \mathrm{Fub}_{m - 1}` holds unconditionally.
5. **Section 5.4 (`L1339, L1346`)**: `⋃_{k=1}^n RFR_n(k) = FR_n` omits `k = 0` (the `n!`
   permutations with zero ties) and includes empty sets for `k > ⌊n / 2⌋`; the sharp identity
   is `⋃_{k=0}^{⌊n / 2⌋} RFR_n(k) = FR_n`.

## Main declarations

- `Papers.arxiv_2603_00693.parkingOutcome_perm_4213_witness`,
  `Papers.arxiv_2603_00693.flattenList_witness_3471256`: Section 2 worked permutation-inverse
  and nested-list flattening examples.
- `Papers.arxiv_2603_00693.erratum_intro_pingala_one_seed_counterexample`,
  `Papers.arxiv_2603_00693.pingala_one_seed_sharp_repair`: counterexample and sharp repair for
  `L268`.
- `Papers.arxiv_2603_00693.erratum_sec4_example_1342_splits`,
  `Papers.arxiv_2603_00693.sec4_example_1342_sharp_repair`: counterexample and sharp repair for
  `L1204`.
- `Papers.arxiv_2603_00693.erratum_cor41_proof_first_part_exponent`,
  `Papers.arxiv_2603_00693.cor41_sharp_repair`: counterexample and sharp repair for `L1229`.
- `Papers.arxiv_2603_00693.erratum_sec53_proof_length_and_unsorted`,
  `Papers.arxiv_2603_00693.sec53_card_mfrSet_sharp_repair`: counterexample and sharp lemma for
  `L1327–L1328`.
- `Papers.arxiv_2603_00693.erratum_sec54_union_range_counterexample`,
  `Papers.arxiv_2603_00693.sec54_rfrSet_union_sharp_repair`: counterexample and sharp union for
  `L1339, L1346`.

## Source correspondence

- `Final.tex` (`arXiv:2603.00693v1`):
  - Section 2 (`L472–L478`, `L501`): `parkingOutcome_perm_4213_witness`,
    `flattenList_witness_3471256`.
  - Section 1 (`L268`): `erratum_intro_pingala_one_seed_counterexample`,
    `pingala_one_seed_sharp_repair`.
  - Section 4 (`L1204`, `L1229`): `erratum_sec4_example_1342_splits`,
    `sec4_example_1342_sharp_repair`, `erratum_cor41_proof_first_part_exponent`,
    `cor41_sharp_repair`.
  - Section 5.3 (`L1327–L1328`) & Section 5.4 (`L1339, L1346`):
    `erratum_sec53_proof_length_and_unsorted`, `sec53_card_mfrSet_sharp_repair`,
    `erratum_sec54_union_range_counterexample`, `sec54_rfrSet_union_sharp_repair`.

## Formalization Notes

Documents all five statement/proof discrepancies above with compiling counterexamples and sharp
repairs.
-/

@[expose] public section

namespace Papers.arxiv_2603_00693

open Combinatorics
open scoped BigOperators

/-! ### Additional Section 2 worked examples -/

/-- Section 2 permutation-inverse example (`arXiv:2603.00693v1`, L472–L478): for `π = 4213`
(0-indexed `![3, 1, 0, 2]`), `π⁻¹ = 3241` (`![2, 1, 3, 0]`) and `parkingOutcome π = π⁻¹`. -/
theorem parkingOutcome_perm_4213_witness :
    let π : Equiv.Perm (Fin 4) :=
      Equiv.mk (![3, 1, 0, 2] : Fin 4 → Fin 4) (![2, 1, 3, 0] : Fin 4 → Fin 4)
        (by decide) (by decide)
    (fun i : Fin 4 ↦ (π⁻¹ : Equiv.Perm (Fin 4)) i) = ![2, 1, 3, 0] ∧
      (fun s : Fin 4 ↦
        parkingOutcome (π : Fin 4 → Fin 4) (isParkingFunction_of_perm π) s) = ![2, 1, 3, 0] := by
  intro π
  refine ⟨by ext i; fin_cases i <;> decide, ?_⟩
  rw [parkingOutcome_perm]
  ext i
  fin_cases i <;> decide

/-- Section 2 flattening example (`arXiv:2603.00693v1`, L501):
`Flatten(({3,4,7}, {1}, {2,5,6})) = 3471256` (0-indexed `[2, 3, 6, 0, 1, 4, 5]`). -/
theorem flattenList_witness_3471256 :
    flattenList ([{2, 3, 6}, {0}, {1, 4, 5}] : List (Finset (Fin 7))) =
      [2, 3, 6, 0, 1, 4, 5] := by
  have hs1 : ({2, 3, 6} : Finset (Fin 7)).sort (· ≤ ·) = [2, 3, 6] := by
    have hnd : ([2, 3, 6] : List (Fin 7)).Nodup := by decide
    have hpw : ([2, 3, 6] : List (Fin 7)).Pairwise (· ≤ ·) := by decide
    have hset : ([2, 3, 6] : List (Fin 7)).toFinset = {2, 3, 6} := by decide
    rw [← hset]
    exact (List.toFinset_sort (· ≤ ·) hnd).mpr hpw
  have hs2 : ({0} : Finset (Fin 7)).sort (· ≤ ·) = [0] := by
    have hnd : ([0] : List (Fin 7)).Nodup := by decide
    have hpw : ([0] : List (Fin 7)).Pairwise (· ≤ ·) := by decide
    have hset : ([0] : List (Fin 7)).toFinset = {0} := by decide
    rw [← hset]
    exact (List.toFinset_sort (· ≤ ·) hnd).mpr hpw
  have hs3 : ({1, 4, 5} : Finset (Fin 7)).sort (· ≤ ·) = [1, 4, 5] := by
    have hnd : ([1, 4, 5] : List (Fin 7)).Nodup := by decide
    have hpw : ([1, 4, 5] : List (Fin 7)).Pairwise (· ≤ ·) := by decide
    have hset : ([1, 4, 5] : List (Fin 7)).toFinset = {1, 4, 5} := by decide
    rw [← hset]
    exact (List.toFinset_sort (· ≤ ·) hnd).mpr hpw
  rw [flattenList_def, List.map_cons, List.map_cons, List.map_singleton, hs1, hs2, hs3]
  rfl

/-! ### Item 1: Introduction `F₁ = F₂ = 1` vs `P_n(1)` and `|FR_n^↑(1)|` (`L268`) -/

/-- **Erratum 1 counterexample (`arXiv:2603.00693v1`, L268)**: the `1`-Pingala number at `n = 2`
and the count of weakly increasing unit Fubini rankings of length `2` both equal `2`, whereas
the standard Fibonacci sequence seeded by `F₁ = F₂ = 1` gives `Nat.fib 2 = 1`. -/
theorem erratum_intro_pingala_one_seed_counterexample :
    pingalaNumber 1 2 = 2 ∧
      (Finset.univ.filter fun α : Fin 2 → Fin 2 ↦
          IsUnitFubiniRanking α ∧ Monotone α).card = 2 ∧
      (Finset.univ.filter fun α : Fin 2 → Fin 2 ↦
          IsUnitFubiniRanking α ∧ Monotone α) = {![0, 0], ![0, 1]} ∧
      Nat.fib 2 = 1 ∧
      pingalaNumber 1 2 ≠ Nat.fib 2 ∧
      (Finset.univ.filter fun α : Fin 2 → Fin 2 ↦
          IsUnitFubiniRanking α ∧ Monotone α).card ≠ Nat.fib 2 := by
  have hp : pingalaNumber 1 2 = 2 := by
    rw [pingalaNumber_of_le 1 2 (by decide) (by decide)]
    decide
  have hfilt :
      (Finset.univ.filter fun α : Fin 2 → Fin 2 ↦
          IsUnitFubiniRanking α ∧ Monotone α) = {![0, 0], ![0, 1]} := by
    decide
  have hcard :
      (Finset.univ.filter fun α : Fin 2 → Fin 2 ↦
          IsUnitFubiniRanking α ∧ Monotone α).card = 2 := by
    rw [hfilt]
    decide
  have hfib : Nat.fib 2 = 1 := Nat.fib_two
  exact ⟨hp, hcard, hfilt, hfib, by omega, by omega⟩

/-- **Erratum 1 sharp repair**: matching Section 3 (`L988`), shifting the Fibonacci index to
`F_n := Nat.fib (n + 1)` (`F₁ = 1, F₂ = 2`) makes `pingalaNumber 1 n = F_n` and
`|FR_n^↑(1)| = F_n` hold for every `n : ℕ`. -/
theorem pingala_one_seed_sharp_repair (n : ℕ) :
    (Finset.univ.filter fun α : Fin n → Fin n ↦
        IsUnitFubiniRanking α ∧ Monotone α).card = Nat.fib (n + 1) ∧
      pingalaNumber 1 n = Nat.fib (n + 1) :=
  ⟨(card_monotone_unitFubiniRankings n).1, pingalaNumber_one_eq_fib n⟩

/-! ### Item 2: Section 4 `π = 1342, ℓ = 2` multiset partition (`L1204`) -/

/-- **Erratum 2 counterexample (`arXiv:2603.00693v1`, L1204)**: for `π = 1342` (0-indexed
`![0, 2, 3, 1]`) and `ℓ = 2`, Theorem 4.2 places run lengths `≤ ℓ + 1 = 3` in `S_π` and `> 3` in
`B_π`, so `S_π ≠ {1}` and `B_π ≠ {3}` (the run of length `3` belongs to `S_π`, not `B_π`). -/
theorem erratum_sec4_example_1342_splits :
    let π : Equiv.Perm (Fin 4) :=
      Equiv.ofBijective (![0, 2, 3, 1] : Fin 4 → Fin 4) (by decide)
    smallRunLengths π 2 ≠ ({1} : Multiset ℕ) ∧
      largeRunLengths π 2 ≠ ({3} : Multiset ℕ) := by
  intro π
  obtain ⟨hs, hl, _, _⟩ := intervalOutcomePreimage_witness_1342
  rw [hs, hl]
  exact ⟨by decide, by decide⟩

/-- **Erratum 2 sharp repair**: for `π = 1342` and `ℓ = 2`, `S_π = {3, 1}` and `B_π = 0`, which
still produces `|(intervalOutcomePreimage π 2)| = 4` and the four stated preimage elements. -/
theorem sec4_example_1342_sharp_repair :
    let π : Equiv.Perm (Fin 4) :=
      Equiv.ofBijective (![0, 2, 3, 1] : Fin 4 → Fin 4) (by decide)
    smallRunLengths π 2 = ({3, 1} : Multiset ℕ) ∧
      largeRunLengths π 2 = (0 : Multiset ℕ) ∧
      (intervalOutcomePreimage π 2).card = 4 ∧
      intervalOutcomePreimage π 2 =
        {![0, 3, 0, 0], ![0, 3, 0, 2], ![0, 3, 1, 1], ![0, 3, 1, 2]} :=
  intervalOutcomePreimage_witness_1342

/-! ### Item 3: Corollary 4.1 proof display `2^{c₁ - 1}` (`L1229`) -/

/-- **Erratum 3 counterexample (`arXiv:2603.00693v1`, L1229)**: replacing the per-part exponent
`2^{cᵢ - 1}` (`L1215`) by `2^{c₁ - 1}` (`L1229`) fails on the composition `c = (1, 2)` of `3`
at `ℓ = 1` (`1 ≠ 2`), and yields `14 ≠ 12 = |FR₃(1)|` in the full composition sum. -/
theorem erratum_cor41_proof_first_part_exponent :
    let c12 : Composition 3 := ⟨[1, 2], by decide, by decide⟩
    (∏ _r ∈ Finset.univ.filter (fun r : Fin c12.length ↦ c12.blocksFun r ≤ 1 + 1),
        2 ^ (c12.blocksFun ⟨0, by decide⟩ - 1)) ≠
      (∏ r ∈ Finset.univ.filter (fun r : Fin c12.length ↦ c12.blocksFun r ≤ 1 + 1),
        2 ^ (c12.blocksFun r - 1)) ∧
    (∑ k ∈ Finset.Icc 1 3,
      ∑ c ∈ Finset.univ.filter (fun c : Composition 3 ↦ c.length = k),
        compPermCount 3 c *
          ((∏ _r ∈ Finset.univ.filter (fun r : Fin c.length ↦ c.blocksFun r ≤ 1 + 1),
              2 ^ (c.blocksFun ⟨0, c.length_pos_of_pos (by decide)⟩ - 1)) *
            (∏ r ∈ Finset.univ.filter (fun r : Fin c.length ↦ 1 + 1 < c.blocksFun r),
              pingalaNumber 1 (c.blocksFun r)))) ≠
      (intervalFubiniRankings 3 1).card := by
  intro c12
  let c3 : Composition 3 := ⟨[3], by decide, by decide⟩
  let c21 : Composition 3 := ⟨[2, 1], by decide, by decide⟩
  let c111 : Composition 3 := ⟨[1, 1, 1], by decide, by decide⟩
  have hc12_err :
      (∏ _r ∈ Finset.univ.filter (fun r : Fin c12.length ↦ c12.blocksFun r ≤ 1 + 1),
          2 ^ (c12.blocksFun ⟨0, by decide⟩ - 1)) = 1 := by
    have hfilt : Finset.univ.filter (fun r : Fin c12.length ↦ c12.blocksFun r ≤ 1 + 1) =
        Finset.univ := by
      ext r; fin_cases r <;> decide
    rw [hfilt, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    decide
  have hc12_ok :
      (∏ r ∈ Finset.univ.filter (fun r : Fin c12.length ↦ c12.blocksFun r ≤ 1 + 1),
          2 ^ (c12.blocksFun r - 1)) = 2 := by
    have hfilt : Finset.univ.filter (fun r : Fin c12.length ↦ c12.blocksFun r ≤ 1 + 1) =
        Finset.univ := by
      ext r; fin_cases r <;> decide
    rw [hfilt]
    change (∏ r : Fin 2, 2 ^ (c12.blocksFun r - 1)) = 2
    rw [Fin.prod_univ_two]
    decide
  have hpart1 :
      (∏ _r ∈ Finset.univ.filter (fun r : Fin c12.length ↦ c12.blocksFun r ≤ 1 + 1),
          2 ^ (c12.blocksFun ⟨0, by decide⟩ - 1)) ≠
        (∏ r ∈ Finset.univ.filter (fun r : Fin c12.length ↦ c12.blocksFun r ≤ 1 + 1),
          2 ^ (c12.blocksFun r - 1)) := by
    rw [hc12_err, hc12_ok]
    decide
  have hlen1 : Finset.univ.filter (fun c : Composition 3 ↦ c.length = 1) = {c3} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hlen
      have hlen_b : c.blocks.length = 1 := hlen
      rcases hblocks : c.blocks with _ | ⟨a, _ | rest⟩
      · simp [hblocks] at hlen_b
      · have hsum : c.blocks.sum = 3 := c.blocks_sum
        rw [hblocks] at hsum
        simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        subst hsum
        exact Composition.ext hblocks
      · simp [hblocks] at hlen_b
    · rintro rfl; rfl
  have hlen2 : Finset.univ.filter (fun c : Composition 3 ↦ c.length = 2) = {c21, c12} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hlen
      have hlen_b : c.blocks.length = 2 := hlen
      rcases hblocks : c.blocks with _ | ⟨a, _ | ⟨b, _ | rest⟩⟩
      · simp [hblocks] at hlen_b
      · simp [hblocks] at hlen_b
      · have ha : 0 < a := c.blocks_pos (hblocks ▸ List.mem_cons_self)
        have hb : 0 < b :=
          c.blocks_pos (hblocks ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have hsum : c.blocks.sum = 3 := c.blocks_sum
        rw [hblocks] at hsum
        simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        have hcases : (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl (Composition.ext hblocks)
        · exact Or.inr (Composition.ext hblocks)
      · simp [hblocks] at hlen_b
    · rintro (rfl | rfl) <;> rfl
  have hlen3 : Finset.univ.filter (fun c : Composition 3 ↦ c.length = 3) = {c111} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hlen
      have hlen_b : c.blocks.length = 3 := hlen
      rcases hblocks : c.blocks with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | rest⟩⟩⟩
      · simp [hblocks] at hlen_b
      · simp [hblocks] at hlen_b
      · simp [hblocks] at hlen_b
      · have ha : 0 < a := c.blocks_pos (hblocks ▸ List.mem_cons_self)
        have hb : 0 < b :=
          c.blocks_pos (hblocks ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have hd : 0 < d := c.blocks_pos
          (hblocks ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have hsum : c.blocks.sum = 3 := c.blocks_sum
        rw [hblocks] at hsum
        simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        have : a = 1 ∧ b = 1 ∧ d = 1 := by omega
        rcases this with ⟨rfl, rfl, rfl⟩
        exact Composition.ext hblocks
      · simp [hblocks] at hlen_b
    · rintro rfl; rfl
  have hc21_ne : c21 ≠ c12 := by
    intro h
    have hb : c21.blocks = c12.blocks := congrArg Composition.blocks h
    simp [c21, c12] at hb
  have hw3 :
      ((∏ _r ∈ Finset.univ.filter (fun r : Fin c3.length ↦ c3.blocksFun r ≤ 1 + 1),
          2 ^ (c3.blocksFun ⟨0, c3.length_pos_of_pos (by decide)⟩ - 1)) *
        (∏ r ∈ Finset.univ.filter (fun r : Fin c3.length ↦ 1 + 1 < c3.blocksFun r),
          pingalaNumber 1 (c3.blocksFun r))) = 3 := by
    have hf1 : Finset.univ.filter (fun r : Fin c3.length ↦ c3.blocksFun r ≤ 1 + 1) = ∅ := by
      ext r; fin_cases r; decide
    have hf2 : Finset.univ.filter (fun r : Fin c3.length ↦ 1 + 1 < c3.blocksFun r) =
        Finset.univ := by
      ext r; fin_cases r; decide
    rw [hf1, hf2, Finset.prod_empty, one_mul]
    change (∏ r : Fin 1, pingalaNumber 1 (c3.blocksFun r)) = 3
    rw [Fin.prod_univ_one]
    have hc3_0 : c3.blocksFun 0 = 3 := rfl
    rw [hc3_0, pingalaNumber_one_eq_fib]
    decide
  have hw21 :
      ((∏ _r ∈ Finset.univ.filter (fun r : Fin c21.length ↦ c21.blocksFun r ≤ 1 + 1),
          2 ^ (c21.blocksFun ⟨0, c21.length_pos_of_pos (by decide)⟩ - 1)) *
        (∏ r ∈ Finset.univ.filter (fun r : Fin c21.length ↦ 1 + 1 < c21.blocksFun r),
          pingalaNumber 1 (c21.blocksFun r))) = 4 := by
    have hf1 : Finset.univ.filter (fun r : Fin c21.length ↦ c21.blocksFun r ≤ 1 + 1) =
        Finset.univ := by
      ext r; fin_cases r <;> decide
    have hf2 : Finset.univ.filter (fun r : Fin c21.length ↦ 1 + 1 < c21.blocksFun r) = ∅ := by
      ext r; fin_cases r <;> decide
    rw [hf1, hf2, Finset.prod_empty, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    decide
  have hw12 :
      ((∏ _r ∈ Finset.univ.filter (fun r : Fin c12.length ↦ c12.blocksFun r ≤ 1 + 1),
          2 ^ (c12.blocksFun ⟨0, c12.length_pos_of_pos (by decide)⟩ - 1)) *
        (∏ r ∈ Finset.univ.filter (fun r : Fin c12.length ↦ 1 + 1 < c12.blocksFun r),
          pingalaNumber 1 (c12.blocksFun r))) = 1 := by
    have hf2 : Finset.univ.filter (fun r : Fin c12.length ↦ 1 + 1 < c12.blocksFun r) = ∅ := by
      ext r; fin_cases r <;> decide
    rw [hf2, Finset.prod_empty, mul_one]
    exact hc12_err
  have hw111 :
      ((∏ _r ∈ Finset.univ.filter (fun r : Fin c111.length ↦ c111.blocksFun r ≤ 1 + 1),
          2 ^ (c111.blocksFun ⟨0, c111.length_pos_of_pos (by decide)⟩ - 1)) *
        (∏ r ∈ Finset.univ.filter (fun r : Fin c111.length ↦ 1 + 1 < c111.blocksFun r),
          pingalaNumber 1 (c111.blocksFun r))) = 1 := by
    have hf1 : Finset.univ.filter (fun r : Fin c111.length ↦ c111.blocksFun r ≤ 1 + 1) =
        Finset.univ := by
      ext r; fin_cases r <;> decide
    have hf2 : Finset.univ.filter (fun r : Fin c111.length ↦ 1 + 1 < c111.blocksFun r) = ∅ := by
      ext r; fin_cases r <;> decide
    rw [hf1, hf2, Finset.prod_empty, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    decide
  have hsum_err :
      (∑ k ∈ Finset.Icc 1 3,
        ∑ c ∈ Finset.univ.filter (fun c : Composition 3 ↦ c.length = k),
          compPermCount 3 c *
            ((∏ _r ∈ Finset.univ.filter (fun r : Fin c.length ↦ c.blocksFun r ≤ 1 + 1),
                2 ^ (c.blocksFun ⟨0, c.length_pos_of_pos (by decide)⟩ - 1)) *
              (∏ r ∈ Finset.univ.filter (fun r : Fin c.length ↦ 1 + 1 < c.blocksFun r),
                pingalaNumber 1 (c.blocksFun r)))) = 14 := by
    rw [Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
      Finset.Icc_self, Finset.sum_singleton, hlen1, hlen2, hlen3, Finset.sum_singleton,
      Finset.sum_pair hc21_ne, Finset.sum_singleton, hw3, hw21, hw12, hw111]
    obtain ⟨h3, h21, h12, h111⟩ := compPermCount_fin3_witness
    rw [h3, h21, h12, h111]
    decide
  have hcard12 : (intervalFubiniRankings 3 1).card = 12 := by
    rw [← unitFubiniRankings_def]
    exact unitFubiniRankings_witness_fin3.1
  refine ⟨hpart1, ?_⟩
  rw [hsum_err, hcard12]
  decide

/-- **Erratum 3 sharp repair**: using the per-part exponent `2^{cᵢ - 1}` (`L1215`) gives
`card_intervalFubiniRankings_eq_sum_comp` for all `1 ≤ n, ℓ : ℕ`, evaluating to `12` at
`n = 3, ℓ = 1`. -/
theorem cor41_sharp_repair :
    (∀ {n : ℕ}, 1 ≤ n → ∀ ℓ : ℕ,
      (intervalFubiniRankings n ℓ).card =
        ∑ k ∈ Finset.Icc 1 n,
          ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = k),
            compPermCount n c *
              ((∏ r ∈ Finset.univ.filter (fun r : Fin c.length ↦ c.blocksFun r ≤ ℓ + 1),
                  2 ^ (c.blocksFun r - 1)) *
                (∏ r ∈ Finset.univ.filter (fun r : Fin c.length ↦ ℓ + 1 < c.blocksFun r),
                  pingalaNumber ℓ (c.blocksFun r)))) ∧
      (intervalFubiniRankings 3 1).card = 12 :=
  ⟨fun hn ℓ ↦ card_intervalFubiniRankings_eq_sum_comp hn ℓ,
    by rw [← unitFubiniRankings_def]; exact unitFubiniRankings_witness_fin3.1⟩

/-! ### Item 4: Section 5.3 Lemma proof length and unsorted subtuple (`L1327–L1328`) -/

/-- **Erratum 4 counterexample (`arXiv:2603.00693v1`, L1327–L1328)**: for `n = 4, m = 4`, the
ranking `α = (4, 2, 1, 2)` (0-indexed `![3, 1, 0, 1]`) lies in `mfrSet 4 4`; removing its
maximum-rank entries leaves `m - 1 = 3` entries (`≠ 1 = n - m + 1`), and the remaining subtuple
`β = (2, 1, 2)` (`![1, 0, 1]`) is a valid Fubini ranking yet fails the unsorted condition
`β i = i ∨ β i = β (i - 1)` at indices `0` and `2`, whereas `β ∘ Tuple.sort β = ![0, 1, 1]`
satisfies it. -/
theorem erratum_sec53_proof_length_and_unsorted :
    let α : Fin 4 → Fin 4 := ![3, 1, 0, 1]
    let β : Fin 3 → Fin 3 := ![1, 0, 1]
    α ∈ mfrSet 4 4 ∧
      (Finset.univ.filter fun c : Fin 4 ↦ α c ≠ 3).card = 3 ∧
      (Finset.univ.filter fun c : Fin 4 ↦ α c ≠ 3).card ≠ 4 - 4 + 1 ∧
      IsFubiniRanking β ∧
      β ⟨0, by decide⟩ ≠ ⟨0, by decide⟩ ∧
      β ⟨2, by decide⟩ ≠ β ⟨1, by decide⟩ ∧
      β ⟨2, by decide⟩ ≠ ⟨2, by decide⟩ ∧
      ¬ (∀ i : Fin 3, β i = i ∨
          ∃ _ : 0 < i.1, β i = β ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) ∧
      (∀ i : Fin 3, (β ∘ Tuple.sort β) i = i ∨
          ∃ _ : 0 < i.1,
            (β ∘ Tuple.sort β) i =
              (β ∘ Tuple.sort β) ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) := by
  intro α β
  have hFub : IsFubiniRanking β := by decide
  refine ⟨by decide, by decide, by decide, hFub, by decide, by decide, by decide, ?_,
    (isFubiniRanking_iff_sort_eq β).mp hFub⟩
  intro hbad
  rcases hbad ⟨0, by decide⟩ with h0 | ⟨hpos, _⟩
  · revert h0; decide
  · dsimp only at hpos
    omega

/-- **Erratum 4 sharp repair**: the Section 5.3 Lemma statement holds as proved in `card_mfrSet`,
and evaluates to `|(mfrSet 4 4)| = 4.choose 1 * Nat.orderedBell 3 = 52` at `n = 4, m = 4`. -/
theorem sec53_card_mfrSet_sharp_repair :
    (∀ {n m : ℕ}, 1 ≤ m → m ≤ n →
        (mfrSet n m).card = n.choose (n - m + 1) * Nat.orderedBell (m - 1)) ∧
      (mfrSet 4 4).card = 52 := by
  refine ⟨fun hm1 hmn ↦ card_mfrSet hm1 hmn, ?_⟩
  rw [card_mfrSet (by decide) (by decide), ← card_fubiniRankings 3, fubiniRankings_witness_fin3.1]
  decide

/-! ### Item 5: Section 5.4 `⋃_{k=1}^n RFR_n(k) = FR_n` omits `k = 0` (`L1339, L1346`) -/

/-- **Erratum 5 counterexample (`arXiv:2603.00693v1`, L1339, L1346)**: for every `n : ℕ`, the
identity ranking `id : Fin n → Fin n` belongs to `fubiniRankings n` (`rfrSet n 0`) and not to
`(Finset.Icc 1 n).biUnion (rfrSet n)`. Concretely, `|(Finset.Icc 1 1).biUnion (rfrSet 1)| = 0 ≠ 1`,
`|(Finset.Icc 1 3).biUnion (rfrSet 3)| = 7 ≠ 13`, and `rfrSet 3 2 = ∅`, `rfrSet 3 3 = ∅`. -/
theorem erratum_sec54_union_range_counterexample :
    (∀ n : ℕ,
      (id : Fin n → Fin n) ∈ fubiniRankings n ∧
        (id : Fin n → Fin n) ∉ (Finset.Icc 1 n).biUnion (rfrSet n) ∧
        (Finset.Icc 1 n).biUnion (rfrSet n) ≠ fubiniRankings n) ∧
      ((Finset.Icc 1 1).biUnion (rfrSet 1)).card = 0 ∧
      (fubiniRankings 1).card = 1 ∧
      ((Finset.Icc 1 3).biUnion (rfrSet 3)).card = 7 ∧
      (fubiniRankings 3).card = 13 ∧
      rfrSet 3 2 = ∅ ∧ rfrSet 3 3 = ∅ := by
  have hgen : ∀ n : ℕ,
      (id : Fin n → Fin n) ∈ fubiniRankings n ∧
        (id : Fin n → Fin n) ∉ (Finset.Icc 1 n).biUnion (rfrSet n) ∧
        (Finset.Icc 1 n).biUnion (rfrSet n) ≠ fubiniRankings n := by
    intro n
    have hid_fub : (id : Fin n → Fin n) ∈ fubiniRankings n :=
      mem_fubiniRankings.mpr (isFubiniRanking_of_perm 1)
    have hid_zero : (id : Fin n → Fin n) ∈ rfrSet n 0 := by
      rw [rfrSet_zero_eq_perms n]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, rfl⟩
    have hid_not : (id : Fin n → Fin n) ∉ (Finset.Icc 1 n).biUnion (rfrSet n) := by
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨k, hk, hα⟩
      have hk_ne : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      have hdisj := pairwiseDisjoint_rfrSet n (Set.mem_univ k) (Set.mem_univ 0) hk_ne
      exact Finset.disjoint_left.mp hdisj hα hid_zero
    exact ⟨hid_fub, hid_not, fun heq ↦ hid_not (heq ▸ hid_fub)⟩
  have h1_icc : ((Finset.Icc 1 1).biUnion (rfrSet 1)).card = 0 := by
    rw [Finset.Icc_self, Finset.singleton_biUnion, rfrSet_eq_empty_of_div_lt (by decide),
      Finset.card_empty]
  have h1_fub : (fubiniRankings 1).card = 1 := by
    rw [card_fubiniRankings 1]
    decide
  have h3_icc : ((Finset.Icc 1 3).biUnion (rfrSet 3)).card = 7 := by
    obtain ⟨_, h31, h32, h33⟩ := rfrSet_witness_fin3
    have hdisj : (Finset.Icc 1 3 : Set ℕ).PairwiseDisjoint (rfrSet 3) := fun a _ b _ hne ↦
      pairwiseDisjoint_rfrSet 3 (Set.mem_univ a) (Set.mem_univ b) hne
    rw [Finset.card_biUnion hdisj, Finset.sum_Icc_succ_top (by decide),
      Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton]
    norm_num [h31, h32, h33]
  have h3_fub : (fubiniRankings 3).card = 13 := fubiniRankings_witness_fin3.1
  exact ⟨hgen, h1_icc, h1_fub, h3_icc, h3_fub,
    rfrSet_eq_empty_of_div_lt (by decide), rfrSet_eq_empty_of_div_lt (by decide)⟩

/-- **Erratum 5 sharp repair**: including `k = 0` (`rfrSet n 0`) and truncating at `n / 2`
partitions `fubiniRankings n` into nonempty tie-count strata summing to `Nat.orderedBell n`. -/
theorem sec54_rfrSet_union_sharp_repair (n : ℕ) :
    (Finset.range (n / 2 + 1)).biUnion (rfrSet n) = fubiniRankings n ∧
      ∑ k ∈ Finset.range (n / 2 + 1), (rfrSet n k).card = Nat.orderedBell n ∧
      (∀ k : ℕ, n / 2 < k → rfrSet n k = ∅) :=
  ⟨biUnion_range_rfrSet n, sum_card_rfrSet n, fun _ hk ↦ rfrSet_eq_empty_of_div_lt hk⟩

end Papers.arxiv_2603_00693
