module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryota Inagaki, Tanya Khovanova,
   and Austin Luo, "Chip-firing on the Lattice of Nonnegative Integer Points",
   arXiv:2601.09125, https://arxiv.org/abs/2601.09125. Original paper copyright (c) 2026
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   for Formal Papers; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2601_09125.TotalFirings

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Middle of the Intermediate Firing Configuration

This module formalizes Section 6 of `arXiv:2601.09125v2`:

1. **General structure of rows** (`Theorem 6.1`, ): proves
   that each row of $F(x, y)$ strictly increases by at least `2` per step on the left of the
   symmetry line (`y < x`) from its leftmost nonzero entry, increases by at least `1` into the
   central entry (`y = x`), and decreases symmetrically on the right (`x < y`). Deduces that the
   nonzero support of every active row `i < firstZeroRow n` is a contiguous symmetric interval
   `[y₀, i - y₀]` of length `i - 2 * y₀ + 1`.
2. **Row lengths and parity alternation** (`rowLength`, `maxRowLength`, `nonzeroRowCount`,
   `Example 6`, `Theorem 6.2`, `Proposition 6.3`, `Example 7`): proves that consecutive nonzero
   rows have row lengths differing by `±1`, proves the `[1, a]` (`4 ≤ a ≤ 7`) period-2 length
   preservation law, and verifies the full row-length profile for $n = 9$ (`92` rows) and the
   initial arithmetic progression of `maxRowLength` for $n \le 7$ (`OEIS A390355`).
3. **Central decrease, row-count upper bound, and even row count** (`Proposition 6.4`,
   `Proposition 6.5`, `Proposition 6.6`): proves $F(x + 1, x + 1) \le F(x, x) - 2$ for $n \ge 1$
   and $F(x, x) > 0$, deduces the central-binomial upper bound on `nonzeroRowCount n` (and on
   the furthest stable chip from the root), and proves that the number of nonzero rows in $F_n$
   (`OEIS A390129`) is even for every $n \ge 1$.

## Main declarations

- `Papers.arxiv_2601_09125.theorem_6_1_increase_until_middle`
- `Papers.arxiv_2601_09125.rowLength`, `Papers.arxiv_2601_09125.maxRowLength`
- `Papers.arxiv_2601_09125.nonzeroRowCount`
- `Papers.arxiv_2601_09125.example_6_row_lengths_nine`
- `Papers.arxiv_2601_09125.theorem_6_2_row_length_step`
- `Papers.arxiv_2601_09125.proposition_6_3_row_starts_one_a`
- `Papers.arxiv_2601_09125.nonvacuity_prop_6_3`
- `Papers.arxiv_2601_09125.example_7_max_row_length_ap`
- `Papers.arxiv_2601_09125.proposition_6_4_center_decreasing`
- `Papers.arxiv_2601_09125.proposition_6_5_finite_bound_on_rows`
- `Papers.arxiv_2601_09125.stableConfig_row_bound_of_pos`
- `Papers.arxiv_2601_09125.proposition_6_6_even_nonzero_rows`

## Source correspondence

- `5_Unlabeled_Chip_Firing_on_Grid.tex`:
  - `Theorem 6.1` (, L436-442):
    `theorem_6_1_increase_until_middle`.
  - `Example 6` (L471-475): `example_6_row_lengths_nine`.
  - `Theorem 6.2` (L479-481): `theorem_6_2_row_length_step`.
  - `Proposition 6.3` (, L494-497):
    `proposition_6_3_row_starts_one_a`, `nonvacuity_prop_6_3`.
  - `Example 7` (L507-509): `example_7_max_row_length_ap`.
  - `Proposition 6.4` (, L518-520):
    `proposition_6_4_center_decreasing`.
  - `Proposition 6.5` (, L532-534):
    `proposition_6_5_finite_bound_on_rows`, `stableConfig_row_bound_of_pos`.
  - `Proposition 6.6` (L556-558): `proposition_6_6_even_nonzero_rows`.
-/

@[expose] public section

namespace Papers.arxiv_2601_09125

section IncreaseUntilMiddle

private lemma intermedConfig_zero_eq (x y : ℤ) :
    intermedConfig 0 x y = if x = 0 ∧ y = 0 then 1 else 0 := by
  by_cases h0 : x = 0 ∧ y = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp
  · simp only [h0, ↓reduceIte]
    by_cases hx : x < 0
    · exact intermedConfig_of_neg_left 0 hx y
    · by_cases hy : y < 0
      · exact intermedConfig_of_neg_right 0 x hy
      · have hpos : 1 ≤ x + y := by omega
        have hz0 : ∀ v ∈ intermedRowList 0 1, v = 0 := by decide
        obtain ⟨hle1, _⟩ := totalFirings_eq_totalFiringsUpTo hz0
        obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x)
        obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ y)
        subst ha hb
        exact intermedConfig_eq_zero_of_ge_firstZeroRow (by omega)

private lemma prop_6_1_nat_aux (n s : ℕ) :
    (∀ x y : ℕ, x + y = s → y < x →
      0 < intermedConfig n ((x : ℤ) + 1) ((y : ℤ) - 1) →
      intermedConfig n ((x : ℤ) + 1) ((y : ℤ) - 1) + 2 ≤ intermedConfig n x y) ∧
    (∀ x : ℕ, x + x = s →
      (0 < intermedConfig n x x ∨ 0 < intermedConfig n ((x : ℤ) + 1) ((x : ℤ) - 1)) →
      intermedConfig n ((x : ℤ) + 1) ((x : ℤ) - 1) + 1 ≤ intermedConfig n x x) := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨fun x y _ _ hpos ↦ ?_, fun x _ hpos ↦ ?_⟩
    · rw [intermedConfig_zero_eq] at hpos
      split_ifs at hpos with h0
      · omega
      · omega
    · rcases hpos with hxx | hx1
      · rw [intermedConfig_zero_eq] at hxx ⊢
        split_ifs at hxx with h0
        · rcases h0 with ⟨hx0, _⟩
          have hxz : x = 0 := by omega
          subst hxz
          simp
        · omega
      · rw [intermedConfig_zero_eq] at hx1
        split_ifs at hx1 with h0
        · omega
        · omega
  · have hn : 1 ≤ n := by omega
    induction s with
    | zero =>
      refine ⟨fun x y hxy hlt _ ↦ by omega, fun x hxx _ ↦ ?_⟩
      have hx0 : x = 0 := by omega
      subst hx0
      have hneg : ((0 : ℕ) : ℤ) - 1 < 0 := by omega
      rw [intermedConfig_of_neg_right n _ hneg]
      simp only [Nat.cast_zero, intermedConfig_zero_zero]
      have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    | succ s ih =>
      rcases ih with ⟨ih_left, ih_mid⟩
      have step_prev : ∀ x y : ℕ, x + y = s + 1 → y ≤ x →
          0 < intermedConfig n ((x : ℤ) + 1) ((y : ℤ) - 1) →
          intermedConfig n ((x : ℤ) + 1) ((y : ℤ) - 2) + 2 ≤
            intermedConfig n x ((y : ℤ) - 1) := by
        intro x y hxy hyle hpos
        have hy1 : 1 ≤ y := by
          by_contra hy0
          have hneg : ((y : ℤ) - 1) < 0 := by omega
          rw [intermedConfig_of_neg_right n _ hneg] at hpos
          omega
        have hy_sub : ((y : ℤ) - 1) = ((y - 1 : ℕ) : ℤ) := by omega
        have hy_sub2 : ((y : ℤ) - 2) = (((y - 1 : ℕ) : ℤ) - 1) := by omega
        by_cases hp2 : 0 < intermedConfig n ((x : ℤ) + 1) ((y : ℤ) - 2)
        · rw [hy_sub2] at hp2 ⊢
          rw [hy_sub]
          exact ih_left x (y - 1) (by omega) (by omega) hp2
        · have hz2 : intermedConfig n ((x : ℤ) + 1) ((y : ℤ) - 2) = 0 := by omega
          have hrec := intermedConfig_recurrence n
            (x := (x : ℤ) + 1) (y := (y : ℤ) - 1) (by omega)
          have hx_add_sub : ((x : ℤ) + 1 - 1) = x := by omega
          have hy_sub_1 : ((y : ℤ) - 1 - 1) = (y : ℤ) - 2 := by omega
          rw [hx_add_sub, hy_sub_1, hz2] at hrec
          omega
      refine ⟨fun x y hxy hlt hpos ↦ ?_, fun x hxx hdisj ↦ ?_⟩
      · have hprev := step_prev x y hxy hlt.le hpos
        have hy1 : 1 ≤ y := by
          by_contra hy0
          have hneg : ((y : ℤ) - 1) < 0 := by omega
          rw [intermedConfig_of_neg_right n _ hneg] at hpos
          omega
        have hx2 : 2 ≤ x := by omega
        have hrec_xy := intermedConfig_recurrence n (x := x) (y := y) (by omega)
        have hrec_next := intermedConfig_recurrence n
          (x := (x : ℤ) + 1) (y := (y : ℤ) - 1) (by omega)
        have hx_add_sub : ((x : ℤ) + 1 - 1) = x := by omega
        have hy_sub_1 : ((y : ℤ) - 1 - 1) = (y : ℤ) - 2 := by omega
        rw [hx_add_sub, hy_sub_1] at hrec_next
        have hx_sub : ((x : ℤ) - 1) = ((x - 1 : ℕ) : ℤ) := by omega
        have hpos_mid : 0 < intermedConfig n x ((y : ℤ) - 1) := by omega
        by_cases hy_lt : y < x - 1
        · have hleft2 : intermedConfig n x ((y : ℤ) - 1) + 2 ≤
              intermedConfig n ((x : ℤ) - 1) y := by
            have hx_succ : (((x - 1 : ℕ) : ℤ) + 1) = x := by omega
            rw [hx_sub]
            rw [← hx_succ] at hpos_mid ⊢
            exact ih_left (x - 1) y (by omega) hy_lt hpos_mid
          omega
        · have hy_eq : y = x - 1 := by omega
          have hmid2 : intermedConfig n x ((y : ℤ) - 1) + 1 ≤
              intermedConfig n ((x : ℤ) - 1) y := by
            have hx_eq_y : ((x : ℤ) - 1) = y := by omega
            have hx_succ : ((y : ℤ) + 1) = x := by omega
            rw [hx_eq_y]
            rw [← hx_succ] at hpos_mid ⊢
            exact ih_mid y (by omega) (Or.inr hpos_mid)
          have hev : Even (intermedConfig n ((x : ℤ) - 1) y) := by
            have hx_eq_y : ((x : ℤ) - 1) = y := by omega
            rw [hx_eq_y]
            exact proposition_4_4_even_centre hn (Nat.cast_nonneg y)
          rcases hev with ⟨m, hm⟩
          omega
      · rcases hdisj with hpos_xx | hpos_next
        · by_cases hpos_next : 0 < intermedConfig n ((x : ℤ) + 1) ((x : ℤ) - 1)
          · have hprev := step_prev x x hxx le_rfl hpos_next
            have hx1 : 1 ≤ x := by omega
            have hrec_xx := intermedConfig_recurrence n (x := x) (y := x) (by omega)
            have hsym := proposition_4_3_symmetry n ((x : ℤ) - 1) x
            have hrec_next := intermedConfig_recurrence n
              (x := (x : ℤ) + 1) (y := (x : ℤ) - 1) (by omega)
            have hx_add_sub : ((x : ℤ) + 1 - 1) = x := by omega
            have hx_sub_1 : ((x : ℤ) - 1 - 1) = (x : ℤ) - 2 := by omega
            rw [hx_add_sub, hx_sub_1] at hrec_next
            omega
          · omega
        · have hprev := step_prev x x hxx le_rfl hpos_next
          have hx1 : 1 ≤ x := by omega
          have hrec_xx := intermedConfig_recurrence n (x := x) (y := x) (by omega)
          have hsym := proposition_4_3_symmetry n ((x : ℤ) - 1) x
          have hrec_next := intermedConfig_recurrence n
            (x := (x : ℤ) + 1) (y := (x : ℤ) - 1) (by omega)
          have hx_add_sub : ((x : ℤ) + 1 - 1) = x := by omega
          have hx_sub_1 : ((x : ℤ) - 1 - 1) = (x : ℤ) - 2 := by omega
          rw [hx_add_sub, hx_sub_1] at hrec_next
          omega

/-- Row-monotonicity of the intermediate firing configuration (`Theorem 6.1`,
, L436-442): for every $(x, y) \in \mathbb{Z}^2$,
1. if $y < x$ and $F(x + 1, y - 1) > 0$, then $F(x, y) - F(x + 1, y - 1) \ge 2$,
2. if $y = x$ and $F(x + 1, y - 1) > 0$, then $F(x, y) - F(x + 1, y - 1) \ge 1$,
3. symmetrically on the right half ($x < y$), if $F(x - 1, y + 1) > 0$, then
   $F(x, y) - F(x - 1, y + 1) \ge 2$. -/
theorem theorem_6_1_increase_until_middle (n : ℕ) (x y : ℤ) :
    (y < x → 0 < intermedConfig n (x + 1) (y - 1) →
      intermedConfig n (x + 1) (y - 1) + 2 ≤ intermedConfig n x y) ∧
    (y = x → 0 < intermedConfig n (x + 1) (y - 1) →
      intermedConfig n (x + 1) (y - 1) + 1 ≤ intermedConfig n x y) ∧
    (x < y → 0 < intermedConfig n (x - 1) (y + 1) →
      intermedConfig n (x - 1) (y + 1) + 2 ≤ intermedConfig n x y) := by
  refine ⟨fun hlt hpos ↦ ?_, fun heq hpos ↦ ?_, fun hgt hpos ↦ ?_⟩
  · have hy1 : 1 ≤ y := by
      by_contra h
      rw [intermedConfig_of_neg_right n _ (by omega)] at hpos
      omega
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x)
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ y)
    exact (prop_6_1_nat_aux n (a + b)).1 a b rfl (by omega) hpos
  · have hy1 : 1 ≤ y := by
      by_contra h
      rw [intermedConfig_of_neg_right n _ (by omega)] at hpos
      omega
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x)
    rw [heq] at hpos ⊢
    exact (prop_6_1_nat_aux n (a + a)).2 a rfl (Or.inr hpos)
  · have hx1 : 1 ≤ x := by
      by_contra h
      rw [intermedConfig_of_neg_left n (by omega)] at hpos
      omega
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x)
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ y)
    rw [proposition_4_3_symmetry n ((a : ℤ) - 1) ((b : ℤ) + 1)] at hpos ⊢
    rw [proposition_4_3_symmetry n a b]
    exact (prop_6_1_nat_aux n (b + a)).1 b a rfl (by omega) hpos

end IncreaseUntilMiddle

section RowLengthsAndParity

/-- Number of nonzero entries in row `i` of `intermedConfig n` (`Section 6.2`, L469). -/
def rowLength (n i : ℕ) : ℕ :=
  (nonzeroRowEntries n i).length

theorem rowLength_def (n i : ℕ) : rowLength n i = (nonzeroRowEntries n i).length :=
  rfl

/-- Total number of nonzero rows in `intermedConfig n` (`Section 6.3`, L548-550; OEIS A390129). -/
noncomputable def nonzeroRowCount (n : ℕ) : ℕ :=
  firstZeroRow n

theorem nonzeroRowCount_def (n : ℕ) : nonzeroRowCount n = firstZeroRow n :=
  rfl

/-- Length of the longest row in `intermedConfig n` (`Section 6.2`, L503-504; OEIS A390355). -/
noncomputable def maxRowLength (n : ℕ) : ℕ :=
  ((List.range (firstZeroRow n)).map (rowLength n)).foldr max 0

theorem maxRowLength_def (n : ℕ) :
    maxRowLength n = ((List.range (firstZeroRow n)).map (rowLength n)).foldr max 0 :=
  rfl

theorem intermedRowList_eq_map_range (n i : ℕ) :
    intermedRowList n i =
      (List.range (i + 1)).map fun y : ℕ ↦ intermedConfig n ((i : ℤ) - y) y := by
  refine List.ext_getElem ?_ fun y hy1 hy2 ↦ ?_
  · simp
  · rw [List.getElem_map, List.getElem_range]
    rw [intermedConfig_eq_intermedRowList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy1]
    rfl

private lemma left_half_mono_pos {n i y₁ y₂ : ℕ} (hy₁₂ : y₁ ≤ y₂) (hy₂ : 2 * y₂ ≤ i)
    (hpos : 0 < intermedConfig n ((i : ℤ) - y₁) y₁) :
    intermedConfig n ((i : ℤ) - y₁) y₁ ≤ intermedConfig n ((i : ℤ) - y₂) y₂ := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, y₂ = y₁ + d := ⟨y₂ - y₁, by omega⟩
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hd_le : 2 * (y₁ + d) ≤ i := by omega
    have hprev_le := ih (Nat.le_add_right y₁ d) hd_le
    have hprev_pos : 0 < intermedConfig n ((i : ℤ) - (y₁ + d : ℕ)) (y₁ + d : ℕ) := by omega
    let x' : ℤ := (i : ℤ) - (y₁ + (d + 1) : ℕ)
    let y' : ℤ := (y₁ + (d + 1) : ℕ)
    have hx'_succ : x' + 1 = (i : ℤ) - (y₁ + d : ℕ) := by omega
    have hy'_sub : y' - 1 = (y₁ + d : ℕ) := by omega
    have h61 := theorem_6_1_increase_until_middle n x' y'
    have hp_shift : 0 < intermedConfig n (x' + 1) (y' - 1) := by
      rw [hx'_succ, hy'_sub]
      exact hprev_pos
    by_cases hlt : y' < x'
    · have hstep := h61.1 hlt hp_shift
      rw [hx'_succ, hy'_sub] at hstep
      change intermedConfig n ((i : ℤ) - y₁) y₁ ≤ intermedConfig n x' y'
      omega
    · have heq : y' = x' := by omega
      have hstep := h61.2.1 heq hp_shift
      rw [hx'_succ, hy'_sub] at hstep
      change intermedConfig n ((i : ℤ) - y₁) y₁ ≤ intermedConfig n x' y'
      omega

/-- Every entry in row `i` is bounded above by a central entry of row `i`. -/
theorem intermedConfig_le_center (n i y : ℕ) (hy : y ≤ i) :
    intermedConfig n ((i : ℤ) - y) y ≤ intermedConfig n ((i : ℤ) - (i / 2 : ℕ)) (i / 2 : ℕ) := by
  by_cases hpos : 0 < intermedConfig n ((i : ℤ) - y) y
  · by_cases hleft : 2 * y ≤ i
    · exact left_half_mono_pos (by omega : y ≤ i / 2) (by omega) hpos
    · have hsym : intermedConfig n ((i : ℤ) - y) y =
          intermedConfig n ((i : ℤ) - (i - y : ℕ)) (i - y : ℕ) := by
        have hx_eq : ((i : ℤ) - (i - y : ℕ)) = y := by omega
        have hy_eq : ((i - y : ℕ) : ℤ) = (i : ℤ) - y := by omega
        rw [hx_eq, hy_eq]
        exact proposition_4_3_symmetry n _ _
      rw [hsym] at hpos ⊢
      exact left_half_mono_pos (by omega : i - y ≤ i / 2) (by omega) hpos
  · omega

private lemma filter_pos_map_range_interval (f : ℕ → ℕ) {i a b : ℕ} (hab : a ≤ b) (hbi : b ≤ i)
    (hiff : ∀ y ≤ i, (0 < f y ↔ a ≤ y ∧ y ≤ b)) :
    ((List.range (i + 1)).map f).filter (· > 0) =
      (List.range (b - a + 1)).map (fun k ↦ f (a + k)) := by
  have hsplit : i + 1 = a + (b - a + 1) + (i - b) := by omega
  rw [hsplit, List.range_add, List.range_add]
  simp only [List.map_append, List.filter_append, List.map_map]
  have hleft : List.filter (· > 0) (List.map f (List.range a)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    rw [List.mem_map] at hv
    rcases hv with ⟨y, hy_mem, rfl⟩
    rw [List.mem_range] at hy_mem
    have hn : ¬ (0 < f y) := by
      rw [hiff y (by omega)]
      omega
    simpa using hn
  have hmid : List.filter (· > 0)
      (List.map (f ∘ fun x ↦ a + x) (List.range (b - a + 1))) =
      List.map (fun k ↦ f (a + k)) (List.range (b - a + 1)) := by
    have hcomp : (f ∘ fun x ↦ a + x) = fun k ↦ f (a + k) := rfl
    rw [hcomp, List.filter_eq_self]
    intro v hv
    rw [List.mem_map] at hv
    rcases hv with ⟨k, hk_mem, rfl⟩
    rw [List.mem_range] at hk_mem
    have hp : 0 < f (a + k) := (hiff (a + k) (by omega)).mpr ⟨by omega, by omega⟩
    simpa using hp
  have hright : List.filter (· > 0)
      (List.map (f ∘ fun x ↦ a + (b - a + 1) + x) (List.range (i - b))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    rw [List.mem_map] at hv
    rcases hv with ⟨k, hk_mem, rfl⟩
    rw [List.mem_range] at hk_mem
    have hn : ¬ (0 < f (a + (b - a + 1) + k)) := by
      rw [hiff (a + (b - a + 1) + k) (by omega)]
      omega
    simpa using hn
  rw [hleft, hmid, hright]
  simp

/-- Characterization of nonzero rows and their contiguous symmetric support `[y₀, i - y₀]`. -/
theorem exists_leftmost_col_of_row_pos {n i : ℕ}
    (hex : ∃ y, y ≤ i ∧ 0 < intermedConfig n ((i : ℤ) - y) y) :
    ∃ y₀ : ℕ, 2 * y₀ ≤ i ∧
      (∀ y ≤ i, 0 < intermedConfig n ((i : ℤ) - y) y ↔ y₀ ≤ y ∧ y ≤ i - y₀) ∧
      nonzeroRowEntries n i =
        (List.range (i - 2 * y₀ + 1)).map
          (fun k ↦ intermedConfig n ((i : ℤ) - (y₀ + k : ℕ)) (y₀ + k : ℕ)) ∧
      rowLength n i = i - 2 * y₀ + 1 := by
  classical
  set y₀ := Nat.find hex with hy₀_def
  have hy₀_spec := Nat.find_spec hex
  rw [← hy₀_def] at hy₀_spec
  rcases hy₀_spec with ⟨hy₀_le, hy₀_pos⟩
  have hy₀_min : ∀ y < y₀, y ≤ i → intermedConfig n ((i : ℤ) - y) y = 0 := by
    intro y hylt hyle
    have hlt_find : y < Nat.find hex := by
      rw [← hy₀_def]
      exact hylt
    have hnot := Nat.find_min hex hlt_find
    by_contra hne
    exact hnot ⟨hyle, by omega⟩
  have hy₀_half : 2 * y₀ ≤ i := by
    by_contra hgt
    have hlt_sym : i - y₀ < y₀ := by omega
    have hpos_sym : 0 < intermedConfig n ((i : ℤ) - (i - y₀ : ℕ)) (i - y₀ : ℕ) := by
      have hx_eq : ((i : ℤ) - (i - y₀ : ℕ)) = y₀ := by omega
      have hy_eq : ((i - y₀ : ℕ) : ℤ) = (i : ℤ) - y₀ := by omega
      rw [hx_eq, hy_eq, proposition_4_3_symmetry]
      exact hy₀_pos
    have hz := hy₀_min (i - y₀) hlt_sym (by omega)
    omega
  have hiff : ∀ y ≤ i, 0 < intermedConfig n ((i : ℤ) - y) y ↔ y₀ ≤ y ∧ y ≤ i - y₀ := by
    intro y hyle
    constructor
    · intro hpy
      have hge : y₀ ≤ y := by
        by_contra hlt
        have hz := hy₀_min y (by omega) hyle
        omega
      have hle_right : y ≤ i - y₀ := by
        by_contra hgt
        have hlt_sym : i - y < y₀ := by omega
        have hpos_sym : 0 < intermedConfig n ((i : ℤ) - (i - y : ℕ)) (i - y : ℕ) := by
          have hx_eq : ((i : ℤ) - (i - y : ℕ)) = y := by omega
          have hy_eq : ((i - y : ℕ) : ℤ) = (i : ℤ) - y := by omega
          rw [hx_eq, hy_eq, proposition_4_3_symmetry]
          exact hpy
        have hz := hy₀_min (i - y) hlt_sym (by omega)
        omega
      exact ⟨hge, hle_right⟩
    · rintro ⟨hge, hle_right⟩
      by_cases hleft : 2 * y ≤ i
      · have hmono := left_half_mono_pos hge hleft hy₀_pos
        exact lt_of_lt_of_le hy₀_pos hmono
      · have hmono := left_half_mono_pos (by omega : y₀ ≤ i - y) (by omega : 2 * (i - y) ≤ i)
          hy₀_pos
        have hsym : intermedConfig n ((i : ℤ) - (i - y : ℕ)) (i - y : ℕ) =
            intermedConfig n ((i : ℤ) - y) y := by
          have hx_eq : ((i : ℤ) - (i - y : ℕ)) = y := by omega
          have hy_eq : ((i - y : ℕ) : ℤ) = (i : ℤ) - y := by omega
          rw [hx_eq, hy_eq]
          exact proposition_4_3_symmetry n _ _
        rw [hsym] at hmono
        exact lt_of_lt_of_le hy₀_pos hmono
  have hlist : nonzeroRowEntries n i =
      (List.range (i - 2 * y₀ + 1)).map
        (fun k ↦ intermedConfig n ((i : ℤ) - (y₀ + k : ℕ)) (y₀ + k : ℕ)) := by
    rw [nonzeroRowEntries_def, intermedRowList_eq_map_range]
    have hsub : (i - y₀) - y₀ + 1 = i - 2 * y₀ + 1 := by omega
    rw [← hsub]
    exact filter_pos_map_range_interval
      (fun y : ℕ ↦ intermedConfig n ((i : ℤ) - y) y) (by omega) (by omega) hiff
  refine ⟨y₀, hy₀_half, hiff, hlist, ?_⟩
  unfold rowLength
  rw [hlist, List.length_map, List.length_range]

theorem rowLength_pos_iff_lt_firstZeroRow (n i : ℕ) :
    0 < rowLength n i ↔ i < firstZeroRow n := by
  constructor
  · intro hpos
    by_contra hge
    have hzero : nonzeroRowEntries n i = [] := by
      rw [nonzeroRowEntries_def, intermedRowList_eq_map_range, List.filter_eq_nil_iff]
      intro v hv
      rw [List.mem_map] at hv
      rcases hv with ⟨y, hy_mem, rfl⟩
      rw [List.mem_range] at hy_mem
      have hx_eq : ((i : ℤ) - y) = ((i - y : ℕ) : ℤ) := by omega
      rw [hx_eq, intermedConfig_eq_zero_of_ge_firstZeroRow (by omega)]
      simp
    unfold rowLength at hpos
    rw [hzero] at hpos
    simp at hpos
  · intro hlt
    have hsum_pos : 0 < chipsEnteringRow n i := chipsEnteringRow_pos_of_lt_firstZeroRow hlt
    rw [chipsEnteringRow_def] at hsum_pos
    obtain ⟨y, hy_mem, hy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_pos)
    rw [Finset.mem_range] at hy_mem
    have hy_le : y ≤ i := by omega
    have hy_pos : 0 < intermedConfig n ((i : ℤ) - y) y := Nat.pos_of_ne_zero hy_ne
    obtain ⟨y₀, hy₀_half, _, _, hlen⟩ :=
      exists_leftmost_col_of_row_pos ⟨y, hy_le, hy_pos⟩
    omega

theorem rowLength_eq_zero_of_ge_firstZeroRow {n i : ℕ} (hi : firstZeroRow n ≤ i) :
    rowLength n i = 0 := by
  by_contra hne
  have hlt := (rowLength_pos_iff_lt_firstZeroRow n i).mp (by omega)
  omega

/-- Fast linear-time row step equivalent to `nextIntermedRowList`. -/
def nextIntermedRowFast (L : List ℕ) : List ℕ :=
  let H := L.map (· / 2)
  List.zipWith (· + ·) (H ++ [0]) (0 :: H)

theorem nextIntermedRowFast_eq (L : List ℕ) :
    nextIntermedRowFast L = nextIntermedRowList L := by
  unfold nextIntermedRowFast
  rw [nextIntermedRowList_def]
  dsimp
  refine List.ext_getElem ?_ fun y hy1 hy2 ↦ ?_
  · simp
  · rw [List.getElem_zipWith, List.getElem_map, List.getElem_range]
    have hyL : y < L.length + 1 := by simpa using hy2
    have hyL1 : y < (List.map (· / 2) L ++ [0]).length := by
      simp
      omega
    have hyL2 : y < (0 :: List.map (· / 2) L).length := by
      simp
      omega
    have hleft : (List.map (· / 2) L ++ [0])[y]'hyL1 =
        if y < L.length then L.getD y 0 / 2 else 0 := by
      by_cases hylt : y < L.length
      · have hylt' : y < (List.map (· / 2) L).length := by simpa using hylt
        rw [List.getElem_append_left hylt', List.getElem_map]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hylt]
        simp [hylt]
      · have hyeq : y = L.length := by omega
        subst hyeq
        have hle' : (List.map (· / 2) L).length ≤ L.length := by simp
        rw [List.getElem_append_right hle']
        simp
    have hright : (0 :: List.map (· / 2) L)[y]'hyL2 =
        if 1 ≤ y then L.getD (y - 1) 0 / 2 else 0 := by
      cases y with
      | zero =>
        simp
      | succ y' =>
        have hy'lt : y' < L.length := by omega
        simp only [List.getElem_cons_succ, List.getElem_map, Nat.le_add_left, ↓reduceIte,
          Nat.add_sub_cancel]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy'lt]
        rfl
    rw [hleft, hright]

private lemma map_eq_replicate_zero {α : Type*} (xs : List α) (f : α → ℕ)
    (hf : ∀ x ∈ xs, f x = 0) :
    xs.map f = List.replicate xs.length 0 := by
  induction xs with
  | nil =>
    rfl
  | cons x xs ih =>
    have hx : f x = 0 := hf x (by simp)
    have hxs : ∀ z ∈ xs, f z = 0 := fun z hz ↦ hf z (by simp [hz])
    simp [List.replicate_succ, hx, ih hxs]

private lemma cons_zero_replicate (k : ℕ) :
    0 :: List.replicate k 0 = List.replicate k 0 ++ [0] := by
  induction k with
  | zero =>
    rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, ih]

private lemma zipWith_add_append_eq_len {xs₁ xs₂ ys₁ ys₂ : List ℕ}
    (hlen : xs₁.length = ys₁.length) :
    List.zipWith (· + ·) (xs₁ ++ xs₂) (ys₁ ++ ys₂) =
      List.zipWith (· + ·) xs₁ ys₁ ++ List.zipWith (· + ·) xs₂ ys₂ := by
  induction xs₁ generalizing ys₁ with
  | nil =>
    cases ys₁ with
    | nil =>
      simp
    | cons _ _ =>
      simp at hlen
  | cons x xs₁ ih =>
    cases ys₁ with
    | nil =>
      simp at hlen
    | cons y ys₁ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [ih hlen]

private lemma zipWith_add_replicate_zero (k : ℕ) :
    List.zipWith (· + ·) (List.replicate k 0) (List.replicate k 0) = List.replicate k 0 := by
  induction k with
  | zero =>
    rfl
  | succ k _ =>
    simp [List.replicate_succ]

/-- Fast trimmed step computing `nonzeroRowEntries n (i + 1)` directly from
`nonzeroRowEntries n i` (operating only on the active support of length `≤ maxRowLength n`). -/
def nextNonzeroRow (L : List ℕ) : List ℕ :=
  let H := L.map (· / 2)
  (List.zipWith (· + ·) (H ++ [0]) (0 :: H)).filter (· > 0)

theorem nextNonzeroRow_def (L : List ℕ) :
    nextNonzeroRow L =
      let H := L.map (· / 2)
      (List.zipWith (· + ·) (H ++ [0]) (0 :: H)).filter (· > 0) :=
  rfl

theorem nonzeroRowEntries_zero (n : ℕ) :
    nonzeroRowEntries n 0 = [2 ^ n] := by
  rw [nonzeroRowEntries_def, intermedRowList_zero]
  have hp : 0 < 2 ^ n := by positivity
  simp [hp]

theorem nonzeroRowEntries_succ (n i : ℕ) :
    nonzeroRowEntries n (i + 1) = nextNonzeroRow (nonzeroRowEntries n i) := by
  by_cases hlt : i < firstZeroRow n
  · have hsum_pos : 0 < chipsEnteringRow n i := chipsEnteringRow_pos_of_lt_firstZeroRow hlt
    rw [chipsEnteringRow_def] at hsum_pos
    obtain ⟨ya, hya_mem, hya_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_pos)
    rw [Finset.mem_range] at hya_mem
    have hya_le : ya ≤ i := by omega
    have hya_pos : 0 < intermedConfig n ((i : ℤ) - ya) ya := Nat.pos_of_ne_zero hya_ne
    obtain ⟨y₀, hy₀_half, hiff, hlist, _⟩ :=
      exists_leftmost_col_of_row_pos ⟨ya, hya_le, hya_pos⟩
    have hdecomp : intermedRowList n i =
        List.replicate y₀ 0 ++ nonzeroRowEntries n i ++ List.replicate y₀ 0 := by
      rw [intermedRowList_eq_map_range, hlist]
      have hsplit : i + 1 = y₀ + (i - 2 * y₀ + 1) + y₀ := by omega
      rw [hsplit, List.range_add, List.range_add]
      simp only [List.map_append, List.map_map]
      have hleft : List.map (fun y : ℕ ↦ intermedConfig n ((i : ℤ) - y) y) (List.range y₀) =
          List.replicate y₀ 0 := by
        have hm := map_eq_replicate_zero (List.range y₀)
          (fun y : ℕ ↦ intermedConfig n ((i : ℤ) - y) y) fun y hy ↦ by
            rw [List.mem_range] at hy
            by_contra hne
            have hp : 0 < intermedConfig n ((i : ℤ) - y) y := Nat.pos_of_ne_zero hne
            have hmem := (hiff y (by omega)).mp hp
            omega
        simpa using hm
      have hright : List.map
          ((fun y : ℕ ↦ intermedConfig n ((i : ℤ) - y) y) ∘
            fun x ↦ y₀ + (i - 2 * y₀ + 1) + x) (List.range y₀) =
          List.replicate y₀ 0 := by
        have hm := map_eq_replicate_zero (List.range y₀)
          ((fun y : ℕ ↦ intermedConfig n ((i : ℤ) - y) y) ∘
            fun x ↦ y₀ + (i - 2 * y₀ + 1) + x) fun x hx ↦ by
            rw [List.mem_range] at hx
            dsimp [Function.comp]
            by_contra hne
            have hp : 0 < intermedConfig n ((i : ℤ) - (y₀ + (i - 2 * y₀ + 1) + x : ℕ))
              (y₀ + (i - 2 * y₀ + 1) + x : ℕ) := Nat.pos_of_ne_zero hne
            have hmem := (hiff (y₀ + (i - 2 * y₀ + 1) + x) (by omega)).mp hp
            omega
        simpa using hm
      rw [hleft, hright]
      rfl
    have hlhs : nonzeroRowEntries n (i + 1) =
        List.filter (· > 0) (nextIntermedRowFast (intermedRowList n i)) := by
      rw [nonzeroRowEntries_def, intermedRowList_succ, ← nextIntermedRowFast_eq]
    rw [hlhs, hdecomp]
    unfold nextIntermedRowFast nextNonzeroRow
    dsimp
    have hmap_rep : List.map (· / 2) (List.replicate y₀ 0) = List.replicate y₀ 0 := by
      have hm := map_eq_replicate_zero (List.replicate y₀ 0) (· / 2) fun x hx ↦ by
        rw [List.mem_replicate] at hx
        simp [hx.2]
      rw [hm]
      simp
    simp only [List.map_append, hmap_rep]
    set H := List.map (· / 2) (nonzeroRowEntries n i)
    have hlhs1 : (List.replicate y₀ 0 ++ H ++ List.replicate y₀ 0) ++ [0] =
        List.replicate y₀ 0 ++ ((H ++ [0]) ++ List.replicate y₀ 0) := by
      simp only [List.append_assoc, List.singleton_append, cons_zero_replicate]
    have hlhs2 : 0 :: (List.replicate y₀ 0 ++ H ++ List.replicate y₀ 0) =
        List.replicate y₀ 0 ++ ((0 :: H) ++ List.replicate y₀ 0) := by
      rw [List.append_assoc, ← List.cons_append, cons_zero_replicate]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hlhs1, hlhs2]
    have hz1 := zipWith_add_append_eq_len (xs₁ := List.replicate y₀ 0)
      (ys₁ := List.replicate y₀ 0) (xs₂ := (H ++ [0]) ++ List.replicate y₀ 0)
      (ys₂ := (0 :: H) ++ List.replicate y₀ 0) rfl
    have hz2 := zipWith_add_append_eq_len (xs₁ := H ++ [0]) (ys₁ := 0 :: H)
      (xs₂ := List.replicate y₀ 0) (ys₂ := List.replicate y₀ 0) (by simp)
    rw [hz1, hz2, zipWith_add_replicate_zero]
    have hfilt_rep : List.filter (· > 0) (List.replicate y₀ 0) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [List.mem_replicate] at hx
      simp [hx.2]
    simp [List.filter_append, hfilt_rep]
  · have hge : firstZeroRow n ≤ i := by omega
    have hge1 : firstZeroRow n ≤ i + 1 := by omega
    have hnil_i : nonzeroRowEntries n i = [] :=
      List.eq_nil_of_length_eq_zero (rowLength_eq_zero_of_ge_firstZeroRow hge)
    have hnil_i1 : nonzeroRowEntries n (i + 1) = [] :=
      List.eq_nil_of_length_eq_zero (rowLength_eq_zero_of_ge_firstZeroRow hge1)
    rw [hnil_i, hnil_i1]
    rfl

/-- Iterated `k`-step trimmed nonzero row evaluator. -/
def nonzeroRowStepN : ℕ → List ℕ → List ℕ
  | 0, L => L
  | k + 1, L => nonzeroRowStepN k (nextNonzeroRow L)

theorem nonzeroRowStepN_eq (n s k : ℕ) :
    nonzeroRowStepN k (nonzeroRowEntries n s) = nonzeroRowEntries n (s + k) := by
  induction k generalizing s with
  | zero =>
    simp [nonzeroRowStepN]
  | succ k ih =>
    rw [nonzeroRowStepN, ← nonzeroRowEntries_succ, ih (s + 1)]
    congr 1
    omega

theorem nonzeroRowEntries_eq_stepN (n k : ℕ) :
    nonzeroRowEntries n k = nonzeroRowStepN k [2 ^ n] := by
  have h := (nonzeroRowStepN_eq n 0 k).symm
  simpa [nonzeroRowEntries_zero] using h

/-- Computable list of `k` consecutive row lengths starting from `curr = nonzeroRowEntries n s`. -/
def nonzeroRowLengthsFrom : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | k + 1, L => L.length :: nonzeroRowLengthsFrom k (nextNonzeroRow L)

theorem nonzeroRowLengthsFrom_eq (n s k : ℕ) :
    nonzeroRowLengthsFrom k (nonzeroRowEntries n s) =
      (List.range k).map (fun j ↦ rowLength n (s + j)) := by
  induction k generalizing s with
  | zero =>
    rfl
  | succ k ih =>
    rw [nonzeroRowLengthsFrom, ← nonzeroRowEntries_succ, ih (s + 1)]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, rowLength, List.cons.injEq, true_and]
    refine List.map_congr_left fun j _ ↦ ?_
    dsimp [rowLength]
    congr 2
    omega

theorem firstZeroRow_le_of_nonzeroRowEntries_nil {n k : ℕ} (hk : nonzeroRowEntries n k = []) :
    firstZeroRow n ≤ k := by
  by_contra hlt
  have hpos := (rowLength_pos_iff_lt_firstZeroRow n k).mpr (Nat.lt_of_not_ge hlt)
  unfold rowLength at hpos
  rw [hk] at hpos
  simp at hpos

private lemma foldr_max_zeros : ∀ ys : List ℕ, (∀ y ∈ ys, y = 0) → ys.foldr max 0 = 0
  | [], _ => rfl
  | y :: ys, h => by
    have hy : y = 0 := h y (by simp)
    have hys : ∀ z ∈ ys, z = 0 := fun z hz ↦ h z (by simp [hz])
    simp [hy, foldr_max_zeros ys hys]

theorem maxRowLength_eq_foldr_of_le {n k : ℕ} (hle : firstZeroRow n ≤ k) :
    maxRowLength n = ((List.range k).map (rowLength n)).foldr max 0 := by
  unfold maxRowLength
  have hsplit : k = firstZeroRow n + (k - firstZeroRow n) := by omega
  rw [hsplit, List.range_add, List.map_append, List.foldr_append]
  have htail : List.foldr max 0
      (List.map (rowLength n)
        (List.map (fun x ↦ firstZeroRow n + x) (List.range (k - firstZeroRow n)))) = 0 := by
    apply foldr_max_zeros
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨i, hi_mem, rfl⟩
    rw [List.mem_map] at hi_mem
    rcases hi_mem with ⟨d, _, rfl⟩
    exact rowLength_eq_zero_of_ge_firstZeroRow (by omega)
  rw [htail]

/-- Concrete verification of `Example 6` (L471-475): for $n = 9$, `nonzeroRowCount 9 = 92`
(`10 + 13 + 57 + 12 = 92`), with `10` rows `[1..10]` in the top triangle, `13` rows
`[9, 10, 11, 10, 11, 10, 11, 12, 11, 12, 11, 12, 11]` at the top of the middle part, `57` rows
alternating `[12, 13, ...]` in the rectangle, and `12` rows `[13, 12, ..., 2]` in the bottom
triangle. -/
theorem example_6_row_lengths_nine :
    let top := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
    let midTop := [9, 10, 11, 10, 11, 10, 11, 12, 11, 12, 11, 12, 11]
    let rect := (List.range 57).map (fun k ↦ if k % 2 = 0 then 12 else 13)
    let bot := [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2]
    nonzeroRowCount 9 = 92 ∧
      top.length = 10 ∧
      midTop.length = 13 ∧
      rect.length = 57 ∧
      bot.length = 12 ∧
      (List.range 92).map (rowLength 9) = top ++ midTop ++ rect ++ bot := by
  intro top midTop rect bot
  have hr25 : nonzeroRowEntries 9 25 =
      [2, 9, 23, 42, 61, 74, 74, 61, 42, 23, 9, 2] :=
    (nonzeroRowEntries_eq_stepN 9 25).trans (by decide)
  have hr50 : nonzeroRowEntries 9 50 =
      [1, 5, 12, 20, 29, 38, 42, 38, 29, 20, 12, 5, 1] := by
    have h := (nonzeroRowStepN_eq 9 25 25).symm
    rw [hr25] at h
    exact h.trans (by decide)
  have hr75 : nonzeroRowEntries 9 75 =
      [2, 6, 10, 13, 15, 17, 17, 15, 13, 10, 6, 2] := by
    have h := (nonzeroRowStepN_eq 9 50 25).symm
    rw [hr50] at h
    exact h.trans (by decide)
  have hr92 : nonzeroRowEntries 9 92 = [] := by
    have h := (nonzeroRowStepN_eq 9 75 17).symm
    rw [hr75] at h
    exact h.trans (by decide)
  have hle92 : firstZeroRow 9 ≤ 92 := firstZeroRow_le_of_nonzeroRowEntries_nil hr92
  have hp1 : (List.range 25).map (rowLength 9) =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 9, 10, 11, 10, 11, 10, 11, 12, 11, 12, 11, 12, 11, 12,
        13] := by
    have h := (nonzeroRowLengthsFrom_eq 9 0 25).symm
    have hm : (List.range 25).map (rowLength 9) = nonzeroRowLengthsFrom 25 [2 ^ 9] := by
      simpa [nonzeroRowEntries_zero] using h
    exact hm.trans (by decide)
  have hp2 : (List.range 25).map (fun j ↦ rowLength 9 (25 + j)) =
      (List.range 25).map (fun k ↦ if k % 2 = 0 then 12 else 13) := by
    have h := (nonzeroRowLengthsFrom_eq 9 25 25).symm
    rw [hr25] at h
    exact h.trans (by decide)
  have hp3 : (List.range 25).map (fun j ↦ rowLength 9 (50 + j)) =
      (List.range 25).map (fun k ↦ if k % 2 = 0 then 13 else 12) := by
    have h := (nonzeroRowLengthsFrom_eq 9 50 25).symm
    rw [hr50] at h
    exact h.trans (by decide)
  have hp4 : (List.range 17).map (fun j ↦ rowLength 9 (75 + j)) =
      [12, 13, 12, 13, 12, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2] := by
    have h := (nonzeroRowLengthsFrom_eq 9 75 17).symm
    rw [hr75] at h
    exact h.trans (by decide)
  have hlen_eq : (List.range 92).map (rowLength 9) = top ++ midTop ++ rect ++ bot := by
    have h92 : (92 : ℕ) = 25 + 25 + 25 + 17 := rfl
    rw [h92, List.range_add, List.range_add, List.range_add]
    simp only [List.map_append, List.map_map]
    have hc2 : (rowLength 9 ∘ fun x ↦ 25 + x) = fun j ↦ rowLength 9 (25 + j) := rfl
    have hc3 : (rowLength 9 ∘ fun x ↦ 25 + 25 + x) = fun j ↦ rowLength 9 (50 + j) := rfl
    have hc4 : (rowLength 9 ∘ fun x ↦ 25 + 25 + 25 + x) = fun j ↦ rowLength 9 (75 + j) := rfl
    rw [hc2, hc3, hc4, hp1, hp2, hp3, hp4]
    have hrect_split : rect =
        [12, 13] ++ (List.range 25).map (fun k ↦ if k % 2 = 0 then 12 else 13) ++
          (List.range 25).map (fun k ↦ if k % 2 = 0 then 13 else 12) ++ [12, 13, 12, 13, 12] := by
      dsimp [rect]
      have h57 : (57 : ℕ) = 2 + 25 + 25 + 5 := rfl
      rw [h57, List.range_add, List.range_add, List.range_add]
      simp only [List.map_append, List.map_map]
      have hr1 : List.map (fun k ↦ if k % 2 = 0 then 12 else 13) (List.range 2) = [12, 13] := by
        decide
      have hr2 : List.map ((fun k ↦ if k % 2 = 0 then 12 else 13) ∘ fun x ↦ 2 + x)
          (List.range 25) =
          List.map (fun k ↦ if k % 2 = 0 then 12 else 13) (List.range 25) := by
        decide
      have hr3 : List.map ((fun k ↦ if k % 2 = 0 then 12 else 13) ∘ fun x ↦ 2 + 25 + x)
          (List.range 25) =
          List.map (fun k ↦ if k % 2 = 0 then 13 else 12) (List.range 25) := by
        decide
      have hr4 : List.map ((fun k ↦ if k % 2 = 0 then 12 else 13) ∘ fun x ↦ 2 + 25 + 25 + x)
          (List.range 5) = [12, 13, 12, 13, 12] := by
        decide
      rw [hr1, hr2, hr3, hr4]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hrect_split]
    have htop_eq : top ++ midTop ++ [12, 13] =
        [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 9, 10, 11, 10, 11, 10, 11, 12, 11, 12, 11, 12, 11, 12,
          13] := rfl
    have hbot_eq : [12, 13, 12, 13, 12] ++ bot =
        [12, 13, 12, 13, 12, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2] := rfl
    simp only [List.append_assoc] at htop_eq ⊢
    rw [← htop_eq, ← hbot_eq]
    simp only [List.append_assoc]
  have hr91 : nonzeroRowEntries 9 91 = [1, 1] := by
    have h := (nonzeroRowStepN_eq 9 75 16).symm
    rw [hr75] at h
    exact h.trans (by decide)
  have hlt91 : 91 < firstZeroRow 9 := by
    apply (rowLength_pos_iff_lt_firstZeroRow 9 91).mp
    unfold rowLength
    rw [hr91]
    decide
  have hfzr : nonzeroRowCount 9 = 92 := by
    rw [nonzeroRowCount_def]
    omega
  refine ⟨hfzr, rfl, rfl, by simp [rect], rfl, hlen_eq⟩

/-- Stepwise row-length difference (`Theorem 6.2`, L479-481): for any two consecutive nonzero
rows `i` and `i + 1` of $F(x, y)$, their numbers of nonzero elements differ by `+1` or `-1`. -/
theorem theorem_6_2_row_length_step {n i : ℕ}
    (hi : 0 < rowLength n i) (hi1 : 0 < rowLength n (i + 1)) :
    rowLength n (i + 1) = rowLength n i + 1 ∨ rowLength n i = rowLength n (i + 1) + 1 := by
  have hlt_i : i < firstZeroRow n := (rowLength_pos_iff_lt_firstZeroRow n i).mp hi
  have hlt_i1 : i + 1 < firstZeroRow n := (rowLength_pos_iff_lt_firstZeroRow n (i + 1)).mp hi1
  have hsum_i : 0 < chipsEnteringRow n i := chipsEnteringRow_pos_of_lt_firstZeroRow hlt_i
  rw [chipsEnteringRow_def] at hsum_i
  obtain ⟨ya, hya_mem, hya_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_i)
  rw [Finset.mem_range] at hya_mem
  have hya_le : ya ≤ i := by omega
  have hya_pos : 0 < intermedConfig n ((i : ℤ) - ya) ya := Nat.pos_of_ne_zero hya_ne
  obtain ⟨y₀, hy₀_half, hiff₀, _, hlen₀⟩ :=
    exists_leftmost_col_of_row_pos ⟨ya, hya_le, hya_pos⟩
  have hsum_i1 : 0 < chipsEnteringRow n (i + 1) := chipsEnteringRow_pos_of_lt_firstZeroRow hlt_i1
  rw [chipsEnteringRow_def] at hsum_i1
  obtain ⟨yb, hyb_mem, hyb_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_i1)
  rw [Finset.mem_range] at hyb_mem
  have hyb_le : yb ≤ i + 1 := by omega
  have hyb_pos : 0 < intermedConfig n (((i + 1 : ℕ) : ℤ) - yb) yb := Nat.pos_of_ne_zero hyb_ne
  obtain ⟨y₁, hy₁_half, hiff₁, _, hlen₁⟩ :=
    exists_leftmost_col_of_row_pos ⟨yb, hyb_le, hyb_pos⟩
  have hy₀_pos : 0 < intermedConfig n ((i : ℤ) - y₀) y₀ :=
    (hiff₀ y₀ (by omega)).mpr ⟨le_rfl, by omega⟩
  have hy₁_pos : 0 < intermedConfig n (((i + 1 : ℕ) : ℤ) - y₁) y₁ :=
    (hiff₁ y₁ (by omega)).mpr ⟨le_rfl, by omega⟩
  have hzero_lt_y₀ : ∀ y < y₀, intermedConfig n (((i + 1 : ℕ) : ℤ) - y) y = 0 := by
    intro y hylt
    have hrec := intermedConfig_recurrence n (x := ((i + 1 : ℕ) : ℤ) - y) (y := y) (by omega)
    have harg1 : (((i + 1 : ℕ) : ℤ) - y - 1) = (i : ℤ) - y := by omega
    have hz1 : intermedConfig n ((i : ℤ) - y) y = 0 := by
      by_contra hne
      have hp : 0 < intermedConfig n ((i : ℤ) - y) y := Nat.pos_of_ne_zero hne
      have hmem := (hiff₀ y (by omega)).mp hp
      omega
    have hz2 : intermedConfig n (((i + 1 : ℕ) : ℤ) - y) ((y : ℤ) - 1) = 0 := by
      by_cases hy0 : y = 0
      · subst hy0
        exact intermedConfig_of_neg_right n _ (by omega)
      · have hy_sub : ((y : ℤ) - 1) = ((y - 1 : ℕ) : ℤ) := by omega
        have hx_sub : (((i + 1 : ℕ) : ℤ) - y) = (i : ℤ) - (y - 1 : ℕ) := by omega
        rw [hy_sub, hx_sub]
        by_contra hne
        have hp : 0 < intermedConfig n ((i : ℤ) - (y - 1 : ℕ)) (y - 1 : ℕ) :=
          Nat.pos_of_ne_zero hne
        have hmem := (hiff₀ (y - 1) (by omega)).mp hp
        omega
    rw [harg1, hz1, hz2] at hrec
    omega
  have hy₀_le_y₁ : y₀ ≤ y₁ := by
    by_contra hlt
    have hz := hzero_lt_y₀ y₁ (by omega)
    omega
  by_cases hge2 : 2 ≤ intermedConfig n ((i : ℤ) - y₀) y₀
  · have hpos_next_y₀ : 0 < intermedConfig n (((i + 1 : ℕ) : ℤ) - y₀) y₀ := by
      have hrec := intermedConfig_recurrence n (x := ((i + 1 : ℕ) : ℤ) - y₀) (y := y₀) (by omega)
      have harg1 : (((i + 1 : ℕ) : ℤ) - y₀ - 1) = (i : ℤ) - y₀ := by omega
      rw [harg1] at hrec
      omega
    have hy₁_le_y₀ : y₁ ≤ y₀ := ((hiff₁ y₀ (by omega)).mp hpos_next_y₀).1
    have hy_eq : y₁ = y₀ := by omega
    left
    omega
  · have heq1 : intermedConfig n ((i : ℤ) - y₀) y₀ = 1 := by omega
    have hz_at_y₀ : intermedConfig n (((i + 1 : ℕ) : ℤ) - y₀) y₀ = 0 := by
      have hrec := intermedConfig_recurrence n (x := ((i + 1 : ℕ) : ℤ) - y₀) (y := y₀) (by omega)
      have harg1 : (((i + 1 : ℕ) : ℤ) - y₀ - 1) = (i : ℤ) - y₀ := by omega
      have hz2 : intermedConfig n (((i + 1 : ℕ) : ℤ) - y₀) ((y₀ : ℤ) - 1) = 0 := by
        by_cases hy0 : y₀ = 0
        · subst hy0
          exact intermedConfig_of_neg_right n _ (by omega)
        · have hy_sub : ((y₀ : ℤ) - 1) = ((y₀ - 1 : ℕ) : ℤ) := by omega
          have hx_sub : (((i + 1 : ℕ) : ℤ) - y₀) = (i : ℤ) - (y₀ - 1 : ℕ) := by omega
          rw [hy_sub, hx_sub]
          by_contra hne
          have hp : 0 < intermedConfig n ((i : ℤ) - (y₀ - 1 : ℕ)) (y₀ - 1 : ℕ) :=
            Nat.pos_of_ne_zero hne
          have hmem := (hiff₀ (y₀ - 1) (by omega)).mp hp
          omega
      rw [harg1, heq1, hz2] at hrec
      omega
    have hy₁_ne_y₀ : y₁ ≠ y₀ := by
      rintro rfl
      omega
    have hy₀_succ_le : y₀ + 1 ≤ y₁ := by omega
    by_cases hmid_case : 2 * y₀ + 1 = i
    · have hy₁_eq : y₁ = y₀ + 1 := by omega
      right
      omega
    · have hy₀_strict : 2 * y₀ + 2 ≤ i := by omega
      have hnext_ge2 : 2 ≤ intermedConfig n ((i : ℤ) - (y₀ + 1 : ℕ)) (y₀ + 1 : ℕ) := by
        let x' : ℤ := (i : ℤ) - (y₀ + 1 : ℕ)
        let y' : ℤ := (y₀ + 1 : ℕ)
        have h61 := theorem_6_1_increase_until_middle n x' y'
        have hx'_succ : x' + 1 = (i : ℤ) - y₀ := by omega
        have hy'_sub : y' - 1 = y₀ := by omega
        have hp_shift : 0 < intermedConfig n (x' + 1) (y' - 1) := by
          rw [hx'_succ, hy'_sub]
          omega
        by_cases hlt : y' < x'
        · have hstep := h61.1 hlt hp_shift
          rw [hx'_succ, hy'_sub, heq1] at hstep
          exact le_trans (by omega : 2 ≤ 1 + 2) hstep
        · have heq_xy : y' = x' := by omega
          have hstep := h61.2.1 heq_xy hp_shift
          rw [hx'_succ, hy'_sub, heq1] at hstep
          exact hstep
      have hpos_next_succ :
          0 < intermedConfig n (((i + 1 : ℕ) : ℤ) - (y₀ + 1 : ℕ)) (y₀ + 1 : ℕ) := by
        have hrec := intermedConfig_recurrence n
          (x := ((i + 1 : ℕ) : ℤ) - (y₀ + 1 : ℕ)) (y := (y₀ + 1 : ℕ)) (by omega)
        have harg1 : (((i + 1 : ℕ) : ℤ) - (y₀ + 1 : ℕ) - 1) = (i : ℤ) - (y₀ + 1 : ℕ) := by omega
        rw [harg1] at hrec
        omega
      have hy₁_le_succ : y₁ ≤ y₀ + 1 :=
        ((hiff₁ (y₀ + 1) (by omega)).mp hpos_next_succ).1
      have hy₁_eq : y₁ = y₀ + 1 := by omega
      right
      omega

/-- Period-2 row-length preservation when starting with `1, a` for `4 ≤ a ≤ 7` (`Proposition 6.3`,
, L494-497): if row `i` starts with `1` and `a` (`4 ≤ a ≤ 7`), then row
`i + 2` has the same length as row `i` and also starts with `1`. -/
theorem proposition_6_3_row_starts_one_a {n i a : ℕ}
    (h0 : (nonzeroRowEntries n i)[0]? = some 1)
    (h1 : (nonzeroRowEntries n i)[1]? = some a)
    (ha_lo : 4 ≤ a) (ha_hi : a ≤ 7) :
    rowLength n (i + 2) = rowLength n i ∧ (nonzeroRowEntries n (i + 2))[0]? = some 1 := by
  have hpos_len : 0 < rowLength n i := by
    unfold rowLength
    by_contra h0len
    have hnil : nonzeroRowEntries n i = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at h0
    simp at h0
  have hlt_i : i < firstZeroRow n := (rowLength_pos_iff_lt_firstZeroRow n i).mp hpos_len
  have hsum_i : 0 < chipsEnteringRow n i := chipsEnteringRow_pos_of_lt_firstZeroRow hlt_i
  rw [chipsEnteringRow_def] at hsum_i
  obtain ⟨ya, hya_mem, hya_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_i)
  rw [Finset.mem_range] at hya_mem
  have hya_le : ya ≤ i := by omega
  have hya_pos : 0 < intermedConfig n ((i : ℤ) - ya) ya := Nat.pos_of_ne_zero hya_ne
  obtain ⟨y₀, hy₀_half, hiff₀, hlist₀, hlen₀⟩ :=
    exists_leftmost_col_of_row_pos ⟨ya, hya_le, hya_pos⟩
  rw [hlist₀] at h0 h1
  have hlen_ge2 : 2 ≤ i - 2 * y₀ + 1 := by
    by_contra hlt2
    have heq1 : i - 2 * y₀ + 1 = 1 := by omega
    rw [heq1] at h1
    simp at h1
  rw [List.getElem?_map, List.getElem?_range (by omega : 0 < i - 2 * y₀ + 1)] at h0
  simp only [Nat.add_zero, Option.map_some, Option.some.injEq] at h0
  rw [List.getElem?_map, List.getElem?_range (by omega : 1 < i - 2 * y₀ + 1)] at h1
  simp only [Option.map_some, Option.some.injEq] at h1
  have hlen_ge3 : 3 ≤ i - 2 * y₀ + 1 := by
    by_contra hlt3
    have heq2 : i = 2 * y₀ + 1 := by omega
    have hsym : intermedConfig n ((i : ℤ) - (y₀ + 1 : ℕ)) (y₀ + 1 : ℕ) =
        intermedConfig n ((i : ℤ) - y₀) y₀ := by
      have hx1 : ((i : ℤ) - (y₀ + 1 : ℕ)) = y₀ := by omega
      have hy1 : ((y₀ + 1 : ℕ) : ℤ) = (i : ℤ) - y₀ := by omega
      rw [hx1, hy1]
      exact proposition_4_3_symmetry n _ _
    omega
  have hzero_i1 : ∀ y ≤ y₀, intermedConfig n (((i + 1 : ℕ) : ℤ) - y) y = 0 := by
    intro y hyle
    have hrec := intermedConfig_recurrence n (x := ((i + 1 : ℕ) : ℤ) - y) (y := y) (by omega)
    have harg1 : (((i + 1 : ℕ) : ℤ) - y - 1) = (i : ℤ) - y := by omega
    have hle1 : intermedConfig n ((i : ℤ) - y) y ≤ 1 := by
      by_cases hyeq : y = y₀
      · subst hyeq
        omega
      · by_contra hgt1
        have hp : 0 < intermedConfig n ((i : ℤ) - y) y := by omega
        have hmem := (hiff₀ y (by omega)).mp hp
        omega
    have hz2 : intermedConfig n (((i + 1 : ℕ) : ℤ) - y) ((y : ℤ) - 1) = 0 := by
      by_cases hy0 : y = 0
      · subst hy0
        exact intermedConfig_of_neg_right n _ (by omega)
      · have hy_sub : ((y : ℤ) - 1) = ((y - 1 : ℕ) : ℤ) := by omega
        have hx_sub : (((i + 1 : ℕ) : ℤ) - y) = (i : ℤ) - (y - 1 : ℕ) := by omega
        rw [hy_sub, hx_sub]
        by_contra hne
        have hp : 0 < intermedConfig n ((i : ℤ) - (y - 1 : ℕ)) (y - 1 : ℕ) :=
          Nat.pos_of_ne_zero hne
        have hmem := (hiff₀ (y - 1) (by omega)).mp hp
        omega
    rw [harg1, hz2] at hrec
    omega
  have hval_i1 : intermedConfig n (((i + 1 : ℕ) : ℤ) - (y₀ + 1 : ℕ)) (y₀ + 1 : ℕ) = a / 2 := by
    have hrec := intermedConfig_recurrence n
      (x := ((i + 1 : ℕ) : ℤ) - (y₀ + 1 : ℕ)) (y := (y₀ + 1 : ℕ)) (by omega)
    have harg1 : (((i + 1 : ℕ) : ℤ) - (y₀ + 1 : ℕ) - 1) = (i : ℤ) - (y₀ + 1 : ℕ) := by omega
    have hterm2 : intermedConfig n (((i + 1 : ℕ) : ℤ) - (y₀ + 1 : ℕ))
        (((y₀ + 1 : ℕ) : ℤ) - 1) = 1 := by
      have hx2 : (((i + 1 : ℕ) : ℤ) - (y₀ + 1 : ℕ)) = (i : ℤ) - y₀ := by omega
      have hy2 : (((y₀ + 1 : ℕ) : ℤ) - 1) = y₀ := by omega
      rw [hx2, hy2, h0]
    rw [harg1, h1, hterm2] at hrec
    omega
  have hzero_i2 : ∀ y < y₀ + 1, intermedConfig n (((i + 2 : ℕ) : ℤ) - y) y = 0 := by
    intro y hylt
    have hrec := intermedConfig_recurrence n (x := ((i + 2 : ℕ) : ℤ) - y) (y := y) (by omega)
    have harg1 : (((i + 2 : ℕ) : ℤ) - y - 1) = ((i + 1 : ℕ) : ℤ) - y := by omega
    have hz1 : intermedConfig n (((i + 1 : ℕ) : ℤ) - y) y = 0 := hzero_i1 y (by omega)
    have hz2 : intermedConfig n (((i + 2 : ℕ) : ℤ) - y) ((y : ℤ) - 1) = 0 := by
      by_cases hy0 : y = 0
      · subst hy0
        exact intermedConfig_of_neg_right n _ (by omega)
      · have hy_sub : ((y : ℤ) - 1) = ((y - 1 : ℕ) : ℤ) := by omega
        have hx_sub : (((i + 2 : ℕ) : ℤ) - y) = ((i + 1 : ℕ) : ℤ) - (y - 1 : ℕ) := by omega
        rw [hy_sub, hx_sub]
        exact hzero_i1 (y - 1) (by omega)
    rw [harg1, hz1, hz2] at hrec
    omega
  have hval_i2 : intermedConfig n (((i + 2 : ℕ) : ℤ) - (y₀ + 1 : ℕ)) (y₀ + 1 : ℕ) = 1 := by
    have hrec := intermedConfig_recurrence n
      (x := ((i + 2 : ℕ) : ℤ) - (y₀ + 1 : ℕ)) (y := (y₀ + 1 : ℕ)) (by omega)
    have harg1 : (((i + 2 : ℕ) : ℤ) - (y₀ + 1 : ℕ) - 1) =
        ((i + 1 : ℕ) : ℤ) - (y₀ + 1 : ℕ) := by omega
    have hterm2 : intermedConfig n (((i + 2 : ℕ) : ℤ) - (y₀ + 1 : ℕ))
        (((y₀ + 1 : ℕ) : ℤ) - 1) = 0 := by
      have hx2 : (((i + 2 : ℕ) : ℤ) - (y₀ + 1 : ℕ)) = ((i + 1 : ℕ) : ℤ) - y₀ := by omega
      have hy2 : (((y₀ + 1 : ℕ) : ℤ) - 1) = y₀ := by omega
      rw [hx2, hy2, hzero_i1 y₀ le_rfl]
    rw [harg1, hval_i1, hterm2] at hrec
    interval_cases a
    · omega
    · omega
    · omega
    · omega
  have hy₀1_le : y₀ + 1 ≤ i + 2 := by omega
  have hy₀1_pos : 0 < intermedConfig n (((i + 2 : ℕ) : ℤ) - (y₀ + 1 : ℕ)) (y₀ + 1 : ℕ) := by
    omega
  obtain ⟨y₂, hy₂_half, hiff₂, hlist₂, hlen₂⟩ :=
    exists_leftmost_col_of_row_pos (n := n) (i := i + 2) ⟨y₀ + 1, hy₀1_le, hy₀1_pos⟩
  have hy₂_le : y₂ ≤ y₀ + 1 := ((hiff₂ (y₀ + 1) (by omega)).mp hy₀1_pos).1
  have hy₂_ge : y₀ + 1 ≤ y₂ := by
    by_contra hlt
    have hp : 0 < intermedConfig n (((i + 2 : ℕ) : ℤ) - y₂) y₂ :=
      (hiff₂ y₂ (by omega)).mpr ⟨le_rfl, by omega⟩
    have hz := hzero_i2 y₂ (by omega)
    omega
  have hy₂_eq : y₂ = y₀ + 1 := by omega
  subst hy₂_eq
  refine ⟨by omega, ?_⟩
  rw [hlist₂, List.getElem?_map, List.getElem?_range (by omega : 0 < i + 2 - 2 * (y₀ + 1) + 1)]
  simp only [Nat.add_zero, Option.map_some, Option.some.injEq]
  exact hval_i2

/-- Non-vacuity witness for `proposition_6_3_row_starts_one_a` (`n = 4`, `i = 4`, `a = 4`, where
row `4` of $F_4$ is `[1, 4, 6, 4, 1]`). -/
theorem nonvacuity_prop_6_3 :
    (nonzeroRowEntries 4 4)[0]? = some 1 ∧
      (nonzeroRowEntries 4 4)[1]? = some 4 ∧
      4 ≤ (4 : ℕ) ∧ (4 : ℕ) ≤ 7 := by
  rw [nonzeroRowEntries_eq_stepN 4 4]
  decide

/-- Concrete verification of `Example 7` (L507-509) and initial OEIS A390355 values (L503-504):
`maxRowLength` for $n = 0, \dots, 9$ equals `[1, 2, 3, 4, 5, 6, 7, 8, 10, 13]`, forming the
arithmetic progression `n + 1 = rowLength n n` (the last row of the Pascal top triangle) for all
$n \le 7$. -/
theorem example_7_max_row_length_ap :
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℕ).map maxRowLength =
      [1, 2, 3, 4, 5, 6, 7, 8, 10, 13] ∧
      ∀ n ≤ 7, maxRowLength n = n + 1 ∧ rowLength n n = n + 1 := by
  have hfz0 : firstZeroRow 0 ≤ 1 :=
    firstZeroRow_le_of_nonzeroRowEntries_nil ((nonzeroRowEntries_eq_stepN 0 1).trans (by decide))
  have hfz1 : firstZeroRow 1 ≤ 2 :=
    firstZeroRow_le_of_nonzeroRowEntries_nil ((nonzeroRowEntries_eq_stepN 1 2).trans (by decide))
  have hfz2 : firstZeroRow 2 ≤ 4 :=
    firstZeroRow_le_of_nonzeroRowEntries_nil ((nonzeroRowEntries_eq_stepN 2 4).trans (by decide))
  have hfz3 : firstZeroRow 3 ≤ 6 :=
    firstZeroRow_le_of_nonzeroRowEntries_nil ((nonzeroRowEntries_eq_stepN 3 6).trans (by decide))
  have hfz4 : firstZeroRow 4 ≤ 10 :=
    firstZeroRow_le_of_nonzeroRowEntries_nil ((nonzeroRowEntries_eq_stepN 4 10).trans (by decide))
  have hfz5 : firstZeroRow 5 ≤ 16 :=
    firstZeroRow_le_of_nonzeroRowEntries_nil ((nonzeroRowEntries_eq_stepN 5 16).trans (by decide))
  have hfz6 : firstZeroRow 6 ≤ 24 :=
    firstZeroRow_le_of_nonzeroRowEntries_nil ((nonzeroRowEntries_eq_stepN 6 24).trans (by decide))
  have hfz7 : firstZeroRow 7 ≤ 38 :=
    firstZeroRow_le_of_nonzeroRowEntries_nil ((nonzeroRowEntries_eq_stepN 7 38).trans (by decide))
  have hr8_30 : nonzeroRowEntries 8 30 = [3, 10, 18, 26, 30, 26, 18, 10, 3] :=
    (nonzeroRowEntries_eq_stepN 8 30).trans (by decide)
  have hfz8 : firstZeroRow 8 ≤ 60 := by
    apply firstZeroRow_le_of_nonzeroRowEntries_nil
    have h := (nonzeroRowStepN_eq 8 30 30).symm
    rw [hr8_30] at h
    exact h.trans (by decide)
  have hfz9 : firstZeroRow 9 ≤ 92 := by
    have h9 := example_6_row_lengths_nine.1
    rw [nonzeroRowCount_def] at h9
    omega
  have eval_small : ∀ n k : ℕ, firstZeroRow n ≤ k →
      maxRowLength n = (nonzeroRowLengthsFrom k [2 ^ n]).foldr max 0 := by
    intro n k hle
    rw [maxRowLength_eq_foldr_of_le hle]
    have h := (nonzeroRowLengthsFrom_eq n 0 k).symm
    have hmap : (List.range k).map (rowLength n) = nonzeroRowLengthsFrom k [2 ^ n] := by
      simpa [nonzeroRowEntries_zero] using h
    rw [hmap]
  have hm0 : maxRowLength 0 = 1 := (eval_small 0 1 hfz0).trans (by decide)
  have hm1 : maxRowLength 1 = 2 := (eval_small 1 2 hfz1).trans (by decide)
  have hm2 : maxRowLength 2 = 3 := (eval_small 2 4 hfz2).trans (by decide)
  have hm3 : maxRowLength 3 = 4 := (eval_small 3 6 hfz3).trans (by decide)
  have hm4 : maxRowLength 4 = 5 := (eval_small 4 10 hfz4).trans (by decide)
  have hm5 : maxRowLength 5 = 6 := (eval_small 5 16 hfz5).trans (by decide)
  have hm6 : maxRowLength 6 = 7 := (eval_small 6 24 hfz6).trans (by decide)
  have hm7 : maxRowLength 7 = 8 := (eval_small 7 38 hfz7).trans (by decide)
  have hm8 : maxRowLength 8 = 10 := by
    rw [maxRowLength_eq_foldr_of_le hfz8]
    have h60 : (60 : ℕ) = 30 + 30 := rfl
    rw [h60, List.range_add, List.map_append, List.map_map, List.foldr_append]
    have hp1 : List.map (rowLength 8) (List.range 30) = nonzeroRowLengthsFrom 30 [2 ^ 8] := by
      have h := (nonzeroRowLengthsFrom_eq 8 0 30).symm
      simpa [nonzeroRowEntries_zero] using h
    have hp2 : List.map (rowLength 8 ∘ fun x ↦ 30 + x) (List.range 30) =
        nonzeroRowLengthsFrom 30 [3, 10, 18, 26, 30, 26, 18, 10, 3] := by
      have h := (nonzeroRowLengthsFrom_eq 8 30 30).symm
      rw [hr8_30] at h
      exact h
    rw [hp1, hp2]
    decide
  have hm9 : maxRowLength 9 = 13 := by
    rw [maxRowLength_eq_foldr_of_le hfz9, example_6_row_lengths_nine.2.2.2.2.2]
    simp only [List.foldr_append]
    have hb : List.foldr max 0 [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2] = 13 := by decide
    have hr : List.foldr max 13
        (List.map (fun k ↦ if k % 2 = 0 then 12 else 13) (List.range 57)) = 13 := by
      have h57 : (57 : ℕ) = 28 + 29 := rfl
      rw [h57, List.range_add, List.map_append, List.map_map, List.foldr_append]
      have hr2 : List.foldr max 13
          (List.map ((fun k ↦ if k % 2 = 0 then 12 else 13) ∘ fun x ↦ 28 + x)
            (List.range 29)) = 13 := by decide
      rw [hr2]
      decide
    rw [hb, hr]
    decide
  have hpascal_len : ∀ n : ℕ, rowLength n n = n + 1 := by
    intro n
    unfold rowLength
    rw [nonzeroRowEntries_def, intermedRowList_eq_map_range]
    have hself : List.filter (· > 0)
        (List.map (fun y : ℕ ↦ intermedConfig n ((n : ℤ) - y) y) (List.range (n + 1))) =
        List.map (fun y : ℕ ↦ intermedConfig n ((n : ℤ) - y) y) (List.range (n + 1)) := by
      rw [List.filter_eq_self]
      intro v hv
      rw [List.mem_map] at hv
      rcases hv with ⟨y, hy_mem, rfl⟩
      rw [List.mem_range] at hy_mem
      have hx_eq : ((n : ℤ) - y) = ((n - y : ℕ) : ℤ) := by omega
      rw [hx_eq, intermedConfig_pascal_xy (by omega)]
      have hchoose : 0 < (n - y + y).choose (n - y) := Nat.choose_pos (by omega)
      have hpow : 0 < 2 ^ (n - (n - y + y)) := by positivity
      have hmul : 0 < 2 ^ (n - (n - y + y)) * (n - y + y).choose (n - y) :=
        Nat.mul_pos hpow hchoose
      simpa using hmul
    rw [hself, List.length_map, List.length_range]
  refine ⟨by simp [hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9], fun n hn ↦ ?_⟩
  refine ⟨?_, hpascal_len n⟩
  interval_cases n
  · exact hm0
  · exact hm1
  · exact hm2
  · exact hm3
  · exact hm4
  · exact hm5
  · exact hm6
  · exact hm7

end RowLengthsAndParity

section RowCountBoundsAndParity

/-- Strict decrease by at least `2` along the central diagonal (`Proposition 6.4`,
, L518-520): for $n \ge 1$ and $x \in \mathbb{Z}$, if $F(x, x) > 0$, then
$F(x + 1, x + 1) \le F(x, x) - 2$. -/
theorem proposition_6_4_center_decreasing {n : ℕ} {x : ℤ} (hn : 1 ≤ n)
    (hpos : 0 < intermedConfig n x x) :
    intermedConfig n (x + 1) (x + 1) + 2 ≤ intermedConfig n x x := by
  have hx : 0 ≤ x := by
    by_contra hlt
    rw [intermedConfig_of_neg_left n (by omega) x] at hpos
    omega
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  have hev : Even (intermedConfig n a a) := proposition_4_4_even_centre hn (Nat.cast_nonneg a)
  have hstep := (prop_6_1_nat_aux n (a + a)).2 a rfl (Or.inl hpos)
  have hrec1 := intermedConfig_recurrence n (x := (a : ℤ) + 1) (y := a) (by omega)
  have hx_add_sub : (a : ℤ) + 1 - 1 = a := by omega
  rw [hx_add_sub] at hrec1
  have hrec2 := intermedConfig_recurrence n (x := (a : ℤ) + 1) (y := (a : ℤ) + 1) (by omega)
  have hsym := proposition_4_3_symmetry n a ((a : ℤ) + 1)
  rw [hx_add_sub, hsym] at hrec2
  rcases hev with ⟨m, hm⟩
  omega

private lemma center_zero_implies_row_zero {n x : ℕ} (hz : intermedConfig n x x = 0) :
    firstZeroRow n ≤ 2 * x := by
  by_contra hlt
  have hsum_pos : 0 < chipsEnteringRow n (2 * x) :=
    chipsEnteringRow_pos_of_lt_firstZeroRow (by omega)
  rw [chipsEnteringRow_def] at hsum_pos
  obtain ⟨y, hy_mem, hy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_pos)
  rw [Finset.mem_range] at hy_mem
  have hle := intermedConfig_le_center n (2 * x) y (by omega)
  have hx_eq : (((2 * x : ℕ) : ℤ) - (2 * x / 2 : ℕ)) = x := by omega
  have hy_eq : ((2 * x / 2 : ℕ) : ℤ) = x := by omega
  rw [hx_eq, hy_eq, hz] at hle
  omega

private lemma intermedConfig_diag_add_le {n : ℕ} (hn : 1 ≤ n) (x₀ m : ℕ) :
    intermedConfig n (x₀ + m : ℕ) (x₀ + m : ℕ) ≤ intermedConfig n x₀ x₀ - 2 * m := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    by_cases hpos : 0 < intermedConfig n (x₀ + m : ℕ) (x₀ + m : ℕ)
    · have hdec := proposition_6_4_center_decreasing hn hpos
      have hcast : (((x₀ + m : ℕ) : ℤ) + 1) = ((x₀ + (m + 1) : ℕ) : ℤ) := by omega
      rw [hcast] at hdec
      omega
    · have hz : intermedConfig n (x₀ + m : ℕ) (x₀ + m : ℕ) = 0 := by omega
      have hfzr := center_zero_implies_row_zero hz
      have hz_next : intermedConfig n (x₀ + (m + 1) : ℕ) (x₀ + (m + 1) : ℕ) = 0 :=
        intermedConfig_eq_zero_of_ge_firstZeroRow (by omega)
      omega

private lemma central_binom_even {k : ℕ} (hk : 1 ≤ k) : Even ((2 * k).choose k) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [h2, Nat.choose_succ_succ]
  have hsub : 2 * m + 1 - (m + 1) = m := by omega
  have hsym := Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)
  rw [hsub] at hsym
  rw [hsym]
  exact ⟨(2 * m + 1).choose (m + 1), by ring⟩

/-- Upper bound on the number of nonzero rows of $F_n$ (`Proposition 6.5`,
, L532-534): `nonzeroRowCount n` is at most
$n + \binom{n}{n / 2}$ if $n$ is even, and at most
$n + 1 + 2 \lfloor \binom{n}{\lfloor n / 2 \rfloor} / 2 \rfloor$ if $n$ is odd. -/
theorem proposition_6_5_finite_bound_on_rows (n : ℕ) :
    nonzeroRowCount n ≤
      if Even n then n + n.choose (n / 2) else n + 1 + 2 * (n.choose (n / 2) / 2) := by
  rw [nonzeroRowCount_def]
  by_cases hn0 : n = 0
  · subst hn0
    have hz0 : ∀ u ∈ intermedRowList 0 1, u = 0 := by decide
    obtain ⟨hle1, _⟩ := totalFirings_eq_totalFiringsUpTo hz0
    simp
    omega
  · have hn : 1 ≤ n := by omega
    by_cases hev : Even n
    · simp only [hev, ↓reduceIte]
      rcases hev with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by omega
      have hdiv : n / 2 = k := by omega
      have hkk : intermedConfig n k k = n.choose k := by
        rw [intermedConfig_pascal_xy (by omega : k + k ≤ n)]
        have hsub : n - (k + k) = 0 := by omega
        have hsum : k + k = n := by omega
        rw [hsub, hsum]
        simp
      have hev_bin : Even (n.choose k) := by
        have h2k : n = 2 * k := by omega
        rw [h2k]
        exact central_binom_even hk1
      rcases hev_bin with ⟨m, hm⟩
      have hdiag := intermedConfig_diag_add_le hn k m
      rw [hkk, hm] at hdiag
      have hz_end : intermedConfig n (k + m : ℕ) (k + m : ℕ) = 0 := by omega
      have hfzr := center_zero_implies_row_zero hz_end
      rw [hdiv, hm]
      omega
    · simp only [hev, ↓reduceIte]
      have hodd : Odd n := Nat.not_even_iff_odd.mp hev
      rcases hodd with ⟨k, hk⟩
      have hdiv : n / 2 = k := by omega
      have hpas1 : intermedConfig n (k + 1 : ℕ) k = n.choose k := by
        rw [intermedConfig_pascal_xy (by omega : (k + 1) + k ≤ n)]
        have hsub : n - (k + 1 + k) = 0 := by omega
        have hsum : k + 1 + k = n := by omega
        rw [hsub, hsum]
        have hsym : n.choose (k + 1) = n.choose k := by
          have hn_sub : n - k = k + 1 := by omega
          have hs := Nat.choose_symm (by omega : k ≤ n)
          rw [hn_sub] at hs
          exact hs
        rw [hsym]
        simp
      have hcenter_next : intermedConfig n (k + 1 : ℕ) (k + 1 : ℕ) = 2 * (n.choose k / 2) := by
        have hrec := intermedConfig_recurrence n (x := (k + 1 : ℕ)) (y := (k + 1 : ℕ)) (by omega)
        have hsub : (((k + 1 : ℕ) : ℤ) - 1) = k := by omega
        rw [hsub, proposition_4_3_symmetry n k (k + 1 : ℕ), hpas1] at hrec
        omega
      let m := n.choose k / 2
      have hdiag := intermedConfig_diag_add_le hn (k + 1) m
      rw [hcenter_next] at hdiag
      have hz_end : intermedConfig n (k + 1 + m : ℕ) (k + 1 + m : ℕ) = 0 := by omega
      have hfzr := center_zero_implies_row_zero hz_end
      rw [hdiv]
      omega

/-- Corollary of `Proposition 6.5`: every vertex `v` carrying a chip in `stableConfig n` lies
strictly above the row bound of `proposition_6_5_finite_bound_on_rows`. -/
theorem stableConfig_row_bound_of_pos (n : ℕ) (v : ℕ × ℕ) (hv : 0 < stableConfig n v) :
    v.1 + v.2 <
      if Even n then n + n.choose (n / 2) else n + 1 + 2 * (n.choose (n / 2) / 2) := by
  have hv_lt : v.1 + v.2 < firstZeroRow n := by
    by_contra hge
    have hz := stableConfig_eq_zero_of_ge_firstZeroRow (n := n) (v := v) (by omega)
    omega
  have hbound := proposition_6_5_finite_bound_on_rows n
  rw [nonzeroRowCount_def] at hbound
  omega

/-- Terminal row structure and even row count (`Proposition 6.6`, L556-558): for every $n \ge 1$,
the number of nonzero rows `nonzeroRowCount n` in $F$ is even, and the last nonzero row
`lastNonzeroRow n` has nonzero entries `[1, 1]` (`rowLength n (lastNonzeroRow n) = 2`). -/
theorem proposition_6_6_even_nonzero_rows {n : ℕ} (hn : 1 ≤ n) :
    Even (nonzeroRowCount n) ∧
      nonzeroRowEntries n (lastNonzeroRow n) = [1, 1] ∧
      rowLength n (lastNonzeroRow n) = 2 := by
  have hpos_fzr := firstZeroRow_pos n
  obtain ⟨⟨x₀, y₀, hxy₀, hpos₀⟩, _, _, heq_row⟩ := proposition_4_2_last_row n
  set L := lastNonzeroRow n with hL_def
  have hL_succ : L + 1 = firstZeroRow n := by
    rw [hL_def, lastNonzeroRow_def]
    omega
  have hle1 : ∀ x y : ℕ, x + y = L → intermedConfig n x y ≤ 1 := by
    intro x y hxy
    rw [← heq_row x y hxy, stableConfig_apply]
    dsimp
    exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (by positivity))
  have hx₀_eq : ((x₀ : ℤ)) = (L : ℤ) - y₀ := by omega
  rw [hx₀_eq] at hpos₀
  have hy₀_le : y₀ ≤ L := by omega
  obtain ⟨ya, hya_half, hiff_L, hlist_L, hlen_L⟩ :=
    exists_leftmost_col_of_row_pos (n := n) (i := L) ⟨y₀, hy₀_le, hpos₀⟩
  have hL_not_even : ¬ Even L := by
    rintro ⟨k, hk⟩
    have hk_pos : 0 < intermedConfig n ((L : ℤ) - k) k :=
      (hiff_L k (by omega)).mpr ⟨by omega, by omega⟩
    have hx_k : ((L : ℤ) - k) = k := by omega
    rw [hx_k] at hk_pos
    have hev_kk : Even (intermedConfig n k k) :=
      proposition_4_4_even_centre hn (Nat.cast_nonneg k)
    have hle_kk : intermedConfig n k k ≤ 1 := hle1 k k (by omega)
    rcases hev_kk with ⟨m, hm⟩
    omega
  have hL_odd : Odd L := Nat.not_even_iff_odd.mp hL_not_even
  rcases hL_odd with ⟨k, hk⟩
  have hya_eq_k : ya = k := by
    by_contra hne
    have hya_lt_k : ya < k := by omega
    have hya_pos : 0 < intermedConfig n ((L : ℤ) - ya) ya :=
      (hiff_L ya (by omega)).mpr ⟨le_rfl, by omega⟩
    let x' : ℤ := (L : ℤ) - (ya + 1 : ℕ)
    let y' : ℤ := (ya + 1 : ℕ)
    have h61 := theorem_6_1_increase_until_middle n x' y'
    have hx'_succ : x' + 1 = (L : ℤ) - ya := by omega
    have hy'_sub : y' - 1 = ya := by omega
    have hp_shift : 0 < intermedConfig n (x' + 1) (y' - 1) := by
      rw [hx'_succ, hy'_sub]
      exact hya_pos
    have hstep := h61.1 (by omega : y' < x') hp_shift
    rw [hx'_succ, hy'_sub] at hstep
    change intermedConfig n ((L : ℤ) - ya) ya + 2 ≤ intermedConfig n x' y' at hstep
    have hx'_nat : x' = ((L - (ya + 1) : ℕ) : ℤ) := by omega
    have hy'_nat : y' = ((ya + 1 : ℕ) : ℤ) := rfl
    rw [hx'_nat, hy'_nat] at hstep
    have hle_next : intermedConfig n (L - (ya + 1) : ℕ) (ya + 1 : ℕ) ≤ 1 :=
      hle1 (L - (ya + 1)) (ya + 1) (by omega)
    omega
  cases hya_eq_k
  have hlen2 : L - 2 * ya + 1 = 2 := by omega
  have hv0 : intermedConfig n ((L : ℤ) - ya) ya = 1 := by
    have hp : 0 < intermedConfig n ((L : ℤ) - ya) ya :=
      (hiff_L ya (by omega)).mpr ⟨le_rfl, by omega⟩
    have hx_nat : ((L : ℤ) - ya) = ((L - ya : ℕ) : ℤ) := by omega
    have hle := hle1 (L - ya) ya (by omega)
    rw [hx_nat] at hp ⊢
    omega
  have hv1 : intermedConfig n ((L : ℤ) - (ya + 1 : ℕ)) (ya + 1 : ℕ) = 1 := by
    have hp : 0 < intermedConfig n ((L : ℤ) - (ya + 1 : ℕ)) (ya + 1 : ℕ) :=
      (hiff_L (ya + 1) (by omega)).mpr ⟨by omega, by omega⟩
    have hx_nat : ((L : ℤ) - (ya + 1 : ℕ)) = ((L - (ya + 1) : ℕ) : ℤ) := by omega
    have hle := hle1 (L - (ya + 1)) (ya + 1) (by omega)
    rw [hx_nat] at hp ⊢
    omega
  have hev_nrc : Even (nonzeroRowCount n) := by
    rw [nonzeroRowCount_def]
    exact ⟨ya + 1, by omega⟩
  have hentries : nonzeroRowEntries n L = [1, 1] := by
    rw [hlist_L, hlen2]
    change [intermedConfig n ((L : ℤ) - (ya + 0 : ℕ)) (ya + 0 : ℕ),
      intermedConfig n ((L : ℤ) - (ya + 1 : ℕ)) (ya + 1 : ℕ)] = [1, 1]
    rw [Nat.add_zero, hv0, hv1]
  exact ⟨hev_nrc, hentries, by rw [hlen_L, hlen2]⟩

end RowCountBoundsAndParity

end Papers.arxiv_2601_09125
