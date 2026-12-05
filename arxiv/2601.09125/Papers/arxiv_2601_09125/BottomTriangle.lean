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

public import Papers.arxiv_2601_09125.MiddleSection

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Bottom Triangle

This module formalizes Section 7 (, L566-615) of `arXiv:2601.09125v2`
under the standing assumption $n \ge 1$ (L568):

1. **Minimal rows $R(j)$ and their chip sums $S(j)$** (`minimalRowEntry`, `minimalRow`,
   `minimalRowSum`, `IsMinimalRowInConfig`, `isMinimalRowInConfig_def`): formalizes the symmetric
   minimal rows $R(j)$ ($j \ge 1$) of length $j + 1$ (L570-576), proves
   $S(j) = \lfloor (j + 1)^2 / 2 \rfloor$ (`OEIS A007590` with index shift
   $S(j) = A007590(j + 1)$, L579-582, with $S(2k - 1) = 2k^2$ and $S(2k) = 2k(k + 1)$), and proves
   pointwise minimality of $R(j)$ among all rows of length $j + 1$ in $F_n$.
2. **Forward and backward propagation of minimal rows** (`Lemma 7.1`, `Proposition 7.2`): proves
   both parts of `Lemma 7.1` (, L584-586)—if row `i` is $R(j)$ ($j \ge 2$),
   then row `i + 1` is $R(j - 1)$, and if row `i` is $R(1) = [1, 1]$, then row `i + 1` is an
   all-zero row (`lemma_7_1_next_row`)—and proves `Proposition 7.2` (L593-595): if row `i`
   ($i \ge 1$) is $R(j)$ ($j \ge 1$) and row `i - 1` has $j + 2$ nonzero elements, then row `i - 1`
   is $R(j + 1)$ (`proposition_7_2_prev_row`), with non-vacuity witnesses (`nonvacuity_section_7`).
3. **Structure of the bottom triangle and `Conjecture 7.3`** (`bottomTriangleRows`,
   `bottomTriangle_consists_of_minimalRows`, `BottomTriangleConjecture`,
   `bottomTriangleConjecture_verified_small`): proves that for $n \ge 1$, every row in the bottom
   triangle of $F_n$ is a minimal row $R(t)$ ($1 \le t \le \text{bottomTriangleRows } n$) ending at
   $R(1)$ on `lastNonzeroRow n` (L577, L607), states `Conjecture 7.3` (L611-613,
   `BottomTriangleConjecture`), and verifies it computationally for $1 \le n \le 9$
   (`bottomTriangleConjecture_verified_small`; L609 notes computations up to $n = 12$).

## Main declarations

- `Papers.arxiv_2601_09125.minimalRow`, `Papers.arxiv_2601_09125.minimalRowSum`
- `Papers.arxiv_2601_09125.IsMinimalRowInConfig`,
  `Papers.arxiv_2601_09125.isMinimalRowInConfig_def`
- `Papers.arxiv_2601_09125.lemma_7_1_next_row`
- `Papers.arxiv_2601_09125.proposition_7_2_prev_row`
- `Papers.arxiv_2601_09125.nonvacuity_section_7`
- `Papers.arxiv_2601_09125.bottomTriangleRows`
- `Papers.arxiv_2601_09125.bottomTriangle_consists_of_minimalRows`
- `Papers.arxiv_2601_09125.BottomTriangleConjecture`
- `Papers.arxiv_2601_09125.bottomTriangleConjecture_verified_small`

## Source correspondence

- `5_Unlabeled_Chip_Firing_on_Grid.tex`:
  - `Section 7` (, L566-582, L607): `minimalRowEntry`, `minimalRow`,
    `minimalRowSum`, `IsMinimalRowInConfig`, `minimalRow_sum_properties`,
    `minimalRow_le_nonzeroRowEntries`, `bottomTriangleRows`,
    `bottomTriangle_consists_of_minimalRows`.
  - `Lemma 7.1` (, L584-586): `lemma_7_1_next_row`.
  - `Proposition 7.2` (L593-595): `proposition_7_2_prev_row`, `nonvacuity_section_7`.
  - `Conjecture 7.3` (L611-613): `BottomTriangleConjecture` and
    `bottomTriangleConjecture_verified_small`.
-/

@[expose] public section

namespace Papers.arxiv_2601_09125

section MinimalRows

/-- Entry `t` (`0 ≤ t ≤ j`) of the minimal symmetric row $R(j)$ ($j \ge 1$, `Section 7`,
L570-576). -/
def minimalRowEntry (j t : ℕ) : ℕ :=
  if 2 * t = j then j else 2 * min t (j - t) + 1

/-- The minimal row $R(j)$ ($j \ge 1$) of length $j + 1$ (`Section 7`, L570-576):
`[1, 3, 5, ..., j, j, ..., 3, 1]` when $j$ is odd, and
`[1, 3, 5, ..., j - 1, j, j - 1, ..., 3, 1]` when $j$ is even. -/
def minimalRow (j : ℕ) : List ℕ :=
  (List.range (j + 1)).map (minimalRowEntry j)

/-- Sum of chips $S(j) = \lfloor (j + 1)^2 / 2 \rfloor$ in the minimal row $R(j)$
(`Section 7`, L579-582; OEIS A007590 with index shift $S(j) = A007590(j + 1)$). -/
def minimalRowSum (j : ℕ) : ℕ :=
  (j + 1) ^ 2 / 2

/-- Predicate asserting that the nonzero entries of row `i` in `intermedConfig n` equal $R(j)$. -/
def IsMinimalRowInConfig (n i j : ℕ) : Prop :=
  nonzeroRowEntries n i = minimalRow j

theorem isMinimalRowInConfig_def (n i j : ℕ) :
    IsMinimalRowInConfig n i j = (nonzeroRowEntries n i = minimalRow j) :=
  rfl

@[simp]
theorem minimalRow_length (j : ℕ) : (minimalRow j).length = j + 1 := by
  simp [minimalRow]

theorem minimalRow_one : minimalRow 1 = [1, 1] := by
  decide

theorem minimalRow_add_two (j : ℕ) :
    minimalRow (j + 2) = [1] ++ (minimalRow j).map (· + 2) ++ [1] := by
  unfold minimalRow
  refine List.ext_getElem ?_ fun t ht1 ht2 ↦ ?_
  · simp
  · rw [List.getElem_map, List.getElem_range]
    have ht_lt : t < j + 3 := by
      simp at ht1
      omega
    simp only [List.cons_append, List.nil_append]
    cases t with
    | zero =>
      simp [minimalRowEntry]
    | succ s =>
      simp only [List.getElem_cons_succ]
      by_cases hs : s < j + 1
      · have hs' :
            s < (List.map (· + 2) (List.map (minimalRowEntry j) (List.range (j + 1)))).length := by
          simp
          omega
        rw [List.getElem_append_left hs', List.getElem_map, List.getElem_map, List.getElem_range]
        unfold minimalRowEntry
        split_ifs
        all_goals omega
      · have hseq : s = j + 1 := by omega
        cases hseq
        have hle :
            (List.map (· + 2) (List.map (minimalRowEntry j) (List.range (j + 1)))).length ≤
              j + 1 := by
          simp
        rw [List.getElem_append_right hle]
        simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_singleton]
        unfold minimalRowEntry
        split_ifs
        all_goals omega

private lemma sum_map_add_two (xs : List ℕ) :
    (xs.map (· + 2)).sum = xs.sum + 2 * xs.length := by
  induction xs with
  | nil =>
    simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

private lemma minimalRow_sum_pair (j : ℕ) :
    (minimalRow j).sum = minimalRowSum j ∧
      (minimalRow (j + 1)).sum = minimalRowSum (j + 1) := by
  induction j with
  | zero =>
    decide
  | succ j ih =>
    refine ⟨ih.2, ?_⟩
    rw [minimalRow_add_two]
    simp only [List.sum_append, List.sum_singleton, sum_map_add_two, minimalRow_length, ih.1]
    unfold minimalRowSum
    have hsq : (j + 3) ^ 2 = (j + 1) ^ 2 + 2 * (2 * j + 4) := by ring
    have hdiv : ((j + 1) ^ 2 + 2 * (2 * j + 4)) / 2 = (j + 1) ^ 2 / 2 + (2 * j + 4) :=
      Nat.add_mul_div_left ((j + 1) ^ 2) (2 * j + 4) (by positivity : 0 < 2)
    rw [hsq, hdiv]
    omega

/-- Closed-form sum of chips in $R(j)$ (`Section 7`, L579-582; OEIS A007590 with index shift
$S(j) = A007590(j + 1)$): $(R(j)).\text{sum} = S(j) = \lfloor (j + 1)^2 / 2 \rfloor$, with
$S(2k - 1) = 2k^2$, $S(2k) = 2k(k + 1)$, and initial values `[2, 4, 8, 12, 18, 24, 32, 40, 50]`
for $j = 1, \dots, 9$. -/
theorem minimalRow_sum_properties :
    (∀ j : ℕ, (minimalRow j).sum = minimalRowSum j) ∧
      (∀ k : ℕ, 1 ≤ k → minimalRowSum (2 * k - 1) = 2 * k ^ 2) ∧
      (∀ k : ℕ, minimalRowSum (2 * k) = 2 * k * (k + 1)) ∧
      ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℕ).map minimalRowSum =
        [2, 4, 8, 12, 18, 24, 32, 40, 50] := by
  refine ⟨fun j ↦ (minimalRow_sum_pair j).1, fun k hk ↦ ?_, fun k ↦ ?_, by decide⟩
  · unfold minimalRowSum
    have h1 : 2 * k - 1 + 1 = 2 * k := by omega
    rw [h1]
    have hsq : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
    rw [hsq, Nat.mul_div_cancel_left _ (by positivity : 0 < 2)]
  · unfold minimalRowSum
    have hsq : (2 * k + 1) ^ 2 = 1 + 2 * (2 * k * (k + 1)) := by ring
    rw [hsq, Nat.add_mul_div_left 1 (2 * k * (k + 1)) (by positivity : 0 < 2)]
    simp

/-- Pointwise minimality of $R(j)$ (`Section 7`, L570 & L598): for any row `i` of $F_n$ with
`rowLength n i = j + 1`, every entry of `minimalRow j` is less than or equal to the corresponding
entry of `nonzeroRowEntries n i`. -/
theorem minimalRow_le_nonzeroRowEntries {n i j : ℕ} (hlen : rowLength n i = j + 1) :
    ∀ t (ht : t < j + 1),
      (minimalRow j)[t]'(by simp [ht]) ≤
        (nonzeroRowEntries n i)[t]'(lt_of_lt_of_eq ht hlen.symm) := by
  have hpos_len : 0 < rowLength n i := by omega
  have hlt_fzr : i < firstZeroRow n := (rowLength_pos_iff_lt_firstZeroRow n i).mp hpos_len
  have hsum_pos : 0 < chipsEnteringRow n i := chipsEnteringRow_pos_of_lt_firstZeroRow hlt_fzr
  rw [chipsEnteringRow_def] at hsum_pos
  obtain ⟨ya, hya_mem, hya_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_pos)
  rw [Finset.mem_range] at hya_mem
  have hya_le : ya ≤ i := by omega
  have hya_pos : 0 < intermedConfig n ((i : ℤ) - ya) ya := Nat.pos_of_ne_zero hya_ne
  obtain ⟨y₀, hy₀_half, hiff, hlist, hlen₀⟩ :=
    exists_leftmost_col_of_row_pos ⟨ya, hya_le, hya_pos⟩
  have hij : i - 2 * y₀ = j := by omega
  let g : ℕ → ℕ := fun t ↦ intermedConfig n ((i : ℤ) - ((y₀ + t : ℕ) : ℤ)) ((y₀ + t : ℕ) : ℤ)
  have hg_symm : ∀ t ≤ j, g (j - t) = g t := by
    intro t htle
    dsimp only [g]
    have hx : ((i : ℤ) - ((y₀ + (j - t) : ℕ) : ℤ)) = ((y₀ + t : ℕ) : ℤ) := by omega
    have hy : ((y₀ + (j - t) : ℕ) : ℤ) = (i : ℤ) - ((y₀ + t : ℕ) : ℤ) := by omega
    rw [hx, hy]
    exact proposition_4_3_symmetry n _ _
  have hg_pos : ∀ t ≤ j, 0 < g t := by
    intro t htle
    dsimp [g]
    exact (hiff (y₀ + t) (by omega)).mpr ⟨by omega, by omega⟩
  have hg_left : ∀ t : ℕ, 2 * t < j → 2 * t + 1 ≤ g t := by
    intro t
    induction t with
    | zero =>
      intro _
      have hp := hg_pos 0 (Nat.zero_le j)
      omega
    | succ t ih =>
      intro hlt_j
      have hprev := ih (by omega)
      have hp_prev : 0 < g t := by omega
      let x' : ℤ := (i : ℤ) - (y₀ + (t + 1) : ℕ)
      let y' : ℤ := (y₀ + (t + 1) : ℕ)
      have h61 := theorem_6_1_increase_until_middle n x' y'
      have hx'_succ : x' + 1 = (i : ℤ) - (y₀ + t : ℕ) := by omega
      have hy'_sub : y' - 1 = (y₀ + t : ℕ) := by omega
      have hp_shift : 0 < intermedConfig n (x' + 1) (y' - 1) := by
        rw [hx'_succ, hy'_sub]
        exact hp_prev
      have hstep := h61.1 (by omega : y' < x') hp_shift
      rw [hx'_succ, hy'_sub] at hstep
      change g t + 2 ≤ g (t + 1) at hstep
      omega
  intro t ht
  have hget_min : (minimalRow j)[t]'(by simp [ht]) = minimalRowEntry j t := by
    simp [minimalRow]
  have hget_row :
      (nonzeroRowEntries n i)[t]'(lt_of_lt_of_eq ht hlen.symm) = g t := by
    simp only [hlist, List.getElem_map, List.getElem_range]
    rfl
  rw [hget_min, hget_row]
  unfold minimalRowEntry
  by_cases hmid : 2 * t = j
  · simp only [hmid, ↓reduceIte]
    by_cases ht0 : t = 0
    · omega
    · have hprev := hg_left (t - 1) (by omega)
      have hp_prev : 0 < g (t - 1) := by omega
      let x' : ℤ := (i : ℤ) - (y₀ + t : ℕ)
      let y' : ℤ := (y₀ + t : ℕ)
      have h61 := theorem_6_1_increase_until_middle n x' y'
      have hx'_succ : x' + 1 = (i : ℤ) - (y₀ + (t - 1) : ℕ) := by omega
      have hy'_sub : y' - 1 = (y₀ + (t - 1) : ℕ) := by omega
      have hp_shift : 0 < intermedConfig n (x' + 1) (y' - 1) := by
        rw [hx'_succ, hy'_sub]
        exact hp_prev
      have hstep := h61.2.1 (by omega : y' = x') hp_shift
      rw [hx'_succ, hy'_sub] at hstep
      change g (t - 1) + 1 ≤ g t at hstep
      omega
  · simp only [hmid, ↓reduceIte]
    by_cases hlt : 2 * t < j
    · have hmin_eq : min t (j - t) = t := by omega
      rw [hmin_eq]
      exact hg_left t hlt
    · have hlt_sym : 2 * (j - t) < j := by omega
      have hmin_eq : min t (j - t) = j - t := by omega
      rw [hmin_eq, ← hg_symm t (by omega)]
      exact hg_left (j - t) hlt_sym

end MinimalRows

section NextAndPrevRow

private lemma minimalRowEntry_div_two (j s : ℕ) :
    minimalRowEntry j s / 2 = min s (j - s) := by
  unfold minimalRowEntry
  by_cases h : 2 * s = j
  · simp only [h, ↓reduceIte]
    omega
  · simp only [h, ↓reduceIte]
    omega

theorem nextNonzeroRow_minimalRow {j : ℕ} (hj : 2 ≤ j) :
    nextNonzeroRow (minimalRow j) = minimalRow (j - 1) := by
  rw [nextNonzeroRow_def]
  set H := (minimalRow j).map (· / 2) with hH_def
  have hH_len : H.length = j + 1 := by simp [hH_def]
  have hH_get : ∀ s (hs : s < H.length), H[s]'hs = min s (j - s) := by
    intro s hs
    simp only [hH_def, minimalRow, List.getElem_map, List.getElem_range]
    exact minimalRowEntry_div_two j s
  have hzip : List.zipWith (· + ·) (H ++ [0]) (0 :: H) =
      [0] ++ minimalRow (j - 1) ++ [0] := by
    refine List.ext_getElem ?_ fun idx h1 h2 ↦ ?_
    · simp [hH_len]
      omega
    · rw [List.getElem_zipWith]
      have hidx_lt : idx < j + 2 := by
        simp [hH_len] at h1
        omega
      simp only [List.cons_append, List.nil_append]
      cases idx with
      | zero =>
        have h0a : 0 < H.length := by omega
        rw [List.getElem_append_left h0a, hH_get 0 h0a]
        simp
      | succ t =>
        simp only [List.getElem_cons_succ]
        by_cases ht : t < j
        · have ht1 : t + 1 < H.length := by omega
          have ht0 : t < H.length := by omega
          have ht_min : t < (minimalRow (j - 1)).length := by
            simp
            omega
          rw [List.getElem_append_left ht1, hH_get (t + 1) ht1]
          rw [List.getElem_append_left ht_min]
          simp only [hH_get t ht0, minimalRow, List.getElem_map, List.getElem_range]
          unfold minimalRowEntry
          split_ifs
          all_goals omega
        · have hteq : t = j := by omega
          cases hteq
          have hle1 : H.length ≤ j + 1 := by omega
          have hle2 : (minimalRow (j - 1)).length ≤ j := by
            simp
            omega
          have hj_lt : j < H.length := by omega
          rw [List.getElem_append_right hle1, List.getElem_append_right hle2]
          simp only [hH_len, Nat.sub_self, List.getElem_singleton, hH_get j hj_lt,
            minimalRow_length]
          simp
  dsimp only
  rw [hzip, List.filter_append, List.filter_append]
  have hf0 : List.filter (· > 0) [0] = [] := by decide
  have hf_mid : List.filter (· > 0) (minimalRow (j - 1)) = minimalRow (j - 1) := by
    rw [List.filter_eq_self]
    intro v hv
    unfold minimalRow at hv
    rw [List.mem_map] at hv
    rcases hv with ⟨t, ht_mem, rfl⟩
    rw [List.mem_range] at ht_mem
    have hp : 0 < minimalRowEntry (j - 1) t := by
      unfold minimalRowEntry
      split_ifs
      all_goals omega
    simpa using hp
  rw [hf0, hf_mid]
  simp

/-- Forward transition of minimal rows (`Lemma 7.1`, , L584-586): if row
`i` in an intermediate firing configuration is $R(j)$ with $j \ge 2$, then row `i + 1` is
$R(j - 1)$; and the row $R(1) = [1, 1]$ is followed by a zero row (`nonzeroRowEntries = []`,
`rowLength = 0`, all entries `0`). -/
theorem lemma_7_1_next_row (n i : ℕ) :
    (∀ {j : ℕ}, 2 ≤ j → IsMinimalRowInConfig n i j →
      IsMinimalRowInConfig n (i + 1) (j - 1)) ∧
      (IsMinimalRowInConfig n i 1 →
        nonzeroRowEntries n (i + 1) = [] ∧
          rowLength n (i + 1) = 0 ∧
          ∀ x y : ℤ, x + y = (i + 1 : ℕ) → intermedConfig n x y = 0) := by
  refine ⟨fun {j} hj hmin ↦ ?_, fun h1 ↦ ?_⟩
  · rw [isMinimalRowInConfig_def] at hmin ⊢
    rw [nonzeroRowEntries_succ, hmin, nextNonzeroRow_minimalRow hj]
  · rw [isMinimalRowInConfig_def] at h1
    have hnil : nonzeroRowEntries n (i + 1) = [] := by
      rw [nonzeroRowEntries_succ, h1, minimalRow_one, nextNonzeroRow_def]
      decide
    have hlen0 : rowLength n (i + 1) = 0 := by
      rw [rowLength_def, hnil]
      rfl
    have hfzr : firstZeroRow n ≤ i + 1 := firstZeroRow_le_of_nonzeroRowEntries_nil hnil
    refine ⟨hnil, hlen0, fun x y hxy ↦ ?_⟩
    exact intermedConfig_eq_zero_of_ge_firstZeroRow (by omega)

private lemma list_sum_le_of_getElem_le {xs ys : List ℕ} (hlen : xs.length = ys.length)
    (hle : ∀ t (ht : t < xs.length), xs[t]'ht ≤ ys[t]'(by omega)) :
    xs.sum ≤ ys.sum := by
  induction xs generalizing ys with
  | nil =>
    simp
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hx0 : x ≤ y := hle 0 (by simp)
      have htail : xs.sum ≤ ys.sum := ih hlen fun t ht ↦ hle (t + 1) (by simp [ht])
      simp only [List.sum_cons]
      omega

private lemma list_eq_of_le_of_sum_le {xs ys : List ℕ} (hlen : xs.length = ys.length)
    (hle : ∀ t (ht : t < xs.length), xs[t]'ht ≤ ys[t]'(by omega))
    (hsum : ys.sum ≤ xs.sum) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      rfl
    | cons _ _ =>
      simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hx0 : x ≤ y := hle 0 (by simp)
      have htail_le : ∀ t (ht : t < xs.length), xs[t]'ht ≤ ys[t]'(by omega) :=
        fun t ht ↦ hle (t + 1) (by simp [ht])
      have hsum_ge : xs.sum ≤ ys.sum := list_sum_le_of_getElem_le hlen htail_le
      simp only [List.sum_cons] at hsum
      have hxy : x = y := by omega
      have hsum_eq : ys.sum ≤ xs.sum := by omega
      rw [hxy, ih hlen htail_le hsum_eq]

private lemma sum_filter_pos_eq_sum (L : List ℕ) :
    (L.filter (· > 0)).sum = L.sum := by
  induction L with
  | nil =>
    rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    by_cases hx : decide (x > 0) = true
    · simp only [hx, ↓reduceIte, List.sum_cons, ih]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, List.sum_cons, ih]
      simp only [decide_eq_true_eq] at hx
      omega

private lemma sum_mod_two_filter_pos (L : List ℕ) :
    ((L.filter (· > 0)).map (· % 2)).sum = (L.map (· % 2)).sum := by
  induction L with
  | nil =>
    rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    by_cases hx : decide (x > 0) = true
    · simp only [hx, ↓reduceIte, List.map_cons, List.sum_cons, ih]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
      simp only [decide_eq_true_eq] at hx
      have hx0 : x = 0 := by omega
      simp [hx0]

private lemma sum_map_range_eq_finset_sum (f : ℕ → ℕ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ y ∈ Finset.range k, f y := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private lemma nonzeroRowEntries_sum_eq_chipsEnteringRow (n m : ℕ) :
    (nonzeroRowEntries n m).sum = chipsEnteringRow n m := by
  rw [nonzeroRowEntries_def, chipsEnteringRow_def]
  rw [sum_filter_pos_eq_sum, intermedRowList_eq_map_range, sum_map_range_eq_finset_sum]

private lemma nonzeroRowEntries_succ_sum_add_mod (n m : ℕ) :
    (nonzeroRowEntries n m).sum =
      (nonzeroRowEntries n (m + 1)).sum + ((nonzeroRowEntries n m).map (· % 2)).sum := by
  rw [nonzeroRowEntries_sum_eq_chipsEnteringRow, nonzeroRowEntries_sum_eq_chipsEnteringRow]
  rw [nonzeroRowEntries_def]
  rw [sum_mod_two_filter_pos, intermedRowList_eq_map_range, List.map_map]
  have hcomp : ((· % 2) ∘ fun y : ℕ ↦ intermedConfig n ((m : ℤ) - y) y) =
      fun y : ℕ ↦ intermedConfig n ((m : ℤ) - y) y % 2 := rfl
  rw [hcomp, sum_map_range_eq_finset_sum]
  exact (chipsEnteringRow_succ_add_mod n m).symm

private lemma sum_mod_two_le_length (xs : List ℕ) :
    (xs.map (· % 2)).sum ≤ xs.length := by
  induction xs with
  | nil =>
    simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx : x % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt x (by positivity))
    omega

private lemma sum_mod_two_le_pred_of_getElem_even {xs : List ℕ} {idx : ℕ}
    (hidx : idx < xs.length) (hev : xs[idx] % 2 = 0) :
    (xs.map (· % 2)).sum ≤ xs.length - 1 := by
  have hsplit := (List.take_append_drop idx xs).symm
  have hdrop := List.drop_eq_getElem_cons hidx
  rw [hdrop] at hsplit
  conv_lhs => rw [hsplit]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, hev, zero_add]
  have h1 := sum_mod_two_le_length (xs.take idx)
  have h2 := sum_mod_two_le_length (xs.drop (idx + 1))
  simp only [List.length_take, List.length_drop] at h1 h2
  omega

/-- Backward transition of minimal rows (`Proposition 7.2`, L593-595): if row `i` ($i \ge 1$) of
$F_n$ is $R(j)$ ($j \ge 1$) and the previous row `i - 1` has $j + 2$ nonzero elements, then row
`i - 1` is $R(j + 1)$ (Section 7's standing assumption $n \ge 1$ from L568 is derived from the
hypotheses). -/
theorem proposition_7_2_prev_row {n i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hmin : IsMinimalRowInConfig n i j) (hlen : rowLength n (i - 1) = j + 2) :
    IsMinimalRowInConfig n (i - 1) (j + 1) := by
  have hn : 1 ≤ n := by
    by_contra hn0
    have hnz : n = 0 := by omega
    subst hnz
    cases hi_prev : i - 1 with
    | zero =>
      rw [hi_prev] at hlen
      rw [rowLength_def, nonzeroRowEntries_zero] at hlen
      simp at hlen
    | succ m =>
      rw [hi_prev] at hlen
      have hnil : nonzeroRowEntries 0 (m + 1) = [] := by
        have hstep0 : nonzeroRowStepN 1 [2 ^ 0] = [] := by decide
        have h := (nonzeroRowEntries_eq_stepN 0 1).trans hstep0
        have hfzr := firstZeroRow_le_of_nonzeroRowEntries_nil h
        exact List.eq_nil_of_length_eq_zero (rowLength_eq_zero_of_ge_firstZeroRow (by omega))
      rw [rowLength_def, hnil] at hlen
      simp at hlen
  have hcons := nonzeroRowEntries_succ_sum_add_mod n (i - 1)
  have hi_succ : i - 1 + 1 = i := by omega
  rw [hi_succ] at hcons
  rw [isMinimalRowInConfig_def] at hmin ⊢
  rw [hmin, minimalRow_sum_properties.1 j] at hcons
  have hptwise := minimalRow_le_nonzeroRowEntries (n := n) (i := i - 1) (j := j + 1) hlen
  have hlen_eq : (minimalRow (j + 1)).length = (nonzeroRowEntries n (i - 1)).length := by
    rw [minimalRow_length]
    rw [rowLength_def] at hlen
    omega
  refine (list_eq_of_le_of_sum_le hlen_eq (fun t ht ↦ hptwise t (by simpa using ht)) ?_).symm
  rw [minimalRow_sum_properties.1 (j + 1), hcons]
  unfold minimalRowSum
  by_cases hodd : Odd j
  · rcases hodd with ⟨k, rfl⟩
    have hpos_len : 0 < rowLength n (i - 1) := by omega
    have hlt_fzr : i - 1 < firstZeroRow n :=
      (rowLength_pos_iff_lt_firstZeroRow n (i - 1)).mp hpos_len
    have hsum_pos : 0 < chipsEnteringRow n (i - 1) :=
      chipsEnteringRow_pos_of_lt_firstZeroRow hlt_fzr
    rw [chipsEnteringRow_def] at hsum_pos
    obtain ⟨ya, hya_mem, hya_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_pos)
    rw [Finset.mem_range] at hya_mem
    have hya_le : ya ≤ i - 1 := by omega
    have hya_pos : 0 < intermedConfig n (((i - 1 : ℕ) : ℤ) - ya) ya := Nat.pos_of_ne_zero hya_ne
    obtain ⟨y₀, hy₀_half, _, hlist, hlen₀⟩ :=
      exists_leftmost_col_of_row_pos ⟨ya, hya_le, hya_pos⟩
    have hlen_M : (nonzeroRowEntries n (i - 1)).length = 2 * k + 3 := by
      rw [rowLength_def] at hlen
      omega
    have hidx_lt : k + 1 < (nonzeroRowEntries n (i - 1)).length := by omega
    have hev_mid : (nonzeroRowEntries n (i - 1))[k + 1]'hidx_lt % 2 = 0 := by
      have hget : (nonzeroRowEntries n (i - 1))[k + 1]'hidx_lt =
          intermedConfig n (((i - 1 : ℕ) : ℤ) - (y₀ + (k + 1) : ℕ)) (y₀ + (k + 1) : ℕ) := by
        simp only [hlist, List.getElem_map, List.getElem_range]
      rw [hget]
      have hx_eq : (((i - 1 : ℕ) : ℤ) - (y₀ + (k + 1) : ℕ)) = (y₀ + (k + 1) : ℕ) := by omega
      rw [hx_eq]
      have hev := proposition_4_4_even_centre hn (Nat.cast_nonneg (y₀ + (k + 1)))
      exact Nat.even_iff.mp hev
    have hmod_le := sum_mod_two_le_pred_of_getElem_even hidx_lt hev_mid
    rw [hlen_M] at hmod_le
    have hsq1 : (2 * k + 1 + 1) ^ 2 = 2 * (2 * (k + 1) ^ 2) := by ring
    have hsq2 : (2 * k + 1 + 1 + 1) ^ 2 = 1 + 2 * (2 * (k + 1) ^ 2 + 2 * k + 2) := by ring
    rw [hsq1, hsq2, Nat.mul_div_cancel_left _ (by positivity : 0 < 2),
      Nat.add_mul_div_left 1 _ (by positivity : 0 < 2)]
    simp at hmod_le ⊢
    omega
  · have hev : Even j := Nat.not_odd_iff_even.mp hodd
    rcases hev with ⟨k, rfl⟩
    have hmod_le := sum_mod_two_le_length (nonzeroRowEntries n (i - 1))
    rw [rowLength_def] at hlen
    rw [hlen] at hmod_le
    have hsq1 : (k + k + 1) ^ 2 = 1 + 2 * (2 * k * (k + 1)) := by ring
    have hsq2 : (k + k + 1 + 1) ^ 2 = 2 * (2 * (k + 1) ^ 2) := by ring
    rw [hsq1, hsq2, Nat.add_mul_div_left 1 _ (by positivity : 0 < 2),
      Nat.mul_div_cancel_left _ (by positivity : 0 < 2)]
    have hident : 2 * k * (k + 1) + (2 * k + 2) = 2 * (k + 1) ^ 2 := by ring
    simp
    omega

/-- Non-vacuity witnesses for `Lemma 7.1` and `Proposition 7.2`: in $F_2$, row `2` is
$R(2) = [1, 2, 1]$ and row `3` is $R(1) = [1, 1]$ (`rowLength 2 2 = 3 = 1 + 2`), and in $F_1$,
row `1` is $R(1) = [1, 1]$. -/
theorem nonvacuity_section_7 :
    IsMinimalRowInConfig 2 2 2 ∧
      IsMinimalRowInConfig 1 1 1 ∧
      (1 ≤ 3 ∧ 1 ≤ 1 ∧ IsMinimalRowInConfig 2 3 1 ∧ rowLength 2 2 = 3) := by
  refine ⟨?_, ?_, by decide, by decide, ?_, ?_⟩
  · rw [isMinimalRowInConfig_def, nonzeroRowEntries_eq_stepN]
    decide
  · rw [isMinimalRowInConfig_def, nonzeroRowEntries_eq_stepN]
    decide
  · rw [isMinimalRowInConfig_def, nonzeroRowEntries_eq_stepN]
    decide
  · rw [rowLength_def, nonzeroRowEntries_eq_stepN]
    decide

end NextAndPrevRow

section BottomTriangleStructureAndConjecture

/-- Auxiliary counter accumulating a strictly `+1`-stepping prefix of reversed row lengths. -/
def strictlyStepSuffixAux : ℕ → List ℕ → ℕ
  | _, [] => 0
  | prev, x :: xs => if x = prev + 1 then 1 + strictlyStepSuffixAux x xs else 0

/-- Length of the longest nonempty suffix of `ls` in which each next element is `1` less than the
previous one (`0` on `[]`). -/
def strictlyDecreasingSuffixLen (ls : List ℕ) : ℕ :=
  match ls.reverse with
  | [] => 0
  | last :: rest => 1 + strictlyStepSuffixAux last rest

/-- Number of rows in the bottom triangle of `intermedConfig n` (`Section 7`, L577): the size of
the largest set of rows at the bottom of $F_n$ such that each next row has one fewer nonzero
entry than the previous one. -/
noncomputable def bottomTriangleRows (n : ℕ) : ℕ :=
  strictlyDecreasingSuffixLen ((List.range (firstZeroRow n)).map (rowLength n))

private lemma strictlyStepSuffixAux_le_length (prev : ℕ) (xs : List ℕ) :
    strictlyStepSuffixAux prev xs ≤ xs.length := by
  induction xs generalizing prev with
  | nil =>
    simp [strictlyStepSuffixAux]
  | cons x xs ih =>
    unfold strictlyStepSuffixAux
    split_ifs
    · have h := ih x
      simp
      omega
    · simp

private lemma strictlyStepSuffixAux_getElem {prev : ℕ} {xs : List ℕ} {m : ℕ}
    (hm : m < strictlyStepSuffixAux prev xs) :
    ∃ hlt : m < xs.length, xs[m]'hlt = prev + m + 1 := by
  induction xs generalizing prev m with
  | nil =>
    simp [strictlyStepSuffixAux] at hm
  | cons x xs ih =>
    unfold strictlyStepSuffixAux at hm
    split_ifs at hm with hx
    · cases m with
      | zero =>
        refine ⟨by simp, ?_⟩
        simp [hx]
      | succ m' =>
        obtain ⟨hlt', hval'⟩ := ih (prev := x) (m := m') (by omega)
        refine ⟨by simp [hlt'], ?_⟩
        simp only [List.getElem_cons_succ, hval', hx]
        omega
    · omega

/-- Every row in the bottom triangle of $F_n$ ($n \ge 1$) is a minimal row $R(t)$ (`Section 7`,
L577 & L607): for every $t$ with $1 \le t \le \text{bottomTriangleRows } n$, row
`firstZeroRow n - t` is $R(t)$, ending with $R(1) = [1, 1]$ on `lastNonzeroRow n`. -/
theorem bottomTriangle_consists_of_minimalRows {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ bottomTriangleRows n ∧
      bottomTriangleRows n ≤ firstZeroRow n ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ bottomTriangleRows n →
        IsMinimalRowInConfig n (firstZeroRow n - t) t := by
  set N := firstZeroRow n with hN_def
  have hN_pos : 0 < N := firstZeroRow_pos n
  obtain ⟨_, hlast_entries, hlast_len⟩ := proposition_6_6_even_nonzero_rows hn
  have hlast_eq : lastNonzeroRow n = N - 1 := rfl
  rw [hlast_eq] at hlast_entries hlast_len
  set ls := (List.range N).map (rowLength n) with hls_def
  have hls_len : ls.length = N := by simp [hls_def]
  have hrev_len : ls.reverse.length = N := by simp [hls_len]
  have hrev_nonempty : ls.reverse ≠ [] := by
    intro hnil
    have hl := congrArg List.length hnil
    simp [hls_len] at hl
    omega
  obtain ⟨last_val, rest, hrev_cons⟩ := List.exists_cons_of_ne_nil hrev_nonempty
  have hB_eq : bottomTriangleRows n = 1 + strictlyStepSuffixAux last_val rest := by
    unfold bottomTriangleRows strictlyDecreasingSuffixLen
    rw [← hN_def, ← hls_def, hrev_cons]
  have hrest_len : rest.length = N - 1 := by
    have hl := congrArg List.length hrev_cons
    simp [hls_len] at hl
    omega
  have hB_le_N : bottomTriangleRows n ≤ N := by
    have haux_le := strictlyStepSuffixAux_le_length last_val rest
    omega
  have hrev_get : ∀ k (hk : k < N),
      ls.reverse[k]'(hrev_len.symm ▸ hk) = rowLength n (N - 1 - k) := by
    intro k hk
    rw [List.getElem_reverse]
    simp only [hls_def, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  have hlast_val : last_val = 2 := by
    have h0 := hrev_get 0 hN_pos
    simp only [hrev_cons, List.getElem_cons_zero, Nat.sub_zero] at h0
    rw [h0, hlast_len]
  refine ⟨by omega, hB_le_N, fun t ht1 htB ↦ ?_⟩
  have hlen_t : ∀ s : ℕ, 1 ≤ s → s ≤ bottomTriangleRows n →
      rowLength n (N - s) = s + 1 := by
    intro s hs1 hsB
    by_cases hs_one : s = 1
    · subst hs_one
      exact hlast_len
    · have hm_lt : s - 2 < strictlyStepSuffixAux last_val rest := by omega
      obtain ⟨hlt_r, hval_r⟩ := strictlyStepSuffixAux_getElem hm_lt
      have hs_lt_N : s - 1 < N := by omega
      have hget_s := hrev_get (s - 1) hs_lt_N
      have hidx_eq : N - 1 - (s - 1) = N - s := by omega
      have hcons_get : ls.reverse[s - 1]'(hrev_len.symm ▸ hs_lt_N) = rest[s - 2]'hlt_r := by
        have hs_pred : s - 1 = (s - 2) + 1 := by omega
        simp only [hrev_cons, hs_pred, List.getElem_cons_succ]
      rw [hidx_eq, hcons_get, hval_r, hlast_val] at hget_s
      omega
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, t = d + 1 := ⟨t - 1, by omega⟩
  induction d with
  | zero =>
    unfold IsMinimalRowInConfig
    simp only [Nat.zero_add]
    rw [hlast_entries, minimalRow_one]
  | succ d ih =>
    have hd_min := ih (Nat.le_add_left 1 d) (by omega)
    have hN_gt : d + 2 ≤ N := by omega
    have hi_pos : 1 ≤ N - (d + 1) := by omega
    have hprev_idx : N - (d + 1) - 1 = N - (d + 2) := by omega
    have hlen_prev : rowLength n (N - (d + 1) - 1) = (d + 1) + 2 := by
      rw [hprev_idx]
      exact hlen_t (d + 2) (by omega) htB
    have hstep := proposition_7_2_prev_row hi_pos (Nat.le_add_left 1 d) hd_min hlen_prev
    rw [hprev_idx] at hstep
    exact hstep

/-- `Conjecture 7.3` (L611-613): under the standing assumption $n \ge 1$ (L568), the number of
rows in the bottom triangle of $F_n$ equals the length of the longest row of $F_n$ minus `1`. -/
def BottomTriangleConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → bottomTriangleRows n = maxRowLength n - 1

theorem bottomTriangleRows_eq_of_fzr {n k : ℕ} (h : firstZeroRow n = k)
    (ls : List ℕ) (hls : (List.range k).map (rowLength n) = ls) :
    bottomTriangleRows n = strictlyDecreasingSuffixLen ls := by
  unfold bottomTriangleRows
  rw [h, hls]

/-- Computational verification of `Conjecture 7.3` (L609-613) for $1 \le n \le 9$ (the paper
notes computations up to $n = 12$ on L609): for every $n \in \{1, \dots, 9\}$,
`bottomTriangleRows n = maxRowLength n - 1` (taking values `[1, 2, 3, 4, 5, 6, 7, 9, 12]`). -/
theorem bottomTriangleConjecture_verified_small :
    ∀ n : ℕ, 1 ≤ n → n ≤ 9 → bottomTriangleRows n = maxRowLength n - 1 := by
  have fzr_exact : ∀ n k : ℕ, nonzeroRowEntries n (k - 1) = [1, 1] →
      nonzeroRowEntries n k = [] → 1 ≤ k → firstZeroRow n = k := by
    intro n k hprev hnil hk1
    have hle := firstZeroRow_le_of_nonzeroRowEntries_nil hnil
    have hlt : k - 1 < firstZeroRow n := by
      apply (rowLength_pos_iff_lt_firstZeroRow n (k - 1)).mp
      rw [rowLength_def, hprev]
      decide
    omega
  have hf1 : firstZeroRow 1 = 2 :=
    fzr_exact 1 2 ((nonzeroRowEntries_eq_stepN 1 1).trans (by decide))
      ((nonzeroRowEntries_eq_stepN 1 2).trans (by decide)) (by decide)
  have hf2 : firstZeroRow 2 = 4 :=
    fzr_exact 2 4 ((nonzeroRowEntries_eq_stepN 2 3).trans (by decide))
      ((nonzeroRowEntries_eq_stepN 2 4).trans (by decide)) (by decide)
  have hf3 : firstZeroRow 3 = 6 :=
    fzr_exact 3 6 ((nonzeroRowEntries_eq_stepN 3 5).trans (by decide))
      ((nonzeroRowEntries_eq_stepN 3 6).trans (by decide)) (by decide)
  have hf4 : firstZeroRow 4 = 10 :=
    fzr_exact 4 10 ((nonzeroRowEntries_eq_stepN 4 9).trans (by decide))
      ((nonzeroRowEntries_eq_stepN 4 10).trans (by decide)) (by decide)
  have hf5 : firstZeroRow 5 = 16 :=
    fzr_exact 5 16 ((nonzeroRowEntries_eq_stepN 5 15).trans (by decide))
      ((nonzeroRowEntries_eq_stepN 5 16).trans (by decide)) (by decide)
  have hf6 : firstZeroRow 6 = 24 :=
    fzr_exact 6 24 ((nonzeroRowEntries_eq_stepN 6 23).trans (by decide))
      ((nonzeroRowEntries_eq_stepN 6 24).trans (by decide)) (by decide)
  have hf7 : firstZeroRow 7 = 38 :=
    fzr_exact 7 38 ((nonzeroRowEntries_eq_stepN 7 37).trans (by decide))
      ((nonzeroRowEntries_eq_stepN 7 38).trans (by decide)) (by decide)
  have hr8_30 : nonzeroRowEntries 8 30 = [3, 10, 18, 26, 30, 26, 18, 10, 3] :=
    (nonzeroRowEntries_eq_stepN 8 30).trans (by decide)
  have hf8 : firstZeroRow 8 = 60 := by
    apply fzr_exact 8 60 _ _ (by decide)
    · have h := (nonzeroRowStepN_eq 8 30 29).symm
      rw [hr8_30] at h
      exact h.trans (by decide)
    · have h := (nonzeroRowStepN_eq 8 30 30).symm
      rw [hr8_30] at h
      exact h.trans (by decide)
  have hf9 : firstZeroRow 9 = 92 := by
    have h9 := example_6_row_lengths_nine.1
    rwa [nonzeroRowCount_def] at h9
  have hm_list := example_7_max_row_length_ap.1
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm_list
  rcases hm_list with ⟨_, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9⟩
  have hbt_small : ∀ n k : ℕ, firstZeroRow n = k →
      bottomTriangleRows n = strictlyDecreasingSuffixLen (nonzeroRowLengthsFrom k [2 ^ n]) := by
    intro n k hfk
    apply bottomTriangleRows_eq_of_fzr hfk
    have h := (nonzeroRowLengthsFrom_eq n 0 k).symm
    simpa [nonzeroRowEntries_zero] using h
  have hb1 : bottomTriangleRows 1 = 1 := (hbt_small 1 2 hf1).trans (by decide)
  have hb2 : bottomTriangleRows 2 = 2 := (hbt_small 2 4 hf2).trans (by decide)
  have hb3 : bottomTriangleRows 3 = 3 := (hbt_small 3 6 hf3).trans (by decide)
  have hb4 : bottomTriangleRows 4 = 4 := (hbt_small 4 10 hf4).trans (by decide)
  have hb5 : bottomTriangleRows 5 = 5 := (hbt_small 5 16 hf5).trans (by decide)
  have hb6 : bottomTriangleRows 6 = 6 := (hbt_small 6 24 hf6).trans (by decide)
  have hb7 : bottomTriangleRows 7 = 7 := (hbt_small 7 38 hf7).trans (by decide)
  have hb8 : bottomTriangleRows 8 = 9 := by
    have hls8 : (List.range 60).map (rowLength 8) =
        nonzeroRowLengthsFrom 30 [2 ^ 8] ++
          nonzeroRowLengthsFrom 30 [3, 10, 18, 26, 30, 26, 18, 10, 3] := by
      have h60 : (60 : ℕ) = 30 + 30 := rfl
      rw [h60, List.range_add, List.map_append, List.map_map]
      have hp1 : List.map (rowLength 8) (List.range 30) = nonzeroRowLengthsFrom 30 [2 ^ 8] := by
        have h := (nonzeroRowLengthsFrom_eq 8 0 30).symm
        simpa [nonzeroRowEntries_zero] using h
      have hp2 : List.map (rowLength 8 ∘ fun x ↦ 30 + x) (List.range 30) =
          nonzeroRowLengthsFrom 30 [3, 10, 18, 26, 30, 26, 18, 10, 3] := by
        have h := (nonzeroRowLengthsFrom_eq 8 30 30).symm
        rw [hr8_30] at h
        exact h
      rw [hp1, hp2]
    rw [bottomTriangleRows_eq_of_fzr hf8 _ hls8]
    unfold strictlyDecreasingSuffixLen
    rw [List.reverse_append]
    have hr_tail : (nonzeroRowLengthsFrom 30 [3, 10, 18, 26, 30, 26, 18, 10, 3]).reverse =
        [2, 3, 4, 5, 6, 7, 8, 9, 10, 9] ++
          [10, 9, 10, 9, 10, 9, 10, 9, 10, 9, 10, 9, 10, 9, 10, 9, 10, 9, 10, 9] := by
      decide
    rw [hr_tail]
    simp only [List.cons_append, strictlyStepSuffixAux]
    decide
  have hb9 : bottomTriangleRows 9 = 12 := by
    rw [bottomTriangleRows_eq_of_fzr hf9 _ example_6_row_lengths_nine.2.2.2.2.2]
    unfold strictlyDecreasingSuffixLen
    rw [List.reverse_append]
    have hbot_rev : [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2].reverse =
        [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] := rfl
    have hrect_last : ((List.range 57).map (fun k ↦ if k % 2 = 0 then 12 else 13)).reverse =
        12 :: ((List.range 56).map (fun k ↦ if k % 2 = 0 then 12 else 13)).reverse := by
      rw [List.range_succ, List.map_append, List.reverse_append]
      rfl
    simp only [List.append_assoc]
    rw [List.reverse_append, List.reverse_append, hbot_rev, hrect_last]
    simp only [List.cons_append, strictlyStepSuffixAux]
    decide
  intro n hn1 hn9
  interval_cases n
  · rw [hb1, hm1]
  · rw [hb2, hm2]
  · rw [hb3, hm3]
  · rw [hb4, hm4]
  · rw [hb5, hm5]
  · rw [hb6, hm6]
  · rw [hb7, hm7]
  · rw [hb8, hm8]
  · rw [hb9, hm9]

end BottomTriangleStructureAndConjecture

end Papers.arxiv_2601_09125
