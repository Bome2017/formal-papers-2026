module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gülnaz Boruzanlı Ekinci, Csilla Bujtás,
   Didem Gözüpek, Aslıhan Gür, "S-packing chromatic critical paths and cycles",
   arXiv:2604.02267, https://arxiv.org/abs/2604.02267. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02267.Defs
public import Mathlib.Data.ZMod.Defs

import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Gap-in-`[s_4 + 1, 8]` Lower-Bound Machinery for 4-Colorable Cycles

Structural gap lower bounds for $S$-packing `4`-colorings of cycles `C_n` (`n >= 9`) when
`S 0 = 1`, `2 <= S 1`, `4 <= S 2`, `4 <= S 3`: every cyclic gap between consecutive vertices of
color `3` (1-indexed color `4`) lies in `[S 3 + 1, 8]`, and when `3 <= S 1` a length-`7` gap
cannot be flanked on both sides by length-`8` gaps.

## Main declarations

* `no_four_consecutive_01`: forbids four consecutive vertices colored only in `{0, 1}`.
* `colorPositions`, `cyclicGaps`: sorted occurrences and cyclic gaps of a color class.
* `gap_structure_of_isSPackingColorable_four`, `cycleGraph_colorable_four_sum_gaps`:
  cyclic gaps of color `3` sum to `n`, have length `>= 2`, and lie in `[S 3 + 1, 8]`.
* `no_seven_gap_flanked_by_eight`: rules out a length-`7` gap flanked by two length-`8` gaps
  when `3 <= S 1`.
* `not_isSPackingColorable_cycleGraph_15_four`, `not_isSPackingColorable_cycleGraph_23_four`:
  non-`4`-colorability of `C_{15}` and `C_{23}` when `S 0 = 1`, `3 <= S 1`, `4 <= S 2`, `5 <= S 3`.

## Source correspondence

Structural non-4-colorability engine supporting Tables 1 and 2 (`\\label{tab:smallcases}`,
`\\label{tab:smallcases1}`) and Theorems 4.1–4.2 (`\\label{thm-4.1}`, `\\label{thm-4.2}`) of
`S-critical-A.tex` (`arXiv:2604.02267`).
-/

public section

namespace Papers.arxiv_2604_02267

open SimpleGraph

/-! ### 3. Gap-in-`[s_4 + 1, 8]` Lower-Bound Machinery -/

section GapLowerBounds

open Fin.CommRing

private lemma cycleGraph_shift_lt {n k : ℕ} [NeZero n] {S : PackingSequence}
    {c : Fin n → Fin k} (hc : (cycleGraph n).IsSPackingColoring S c)
    {x : Fin n} {d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n)
    (heq : c x = c (x + (d : Fin n))) :
    S (c x).val < d := by
  have hne : x ≠ x + (d : Fin n) := by
    intro h
    have h0 : (d : Fin n) = 0 := by simpa using congrArg (· - x) h.symm
    have hval := congrArg Fin.val h0
    rw [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt hdn] at hval
    omega
  have hed := (isSPackingColoring_iff_edist.mp hc) hne heq
  rw [edist_cycleGraph] at hed
  have hle : min (x - (x + (d : Fin n))).val ((x + (d : Fin n)) - x).val ≤ d := by
    refine le_trans (min_le_right _ _) ?_
    have hsub : (x + (d : Fin n)) - x = (d : Fin n) := by ring
    rw [hsub, Fin.val_natCast, Nat.mod_eq_of_lt hdn]
  exact lt_of_lt_of_le (Nat.cast_lt.mp hed) hle

private lemma cycleGraph_shift_ne_color {n k : ℕ} [NeZero n] {S : PackingSequence}
    {c : Fin n → Fin k} (hc : (cycleGraph n).IsSPackingColoring S c)
    {x : Fin n} {d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) (hdS : d ≤ S (c x).val) :
    c (x + (d : Fin n)) ≠ c x :=
  fun h ↦ absurd (cycleGraph_shift_lt hc hd1 hdn h.symm) (not_lt_of_ge hdS)

/-- On `cycleGraph n` (`4 ≤ n`), when `S 0 = 1` and `2 ≤ S 1`, an $S$-packing `4`-coloring
cannot assign only colors `{0, 1}` to four consecutive vertices `u, u + 1, u + 2, u + 3`. -/
theorem no_four_consecutive_01 {n : ℕ} [NeZero n] (hn : 4 ≤ n) {S : PackingSequence}
    (_hS0 : S 0 = 1) (hS1 : 2 ≤ S 1) {c : Fin n → Fin 4}
    (hc : (cycleGraph n).IsSPackingColoring S c) (u : Fin n)
    (h0 : c u = 0 ∨ c u = 1) (h1 : c (u + 1) = 0 ∨ c (u + 1) = 1)
    (h2 : c (u + 2) = 0 ∨ c (u + 2) = 1) (h3 : c (u + 3) = 0 ∨ c (u + 3) = 1) :
    False := by
  have hadj : ∀ x : Fin n, c (x + 1) ≠ c x := fun x h ↦ by
    have hlt := cycleGraph_shift_lt hc (x := x) (d := 1) le_rfl (by omega)
      (by simpa using h.symm)
    have hpos := S.pos_apply (c x).val
    omega
  have h01 : c (u + 1) ≠ c u := hadj u
  have h12 : c (u + 2) ≠ c (u + 1) := by
    simpa [add_assoc, show (1 : Fin n) + 1 = 2 by ring] using hadj (u + 1)
  have h23 : c (u + 3) ≠ c (u + 2) := by
    simpa [add_assoc, show (2 : Fin n) + 1 = 3 by ring] using hadj (u + 2)
  have h1dist2 : ∀ x : Fin n, c x = 1 → c (x + 2) ≠ 1 := fun x hx hx2 ↦ by
    have hlt := cycleGraph_shift_lt hc (x := x) (d := 2) (by decide) (by omega)
      (by simpa [hx] using hx2.symm)
    rw [hx, Fin.val_one] at hlt
    omega
  have h02 : ¬ (c u = 1 ∧ c (u + 2) = 1) := fun ⟨a, b⟩ ↦ h1dist2 u a b
  have h13 : ¬ (c (u + 1) = 1 ∧ c (u + 3) = 1) := by
    rintro ⟨a, b⟩
    exact h1dist2 (u + 1) a (by simpa [add_assoc, show (1 : Fin n) + 2 = 3 by ring] using b)
  rcases h0 with p0 | p0 <;> rcases h1 with p1 | p1 <;>
    rcases h2 with p2 | p2 <;> rcases h3 with p3 | p3 <;> simp_all

private lemma exists_two_in_four_of_no_three {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {S : PackingSequence} (hS0 : S 0 = 1) (hS1 : 2 ≤ S 1) {c : Fin n → Fin 4}
    (hc : (cycleGraph n).IsSPackingColoring S c) (u : Fin n)
    (h0 : c u ≠ 3) (h1 : c (u + 1) ≠ 3) (h2 : c (u + 2) ≠ 3) (h3 : c (u + 3) ≠ 3) :
    ∃ t : ℕ, t ≤ 3 ∧ c (u + (t : Fin n)) = 2 := by
  by_contra! hno
  have hc0 : c u = 0 ∨ c u = 1 := by have := hno 0 (by decide); simp at this; omega
  have hc1 : c (u + 1) = 0 ∨ c (u + 1) = 1 := by have := hno 1 (by decide); simp at this; omega
  have hc2 : c (u + 2) = 0 ∨ c (u + 2) = 1 := by have := hno 2 (by decide); simp at this; omega
  have hc3 : c (u + 3) = 0 ∨ c (u + 3) = 1 := by have := hno 3 (by decide); simp at this; omega
  exact no_four_consecutive_01 hn hS0 hS1 hc u hc0 hc1 hc2 hc3

private lemma no_eight_consecutive_without_three {n : ℕ} [NeZero n] (hn : 9 ≤ n)
    {S : PackingSequence} (hS0 : S 0 = 1) (hS1 : 2 ≤ S 1) (hS2 : 4 ≤ S 2)
    {c : Fin n → Fin 4} (hc : (cycleGraph n).IsSPackingColoring S c) (u : Fin n)
    (hno : ∀ k : ℕ, 1 ≤ k → k ≤ 8 → c (u + (k : Fin n)) ≠ 3) : False := by
  obtain ⟨t₁, ht₁, hc₁⟩ := exists_two_in_four_of_no_three (by omega) hS0 hS1 hc (u + 1)
    (hno 1 (by decide) (by decide))
    (by simpa [add_assoc, show (1 : Fin n) + 1 = 2 by ring] using hno 2 (by decide) (by decide))
    (by simpa [add_assoc, show (1 : Fin n) + 2 = 3 by ring] using hno 3 (by decide) (by decide))
    (by simpa [add_assoc, show (1 : Fin n) + 3 = 4 by ring] using hno 4 (by decide) (by decide))
  obtain ⟨t₂, ht₂, hc₂⟩ := exists_two_in_four_of_no_three (by omega) hS0 hS1 hc (u + 5)
    (by simpa using hno 5 (by decide) (by decide))
    (by simpa [add_assoc, show (5 : Fin n) + 1 = 6 by ring] using hno 6 (by decide) (by decide))
    (by simpa [add_assoc, show (5 : Fin n) + 2 = 7 by ring] using hno 7 (by decide) (by decide))
    (by simpa [add_assoc, show (5 : Fin n) + 3 = 8 by ring] using hno 8 (by decide) (by decide))
  let i₁ : ℕ := 1 + t₁
  let i₂ : ℕ := 5 + t₂
  have hc₁' : c (u + (i₁ : Fin n)) = 2 := by
    simpa [i₁, Nat.cast_add, add_assoc] using hc₁
  have hc₂' : c (u + (i₂ : Fin n)) = 2 := by
    simpa [i₂, Nat.cast_add, add_assoc] using hc₂
  have hi_diff : i₁ < i₂ := by omega
  have h5 : 5 ≤ i₂ - i₁ := by
    by_contra! hle4
    have hshift : u + (i₂ : Fin n) = (u + (i₁ : Fin n)) + ((i₂ - i₁ : ℕ) : Fin n) := by
      have hcast : (i₂ : Fin n) = (i₁ : Fin n) + ((i₂ - i₁ : ℕ) : Fin n) := by
        rw [← Nat.cast_add, show i₁ + (i₂ - i₁) = i₂ by omega]
      rw [hcast, add_assoc]
    have hne := cycleGraph_shift_ne_color hc (x := u + (i₁ : Fin n)) (d := i₂ - i₁)
      (by omega) (by omega) (by rw [hc₁', Fin.val_two]; omega)
    rw [← hshift, hc₁', hc₂'] at hne
    exact hne rfl
  have hno_mid : ∀ s : ℕ, s ≤ 3 →
      c ((u + ((i₁ + 1 : ℕ) : Fin n)) + (s : Fin n)) = 0 ∨
        c ((u + ((i₁ + 1 : ℕ) : Fin n)) + (s : Fin n)) = 1 := by
    intro s hs
    have hk_range : 1 ≤ i₁ + 1 + s ∧ i₁ + 1 + s ≤ 8 := by omega
    have hne3 : c ((u + ((i₁ + 1 : ℕ) : Fin n)) + (s : Fin n)) ≠ 3 := by
      have hsh : (u + ((i₁ + 1 : ℕ) : Fin n)) + (s : Fin n) = u + ((i₁ + 1 + s : ℕ) : Fin n) := by
        push_cast; ring
      rw [hsh]
      exact hno (i₁ + 1 + s) hk_range.1 hk_range.2
    have hne2 : c ((u + ((i₁ + 1 : ℕ) : Fin n)) + (s : Fin n)) ≠ 2 := by
      have hsh : (u + ((i₁ + 1 : ℕ) : Fin n)) + (s : Fin n) =
          (u + (i₁ : Fin n)) + ((1 + s : ℕ) : Fin n) := by push_cast; ring
      rw [hsh, ← hc₁']
      exact cycleGraph_shift_ne_color hc (by omega) (by omega) (by rw [hc₁', Fin.val_two]; omega)
    omega
  exact no_four_consecutive_01 (by omega) hS0 hS1 hc (u + ((i₁ + 1 : ℕ) : Fin n))
    (by simpa using hno_mid 0 (by decide)) (by simpa using hno_mid 1 (by decide))
    (by simpa using hno_mid 2 (by decide)) (by simpa using hno_mid 3 (by decide))

/-- Ordered list of `0`-based indices `< n` where `c : Fin n → Fin k` takes color `col`. -/
def colorPositions {n k : ℕ} (c : Fin n → Fin k) (col : Fin k) : List ℕ :=
  (List.range n).filter fun i ↦ if hi : i < n then decide (c ⟨i, hi⟩ = col) else false

/-- Definitional expansion of `colorPositions`. -/
theorem colorPositions_def {n k : ℕ} (c : Fin n → Fin k) (col : Fin k) :
    colorPositions c col =
      (List.range n).filter fun i ↦ if hi : i < n then decide (c ⟨i, hi⟩ = col) else false := by
  rfl

/-- Membership characterization for `colorPositions`. -/
@[simp, grind =]
theorem mem_colorPositions {n k : ℕ} {c : Fin n → Fin k} {col : Fin k} {x : ℕ} :
    x ∈ colorPositions c col ↔ ∃ hx : x < n, c ⟨x, hx⟩ = col := by
  simp only [colorPositions, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hx, hpx⟩
    simp only [hx, ↓reduceDIte, decide_eq_true_eq] at hpx
    exact ⟨hx, hpx⟩
  · rintro ⟨hx, hcx⟩
    exact ⟨hx, dite_eq_iff.mpr (Or.inl ⟨hx, by simpa using hcx⟩)⟩

/-- Cyclic gaps between consecutive elements of an ordered index list `L` on `Fin n`,
including the wrap-around gap `n + L[0] - L.getLast`. -/
def cyclicGaps (n : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
    List.zipWith (fun a b ↦ b - a) (x :: xs) xs ++
      [n + x - (x :: xs).getLast (List.cons_ne_nil x xs)]

/-- Definitional expansion of `cyclicGaps` on `[]`. -/
@[simp]
theorem cyclicGaps_nil (n : ℕ) : cyclicGaps n [] = [] := by rfl

/-- Definitional expansion of `cyclicGaps` on `x :: xs`. -/
@[simp]
theorem cyclicGaps_cons (n x : ℕ) (xs : List ℕ) :
    cyclicGaps n (x :: xs) =
      List.zipWith (fun a b ↦ b - a) (x :: xs) xs ++
        [n + x - (x :: xs).getLast (List.cons_ne_nil x xs)] := by
  rfl

private lemma zipWith_sub_sum_add :
    ∀ (x : ℕ) (xs : List ℕ), (x :: xs).Pairwise (· < ·) →
      (List.zipWith (fun a b ↦ b - a) (x :: xs) xs).sum + x =
        (x :: xs).getLast (List.cons_ne_nil x xs)
  | x, [], _ => by simp
  | x, y :: ts, hp => by
    rw [List.pairwise_cons] at hp
    have hxy : x < y := hp.1 y (by simp)
    have ih := zipWith_sub_sum_add y ts hp.2
    simp only [List.zipWith_cons_cons, List.sum_cons, List.getLast_cons (List.cons_ne_nil y ts)]
    omega

private lemma mem_zipWith_sub_iff {L : List ℕ} {d : ℕ} :
    ∀ {x : ℕ} {xs : List ℕ}, L = x :: xs →
      (d ∈ List.zipWith (fun a b ↦ b - a) (x :: xs) xs ↔
        ∃ r : ℕ, ∃ hr : r + 1 < L.length, d = L[r + 1] - L[r])
  | x, [], hL => by subst hL; simp
  | x, y :: ts, hL => by
    subst hL
    have ih := mem_zipWith_sub_iff (L := y :: ts) (d := d) (x := y) (xs := ts) rfl
    simp only [List.zipWith_cons_cons, List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact ⟨0, by simp, by simp⟩
      · obtain ⟨r, hr, rfl⟩ := ih.mp h
        exact ⟨r + 1, by simpa using hr, by simp⟩
    · rintro ⟨r, hr, rfl⟩
      cases r with
      | zero => exact Or.inl (by simp)
      | succ r => exact Or.inr (ih.mpr ⟨r, by simpa using hr, by simp⟩)

private lemma not_mem_strict_between_pairwise {L : List ℕ} (hp : L.Pairwise (· < ·))
    {r : ℕ} (hr : r + 1 < L.length) {y : ℕ} (hy1 : L[r] < y) (hy2 : y < L[r + 1]) :
    y ∉ L := by
  intro hmem
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
  rcases lt_trichotomy k r with hkr | rfl | hkr
  · have hlt := List.pairwise_iff_getElem.mp hp k r hk (by omega) hkr
    exact absurd (lt_trans hy1 hlt) (lt_irrefl _)
  · exact absurd hy1 (lt_irrefl _)
  · have hle : r + 1 ≤ k := hkr
    rcases eq_or_lt_of_le hle with rfl | hkgt
    · exact absurd hy2 (lt_irrefl _)
    · have hlt := List.pairwise_iff_getElem.mp hp (r + 1) k hr hk hkgt
      exact absurd (lt_trans hlt hy2) (lt_irrefl _)

/-- Gap-in-`[s_4 + 1, 8]` theorem: for `9 ≤ n`, `S 0 = 1`, `2 ≤ S 1`, `4 ≤ S 2`, `4 ≤ S 3`,
and any $S$-packing `4`-coloring `c` of `cycleGraph n`, `colorPositions c 3` has length `≥ 2`,
and the cyclic gaps `cyclicGaps n (colorPositions c 3)` sum to `n` with every gap `d` in
`[S 3 + 1, 8]`. -/
theorem gap_structure_of_isSPackingColorable_four {n : ℕ} (hn : 9 ≤ n) {S : PackingSequence}
    (hS0 : S 0 = 1) (hS1 : 2 ≤ S 1) (hS2 : 4 ≤ S 2) (_hS3 : 4 ≤ S 3)
    {c : Fin n → Fin 4} (hc : (cycleGraph n).IsSPackingColoring S c) :
    2 ≤ (colorPositions c 3).length ∧
      (colorPositions c 3).Pairwise (· < ·) ∧
      (cyclicGaps n (colorPositions c 3)).sum = n ∧
      ∀ d ∈ cyclicGaps n (colorPositions c 3), S 3 + 1 ≤ d ∧ d ≤ 8 := by
  have : NeZero n := ⟨by omega⟩
  let pos3 := colorPositions c 3
  have hp : pos3.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hpos_ne3 : ∀ v : Fin n, v.val ∉ pos3 → c v ≠ 3 := by
    intro v hv h3
    exact hv (mem_colorPositions.mpr ⟨v.isLt, by simpa using h3⟩)
  have h2 : 2 ≤ pos3.length := by
    by_contra! hlt2
    rcases (by omega : pos3.length = 0 ∨ pos3.length = 1) with h0 | h1
    · have hnil : pos3 = [] := List.eq_nil_of_length_eq_zero h0
      refine no_eight_consecutive_without_three hn hS0 hS1 hS2 hc ⟨0, by omega⟩ fun k hk1 hk8 ↦ ?_
      apply hpos_ne3
      rw [hnil]
      simp
    · obtain ⟨p, hp_eq⟩ := List.length_eq_one_iff.mp h1
      have hpmem : p ∈ pos3 := by rw [hp_eq]; simp
      obtain ⟨hp_lt, hcp⟩ := mem_colorPositions.mp hpmem
      let u : Fin n := ⟨p, hp_lt⟩
      have hno3 : ∀ k : ℕ, 1 ≤ k → k ≤ 8 → c (u + (k : Fin n)) ≠ 3 := by
        intro k hk1 hk8 heq3
        have hmem := mem_colorPositions.mpr ⟨(u + (k : Fin n)).isLt, by simpa using heq3⟩
        change (u + (k : Fin n)).val ∈ pos3 at hmem
        rw [hp_eq, List.mem_singleton] at hmem
        have hfin : u + (k : Fin n) = u := Fin.ext hmem
        have hk0 : (k : Fin n) = 0 := by simpa using congrArg (· - u) hfin
        have hval := congrArg Fin.val hk0
        rw [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
        omega
      by_cases hn10 : 10 ≤ n
      · exact no_eight_consecutive_without_three hn hS0 hS1 hS2 hc u hno3
      · have hn9 : n = 9 := by omega
        subst hn9
        obtain ⟨t₁, ht₁, hc₁⟩ := exists_two_in_four_of_no_three (by decide) hS0 hS1 hc (u + 1)
          (hno3 1 (by decide) (by decide))
          (by simpa [add_assoc, show (1 : Fin 9) + 1 =
            2 by ring] using hno3 2 (by decide) (by decide))
          (by simpa [add_assoc, show (1 : Fin 9) + 2 =
            3 by ring] using hno3 3 (by decide) (by decide))
          (by simpa [add_assoc, show (1 : Fin 9) + 3 =
            4 by ring] using hno3 4 (by decide) (by decide))
        obtain ⟨t₂, ht₂, hc₂⟩ := exists_two_in_four_of_no_three (by decide) hS0 hS1 hc (u + 5)
          (by simpa using hno3 5 (by decide) (by decide))
          (by simpa [add_assoc, show (5 : Fin 9) + 1 =
            6 by ring] using hno3 6 (by decide) (by decide))
          (by simpa [add_assoc, show (5 : Fin 9) + 2 =
            7 by ring] using hno3 7 (by decide) (by decide))
          (by simpa [add_assoc, show (5 : Fin 9) + 3 =
            8 by ring] using hno3 8 (by decide) (by decide))
        let i₁ := 1 + t₁
        let i₂ := 5 + t₂
        have hc₁' : c (u + (i₁ : Fin 9)) = 2 := by simpa [i₁, Nat.cast_add, add_assoc] using hc₁
        have hc₂' : c (u + (i₂ : Fin 9)) = 2 := by simpa [i₂, Nat.cast_add, add_assoc] using hc₂
        by_cases hdiff : i₂ - i₁ ≤ 4
        · have hsh : u + (i₂ : Fin 9) = (u + (i₁ : Fin 9)) + ((i₂ - i₁ : ℕ) : Fin 9) := by
            have hcast : (i₂ : Fin 9) = (i₁ : Fin 9) + ((i₂ - i₁ : ℕ) : Fin 9) := by
              rw [← Nat.cast_add, show i₁ + (i₂ - i₁) = i₂ by omega]
            rw [hcast, add_assoc]
          have hne := cycleGraph_shift_ne_color hc (x := u + (i₁ : Fin 9)) (d := i₂ - i₁)
            (by omega) (by omega) (by rw [hc₁', Fin.val_two]; omega)
          rw [← hsh, hc₁', hc₂'] at hne
          exact hne rfl
        · have hle4 : 9 - (i₂ - i₁) ≤ 4 := by omega
          have hsh : u + (i₁ : Fin 9) = (u + (i₂ : Fin 9)) + ((9 - (i₂ - i₁) : ℕ) : Fin 9) := by
            have h9 : ((9 : ℕ) : Fin 9) = 0 := Fin.natCast_self 9
            have hcast : ((i₁ + 9 : ℕ) : Fin 9) = ((i₂ + (9 - (i₂ - i₁)) : ℕ) : Fin 9) :=
              congrArg Nat.cast (by omega : i₁ + 9 = i₂ + (9 - (i₂ - i₁)))
            calc u + (i₁ : Fin 9) = u + (i₁ : Fin 9) + ((9 : ℕ) : Fin 9) := by rw [h9, add_zero]
              _ = u + ((i₁ + 9 : ℕ) : Fin 9) := by push_cast; ring
              _ = u + ((i₂ + (9 - (i₂ - i₁)) : ℕ) : Fin 9) := by rw [hcast]
              _ = (u + (i₂ : Fin 9)) + ((9 - (i₂ - i₁) : ℕ) : Fin 9) := by push_cast; ring
          have hne := cycleGraph_shift_ne_color hc (x := u + (i₂ : Fin 9)) (d := 9 - (i₂ - i₁))
            (by omega) (by omega) (by rw [hc₂', Fin.val_two]; omega)
          rw [← hsh, hc₁', hc₂'] at hne
          exact hne rfl
  obtain ⟨x₀, xs, hxs⟩ := List.exists_cons_of_ne_nil (by intro h; simp [h] at h2 : pos3 ≠ [])
  have hsum : (cyclicGaps n pos3).sum = n := by
    rw [hxs, cyclicGaps_cons, List.sum_append, List.sum_singleton]
    have hzip := zipWith_sub_sum_add x₀ xs (hxs ▸ hp)
    have hlast_mem : (x₀ :: xs).getLast (List.cons_ne_nil x₀ xs) ∈ pos3 := by
      rw [hxs]; exact List.getLast_mem _
    obtain ⟨hl_lt, _⟩ := mem_colorPositions.mp hlast_mem
    have hx0_le : x₀ ≤ (x₀ :: xs).getLast (List.cons_ne_nil x₀ xs) := by
      have hp' := hxs ▸ hp
      rw [List.getLast_eq_getElem]
      cases xs with
      | nil => simp
      | cons y ts =>
        exact le_of_lt (List.pairwise_iff_getElem.mp hp' 0 ((x₀ :: y :: ts).length - 1)
          (by simp) (by simp) (by simp))
    omega
  refine ⟨h2, hp, hsum, fun d hd ↦ ?_⟩
  change d ∈ cyclicGaps n pos3 at hd
  rw [hxs, cyclicGaps_cons, List.mem_append, List.mem_singleton] at hd
  have hc_lt := isSPackingColoring_cycleGraph_lt_iff.mp hc
  rcases hd with hzip | rfl
  · obtain ⟨r, hr, rfl⟩ := (mem_zipWith_sub_iff hxs).mp hzip
    obtain ⟨hxr, hcr⟩ := mem_colorPositions.mp (List.getElem_mem (by omega : r < pos3.length))
    obtain ⟨hxs', hcs'⟩ := mem_colorPositions.mp (List.getElem_mem hr)
    have hlt_nat : pos3[r] < pos3[r + 1] :=
      List.pairwise_iff_getElem.mp hp r (r + 1) (by omega) hr (Nat.lt_succ_self r)
    have hlt_fin : (⟨pos3[r], hxr⟩ : Fin n) < ⟨pos3[r + 1], hxs'⟩ := Fin.lt_def.mpr hlt_nat
    have hdist : S 3 < pos3[r + 1] - pos3[r] := by
      simpa [hcr] using lt_of_lt_of_le (hc_lt _ _ hlt_fin (by rw [hcr, hcs'])) (min_le_left _ _)
    refine ⟨by omega, ?_⟩
    by_contra! h9
    refine no_eight_consecutive_without_three hn hS0 hS1 hS2 hc ⟨pos3[r],
      hxr⟩ fun k hk1 hk8 heq3 ↦ ?_
    have hval : (⟨pos3[r], hxr⟩ + (k : Fin n)).val = pos3[r] + k := by
      rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : k < n)]
      exact Nat.mod_eq_of_lt (by omega : pos3[r] + k < n)
    have hmem := mem_colorPositions.mpr ⟨(⟨pos3[r], hxr⟩ + (k : Fin n)).isLt, by simpa using heq3⟩
    rw [hval] at hmem
    exact not_mem_strict_between_pairwise hp hr (by omega) (by omega) hmem
  · have hlast_eq : (x₀ :: xs).getLast (List.cons_ne_nil x₀ xs) = pos3[pos3.length - 1] := by
      have : (x₀ :: xs).getLast (List.cons_ne_nil x₀ xs) =
          (x₀ :: xs)[(x₀ :: xs).length - 1] := List.getLast_eq_getElem _
      simpa [hxs] using this
    have hx0_eq : x₀ = pos3[0] := by simp [hxs]
    rw [hlast_eq, hx0_eq]
    obtain ⟨hx0, hc0⟩ := mem_colorPositions.mp (List.getElem_mem (by omega : 0 < pos3.length))
    obtain ⟨hxl, hcl⟩ :=
      mem_colorPositions.mp (List.getElem_mem (by omega : pos3.length - 1 < pos3.length))
    have hlt_nat : pos3[0] < pos3[pos3.length - 1] :=
      List.pairwise_iff_getElem.mp hp 0 (pos3.length - 1) (by omega) (by omega) (by omega)
    have hlt_fin : (⟨pos3[0], hx0⟩ : Fin n) < ⟨pos3[pos3.length - 1], hxl⟩ := Fin.lt_def.mpr hlt_nat
    have hdist : S 3 < n - (pos3[pos3.length - 1] - pos3[0]) := by
      simpa [hc0] using lt_of_lt_of_le (hc_lt _ _ hlt_fin (by rw [hc0, hcl])) (min_le_right _ _)
    refine ⟨by omega, ?_⟩
    by_contra! h9
    refine no_eight_consecutive_without_three hn hS0 hS1 hS2 hc ⟨pos3[pos3.length - 1], hxl⟩
      fun k hk1 hk8 heq3 ↦ ?_
    have hmem := mem_colorPositions.mpr
      ⟨(⟨pos3[pos3.length - 1], hxl⟩ + (k : Fin n)).isLt, by simpa using heq3⟩
    have hval_cases : pos3[pos3.length - 1] + k < n ∨
        (n ≤ pos3[pos3.length - 1] + k ∧ pos3[pos3.length - 1] + k - n < pos3[0]) := by omega
    rcases hval_cases with hlt_n | ⟨hge_n, hlt_x0⟩
    · have hval : (⟨pos3[pos3.length - 1], hxl⟩ + (k : Fin n)).val = pos3[pos3.length - 1] + k := by
        rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : k < n)]
        exact Nat.mod_eq_of_lt hlt_n
      rw [hval] at hmem
      change pos3[pos3.length - 1] + k ∈ pos3 at hmem
      obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp hmem
      have hle_last := List.pairwise_iff_getElem.mp hp
      rcases lt_or_eq_of_le (by omega : m ≤ pos3.length - 1) with hml | rfl
      · exact absurd (lt_trans (hle_last m (pos3.length - 1) hm (by omega) hml)
          (by omega : pos3[pos3.length - 1] < pos3[m])) (lt_irrefl _)
      · omega
    · have hval : (⟨pos3[pos3.length - 1], hxl⟩ + (k : Fin n)).val =
          pos3[pos3.length - 1] + k - n := by
        rw [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : k < n)]
        dsimp
        rw [Nat.mod_eq_sub_mod hge_n,
          Nat.mod_eq_of_lt (by omega : pos3[pos3.length - 1] + k - n < n)]
      rw [hval] at hmem
      change pos3[pos3.length - 1] + k - n ∈ pos3 at hmem
      obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp hmem
      rcases (by omega : m = 0 ∨ 0 < m) with rfl | hm_pos
      · omega
      · have h0m := List.pairwise_iff_getElem.mp hp 0 m (by omega) hm hm_pos
        omega

/-- Sum-of-gaps corollary: if `9 ≤ n`, `S 0 = 1`, `2 ≤ S 1`, `4 ≤ S 2`, `4 ≤ S 3`, and
`cycleGraph n` is $S$-packing `4`-colorable, then `n` is a sum of at least two integers in
`[S 3 + 1, 8]`. -/
theorem cycleGraph_colorable_four_sum_gaps {n : ℕ} (hn : 9 ≤ n) {S : PackingSequence}
    (hS0 : S 0 = 1) (hS1 : 2 ≤ S 1) (hS2 : 4 ≤ S 2) (hS3 : 4 ≤ S 3)
    (hcol : (cycleGraph n).IsSPackingColorable S 4) :
    ∃ gs : List ℕ, 2 ≤ gs.length ∧ gs.sum = n ∧ ∀ d ∈ gs, S 3 + 1 ≤ d ∧ d ≤ 8 := by
  obtain ⟨c, hc⟩ := isSPackingColorable_iff.mp hcol
  obtain ⟨h2, _, hsum, hbd⟩ := gap_structure_of_isSPackingColorable_four hn hS0 hS1 hS2 hS3 hc
  refine ⟨cyclicGaps n (colorPositions c 3), ?_, hsum, hbd⟩
  cases hpos : colorPositions c 3 with
  | nil => simp [hpos] at h2
  | cons x xs =>
    rw [hpos] at h2
    simp only [cyclicGaps_cons, List.length_append, List.length_zipWith, List.length_cons] at h2 ⊢
    omega

private lemma three_consecutive_01_middle_one {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {S : PackingSequence} (_hS0 : S 0 = 1) (hS1 : 3 ≤ S 1) {c : Fin n → Fin 4}
    (hc : (cycleGraph n).IsSPackingColoring S c) (x : Fin n)
    (h0 : c x = 0 ∨ c x = 1) (h1 : c (x + 1) = 0 ∨ c (x + 1) = 1)
    (h2 : c (x + 2) = 0 ∨ c (x + 2) = 1) :
    c x = 0 ∧ c (x + 1) = 1 ∧ c (x + 2) = 0 := by
  have h01 : c (x + 1) ≠ c x := fun h ↦ by
    have := cycleGraph_shift_lt hc (x := x) (d := 1) le_rfl (by omega) (by simpa using h.symm)
    have := S.pos_apply (c x).val
    omega
  have h12 : c (x + 2) ≠ c (x + 1) := fun h ↦ by
    have := cycleGraph_shift_lt hc (x := x + 1) (d := 1) le_rfl (by omega)
      (by simpa [add_assoc, show (1 : Fin n) + 1 = 2 by ring] using h.symm)
    have := S.pos_apply (c (x + 1)).val
    omega
  have h02 : ¬ (c x = 1 ∧ c (x + 2) = 1) := by
    rintro ⟨ha, hb⟩
    have := cycleGraph_shift_lt hc (x := x) (d := 2) (by decide) (by omega)
      (by simpa [ha] using hb.symm)
    rw [ha, Fin.val_one] at this
    omega
  rcases h0 with p0 | p0 <;> rcases h1 with p1 | p1 <;> rcases h2 with p2 | p2 <;> simp_all

private lemma eight_gap_forced_colors {n : ℕ} [NeZero n] (hn : 9 ≤ n)
    {S : PackingSequence} (hS0 : S 0 = 1) (hS1 : 3 ≤ S 1) (hS2 : 4 ≤ S 2)
    {c : Fin n → Fin 4} (hc : (cycleGraph n).IsSPackingColoring S c) (w : Fin n)
    (hno : ∀ k : ℕ, 1 ≤ k → k ≤ 7 → c (w + (k : Fin n)) ≠ 3) :
    c (w + 2) = 1 ∧ c (w + 4) = 2 ∧ c (w + 6) = 1 := by
  have hS1' : 2 ≤ S 1 := by omega
  have hw4 : c (w + 4) = 2 := by
    by_contra hne
    obtain ⟨t₁, ht₁, hc₁⟩ := exists_two_in_four_of_no_three (by omega) hS0 hS1' hc (w + 1)
      (hno 1 (by decide) (by decide))
      (by simpa [add_assoc, show (1 : Fin n) + 1 = 2 by ring] using hno 2 (by decide) (by decide))
      (by simpa [add_assoc, show (1 : Fin n) + 2 = 3 by ring] using hno 3 (by decide) (by decide))
      (by simpa [add_assoc, show (1 : Fin n) + 3 = 4 by ring] using hno 4 (by decide) (by decide))
    obtain ⟨t₂, ht₂, hc₂⟩ := exists_two_in_four_of_no_three (by omega) hS0 hS1' hc (w + 4)
      (hno 4 (by decide) (by decide))
      (by simpa [add_assoc, show (4 : Fin n) + 1 = 5 by ring] using hno 5 (by decide) (by decide))
      (by simpa [add_assoc, show (4 : Fin n) + 2 = 6 by ring] using hno 6 (by decide) (by decide))
      (by simpa [add_assoc, show (4 : Fin n) + 3 = 7 by ring] using hno 7 (by decide) (by decide))
    let i₁ := 1 + t₁
    let i₂ := 4 + t₂
    have hi₁ : i₁ ≤ 3 := by
      by_contra! h; have : t₁ = 3 := by omega
      subst this; exact hne (by simpa [add_assoc, show (1 : Fin n) + 3 = 4 by ring] using hc₁)
    have hi₂ : 5 ≤ i₂ := by
      by_contra! h; have : t₂ = 0 := by omega
      subst this; exact hne (by simpa using hc₂)
    have hc₁' : c (w + (i₁ : Fin n)) = 2 := by simpa [i₁, Nat.cast_add, add_assoc] using hc₁
    have hc₂' : c (w + (i₂ : Fin n)) = 2 := by simpa [i₂, Nat.cast_add, add_assoc] using hc₂
    have h5 : 5 ≤ i₂ - i₁ := by
      by_contra! hle
      have hsh : w + (i₂ : Fin n) = (w + (i₁ : Fin n)) + ((i₂ - i₁ : ℕ) : Fin n) := by
        have hcast : (i₂ : Fin n) = (i₁ : Fin n) + ((i₂ - i₁ : ℕ) : Fin n) := by
          rw [← Nat.cast_add, show i₁ + (i₂ - i₁) = i₂ by omega]
        rw [hcast, add_assoc]
      have hne' := cycleGraph_shift_ne_color hc (x := w + (i₁ : Fin n)) (d := i₂ - i₁)
        (by omega) (by omega) (by rw [hc₁', Fin.val_two]; omega)
      rw [← hsh, hc₁', hc₂'] at hne'
      exact hne' rfl
    have hno_mid : ∀ s : ℕ, s ≤ 3 →
        c ((w + ((i₁ + 1 : ℕ) : Fin n)) + (s : Fin n)) = 0 ∨
          c ((w + ((i₁ + 1 : ℕ) : Fin n)) + (s : Fin n)) = 1 := by
      intro s hs
      have hne3 : c ((w + ((i₁ + 1 : ℕ) : Fin n)) + (s : Fin n)) ≠ 3 := by
        have hsh : (w + ((i₁ + 1 : ℕ) : Fin n)) + (s : Fin n) = w + ((i₁ + 1 + s : ℕ) : Fin n) :=
          by push_cast; ring
        rw [hsh]; exact hno (i₁ + 1 + s) (by omega) (by omega)
      have hne2 : c ((w + ((i₁ + 1 : ℕ) : Fin n)) + (s : Fin n)) ≠ 2 := by
        have hsh : (w + ((i₁ + 1 : ℕ) : Fin n)) + (s : Fin n) =
            (w + (i₁ : Fin n)) + ((1 + s : ℕ) : Fin n) := by push_cast; ring
        rw [hsh, ← hc₁']
        exact cycleGraph_shift_ne_color hc (by omega) (by omega) (by rw [hc₁', Fin.val_two]; omega)
      omega
    exact no_four_consecutive_01 (by omega) hS0 hS1' hc (w + ((i₁ + 1 : ℕ) : Fin n))
      (by simpa using hno_mid 0 (by decide)) (by simpa using hno_mid 1 (by decide))
      (by simpa using hno_mid 2 (by decide)) (by simpa using hno_mid 3 (by decide))
  have h01_k : ∀ k : ℕ, 1 ≤ k → k ≤ 7 → k ≠ 4 →
      c (w + (k : Fin n)) = 0 ∨ c (w + (k : Fin n)) = 1 := by
    intro k hk1 hk7 hk4
    have hne3 := hno k hk1 hk7
    have hne2 : c (w + (k : Fin n)) ≠ 2 := by
      rcases lt_or_gt_of_ne hk4 with hlt | hgt
      · have hsh : w + 4 = (w + (k : Fin n)) + ((4 - k : ℕ) : Fin n) := by
          have : 4 = k + (4 - k) := by omega
          calc w + 4 = w + ((4 : ℕ) : Fin n) := by norm_cast
            _ = w + ((k + (4 - k) : ℕ) : Fin n) := by rw [← this]
            _ = (w + (k : Fin n)) + ((4 - k : ℕ) : Fin n) := by push_cast; ring
        intro hc2
        have hne' := cycleGraph_shift_ne_color hc (x := w + (k : Fin n)) (d := 4 - k)
          (by omega) (by omega) (by rw [hc2, Fin.val_two]; omega)
        exact hne' (by rw [← hsh, hw4, hc2])
      · have hsh : w + (k : Fin n) = (w + 4) + ((k - 4 : ℕ) : Fin n) := by
          have : k = 4 + (k - 4) := by omega
          calc w + (k : Fin n) = w + ((4 + (k - 4) : ℕ) : Fin n) := by rw [← this]
            _ = (w + 4) + ((k - 4 : ℕ) : Fin n) := by push_cast; ring
        rw [hsh, ← hw4]
        exact cycleGraph_shift_ne_color hc (by omega) (by omega) (by rw [hw4, Fin.val_two]; omega)
    omega
  have h123 := three_consecutive_01_middle_one (by omega) hS0 hS1 hc (w + 1)
    (h01_k 1 (by decide) (by decide) (by decide))
    (by simpa [add_assoc, show (1 : Fin n) + 1 = 2 by ring] using
      h01_k 2 (by decide) (by decide) (by decide))
    (by simpa [add_assoc, show (1 : Fin n) + 2 = 3 by ring] using
      h01_k 3 (by decide) (by decide) (by decide))
  have h567 := three_consecutive_01_middle_one (by omega) hS0 hS1 hc (w + 5)
    (h01_k 5 (by decide) (by decide) (by decide))
    (by simpa [add_assoc, show (5 : Fin n) + 1 = 6 by ring] using
      h01_k 6 (by decide) (by decide) (by decide))
    (by simpa [add_assoc, show (5 : Fin n) + 2 = 7 by ring] using
      h01_k 7 (by decide) (by decide) (by decide))
  refine ⟨?_, hw4, ?_⟩
  · simpa [add_assoc, show (1 : Fin n) + 1 = 2 by ring] using h123.2.1
  · simpa [add_assoc, show (5 : Fin n) + 1 = 6 by ring] using h567.2.1

/-- Impossibility of a length-`7` gap flanked on both sides by length-`8` gaps when `15 ≤ n`,
`S 0 = 1`, `3 ≤ S 1`, `4 ≤ S 2`, and `4 ≤ S 3`. -/
theorem no_seven_gap_flanked_by_eight {n : ℕ} [NeZero n] (hn : 15 ≤ n) {S : PackingSequence}
    (hS0 : S 0 = 1) (hS1 : 3 ≤ S 1) (hS2 : 4 ≤ S 2) (_hS3 : 4 ≤ S 3)
    {c : Fin n → Fin 4} (hc : (cycleGraph n).IsSPackingColoring S c) (u : Fin n)
    (hleft : ∀ k : ℕ, 1 ≤ k → k ≤ 7 → c (u - (k : Fin n)) ≠ 3)
    (hmid : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → c (u + (k : Fin n)) ≠ 3)
    (hright : ∀ k : ℕ, 8 ≤ k → k ≤ 14 → c (u + (k : Fin n)) ≠ 3) : False := by
  have hS1' : 2 ≤ S 1 := by omega
  have hleft_shift : ∀ k : ℕ, 1 ≤ k → k ≤ 7 → c ((u - 8) + (k : Fin n)) ≠ 3 := by
    intro k hk1 hk7
    have hsh : (u - 8) + (k : Fin n) = u - ((8 - k : ℕ) : Fin n) := by
      have h8 : (8 : Fin n) = (k : Fin n) + ((8 - k : ℕ) : Fin n) := by
        rw [← Nat.cast_add, show k + (8 - k) = 8 by omega]
        simp
      rw [h8]; ring
    rw [hsh]
    exact hleft (8 - k) (by omega) (by omega)
  have hl := eight_gap_forced_colors (by omega) hS0 hS1 hS2 hc (u - 8) hleft_shift
  have hright_shift : ∀ k : ℕ, 1 ≤ k → k ≤ 7 → c ((u + 7) + (k : Fin n)) ≠ 3 := by
    intro k hk1 hk7
    have hsh : (u + 7) + (k : Fin n) = u + ((7 + k : ℕ) : Fin n) := by push_cast; ring
    rw [hsh]
    exact hright (7 + k) (by omega) (by omega)
  have hr := eight_gap_forced_colors (by omega) hS0 hS1 hS2 hc (u + 7) hright_shift
  have hc_m2 : c (u - 2) = 1 := by
    have hsh : u - 2 = (u - 8) + 6 := by ring
    rw [hsh]; exact hl.2.2
  have hc_p9 : c (u + 9) = 1 := by
    have hsh : u + 9 = (u + 7) + 2 := by ring
    rw [hsh]; exact hr.1
  have hc1_ne1 : c (u + 1) ≠ 1 := by
    have hsh : u + 1 = (u - 2) + ((3 : ℕ) : Fin n) := by norm_cast; ring
    have hne := cycleGraph_shift_ne_color hc (x := u - 2) (d := 3) (by decide) (by omega)
      (by rw [hc_m2, Fin.val_one]; omega)
    exact fun h1 ↦ hne (by rw [← hsh]; simp [hc_m2, h1])
  have hc6_ne1 : c (u + 6) ≠ 1 := by
    have hsh : u + 9 = (u + 6) + ((3 : ℕ) : Fin n) := by norm_cast; ring
    intro h1
    have hne := cycleGraph_shift_ne_color hc (x := u + 6) (d := 3) (by decide) (by omega)
      (by rw [h1, Fin.val_one]; omega)
    exact hne (by rw [← hsh]; simp [hc_p9, h1])
  have h2_mid : c (u + 3) = 2 ∨ c (u + 4) = 2 := by
    by_contra! hno34
    obtain ⟨t₁, ht₁, hc₁⟩ := exists_two_in_four_of_no_three (by omega) hS0 hS1' hc (u + 1)
      (hmid 1 (by decide) (by decide))
      (by simpa [add_assoc, show (1 : Fin n) + 1 = 2 by ring] using hmid 2 (by decide) (by decide))
      (by simpa [add_assoc, show (1 : Fin n) + 2 = 3 by ring] using hmid 3 (by decide) (by decide))
      (by simpa [add_assoc, show (1 : Fin n) + 3 = 4 by ring] using hmid 4 (by decide) (by decide))
    obtain ⟨t₂, ht₂, hc₂⟩ := exists_two_in_four_of_no_three (by omega) hS0 hS1' hc (u + 3)
      (hmid 3 (by decide) (by decide))
      (by simpa [add_assoc, show (3 : Fin n) + 1 = 4 by ring] using hmid 4 (by decide) (by decide))
      (by simpa [add_assoc, show (3 : Fin n) + 2 = 5 by ring] using hmid 5 (by decide) (by decide))
      (by simpa [add_assoc, show (3 : Fin n) + 3 = 6 by ring] using hmid 6 (by decide) (by decide))
    let i₁ := 1 + t₁
    let i₂ := 3 + t₂
    have hi₁ : i₁ = 1 ∨ i₁ = 2 := by
      have hne3 : i₁ ≠ 3 := fun h ↦ by
        have ht : t₁ = 2 := by omega
        subst ht
        exact hno34.1 (by simpa [add_assoc, show (1 : Fin n) + 2 = 3 by ring] using hc₁)
      have hne4 : i₁ ≠ 4 := fun h ↦ by
        have ht : t₁ = 3 := by omega
        subst ht
        exact hno34.2 (by simpa [add_assoc, show (1 : Fin n) + 3 = 4 by ring] using hc₁)
      omega
    have hi₂ : i₂ = 5 ∨ i₂ = 6 := by
      have hne3 : i₂ ≠ 3 := fun h ↦ by
        have ht : t₂ = 0 := by omega
        subst ht
        exact hno34.1 (by simpa using hc₂)
      have hne4 : i₂ ≠ 4 := fun h ↦ by
        have ht : t₂ = 1 := by omega
        subst ht
        exact hno34.2 (by simpa [add_assoc, show (3 : Fin n) + 1 = 4 by ring] using hc₂)
      omega
    have hc₁' : c (u + (i₁ : Fin n)) = 2 := by simpa [i₁, Nat.cast_add, add_assoc] using hc₁
    have hc₂' : c (u + (i₂ : Fin n)) = 2 := by simpa [i₂, Nat.cast_add, add_assoc] using hc₂
    by_cases h16 : i₁ = 1 ∧ i₂ = 6
    · have hno_25 : ∀ s : ℕ, s ≤ 3 →
          c ((u + 2) + (s : Fin n)) = 0 ∨ c ((u + 2) + (s : Fin n)) = 1 := by
        intro s hs
        have hsh : (u + 2) + (s : Fin n) = u + ((2 + s : ℕ) : Fin n) := by push_cast; ring
        have hne3 : c ((u + 2) + (s : Fin n)) ≠ 3 := by
          rw [hsh]; exact hmid (2 + s) (by omega) (by omega)
        have hne2 : c ((u + 2) + (s : Fin n)) ≠ 2 := by
          have hsh' : (u + 2) + (s : Fin n) = (u + (i₁ : Fin n)) + ((1 + s : ℕ) : Fin n) := by
            rw [h16.1]; push_cast; ring
          rw [hsh', ← hc₁']
          exact cycleGraph_shift_ne_color hc (by omega) (by omega)
            (by rw [hc₁', Fin.val_two]; omega)
        omega
      exact no_four_consecutive_01 (by omega) hS0 hS1' hc (u + 2)
        (by simpa using hno_25 0 (by decide)) (by simpa using hno_25 1 (by decide))
        (by simpa using hno_25 2 (by decide)) (by simpa using hno_25 3 (by decide))
    · have hle4 : i₂ - i₁ ≤ 4 := by omega
      have hsh : u + (i₂ : Fin n) = (u + (i₁ : Fin n)) + ((i₂ - i₁ : ℕ) : Fin n) := by
        have hcast : (i₂ : Fin n) = (i₁ : Fin n) + ((i₂ - i₁ : ℕ) : Fin n) := by
          rw [← Nat.cast_add, show i₁ + (i₂ - i₁) = i₂ by omega]
        rw [hcast, add_assoc]
      have hne := cycleGraph_shift_ne_color hc (x := u + (i₁ : Fin n)) (d := i₂ - i₁)
        (by omega) (by omega) (by rw [hc₁', Fin.val_two]; omega)
      rw [← hsh, hc₁', hc₂'] at hne
      exact hne rfl
  rcases h2_mid with hc3 | hc4
  · have h01_of_3 : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → k ≠ 3 →
        c (u + (k : Fin n)) = 0 ∨ c (u + (k : Fin n)) = 1 := by
      intro k hk1 hk6 hk3
      have hne3 := hmid k hk1 hk6
      have hne2 : c (u + (k : Fin n)) ≠ 2 := by
        rcases lt_or_gt_of_ne hk3 with hlt | hgt
        · have hsh : u + 3 = (u + (k : Fin n)) + ((3 - k : ℕ) : Fin n) := by
            have : 3 = k + (3 - k) := by omega
            calc u + 3 = u + ((3 : ℕ) : Fin n) := by norm_cast
              _ = u + ((k + (3 - k) : ℕ) : Fin n) := by rw [← this]
              _ = (u + (k : Fin n)) + ((3 - k : ℕ) : Fin n) := by push_cast; ring
          intro hc2
          have hne := cycleGraph_shift_ne_color hc (x := u + (k : Fin n)) (d := 3 - k)
            (by omega) (by omega) (by rw [hc2, Fin.val_two]; omega)
          exact hne (by rw [← hsh, hc3, hc2])
        · have hsh : u + (k : Fin n) = (u + 3) + ((k - 3 : ℕ) : Fin n) := by
            have : k = 3 + (k - 3) := by omega
            calc u + (k : Fin n) = u + ((3 + (k - 3) : ℕ) : Fin n) := by rw [← this]
              _ = (u + 3) + ((k - 3 : ℕ) : Fin n) := by push_cast; ring
          rw [hsh, ← hc3]
          exact cycleGraph_shift_ne_color hc (by omega) (by omega)
            (by rw [hc3, Fin.val_two]; omega)
      omega
    have h456 := three_consecutive_01_middle_one (by omega) hS0 hS1 hc (u + 4)
      (h01_of_3 4 (by decide) (by decide) (by decide))
      (by simpa [add_assoc, show (4 : Fin n) + 1 = 5 by ring] using
        h01_of_3 5 (by decide) (by decide) (by decide))
      (by simpa [add_assoc, show (4 : Fin n) + 2 = 6 by ring] using
        h01_of_3 6 (by decide) (by decide) (by decide))
    have hc5 : c (u + 5) = 1 := by
      simpa [add_assoc, show (4 : Fin n) + 1 = 5 by ring] using h456.2.1
    have hc1_0 : c (u + 1) = 0 := by
      have h01 := h01_of_3 1 (by decide) (by decide) (by decide)
      simp only [Nat.cast_one] at h01
      omega
    have hc2_1 : c (u + 2) = 1 := by
      have h01 := h01_of_3 2 (by decide) (by decide) (by decide)
      simp only [Nat.cast_ofNat] at h01
      have hne0 : c (u + 2) ≠ 0 := fun h ↦ by
        have hsh : u + 2 = (u + 1) + ((1 : ℕ) : Fin n) := by norm_cast; ring
        have hne := cycleGraph_shift_ne_color hc (x := u + 1) (d := 1) le_rfl (by omega)
          (by rw [hc1_0, Fin.val_zero]; exact S.pos_apply 0)
        exact hne (by rw [← hsh]; simp [hc1_0, h])
      omega
    have hsh : u + 5 = (u + 2) + ((3 : ℕ) : Fin n) := by norm_cast; ring
    have hne := cycleGraph_shift_ne_color hc (x := u + 2) (d := 3) (by decide) (by omega)
      (by rw [hc2_1, Fin.val_one]; omega)
    exact hne (by rw [← hsh]; simp [hc2_1, hc5])
  · have h01_of_4 : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → k ≠ 4 →
        c (u + (k : Fin n)) = 0 ∨ c (u + (k : Fin n)) = 1 := by
      intro k hk1 hk6 hk4
      have hne3 := hmid k hk1 hk6
      have hne2 : c (u + (k : Fin n)) ≠ 2 := by
        rcases lt_or_gt_of_ne hk4 with hlt | hgt
        · have hsh : u + 4 = (u + (k : Fin n)) + ((4 - k : ℕ) : Fin n) := by
            have : 4 = k + (4 - k) := by omega
            calc u + 4 = u + ((4 : ℕ) : Fin n) := by norm_cast
              _ = u + ((k + (4 - k) : ℕ) : Fin n) := by rw [← this]
              _ = (u + (k : Fin n)) + ((4 - k : ℕ) : Fin n) := by push_cast; ring
          intro hc2
          have hne := cycleGraph_shift_ne_color hc (x := u + (k : Fin n)) (d := 4 - k)
            (by omega) (by omega) (by rw [hc2, Fin.val_two]; omega)
          exact hne (by rw [← hsh, hc4, hc2])
        · have hsh : u + (k : Fin n) = (u + 4) + ((k - 4 : ℕ) : Fin n) := by
            have : k = 4 + (k - 4) := by omega
            calc u + (k : Fin n) = u + ((4 + (k - 4) : ℕ) : Fin n) := by rw [← this]
              _ = (u + 4) + ((k - 4 : ℕ) : Fin n) := by push_cast; ring
          rw [hsh, ← hc4]
          exact cycleGraph_shift_ne_color hc (by omega) (by omega)
            (by rw [hc4, Fin.val_two]; omega)
      omega
    have h123 := three_consecutive_01_middle_one (by omega) hS0 hS1 hc (u + 1)
      (h01_of_4 1 (by decide) (by decide) (by decide))
      (by simpa [add_assoc, show (1 : Fin n) + 1 = 2 by ring] using
        h01_of_4 2 (by decide) (by decide) (by decide))
      (by simpa [add_assoc, show (1 : Fin n) + 2 = 3 by ring] using
        h01_of_4 3 (by decide) (by decide) (by decide))
    have hc2 : c (u + 2) = 1 := by
      simpa [add_assoc, show (1 : Fin n) + 1 = 2 by ring] using h123.2.1
    have hc6_0 : c (u + 6) = 0 := by
      have h01 := h01_of_4 6 (by decide) (by decide) (by decide)
      simp only [Nat.cast_ofNat] at h01
      omega
    have hc5_1 : c (u + 5) = 1 := by
      have h01 := h01_of_4 5 (by decide) (by decide) (by decide)
      simp only [Nat.cast_ofNat] at h01
      have hne0 : c (u + 5) ≠ 0 := fun h ↦ by
        have hsh : u + 6 = (u + 5) + ((1 : ℕ) : Fin n) := by norm_cast; ring
        have hne := cycleGraph_shift_ne_color hc (x := u + 5) (d := 1) le_rfl (by omega)
          (by rw [h, Fin.val_zero]; exact S.pos_apply 0)
        exact hne (by rw [← hsh]; simp [hc6_0, h])
      omega
    have hsh : u + 5 = (u + 2) + ((3 : ℕ) : Fin n) := by norm_cast; ring
    have hne := cycleGraph_shift_ne_color hc (x := u + 2) (d := 3) (by decide) (by omega)
      (by rw [hc2, Fin.val_one]; omega)
    exact hne (by rw [← hsh]; simp [hc2, hc5_1])

private lemma list_sum_ge_mul {L : List ℕ} {m : ℕ} (h : ∀ d ∈ L, m ≤ d) :
    L.length * m ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons]
    have ha := h a (by simp)
    have ht := ih fun d hd ↦ h d (by simp [hd])
    rw [Nat.succ_mul]
    omega

private lemma list_sum_le_mul {L : List ℕ} {M : ℕ} (h : ∀ d ∈ L, d ≤ M) :
    L.sum ≤ L.length * M := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons]
    have ha := h a (by simp)
    have ht := ih fun d hd ↦ h d (by simp [hd])
    rw [Nat.succ_mul]
    omega

private lemma add_mod_eq_iff {n x y k : ℕ} (hx : x < n) (hy : y < n) (hk1 : 1 ≤ k)
    (hkn : k < n) :
    (x + k) % n = y ↔ x + k = y ∨ x + k = y + n := by
  by_cases hlt : x + k < n
  · rw [Nat.mod_eq_of_lt hlt]
    omega
  · have hge : n ≤ x + k := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma add_mod_not_mem_pair {n u a b m : ℕ} (hu : u < n) (ha : a < n) (hb : b < n)
    (hm1 : 1 ≤ m) (hmn : m < n)
    (h1 : u + m ≠ a ∧ u + m ≠ a + n) (h2 : u + m ≠ b ∧ u + m ≠ b + n) :
    (u + m) % n ∉ [a, b] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  rw [add_mod_eq_iff hu ha hm1 hmn, add_mod_eq_iff hu hb hm1 hmn]
  exact ⟨not_or.mpr h1, not_or.mpr h2⟩

private lemma add_mod_not_mem_triple {n u a b c m : ℕ} (hu : u < n) (ha : a < n) (hb : b < n)
    (hc : c < n) (hm1 : 1 ≤ m) (hmn : m < n)
    (h1 : u + m ≠ a ∧ u + m ≠ a + n) (h2 : u + m ≠ b ∧ u + m ≠ b + n)
    (h3 : u + m ≠ c ∧ u + m ≠ c + n) :
    (u + m) % n ∉ [a, b, c] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  rw [add_mod_eq_iff hu ha hm1 hmn, add_mod_eq_iff hu hb hm1 hmn, add_mod_eq_iff hu hc hm1 hmn]
  exact ⟨not_or.mpr h1, not_or.mpr h2, not_or.mpr h3⟩

private lemma fin_sub_eq_add_sub {n : ℕ} [NeZero n] (u : Fin n) {k : ℕ} (hk : k ≤ n) :
    u - (k : Fin n) = u + ((n - k : ℕ) : Fin n) := by
  have hsum : (k : Fin n) + ((n - k : ℕ) : Fin n) = 0 := by
    rw [← Nat.cast_add, Nat.add_sub_of_le hk, Fin.natCast_self]
  calc u - (k : Fin n) = u - (k : Fin n) + ((k : Fin n) + ((n - k : ℕ) : Fin n)) := by
        rw [hsum, add_zero]
    _ = u + ((n - k : ℕ) : Fin n) := by ring

private lemma no_seven_gap_of_color3_subset {n : ℕ} [NeZero n] (hn : 15 ≤ n)
    {S : PackingSequence} (hS0 : S 0 = 1) (hS1 : 3 ≤ S 1) (hS2 : 4 ≤ S 2) (hS3 : 4 ≤ S 3)
    {c : Fin n → Fin 4} (hc : (cycleGraph n).IsSPackingColoring S c) (u : Fin n)
    (havoid : ∀ m : ℕ, 1 ≤ m → m < n →
      (m ≤ 6 ∨ (8 ≤ m ∧ m ≤ 14) ∨ n - 7 ≤ m) → (u + (m : Fin n)).val ∉ colorPositions c 3) :
    False := by
  have hne3 : ∀ m : ℕ, 1 ≤ m → m < n →
      (m ≤ 6 ∨ (8 ≤ m ∧ m ≤ 14) ∨ n - 7 ≤ m) → c (u + (m : Fin n)) ≠ 3 := by
    intro m hm1 hmn hm_rng h3
    exact havoid m hm1 hmn hm_rng
      (mem_colorPositions.mpr ⟨(u + (m : Fin n)).isLt, by simpa using h3⟩)
  refine no_seven_gap_flanked_by_eight hn hS0 hS1 hS2 hS3 hc u ?_ ?_ ?_
  · intro k hk1 hk7
    rw [fin_sub_eq_add_sub u (by omega)]
    exact hne3 (n - k) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
  · intro k hk1 hk6
    exact hne3 k hk1 (by omega) (Or.inl hk6)
  · intro k hk8 hk14
    exact hne3 k (by omega) (by omega) (Or.inr (Or.inl ⟨hk8, hk14⟩))

/-- Non-`4`-colorability of `cycleGraph 15` when `S 0 = 1`, `3 ≤ S 1`, `4 ≤ S 2`, and `5 ≤ S 3`. -/
theorem not_isSPackingColorable_cycleGraph_15_four {S : PackingSequence}
    (hS0 : S 0 = 1) (hS1 : 3 ≤ S 1) (hS2 : 4 ≤ S 2) (hS3 : 5 ≤ S 3) :
    ¬ (cycleGraph 15).IsSPackingColorable S 4 := by
  intro hcol
  obtain ⟨c, hc⟩ := isSPackingColorable_iff.mp hcol
  obtain ⟨h2, hp, hsum, hbd⟩ :=
    gap_structure_of_isSPackingColorable_four (by decide) hS0 (by omega) hS2 (by omega) hc
  have hlen_le : (colorPositions c 3).length ≤ 2 := by
    have hge := list_sum_ge_mul (L := cyclicGaps 15 (colorPositions c 3)) (m := 6)
      fun d hd ↦ by have := hbd d hd; omega
    cases hpos : colorPositions c 3 with
    | nil => simp [hpos] at h2
    | cons x xs =>
      rw [hpos] at hge hsum
      simp only [cyclicGaps_cons, List.length_append, List.length_zipWith,
        List.length_cons, List.length_nil, Nat.add_mul, Nat.one_mul] at hge hsum ⊢
      omega
  rcases hpos_eq : colorPositions c 3 with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, rest⟩⟩⟩
  · simp [hpos_eq] at h2
  · simp [hpos_eq] at h2
  · rw [hpos_eq] at hp hsum hbd
    have ha₀ : a₀ < 15 := (mem_colorPositions.mp (by rw [hpos_eq]; simp)).1
    have ha₁ : a₁ < 15 := (mem_colorPositions.mp (by rw [hpos_eq]; simp)).1
    have ha₀₁ : a₀ < a₁ := (List.pairwise_cons.mp hp).1 a₁ (by simp)
    have hd₀ := hbd (a₁ - a₀) (by simp)
    have hd₁ := hbd (15 + a₀ - a₁) (by simp)
    have hlast : [a₀, a₁].getLast (List.cons_ne_nil a₀ [a₁]) = a₁ := rfl
    rw [cyclicGaps_cons, hlast] at hsum
    simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero] at hsum
    rcases (by omega : a₁ - a₀ = 7 ∨ a₁ - a₀ = 8) with h7 | h8
    · refine no_seven_gap_of_color3_subset (by decide) hS0 hS1 hS2 (by omega) hc ⟨a₀, ha₀⟩
        fun m hm1 hmn _ ↦ ?_
      rw [hpos_eq, Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hmn]
      dsimp only
      exact add_mod_not_mem_pair ha₀ ha₀ ha₁ hm1 hmn (by omega) (by omega)
    · refine no_seven_gap_of_color3_subset (by decide) hS0 hS1 hS2 (by omega) hc ⟨a₁, ha₁⟩
        fun m hm1 hmn _ ↦ ?_
      rw [hpos_eq, Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hmn]
      dsimp only
      exact add_mod_not_mem_pair ha₁ ha₀ ha₁ hm1 hmn (by omega) (by omega)
  · simp [hpos_eq] at hlen_le

/-- Non-`4`-colorability of `cycleGraph 23` when `S 0 = 1`, `3 ≤ S 1`, `4 ≤ S 2`, and `5 ≤ S 3`. -/
theorem not_isSPackingColorable_cycleGraph_23_four {S : PackingSequence}
    (hS0 : S 0 = 1) (hS1 : 3 ≤ S 1) (hS2 : 4 ≤ S 2) (hS3 : 5 ≤ S 3) :
    ¬ (cycleGraph 23).IsSPackingColorable S 4 := by
  intro hcol
  obtain ⟨c, hc⟩ := isSPackingColorable_iff.mp hcol
  obtain ⟨h2, hp, hsum, hbd⟩ :=
    gap_structure_of_isSPackingColorable_four (by decide) hS0 (by omega) hS2 (by omega) hc
  have hlen_eq : (colorPositions c 3).length = 3 := by
    have hge := list_sum_ge_mul (L := cyclicGaps 23 (colorPositions c 3)) (m := 6)
      fun d hd ↦ by have := hbd d hd; omega
    have hle := list_sum_le_mul (L := cyclicGaps 23 (colorPositions c 3)) (M := 8)
      fun d hd ↦ (hbd d hd).2
    cases hpos : colorPositions c 3 with
    | nil => simp [hpos] at h2
    | cons x xs =>
      rw [hpos] at hge hle hsum
      simp only [cyclicGaps_cons, List.length_append, List.length_zipWith,
        List.length_cons, List.length_nil, Nat.add_mul, Nat.one_mul] at hge hle hsum ⊢
      omega
  rcases hpos_eq : colorPositions c 3 with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, rest⟩⟩⟩⟩
  · simp [hpos_eq] at hlen_eq
  · simp [hpos_eq] at hlen_eq
  · simp [hpos_eq] at hlen_eq
  · rw [hpos_eq] at hp hsum hbd
    have ha₀ : a₀ < 23 := (mem_colorPositions.mp (by rw [hpos_eq]; simp)).1
    have ha₁ : a₁ < 23 := (mem_colorPositions.mp (by rw [hpos_eq]; simp)).1
    have ha₂ : a₂ < 23 := (mem_colorPositions.mp (by rw [hpos_eq]; simp)).1
    have ha₀₁ : a₀ < a₁ := (List.pairwise_cons.mp hp).1 a₁ (by simp)
    have ha₁₂ : a₁ < a₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 a₂ (by simp)
    have hd₀ := hbd (a₁ - a₀) (by simp)
    have hd₁ := hbd (a₂ - a₁) (by simp)
    have hd₂ := hbd (23 + a₀ - a₂) (by simp)
    have hlast : [a₀, a₁, a₂].getLast (List.cons_ne_nil a₀ [a₁, a₂]) = a₂ := rfl
    rw [cyclicGaps_cons, hlast] at hsum
    simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero] at hsum
    rcases (by omega :
        (a₁ - a₀ = 7 ∧ a₂ - a₁ = 8) ∨
        (a₁ - a₀ = 8 ∧ a₂ - a₁ = 7) ∨
        (a₁ - a₀ = 8 ∧ a₂ - a₁ = 8)) with ⟨h01, h12⟩ | ⟨h01, h12⟩ | ⟨h01, h12⟩
    · refine no_seven_gap_of_color3_subset (by decide) hS0 hS1 hS2 (by omega) hc ⟨a₀, ha₀⟩
        fun m hm1 hmn hm_rng ↦ ?_
      rw [hpos_eq, Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hmn]
      dsimp only
      exact add_mod_not_mem_triple ha₀ ha₀ ha₁ ha₂ hm1 hmn (by omega) (by omega) (by omega)
    · refine no_seven_gap_of_color3_subset (by decide) hS0 hS1 hS2 (by omega) hc ⟨a₁, ha₁⟩
        fun m hm1 hmn hm_rng ↦ ?_
      rw [hpos_eq, Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hmn]
      dsimp only
      exact add_mod_not_mem_triple ha₁ ha₀ ha₁ ha₂ hm1 hmn (by omega) (by omega) (by omega)
    · refine no_seven_gap_of_color3_subset (by decide) hS0 hS1 hS2 (by omega) hc ⟨a₂, ha₂⟩
        fun m hm1 hmn hm_rng ↦ ?_
      rw [hpos_eq, Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hmn]
      dsimp only
      exact add_mod_not_mem_triple ha₂ ha₀ ha₁ ha₂ hm1 hmn (by omega) (by omega) (by omega)
  · simp [hpos_eq] at hlen_eq

end GapLowerBounds

end Papers.arxiv_2604_02267
