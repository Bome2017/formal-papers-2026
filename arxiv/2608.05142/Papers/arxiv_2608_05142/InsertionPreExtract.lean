module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Mogielnicki, Ken Ono, Niels Voss,
   Jujian Zhang, "A bijective proof of a partition theorem of Berkovich and Uncu",
   arXiv:2608.05142, https://arxiv.org/abs/2608.05142. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_05142/README.md.
-/

public import Papers.arxiv_2608_05142.Defs

/-!
# Chen–Gao–Ji–Li Pre-Extraction Phase and `A₁` Structural Lemmas

This module formalizes pre-extraction phase (i) (`isRemovableAt`, `preExtractStep`, `preExtract`)
of the `N = 2` Chen–Gao–Ji–Li insertion map on `A1 n`, establishes `IsA1List` gap and multiplicity
lemmas, proves preservation of `IsA1List` and head/sum/residue invariants under `preExtract`, and
characterizes non-removable `A1` lists (`noRemovable_spec`).

## Main declarations

- `Papers.arxiv_2608_05142.isRemovableAt`, `Papers.arxiv_2608_05142.preExtractStep`,
  `Papers.arxiv_2608_05142.preExtract`: pre-extraction phase (i) removing divisible-by-4 parts
  whose neighbors pass the `A1` gap criterion.
- `Papers.arxiv_2608_05142.isA1_antitone`, `Papers.arxiv_2608_05142.isA1_adj_le`,
  `Papers.arxiv_2608_05142.isA1_adj_lt_of_even`, `Papers.arxiv_2608_05142.isA1_diff_le`,
  `Papers.arxiv_2608_05142.isA1_diff_le_sub_two`, `Papers.arxiv_2608_05142.isA1_last_lt`,
  `Papers.arxiv_2608_05142.isA1_div4_le_drop`: structural gap lemmas for `IsA1List`.
- `Papers.arxiv_2608_05142.preExtractStep_spec`, `Papers.arxiv_2608_05142.preExtract_spec`,
  `Papers.arxiv_2608_05142.noRemovable_spec`: invariants of pre-extraction and non-removable
  lists.

## Source correspondence

Source file: `main-5.tex` (`arXiv:2608.05142`, Section 2.3
`\label{sec:map2}`):

- Definition `\label{def:Phi}` (phase (i)): `isRemovableAt`, `preExtractStep`, `preExtract`.
- Remark `\label{rem:wd}`(a)–(b): `preExtractStep_spec`, `preExtract_spec`, `noRemovable_spec`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_05142

/-! ### Pre-Extraction Phase (i) Definitions (`def:Phi`) -/

/-- Test whether the part at index `j` of `l` is removable in pre-extraction phase (i). -/
def isRemovableAt (l : List ℕ) (j : ℕ) : Bool :=
  decide (j < l.length) && decide (4 ∣ l[j]!) &&
    (decide (j = 0) ||
      (decide (0 < j) && decide (j + 1 < l.length) &&
        decide (a1Gap l[j - 1]! l[j + 1]!)))

/-- Unfolding equation for `isRemovableAt`. -/
theorem isRemovableAt_def (l : List ℕ) (j : ℕ) :
    isRemovableAt l j =
      (decide (j < l.length) && decide (4 ∣ l[j]!) &&
        (decide (j = 0) ||
          (decide (0 < j) && decide (j + 1 < l.length) &&
            decide (a1Gap l[j - 1]! l[j + 1]!)))) := by rfl

/-- Boolean characterization of `isRemovableAt l j = true`. -/
theorem isRemovableAt_eq_true (l : List ℕ) (j : ℕ) :
    isRemovableAt l j = true ↔
      j < l.length ∧ 4 ∣ l[j]! ∧
        (j = 0 ∨ (0 < j ∧ j + 1 < l.length ∧ a1Gap l[j - 1]! l[j + 1]!)) := by
  rw [isRemovableAt_def]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]

/-- Single step of pre-extraction phase (i): remove the smallest removable index `j`. -/
def preExtractStep (l : List ℕ) : Option (List ℕ × ℕ) :=
  ((List.range l.length).find? (isRemovableAt l)).map fun j ↦ (l.eraseIdx j, l[j]!)

/-- Unfolding equation for `preExtractStep`. -/
theorem preExtractStep_def (l : List ℕ) :
    preExtractStep l =
      ((List.range l.length).find? (isRemovableAt l)).map fun j ↦ (l.eraseIdx j, l[j]!) := by
  rfl

/-- Characterization of `preExtractStep l = some (l', d)`. -/
theorem preExtractStep_eq_some {l l' : List ℕ} {d : ℕ} :
    preExtractStep l = some (l', d) ↔
      ∃ j < l.length, isRemovableAt l j = true ∧
        (∀ k < j, isRemovableAt l k = false) ∧ l' = l.eraseIdx j ∧ d = l[j]! := by
  rw [preExtractStep_def, Option.map_eq_some_iff]
  constructor
  · rintro ⟨j, hj, hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    rw [List.find?_range_eq_some] at hj
    exact ⟨j, List.mem_range.mp hj.2.1, hj.1,
      fun k hk ↦ by simpa only [Bool.not_eq_true'] using hj.2.2 k hk, rfl, rfl⟩
  · rintro ⟨j, hjlen, hrem, hmin, rfl, rfl⟩
    refine ⟨j, List.find?_range_eq_some.mpr ⟨hrem, List.mem_range.mpr hjlen, fun k hk ↦ ?_⟩, rfl⟩
    simp [hmin k hk]

/-- Characterization of `preExtractStep l = none`. -/
theorem preExtractStep_eq_none {l : List ℕ} :
    preExtractStep l = none ↔ ∀ j < l.length, isRemovableAt l j = false := by
  rw [preExtractStep_def, Option.map_eq_none_iff, List.find?_eq_none]
  simp only [List.mem_range, Bool.not_eq_true]

/-- Pre-extraction phase (i): iterate `preExtractStep`, returning `(α₁, δ₁)`. -/
def preExtract (l : List ℕ) : List ℕ × List ℕ :=
  match h : preExtractStep l with
  | none => (l, [])
  | some (l', d) =>
    have hlt : l'.length < l.length := by
      rcases preExtractStep_eq_some.mp h with ⟨j, hj, -, -, rfl, -⟩
      rw [List.length_eraseIdx, ite_eq_left_iff.mpr (fun hn ↦ absurd hj hn)]; omega
    let res := preExtract l'
    (res.1, d :: res.2)
termination_by l.length

/-- Unfolding equation for `preExtract` when `preExtractStep l = none`. -/
theorem preExtract_none {l : List ℕ} (h : preExtractStep l = none) :
    preExtract l = (l, []) := by
  rw [preExtract.eq_1]; split <;> rename_i heq <;> rw [h] at heq; cases heq

/-- Unfolding equation for `preExtract` when `preExtractStep l = some (l', d)`. -/
theorem preExtract_some {l l' : List ℕ} {d : ℕ} (h : preExtractStep l = some (l', d)) :
    preExtract l = (fun res ↦ (res.1, d :: res.2)) (preExtract l') := by
  rw [preExtract.eq_1]; split <;> rename_i heq <;> rw [h] at heq
  · cases heq
  · cases heq; rfl

/-! ### `IsA1List` Gap and Multiplicity Helpers -/

private theorem getElem!_eq {l : List ℕ} {i : ℕ} (hi : i < l.length) : l[i]! = l[i] := by
  simp [hi]

private theorem sortedGE_antitone {l : List ℕ} (hl : l.SortedGE) {i j : ℕ}
    (hij : i ≤ j) (hj : j < l.length) : l[j] ≤ l[i] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hl.pairwise i j (hlt.trans hj) hj hlt

private theorem even_of_dvd4 {x : ℕ} (h : 4 ∣ x) : Even x := by
  rcases h with ⟨k, hk⟩; exact ⟨2 * k, by omega⟩

private theorem perm_cons_eraseIdx {l : List ℕ} {j : ℕ} (hj : j < l.length) :
    l.Perm (l[j] :: l.eraseIdx j) := by
  nth_rw 1 [← List.take_append_drop j l, List.drop_eq_getElem_cons hj]
  rw [List.eraseIdx_eq_take_drop_succ]
  exact List.perm_middle

private theorem countP_eraseIdx_dvd4 {l : List ℕ} {j : ℕ} (hj : j < l.length) (h4 : 4 ∣ l[j]) :
    (l.eraseIdx j).countP (fun x ↦ !decide (4 ∣ x)) =
        l.countP (fun x ↦ !decide (4 ∣ x)) ∧
      ∀ a, a % 4 ≠ 0 →
        (l.eraseIdx j).countP (fun x ↦ decide (x % 4 = a)) =
          l.countP (fun x ↦ decide (x % 4 = a)) := by
  refine ⟨?_, fun a ha ↦ ?_⟩
  · rw [(perm_cons_eraseIdx hj).countP_eq _, List.countP_cons]; simp [h4]
  · rw [(perm_cons_eraseIdx hj).countP_eq _, List.countP_cons]
    have hne : decide (l[j] % 4 = a) = false := by simp only [decide_eq_false_iff_not]; omega
    simp [hne]

/-- Elements of an `IsA1List` list are weakly decreasing. -/
theorem isA1_antitone {l : List ℕ} (hl : IsA1List l) {i j : ℕ}
    (hij : i ≤ j) (hj : j < l.length) : l[j] ≤ l[i] :=
  sortedGE_antitone ((isA1List_iff l).mp hl).1 hij hj

/-- Adjacent difference in an `IsA1List` list is at most `4`. -/
theorem isA1_adj_le {l : List ℕ} (hl : IsA1List l) {i : ℕ}
    (hi : i + 1 < l.length) : l[i] - l[i + 1] ≤ 4 :=
  ((a1Gap_def l[i] l[i + 1]).mp (((isA1List_iff l).mp hl).2.2.2.1 i hi)).1

/-- Adjacent difference in an `IsA1List` list is at most `3` when either entry is even. -/
theorem isA1_adj_lt_of_even {l : List ℕ} (hl : IsA1List l) {i : ℕ}
    (hi : i + 1 < l.length) (he : Even l[i] ∨ Even l[i + 1]) :
    l[i] - l[i + 1] ≤ 3 := by
  have h := ((a1Gap_def l[i] l[i + 1]).mp (((isA1List_iff l).mp hl).2.2.2.1 i hi)).2 he; omega

/-- Difference `l[i] - l[j]` in an `IsA1List` list is at most `4 * (j - i)`. -/
theorem isA1_diff_le {l : List ℕ} (hl : IsA1List l) {i j : ℕ}
    (hij : i ≤ j) (hj : j < l.length) : l[i] - l[j] ≤ 4 * (j - i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := isA1_adj_le hl (i := i + k) (by omega)
    have hge := isA1_antitone hl (by omega : i ≤ i + k) (by omega)
    have heq : l[i + k + 1] = l[i + (k + 1)] := rfl
    omega

/-- Sharpened difference bound `l[i] - l[j] ≤ 4 * (j - i) - 2` between multiples of `4` at
distance `i + 1 < j` in an `IsA1List` list. -/
theorem isA1_diff_le_sub_two {l : List ℕ} (hl : IsA1List l) {i j : ℕ}
    (hij : i + 1 < j) (hj : j < l.length) (hi4 : 4 ∣ l[i]) (hj4 : 4 ∣ l[j]) :
    l[i] - l[j] ≤ 4 * (j - i) - 2 := by
  have heq : l[j - 1 + 1] = l[j] := by congr 1; omega
  have hfirst := isA1_adj_lt_of_even hl (by omega) (Or.inl (even_of_dvd4 hi4))
  have hlast := isA1_adj_lt_of_even hl (i := j - 1) (by omega) (Or.inr (even_of_dvd4 (heq ▸ hj4)))
  have hmid := isA1_diff_le hl (i := i + 1) (j := j - 1) (by omega) (by omega)
  have hge1 := isA1_antitone hl (by omega : i ≤ i + 1) (by omega)
  have hge2 := isA1_antitone hl (by omega : i + 1 ≤ j - 1) (by omega)
  have hge3 := isA1_antitone hl (by omega : j - 1 ≤ j) hj
  omega

/-- The last entry of a nonempty `IsA1List` list is strictly less than `4`. -/
theorem isA1_last_lt {l : List ℕ} (hl : IsA1List l) (hne : l ≠ []) :
    l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) < 4 := by
  simpa [List.getLast_eq_getElem hne] using ((isA1List_iff l).mp hl).2.2.2.2 hne

/-- In an `IsA1List` list, `l[j] / 4` is bounded above by the number of non-multiples of `4`
following index `j`. -/
theorem isA1_div4_le_drop {l : List ℕ} (hl : IsA1List l) :
    ∀ j (hj : j < l.length),
      l[j] / 4 ≤ (l.drop (j + 1)).countP (fun x ↦ !decide (4 ∣ x)) := by
  intro j
  induction h : l.length - 1 - j generalizing j with
  | zero =>
    intro hj
    have hlt4 : l[j] < 4 := by
      have : l[j] = l[l.length - 1] := by congr 1; omega
      rw [this]; exact isA1_last_lt hl (List.ne_nil_of_length_pos (by omega))
    omega
  | succ k ih =>
    intro hj
    have hj1 : j + 1 < l.length := by omega
    have ih' := ih (j + 1) (by omega) hj1
    rw [List.drop_eq_getElem_cons hj1, List.countP_cons]
    have hge := isA1_antitone hl (by omega : j ≤ j + 1) hj1
    by_cases hdvd : 4 ∣ l[j + 1]
    · have hdiff := isA1_adj_lt_of_even hl hj1 (Or.inr (even_of_dvd4 hdvd))
      simp [hdvd, show l[j] / 4 = l[j + 1] / 4 by omega, ih']
    · have hdiff := isA1_adj_le hl hj1
      have htrue : (!decide (4 ∣ l[j + 1])) = true := by simp [hdvd]
      rw [htrue]; simp only [↓reduceIte]; omega

/-! ### Pre-Extraction Invariants (`rem:wd`(a)–(b)) -/

private theorem isRemovableAt_of_eq_prev_dvd4 {l : List ℕ} (hl : IsA1List l) {i : ℕ}
    (hi : i + 1 < l.length) (h4 : 4 ∣ l[i + 1]) (heq : l[i] = l[i + 1]) :
    isRemovableAt l (i + 1) = true := by
  have hlast := isA1_last_lt hl (List.ne_nil_of_length_pos (by omega))
  have hi2 : i + 2 < l.length := by
    by_contra hge
    have : l[i + 1] = l[l.length - 1]'(by omega) := by congr 1; omega
    have hpos := ((isA1List_iff l).mp hl).2.1 l[i + 1] (List.getElem_mem hi)
    omega
  rw [isRemovableAt_eq_true]
  refine ⟨hi, by rwa [getElem!_eq hi], Or.inr ⟨Nat.succ_pos i, hi2, ?_⟩⟩
  rw [getElem!_eq (by omega), getElem!_eq hi2, a1Gap_def]
  have hdiff := isA1_adj_lt_of_even hl (i := i + 1) hi2 (Or.inl (even_of_dvd4 h4))
  have h1 : l[i + 1 - 1] = l[i + 1] := by rw [← heq]; congr 1
  have h2 : l[i + 1 + 1] = l[i + 2] := rfl
  rw [h1, h2]; omega

private theorem isRemovableAt_of_eq_next_dvd4 {l : List ℕ} (hl : IsA1List l) {i : ℕ}
    (hi : i + 1 < l.length) (h4 : 4 ∣ l[i]) (heq : l[i] = l[i + 1]) :
    isRemovableAt l i = true := by
  rw [isRemovableAt_eq_true]
  refine ⟨by omega, by rwa [getElem!_eq (by omega)], ?_⟩
  by_cases hi0 : i = 0
  · exact Or.inl hi0
  · right; refine ⟨by omega, hi, ?_⟩
    rw [getElem!_eq (by omega), getElem!_eq hi, a1Gap_def]
    have h4i : 4 ∣ l[i - 1 + 1] := by simpa [show i - 1 + 1 = i by omega] using h4
    have hdiff := isA1_adj_lt_of_even hl (i := i - 1) (by omega) (Or.inr (even_of_dvd4 h4i))
    have h1 : l[i - 1 + 1] = l[i] := by congr 1; omega
    omega

/-- Preserving `IsA1List` and invariants under a single step of pre-extraction (`rem:wd`(a)). -/
theorem preExtractStep_spec {l l' : List ℕ} {d : ℕ} (hl : IsA1List l)
    (hstep : preExtractStep l = some (l', d)) :
    IsA1List l' ∧ 0 < d ∧ 4 ∣ d ∧ l' ≠ [] ∧ d ≤ l'[0]! + 3 ∧ l'.sum + d = l.sum ∧
      l'.countP (fun x ↦ !decide (4 ∣ x)) = l.countP (fun x ↦ !decide (4 ∣ x)) ∧
      (∀ a, a % 4 ≠ 0 →
        l'.countP (fun x ↦ decide (x % 4 = a)) = l.countP (fun x ↦ decide (x % 4 = a))) ∧
      (∃ j, ∃ (_hj : j < l.length), l' = l.eraseIdx j ∧ d = l[j] ∧
        (∀ k < j, isRemovableAt l k = false) ∧ (j = 0 ∨ d < l[j - 1]!)) := by
  rcases preExtractStep_eq_some.mp hstep with ⟨j, hj, hrem, hmin, rfl, rfl⟩
  have hd_eq : l[j]! = l[j] := getElem!_eq hj
  have hrem' := (isRemovableAt_eq_true l j).mp hrem
  have hdvd : 4 ∣ l[j] := by simpa [hd_eq] using hrem'.2.1
  have hpos : 0 < l[j] := ((isA1List_iff l).mp hl).2.1 l[j] (List.getElem_mem hj)
  have hlast_lt := isA1_last_lt hl (List.ne_nil_of_length_pos (by omega))
  have hj_lt_last : j < l.length - 1 := by
    by_contra hge; have : l[j] = l[l.length - 1]'(by omega) := by congr 1; omega
    omega
  have hlen' : (l.eraseIdx j).length = l.length - 1 := by
    rw [List.length_eraseIdx, ite_eq_left_iff.mpr (fun hn ↦ absurd hj hn)]
  have hne' : l.eraseIdx j ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hl' : IsA1List (l.eraseIdx j) := by
    rw [isA1List_iff]
    refine ⟨(((isA1List_iff l).mp hl).1.pairwise.eraseIdx j).sortedGE, ?_, ?_, ?_, ?_⟩
    · intro x hx; rcases List.mem_eraseIdx_iff_getElem.mp hx with ⟨i, hi, -, rfl⟩
      exact ((isA1List_iff l).mp hl).2.1 l[i] (List.getElem_mem hi)
    · intro x hx hodd; rcases List.mem_eraseIdx_iff_getElem.mp hx with ⟨i, hi, -, rfl⟩
      have hperm := (perm_cons_eraseIdx hj).count_eq l[i]
      rw [List.count_cons] at hperm
      have hcnt := ((isA1List_iff l).mp hl).2.2.1 l[i] (List.getElem_mem hi) hodd
      split_ifs at hperm <;> omega
    · intro i hi
      by_cases hij : i < j
      · rcases (by omega : i + 1 < j ∨ i + 1 = j) with hlt | heq
        · rw [List.getElem_eraseIdx_of_lt _ hij, List.getElem_eraseIdx_of_lt _ hlt]
          exact ((isA1List_iff l).mp hl).2.2.2.1 i (by omega)
        · rw [List.getElem_eraseIdx_of_lt _ hij, List.getElem_eraseIdx_of_ge _ (by omega)]
          rcases hrem'.2.2 with hj0 | ⟨hjpos, hj1, hgap⟩
          · omega
          · have h1 : l[j - 1]! = l[i] := by rw [getElem!_eq (by omega)]; congr 1; omega
            have h2 : l[j + 1]! = l[i + 2] := by rw [getElem!_eq (by omega)]; congr 1; omega
            simpa [h1, h2, show i + 2 = j + 1 by omega] using hgap
      · rw [List.getElem_eraseIdx_of_ge _ (by omega), List.getElem_eraseIdx_of_ge _ (by omega)]
        exact ((isA1List_iff l).mp hl).2.2.2.1 (i + 1) (by omega)
    · intro _; rw [List.getLast_eq_getElem hne', List.getElem_eraseIdx_of_ge _ (by omega)]
      simpa [show (l.eraseIdx j).length - 1 + 1 = l.length - 1 by omega] using hlast_lt
  have hle_head : l[j] ≤ (l.eraseIdx j)[0]! + 3 := by
    rw [getElem!_eq (by omega)]
    by_cases hj0 : j = 0
    · subst hj0; rw [List.getElem_eraseIdx_of_ge _ (by omega)]
      have hdiff := isA1_adj_lt_of_even hl (i := 0) (by omega) (Or.inl (even_of_dvd4 hdvd))
      omega
    · rw [List.getElem_eraseIdx_of_lt _ (by omega)]
      have := isA1_antitone hl (Nat.zero_le j) hj; omega
  have hsum : (l.eraseIdx j).sum + l[j] = l.sum := by
    have := (perm_cons_eraseIdx hj).sum_eq; rw [List.sum_cons] at this; omega
  have hstrict : j = 0 ∨ l[j] < l[j - 1]! := by
    by_cases hj0 : j = 0
    · exact Or.inl hj0
    · right; rw [getElem!_eq (by omega)]
      have hge := isA1_antitone hl (by omega : j - 1 ≤ j) hj
      by_contra hnot
      have hjeq : l[j - 1] = l[j] := by omega
      have h4prev : 4 ∣ l[j - 1] := by rwa [hjeq]
      have hnext_eq : l[j - 1] = l[j - 1 + 1] := by
        have : l[j - 1 + 1] = l[j] := by congr 1; omega
        omega
      have hf := hmin (j - 1) (by omega)
      rw [isRemovableAt_of_eq_next_dvd4 hl (by omega) h4prev hnext_eq] at hf; cases hf
  have hcnt := countP_eraseIdx_dvd4 hj hdvd
  rw [hd_eq]
  exact ⟨hl', hpos, hdvd, hne', hle_head, hsum, hcnt.1, hcnt.2, j, hj, rfl, rfl, hmin, hstrict⟩

private theorem preExtractStep_next_le {l l' l'' : List ℕ} {d d' : ℕ} (hl : IsA1List l)
    (h1 : preExtractStep l = some (l', d)) (h2 : preExtractStep l' = some (l'', d')) :
    d' ≤ d := by
  have hs1 := preExtractStep_spec hl h1
  rcases hs1.2.2.2.2.2.2.2.2 with ⟨j, hj, rfl, rfl, hmin, -⟩
  rcases preExtractStep_eq_some.mp h2 with ⟨k, hk, hrem', -, -, rfl⟩
  rw [getElem!_eq hk]
  have hlen' : (l.eraseIdx j).length = l.length - 1 := by
    rw [List.length_eraseIdx, ite_eq_left_iff.mpr (fun hn ↦ absurd hj hn)]
  by_cases hkj : k + 1 < j
  · have hrem_l : isRemovableAt l k = true := by
      rw [isRemovableAt_eq_true] at hrem' ⊢
      refine ⟨by omega, ?_, ?_⟩
      · have heq : l[k]! = (l.eraseIdx j)[k]! := by
          rw [getElem!_eq (by omega), getElem!_eq hk, List.getElem_eraseIdx_of_lt _ (by omega)]
        rw [heq]; exact hrem'.2.1
      · rcases hrem'.2.2 with hk0 | ⟨hkpos, hk1, hgap⟩
        · exact Or.inl hk0
        · right; refine ⟨hkpos, by omega, ?_⟩
          have hprev : l[k - 1]! = (l.eraseIdx j)[k - 1]! := by
            rw [getElem!_eq (by omega), getElem!_eq (by omega),
              List.getElem_eraseIdx_of_lt _ (by omega)]
          have hnext : l[k + 1]! = (l.eraseIdx j)[k + 1]! := by
            rw [getElem!_eq (by omega), getElem!_eq hk1, List.getElem_eraseIdx_of_lt _ hkj]
          simpa [hprev, hnext] using hgap
    have hf := hmin k (by omega); rw [hrem_l] at hf; cases hf
  · by_cases hkj_eq : k + 1 = j
    · rw [List.getElem_eraseIdx_of_lt _ (by omega)]
      have hdvd' : 4 ∣ l[k] := by
        have heq : l[k] = (l.eraseIdx j)[k]! := by
          rw [getElem!_eq hk, List.getElem_eraseIdx_of_lt _ (by omega)]
        rw [heq]; exact ((isRemovableAt_eq_true _ k).mp hrem').2.1
      have hdiff := isA1_adj_lt_of_even hl (i := k) (by omega) (Or.inl (even_of_dvd4 hdvd'))
      have hge := isA1_antitone hl (by omega : k ≤ j) hj
      have h4j : 4 ∣ l[j] := hs1.2.2.1
      have : l[k + 1] = l[j] := by congr 1
      omega
    · rw [List.getElem_eraseIdx_of_ge _ (by omega)]
      exact isA1_antitone hl (by omega : j ≤ k + 1) (by omega)

private theorem preExtract_head_not_dvd {l α₁ δ₁ : List ℕ} (hl : IsA1List l)
    (hpre : preExtract l = (α₁, δ₁)) (hne : l ≠ []) (hnd : ¬ 4 ∣ l[0]!) :
    α₁ ≠ [] ∧ α₁[0]! = l[0]! := by
  induction hl_len : l.length using Nat.strong_induction_on generalizing l α₁ δ₁ with
  | ind n ih =>
    cases hstep : preExtractStep l with
    | none =>
      rw [preExtract_none hstep] at hpre
      rcases Prod.ext_iff.mp hpre with ⟨rfl, rfl⟩
      exact ⟨hne, rfl⟩
    | some val =>
      rw [preExtract_some hstep] at hpre
      have hs := preExtractStep_spec hl hstep
      rcases hs.2.2.2.2.2.2.2.2 with ⟨j, hj, hval1, hval2, -, -⟩
      have hj0 : j ≠ 0 := by
        intro hz; subst hz; rw [getElem!_eq hj, ← hval2] at hnd; exact hnd hs.2.2.1
      have hlen' : val.1.length < n := by
        rw [hval1, ← hl_len, List.length_eraseIdx,
          ite_eq_left_iff.mpr (fun hn ↦ absurd hj hn)]; omega
      have hpos0 : 0 < val.1.length := List.length_pos_of_ne_nil hs.2.2.2.1
      have h0eq : val.1[0]! = l[0]! := by
        rw [getElem!_eq hpos0, getElem!_eq (by omega)]
        simp only [hval1]
        exact List.getElem_eraseIdx_of_lt (hval1 ▸ hpos0) (by omega)
      cases hres : preExtract val.1 with
      | mk a' d' =>
        rw [hres] at hpre; dsimp only at hpre
        have ha' : α₁ = a' := (Prod.ext_iff.mp hpre).1.symm; subst ha'
        have ih_res := ih val.1.length hlen' hs.1 hres hs.2.2.2.1 (by rwa [h0eq]) rfl
        exact ⟨ih_res.1, ih_res.2.trans h0eq⟩

private theorem preExtract_head_le {l α₁ δ₁ : List ℕ} (hl : IsA1List l)
    (hpre : preExtract l = (α₁, δ₁)) (hne : l ≠ []) : α₁ ≠ [] ∧ l[0]! ≤ α₁[0]! + 3 := by
  induction hl_len : l.length using Nat.strong_induction_on generalizing l α₁ δ₁ with
  | ind n ih =>
    have hlen_pos : 0 < l.length := List.length_pos_of_ne_nil hne
    by_cases hnd : 4 ∣ l[0]!
    · have hrem0 : isRemovableAt l 0 = true := by
        rw [isRemovableAt_eq_true]; exact ⟨hlen_pos, hnd, Or.inl rfl⟩
      have hstep : preExtractStep l = some (l.eraseIdx 0, l[0]!) :=
        preExtractStep_eq_some.mpr
          ⟨0, hlen_pos, hrem0, fun _ hk ↦ by omega, rfl, rfl⟩
      have hs := preExtractStep_spec hl hstep
      rw [preExtract_some hstep] at hpre
      cases hres : preExtract (l.eraseIdx 0) with
      | mk a' d' =>
        rw [hres] at hpre; dsimp only at hpre
        have ha' : α₁ = a' := (Prod.ext_iff.mp hpre).1.symm; subst ha'
        have hlen' : (l.eraseIdx 0).length < n := by
          rw [← hl_len, List.length_eraseIdx, ite_eq_left_iff.mpr (fun hn ↦ absurd hlen_pos hn)]
          omega
        have ih_res := ih (l.eraseIdx 0).length hlen' hs.1 hres hs.2.2.2.1 rfl
        by_cases h4' : 4 ∣ (l.eraseIdx 0)[0]!
        · have h0lt := List.length_pos_of_ne_nil hs.2.2.2.1
          have h1lt : 1 < l.length := by
            rw [List.length_eraseIdx, ite_eq_left_iff.mpr (fun hn ↦ absurd hlen_pos hn)] at h0lt
            omega
          have h0' : (l.eraseIdx 0)[0]! = l[1] := by
            rw [getElem!_eq h0lt, List.getElem_eraseIdx_of_ge _ (by omega)]
          have h40 : 4 ∣ l[0] := by simpa [getElem!_eq hlen_pos] using hnd
          have hdiff := isA1_adj_lt_of_even hl (i := 0) h1lt (Or.inl (even_of_dvd4 h40))
          have hge := isA1_antitone hl (by omega : 0 ≤ 1) h1lt
          rw [h0'] at h4'
          have h01 : l[0 + 1] = l[1] := rfl
          rw [h01] at hdiff hge
          have h0eq : l[0]! = (l.eraseIdx 0)[0]! := by
            rw [getElem!_eq hlen_pos, h0']; omega
          exact ⟨ih_res.1, by omega⟩
        · have hstay := preExtract_head_not_dvd hs.1 hres hs.2.2.2.1 h4'
          have hle0 := hs.2.2.2.2.1
          rw [← hstay.2] at hle0
          rw [getElem!_eq hlen_pos] at hle0 ⊢
          exact ⟨hstay.1, by omega⟩
    · have hstay := preExtract_head_not_dvd hl hpre hne hnd
      exact ⟨hstay.1, by omega⟩

/-- Full specification of pre-extraction phase (i) (`rem:wd`(a)). -/
theorem preExtract_spec {l α₁ δ₁ : List ℕ} (hl : IsA1List l)
    (hpre : preExtract l = (α₁, δ₁)) :
    IsA1List α₁ ∧ preExtractStep α₁ = none ∧ δ₁.SortedGE ∧
      (∀ d ∈ δ₁, 0 < d ∧ 4 ∣ d ∧ d ≤ α₁[0]! + 3) ∧
      α₁.sum + δ₁.sum = l.sum ∧
      α₁.countP (fun x ↦ !decide (4 ∣ x)) = l.countP (fun x ↦ !decide (4 ∣ x)) ∧
      (∀ a, a % 4 ≠ 0 →
        α₁.countP (fun x ↦ decide (x % 4 = a)) = l.countP (fun x ↦ decide (x % 4 = a))) := by
  induction hl_len : l.length using Nat.strong_induction_on generalizing l α₁ δ₁ with
  | ind n ih =>
    cases hstep : preExtractStep l with
    | none =>
      rw [preExtract_none hstep] at hpre; rcases Prod.ext_iff.mp hpre with ⟨rfl, rfl⟩
      exact ⟨hl, hstep, List.Pairwise.nil.sortedGE, fun _ h ↦ by simp at h, by simp, rfl,
        fun _ _ ↦ rfl⟩
    | some val =>
      rcases val with ⟨l', d⟩; rw [preExtract_some hstep] at hpre
      have hspec := preExtractStep_spec hl hstep
      have hlen' : l'.length < n := by
        rcases hspec.2.2.2.2.2.2.2.2 with ⟨j, hj, rfl, -⟩
        rw [← hl_len, List.length_eraseIdx, ite_eq_left_iff.mpr (fun hn ↦ absurd hj hn)]; omega
      obtain ⟨δ₁', hδ₁', hpre'⟩ : ∃ δ₁', δ₁ = d :: δ₁' ∧ preExtract l' = (α₁, δ₁') := by
        cases hres : preExtract l' with
        | mk a' d' =>
          rw [hres] at hpre; rcases Prod.ext_iff.mp hpre with ⟨rfl, rfl⟩; exact ⟨d', rfl, rfl⟩
      subst hδ₁'
      have ih_res := ih l'.length hlen' hspec.1 hpre' rfl
      have hsort : (d :: δ₁').SortedGE := by
        rw [List.sortedGE_iff_pairwise, List.pairwise_cons]
        refine ⟨fun d' hd' ↦ ?_, ih_res.2.2.1.pairwise⟩
        cases hstep' : preExtractStep l' with
        | none =>
          rw [preExtract_none hstep'] at hpre'
          have : δ₁' = [] := (Prod.ext_iff.mp hpre').2.symm; subst this; simp at hd'
        | some val' =>
          have hle0 := preExtractStep_next_le hl hstep hstep'
          rw [preExtract_some hstep'] at hpre'
          have hd0 : δ₁' = val'.2 :: (preExtract val'.1).2 := by
            simpa using (Prod.ext_iff.mp hpre').2.symm
          rw [hd0, List.mem_cons] at hd'
          rcases hd' with rfl | hmem
          · exact hle0
          · have hpair := ih_res.2.2.1.pairwise; rw [hd0, List.pairwise_cons] at hpair
            exact (hpair.1 d' hmem).trans hle0
      have hd_le_head : d ≤ α₁[0]! + 3 := by
        rcases hspec.2.2.2.2.2.2.2.2 with ⟨j, hj, rfl, rfl, -, -⟩
        have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hpre_eq : preExtract l = (α₁, l[j] :: δ₁') := by
          rw [preExtract_some hstep, hpre']
        have hhd := preExtract_head_le hl hpre_eq hne
        have hge := isA1_antitone hl (Nat.zero_le j) hj
        rw [getElem!_eq (List.length_pos_of_ne_nil hne)] at hhd; omega
      refine ⟨ih_res.1, ih_res.2.1, hsort, ?_, ?_, ?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hspec.2.1, hspec.2.2.1, hd_le_head⟩
        · exact ih_res.2.2.2.1 x hx'
      · rw [List.sum_cons]; omega
      · rw [ih_res.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1]
      · intro a ha; rw [ih_res.2.2.2.2.2.2 a ha, hspec.2.2.2.2.2.2.2.1 a ha]

/-- Structural properties of an `A1` list with no removable multiples of `4` (`rem:wd`(b)). -/
theorem noRemovable_spec {l : List ℕ} (hl : IsA1List l) (hnr : preExtractStep l = none) :
    (l ≠ [] → ¬ 4 ∣ l[0]!) ∧
      (∀ i < l.length, i + 1 = l.length → ¬ 4 ∣ l[i]!) ∧
      (∀ i j (hi : i < l.length) (hj : j < l.length),
        i < j → 4 ∣ l[i] → 4 ∣ l[j] → l[j] < l[i]) ∧
      (∀ i (hi : i + 1 < l.length), 4 ∣ l[i] → ¬ 4 ∣ l[i + 1]) := by
  have hnone := preExtractStep_eq_none.mp hnr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hne h4
    have hrem : isRemovableAt l 0 = true := by
      rw [isRemovableAt_eq_true]; exact ⟨List.length_pos_of_ne_nil hne, h4, Or.inl rfl⟩
    have hf := hnone 0 (List.length_pos_of_ne_nil hne); rw [hrem] at hf; cases hf
  · intro i hi hlast h4
    have hlt4 := isA1_last_lt hl (List.ne_nil_of_length_pos (by omega))
    have hpos := ((isA1List_iff l).mp hl).2.1 l[i] (List.getElem_mem hi)
    rw [getElem!_eq hi] at h4
    have heq_last : l[i] = l[l.length - 1]'(by omega) := by congr 1; omega
    omega
  · intro i j hi hj hij h4i h4j
    have hge := isA1_antitone hl hij.le hj; by_contra hnot
    have hge1 := isA1_antitone hl (by omega : i ≤ i + 1) (by omega)
    have hge2 := isA1_antitone hl (by omega : i + 1 ≤ j) hj
    have heq : l[i] = l[i + 1] := by omega
    have hf := hnone (i + 1) (by omega)
    rw [isRemovableAt_of_eq_prev_dvd4 hl (by omega) (by simpa [← heq] using h4i) heq] at hf
    cases hf
  · intro i hi h4i h4next
    have hdiff := isA1_adj_lt_of_even hl hi (Or.inl (even_of_dvd4 h4i))
    have hge := isA1_antitone hl (by omega : i ≤ i + 1) hi
    have hf := hnone (i + 1) hi
    rw [isRemovableAt_of_eq_prev_dvd4 hl hi h4next (by omega)] at hf; cases hf

end Papers.arxiv_2608_05142
