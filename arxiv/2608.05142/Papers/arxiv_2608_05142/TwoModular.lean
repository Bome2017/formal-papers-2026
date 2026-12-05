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
# Map 1: $2$-Modular Conjugation

This module formalizes the bijection $\varphi : \mathcal{D}(n) \to \mathcal{A}_1(n)$ via
$2$-modular Ferrers diagrams and their column sums, proves that $\varphi$ is an involution
with inverse given by the same construction, establishes $r_1(\varphi(\lambda)) = e_1(\lambda)$
and $r_3(\varphi(\lambda)) = e_3(\lambda)$, and verifies the worked example $(5, 3, 2)$.
All proofs use standard Lean axioms only.

## Main declarations

- `Papers.arxiv_2608_05142.twoModularRow`, `twoModularDiagram`, `twoModularCol`,
  `twoModularTranspose`, `twoModularColSumList`: $2$-modular rows, diagrams, and column sums.
- `Papers.arxiv_2608_05142.colBound`, `phiList`: list-level $2$-modular conjugation.
- `Papers.arxiv_2608_05142.phiFun`, `phiEquiv`: the bijection
  $\varphi : \mathcal{D}(n) \simeq \mathcal{A}_1(n)$.
- `Papers.arxiv_2608_05142.r1_phi`, `r3_phi`: transfer of $(e_1, e_3)$ to $(r_1, r_3)$.
- `Papers.arxiv_2608_05142.phi_example`: verification of $(5, 3, 2) \mapsto (6, 3, 1)$.

## Source correspondence

Source file: `main-5.tex` (`arXiv:2608.05142`), Section 2.2: `\label{def:phi}`, and
`\label{lem:phi}`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_05142

/-! ### 2-Modular Rows, Diagrams, and Transposition -/

/-- Row of the $2$-modular diagram representing `m`: `q` copies of `2` if `m = 2 * q`, and `q`
copies of `2` followed by `1` if `m = 2 * q + 1`. -/
def twoModularRow (m : ℕ) : List ℕ :=
  if m % 2 = 0 then List.replicate (m / 2) 2 else List.replicate (m / 2) 2 ++ [1]

/-- Unfolding equation for `twoModularRow`. -/
theorem twoModularRow_def (m : ℕ) :
    twoModularRow m =
      if m % 2 = 0 then List.replicate (m / 2) 2 else List.replicate (m / 2) 2 ++ [1] := by rfl

/-- Sum of the entries in `twoModularRow m` equals `m`. -/
@[simp]
theorem twoModularRow_sum (m : ℕ) : (twoModularRow m).sum = m := by
  rw [twoModularRow_def]; split_ifs <;> simp [List.sum_replicate] <;> omega

/-- Length of `twoModularRow m` equals `(m + 1) / 2`. -/
@[simp]
theorem twoModularRow_length (m : ℕ) : (twoModularRow m).length = (m + 1) / 2 := by
  rw [twoModularRow_def]; split_ifs <;> simp <;> omega

/-- Entry of `twoModularRow m` at 0-based column `c`, defaulting to `0` past the end. -/
theorem twoModularRow_getD (m c : ℕ) :
    (twoModularRow m).getD c 0 =
      if 2 * (c + 1) ≤ m then 2 else if m = 2 * c + 1 then 1 else 0 := by
  rw [twoModularRow_def, List.getD_eq_getElem?_getD]
  by_cases hm : m % 2 = 0
  · simp only [hm, ↓reduceIte, List.getElem?_replicate]; split_ifs <;> simp <;> omega
  · simp only [hm, ↓reduceIte]
    rcases Nat.lt_trichotomy c (m / 2) with hc | rfl | hc
    · rw [List.getElem?_append_left (by simp [hc]), List.getElem?_replicate]
      simp only [hc, ↓reduceIte, Option.getD_some]; split_ifs <;> omega
    · rw [List.getElem?_append_right (by simp)]
      simp only [List.length_replicate, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      split_ifs <;> omega
    · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]; split_ifs <;> omega

/-- The $2$-modular diagram of a partition `p`, listed row by row from `sortedParts p`. -/
def twoModularDiagram {n : ℕ} (p : n.Partition) : List (List ℕ) :=
  (sortedParts p).map twoModularRow

/-- Unfolding equation for `twoModularDiagram`. -/
theorem twoModularDiagram_def {n : ℕ} (p : n.Partition) :
    twoModularDiagram p = (sortedParts p).map twoModularRow := by rfl

/-- Column `c` of a list of diagram rows, retaining all entries present at index `c`. -/
def twoModularCol (rows : List (List ℕ)) (c : ℕ) : List ℕ := rows.filterMap (·[c]?)

/-- Unfolding equation for `twoModularCol`. -/
theorem twoModularCol_def (rows : List (List ℕ)) (c : ℕ) :
    twoModularCol rows c = rows.filterMap (·[c]?) := by rfl

/-- Sum of the entries in column `c` equals the sum of padded `getD` entries across rows. -/
theorem twoModularCol_sum (rows : List (List ℕ)) (c : ℕ) :
    (twoModularCol rows c).sum = (rows.map (fun row ↦ row.getD c 0)).sum := by
  rw [twoModularCol_def]
  induction rows with
  | nil => rfl
  | cons row rs ih =>
    rw [List.filterMap_cons, List.map_cons, List.sum_cons, List.getD_eq_getElem?_getD]
    cases row[c]? <;> simp [ih]

/-- Transposed (conjugated) $2$-modular diagram listing columns `0, ..., maxLen - 1`. -/
def twoModularTranspose (rows : List (List ℕ)) : List (List ℕ) :=
  (List.range (rows.foldr (fun r acc ↦ max r.length acc) 0)).map (twoModularCol rows)

/-- Unfolding equation for `twoModularTranspose`. -/
theorem twoModularTranspose_def (rows : List (List ℕ)) :
    twoModularTranspose rows =
      (List.range (rows.foldr (fun r acc ↦ max r.length acc) 0)).map (twoModularCol rows) := by
  rfl

/-- Column sum at index `c` of the $2$-modular diagram corresponding to a list `l`. -/
def twoModularColSumList (l : List ℕ) (c : ℕ) : ℕ :=
  ((l.map twoModularRow).map (fun row ↦ row.getD c 0)).sum

/-- Unfolding equation for `twoModularColSumList`. -/
theorem twoModularColSumList_def (l : List ℕ) (c : ℕ) :
    twoModularColSumList l c =
      ((l.map twoModularRow).map (fun row ↦ row.getD c 0)).sum := by rfl

/-- `twoModularColSumList l c` equals the sum of column `c` in `l.map twoModularRow`. -/
theorem twoModularColSumList_eq_sum_col (l : List ℕ) (c : ℕ) :
    twoModularColSumList l c = (twoModularCol (l.map twoModularRow) c).sum := by
  rw [twoModularColSumList_def, twoModularCol_sum]

/-- Explicit count formula for `twoModularColSumList l c`. -/
theorem twoModularColSumList_eq (l : List ℕ) (c : ℕ) :
    twoModularColSumList l c =
      2 * (l.filter (2 * (c + 1) ≤ ·)).length + (l.filter (· == 2 * c + 1)).length := by
  rw [twoModularColSumList_def]
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih, twoModularRow_getD]
    by_cases h1 : 2 * (c + 1) ≤ x
    · have h2 : (x == 2 * c + 1) = false := beq_false_of_ne (by omega)
      simp [h1, h2]; omega
    · by_cases h2 : x = 2 * c + 1
      · have h1' : ¬ 2 * (c + 1) ≤ 2 * c + 1 := by omega
        subst h2; simp [h1']; omega
      · simp [h1, h2, beq_false_of_ne h2]

/-! ### List-Level Conjugation `phiList` and Structural Lemmas -/

/-- Number of columns in the $2$-modular diagram of a weakly decreasing list `l`. -/
def colBound (l : List ℕ) : ℕ := (l.head?.getD 0 + 1) / 2

/-- Unfolding equation for `colBound`. -/
theorem colBound_def (l : List ℕ) : colBound l = (l.head?.getD 0 + 1) / 2 := by rfl

/-- List-level $2$-modular conjugation: column sums for `c = 0, ..., colBound l - 1`. -/
def phiList (l : List ℕ) : List ℕ := (List.range (colBound l)).map (twoModularColSumList l)

/-- Unfolding equation for `phiList`. -/
theorem phiList_def (l : List ℕ) :
    phiList l = (List.range (colBound l)).map (twoModularColSumList l) := by rfl

/-- Length of `phiList l` equals `colBound l`. -/
@[simp]
theorem length_phiList (l : List ℕ) : (phiList l).length = colBound l := by
  rw [phiList_def, List.length_map, List.length_range]

/-- Indexing into `phiList l` recovers `twoModularColSumList l`. -/
theorem phiList_getElem (l : List ℕ) {c : ℕ} (_hc : c < (phiList l).length) :
    (phiList l)[c] = twoModularColSumList l c := by
  simp only [phiList_def, List.getElem_map, List.getElem_range]

/-- Indexing into `phiList l` via `getElem!` for `c < colBound l`. -/
theorem phiList_getElem! (l : List ℕ) {c : ℕ} (hc : c < colBound l) :
    (phiList l)[c]! = twoModularColSumList l c := by
  have hc' : c < (phiList l).length := by simpa [length_phiList] using hc
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hc', Option.getD_some,
    phiList_getElem]

private theorem foldr_max_length_twoModularRow {l : List ℕ} (hl : l.SortedGE) :
    (l.map twoModularRow).foldr (fun r acc ↦ max r.length acc) 0 = colBound l := by
  rw [colBound_def]
  cases l with
  | nil => simp
  | cons x xs =>
    simp only [List.map_cons, List.foldr_cons, List.head?_cons, Option.getD_some,
      twoModularRow_length]
    suffices h : ∀ rs : List (List ℕ), (∀ r ∈ rs, r.length ≤ (x + 1) / 2) →
        max ((x + 1) / 2) (rs.foldr (fun r acc ↦ max r.length acc) 0) = (x + 1) / 2 from
      h (xs.map twoModularRow) fun r hr ↦ by
        rcases List.mem_map.mp hr with ⟨y, hy, rfl⟩
        have := List.rel_of_pairwise_cons hl.pairwise hy; rw [twoModularRow_length]; omega
    intro rs hrs
    induction rs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.foldr_cons]
      have := hrs r List.mem_cons_self; have := ih fun u hu ↦ hrs u (List.mem_cons_of_mem _ hu)
      omega

/-- On a weakly decreasing list, `phiList l` lists the row sums of the transposed diagram. -/
theorem phiList_eq_map_sum_transpose {l : List ℕ} (hl : l.SortedGE) :
    phiList l = (twoModularTranspose (l.map twoModularRow)).map List.sum := by
  rw [phiList_def, twoModularTranspose_def, foldr_max_length_twoModularRow hl, List.map_map]
  exact List.map_congr_left fun c _ ↦ twoModularColSumList_eq_sum_col l c

/-- For any partition `p`, `phiList (sortedParts p)` equals the row sums of
`twoModularTranspose (twoModularDiagram p)`. -/
theorem phiList_sortedParts_eq {n : ℕ} (p : n.Partition) :
    phiList (sortedParts p) = (twoModularTranspose (twoModularDiagram p)).map List.sum := by
  rw [twoModularDiagram_def]; exact phiList_eq_map_sum_transpose (sortedParts_sortedGE p)

private theorem filter_ge_split (l : List ℕ) (k : ℕ) :
    (l.filter (k ≤ ·)).length = (l.filter (k + 1 ≤ ·)).length + (l.filter (· == k)).length := by
  induction l with
  | nil => simp | cons _ _ _ => simp only [List.filter_cons]; split_ifs <;> simp_all <;> omega

private theorem filter_beq_length_eq_count (l : List ℕ) (k : ℕ) :
    (l.filter (· == k)).length = l.count k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.count_cons]
    by_cases h : x = k
    · subst h; simp [ih]
    · simp [beq_false_of_ne h, ih]

private theorem filter_ge_succ_count (l : List ℕ) (k : ℕ) :
    (l.filter (k ≤ ·)).length = (l.filter (k + 1 ≤ ·)).length + l.count k := by
  rw [filter_ge_split, filter_beq_length_eq_count]

private theorem twoModularColSumList_eq_add_ge (l : List ℕ) (c : ℕ) :
    twoModularColSumList l c =
      (l.filter (2 * (c + 1) ≤ ·)).length + (l.filter (2 * c + 1 ≤ ·)).length := by
  rw [twoModularColSumList_eq, filter_ge_split l (2 * c + 1)]
  simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.reduceAdd]; omega

private theorem filter_ge_mono (l : List ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (l.filter (k₂ ≤ ·)).length ≤ (l.filter (k₁ ≤ ·)).length := by
  induction l with
  | nil => simp | cons _ _ _ => simp only [List.filter_cons]; split_ifs <;> simp_all <;> omega

private theorem twoModularColSumList_antitone (l : List ℕ) {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) :
    twoModularColSumList l c₂ ≤ twoModularColSumList l c₁ := by
  rw [twoModularColSumList_eq_add_ge, twoModularColSumList_eq_add_ge]
  exact Nat.add_le_add (filter_ge_mono l (by omega)) (filter_ge_mono l (by omega))

private theorem twoModularColSumList_diff (l : List ℕ) (c : ℕ) :
    twoModularColSumList l c - twoModularColSumList l (c + 1) =
      l.count (2 * c + 1) + 2 * l.count (2 * c + 2) + l.count (2 * c + 3) := by
  have h1 := filter_ge_succ_count l (2 * c + 1)
  have h2 := filter_ge_succ_count l (2 * c + 2)
  have h3 := filter_ge_succ_count l (2 * c + 3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3
  rw [twoModularColSumList_eq_add_ge l c, twoModularColSumList_eq_add_ge l (c + 1)]
  simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul]; omega

/-- `phiList l` is weakly decreasing for every list `l`. -/
theorem phiList_sortedGE (l : List ℕ) : (phiList l).SortedGE := by
  refine (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_).sortedGE
  rw [phiList_getElem l hi, phiList_getElem l hj]
  exact twoModularColSumList_antitone l (Nat.le_of_lt hij)

/-- Every entry of `phiList l` is positive when all entries of `l` are positive. -/
theorem pos_of_mem_phiList {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x)
    {x : ℕ} (hx : x ∈ phiList l) : 0 < x := by
  rw [phiList_def, List.mem_map] at hx; rcases hx with ⟨c, hc, rfl⟩
  rw [List.mem_range, colBound_def] at hc
  cases l with
  | nil => simp at hc
  | cons h t =>
    simp only [List.head?_cons, Option.getD_some] at hc
    rw [twoModularColSumList_eq_add_ge]
    simp only [List.filter_cons, show 2 * c + 1 ≤ h by omega, decide_true, ↓reduceIte,
      List.length_cons]; omega

private theorem pairwise_not_odd_eq_imp_count_le_one {xs : List ℕ}
    (hpw : xs.Pairwise (fun a b ↦ Odd a → a ≠ b)) : ∀ x ∈ xs, Odd x → xs.count x ≤ 1 := by
  induction xs with
  | nil => intro _ hx; simp at hx
  | cons a tl ih =>
    intro x hx hodd
    have ha : ∀ b ∈ tl, Odd a → a ≠ b := fun _ hb ↦ List.rel_of_pairwise_cons hpw hb
    rcases List.mem_cons.mp hx with rfl | hmem
    · rw [List.count_cons_self, List.count_eq_zero.mpr (fun h ↦ ha x h hodd rfl)]
    · by_cases hax : a = x
      · subst hax; rw [List.count_cons_self, List.count_eq_zero.mpr (fun h ↦ ha a h hodd rfl)]
      · simp only [List.count_cons, beq_false_of_ne hax, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero]
        exact ih (List.Pairwise.of_cons hpw) x hmem hodd

/-- No odd part appears more than once in `phiList l`. -/
theorem phiList_nodup_odd (l : List ℕ) : ∀ x ∈ phiList l, Odd x → (phiList l).count x ≤ 1 := by
  refine pairwise_not_odd_eq_imp_count_le_one ?_
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij hodd heq ↦ ?_
  rw [phiList_getElem l hi] at heq hodd; rw [phiList_getElem l hj] at heq
  rw [twoModularColSumList_eq_add_ge, twoModularColSumList_eq_add_ge] at heq
  have ha1b1 := filter_ge_mono l (k₁ := 2 * i + 1) (k₂ := 2 * (i + 1)) (by omega)
  have hb2a1 := filter_ge_mono l (k₁ := 2 * (i + 1)) (k₂ := 2 * j + 1) (by omega)
  have ha2b2 := filter_ge_mono l (k₁ := 2 * j + 1) (k₂ := 2 * (j + 1)) (by omega)
  have heq' : twoModularColSumList l i = 2 * (l.filter (2 * (i + 1) ≤ ·)).length := by
    rw [twoModularColSumList_eq_add_ge]; omega
  rw [heq'] at hodd
  exact Nat.not_odd_iff_even.mpr ⟨(l.filter (2 * (i + 1) ≤ ·)).length, by omega⟩ hodd

private theorem list_sum_map_add {α : Type*} (xs : List α) (f g : α → ℕ) :
    (xs.map (fun x ↦ f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with | nil => simp | cons _ _ ih => simp [ih]; omega

private theorem sum_range_getD_eq_sum (row : List ℕ) :
    ∀ M, row.length ≤ M → ((List.range M).map (fun c ↦ row.getD c 0)).sum = row.sum := by
  induction row with
  | nil => intro M _; simp
  | cons x xs ih =>
    intro M hM; cases M with
    | zero => simp at hM
    | succ M' =>
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.getD_cons_zero, List.map_map]
      simp only [Function.comp_def, List.getD_cons_succ, List.sum_cons]
      rw [ih M' (by simpa using hM)]

private theorem sum_range_twoModularColSumList (l : List ℕ) :
    ∀ M, (∀ x ∈ l, (twoModularRow x).length ≤ M) →
      ((List.range M).map (twoModularColSumList l)).sum = l.sum := by
  induction l with
  | nil =>
    intro M _
    rw [List.map_congr_left (f := twoModularColSumList []) (g := fun _ ↦ 0)
      fun _ _ ↦ by simp [twoModularColSumList_def]]; simp
  | cons x xs ih =>
    intro M hM
    have hadd : (List.range M).map (twoModularColSumList (x :: xs)) =
        (List.range M).map (fun c ↦ (twoModularRow x).getD c 0 + twoModularColSumList xs c) :=
      List.map_congr_left fun c _ ↦ by simp [twoModularColSumList_def]
    rw [hadd, list_sum_map_add, sum_range_getD_eq_sum _ M (hM x List.mem_cons_self),
      twoModularRow_sum, ih M (fun y hy ↦ hM y (List.mem_cons_of_mem _ hy)), List.sum_cons]

/-- On a weakly decreasing list, `phiList` preserves the sum of parts. -/
theorem phiList_sum {l : List ℕ} (hl : l.SortedGE) : (phiList l).sum = l.sum := by
  rw [phiList_def]
  refine sum_range_twoModularColSumList l (colBound l) fun y hy ↦ ?_
  rw [twoModularRow_length, colBound_def]
  cases l with
  | nil => simp at hy
  | cons x xs =>
    simp only [List.head?_cons, Option.getD_some]
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact le_rfl
    · have hyx : y ≤ x := List.rel_of_pairwise_cons hl.pairwise hy'; omega

/-- Strictly decreasing positive lists map under `phiList` into `IsA1List`. -/
theorem isA1List_phiList {l : List ℕ} (hgt : l.Pairwise (· > ·)) (hpos : ∀ x ∈ l, 0 < x) :
    IsA1List (phiList l) := by
  rw [isA1List_iff]
  have hcnt : ∀ k, l.count k ≤ 1 := List.nodup_iff_count_le_one.mp (hgt.imp fun h ↦ Nat.ne_of_gt h)
  have hlge : l.SortedGE := (hgt.imp fun h ↦ Nat.le_of_lt h).sortedGE
  refine ⟨phiList_sortedGE l, fun _ hx ↦ pos_of_mem_phiList hpos hx, phiList_nodup_odd l, ?_, ?_⟩
  · intro c hc
    rw [length_phiList] at hc
    rw [phiList_getElem l (by rw [length_phiList]; omega),
      phiList_getElem l (by rw [length_phiList]; omega), a1Gap_def]
    have hdiff := twoModularColSumList_diff l c
    have hc1 := hcnt (2 * c + 1); have hc2 := hcnt (2 * c + 2); have hc3 := hcnt (2 * c + 3)
    have hle := twoModularColSumList_antitone l (c₁ := c) (c₂ := c + 1) (by omega)
    refine ⟨by omega, fun heven ↦ ?_⟩
    rw [twoModularColSumList_eq, filter_beq_length_eq_count] at heven
    rw [twoModularColSumList_eq, filter_beq_length_eq_count] at heven
    rcases heven with ⟨k, hk⟩ | ⟨k, hk⟩
    · omega
    · rw [show 2 * (c + 1) + 1 = 2 * c + 3 by omega] at hk; omega
  · intro hne
    have hlen : 0 < (phiList l).length := List.length_pos_iff.mpr hne
    rw [length_phiList] at hlen
    have hlt : (phiList l).length - 1 < (phiList l).length := by rw [length_phiList]; omega
    rw [List.getLast_eq_getElem, phiList_getElem l hlt, length_phiList]
    cases l with
    | nil => simp [colBound_def] at hlen
    | cons h t =>
      simp only [colBound_def, List.head?_cons, Option.getD_some] at hlen ⊢
      set m := (h + 1) / 2
      have hmax : ∀ y ∈ h :: t, y ≤ 2 * m := fun y hy ↦ by
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · have hyx : y ≤ h := List.rel_of_pairwise_cons hlge.pairwise hy'; omega
      have hfilt : (h :: t).filter (2 * (m - 1 + 1) ≤ ·) = (h :: t).filter (· == 2 * m) := by
        refine List.filter_congr fun y hy ↦ ?_
        have := hmax y hy; rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, beq_iff_eq]; omega
      rw [twoModularColSumList_eq, hfilt, filter_beq_length_eq_count, filter_beq_length_eq_count]
      have ha := hcnt (2 * m); have hb := hcnt (2 * (m - 1) + 1); omega

private theorem lt_filter_ge_length_iff {l : List ℕ} (hl : l.SortedGE) (m i : ℕ)
    (hi : i < l.length) : i < (l.filter (m ≤ ·)).length ↔ m ≤ l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases hx : m ≤ x
    · simp only [hx, decide_true, ↓reduceIte, List.length_cons]
      cases i with
      | zero => simp [hx]
      | succ j =>
        simp only [List.getElem_cons_succ]
        have := ih (List.Pairwise.of_cons hl.pairwise).sortedGE j (by simpa using hi); omega
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hnil : xs.filter (m ≤ ·) = [] := List.filter_eq_nil_iff.mpr fun y hy ↦ by
        have := List.rel_of_pairwise_cons hl.pairwise hy; simp; omega
      rw [hnil, List.length_nil]
      have hix : (x :: xs)[i] ≤ x := by
        cases i with
        | zero => simp
        | succ _ => exact List.rel_of_pairwise_cons hl.pairwise (List.getElem_mem _)
      omega

/-- Under `IsA1List l`, `phiList l` is strictly decreasing. -/
theorem phiList_sortedGT_of_isA1List {l : List ℕ} (hl : IsA1List l) :
    (phiList l).Pairwise (· > ·) := by
  rcases (isA1List_iff l).mp hl with ⟨hlge, _, _, hgap, hlast⟩
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
  rw [phiList_getElem l hi, phiList_getElem l hj]
  suffices hstep : ∀ c, c + 1 < colBound l →
      twoModularColSumList l (c + 1) < twoModularColSumList l c by
    have hi' : i + 1 < colBound l := by rw [length_phiList] at hj; omega
    have := hstep i hi'; have := twoModularColSumList_antitone l (c₁ := i + 1) (c₂ := j) (by omega)
    omega
  intro c hc
  refine lt_of_le_of_ne (twoModularColSumList_antitone l (by omega)) fun heq ↦ ?_
  rw [twoModularColSumList_eq_add_ge, twoModularColSumList_eq_add_ge] at heq
  set a1 := (l.filter (2 * (c + 1) ≤ ·)).length
  set b1 := (l.filter (2 * c + 1 ≤ ·)).length
  set a2 := (l.filter (2 * (c + 1 + 1) ≤ ·)).length
  set b2 := (l.filter (2 * (c + 1) + 1 ≤ ·)).length
  have ha1b1 : a1 ≤ b1 := filter_ge_mono l (by omega)
  have hb2a1 : b2 ≤ a1 := filter_ge_mono l (by omega)
  have ha2b2 : a2 ≤ b2 := filter_ge_mono l (by omega)
  have hb2_pos : 0 < b2 := by
    cases l with
    | nil => simp [colBound_def] at hc
    | cons h t =>
      simp only [colBound_def, List.head?_cons, Option.getD_some] at hc
      simp [b2, show 2 * (c + 1) + 1 ≤ h by omega]
  have hk_pos : 0 < a2 := by omega
  have hk_le : a2 ≤ l.length := List.length_filter_le _ _
  have hlast_ge : 2 * (c + 1 + 1) ≤ l[a2 - 1] :=
    (lt_filter_ge_length_iff hlge (2 * (c + 1 + 1)) (a2 - 1) (by omega)).mp (by omega)
  by_cases hfull : a2 = l.length
  · have hgl := hlast (List.ne_nil_of_length_pos (by omega))
    have hidx : l[a2 - 1] = l[l.length - 1] := by congr 1; omega
    rw [List.getLast_eq_getElem, ← hidx] at hgl; omega
  · have hlt_len : a2 < l.length := by omega
    have hnext_lt : ¬ 2 * c + 1 ≤ l[a2] := fun hle' ↦ by
      have := (lt_filter_ge_length_iff hlge (2 * c + 1) a2 hlt_len).mpr hle'; omega
    have hgap' := (a1Gap_def l[a2 - 1] l[(a2 - 1) + 1]).mp (hgap (a2 - 1) (by omega))
    have hidx : l[(a2 - 1) + 1] = l[a2] := by congr 1; omega
    rw [hidx] at hgap'
    have := hgap'.2 (Or.inl ⟨c + 2, by omega⟩); omega

private theorem list_filter_length_eq_card_range (l : List ℕ) (P : ℕ → Bool) :
    (l.filter P).length = #{i ∈ Finset.range l.length | P l[i]!} := by
  rw [Finset.card_filter]
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons, List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]
    cases hP : P x <;> simp [ih, Nat.add_comm]

private theorem le_twoModularColSumList_iff {l : List ℕ}
    (hodd : ∀ c, l.count (2 * c + 1) ≤ 1) (c k : ℕ) :
    (2 * k + 1 ≤ twoModularColSumList l c ↔ k < (l.filter (2 * c + 1 ≤ ·)).length) ∧
    (2 * (k + 1) ≤ twoModularColSumList l c ↔ k < (l.filter (2 * (c + 1) ≤ ·)).length) := by
  rw [twoModularColSumList_eq_add_ge]
  have hsp := filter_ge_succ_count l (2 * c + 1)
  simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.reduceAdd] at hsp ⊢
  have := hodd c; exact ⟨by omega, by omega⟩

private theorem getElem_le_head_getD {l : List ℕ} (hl : l.SortedGE) {k : ℕ}
    (hk : k < l.length) : l[k] ≤ l.head?.getD 0 := by
  cases l with
  | nil => simp at hk
  | cons _ _ =>
    simp only [List.head?_cons, Option.getD_some]
    cases k with
    | zero => simp
    | succ _ => exact List.rel_of_pairwise_cons hl.pairwise (List.getElem_mem _)

private theorem card_range_filter_phiList (l : List ℕ) (m b : ℕ) (hb : b ≤ colBound l)
    (hiff : ∀ c < colBound l, m ≤ twoModularColSumList l c ↔ c < b) :
    #{c ∈ Finset.range (colBound l) | decide (m ≤ (phiList l)[c]!) = true} = b := by
  have heq :
      ((Finset.range (colBound l)).filter fun c ↦ decide (m ≤ (phiList l)[c]!) = true) =
        Finset.range b := by
    ext c; simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
    exact ⟨fun ⟨hc, hge⟩ ↦ (hiff c hc).mp (by rwa [← phiList_getElem! l hc]),
      fun hcb ↦ ⟨lt_of_lt_of_le hcb hb,
        by rw [phiList_getElem! l (by omega)]; exact (hiff c (by omega)).mpr hcb⟩⟩
  rw [heq, Finset.card_range]

/-- Involution property: `phiList (phiList l) = l` for any weakly decreasing positive list
with no repeated odd parts. -/
theorem phiList_phiList {l : List ℕ} (hl : l.SortedGE) (hpos : ∀ x ∈ l, 0 < x)
    (hodd : ∀ x ∈ l, Odd x → l.count x ≤ 1) : phiList (phiList l) = l := by
  have hcol : colBound (phiList l) = l.length := by
    rw [colBound_def]
    cases l with
    | nil => simp [phiList_def, colBound_def]
    | cons h t =>
      have hpos0 : 0 < h := hpos h List.mem_cons_self
      have hcb : 0 < colBound (h :: t) := by
        rw [colBound_def]; simp only [List.head?_cons, Option.getD_some]; omega
      have hhead : (phiList (h :: t)).head?.getD 0 = twoModularColSumList (h :: t) 0 := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [length_phiList]; exact hcb),
          Option.getD_some, phiList_getElem]
      rw [hhead, twoModularColSumList_eq_add_ge]
      have hsplit := filter_ge_succ_count (h :: t) 1
      have hb0 : ((h :: t).filter (1 ≤ ·)).length = (h :: t).length :=
        List.length_filter_eq_length_iff.mpr fun y hy ↦ by simpa [Nat.succ_le_iff] using hpos y hy
      have hcnt1 : (h :: t).count 1 ≤ 1 := by
        by_cases hm : 1 ∈ h :: t
        · exact hodd 1 hm ⟨0, rfl⟩
        · simp [List.count_eq_zero.mpr hm]
      simp only [Nat.zero_add, Nat.mul_one, Nat.mul_zero, Nat.reduceAdd] at hsplit ⊢
      have hlen_pos : 1 ≤ (h :: t).length := by simp
      omega
  have hc_nodup : ∀ c, l.count (2 * c + 1) ≤ 1 := fun c ↦ by
    by_cases hm : 2 * c + 1 ∈ l
    · exact hodd (2 * c + 1) hm ⟨c, rfl⟩
    · simp [List.count_eq_zero.mpr hm]
  rw [phiList_def, hcol]
  refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  have hk' : k < l.length := by simpa using hk
  have hle_head := getElem_le_head_getD hl hk'
  rw [twoModularColSumList_eq_add_ge, list_filter_length_eq_card_range,
    list_filter_length_eq_card_range, length_phiList]
  have hc1 := card_range_filter_phiList l (2 * k + 1) ((l[k] + 1) / 2)
    (by rw [colBound_def]; omega) fun c _ ↦ by
      rw [(le_twoModularColSumList_iff hc_nodup c k).1, lt_filter_ge_length_iff hl _ k hk']; omega
  have hc2 := card_range_filter_phiList l (2 * (k + 1)) (l[k] / 2)
    (by rw [colBound_def]; omega) fun c _ ↦ by
      rw [(le_twoModularColSumList_iff hc_nodup c k).2, lt_filter_ge_length_iff hl _ k hk']; omega
  omega

/-! ### The Map $\varphi$ and Statistic Transfer -/

/-- Partition-level $2$-modular conjugation map $\varphi$ on `n.Partition`. -/
def phiFun {n : ℕ} (p : n.Partition) : n.Partition :=
  ofPosList n (phiList (sortedParts p))
    (fun _ hx ↦ pos_of_mem_phiList (fun _ hy ↦ pos_of_mem_sortedParts hy) hx)
    (by rw [phiList_sum (sortedParts_sortedGE p), sum_sortedParts])

/-- Unfolding equation for `phiFun`. -/
theorem phiFun_def {n : ℕ} (p : n.Partition) :
    phiFun p = ofPosList n (phiList (sortedParts p))
      (fun _ hx ↦ pos_of_mem_phiList (fun _ hy ↦ pos_of_mem_sortedParts hy) hx)
      (by rw [phiList_sum (sortedParts_sortedGE p), sum_sortedParts]) := by rfl

/-- Sorted parts of `phiFun p` equal `phiList (sortedParts p)`. -/
@[simp]
theorem sortedParts_phiFun {n : ℕ} (p : n.Partition) :
    sortedParts (phiFun p) = phiList (sortedParts p) := by
  rw [phiFun_def]; exact sortedParts_ofPosList (phiList_sortedGE (sortedParts p)) _ _

/-- `phiFun` maps strict partitions of `n` into `A1 n`. -/
theorem phiFun_mem_A1 {n : ℕ} {p : n.Partition} (hp : p ∈ Nat.Partition.distincts n) :
    phiFun p ∈ A1 n := by
  rw [mem_A1, isA1_def, sortedParts_phiFun]
  exact isA1List_phiList (mem_distincts_iff_sortedGT.mp hp) (fun _ hx ↦ pos_of_mem_sortedParts hx)

/-- `phiFun` maps elements of `A1 n` into strict partitions of `n`. -/
theorem phiFun_mem_distincts {n : ℕ} {α : n.Partition} (hα : α ∈ A1 n) :
    phiFun α ∈ Nat.Partition.distincts n := by
  rw [mem_distincts_iff_sortedGT, sortedParts_phiFun]
  exact phiList_sortedGT_of_isA1List ((isA1_def α).mp (mem_A1.mp hα))

/-- Involution property of `phiFun` on partitions without repeated odd parts. -/
theorem phiFun_phiFun {n : ℕ} {p : n.Partition}
    (hodd : ∀ x ∈ sortedParts p, Odd x → (sortedParts p).count x ≤ 1) :
    phiFun (phiFun p) = p := by
  apply sortedParts_injective; rw [sortedParts_phiFun, sortedParts_phiFun]
  exact phiList_phiList (sortedParts_sortedGE p) (fun _ hx ↦ pos_of_mem_sortedParts hx) hodd

/-- The $2$-modular conjugation bijection $\varphi : \mathcal{D}(n) \simeq \mathcal{A}_1(n)$. -/
def phiEquiv (n : ℕ) :
    {p : n.Partition // p ∈ Nat.Partition.distincts n} ≃ {α : n.Partition // α ∈ A1 n} where
  toFun p := ⟨phiFun p.1, phiFun_mem_A1 p.2⟩
  invFun α := ⟨phiFun α.1, phiFun_mem_distincts α.2⟩
  left_inv p := Subtype.ext <| phiFun_phiFun fun x _ _ ↦
    List.nodup_iff_count_le_one.mp (mem_distincts_iff_nodup_sortedParts.mp p.2) x
  right_inv α := Subtype.ext <|
    phiFun_phiFun ((isA1List_iff _).mp ((isA1_def α.1).mp (mem_A1.mp α.2))).2.2.1

/-- Underlying partition of `(phiEquiv n p).1` is `phiFun p.1`. -/
theorem phiEquiv_apply (n : ℕ) (p : {p : n.Partition // p ∈ Nat.Partition.distincts n}) :
    (phiEquiv n p).1 = phiFun p.1 := by rfl

/-- Underlying partition of `((phiEquiv n).symm α).1` is `phiFun α.1`. -/
theorem phiEquiv_symm_apply (n : ℕ) (α : {α : n.Partition // α ∈ A1 n}) :
    ((phiEquiv n).symm α).1 = phiFun α.1 := by rfl

/-- Sorted parts of `(phiEquiv n p).1` equal `phiList (sortedParts p.1)`. -/
@[simp]
theorem phiEquiv_sortedParts (n : ℕ) (p : {p : n.Partition // p ∈ Nat.Partition.distincts n}) :
    sortedParts (phiEquiv n p).1 = phiList (sortedParts p.1) := by
  rw [phiEquiv_apply, sortedParts_phiFun]

/-- Sorted parts of `((phiEquiv n).symm α).1` equal `phiList (sortedParts α.1)`. -/
@[simp]
theorem phiEquiv_symm_sortedParts (n : ℕ) (α : {α : n.Partition // α ∈ A1 n}) :
    sortedParts ((phiEquiv n).symm α).1 = phiList (sortedParts α.1) := by
  rw [phiEquiv_symm_apply, sortedParts_phiFun]

private theorem list_getElem!_eq {l : List ℕ} {i : ℕ} (hi : i < l.length) : l[i]! = l[i] := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem twoModularColSumList_at_half {l : List ℕ} (hgt : l.Pairwise (· > ·))
    {r : ℕ} (hr : r < l.length) (hodd : l[r] % 2 = 1) :
    twoModularColSumList l (l[r] / 2) = 2 * r + 1 := by
  set c := l[r] / 2
  have hval : l[r] = 2 * c + 1 := by omega
  have hnodup : l.Nodup := hgt.imp (fun h ↦ Nat.ne_of_gt h)
  have hcnt1 : (l.filter (· == 2 * c + 1)).length = 1 := by
    rw [filter_beq_length_eq_count]
    have := List.nodup_iff_count_le_one.mp hnodup (2 * c + 1)
    have := List.count_pos_iff.mpr (hval ▸ List.getElem_mem hr); omega
  have hfilt :
      ((Finset.range l.length).filter fun i ↦ decide (2 * (c + 1) ≤ l[i]!)) = Finset.range r := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
    constructor
    · intro ⟨hi, hge⟩
      rw [list_getElem!_eq hi] at hge
      by_contra hri
      rcases eq_or_lt_of_le (show r ≤ i by omega) with rfl | hlt
      · omega
      · have := List.pairwise_iff_getElem.mp hgt r i hr hi hlt; omega
    · intro hir
      have hi : i < l.length := by omega
      refine ⟨hi, ?_⟩
      rw [list_getElem!_eq hi]
      have := List.pairwise_iff_getElem.mp hgt i r hi hr hir; omega
  rw [twoModularColSumList_eq, hcnt1, list_filter_length_eq_card_range, hfilt, Finset.card_range]

private theorem resCount_phi_eq_e {n : ℕ} (p : n.Partition)
    (hp : p ∈ Nat.Partition.distincts n) (a b : ℕ) (ha : a = 1 ∨ a = 3)
    (hb : (a = 1 ∧ b = 1) ∨ (a = 3 ∧ b = 0)) :
    resCount a (phiFun p) =
      #{r ∈ Finset.range (sortedParts p).length |
        (sortedParts p)[r]! % 2 = 1 ∧ (r + 1) % 2 = b} := by
  set l := sortedParts p
  have hgt : l.Pairwise (· > ·) := mem_distincts_iff_sortedGT.mp hp
  have hlge : l.SortedGE := (hgt.imp (fun h ↦ Nat.le_of_lt h)).sortedGE
  have hnodup : l.Nodup := hgt.imp (fun h ↦ Nat.ne_of_gt h)
  rw [resCount_eq_card_range, sortedParts_phiFun, length_phiList]
  refine (Finset.card_bij (fun r _ ↦ l[r]! / 2) ?_ ?_ ?_).symm
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    rcases hr with ⟨hr, hodd, _⟩
    rw [list_getElem!_eq hr] at hodd ⊢
    have := getElem_le_head_getD hlge hr
    have hcb : l[r] / 2 < colBound l := by rw [colBound_def]; omega
    refine ⟨hcb, ?_⟩
    rw [phiList_getElem! l hcb, twoModularColSumList_at_half hgt hr hodd]
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    rw [list_getElem!_eq hr₁.1] at hr₁ heq; rw [list_getElem!_eq hr₂.1] at hr₂ heq
    exact hnodup.getElem_inj_iff.mp (by omega)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_range] at hc ⊢
    rcases hc with ⟨hc, hmod⟩
    rw [phiList_getElem! l hc] at hmod
    have hodd_sum : twoModularColSumList l c % 2 = 1 := by rcases ha with rfl | rfl <;> omega
    have hcnt_odd : (l.filter (· == 2 * c + 1)).length = 1 := by
      rw [twoModularColSumList_eq] at hodd_sum
      rw [filter_beq_length_eq_count] at hodd_sum ⊢
      have := List.nodup_iff_count_le_one.mp hnodup (2 * c + 1); omega
    have hmem : 2 * c + 1 ∈ l := by
      rw [filter_beq_length_eq_count] at hcnt_odd; exact List.count_pos_iff.mp (by omega)
    rcases List.mem_iff_getElem.mp hmem with ⟨r, hr, hval⟩
    refine ⟨r, ?_, by rw [list_getElem!_eq hr, hval]; omega⟩
    rw [list_getElem!_eq hr]
    have hsum := twoModularColSumList_at_half hgt hr (by omega)
    rw [show l[r] / 2 = c by omega] at hsum; rw [hsum] at hmod
    refine ⟨hr, by omega, ?_⟩
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- `phiEquiv` sends the statistic `e1` to `r1`. -/
theorem r1_phi (n : ℕ) (p : {p : n.Partition // p ∈ Nat.Partition.distincts n}) :
    r1 (phiEquiv n p).1 = e1 p.1 := by
  rw [r1_def, phiEquiv_apply, e1_def, e1List_def]
  exact resCount_phi_eq_e p.1 p.2 1 1 (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩)

/-- `phiEquiv` sends the statistic `e3` to `r3`. -/
theorem r3_phi (n : ℕ) (p : {p : n.Partition // p ∈ Nat.Partition.distincts n}) :
    r3 (phiEquiv n p).1 = e3 p.1 := by
  rw [r3_def, phiEquiv_apply, e3_def, e3List_def]
  exact resCount_phi_eq_e p.1 p.2 3 0 (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩)

/-! ### Worked Example -/

/-- Verification of the worked $2$-modular conjugation example on `(5, 3, 2)`. -/
theorem phi_example :
    let p := ofPosList 10 [5, 3, 2] (by decide) rfl
    have hp : p ∈ Nat.Partition.distincts 10 := by
      dsimp only [p]
      rw [mem_distincts_iff_nodup_sortedParts,
        sortedParts_ofPosList (n := 10) (l := [5, 3, 2]) (by decide) (by decide) rfl]
      decide
    twoModularDiagram p = [[2, 2, 1], [2, 1], [2]] ∧
    twoModularTranspose (twoModularDiagram p) = [[2, 2, 2], [2, 1], [1]] ∧
    sortedParts (phiEquiv 10 ⟨p, hp⟩).1 = [6, 3, 1] ∧
    e1 p = 1 ∧ e3 p = 1 ∧
    r1 (phiEquiv 10 ⟨p, hp⟩).1 = 1 ∧ r3 (phiEquiv 10 ⟨p, hp⟩).1 = 1 := by
  intro p hp
  have hsp : sortedParts p = [5, 3, 2] :=
    sortedParts_ofPosList (n := 10) (l := [5, 3, 2]) (by decide) (by decide) rfl
  have hdiag : twoModularDiagram p = [[2, 2, 1], [2, 1], [2]] := by
    rw [twoModularDiagram_def, hsp]; decide
  have hphi : sortedParts (phiEquiv 10 ⟨p, hp⟩).1 = [6, 3, 1] := by
    rw [phiEquiv_sortedParts, hsp]; decide
  refine ⟨hdiag, ?_, hphi, ?_, ?_, ?_, ?_⟩
  · rw [hdiag]; decide
  · rw [e1_def, e1List_def, hsp]; decide
  · rw [e3_def, e3List_def, hsp]; decide
  · rw [r1_def, resCount_eq_card_range, hphi]; decide
  · rw [r3_def, resCount_eq_card_range, hphi]; decide

end Papers.arxiv_2608_05142
