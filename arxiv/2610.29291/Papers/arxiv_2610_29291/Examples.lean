module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Daugherty, Michaela Fahnestock,
   Shawn Huxtable, Michael Larson, Nourah Al Munayes, Storey Peacock, "Counting and constructing
   Latin tableaux", arXiv:2610.29291v1, https://arxiv.org/abs/2610.29291v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29291.Families

/-!
# Concrete Examples from Sections 2 and 3

Concrete formal witnesses for the examples in Sections 2 and 3 of Daugherty et al.
(`arXiv:2610.29291`): dominance `(4, 2, 2) ⊴ (3, 3, 1)`, subpartition `(4, 2, 1) ⊆ (4, 3, 3, 2, 1)`,
lower subpartition `(3, 2, 1)` of `(4, 3, 3, 2, 1)`, non-wideness of `(4, 1, 1)`, wideness of
the five wide partitions of size `6`, `ltCount (3, 2) = 6`, Latinness of `(7, 5, 5, 4, 2)` and
`(6, 4, 4, 2, 2)`, and the self-conjugate non-sufficiency witness `(7, 7, 5, 5, 4, 2, 2)`.

## Main declarations

- `Papers.arxiv_2610_29291.rowLen_ofRowLens_eq_getD`,
  `Papers.arxiv_2610_29291.listIsWideBool`,
  `Papers.arxiv_2610_29291.isWide_ofRowLens_iff_listIsWideBool`: `rowLen` helper and verified
  wideness checker for `YoungDiagram.ofRowLens`.
- `Papers.arxiv_2610_29291.example_dominates_422_331`,
  `Papers.arxiv_2610_29291.example_subpartition_421`,
  `Papers.arxiv_2610_29291.example_lowerSubpartition_321`,
  `Papers.arxiv_2610_29291.example_not_isWide_411`,
  `Papers.arxiv_2610_29291.example_wide_of_six`,
  `Papers.arxiv_2610_29291.example_ltCount_32`,
  `Papers.arxiv_2610_29291.example_isLatin_75542`,
  `Papers.arxiv_2610_29291.example_isLatin_64422`,
  `Papers.arxiv_2610_29291.example_no_symmetric_7755422`.

## Source correspondence

Corresponds to Sections 2 and 3 of Daugherty et al. (`arXiv:2610.29291`).
-/

@[expose] public section

namespace Papers.arxiv_2610_29291

open scoped BigOperators Finset
open YoungDiagram (IsSubpartition IsLowerSubpartition IsWide IsLatin LatinTableau ltCount
  ltCount_def isSubpartition_iff_exists_strictMono)

/-- Row `i` of `YoungDiagram.ofRowLens L hL` has length `L.getD i 0`. -/
theorem rowLen_ofRowLens_eq_getD (L : List ℕ) (hL : L.SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens L hL).rowLen i = L.getD i 0 := by
  by_cases hi : i < L.length
  · rw [YoungDiagram.rowLen_ofRowLens ⟨i, hi⟩,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rfl
  · have hcol : (YoungDiagram.ofRowLens L hL).colLen 0 ≤ i := by
      refine Nat.le_of_not_lt fun hlt ↦ ?_
      have hmem : (i, 0) ∈ YoungDiagram.ofRowLens L hL := YoungDiagram.mem_iff_lt_colLen.mpr hlt
      exact hi (YoungDiagram.mem_ofRowLens.mp hmem).1
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hcol,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hi), Option.getD_none]

private theorem rowLen_ofRowLens_add_eq (L : List ℕ) (hL : L.SortedGE) (d i : ℕ) :
    (YoungDiagram.ofRowLens L hL).rowLen (i + d) =
      (YoungDiagram.ofRowLens (L.drop d)
        (hL.pairwise.sublist (List.drop_sublist d L)).sortedGE).rowLen i := by
  rw [rowLen_ofRowLens_eq_getD, rowLen_ofRowLens_eq_getD, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_drop, add_comm d i]

private theorem colLen_ofRowLens_eq_countP (M : List ℕ) (hM : M.SortedGE) (j : ℕ) :
    (YoungDiagram.ofRowLens M hM).colLen j = M.countP (fun x ↦ decide (j < x)) := by
  induction M with
  | nil =>
    refine eq_of_forall_lt_iff fun i ↦ ?_
    simp [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen,
      rowLen_ofRowLens_eq_getD]
  | cons x xs ih =>
    have hxs : xs.SortedGE := hM.pairwise.tail.sortedGE
    refine eq_of_forall_lt_iff fun i ↦ ?_
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen,
      rowLen_ofRowLens_eq_getD]
    by_cases hjx : j < x
    · simp only [List.countP_cons, hjx, decide_true, ↓reduceIte]
      cases i with
      | zero => simp [hjx]
      | succ i =>
        simp only [List.getD_cons_succ, Nat.add_lt_add_iff_right, ← ih hxs,
          ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen,
          rowLen_ofRowLens_eq_getD]
    · have hzero : xs.countP (fun y ↦ decide (j < y)) = 0 := List.countP_eq_zero.mpr fun y hy ↦ by
        have hyx : y ≤ x := hM.pairwise.rel_head_tail hy
        simp only [decide_eq_true_eq]
        omega
      simp only [List.countP_cons, hjx, decide_false, Bool.false_eq_true, ↓reduceIte, hzero,
        add_zero, Nat.not_lt_zero, iff_false, not_lt]
      cases i with
      | zero => simp only [List.getD_cons_zero]; omega
      | succ i =>
        simp only [List.getD_cons_succ]
        by_cases hi : i < xs.length
        · rw [List.getD_eq_getElem _ _ hi]
          exact (hM.pairwise.rel_head_tail (List.getElem_mem _)).trans (Nat.le_of_not_lt hjx)
        · rw [List.getD_eq_default _ _ (Nat.not_lt.mp hi)]
          exact Nat.zero_le _

/-- Number of rows of `M : List ℕ` strictly exceeding `j`. -/
def listColLen (M : List ℕ) (j : ℕ) : ℕ :=
  M.countP (fun x ↦ decide (j < x))

private theorem sum_range_rowLen_ofRowLens (M : List ℕ) (hM : M.SortedGE) (r : ℕ) :
    ∑ i ∈ Finset.range r, (YoungDiagram.ofRowLens M hM).rowLen i = (M.take r).sum := by
  induction M generalizing r with
  | nil => simp [rowLen_ofRowLens_eq_getD]
  | cons x xs ih =>
    rcases r with _ | r
    · simp
    · have hxs : xs.SortedGE := hM.pairwise.tail.sortedGE
      have hrest : ∑ i ∈ Finset.range r, (YoungDiagram.ofRowLens (x :: xs) hM).rowLen (i + 1) =
          ∑ i ∈ Finset.range r, (YoungDiagram.ofRowLens xs hxs).rowLen i :=
        Finset.sum_congr rfl fun i _ ↦ by simp [rowLen_ofRowLens_eq_getD]
      rw [Finset.sum_range_succ', List.take_succ_cons, List.sum_cons, rowLen_ofRowLens_eq_getD,
        List.getD_cons_zero, hrest, ih hxs r, add_comm]

private theorem sum_range_colLen_ofRowLens (M : List ℕ) (hM : M.SortedGE) (r : ℕ) :
    ∑ j ∈ Finset.range r, (YoungDiagram.ofRowLens M hM).colLen j =
      ((List.range r).map (listColLen M)).sum := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, ih, listColLen, colLen_ofRowLens_eq_countP M hM r]

/-- Boolean decision procedure checking whether a weakly decreasing list `M` dominates its
conjugate. -/
def listDominatesTransposeBool (M : List ℕ) : Bool :=
  let B := max M.length (M.headD 0)
  (List.range (B + 1)).all fun r ↦
    decide (((List.range r).map (listColLen M)).sum ≤ (M.take r).sum)

private theorem dominates_transpose_ofRowLens_iff (M : List ℕ) (hM : M.SortedGE) :
    (YoungDiagram.ofRowLens M hM).Dominates (YoungDiagram.ofRowLens M hM).transpose ↔
      listDominatesTransposeBool M = true := by
  rw [YoungDiagram.dominates_iff]
  simp only [YoungDiagram.rowLen_transpose, listDominatesTransposeBool, List.all_eq_true,
    List.mem_range, decide_eq_true_eq]
  set B := max M.length (M.headD 0)
  have hcol_zero : ∀ j, M.headD 0 ≤ j → (YoungDiagram.ofRowLens M hM).colLen j = 0 := fun j hj ↦ by
    rw [colLen_ofRowLens_eq_countP M hM j, List.countP_eq_zero]
    intro y hy
    have hle : y ≤ M.headD 0 := by
      cases M with
      | nil => simp at hy
      | cons a as =>
        rcases List.mem_cons.mp hy with rfl | hy' <;>
          [exact le_rfl; exact hM.pairwise.rel_head_tail hy']
    simp only [decide_eq_true_eq]
    omega
  constructor
  · intro h r _
    rw [← sum_range_colLen_ofRowLens M hM r, ← sum_range_rowLen_ofRowLens M hM r]
    exact h r
  · intro h r
    rw [sum_range_colLen_ofRowLens M hM r, sum_range_rowLen_ofRowLens M hM r]
    by_cases hr : r < B + 1
    · exact h r hr
    · have hBr : B ≤ r := by omega
      have hB := h B (Nat.lt_succ_self B)
      rw [← sum_range_colLen_ofRowLens M hM r, ← sum_range_rowLen_ofRowLens M hM r]
      rw [← sum_range_colLen_ofRowLens M hM B, ← sum_range_rowLen_ofRowLens M hM B] at hB
      have hcol_eq : ∑ j ∈ Finset.range r, (YoungDiagram.ofRowLens M hM).colLen j =
          ∑ j ∈ Finset.range B, (YoungDiagram.ofRowLens M hM).colLen j :=
        (Finset.sum_subset (Finset.range_subset_range.mpr hBr) fun j _ hj' ↦
          hcol_zero j ((le_max_right _ _).trans
            (Nat.le_of_not_lt (mt Finset.mem_range.mpr hj')))).symm
      have hrow_eq : ∑ i ∈ Finset.range r, (YoungDiagram.ofRowLens M hM).rowLen i =
          ∑ i ∈ Finset.range B, (YoungDiagram.ofRowLens M hM).rowLen i :=
        (Finset.sum_subset (Finset.range_subset_range.mpr hBr) fun i _ hi' ↦ by
          rw [rowLen_ofRowLens_eq_getD, List.getD_eq_default _ _
            ((le_max_left _ _).trans (Nat.le_of_not_lt (mt Finset.mem_range.mpr hi')))]).symm
      rw [hcol_eq, hrow_eq]
      exact hB

/-- Boolean decision procedure checking whether a weakly decreasing list `L` specifies a wide
Young diagram. -/
def listIsWideBool (L : List ℕ) : Bool :=
  (List.range (L.length + 1)).all fun d ↦ listDominatesTransposeBool (L.drop d)

/-- Soundness and completeness of `listIsWideBool` for `IsWide (YoungDiagram.ofRowLens L hL)`. -/
theorem isWide_ofRowLens_iff_listIsWideBool (L : List ℕ) (hL : L.SortedGE) :
    IsWide (YoungDiagram.ofRowLens L hL) ↔ listIsWideBool L = true := by
  rw [isWide_iff_forall_isLowerSubpartition]
  simp only [listIsWideBool, List.all_eq_true, List.mem_range]
  constructor
  · intro h d _
    let hdrop : (L.drop d).SortedGE := (hL.pairwise.sublist (List.drop_sublist d L)).sortedGE
    rw [← dominates_transpose_ofRowLens_iff (L.drop d) hdrop]
    exact h (YoungDiagram.ofRowLens (L.drop d) hdrop)
      (YoungDiagram.isLowerSubpartition_iff.mpr
        ⟨d, fun i ↦ (rowLen_ofRowLens_add_eq L hL d i).symm⟩)
  · intro h ν hν
    obtain ⟨d, hd⟩ := YoungDiagram.isLowerSubpartition_iff.mp hν
    by_cases hdl : d ≤ L.length
    · let hdrop : (L.drop d).SortedGE := (hL.pairwise.sublist (List.drop_sublist d L)).sortedGE
      have hν_eq : ν = YoungDiagram.ofRowLens (L.drop d) hdrop := YoungDiagram.rowLen_injective
        (funext fun i ↦ (hd i).trans (rowLen_ofRowLens_add_eq L hL d i))
      rw [hν_eq, dominates_transpose_ofRowLens_iff (L.drop d) hdrop]
      exact h d (Nat.lt_succ_of_le hdl)
    · have hν_eq : ν = ⊥ := YoungDiagram.rowLen_injective (funext fun i ↦ by
        rw [hd i, rowLen_ofRowLens_eq_getD, List.getD_eq_default _ _ (by omega),
          YoungDiagram.rowLen_bot])
      rw [hν_eq, YoungDiagram.dominates_iff]
      simp [YoungDiagram.rowLen_transpose]

/-- The Young diagram `(4, 2, 2)` dominates `(3, 3, 1)`. -/
theorem example_dominates_422_331 :
    (YoungDiagram.ofRowLens [4, 2, 2] (by decide)).Dominates
      (YoungDiagram.ofRowLens [3, 3, 1] (by decide)) := by
  rw [YoungDiagram.dominates_iff]
  intro k
  rcases Nat.lt_or_ge k 3 with hk | hk
  · interval_cases k <;> simp [Finset.sum_range_succ, rowLen_ofRowLens_eq_getD]
  · have hsum : ∀ (L : List ℕ) (hL : L.SortedGE), L.length ≤ k →
        ∑ i ∈ Finset.range k, (YoungDiagram.ofRowLens L hL).rowLen i =
          ∑ i ∈ Finset.range L.length, (YoungDiagram.ofRowLens L hL).rowLen i :=
        fun L hL hlen ↦ by
      refine (Finset.sum_subset (Finset.range_subset_range.mpr hlen) fun i _ hi' ↦ ?_).symm
      rw [rowLen_ofRowLens_eq_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hi')),
        Option.getD_none]
    have hk1 : ([4, 2, 2] : List ℕ).length ≤ k := by simpa using hk
    have hk2 : ([3, 3, 1] : List ℕ).length ≤ k := by simpa using hk
    rw [hsum [4, 2, 2] _ hk1, hsum [3, 3, 1] _ hk2]
    simp [Finset.sum_range_succ, rowLen_ofRowLens_eq_getD]

/-- `(4, 2, 1)` is a subpartition of `(4, 3, 3, 2, 1)`. -/
theorem example_subpartition_421 :
    IsSubpartition (YoungDiagram.ofRowLens [4, 2, 1] (by decide))
      (YoungDiagram.ofRowLens [4, 3, 3, 2, 1] (by decide)) := by
  rw [isSubpartition_iff_exists_strictMono]
  refine ⟨fun i ↦ if i = 0 then 0 else if i = 1 then 3 else i + 2,
    fun a b hab ↦ by dsimp only; split_ifs <;> omega, fun i hi ↦ ?_⟩
  have hcol : (YoungDiagram.ofRowLens [4, 2, 1] (by decide)).colLen 0 ≤ 3 :=
    Nat.le_of_not_lt fun hlt ↦ by
      have hm := (YoungDiagram.mem_ofRowLens.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)).1
      simp at hm
  have hi3 : i < 3 := hi.trans_le hcol
  have hcol5 : 4 < (YoungDiagram.ofRowLens [4, 3, 3, 2, 1] (by decide)).colLen 0 := by
    have hpos : 0 < (YoungDiagram.ofRowLens [4, 3, 3, 2, 1] (by decide)).rowLen 4 := by
      simp [rowLen_ofRowLens_eq_getD]
    exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)
  interval_cases i <;> simp [rowLen_ofRowLens_eq_getD] <;> omega

/-- `(3, 2, 1)` is a lower subpartition of `(4, 3, 3, 2, 1)`. -/
theorem example_lowerSubpartition_321 :
    IsLowerSubpartition (YoungDiagram.ofRowLens [3, 2, 1] (by decide))
      (YoungDiagram.ofRowLens [4, 3, 3, 2, 1] (by decide)) := by
  rw [YoungDiagram.isLowerSubpartition_iff]
  refine ⟨2, fun i ↦ ?_⟩
  rcases Nat.lt_or_ge i 4 with hi | hi
  · interval_cases i <;> simp [rowLen_ofRowLens_eq_getD]
  · have h1 : ([3, 2, 1] : List ℕ).length ≤ i := by simpa using (by omega : 3 ≤ i)
    have h2 : ([4, 3, 3, 2, 1] : List ℕ).length ≤ i + 2 := by simpa using (by omega : 5 ≤ i + 2)
    simp [rowLen_ofRowLens_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none h1,
      List.getElem?_eq_none h2]

/-- `(4, 1, 1)` is not wide because its subpartition `(1, 1)` fails to dominate `(2)`. -/
theorem example_not_isWide_411 : ¬ IsWide (YoungDiagram.ofRowLens [4, 1, 1] (by decide)) := by
  intro hwide
  have hsub : IsLowerSubpartition (YoungDiagram.ofRowLens [1, 1] (by decide))
      (YoungDiagram.ofRowLens [4, 1, 1] (by decide)) :=
    YoungDiagram.isLowerSubpartition_iff.mpr ⟨1, fun i ↦ by
      rcases Nat.lt_or_ge i 3 with hi | hi
      · interval_cases i <;> simp [rowLen_ofRowLens_eq_getD]
      · have h1 : ([1, 1] : List ℕ).length ≤ i := by simpa using (by omega : 2 ≤ i)
        have h2 : ([4, 1, 1] : List ℕ).length ≤ i + 1 := by simpa using (by omega : 3 ≤ i + 1)
        simp [rowLen_ofRowLens_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none h1,
          List.getElem?_eq_none h2]⟩
  have hdom := (hwide.isLowerSubpartition hsub).colLen_zero_le_rowLen_zero
  have hcol : (YoungDiagram.ofRowLens [1, 1] (by decide)).colLen 0 = 2 := by
    refine eq_of_forall_lt_iff fun i ↦ ?_
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_ofRowLens_eq_getD]
    rcases Nat.lt_or_ge i 2 with hi | hi
    · interval_cases i <;> simp
    · have hlen : ([1, 1] : List ℕ).length ≤ i := by simpa using hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
      omega
  have hrow0 : (YoungDiagram.ofRowLens [1, 1] (by decide)).rowLen 0 = 1 := by
    simp [rowLen_ofRowLens_eq_getD]
  omega

/-- The five wide Young diagrams of size `6`: `(6)`, `(5, 1)`, `(4, 2)`, `(3, 3)`, and
`(3, 2, 1)`. -/
theorem example_wide_of_six :
    IsWide (YoungDiagram.ofRowLens [6] (by decide)) ∧
    IsWide (YoungDiagram.ofRowLens [5, 1] (by decide)) ∧
    IsWide (YoungDiagram.ofRowLens [4, 2] (by decide)) ∧
    IsWide (YoungDiagram.ofRowLens [3, 3] (by decide)) ∧
    IsWide (YoungDiagram.ofRowLens [3, 2, 1] (by decide)) := by
  have isStrict_of_strict : ∀ (L : List ℕ) (hL : L.SortedGE),
      L.Pairwise (· > ·) → (YoungDiagram.ofRowLens L hL).IsStrictPartition := fun L hL hst ↦ by
    rw [YoungDiagram.isStrictPartition_iff_rowLen_succ_lt]
    intro i hi
    rw [rowLen_ofRowLens_eq_getD] at hi
    rw [rowLen_ofRowLens_eq_getD, rowLen_ofRowLens_eq_getD]
    by_cases hi1 : i + 1 < L.length
    · have hi0 : i < L.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0,
        List.getElem?_eq_getElem hi1, Option.getD_some]
      exact (List.pairwise_iff_getElem.mp hst) i (i + 1) hi0 hi1 (Nat.lt_succ_self i)
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hi1),
        Option.getD_none]
      exact hi
  refine ⟨isWide_of_isStrictPartition (isStrict_of_strict [6] _ (by decide)),
    isWide_of_isStrictPartition (isStrict_of_strict [5, 1] _ (by decide)),
    isWide_of_isStrictPartition (isStrict_of_strict [4, 2] _ (by decide)),
    ?_,
    isWide_of_isStrictPartition (isStrict_of_strict [3, 2, 1] _ (by decide))⟩
  refine isWide_of_colLen_le_rowLen_last ?_
  have hcol : (YoungDiagram.ofRowLens [3, 3] (by decide)).colLen 0 = 2 := by
    refine eq_of_forall_lt_iff fun i ↦ ?_
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_ofRowLens_eq_getD]
    rcases Nat.lt_or_ge i 2 with hi | hi
    · interval_cases i <;> simp
    · have hlen : ([3, 3] : List ℕ).length ≤ i := by simpa using hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
      omega
  rw [hcol]
  simp [rowLen_ofRowLens_eq_getD]

/-- The Young diagram `(3, 2)` has `ltCount (YoungDiagram.ofRowLens [3, 2] _) = 6` Latin tableaux.
-/
theorem example_ltCount_32 : ltCount (YoungDiagram.ofRowLens [3, 2] (by decide)) = 6 := by
  let lam := YoungDiagram.ofRowLens [3, 2] (by decide)
  have hrow0 : lam.rowLen 0 = 3 := by simp [lam, rowLen_ofRowLens_eq_getD]
  have hrow1 : lam.rowLen 1 = 2 := by simp [lam, rowLen_ofRowLens_eq_getD]
  have hrow : ∀ i, lam.rowLen i = if i = 0 then 3 else if i = 1 then 2 else 0 := fun i ↦ by
    rcases Nat.lt_or_ge i 2 with hi | hi
    · interval_cases i <;> simp [hrow0, hrow1]
    · have hlen : ([3, 2] : List ℕ).length ≤ i := by simpa using hi
      simp only [lam, rowLen_ofRowLens_eq_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none hlen, Option.getD_none]
      split_ifs <;> omega
  let r10 : Equiv.Perm (Fin 3) → ℕ := fun σ ↦
    if (σ 0).val = 0 then 2 else if (σ 0).val = 1 then 1 else if (σ 1).val = 0 then 1 else 2
  let r11 : Equiv.Perm (Fin 3) → ℕ := fun σ ↦
    if (σ 0).val = 0 then 1 else if (σ 0).val = 1 then 2 else if (σ 1).val = 0 then 2 else 1
  let f : Equiv.Perm (Fin 3) → ℕ → ℕ → ℕ := fun σ i j ↦
    if h : (i, j) ∈ lam then
      if hi0 : i = 0 then (σ ⟨j, by
        have hlt := YoungDiagram.mem_iff_lt_rowLen.mp h
        rw [hi0, hrow0] at hlt
        exact hlt⟩).val + 1
      else if j = 0 then r10 σ else r11 σ
    else 0
  have hf_mem : ∀ σ i j, (i, j) ∈ lam →
      f σ i j ∈ Finset.Icc 1 (lam.rowLen i) := fun σ i j hij ↦ by
    have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hij
    simp only [f, hij, ↓reduceDIte]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceDIte, hrow0, Finset.mem_Icc]
      omega
    · have hi1 : i = 1 := by
        rw [hrow i] at hlt
        split_ifs at hlt <;> omega
      subst hi1
      simp only [hi0, ↓reduceDIte, hrow1, Finset.mem_Icc]
      by_cases hj0 : j = 0 <;> simp only [hj0, ↓reduceIte, r10, r11] <;> split_ifs <;> omega
  have hf_row : ∀ σ i, Set.InjOn (fun j ↦ f σ i j) {j | (i, j) ∈ lam} :=
    fun σ i j₁ hj₁ j₂ hj₂ heq ↦ by
      change (i, j₁) ∈ lam at hj₁
      change (i, j₂) ∈ lam at hj₂
      have h1 := YoungDiagram.mem_iff_lt_rowLen.mp hj₁
      have h2 := YoungDiagram.mem_iff_lt_rowLen.mp hj₂
      simp only [f, hj₁, hj₂, ↓reduceDIte] at heq
      by_cases hi0 : i = 0
      · subst hi0
        simp only [↓reduceDIte] at heq
        have hfin : (⟨j₁, by rw [hrow0] at h1; exact h1⟩ : Fin 3) =
            ⟨j₂, by rw [hrow0] at h2; exact h2⟩ :=
          σ.injective (Fin.ext (by omega))
        exact congrArg Fin.val hfin
      · have hi1 : i = 1 := by
          rw [hrow i] at h1
          split_ifs at h1 <;> omega
        subst hi1
        simp only [hi0, ↓reduceDIte] at heq
        rw [hrow1] at h1 h2
        by_cases hj10 : j₁ = 0 <;> by_cases hj20 : j₂ = 0 <;>
          simp only [hj10, hj20, ↓reduceIte, r10, r11] at heq
        · omega
        · split_ifs at heq <;> omega
        · split_ifs at heq <;> omega
        · omega
  have hf_col : ∀ σ j, Set.InjOn (fun i ↦ f σ i j) {i | (i, j) ∈ lam} :=
    fun σ j i₁ hi₁ i₂ hi₂ heq ↦ by
      change (i₁, j) ∈ lam at hi₁
      change (i₂, j) ∈ lam at hi₂
      have h1 := YoungDiagram.mem_iff_lt_rowLen.mp hi₁
      have h2 := YoungDiagram.mem_iff_lt_rowLen.mp hi₂
      simp only [f, hi₁, hi₂, ↓reduceDIte] at heq
      have hi1_lt : i₁ = 0 ∨ i₁ = 1 := by rw [hrow i₁] at h1; split_ifs at h1 <;> omega
      have hi2_lt : i₂ = 0 ∨ i₂ = 1 := by rw [hrow i₂] at h2; split_ifs at h2 <;> omega
      have h01 : (σ 0).val ≠ (σ 1).val := fun h ↦ σ.injective.ne (by decide) (Fin.ext h)
      have hz : ∀ h : 0 < 3, (⟨0, h⟩ : Fin 3) = 0 := fun _ ↦ rfl
      have ho : ∀ h : 1 < 3, (⟨1, h⟩ : Fin 3) = 1 := fun _ ↦ rfl
      have h00_1 : (σ 0).val = 0 ∨ (σ 0).val = 1 ∨ (σ 0).val = 2 := by omega
      have h01_1 : (σ 1).val = 0 ∨ (σ 1).val = 1 ∨ (σ 1).val = 2 := by omega
      rcases hi1_lt with rfl | rfl <;> rcases hi2_lt with rfl | rfl
      · rfl
      · simp only [↓reduceDIte, dite_eq_right_iff.mpr fun h ↦ absurd h Nat.one_ne_zero] at heq
        have hj_lt : j = 0 ∨ j = 1 := by rw [hrow1] at h2; omega
        rcases hj_lt with rfl | rfl
        · simp only [↓reduceIte, r10, hz] at heq
          split_ifs at heq <;> omega
        · simp only [Nat.one_ne_zero, ↓reduceIte, r11, ho] at heq
          split_ifs at heq <;> omega
      · simp only [↓reduceDIte, dite_eq_right_iff.mpr fun h ↦ absurd h Nat.one_ne_zero] at heq
        have hj_lt : j = 0 ∨ j = 1 := by rw [hrow1] at h1; omega
        rcases hj_lt with rfl | rfl
        · simp only [↓reduceIte, r10, hz] at heq
          split_ifs at heq <;> omega
        · simp only [Nat.one_ne_zero, ↓reduceIte, r11, ho] at heq
          split_ifs at heq <;> omega
      · rfl
  let fwd : LatinTableau lam → Equiv.Perm (Fin 3) := fun S ↦
    Equiv.ofBijective (fun j : Fin 3 ↦ ⟨S.val 0 j.val - 1, by
      have hmem : (0, j.val) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [hrow0]; omega)
      have hIcc := S.val_mem_Icc_rowLen hmem
      rw [hrow0] at hIcc
      simp only [Finset.mem_Icc] at hIcc
      omega⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ by
        have ha : (0, a.val) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [hrow0]; omega)
        have hb : (0, b.val) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [hrow0]; omega)
        have ha1 := (Finset.mem_Icc.mp (S.val_mem_Icc_rowLen ha)).1
        have hb1 := (Finset.mem_Icc.mp (S.val_mem_Icc_rowLen hb)).1
        have heq_val : S.val 0 a.val = S.val 0 b.val := by
          have := congrArg Fin.val hab
          dsimp at this
          omega
        exact Fin.ext (S.row_injOn 0 ha hb heq_val), rfl⟩)
  have hfwd_apply : ∀ (S : LatinTableau lam) (j : Fin 3), (fwd S j).val = S.val 0 j.val - 1 :=
    fun _ _ ↦ rfl
  have hequiv : LatinTableau lam ≃ Equiv.Perm (Fin 3) :=
    { toFun := fwd
      invFun := fun σ ↦
        LatinTableau.mkOfRowIcc (f σ)
          (fun i j hij ↦ by simp only [f, hij, ↓reduceDIte])
          (hf_mem σ) (hf_row σ) (hf_col σ)
      left_inv := fun S ↦ by
        ext i j
        by_cases hij : (i, j) ∈ lam
        · have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hij
          have hi_lt : i = 0 ∨ i = 1 := by rw [hrow i] at hlt; split_ifs at hlt <;> omega
          have hm00 : (0, 0) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [hrow0]; omega)
          have hm01 : (0, 1) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [hrow0]; omega)
          have hm10 : (1, 0) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [hrow1]; omega)
          have hm11 : (1, 1) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [hrow1]; omega)
          have hS00 := S.val_mem_Icc_rowLen hm00
          have hS01 := S.val_mem_Icc_rowLen hm01
          have hS10 := S.val_mem_Icc_rowLen hm10
          have hS11 := S.val_mem_Icc_rowLen hm11
          rw [hrow0] at hS00 hS01
          rw [hrow1] at hS10 hS11
          have hne_row0 : S.val 0 0 ≠ S.val 0 1 := S.row_ne hm00 hm01 (by decide)
          have hne_row1 : S.val 1 0 ≠ S.val 1 1 := S.row_ne hm10 hm11 (by decide)
          have hne_col0 : S.val 0 0 ≠ S.val 1 0 := S.col_ne hm00 hm10 (by decide)
          have hne_col1 : S.val 0 1 ≠ S.val 1 1 := S.col_ne hm01 hm11 (by decide)
          rcases Finset.mem_Icc.mp hS00 with ⟨h00a, h00b⟩
          rcases Finset.mem_Icc.mp hS01 with ⟨h01a, h01b⟩
          rcases Finset.mem_Icc.mp hS10 with ⟨h10a, h10b⟩
          rcases Finset.mem_Icc.mp hS11 with ⟨h11a, h11b⟩
          have hf0 : (fwd S 0).val = S.val 0 0 - 1 := hfwd_apply S 0
          have hf1 : (fwd S 1).val = S.val 0 1 - 1 := hfwd_apply S 1
          rcases hi_lt with rfl | rfl
          · simp only [LatinTableau.mkOfRowIcc_val, f, hij, ↓reduceDIte]
            rw [hfwd_apply]
            dsimp only
            have h1 := (Finset.mem_Icc.mp (S.val_mem_Icc_rowLen hij)).1
            omega
          · have hj2 : j = 0 ∨ j = 1 := by rw [hrow1] at hlt; omega
            rcases hj2 with rfl | rfl <;>
            · simp only [LatinTableau.mkOfRowIcc_val, f, hij, ↓reduceDIte, Nat.one_ne_zero, r10,
                r11, hf0, hf1]
              by_cases h1 : S.val 0 0 = 1 <;> by_cases h2 : S.val 0 0 = 2 <;>
                by_cases h3 : S.val 0 1 = 1
              all_goals
                simp only [h1, h2, h3, ↓reduceIte]
                norm_num
                (try split_ifs) <;> omega
        · rw [S.val_eq_zero_of_notMem i j hij]
          simp only [LatinTableau.mkOfRowIcc_val, f, hij, ↓reduceDIte]
      right_inv := fun σ ↦ by
        ext j
        have hm : (0, j.val) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [hrow0]; omega)
        rw [hfwd_apply]
        simp only [LatinTableau.mkOfRowIcc_val, f, hm, ↓reduceDIte, Fin.eta]
        omega }
  rw [ltCount_def, Fintype.card_congr hequiv, Fintype.card_perm, Fintype.card_fin]
  rfl

/-! ### Concrete Examples from Section 3 -/

/-- The Young diagram `(7, 5, 5, 4, 2)` is Latin (witnessed using repeated part `5` and gap
`m = 3`). -/
theorem example_isLatin_75542 :
    IsLatin (YoungDiagram.ofRowLens [7, 5, 5, 4, 2] (by decide)) := by
  refine isLatin_of_repeated_part_exists_gap (r := 1) (p := 5) (m := 3) ?_
    (by simp [rowLen_ofRowLens_eq_getD]) (by simp [rowLen_ofRowLens_eq_getD]) ?_ (by decide)
    (by decide) ?_ ?_
  · rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_ofRowLens_eq_getD]
    decide
  · intro i₁ i₂ h12 hi₂ hne
    have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hi₂
    have hi₂_lt : i₂ < 5 := by
      by_contra! hge
      have hlen : ([7, 5, 5, 4, 2] : List ℕ).length ≤ i₂ := by simpa using hge
      rw [rowLen_ofRowLens_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen,
        Option.getD_none] at hlt
      omega
    have hi₁_lt : i₁ < 5 := by omega
    interval_cases i₁ <;> interval_cases i₂ <;> simp_all [rowLen_ofRowLens_eq_getD]
  · intro j
    rcases Nat.lt_or_ge j 5 with hj | hj
    · interval_cases j <;> simp [rowLen_ofRowLens_eq_getD]
    · have hlen : ([7, 5, 5, 4, 2] : List ℕ).length ≤ j := by simpa using hj
      simp [rowLen_ofRowLens_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
  · intro j
    rcases Nat.lt_or_ge j 5 with hj | hj
    · interval_cases j <;> simp [rowLen_ofRowLens_eq_getD]
    · have hlen : ([7, 5, 5, 4, 2] : List ℕ).length ≤ j := by simpa using hj
      simp [rowLen_ofRowLens_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]

/-- The Young diagram `(6, 4, 4, 2, 2)` is Latin (witnessed using common divisor `w = 2`). -/
theorem example_isLatin_64422 :
    IsLatin (YoungDiagram.ofRowLens [6, 4, 4, 2, 2] (by decide)) := by
  refine isLatin_of_gcd_ge_maxMult (w := 2) (by decide) ?_ ?_
  · intro i
    rcases Nat.lt_or_ge i 5 with hi | hi
    · interval_cases i <;> simp [rowLen_ofRowLens_eq_getD]
    · have hlen : ([6, 4, 4, 2, 2] : List ℕ).length ≤ i := by simpa using hi
      simp [rowLen_ofRowLens_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
  · intro k hk
    have hcol : (YoungDiagram.ofRowLens [6, 4, 4, 2, 2] (by decide)).colLen 0 = 5 := by
      refine eq_of_forall_lt_iff fun i ↦ ?_
      rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen,
        rowLen_ofRowLens_eq_getD]
      rcases Nat.lt_or_ge i 5 with hi | hi
      · interval_cases i <;> simp
      · have hlen : ([6, 4, 4, 2, 2] : List ℕ).length ≤ i := by simpa using hi
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]
        omega
    rw [YoungDiagram.rowMult_def, hcol]
    rcases Nat.lt_or_ge k 7 with hk7 | hk7
    · have hcard5 : ((Finset.range 5).filter fun i ↦
          (YoungDiagram.ofRowLens [6, 4, 4, 2, 2] (by decide)).rowLen i = k).card =
          ((Finset.range 5).filter fun i ↦ ([6, 4, 4, 2, 2] : List ℕ).getD i 0 = k).card := by
        congr 1
        ext i
        simp only [Finset.mem_filter, rowLen_ofRowLens_eq_getD]
      rw [hcard5]
      interval_cases k <;> decide
    · have hzero : ((Finset.range 5).filter fun i ↦
          (YoungDiagram.ofRowLens [6, 4, 4, 2, 2] (by decide)).rowLen i = k) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hir, heq⟩
        have hi5 : i < 5 := Finset.mem_range.mp hir
        interval_cases i <;> simp [rowLen_ofRowLens_eq_getD] at heq <;> omega
      rw [hzero, Finset.card_empty]
      omega

/-- Non-sufficiency witness: `(7, 7, 5, 5, 4, 2, 2)` is self-conjugate with Durfee size `4`, yet
admits no symmetric Latin tableau. -/
theorem example_no_symmetric_7755422 :
    let lam := YoungDiagram.ofRowLens [7, 7, 5, 5, 4, 2, 2] (by decide)
    lam.transpose = lam ∧ lam.durfeeLen = 4 ∧
      ¬ ∃ T : LatinTableau lam, IsSymmetricLatinTableau T := by
  intro lam
  have hrow : ∀ i, lam.rowLen i =
      if i = 0 then 7 else if i = 1 then 7 else if i = 2 then 5 else
      if i = 3 then 5 else if i = 4 then 4 else if i = 5 then 2 else
      if i = 6 then 2 else 0 := fun i ↦ by
    rcases Nat.lt_or_ge i 7 with hi | hi
    · interval_cases i <;> simp [lam, rowLen_ofRowLens_eq_getD]
    · have hlen : ([7, 7, 5, 5, 4, 2, 2] : List ℕ).length ≤ i := by simpa using hi
      simp only [lam, rowLen_ofRowLens_eq_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none hlen, Option.getD_none]
      split_ifs <;> omega
  have hrow_ge7 : ∀ i, 7 ≤ i → lam.rowLen i = 0 := fun i hi ↦ by
    have hlen : ([7, 7, 5, 5, 4, 2, 2] : List ℕ).length ≤ i := by simpa using hi
    simp only [lam, rowLen_ofRowLens_eq_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none hlen, Option.getD_none]
  have hrow_le7 : ∀ i, lam.rowLen i ≤ 7 := fun i ↦ by
    have h0 : lam.rowLen 0 = 7 := by simp [lam, rowLen_ofRowLens_eq_getD]
    exact h0 ▸ lam.rowLen_anti 0 i i.zero_le
  have hself : lam.transpose = lam := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose]
    dsimp only [Prod.swap]
    rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
    by_cases hi : i < 7 <;> by_cases hj : j < 7
    · rw [hrow j, hrow i]
      interval_cases i <;> interval_cases j <;> decide
    · rw [hrow_ge7 j (Nat.not_lt.mp hj)]
      have := hrow_le7 i
      omega
    · rw [hrow_ge7 i (Nat.not_lt.mp hi)]
      have := hrow_le7 j
      omega
    · rw [hrow_ge7 i (Nat.not_lt.mp hi), hrow_ge7 j (Nat.not_lt.mp hj)]
      omega
  have hdurf : lam.durfeeLen = 4 := by
    refine eq_of_forall_lt_iff fun d ↦ ?_
    rw [← YoungDiagram.diag_mem_iff_lt_durfeeLen, YoungDiagram.mem_iff_lt_rowLen]
    by_cases hd : d < 7
    · rw [hrow d]
      interval_cases d <;> decide
    · rw [hrow_ge7 d (Nat.not_lt.mp hd)]
      omega
  refine ⟨hself, hdurf, ?_⟩
  rintro ⟨T, hsym⟩
  have hdiag_mem : ∀ k ∈ ({1, 2, 3, 4} : Finset ℕ),
      ∃ d < 4, T.val d d = k := fun k hk ↦ by
    have hk_pos : 0 < k := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> omega
    have hcount := T.count_eq k hk_pos
    rw [YoungDiagram.rowLen_transpose, show lam.colLen (k - 1) = lam.rowLen (k - 1) by
      rw [← YoungDiagram.rowLen_transpose, hself]] at hcount
    have hodd : Odd (lam.rowLen (k - 1)) := by
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [hrow]; decide
      · rcases Finset.mem_insert.mp hk with rfl | hk
        · rw [hrow]; decide
        · rcases Finset.mem_insert.mp hk with rfl | hk
          · rw [hrow]; decide
          · rw [Finset.mem_singleton.mp hk, hrow]; decide
    let S := lam.cells.filter fun c ↦ T.val c.1 c.2 = k
    let S_off := S.filter fun c ↦ c.1 ≠ c.2
    let S_diag := S.filter fun c ↦ c.1 = c.2
    have hS_split : S.card = S_off.card + S_diag.card := by
      rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun c ↦ c.1 = c.2), add_comm]
    have heven_off : Even S_off.card := by
      let S_lt := S_off.filter fun c ↦ c.1 < c.2
      let S_gt := S_off.filter fun c ↦ c.2 < c.1
      have hdisj : Disjoint S_lt S_gt := Finset.disjoint_filter.mpr fun c _ h1 h2 ↦ by omega
      have hunion : S_off = S_lt ∪ S_gt := by
        ext c
        simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, S_off]
        constructor
        · rintro ⟨hc, hne⟩
          rcases lt_or_gt_of_ne hne with h | h
          · exact Or.inl ⟨⟨hc, hne⟩, h⟩
          · exact Or.inr ⟨⟨hc, hne⟩, h⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hcard_eq : S_lt.card = S_gt.card := by
        refine Finset.card_bij (fun c _ ↦ (c.2, c.1)) (fun c hc ↦ ?_)
          (fun c₁ _ c₂ _ heq ↦ Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
          (fun c hc ↦ ?_)
        · rcases Finset.mem_filter.mp hc with ⟨hc_off, h12⟩
          rcases Finset.mem_filter.mp hc_off with ⟨hcS, hne⟩
          rcases Finset.mem_filter.mp hcS with ⟨hc_lam, hc_val⟩
          rw [YoungDiagram.mem_cells] at hc_lam
          have hc_tr : (c.2, c.1) ∈ lam := by
            rw [← hself, YoungDiagram.mem_transpose]; exact hc_lam
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr hc_tr,
              by rw [hsym, hc_val]⟩, hne.symm⟩, h12⟩
        · rcases Finset.mem_filter.mp hc with ⟨hc_off, h21⟩
          rcases Finset.mem_filter.mp hc_off with ⟨hcS, hne⟩
          rcases Finset.mem_filter.mp hcS with ⟨hc_lam, hc_val⟩
          rw [YoungDiagram.mem_cells] at hc_lam
          have hc_tr : (c.2, c.1) ∈ lam := by
            rw [← hself, YoungDiagram.mem_transpose]; exact hc_lam
          exact ⟨(c.2, c.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr hc_tr,
              by rw [hsym, hc_val]⟩, hne.symm⟩, h21⟩, by ext <;> rfl⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq, ← two_mul]
      exact even_two_mul S_gt.card
    have hdiag_pos : 0 < S_diag.card := by
      by_contra h0
      have hdz : S_diag.card = 0 := Nat.le_zero.mp (Nat.not_lt.mp h0)
      rw [hcount] at hS_split
      rw [hdz, add_zero] at hS_split
      rw [hS_split] at hodd
      exact Nat.not_even_iff_odd.mpr hodd heven_off
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hdiag_pos
    rcases Finset.mem_filter.mp hc with ⟨hcS, hceq⟩
    rcases Finset.mem_filter.mp hcS with ⟨hc_lam, hc_val⟩
    rw [YoungDiagram.mem_cells] at hc_lam
    have hdd : (c.1, c.1) ∈ lam := by
      rcases c with ⟨a, b⟩; dsimp at hceq ⊢; subst hceq; exact hc_lam
    refine ⟨c.1, ?_, ?_⟩
    · rw [← hdurf]
      exact YoungDiagram.diag_mem_iff_lt_durfeeLen.mp hdd
    · rcases c with ⟨a, b⟩; dsimp at hceq hc_val ⊢; subst hceq; exact hc_val
  let fdiag : ℕ → ℕ := fun k ↦
    if hk : k ∈ ({1, 2, 3, 4} : Finset ℕ) then Classical.choose (hdiag_mem k hk) else 0
  have hinj_diag : Set.InjOn fdiag ({1, 2, 3, 4} : Finset ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe] at hk₁ hk₂
    have h1 := Classical.choose_spec (hdiag_mem k₁ hk₁)
    have h2 := Classical.choose_spec (hdiag_mem k₂ hk₂)
    simp only [fdiag, hk₁, hk₂, ↓reduceDIte] at heq
    have := congrArg (fun d ↦ T.val d d) heq
    rw [h1.2, h2.2] at this
    exact this
  have himage_diag : ({1, 2, 3, 4} : Finset ℕ).image fdiag = Finset.range 4 := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro d hd
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
      simp only [fdiag, hk, ↓reduceDIte]
      exact Finset.mem_range.mpr (Classical.choose_spec (hdiag_mem k hk)).1
    · rw [Finset.card_image_of_injOn hinj_diag]
      decide
  have hdiag_le4 : ∀ d < 4, T.val d d ≤ 4 := fun d hd ↦ by
    have hd_mem : d ∈ ({1, 2, 3, 4} : Finset ℕ).image fdiag := by
      rw [himage_diag]; exact Finset.mem_range.mpr hd
    obtain ⟨k, hk, hfk⟩ := Finset.mem_image.mp hd_mem
    have hspec := Classical.choose_spec (hdiag_mem k hk)
    simp only [fdiag, hk, ↓reduceDIte] at hfk
    rw [← hfk, hspec.2]
    rcases Finset.mem_insert.mp hk with rfl | hk
    · omega
    · rcases Finset.mem_insert.mp hk with rfl | hk
      · omega
      · rcases Finset.mem_insert.mp hk with rfl | hk
        · omega
        · rw [Finset.mem_singleton.mp hk]
  let S6 := lam.cells.filter fun c ↦ T.val c.1 c.2 = 6
  let S7 := lam.cells.filter fun c ↦ T.val c.1 c.2 = 7
  have hS6_card : S6.card = 2 := by
    have hc := T.count_eq 6 (by decide)
    rw [YoungDiagram.rowLen_transpose, show lam.colLen 5 = lam.rowLen 5 by
      rw [← YoungDiagram.rowLen_transpose, hself], hrow] at hc
    simpa [S6] using hc
  have hS7_card : S7.card = 2 := by
    have hc := T.count_eq 7 (by decide)
    rw [YoungDiagram.rowLen_transpose, show lam.colLen 6 = lam.rowLen 6 by
      rw [← YoungDiagram.rowLen_transpose, hself], hrow] at hc
    simpa [S7] using hc
  have hsub67 : S6 ∪ S7 ⊆ ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)) := by
    intro ⟨i, j⟩ hij
    have hval67 : (i, j) ∈ lam ∧ (T.val i j = 6 ∨ T.val i j = 7) := by
      rcases Finset.mem_union.mp hij with h6 | h7
      · rcases Finset.mem_filter.mp h6 with ⟨hl, hv⟩
        exact ⟨(YoungDiagram.mem_cells _).mp hl, Or.inl hv⟩
      · rcases Finset.mem_filter.mp h7 with ⟨hl, hv⟩
        exact ⟨(YoungDiagram.mem_cells _).mp hl, Or.inr hv⟩
    have hmem_row := T.val_mem_Icc_rowLen hval67.1
    have hji : (j, i) ∈ lam := by rw [← hself, YoungDiagram.mem_transpose]; exact hval67.1
    have hmem_col := T.val_mem_Icc_rowLen hji
    rw [hsym] at hmem_col
    have hri : 6 ≤ lam.rowLen i := by
      have := (Finset.mem_Icc.mp hmem_row).2; rcases hval67.2 with h6 | h7 <;> omega
    have hrj : 6 ≤ lam.rowLen j := by
      have := (Finset.mem_Icc.mp hmem_col).2; rcases hval67.2 with h6 | h7 <;> omega
    have hi2 : i = 0 ∨ i = 1 := by rw [hrow i] at hri; split_ifs at hri <;> omega
    have hj2 : j = 0 ∨ j = 1 := by rw [hrow j] at hrj; split_ifs at hrj <;> omega
    have h0le := hdiag_le4 0 (by decide)
    have h1le := hdiag_le4 1 (by decide)
    rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
    · rcases hval67.2 with h6 | h7 <;> omega
    · simp
    · simp
    · rcases hval67.2 with h6 | h7 <;> omega
  have hdisj : Disjoint S6 S7 := Finset.disjoint_filter.mpr fun _ _ h6 h7 ↦ by omega
  have hle := Finset.card_le_card hsub67
  rw [Finset.card_union_of_disjoint hdisj, hS6_card, hS7_card] at hle
  have h2le : ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)).card ≤ 2 := Finset.card_le_two
  omega

end Papers.arxiv_2610_29291
