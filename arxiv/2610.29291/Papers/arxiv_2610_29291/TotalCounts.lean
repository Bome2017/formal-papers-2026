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

public import Papers.arxiv_2610_29291.CountsAndCounterexamples

/-!
# Total Counts of Latin Tableaux for Small Sizes (`LT(4)` through `LT(9)`)

Exact verified evaluations of `totalLtCount n = ∑ p : n.Partition, ltCount (ofPartition p)` for
`n = 4, 5, 6, 7, 8, 9` (the sequence `LT(n)` in Section 4 of Daugherty et al., `arXiv:2610.29291`),
combining partition enumeration, wideness pruning (`listIsWideBool`), two-row inclusion–exclusion
(`ltCount_twoRowDiagram`), extended staircase counts (`ltCount_extStaircase`),
`ltCount_rectDiagram_three`, and the verified column-mask dynamic program
(`ltCount_ofRowLens_eq_evalLtCount`).

## Main declarations

- `Papers.arxiv_2610_29291.totalLtCount_four`: `totalLtCount 4 = 30`.
- `Papers.arxiv_2610_29291.totalLtCount_five`: `totalLtCount 5 = 144`.
- `Papers.arxiv_2610_29291.totalLtCount_six`: `totalLtCount 6 = 857`.
- `Papers.arxiv_2610_29291.totalLtCount_seven`: `totalLtCount 7 = 5874`.
- `Papers.arxiv_2610_29291.totalLtCount_eight`: `totalLtCount 8 = 46342`.
- `Papers.arxiv_2610_29291.totalLtCount_nine`: `totalLtCount 9 = 410216`.

## Source correspondence

Corresponds to Section 4 of Daugherty et al. (`arXiv:2610.29291`).
-/

public section

namespace Papers.arxiv_2610_29291

open scoped BigOperators Finset Nat
open YoungDiagram (IsWide IsLatin ltCount isLatin_iff_ltCount_pos)

/-! ### Partition Enumeration and Fast `ltCount` Evaluation -/

private def genPartsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, rem => if rem = 0 then [[]] else []
  | fuel + 1, m, rem =>
    if rem = 0 then [[]]
    else if m = 0 then []
    else (if m ≤ rem then (genPartsAux fuel m (rem - m)).map (m :: ·) else []) ++
      genPartsAux fuel (m - 1) rem

private def genParts (m rem : ℕ) : List (List ℕ) :=
  genPartsAux (m + rem) m rem

private theorem mem_genPartsAux_of (fuel : ℕ) :
    ∀ (m rem : ℕ) (L : List ℕ), m + rem ≤ fuel →
      L.SortedGE → (∀ x ∈ L, 0 < x) → (∀ x ∈ L, x ≤ m) → L.sum = rem →
      L ∈ genPartsAux fuel m rem := by
  induction fuel with
  | zero =>
    intro m rem L hfuel _ hpos hle hsum
    have hrem : rem = 0 := by omega
    cases L with
    | nil => simp [genPartsAux, hrem]
    | cons a _ =>
      have ha_pos : 0 < a := hpos a List.mem_cons_self
      have ha_le : a ≤ m := hle a List.mem_cons_self
      omega
  | succ fuel ih =>
    intro m rem L hfuel hL hpos hle hsum
    cases L with
    | nil =>
      simp only [List.sum_nil] at hsum
      subst hsum
      simp [genPartsAux]
    | cons a L' =>
      have ha_pos : 0 < a := hpos a List.mem_cons_self
      have ha_le : a ≤ m := hle a List.mem_cons_self
      have hm_pos : 0 < m := lt_of_lt_of_le ha_pos ha_le
      have hrem_pos : 0 < rem := by
        rw [← hsum, List.sum_cons]
        omega
      have hL' : L'.SortedGE := (List.sortedGE_cons.mp hL).2
      have hpos' : ∀ x ∈ L', 0 < x := fun x hx ↦ hpos x (List.mem_cons_of_mem a hx)
      have hle_a : ∀ x ∈ L', x ≤ a := (List.sortedGE_cons.mp hL).1
      simp only [genPartsAux, Nat.ne_of_gt hrem_pos, ↓reduceIte, Nat.ne_of_gt hm_pos,
        List.mem_append]
      rcases Nat.eq_or_lt_of_le ha_le with rfl | hlt
      · refine Or.inl ?_
        have harem : a ≤ rem := by rw [← hsum, List.sum_cons]; omega
        simp only [harem, ↓reduceIte, List.mem_map]
        refine ⟨L', ih a (rem - a) L' (by omega) hL' hpos' hle_a ?_, rfl⟩
        rw [← hsum, List.sum_cons]
        omega
      · refine Or.inr ?_
        have hle' : ∀ x ∈ a :: L', x ≤ m - 1 := fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact (hle_a x hx').trans (by omega)
        exact ih (m - 1) rem (a :: L') (by omega) hL hpos hle' hsum

private noncomputable def ltCountOfList (L : List ℕ) : ℕ :=
  if h : L.SortedGE then ltCount (YoungDiagram.ofRowLens L h) else 0

private def partOf {n : ℕ} (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) (hsum : L.sum = n) :
    n.Partition :=
  ⟨(L : Multiset ℕ), fun hx ↦ hpos _ (Multiset.mem_coe.mp hx), by simpa using hsum⟩

private theorem ofPartition_partOf_ofRowLens {n : ℕ} (L : List ℕ) (hL : L.SortedGE)
    (hpos : ∀ x ∈ L, 0 < x) (hsum : L.sum = n) :
    YoungDiagram.ofPartition (partOf L hpos hsum) = YoungDiagram.ofRowLens L hL :=
  YoungDiagram.rowLen_injective <| funext fun i ↦ by
    have hsort : (L : Multiset ℕ).sort (· ≥ ·) = L := List.Perm.eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) (Multiset.pairwise_sort _ _) hL.pairwise
      (by rw [← Multiset.coe_eq_coe, Multiset.sort_eq])
    rw [YoungDiagram.rowLen_ofPartition, partOf, hsort, rowLen_ofRowLens_eq_getD]

private theorem part_eq_of_sort {n : ℕ} {p : n.Partition} {L : List ℕ}
    (h : p.parts.sort (· ≥ ·) = L) {hp hs} : p = partOf L hp hs :=
  Nat.Partition.ext (by rw [← Multiset.sort_eq p.parts (· ≥ ·), h]; rfl)

private theorem partition_sort_spec {n : ℕ} (p : n.Partition) :
    (p.parts.sort (· ≥ ·)).SortedGE ∧ (∀ x ∈ p.parts.sort (· ≥ ·), 0 < x) ∧
      (p.parts.sort (· ≥ ·)).sum = n :=
  ⟨(Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE,
    fun _ hx ↦ p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx),
    by simp⟩

private theorem sum_toFinset_eq_sum_map {α : Type*} [DecidableEq α] (Ls : List α)
    (hnd : Ls.Nodup) (f : α → ℕ) : ∑ x ∈ Ls.toFinset, f x = (Ls.map f).sum := by
  induction Ls with
  | nil => simp
  | cons a Ls ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simp [hnd.1]), List.map_cons, List.sum_cons,
      ih hnd.2]

private theorem totalLtCount_eq_sum_map (n : ℕ) {Ls : List (List ℕ)}
    (hEq : genParts n n = Ls) (hnd : Ls.Nodup)
    (hspec : ∀ L ∈ Ls, L.SortedGE ∧ (∀ x ∈ L, 0 < x) ∧ L.sum = n) :
    totalLtCount n = (Ls.map ltCountOfList).sum := by
  rw [totalLtCount_def, ← sum_toFinset_eq_sum_map Ls hnd ltCountOfList]
  refine Finset.sum_bij (fun p _ ↦ p.parts.sort (· ≥ ·)) (fun p _ ↦ ?_)
    (fun p₁ _ p₂ _ heq ↦ ?_) (fun L hL ↦ ?_) (fun p _ ↦ ?_)
  · obtain ⟨hL, hpos, hsum⟩ := partition_sort_spec p
    have hle : ∀ x ∈ p.parts.sort (· ≥ ·), x ≤ n := fun x hx ↦
      hsum ▸ List.le_sum_of_mem hx
    rw [List.mem_toFinset, ← hEq]
    exact mem_genPartsAux_of (n + n) n n _ le_rfl hL hpos hle hsum
  · exact Nat.Partition.ext (by
      rw [← Multiset.sort_eq p₁.parts (· ≥ ·), ← Multiset.sort_eq p₂.parts (· ≥ ·), heq])
  · obtain ⟨hL, hpos, hsum⟩ := hspec L (List.mem_toFinset.mp hL)
    refine ⟨partOf L hpos hsum, Finset.mem_univ _, ?_⟩
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
      (Multiset.pairwise_sort _ _) hL.pairwise
      (by rw [← Multiset.coe_eq_coe, Multiset.sort_eq]; rfl)
  · obtain ⟨hL, hpos, hsum⟩ := partition_sort_spec p
    have hp : p = partOf (p.parts.sort (· ≥ ·)) hpos hsum := part_eq_of_sort rfl
    conv_lhs => rw [hp, ofPartition_partOf_ofRowLens _ hL]
    simp only [ltCountOfList, hL, ↓reduceDIte]

private def twoRowFormulaNat (a b : ℕ) : ℕ :=
  ((b ! : ℤ) * ((List.range (b + 1)).map fun i ↦
    (-1 : ℤ) ^ i * (Nat.choose b i : ℤ) * ((a - i)! : ℤ)).sum).toNat

private theorem sum_range_eq_list_range (m : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range m, f i = ((List.range m).map f).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, ih]

private def evalFastLt (L : List ℕ) : ℕ :=
  if !listIsWideBool L then 0
  else match L with
    | [a] => a !
    | [a, b] => twoRowFormulaNat a b
    | [a, b, c] =>
      if 3 ≤ a ∧ b = 2 ∧ c = 1 then (a - 3)! * (a - 2) ^ 3
      else if a = 3 ∧ b = 3 ∧ c = 3 then 12
      else evalLtCount L
    | _ => evalLtCount L

private theorem ltCountOfList_eq_evalFastLt {L : List ℕ} (hL : L.SortedGE) :
    ltCountOfList L = evalFastLt L := by
  simp only [ltCountOfList, hL, ↓reduceDIte]
  by_cases hw : listIsWideBool L
  · simp only [evalFastLt, hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    · exact ltCount_ofRowLens_eq_evalLtCount [] hL
    · have hdiag : YoungDiagram.ofRowLens [a] hL = twoRowDiagram a 0 (Nat.zero_le a) :=
        YoungDiagram.rowLen_injective <| funext fun i ↦ by
          rcases i with _ | _ | i <;> simp [rowLen_ofRowLens_eq_getD, rowLen_twoRowDiagram]
      have hlt : (ltCount (YoungDiagram.ofRowLens [a] hL) : ℤ) = (a ! : ℤ) := by
        rw [hdiag, ltCount_twoRowDiagram]
        simp
      exact Int.ofNat.inj hlt
    · have hba : b ≤ a := (List.sortedGE_cons.mp hL).1 b List.mem_cons_self
      have hdiag : YoungDiagram.ofRowLens [a, b] hL = twoRowDiagram a b hba :=
        YoungDiagram.rowLen_injective <| funext fun i ↦ by
          rcases i with _ | _ | i <;> simp [rowLen_ofRowLens_eq_getD, rowLen_twoRowDiagram]
      have hlt : (ltCount (YoungDiagram.ofRowLens [a, b] hL) : ℤ) =
          (b ! : ℤ) * ((List.range (b + 1)).map fun i ↦
            (-1 : ℤ) ^ i * (Nat.choose b i : ℤ) * ((a - i)! : ℤ)).sum := by
        rw [hdiag, ltCount_twoRowDiagram, sum_range_eq_list_range]
      exact (congrArg Int.toNat hlt).trans rfl
    · by_cases hext : 3 ≤ a ∧ b = 2 ∧ c = 1
      · rcases hext with ⟨ha, rfl, rfl⟩
        simp only [ha, and_self, ↓reduceIte]
        have hdiag : YoungDiagram.ofRowLens [a, 2, 1] hL = extStaircase 3 (a - 3) :=
          YoungDiagram.rowLen_injective <| funext fun i ↦ by
            rcases i with _ | _ | _ | i <;>
              simp [rowLen_ofRowLens_eq_getD, rowLen_extStaircase]; omega
        rw [hdiag, ltCount_extStaircase, show a - 3 + 1 = a - 2 by omega]
      · simp only [hext, ↓reduceIte]
        by_cases hrect : a = 3 ∧ b = 3 ∧ c = 3
        · rcases hrect with ⟨rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          have hdiag : YoungDiagram.ofRowLens [3, 3, 3] hL = rectDiagram 3 3 :=
            YoungDiagram.rowLen_injective <| funext fun i ↦ by
              rcases i with _ | _ | _ | i <;>
                simp [rowLen_ofRowLens_eq_getD, rowLen_rectDiagram]
          rw [hdiag, ltCount_rectDiagram_three]
        · simp only [hrect, ↓reduceIte]
          exact ltCount_ofRowLens_eq_evalLtCount [a, b, c] hL
    · exact ltCount_ofRowLens_eq_evalLtCount _ hL
  · simp only [evalFastLt, hw, Bool.not_false, ↓reduceIte]
    by_contra hne
    have hpos : 0 < ltCount (YoungDiagram.ofRowLens L hL) := Nat.pos_of_ne_zero hne
    have hwide : IsWide (YoungDiagram.ofRowLens L hL) := (isLatin_iff_ltCount_pos.mpr hpos).isWide
    have htrue : listIsWideBool L = true := (isWide_ofRowLens_iff_listIsWideBool L hL).mp hwide
    exact hw htrue

private theorem totalLtCount_eq_sum_evalFastLt (n : ℕ) (hnd : (genParts n n).Nodup)
    (hspec : ∀ L ∈ genParts n n, L.SortedGE ∧ (∀ x ∈ L, 0 < x) ∧ L.sum = n) :
    totalLtCount n = ((genParts n n).map evalFastLt).sum := by
  rw [totalLtCount_eq_sum_map n rfl hnd hspec]
  congr 1
  exact List.map_congr_left fun L hL ↦ ltCountOfList_eq_evalFastLt (hspec L hL).1

/-! ### Verified Values `LT(4)` through `LT(9)` -/

/-- The total number of Latin tableaux over all partitions of `4` equals `30`. -/
theorem totalLtCount_four : totalLtCount 4 = 30 :=
  (totalLtCount_eq_sum_evalFastLt 4 (by decide) (by decide)).trans (by decide)

/-- The total number of Latin tableaux over all partitions of `5` equals `144`. -/
theorem totalLtCount_five : totalLtCount 5 = 144 :=
  (totalLtCount_eq_sum_evalFastLt 5 (by decide) (by decide)).trans (by decide)

/-- The total number of Latin tableaux over all partitions of `6` equals `857`. -/
theorem totalLtCount_six : totalLtCount 6 = 857 :=
  (totalLtCount_eq_sum_evalFastLt 6 (by decide) (by decide)).trans (by decide)

/-- The total number of Latin tableaux over all partitions of `7` equals `5874`. -/
theorem totalLtCount_seven : totalLtCount 7 = 5874 :=
  (totalLtCount_eq_sum_evalFastLt 7 (by decide) (by decide)).trans (by decide)

/-- The total number of Latin tableaux over all partitions of `8` equals `46342`. -/
theorem totalLtCount_eight : totalLtCount 8 = 46342 :=
  (totalLtCount_eq_sum_evalFastLt 8 (by decide) (by decide)).trans (by decide)

/-- The total number of Latin tableaux over all partitions of `9` equals `410216`. -/
theorem totalLtCount_nine : totalLtCount 9 = 410216 :=
  (totalLtCount_eq_sum_evalFastLt 9 (by decide) (by decide)).trans (by decide)

end Papers.arxiv_2610_29291
