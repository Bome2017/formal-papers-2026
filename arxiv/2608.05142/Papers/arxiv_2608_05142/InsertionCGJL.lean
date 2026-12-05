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

public import Papers.arxiv_2608_05142.InsertionExtract

/-!
# Chen–Gao–Ji–Li Insertion Stage and Forward Map `Phi` (`N = 2`)

This module formalizes the insertion stage (`insertStep`, `insertDelta`), the combined list-level
map `phiCGJLList`, and the partition-level map `PhiFun : n.Partition → n.Partition` of the `N = 2`
Chen–Gao–Ji–Li insertion bijection sending `A1 n` into `A2 n`. It proves well-definedness into
`A2 n`, residue preservation (`r1 (PhiFun α) = r1 α` and `r3 (PhiFun α) = r3 α`), and verifies
Examples `ex:Phi1`, `ex:Phi2` and Remark `rem:phases`.

## Main declarations

- `Papers.arxiv_2608_05142.insertStep`, `Papers.arxiv_2608_05142.insertDelta`,
  `Papers.arxiv_2608_05142.phiCGJLList`: insertion stage and list-level map `Phi`.
- `Papers.arxiv_2608_05142.insertStep_eq_noSort`,
  `Papers.arxiv_2608_05142.insertStep_props`,
  `Papers.arxiv_2608_05142.insertDelta_spec`,
  `Papers.arxiv_2608_05142.phiCGJLList_spec`: structural properties of insertion and output.
- `Papers.arxiv_2608_05142.PhiFun`, `Papers.arxiv_2608_05142.PhiFun_mem_A2`,
  `Papers.arxiv_2608_05142.r1_PhiFun`, `Papers.arxiv_2608_05142.r3_PhiFun`:
  partition-level map, well-definedness into `A2 n`, and preservation of `(r1, r3)`.
- `Papers.arxiv_2608_05142.phiCGJL_example_1`,
  `Papers.arxiv_2608_05142.phiCGJL_example_2`,
  `Papers.arxiv_2608_05142.phases_essential_remarks`: worked examples and phase remarks.

## Source correspondence

Source file: `main-5.tex` (`arXiv:2608.05142`, Section 2.3
`\label{sec:map2}`):

- Definition `\label{def:Phi}` (insertion stage): `insertStep`, `insertDelta`, `phiCGJLList`,
  `PhiFun`.
- Remark `\label{rem:wd}`(c): `insertStep_eq_noSort`, `insertStep_props`, `insertDelta_spec`,
  `PhiFun_mem_A2`.
- Examples `\label{ex:Phi1}`, `\label{ex:Phi2}`: `phiCGJL_example_1`, `phiCGJL_example_2`.
- Lemma `\label{lem:Phi}`: `r1_PhiFun`, `r3_PhiFun`.
- Remark `\label{rem:phases}`: `phases_essential_remarks`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_05142

/-! ### Insertion Stage Definitions (`def:Phi`) -/

/-- Single insertion step: add `4` to the first `h` elements of `l` and sort weakly
decreasingly. -/
def insertStep (l : List ℕ) (h : ℕ) : List ℕ :=
  ((l.take h).map (· + 4) ++ l.drop h).mergeSort (· ≥ ·)

/-- Unfolding equation for `insertStep`. -/
theorem insertStep_def (l : List ℕ) (h : ℕ) :
    insertStep l h = ((l.take h).map (· + 4) ++ l.drop h).mergeSort (· ≥ ·) := by rfl

/-- Insertion stage: fold `insertStep` over `δ` using shift count `w / 4`. -/
def insertDelta (αstar δ : List ℕ) : List ℕ :=
  δ.foldl (fun acc w ↦ insertStep acc (w / 4)) αstar

/-- Unfolding equation for `insertDelta`. -/
theorem insertDelta_def (αstar δ : List ℕ) :
    insertDelta αstar δ = δ.foldl (fun acc w ↦ insertStep acc (w / 4)) αstar := by rfl

/-- Inserting an empty delta list returns `αstar` unchanged. -/
@[simp]
theorem insertDelta_nil (αstar : List ℕ) : insertDelta αstar [] = αstar := by rfl

/-- Unfolding equation for `insertDelta` on `w :: ws`. -/
@[simp]
theorem insertDelta_cons (αstar : List ℕ) (w : ℕ) (ws : List ℕ) :
    insertDelta αstar (w :: ws) = insertDelta (insertStep αstar (w / 4)) ws := by rfl

/-- Inserting `δ₁ ++ δ₂` composes the two insertion stages. -/
theorem insertDelta_append (αstar δ₁ δ₂ : List ℕ) :
    insertDelta αstar (δ₁ ++ δ₂) = insertDelta (insertDelta αstar δ₁) δ₂ := by
  simp only [insertDelta_def, List.foldl_append]

/-- List-level CGJL `N = 2` insertion map `Phi`. -/
def phiCGJLList (l : List ℕ) : List ℕ :=
  let (αstar, δ) := extractPhi l
  insertDelta αstar δ

/-- Unfolding equation for `phiCGJLList`. -/
theorem phiCGJLList_def (l : List ℕ) :
    phiCGJLList l =
      let (αstar, δ) := extractPhi l
      insertDelta αstar δ := by rfl

/-! ### List-Level Helpers and Insertion Specifications (`rem:wd`(c)) -/

private theorem getElem!_eq {l : List ℕ} {i : ℕ} (hi : i < l.length) : l[i]! = l[i] := by
  simp [hi]

private theorem sortedGE_antitone {l : List ℕ} (hl : l.SortedGE) {i j : ℕ}
    (hij : i ≤ j) (hj : j < l.length) : l[j] ≤ l[i] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hl.pairwise i j (hlt.trans hj) hj hlt

private theorem exists_adj_eq_of_one_lt_count {l : List ℕ} (hl : l.SortedGE) {x : ℕ}
    (h : 1 < l.count x) : ∃ i, ∃ (_hi : i + 1 < l.length), l[i] = x ∧ l[i + 1] = x := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.count_cons] at h
    by_cases hy : y = x
    · subst hy
      simp only [beq_self_eq_true, ↓reduceIte] at h
      have hne : ys ≠ [] := fun hn ↦ by subst hn; simp at h
      have h0 := List.length_pos_of_ne_nil hne
      have hmem : y ∈ ys := List.count_pos_iff.mp (by omega)
      rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, rfl⟩
      have hge1 := sortedGE_antitone hl (by omega : 0 ≤ 1) (Nat.succ_lt_succ h0)
      have hge2 := sortedGE_antitone hl (by omega : 1 ≤ j + 1) (Nat.succ_lt_succ hj)
      exact ⟨0, Nat.succ_lt_succ h0, rfl, by simp only [List.getElem_cons_succ,
        List.getElem_cons_zero] at hge1 hge2 ⊢; omega⟩
    · have hbeq : (y == x) = false := beq_false_of_ne hy
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      rcases ih hl.pairwise.tail.sortedGE h with ⟨i, hi, hi1, hi2⟩
      exact ⟨i + 1, Nat.succ_lt_succ hi, hi1, hi2⟩

private theorem count_ge_two_of_adj_eq {l : List ℕ} {i : ℕ} (hi : i + 1 < l.length)
    (heq : l[i] = l[i + 1]) : 2 ≤ l.count l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq ⊢
      rw [List.count_cons_self]
      have hpos : 0 < ys.count y :=
        List.count_pos_iff.mpr (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi))
      omega
    | succ i' =>
      simp only [List.getElem_cons_succ] at heq ⊢
      have ih' := ih (Nat.lt_of_succ_lt_succ hi) heq
      rw [List.count_cons]; omega

private theorem list_perm_eq_of_sortedGE {l₁ l₂ : List ℕ} (h1 : l₁.SortedGE) (h2 : l₂.SortedGE)
    (hp : l₁.Perm l₂) : l₁ = l₂ :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ le_antisymm hba hab)
    h1.pairwise h2.pairwise hp

/-- On a weakly decreasing list, `insertStep` never reorders elements. -/
theorem insertStep_eq_noSort {l : List ℕ} (hl : l.SortedGE) (h : ℕ) :
    insertStep l h = (l.take h).map (· + 4) ++ l.drop h := by
  rw [insertStep_def]
  have hsorted : ((l.take h).map (· + 4) ++ l.drop h).SortedGE := by
    rw [List.sortedGE_iff_pairwise, List.pairwise_append]
    refine ⟨?_, hl.pairwise.drop, fun a ha b hb ↦ ?_⟩
    · rw [List.pairwise_map]; exact hl.pairwise.take.imp fun h' ↦ by omega
    · rw [List.mem_map] at ha; rcases ha with ⟨x, hx, rfl⟩
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      rcases List.mem_iff_getElem.mp hb with ⟨k, hk, rfl⟩
      have hi' : i < min h l.length := by simpa [List.length_take] using hi
      have hk' : k < l.length - h := by simpa [List.length_drop] using hk
      rw [List.getElem_take, List.getElem_drop]
      have hge := sortedGE_antitone hl (by omega : i ≤ h + k) (by omega); omega
  exact List.mergeSort_eq_self (· ≥ ·) hsorted.pairwise

/-- Structural properties of a single `insertStep l h` when `l.SortedGE` and `h ≤ l.length`:
sorting, length, sum, modulo-4 profile, and entrywise shifts. -/
theorem insertStep_props {l : List ℕ} (hl : l.SortedGE) {h : ℕ} (hh : h ≤ l.length) :
    (insertStep l h).SortedGE ∧ (insertStep l h).length = l.length ∧
      (insertStep l h).sum = l.sum + 4 * h ∧
      (insertStep l h).map (· % 4) = l.map (· % 4) ∧
      (∀ i (hi : i < l.length),
        (insertStep l h)[i]! = l[i] + if i < h then 4 else 0) := by
  have hsorted : (insertStep l h).SortedGE := by rw [insertStep_def]; exact List.sortedGE_mergeSort
  rw [insertStep_eq_noSort hl h] at hsorted ⊢
  have htake_len : (l.take h).length = h := List.length_take_of_le hh
  have hlen : ((l.take h).map (· + 4) ++ l.drop h).length = l.length := by
    rw [List.length_append, List.length_map, htake_len, List.length_drop]; omega
  have hsum : ((l.take h).map (· + 4) ++ l.drop h).sum = l.sum + 4 * h := by
    have hmap : ((l.take h).map (· + 4)).sum = (l.take h).sum + 4 * (l.take h).length := by
      induction (l.take h) with
      | nil => simp
      | cons y ys ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    rw [List.sum_append, hmap, htake_len]; have hs := List.sum_take_add_sum_drop l h; omega
  have hmod : ((l.take h).map (· + 4) ++ l.drop h).map (· % 4) = l.map (· % 4) := by
    rw [List.map_append, List.map_map,
      show (· % 4) ∘ (· + 4) = (· % 4) from funext fun x ↦ by dsimp; omega,
      ← List.map_append, List.take_append_drop]
  refine ⟨hsorted, hlen, hsum, hmod, fun i hi ↦ ?_⟩
  rw [getElem!_eq (by omega)]
  by_cases hih : i < h
  · have h1 : i < ((l.take h).map (· + 4)).length := by rw [List.length_map, htake_len]; exact hih
    simp only [List.getElem_append_left h1, List.getElem_map, List.getElem_take, hih, ↓reduceIte]
  · have h1 : ((l.take h).map (· + 4)).length ≤ i := by rw [List.length_map, htake_len]; omega
    simp only [List.getElem_append_right h1, List.getElem_drop, List.length_map, htake_len,
      hih, ↓reduceIte, Nat.add_zero]
    congr 1; omega

/-- Full specification of `insertDelta` on valid `(αstar, δ)` (`rem:wd`(c)). -/
theorem insertDelta_spec {αstar δ : List ℕ} (hα : IsA1List αstar)
    (hnd : ∀ x ∈ αstar, ¬ 4 ∣ x)
    (hδ : ∀ w ∈ δ, 0 < w ∧ 4 ∣ w ∧ w ≤ 4 * αstar.length) :
    (insertDelta αstar δ).length = αstar.length ∧
      (insertDelta αstar δ).sum = αstar.sum + δ.sum ∧
      (insertDelta αstar δ).map (· % 4) = αstar.map (· % 4) ∧
      (∀ i (hi : i < αstar.length),
        (insertDelta αstar δ)[i]! =
          αstar[i] + 4 * δ.countP (fun w ↦ decide (i < w / 4))) ∧
      IsA2List (insertDelta αstar δ) := by
  have hind : ∀ xs acc : List ℕ, acc.SortedGE → ∀ (hlen : acc.length = αstar.length),
      (∀ x ∈ acc, ¬ 4 ∣ x) → (∀ w ∈ xs, 0 < w ∧ 4 ∣ w ∧ w ≤ 4 * αstar.length) →
      (insertDelta acc xs).SortedGE ∧ (insertDelta acc xs).length = αstar.length ∧
      (insertDelta acc xs).sum = acc.sum + xs.sum ∧
      (insertDelta acc xs).map (· % 4) = acc.map (· % 4) ∧
      (∀ i (hi : i < αstar.length),
        (insertDelta acc xs)[i]! =
          acc[i]'(hlen ▸ hi) + 4 * xs.countP (fun w ↦ decide (i < w / 4))) := by
    intro xs
    induction xs with
    | nil =>
      intro acc hsort hlen _ _
      refine ⟨hsort, hlen, by simp, by simp, fun i hi ↦ ?_⟩
      simp [getElem!_eq (by rw [hlen]; exact hi)]
    | cons w ws ih =>
      intro acc hsort hlen hacc_nd hxs
      have hw := hxs w List.mem_cons_self
      have hstep := insertStep_props hsort (by omega : w / 4 ≤ acc.length)
      have hstep_nd : ∀ x ∈ insertStep acc (w / 4), ¬ 4 ∣ x := by
        intro x hx h4x; rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        have hget := hstep.2.2.2.2 i (by omega)
        rw [getElem!_eq hi] at hget
        have hnd_i := hacc_nd acc[i] (List.getElem_mem (by omega))
        rw [hget] at h4x; split_ifs at h4x <;> omega
      have ih_res := ih (insertStep acc (w / 4)) hstep.1 (hstep.2.1.trans hlen) hstep_nd
        fun y hy ↦ hxs y (List.mem_cons_of_mem w hy)
      refine ⟨ih_res.1, ih_res.2.1, ?_, ?_, fun i hi ↦ ?_⟩
      · rw [insertDelta_cons, ih_res.2.2.1, hstep.2.2.1, List.sum_cons]
        rcases hw.2.1 with ⟨m, hm⟩; omega
      · rw [insertDelta_cons, ih_res.2.2.2.1, hstep.2.2.2.1]
      · rw [insertDelta_cons, ih_res.2.2.2.2 i hi,
          ← getElem!_eq (by rw [hstep.2.1, hlen]; exact hi),
          hstep.2.2.2.2 i (by omega), List.countP_cons]
        by_cases hlt : i < w / 4
        · simp only [hlt, ↓reduceIte, decide_true]; omega
        · simp [hlt]
  have hmain := hind δ αstar ((isA1List_iff αstar).mp hα).1 rfl hnd hδ
  have ha2 : IsA2List (insertDelta αstar δ) := by
    rw [isA2List_iff]
    refine ⟨hmain.1, fun x hx ↦ ?_, fun x hx h4x ↦ ?_, fun x _ hodd ↦ ?_⟩
    · rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      have hi' : i < αstar.length := by omega
      have heq := hmain.2.2.2.2 i hi'; rw [getElem!_eq hi] at heq
      have hpos := ((isA1List_iff αstar).mp hα).2.1 αstar[i] (List.getElem_mem hi'); omega
    · rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      have hi' : i < αstar.length := by omega
      have heq := hmain.2.2.2.2 i hi'; rw [getElem!_eq hi] at heq
      have hndi := hnd αstar[i] (List.getElem_mem hi'); omega
    · by_contra hgt
      rcases exists_adj_eq_of_one_lt_count hmain.1 (x := x) (Nat.lt_of_not_le hgt) with
        ⟨i, hi, hix, hjx⟩
      have hi' : i < αstar.length := by omega
      have hi1' : i + 1 < αstar.length := by omega
      have heqi := hmain.2.2.2.2 i hi'; have heqj := hmain.2.2.2.2 (i + 1) hi1'
      rw [getElem!_eq (by omega), hix] at heqi; rw [getElem!_eq hi, hjx] at heqj
      have hge := isA1_antitone hα (by omega : i ≤ i + 1) hi1'
      have hcnt_le : δ.countP (fun w ↦ decide (i + 1 < w / 4)) ≤
          δ.countP (fun w ↦ decide (i < w / 4)) := by
        suffices h : ∀ ds : List ℕ, ds.countP (fun w ↦ decide (i + 1 < w / 4)) ≤
            ds.countP (fun w ↦ decide (i < w / 4)) from h δ
        intro ds
        induction ds with
        | nil => simp
        | cons w ws ih =>
          rw [List.countP_cons, List.countP_cons]
          cases h1 : decide (i + 1 < w / 4) <;> cases h2 : decide (i < w / 4)
          · exact ih
          · exact Nat.le_succ_of_le ih
          · rw [decide_eq_true_eq] at h1; rw [decide_eq_false_iff_not] at h2; omega
          · exact Nat.add_le_add_right ih 1
      have heq_α : αstar[i] = αstar[i + 1] := by omega
      have hodd_α : Odd αstar[i] := by
        rcases hodd with ⟨m, hm⟩
        exact ⟨m - 2 * δ.countP (fun w ↦ decide (i < w / 4)), by omega⟩
      have hcnt := ((isA1List_iff αstar).mp hα).2.2.1 αstar[i] (List.getElem_mem hi') hodd_α
      have hc2 := count_ge_two_of_adj_eq hi1' heq_α
      omega
  exact ⟨hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2, ha2⟩

/-- Full specification of `phiCGJLList`: preserves sum and non-zero mod-4 counts and outputs
an `IsA2List`. -/
theorem phiCGJLList_spec {l : List ℕ} (hl : IsA1List l) :
    IsA2List (phiCGJLList l) ∧ (phiCGJLList l).sum = l.sum ∧
      (∀ a, a % 4 ≠ 0 →
        (phiCGJLList l).countP (fun x ↦ decide (x % 4 = a)) =
          l.countP (fun x ↦ decide (x % 4 = a))) := by
  rw [phiCGJLList_def]
  cases hext : extractPhi l with
  | mk αstar δ =>
    simp only
    have he := extractPhi_spec hl hext
    have hi := insertDelta_spec he.1 he.2.1 he.2.2.2.1
    refine ⟨hi.2.2.2.2, by omega, fun a ha ↦ ?_⟩
    have hmap_cnt : ∀ xs : List ℕ,
        xs.countP (fun x ↦ decide (x % 4 = a)) =
          (xs.map (· % 4)).countP (fun r ↦ decide (r = a)) := fun xs ↦ by
      rw [List.countP_map]; rfl
    rw [hmap_cnt (insertDelta αstar δ), hi.2.2.1, ← hmap_cnt αstar, he.2.2.2.2.2 a ha]

/-! ### Partition-Level Map `PhiFun`, `rem:wd`, and `lem:Phi` -/

/-- The CGJL `N = 2` insertion map `Phi : A₁(n) → A₂(n)`, extended identically outside
`A₁(n)`. -/
def PhiFun {n : ℕ} (α : n.Partition) : n.Partition :=
  if h : α ∈ A1 n then
    let hl := (isA1_def α).mp (mem_A1.mp h)
    let hs := phiCGJLList_spec hl
    ofPosList n (phiCGJLList (sortedParts α))
      (fun x hx ↦ ((isA2List_iff _).mp hs.1).2.1 x hx)
      (by rw [hs.2.1, sum_sortedParts])
  else α

/-- Unfolding equation for `PhiFun` on `α ∈ A1 n`. -/
theorem PhiFun_def {n : ℕ} {α : n.Partition} (h : α ∈ A1 n) :
    PhiFun α =
      ofPosList n (phiCGJLList (sortedParts α))
        (fun x hx ↦
          ((isA2List_iff _).mp (phiCGJLList_spec ((isA1_def α).mp (mem_A1.mp h))).1).2.1 x hx)
        (by rw [(phiCGJLList_spec ((isA1_def α).mp (mem_A1.mp h))).2.1, sum_sortedParts]) := by
  rw [PhiFun]; split_ifs; rfl

/-- On `α ∈ A1 n`, `sortedParts (PhiFun α)` equals `phiCGJLList (sortedParts α)`. -/
@[simp]
theorem sortedParts_PhiFun {n : ℕ} {α : n.Partition} (h : α ∈ A1 n) :
    sortedParts (PhiFun α) = phiCGJLList (sortedParts α) := by
  rw [PhiFun_def h]
  have hs := phiCGJLList_spec ((isA1_def α).mp (mem_A1.mp h))
  exact sortedParts_ofPosList ((isA2List_iff _).mp hs.1).1 _ _

/-- Action of `PhiFun` on a partition constructed from a sorted positive `A1` list. -/
theorem PhiFun_ofPosList {n : ℕ} {l : List ℕ} (hl : l.SortedGE)
    (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) (ha1 : IsA1List l) :
    sortedParts (PhiFun (ofPosList n l hpos hsum)) = phiCGJLList l := by
  have hmem : ofPosList n l hpos hsum ∈ A1 n :=
    mem_A1.mpr ((isA1_ofPosList hl hpos hsum).mpr ha1)
  rw [sortedParts_PhiFun hmem, sortedParts_ofPosList hl hpos hsum]

/-- Well-definedness (`rem:wd`): `PhiFun` maps `A1 n` into `A2 n`. -/
theorem PhiFun_mem_A2 {n : ℕ} {α : n.Partition} (h : α ∈ A1 n) : PhiFun α ∈ A2 n := by
  rw [mem_A2, isA2_iff_isA2List, sortedParts_PhiFun h]
  exact (phiCGJLList_spec ((isA1_def α).mp (mem_A1.mp h))).1

private theorem resCount_eq_countP (a : ℕ) {n : ℕ} (p : n.Partition) :
    resCount a p = (sortedParts p).countP (fun x ↦ decide (x % 4 = a)) := by
  rw [resCount_def, ← coe_sortedParts p, Multiset.filter_coe, Multiset.coe_card,
    List.countP_eq_length_filter]

/-- Residue preservation (`lem:Phi`, first part): `r1 (PhiFun α) = r1 α` for `α ∈ A1 n`. -/
theorem r1_PhiFun {n : ℕ} {α : n.Partition} (h : α ∈ A1 n) : r1 (PhiFun α) = r1 α := by
  rw [r1_def, r1_def, resCount_eq_countP, resCount_eq_countP, sortedParts_PhiFun h]
  exact (phiCGJLList_spec ((isA1_def α).mp (mem_A1.mp h))).2.2 1 (by decide)

/-- Residue preservation (`lem:Phi`, second part): `r3 (PhiFun α) = r3 α` for `α ∈ A1 n`. -/
theorem r3_PhiFun {n : ℕ} {α : n.Partition} (h : α ∈ A1 n) : r3 (PhiFun α) = r3 α := by
  rw [r3_def, r3_def, resCount_eq_countP, resCount_eq_countP, sortedParts_PhiFun h]
  exact (phiCGJLList_spec ((isA1_def α).mp (mem_A1.mp h))).2.2 3 (by decide)

/-! ### Worked Examples (`ex:Phi1`, `ex:Phi2`) and Phase Remarks (`rem:phases`) -/

private theorem decide_a1Gap_eq (a b : ℕ) :
    decide (a1Gap a b) =
      (decide (a - b ≤ 4) && (decide (!(a % 2 = 0 ∨ b % 2 = 0)) || decide (a - b < 4))) := by
  have he : (a % 2 = 0 ∨ b % 2 = 0) ↔ Even a ∨ Even b := by simp only [Nat.even_iff]
  by_cases h1 : a - b ≤ 4 <;> by_cases h2 : Even a ∨ Even b <;> by_cases h3 : a - b < 4 <;>
    simp [a1Gap_def, h1, h2, h3, he]

/-- Verification of Example `ex:Phi1`: `(6, 4, 3, 2, 1) ↦ (10, 3, 2, 1)`. -/
theorem phiCGJL_example_1 :
    extractPhi [6, 4, 3, 2, 1] = ([6, 3, 2, 1], [4]) ∧
      PhiFun (ofPosList 16 [6, 4, 3, 2, 1] (by decide) rfl) =
        ofPosList 16 [10, 3, 2, 1] (by decide) rfl := by
  have hs1 : preExtractStep [6, 4, 3, 2, 1] = some ([6, 3, 2, 1], 4) := by
    simp only [preExtractStep_def, isRemovableAt_def, decide_a1Gap_eq]; decide
  have hs2 : preExtractStep [6, 3, 2, 1] = none := by
    simp only [preExtractStep_def, isRemovableAt_def, decide_a1Gap_eq]; decide
  have hpre : preExtract [6, 4, 3, 2, 1] = ([6, 3, 2, 1], [4]) := by
    rw [preExtract_some hs1, preExtract_none hs2]
  have hiter : iterExtract [6, 3, 2, 1] = ([6, 3, 2, 1], []) :=
    iterExtract_none (iterExtractStep_eq_none.mpr (by decide))
  have hext : extractPhi [6, 4, 3, 2, 1] = ([6, 3, 2, 1], [4]) := by
    rw [extractPhi_def, hpre]; dsimp only; rw [hiter]; dsimp only
    rw [List.append_nil, List.mergeSort_eq_self (· ≥ ·) (by decide)]
  refine ⟨hext, ?_⟩
  apply sortedParts_injective
  have ha1 : IsA1List [6, 4, 3, 2, 1] := by rw [isA1List_iff_fin]; decide
  have hs_in : ([6, 4, 3, 2, 1] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
  have hs_out : ([10, 3, 2, 1] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
  have hs_mid : ([6, 3, 2, 1] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
  rw [PhiFun_ofPosList (n := 16) hs_in (by decide) rfl ha1, phiCGJLList_def, hext,
    sortedParts_ofPosList (n := 16) hs_out (by decide) rfl]
  dsimp only; rw [insertDelta_cons, insertStep_eq_noSort hs_mid, insertDelta_nil]; decide

/-- Verification of Example `ex:Phi2`: `(7, 4, 4, 1) ↦ (11, 5)`. -/
theorem phiCGJL_example_2 :
    preExtract [7, 4, 4, 1] = ([7, 4, 1], [4]) ∧
      extractPhi [7, 4, 4, 1] = ([3, 1], [8, 4]) ∧
      PhiFun (ofPosList 16 [7, 4, 4, 1] (by decide) rfl) =
        ofPosList 16 [11, 5] (by decide) rfl := by
  have hs1 : preExtractStep [7, 4, 4, 1] = some ([7, 4, 1], 4) := by
    simp only [preExtractStep_def, isRemovableAt_def, decide_a1Gap_eq]; decide
  have hs2 : preExtractStep [7, 4, 1] = none := by
    simp only [preExtractStep_def, isRemovableAt_def, decide_a1Gap_eq]; decide
  have hpre : preExtract [7, 4, 4, 1] = ([7, 4, 1], [4]) := by
    rw [preExtract_some hs1, preExtract_none hs2]
  have hi1 : iterExtractStep [7, 4, 1] = some ([3, 1], 8) := by
    rw [iterExtractStep_eq_some]
    refine ⟨1, by decide, by decide, by decide, ?_, by decide⟩
    rw [show (List.take 1 [7, 4, 1]).map (· - 4) ++ [7, 4, 1].drop (1 + 1) = [3, 1]
      from by decide, List.mergeSort_eq_self (· ≥ ·) (by decide)]
  have hi2 : iterExtractStep [3, 1] = none := iterExtractStep_eq_none.mpr (by decide)
  have hiter : iterExtract [7, 4, 1] = ([3, 1], [8]) := by
    rw [iterExtract_some hi1, iterExtract_none hi2]
  have hext : extractPhi [7, 4, 4, 1] = ([3, 1], [8, 4]) := by
    rw [extractPhi_def, hpre]; dsimp only; rw [hiter]; dsimp only
    rw [show ([4] ++ [8] : List ℕ) = [4, 8] from rfl]
    exact congrArg ([3, 1], ·)
      (list_perm_eq_of_sortedGE List.sortedGE_mergeSort (List.sortedGE_iff_pairwise.mpr (by decide))
        ((List.mergeSort_perm [4, 8] (· ≥ ·)).trans (by decide)))
  refine ⟨hpre, hext, ?_⟩
  apply sortedParts_injective
  have ha1 : IsA1List [7, 4, 4, 1] := by rw [isA1List_iff_fin]; decide
  have hs_in : ([7, 4, 4, 1] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
  have hs_out : ([11, 5] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
  have hs_mid1 : ([3, 1] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
  have hs_mid2 : ([7, 5] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
  rw [PhiFun_ofPosList (n := 16) hs_in (by decide) rfl ha1, phiCGJLList_def, hext,
    sortedParts_ofPosList (n := 16) hs_out (by decide) rfl]
  dsimp only
  rw [insertDelta_cons, insertStep_eq_noSort hs_mid1,
    show (List.map (· + 4) (List.take (8 / 4) [3, 1]) ++ List.drop (8 / 4) [3, 1]) = [7, 5]
      from by decide,
    insertDelta_cons, insertStep_eq_noSort hs_mid2, insertDelta_nil]; decide

/-- Verification of Remark `rem:phases`: both extraction phases are essential. -/
theorem phases_essential_remarks :
    ofPosList 10 [5, 4, 1] (by decide) rfl ∈ A1 10 ∧
      (let res := iterExtract [5, 4, 1]
      insertDelta res.1 (res.2.mergeSort (· ≥ ·)) = [5, 5]) ∧
      ofPosList 10 [5, 5] (by decide) rfl ∉ A2 10 ∧
      ofPosList 11 [6, 4, 1] (by decide) rfl ∈ A1 11 ∧
      preExtract [6, 4, 1] = ([6, 4, 1], []) ∧
      ofPosList 11 [6, 4, 1] (by decide) rfl ∉ A2 11 := by
  have hi1 : iterExtractStep [5, 4, 1] = some ([1, 1], 8) := by
    rw [iterExtractStep_eq_some]
    refine ⟨1, by decide, by decide, by decide, ?_, by decide⟩
    rw [show (List.take 1 [5, 4, 1]).map (· - 4) ++ [5, 4, 1].drop (1 + 1) = [1, 1]
      from by decide, List.mergeSort_eq_self (· ≥ ·) (by decide)]
  have hi2 : iterExtractStep [1, 1] = none := iterExtractStep_eq_none.mpr (by decide)
  have hiter541 : iterExtract [5, 4, 1] = ([1, 1], [8]) := by
    rw [iterExtract_some hi1, iterExtract_none hi2]
  have hpre641 : preExtract [6, 4, 1] = ([6, 4, 1], []) := preExtract_none (by
    simp only [preExtractStep_def, isRemovableAt_def, decide_a1Gap_eq]; decide)
  have hs11 : ([1, 1] : List ℕ).SortedGE := List.sortedGE_iff_pairwise.mpr (by decide)
  refine ⟨?_, ?_, ?_, ?_, hpre641, ?_⟩
  · rw [mem_A1, isA1_ofPosList (n := 10) (List.sortedGE_iff_pairwise.mpr (by decide))
      (by decide) rfl, isA1List_iff_fin]; decide
  · dsimp only; rw [hiter541, List.mergeSort_eq_self (· ≥ ·) (by decide),
      insertDelta_cons, insertStep_eq_noSort hs11, insertDelta_nil]; decide
  · rw [mem_A2, isA2_ofPosList (n := 10) (List.sortedGE_iff_pairwise.mpr (by decide))
      (by decide) rfl, isA2List_iff]
    rintro ⟨-, -, -, h2⟩; have hcnt := h2 5 (by decide) (by decide); revert hcnt; decide
  · rw [mem_A1, isA1_ofPosList (n := 11) (List.sortedGE_iff_pairwise.mpr (by decide))
      (by decide) rfl, isA1List_iff_fin]; decide
  · rw [mem_A2, isA2_ofPosList (n := 11) (List.sortedGE_iff_pairwise.mpr (by decide))
      (by decide) rfl, isA2List_iff]
    rintro ⟨-, -, h1, -⟩; exact h1 4 (by decide) ⟨1, rfl⟩

end Papers.arxiv_2608_05142
