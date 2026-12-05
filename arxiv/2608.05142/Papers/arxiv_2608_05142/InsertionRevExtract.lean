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

public import Papers.arxiv_2608_05142.InsertionUninsert

/-!
# Reverse Extraction Stages (`revIterExtract` and `revPreExtract`) for CGJL Map 2

This module formalizes the reverse iterative-extraction (`revIterExtractStep`, `revIterExtract`)
and reverse pre-extraction (`revPreExtractStep`, `revPreExtract`) stages of the inverse
Chen–Gao–Ji–Li map $\Phi^{-1} : \mathcal{A}_2(n) \to \mathcal{A}_1(n)$, proving both round-trip
identities against `iterExtract` and `preExtract` as well as `IsA1List` preservation.

## Main declarations

- `Papers.arxiv_2608_05142.revIterExtractStep`,
  `Papers.arxiv_2608_05142.revIterExtract`: reverse iterative extraction phase (ii).
- `Papers.arxiv_2608_05142.revIterExtractStep_spec`,
  `Papers.arxiv_2608_05142.revIterExtractStep_iterExtractStep`,
  `Papers.arxiv_2608_05142.revIterExtract_spec`,
  `Papers.arxiv_2608_05142.revIterExtract_iterExtract`: forward/inverse specifications of
  `revIterExtract`.
- `Papers.arxiv_2608_05142.revPreExtractStep`,
  `Papers.arxiv_2608_05142.revPreExtract`: reverse pre-extraction phase (i).
- `Papers.arxiv_2608_05142.revPreExtractStep_spec`,
  `Papers.arxiv_2608_05142.revPreExtract_spec`,
  `Papers.arxiv_2608_05142.revPreExtract_preExtract`: forward/inverse specifications of
  `revPreExtract`.

## Source correspondence

Source file: `main-5.tex` (`arXiv:2608.05142`, Section 2.3
`\label{sec:map2}`):

- Definition `\label{def:Phi}` (reverse extraction phases (ii) and (i), citing
  Chen–Gao–Ji–Li Section 3): `revIterExtractStep`, `revIterExtract`, `revPreExtractStep`,
  `revPreExtract`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_05142

/-! ### Reverse Extraction Definitions -/

/-- Single step of reverse iterative extraction phase (ii): reinsert a multiple of `4` with weight
`w` into `l'`. -/
def revIterExtractStep (l' : List ℕ) (w : ℕ) : List ℕ :=
  match (List.range l'.length).find? (fun j ↦ decide (w ≤ l'[j]! + 4 * (j + 1))) with
  | none => l'
  | some idx => (l'.take idx).map (· + 4) ++ [w - 4 * idx] ++ l'.drop idx

/-- Unfolding equation for `revIterExtractStep`. -/
theorem revIterExtractStep_def (l' : List ℕ) (w : ℕ) :
    revIterExtractStep l' w =
      match (List.range l'.length).find? (fun j ↦ decide (w ≤ l'[j]! + 4 * (j + 1))) with
      | none => l'
      | some idx => (l'.take idx).map (· + 4) ++ [w - 4 * idx] ++ l'.drop idx := by rfl

/-- Reverse iterative extraction phase (ii): fold `revIterExtractStep` over `δ₂.reverse`. -/
def revIterExtract (αstar δ₂ : List ℕ) : List ℕ :=
  δ₂.reverse.foldl revIterExtractStep αstar

/-- Unfolding equation for `revIterExtract`. -/
theorem revIterExtract_def (αstar δ₂ : List ℕ) :
    revIterExtract αstar δ₂ = δ₂.reverse.foldl revIterExtractStep αstar := by rfl

/-- Single step of reverse pre-extraction phase (i): insert `d` in weakly decreasing order. -/
def revPreExtractStep (l : List ℕ) (d : ℕ) : List ℕ :=
  (d :: l).mergeSort (· ≥ ·)

/-- Unfolding equation for `revPreExtractStep`. -/
theorem revPreExtractStep_def (l : List ℕ) (d : ℕ) :
    revPreExtractStep l d = (d :: l).mergeSort (· ≥ ·) := by rfl

/-- Reverse pre-extraction phase (i): fold `revPreExtractStep` over `δ₁.reverse`. -/
def revPreExtract (α₁ δ₁ : List ℕ) : List ℕ :=
  δ₁.reverse.foldl revPreExtractStep α₁

/-- Unfolding equation for `revPreExtract`. -/
theorem revPreExtract_def (α₁ δ₁ : List ℕ) :
    revPreExtract α₁ δ₁ = δ₁.reverse.foldl revPreExtractStep α₁ := by rfl

/-! ### List-Level Helpers -/

private theorem getElem!_eq {l : List ℕ} {i : ℕ} (hi : i < l.length) : l[i]! = l[i] := by
  simp [hi]

private theorem sortedGE_antitone {l : List ℕ} (hl : l.SortedGE) {i j : ℕ}
    (hij : i ≤ j) (hj : j < l.length) : l[j] ≤ l[i] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hl.pairwise i j (hlt.trans hj) hj hlt

private theorem sortedGE_of_succ_le {l : List ℕ}
    (h : ∀ i, ∀ (_hi : i + 1 < l.length), l[i + 1] ≤ l[i]) : l.SortedGE := by
  refine (List.pairwise_iff_getElem.mpr fun i j _ hj hij ↦ ?_).sortedGE
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij.le
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | hk
    · subst h0; exact h i hj
    · have ih' := ih (by omega) (by omega)
      have hs := h (i + k) hj
      have heq : l[i + k + 1] = l[i + (k + 1)] := rfl
      omega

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

/-! ### Reverse Iterative Extraction (`revIterExtract`) -/

/-- Specification of a single `revIterExtractStep` on a valid non-removable `A1` list. -/
theorem revIterExtractStep_spec {l' : List ℕ} {w : ℕ} (hl' : IsA1List l')
    (hnr' : preExtractStep l' = none) (hw_pos : 0 < w) (hw4 : 4 ∣ w)
    (hw_lb : l'[0]! + 5 ≤ w) (hw_ub : w ≤ 4 * l'.length)
    (hw_next : ∀ l'' wn, iterExtractStep l' = some (l'', wn) → w ≤ wn) :
    let l := revIterExtractStep l' w
    IsA1List l ∧ preExtractStep l = none ∧ l[0]! = l'[0]! + 4 ∧
      iterExtractStep l = some (l', w) ∧ l.length = l'.length + 1 := by
  have hlen_pos : 0 < l'.length := by omega
  have hne' : l' ≠ [] := List.ne_nil_of_length_pos hlen_pos
  have hlast_pos : 0 < l'[l'.length - 1] :=
    ((isA1List_iff l').mp hl').2.1 _ (List.getElem_mem (by omega))
  have hfind_ne :
      (List.range l'.length).find? (fun j ↦ decide (w ≤ l'[j]! + 4 * (j + 1))) ≠ none := by
    rw [ne_eq, List.find?_eq_none]
    intro hall
    have hmem := hall (l'.length - 1) (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq, getElem!_eq (by omega : l'.length - 1 < l'.length)] at hmem
    omega
  obtain ⟨idx, hfind⟩ := Option.ne_none_iff_exists'.mp hfind_ne
  have hfind_eq := List.find?_range_eq_some.mp hfind
  have hidx_lt : idx < l'.length := List.mem_range.mp hfind_eq.2.1
  have hidx_ge : w ≤ l'[idx] + 4 * (idx + 1) := by
    simpa [getElem!_eq hidx_lt] using hfind_eq.1
  have hidx_min : ∀ j (hj : j < idx), l'[j]'(hj.trans hidx_lt) + 4 * (j + 1) < w :=
    fun j hj ↦ by
      have hlt : decide (w ≤ l'[j]! + 4 * (j + 1)) = false := by simpa using hfind_eq.2.2 j hj
      rw [decide_eq_false_iff_not, getElem!_eq (hj.trans hidx_lt)] at hlt
      omega
  have hidx_pos : 0 < idx := by
    by_contra hz; have h0 : idx = 0 := by omega
    subst h0; rw [getElem!_eq hlen_pos] at hw_lb; omega
  have hmin_nd4 : ∀ j, ∀ (_hj : j < idx), ¬ 4 ∣ l'[j]'(by omega) := by
    cases hstep' : iterExtractStep l' with
    | none =>
      have hnone := iterExtractStep_eq_none.mp hstep'
      intro j hj; exact hnone _ (List.getElem_mem (by omega))
    | some val =>
      rcases val with ⟨l'', wn⟩
      have hns := iterExtractStep_eq_noSort hl' hnr' hstep'
      rcases hns with ⟨k, hk, _, _, hk4, hkmin, -, -, rfl⟩
      have hwle : w ≤ 4 * k + l'[k] := hw_next l'' (4 * k + l'[k]) hstep'
      have hkpos : 0 < k := by
        by_contra hz; have hk0 : k = 0 := by omega
        subst hk0; exact (noRemovable_spec hl' hnr').1 hne' (by rwa [getElem!_eq hlen_pos])
      have hk_prev := isA1_antitone hl' (by omega : k - 1 ≤ k) hk
      have hidx_lt_k : idx < k := by
        by_contra hnot
        have hlt_k : k - 1 < idx := by omega
        have h1 := hidx_min (k - 1) hlt_k
        omega
      intro j hj; exact hkmin j (by omega)
  have hidx_nd4 : ¬ 4 ∣ l'[idx] := by
    intro h4idx
    cases hstep' : iterExtractStep l' with
    | none => exact iterExtractStep_eq_none.mp hstep' _ (List.getElem_mem hidx_lt) h4idx
    | some val =>
      rcases val with ⟨l'', wn⟩
      rcases iterExtractStep_eq_noSort hl' hnr' hstep' with ⟨k, hk, hkpos, _, -, hkmin, -, -, rfl⟩
      have hwle : w ≤ 4 * k + l'[k] := hw_next l'' (4 * k + l'[k]) hstep'
      have hk_le_idx : k ≤ idx := by
        by_contra hlt; exact hkmin idx (by omega) h4idx
      have hk_prev := isA1_antitone hl' (by omega : k - 1 ≤ k) hk
      have h1 := hidx_min (k - 1) (by omega)
      omega
  set x := w - 4 * idx
  have hx_lt_prev : l'[idx - 1] < x := by
    have h1 := hidx_min (idx - 1) (by omega)
    have hpos_prev : 0 < l'[idx - 1] :=
      ((isA1List_iff l').mp hl').2.1 _ (List.getElem_mem (by omega))
    omega
  have h4idx_lt : 4 * idx < w := by
    have hpos_prev : 0 < l'[idx - 1] :=
      ((isA1List_iff l').mp hl').2.1 _ (List.getElem_mem (by omega))
    have h1 := hidx_min (idx - 1) (by omega); omega
  have hx_pos : 0 < x := by omega
  have hx4 : 4 ∣ x := by rcases hw4 with ⟨m, hm⟩; exact ⟨m - idx, by omega⟩
  have hx_ub : x ≤ l'[idx] + 3 := by
    have hne : w ≠ l'[idx] + 4 * (idx + 1) := fun heq ↦ by
      rcases hw4 with ⟨m, hm⟩; apply hidx_nd4; exact ⟨m - (idx + 1), by omega⟩
    omega
  have hprev_ge : l'[idx] ≤ l'[idx - 1] := isA1_antitone hl' (by omega : idx - 1 ≤ idx) hidx_lt
  set l := (l'.take idx).map (· + 4) ++ [x] ++ l'.drop idx with hl_def
  have hrev_eq : revIterExtractStep l' w = l := by rw [revIterExtractStep_def, hfind]
  rw [hrev_eq]
  have htake_len : (l'.take idx).length = idx := List.length_take_of_le hidx_lt.le
  have hlen : l.length = l'.length + 1 := by
    rw [hl_def, List.length_append, List.length_append, List.length_map, htake_len,
      List.length_singleton, List.length_drop]; omega
  have hget_lt : ∀ i, ∀ (_hi : i < idx), l[i]'(by omega) = l'[i]'(by omega) + 4 := fun i hi ↦ by
    have h1 : i < ((l'.take idx).map (· + 4) ++ [x]).length := by
      rw [List.length_append, List.length_map, htake_len, List.length_singleton]; omega
    have h2 : i < ((l'.take idx).map (· + 4)).length := by rw [List.length_map, htake_len]; exact hi
    simp only [hl_def, List.getElem_append_left h1, List.getElem_append_left h2,
      List.getElem_map, List.getElem_take]
  have hget_eq : l[idx]'(by omega) = x := by
    have h1 : idx < ((l'.take idx).map (· + 4) ++ [x]).length := by
      rw [List.length_append, List.length_map, htake_len, List.length_singleton]; omega
    have h2 : ((l'.take idx).map (· + 4)).length ≤ idx := by rw [List.length_map, htake_len]
    simp only [hl_def, List.getElem_append_left h1, List.getElem_append_right h2,
      List.length_map, htake_len, Nat.sub_self, List.getElem_singleton]
  have hget_gt : ∀ i, ∀ (hi : i < l.length) (_hgt : idx < i),
      l[i]'hi = l'[i - 1]'(by omega) := fun i hi hgt ↦ by
    have h1 : ((l'.take idx).map (· + 4) ++ [x]).length ≤ i := by
      rw [List.length_append, List.length_map, htake_len, List.length_singleton]; omega
    simp only [hl_def, List.getElem_append_right h1, List.length_append, List.length_map,
      htake_len, List.length_singleton, List.getElem_drop]
    congr 1; omega
  have hsorted : l.SortedGE := sortedGE_of_succ_le fun i hi ↦ by
    by_cases hi1 : i + 1 < idx
    · rw [hget_lt i (by omega), hget_lt (i + 1) hi1]
      have hge := isA1_antitone hl' (by omega : i ≤ i + 1) (by omega); omega
    · by_cases hi1_eq : i + 1 = idx
      · rw [hget_lt i (by omega), show l[i + 1]'(by omega) = l[idx]'(by omega) by congr 1,
          hget_eq]
        have hieq : l'[i]'(by omega) = l'[idx - 1] := by congr 1; omega
        rw [hieq]; omega
      · by_cases hi_eq : i = idx
        · rw [show l[i]'(by omega) = l[idx]'(by omega) by congr 1, hget_eq,
            hget_gt (i + 1) hi (by omega)]
          have h1 : l'[i + 1 - 1]'(by omega) = l'[idx] := by simp [hi_eq]
          rw [h1]; omega
        · rw [hget_gt i (by omega) (by omega), hget_gt (i + 1) hi (by omega)]
          exact isA1_antitone hl' (by omega : i - 1 ≤ i) (by omega)
  have hpos : ∀ y ∈ l, 0 < y := fun y hy ↦ by
    rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
    by_cases hilt : i < idx
    · rw [hget_lt i hilt]
      have := ((isA1List_iff l').mp hl').2.1 _ (List.getElem_mem (by omega)); omega
    · by_cases hieq : i = idx
      · rw [show l[i] = l[idx]'(by omega) by congr 1, hget_eq]; exact hx_pos
      · rw [hget_gt i hi (by omega)]
        exact ((isA1List_iff l').mp hl').2.1 _ (List.getElem_mem (by omega))
  have hodd : ∀ y ∈ l, Odd y → l.count y ≤ 1 := fun y _ hoy ↦ by
    by_contra hgt
    rcases exists_adj_eq_of_one_lt_count hsorted (x := y) (Nat.lt_of_not_le hgt) with
      ⟨i, hi, hi1, hi2⟩
    have hx_even : Even x := by rcases hx4 with ⟨k, hk⟩; exact ⟨2 * k, by omega⟩
    have hne_i : i ≠ idx := fun heq ↦ by
      have hi1' : l[idx]'(by omega) = y := by simpa [heq] using hi1
      rw [hget_eq] at hi1'; subst hi1'; exact Nat.not_odd_iff_even.mpr hx_even hoy
    have hne_i1 : i + 1 ≠ idx := fun heq ↦ by
      have hi2' : l[idx]'(by omega) = y := by simpa [heq] using hi2
      rw [hget_eq] at hi2'; subst hi2'; exact Nat.not_odd_iff_even.mpr hx_even hoy
    by_cases hilt : i + 1 < idx
    · rw [hget_lt i (by omega)] at hi1; rw [hget_lt (i + 1) hilt] at hi2
      have hcnt := ((isA1List_iff l').mp hl').2.2.1 l'[i] (List.getElem_mem (by omega))
        (by rcases hoy with ⟨m, hm⟩; exact ⟨m - 2, by omega⟩)
      have hc2 := count_ge_two_of_adj_eq (by omega : i + 1 < l'.length) (by omega)
      omega
    · rw [hget_gt i (by omega) (by omega)] at hi1; rw [hget_gt (i + 1) hi (by omega)] at hi2
      have hcnt := ((isA1List_iff l').mp hl').2.2.1 y (hi2 ▸ List.getElem_mem (by omega)) hoy
      have hc2 := count_ge_two_of_adj_eq (by omega : i - 1 + 1 < l'.length)
        (by simpa [show i - 1 + 1 = i by omega] using hi1.trans hi2.symm)
      rw [hi1] at hc2; omega
  have hgap : ∀ i (hi : i + 1 < l.length), a1Gap l[i] l[i + 1] := fun i hi ↦ by
    by_cases hi1 : i + 1 < idx
    · rw [hget_lt i (by omega), hget_lt (i + 1) hi1, a1Gap_def]
      have hg := (a1Gap_def l'[i] l'[i + 1]).mp (((isA1List_iff l').mp hl').2.2.2.1 i (by omega))
      refine ⟨by omega, fun he ↦ ?_⟩
      have he' : Even l'[i] ∨ Even l'[i + 1] := by
        rcases he with ⟨m, hm⟩ | ⟨m, hm⟩ <;> [left; right] <;> exact ⟨m - 2, by omega⟩
      have := hg.2 he'; omega
    · by_cases hi1_eq : i + 1 = idx
      · rw [hget_lt i (by omega), show l[i + 1] = l[idx]'(by omega) by congr 1, hget_eq,
          a1Gap_def]
        have hieq : l'[i]'(by omega) = l'[idx - 1] := by congr 1; omega
        rw [hieq]; exact ⟨by omega, fun _ ↦ by omega⟩
      · by_cases hi_eq : i = idx
        · rw [show l[i] = l[idx]'(by omega) by congr 1, hget_eq,
            hget_gt (i + 1) hi (by omega), a1Gap_def]
          have h1 : l'[i + 1 - 1]'(by omega) = l'[idx] := by simp [hi_eq]
          rw [h1]; exact ⟨by omega, fun _ ↦ by omega⟩
        · rw [hget_gt i (by omega) (by omega), hget_gt (i + 1) hi (by omega)]
          have h1 : l'[i + 1 - 1]'(by omega) = l'[i - 1 + 1]'(by omega) := by congr 1; omega
          rw [h1]; exact ((isA1List_iff l').mp hl').2.2.2.1 (i - 1) (by omega)
  have hlast : ∀ hne : l ≠ [], l.getLast hne < 4 := fun hne ↦ by
    rw [List.getLast_eq_getElem hne, hget_gt (l.length - 1) (by omega) (by omega)]
    have h1 : l'[l.length - 1 - 1]'(by omega) = l'[l'.length - 1]'(by omega) := by congr 1; omega
    rw [h1]; exact isA1_last_lt hl' hne'
  have hl : IsA1List l := (isA1List_iff l).mpr ⟨hsorted, hpos, hodd, hgap, hlast⟩
  have hnr : preExtractStep l = none := by
    rw [preExtractStep_eq_none]; intro j hj; by_contra hrem_t
    have hrem := (isRemovableAt_eq_true l j).mp (Bool.eq_true_of_not_eq_false hrem_t)
    rw [getElem!_eq hj] at hrem
    by_cases hjlt : j < idx
    · rw [hget_lt j hjlt] at hrem
      exact hmin_nd4 j hjlt (by rcases hrem.2.1 with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩)
    · by_cases hjeq : j = idx
      · rcases hrem.2.2 with hj0 | ⟨_, hj1, hgap_j⟩
        · omega
        · have hj1' : idx + 1 < l.length := by omega
          simp only [hjeq] at hgap_j
          rw [getElem!_eq (by omega), getElem!_eq hj1', hget_lt (idx - 1) (by omega),
            hget_gt (idx + 1) hj1' (by omega), a1Gap_def] at hgap_j
          have h2 : l'[idx + 1 - 1]'(by omega) = l'[idx] := rfl
          simp only [h2] at hgap_j
          by_cases heq_prev : l'[idx - 1] = l'[idx]
          · have hodd_idx : ¬ Odd l'[idx] := fun hox ↦ by
              have hcnt := ((isA1List_iff l').mp hl').2.2.1 l'[idx] (List.getElem_mem hidx_lt) hox
              have hc2 := count_ge_two_of_adj_eq (l := l') (i := idx - 1) (by omega)
                (by simpa [show idx - 1 + 1 = idx by omega] using heq_prev)
              have hc2' : 2 ≤ l'.count l'[idx] := by simpa [heq_prev] using hc2
              omega
            have he_idx := Nat.not_odd_iff_even.mp hodd_idx
            have := hgap_j.2 (Or.inr he_idx); omega
          · omega
      · by_cases hj_next : j = idx + 1
        · rw [hget_gt j hj (by omega)] at hrem
          have h1 : l'[j - 1]'(by omega) = l'[idx] := by simp [hj_next]
          rw [h1] at hrem; exact hidx_nd4 hrem.2.1
        · have hj_l' : isRemovableAt l' (j - 1) = true := by
            rw [isRemovableAt_eq_true]
            refine ⟨by omega,
              by rw [getElem!_eq (by omega), ← hget_gt j hj (by omega)]; exact hrem.2.1, ?_⟩
            rcases hrem.2.2 with hj0 | ⟨_, hj1, hgap_j⟩
            · omega
            · right; refine ⟨by omega, by omega, ?_⟩
              have h1 : l'[j - 1 - 1]! = l[j - 1]! := by
                rw [getElem!_eq (by omega), getElem!_eq (by omega),
                  hget_gt (j - 1) (by omega) (by omega)]
              have h2 : l'[j - 1 + 1]! = l[j + 1]! := by
                rw [getElem!_eq (by omega), getElem!_eq hj1, hget_gt (j + 1) hj1 (by omega)]
                congr 1; omega
              rw [h1, h2]; exact hgap_j
          have hf := preExtractStep_eq_none.mp hnr' (j - 1) (by omega); rw [hj_l'] at hf; cases hf
  have hhead : l[0]! = l'[0]! + 4 := by
    rw [getElem!_eq (by omega), getElem!_eq hlen_pos, hget_lt 0 hidx_pos]
  have hiter_step : iterExtractStep l = some (l', w) := by
    rw [iterExtractStep_eq_some]
    refine ⟨idx, by omega, ?_, fun j hj ↦ ?_, ?_, ?_⟩
    · rw [getElem!_eq (by omega), hget_eq]; exact hx4
    · rw [getElem!_eq (by omega), hget_lt j hj]
      intro h4; exact hmin_nd4 j hj (by rcases h4 with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩)
    · have htake_l : (l.take idx).map (· - 4) = l'.take idx := by
        refine List.ext_getElem (by simp [List.length_take]; omega) fun i hi1 hi2 ↦ ?_
        have hi_idx : i < idx := by simp [List.length_take] at hi1; omega
        simp only [List.getElem_map, List.getElem_take]
        rw [hget_lt i hi_idx]; omega
      have hdrop_l : l.drop (idx + 1) = l'.drop idx := by
        have hlen_pref : ((l'.take idx).map (· + 4) ++ [x]).length = idx + 1 := by
          rw [List.length_append, List.length_map, htake_len, List.length_singleton]
        rw [hl_def, List.drop_append_of_le_length hlen_pref.ge,
          List.drop_of_length_le hlen_pref.le, List.nil_append]
      rw [htake_l, hdrop_l, List.take_append_drop,
        List.mergeSort_eq_self (· ≥ ·) ((isA1List_iff l').mp hl').1.pairwise]
    · rw [getElem!_eq (by omega), hget_eq]; omega
  exact ⟨hl, hnr, hhead, hiter_step, hlen⟩

/-- Left inverse for single-step iterative extraction: `revIterExtractStep l' w = l`. -/
theorem revIterExtractStep_iterExtractStep {l l' : List ℕ} {w : ℕ} (hl : IsA1List l)
    (hnr : preExtractStep l = none) (hstep : iterExtractStep l = some (l', w)) :
    revIterExtractStep l' w = l := by
  rcases iterExtractStep_eq_noSort hl hnr hstep with
    ⟨idx, hlt, hidx_pos, hidx1, hdvd, hmin, hnext_nd, rfl, rfl⟩
  set l' := (l.take idx).map (· - 4) ++ l.drop (idx + 1)
  have htake_len : (l.take idx).length = idx := List.length_take_of_le hlt.le
  have hlen' : l'.length = l.length - 1 := by
    rw [List.length_append, List.length_map, htake_len, List.length_drop]; omega
  have hget_lt : ∀ i, ∀ (_hi : i < idx), l'[i]'(by omega) = l[i] - 4 := fun i hi ↦ by
    have h1 : i < ((l.take idx).map (· - 4)).length := by rw [List.length_map, htake_len]; exact hi
    simp only [l', List.getElem_append_left h1, List.getElem_map, List.getElem_take]
  have hget_ge : ∀ i, ∀ (hi : i < l'.length) (_hge : idx ≤ i),
      l'[i]'hi = l[i + 1]'(by omega) := fun i hi hge ↦ by
    have h1 : ((l.take idx).map (· - 4)).length ≤ i := by rw [List.length_map, htake_len]; exact hge
    simp only [l', List.getElem_append_right h1, List.getElem_drop, List.length_map, htake_len]
    congr 1; omega
  have hidx' : idx < l'.length := by omega
  have hge_idx : 4 * idx + l[idx] ≤ l'[idx]! + 4 * (idx + 1) := by
    rw [getElem!_eq hidx', hget_ge idx hidx' le_rfl]
    have hev : Even l[idx] := by rcases hdvd with ⟨k, hk⟩; exact ⟨2 * k, by omega⟩
    have hdiff := isA1_adj_lt_of_even hl hidx1 (Or.inl hev)
    have hge := isA1_antitone hl (by omega : idx ≤ idx + 1) hidx1
    omega
  have hlt_prev : ∀ j < idx, ¬ (4 * idx + l[idx] ≤ l'[j]! + 4 * (j + 1)) := fun j hj ↦ by
    rw [getElem!_eq (by omega), hget_lt j hj]
    have hdiff_pre := isA1_diff_le hl (i := j) (j := idx - 1) (by omega) (by omega)
    have hdvd_i : 4 ∣ l[idx - 1 + 1] := by simpa [show idx - 1 + 1 = idx by omega] using hdvd
    have hev : Even l[idx - 1 + 1] := by rcases hdvd_i with ⟨k, hk⟩; exact ⟨2 * k, by omega⟩
    have hlast_s := isA1_adj_lt_of_even hl (i := idx - 1) (by omega) (Or.inr hev)
    have hge1 := isA1_antitone hl (by omega : j ≤ idx - 1) (by omega)
    have hge2 := isA1_antitone hl (by omega : idx - 1 ≤ idx) hlt
    have : l[idx - 1 + 1] = l[idx] := by congr 1; omega
    have hpos_j : 0 < l[j] := ((isA1List_iff l).mp hl).2.1 l[j] (List.getElem_mem (by omega))
    have hpos_prev : 0 < l[idx - 1] :=
      ((isA1List_iff l).mp hl).2.1 l[idx - 1] (List.getElem_mem (by omega))
    have hge_j : 4 ≤ l[j] := by
      have hpos_idx : 0 < l[idx] := ((isA1List_iff l).mp hl).2.1 l[idx] (List.getElem_mem hlt)
      have hge_ji := isA1_antitone hl hj.le hlt
      rcases hdvd with ⟨k, hk⟩; omega
    omega
  have hfind : (List.range l'.length).find?
      (fun j ↦ decide (4 * idx + l[idx] ≤ l'[j]! + 4 * (j + 1))) = some idx :=
    List.find?_range_eq_some.mpr ⟨decide_eq_true hge_idx, List.mem_range.mpr hidx',
      fun j hj ↦ by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hlt_prev j hj⟩
  rw [revIterExtractStep_def, hfind]; dsimp only
  have htake_back : (l'.take idx).map (· + 4) = l.take idx := by
    refine List.ext_getElem (by simp [List.length_take]; omega) fun i hi1 hi2 ↦ ?_
    have hi_idx : i < idx := by simp [List.length_take] at hi1; omega
    simp only [List.getElem_map, List.getElem_take]
    rw [hget_lt i hi_idx]
    have hge_ii := isA1_antitone hl hi_idx.le hlt
    have hpos_idx : 0 < l[idx] := ((isA1List_iff l).mp hl).2.1 l[idx] (List.getElem_mem hlt)
    rcases hdvd with ⟨k, hk⟩; omega
  have hdrop_back : l'.drop idx = l.drop (idx + 1) := by
    rw [List.drop_append_of_le_length (by rw [List.length_map, htake_len])]
    simp
  rw [htake_back, hdrop_back, show 4 * idx + l[idx] - 4 * idx = l[idx] by omega]
  rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hlt,
    List.take_append_drop]

/-- Full specification of `revIterExtract αstar δ₂`. -/
theorem revIterExtract_spec {αstar δ₂ : List ℕ} (hα : IsA1List αstar)
    (hnd : ∀ x ∈ αstar, ¬ 4 ∣ x) (hδsort : δ₂.SortedLE)
    (hcond : SplitIterCond αstar[0]! δ₂.reverse)
    (hδ : ∀ w ∈ δ₂, 0 < w ∧ 4 ∣ w ∧ w ≤ 4 * αstar.length) :
    let α₁ := revIterExtract αstar δ₂
    IsA1List α₁ ∧ preExtractStep α₁ = none ∧ iterExtract α₁ = (αstar, δ₂) ∧
      α₁[0]! = αstar[0]! + 4 * δ₂.length := by
  have hfold : ∀ us acc prev : List ℕ, IsA1List acc → preExtractStep acc = none →
      SplitIterCond acc[0]! us → us.SortedGE →
      (∀ u ∈ us, 0 < u ∧ 4 ∣ u ∧ u ≤ 4 * acc.length) →
      iterExtract acc = (αstar, prev) →
      (prev = [] ∨ ∃ w0 rest, prev = w0 :: rest ∧ ∀ u ∈ us, u ≤ w0) →
      acc[0]! = αstar[0]! + 4 * prev.length →
      let res := us.foldl revIterExtractStep acc
      IsA1List res ∧ preExtractStep res = none ∧
        iterExtract res = (αstar, us.reverse ++ prev) ∧
        res[0]! = αstar[0]! + 4 * (us.reverse ++ prev).length := by
    intro us
    induction us with
    | nil =>
      intro acc prev ha hnr _ _ _ hiter _ hhead
      exact ⟨ha, hnr, by simpa using hiter, by simpa using hhead⟩
    | cons u us ih =>
      intro acc prev ha hnr hcu hsort hu hiter hprev hhead
      rw [List.foldl_cons]
      have hcond_u := (splitIterCond_cons acc[0]! u us).mp hcu
      have hu0 := hu u List.mem_cons_self
      have hwnext : ∀ l'' wn, iterExtractStep acc = some (l'', wn) → u ≤ wn := by
        intro l'' wn hstep
        rw [iterExtract_some hstep] at hiter
        rcases hprev with rfl | ⟨w0, rest, heq_prev, hw0⟩
        · cases (Prod.ext_iff.mp hiter).2
        · have hw0_eq : wn = w0 := by
            have := congrArg List.head? (Prod.ext_iff.mp hiter).2
            rw [heq_prev] at this; simpa using this
          subst hw0_eq; exact hw0 u List.mem_cons_self
      have hstep := revIterExtractStep_spec ha hnr hu0.1 hu0.2.1 hcond_u.1 hu0.2.2 hwnext
      dsimp only at hstep
      have hiter' : iterExtract (revIterExtractStep acc u) = (αstar, u :: prev) := by
        rw [iterExtract_some hstep.2.2.2.1, hiter]
      have hprev' : u :: prev = [] ∨
          ∃ w0 rest, u :: prev = w0 :: rest ∧ ∀ v ∈ us, v ≤ w0 :=
        Or.inr ⟨u, prev, rfl, fun v hv ↦ List.rel_of_pairwise_cons hsort.pairwise hv⟩
      have hhead' : (revIterExtractStep acc u)[0]! = αstar[0]! + 4 * (u :: prev).length := by
        simp only [List.length_cons]; omega
      have hcond' : SplitIterCond (revIterExtractStep acc u)[0]! us := by
        rw [hstep.2.2.1]; exact hcond_u.2
      have hus' : ∀ v ∈ us, 0 < v ∧ 4 ∣ v ∧ v ≤ 4 * (revIterExtractStep acc u).length := by
        intro v hv; have hv0 := hu v (List.mem_cons_of_mem u hv)
        exact ⟨hv0.1, hv0.2.1, by omega⟩
      have ih_res := ih (revIterExtractStep acc u) (u :: prev) hstep.1 hstep.2.1 hcond'
        hsort.pairwise.tail.sortedGE hus' hiter' hprev' hhead'
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using ih_res
  have hnr_star : preExtractStep αstar = none := by
    rw [preExtractStep_eq_none]; intro j hj; by_contra hrem_t
    have hrem := (isRemovableAt_eq_true αstar j).mp (Bool.eq_true_of_not_eq_false hrem_t)
    rw [getElem!_eq hj] at hrem
    exact hnd αstar[j] (List.getElem_mem hj) hrem.2.1
  have hiter_star : iterExtract αstar = (αstar, []) :=
    iterExtract_none (iterExtractStep_eq_none.mpr hnd)
  have hrev_sort : δ₂.reverse.SortedGE := by
    rw [List.sortedGE_iff_pairwise]; exact hδsort.pairwise.reverse.imp fun h ↦ h
  have hres := hfold δ₂.reverse αstar [] hα hnr_star hcond hrev_sort
    (fun u hu ↦ hδ u (List.mem_reverse.mp hu)) hiter_star (Or.inl rfl) (by simp)
  simpa [revIterExtract_def] using hres

/-- Left inverse of `revIterExtract` on `iterExtract`: recovers `α₁` from `(αstar, δ₂)`. -/
theorem revIterExtract_iterExtract {α₁ αstar δ₂ : List ℕ} (hl : IsA1List α₁)
    (hnr : preExtractStep α₁ = none) (hiter : iterExtract α₁ = (αstar, δ₂)) :
    revIterExtract αstar δ₂ = α₁ := by
  induction hlen : α₁.length using Nat.strong_induction_on generalizing α₁ αstar δ₂ with
  | ind n ih =>
    cases hstep : iterExtractStep α₁ with
    | none =>
      rw [iterExtract_none hstep] at hiter; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hiter
      rfl
    | some val =>
      rcases val with ⟨l', w⟩; rw [iterExtract_some hstep] at hiter
      have hspec := iterExtractStep_spec hl hnr hstep
      have hlen' : l'.length < n := by
        rcases iterExtractStep_eq_noSort hl hnr hstep with ⟨idx, hlt, -, -, -, -, -, rfl, -⟩
        rw [← hlen, List.length_append, List.length_map, List.length_take_of_le hlt.le,
          List.length_drop]; omega
      obtain ⟨δ₂', hδ₂', hiter'⟩ : ∃ δ₂', δ₂ = w :: δ₂' ∧ iterExtract l' = (αstar, δ₂') := by
        cases hres : iterExtract l' with
        | mk a' d' =>
          rw [hres] at hiter; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hiter; exact ⟨d', rfl, rfl⟩
      subst hδ₂'
      have ih' := ih l'.length hlen' hspec.1 hspec.2.1 hiter' rfl
      rw [revIterExtract_def, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ← revIterExtract_def, ih']
      exact revIterExtractStep_iterExtractStep hl hnr hstep

/-! ### Reverse Pre-Extraction (`revPreExtract`) -/

/-- Specification of a single `revPreExtractStep` on a valid `A1` list. -/
theorem revPreExtractStep_spec {l : List ℕ} {d : ℕ} (hl : IsA1List l) (hd_pos : 0 < d)
    (hd4 : 4 ∣ d) (hd_ub : d ≤ l[0]! + 3)
    (hd_next : ∀ l'' x, preExtractStep l = some (l'', x) → x ≤ d) :
    let l' := revPreExtractStep l d
    IsA1List l' ∧ preExtractStep l' = some (l, d) ∧ l[0]! ≤ l'[0]! := by
  have hne : l ≠ [] := by
    intro hnil; subst hnil; simp at hd_ub; rcases hd4 with ⟨k, rfl⟩; omega
  have hlen_pos : 0 < l.length := List.length_pos_of_ne_nil hne
  have hlast_lt := isA1_last_lt hl hne
  have hd_ge4 : 4 ≤ d := by rcases hd4 with ⟨k, rfl⟩; omega
  by_cases hge0 : l[0]! ≤ d
  · have hl'_eq : revPreExtractStep l d = d :: l := by
      rw [revPreExtractStep_def]
      refine List.mergeSort_eq_self (· ≥ ·) ?_
      rw [List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, ((isA1List_iff l).mp hl).1.pairwise⟩
      rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
      have hge := isA1_antitone hl (Nat.zero_le i) hi
      rw [getElem!_eq hlen_pos] at hge0; omega
    rw [hl'_eq]
    have hl' : IsA1List (d :: l) := by
      rw [isA1List_iff]
      refine ⟨?_, fun y hy ↦ ?_, fun y hy hoy ↦ ?_, fun i hi ↦ ?_, fun hne' ↦ ?_⟩
      · rw [List.sortedGE_iff_pairwise, List.pairwise_cons]
        refine ⟨fun y hy ↦ ?_, ((isA1List_iff l).mp hl).1.pairwise⟩
        rcases List.mem_iff_getElem.mp hy with ⟨i, hi, rfl⟩
        have hge := isA1_antitone hl (Nat.zero_le i) hi
        rw [getElem!_eq hlen_pos] at hge0; omega
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact hd_pos
        · exact ((isA1List_iff l).mp hl).2.1 y hy'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · rcases hd4 with ⟨k, hk⟩
          exact absurd hoy (Nat.not_odd_iff_even.mpr ⟨2 * k, by omega⟩)
        · have hne_dy : d ≠ y := fun heq ↦ by
            subst heq; rcases hd4 with ⟨k, hk⟩
            exact absurd hoy (Nat.not_odd_iff_even.mpr ⟨2 * k, by omega⟩)
          rw [List.count_cons, beq_false_of_ne hne_dy]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          simpa using ((isA1List_iff l).mp hl).2.2.1 y hy' hoy
      · cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, a1Gap_def]
          rw [getElem!_eq hlen_pos] at hd_ub hge0; omega
        | succ i' =>
          simp only [List.getElem_cons_succ]
          exact ((isA1List_iff l).mp hl).2.2.2.1 i' (by simpa using hi)
      · rw [List.getLast_cons hne]; exact ((isA1List_iff l).mp hl).2.2.2.2 hne
    have hstep' : preExtractStep (d :: l) = some (l, d) := by
      rw [preExtractStep_eq_some]
      refine ⟨0, Nat.succ_pos l.length, ?_, fun _ hk ↦ by omega, rfl, rfl⟩
      rw [isRemovableAt_eq_true]; exact ⟨Nat.succ_pos l.length, hd4, Or.inl rfl⟩
    refine ⟨hl', hstep', ?_⟩
    rw [getElem!_eq hlen_pos] at hge0 ⊢
    rw [getElem!_eq (Nat.succ_pos l.length)]; simp; omega
  · have hlt_d : d < l[0]! := Nat.lt_of_not_le hge0
    have hfind_ne : (List.range l.length).find? (fun j ↦ decide (l[j]! ≤ d)) ≠ none := by
      rw [ne_eq, List.find?_eq_none]
      intro hall
      have hmem := hall (l.length - 1) (List.mem_range.mpr (by omega))
      simp only [decide_eq_true_eq, getElem!_eq (by omega : l.length - 1 < l.length)] at hmem
      omega
    obtain ⟨j0, hj0_find⟩ := Option.ne_none_iff_exists'.mp hfind_ne
    have hj0_eq := List.find?_range_eq_some.mp hj0_find
    have hj0_lt : j0 < l.length := List.mem_range.mp hj0_eq.2.1
    have hj0_le : l[j0] ≤ d := by simpa [getElem!_eq hj0_lt] using hj0_eq.1
    have hj0_min : ∀ i (hi : i < j0), d < l[i]'(hi.trans hj0_lt) := fun i hi ↦ by
      have h : decide (l[i]! ≤ d) = false := by simpa using hj0_eq.2.2 i hi
      rw [decide_eq_false_iff_not, getElem!_eq (hi.trans hj0_lt)] at h
      omega
    have hj0_pos : 0 < j0 := by
      by_contra hz; have h0 : j0 = 0 := by omega
      subst h0; rw [getElem!_eq hlen_pos] at hlt_d; omega
    have hl'_eq : revPreExtractStep l d = l.take j0 ++ d :: l.drop j0 := by
      rw [revPreExtractStep_def]
      have hsorted_cand : (l.take j0 ++ d :: l.drop j0).SortedGE := by
        rw [List.sortedGE_iff_pairwise, List.pairwise_append]
        refine ⟨((isA1List_iff l).mp hl).1.pairwise.take, ?_, fun a ha b hb ↦ ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun b hb ↦ ?_, ((isA1List_iff l).mp hl).1.pairwise.drop⟩
          rcases List.mem_iff_getElem.mp hb with ⟨k, hk, rfl⟩
          rw [List.length_drop] at hk; rw [List.getElem_drop]
          have hge := isA1_antitone hl (by omega : j0 ≤ j0 + k) (by omega); omega
        · rcases List.mem_iff_getElem.mp ha with ⟨i, hi, rfl⟩
          rw [List.length_take, Nat.min_eq_left hj0_lt.le] at hi; rw [List.getElem_take]
          have hdi := hj0_min i hi
          rcases List.mem_cons.mp hb with rfl | hb'
          · omega
          · rcases List.mem_iff_getElem.mp hb' with ⟨k, hk, rfl⟩
            rw [List.length_drop] at hk; rw [List.getElem_drop]
            have hge := isA1_antitone hl (by omega : i ≤ j0 + k) (by omega); omega
      refine list_perm_eq_of_sortedGE List.sortedGE_mergeSort hsorted_cand ?_
      refine (List.mergeSort_perm (d :: l) (· ≥ ·)).trans ?_
      have hpm : (l.take j0 ++ d :: l.drop j0).Perm (d :: (l.take j0 ++ l.drop j0)) :=
        List.perm_middle
      rw [List.take_append_drop] at hpm
      exact hpm.symm
    rw [hl'_eq]
    set l' := l.take j0 ++ d :: l.drop j0 with hl'_def
    have htake_len : (l.take j0).length = j0 := List.length_take_of_le hj0_lt.le
    have hlen' : l'.length = l.length + 1 := by
      rw [hl'_def, List.length_append, htake_len, List.length_cons, List.length_drop]; omega
    have hget_lt : ∀ i, ∀ (_hi : i < j0), l'[i]'(by omega) = l[i]'(by omega) := fun i hi ↦ by
      have h1 : i < (l.take j0).length := by rw [htake_len]; exact hi
      simp only [hl'_def, List.getElem_append_left h1, List.getElem_take]
    have hget_eq : l'[j0]'(by omega) = d := by
      have h1 : (l.take j0).length ≤ j0 := by rw [htake_len]
      simp only [hl'_def, List.getElem_append_right h1, htake_len, Nat.sub_self,
        List.getElem_cons_zero]
    have hget_gt : ∀ i, ∀ (hi : i < l'.length) (_hgt : j0 < i),
        l'[i]'hi = l[i - 1]'(by omega) := fun i hi hgt ↦ by
      have h1 : (l.take j0).length ≤ i := by rw [htake_len]; omega
      simp only [hl'_def, List.getElem_append_right h1, htake_len]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i - j0 ≠ 0)
      simp only [hk, List.getElem_cons_succ, List.getElem_drop]
      congr 1; omega
    have hl' : IsA1List l' := by
      rw [isA1List_iff]
      have hsorted' : l'.SortedGE := by
        rw [← hl'_eq, revPreExtractStep_def]; exact List.sortedGE_mergeSort
      refine ⟨hsorted', fun y hy ↦ ?_, fun y hy hoy ↦ ?_, fun i hi ↦ ?_, fun hne' ↦ ?_⟩
      · have hmem : y ∈ d :: l := by
          rw [hl'_def] at hy
          rcases List.mem_append.mp hy with h | h
          · exact List.mem_cons_of_mem d (List.mem_of_mem_take h)
          · rcases List.mem_cons.mp h with rfl | h'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem d (List.mem_of_mem_drop h')
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hd_pos
        · exact ((isA1List_iff l).mp hl).2.1 y hmem'
      · have hperm : l'.Perm (d :: l) := by
          rw [hl'_def]
          have hpm : (l.take j0 ++ d :: l.drop j0).Perm (d :: (l.take j0 ++ l.drop j0)) :=
            List.perm_middle
          rwa [List.take_append_drop] at hpm
        rw [hperm.count_eq]
        have hne_dy : d ≠ y := fun heq ↦ by
          subst heq; rcases hd4 with ⟨k, hk⟩
          exact absurd hoy (Nat.not_odd_iff_even.mpr ⟨2 * k, by omega⟩)
        rw [List.count_cons, beq_false_of_ne hne_dy]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        by_cases hyl : y ∈ l
        · exact ((isA1List_iff l).mp hl).2.2.1 y hyl hoy
        · simp [List.count_eq_zero.mpr hyl]
      · by_cases hi1 : i + 1 < j0
        · rw [hget_lt i (by omega), hget_lt (i + 1) hi1]
          exact ((isA1List_iff l).mp hl).2.2.2.1 i (by omega)
        · by_cases hi1_eq : i + 1 = j0
          · rw [hget_lt i (by omega), show l'[i + 1] = l'[j0]'(by omega) by congr 1, hget_eq,
              a1Gap_def]
            have h1 : l[i]'(by omega) = l[j0 - 1] := by congr 1; omega
            have hgap0_raw := ((isA1List_iff l).mp hl).2.2.2.1 (j0 - 1) (by omega)
            have hj0_eq : l[j0 - 1 + 1] = l[j0] := by congr 1; omega
            have hgap0 := (a1Gap_def l[j0 - 1] l[j0]).mp (hj0_eq ▸ hgap0_raw)
            have hlt_prev := hj0_min (j0 - 1) (by omega)
            rw [h1]
            refine ⟨by omega, fun _ ↦ ?_⟩
            by_cases he_prev : Even l[j0 - 1]
            · have := hgap0.2 (Or.inl he_prev); omega
            · have hev_d : Even d := by rcases hd4 with ⟨k, hk⟩; exact ⟨2 * k, by omega⟩
              have hlt_eq : l[j0 - 1] - d ≤ 3 := by
                by_contra hnot
                have : l[j0 - 1] - d = 4 := by omega
                have hdiff4 : l[j0 - 1] - l[j0] = 4 := by omega
                have hj0_eq_d : d = l[j0] := by omega
                have hev_j0 : Even l[j0] := by rw [← hj0_eq_d]; exact hev_d
                have := hgap0.2 (Or.inr hev_j0); omega
              omega
          · by_cases hi_eq : i = j0
            · rw [show l'[i] = l'[j0]'(by omega) by congr 1, hget_eq,
                hget_gt (i + 1) hi (by omega), a1Gap_def]
              have h1 : l[i + 1 - 1]'(by omega) = l[j0] := by simp [hi_eq]
              have hgap0_raw := ((isA1List_iff l).mp hl).2.2.2.1 (j0 - 1) (by omega)
              have hj0_eq : l[j0 - 1 + 1] = l[j0] := by congr 1; omega
              have hgap0 := (a1Gap_def l[j0 - 1] l[j0]).mp (hj0_eq ▸ hgap0_raw)
              have hlt_prev := hj0_min (j0 - 1) (by omega)
              rw [h1]; refine ⟨by omega, fun _ ↦ ?_⟩
              by_contra hnot
              have hdeq : d = l[j0 - 1] := by omega
              have hev_prev : Even l[j0 - 1] := by
                rw [← hdeq]; rcases hd4 with ⟨k, hk⟩; exact ⟨2 * k, by omega⟩
              have := hgap0.2 (Or.inl hev_prev); omega
            · rw [hget_gt i (by omega) (by omega), hget_gt (i + 1) hi (by omega)]
              have h1 : l[i + 1 - 1]'(by omega) = l[i - 1 + 1]'(by omega) := by congr 1; omega
              rw [h1]; exact ((isA1List_iff l).mp hl).2.2.2.1 (i - 1) (by omega)
      · rw [List.getLast_eq_getElem hne', hget_gt (l'.length - 1) (by omega) (by omega)]
        have h1 : l[l'.length - 1 - 1]'(by omega) = l[l.length - 1]'(by omega) := by congr 1; omega
        rw [h1]; exact hlast_lt
    have hnr_lt : ∀ i < j0, isRemovableAt l' i = false := fun i hi ↦ by
      by_contra hrem_t
      have hrem := (isRemovableAt_eq_true l' i).mp (Bool.eq_true_of_not_eq_false hrem_t)
      rw [getElem!_eq (by omega), hget_lt i hi] at hrem
      have h4i : 4 ∣ l[i] := hrem.2.1
      have hlt_prev : i + 1 < l.length := by
        by_contra hge
        have : l[i] = l[l.length - 1]'(by omega) := by congr 1; omega
        omega
      have hev_i : Even l[i] := by rcases h4i with ⟨k, hk⟩; exact ⟨2 * k, by omega⟩
      have hdiff_i := isA1_adj_lt_of_even hl (i := i) hlt_prev (Or.inl hev_i)
      have hge_i := isA1_antitone hl (by omega : i ≤ i + 1) hlt_prev
      have hd_li : d < l[i] := hj0_min i hi
      have hi1_lt : i + 1 < j0 := by
        by_contra hge
        have hi1_eq : i + 1 = j0 := by omega
        have hle_j0 : l[i + 1] ≤ d := by
          have : l[i + 1] = l[j0] := by congr 1
          omega
        rcases hd4 with ⟨k, rfl⟩; rcases h4i with ⟨m, hm⟩; omega
      have hrem_l : isRemovableAt l i = true := by
        rw [isRemovableAt_eq_true]
        refine ⟨by omega, by rw [getElem!_eq (by omega)]; exact h4i, ?_⟩
        rcases hrem.2.2 with hi0 | ⟨hipos, hi1', hgap'⟩
        · exact Or.inl hi0
        · right; refine ⟨hipos, hlt_prev, ?_⟩
          rw [getElem!_eq (by omega), getElem!_eq hlt_prev]
          rw [getElem!_eq (by omega), getElem!_eq hi1', hget_lt (i - 1) (by omega),
            hget_lt (i + 1) hi1_lt] at hgap'
          exact hgap'
      have hstep_ne : preExtractStep l ≠ none := by
        intro hnone; have hf := preExtractStep_eq_none.mp hnone i (by omega)
        rw [hrem_l] at hf; cases hf
      obtain ⟨⟨l'', x⟩, hx_eq⟩ := Option.ne_none_iff_exists'.mp hstep_ne
      have hx_le := hd_next l'' x hx_eq
      rcases preExtractStep_eq_some.mp hx_eq with ⟨k, hk, _, hk_min, -, rfl⟩
      have hki : k ≤ i := by
        by_contra hlt_ki; have hf := hk_min i (by omega); rw [hrem_l] at hf; cases hf
      have hge_ki := isA1_antitone hl hki (by omega)
      rw [getElem!_eq hk] at hx_le; omega
    have hstep' : preExtractStep l' = some (l, d) := by
      rw [preExtractStep_eq_some]
      refine ⟨j0, by omega, ?_, hnr_lt, ?_, ?_⟩
      · rw [isRemovableAt_eq_true]
        refine ⟨by omega, by rw [getElem!_eq (by omega), hget_eq]; exact hd4, ?_⟩
        right; refine ⟨hj0_pos, by omega, ?_⟩
        rw [getElem!_eq (by omega), getElem!_eq (by omega), hget_lt (j0 - 1) (by omega),
          hget_gt (j0 + 1) (by omega) (by omega)]
        have h1 : l[j0 + 1 - 1]'(by omega) = l[j0 - 1 + 1]'(by omega) := by congr 1; omega
        rw [h1]; exact ((isA1List_iff l).mp hl).2.2.2.1 (j0 - 1) (by omega)
      · have h_erase : l'.eraseIdx j0 = l := by
          rw [hl'_def, List.eraseIdx_append_of_length_le (by rw [htake_len]),
            htake_len, Nat.sub_self, List.eraseIdx_cons_zero, List.take_append_drop]
        exact h_erase.symm
      · rw [getElem!_eq (by omega), hget_eq]
    refine ⟨hl', hstep', ?_⟩
    rw [getElem!_eq hlen_pos, getElem!_eq (by omega : 0 < l'.length), hget_lt 0 hj0_pos]

/-- Full specification of `revPreExtract α₁ δ₁`. -/
theorem revPreExtract_spec {α₁ δ₁ : List ℕ} (hl : IsA1List α₁) (hnr : preExtractStep α₁ = none)
    (hδsort : δ₁.SortedGE) (hδ : ∀ d ∈ δ₁, 0 < d ∧ 4 ∣ d ∧ d ≤ α₁[0]! + 3) :
    IsA1List (revPreExtract α₁ δ₁) ∧ preExtract (revPreExtract α₁ δ₁) = (α₁, δ₁) := by
  have hfold : ∀ ds acc prev : List ℕ, IsA1List acc → α₁[0]! ≤ acc[0]! → ds.SortedLE →
      (∀ d ∈ ds, 0 < d ∧ 4 ∣ d ∧ d ≤ α₁[0]! + 3) →
      preExtract acc = (α₁, prev) →
      (prev = [] ∨ ∃ x0 rest, prev = x0 :: rest ∧ ∀ d ∈ ds, x0 ≤ d) →
      let res := ds.foldl revPreExtractStep acc
      IsA1List res ∧ preExtract res = (α₁, ds.reverse ++ prev) := by
    intro ds
    induction ds with
    | nil =>
      intro acc prev ha _ _ _ hpre _
      exact ⟨ha, by simpa using hpre⟩
    | cons d ds ih =>
      intro acc prev ha hhead hsort hd hpre hprev
      rw [List.foldl_cons]
      have hd0 := hd d List.mem_cons_self
      have hxnext : ∀ l'' x, preExtractStep acc = some (l'', x) → x ≤ d := by
        intro l'' x hstep
        rw [preExtract_some hstep] at hpre
        rcases hprev with rfl | ⟨x0, rest, heq_prev, hx0⟩
        · cases (Prod.ext_iff.mp hpre).2
        · have hx0_eq : x = x0 := by
            have := congrArg List.head? (Prod.ext_iff.mp hpre).2
            rw [heq_prev] at this; simpa using this
          subst hx0_eq; exact hx0 d List.mem_cons_self
      have hstep := revPreExtractStep_spec ha hd0.1 hd0.2.1 (by omega) hxnext
      dsimp only at hstep
      have hpre' : preExtract (revPreExtractStep acc d) = (α₁, d :: prev) := by
        rw [preExtract_some hstep.2.1, hpre]
      have hprev' : d :: prev = [] ∨
          ∃ x0 rest, d :: prev = x0 :: rest ∧ ∀ v ∈ ds, x0 ≤ v :=
        Or.inr ⟨d, prev, rfl, fun v hv ↦ List.rel_of_pairwise_cons hsort.pairwise hv⟩
      have ih_res := ih (revPreExtractStep acc d) (d :: prev) hstep.1 (by omega)
        hsort.pairwise.tail.sortedLE (fun v hv ↦ hd v (List.mem_cons_of_mem d hv)) hpre' hprev'
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using ih_res
  have hrev_sort : δ₁.reverse.SortedLE := by
    rw [List.sortedLE_iff_pairwise]; exact hδsort.pairwise.reverse.imp fun h ↦ h
  have hres := hfold δ₁.reverse α₁ [] hl le_rfl hrev_sort
    (fun d hd ↦ hδ d (List.mem_reverse.mp hd)) (preExtract_none hnr) (Or.inl rfl)
  simpa [revPreExtract_def] using hres

/-- Left inverse of `revPreExtract` on `preExtract`: recovers `l` from `(α₁, δ₁)`. -/
theorem revPreExtract_preExtract {l α₁ δ₁ : List ℕ} (hl : IsA1List l)
    (hpre : preExtract l = (α₁, δ₁)) : revPreExtract α₁ δ₁ = l := by
  induction hlen : l.length using Nat.strong_induction_on generalizing l α₁ δ₁ with
  | ind n ih =>
    cases hstep : preExtractStep l with
    | none =>
      rw [preExtract_none hstep] at hpre; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpre
      rfl
    | some val =>
      rcases val with ⟨l', d⟩; rw [preExtract_some hstep] at hpre
      have hspec := preExtractStep_spec hl hstep
      have hlen' : l'.length < n := by
        rcases hspec.2.2.2.2.2.2.2.2 with ⟨j, hj, rfl, -⟩
        rw [← hlen, List.length_eraseIdx, ite_eq_left_iff.mpr (fun hn ↦ absurd hj hn)]; omega
      obtain ⟨δ₁', hδ₁', hpre'⟩ : ∃ δ₁', δ₁ = d :: δ₁' ∧ preExtract l' = (α₁, δ₁') := by
        cases hres : preExtract l' with
        | mk a' d' =>
          rw [hres] at hpre; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpre; exact ⟨d', rfl, rfl⟩
      subst hδ₁'
      have ih' := ih l'.length hlen' hspec.1 hpre' rfl
      rw [revPreExtract_def, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ← revPreExtract_def, ih', revPreExtractStep_def]
      rcases hspec.2.2.2.2.2.2.2.2 with ⟨j, hj, rfl, rfl, -, -⟩
      refine list_perm_eq_of_sortedGE List.sortedGE_mergeSort ((isA1List_iff l).mp hl).1 ?_
      refine (List.mergeSort_perm (l[j] :: l.eraseIdx j) (· ≥ ·)).trans ?_
      conv_rhs => rw [← List.take_append_drop j l, List.drop_eq_getElem_cons hj]
      rw [List.eraseIdx_eq_take_drop_succ]
      exact List.perm_middle.symm

end Papers.arxiv_2608_05142
