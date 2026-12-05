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

public import Papers.arxiv_2608_05142.InsertionCGJL

/-!
# Un-insertion and Delta-Splitting for the Inverse CGJL Map (`N = 2`)

This module formalizes the first two stages of the inverse Chen–Gao–Ji–Li map
$\Phi^{-1} : \mathcal{A}_2(n) \to \mathcal{A}_1(n)$: closed-form un-insertion (`uninsert`) and
greedy splitting of the extracted multiples of `4` (`splitExtractDelta`). It proves that
`uninsert` recovers valid `(αstar, δ)` from any `IsA2List β` and inverts `insertDelta` on valid
pairs, and that `splitExtractDelta` cleanly separates the iterative-extraction and pre-extraction
components `(δ₂, δ₁)`.

## Main declarations

- `Papers.arxiv_2608_05142.tailMult`, `Papers.arxiv_2608_05142.shiftAt`,
  `Papers.arxiv_2608_05142.uninsertBase`, `Papers.arxiv_2608_05142.uninsertDelta`,
  `Papers.arxiv_2608_05142.uninsert`: closed-form inversion of `insertDelta`.
- `Papers.arxiv_2608_05142.uninsert_spec`,
  `Papers.arxiv_2608_05142.uninsert_insertDelta`: soundness and left-inverse property of
  `uninsert`.
- `Papers.arxiv_2608_05142.SplitIterCond`,
  `Papers.arxiv_2608_05142.splitExtractDeltaAux`,
  `Papers.arxiv_2608_05142.splitExtractDelta`: greedy separation of `δ` into `(δ₂, δ₁)`.
- `Papers.arxiv_2608_05142.splitExtractDelta_spec`,
  `Papers.arxiv_2608_05142.iterExtract_head_and_cond`,
  `Papers.arxiv_2608_05142.splitExtractDelta_extractPhi`: soundness and round-trip compatibility
  with `extractPhi`.

## Source correspondence

Source file: `main-5.tex` (`arXiv:2608.05142`, Section 2.3
`\label{sec:map2}`):

- Definition `\label{def:Phi}` (inverse insertion & extraction split, citing
  Chen–Gao–Ji–Li Section 3): `uninsert`, `uninsert_spec`, `uninsert_insertDelta`,
  `splitExtractDelta`, `splitExtractDelta_spec`, `splitExtractDelta_extractPhi`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_05142

/-! ### Closed-Form Un-insertion Definitions -/

/-- Multiplicity of `4 * (i + 1)` recovered from adjacent entries of `β`. -/
def tailMult (β : List ℕ) (i : ℕ) : ℕ :=
  if i + 1 < β.length then
    if Even β[i]! ∨ Even β[i + 1]! then (β[i]! - β[i + 1]!) / 4
    else (β[i]! - β[i + 1]! - 1) / 4
  else if i < β.length then β[i]! / 4
  else 0

/-- Unfolding equation for `tailMult`. -/
theorem tailMult_def (β : List ℕ) (i : ℕ) :
    tailMult β i =
      if i + 1 < β.length then
        if Even β[i]! ∨ Even β[i + 1]! then (β[i]! - β[i + 1]!) / 4
        else (β[i]! - β[i + 1]! - 1) / 4
      else if i < β.length then β[i]! / 4
      else 0 := by rfl

/-- Total number of `4`-shifts applied to entry `i` of `β`, given by summing `tailMult β j`
over `i ≤ j < β.length`. -/
def shiftAt (β : List ℕ) (i : ℕ) : ℕ :=
  (((List.range β.length).drop i).map (tailMult β)).sum

/-- Unfolding equation for `shiftAt`. -/
theorem shiftAt_def (β : List ℕ) (i : ℕ) :
    shiftAt β i = (((List.range β.length).drop i).map (tailMult β)).sum := by rfl

/-- Base list `α*` recovered from `β` by subtracting `4 * shiftAt β i` from each entry. -/
def uninsertBase (β : List ℕ) : List ℕ :=
  (List.range β.length).map fun i ↦ β[i]! - 4 * shiftAt β i

/-- Unfolding equation for `uninsertBase`. -/
theorem uninsertBase_def (β : List ℕ) :
    uninsertBase β = (List.range β.length).map fun i ↦ β[i]! - 4 * shiftAt β i := by rfl

/-- Weakly decreasing list `δ` of extracted multiples of `4` recovered from `β`. -/
def uninsertDelta (β : List ℕ) : List ℕ :=
  (List.range β.length).reverse.flatMap fun i ↦ List.replicate (tailMult β i) (4 * (i + 1))

/-- Unfolding equation for `uninsertDelta`. -/
theorem uninsertDelta_def (β : List ℕ) :
    uninsertDelta β =
      (List.range β.length).reverse.flatMap fun i ↦
        List.replicate (tailMult β i) (4 * (i + 1)) := by rfl

/-- Closed-form inverse of `insertDelta`: returns `(α*, δ)`. -/
def uninsert (β : List ℕ) : List ℕ × List ℕ :=
  (uninsertBase β, uninsertDelta β)

/-- Unfolding equation for `uninsert`. -/
theorem uninsert_def (β : List ℕ) : uninsert β = (uninsertBase β, uninsertDelta β) := by rfl

/-! ### List-Level Helpers for Un-insertion -/

private theorem getElem!_eq {l : List ℕ} {i : ℕ} (hi : i < l.length) : l[i]! = l[i] := by
  simp [hi]

private theorem sortedGE_antitone {l : List ℕ} (hl : l.SortedGE) {i j : ℕ}
    (hij : i ≤ j) (hj : j < l.length) : l[j] ≤ l[i] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hl.pairwise i j (hlt.trans hj) hj hlt

private theorem list_perm_eq_of_sortedGE {l₁ l₂ : List ℕ} (h1 : l₁.SortedGE) (h2 : l₂.SortedGE)
    (hp : l₁.Perm l₂) : l₁ = l₂ :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ le_antisymm hba hab)
    h1.pairwise h2.pairwise hp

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

private theorem shiftAt_ge (β : List ℕ) {i : ℕ} (hi : β.length ≤ i) : shiftAt β i = 0 := by
  rw [shiftAt_def, List.drop_of_length_le (by simpa using hi)]; rfl

private theorem shiftAt_succ (β : List ℕ) {i : ℕ} (hi : i < β.length) :
    shiftAt β i = tailMult β i + shiftAt β (i + 1) := by
  rw [shiftAt_def, shiftAt_def]
  have hlt : i < (List.range β.length).length := by simpa using hi
  have hdrop : (List.range β.length).drop i =
      (List.range β.length)[i] :: (List.range β.length).drop (i + 1) :=
    List.drop_eq_getElem_cons hlt
  rw [hdrop, List.map_cons, List.sum_cons, List.getElem_range]

private theorem sortedGE_reverse_range_flatMap (L : ℕ) (c : ℕ → ℕ) :
    ((List.range L).reverse.flatMap fun i ↦ List.replicate (c i) (4 * (i + 1))).SortedGE := by
  induction L with
  | zero => simp [List.sortedGE_iff_pairwise]
  | succ L ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons, List.sortedGE_iff_pairwise, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih.pairwise, ?_⟩
    intro a ha b hb
    rcases List.mem_replicate.mp ha with ⟨_, rfl⟩
    rw [List.mem_flatMap] at hb
    rcases hb with ⟨j, hj, hbj⟩
    rw [List.mem_reverse, List.mem_range] at hj
    rcases List.mem_replicate.mp hbj with ⟨_, rfl⟩
    omega

private theorem mem_reverse_range_flatMap_iff (L : ℕ) (c : ℕ → ℕ) (w : ℕ) :
    w ∈ ((List.range L).reverse.flatMap fun i ↦ List.replicate (c i) (4 * (i + 1))) ↔
      ∃ j < L, 0 < c j ∧ w = 4 * (j + 1) := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j, hj, hw⟩
    rw [List.mem_reverse, List.mem_range] at hj
    rcases List.mem_replicate.mp hw with ⟨hc, rfl⟩
    exact ⟨j, hj, Nat.pos_of_ne_zero hc, rfl⟩
  · rintro ⟨j, hj, hc, rfl⟩
    exact ⟨j, List.mem_reverse.mpr (List.mem_range.mpr hj),
      List.mem_replicate.mpr ⟨Nat.ne_of_gt hc, rfl⟩⟩

private theorem count_reverse_range_flatMap (L : ℕ) (c : ℕ → ℕ) {j : ℕ} (hj : j < L) :
    ((List.range L).reverse.flatMap
      fun i ↦ List.replicate (c i) (4 * (i + 1))).count (4 * (j + 1)) = c j := by
  induction L with
  | zero => omega
  | succ L ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons, List.count_append]
    by_cases hjl : j = L
    · subst hjl
      have h0 : ((List.range j).reverse.flatMap
          fun i ↦ List.replicate (c i) (4 * (i + 1))).count (4 * (j + 1)) = 0 := by
        rw [List.count_eq_zero, mem_reverse_range_flatMap_iff]
        rintro ⟨k, hk, -, heq⟩; omega
      simp [h0]
    · have hc0 : (List.replicate (c L) (4 * (L + 1))).count (4 * (j + 1)) = 0 := by
        rw [List.count_eq_zero, List.mem_replicate]; rintro ⟨-, heq⟩; omega
      rw [hc0, Nat.zero_add, ih (by omega)]

private theorem countP_reverse_range_flatMap (L : ℕ) (c : ℕ → ℕ) (j : ℕ) :
    ((List.range L).reverse.flatMap
        fun i ↦ List.replicate (c i) (4 * (i + 1))).countP (fun w ↦ decide (j < w / 4)) =
      (((List.range L).drop j).map c).sum := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons, List.countP_append, ih]
    by_cases hj : j ≤ L
    · rw [List.drop_append_of_le_length (by simpa using hj), List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
      have hrep : (List.replicate (c L) (4 * (L + 1))).countP (fun w ↦ decide (j < w / 4)) =
          c L := by
        rw [List.countP_replicate]; simp only [decide_eq_true_eq, ite_eq_left_iff]; omega
      rw [hrep, Nat.add_comm]
    · have hdrop1 : ((List.range L).drop j) = [] := List.drop_of_length_le (by simp; omega)
      have hdrop2 : ((List.range L ++ [L]).drop j) = [] :=
        List.drop_of_length_le (by simp; omega)
      have hrep : (List.replicate (c L) (4 * (L + 1))).countP (fun w ↦ decide (j < w / 4)) =
          0 := by
        rw [List.countP_replicate]; simp only [decide_eq_true_eq, ite_eq_right_iff]; omega
      rw [hdrop1, hdrop2, hrep]; simp

private theorem shiftAt_eq_countP_uninsertDelta (β : List ℕ) (i : ℕ) :
    shiftAt β i = (uninsertDelta β).countP (fun w ↦ decide (i < w / 4)) := by
  rw [shiftAt_def, uninsertDelta_def, countP_reverse_range_flatMap]

private theorem countP_lt_div4_succ_add_count (δ : List ℕ) (hδ : ∀ w ∈ δ, 0 < w ∧ 4 ∣ w)
    (i : ℕ) :
    δ.countP (fun w ↦ decide (i < w / 4)) =
      δ.count (4 * (i + 1)) + δ.countP (fun w ↦ decide (i + 1 < w / 4)) := by
  induction δ with
  | nil => simp
  | cons w ws ih =>
    have hw := hδ w List.mem_cons_self
    have ih' := ih fun y hy ↦ hδ y (List.mem_cons_of_mem w hy)
    rcases hw.2 with ⟨m, rfl⟩
    rw [List.countP_cons, List.count_cons, List.countP_cons, ih']
    by_cases hm : m = i + 1
    · subst hm; simp; omega
    · by_cases hmgt : i + 1 < m
      · have h1 : (4 * m == 4 * (i + 1)) = false := beq_false_of_ne (by omega)
        have h2 : decide (i < 4 * m / 4) = true := by simp; omega
        have h3 : decide (i + 1 < 4 * m / 4) = true := by simp; omega
        rw [h1, h2, h3]; simp; omega
      · have h1 : (4 * m == 4 * (i + 1)) = false := beq_false_of_ne (by omega)
        have h2 : decide (i < 4 * m / 4) = false := by simp; omega
        have h3 : decide (i + 1 < 4 * m / 4) = false := by simp; omega
        rw [h1, h2, h3]; simp

private theorem countP_lt_div4_eq_zero_of_le (δ : List ℕ) (L : ℕ)
    (hδ : ∀ w ∈ δ, w ≤ 4 * L) : δ.countP (fun w ↦ decide (L < w / 4)) = 0 := by
  rw [List.countP_eq_zero]
  intro w hw; have hle := hδ w hw; simp; omega

/-! ### Un-insertion Specifications -/

private theorem uninsert_pointwise_of_isA2 {β : List ℕ} (hβ : IsA2List β) :
    ∀ i (hi : i < β.length),
      4 * shiftAt β i < β[i] ∧
        (β[i] - 4 * shiftAt β i) % 4 = β[i] % 4 ∧
        (i + 1 = β.length → β[i] - 4 * shiftAt β i < 4) ∧
        (∀ (hi1 : i + 1 < β.length),
          β[i + 1] - 4 * shiftAt β (i + 1) ≤ β[i] - 4 * shiftAt β i ∧
          a1Gap (β[i] - 4 * shiftAt β i) (β[i + 1] - 4 * shiftAt β (i + 1)) ∧
          (Odd (β[i] - 4 * shiftAt β i) →
            β[i + 1] - 4 * shiftAt β (i + 1) < β[i] - 4 * shiftAt β i)) := by
  rcases (isA2List_iff β).mp hβ with ⟨hsort, hpos, hnd4, hodd⟩
  intro i
  induction hk : β.length - 1 - i generalizing i with
  | zero =>
    intro hi
    have hlast : i + 1 = β.length := by omega
    have hsh : shiftAt β i = β[i] / 4 := by
      rw [shiftAt_succ β hi, shiftAt_ge β (by omega), Nat.add_zero, tailMult_def,
        getElem!_eq hi]
      simp only [show ¬ i + 1 < β.length by omega, ↓reduceIte, hi]
    have hpi := hpos β[i] (List.getElem_mem hi)
    have hndi := hnd4 β[i] (List.getElem_mem hi)
    refine ⟨by omega, by omega, fun _ ↦ by omega, fun hi1 ↦ absurd hi1 (by omega)⟩
  | succ k ih =>
    intro hi
    have hi1 : i + 1 < β.length := by omega
    have ih' := ih (i + 1) (by omega) hi1
    have hsh : shiftAt β i = tailMult β i + shiftAt β (i + 1) := shiftAt_succ β hi
    have hge := sortedGE_antitone hsort (by omega : i ≤ i + 1) hi1
    have hpi := hpos β[i] (List.getElem_mem hi)
    have hndi := hnd4 β[i] (List.getElem_mem hi)
    have hndi1 := hnd4 β[i + 1] (List.getElem_mem hi1)
    have hlt_next := ih'.1
    have hlt_curr : 4 * shiftAt β i < β[i] := by
      rw [hsh, tailMult_def, getElem!_eq hi, getElem!_eq hi1]
      simp only [hi1, ↓reduceIte]
      split_ifs <;> omega
    have hmod_curr : (β[i] - 4 * shiftAt β i) % 4 = β[i] % 4 := by omega
    refine ⟨hlt_curr, hmod_curr, fun hlast ↦ absurd hi1 (by omega), fun _ ↦ ?_⟩
    by_cases he : Even β[i] ∨ Even β[i + 1]
    · have htm : tailMult β i = (β[i] - β[i + 1]) / 4 := by
        rw [tailMult_def, getElem!_eq hi, getElem!_eq hi1]
        simp only [hi1, ↓reduceIte, he]
      have hdiff_le : (β[i] - 4 * shiftAt β i) - (β[i + 1] - 4 * shiftAt β (i + 1)) ≤ 3 := by
        rw [hsh, htm]; omega
      have hle : β[i + 1] - 4 * shiftAt β (i + 1) ≤ β[i] - 4 * shiftAt β i := by
        rw [hsh, htm]; omega
      have hgap : a1Gap (β[i] - 4 * shiftAt β i) (β[i + 1] - 4 * shiftAt β (i + 1)) := by
        rw [a1Gap_def]; exact ⟨by omega, fun _ ↦ by omega⟩
      refine ⟨hle, hgap, fun hodd_u ↦ ?_⟩
      by_contra hnot
      have heq_u : β[i] - 4 * shiftAt β i = β[i + 1] - 4 * shiftAt β (i + 1) := by omega
      have hmod_eq : β[i] % 4 = β[i + 1] % 4 := by omega
      rcases hodd_u with ⟨m₀, hm₀⟩
      have hodd_i : β[i] % 2 = 1 := by omega
      rcases he with ⟨m, hm⟩ | ⟨m, hm⟩ <;> omega
    · have hlt_β : β[i + 1] < β[i] := by
        by_contra hnot
        have heq_β : β[i] = β[i + 1] := by omega
        have hodd_i : Odd β[i] := Nat.odd_iff.mpr (by
          by_contra hne; exact he (Or.inl (Nat.even_iff.mpr (by omega))))
        have hcnt := hodd β[i] (List.getElem_mem hi) hodd_i
        have hc2 := count_ge_two_of_adj_eq hi1 heq_β
        omega
      have htm : tailMult β i = (β[i] - β[i + 1] - 1) / 4 := by
        rw [tailMult_def, getElem!_eq hi, getElem!_eq hi1]
        simp only [hi1, ↓reduceIte, he]
      have hdiff_range :
          1 ≤ (β[i] - 4 * shiftAt β i) - (β[i + 1] - 4 * shiftAt β (i + 1)) ∧
            (β[i] - 4 * shiftAt β i) - (β[i + 1] - 4 * shiftAt β (i + 1)) ≤ 4 := by
        rw [hsh, htm]; omega
      have he_not : ¬ (Even (β[i] - 4 * shiftAt β i) ∨
          Even (β[i + 1] - 4 * shiftAt β (i + 1))) := by
        rintro (⟨m, hm⟩ | ⟨m, hm⟩)
        · exact he (Or.inl ⟨m + 2 * shiftAt β i, by omega⟩)
        · exact he (Or.inr ⟨m + 2 * shiftAt β (i + 1), by omega⟩)
      have hgap : a1Gap (β[i] - 4 * shiftAt β i) (β[i + 1] - 4 * shiftAt β (i + 1)) := by
        rw [a1Gap_def]; exact ⟨hdiff_range.2, fun hn ↦ absurd hn he_not⟩
      exact ⟨by omega, hgap, fun _ ↦ by omega⟩

/-- Full specification of `uninsert β` for `IsA2List β`: recovers valid `(αstar, δ)` with
`insertDelta αstar δ = β`. -/
theorem uninsert_spec {β αstar δ : List ℕ} (hβ : IsA2List β)
    (hun : uninsert β = (αstar, δ)) :
    IsA1List αstar ∧ (∀ x ∈ αstar, ¬ 4 ∣ x) ∧ δ.SortedGE ∧
      (∀ w ∈ δ, 0 < w ∧ 4 ∣ w ∧ w ≤ 4 * αstar.length) ∧
      insertDelta αstar δ = β ∧ (β ≠ [] → αstar ≠ [] ∧ ¬ 4 ∣ αstar[0]!) := by
  rw [uninsert_def] at hun
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hun
  have hpt := uninsert_pointwise_of_isA2 hβ
  have hlen : (uninsertBase β).length = β.length := by simp [uninsertBase_def]
  have hget : ∀ i (hi : i < β.length),
      (uninsertBase β)[i]'(hlen ▸ hi) = β[i] - 4 * shiftAt β i := fun i hi ↦ by
    simp only [uninsertBase_def, List.getElem_map, List.getElem_range, getElem!_eq hi]
  have hsort : (uninsertBase β).SortedGE := sortedGE_of_succ_le fun i hi ↦ by
    have hi' : i + 1 < β.length := by omega
    rw [hget i (by omega), hget (i + 1) hi']
    exact (hpt i (by omega)).2.2.2 hi' |>.1
  have hpos' : ∀ x ∈ uninsertBase β, 0 < x := fun x hx ↦ by
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    have hi' : i < β.length := by omega
    rw [hget i hi']
    have := (hpt i hi').1; omega
  have hnd4' : ∀ x ∈ uninsertBase β, ¬ 4 ∣ x := fun x hx h4x ↦ by
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    have hi' : i < β.length := by omega
    rw [hget i hi'] at h4x
    have hmod := (hpt i hi').2.1
    have hndi := ((isA2List_iff β).mp hβ).2.2.1 β[i] (List.getElem_mem hi')
    omega
  have hodd' : ∀ x ∈ uninsertBase β, Odd x → (uninsertBase β).count x ≤ 1 := fun x _ hox ↦ by
    by_contra hgt
    rcases exists_adj_eq_of_one_lt_count hsort (x := x) (Nat.lt_of_not_le hgt) with
      ⟨i, hi, hi1, hi2⟩
    have hi' : i + 1 < β.length := by omega
    rw [hget i (by omega)] at hi1; rw [hget (i + 1) hi'] at hi2
    have hstrict := (hpt i (by omega)).2.2.2 hi' |>.2.2 (hi1 ▸ hox)
    omega
  have hgap' : ∀ i (hi : i + 1 < (uninsertBase β).length),
      a1Gap (uninsertBase β)[i] (uninsertBase β)[i + 1] := fun i hi ↦ by
    have hi' : i + 1 < β.length := by omega
    rw [hget i (by omega), hget (i + 1) hi']
    exact (hpt i (by omega)).2.2.2 hi' |>.2.1
  have hlast' : ∀ hne : uninsertBase β ≠ [], (uninsertBase β).getLast hne < 4 := fun hne ↦ by
    have hpos_len : 0 < β.length := by
      rw [← hlen]; exact List.length_pos_of_ne_nil hne
    rw [List.getLast_eq_getElem hne]
    have hlast_eq : (uninsertBase β)[(uninsertBase β).length - 1]'(by omega) =
        (uninsertBase β)[β.length - 1]'(by omega) := by congr 1; omega
    rw [hlast_eq, hget (β.length - 1) (by omega)]
    exact (hpt (β.length - 1) (by omega)).2.2.1 (by omega)
  have ha1 : IsA1List (uninsertBase β) :=
    (isA1List_iff _).mpr ⟨hsort, hpos', hodd', hgap', hlast'⟩
  have hδsort : (uninsertDelta β).SortedGE := by
    rw [uninsertDelta_def]; exact sortedGE_reverse_range_flatMap β.length (tailMult β)
  have hδprop : ∀ w ∈ uninsertDelta β, 0 < w ∧ 4 ∣ w ∧ w ≤ 4 * (uninsertBase β).length := by
    intro w hw; rw [uninsertDelta_def, mem_reverse_range_flatMap_iff] at hw
    rcases hw with ⟨j, hj, _, rfl⟩
    exact ⟨by omega, dvd_mul_right 4 (j + 1), by omega⟩
  have hins := insertDelta_spec ha1 hnd4' hδprop
  have hins_eq : insertDelta (uninsertBase β) (uninsertDelta β) = β := by
    refine List.ext_getElem (by omega) fun i hi _ ↦ ?_
    rw [← getElem!_eq hi, hins.2.2.2.1 i (by omega), hget i (by omega),
      ← shiftAt_eq_countP_uninsertDelta β i]
    have := (hpt i (by omega)).1; omega
  refine ⟨ha1, hnd4', hδsort, hδprop, hins_eq, fun hne ↦ ?_⟩
  have hne' : uninsertBase β ≠ [] := by
    intro hn; apply hne; rw [← List.length_eq_zero_iff] at hn ⊢; omega
  have h0 : 0 < (uninsertBase β).length := List.length_pos_of_ne_nil hne'
  exact ⟨hne', by rw [getElem!_eq h0]; exact hnd4' _ (List.getElem_mem h0)⟩

/-- Left inverse: `uninsert (insertDelta αstar δ) = (αstar, δ)` on valid `(αstar, δ)`. -/
theorem uninsert_insertDelta {αstar δ : List ℕ} (hα : IsA1List αstar)
    (hnd : ∀ x ∈ αstar, ¬ 4 ∣ x) (hδsort : δ.SortedGE)
    (hδ : ∀ w ∈ δ, 0 < w ∧ 4 ∣ w ∧ w ≤ 4 * αstar.length) :
    uninsert (insertDelta αstar δ) = (αstar, δ) := by
  set β := insertDelta αstar δ
  have hins := insertDelta_spec hα hnd hδ
  have hβlen : β.length = αstar.length := hins.1
  have hδ4 : ∀ w ∈ δ, 0 < w ∧ 4 ∣ w := fun w hw ↦ ⟨(hδ w hw).1, (hδ w hw).2.1⟩
  have htm : ∀ i, ∀ (_hi : i < β.length), tailMult β i = δ.count (4 * (i + 1)) := fun i hi ↦ by
    have hi' : i < αstar.length := by omega
    have hget_i := hins.2.2.2.1 i hi'
    rw [tailMult_def]
    by_cases hi1 : i + 1 < β.length
    · have hi1' : i + 1 < αstar.length := by omega
      have hget_i1 := hins.2.2.2.1 (i + 1) hi1'
      have hcnt_split := countP_lt_div4_succ_add_count δ hδ4 i
      have hge := isA1_antitone hα (by omega : i ≤ i + 1) hi1'
      have heven_iff : Even β[i]! ∨ Even β[i + 1]! ↔ Even αstar[i] ∨ Even αstar[i + 1] := by
        rw [hget_i, hget_i1]; constructor <;> rintro (h | h) <;> rcases h with ⟨m, hm⟩
        · exact Or.inl ⟨m - 2 * δ.countP (fun w ↦ decide (i < w / 4)), by omega⟩
        · exact Or.inr ⟨m - 2 * δ.countP (fun w ↦ decide (i + 1 < w / 4)), by omega⟩
        · exact Or.inl ⟨m + 2 * δ.countP (fun w ↦ decide (i < w / 4)), by omega⟩
        · exact Or.inr ⟨m + 2 * δ.countP (fun w ↦ decide (i + 1 < w / 4)), by omega⟩
      simp only [hi1, ↓reduceIte]
      by_cases he : Even β[i]! ∨ Even β[i + 1]!
      · simp only [he, ↓reduceIte]
        have hdiff := isA1_adj_lt_of_even hα hi1' (heven_iff.mp he)
        rw [hget_i, hget_i1, hcnt_split]; omega
      · simp only [he, ↓reduceIte]
        have hne_even := fun h ↦ he (heven_iff.mpr h)
        have hodd_i : Odd αstar[i] := Nat.odd_iff.mpr (by
          by_contra hne; exact hne_even (Or.inl (Nat.even_iff.mpr (by omega))))
        have hne_α : αstar[i] ≠ αstar[i + 1] := fun heq ↦ by
          have hcnt := ((isA1List_iff αstar).mp hα).2.2.1 αstar[i] (List.getElem_mem hi') hodd_i
          have hc2 := count_ge_two_of_adj_eq hi1' heq
          omega
        have hdiff := isA1_adj_le hα hi1'
        rw [hget_i, hget_i1, hcnt_split]; omega
    · simp only [hi1, ↓reduceIte, hi]
      have hlast_eq : i = αstar.length - 1 := by omega
      have hzero := countP_lt_div4_eq_zero_of_le δ (i + 1) fun w hw ↦ by
        have hle := (hδ w hw).2.2; omega
      have hcnt_eq := countP_lt_div4_succ_add_count δ hδ4 i
      rw [hzero, Nat.add_zero] at hcnt_eq
      have hlast_lt : αstar[i] < 4 := by
        have hne : αstar ≠ [] := List.ne_nil_of_length_pos (by omega)
        have : αstar[i] = αstar[αstar.length - 1]'(by omega) := by simp [hlast_eq]
        rw [this]; exact isA1_last_lt hα hne
      have hpos_i : 0 < αstar[i] :=
        ((isA1List_iff αstar).mp hα).2.1 αstar[i] (List.getElem_mem hi')
      rw [hget_i, hcnt_eq]; omega
  have hsh : ∀ i, ∀ (_hi : i < αstar.length),
      shiftAt β i = δ.countP (fun w ↦ decide (i < w / 4)) := fun i hi ↦ by
    rw [shiftAt_def, hβlen]
    have hmap : ((List.range αstar.length).drop i).map (tailMult β) =
        ((List.range αstar.length).drop i).map (fun j ↦ δ.count (4 * (j + 1))) := by
      refine List.map_congr_left fun j hj ↦ ?_
      have hjr : j ∈ List.range αstar.length := List.mem_of_mem_drop hj
      exact htm j (by rw [hβlen]; exact List.mem_range.mp hjr)
    rw [hmap, ← countP_reverse_range_flatMap αstar.length (fun j ↦ δ.count (4 * (j + 1))) i]
    have hperm : ((List.range αstar.length).reverse.flatMap
        fun j ↦ List.replicate (δ.count (4 * (j + 1))) (4 * (j + 1))).Perm δ := by
      rw [List.perm_iff_count]; intro w
      by_cases hw : ∃ j < αstar.length, w = 4 * (j + 1)
      · rcases hw with ⟨j, hj, rfl⟩
        exact count_reverse_range_flatMap αstar.length (fun k ↦ δ.count (4 * (k + 1))) hj
      · have h0L : ((List.range αstar.length).reverse.flatMap
            fun j ↦ List.replicate (δ.count (4 * (j + 1))) (4 * (j + 1))).count w = 0 := by
          rw [List.count_eq_zero, mem_reverse_range_flatMap_iff]
          rintro ⟨j, hj, -, rfl⟩; exact hw ⟨j, hj, rfl⟩
        have h0R : δ.count w = 0 := by
          rw [List.count_eq_zero]; intro hwm; apply hw
          rcases hδ w hwm with ⟨hwpos, ⟨m, rfl⟩, hwub⟩
          exact ⟨m - 1, by omega, by omega⟩
        rw [h0L, h0R]
    exact hperm.countP_eq _
  have hbase : uninsertBase β = αstar := by
    refine List.ext_getElem (by simp [uninsertBase_def, hβlen]) fun i hi1 hi2 ↦ ?_
    simp only [uninsertBase_def, List.getElem_map, List.getElem_range]
    rw [hins.2.2.2.1 i hi2, hsh i hi2]; omega
  have hdelta : uninsertDelta β = δ := by
    refine list_perm_eq_of_sortedGE ?_ hδsort ?_
    · rw [uninsertDelta_def]; exact sortedGE_reverse_range_flatMap β.length (tailMult β)
    · rw [List.perm_iff_count]; intro w
      rw [uninsertDelta_def]
      by_cases hw : ∃ j < β.length, w = 4 * (j + 1)
      · rcases hw with ⟨j, hj, rfl⟩
        rw [count_reverse_range_flatMap β.length (tailMult β) hj, htm j hj]
      · have h0L : ((List.range β.length).reverse.flatMap
            fun i ↦ List.replicate (tailMult β i) (4 * (i + 1))).count w = 0 := by
          rw [List.count_eq_zero, mem_reverse_range_flatMap_iff]
          rintro ⟨j, hj, -, rfl⟩; exact hw ⟨j, hj, rfl⟩
        have h0R : δ.count w = 0 := by
          rw [List.count_eq_zero]; intro hwm; apply hw
          rcases hδ w hwm with ⟨hwpos, ⟨m, rfl⟩, hwub⟩
          exact ⟨m - 1, by omega, by omega⟩
        rw [h0L, h0R]
  rw [uninsert_def, hbase, hdelta]

/-! ### Greedy Splitting of Extracted Multiples of `4` -/

/-- Condition satisfied by the reversed iterative-extraction list `δ₂.reverse` starting from
head threshold `h`. -/
def SplitIterCond : ℕ → List ℕ → Prop
  | _, [] => True
  | h, w :: ws => h + 5 ≤ w ∧ SplitIterCond (h + 4) ws

/-- Unfolding equation for `SplitIterCond` on the empty list. -/
@[simp]
theorem splitIterCond_nil (h : ℕ) : SplitIterCond h [] ↔ True := by rfl

/-- Unfolding equation for `SplitIterCond` on `w :: ws`. -/
@[simp]
theorem splitIterCond_cons (h w : ℕ) (ws : List ℕ) :
    SplitIterCond h (w :: ws) ↔ h + 5 ≤ w ∧ SplitIterCond (h + 4) ws := by rfl

/-- `SplitIterCond` respects appending one element `w` at the end. -/
theorem splitIterCond_append_singleton {h w : ℕ} {us : List ℕ} :
    SplitIterCond h (us ++ [w]) ↔ SplitIterCond h us ∧ h + 4 * us.length + 5 ≤ w := by
  induction us generalizing h with
  | nil => simp
  | cons u us ih =>
    simp only [List.cons_append, splitIterCond_cons, List.length_cons, ih]
    constructor <;> rintro ⟨h1, h2⟩ <;>
      [exact ⟨⟨h1, h2.1⟩, by omega⟩; exact ⟨h1.1, ⟨h1.2, by omega⟩⟩]

/-- Auxiliary greedy splitter taking `δ` in weakly decreasing order and accumulating
`(δ₂.reverse, δ₁)`. -/
def splitExtractDeltaAux (h : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | w :: ws =>
    if h + 5 ≤ w then
      let res := splitExtractDeltaAux (h + 4) ws
      (w :: res.1, res.2)
    else
      ([], w :: ws)

/-- Split `δ` into `(δ₂, δ₁)` matching the outputs of `iterExtract` (`SortedLE`) and
`preExtract` (`SortedGE`). -/
def splitExtractDelta (αstar δ : List ℕ) : List ℕ × List ℕ :=
  let res := splitExtractDeltaAux αstar[0]! δ
  (res.1.reverse, res.2)

/-- Unfolding equation for `splitExtractDelta`. -/
theorem splitExtractDelta_def (αstar δ : List ℕ) :
    splitExtractDelta αstar δ =
      let res := splitExtractDeltaAux αstar[0]! δ
      (res.1.reverse, res.2) := by rfl

private theorem splitExtractDeltaAux_spec (h : ℕ) (hnd : ¬ 4 ∣ h) {δ : List ℕ}
    (hsort : δ.SortedGE) (h4 : ∀ w ∈ δ, 4 ∣ w) :
    let res := splitExtractDeltaAux h δ
    res.1 ++ res.2 = δ ∧ SplitIterCond h res.1 ∧
      (∀ d ∈ res.2, d ≤ h + 4 * res.1.length + 3) := by
  induction δ generalizing h with
  | nil => simp [splitExtractDeltaAux]
  | cons w ws ih =>
    rw [splitExtractDeltaAux]
    by_cases hw : h + 5 ≤ w
    · simp only [hw, ↓reduceIte]
      have hnd' : ¬ 4 ∣ h + 4 := fun hdiv ↦
        hnd (by rcases hdiv with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩)
      have ih' := ih (h + 4) hnd' hsort.pairwise.tail.sortedGE
        fun y hy ↦ h4 y (List.mem_cons_of_mem w hy)
      dsimp only at ih' ⊢
      refine ⟨by rw [List.cons_append, ih'.1], ⟨hw, ih'.2.1⟩, fun d hd ↦ ?_⟩
      have := ih'.2.2 d hd; simp only [List.length_cons]; omega
    · simp only [hw, ↓reduceIte]
      have hw4 : 4 ∣ w := h4 w List.mem_cons_self
      have hwle : w ≤ h + 3 := by
        rcases hw4 with ⟨k, rfl⟩
        have : 4 * k ≤ h + 4 := by omega
        by_cases heq : 4 * k = h + 4
        · exact absurd ⟨k - 1, by omega⟩ hnd
        · omega
      refine ⟨rfl, trivial, fun d hd ↦ ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd'
      · simp; omega
      · have hdw := List.rel_of_pairwise_cons hsort.pairwise hd'
        simp; omega

/-- Full specification of `splitExtractDelta` on valid `(αstar, δ)`. -/
theorem splitExtractDelta_spec {αstar δ δ₂ δ₁ : List ℕ} (hnd : ∀ x ∈ αstar, ¬ 4 ∣ x)
    (hsort : δ.SortedGE) (hδ : ∀ w ∈ δ, 0 < w ∧ 4 ∣ w ∧ w ≤ 4 * αstar.length)
    (hsp : splitExtractDelta αstar δ = (δ₂, δ₁)) :
    δ₂.SortedLE ∧ δ₁.SortedGE ∧ δ₂.reverse ++ δ₁ = δ ∧
      SplitIterCond αstar[0]! δ₂.reverse ∧
      (∀ w ∈ δ₂, 0 < w ∧ 4 ∣ w ∧ w ≤ 4 * αstar.length) ∧
      (∀ d ∈ δ₁, 0 < d ∧ 4 ∣ d ∧ d ≤ αstar[0]! + 4 * δ₂.length + 3) := by
  rw [splitExtractDelta_def] at hsp
  cases haux : splitExtractDeltaAux αstar[0]! δ with
  | mk u₁ u₂ =>
    rw [haux] at hsp; dsimp only at hsp
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hsp
    by_cases hnil : αstar = []
    · subst hnil
      have hδnil : δ = [] := by
        cases δ with
        | nil => rfl
        | cons w _ => have hw := hδ w List.mem_cons_self; simp at hw; omega
      subst hδnil
      simp only [splitExtractDeltaAux] at haux
      obtain ⟨rfl, rfl⟩ := haux
      simp [List.sortedLE_iff_pairwise, List.sortedGE_iff_pairwise]
    · have h0 : 0 < αstar.length := List.length_pos_of_ne_nil hnil
      have hnd0 : ¬ 4 ∣ αstar[0]! := by
        rw [getElem!_eq h0]; exact hnd αstar[0] (List.getElem_mem h0)
      have hspec := splitExtractDeltaAux_spec αstar[0]! hnd0 hsort fun w hw ↦ (hδ w hw).2.1
      rw [haux] at hspec; dsimp only at hspec
      have hu1_sort : u₁.SortedGE := by
        have hpw := hsort.pairwise
        rw [← hspec.1, List.pairwise_append] at hpw
        exact hpw.1.sortedGE
      have hu2_sort : u₂.SortedGE := by
        have hpw := hsort.pairwise
        rw [← hspec.1, List.pairwise_append] at hpw
        exact hpw.2.1.sortedGE
      have hu1_rev_sort : u₁.reverse.SortedLE := by
        rw [List.sortedLE_iff_pairwise]
        exact hu1_sort.pairwise.reverse.imp fun h ↦ h
      refine ⟨hu1_rev_sort, hu2_sort, by simpa using hspec.1, by simpa using hspec.2.1,
        fun w hw ↦ hδ w ?_, fun d hd ↦ ?_⟩
      · rw [← hspec.1]; exact List.mem_append_left _ (List.mem_reverse.mp hw)
      · have hmem : d ∈ δ := by rw [← hspec.1]; exact List.mem_append_right _ hd
        have hd0 := hδ d hmem
        have hdb := hspec.2.2 d hd
        simp only [List.length_reverse]
        exact ⟨hd0.1, hd0.2.1, hdb⟩

private theorem splitExtractDeltaAux_append {h : ℕ} {us ds : List ℕ}
    (hcond : SplitIterCond h us) (hds : ∀ d ∈ ds, d ≤ h + 4 * us.length + 3) :
    splitExtractDeltaAux h (us ++ ds) = (us, ds) := by
  induction us generalizing h with
  | nil =>
    cases ds with
    | nil => rfl
    | cons d ds' =>
      have hd := hds d List.mem_cons_self
      rw [List.nil_append, splitExtractDeltaAux]; simp only [show ¬ h + 5 ≤ d by simp at hd; omega,
        ↓reduceIte]
  | cons u us ih =>
    rcases hcond with ⟨hu, hcond'⟩
    rw [List.cons_append, splitExtractDeltaAux]
    simp only [hu, ↓reduceIte,
      ih hcond' fun d hd ↦ by have := hds d hd; simp only [List.length_cons] at this; omega]

/-- Head-shift and `SplitIterCond` invariants of `iterExtract α₁ = (αstar, δ₂)`. -/
theorem iterExtract_head_and_cond {α₁ αstar δ₂ : List ℕ} (hl : IsA1List α₁)
    (hnr : preExtractStep α₁ = none) (hiter : iterExtract α₁ = (αstar, δ₂)) :
    α₁[0]! = αstar[0]! + 4 * δ₂.length ∧ SplitIterCond αstar[0]! δ₂.reverse := by
  induction hlen : α₁.length using Nat.strong_induction_on generalizing α₁ αstar δ₂ with
  | ind n ih =>
    cases hstep : iterExtractStep α₁ with
    | none =>
      rw [iterExtract_none hstep] at hiter; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hiter
      simp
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
      refine ⟨by simp only [List.length_cons]; omega, ?_⟩
      rw [List.reverse_cons, splitIterCond_append_singleton, List.length_reverse]
      refine ⟨ih'.2, by omega⟩

/-- Left inverse of `splitExtractDelta` on `extractPhi`: recovers `(δ₂, δ₁)` from
`δ₂.reverse ++ δ₁`. -/
theorem splitExtractDelta_extractPhi {l α₁ δ₁ αstar δ₂ : List ℕ} (hl : IsA1List l)
    (hpre : preExtract l = (α₁, δ₁)) (hiter : iterExtract α₁ = (αstar, δ₂)) :
    splitExtractDelta αstar (δ₂.reverse ++ δ₁) = (δ₂, δ₁) := by
  have hp := preExtract_spec hl hpre
  have hc := iterExtract_head_and_cond hp.1 hp.2.1 hiter
  have haux := splitExtractDeltaAux_append hc.2 fun d hd ↦ by
    have hd' := (hp.2.2.2.1 d hd).2.2
    rw [List.length_reverse]; omega
  rw [splitExtractDelta_def, haux]; simp

end Papers.arxiv_2608_05142
