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

public import Papers.arxiv_2608_05142.InsertionPreExtract

/-!
# Chen–Gao–Ji–Li Iterative Extraction Phase (ii) and Combined Extraction

This module formalizes iterative extraction phase (ii) (`iterExtractStep`, `iterExtract`) and the
combined extraction stage (`extractPhi`) of the `N = 2` Chen–Gao–Ji–Li map, proving that
`mergeSort` is a no-op during `iterExtractStep`, that `iterExtract` preserves `IsA1List` and
non-removability while producing positive multiples of `4` bounded by `4 * αstar.length`, and that
the sorted list of recorded parts equals `δ₂.reverse ++ δ₁`.

## Main declarations

- `Papers.arxiv_2608_05142.iterExtractStep`, `Papers.arxiv_2608_05142.iterExtract`,
  `Papers.arxiv_2608_05142.extractPhi`: iterative extraction phase (ii) and combined stage.
- `Papers.arxiv_2608_05142.iterExtractStep_eq_noSort`,
  `Papers.arxiv_2608_05142.iterExtractStep_spec`,
  `Papers.arxiv_2608_05142.iterExtract_spec`: step and full specifications of phase (ii).
- `Papers.arxiv_2608_05142.extractPhi_spec`, `Papers.arxiv_2608_05142.extractPhi_snd_eq`:
  combined extraction invariants and exact structure of the recorded multiples of `4`.

## Source correspondence

Source file: `main-5.tex` (`arXiv:2608.05142`, Section 2.3
`\label{sec:map2}`):

- Definition `\label{def:Phi}` (phase (ii) & extraction): `iterExtractStep`, `iterExtract`,
  `extractPhi`.
- Remark `\label{rem:wd}`(b)–(c): `iterExtractStep_eq_noSort`, `iterExtractStep_spec`,
  `iterExtract_spec`, `extractPhi_spec`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2608_05142

/-! ### Iterative Extraction Phase (ii) and `extractPhi` Definitions (`def:Phi`) -/

/-- Single step of iterative extraction phase (ii). -/
def iterExtractStep (l : List ℕ) : Option (List ℕ × ℕ) :=
  (l.findIdx? (fun x ↦ decide (4 ∣ x))).map fun idx ↦
    (((l.take idx).map (· - 4) ++ l.drop (idx + 1)).mergeSort (· ≥ ·), 4 * idx + l[idx]!)

/-- Unfolding equation for `iterExtractStep`. -/
theorem iterExtractStep_def (l : List ℕ) :
    iterExtractStep l =
      (l.findIdx? (fun x ↦ decide (4 ∣ x))).map fun idx ↦
        (((l.take idx).map (· - 4) ++ l.drop (idx + 1)).mergeSort (· ≥ ·),
          4 * idx + l[idx]!) := by rfl

/-- Characterization of `iterExtractStep l = some (l', w)`. -/
theorem iterExtractStep_eq_some {l l' : List ℕ} {w : ℕ} :
    iterExtractStep l = some (l', w) ↔
      ∃ idx < l.length, 4 ∣ l[idx]! ∧ (∀ j < idx, ¬ 4 ∣ l[j]!) ∧
        l' = ((l.take idx).map (· - 4) ++ l.drop (idx + 1)).mergeSort (· ≥ ·) ∧
        w = 4 * idx + l[idx]! := by
  rw [iterExtractStep_def, Option.map_eq_some_iff]
  constructor
  · rintro ⟨idx, hidx, hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    rw [List.findIdx?_eq_some_iff_getElem] at hidx
    rcases hidx with ⟨hlt, hdvd, hmin⟩
    simp only [decide_eq_true_eq] at hdvd hmin
    have heq : l[idx]! = l[idx] := by simp [hlt]
    refine ⟨idx, hlt, by simpa [heq] using hdvd, fun j hj ↦ ?_, rfl, rfl⟩
    have hjq : l[j]! = l[j] := by simp [hj.trans hlt]
    simpa [hjq] using hmin j hj
  · rintro ⟨idx, hlt, hdvd, hmin, rfl, rfl⟩
    refine ⟨idx, List.findIdx?_eq_some_iff_getElem.mpr ⟨hlt, ?_, fun j hj ↦ ?_⟩, rfl⟩
    · have heq : l[idx]! = l[idx] := by simp [hlt]
      simpa [heq] using hdvd
    · have hjq : l[j]! = l[j] := by simp [hj.trans hlt]
      simpa [hjq] using hmin j hj

/-- Characterization of `iterExtractStep l = none`. -/
theorem iterExtractStep_eq_none {l : List ℕ} :
    iterExtractStep l = none ↔ ∀ x ∈ l, ¬ 4 ∣ x := by
  rw [iterExtractStep_def, Option.map_eq_none_iff, List.findIdx?_eq_none_iff]
  simp only [decide_eq_false_iff_not]

/-- Iterative extraction phase (ii): iterate `iterExtractStep`, returning `(α*, δ₂)`. -/
def iterExtract (l : List ℕ) : List ℕ × List ℕ :=
  match h : iterExtractStep l with
  | none => (l, [])
  | some (l', w) =>
    have hlt : l'.length < l.length := by
      rcases iterExtractStep_eq_some.mp h with ⟨idx, hidx, -, -, rfl, -⟩
      rw [List.length_mergeSort, List.length_append, List.length_map,
        List.length_take, List.length_drop]
      omega
    let res := iterExtract l'
    (res.1, w :: res.2)
termination_by l.length

/-- Unfolding equation for `iterExtract` when `iterExtractStep l = none`. -/
theorem iterExtract_none {l : List ℕ} (h : iterExtractStep l = none) :
    iterExtract l = (l, []) := by
  rw [iterExtract.eq_1]; split <;> rename_i heq <;> rw [h] at heq; cases heq

/-- Unfolding equation for `iterExtract` when `iterExtractStep l = some (l', w)`. -/
theorem iterExtract_some {l l' : List ℕ} {w : ℕ} (h : iterExtractStep l = some (l', w)) :
    iterExtract l = (fun res ↦ (res.1, w :: res.2)) (iterExtract l') := by
  rw [iterExtract.eq_1]; split <;> rename_i heq <;> rw [h] at heq
  · cases heq
  · cases heq; rfl

/-- Full extraction stage of Map 2: run `preExtract` then `iterExtract` and sort `δ₁ ++ δ₂`. -/
def extractPhi (l : List ℕ) : List ℕ × List ℕ :=
  let (α₁, δ₁) := preExtract l
  let (αstar, δ₂) := iterExtract α₁
  (αstar, (δ₁ ++ δ₂).mergeSort (· ≥ ·))

/-- Unfolding equation for `extractPhi`. -/
theorem extractPhi_def (l : List ℕ) :
    extractPhi l =
      let (α₁, δ₁) := preExtract l
      let (αstar, δ₂) := iterExtract α₁
      (αstar, (δ₁ ++ δ₂).mergeSort (· ≥ ·)) := by rfl

/-! ### List-Level Helpers -/

private theorem getElem!_eq {l : List ℕ} {i : ℕ} (hi : i < l.length) : l[i]! = l[i] := by
  simp [hi]

private theorem even_of_dvd4 {x : ℕ} (h : 4 ∣ x) : Even x := by
  rcases h with ⟨k, hk⟩; exact ⟨2 * k, by omega⟩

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

private theorem countP_not_dvd4_eq (xs : List ℕ) :
    xs.countP (fun x ↦ !decide (4 ∣ x)) =
      xs.countP (fun x ↦ decide (x % 4 = 1)) + xs.countP (fun x ↦ decide (x % 4 = 2)) +
        xs.countP (fun x ↦ decide (x % 4 = 3)) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.countP_cons, ih]
    by_cases h4 : 4 ∣ y
    · have h1 : decide (y % 4 = 1) = false := by simp; omega
      have h2 : decide (y % 4 = 2) = false := by simp; omega
      have h3 : decide (y % 4 = 3) = false := by simp; omega
      simp [h4, h1, h2, h3]
    · rcases (by omega : y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with h | h | h <;>
        simp [h4, h] <;> omega

private theorem sum_map_sub4 {xs : List ℕ} (hge : ∀ x ∈ xs, 4 ≤ x) :
    (xs.map (· - 4)).sum + 4 * xs.length = xs.sum := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have hy := hge y List.mem_cons_self
    have ih' := ih fun z hz ↦ hge z (List.mem_cons_of_mem y hz)
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

private theorem countP_map_sub4 {xs : List ℕ} (hge : ∀ x ∈ xs, 4 ≤ x) (p : ℕ → Bool)
    (hp : ∀ x, 4 ≤ x → p (x - 4) = p x) : (xs.map (· - 4)).countP p = xs.countP p := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.countP_cons, hp y (hge y List.mem_cons_self),
      ih fun z hz ↦ hge z (List.mem_cons_of_mem y hz)]

private theorem list_perm_eq_of_sortedGE {l₁ l₂ : List ℕ} (h1 : l₁.SortedGE) (h2 : l₂.SortedGE)
    (hp : l₁.Perm l₂) : l₁ = l₂ :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ le_antisymm hba hab)
    h1.pairwise h2.pairwise hp

/-! ### Iterative Extraction Specifications (`rem:wd`(b)–(c)) -/

/-- In `iterExtractStep` on a non-removable `A1` list, `mergeSort` is a no-op. -/
theorem iterExtractStep_eq_noSort {l l' : List ℕ} {w : ℕ} (hl : IsA1List l)
    (hnr : preExtractStep l = none) (hstep : iterExtractStep l = some (l', w)) :
    ∃ idx, ∃ (hlt : idx < l.length) (_hpos : 0 < idx) (hidx1 : idx + 1 < l.length),
      4 ∣ l[idx] ∧ (∀ j, ∀ (_hj : j < idx), ¬ 4 ∣ l[j]'(by omega)) ∧ ¬ 4 ∣ l[idx + 1] ∧
      l' = (l.take idx).map (· - 4) ++ l.drop (idx + 1) ∧ w = 4 * idx + l[idx] := by
  rcases iterExtractStep_eq_some.mp hstep with ⟨idx, hlt, hdvd, hmin, rfl, rfl⟩
  have hnr_spec := noRemovable_spec hl hnr
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hdvd' : 4 ∣ l[idx] := by rwa [← getElem!_eq hlt]
  have hidx_pos : 0 < idx := by
    by_contra hz; have h0 : idx = 0 := by omega
    subst h0; exact hnr_spec.1 hne (by rwa [getElem!_eq hlt])
  have hidx1 : idx + 1 < l.length := by
    by_contra hge; exact hnr_spec.2.1 idx hlt (by omega) (by rwa [getElem!_eq hlt])
  have hmin' : ∀ j, ∀ (_hj : j < idx), ¬ 4 ∣ l[j]'(by omega) := fun j hj ↦ by
    simpa [getElem!_eq (hj.trans hlt)] using hmin j hj
  have hnext_nd : ¬ 4 ∣ l[idx + 1] := hnr_spec.2.2.2 idx hidx1 hdvd'
  have hnot_rem := preExtractStep_eq_none.mp hnr idx hlt
  have hnot_gap : ¬ a1Gap l[idx - 1] l[idx + 1] := by
    intro hgap
    have hrem : isRemovableAt l idx = true := by
      rw [isRemovableAt_eq_true]
      refine ⟨hlt, hdvd, Or.inr ⟨hidx_pos, hidx1, ?_⟩⟩
      rwa [getElem!_eq (by omega), getElem!_eq hidx1]
    rw [hrem] at hnot_rem; cases hnot_rem
  have hdiff4 : 4 ≤ l[idx - 1] - l[idx + 1] := by rw [a1Gap_def] at hnot_gap; omega
  have hsorted : ((l.take idx).map (· - 4) ++ l.drop (idx + 1)).SortedGE := by
    rw [List.sortedGE_iff_pairwise, List.pairwise_append]
    refine ⟨?_, ((isA1List_iff l).mp hl).1.pairwise.drop, fun a ha b hb ↦ ?_⟩
    · rw [List.pairwise_map]; exact ((isA1List_iff l).mp hl).1.pairwise.take.imp fun h ↦ by omega
    · rw [List.mem_map] at ha; rcases ha with ⟨x, hx, rfl⟩
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      rcases List.mem_iff_getElem.mp hb with ⟨k, hk, rfl⟩
      rw [List.length_take, Nat.min_eq_left hlt.le] at hi; rw [List.length_drop] at hk
      rw [List.getElem_take, List.getElem_drop]
      have hge1 := isA1_antitone hl (by omega : i ≤ idx - 1) (by omega)
      have hge2 := isA1_antitone hl (by omega : idx + 1 ≤ idx + 1 + k) (by omega)
      omega
  refine ⟨idx, hlt, hidx_pos, hidx1, hdvd', hmin', hnext_nd,
    List.mergeSort_eq_self (· ≥ ·) hsorted.pairwise,
    congrArg (4 * idx + ·) (getElem!_eq hlt)⟩

/-- Preserving `IsA1List`, non-removability, and weight bounds under `iterExtractStep`
(`rem:wd`(b)). -/
theorem iterExtractStep_spec {l l' : List ℕ} {w : ℕ} (hl : IsA1List l)
    (hnr : preExtractStep l = none) (hstep : iterExtractStep l = some (l', w)) :
    IsA1List l' ∧ preExtractStep l' = none ∧ l'.sum + w = l.sum ∧
      l'.countP (fun x ↦ !decide (4 ∣ x)) = l.countP (fun x ↦ !decide (4 ∣ x)) ∧
      (∀ a, a % 4 ≠ 0 →
        l'.countP (fun x ↦ decide (x % 4 = a)) = l.countP (fun x ↦ decide (x % 4 = a))) ∧
      0 < w ∧ 4 ∣ w ∧ l[0]! + 1 ≤ w ∧ l'[0]! + 4 = l[0]! ∧
      w ≤ 4 * l.countP (fun x ↦ !decide (4 ∣ x)) := by
  rcases iterExtractStep_eq_noSort hl hnr hstep with
    ⟨idx, hlt, hidx_pos, hidx1, hdvd, hmin, hnext_nd, rfl, rfl⟩
  set l' := (l.take idx).map (· - 4) ++ l.drop (idx + 1) with hl'_def
  have hnot_rem := preExtractStep_eq_none.mp hnr idx hlt
  have hnot_gap : ¬ a1Gap l[idx - 1] l[idx + 1] := by
    intro hgap
    have hrem : isRemovableAt l idx = true := by
      rw [isRemovableAt_eq_true]
      refine ⟨hlt, by rwa [getElem!_eq hlt], Or.inr ⟨hidx_pos, hidx1, ?_⟩⟩
      rwa [getElem!_eq (by omega), getElem!_eq hidx1]
    rw [hrem] at hnot_rem; cases hnot_rem
  have hdiff4 : 4 ≤ l[idx - 1] - l[idx + 1] := by rw [a1Gap_def] at hnot_gap; omega
  have hm4_pos : 0 < l[idx] := ((isA1List_iff l).mp hl).2.1 l[idx] (List.getElem_mem hlt)
  have hm4_ge4 : 4 ≤ l[idx] := by rcases hdvd with ⟨m, hm⟩; omega
  have hprev_gt : l[idx] < l[idx - 1] := by
    have hge := isA1_antitone hl (by omega : idx - 1 ≤ idx) hlt
    by_contra hnot
    exact hmin (idx - 1) (by omega) (by simpa [show l[idx - 1] = l[idx] by omega] using hdvd)
  have htake_len : (l.take idx).length = idx := List.length_take_of_le hlt.le
  have hlen' : l'.length = l.length - 1 := by
    rw [hl'_def, List.length_append, List.length_map, htake_len, List.length_drop]; omega
  have hget_lt : ∀ i, ∀ (_hi : i < idx), l'[i]'(by omega) = l[i] - 4 := fun i hi ↦ by
    have h1 : i < ((l.take idx).map (· - 4)).length := by rw [List.length_map, htake_len]; exact hi
    simp only [l', List.getElem_append_left h1, List.getElem_map, List.getElem_take]
  have hget_ge : ∀ i, ∀ (hi : i < l'.length) (_hge : idx ≤ i),
      l'[i]'hi = l[i + 1]'(by omega) := fun i hi hge ↦ by
    have h1 : ((l.take idx).map (· - 4)).length ≤ i := by rw [List.length_map, htake_len]; exact hge
    simp only [l', List.getElem_append_right h1, List.getElem_drop, List.length_map, htake_len]
    congr 1; omega
  have hsorted' : l'.SortedGE := by
    rcases iterExtractStep_eq_some.mp hstep with ⟨_, _, _, _, heq_ms, _⟩
    rw [heq_ms]
    exact List.sortedGE_mergeSort
  have hpos' : ∀ x ∈ l', 0 < x := by
    intro x hx; rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    by_cases hi_lt : i < idx
    · rw [hget_lt i hi_lt]; have := isA1_antitone hl (by omega : i ≤ idx - 1) (by omega); omega
    · rw [hget_ge i hi (by omega)]
      exact ((isA1List_iff l).mp hl).2.1 _ (List.getElem_mem (by omega))
  have hodd' : ∀ x ∈ l', Odd x → l'.count x ≤ 1 := by
    intro x _ hodd; by_contra hgt
    rcases exists_adj_eq_of_one_lt_count hsorted' (x := x) (Nat.lt_of_not_le hgt) with
      ⟨i, hi, hix, hjx⟩
    by_cases hi1 : i + 1 < idx
    · rw [hget_lt i (by omega)] at hix; rw [hget_lt (i + 1) hi1] at hjx
      have h1 := isA1_antitone hl (by omega : i ≤ idx - 1) (by omega)
      have h2 := isA1_antitone hl (by omega : i + 1 ≤ idx - 1) (by omega)
      have hcnt := ((isA1List_iff l).mp hl).2.2.1 l[i] (List.getElem_mem (by omega))
        (by rcases hodd with ⟨m, hm⟩; exact ⟨m + 2, by omega⟩)
      have hc2 := count_ge_two_of_adj_eq (by omega : i + 1 < l.length) (by omega)
      omega
    · by_cases hi_eq : i + 1 = idx
      · rw [hget_lt i (by omega)] at hix; rw [hget_ge (i + 1) hi (by omega)] at hjx
        have h1 : l[i] = l[idx - 1] := by congr 1; omega
        have h2 : l[i + 1 + 1] = l[idx + 1] := by congr 1; omega
        rw [h1] at hix; rw [h2] at hjx
        have hgap_fail : Even l[idx - 1] ∨ Even l[idx + 1] := by
          rw [a1Gap_def] at hnot_gap; by_contra he; exact hnot_gap ⟨by omega, fun h ↦ absurd h he⟩
        have hboth_even : Even l[idx + 1] := by
          rcases hgap_fail with ⟨m, hm⟩ | he <;> [exact ⟨m - 2, by omega⟩; exact he]
        exact absurd hodd (Nat.not_odd_iff_even.mpr (by simpa [hjx] using hboth_even))
      · rw [hget_ge i (by omega) (by omega)] at hix; rw [hget_ge (i + 1) hi (by omega)] at hjx
        have hcnt := ((isA1List_iff l).mp hl).2.2.1 x (hjx ▸ List.getElem_mem (by omega)) hodd
        have hc2 := count_ge_two_of_adj_eq (by omega : i + 1 + 1 < l.length) (by omega)
        rw [hix] at hc2; omega
  have hgap' : ∀ i, ∀ (_hi : i + 1 < l'.length), a1Gap l'[i] l'[i + 1] := by
    intro i hi
    by_cases hi1 : i + 1 < idx
    · rw [hget_lt i (by omega), hget_lt (i + 1) hi1, a1Gap_def]
      have h1 := isA1_antitone hl (by omega : i ≤ idx - 1) (by omega)
      have h2 := isA1_antitone hl (by omega : i + 1 ≤ idx - 1) (by omega)
      have hg := (a1Gap_def l[i] l[i + 1]).mp (((isA1List_iff l).mp hl).2.2.2.1 i (by omega))
      refine ⟨by omega, fun he ↦ ?_⟩
      have he' : Even l[i] ∨ Even l[i + 1] := by
        rcases he with ⟨m, hm⟩ | ⟨m, hm⟩ <;> [left; right] <;> exact ⟨m + 2, by omega⟩
      have := hg.2 he'; omega
    · by_cases hi_eq : i + 1 = idx
      · rw [hget_lt i (by omega), hget_ge (i + 1) hi (by omega), a1Gap_def]
        have hdvd_i : 4 ∣ l[idx - 1 + 1] := by simpa [show idx - 1 + 1 = idx by omega] using hdvd
        have hd1 := isA1_adj_lt_of_even hl (i := idx - 1) (by omega) (Or.inr (even_of_dvd4 hdvd_i))
        have hd2 := isA1_adj_lt_of_even hl (i := idx) hidx1 (Or.inl (even_of_dvd4 hdvd))
        have hidx_eq : l[idx - 1 + 1] = l[idx] := by congr 1; omega
        rw [hidx_eq] at hd1
        have hge1 := isA1_antitone hl (by omega : idx - 1 ≤ idx) hlt
        have hge2 := isA1_antitone hl (by omega : idx ≤ idx + 1) hidx1
        have h1 : l[i] = l[idx - 1] := by congr 1; omega
        have h2 : l[i + 1 + 1] = l[idx + 1] := by congr 1; omega
        rw [h1, h2]; omega
      · rw [hget_ge i (by omega) (by omega), hget_ge (i + 1) hi (by omega)]
        exact ((isA1List_iff l).mp hl).2.2.2.1 (i + 1) (by omega)
  have hlast' : ∀ hne : l' ≠ [], l'.getLast hne < 4 := fun hne ↦ by
    rw [List.getLast_eq_getElem hne, hget_ge (l'.length - 1) (by omega) (by omega)]
    simpa [show l.length - 1 = l'.length - 1 + 1 by omega] using
      isA1_last_lt hl (List.ne_nil_of_length_pos (by omega))
  have hl' : IsA1List l' := (isA1List_iff l').mpr ⟨hsorted', hpos', hodd', hgap', hlast'⟩
  have hnr' : preExtractStep l' = none := by
    rw [preExtractStep_eq_none]; intro j hj; by_contra hrem_t
    have hrem' := (isRemovableAt_eq_true l' j).mp (Bool.eq_true_of_not_eq_false hrem_t)
    rw [getElem!_eq hj] at hrem'
    by_cases hj_lt : j < idx
    · rw [hget_lt j hj_lt] at hrem'
      have := isA1_antitone hl (by omega : j ≤ idx - 1) (by omega); exact hmin j hj_lt (by omega)
    · by_cases hj_eq : j = idx
      · have h4j : 4 ∣ l[j + 1]'(by omega) := by
          rw [← hget_ge j hj (by omega)]; exact hrem'.2.1
        have h4idx : 4 ∣ l[idx + 1] := by simpa [hj_eq] using h4j
        exact hnext_nd h4idx
      · have hj_l : isRemovableAt l (j + 1) = true := by
          rw [isRemovableAt_eq_true]
          refine ⟨by omega,
            by rw [getElem!_eq (by omega), ← hget_ge j hj (by omega)]; exact hrem'.2.1, ?_⟩
          rcases hrem'.2.2 with hj0 | ⟨hjpos, hj1, hgap⟩
          · omega
          · right; refine ⟨Nat.succ_pos j, by omega, ?_⟩
            have h1 : l[j + 1 - 1]! = l'[j - 1]! := by
              rw [getElem!_eq (by omega), getElem!_eq (by omega),
                hget_ge (j - 1) (by omega) (by omega)]; congr 1; omega
            have h2 : l[j + 1 + 1]! = l'[j + 1]! := by
              rw [getElem!_eq (by omega), getElem!_eq hj1, hget_ge (j + 1) hj1 (by omega)]
            rw [h1, h2]; exact hgap
        have hf := preExtractStep_eq_none.mp hnr (j + 1) (by omega); rw [hj_l] at hf; cases hf
  have htake_ge4 : ∀ x ∈ l.take idx, 4 ≤ x := by
    intro x hx; rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    rw [List.length_take, Nat.min_eq_left hlt.le] at hi; rw [List.getElem_take]
    have := isA1_antitone hl (by omega : i ≤ idx - 1) (by omega); omega
  have hsplit : l = l.take idx ++ l[idx] :: l.drop (idx + 1) := by
    rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  have hsum' : l'.sum + (4 * idx + l[idx]) = l.sum := by
    have hs := sum_map_sub4 htake_ge4; rw [List.length_take, Nat.min_eq_left hlt.le] at hs
    have hlsum : l.sum = (l.take idx).sum + l[idx] + (l.drop (idx + 1)).sum := by
      have h1 := congrArg List.sum hsplit
      rw [List.sum_append, List.sum_cons] at h1
      omega
    rw [hl'_def, List.sum_append]; omega
  have hcnt_nd4 : l'.countP (fun x ↦ !decide (4 ∣ x)) =
      l.countP (fun x ↦ !decide (4 ∣ x)) := by
    have hcm := countP_map_sub4 htake_ge4 (fun x ↦ !decide (4 ∣ x))
      (fun x hx ↦ by simp [show 4 ∣ x - 4 ↔ 4 ∣ x by omega])
    rw [hl'_def, List.countP_append, hcm]
    conv_rhs => rw [hsplit, List.countP_append, List.countP_cons]; simp [hdvd]
  have hcnt_mod : ∀ a, a % 4 ≠ 0 →
      l'.countP (fun x ↦ decide (x % 4 = a)) = l.countP (fun x ↦ decide (x % 4 = a)) := by
    intro a ha
    have hcm := countP_map_sub4 htake_ge4 (fun x ↦ decide (x % 4 = a))
      (fun x hx ↦ by simp [show (x - 4) % 4 = x % 4 by omega])
    rw [hl'_def, List.countP_append, hcm]
    conv_rhs => rw [hsplit, List.countP_append, List.countP_cons]
    have hne0 : decide (l[idx] % 4 = a) = false := by simp only [decide_eq_false_iff_not]; omega
    simp [hne0]
  have hw_gt0 : l[0]! + 1 ≤ 4 * idx + l[idx] := by
    rw [getElem!_eq (by omega)]
    have hdiff_pre := isA1_diff_le hl (i := 0) (j := idx - 1) (Nat.zero_le _) (by omega)
    have hdvd_i : 4 ∣ l[idx - 1 + 1] := by simpa [show idx - 1 + 1 = idx by omega] using hdvd
    have hlast_s := isA1_adj_lt_of_even hl (i := idx - 1) (by omega) (Or.inr (even_of_dvd4 hdvd_i))
    have hge := isA1_antitone hl (Nat.zero_le (idx - 1)) (by omega)
    have hge2 := isA1_antitone hl (by omega : idx - 1 ≤ idx) hlt
    have : l[idx - 1 + 1] = l[idx] := by congr 1; omega
    omega
  have hhead_eq : l'[0]! + 4 = l[0]! := by
    rw [getElem!_eq (by omega), hget_lt 0 hidx_pos, getElem!_eq (by omega)]
    have := isA1_antitone hl (Nat.zero_le (idx - 1)) (by omega); omega
  have hw_ub : 4 * idx + l[idx] ≤ 4 * l.countP (fun x ↦ !decide (4 ∣ x)) := by
    have htake_cnt : (l.take idx).countP (fun x ↦ !decide (4 ∣ x)) = idx := by
      rw [List.countP_eq_length_filter, List.filter_eq_self.mpr ?_]
      · exact htake_len
      · intro x hx; rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        rw [List.length_take, Nat.min_eq_left hlt.le] at hi; rw [List.getElem_take]
        simp [hmin i hi]
    have hdrop_cnt := isA1_div4_le_drop hl idx hlt
    have hcnt_split : l.countP (fun x ↦ !decide (4 ∣ x)) =
        (l.take idx).countP (fun x ↦ !decide (4 ∣ x)) +
          (l.drop (idx + 1)).countP (fun x ↦ !decide (4 ∣ x)) := by
      conv_lhs => rw [hsplit, List.countP_append, List.countP_cons]; simp [hdvd]
    omega
  exact ⟨hl', hnr', hsum', hcnt_nd4, hcnt_mod, by omega,
    dvd_add (dvd_mul_right 4 idx) hdvd, hw_gt0, hhead_eq, hw_ub⟩

private theorem iterExtractStep_next_le {l l' l'' : List ℕ} {w w' : ℕ} (hl : IsA1List l)
    (hnr : preExtractStep l = none) (h1 : iterExtractStep l = some (l', w))
    (h2 : iterExtractStep l' = some (l'', w')) : w ≤ w' := by
  rcases iterExtractStep_eq_noSort hl hnr h1 with
    ⟨idx, hlt, _, hidx1, hdvd, hmin, hnext_nd, rfl, rfl⟩
  have hspec1 := iterExtractStep_spec hl hnr h1
  rcases iterExtractStep_eq_noSort hspec1.1 hspec1.2.1 h2 with
    ⟨idx', hlt', _, hidx1', hdvd', _, -, -, rfl⟩
  set l' := (l.take idx).map (· - 4) ++ l.drop (idx + 1)
  have htake_len : (l.take idx).length = idx := List.length_take_of_le hlt.le
  have hidx_gt : idx < idx' := by
    by_contra hle
    by_cases hlt_i : idx' < idx
    · have h1 : idx' < ((l.take idx).map (· - 4)).length := by
        rw [List.length_map, htake_len]; exact hlt_i
      have heq : l'[idx'] = l[idx'] - 4 := by
        rw [List.getElem_append_left h1, List.getElem_map, List.getElem_take]
      have hge := isA1_antitone hl (by omega : idx' ≤ idx) hlt
      have hlpos : 0 < l[idx] := ((isA1List_iff l).mp hl).2.1 l[idx] (List.getElem_mem hlt)
      have hm4 : 4 ≤ l[idx] := by rcases hdvd with ⟨m, hm⟩; omega
      rw [heq] at hdvd'; exact hmin idx' hlt_i (by omega)
    · have heq_i : idx' = idx := by omega
      have h1 : ((l.take idx).map (· - 4)).length ≤ idx' := by
        rw [List.length_map, htake_len]; omega
      have heq : l'[idx'] = l[idx + 1] := by
        simp only [l', List.getElem_append_right h1, List.getElem_drop, List.length_map, htake_len]
        congr 1; omega
      rw [heq] at hdvd'; exact hnext_nd hdvd'
  have h1' : ((l.take idx).map (· - 4)).length ≤ idx' := by rw [List.length_map, htake_len]; omega
  have hlt_orig : idx' + 1 < l.length := by
    rw [List.length_append, List.length_map, htake_len, List.length_drop] at hlt'; omega
  have heq' : l'[idx'] = l[idx' + 1]'hlt_orig := by
    simp only [l', List.getElem_append_right h1', List.getElem_drop, List.length_map, htake_len]
    congr 1; omega
  rw [heq'] at hdvd' ⊢
  have hdiff := isA1_diff_le_sub_two hl (by omega : idx + 1 < idx' + 1) hlt_orig hdvd hdvd'
  omega

/-- Full specification of iterative extraction phase (ii) (`rem:wd`(b)). -/
theorem iterExtract_spec {α₁ αstar δ₂ : List ℕ} (hl : IsA1List α₁)
    (hnr : preExtractStep α₁ = none) (hiter : iterExtract α₁ = (αstar, δ₂)) :
    IsA1List αstar ∧ (∀ x ∈ αstar, ¬ 4 ∣ x) ∧ δ₂.SortedLE ∧
      (∀ w ∈ δ₂, 0 < w ∧ 4 ∣ w ∧ α₁[0]! + 1 ≤ w ∧ w ≤ 4 * αstar.length) ∧
      αstar.sum + δ₂.sum = α₁.sum ∧
      (∀ a, a % 4 ≠ 0 →
        αstar.countP (fun x ↦ decide (x % 4 = a)) = α₁.countP (fun x ↦ decide (x % 4 = a))) := by
  induction hlen : α₁.length using Nat.strong_induction_on generalizing α₁ αstar δ₂ with
  | ind n ih =>
    cases hstep : iterExtractStep α₁ with
    | none =>
      rw [iterExtract_none hstep] at hiter; rcases Prod.ext_iff.mp hiter with ⟨rfl, rfl⟩
      exact ⟨hl, iterExtractStep_eq_none.mp hstep, List.Pairwise.nil.sortedLE,
        fun _ h ↦ by simp at h, by simp, fun _ _ ↦ rfl⟩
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
          rw [hres] at hiter; rcases Prod.ext_iff.mp hiter with ⟨rfl, rfl⟩; exact ⟨d', rfl, rfl⟩
      subst hδ₂'
      have ih_res := ih l'.length hlen' hspec.1 hspec.2.1 hiter' rfl
      have hcnt_star : αstar.length = α₁.countP (fun x ↦ !decide (4 ∣ x)) := by
        have hself : αstar.countP (fun x ↦ !decide (4 ∣ x)) = αstar.length := by
          rw [List.countP_eq_length_filter, List.filter_eq_self.mpr ?_]
          intro x hx; simp [ih_res.2.1 x hx]
        have hsame : αstar.countP (fun x ↦ !decide (4 ∣ x)) =
            l'.countP (fun x ↦ !decide (4 ∣ x)) := by
          rw [countP_not_dvd4_eq αstar, countP_not_dvd4_eq l',
            ih_res.2.2.2.2.2 1 (by decide), ih_res.2.2.2.2.2 2 (by decide),
            ih_res.2.2.2.2.2 3 (by decide)]
        rw [← hself, hsame, hspec.2.2.2.1]
      have hsort : (w :: δ₂').SortedLE := by
        rw [List.sortedLE_iff_pairwise, List.pairwise_cons]
        refine ⟨fun w' hw' ↦ ?_, ih_res.2.2.1.pairwise⟩
        cases hstep' : iterExtractStep l' with
        | none =>
          rw [iterExtract_none hstep'] at hiter'
          have : δ₂' = [] := (Prod.ext_iff.mp hiter').2.symm; subst this; simp at hw'
        | some val' =>
          have hle0 := iterExtractStep_next_le hl hnr hstep hstep'
          rw [iterExtract_some hstep'] at hiter'
          have hd0 : δ₂' = val'.2 :: (iterExtract val'.1).2 := by
            simpa using (Prod.ext_iff.mp hiter').2.symm
          rw [hd0, List.mem_cons] at hw'
          rcases hw' with rfl | hmem
          · exact hle0
          · have hpair := ih_res.2.2.1.pairwise; rw [hd0, List.pairwise_cons] at hpair
            exact hle0.trans (hpair.1 w' hmem)
      refine ⟨ih_res.1, ih_res.2.1, hsort, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1,
            by rw [hcnt_star]; exact hspec.2.2.2.2.2.2.2.2.2⟩
        · have hx_res := ih_res.2.2.2.1 x hx'
          have hwx : w ≤ x := (List.pairwise_cons.mp hsort.pairwise).1 x hx'
          have hhead := hspec.2.2.2.2.2.2.2.1
          exact ⟨hx_res.1, hx_res.2.1, by omega, hx_res.2.2.2⟩
      · rw [List.sum_cons]; omega
      · intro a ha; rw [ih_res.2.2.2.2.2 a ha, hspec.2.2.2.2.1 a ha]

/-- Full extraction specification (`rem:wd`(c)): `(extractPhi l).1` is `IsA1List` with no
multiples of `4`, `(extractPhi l).2` is `SortedGE` of positive multiples of `4` bounded by
`4 * αstar.length`, and total sum and non-zero mod-4 counts are preserved. -/
theorem extractPhi_spec {l αstar δ : List ℕ} (hl : IsA1List l)
    (hext : extractPhi l = (αstar, δ)) :
    IsA1List αstar ∧ (∀ x ∈ αstar, ¬ 4 ∣ x) ∧ δ.SortedGE ∧
      (∀ w ∈ δ, 0 < w ∧ 4 ∣ w ∧ w ≤ 4 * αstar.length) ∧
      αstar.sum + δ.sum = l.sum ∧
      (∀ a, a % 4 ≠ 0 →
        αstar.countP (fun x ↦ decide (x % 4 = a)) = l.countP (fun x ↦ decide (x % 4 = a))) := by
  rw [extractPhi_def] at hext
  cases hpre : preExtract l with
  | mk α₁ δ₁ =>
    cases hiter : iterExtract α₁ with
    | mk α' δ₂ =>
      simp only [hpre, hiter] at hext
      have hα_eq : α' = αstar := congrArg Prod.fst hext
      have hδ_eq : (δ₁ ++ δ₂).mergeSort (· ≥ ·) = δ := congrArg Prod.snd hext
      subst hα_eq hδ_eq
      have hp := preExtract_spec hl hpre
      have hi := iterExtract_spec hp.1 hp.2.1 hiter
      have hcnt1 : α'.length = α₁.countP (fun x ↦ !decide (4 ∣ x)) := by
        have hself : α'.countP (fun x ↦ !decide (4 ∣ x)) = α'.length := by
          rw [List.countP_eq_length_filter, List.filter_eq_self.mpr ?_]
          intro x hx; simp [hi.2.1 x hx]
        rw [← hself, countP_not_dvd4_eq α', countP_not_dvd4_eq α₁,
          hi.2.2.2.2.2 1 (by decide), hi.2.2.2.2.2 2 (by decide), hi.2.2.2.2.2 3 (by decide)]
      refine ⟨hi.1, hi.2.1, List.sortedGE_mergeSort, fun w hw ↦ ?_, ?_, fun a ha ↦ ?_⟩
      · rcases List.mem_append.mp ((List.mergeSort_perm _ _).mem_iff.mp hw) with h1 | h2
        · have h1s := hp.2.2.2.1 w h1
          have hne₁ : α₁ ≠ [] := by
            intro hnil; rw [hnil, show ([] : List ℕ)[0]! = 0 from rfl] at h1s
            rcases h1s.2.1 with ⟨k, hk⟩; omega
          have hpos0 : 0 < α₁.length := List.length_pos_of_ne_nil hne₁
          have h0 := isA1_div4_le_drop hp.1 0 hpos0
          simp only [Nat.zero_add] at h0
          have hnd0 := (noRemovable_spec hp.1 hp.2.1).1 hne₁
          have hsplit0 : α₁ = α₁[0] :: α₁.drop 1 := by
            simpa using List.drop_eq_getElem_cons hpos0
          have hcnt_all : α₁.countP (fun x ↦ !decide (4 ∣ x)) =
              1 + (α₁.drop 1).countP (fun x ↦ !decide (4 ∣ x)) := by
            conv_lhs => rw [hsplit0, List.countP_cons]
            rw [getElem!_eq hpos0] at hnd0; simp [hnd0, Nat.add_comm]
          rw [getElem!_eq hpos0] at h1s hnd0; rw [hcnt1, hcnt_all]
          rcases h1s.2.1 with ⟨k, hk⟩
          exact ⟨h1s.1, ⟨k, hk⟩, by omega⟩
        · have h2s := hi.2.2.2.1 w h2; exact ⟨h2s.1, h2s.2.1, h2s.2.2.2⟩
      · rw [(List.mergeSort_perm (δ₁ ++ δ₂) (· ≥ ·)).sum_eq, List.sum_append]; omega
      · rw [hi.2.2.2.2.2 a ha, hp.2.2.2.2.2.2 a ha]

/-- The sorted recorded list `(extractPhi l).2` equals `δ₂.reverse ++ δ₁`. -/
theorem extractPhi_snd_eq {l : List ℕ} (hl : IsA1List l) :
    (extractPhi l).2 = (iterExtract (preExtract l).1).2.reverse ++ (preExtract l).2 := by
  rw [extractPhi_def]
  cases hpre : preExtract l with
  | mk α₁ δ₁ =>
    cases hiter : iterExtract α₁ with
    | mk αstar δ₂ =>
      simp only [hiter]
      have hp := preExtract_spec hl hpre
      have hi := iterExtract_spec hp.1 hp.2.1 hiter
      have hrev_sorted : (δ₂.reverse ++ δ₁).SortedGE := by
        rw [List.sortedGE_iff_pairwise, List.pairwise_append]
        refine ⟨hi.2.2.1.reverse.pairwise, hp.2.2.1.pairwise, fun w hw d hd ↦ ?_⟩
        have hws := hi.2.2.2.1 w (List.mem_reverse.mp hw)
        have hds := hp.2.2.2.1 d hd
        have hne₁ : α₁ ≠ [] := by
          intro hnil; rw [hnil, show ([] : List ℕ)[0]! = 0 from rfl] at hds
          rcases hds.2.1 with ⟨k, hk⟩; omega
        have hnd0 := (noRemovable_spec hp.1 hp.2.1).1 hne₁
        rcases hws.2.1 with ⟨m, hm⟩; rcases hds.2.1 with ⟨k, hk⟩; omega
      refine list_perm_eq_of_sortedGE List.sortedGE_mergeSort hrev_sorted ?_
      exact (List.mergeSort_perm _ _).trans
        (List.perm_append_comm.trans (List.Perm.append_right δ₁ (List.reverse_perm δ₂).symm))

end Papers.arxiv_2608_05142
