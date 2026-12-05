module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Tino Brethouwer, Anne Buijsrogge,
   Robbert Fokkink, "Finite Stick Breaking Sequences", arXiv:2610.05067,
   https://arxiv.org/abs/2610.05067. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05067.InfiniteUniqueness

/-!
# Figure 1: The Eventually Greedy Swapped Binary Splitting Tree

This module formalizes under standard Lean axioms the eventually greedy binary splitting tree
from Figure 1 of Brethouwer, Buijsrogge, and Fokkink, "Finite Stick Breaking
Sequences" (`arXiv:2610.05067`), Section 5 (`finiteBETs.tex:575-649`).

In Figure 1's right tree, nodes `1`, `2`, `3` split identically to the BET tree (`1 ↦ {2, 3}`,
`2 ↦ {4, 5}`, `3 ↦ {6, 7}`), nodes `4` and `5` exchange children `9` and `10` (`4 ↦ {8, 10}` and
`5 ↦ {9, 11}`), and standard breadth-first indexing `n ↦ {2n, 2n + 1}` resumes for all `n ≥ 6`.
We construct a concrete circle stick-breaking sequence `swappedTreeSeq : ℕ → UnitAddCircle`
realizing this tree, verify all child relations up to depth `3` and breadth-first continuation from
`6`, and prove that `swappedTreeSeq` is eventually greedy (`IsEventuallyGreedy swappedTreeSeq`),
not breadth-first from step `1` (`¬ IsBreadthFirstFrom swappedTreeSeq 1`), not greedy
(`¬ IsGreedyStickBreaking swappedTreeSeq`), and violates `SatisfiesAllThreeBounds` at step `5`.

## Main declarations

* `Papers.arxiv_2610_05067.swappedLength`: exact logarithmic stick lengths of nodes `n ≥ 1` in
  the swapped tree.
* `Papers.arxiv_2610_05067.swappedTreeSeq`: concrete circle sequence realizing Figure 1's swapped
  splitting tree.
* `Papers.arxiv_2610_05067.injective_swappedTreeSeq`,
  `Papers.arxiv_2610_05067.volume_brokenStick_swappedTreeSeq`,
  `Papers.arxiv_2610_05067.childSticks_swappedTreeSeq_one`,
  `Papers.arxiv_2610_05067.childSticks_swappedTreeSeq_two`,
  `Papers.arxiv_2610_05067.childSticks_swappedTreeSeq_three`,
  `Papers.arxiv_2610_05067.childSticks_swappedTreeSeq_four`,
  `Papers.arxiv_2610_05067.childSticks_swappedTreeSeq_five`,
  `Papers.arxiv_2610_05067.isBreadthFirstFrom_swappedTreeSeq`,
  `Papers.arxiv_2610_05067.isEventuallyGreedy_swappedTreeSeq`: structural realization of every
  node and edge in Figure 1's swapped tree.
* `Papers.arxiv_2610_05067.not_isBreadthFirstFrom_one_swappedTreeSeq`,
  `Papers.arxiv_2610_05067.not_isGreedyStickBreaking_swappedTreeSeq`,
  `Papers.arxiv_2610_05067.not_satisfiesAllThreeBounds_swappedTreeSeq`,
  `Papers.arxiv_2610_05067.not_stickLengthEquiv_betSeq_swappedTreeSeq`: separation from greedy
  stick-breaking and `SatisfiesAllThreeBounds`.

## Source correspondence

* Section 5, Figure 1 (`finiteBETs.tex:575-649`): `swappedLength`,
  `swappedTreeSeq`, `childSticks_swappedTreeSeq_four`, `childSticks_swappedTreeSeq_five`,
  `isBreadthFirstFrom_swappedTreeSeq`, `isEventuallyGreedy_swappedTreeSeq`,
  `not_satisfiesAllThreeBounds_swappedTreeSeq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_05067

/-! ### 1. Node Lengths and Combinatorics of Figure 1's Swapped Tree -/

/-- Exact ratio `(ℓ'_n)` argument inside `log₂` for node `n ≥ 1` of Figure 1's swapped tree. -/
private noncomputable def swappedRatio (n : ℕ) : ℝ :=
  if n = 4 then 99 / 80
  else if n = 5 then 40 / 33
  else ((n + 1 : ℕ) : ℝ) / (n : ℝ)

/-- Exact logarithmic stick length of node `n ≥ 1` in Figure 1's swapped splitting tree:
`log₂(99 / 80)` at `n = 4`, `log₂(40 / 33)` at `n = 5`, and `log₂((n + 1) / n)` otherwise. -/
noncomputable def swappedLength (n : ℕ) : ℝ :=
  Real.logb 2 (swappedRatio n)

/-- Unfolding identity for `swappedLength`. -/
theorem swappedLength_def (n : ℕ) :
    swappedLength n =
      if n = 4 then Real.logb 2 (99 / 80)
      else if n = 5 then Real.logb 2 (40 / 33)
      else Real.logb 2 (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  dsimp [swappedLength, swappedRatio]
  split_ifs <;> rfl

@[simp]
theorem swappedLength_one : swappedLength 1 = 1 := by
  rw [swappedLength_def]; norm_num

private theorem one_lt_swappedRatio {n : ℕ} (hn : 1 ≤ n) : 1 < swappedRatio n := by
  dsimp [swappedRatio]
  split_ifs
  · norm_num
  · norm_num
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [one_lt_div hn_pos]; push_cast; linarith

/-- `swappedLength n` is strictly positive for all `n ≥ 1`. -/
theorem swappedLength_pos {n : ℕ} (hn : 1 ≤ n) : 0 < swappedLength n :=
  Real.logb_pos one_lt_two (one_lt_swappedRatio hn)

private theorem swappedRatio_succ_lt {n : ℕ} (hn : 1 ≤ n) :
    swappedRatio (n + 1) < swappedRatio n := by
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n) with
    rfl | rfl | rfl | rfl | rfl | hn6
  · simp [swappedRatio]; norm_num
  · simp [swappedRatio]; norm_num
  · simp [swappedRatio]; norm_num
  · simp [swappedRatio]; norm_num
  · simp [swappedRatio]; norm_num
  · have h1 : n ≠ 4 := by omega
    have h2 : n ≠ 5 := by omega
    have h3 : n + 1 ≠ 4 := by omega
    have h4 : n + 1 ≠ 5 := by omega
    simp only [swappedRatio, h1, h2, h3, h4, ↓reduceIte]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_lt_div_iff₀ (by positivity) hn_pos]
    push_cast; nlinarith

/-- The node stick lengths `swappedLength` are strictly decreasing on `{n | 1 ≤ n}`. -/
theorem strictAntiOn_swappedLength : StrictAntiOn swappedLength {n | 1 ≤ n} := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  have hstep : ∀ m ≥ 1, swappedLength (m + 1) < swappedLength m := fun m hm ↦
    Real.logb_lt_logb one_lt_two (zero_lt_one.trans (one_lt_swappedRatio (by omega)))
      (swappedRatio_succ_lt hm)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero => exact hstep a ha1
  | succ d ih =>
    have hprev : a + d + 1 ∈ {n | 1 ≤ n} := by dsimp; omega
    exact (hstep (a + d + 1) hprev).trans (ih hprev (by omega))

private def swappedLeft (n : ℕ) : ℕ :=
  if n = 5 then 9 else 2 * n

private def swappedRight (n : ℕ) : ℕ :=
  if n = 4 then 10 else 2 * n + 1

private def swappedIndices (k : ℕ) : Finset ℕ :=
  if k = 4 then {5, 6, 7, 8, 10}
  else Finset.Ico (k + 1) (2 * (k + 1))

private noncomputable def swappedStickMultiset (k : ℕ) : Multiset ℝ :=
  (swappedIndices k).val.map swappedLength

private theorem mem_swappedIndices_succ (k : ℕ) : k + 1 ∈ swappedIndices k := by
  dsimp [swappedIndices]
  split_ifs with hk
  · subst hk; decide
  · exact Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩

private theorem one_le_of_mem_swappedIndices {k m : ℕ} (hm : m ∈ swappedIndices k) : 1 ≤ m := by
  dsimp [swappedIndices] at hm
  split_ifs at hm with hk
  · subst hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
  · have := Finset.mem_Ico.mp hm; omega

private theorem swappedLeft_lt_swappedRight (n : ℕ) :
    swappedLeft n < swappedRight n := by
  dsimp [swappedLeft, swappedRight]
  split_ifs <;> omega

private theorem lt_swappedLeft {n : ℕ} (hn : 1 ≤ n) : n < swappedLeft n := by
  dsimp [swappedLeft]; split_ifs <;> omega

private theorem lt_swappedRight {n : ℕ} (hn : 1 ≤ n) : n < swappedRight n := by
  dsimp [swappedRight]; split_ifs <;> omega

private theorem one_le_swappedLeft {n : ℕ} (hn : 1 ≤ n) : 1 ≤ swappedLeft n :=
  hn.trans (lt_swappedLeft hn).le

private theorem one_le_swappedRight {n : ℕ} (hn : 1 ≤ n) : 1 ≤ swappedRight n :=
  hn.trans (lt_swappedRight hn).le

private theorem swappedLeft_notMem_swappedIndices (k : ℕ) :
    swappedLeft (k + 1) ∉ swappedIndices k := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k) with
    rfl | rfl | rfl | rfl | rfl | rfl | hk6
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · have h1 : k ≠ 4 := by omega
    have h2 : k + 1 ≠ 5 := by omega
    simp only [swappedIndices, swappedLeft, h1, h2, ↓reduceIte, Finset.mem_Ico]
    omega

private theorem swappedRight_notMem_swappedIndices (k : ℕ) :
    swappedRight (k + 1) ∉ swappedIndices k := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k) with
    rfl | rfl | rfl | rfl | rfl | rfl | hk6
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · have h1 : k ≠ 4 := by omega
    have h2 : k + 1 ≠ 4 := by omega
    simp only [swappedIndices, swappedRight, h1, h2, ↓reduceIte, Finset.mem_Ico]
    omega

private theorem swappedIndices_succ_eq (k : ℕ) :
    swappedIndices (k + 1) =
      insert (swappedLeft (k + 1))
        (insert (swappedRight (k + 1)) ((swappedIndices k).erase (k + 1))) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k) with
    rfl | rfl | rfl | rfl | rfl | rfl | hk6
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · have h1 : k ≠ 4 := by omega
    have h2 : k + 1 ≠ 4 := by omega
    have h3 : k + 1 ≠ 5 := by omega
    ext m
    simp only [swappedIndices, swappedLeft, swappedRight, h1, h2, h3, ↓reduceIte, Finset.mem_Ico,
      Finset.mem_insert, Finset.mem_erase]
    omega

private theorem swappedLength_split {n : ℕ} (hn : 1 ≤ n) :
    swappedLength (swappedLeft n) + swappedLength (swappedRight n) = swappedLength n := by
  rcases (by omega : n = 2 ∨ n = 4 ∨ n = 5 ∨ (n ≠ 2 ∧ n ≠ 4 ∧ n ≠ 5)) with
    rfl | rfl | rfl | ⟨hn2, hn4, hn5⟩
  · simp only [swappedLength, swappedLeft, swappedRight, swappedRatio]
    norm_num
    rw [← Real.logb_mul (by norm_num) (by norm_num)]
    congr 1; norm_num
  · simp only [swappedLength, swappedLeft, swappedRight, swappedRatio]
    norm_num
    rw [← Real.logb_mul (by norm_num) (by norm_num)]
    congr 1; norm_num
  · simp only [swappedLength, swappedLeft, swappedRight, swappedRatio]
    norm_num
    rw [← Real.logb_mul (by norm_num) (by norm_num)]
    congr 1; norm_num
  · have h2n4 : 2 * n ≠ 4 := by omega
    have h2n5 : 2 * n ≠ 5 := by omega
    have h2n14 : 2 * n + 1 ≠ 4 := by omega
    have h2n15 : 2 * n + 1 ≠ 5 := by omega
    have hL_eq : swappedLeft n = 2 * n := by dsimp [swappedLeft]; simp [hn5]
    have hR_eq : swappedRight n = 2 * n + 1 := by dsimp [swappedRight]; simp [hn4]
    dsimp [swappedLength, swappedRatio]
    rw [hL_eq, hR_eq]
    simp only [hn4, hn5, h2n4, h2n5, h2n14, h2n15, ↓reduceIte]
    rw [← Real.logb_mul (by positivity) (by positivity)]
    congr 1
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring

private theorem swappedStickMultiset_zero : swappedStickMultiset 0 = {1} := by
  have h0 : swappedIndices 0 = {1} := by decide
  rw [swappedStickMultiset, h0]
  simp

private theorem swappedStickMultiset_step (k : ℕ) :
    swappedStickMultiset (k + 1) =
      (swappedStickMultiset k).erase (swappedLength (k + 1)) +
        {swappedLength (swappedLeft (k + 1)), swappedLength (swappedRight (k + 1))} := by
  have hmem := mem_swappedIndices_succ k
  have hL_not : swappedLeft (k + 1) ∉ (swappedIndices k).erase (k + 1) :=
    fun h ↦ swappedLeft_notMem_swappedIndices k (Finset.mem_of_mem_erase h)
  have hR_not : swappedRight (k + 1) ∉ (swappedIndices k).erase (k + 1) :=
    fun h ↦ swappedRight_notMem_swappedIndices k (Finset.mem_of_mem_erase h)
  have hLR_ne : swappedLeft (k + 1) ≠ swappedRight (k + 1) :=
    (swappedLeft_lt_swappedRight (k + 1)).ne
  have hR_cons : insert (swappedRight (k + 1)) ((swappedIndices k).erase (k + 1)) =
      Finset.cons (swappedRight (k + 1)) ((swappedIndices k).erase (k + 1)) hR_not :=
    (Finset.cons_eq_insert _ _ hR_not).symm
  have hL_not_cons : swappedLeft (k + 1) ∉
      Finset.cons (swappedRight (k + 1)) ((swappedIndices k).erase (k + 1)) hR_not := by
    rw [← hR_cons, Finset.mem_insert, not_or]
    exact ⟨hLR_ne, hL_not⟩
  have hval_succ : (swappedIndices (k + 1)).val =
      ((swappedIndices k).erase (k + 1)).val + {swappedLeft (k + 1), swappedRight (k + 1)} := by
    rw [swappedIndices_succ_eq k, hR_cons, ← Finset.cons_eq_insert _ _ hL_not_cons,
      Finset.cons_val, Finset.cons_val, add_comm ((swappedIndices k).erase (k + 1)).val,
      Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  have her_map : ((swappedIndices k).erase (k + 1)).val.map swappedLength =
      ((swappedIndices k).val.map swappedLength).erase (swappedLength (k + 1)) := by
    rw [Finset.erase_val]
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem (Finset.mem_val.mpr hmem)
    rw [ht, Multiset.erase_cons_head, Multiset.map_cons, Multiset.erase_cons_head]
  rw [swappedStickMultiset, hval_succ, Multiset.map_add, her_map, ← swappedStickMultiset]
  simp

private theorem exists_swappedTreeSeq_spec :
    ∃ a : ℕ → UnitAddCircle, Function.Injective a ∧
      ∀ k : ℕ, stickLengths a (k + 1) = swappedStickMultiset k := by
  refine exists_seq_of_stickChain swappedStickMultiset swappedStickMultiset_zero (fun k ↦ ?_)
  refine ⟨swappedLength (k + 1), ?_,
    swappedLength (swappedLeft (k + 1)), swappedLength_pos (one_le_swappedLeft (by omega)),
    swappedLength (swappedRight (k + 1)), swappedLength_pos (one_le_swappedRight (by omega)),
    swappedLength_split (by omega), swappedStickMultiset_step k⟩
  exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (mem_swappedIndices_succ k))

/-! ### 2. Concrete Realization of Figure 1's Swapped Tree on `UnitAddCircle` -/

/-- A concrete circle stick-breaking sequence realizing the right-hand eventually greedy tree of
Figure 1, where children `9` and `10` of nodes `4` and `5` are swapped and
breadth-first indexing resumes from `6` onward. -/
noncomputable def swappedTreeSeq : ℕ → UnitAddCircle :=
  Classical.choose exists_swappedTreeSeq_spec

/-- The sequence `swappedTreeSeq` is injective on `ℕ`. -/
theorem injective_swappedTreeSeq : Function.Injective swappedTreeSeq :=
  (Classical.choose_spec exists_swappedTreeSeq_spec).1

private theorem stickLengths_swappedTreeSeq_eq {n : ℕ} (hn : 1 ≤ n) :
    stickLengths swappedTreeSeq n = swappedStickMultiset (n - 1) := by
  dsimp only [swappedTreeSeq]
  simpa [Nat.sub_add_cancel hn] using
    (Classical.choose_spec exists_swappedTreeSeq_spec).2 (n - 1)

/-- Exact multiset of stick lengths of `swappedTreeSeq` after `n ≥ 1` breakpoints. -/
theorem stickLengths_swappedTreeSeq {n : ℕ} (hn : 1 ≤ n) :
    stickLengths swappedTreeSeq n =
      if n = 5 then ({5, 6, 7, 8, 10} : Finset ℕ).val.map swappedLength
      else (Finset.Ico n (2 * n)).val.map swappedLength := by
  rw [stickLengths_swappedTreeSeq_eq hn]
  dsimp [swappedStickMultiset, swappedIndices]
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · omega
  · rw [Nat.sub_add_cancel hn]

private theorem swappedLength_notMem_swappedStickMultiset {k m : ℕ} (hm : 1 ≤ m)
    (hm_not : m ∉ swappedIndices k) : swappedLength m ∉ swappedStickMultiset k := by
  rw [swappedStickMultiset, Multiset.mem_map]
  rintro ⟨j, hj, hj_eq⟩
  have hj_mem : j ∈ swappedIndices k := Finset.mem_val.mp hj
  have hj1 : 1 ≤ j := one_le_of_mem_swappedIndices hj_mem
  have hjm : j = m := by
    rcases lt_trichotomy j m with hlt | rfl | hgt
    · exact absurd hj_eq (strictAntiOn_swappedLength hj1 hm hlt).ne'
    · rfl
    · exact absurd hj_eq (strictAntiOn_swappedLength hm hj1 hgt).ne
  exact hm_not (hjm ▸ hj_mem)

private theorem brokenStick_and_childLengths_swappedTreeSeq {n : ℕ} (hn : 1 ≤ n) :
    (MeasureTheory.volume (brokenStick swappedTreeSeq n)).toReal = swappedLength n ∧
      (childSticks swappedTreeSeq n).val.map (fun S ↦ (MeasureTheory.volume S).toReal) =
        {swappedLength (swappedLeft n), swappedLength (swappedRight n)} := by
  let vol : Set UnitAddCircle → ℝ := fun S ↦ (MeasureTheory.volume S).toReal
  have hinj := injective_swappedTreeSeq
  obtain ⟨hBS_mem, _, hcard2, hsucc, hdisj, _, _, hcsum⟩ :=
    brokenStick_and_childSticks_properties hinj hn
  obtain ⟨C₁, C₂, hne, hpair⟩ := Finset.card_eq_two.mp hcard2
  have hrem_map : ((circleSticks swappedTreeSeq n).erase (brokenStick swappedTreeSeq n)).val.map
      vol = (stickLengths swappedTreeSeq n).erase (vol (brokenStick swappedTreeSeq n)) := by
    rw [Finset.erase_val]
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem (Finset.mem_val.mpr hBS_mem)
    have hmap_all :
        (circleSticks swappedTreeSeq n).val.map vol = stickLengths swappedTreeSeq n := by
      rw [circleSticks_def, map_volume_tupleCircleSticks hn
        (fun i j h ↦ Fin.ext (hinj (by simpa using h))), ← stickLengths_def]
    rw [← hmap_all, ht, Multiset.erase_cons_head, Multiset.map_cons, Multiset.erase_cons_head]
  have hdu : ((circleSticks swappedTreeSeq n).erase (brokenStick swappedTreeSeq n) ∪
      childSticks swappedTreeSeq n).val =
      ((circleSticks swappedTreeSeq n).erase (brokenStick swappedTreeSeq n)).val +
        (childSticks swappedTreeSeq n).val := by
    rw [← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val]
  have hpval : ({C₁, C₂} : Finset (Set UnitAddCircle)).val = {C₁, C₂} := by
    have hnot : C₁ ∉ ({C₂} : Finset _) := Finset.notMem_singleton.mpr hne
    rw [← Finset.cons_eq_insert C₁ {C₂} hnot, Finset.cons_val, Finset.singleton_val]
    rfl
  have hch_map : (childSticks swappedTreeSeq n).val.map vol = {vol C₁, vol C₂} := by
    rw [hpair, hpval]; simp
  have hsplit_geom : stickLengths swappedTreeSeq (n + 1) =
      (swappedStickMultiset (n - 1)).erase (vol (brokenStick swappedTreeSeq n)) +
        {vol C₁, vol C₂} := by
    rw [stickLengths_def, ← map_volume_tupleCircleSticks (by omega)
      (fun i j h ↦ Fin.ext (hinj (by simpa using h))), ← circleSticks_def, hsucc, hdu,
      Multiset.map_add, hrem_map, hch_map, stickLengths_swappedTreeSeq_eq hn]
  have hsplit_alg : stickLengths swappedTreeSeq (n + 1) =
      (swappedStickMultiset (n - 1)).erase (swappedLength n) +
        {swappedLength (swappedLeft n), swappedLength (swappedRight n)} := by
    rw [stickLengths_swappedTreeSeq_eq (by omega)]
    simpa [Nat.sub_add_cancel hn] using swappedStickMultiset_step (n - 1)
  have hcomb := hsplit_alg.symm.trans hsplit_geom
  have hL_not_mem : swappedLength (swappedLeft n) ∉
      (swappedStickMultiset (n - 1)).erase (vol (brokenStick swappedTreeSeq n)) := fun h ↦
    swappedLength_notMem_swappedStickMultiset (one_le_swappedLeft hn)
      (by simpa [Nat.sub_add_cancel hn] using swappedLeft_notMem_swappedIndices (n - 1))
      (Multiset.mem_of_mem_erase h)
  have hR_not_mem : swappedLength (swappedRight n) ∉
      (swappedStickMultiset (n - 1)).erase (vol (brokenStick swappedTreeSeq n)) := fun h ↦
    swappedLength_notMem_swappedStickMultiset (one_le_swappedRight hn)
      (by simpa [Nat.sub_add_cancel hn] using swappedRight_notMem_swappedIndices (n - 1))
      (Multiset.mem_of_mem_erase h)
  have hL_in : swappedLength (swappedLeft n) = vol C₁ ∨
      swappedLength (swappedLeft n) = vol C₂ := by
    have hm : swappedLength (swappedLeft n) ∈
        (swappedStickMultiset (n - 1)).erase (vol (brokenStick swappedTreeSeq n)) +
          {vol C₁, vol C₂} := by
      rw [← hcomb]; simp
    rcases Multiset.mem_add.mp hm with h1 | h2
    · exact absurd h1 hL_not_mem
    · simpa using h2
  have hR_in : swappedLength (swappedRight n) = vol C₁ ∨
      swappedLength (swappedRight n) = vol C₂ := by
    have hm : swappedLength (swappedRight n) ∈
        (swappedStickMultiset (n - 1)).erase (vol (brokenStick swappedTreeSeq n)) +
          {vol C₁, vol C₂} := by
      rw [← hcomb]; simp
    rcases Multiset.mem_add.mp hm with h1 | h2
    · exact absurd h1 hR_not_mem
    · simpa using h2
  have hLR_ne : swappedLength (swappedRight n) ≠ swappedLength (swappedLeft n) :=
    (strictAntiOn_swappedLength (one_le_swappedLeft hn)
      (one_le_swappedRight hn) (swappedLeft_lt_swappedRight n)).ne
  have hpair_eq : ({vol C₁, vol C₂} : Multiset ℝ) =
      {swappedLength (swappedLeft n), swappedLength (swappedRight n)} := by
    rcases hL_in with hL | hL <;> rcases hR_in with hR | hR
    · exact absurd (hR.trans hL.symm) hLR_ne
    · rw [← hL, ← hR]
    · rw [← hL, ← hR, Multiset.pair_comm]
    · exact absurd (hR.trans hL.symm) hLR_ne
  have hvol_sum : vol C₁ + vol C₂ =
      swappedLength (swappedLeft n) + swappedLength (swappedRight n) := by
    simpa using congrArg Multiset.sum hpair_eq
  have hsum_pair : vol C₁ + vol C₂ = vol (brokenStick swappedTreeSeq n) := by
    simpa [hpair, Finset.sum_pair hne, vol] using hcsum
  refine ⟨?_, ?_⟩
  · change vol (brokenStick swappedTreeSeq n) = swappedLength n
    rw [← hsum_pair, hvol_sum, swappedLength_split hn]
  · rw [hch_map, hpair_eq]

/-- For every `n ≥ 1`, the stick broken at step `n` by `swappedTreeSeq` has length
`swappedLength n`. -/
theorem volume_brokenStick_swappedTreeSeq {n : ℕ} (hn : 1 ≤ n) :
    (MeasureTheory.volume (brokenStick swappedTreeSeq n)).toReal = swappedLength n :=
  (brokenStick_and_childLengths_swappedTreeSeq hn).1

private theorem eq_of_map_eq_of_nodup_map {α β : Type*}
    {s : Multiset α} {f : α → β} (hnd : (s.map f).Nodup) {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (hab : f a = f b) : a = b := by
  classical
  by_contra hne
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  have hb_t : b ∈ t := (Multiset.mem_cons.mp hb).resolve_left (Ne.symm hne)
  rw [Multiset.map_cons, Multiset.nodup_cons] at hnd
  exact hnd.1 (hab ▸ Multiset.mem_map_of_mem f hb_t)

private theorem nodup_map_volume_circleSticks_swappedTreeSeq {r : ℕ} (hr : 1 ≤ r) :
    ((circleSticks swappedTreeSeq r).val.map (fun S ↦ (MeasureTheory.volume S).toReal)).Nodup := by
  have hinj := injective_swappedTreeSeq
  have hmap : (circleSticks swappedTreeSeq r).val.map (fun S ↦ (MeasureTheory.volume S).toReal) =
      (swappedIndices (r - 1)).val.map swappedLength := by
    rw [circleSticks_def, map_volume_tupleCircleSticks hr
      (fun i j h ↦ Fin.ext (hinj (by simpa using h))), ← stickLengths_def,
      stickLengths_swappedTreeSeq_eq hr]
    dsimp [swappedStickMultiset]
  rw [hmap]
  refine Multiset.Nodup.map_on (fun i hi j hj hij ↦ ?_) (swappedIndices (r - 1)).nodup
  have hi1 : 1 ≤ i := one_le_of_mem_swappedIndices (Finset.mem_val.mp hi)
  have hj1 : 1 ≤ j := one_le_of_mem_swappedIndices (Finset.mem_val.mp hj)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (strictAntiOn_swappedLength hi1 hj1 hlt).ne'
  · rfl
  · exact absurd hij (strictAntiOn_swappedLength hj1 hi1 hgt).ne

private theorem mem_childSticks_swappedTreeSeq_eq_brokenStick {n c : ℕ} (hn : 1 ≤ n)
    (hnc : n < c) {C : Set UnitAddCircle} (hC : C ∈ childSticks swappedTreeSeq n)
    (hvol : (MeasureTheory.volume C).toReal = swappedLength c) :
    C = brokenStick swappedTreeSeq c := by
  have hinj := injective_swappedTreeSeq
  have hstay : ∀ d : ℕ, n + 1 + d ≤ c → C ∈ circleSticks swappedTreeSeq (n + 1 + d) := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [add_zero, circleSticks_succ_eq hinj hn, Finset.mem_union]
      exact Or.inr hC
    | succ d ih =>
      intro hle
      have hprev := ih (by omega)
      have hne : C ≠ brokenStick swappedTreeSeq (n + 1 + d) := by
        intro heq
        have hveq := congrArg (fun S ↦ (MeasureTheory.volume S).toReal) heq
        rw [hvol, volume_brokenStick_swappedTreeSeq (by omega)] at hveq
        exact absurd hveq
          (strictAntiOn_swappedLength (by omega : 1 ≤ n + 1 + d) (by omega : 1 ≤ c)
            (by omega : n + 1 + d < c)).ne
      rw [show n + 1 + (d + 1) = (n + 1 + d) + 1 by omega,
        circleSticks_succ_eq hinj (by omega), Finset.mem_union]
      exact Or.inl (Finset.mem_erase.mpr ⟨hne, hprev⟩)
  have hC_mem_c : C ∈ circleSticks swappedTreeSeq c := by
    have hs := hstay (c - (n + 1)) (by omega)
    rwa [Nat.add_sub_of_le (by omega)] at hs
  have hBS_mem_c : brokenStick swappedTreeSeq c ∈ circleSticks swappedTreeSeq c :=
    brokenStick_mem hinj (by omega)
  exact eq_of_map_eq_of_nodup_map (nodup_map_volume_circleSticks_swappedTreeSeq (by omega : 1 ≤ c))
    (Finset.mem_val.mpr hC_mem_c) (Finset.mem_val.mpr hBS_mem_c)
    (hvol.trans (volume_brokenStick_swappedTreeSeq (by omega)).symm)

private theorem childSticks_swappedTreeSeq_eq {n : ℕ} (hn : 1 ≤ n) :
    childSticks swappedTreeSeq n =
      {brokenStick swappedTreeSeq (swappedLeft n),
        brokenStick swappedTreeSeq (swappedRight n)} := by
  let vol : Set UnitAddCircle → ℝ := fun S ↦ (MeasureTheory.volume S).toReal
  have hinj := injective_swappedTreeSeq
  have hcard2 := card_childSticks hinj hn
  obtain ⟨C₁, C₂, hne, hpair⟩ := Finset.card_eq_two.mp hcard2
  have hch_map := (brokenStick_and_childLengths_swappedTreeSeq hn).2
  have hnot : C₁ ∉ ({C₂} : Finset (Set UnitAddCircle)) := Finset.notMem_singleton.mpr hne
  have hpair_val : (childSticks swappedTreeSeq n).val = {C₁, C₂} := by
    rw [hpair, ← Finset.cons_eq_insert C₁ {C₂} hnot, Finset.cons_val, Finset.singleton_val]
    rfl
  have hch_map' : ({vol C₁, vol C₂} : Multiset ℝ) =
      {swappedLength (swappedLeft n), swappedLength (swappedRight n)} := by
    rw [hpair_val] at hch_map
    simpa [vol] using hch_map
  have hvol_in : ∀ {x : ℝ}, x ∈ ({vol C₁, vol C₂} : Multiset ℝ) →
      x = vol C₁ ∨ x = vol C₂ := by
    intro x hx; simpa using hx
  have hC₁_mem : C₁ ∈ childSticks swappedTreeSeq n := by rw [hpair]; simp
  have hC₂_mem : C₂ ∈ childSticks swappedTreeSeq n := by rw [hpair]; simp
  have hL_in : swappedLength (swappedLeft n) = vol C₁ ∨
      swappedLength (swappedLeft n) = vol C₂ :=
    hvol_in (by rw [hch_map']; simp)
  have hR_in : swappedLength (swappedRight n) = vol C₁ ∨
      swappedLength (swappedRight n) = vol C₂ :=
    hvol_in (by rw [hch_map']; simp)
  have hLR_ne : swappedLength (swappedRight n) ≠ swappedLength (swappedLeft n) :=
    (strictAntiOn_swappedLength (one_le_swappedLeft hn)
      (one_le_swappedRight hn) (swappedLeft_lt_swappedRight n)).ne
  rcases hL_in with hL1 | hL2 <;> rcases hR_in with hR1 | hR2
  · exact absurd (hR1.trans hL1.symm) hLR_ne
  · have h1 :=
      mem_childSticks_swappedTreeSeq_eq_brokenStick hn (lt_swappedLeft hn) hC₁_mem hL1.symm
    have h2 :=
      mem_childSticks_swappedTreeSeq_eq_brokenStick hn (lt_swappedRight hn) hC₂_mem hR2.symm
    rw [hpair, h1, h2]
  · have h1 :=
      mem_childSticks_swappedTreeSeq_eq_brokenStick hn (lt_swappedRight hn) hC₁_mem hR1.symm
    have h2 :=
      mem_childSticks_swappedTreeSeq_eq_brokenStick hn (lt_swappedLeft hn) hC₂_mem hL2.symm
    rw [hpair, h1, h2, Finset.pair_comm]
  · exact absurd (hR2.trans hL2.symm) hLR_ne

/-- Complete child relation at step `n ≥ 1` of Figure 1's swapped splitting tree. -/
theorem childSticks_swappedTreeSeq {n : ℕ} (hn : 1 ≤ n) :
    childSticks swappedTreeSeq n =
      if n = 4 then {brokenStick swappedTreeSeq 8, brokenStick swappedTreeSeq 10}
      else if n = 5 then {brokenStick swappedTreeSeq 9, brokenStick swappedTreeSeq 11}
      else {brokenStick swappedTreeSeq (2 * n), brokenStick swappedTreeSeq (2 * n + 1)} := by
  rw [childSticks_swappedTreeSeq_eq hn]
  rcases (by omega : n = 4 ∨ n = 5 ∨ (n ≠ 4 ∧ n ≠ 5)) with rfl | rfl | ⟨h4, h5⟩ <;>
    simp [swappedLeft, swappedRight, *]

/-- Root split of Figure 1's swapped tree: node `1` splits into nodes `2` and `3`. -/
theorem childSticks_swappedTreeSeq_one :
    childSticks swappedTreeSeq 1 =
      {brokenStick swappedTreeSeq 2, brokenStick swappedTreeSeq 3} := by
  simpa using childSticks_swappedTreeSeq (n := 1) le_rfl

/-- Depth-1 left split of Figure 1's swapped tree: node `2` splits into nodes `4` and `5`. -/
theorem childSticks_swappedTreeSeq_two :
    childSticks swappedTreeSeq 2 =
      {brokenStick swappedTreeSeq 4, brokenStick swappedTreeSeq 5} := by
  simpa using childSticks_swappedTreeSeq (n := 2) (by omega)

/-- Depth-1 right split of Figure 1's swapped tree: node `3` splits into nodes `6` and `7`. -/
theorem childSticks_swappedTreeSeq_three :
    childSticks swappedTreeSeq 3 =
      {brokenStick swappedTreeSeq 6, brokenStick swappedTreeSeq 7} := by
  simpa using childSticks_swappedTreeSeq (n := 3) (by omega)

/-- Depth-2 swapped split of Figure 1: node `4` splits into nodes `8` and `10`. -/
theorem childSticks_swappedTreeSeq_four :
    childSticks swappedTreeSeq 4 =
      {brokenStick swappedTreeSeq 8, brokenStick swappedTreeSeq 10} := by
  simpa using childSticks_swappedTreeSeq (n := 4) (by omega)

/-- Depth-2 swapped split of Figure 1: node `5` splits into nodes `9` and `11`. -/
theorem childSticks_swappedTreeSeq_five :
    childSticks swappedTreeSeq 5 =
      {brokenStick swappedTreeSeq 9, brokenStick swappedTreeSeq 11} := by
  simpa using childSticks_swappedTreeSeq (n := 5) (by omega)

/-- From node `6` onward, `swappedTreeSeq` resumes breadth-first splitting `n ↦ {2n, 2n+1}`. -/
theorem isBreadthFirstFrom_swappedTreeSeq : IsBreadthFirstFrom swappedTreeSeq 6 :=
  (isBreadthFirstFrom_def swappedTreeSeq 6).mpr fun n hn ↦ by
    have h4 : n ≠ 4 := by omega
    have h5 : n ≠ 5 := by omega
    simpa [h4, h5] using childSticks_swappedTreeSeq (by omega : 1 ≤ n)

/-- Figure 1's swapped sequence `swappedTreeSeq` is eventually greedy. -/
theorem isEventuallyGreedy_swappedTreeSeq : IsEventuallyGreedy swappedTreeSeq :=
  (isEventuallyGreedy_def swappedTreeSeq).mpr
    ⟨injective_swappedTreeSeq, 6, by omega, isBreadthFirstFrom_swappedTreeSeq⟩

/-! ### 3. Non-Greediness and Violation of the Three Optimality Bounds -/

private theorem brokenStick_swappedTreeSeq_inj {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (heq : brokenStick swappedTreeSeq m = brokenStick swappedTreeSeq n) : m = n := by
  have hvol := congrArg (fun S ↦ (MeasureTheory.volume S).toReal) heq
  rw [volume_brokenStick_swappedTreeSeq hm, volume_brokenStick_swappedTreeSeq hn] at hvol
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact absurd hvol (strictAntiOn_swappedLength hm hn hlt).ne'
  · rfl
  · exact absurd hvol (strictAntiOn_swappedLength hn hm hgt).ne

/-- `swappedTreeSeq` does not satisfy breadth-first splitting from step `1`. -/
theorem not_isBreadthFirstFrom_one_swappedTreeSeq : ¬ IsBreadthFirstFrom swappedTreeSeq 1 := by
  intro hbf
  have hbf' := (isBreadthFirstFrom_def swappedTreeSeq 1).mp hbf
  have h4 := (hbf' 4 (by omega)).symm.trans childSticks_swappedTreeSeq_four
  have h9 : brokenStick swappedTreeSeq 9 ∈
      ({brokenStick swappedTreeSeq 8, brokenStick swappedTreeSeq 10} : Finset _) := by
    rw [← h4]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h9
  rcases h9 with h98 | h910
  · exact absurd (brokenStick_swappedTreeSeq_inj (by omega) (by omega) h98) (by omega)
  · exact absurd (brokenStick_swappedTreeSeq_inj (by omega) (by omega) h910) (by omega)

/-- `swappedTreeSeq` is not a greedy stick-breaking sequence: at step `5`, the child stick `9` of
length `log₂(10 / 9)` exceeds the remaining stick `10` of length `log₂(11 / 10)`. -/
theorem not_isGreedyStickBreaking_swappedTreeSeq : ¬ IsGreedyStickBreaking swappedTreeSeq := by
  intro hg
  have hg' := (isGreedyStickBreaking_def swappedTreeSeq).mp hg
  have hinj := injective_swappedTreeSeq
  have hC9 : brokenStick swappedTreeSeq 9 ∈ childSticks swappedTreeSeq 5 := by
    rw [childSticks_swappedTreeSeq_five]; simp
  have h10_in : swappedLength 10 ∈ stickLengths swappedTreeSeq 5 := by
    rw [stickLengths_swappedTreeSeq_eq (by omega)]
    dsimp [swappedStickMultiset]
    exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr (by simp [swappedIndices]))
  have hmap : (circleSticks swappedTreeSeq 5).val.map (fun S ↦ (MeasureTheory.volume S).toReal) =
      stickLengths swappedTreeSeq 5 := by
    rw [circleSticks_def, map_volume_tupleCircleSticks (by omega)
      (fun i j h ↦ Fin.ext (hinj (by simpa using h))), ← stickLengths_def]
  obtain ⟨R10, hR10_mem, hR10_vol⟩ := Multiset.mem_map.mp (hmap.symm ▸ h10_in)
  rw [Finset.mem_val] at hR10_mem
  have hR10_ne : R10 ≠ brokenStick swappedTreeSeq 5 := by
    intro heq
    have hv := congrArg (fun S ↦ (MeasureTheory.volume S).toReal) heq
    rw [hR10_vol, volume_brokenStick_swappedTreeSeq (by omega)] at hv
    exact absurd hv (strictAntiOn_swappedLength (by omega : 1 ≤ 5) (by omega : 1 ≤ 10)
      (by omega : 5 < 10)).ne
  have hle := ((hg'.2 5 (by omega)).2 (brokenStick swappedTreeSeq 9) hC9 R10
    (Finset.mem_erase.mpr ⟨hR10_ne, hR10_mem⟩)).1
  rw [volume_brokenStick_swappedTreeSeq (by omega), hR10_vol] at hle
  exact absurd hle
    (not_le_of_gt (strictAntiOn_swappedLength (by omega : 1 ≤ 9) (by omega : 1 ≤ 10)
      (by omega : 9 < 10)))

/-- At step `5`, the shortest stick of `swappedTreeSeq` is `log₂(11 / 10)` (`< 1 / (10 * log 2)`),
so `swappedTreeSeq` violates `SatisfiesAllThreeBounds`. -/
theorem not_satisfiesAllThreeBounds_swappedTreeSeq : ¬ SatisfiesAllThreeBounds swappedTreeSeq := by
  intro ha
  have hmin5_gt := ((satisfiesAllThreeBounds_def swappedTreeSeq).mp ha 5 (by omega)).2.2
  have h10_mem : Real.logb 2 (11 / 10) ∈ stickLengths swappedTreeSeq 5 := by
    rw [stickLengths_swappedTreeSeq_eq (by omega)]
    dsimp [swappedStickMultiset]
    refine Multiset.mem_map.mpr ⟨10, Finset.mem_val.mpr (by simp [swappedIndices]), ?_⟩
    rw [swappedLength_def]; norm_num
  have hmin_le : stickMin swappedTreeSeq 5 ≤ Real.logb 2 (11 / 10) := stickMin_le_of_mem h10_mem
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_lt : Real.log (11 / 10 : ℝ) < 1 / 10 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 10) (by norm_num)]
  have hbound : (5 : ℝ) * Real.logb 2 (11 / 10) < 1 / (2 * Real.log 2) := by
    rw [Real.logb, ← mul_div_assoc,
      show 1 / (2 * Real.log 2) = (1 / 2) / Real.log 2 by rw [← div_div],
      div_lt_div_iff_of_pos_right hlog2]
    linarith
  have h5min_le : (5 : ℝ) * stickMin swappedTreeSeq 5 ≤ (5 : ℝ) * Real.logb 2 (11 / 10) := by
    linarith
  linarith

/-- `swappedTreeSeq` is not stick-length equivalent to `betSeq` (already at step `4`,
`swappedLength 4 = log₂(99 / 80) < log₂(5 / 4)`). -/
theorem not_stickLengthEquiv_betSeq_swappedTreeSeq : ¬ StickLengthEquiv swappedTreeSeq betSeq := by
  intro heq
  exact not_satisfiesAllThreeBounds_swappedTreeSeq
    ((satisfiesAllThreeBounds_def swappedTreeSeq).mpr fun n hn ↦ by
      have hlen := (stickLengthEquiv_def swappedTreeSeq betSeq).mp heq n hn
      rw [stickLengths_def, stickLengths_def] at hlen
      have hmax : stickMax swappedTreeSeq n = stickMax betSeq n := by
        rw [stickMax_def, stickMax_def]
        exact tupleStickMax_eq_of_tupleStickLengths_eq hlen
      have hmin : stickMin swappedTreeSeq n = stickMin betSeq n := by
        rw [stickMin_def, stickMin_def]
        exact tupleStickMin_eq_of_tupleStickLengths_eq hlen
      have hrat : stickRatio swappedTreeSeq n = stickRatio betSeq n := by
        rw [stickRatio_def, stickRatio_def, hmax, hmin]
      rw [hrat, hmax, hmin]
      exact (satisfiesAllThreeBounds_def betSeq).mp satisfiesAllThreeBounds_betSeq n hn)

end Papers.arxiv_2610_05067
