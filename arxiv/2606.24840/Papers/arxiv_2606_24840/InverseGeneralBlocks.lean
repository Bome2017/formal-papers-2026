module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Azenhas, "The inverse reduction map in
   the quantum Littlewood-Richardson bijection", arXiv:2606.24840,
   https://arxiv.org/abs/2606.24840v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24840.InverseSingleBlock
public import Papers.arxiv_2606_24840.SymplecticDecomposition

/-!
# General Mixed-Block Inverse Reduction (`thm:reductiexp`)

This module formalizes Theorem `\label{thm:reductiexp}` (`\eqref{i=0}`, `\eqref{i+1}`) of Olga
Azenhas, *The inverse reduction map in the quantum Littlewood-Richardson bijection*
(`arXiv:2606.24840`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Cumulative capacities & segment widths**: `mixedBlockCaps`, `mixedSuffixMinCap`,
  `mixedTildeL`, `sum_range_mixedTildeL`, `mixedSuffixMinCap_le_succ`, `mixedTildeL_eq_cumulative`,
  `mixedSegWidths`, `sum_mixedSegWidths`, `even_mem_mixedSegWidths`.
- **Explicit mixed-block expansion**: `reductiexpPool`, `reductiexpCol`,
  `reductiexpCol_eq_nil_blocks`, `thm_reductiexp`, `thm_reductiexp_decomposeCol`.
- **Concrete witnesses**: `example_reductiexp_mixed`, `example_reductiexp_no_blocks`,
  `example_reductiexp_ex_1057`.
-/

public section

namespace Papers.arxiv_2606_24840

open TauCeti Young

/-! ### 1. Cumulative block capacities, `\tilde l_{i+1}` recursion, and segment widths -/

/-- List of block capacities `d.blockCap j` indexed by `j : Fin d.blocks.length`. -/
@[expose] def mixedBlockCaps (d : SymplecticBlockDecomp) : List ℕ :=
  (List.finRange d.blocks.length).map d.blockCap

/-- Definitional formula for `mixedBlockCaps`. -/
theorem mixedBlockCaps_def (d : SymplecticBlockDecomp) :
    mixedBlockCaps d = (List.finRange d.blocks.length).map d.blockCap := rfl

/-- Length of `mixedBlockCaps d` equals `d.blocks.length`. -/
@[simp] theorem length_mixedBlockCaps (d : SymplecticBlockDecomp) :
    (mixedBlockCaps d).length = d.blocks.length := by
  simp [mixedBlockCaps]

/-- Element lookup in `mixedBlockCaps d`. -/
theorem getElem_mixedBlockCaps (d : SymplecticBlockDecomp) {j : ℕ}
    (hj : j < (mixedBlockCaps d).length) :
    (mixedBlockCaps d)[j]'hj = d.blockCap ⟨j, by simpa using hj⟩ := by
  simp [mixedBlockCaps]

/-- Suffix minimum of `mixedBlockCaps d` from index `i` onward with base `l - d.toList.length`. -/
@[expose] def mixedSuffixMinCap (d : SymplecticBlockDecomp) (l i : ℕ) : ℕ :=
  ((mixedBlockCaps d).drop i).foldr min (l - d.toList.length)

/-- Definitional formula for `mixedSuffixMinCap`. -/
theorem mixedSuffixMinCap_def (d : SymplecticBlockDecomp) (l i : ℕ) :
    mixedSuffixMinCap d l i = ((mixedBlockCaps d).drop i).foldr min (l - d.toList.length) := rfl

/-- When `i < d.blocks.length`, `mixedSuffixMinCap d l i` unfolds one step. -/
theorem mixedSuffixMinCap_eq_min_succ (d : SymplecticBlockDecomp) (l : ℕ) {i : ℕ}
    (hi : i < d.blocks.length) :
    mixedSuffixMinCap d l i = min (d.blockCap ⟨i, hi⟩) (mixedSuffixMinCap d l (i + 1)) := by
  rw [mixedSuffixMinCap_def, mixedSuffixMinCap_def]
  have hi' : i < (mixedBlockCaps d).length := by simpa using hi
  rw [← List.cons_getElem_drop_succ (h := hi')]
  simp [getElem_mixedBlockCaps]

/-- `mixedSuffixMinCap d l i` is non-decreasing in `i`. -/
theorem mixedSuffixMinCap_le_succ (d : SymplecticBlockDecomp) (l i : ℕ) :
    mixedSuffixMinCap d l i ≤ mixedSuffixMinCap d l (i + 1) := by
  by_cases hi : i < d.blocks.length
  · rw [mixedSuffixMinCap_eq_min_succ d l hi]
    exact min_le_right _ _
  · have hlen : (mixedBlockCaps d).length ≤ i := by simpa using hi
    rw [mixedSuffixMinCap_def, mixedSuffixMinCap_def, List.drop_of_length_le hlen,
      List.drop_of_length_le (Nat.le_succ_of_le hlen)]

/-- `mixedSuffixMinCap d l` is monotone in the region index. -/
theorem mixedSuffixMinCap_mono (d : SymplecticBlockDecomp) (l : ℕ) :
    Monotone (mixedSuffixMinCap d l) := by
  intro i j hij
  induction j with
  | zero => simp [Nat.le_zero.mp hij]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega)).trans (mixedSuffixMinCap_le_succ d l j)

private theorem foldr_min_le_init (xs : List ℕ) (b : ℕ) : xs.foldr min b ≤ b := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact (min_le_right x _).trans ih

/-- `mixedSuffixMinCap d l i` is bounded above by `l - d.toList.length`. -/
theorem mixedSuffixMinCap_le_sub (d : SymplecticBlockDecomp) (l i : ℕ) :
    mixedSuffixMinCap d l i ≤ l - d.toList.length :=
  foldr_min_le_init _ _

/-- At or past `d.blocks.length`, `mixedSuffixMinCap d l i` equals `l - d.toList.length`. -/
theorem mixedSuffixMinCap_of_length_le (d : SymplecticBlockDecomp) (l : ℕ) {i : ℕ}
    (hi : d.blocks.length ≤ i) :
    mixedSuffixMinCap d l i = l - d.toList.length := by
  rw [mixedSuffixMinCap_def, List.drop_of_length_le (by simpa using hi), List.foldr_nil]

/-- For `i ≤ j < d.blocks.length`, `mixedSuffixMinCap d l i ≤ d.blockCap ⟨j, hj⟩`. -/
theorem mixedSuffixMinCap_le_blockCap (d : SymplecticBlockDecomp) (l : ℕ) {i j : ℕ}
    (hi : i ≤ j) (hj : j < d.blocks.length) :
    mixedSuffixMinCap d l i ≤ d.blockCap ⟨j, hj⟩ :=
  (mixedSuffixMinCap_mono d l hi).trans
    ((mixedSuffixMinCap_eq_min_succ d l hj).symm ▸ min_le_left _ _)

/-- Cumulative insertion increment `\tilde l_{i+1}` (0-indexed by `i`) for `reductiexp`. -/
@[expose] def mixedTildeL (d : SymplecticBlockDecomp) (l i : ℕ) : ℕ :=
  if i = 0 then mixedSuffixMinCap d l 0
  else mixedSuffixMinCap d l i - mixedSuffixMinCap d l (i - 1)

/-- Definitional formula for `mixedTildeL`. -/
theorem mixedTildeL_def (d : SymplecticBlockDecomp) (l i : ℕ) :
    mixedTildeL d l i =
      if i = 0 then mixedSuffixMinCap d l 0
      else mixedSuffixMinCap d l i - mixedSuffixMinCap d l (i - 1) := rfl

/-- Telescoping partial sum of `mixedTildeL d l` over `0 .. m - 1`. -/
theorem sum_range_mixedTildeL (d : SymplecticBlockDecomp) (l m : ℕ) :
    ((List.range m).map (mixedTildeL d l)).sum =
      if m = 0 then 0 else mixedSuffixMinCap d l (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih]
    cases m with
    | zero => simp [mixedTildeL]
    | succ m' =>
      have hle := mixedSuffixMinCap_le_succ d l m'
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, mixedTildeL_def]
      omega

private theorem foldr_min_sub (xs : List ℕ) (b s : ℕ) :
    xs.foldr (fun c acc ↦ min (c - s) acc) (b - s) = xs.foldr min b - s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, ih]
    omega

/-- `mixedTildeL d l m` equals the recursive cumulative-subtraction minimum matching
`\eqref{i=0}`, `\eqref{i+1}`, and `l - t - S`. -/
theorem mixedTildeL_eq_cumulative (d : SymplecticBlockDecomp) (l m : ℕ) :
    let S := ((List.range m).map (mixedTildeL d l)).sum
    mixedTildeL d l m =
      ((mixedBlockCaps d).drop m).foldr (fun c acc ↦ min (c - S) acc)
        (l - d.toList.length - S) := by
  dsimp only
  rw [foldr_min_sub, ← mixedSuffixMinCap_def, sum_range_mixedTildeL]
  cases m with
  | zero => simp [mixedTildeL]
  | succ m' => simp [mixedTildeL]

/-- Segment width list `(l_{...})` for region `i` (`0 ≤ i ≤ d.blocks.length`). -/
@[expose] def mixedSegWidths (d : SymplecticBlockDecomp) (l i : ℕ) : List ℕ :=
  if i = 0 then wordSegLens 1 d.headWord (mixedTildeL d l 0)
  else if hi : i - 1 < d.blocks.length then
    wordSegLens (d.blocks[i - 1].start + d.blocks[i - 1].len) d.blocks[i - 1].tail
      (mixedTildeL d l i)
  else []

/-- Definitional formula for `mixedSegWidths`. -/
theorem mixedSegWidths_def (d : SymplecticBlockDecomp) (l i : ℕ) :
    mixedSegWidths d l i =
      if i = 0 then wordSegLens 1 d.headWord (mixedTildeL d l 0)
      else if hi : i - 1 < d.blocks.length then
        wordSegLens (d.blocks[i - 1].start + d.blocks[i - 1].len) d.blocks[i - 1].tail
          (mixedTildeL d l i)
      else [] := rfl

/-- For `i ≤ d.blocks.length`, the widths in `mixedSegWidths d l i` sum to `mixedTildeL d l i`. -/
theorem sum_mixedSegWidths (d : SymplecticBlockDecomp) (l : ℕ) {i : ℕ}
    (hi : i ≤ d.blocks.length) :
    (mixedSegWidths d l i).sum = mixedTildeL d l i := by
  rw [mixedSegWidths_def]
  cases i with
  | zero => simp
  | succ i' =>
    have hi' : i' < d.blocks.length := by omega
    simp [hi']

private theorem even_foldr_min {xs : List ℕ} {b : ℕ} (hxs : ∀ x ∈ xs, Even x) (hb : Even b) :
    Even (xs.foldr min b) := by
  induction xs with
  | nil => exact hb
  | cons x xs ih =>
    have hx := hxs x (by simp)
    have hrest := ih fun y hy ↦ hxs y (by simp [hy])
    rcases le_total x (xs.foldr min b) with h | h <;> [rwa [List.foldr_cons, min_eq_left h];
      rwa [List.foldr_cons, min_eq_right h]]

private theorem even_sub_nat {a b : ℕ} (ha : Even a) (hb : Even b) : Even (a - b) := by
  rcases ha with ⟨k, _⟩
  rcases hb with ⟨m, _⟩
  exact ⟨k - m, by omega⟩

private theorem even_mixedSuffixMinCap {d : SymplecticBlockDecomp} (hd : d.IsCanonical)
    (hsym : IsSymplecticCol d.toList) {l : ℕ} (heven : Even (l - d.toList.length)) (i : ℕ) :
    Even (mixedSuffixMinCap d l i) := by
  rw [mixedSuffixMinCap_def]
  refine even_foldr_min (fun c hc ↦ ?_) heven
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop hc)
  exact (d.blockCap_spec hd hsym j).2

/-- Every `mixedTildeL d l i` is even under canonical symplectic hypotheses. -/
theorem even_mixedTildeL {d : SymplecticBlockDecomp} (hd : d.IsCanonical)
    (hsym : IsSymplecticCol d.toList) {l : ℕ} (heven : Even (l - d.toList.length)) (i : ℕ) :
    Even (mixedTildeL d l i) := by
  rw [mixedTildeL_def]
  split_ifs
  · exact even_mixedSuffixMinCap hd hsym heven 0
  · exact even_sub_nat (even_mixedSuffixMinCap hd hsym heven i)
      (even_mixedSuffixMinCap hd hsym heven (i - 1))

private theorem mem_toList_of_mem_tail {d : SymplecticBlockDecomp} {j : ℕ}
    (hj : j < d.blocks.length) {w : ℕ} (hw : w ∈ d.blocks[j].tail) :
    w ∈ d.toList := by
  rw [SymplecticBlockDecomp.toList_def, List.mem_append, List.mem_flatten]
  exact Or.inr ⟨d.blocks[j].toList, List.mem_map.mpr ⟨d.blocks[j], List.getElem_mem hj, rfl⟩,
    by rw [PairedBlock.toList_def, List.mem_append]; exact Or.inr hw⟩

/-- Every segment width in `mixedSegWidths d l i` is even under canonical symplectic
hypotheses. -/
theorem even_mem_mixedSegWidths {d : SymplecticBlockDecomp} (hd : d.IsCanonical)
    (hsym : IsSymplecticCol d.toList) {l : ℕ} (heven : Even (l - d.toList.length)) (i : ℕ) :
    ∀ w ∈ mixedSegWidths d l i, Even w := by
  rw [mixedSegWidths_def]
  split_ifs with h0 hi
  · refine even_mem_wordSegLens (by decide : ¬ Even 1) (fun w hw ↦ ?_)
      (even_mixedTildeL hd hsym heven 0)
    exact hd.2.1 w (by rw [SymplecticBlockDecomp.toList_def, List.mem_append]; exact Or.inl hw)
  · have hblk := hd.2.2.2.1 d.blocks[i - 1] (List.getElem_mem hi)
    have hodd : ¬ Even (d.blocks[i - 1].start + d.blocks[i - 1].len) := by
      rcases hblk.2.1 with ⟨k, hk⟩
      intro ⟨m, hm⟩
      exact hblk.1 ⟨m - k, by omega⟩
    refine even_mem_wordSegLens hodd (fun w hw ↦ ?_) (even_mixedTildeL hd hsym heven i)
    exact hd.2.1 w (mem_toList_of_mem_tail hi hw)
  · simp

/-! ### 2. Explicit mixed-block expanded pool and column (`reductiexpPool`, `reductiexpCol`) -/

/-- Explicit list of inserted free entries `rem(T)` in `Theorem thm:reductiexp`. -/
@[expose] def reductiexpPool (d : SymplecticBlockDecomp) (l : ℕ) : List ℕ :=
  wordPoolTake 1 d.headWord (mixedTildeL d l 0) ++
    ((List.finRange d.blocks.length).flatMap fun j ↦
      wordPoolTake (d.blocks[j.1].start + d.blocks[j.1].len) d.blocks[j.1].tail
        (mixedTildeL d l (j.1 + 1)))

/-- Definitional formula for `reductiexpPool`. -/
theorem reductiexpPool_def (d : SymplecticBlockDecomp) (l : ℕ) :
    reductiexpPool d l =
      wordPoolTake 1 d.headWord (mixedTildeL d l 0) ++
        ((List.finRange d.blocks.length).flatMap fun j ↦
          wordPoolTake (d.blocks[j.1].start + d.blocks[j.1].len) d.blocks[j.1].tail
            (mixedTildeL d l (j.1 + 1))) := rfl

/-- Explicit expanded column `T` in `Theorem thm:reductiexp`. -/
@[expose] def reductiexpCol (d : SymplecticBlockDecomp) (l : ℕ) : List ℕ :=
  wordExpand 1 d.headWord (mixedTildeL d l 0) ++
    ((List.finRange d.blocks.length).flatMap fun j ↦
      List.range' d.blocks[j.1].start d.blocks[j.1].len ++
        wordExpand (d.blocks[j.1].start + d.blocks[j.1].len) d.blocks[j.1].tail
          (mixedTildeL d l (j.1 + 1)))

/-- Definitional formula for `reductiexpCol`. -/
theorem reductiexpCol_def (d : SymplecticBlockDecomp) (l : ℕ) :
    reductiexpCol d l =
      wordExpand 1 d.headWord (mixedTildeL d l 0) ++
        ((List.finRange d.blocks.length).flatMap fun j ↦
          List.range' d.blocks[j.1].start d.blocks[j.1].len ++
            wordExpand (d.blocks[j.1].start + d.blocks[j.1].len) d.blocks[j.1].tail
              (mixedTildeL d l (j.1 + 1))) := rfl

/-- When `d.blocks = []`, `reductiexpCol d l` matches `wordExpand 1 d.headWord
(l - d.headWord.length)`. -/
theorem reductiexpCol_eq_nil_blocks (d : SymplecticBlockDecomp) (l : ℕ) (h : d.blocks = []) :
    reductiexpCol d l = wordExpand 1 d.headWord (l - d.headWord.length) := by
  have hlen : d.blocks.length = 0 := by simp [h]
  have hto : d.toList = d.headWord := by simp [SymplecticBlockDecomp.toList_def, h]
  have hcaps : mixedBlockCaps d = [] := by simp [mixedBlockCaps_def, hlen]
  simp [reductiexpCol_def, hlen, mixedTildeL_def, mixedSuffixMinCap_def, hcaps, hto]

/-! ### 3. Region decomposition, capacity alignment, and greedy-pool splitting -/

private def regBase (d : SymplecticBlockDecomp) : ℕ → ℕ
  | 0 => 0
  | r + 1 => match d.blocks[r]? with
    | some blk => blk.start + blk.len - 1
    | none => 0

private def regBound (d : SymplecticBlockDecomp) (n i : ℕ) : ℕ :=
  match d.blocks[i]? with
  | some blk => blk.start - 1
  | none => 2 * n

private def regWord (d : SymplecticBlockDecomp) : ℕ → List ℕ
  | 0 => d.headWord
  | r + 1 => match d.blocks[r]? with
    | some blk => blk.tail
    | none => []

private def regCut (d : SymplecticBlockDecomp) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => regBound d n r + 1

private theorem regBase_succ {d : SymplecticBlockDecomp} {r : ℕ} (hr : r < d.blocks.length) :
    regBase d (r + 1) = d.blocks[r].start + d.blocks[r].len - 1 := by
  simp [regBase, List.getElem?_eq_getElem hr]

private theorem regBound_lt {d : SymplecticBlockDecomp} (n : ℕ) {i : ℕ}
    (hi : i < d.blocks.length) :
    regBound d n i = d.blocks[i].start - 1 := by
  simp [regBound, List.getElem?_eq_getElem hi]

private theorem regBound_ge {d : SymplecticBlockDecomp} (n : ℕ) {i : ℕ}
    (hi : d.blocks.length ≤ i) :
    regBound d n i = 2 * n := by
  simp [regBound, List.getElem?_eq_none hi]

private theorem regWord_succ {d : SymplecticBlockDecomp} {r : ℕ} (hr : r < d.blocks.length) :
    regWord d (r + 1) = d.blocks[r].tail := by
  simp [regWord, List.getElem?_eq_getElem hr]

private theorem regCut_succ_lt {d : SymplecticBlockDecomp} {n r : ℕ} (hd : d.IsCanonical)
    (hr : r < d.blocks.length) :
    regCut d n (r + 1) = d.blocks[r].start := by
  have h1 := hd.2.2.2.1 d.blocks[r] (List.getElem_mem hr)
  have hpos : 1 ≤ d.blocks[r].start := Nat.pos_of_ne_zero fun h0 ↦ h1.1 (h0 ▸ Even.zero)
  rw [regCut, regBound_lt n hr]; omega

private theorem regWord_sublist (d : SymplecticBlockDecomp) (i : ℕ) :
    (regWord d i).Sublist d.toList := by
  cases i with
  | zero => exact List.sublist_append_left _ _
  | succ r =>
    by_cases hr : r < d.blocks.length
    · rw [regWord_succ hr, SymplecticBlockDecomp.toList_def]
      refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
      have hsplit : d.blocks = d.blocks.take r ++ d.blocks[r] :: d.blocks.drop (r + 1) := by
        rw [← List.drop_eq_getElem_cons hr, List.take_append_drop]
      conv_rhs => rw [hsplit, List.map_append, List.flatten_append, List.map_cons,
        List.flatten_cons]
      exact (List.sublist_append_right _ _ |>.trans
        (List.sublist_append_left _ _)).trans (List.sublist_append_right _ _)
    · simp [regWord, List.getElem?_eq_none (Nat.le_of_not_lt hr)]

private theorem noOddEvenPair_regWord {d : SymplecticBlockDecomp} (hd : d.IsCanonical) (i : ℕ) :
    NoOddEvenPair (regWord d i) := by
  cases i with
  | zero => exact noOddEvenPair_headWord_of_isCanonical hd
  | succ r =>
    by_cases hr : r < d.blocks.length
    · rw [regWord_succ hr]
      exact noOddEvenPair_tail_of_isCanonical hd (List.getElem_mem hr)
    · simp [regWord, List.getElem?_eq_none (Nat.le_of_not_lt hr)]

private theorem pairwise_cons_le {a : ℕ} {l : List ℕ} (hl : (a :: l).Pairwise (· < ·)) :
    ∀ x ∈ a :: l, a ≤ x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact le_rfl
  · exact ((List.pairwise_cons.mp hl).1 x hx').le

private theorem pairwise_append_singleton_le {u : List ℕ} {e : ℕ}
    (hu : (u ++ [e]).Pairwise (· < ·)) :
    ∀ x ∈ u ++ [e], x ≤ e := by
  intro x hx
  rcases List.mem_append.mp hx with hx' | hx'
  · exact ((List.pairwise_append.mp hu).2.2 x hx' e (by simp)).le
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'; exact hx'.le

private theorem reg_toList_decomp {d : SymplecticBlockDecomp} {n : ℕ} (hd : d.IsCanonical)
    (hbnd : ∀ x ∈ d.toList, 1 ≤ x ∧ x ≤ 2 * n) {i : ℕ} (hi : i ≤ d.blocks.length) :
    Even (regBase d i) ∧ Even (regBound d n i) ∧
    regBase d i ≤ regBound d n i ∧ regBound d n i ≤ 2 * n ∧
    (∀ w ∈ regWord d i, regBase d i < w ∧ w ≤ regBound d n i) ∧
    (∀ z, regBase d i < z → z ≤ regBound d n i → (z ∈ d.toList ↔ z ∈ regWord d i)) := by
  have hev_bnd : Even (regBound d n i) := by
    by_cases hik : i < d.blocks.length
    · rw [regBound_lt n hik]
      have hodd := (hd.2.2.2.1 d.blocks[i] (List.getElem_mem hik)).1
      rcases Nat.even_or_odd d.blocks[i].start with he | ⟨k, hk⟩
      · exact absurd he hodd
      · exact ⟨k, by omega⟩
    · rw [regBound_ge n (Nat.le_of_not_lt hik)]
      exact even_two_mul n
  have hbnd_le : regBound d n i ≤ 2 * n := by
    by_cases hik : i < d.blocks.length
    · rw [regBound_lt n hik]
      obtain ⟨hlt, hget⟩ := d.getElem_toList_prefixLen hik
        (by have := (hd.2.2.2.1 d.blocks[i] (List.getElem_mem hik)).2.2.1; omega :
          0 < d.blocks[i].len)
      have hmem : d.blocks[i].start ∈ d.toList :=
        (by simpa [Nat.add_zero] using hget) ▸ List.getElem_mem hlt
      exact (hbnd _ hmem).2.trans' (Nat.sub_le _ _)
    · rw [regBound_ge n (Nat.le_of_not_lt hik)]
  have hsuff_cons : ∀ (k : ℕ) (hk : k < d.blocks.length),
      ∃ rest, ((d.blocks.drop k).map PairedBlock.toList).flatten =
        d.blocks[k].start :: rest := by
    intro k hk
    have hlen2 := (hd.2.2.2.1 d.blocks[k] (List.getElem_mem hk)).2.2.1
    rw [List.drop_eq_getElem_cons hk, List.map_cons, List.flatten_cons,
      PairedBlock.toList_def, show d.blocks[k].len = (d.blocks[k].len - 1) + 1 by omega,
      List.range'_succ]
    exact ⟨_, rfl⟩
  cases i with
  | zero =>
    rw [regBase]
    refine ⟨Even.zero, hev_bnd, Nat.zero_le _, hbnd_le, ?_⟩
    by_cases hk : 0 < d.blocks.length
    · obtain ⟨rest, hrest⟩ := hsuff_cons 0 hk
      rw [List.drop_zero] at hrest
      have hto : d.toList = d.headWord ++ (d.blocks[0].start :: rest) := by
        rw [SymplecticBlockDecomp.toList_def, hrest]
      have hpair : (d.headWord ++ (d.blocks[0].start :: rest)).Pairwise (· < ·) := by
        simpa [hto] using hd.1
      rw [regBound_lt n hk, regWord]
      refine ⟨fun w hw ↦ ⟨(hbnd w (by rw [hto, List.mem_append]; exact Or.inl hw)).1, ?_⟩,
        fun z _ hz2 ↦ ?_⟩
      · have hlt := (List.pairwise_append.mp hpair).2.2 w hw d.blocks[0].start (by simp)
        omega
      · rw [hto, List.mem_append]
        exact ⟨fun h ↦ h.elim id fun hr ↦ by
          have := pairwise_cons_le (List.pairwise_append.mp hpair).2.1 z hr; omega, Or.inl⟩
    · have hnil : d.blocks = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hto : d.toList = d.headWord := by simp [SymplecticBlockDecomp.toList_def, hnil]
      rw [regBound_ge n (by omega), regWord]
      rw [hto] at hbnd
      exact ⟨fun w hw ↦ hbnd w hw, fun _ _ _ ↦ by rw [hto]⟩
  | succ r =>
    have hr : r < d.blocks.length := by omega
    have hblk := hd.2.2.2.1 d.blocks[r] (List.getElem_mem hr)
    have hodd : ¬ Even d.blocks[r].start := hblk.1
    have hlen_ev : Even d.blocks[r].len := hblk.2.1
    have hlen2 : 2 ≤ d.blocks[r].len := hblk.2.2.1
    have hev_base : Even (regBase d (r + 1)) := by
      rw [regBase_succ hr]
      rcases hlen_ev with ⟨m, hm⟩
      rcases Nat.even_or_odd d.blocks[r].start with he | ⟨k, hk⟩
      · exact absurd he hodd
      · exact ⟨k + m, by omega⟩
    have hblocks_split :
        d.blocks = d.blocks.take r ++ d.blocks[r] :: d.blocks.drop (r + 1) := by
      rw [← List.drop_eq_getElem_cons hr, List.take_append_drop]
    let u := d.headWord ++ ((d.blocks.take r).map PairedBlock.toList).flatten ++
      List.range' d.blocks[r].start (d.blocks[r].len - 1)
    let v := ((d.blocks.drop (r + 1)).map PairedBlock.toList).flatten
    have hrange_split : List.range' d.blocks[r].start d.blocks[r].len =
        List.range' d.blocks[r].start (d.blocks[r].len - 1) ++ [regBase d (r + 1)] := by
      rw [regBase_succ hr, show d.blocks[r].len = (d.blocks[r].len - 1) + 1 by omega,
        List.range'_concat, Nat.one_mul]
      congr 2
    have hto : d.toList = (u ++ [regBase d (r + 1)]) ++ (d.blocks[r].tail ++ v) := by
      rw [SymplecticBlockDecomp.toList_def]
      conv_lhs => rw [hblocks_split, List.map_append, List.flatten_append, List.map_cons,
        List.flatten_cons, PairedBlock.toList_def, hrange_split]
      simp only [u, v, List.append_assoc]
    have hpair : ((u ++ [regBase d (r + 1)]) ++ (d.blocks[r].tail ++ v)).Pairwise (· < ·) := by
      simpa [hto] using hd.1
    have hu_le : ∀ x ∈ u ++ [regBase d (r + 1)], x ≤ regBase d (r + 1) :=
      pairwise_append_singleton_le (List.pairwise_append.mp hpair).1
    have hw_gt : ∀ w ∈ d.blocks[r].tail ++ v, regBase d (r + 1) < w := fun w hw ↦
      (List.pairwise_append.mp hpair).2.2 (regBase d (r + 1)) (by simp) w hw
    rw [regWord_succ hr]
    by_cases hr1 : r + 1 < d.blocks.length
    · obtain ⟨rest, hrest⟩ := hsuff_cons (r + 1) hr1
      have htv : (d.blocks[r].tail ++ (d.blocks[r + 1].start :: rest)).Pairwise (· < ·) := by
        simpa [v, hrest] using (List.pairwise_append.mp hpair).2.1
      have hbase_lt : regBase d (r + 1) < d.blocks[r + 1].start :=
        hw_gt _ (by simp [v, hrest])
      refine ⟨hev_base, hev_bnd, by rw [regBound_lt n hr1]; omega, hbnd_le, fun w hw ↦ ?_,
        fun z hz1 hz2 ↦ ?_⟩
      · rw [regBound_lt n hr1]
        refine ⟨hw_gt w (List.mem_append_left v hw), ?_⟩
        have hlt := (List.pairwise_append.mp htv).2.2 w hw d.blocks[r + 1].start (by simp)
        omega
      · rw [regBound_lt n hr1] at hz2
        rw [hto]
        dsimp only [v]
        rw [hrest]
        refine ⟨fun h ↦ ?_, fun hw ↦ List.mem_append_right _ (List.mem_append_left _ hw)⟩
        rcases List.mem_append.mp h with hu | htv_mem
        · exact absurd hz1 (not_lt_of_ge (hu_le z hu))
        · rcases List.mem_append.mp htv_mem with hw | hvr
          · exact hw
          · have := pairwise_cons_le (List.pairwise_append.mp htv).2.1 z hvr
            omega
    · have hv_nil : v = [] := by
        simp [v, List.drop_of_length_le (Nat.le_of_not_lt hr1)]
      have hbase_mem : regBase d (r + 1) ∈ d.toList := by
        rw [hto]; simp
      refine ⟨hev_base, hev_bnd, ?_, hbnd_le, fun w hw ↦ ?_, fun z hz1 _ ↦ ?_⟩
      · rw [regBound_ge n (Nat.le_of_not_lt hr1)]; exact (hbnd _ hbase_mem).2
      · rw [regBound_ge n (Nat.le_of_not_lt hr1)]
        exact ⟨hw_gt w (List.mem_append_left v hw), (hbnd w (by rw [hto]; simp [hw])).2⟩
      · rw [hto, hv_nil, List.append_nil, List.mem_append]
        exact ⟨fun h ↦ h.elim (fun hu ↦ absurd hz1 (not_lt_of_ge (hu_le z hu))) id, Or.inr⟩

private theorem foldl_ite_eq_foldl_filter {α β : Type*} (p : α → Bool) (g : β → α → β)
    (l : List α) (init : β) :
    l.foldl (fun acc x ↦ if p x then g acc x else acc) init = (l.filter p).foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    cases hpx : p x
    · simp [hpx, ih]
    · simp [hpx, ih]

private theorem finRange_filter_ge (k i : ℕ) :
    (List.finRange k).filter (fun j ↦ decide (i ≤ j.1)) = (List.finRange k).drop i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ]
    cases i with
    | zero =>
      rw [List.filter_cons_of_pos (by simp), List.drop_zero, List.filter_map,
        List.filter_eq_self.mpr (fun j _ ↦ by simp)]
    | succ i' =>
      rw [List.filter_cons_of_neg (by simp), List.filter_map, List.drop_succ_cons]
      have hfn : ((fun j : Fin (k + 1) ↦ decide (i' + 1 ≤ j.1)) ∘ Fin.succ) =
          (fun j : Fin k ↦ decide (i' ≤ j.1)) := by
        funext j; simp
      rw [hfn, ih i', List.map_drop]

private theorem foldl_min_eq_foldr_min (xs : List ℕ) (init : ℕ) :
    xs.foldl min init = xs.foldr min init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, List.foldr_cons, ih]
    clear ih
    induction xs with
    | nil => exact min_comm init x
    | cons y ys ihy => simp only [List.foldr_cons, ihy, min_left_comm]

private theorem capAt_eq_mixedSuffixMinCap {d : SymplecticBlockDecomp} {a : List ℕ} {n l i u : ℕ}
    (hd : d.IsCanonical) (hd_eq : d = decomposeCol a) (hd_to : d.toList = a)
    (hi : i ≤ d.blocks.length) (hu1 : regBase d i < u) (hu2 : u ≤ regBound d n i) :
    capAt a l u = mixedSuffixMinCap d l i := by
  rcases hd_eq with rfl
  have hiff : ∀ j : Fin (decomposeCol a).blocks.length,
      u < (decomposeCol a).blocks[j.1].start ↔ i ≤ j.1 := by
    intro j
    constructor
    · intro hlt
      by_contra hji
      have hj_lt : j.1 < i := Nat.lt_of_not_ge hji
      rcases i with _ | r
      · omega
      · have hr : r < (decomposeCol a).blocks.length := by omega
        have hlen_j := (hd.2.2.2.1 (decomposeCol a).blocks[j.1] (List.getElem_mem j.isLt)).2.2.1
        have hlen_r := (hd.2.2.2.1 (decomposeCol a).blocks[r] (List.getElem_mem hr)).2.2.1
        have hend : (decomposeCol a).blocks[j.1].start + (decomposeCol a).blocks[j.1].len ≤
            (decomposeCol a).blocks[r].start + (decomposeCol a).blocks[r].len := by
          rcases Nat.eq_or_lt_of_le (show j.1 ≤ r by omega) with heq | hlt'
          · subst heq; exact le_rfl
          · exact (block_end_le_next_start hd hlt' hr).trans (by omega)
        rw [regBase_succ hr] at hu1
        omega
    · intro hij
      have hik : i < (decomposeCol a).blocks.length := lt_of_le_of_lt hij j.isLt
      have hstart : (decomposeCol a).blocks[i].start ≤ (decomposeCol a).blocks[j.1].start := by
        rcases eq_or_lt_of_le hij with heq | hlt
        · subst heq; exact le_rfl
        · exact (block_start_strictMono hd hlt j.isLt).le
      have hpos : 1 ≤ (decomposeCol a).blocks[i].start := Nat.pos_of_ne_zero fun h0 ↦
        (hd.2.2.2.1 (decomposeCol a).blocks[i] (List.getElem_mem hik)).1 (h0 ▸ Even.zero)
      rw [regBound_lt n hik] at hu2
      omega
  rw [capAt_def]
  dsimp only
  rw [show a.length = (decomposeCol a).toList.length by rw [hd_to]]
  have hfold :
      (List.finRange (decomposeCol a).blocks.length).foldl
        (fun acc j ↦ if u < (decomposeCol a).blocks[j.1].start then
          min acc ((decomposeCol a).blockCap j) else acc)
        (l - (decomposeCol a).toList.length) =
      (List.finRange (decomposeCol a).blocks.length).foldl
        (fun acc j ↦ if decide (i ≤ j.1) then min acc ((decomposeCol a).blockCap j) else acc)
        (l - (decomposeCol a).toList.length) := by
    congr 1; funext acc j; simp [hiff j]
  rw [hfold, foldl_ite_eq_foldl_filter, finRange_filter_ge, ← List.foldl_map, List.map_drop,
    ← mixedBlockCaps_def, foldl_min_eq_foldr_min, ← mixedSuffixMinCap_def]

private theorem prefixLen_succ (d : SymplecticBlockDecomp) {m : ℕ} (hm : m < d.blocks.length) :
    d.prefixLen (m + 1) = d.prefixLen m + d.blocks[m].len + d.blocks[m].tail.length := by
  rw [SymplecticBlockDecomp.prefixLen_def, SymplecticBlockDecomp.prefixLen_def,
    List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton, PairedBlock.length_def]
  omega

private theorem length_toList_eq_prefixLen_last (d : SymplecticBlockDecomp) {m : ℕ}
    (hm : m + 1 = d.blocks.length) :
    d.toList.length = d.prefixLen m + d.blocks[m].len + d.blocks[m].tail.length := by
  rw [← prefixLen_succ d (by omega), SymplecticBlockDecomp.prefixLen_def,
    show m + 1 = d.blocks.length from hm, List.take_length, SymplecticBlockDecomp.toList_def,
    List.length_append, List.length_flatten, List.map_map]
  congr 2
  exact List.map_congr_left fun blk _ ↦ blk.length_toList

private theorem mixedTildeL_le_region_cap {d : SymplecticBlockDecomp} {n l t i : ℕ}
    (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l)) (hd : d.IsCanonical)
    (hsym : IsSymplecticCol d.toList) (hlen : d.toList.length = t)
    (hi : i ≤ d.blocks.length) :
    mixedTildeL d l i ≤ regBound d n i - regBase d i - 2 * (regWord d i).length := by
  have htn : t ≤ 2 * n - l := (le_min_iff.mp ht).2
  cases i with
  | zero =>
    rw [mixedTildeL_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), regBase, regWord]
    by_cases hpos : 0 < d.blocks.length
    · have hcap0 := mixedSuffixMinCap_le_blockCap d l (Nat.zero_le 0) hpos
      have hspec0 := (d.blockCap_spec hd hsym ⟨0, hpos⟩).1
      dsimp only at hspec0
      have hpref0 : d.prefixLen 0 = d.headWord.length := by
        simp [SymplecticBlockDecomp.prefixLen_def]
      rw [regBound_lt n hpos]
      omega
    · have hnil : d.blocks = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hto : d.toList = d.headWord := by simp [SymplecticBlockDecomp.toList_def, hnil]
      rw [mixedSuffixMinCap_of_length_le d l (by omega), hto, regBound_ge n (by omega)]
      rw [hto] at hlen
      omega
  | succ m =>
    have hm : m < d.blocks.length := by omega
    have hspec_m := (d.blockCap_spec hd hsym ⟨m, hm⟩).1
    dsimp only at hspec_m
    rw [mixedTildeL_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
      Nat.add_sub_cancel, mixedSuffixMinCap_eq_min_succ d l hm]
    by_cases hm1 : m + 1 < d.blocks.length
    · rcases le_total (d.blockCap ⟨m, hm⟩) (mixedSuffixMinCap d l (m + 1)) with hle | hle
      · rw [min_eq_left hle]
        have hcap1 := mixedSuffixMinCap_le_blockCap d l le_rfl hm1
        have hspec1 := (d.blockCap_spec hd hsym ⟨m + 1, hm1⟩).1
        dsimp only at hspec1
        have hpref1 := prefixLen_succ d hm
        rw [regBound_lt n hm1, regBase_succ hm, regWord_succ hm]
        omega
      · rw [min_eq_right hle, Nat.sub_self]
        exact Nat.zero_le _
    · have hm_eq : m + 1 = d.blocks.length := by omega
      rw [mixedSuffixMinCap_of_length_le d l (by omega)]
      rcases le_total (d.blockCap ⟨m, hm⟩) (l - d.toList.length) with hle | hle
      · rw [min_eq_left hle]
        have htot := length_toList_eq_prefixLen_last d hm_eq
        rw [regBound_ge n (by omega), regBase_succ hm, regWord_succ hm]
        omega
      · rw [min_eq_right hle, Nat.sub_self]
        exact Nat.zero_le _

private def psI (d : SymplecticBlockDecomp) (n : ℕ) (a : List ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  (freePoolPairs n a).filter fun q ↦ decide (regBase d i < q.1 ∧ q.1 ≤ regBound d n i)

private def psSuffix (d : SymplecticBlockDecomp) (n : ℕ) (a : List ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  (freePoolPairs n a).filter fun q ↦ decide (regCut d n i ≤ q.1)

private theorem psSuffix_zero (d : SymplecticBlockDecomp) (n : ℕ) (a : List ℕ) :
    psSuffix d n a 0 = freePoolPairs n a := by
  simp [psSuffix, regCut]

private theorem psSuffix_end (d : SymplecticBlockDecomp) (n : ℕ) (a : List ℕ) :
    psSuffix d n a (d.blocks.length + 1) = [] := by
  rw [psSuffix, List.filter_eq_nil_iff]
  intro q hq
  have hspec := mem_freePoolPairs_spec hq
  rw [regCut, regBound_ge n le_rfl, decide_eq_true_eq]
  omega

private theorem psSuffix_split {d : SymplecticBlockDecomp} {a : List ℕ} {n i : ℕ}
    (hd : d.IsCanonical) (hd_to : d.toList = a) (hbnd : ∀ x ∈ a, 1 ≤ x ∧ x ≤ 2 * n)
    (hi : i ≤ d.blocks.length) :
    psSuffix d n a i = psI d n a i ++ psSuffix d n a (i + 1) := by
  have hpair : ((psSuffix d n a i).map Prod.fst).Pairwise (· < ·) :=
    (pairwise_fst_lt_freePoolPairs n a).sublist (List.Sublist.map _ List.filter_sublist)
  have hsp := list_eq_filter_lt_append_ge Prod.fst (regCut d n (i + 1)) hpair
  rw [hsp]
  congr 1
  · rw [psSuffix, List.filter_filter, psI]
    refine List.filter_congr fun q hq ↦ ?_
    have hqf := mem_freePoolPairs_spec hq
    have hq_na : q.1 ∉ a := (mem_freePool_iff.mp hqf.2.2.2.2.2.1).2.2.1
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    cases i with
    | zero =>
      rw [regCut, regCut, regBase]
      have h1 : 1 ≤ q.1 := hqf.2.2.2.1
      omega
    | succ r =>
      have hr : r < d.blocks.length := by omega
      rw [regCut, regCut_succ_lt hd hr, regBase_succ hr]
      have hblk := hd.2.2.2.1 d.blocks[r] (List.getElem_mem hr)
      have hlen2 : 2 ≤ d.blocks[r].len := hblk.2.2.1
      have hsub : ∀ z ∈ List.range' d.blocks[r].start d.blocks[r].len, z ∈ a := by
        intro z hz
        rcases List.mem_range'.mp hz with ⟨c, hc, hzc⟩
        simp only [Nat.one_mul] at hzc
        subst hzc
        obtain ⟨hlt, hget⟩ := d.getElem_toList_prefixLen hr hc
        exact (by simpa [hd_to] using hget) ▸ List.getElem_mem (by simpa [hd_to] using hlt)
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, by omega⟩
        by_contra! hle
        exact hq_na (hsub q.1 (List.mem_range'.mpr ⟨q.1 - d.blocks[r].start, by omega, by omega⟩))
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, by omega⟩
  · rw [psSuffix, List.filter_filter, psSuffix]
    refine List.filter_congr fun q hq ↦ ?_
    have hcut_le : regCut d n i ≤ regCut d n (i + 1) := by
      cases i with
      | zero => rw [regCut]; exact Nat.zero_le _
      | succ r =>
        have hr : r < d.blocks.length := by omega
        rw [regCut_succ_lt hd hr, regCut]
        rcases lt_or_ge (r + 1) d.blocks.length with hr1 | hr1
        · rw [regBound_lt n hr1]
          have := (block_start_strictMono hd (by omega : r < r + 1) hr1).le
          have hpos : 1 ≤ d.blocks[r + 1].start := Nat.pos_of_ne_zero fun h0 ↦
            (hd.2.2.2.1 d.blocks[r + 1] (List.getElem_mem hr1)).1 (h0 ▸ Even.zero)
          omega
        · rw [regBound_ge n hr1]
          obtain ⟨hlt, hget⟩ := d.getElem_toList_prefixLen hr
            (by have := (hd.2.2.2.1 d.blocks[r] (List.getElem_mem hr)).2.2.1; omega :
              0 < d.blocks[r].len)
          have hmem : d.blocks[r].start ∈ a :=
            (by simpa [hd_to, Nat.add_zero] using hget) ▸
              List.getElem_mem (by simpa [hd_to] using hlt)
          have := (hbnd _ hmem).2
          omega
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, hcut_le.trans h1⟩⟩

/-! ### 4. Main general mixed-block inverse reduction theorem (`thm:reductiexp`) -/

private theorem reg_Ioc_spec {n l t : ℕ} {a : List ℕ} {d : SymplecticBlockDecomp}
    (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l)) (heven : Even (l - t))
    (hd : d.IsCanonical) (hd_eq : d = decomposeCol a) (hd_to : d.toList = a)
    (hsym : IsSymplecticCol a) (hbnd : ∀ x ∈ a, 1 ≤ x ∧ x ≤ 2 * n) (hlen : a.length = t)
    {i : ℕ} (hi : i ≤ d.blocks.length) :
    let acc := ((List.range i).map (mixedTildeL d l)).sum
    let cap := mixedTildeL d l i
    2 * (greedyPickPairs (capAt a l) (psI d n a i) acc).length = cap ∧
    (greedyPickPairs (capAt a l) (psI d n a i) acc).flatMap (fun q ↦ [q.1, q.2]) =
      wordPoolTake (regBase d i + 1) (regWord d i) cap ∧
    (wordExpand (regBase d i + 1) (regWord d i) cap).Pairwise (· < ·) ∧
    (∀ z : ℕ, z ∈ wordExpand (regBase d i + 1) (regWord d i) cap ↔
      z ∈ regWord d i ∨ z ∈ wordPoolTake (regBase d i + 1) (regWord d i) cap) ∧
    (∀ z ∈ wordExpand (regBase d i + 1) (regWord d i) cap,
      regBase d i + 1 ≤ z ∧ z ≤ regBound d n i) := by
  intro acc cap
  have hd_bnd : ∀ x ∈ d.toList, 1 ≤ x ∧ x ≤ 2 * n := fun x hx ↦ hbnd x (hd_to ▸ hx)
  have hsym_d : IsSymplecticCol d.toList := hd_to.symm ▸ hsym
  have hev_d : Even (l - d.toList.length) := by rwa [hd_to, hlen]
  obtain ⟨hbase_ev, hbound_ev, hbb, hbn, hwbnd, hiff⟩ := reg_toList_decomp hd hd_bnd hi
  have hacc_ev : Even acc := by
    dsimp only [acc]
    rw [sum_range_mixedTildeL]
    split_ifs
    · exact Even.zero
    · exact even_mixedSuffixMinCap hd hsym_d hev_d (i - 1)
  have hcap_ev : Even cap := even_mixedTildeL hd hsym_d hev_d i
  have hcap_le : cap ≤ regBound d n i - regBase d i - 2 * (regWord d i).length :=
    mixedTildeL_le_region_cap hl ht hd hsym_d (by rw [hd_to, hlen]) hi
  have hconst : ∀ q ∈ freePoolPairs n a, regBase d i < q.1 → q.1 ≤ regBound d n i →
      capAt a l q.1 = acc + cap := by
    intro q _ hq1 hq2
    rw [capAt_eq_mixedSuffixMinCap hd hd_eq hd_to hi hq1 hq2]
    dsimp only [acc, cap]
    rw [sum_range_mixedTildeL, mixedTildeL_def]
    cases i with
    | zero => simp
    | succ i' =>
      have hle := mixedSuffixMinCap_le_succ d l i'
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      omega
  exact freePoolPairs_Ioc_spec hbase_ev hbound_ev hbb hbn (hd.1.sublist (regWord_sublist d i))
    (noOddEvenPair_regWord hd i) hwbnd (fun z hz1 hz2 ↦ by rw [← hd_to]; exact hiff z hz1 hz2)
    hacc_ev hcap_ev hcap_le hconst

private theorem flatMap_flatMap_local {α β γ : Type*} (l : List α) (f : α → List β)
    (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap fun x ↦ (f x).flatMap g := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]

private theorem expPool_eq_reductiexpPool {n l t : ℕ} {a : List ℕ} {d : SymplecticBlockDecomp}
    (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l)) (heven : Even (l - t))
    (hd : d.IsCanonical) (hd_eq : d = decomposeCol a) (hd_to : d.toList = a)
    (hsym : IsSymplecticCol a) (hbnd : ∀ x ∈ a, 1 ≤ x ∧ x ≤ 2 * n) (hlen : a.length = t) :
    expPool n l a = reductiexpPool d l := by
  have hpref : ∀ m, m ≤ d.blocks.length + 1 →
      expPoolPairs n l a =
        ((List.range m).flatMap fun i ↦
          greedyPickPairs (capAt a l) (psI d n a i)
            ((List.range i).map (mixedTildeL d l) |>.sum)) ++
        greedyPickPairs (capAt a l) (psSuffix d n a m)
          ((List.range m).map (mixedTildeL d l) |>.sum) := by
    intro m hm
    induction m with
    | zero => simp [expPoolPairs_def, psSuffix_zero]
    | succ m ih =>
      have hm_le : m ≤ d.blocks.length := by omega
      rw [ih (by omega), psSuffix_split hd hd_to hbnd hm_le, greedyPickPairs_append]
      have hlen_m := (reg_Ioc_spec hl ht heven hd hd_eq hd_to hsym hbnd hlen hm_le).1
      have hsum_succ :
          ((List.range m).map (mixedTildeL d l)).sum + mixedTildeL d l m =
            ((List.range (m + 1)).map (mixedTildeL d l)).sum := by
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
      rw [hlen_m, hsum_succ, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.append_assoc]
  have hpairs := hpref (d.blocks.length + 1) le_rfl
  rw [psSuffix_end, greedyPickPairs_nil, List.append_nil] at hpairs
  have hpool :
      expPool n l a =
        (List.range (d.blocks.length + 1)).flatMap fun i ↦
          wordPoolTake (regBase d i + 1) (regWord d i) (mixedTildeL d l i) := by
    rw [expPool_def, hpairs, flatMap_flatMap_local]
    refine List.flatMap_congr fun i hi ↦ ?_
    have hik : i ≤ d.blocks.length := by rw [List.mem_range] at hi; omega
    exact (reg_Ioc_spec hl ht heven hd hd_eq hd_to hsym hbnd hlen hik).2.1
  rw [hpool, List.range_succ_eq_map, List.flatMap_cons, reductiexpPool_def]
  congr 1
  rw [← List.map_coe_finRange_eq_range (n := d.blocks.length), List.map_map, List.flatMap_map]
  refine List.flatMap_congr fun j _ ↦ ?_
  have hlen2 := (hd.2.2.2.1 d.blocks[j.1] (List.getElem_mem j.isLt)).2.2.1
  simp only [Function.comp_def, Nat.succ_eq_add_one]
  rw [regBase_succ j.isLt, regWord_succ j.isLt,
    show d.blocks[j.1].start + d.blocks[j.1].len - 1 + 1 =
      d.blocks[j.1].start + d.blocks[j.1].len by omega]

private theorem pairwise_flatMap_piece {n l t : ℕ} {a : List ℕ} {d : SymplecticBlockDecomp}
    (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l)) (heven : Even (l - t))
    (hd : d.IsCanonical) (hd_eq : d = decomposeCol a) (hd_to : d.toList = a)
    (hsym : IsSymplecticCol a) (hbnd : ∀ x ∈ a, 1 ≤ x ∧ x ≤ 2 * n) (hlen : a.length = t) :
    let piece := fun j : Fin d.blocks.length ↦
      List.range' d.blocks[j.1].start d.blocks[j.1].len ++
        wordExpand (d.blocks[j.1].start + d.blocks[j.1].len) d.blocks[j.1].tail
          (mixedTildeL d l (j.1 + 1))
    ∀ js : List (Fin d.blocks.length), (js.map Fin.val).Pairwise (· < ·) →
      (js.flatMap piece).Pairwise (· < ·) ∧
      ∀ (m : ℕ), (hm : m < d.blocks.length) → (∀ j ∈ js, m ≤ j.1) →
        ∀ z ∈ js.flatMap piece, d.blocks[m].start ≤ z := by
  intro piece js hjs
  have hpiece_spec : ∀ j : Fin d.blocks.length,
      (piece j).Pairwise (· < ·) ∧
      ∀ z ∈ piece j, d.blocks[j.1].start ≤ z ∧ z ≤ regBound d n (j.1 + 1) := by
    intro j
    have hblk := hd.2.2.2.1 d.blocks[j.1] (List.getElem_mem j.isLt)
    have hlen2 := hblk.2.2.1
    have hspec := reg_Ioc_spec hl ht heven hd hd_eq hd_to hsym hbnd hlen (i := j.1 + 1) j.isLt
    dsimp only at hspec
    rw [regBase_succ j.isLt, regWord_succ j.isLt,
      show d.blocks[j.1].start + d.blocks[j.1].len - 1 + 1 =
        d.blocks[j.1].start + d.blocks[j.1].len by omega] at hspec
    have hpair_r : (List.range' d.blocks[j.1].start d.blocks[j.1].len).Pairwise (· < ·) :=
      List.pairwise_iff_getElem.mpr fun i₁ i₂ _ _ hij ↦ by simp; omega
    refine ⟨List.pairwise_append.mpr ⟨hpair_r, hspec.2.2.1, fun x hx y hy ↦ ?_⟩, fun z hz ↦ ?_⟩
    · rw [List.mem_range'] at hx
      have hy1 := (hspec.2.2.2.2 y hy).1
      omega
    · rcases List.mem_append.mp hz with hzr | hze
      · rw [List.mem_range'] at hzr
        have hhd : d.blocks[j.1].start + d.blocks[j.1].len - 1 ≤ regBound d n (j.1 + 1) := by
          have := (reg_toList_decomp hd (fun x hx ↦ hbnd x (hd_to ▸ hx)) j.isLt).2.2.1
          rwa [regBase_succ j.isLt] at this
        omega
      · have hze_bnd := hspec.2.2.2.2 z hze
        omega
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons, List.pairwise_cons] at hjs
    have ih' := ih hjs.2
    rw [List.flatMap_cons]
    refine ⟨List.pairwise_append.mpr ⟨(hpiece_spec j).1, ih'.1, fun x hx y hy ↦ ?_⟩,
      fun m hm hmj z hz ↦ ?_⟩
    · cases hjs_eq : js with
      | nil => simp [hjs_eq] at hy
      | cons j' js' =>
        have hj'_mem : j' ∈ j :: js := by simp [hjs_eq]
        have hj_lt : j.1 < j'.1 := hjs.1 j'.1 (List.mem_map.mpr ⟨j', by simp [hjs_eq], rfl⟩)
        have hm_j' : j.1 + 1 ≤ d.blocks.length := j.isLt
        have hj'_lt := j'.isLt
        rcases lt_or_ge (j.1 + 1) d.blocks.length with hj1 | hj1
        · have hy_ge := ih'.2 (j.1 + 1) hj1 (fun r hr ↦ by
            have hjr : j.1 < r.1 := hjs.1 r.1 (List.mem_map.mpr ⟨r, hr, rfl⟩)
            omega) y hy
          have hx_le := (hpiece_spec j).2 x hx
          have hpos := Nat.pos_of_ne_zero fun h0 ↦
            (hd.2.2.2.1 d.blocks[j.1 + 1] (List.getElem_mem hj1)).1 (h0 ▸ Even.zero)
          rw [regBound_lt n hj1] at hx_le
          omega
        · omega
    · rcases List.mem_append.mp hz with hzj | hzjs
      · have hm_j : m ≤ j.1 := hmj j (by simp)
        have hstart : d.blocks[m].start ≤ d.blocks[j.1].start := by
          rcases eq_or_lt_of_le hm_j with rfl | hlt
          · exact le_rfl
          · exact (block_start_strictMono hd hlt j.isLt).le
        exact hstart.trans ((hpiece_spec j).2 z hzj).1
      · exact ih'.2 m hm (fun r hr ↦ hmj r (by simp [hr])) z hzjs

/-- **General mixed-block inverse reduction theorem** (`Theorem thm:reductiexp`): for any
admissible symplectic tableau `G : SymplecticTableau n (YoungDiagram.vertical t)` and canonical
decomposition `d` of `G.1.colList`, `reductiexpCol d l` matches `expCol n l G.1.colList`, has
even cumulative increments `mixedTildeL` and even segment widths `mixedSegWidths`, satisfies
`remCol = reductiexpPool d l` and `redCol = G.1.colList`, and realizes `exp hl ⟨⟨t, ht, heven⟩,
G⟩`. -/
theorem thm_reductiexp {n l t : ℕ} (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (heven : Even (l - t)) (G : SymplecticTableau n (YoungDiagram.vertical t))
    (d : SymplecticBlockDecomp) (hd_can : d.IsCanonical) (hd_to : d.toList = G.1.colList) :
    (∀ j (hj : j < d.blocks.length),
      2 * d.prefixLen j + d.blocks[j].len + 1 ≤ d.blocks[j].start) ∧
    (∀ i ≤ d.blocks.length, Even (mixedTildeL d l i) ∧ ∀ w ∈ mixedSegWidths d l i, Even w) ∧
    ((List.range (d.blocks.length + 1)).map (mixedTildeL d l)).sum = l - t ∧
    reductiexpCol d l = expCol n l G.1.colList ∧
    IsStrictBoundedColumn n l (reductiexpCol d l) ∧
    remCol (reductiexpCol d l) = reductiexpPool d l ∧
    remCol (reductiexpCol d l) =
      (reductiexpCol d l).filter (fun z ↦ decide (z ∉ G.1.colList)) ∧
    redCol (reductiexpCol d l) = G.1.colList ∧
    ∃ hT : IsStrictBoundedColumn n l (reductiexpCol d l),
      ofColList hT = exp hl ⟨⟨t, ht, heven⟩, G⟩ := by
  set a := G.1.colList
  have ha_col : IsStrictBoundedColumn n t a := G.1.isStrictBoundedColumn_colList
  have ha_sym : IsSymplecticCol a := BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.2
  have hbnd : ∀ x ∈ a, 1 ≤ x ∧ x ≤ 2 * n := ha_col.2.2
  have hlen : a.length = t := ha_col.1
  have hd_eq : d = decomposeCol a := decomposeCol_unique hd_can hd_to
  have hsym_d : IsSymplecticCol d.toList := hd_to.symm ▸ ha_sym
  have hev_d : Even (l - d.toList.length) := by rwa [hd_to, hlen]
  have hpool : expPool n l a = reductiexpPool d l :=
    expPool_eq_reductiexpPool hl ht heven hd_can hd_eq hd_to ha_sym hbnd hlen
  have hreg0 := reg_Ioc_spec hl ht heven hd_can hd_eq hd_to ha_sym hbnd hlen (Nat.zero_le _)
  dsimp only at hreg0
  have hpiece_pair := pairwise_flatMap_piece hl ht heven hd_can hd_eq hd_to ha_sym hbnd hlen
    (List.finRange d.blocks.length) (by
      rw [List.map_coe_finRange_eq_range]
      exact List.pairwise_iff_getElem.mpr fun i₁ i₂ _ _ hij ↦ by simp; omega)
  have hT_pair : (reductiexpCol d l).Pairwise (· < ·) := by
    rw [reductiexpCol_def]
    refine List.pairwise_append.mpr ⟨hreg0.2.2.1, hpiece_pair.1, fun x hx y hy ↦ ?_⟩
    rcases Nat.eq_zero_or_pos d.blocks.length with h0 | hk
    · simp [h0] at hy
    · have hx_bnd := hreg0.2.2.2.2 x hx
      have hy_ge := hpiece_pair.2 0 hk (fun j _ ↦ Nat.zero_le j.1) y hy
      rw [regBound_lt n hk] at hx_bnd
      omega
  have hmem_T : ∀ z : ℕ, z ∈ reductiexpCol d l ↔ z ∈ a ∨ z ∈ expPool n l a := by
    intro z
    rw [hpool, reductiexpCol_def, reductiexpPool_def, ← hd_to, SymplecticBlockDecomp.toList_def]
    simp only [List.mem_append, List.mem_flatMap, List.mem_flatten, List.mem_map,
      PairedBlock.toList_def]
    constructor
    · rintro (hz0 | ⟨j, hj, hzr | hze⟩)
      · rcases hreg0.2.2.2.1 z |>.mp hz0 with hzh | hzp
        · exact Or.inl (Or.inl hzh)
        · exact Or.inr (Or.inl hzp)
      · exact Or.inl (Or.inr ⟨_, ⟨d.blocks[j.1], List.getElem_mem j.isLt, rfl⟩,
          List.mem_append.mpr (Or.inl hzr)⟩)
      · have hregj := reg_Ioc_spec hl ht heven hd_can hd_eq hd_to ha_sym hbnd hlen
          (i := j.1 + 1) j.isLt
        dsimp only at hregj
        have hlen2 := (hd_can.2.2.2.1 d.blocks[j.1] (List.getElem_mem j.isLt)).2.2.1
        rw [regBase_succ j.isLt, regWord_succ j.isLt,
          show d.blocks[j.1].start + d.blocks[j.1].len - 1 + 1 =
            d.blocks[j.1].start + d.blocks[j.1].len by omega] at hregj
        rcases (hregj.2.2.2.1 z).mp hze with hzt | hzp
        · exact Or.inl (Or.inr ⟨_, ⟨d.blocks[j.1], List.getElem_mem j.isLt, rfl⟩,
            List.mem_append.mpr (Or.inr hzt)⟩)
        · exact Or.inr (Or.inr ⟨j, hj, hzp⟩)
    · rintro ((hzh | ⟨_, ⟨blk, hblk, rfl⟩, hz⟩) | (hzp | ⟨j, hj, hzp⟩))
      · exact Or.inl ((hreg0.2.2.2.1 z).mpr (Or.inl hzh))
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hblk
        rcases List.mem_append.mp hz with hzr | hzt
        · exact Or.inr ⟨⟨j, hj⟩, List.mem_finRange _, Or.inl hzr⟩
        · have hregj := reg_Ioc_spec hl ht heven hd_can hd_eq hd_to ha_sym hbnd hlen
            (i := j + 1) hj
          dsimp only at hregj
          have hlen2 := (hd_can.2.2.2.1 d.blocks[j] (List.getElem_mem hj)).2.2.1
          rw [regBase_succ hj, regWord_succ hj,
            show d.blocks[j].start + d.blocks[j].len - 1 + 1 =
              d.blocks[j].start + d.blocks[j].len by omega] at hregj
          exact Or.inr ⟨⟨j, hj⟩, List.mem_finRange _,
            Or.inr ((hregj.2.2.2.1 z).mpr (Or.inl hzt))⟩
      · exact Or.inl ((hreg0.2.2.2.1 z).mpr (Or.inr hzp))
      · have hregj := reg_Ioc_spec hl ht heven hd_can hd_eq hd_to ha_sym hbnd hlen
          (i := j.1 + 1) j.isLt
        dsimp only at hregj
        have hlen2 := (hd_can.2.2.2.1 d.blocks[j.1] (List.getElem_mem j.isLt)).2.2.1
        rw [regBase_succ j.isLt, regWord_succ j.isLt,
          show d.blocks[j.1].start + d.blocks[j.1].len - 1 + 1 =
            d.blocks[j.1].start + d.blocks[j.1].len by omega] at hregj
        exact Or.inr ⟨j, hj, Or.inr ((hregj.2.2.2.1 z).mpr (Or.inr hzp))⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := expCol_spec_of_pairwise hl ht heven G hT_pair hmem_T
  refine ⟨fun j hj ↦ block_start_ge_of_isCanonical_isSymplecticCol hd_can hsym_d hj,
    fun i _ ↦ ⟨even_mixedTildeL hd_can hsym_d hev_d i,
      even_mem_mixedSegWidths hd_can hsym_d hev_d i⟩, ?_, h1, h2, h3.trans hpool, h4, h5, ⟨h2,
        h6 h2⟩⟩
  rw [sum_range_mixedTildeL, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero _)),
    Nat.add_sub_cancel, mixedSuffixMinCap_of_length_le d l le_rfl, hd_to, hlen]

/-- Specialization of `thm_reductiexp` to the canonical decomposition `decomposeCol G.1.colList`. -/
theorem thm_reductiexp_decomposeCol {n l t : ℕ} (hl : l ≤ 2 * n)
    (ht : t ≤ min l (2 * n - l)) (heven : Even (l - t))
    (G : SymplecticTableau n (YoungDiagram.vertical t)) :
    let d := decomposeCol G.1.colList
    (∀ j (hj : j < d.blocks.length),
      2 * d.prefixLen j + d.blocks[j].len + 1 ≤ d.blocks[j].start) ∧
    (∀ i ≤ d.blocks.length, Even (mixedTildeL d l i) ∧ ∀ w ∈ mixedSegWidths d l i, Even w) ∧
    ((List.range (d.blocks.length + 1)).map (mixedTildeL d l)).sum = l - t ∧
    reductiexpCol d l = expCol n l G.1.colList ∧
    IsStrictBoundedColumn n l (reductiexpCol d l) ∧
    remCol (reductiexpCol d l) = reductiexpPool d l ∧
    remCol (reductiexpCol d l) =
      (reductiexpCol d l).filter (fun z ↦ decide (z ∉ G.1.colList)) ∧
    redCol (reductiexpCol d l) = G.1.colList ∧
    ∃ hT : IsStrictBoundedColumn n l (reductiexpCol d l),
      ofColList hT = exp hl ⟨⟨t, ht, heven⟩, G⟩ :=
  thm_reductiexp hl ht heven G (decomposeCol G.1.colList)
    (isCanonical_decomposeCol G.1.pairwise_lt_colList (fun x hx ↦ (G.1.mem_colList_bounds x hx).1))
    (toList_decomposeCol G.1.colList)

/-! ### 5. Concrete mixed-block inverse reduction witnesses -/

/-- **Mixed two-block witness** (`n = 13, l = 17, a = [4, 9, 10, 13, 19, 20, 22]`):
decomposes into `headWord = [4]` and two paired blocks `⟨9, 2, [13]⟩`, `⟨19, 2, [22]⟩` with
cumulative increments `[4, 4, 2]`, segment widths `[2, 2]`, `[2, 2]`, `[0, 2]`, and expanded
column `[1, 2, 4, 5, 6, 9, 10, 11, 12, 13, 15, 16, 19, 20, 22, 23, 24]`. -/
theorem example_reductiexp_mixed :
    let a := [4, 9, 10, 13, 19, 20, 22]
    let T := [1, 2, 4, 5, 6, 9, 10, 11, 12, 13, 15, 16, 19, 20, 22, 23, 24]
    let d := decomposeCol a
    d = ⟨[4], [⟨9, 2, [13]⟩, ⟨19, 2, [22]⟩]⟩ ∧
    mixedSegWidths d 17 0 = [2, 2] ∧
    mixedSegWidths d 17 1 = [2, 2] ∧
    mixedSegWidths d 17 2 = [0, 2] ∧
    reductiexpCol d 17 = T ∧ T = expCol 13 17 a ∧ redCol T = a := by
  have ha_col : IsStrictBoundedColumn 13 7 [4, 9, 10, 13, 19, 20, 22] := by decide
  have ha_sym : IsSymplecticCol [4, 9, 10, 13, 19, 20, 22] := by decide
  let G : SymplecticTableau 13 (YoungDiagram.vertical 7) :=
    ⟨ofColList ha_col, BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mpr
      (by rwa [colList_ofColList])⟩
  have hG : G.1.colList = [4, 9, 10, 13, 19, 20, 22] := colList_ofColList ha_col
  have hthm := thm_reductiexp_decomposeCol (n := 13) (l := 17) (t := 7)
    (by decide) (by decide) (by decide) G
  dsimp only at hthm
  rw [hG] at hthm
  have hT_eq : reductiexpCol (decomposeCol [4, 9, 10, 13, 19, 20, 22]) 17 =
      [1, 2, 4, 5, 6, 9, 10, 11, 12, 13, 15, 16, 19, 20, 22, 23, 24] := by decide
  refine ⟨by decide, by decide, by decide, by decide, hT_eq, ?_, ?_⟩
  · exact hT_eq ▸ hthm.2.2.2.1
  · exact hT_eq ▸ hthm.2.2.2.2.2.2.2.1

/-- **Zero-block mixed witness** (`n = 6, l = 8, a = [1, 4, 5, 10]`): `blocks = []`,
`reductiexpCol` matches `wordExpand 1 [1, 4, 5, 10] 4 = [1, 4, 5, 7, 8, 10, 11, 12]`. -/
theorem example_reductiexp_no_blocks :
    let a := [1, 4, 5, 10]
    let T := [1, 4, 5, 7, 8, 10, 11, 12]
    let d := decomposeCol a
    d = ⟨[1, 4, 5, 10], []⟩ ∧
    mixedSegWidths d 8 0 = [0, 0, 0, 2, 2] ∧
    reductiexpCol d 8 = T ∧ T = expCol 6 8 a ∧ redCol T = a := by
  have ha_col : IsStrictBoundedColumn 6 4 [1, 4, 5, 10] := by decide
  let G : SymplecticTableau 6 (YoungDiagram.vertical 4) :=
    ⟨ofColList ha_col, BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mpr
      (by rw [colList_ofColList]; decide)⟩
  have hG : G.1.colList = [1, 4, 5, 10] := colList_ofColList ha_col
  have hthm := thm_reductiexp_decomposeCol (n := 6) (l := 8) (t := 4)
    (by decide) (by decide) (by decide) G
  dsimp only at hthm
  rw [hG] at hthm
  have hT_eq : reductiexpCol (decomposeCol [1, 4, 5, 10]) 8 = [1, 4, 5, 7, 8, 10, 11, 12] := by
    decide
  refine ⟨by decide, by decide, hT_eq, ?_, ?_⟩
  · exact hT_eq ▸ hthm.2.2.2.1
  · exact hT_eq ▸ hthm.2.2.2.2.2.2.2.1

/-- **Mixed single-block witness matching `ex_1057_1`** (`n = 9, l = 11, a = [8, 9, 10, 11, 16]`):
decomposes into `⟨[8], [⟨9, 2, [11, 16]⟩]⟩` with `reductiexpCol d 11 = [1, 2, 3, 4, 8, 9, 10,
11, 13, 14, 16] = expCol 9 11 a`. -/
theorem example_reductiexp_ex_1057 :
    let a := [8, 9, 10, 11, 16]
    let T := [1, 2, 3, 4, 8, 9, 10, 11, 13, 14, 16]
    let d := decomposeCol a
    d = ⟨[8], [⟨9, 2, [11, 16]⟩]⟩ ∧
    mixedSegWidths d 11 0 = [4, 0] ∧
    mixedSegWidths d 11 1 = [0, 2, 0] ∧
    reductiexpCol d 11 = T ∧ T = expCol 9 11 a ∧ redCol T = a := by
  have ha_col : IsStrictBoundedColumn 9 5 [8, 9, 10, 11, 16] := by decide
  let G : SymplecticTableau 9 (YoungDiagram.vertical 5) :=
    ⟨ofColList ha_col, BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mpr
      (by rw [colList_ofColList]; decide)⟩
  have hG : G.1.colList = [8, 9, 10, 11, 16] := colList_ofColList ha_col
  have hthm := thm_reductiexp_decomposeCol (n := 9) (l := 11) (t := 5)
    (by decide) (by decide) (by decide) G
  dsimp only at hthm
  rw [hG] at hthm
  have hT_eq : reductiexpCol (decomposeCol [8, 9, 10, 11, 16]) 11 =
      [1, 2, 3, 4, 8, 9, 10, 11, 13, 14, 16] := by decide
  refine ⟨by decide, by decide, by decide, hT_eq, ?_, ?_⟩
  · exact hT_eq ▸ hthm.2.2.2.1
  · exact hT_eq ▸ hthm.2.2.2.2.2.2.2.1

end Papers.arxiv_2606_24840
