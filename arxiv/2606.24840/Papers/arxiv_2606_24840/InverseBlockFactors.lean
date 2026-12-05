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

public import Papers.arxiv_2606_24840.ExpandingGeneral

/-!
# General Block-Factor Decomposition and Inverse Reduction Formulas

This module formalizes the general paired-block decomposition (`\eqref{generalsymplecticdecompose}`)
and the multi-block inverse reduction formulas (`\label{lem:reductionsurj2}` and
`\label{thm:intervals}` via `thm_intervals`, using the sharp length-`l_{j+1}` post-block upper
endpoint `a_j + t_j + l_{j+1} - 1` documented in `README.md` `## Formalization Notes` and
`Errata.lean`) together with all concrete two-block and three-block examples (where the 3-block
examples appear after `\label{thm:intervals}` in `v2`, and using the repaired length-16 column for
the third two-block example) from Section 3.2 of Olga Azenhas, *The inverse reduction map in the
quantum Littlewood-Richardson bijection* (`arXiv:2606.24840v2`), under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2606_24840

open TauCeti Young

/-! ### 1. General symplectic block decomposition (`\eqref{generalsymplecticdecompose}`) -/

private theorem eq_of_pairwise_lt_of_mem_iff {a b : List ℕ} (ha : a.Pairwise (· < ·))
    (hb : b.Pairwise (· < ·)) (hmem : ∀ x : ℕ, x ∈ a ↔ x ∈ b) : a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons y _ => exact absurd ((hmem y).mpr (by simp)) (by simp)
  | cons x xs ih =>
    cases b with
    | nil => exact absurd ((hmem x).mp (by simp)) (by simp)
    | cons y ys =>
      rcases List.pairwise_cons.mp ha with ⟨hx, hxs⟩
      rcases List.pairwise_cons.mp hb with ⟨hy, hys⟩
      have h1 := (hmem x).mp (by simp); have h2 := (hmem y).mpr (by simp)
      simp only [List.mem_cons] at h1 h2
      have hxy : x = y := by
        rcases h1 with rfl | h1'
        · rfl
        · rcases h2 with rfl | h2' <;> first | rfl | (have := hy x h1'; have := hx y h2'; omega)
      subst hxy; congr 1; refine ih hxs hys fun z ↦ ?_
      have hz := hmem z; simp only [List.mem_cons] at hz
      exact ⟨fun hzx ↦ (hz.mp (Or.inr hzx)).resolve_left fun h ↦ lt_irrefl x (h ▸ hx z hzx),
        fun hzs ↦ (hz.mpr (Or.inr hzs)).resolve_left fun h ↦ lt_irrefl x (h ▸ hy z hzs)⟩

private theorem range'_paritySwap_mem_of_odd_even {b len x : ℕ} (hb : ¬ Even b)
    (hlen : Even len) (hx : x ∈ List.range' b len) : Nat.paritySwap x ∈ List.range' b len := by
  rw [List.mem_range'] at hx ⊢; rcases hx with ⟨r, hr, rfl⟩; simp only [Nat.one_mul]
  rcases hlen with ⟨m, hm⟩
  by_cases hre : Even r
  · have hodd : ¬ Even (b + r) := by
      rcases hre with ⟨q, rfl⟩; exact fun ⟨s, _⟩ ↦ hb ⟨s - q, by omega⟩
    rw [Nat.paritySwap_apply_odd hodd]; refine ⟨r + 1, ?_, by omega⟩
    by_contra hge; exact (by
      rw [show r = m + m - 1 by omega]; exact fun ⟨q, _⟩ ↦ by omega : ¬ Even r) hre
  · have heven : Even (b + r) := by
      rcases (Nat.even_or_odd r).resolve_left hre with ⟨q, rfl⟩
      rcases (Nat.even_or_odd b).resolve_left hb with ⟨s, rfl⟩; exact ⟨s + q + 1, by omega⟩
    have hr0 : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact hre Even.zero
    rw [Nat.paritySwap_apply_even heven]; exact ⟨r - 1, by omega, by omega⟩

private theorem sum_length_blocks_le {blks : List PairedBlock} {blk : PairedBlock}
    (hblk : blk ∈ blks) : blk.len ≤ (blks.map PairedBlock.length).sum := by
  induction blks with
  | nil => simp at hblk
  | cons b bs ih =>
    rcases List.mem_cons.mp hblk with rfl | hmem
    · simp [PairedBlock.length_def]; omega
    · simp only [List.map_cons, List.sum_cons]; exact (ih hmem).trans (Nat.le_add_left _ _)

/-- **Canonical paired-block decomposition of a symplectic column**: any `G : SymplecticTableau
n (YoungDiagram.vertical t)` decomposes uniquely via `decomposeCol G.1.colList` into an
initial unpaired word `headWord` and canonical paired blocks of even length `t_i ∈ [2, n]`
starting odd and terminating even, separated by `NoOddEvenPair` words, with `2 * prefixLen j
+ len + 1 ≤ start` on every block. -/
theorem decomposeCol_symplecticTableau_spec {n t : ℕ}
    (G : SymplecticTableau n (YoungDiagram.vertical t)) :
    let d := decomposeCol G.1.colList
    d.toList = G.1.colList ∧ d.IsCanonical ∧ t ≤ n ∧
      t = d.headWord.length + (d.blocks.map PairedBlock.length).sum ∧
      (d.blocks = [] → d.headWord = G.1.colList) ∧ NoOddEvenPair d.headWord ∧
      (∀ blk ∈ d.blocks,
        ¬ Even blk.start ∧ Even blk.len ∧ 2 ≤ blk.len ∧ blk.len ≤ n ∧
        Even (blk.start + blk.len - 1) ∧
        (∀ x ∈ List.range' blk.start blk.len,
          Nat.paritySwap x ∈ List.range' blk.start blk.len) ∧
        NoOddEvenPair blk.tail) ∧
      (∀ j (hj : j < d.blocks.length),
        2 * d.prefixLen j + d.blocks[j].len + 1 ≤ d.blocks[j].start) ∧
      (∀ d' : SymplecticBlockDecomp, d'.IsCanonical → d'.toList = G.1.colList → d' = d) := by
  dsimp only; set d := decomposeCol G.1.colList
  have hto : d.toList = G.1.colList := toList_decomposeCol G.1.colList
  have hc : d.IsCanonical :=
    isCanonical_decomposeCol G.1.pairwise_lt_colList fun x hx ↦ (G.1.mem_colList_bounds x hx).1
  have htn : t ≤ n := by simpa using SymplecticTableau.colLen_zero_le_of_nonempty ⟨G⟩
  have hlen : t = d.headWord.length + (d.blocks.map PairedBlock.length).sum := by
    have h1 := congrArg List.length hto
    rw [SymplecticBlockDecomp.toList_def, List.length_append, List.length_flatten, List.map_map,
      G.1.length_colList, List.map_congr_left fun blk _ ↦ blk.length_toList] at h1
    exact h1.symm
  have hno := noOddEvenPair_words_decomposeCol G.1.pairwise_lt_colList
    fun x hx ↦ (G.1.mem_colList_bounds x hx).1
  refine ⟨hto, hc, htn, hlen,
    fun hnil ↦ by simpa [SymplecticBlockDecomp.toList_def, hnil] using hto, hno.1,
    fun blk hblk ↦ ?_, fun j hj ↦ block_start_ge_of_symplecticTableau G hj,
    fun _ hd' heq' ↦ decomposeCol_unique hd' heq'⟩
  rcases hc.2.2.2.1 blk hblk with ⟨hodd, heven, h2, _⟩
  have ⟨k, _⟩ := heven
  have ⟨m, _⟩ := (Nat.even_or_odd blk.start).resolve_left hodd
  exact ⟨hodd, heven, h2, (sum_length_blocks_le hblk).trans (by omega), ⟨m + k, by omega⟩,
    fun _ hx ↦ range'_paritySwap_mem_of_odd_even hodd heven hx, hno.2 blk hblk⟩

/-- **Unpaired word admissibility**: every unpaired word (`headWord` and each `blk.tail`) in
`decomposeCol G.1.colList` is strictly increasing, bounded in `{1, …, 2n}`, and satisfies
`NoOddEvenPair`. -/
theorem noOddEvenPair_words_symplecticTableau {n t : ℕ}
    (G : SymplecticTableau n (YoungDiagram.vertical t)) :
    let d := decomposeCol G.1.colList
    (d.headWord.Pairwise (· < ·) ∧ (∀ x ∈ d.headWord, 1 ≤ x ∧ x ≤ 2 * n) ∧
      NoOddEvenPair d.headWord) ∧
    (∀ blk ∈ d.blocks, blk.tail.Pairwise (· < ·) ∧ (∀ x ∈ blk.tail, 1 ≤ x ∧ x ≤ 2 * n) ∧
      NoOddEvenPair blk.tail) := by
  dsimp only; set d := decomposeCol G.1.colList
  have hspec := decomposeCol_symplecticTableau_spec G
  have hhead : d.headWord.Sublist G.1.colList := by
    rw [← hspec.1, SymplecticBlockDecomp.toList_def]; exact List.sublist_append_left _ _
  refine ⟨⟨G.1.pairwise_lt_colList.sublist hhead,
    fun x hx ↦ G.1.mem_colList_bounds x (hhead.subset hx), hspec.2.2.2.2.2.1⟩, fun blk hblk ↦ ?_⟩
  have hsub : blk.tail.Sublist G.1.colList := by
    rw [← hspec.1, SymplecticBlockDecomp.toList_def]
    exact ((List.sublist_append_right _ _).trans
      (List.sublist_flatten_of_mem (List.mem_map.mpr ⟨blk, hblk, rfl⟩))).trans
      (List.sublist_append_right _ _)
  exact ⟨G.1.pairwise_lt_colList.sublist hsub,
    fun x hx ↦ G.1.mem_colList_bounds x (hsub.subset hx),
    (hspec.2.2.2.2.2.2.1 blk hblk).2.2.2.2.2.2⟩

/-- **General inverse reduction realization**: combines `decomposeCol G.1.colList` with
`expColTableau hl ht heven G`, verifying its column entries, removal subword, reduced
column, and right-inverse property for `redSigma`. -/
theorem general_symplectic_realization {n l t : ℕ} (hl : l ≤ 2 * n)
    (ht : t ≤ min l (2 * n - l)) (heven : Even (l - t))
    (G : SymplecticTableau n (YoungDiagram.vertical t)) :
    let d := decomposeCol G.1.colList
    let T := expColTableau hl ht heven G
    d.toList = G.1.colList ∧ d.IsCanonical ∧ NoOddEvenPair d.headWord ∧
      (∀ blk ∈ d.blocks, ¬ Even blk.start ∧ Even blk.len ∧ 2 ≤ blk.len ∧ NoOddEvenPair blk.tail) ∧
      (∀ j (hj : j < d.blocks.length),
        2 * d.prefixLen j + d.blocks[j].len + 1 ≤ d.blocks[j].start) ∧
      T.colList = expCol n l G.1.colList ∧ T.rem = expPool n l G.1.colList ∧
      T.red.1.colList = G.1.colList ∧ T.redSigma = ⟨⟨t, ht, heven⟩, G⟩ ∧
      exp hl ⟨⟨t, ht, heven⟩, G⟩ = T := by
  have hs := decomposeCol_symplecticTableau_spec G
  refine ⟨hs.1, hs.2.1, hs.2.2.2.2.2.1, fun blk hblk ↦ ?_, hs.2.2.2.2.2.2.2.1,
    colList_expColTableau hl ht heven G, rem_expColTableau hl ht heven G,
    red_colList_expColTableau hl ht heven G, redSigma_exp hl ⟨⟨t, ht, heven⟩, G⟩,
    exp_def hl ⟨⟨t, ht, heven⟩, G⟩⟩
  have hb := hs.2.2.2.2.2.2.1 blk hblk; exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.2.2.2⟩

/-! ### 2. Block-factor capacities, cumulative minima, and widths -/

/-- Total length `t = ∑ t_i` of a list of `(start, len)` paired blocks. -/
def blockTotalLen (blks : List (ℕ × ℕ)) : ℕ := (blks.map Prod.snd).sum

/-- Definitional formula for `blockTotalLen`. -/
theorem blockTotalLen_def (blks : List (ℕ × ℕ)) :
    blockTotalLen blks = (blks.map Prod.snd).sum := rfl
/-- Evaluation of `blockTotalLen` on `[]`. -/
@[simp] theorem blockTotalLen_nil : blockTotalLen [] = 0 := rfl
/-- Step equation for `blockTotalLen` on `p :: blks`. -/
@[simp] theorem blockTotalLen_cons (p : ℕ × ℕ) (blks : List (ℕ × ℕ)) :
    blockTotalLen (p :: blks) = p.2 + blockTotalLen blks := by simp [blockTotalLen]

/-- Cumulative paired-block length `∑_{i < j} t_i` strictly preceding index `j`. -/
def blockPrefixSum (blks : List (ℕ × ℕ)) (j : ℕ) : ℕ := ((blks.take j).map Prod.snd).sum

/-- Definitional formula for `blockPrefixSum`. -/
theorem blockPrefixSum_def (blks : List (ℕ × ℕ)) (j : ℕ) :
    blockPrefixSum blks j = ((blks.take j).map Prod.snd).sum := rfl
/-- Evaluation of `blockPrefixSum` at index `0`. -/
@[simp] theorem blockPrefixSum_zero (blks : List (ℕ × ℕ)) : blockPrefixSum blks 0 = 0 := by
  simp [blockPrefixSum]
/-- Evaluation of `blockPrefixSum` on `[]`. -/
@[simp] theorem blockPrefixSum_nil (j : ℕ) : blockPrefixSum [] j = 0 := by simp [blockPrefixSum]
/-- Step equation for `blockPrefixSum` on `p :: blks` at `j + 1`. -/
@[simp] theorem blockPrefixSum_cons_succ (p : ℕ × ℕ) (blks : List (ℕ × ℕ)) (j : ℕ) :
    blockPrefixSum (p :: blks) (j + 1) = p.2 + blockPrefixSum blks j := by simp [blockPrefixSum]

private theorem blockPrefixSum_succ_eq {blks : List (ℕ × ℕ)} {j : ℕ} (hj : j < blks.length) :
    blockPrefixSum blks (j + 1) = blockPrefixSum blks j + blks[j].2 := by
  rw [blockPrefixSum_def, blockPrefixSum_def, List.take_add_one, List.getElem?_eq_getElem hj,
    Option.toList_some, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

private theorem blockPrefixSum_of_length_le {blks : List (ℕ × ℕ)} {j : ℕ} (hj : blks.length ≤ j) :
    blockPrefixSum blks j = blockTotalLen blks := by
  rw [blockPrefixSum_def, blockTotalLen_def, List.take_of_length_le hj]

/-- Recursive list of paired-block capacities `a_j - 2 * (pref + ∑_{i < j} t_i) - t_j - 1`. -/
def blockCapsAux (pref : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (a, t) :: rest => (a - 2 * pref - t - 1) :: blockCapsAux (pref + t) rest

/-- Evaluation of `blockCapsAux` on `[]`. -/
@[simp] theorem blockCapsAux_nil (pref : ℕ) : blockCapsAux pref [] = [] := rfl
/-- Step equation for `blockCapsAux` on `(a, t) :: rest`. -/
@[simp] theorem blockCapsAux_cons (pref a t : ℕ) (rest : List (ℕ × ℕ)) :
    blockCapsAux pref ((a, t) :: rest) =
      (a - 2 * pref - t - 1) :: blockCapsAux (pref + t) rest := rfl

@[simp] private theorem length_blockCapsAux (pref : ℕ) (blks : List (ℕ × ℕ)) :
    (blockCapsAux pref blks).length = blks.length := by
  induction blks generalizing pref with
  | nil => simp
  | cons p _ ih => rcases p with ⟨a, t⟩; simp [ih (pref + t)]

private theorem getElem_blockCapsAux (pref : ℕ) (blks : List (ℕ × ℕ)) {j : ℕ}
    (hj : j < blks.length) :
    (blockCapsAux pref blks)[j]'(by simp [hj]) =
      blks[j].1 - 2 * (pref + blockPrefixSum blks j) - blks[j].2 - 1 := by
  induction blks generalizing pref j with
  | nil => simp at hj
  | cons p rest ih =>
    rcases p with ⟨a, t⟩; cases j with
    | zero => simp
    | succ j' =>
      simp only [blockCapsAux_cons, List.getElem_cons_succ, blockPrefixSum_cons_succ]
      rw [ih (pref + t) (by simpa using hj)]; ring_nf

/-- Suffix minimum of block capacities for `j ≥ m` and `l - blockTotalLen blks`. -/
def suffixMinCap (blks : List (ℕ × ℕ)) (l m : ℕ) : ℕ :=
  ((blockCapsAux 0 blks).drop m).foldr min (l - blockTotalLen blks)

/-- Definitional formula for `suffixMinCap`. -/
theorem suffixMinCap_def (blks : List (ℕ × ℕ)) (l m : ℕ) :
    suffixMinCap blks l m =
      ((blockCapsAux 0 blks).drop m).foldr min (l - blockTotalLen blks) := rfl

/-- Evaluation of `suffixMinCap` for `blks.length ≤ m`. -/
theorem suffixMinCap_of_length_le {blks : List (ℕ × ℕ)} (l : ℕ) {m : ℕ} (hm : blks.length ≤ m) :
    suffixMinCap blks l m = l - blockTotalLen blks := by
  rw [suffixMinCap_def, List.drop_eq_nil_of_le (by simp [hm]), List.foldr_nil]

private theorem suffixMinCap_lt {blks : List (ℕ × ℕ)} (l : ℕ) {m : ℕ} (hm : m < blks.length) :
    suffixMinCap blks l m = min (blks[m].1 - 2 * blockPrefixSum blks m - blks[m].2 - 1)
      (suffixMinCap blks l (m + 1)) := by
  rw [suffixMinCap_def, suffixMinCap_def, List.drop_eq_getElem_cons (by simp [hm] :
    m < (blockCapsAux 0 blks).length), List.foldr_cons, getElem_blockCapsAux 0 blks hm]; simp

private theorem suffixMinCap_le_succ (blks : List (ℕ × ℕ)) (l m : ℕ) :
    suffixMinCap blks l m ≤ suffixMinCap blks l (m + 1) := by
  by_cases hm : m < blks.length
  · rw [suffixMinCap_lt l hm]; exact min_le_right _ _
  · rw [suffixMinCap_of_length_le l (by omega), suffixMinCap_of_length_le l (by omega)]

private theorem suffixMinCap_le_cap (blks : List (ℕ × ℕ)) (l : ℕ) {m j : ℕ} (hmj : m ≤ j)
    (hj : j < blks.length) :
    suffixMinCap blks l m ≤ blks[j].1 - 2 * blockPrefixSum blks j - blks[j].2 - 1 := by
  have hmono : ∀ {a b : ℕ}, a ≤ b → suffixMinCap blks l a ≤ suffixMinCap blks l b := by
    intro a b hab; induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact ih.trans (suffixMinCap_le_succ blks l k)
  exact (hmono hmj).trans (by rw [suffixMinCap_lt l hj]; exact min_le_left _ _)

private theorem suffixMinCap_eq_sub_or_exists (blks : List (ℕ × ℕ)) (l m : ℕ) :
    suffixMinCap blks l m = l - blockTotalLen blks ∨
      ∃ j, ∃ hj : j < blks.length, m ≤ j ∧
        suffixMinCap blks l m = blks[j].1 - 2 * blockPrefixSum blks j - blks[j].2 - 1 := by
  have hfold : ∀ (xs : List ℕ) (base : ℕ),
      xs.foldr min base = base ∨ ∃ x ∈ xs, xs.foldr min base = x := fun xs base ↦ by
    induction xs with
    | nil => exact Or.inl rfl
    | cons x xs ih =>
      rw [List.foldr_cons]; by_cases hle : x ≤ xs.foldr min base
      · rw [min_eq_left hle]; exact Or.inr ⟨x, by simp, rfl⟩
      · rw [min_eq_right (le_of_not_ge hle)]
        exact ih.elim Or.inl fun ⟨y, hy, hf⟩ ↦ Or.inr ⟨y, by simp [hy], hf⟩
  rw [suffixMinCap_def]
  rcases hfold ((blockCapsAux 0 blks).drop m) (l - blockTotalLen blks) with h | ⟨x, hx, hf⟩
  · exact Or.inl h
  · rcases List.mem_iff_getElem.mp hx with ⟨r, hr, rfl⟩
    have hm_r : m + r < blks.length := by rw [List.length_drop, length_blockCapsAux] at hr; omega
    exact Or.inr ⟨m + r, hm_r, by omega, by
      rw [hf, List.getElem_drop, getElem_blockCapsAux 0 blks hm_r]; simp⟩

/-- Width `l_{m+1}` (0-based `m`) inserted before block `m` (and at `m = blks.length`). -/
def factorWidth (blks : List (ℕ × ℕ)) (l m : ℕ) : ℕ :=
  if m = 0 then suffixMinCap blks l 0
  else suffixMinCap blks l m - suffixMinCap blks l (m - 1)

/-- Definitional formula for `factorWidth`. -/
theorem factorWidth_def (blks : List (ℕ × ℕ)) (l m : ℕ) :
    factorWidth blks l m = if m = 0 then suffixMinCap blks l 0
      else suffixMinCap blks l m - suffixMinCap blks l (m - 1) := rfl
/-- Evaluation of `factorWidth` at `0`. -/
@[simp] theorem factorWidth_zero (blks : List (ℕ × ℕ)) (l : ℕ) :
    factorWidth blks l 0 = suffixMinCap blks l 0 := rfl
/-- Evaluation of `factorWidth` at `m + 1`. -/
@[simp] theorem factorWidth_succ (blks : List (ℕ × ℕ)) (l m : ℕ) :
    factorWidth blks l (m + 1) = suffixMinCap blks l (m + 1) - suffixMinCap blks l m := rfl

/-- Trailing width `l_{t+1}` appended after the final block. -/
def factorTailWidth (blks : List (ℕ × ℕ)) (l : ℕ) : ℕ :=
  l - blockTotalLen blks - ((List.range blks.length).map (factorWidth blks l)).sum

/-- Definitional formula for `factorTailWidth`. -/
theorem factorTailWidth_def (blks : List (ℕ × ℕ)) (l : ℕ) :
    factorTailWidth blks l =
      l - blockTotalLen blks - ((List.range blks.length).map (factorWidth blks l)).sum := rfl

/-- Telescoping prefix sum of `factorWidth blks l`. -/
theorem sum_range_factorWidth (blks : List (ℕ × ℕ)) (l m : ℕ) :
    ((List.range m).map (factorWidth blks l)).sum =
      if m = 0 then 0 else suffixMinCap blks l (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih]
    cases m with | zero => simp | succ m' => have := suffixMinCap_le_succ blks l m'; simp; omega

/-- For nonempty `blks`, `factorTailWidth blks l = factorWidth blks l blks.length`. -/
theorem factorTailWidth_eq_factorWidth_length {blks : List (ℕ × ℕ)} (hne : blks ≠ []) (l : ℕ) :
    factorTailWidth blks l = factorWidth blks l blks.length := by
  have hpos := List.length_pos_of_ne_nil hne
  rw [factorTailWidth_def, sum_range_factorWidth, ite_eq_right_iff.mpr (by omega),
    factorWidth_def, ite_eq_right_iff.mpr (by omega), suffixMinCap_of_length_le l le_rfl]

/-- Cumulative-subtraction minimum formula for `factorWidth`. -/
theorem factorWidth_eq_cumulative_min (blks : List (ℕ × ℕ)) (l m : ℕ) :
    let s := ((List.range m).map (factorWidth blks l)).sum
    factorWidth blks l m =
      ((blockCapsAux 0 blks).drop m).foldr (fun c acc ↦ min (c - s) acc)
        (l - blockTotalLen blks - s) := by
  have hfold_sub : ∀ (xs : List ℕ) (base s : ℕ),
      xs.foldr (fun c acc ↦ min (c - s) acc) (base - s) = xs.foldr min base - s := by
    intro xs base s; induction xs with | nil => simp | cons c xs ih => simp [ih]; omega
  dsimp only; rw [hfold_sub, ← suffixMinCap_def, sum_range_factorWidth]; cases m <;> simp

/-! ### 3. Direct removal/reduction analysis and general `k`-block theorem -/

/-- Expanded free elements inserted around `blks` for target length `l`. -/
def expandBlockPool (blks : List (ℕ × ℕ)) (l : ℕ) : List ℕ :=
  List.range' 1 (factorWidth blks l 0) ++
    ((List.finRange blks.length).flatMap fun j ↦
      List.range' (blks[j.1].1 + blks[j.1].2) (factorWidth blks l (j.1 + 1)))

/-- Definitional formula for `expandBlockPool`. -/
theorem expandBlockPool_def (blks : List (ℕ × ℕ)) (l : ℕ) :
    expandBlockPool blks l = List.range' 1 (factorWidth blks l 0) ++
      ((List.finRange blks.length).flatMap fun j ↦
        List.range' (blks[j.1].1 + blks[j.1].2) (factorWidth blks l (j.1 + 1))) := rfl

/-- Explicit block-factor expanded column `T`. -/
def expandBlockFactors (blks : List (ℕ × ℕ)) (l : ℕ) : List ℕ :=
  List.range' 1 (factorWidth blks l 0) ++
    ((List.finRange blks.length).flatMap fun j ↦
      List.range' blks[j.1].1 blks[j.1].2 ++
        List.range' (blks[j.1].1 + blks[j.1].2) (factorWidth blks l (j.1 + 1)))

/-- Definitional formula for `expandBlockFactors`. -/
theorem expandBlockFactors_def (blks : List (ℕ × ℕ)) (l : ℕ) :
    expandBlockFactors blks l = List.range' 1 (factorWidth blks l 0) ++
      ((List.finRange blks.length).flatMap fun j ↦
        List.range' blks[j.1].1 blks[j.1].2 ++
          List.range' (blks[j.1].1 + blks[j.1].2) (factorWidth blks l (j.1 + 1))) := rfl

private theorem range'_add_two (u k : ℕ) :
    List.range' u (k + 2) = List.range' u k ++ [u + k, u + k + 1] := by
  rw [← List.range'_append, Nat.one_mul]; simp [List.range', Nat.add_assoc]

private theorem remCol_append_range'_even_removed (pref : List ℕ) {u w : ℕ}
    (hu_odd : ¬ Even u) (hw_even : Even w)
    (hbnd : w = 0 ∨ u ≤ 2 * pref.length - (remCol pref).length + 1) :
    remCol (pref ++ List.range' u w) = remCol pref ++ List.range' u w := by
  rcases hw_even with ⟨r, rfl⟩; induction r with
  | zero => simp
  | succ r ih =>
    have hprev := ih (Or.inr (hbnd.resolve_left (by omega)))
    have hsplit : List.range' u (r + 1 + (r + 1)) =
        List.range' u (r + r) ++ [u + (r + r), u + (r + r) + 1] := by
      rw [show r + 1 + (r + 1) = (r + r) + 2 by omega, range'_add_two]
    have hlen_le := length_remCol_le pref
    have hev_y : Even (u + (r + r) + 1) := by
      rcases (Nat.even_or_odd u).resolve_left hu_odd with ⟨k, _⟩; exact ⟨k + r + 1, by omega⟩
    have hlt_y : u + (r + r) + 1 < 2 * ((pref ++ List.range' u (r + r)).length + 2) -
        (remCol (pref ++ List.range' u (r + r))).length - 1 := by
      rw [hprev, List.length_append, List.length_append, List.length_range']
      have := hbnd.resolve_left (by omega); omega
    rw [hsplit, ← List.append_assoc, remCol_append_pair,
      ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hev_y, rfl, hlt_y⟩ hn, hprev, List.append_assoc]

private theorem remCol_append_range'_even_kept (pref : List ℕ) {a t : ℕ}
    (ha_odd : ¬ Even a) (ht_even : Even t)
    (hbnd : 2 * pref.length + t ≤ a + (remCol pref).length) :
    remCol (pref ++ List.range' a t) = remCol pref := by
  rcases ht_even with ⟨r, rfl⟩; induction r with
  | zero => simp
  | succ r ih =>
    have hprev := ih (by omega)
    have hsplit : List.range' a (r + 1 + (r + 1)) =
        List.range' a (r + r) ++ [a + (r + r), a + (r + r) + 1] := by
      rw [show r + 1 + (r + 1) = (r + r) + 2 by omega, range'_add_two]
    have hlen_le := length_remCol_le pref
    have hnot : ¬ (Even (a + (r + r) + 1) ∧ a + (r + r) + 1 = a + (r + r) + 1 ∧
        a + (r + r) + 1 < 2 * ((pref ++ List.range' a (r + r)).length + 2) -
          (remCol (pref ++ List.range' a (r + r))).length - 1) := by
      rintro ⟨_, _, hlt⟩; rw [hprev, List.length_append, List.length_range'] at hlt; omega
    have hodd_x : ¬ Even (a + (r + r)) := fun ⟨k, _⟩ ↦ ha_odd ⟨k - r, by omega⟩
    rw [hsplit, ← List.append_assoc, remCol_append_pair,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot, remCol_append_singleton_eq_of_odd hodd_x, hprev]

private theorem map_toList_blocks_empty_tail (blks : List (ℕ × ℕ)) :
    ((blks.map fun p ↦ ⟨p.1, p.2, []⟩).map PairedBlock.toList).flatten =
      blks.flatMap (fun p ↦ List.range' p.1 p.2) := by
  induction blks with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, PairedBlock.toList_def,
      List.append_nil]; rw [ih]

private theorem flatMap_finRange_congr {α : Type*} (k : ℕ) (g : Fin k → List α)
    (f : ℕ → List α) (hgf : ∀ j : Fin k, g j = f j.1) :
    (List.finRange k).flatMap g = (List.range k).flatMap f := by
  have hm : (List.finRange k).map g = (List.range k).map f :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simpa using hgf ⟨i, by simpa using hi⟩
  simpa [List.flatMap_def] using congrArg List.flatten hm

/-- **General `k`-block inverse reduction theorem**: for any nonempty
sequence of paired blocks `blks` with odd starts `a_j`, even lengths `t_j ≥ 2`, and gaps
`a_{j+1} ≥ a_j + t_j + 2` forming `G.1.colList` of total height `t ≤ min l (2n - l)` with
`Even (l - t)` (using the sharp length-`l_{j+1}` post-block upper endpoint
`a_j + t_j + l_{j+1} - 1` documented in `README.md` `## Formalization Notes` and
`Errata.lean`): 1. Every block start satisfies `2 * (∑_{i < j} t_i) + t_j + 1 ≤ a_j`. 2. Every
expansion width `l₁, ..., l_k, l_{t+1}` (`factorWidth blks l m`) is even and their sum equals
`l - t`. 3. The explicit column `T := expandBlockFactors blks l` equals `expCol n l G.1.colList`,
is a strict bounded column of length `l`, has `remCol T = expandBlockPool blks l`, `redCol T =
G.1.colList`, and `ofColList hT = exp hl ⟨⟨t, ht, heven⟩, G⟩`. -/
theorem thm_intervals {n l : ℕ} (hl : l ≤ 2 * n) (blks : List (ℕ × ℕ))
    (hblks_ne : blks ≠ [])
    (hblks_spec : ∀ p ∈ blks, ¬ Even p.1 ∧ Even p.2 ∧ 2 ≤ p.2)
    (hblks_sep : ∀ j (hj : j + 1 < blks.length), blks[j].1 + blks[j].2 + 2 ≤ blks[j + 1].1)
    (ht : blockTotalLen blks ≤ min l (2 * n - l))
    (heven : Even (l - blockTotalLen blks))
    (G : SymplecticTableau n (YoungDiagram.vertical (blockTotalLen blks)))
    (hG : G.1.colList = blks.flatMap (fun p ↦ List.range' p.1 p.2)) :
    (∀ j (hj : j < blks.length), 2 * blockPrefixSum blks j + blks[j].2 + 1 ≤ blks[j].1) ∧
    (∀ m ≤ blks.length, Even (factorWidth blks l m)) ∧
    ((List.range (blks.length + 1)).map (factorWidth blks l)).sum = l - blockTotalLen blks ∧
    expandBlockFactors blks l = expCol n l G.1.colList ∧
    IsStrictBoundedColumn n l (expandBlockFactors blks l) ∧
    remCol (expandBlockFactors blks l) = expandBlockPool blks l ∧
    redCol (expandBlockFactors blks l) = G.1.colList ∧
    ∃ hT : IsStrictBoundedColumn n l (expandBlockFactors blks l),
      ofColList hT = exp hl ⟨⟨blockTotalLen blks, ht, heven⟩, G⟩ := by
  set a := G.1.colList
  have ha_col := G.1.isStrictBoundedColumn_colList
  have ha_sym := BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.2
  let d : SymplecticBlockDecomp := ⟨[], blks.map fun p ↦ ⟨p.1, p.2, []⟩⟩
  have hd_to : d.toList = a := by
    rw [SymplecticBlockDecomp.toList_def, List.nil_append, map_toList_blocks_empty_tail, hG]
  have hd_can : d.IsCanonical := by
    rw [SymplecticBlockDecomp.isCanonical_def, hd_to]
    refine ⟨G.1.pairwise_lt_colList, fun x hx ↦ (G.1.mem_colList_bounds x hx).1,
      fun _ hx ↦ by simp [d] at hx, ?_, ?_⟩
    · intro blk hblk; rcases List.mem_map.mp hblk with ⟨p, hp, rfl⟩
      rcases hblks_spec p hp with ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3, by simp⟩
    · intro j hj _; simp only [d, List.length_map, List.getElem_map] at hj ⊢
      have := hblks_sep j hj; omega
  have hdec_eq : decomposeCol a = d := (decomposeCol_unique hd_can hd_to).symm
  have hd_pref : ∀ j, d.prefixLen j = blockPrefixSum blks j := fun j ↦ by
    rw [SymplecticBlockDecomp.prefixLen_def, blockPrefixSum_def]
    simp only [d, List.length_nil, Nat.zero_add, ← List.map_take, List.map_map]; congr 2
  have hstart_ge : ∀ j (hj : j < blks.length),
      2 * blockPrefixSum blks j + blks[j].2 + 1 ≤ blks[j].1 := fun j hj ↦ by
    have hj' : j < (decomposeCol G.1.colList).blocks.length := by
      simpa [show G.1.colList = a from rfl, hdec_eq, d] using hj
    have h := block_start_ge_of_symplecticTableau G hj'
    simpa [show G.1.colList = a from rfl, hdec_eq, d, hd_pref j] using h
  have hcap_even : ∀ j (hj : j < blks.length),
      Even (blks[j].1 - 2 * blockPrefixSum blks j - blks[j].2 - 1) := fun j hj ↦ by
    simpa [SymplecticBlockDecomp.blockCap_def, hd_pref j, d] using
      (d.blockCap_spec hd_can (hd_to.symm ▸ ha_sym) ⟨j, by simp [d, hj]⟩).2
  have hsuf_even : ∀ m, Even (suffixMinCap blks l m) := fun m ↦
    (suffixMinCap_eq_sub_or_exists blks l m).elim (fun h ↦ h ▸ heven)
      fun ⟨j, hj, _, h⟩ ↦ h ▸ hcap_even j hj
  have hwidth_even : ∀ m ≤ blks.length, Even (factorWidth blks l m) := fun m _ ↦ by
    cases m with
    | zero => exact hsuf_even 0
    | succ m' =>
      rw [factorWidth_succ]; have := suffixMinCap_le_succ blks l m'
      rcases hsuf_even m' with ⟨r, _⟩; rcases hsuf_even (m' + 1) with ⟨s, _⟩
      exact ⟨s - r, by omega⟩
  have hsum_widths : ((List.range (blks.length + 1)).map (factorWidth blks l)).sum =
      l - blockTotalLen blks := by
    rw [sum_range_factorWidth]; simp [suffixMinCap_of_length_le l le_rfl]
  have hk_pos : 0 < blks.length := List.length_pos_of_ne_nil hblks_ne
  have hgap_0 : 1 + factorWidth blks l 0 ≤ blks[0].1 := by
    have := suffixMinCap_le_cap blks l (Nat.zero_le 0) hk_pos; have := hstart_ge 0 hk_pos
    have := (hblks_spec blks[0] (List.getElem_mem hk_pos)).2.2
    rw [blockPrefixSum_zero, Nat.mul_zero] at *; rw [factorWidth_zero]; omega
  have hgap_mid : ∀ j (hj : j + 1 < blks.length),
      blks[j].1 + blks[j].2 + factorWidth blks l (j + 1) ≤ blks[j + 1].1 := by
    intro j hj; have hj0 : j < blks.length := by omega
    have hj_cap := suffixMinCap_lt l hj0; rw [factorWidth_succ]
    by_cases hle : suffixMinCap blks l (j + 1) ≤
        blks[j].1 - 2 * blockPrefixSum blks j - blks[j].2 - 1
    · rw [hj_cap, min_eq_right hle, Nat.sub_self, Nat.add_zero]; have := hblks_sep j hj; omega
    · have : suffixMinCap blks l j = blks[j].1 - 2 * blockPrefixSum blks j - blks[j].2 - 1 :=
        hj_cap.trans (min_eq_left (le_of_not_ge hle))
      have := suffixMinCap_le_cap blks l (le_refl (j + 1)) hj
      have := blockPrefixSum_succ_eq hj0; have := hstart_ge j hj0; have := hstart_ge (j + 1) hj
      have := (hblks_spec blks[j + 1] (List.getElem_mem hj)).2.2; omega
  have hk1 : blks.length - 1 < blks.length := Nat.sub_lt hk_pos Nat.one_pos
  have hgap_tail :
      blks[blks.length - 1].1 + blks[blks.length - 1].2 + factorWidth blks l blks.length ≤
        2 * n + 1 := by
    have hlast_mem : blks[blks.length - 1].1 + blks[blks.length - 1].2 - 1 ∈ a := by
      rw [hG, List.mem_flatMap]; have := (hblks_spec _ (List.getElem_mem hk1)).2.2
      exact ⟨blks[blks.length - 1], List.getElem_mem hk1,
        List.mem_range'.mpr ⟨blks[blks.length - 1].2 - 1, by omega, by omega⟩⟩
    have := (ha_col.2.2 _ hlast_mem).2
    have hpref_tot := blockPrefixSum_succ_eq hk1
    have hsm := suffixMinCap_lt l hk1
    have hlen_eq : blks.length - 1 + 1 = blks.length := by omega
    rw [hlen_eq, blockPrefixSum_of_length_le le_rfl] at hpref_tot
    rw [hlen_eq, suffixMinCap_of_length_le l le_rfl] at hsm
    rw [factorWidth_def, ite_eq_right_iff.mpr (by omega), suffixMinCap_of_length_le l le_rfl]
    have := hstart_ge (blks.length - 1) hk1; have := (le_min_iff.mp ht).2
    by_cases hle : l - blockTotalLen blks ≤
        blks[blks.length - 1].1 - 2 * blockPrefixSum blks (blks.length - 1) -
          blks[blks.length - 1].2 - 1
    · rw [hsm, min_eq_right hle, Nat.sub_self, Nat.add_zero]; omega
    · rw [hsm, min_eq_left (le_of_not_ge hle)]; omega
  have hsep_all : ∀ {i j : ℕ} (_ : i < blks.length) (hj : j < blks.length), i < j →
      blks[i].1 + blks[i].2 + 2 ≤ blks[j].1 := by
    intro i j _ hj hij; induction j, hij using Nat.le_induction with
    | base => exact hblks_sep i hj
    | succ j _ ih => have := hblks_sep j hj; have := ih (by omega); omega
  let itemFac (j : ℕ) : List ℕ := List.range' blks[j]!.1 blks[j]!.2 ++
    List.range' (blks[j]!.1 + blks[j]!.2) (factorWidth blks l (j + 1))
  let itemPool (j : ℕ) : List ℕ :=
    List.range' (blks[j]!.1 + blks[j]!.2) (factorWidth blks l (j + 1))
  let prefFac (m : ℕ) : List ℕ :=
    List.range' 1 (factorWidth blks l 0) ++ (List.range m).flatMap itemFac
  let prefPool (m : ℕ) : List ℕ :=
    List.range' 1 (factorWidth blks l 0) ++ (List.range m).flatMap itemPool
  have ha_mem_iff : ∀ x, x ∈ a ↔
      ∃ j, ∃ hj : j < blks.length, x ∈ List.range' blks[j].1 blks[j].2 := by
    intro x; rw [hG, List.mem_flatMap]; exact ⟨fun ⟨_, hp, hx⟩ ↦
      let ⟨j, hj, h⟩ := List.getElem_of_mem hp; ⟨j, hj, h ▸ hx⟩,
      fun ⟨j, hj, hx⟩ ↦ ⟨blks[j], List.getElem_mem hj, hx⟩⟩
  have hpref : ∀ m ≤ blks.length,
      (prefFac m).Pairwise (· < ·) ∧ (∀ x ∈ prefFac m, 1 ≤ x ∧ x ≤ 2 * n) ∧
      (∀ (hm_lt : m < blks.length), ∀ x ∈ prefFac m, x < blks[m].1) ∧
      (prefFac m).length = suffixMinCap blks l m + blockPrefixSum blks m ∧
      remCol (prefFac m) = prefPool m ∧ (prefPool m).length = suffixMinCap blks l m ∧
      (∀ x ∈ prefPool m, x ∉ a) := by
    intro m hm; induction m with
    | zero =>
      have h0 : prefFac 0 = List.range' 1 (factorWidth blks l 0) := by simp [prefFac]
      have hp0 : prefPool 0 = prefFac 0 := by simp [prefFac, prefPool]
      have hlast0 : blks[0].1 ≤ 2 * n := (ha_col.2.2 _ ((ha_mem_iff _).mpr ⟨0, hk_pos,
        List.mem_range'.mpr ⟨0, lt_of_lt_of_le (by decide)
          (hblks_spec _ (List.getElem_mem hk_pos)).2.2, by simp⟩⟩)).2
      refine ⟨?_, fun x hx ↦ ?_, fun _ x hx ↦ ?_, by simp [h0], ?_, by simp [hp0, h0],
        fun x hx hxa ↦ ?_⟩
      · rw [h0]; exact List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by simp; omega
      · rw [h0, List.mem_range'] at hx; omega
      · rw [h0, List.mem_range'] at hx; omega
      · rw [hp0, h0, ← List.nil_append (List.range' 1 _), remCol_append_range'_even_removed []
          (by decide) (hwidth_even 0 (Nat.zero_le _)) (Or.inr (by simp)), remCol_nil,
          List.nil_append]
      · rw [hp0, h0, List.mem_range'] at hx
        rcases (ha_mem_iff x).mp hxa with ⟨j, hj, hxj⟩; rw [List.mem_range'] at hxj
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · omega
        · have := hsep_all hk_pos hj hj0; omega
    | succ m ih =>
      rcases ih (by omega) with ⟨ih_pair, ih_bnd, ih_lt, ih_len, ih_rem, ih_plen, ih_disj⟩
      have hm_lt : m < blks.length := by omega
      have hsp := hblks_spec blks[m] (List.getElem_mem hm_lt)
      set a_m := blks[m].1; set t_m := blks[m].2; set w := factorWidth blks l (m + 1)
      have hfac_succ : prefFac (m + 1) =
          (prefFac m ++ List.range' a_m t_m) ++ List.range' (a_m + t_m) w := by
        simp only [prefFac, List.range_succ, List.flatMap_append, List.flatMap_singleton,
          itemFac, getElem!_pos blks m hm_lt, List.append_assoc]; rfl
      have hpool_succ : prefPool (m + 1) = prefPool m ++ List.range' (a_m + t_m) w := by
        simp only [prefPool, List.range_succ, List.flatMap_append, List.flatMap_singleton,
          itemPool, getElem!_pos blks m hm_lt, List.append_assoc]; rfl
      have hmid_rem : remCol (prefFac m ++ List.range' a_m t_m) = prefPool m := by
        rw [remCol_append_range'_even_kept (prefFac m) hsp.1 hsp.2.1, ih_rem]
        rw [ih_len, ih_rem, ih_plen]
        have := suffixMinCap_le_cap blks l (le_refl m) hm_lt; have := hstart_ge m hm_lt; omega
      have hodd_at : ¬ Even (a_m + t_m) := by
        rcases hsp.2.1 with ⟨k, _⟩; exact fun ⟨s, _⟩ ↦ hsp.1 ⟨s - k, by omega⟩
      have hbnd_w : w = 0 ∨ a_m + t_m ≤ 2 * (prefFac m ++ List.range' a_m t_m).length -
          (remCol (prefFac m ++ List.range' a_m t_m)).length + 1 := by
        by_cases hw0 : w = 0
        · exact Or.inl hw0
        · refine Or.inr ?_
          have hlt_sm : suffixMinCap blks l m < suffixMinCap blks l (m + 1) := by
            dsimp only [w] at hw0; rw [factorWidth_succ] at hw0; omega
          have hlt_m := suffixMinCap_lt l hm_lt
          have : suffixMinCap blks l m = a_m - 2 * blockPrefixSum blks m - t_m - 1 :=
            hlt_m.trans (min_eq_left (by rw [hlt_m] at hlt_sm; omega))
          rw [hmid_rem, ih_plen, List.length_append, ih_len, List.length_range']
          have := hstart_ge m hm_lt; omega
      have hfull_rem : remCol (prefFac (m + 1)) = prefPool (m + 1) := by
        rw [hfac_succ,
          remCol_append_range'_even_removed _ hodd_at (hwidth_even (m + 1) hm) hbnd_w,
          hmid_rem, hpool_succ]
      have hle_suf := suffixMinCap_le_succ blks l m
      have hfull_plen : (prefPool (m + 1)).length = suffixMinCap blks l (m + 1) := by
        rw [hpool_succ, List.length_append, ih_plen, List.length_range']
        dsimp only [w]; rw [factorWidth_succ]; omega
      have hfull_len : (prefFac (m + 1)).length =
          suffixMinCap blks l (m + 1) + blockPrefixSum blks (m + 1) := by
        rw [hfac_succ, List.length_append, List.length_append, ih_len, List.length_range',
          List.length_range', blockPrefixSum_succ_eq hm_lt]
        dsimp only [w]; rw [factorWidth_succ]; omega
      have hfull_pair : (prefFac (m + 1)).Pairwise (· < ·) := by
        have htw : List.range' a_m t_m ++ List.range' (a_m + t_m) w =
            List.range' a_m (t_m + w) := by rw [← List.range'_append, Nat.one_mul]
        rw [hfac_succ, List.append_assoc, htw, List.pairwise_append]
        exact ⟨ih_pair, List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by simp; omega,
          fun x hx y hy ↦ by have := ih_lt hm_lt x hx; rw [List.mem_range'] at hy; omega⟩
      have hnext_bnd : ∀ x ∈ List.range' (a_m + t_m) w,
          1 ≤ x ∧ x ≤ 2 * n ∧ (∀ hm1 : m + 1 < blks.length, x < blks[m + 1].1) := by
        intro x hx; rw [List.mem_range'] at hx; refine ⟨by omega, ?_, fun hm1 ↦ ?_⟩
        · by_cases hm1 : m + 1 < blks.length
          · have hmem : blks[m + 1].1 ∈ a := (ha_mem_iff _).mpr ⟨m + 1, hm1, List.mem_range'.mpr
              ⟨0, lt_of_lt_of_le (by decide) (hblks_spec _ (List.getElem_mem hm1)).2.2, by simp⟩⟩
            have := (ha_col.2.2 _ hmem).2; have := hgap_mid m hm1; omega
          · obtain rfl : m = blks.length - 1 := by omega
            have := hgap_tail; have hm_eq : (blks.length - 1) + 1 = blks.length := by omega
            dsimp only [a_m, t_m, w] at hx ⊢; rw [hm_eq] at hx; omega
        · have := hgap_mid m hm1; omega
      refine ⟨hfull_pair, fun x hx ↦ ?_, fun hm1 x hx ↦ ?_, hfull_len, hfull_rem, hfull_plen,
        fun x hx hxa ↦ ?_⟩
      · rw [hfac_succ, List.mem_append, List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · exact ih_bnd x hx
        · exact ha_col.2.2 x ((ha_mem_iff x).mpr ⟨m, hm_lt, hx⟩)
        · exact ⟨(hnext_bnd x hx).1, (hnext_bnd x hx).2.1⟩
      · rw [hfac_succ, List.mem_append, List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · have := ih_lt hm_lt x hx; have := hblks_sep m hm1; omega
        · rw [List.mem_range'] at hx; have := hblks_sep m hm1; omega
        · exact (hnext_bnd x hx).2.2 hm1
      · rw [hpool_succ, List.mem_append] at hx
        rcases hx with hx | hx
        · exact ih_disj x hx hxa
        · rcases (ha_mem_iff x).mp hxa with ⟨j, hj, hxj⟩; rw [List.mem_range'] at hx hxj
          rcases Nat.lt_trichotomy j m with hjm | rfl | hmj
          · have := hsep_all hj hm_lt hjm; omega
          · omega
          · have hm1 : m + 1 < blks.length := by omega
            have := (hnext_bnd x (List.mem_range'.mpr hx)).2.2 hm1
            rcases eq_or_lt_of_le (show m + 1 ≤ j by omega) with rfl | hlt
            · omega
            · have := hsep_all hm1 hj hlt; omega
  have hfac_eq : expandBlockFactors blks l = prefFac blks.length := by
    rw [expandBlockFactors_def]; dsimp only [prefFac]; congr 1
    exact flatMap_finRange_congr _ _ itemFac fun j ↦ by simp [itemFac]
  have hpool_eq : expandBlockPool blks l = prefPool blks.length := by
    rw [expandBlockPool_def]; dsimp only [prefPool]; congr 1
    exact flatMap_finRange_congr _ _ itemPool fun j ↦ by simp [itemPool]
  rcases hpref blks.length le_rfl with ⟨hpair, hbnd, _, hlen, hrem, _, hdisj⟩
  rw [← hfac_eq] at hpair hbnd hlen hrem; rw [← hpool_eq] at hrem hdisj
  have hstrict : IsStrictBoundedColumn n l (expandBlockFactors blks l) := by
    refine ⟨?_, hpair, hbnd⟩
    rw [hlen, suffixMinCap_of_length_le l le_rfl, blockPrefixSum_of_length_le le_rfl]
    have := (le_min_iff.mp ht).1; omega
  have hred : redCol (expandBlockFactors blks l) = a := by
    rw [redCol_def, hrem]
    refine eq_of_pairwise_lt_of_mem_iff (hpair.filter _) ha_col.2.1 fun x ↦ ?_
    have hfac_mem : x ∈ expandBlockFactors blks l ↔ x ∈ a ∨ x ∈ expandBlockPool blks l := by
      simp only [expandBlockFactors_def, expandBlockPool_def, List.mem_append, List.mem_flatMap,
        List.mem_finRange, true_and, ha_mem_iff]
      exact ⟨fun h ↦ h.elim (fun h' ↦ Or.inr (Or.inl h')) fun ⟨j, hj⟩ ↦
        hj.elim (fun hx ↦ Or.inl ⟨j.1, j.isLt, hx⟩) fun hx ↦ Or.inr (Or.inr ⟨j, hx⟩),
        fun h ↦ h.elim (fun ⟨j, hj, hx⟩ ↦ Or.inr ⟨⟨j, hj⟩, Or.inl hx⟩)
          fun h' ↦ h'.elim Or.inl fun ⟨j, hx⟩ ↦ Or.inr ⟨j, Or.inr hx⟩⟩
    simp only [List.mem_filter, decide_eq_true_eq, hfac_mem]
    exact ⟨fun ⟨hx, hnx⟩ ↦ hx.resolve_right hnx,
      fun hxa ↦ ⟨Or.inl hxa, fun hxp ↦ hdisj x hxp hxa⟩⟩
  have hcol_eq : expandBlockFactors blks l = expCol n l a :=
    eq_expCol_of_redCol_eq hstrict ha_col ha_sym hl ht heven hred
  refine ⟨hstart_ge, hwidth_even, hsum_widths, hcol_eq, hstrict, hrem, hred, hstrict, ?_⟩
  refine (boundedSSYTColEquiv n l).injective (Subtype.ext ?_)
  rw [boundedSSYTColEquiv_apply, boundedSSYTColEquiv_apply, colList_ofColList, hcol_eq, exp_def,
    colList_expColTableau]

private theorem thm_intervals_cast {n l t : ℕ} (hl : l ≤ 2 * n) (blks : List (ℕ × ℕ))
    (hne : blks ≠ []) (hspec : ∀ p ∈ blks, ¬ Even p.1 ∧ Even p.2 ∧ 2 ≤ p.2)
    (hsep : ∀ j (hj : j + 1 < blks.length), blks[j].1 + blks[j].2 + 2 ≤ blks[j + 1].1)
    (htot : blockTotalLen blks = t) (ht : t ≤ min l (2 * n - l)) (heven : Even (l - t))
    (G : SymplecticTableau n (YoungDiagram.vertical t))
    (hG : G.1.colList = blks.flatMap (fun p ↦ List.range' p.1 p.2)) :
    (∀ j (hj : j < blks.length), 2 * blockPrefixSum blks j + blks[j].2 + 1 ≤ blks[j].1) ∧
    (∀ m ≤ blks.length, Even (factorWidth blks l m)) ∧
    expandBlockFactors blks l = expCol n l G.1.colList ∧
    IsStrictBoundedColumn n l (expandBlockFactors blks l) ∧
    remCol (expandBlockFactors blks l) = expandBlockPool blks l ∧
    redCol (expandBlockFactors blks l) = G.1.colList ∧
    ∃ hT : IsStrictBoundedColumn n l (expandBlockFactors blks l),
      ofColList hT = exp hl ⟨⟨t, ht, heven⟩, G⟩ := by
  subst htot; have h := thm_intervals hl blks hne hspec hsep ht heven G hG
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

private theorem eval_col_example {n l t : ℕ} {a T rem : List ℕ}
    (h : IsStrictBoundedColumn n l T ∧ IsStrictBoundedColumn n t a ∧ IsSymplecticCol a ∧
      l ≤ 2 * n ∧ t ≤ min l (2 * n - l) ∧ Even (l - t) ∧ remCol T = rem ∧ redCol T = a) :
    T = expCol n l a ∧ IsStrictBoundedColumn n l T ∧ remCol T = rem ∧ redCol T = a :=
  ⟨eq_expCol_of_redCol_eq h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.2,
    h.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-! ### 4. Two-block specialization and Example L1698 -/

/-- **Two-block inverse reduction theorem**: for two paired blocks `A₁` (`a₁` odd, even length
`t₁ ≥ 2`) and `A₂` (`a₂` odd, even `t₂ ≥ 2`, `a₁ + t₁ + 2 ≤ a₂`) forming `G.1.colList` with
`t₁ + t₂ ≤ min l (2n - l)` and `Even (l - (t₁ + t₂))`, we have `t₁ + 1 ≤ a₁`, `2 * t₁ + t₂ +
1 ≤ a₂`, even widths `l₁, l₂, l_tail`, and `T = expCol n l G.1.colList` realizing `exp hl
⟨⟨t₁ + t₂, ht, heven⟩, G⟩`. -/
theorem lem_reductionsurj2 {n l t₁ t₂ a₁ a₂ : ℕ} (hl : l ≤ 2 * n)
    (ht1_pos : 2 ≤ t₁) (ht2_pos : 2 ≤ t₂) (ht1_even : Even t₁) (ht2_even : Even t₂)
    (ht : t₁ + t₂ ≤ min l (2 * n - l)) (heven : Even (l - (t₁ + t₂)))
    (ha1_odd : ¬ Even a₁) (ha2_odd : ¬ Even a₂) (hsep : a₁ + t₁ + 2 ≤ a₂)
    (G : SymplecticTableau n (YoungDiagram.vertical (t₁ + t₂)))
    (hG : G.1.colList = List.range' a₁ t₁ ++ List.range' a₂ t₂) :
    let l₁ := min (a₁ - t₁ - 1) (min (a₂ - 2 * t₁ - t₂ - 1) (l - (t₁ + t₂)))
    let l₂ := min (a₂ - 2 * t₁ - t₂ - 1 - l₁) (l - (t₁ + t₂) - l₁)
    let l_tail := l - (t₁ + t₂) - (l₁ + l₂)
    let T := List.range' 1 l₁ ++ List.range' a₁ t₁ ++ List.range' (a₁ + t₁) l₂ ++
      List.range' a₂ t₂ ++ List.range' (a₂ + t₂) l_tail
    t₁ + 1 ≤ a₁ ∧ 2 * t₁ + t₂ + 1 ≤ a₂ ∧ Even l₁ ∧ Even l₂ ∧ Even l_tail ∧
      T = expCol n l G.1.colList ∧ IsStrictBoundedColumn n l T ∧
      remCol T = List.range' 1 l₁ ++ List.range' (a₁ + t₁) l₂ ++ List.range' (a₂ + t₂) l_tail ∧
      redCol T = G.1.colList ∧
      ∃ hT : IsStrictBoundedColumn n l T, ofColList hT = exp hl ⟨⟨t₁ + t₂, ht, heven⟩, G⟩ := by
  let blks : List (ℕ × ℕ) := [(a₁, t₁), (a₂, t₂)]
  have htot : blockTotalLen blks = t₁ + t₂ := by simp [blks]
  have hthm := thm_intervals_cast hl blks (by simp [blks])
    (fun p hp ↦ by
      simp only [blks, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨‹_›, ‹_›, ‹_›⟩)
    (fun j hj ↦ by
      obtain rfl : j = 0 := by simp [blks] at hj; omega
      simpa [blks] using hsep)
    htot ht heven G (by rw [hG]; simp [blks])
  have hw0 : factorWidth blks l 0 =
      min (a₁ - t₁ - 1) (min (a₂ - 2 * t₁ - t₂ - 1) (l - (t₁ + t₂))) := by
    simp [blks, factorWidth, suffixMinCap, blockCapsAux, htot]
  have hw1 : factorWidth blks l 1 = min (a₂ - 2 * t₁ - t₂ - 1 - factorWidth blks l 0)
      (l - (t₁ + t₂) - factorWidth blks l 0) := by
    simpa [blks, blockCapsAux, htot] using factorWidth_eq_cumulative_min blks l 1
  have hw2 : factorWidth blks l 2 =
      l - (t₁ + t₂) - (factorWidth blks l 0 + factorWidth blks l 1) := by
    simpa [blks, blockCapsAux, htot, List.range_succ] using factorWidth_eq_cumulative_min blks l 2
  have hb0 := hthm.1 0 (by simp [blks]); have hb1 := hthm.1 1 (by simp [blks])
  simp only [blks, List.getElem_cons_zero, List.getElem_cons_succ, blockPrefixSum_zero,
    blockPrefixSum_cons_succ, Nat.add_zero] at hb0 hb1
  dsimp only; rw [← hw0, ← hw1, ← hw2]
  have hfac : List.range' 1 (factorWidth blks l 0) ++ List.range' a₁ t₁ ++
      List.range' (a₁ + t₁) (factorWidth blks l 1) ++ List.range' a₂ t₂ ++
      List.range' (a₂ + t₂) (factorWidth blks l 2) = expandBlockFactors blks l := by
    simp [expandBlockFactors, blks, List.finRange_succ, List.append_assoc]
  have hpool : List.range' 1 (factorWidth blks l 0) ++
      List.range' (a₁ + t₁) (factorWidth blks l 1) ++
      List.range' (a₂ + t₂) (factorWidth blks l 2) = expandBlockPool blks l := by
    simp [expandBlockPool, blks, List.finRange_succ, List.append_assoc]
  rw [hfac, hpool]
  exact ⟨by omega, by omega, hthm.2.1 0 (by simp [blks]), hthm.2.1 1 (by simp [blks]),
    hthm.2.1 2 (by simp [blks]), hthm.2.2.1, hthm.2.2.2.1, hthm.2.2.2.2.1,
    hthm.2.2.2.2.2.1, hthm.2.2.2.2.2.2⟩

/-- **Concrete two-block expansion (1)**: at `n = 12, l = 12`, `[9, 10, 17, 18, 19, 20]` expands
to `[1, 2, 3, 4, 5, 6, 9, 10, 17, 18, 19, 20]`. -/
theorem example_L1145_one :
    let a := [9, 10, 17, 18, 19, 20]
    let T := [1, 2, 3, 4, 5, 6, 9, 10, 17, 18, 19, 20]
    T = expCol 12 12 a ∧ IsStrictBoundedColumn 12 12 T ∧
      remCol T = [1, 2, 3, 4, 5, 6] ∧ redCol T = a :=
  eval_col_example (t := 6) (by decide)

/-- **Concrete two-block expansion (2)**: at `n = 12, l = 16`, `[9, 10, 17, 18, 19, 20]` expands
to `[1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 17, 18, 19, 20, 21, 22]`. -/
theorem example_L1145_two :
    let a := [9, 10, 17, 18, 19, 20]
    let T := [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 17, 18, 19, 20, 21, 22]
    T = expCol 12 16 a ∧ IsStrictBoundedColumn 12 16 T ∧
      remCol T = [1, 2, 3, 4, 5, 6, 11, 12, 21, 22] ∧ redCol T = a :=
  eval_col_example (t := 6) (by decide)

/-- **Concrete two-block expansion (3, repaired)**: at `n = 12, l = 16`, `[9, 10, 11, 12, 19,
20]` expands to `[1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22]`. -/
theorem example_L1145_three :
    let a := [9, 10, 11, 12, 19, 20]
    let T := [1, 2, 3, 4, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22]
    T = expCol 12 16 a ∧ IsStrictBoundedColumn 12 16 T ∧
      remCol T = [1, 2, 3, 4, 13, 14, 15, 16, 21, 22] ∧ redCol T = a :=
  eval_col_example (t := 6) (by decide)

/-- **Concrete two-block expansion (4)**: at `n = 12, l = 12`, `[9, 10, 11, 12, 17, 18, 19, 20]`
expands to `[1, 2, 3, 4, 9, 10, 11, 12, 17, 18, 19, 20]`. -/
theorem example_L1145_four :
    let a := [9, 10, 11, 12, 17, 18, 19, 20]
    let T := [1, 2, 3, 4, 9, 10, 11, 12, 17, 18, 19, 20]
    T = expCol 12 12 a ∧ IsStrictBoundedColumn 12 12 T ∧
      remCol T = [1, 2, 3, 4] ∧ redCol T = a :=
  eval_col_example (t := 8) (by decide)

/-- **Concrete two-block expansion (5)**: at `n = 12, l = 16`, `[9, 10, 11, 12, 15, 16, 17, 18]`
expands to `[1, 2, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]`. -/
theorem example_L1145_five :
    let a := [9, 10, 11, 12, 15, 16, 17, 18]
    let T := [1, 2, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
    T = expCol 12 16 a ∧ IsStrictBoundedColumn 12 16 T ∧
      remCol T = [1, 2, 19, 20, 21, 22, 23, 24] ∧ redCol T = a :=
  eval_col_example (t := 8) (by decide)

/-- **Concrete two-block expansion (6)**: at `n = 12, l = 14`, `[9, 10, 11, 12, 15, 16, 17, 18,
19, 20]` expands to `[9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]`. -/
theorem example_L1145_six :
    let a := [9, 10, 11, 12, 15, 16, 17, 18, 19, 20]
    let T := [9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
    T = expCol 12 14 a ∧ IsStrictBoundedColumn 12 14 T ∧
      remCol T = [21, 22, 23, 24] ∧ redCol T = a :=
  eval_col_example (t := 10) (by decide)

/-! ### 5. Concrete three-block examples (Example L1985) -/

/-- **Concrete three-block expansion (1)**: at `n = 20, l = 16`, `[9, 10, 11, 12, 15, 16, 17,
18, 21, 22, 23, 24]` expands to `[9, 10, 11, 12, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27,
28]`. -/
theorem example_L1206_one :
    let a := [9, 10, 11, 12, 15, 16, 17, 18, 21, 22, 23, 24]
    let T := [9, 10, 11, 12, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28]
    T = expCol 20 16 a ∧ IsStrictBoundedColumn 20 16 T ∧
      remCol T = [25, 26, 27, 28] ∧ redCol T = a :=
  eval_col_example (t := 12) (by decide)

/-- **Concrete three-block expansion (2)**: at `n = 20, l = 18`, `[9, 10, 11, 12, 15, 16, 21,
22, 23, 24, 25, 26]` expands to `[1, 2, 9, 10, 11, 12, 15, 16, 21, 22, 23, 24, 25, 26, 27,
28, 29, 30]`. -/
theorem example_L1206_two :
    let a := [9, 10, 11, 12, 15, 16, 21, 22, 23, 24, 25, 26]
    let T := [1, 2, 9, 10, 11, 12, 15, 16, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]
    T = expCol 20 18 a ∧ IsStrictBoundedColumn 20 18 T ∧
      remCol T = [1, 2, 27, 28, 29, 30] ∧ redCol T = a :=
  eval_col_example (t := 12) (by decide)

end Papers.arxiv_2606_24840
