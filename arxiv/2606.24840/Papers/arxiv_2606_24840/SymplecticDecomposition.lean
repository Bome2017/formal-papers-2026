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

public import Papers.arxiv_2606_24840.BlockDecomposition

/-!
# Decomposition of Symplectic Columns under the Parity Involution

This module formalizes Section 2.2 ("Decomposition of symplectic columns under the action of the
parity involution") of Olga Azenhas, *The inverse reduction map in the quantum
Littlewood-Richardson bijection* (`arXiv:2606.24840v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Fixed intervals**: `lem_interval`, `lem_interval_tableau`, `IsMaximalIntervalDecomp`,
  `remark_odd_intervals_not_fixed`, `lem_intervals_col`, `lem_intervals`, and uniqueness
  `IsMaximalIntervalDecomp.unique`.
- **Parity-disjoint symplectic columns**: `cor_withoutA_col`, `cor_withoutA`,
  `cor_withoutA_of_swapping`, `example_swapping_2_3_6_7_10_11_14_15`, and the extreme-weight
  sequences `uSeq`, `vSeq`.
- **Fixed-interval symplectic characterization**: `cor_cups_col`, `cor_cups`, and
  `remark_one_two_not_symplectic`.
- **Maximal intervals in symplectic columns**: `cor_maximalinterval_one`,
  `cor_maximalinterval_two`, and `cor_maximalinterval_two_paired`.
- **General symplectic column decomposition**: `thm_symplecticdecomposition_col`,
  `thm_symplecticdecomposition`, and `thm_symplecticdecomposition_unique_and_partition`.
-/

public section

namespace Papers.arxiv_2606_24840

open TauCeti Young

/-! ### 1. Fixed intervals and maximal interval decompositions -/

/-- A positive consecutive interval `List.range' a t` (`a ≥ 1`, `t > 0`) is invariant under
`Nat.paritySwap` if and only if `t` is even with `t ≥ 2` and `a` is odd. -/
theorem lem_interval {a t : ℕ} (ha : 1 ≤ a) (ht : 0 < t) :
    (∀ x, x ∈ List.range' a t ↔ Nat.paritySwap x ∈ List.range' a t) ↔
      2 ≤ t ∧ Even t ∧ ¬ Even a := by
  constructor
  · intro h
    have ha_odd : ¬ Even a := by
      intro ha_even
      have hmem : a ∈ List.range' a t := List.mem_range'.mpr ⟨0, ht, by simp⟩
      have hswap := (h a).mp hmem
      rw [Nat.paritySwap_apply_even ha_even, List.mem_range'] at hswap
      rcases hswap with ⟨k, hk, heq⟩
      omega
    have hlast_even : Even (a + t - 1) := by
      by_contra hodd
      have hmem : a + t - 1 ∈ List.range' a t :=
        List.mem_range'.mpr ⟨t - 1, Nat.sub_lt ht Nat.one_pos, by omega⟩
      have hswap := (h (a + t - 1)).mp hmem
      rw [Nat.paritySwap_apply_odd hodd, List.mem_range'] at hswap
      rcases hswap with ⟨k, hk, heq⟩
      omega
    have ht_even : Even t := by
      rcases hlast_even with ⟨m, hm⟩
      rcases Nat.even_or_odd a with hae | ⟨r, hr⟩
      · exact absurd hae ha_odd
      · exact ⟨m - r, by omega⟩
    have ht2 : 2 ≤ t := by rcases ht_even with ⟨m, hm⟩; omega
    exact ⟨ht2, ht_even, ha_odd⟩
  · rintro ⟨_, ht_even, ha_odd⟩
    have hdir : ∀ x ∈ List.range' a t, Nat.paritySwap x ∈ List.range' a t := by
      intro x hx
      rcases List.mem_range'.mp hx with ⟨k, hk, rfl⟩
      rw [Nat.one_mul, List.mem_range']
      rcases ht_even with ⟨m, hm⟩
      by_cases hke : Even k
      · have hodd : ¬ Even (a + k) := by
          rcases hke with ⟨r, rfl⟩
          intro ⟨s, hs⟩; exact ha_odd ⟨s - r, by omega⟩
        rw [Nat.paritySwap_apply_odd hodd]
        have hlt : k + 1 < t := by
          by_contra hge
          have hke' : ¬ Even k := by
            rw [show k = m + m - 1 by omega]; intro ⟨r, hr⟩; omega
          exact hke' hke
        exact ⟨k + 1, hlt, by omega⟩
      · have heven : Even (a + k) := by
          rcases Nat.even_or_odd k with hk_e | ⟨r, rfl⟩
          · exact absurd hk_e hke
          · rcases Nat.even_or_odd a with ha_e | ⟨s, rfl⟩
            · exact absurd ha_e ha_odd
            · exact ⟨s + r + 1, by omega⟩
        rw [Nat.paritySwap_apply_even heven]
        have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ hke (h0 ▸ Even.zero)
        exact ⟨k - 1, by omega, by omega⟩
    intro x
    exact ⟨hdir x, fun hs ↦ by simpa [paritySwap_involutive_nat x] using hdir _ hs⟩

/-- Tableau form of `lem_interval` for a single-column tableau whose column is an interval. -/
theorem lem_interval_tableau {n t a : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical t)) (ht : 0 < t)
    (hcol : T.colList = List.range' a t) :
    (∀ x, x ∈ T.colList ↔ Nat.paritySwap x ∈ T.colList) ↔
      2 ≤ t ∧ Even t ∧ ¬ Even a := by
  have ha : 1 ≤ a := by
    have hmem : a ∈ T.colList := by rw [hcol]; exact List.mem_range'.mpr ⟨0, ht, by simp⟩
    exact (T.mem_colList_bounds a hmem).1
  rw [hcol]
  exact lem_interval ha ht

/-- Decomposition of a nonempty column `a` into maximal nonempty parity-swap-invariant intervals
`(a_i, t_i)` with `a_i` odd, `t_i ≥ 2` even, and `a_{i+1} ≥ a_i + t_i + 2`. -/
@[expose] def IsMaximalIntervalDecomp (a : List ℕ) (blks : List (ℕ × ℕ)) : Prop :=
  blks ≠ [] ∧
  (∀ p ∈ blks, ¬ Even p.1 ∧ Even p.2 ∧ 2 ≤ p.2) ∧
  (∀ j (hj : j + 1 < blks.length), blks[j].1 + blks[j].2 + 2 ≤ blks[j + 1].1) ∧
  a = blks.flatMap fun p ↦ List.range' p.1 p.2

/-- Definitional characterization of `IsMaximalIntervalDecomp`. -/
theorem isMaximalIntervalDecomp_def (a : List ℕ) (blks : List (ℕ × ℕ)) :
    IsMaximalIntervalDecomp a blks ↔
      blks ≠ [] ∧
      (∀ p ∈ blks, ¬ Even p.1 ∧ Even p.2 ∧ 2 ≤ p.2) ∧
      (∀ j (hj : j + 1 < blks.length), blks[j].1 + blks[j].2 + 2 ≤ blks[j + 1].1) ∧
      a = blks.flatMap fun p ↦ List.range' p.1 p.2 :=
  Iff.rfl

/-- Length formula for a maximal interval decomposition. -/
theorem IsMaximalIntervalDecomp.length_eq {a : List ℕ} {blks : List (ℕ × ℕ)}
    (h : IsMaximalIntervalDecomp a blks) :
    a.length = (blks.map Prod.snd).sum := by
  rw [h.2.2.2, List.length_flatMap]
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  simp

/-- The total length of a maximal interval decomposition is even. -/
theorem IsMaximalIntervalDecomp.even_length {a : List ℕ} {blks : List (ℕ × ℕ)}
    (h : IsMaximalIntervalDecomp a blks) : Even a.length := by
  rw [h.length_eq]
  have hsum : ∀ ls : List (ℕ × ℕ), (∀ p ∈ ls, Even p.2) → Even (ls.map Prod.snd).sum := by
    intro ls hls
    induction ls with
    | nil => exact Even.zero
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hls p (by simp)).add (ih fun q hq ↦ hls q (by simp [hq]))
  exact hsum blks fun p hp ↦ (h.2.1 p hp).2.1

/-- Every entry in a maximal interval decomposition has its parity-swap partner in `a`. -/
theorem IsMaximalIntervalDecomp.paritySwap_mem {a : List ℕ} {blks : List (ℕ × ℕ)}
    (h : IsMaximalIntervalDecomp a blks) : ∀ x ∈ a, Nat.paritySwap x ∈ a := by
  intro x hx
  rw [h.2.2.2, List.mem_flatMap] at hx ⊢
  rcases hx with ⟨p, hp, hxp⟩
  rcases h.2.1 p hp with ⟨hp1, hp2e, hp2⟩
  have hp1_pos : 1 ≤ p.1 := Nat.pos_of_ne_zero fun h0 ↦ hp1 (h0 ▸ Even.zero)
  refine ⟨p, hp, ?_⟩
  exact ((lem_interval hp1_pos (by omega)).mpr ⟨hp2, hp2e, hp1⟩ x).mp hxp

/-- The column `[4, 5, 6, 9, 10, 11]` decomposes into maximal odd-length intervals `[4, 5, 6]`
and `[9, 10, 11]`, neither of which is fixed by `Nat.paritySwap`. -/
theorem remark_odd_intervals_not_fixed :
    ∃ T : BoundedSSYT (2 * 6) (YoungDiagram.vertical 6),
      T.colList = [4, 5, 6, 9, 10, 11] ∧
      T.colList = List.range' 4 3 ++ List.range' 9 3 ∧
      Nat.paritySwap 4 = 3 ∧ 3 ∉ T.colList ∧
      Nat.paritySwap 11 = 12 ∧ 12 ∉ T.colList := by
  refine ⟨ofColList (n := 6) (l := 6) (a := [4, 5, 6, 9, 10, 11]) (by decide), ?_⟩
  rw [colList_ofColList]
  decide

private theorem pairwise_lt_flatMap_range' (blks : List (ℕ × ℕ))
    (hsep : ∀ j (hj : j + 1 < blks.length), blks[j].1 + blks[j].2 ≤ blks[j + 1].1) :
    (blks.flatMap fun p ↦ List.range' p.1 p.2).Pairwise (· < ·) := by
  induction blks with
  | nil => simp
  | cons p ps ih =>
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simp; omega,
      ih fun j hj ↦ hsep (j + 1) (by simpa using hj), fun x hx y hy ↦ ?_⟩
    rcases List.mem_range'.mp hx with ⟨r, hr, rfl⟩
    rw [List.mem_flatMap] at hy
    rcases hy with ⟨q, hq, hyq⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    rcases List.mem_range'.mp hyq with ⟨s, _, rfl⟩
    have hmono : ∀ k (hk : k < ps.length), p.1 + p.2 ≤ ps[k].1 := by
      intro k
      induction k with
      | zero =>
        intro hk
        simpa using hsep 0 (by simpa using hk)
      | succ k ihk =>
        intro hk
        have h1 := ihk (by omega)
        have h2 := hsep (k + 1) (by simpa using hk)
        simp only [List.getElem_cons_succ] at h2
        omega
    have hle := hmono j hj
    omega

private theorem flatten_map_eq_flatMap {α β : Type*} (l : List α) (f : α → List β) :
    (l.map f).flatten = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, ih]

/-- Uniqueness of the maximal interval decomposition of `a`. -/
theorem IsMaximalIntervalDecomp.unique {a : List ℕ} {blks₁ blks₂ : List (ℕ × ℕ)}
    (h₁ : IsMaximalIntervalDecomp a blks₁) (h₂ : IsMaximalIntervalDecomp a blks₂) :
    blks₁ = blks₂ := by
  have hcanon : ∀ blks, IsMaximalIntervalDecomp a blks →
      let d : SymplecticBlockDecomp := ⟨[], blks.map fun p ↦ ⟨p.1, p.2, []⟩⟩
      d.IsCanonical ∧ d.toList = a := by
    intro blks h
    have hto : (SymplecticBlockDecomp.mk [] (blks.map fun p ↦ ⟨p.1, p.2, []⟩)).toList = a := by
      rw [SymplecticBlockDecomp.toList_def, List.nil_append, List.map_map,
        flatten_map_eq_flatMap, h.2.2.2]
      refine List.flatMap_congr fun p _ ↦ ?_
      simp [PairedBlock.toList_def]
    refine ⟨?_, hto⟩
    rw [SymplecticBlockDecomp.isCanonical_def, hto]
    refine ⟨?_, ?_, by simp, ?_, ?_⟩
    · rw [h.2.2.2]
      exact pairwise_lt_flatMap_range' blks fun j hj ↦ by have := h.2.2.1 j hj; omega
    · intro x hx
      rw [h.2.2.2, List.mem_flatMap] at hx
      rcases hx with ⟨p, hp, hxp⟩
      rcases List.mem_range'.mp hxp with ⟨r, _, rfl⟩
      have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero fun h0 ↦ (h.2.1 p hp).1 (h0 ▸ Even.zero)
      omega
    · intro blk hblk
      rcases List.mem_map.mp hblk with ⟨p, hp, rfl⟩
      rcases h.2.1 p hp with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, h3, by simp⟩
    · intro j hj _
      simp only [List.length_map] at hj
      simp only [List.getElem_map]
      have := h.2.2.1 j hj
      omega
  rcases hcanon blks₁ h₁ with ⟨hc₁, ht₁⟩
  rcases hcanon blks₂ h₂ with ⟨hc₂, ht₂⟩
  have heq : (SymplecticBlockDecomp.mk [] (blks₁.map fun p ↦ ⟨p.1, p.2, []⟩)) =
      (SymplecticBlockDecomp.mk [] (blks₂.map fun p ↦ ⟨p.1, p.2, []⟩)) :=
    (decomposeCol_unique hc₁ ht₁).trans (decomposeCol_unique hc₂ ht₂).symm
  have hblks : blks₁.map (fun p : ℕ × ℕ ↦ (⟨p.1, p.2, []⟩ : PairedBlock)) =
      blks₂.map (fun p : ℕ × ℕ ↦ (⟨p.1, p.2, []⟩ : PairedBlock)) :=
    congrArg SymplecticBlockDecomp.blocks heq
  have hproj := congrArg (List.map fun blk : PairedBlock ↦ (blk.start, blk.len)) hblks
  simpa [List.map_map, Function.comp_def] using hproj

/-- A nonempty strict bounded column `a` is closed under `Nat.paritySwap` if and only if it admits
a maximal interval decomposition into odd-starting even-length intervals. -/
theorem lem_intervals_col {n t : ℕ} {a : List ℕ} (ha : IsStrictBoundedColumn n t a) (ht : 0 < t) :
    (∀ x ∈ a, Nat.paritySwap x ∈ a) ↔ ∃ blks : List (ℕ × ℕ), IsMaximalIntervalDecomp a blks := by
  constructor
  · intro hclosed
    set d := decomposeCol a
    have hc : d.IsCanonical := isCanonical_decomposeCol ha.2.1 fun x hx ↦ (ha.2.2 x hx).1
    have hto : d.toList = a := toList_decomposeCol a
    have hhead_nil : d.headWord = [] := by
      cases hhw : d.headWord with
      | nil => rfl
      | cons x xs =>
        exfalso
        have hx_in : x ∈ d.toList := by
          rw [SymplecticBlockDecomp.toList_def, hhw]; simp
        have hnot := hc.2.2.1 x (by simp [hhw])
        rw [hto] at hx_in hnot
        exact hnot (hclosed x hx_in)
    have htail_nil : ∀ blk ∈ d.blocks, blk.tail = [] := by
      intro blk hblk
      cases htl : blk.tail with
      | nil => rfl
      | cons x xs =>
        exfalso
        have hx_in : x ∈ d.toList := by
          rw [SymplecticBlockDecomp.toList_def, List.mem_append, List.mem_flatten]
          exact Or.inr ⟨blk.toList, List.mem_map.mpr ⟨blk, hblk, rfl⟩,
            by rw [PairedBlock.toList_def, htl]; simp⟩
        have hnot := (hc.2.2.2.1 blk hblk).2.2.2 x (by simp [htl])
        rw [hto] at hx_in hnot
        exact hnot (hclosed x hx_in)
    refine ⟨d.blocks.map fun blk ↦ (blk.start, blk.len), ?_, ?_, ?_, ?_⟩
    · intro hnil
      have hbnil : d.blocks = [] := List.map_eq_nil_iff.mp hnil
      have hanil : a = [] := by
        rw [← hto, SymplecticBlockDecomp.toList_def, hhead_nil, hbnil]; simp
      have hlen : a.length = t := ha.1
      rw [hanil] at hlen; simp at hlen; omega
    · intro p hp
      rcases List.mem_map.mp hp with ⟨blk, hblk, rfl⟩
      rcases hc.2.2.2.1 blk hblk with ⟨h1, h2, h3, _⟩
      exact ⟨h1, h2, h3⟩
    · intro j hj
      simp only [List.length_map] at hj
      simp only [List.getElem_map]
      exact block_start_add_len_add_two_le_of_isCanonical hc hj
        (htail_nil _ (List.getElem_mem (by omega)))
    · rw [← hto, SymplecticBlockDecomp.toList_def, hhead_nil, List.nil_append,
        flatten_map_eq_flatMap, List.flatMap_map]
      refine List.flatMap_congr fun blk hblk ↦ ?_
      rw [PairedBlock.toList_def, htail_nil blk hblk, List.append_nil]
  · rintro ⟨blks, hdec⟩
    exact hdec.paritySwap_mem

/-- Tableau form of `lem_intervals_col` for a single-column tableau `T`. -/
theorem lem_intervals {n t : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical t)) (ht : 0 < t) :
    (∀ x ∈ T.colList, Nat.paritySwap x ∈ T.colList) ↔
      ∃ blks : List (ℕ × ℕ), IsMaximalIntervalDecomp T.colList blks :=
  lem_intervals_col T.isStrictBoundedColumn_colList ht

/-! ### 2. Symplectic columns from canonical block bounds and parity-disjointness -/

private theorem mem_blocks_flatten_decomp (blks : List PairedBlock) {m : ℕ}
    (hm : m < (blks.map PairedBlock.toList).flatten.length) :
    ∃ j, ∃ hj : j < blks.length,
      (∃ r, r < blks[j].len ∧ m = ((blks.take j).map PairedBlock.length).sum + r ∧
        (blks.map PairedBlock.toList).flatten[m]'hm = blks[j].start + r) ∨
      (blks.map PairedBlock.toList).flatten[m]'hm ∈ blks[j].tail := by
  induction blks generalizing m with
  | nil => simp at hm
  | cons b bs ih =>
    have hm_len : m < b.toList.length + (bs.map PairedBlock.toList).flatten.length := by
      simpa [List.map_cons, List.flatten_cons, List.length_append] using hm
    by_cases hmb : m < b.toList.length
    · have hget : (List.map PairedBlock.toList (b :: bs)).flatten[m]'hm = b.toList[m]'hmb := by
        simp only [List.map_cons, List.flatten_cons]
        exact List.getElem_append_left hmb
      refine ⟨0, Nat.succ_pos _, ?_⟩
      by_cases hmr : m < b.len
      · left
        refine ⟨m, by simpa using hmr, by simp, ?_⟩
        rw [hget]
        simp only [PairedBlock.toList_def]
        rw [List.getElem_append_left (by simp [hmr]), List.getElem_range']
        simp
      · right
        rw [hget]
        simp only [PairedBlock.toList_def]
        rw [List.getElem_append_right (by simp; omega)]
        exact List.getElem_mem _
    · have hlen_b : b.toList.length = b.length := PairedBlock.length_toList b
      have hm' : m - b.toList.length < (bs.map PairedBlock.toList).flatten.length := by omega
      rcases ih hm' with ⟨j, hj, hcase⟩
      have hget : (List.map PairedBlock.toList (b :: bs)).flatten[m]'hm =
          (bs.map PairedBlock.toList).flatten[m - b.toList.length]'hm' := by
        simp only [List.map_cons, List.flatten_cons]
        exact List.getElem_append_right (by omega)
      refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
      rcases hcase with ⟨r, hr, hmeq, hval⟩ | htail
      · left
        refine ⟨r, by simpa using hr, ?_, ?_⟩
        · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
          omega
        · rw [hget, hval]; rfl
      · right
        rw [hget]
        exact htail

private theorem two_mul_add_two_le_of_paired {d : SymplecticBlockDecomp} (hd : d.IsCanonical)
    (hbound : ∀ j (hj : j < d.blocks.length),
      2 * d.prefixLen j + d.blocks[j].len + 1 ≤ d.blocks[j].start)
    {m : ℕ} (hm : m < d.toList.length) (hp : Nat.paritySwap d.toList[m] ∈ d.toList) :
    2 * m + 2 ≤ d.toList[m] := by
  by_cases hmh : m < d.headWord.length
  · exfalso
    have hget : d.toList[m] = d.headWord[m]'hmh := by
      simp only [SymplecticBlockDecomp.toList_def]
      exact List.getElem_append_left hmh
    exact hd.2.2.1 d.toList[m] (hget ▸ List.getElem_mem hmh) hp
  · have hm' : m - d.headWord.length < (d.blocks.map PairedBlock.toList).flatten.length := by
      rw [SymplecticBlockDecomp.toList_def, List.length_append] at hm; omega
    have hget : d.toList[m] =
        (d.blocks.map PairedBlock.toList).flatten[m - d.headWord.length]'hm' := by
      simp only [SymplecticBlockDecomp.toList_def]
      exact List.getElem_append_right (by omega)
    rcases mem_blocks_flatten_decomp d.blocks hm' with ⟨j, hj, ⟨r, hr, hmeq, hval⟩ | htail⟩
    · have hb := hbound j hj
      rw [SymplecticBlockDecomp.prefixLen_def] at hb
      rw [hget, hval]
      omega
    · exfalso
      exact (hd.2.2.2.1 d.blocks[j] (List.getElem_mem hj)).2.2.2 d.toList[m] (hget ▸ htail) hp

/-- Sufficiency of the canonical block-start bounds for `IsSymplecticCol d.toList`. -/
theorem isSymplecticCol_of_isCanonical_block_start_ge {d : SymplecticBlockDecomp}
    (hd : d.IsCanonical)
    (hbound : ∀ j (hj : j < d.blocks.length),
      2 * d.prefixLen j + d.blocks[j].len + 1 ≤ d.blocks[j].start) :
    IsSymplecticCol d.toList := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hp : Nat.paritySwap d.toList[i] ∈ d.toList
    · have h2 := two_mul_add_two_le_of_paired hd hbound hi hp
      omega
    · match i with
      | 0 =>
        have hpos := hd.2.1 d.toList[0] (List.getElem_mem hi)
        omega
      | 1 =>
        have hlt := (List.pairwise_iff_getElem.mp hd.1) 0 1 (by omega) hi (by omega)
        have hpos0 := hd.2.1 d.toList[0] (List.getElem_mem (by omega))
        by_cases he1 : Even d.toList[1]
        · rw [Nat.paritySwap_apply_even he1] at hp
          have hne : d.toList[0]'(by omega) ≠ d.toList[1] - 1 :=
            fun heq ↦ hp (heq ▸ List.getElem_mem (by omega))
          omega
        · by_cases he0 : Even (d.toList[0]'(by omega))
          · rcases he0 with ⟨k, hk⟩; omega
          · have hne : d.toList[1] ≠ d.toList[0]'(by omega) + 1 :=
              fun heq ↦ he1 (heq ▸ Nat.even_add_one.mpr he0)
            omega
      | k + 2 =>
        have ih1 := ih (k + 1) (by omega) (by omega)
        have ih0 := ih k (by omega) (by omega)
        have hlt1 := (List.pairwise_iff_getElem.mp hd.1) (k + 1) (k + 2) (by omega) hi (by omega)
        have hlt0 := (List.pairwise_iff_getElem.mp hd.1) k (k + 1) (by omega) (by omega) (by omega)
        by_cases he2 : Even d.toList[k + 2]
        · rw [Nat.paritySwap_apply_even he2] at hp
          have hne : d.toList[k + 1]'(by omega) ≠ d.toList[k + 2] - 1 :=
            fun heq ↦ hp (heq ▸ List.getElem_mem (by omega))
          omega
        · by_cases he1 : Even (d.toList[k + 1]'(by omega))
          · by_cases hp1 : Nat.paritySwap (d.toList[k + 1]'(by omega)) ∈ d.toList
            · have h2 := two_mul_add_two_le_of_paired hd hbound (by omega) hp1
              omega
            · rw [Nat.paritySwap_apply_even he1] at hp1
              have hne : d.toList[k]'(by omega) ≠ d.toList[k + 1]'(by omega) - 1 :=
                fun heq ↦ hp1 (heq ▸ List.getElem_mem (by omega))
              have hge : 2 * (k + 2) ≤ d.toList[k + 2] := by omega
              have hne2 : d.toList[k + 2] ≠ 2 * (k + 2) :=
                fun heq ↦ he2 (heq ▸ ⟨k + 2, by omega⟩)
              omega
          · have hne : d.toList[k + 2] ≠ d.toList[k + 1]'(by omega) + 1 :=
              fun heq ↦ he2 (heq ▸ Nat.even_add_one.mpr he1)
            omega

/-- **Parity-disjoint columns are symplectic** (column-list form): if `a` is strictly increasing,
positive, and satisfies `NoOddEvenPair a`, then `IsSymplecticCol a`. -/
theorem cor_withoutA_col {a : List ℕ} (ha : a.Pairwise (· < ·)) (hpos : ∀ x ∈ a, 1 ≤ x)
    (hno : NoOddEvenPair a) : IsSymplecticCol a := by
  let d : SymplecticBlockDecomp := ⟨a, []⟩
  have hto : d.toList = a := by simp [d, SymplecticBlockDecomp.toList_def]
  have hd : d.IsCanonical := by
    rw [SymplecticBlockDecomp.isCanonical_def, hto]
    exact ⟨ha, hpos, hno, by simp [d], by simp [d]⟩
  have hsym := isSymplecticCol_of_isCanonical_block_start_ge hd (by simp [d])
  rwa [hto] at hsym

/-- **Parity-disjoint columns are symplectic** (tableau form): if `NoOddEvenPair T.colList`, then
`T.IsKingSymplectic`. -/
theorem cor_withoutA {n t : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical t))
    (hno : NoOddEvenPair T.colList) : T.IsKingSymplectic :=
  BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mpr
    (cor_withoutA_col T.pairwise_lt_colList (fun x hx ↦ (T.mem_colList_bounds x hx).1) hno)

/-- Every assertion of the parity-swapping TFAE (`lem_swapping_colList_tfae`) implies that the
column tableau `T` is King symplectic. -/
theorem cor_withoutA_of_swapping {n t : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical t)) :
    ∀ P ∈
      [ ∀ i (hi : i < T.colList.length), Nat.paritySwap T.colList[i] ∉ T.colList,
        Disjoint T.colList.toFinset (T.colList.map Nat.paritySwap).toFinset,
        ∀ i (hi : i + 1 < T.colList.length), ¬ Even T.colList[i] →
          T.colList[i + 1] - T.colList[i] ≥ 2,
        ∀ i (hi0 : 0 < i) (hi : i < T.colList.length), Even T.colList[i] →
          T.colList[i] - T.colList[i - 1] ≥ 2,
        ∀ i (hi : i + 1 < T.colList.length),
          (¬ Even T.colList[i] → Even T.colList[i + 1] →
            T.colList[i + 1] - T.colList[i] ≥ 3) ∧
          ((¬ Even T.colList[i] ∧ ¬ Even T.colList[i + 1] ∨
            Even T.colList[i] ∧ Even T.colList[i + 1]) →
            T.colList[i + 1] - T.colList[i] ≥ 2) ∧
          (Even T.colList[i] → ¬ Even T.colList[i + 1] →
            T.colList[i + 1] - T.colList[i] ≥ 1),
        ∀ x y : ℕ, x ≤ y → (List.range' x (y - x + 1)).IsInfix T.colList →
          x = y ∨ (Even x ∧ y = x + 1 ∧ ¬ Even y) ],
      P → T.IsKingSymplectic := by
  intro P hP hhold
  have htfae := lem_swapping_colList_tfae T
  have h1 : ∀ i (hi : i < T.colList.length), Nat.paritySwap T.colList[i] ∉ T.colList :=
    (htfae P hP _ (by simp)).mp hhold
  exact cor_withoutA T (noOddEvenPair_iff_forall_getElem.mpr h1)

/-! ### 3. Extreme-weight column example and sequences `uSeq`, `vSeq` -/

/-- The column `[2, 3, 6, 7, 10, 11, 14, 15]` is a bounded single-column tableau in
`BoundedSSYT (2 * 8) (YoungDiagram.vertical 8)` satisfying `NoOddEvenPair` and
`IsKingSymplectic`. -/
theorem example_swapping_2_3_6_7_10_11_14_15 :
    ∃ T : BoundedSSYT (2 * 8) (YoungDiagram.vertical 8),
      T.colList = [2, 3, 6, 7, 10, 11, 14, 15] ∧
      NoOddEvenPair T.colList ∧ T.IsKingSymplectic := by
  refine ⟨ofColList (n := 8) (l := 8) (a := [2, 3, 6, 7, 10, 11, 14, 15]) (by decide), ?_⟩
  rw [BoundedSSYT.isKingSymplectic_iff_isSymplecticCol, colList_ofColList]
  decide

/-- Extreme-weight sequence `u_k = 2k - (1 + (-1)^k) / 2`: `2k` for odd `k`, `2k - 1` for even
`k`. -/
@[expose] def uSeq (k : ℕ) : ℕ :=
  if ¬ Even k then 2 * k else 2 * k - 1

/-- Extreme-weight sequence `v_k = 2k - (1 + (-1)^{k+1}) / 2`: `2k` for even `k`, `2k - 1` for
odd `k`. -/
@[expose] def vSeq (k : ℕ) : ℕ :=
  if Even k then 2 * k else 2 * k - 1

/-- Definitional formula for `uSeq`. -/
theorem uSeq_def (k : ℕ) : uSeq k = if ¬ Even k then 2 * k else 2 * k - 1 := rfl

/-- Definitional formula for `vSeq`. -/
theorem vSeq_def (k : ℕ) : vSeq k = if Even k then 2 * k else 2 * k - 1 := rfl

/-- Integer closed-form formula `uSeq k = 2k - (1 + (-1)^k) / 2` for `k ≥ 1`. -/
theorem uSeq_cast_int {k : ℕ} (hk : 1 ≤ k) :
    (uSeq k : ℤ) = 2 * (k : ℤ) - (1 + (-1 : ℤ) ^ k) / 2 := by
  rw [uSeq_def]
  split_ifs with he
  · rw [he.neg_one_pow]; omega
  · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]; omega

/-- Integer closed-form formula `vSeq k = 2k - (1 + (-1)^{k+1}) / 2` for `k ≥ 1`. -/
theorem vSeq_cast_int {k : ℕ} (hk : 1 ≤ k) :
    (vSeq k : ℤ) = 2 * (k : ℤ) - (1 + (-1 : ℤ) ^ (k + 1)) / 2 := by
  rw [vSeq_def]
  split_ifs with he
  · rw [he.add_one.neg_one_pow]; omega
  · rw [(Nat.not_even_iff_odd.mp he).add_one.neg_one_pow]; omega

/-- `uSeq` is strictly increasing on `ℕ`. -/
theorem uSeq_strictMono : StrictMono uSeq := by
  intro j k hjk
  rw [uSeq_def, uSeq_def]
  split_ifs with hj hk <;> omega

/-- `vSeq` is strictly increasing on `ℕ`. -/
theorem vSeq_strictMono : StrictMono vSeq := by
  intro j k hjk
  rw [vSeq_def, vSeq_def]
  split_ifs with hj hk <;> omega

/-- The first `8` terms of `uSeq` recover `[2, 3, 6, 7, 10, 11, 14, 15]`. -/
theorem map_uSeq_range'_eight :
    (List.range' 1 8).map uSeq = [2, 3, 6, 7, 10, 11, 14, 15] := by
  decide

private theorem uSeq_mod_four {k : ℕ} (hk : 1 ≤ k) : uSeq k % 4 = 2 ∨ uSeq k % 4 = 3 := by
  rw [uSeq_def]
  split_ifs with he
  · rcases he with ⟨r, rfl⟩; right; omega
  · rcases Nat.not_even_iff_odd.mp he with ⟨r, rfl⟩; left; omega

private theorem vSeq_mod_four {k : ℕ} (hk : 1 ≤ k) : vSeq k % 4 = 0 ∨ vSeq k % 4 = 1 := by
  rw [vSeq_def]
  split_ifs with he
  · rcases he with ⟨r, rfl⟩; left; omega
  · rcases Nat.not_even_iff_odd.mp he with ⟨r, rfl⟩; right; omega

/-- The column `(List.range' 1 t).map uSeq` avoids parity-swap pairs (`NoOddEvenPair`). -/
theorem noOddEvenPair_map_uSeq (t : ℕ) : NoOddEvenPair ((List.range' 1 t).map uSeq) := by
  intro x hx hswap
  rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
  rcases List.mem_map.mp hswap with ⟨k, hk, hjk⟩
  rcases List.mem_range'.mp hj with ⟨j0, _, rfl⟩
  rcases List.mem_range'.mp hk with ⟨k0, _, rfl⟩
  have h1 := uSeq_mod_four (k := 1 + 1 * j0) (by omega)
  have h2 := uSeq_mod_four (k := 1 + 1 * k0) (by omega)
  rw [Nat.paritySwap_def] at hjk
  split_ifs at hjk with he
  · rcases he with ⟨r, hr⟩; omega
  · rcases Nat.not_even_iff_odd.mp he with ⟨r, hr⟩; omega

/-- The column `(List.range' 1 t).map vSeq` avoids parity-swap pairs (`NoOddEvenPair`). -/
theorem noOddEvenPair_map_vSeq (t : ℕ) : NoOddEvenPair ((List.range' 1 t).map vSeq) := by
  intro x hx hswap
  rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
  rcases List.mem_map.mp hswap with ⟨k, hk, hjk⟩
  rcases List.mem_range'.mp hj with ⟨j0, _, rfl⟩
  rcases List.mem_range'.mp hk with ⟨k0, _, rfl⟩
  have h1 := vSeq_mod_four (k := 1 + 1 * j0) (by omega)
  have h2 := vSeq_mod_four (k := 1 + 1 * k0) (by omega)
  have hv1 : 1 ≤ vSeq (1 + 1 * j0) := by rw [vSeq_def]; split_ifs <;> omega
  rw [Nat.paritySwap_def] at hjk
  split_ifs at hjk with he
  · rcases he with ⟨r, hr⟩; omega
  · rcases Nat.not_even_iff_odd.mp he with ⟨r, hr⟩; omega

/-- For `t ≤ n`, `(List.range' 1 t).map uSeq` is a strict bounded symplectic column and defines a
single-column `SymplecticTableau n (YoungDiagram.vertical t)`. -/
theorem uSeq_symplectic {n t : ℕ} (ht : t ≤ n) :
    IsStrictBoundedColumn n t ((List.range' 1 t).map uSeq) ∧
    IsSymplecticCol ((List.range' 1 t).map uSeq) ∧
    ∃ G : SymplecticTableau n (YoungDiagram.vertical t),
      G.1.colList = (List.range' 1 t).map uSeq := by
  have hpair : ((List.range' 1 t).map uSeq).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simp; omega).imp
      fun hlt ↦ uSeq_strictMono hlt
  have hbd : ∀ x ∈ (List.range' 1 t).map uSeq, 1 ≤ x ∧ x ≤ 2 * n := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
    rcases List.mem_range'.mp hk with ⟨i, hi, rfl⟩
    rw [uSeq_def]
    split_ifs <;> omega
  have hcol : IsStrictBoundedColumn n t ((List.range' 1 t).map uSeq) :=
    ⟨by simp, hpair, hbd⟩
  have hsym : IsSymplecticCol ((List.range' 1 t).map uSeq) :=
    cor_withoutA_col hpair (fun x hx ↦ (hbd x hx).1) (noOddEvenPair_map_uSeq t)
  refine ⟨hcol, hsym, ⟨ofColList hcol, BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mpr ?_⟩, ?_⟩
  · rwa [colList_ofColList]
  · exact colList_ofColList hcol

/-- For `t ≤ n`, `(List.range' 1 t).map vSeq` is a strict bounded symplectic column and defines a
single-column `SymplecticTableau n (YoungDiagram.vertical t)`. -/
theorem vSeq_symplectic {n t : ℕ} (ht : t ≤ n) :
    IsStrictBoundedColumn n t ((List.range' 1 t).map vSeq) ∧
    IsSymplecticCol ((List.range' 1 t).map vSeq) ∧
    ∃ G : SymplecticTableau n (YoungDiagram.vertical t),
      G.1.colList = (List.range' 1 t).map vSeq := by
  have hpair : ((List.range' 1 t).map vSeq).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simp; omega).imp
      fun hlt ↦ vSeq_strictMono hlt
  have hbd : ∀ x ∈ (List.range' 1 t).map vSeq, 1 ≤ x ∧ x ≤ 2 * n := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
    rcases List.mem_range'.mp hk with ⟨i, hi, rfl⟩
    rw [vSeq_def]
    split_ifs <;> omega
  have hcol : IsStrictBoundedColumn n t ((List.range' 1 t).map vSeq) :=
    ⟨by simp, hpair, hbd⟩
  have hsym : IsSymplecticCol ((List.range' 1 t).map vSeq) :=
    cor_withoutA_col hpair (fun x hx ↦ (hbd x hx).1) (noOddEvenPair_map_vSeq t)
  refine ⟨hcol, hsym, ⟨ofColList hcol, BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mpr ?_⟩, ?_⟩
  · rwa [colList_ofColList]
  · exact colList_ofColList hcol

/-! ### 4. Symplectic characterization of parity-invariant columns (`cor:cups`) -/

/-- A column `a` admitting a maximal interval decomposition `blks` is symplectic if and only if
every block `(a_j, t_j)` satisfies `a_j ≥ 2 * (t_0 + … + t_{j-1}) + t_j + 1`. -/
theorem cor_cups_col {n t : ℕ} {a : List ℕ} (ha : IsStrictBoundedColumn n t a)
    {blks : List (ℕ × ℕ)} (hdec : IsMaximalIntervalDecomp a blks) :
    IsSymplecticCol a ↔
      ∀ j (hj : j < blks.length),
        2 * ((blks.take j).map Prod.snd).sum + blks[j].2 + 1 ≤ blks[j].1 := by
  let d : SymplecticBlockDecomp := ⟨[], blks.map fun p ↦ ⟨p.1, p.2, []⟩⟩
  have hto : d.toList = a := by
    rw [SymplecticBlockDecomp.toList_def, List.nil_append, List.map_map,
      flatten_map_eq_flatMap, hdec.2.2.2]
    refine List.flatMap_congr fun p _ ↦ ?_
    simp [PairedBlock.toList_def]
  have hd : d.IsCanonical := by
    rw [SymplecticBlockDecomp.isCanonical_def, hto]
    refine ⟨ha.2.1, fun x hx ↦ (ha.2.2 x hx).1, by simp [d], ?_, ?_⟩
    · intro blk hblk
      rcases List.mem_map.mp hblk with ⟨p, hp, rfl⟩
      rcases hdec.2.1 p hp with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, h3, by simp⟩
    · intro j hj _
      simp only [d, List.length_map] at hj
      simp only [d, List.getElem_map]
      have := hdec.2.2.1 j hj
      omega
  have hpref : ∀ j, d.prefixLen j = ((blks.take j).map Prod.snd).sum := by
    intro j
    rw [SymplecticBlockDecomp.prefixLen_def]
    simp [d, ← List.map_take, List.map_map, Function.comp_def, PairedBlock.length_def]
  constructor
  · intro hsym j hj
    have hsym' : IsSymplecticCol d.toList := by rwa [hto]
    have hb := block_start_ge_of_isCanonical_isSymplecticCol hd hsym'
      (j := j) (by simpa [d] using hj)
    simpa [d, hpref j] using hb
  · intro hbound
    have hsym' := isSymplecticCol_of_isCanonical_block_start_ge hd fun j hj ↦ by
      simp only [d, List.length_map] at hj
      simpa [d, hpref j] using hbound j hj
    rwa [hto] at hsym'

/-- Tableau form of `cor_cups_col` for a single-column tableau `T`. -/
theorem cor_cups {n t : ℕ} (T : BoundedSSYT (2 * n) (YoungDiagram.vertical t))
    {blks : List (ℕ × ℕ)} (hdec : IsMaximalIntervalDecomp T.colList blks) :
    T.IsKingSymplectic ↔
      ∀ j (hj : j < blks.length),
        2 * ((blks.take j).map Prod.snd).sum + blks[j].2 + 1 ≤ blks[j].1 := by
  rw [BoundedSSYT.isKingSymplectic_iff_isSymplecticCol]
  exact cor_cups_col T.isStrictBoundedColumn_colList hdec

/-- For any `n ≥ 1`, the column `[1, 2]` is invariant under `Nat.paritySwap` but is not King
symplectic. -/
theorem remark_one_two_not_symplectic {n : ℕ} (hn : 1 ≤ n) :
    ∃ T : BoundedSSYT (2 * n) (YoungDiagram.vertical 2),
      T.colList = [1, 2] ∧
      (∀ x ∈ T.colList, Nat.paritySwap x ∈ T.colList) ∧
      ¬ T.IsKingSymplectic := by
  have hcol : IsStrictBoundedColumn n 2 [1, 2] := by
    refine ⟨rfl, by decide, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  refine ⟨ofColList hcol, colList_ofColList hcol, ?_, ?_⟩
  · rw [colList_ofColList]; decide
  · rw [BoundedSSYT.isKingSymplectic_iff_isSymplecticCol, colList_ofColList]
    intro hsym
    have h1 := hsym 1 (by simp)
    simp at h1

/-! ### 5. Maximal intervals in symplectic columns (`cor:maximalinterval`) -/

private theorem range'_isInfix_of_subset {a : List ℕ} (ha : a.Pairwise (· < ·))
    {x y : ℕ} (hxy : x ≤ y) (hsub : ∀ w, x ≤ w → w ≤ y → w ∈ a) :
    (List.range' x (y - x + 1)).IsInfix a := by
  have hx_mem : x ∈ a := hsub x le_rfl hxy
  obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx_mem
  have hstep : ∀ k, k ≤ y - x → ∃ hik : i + k < a.length, a[i + k]'hik = x + k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨hi, by simpa using hix⟩
    | succ k ihk =>
      intro hk
      rcases ihk (by omega) with ⟨hik, hval⟩
      have hmem : x + k + 1 ∈ a := hsub (x + k + 1) (by omega) (by omega)
      obtain ⟨j, hj, hjval⟩ := List.getElem_of_mem hmem
      have hij : i + k < j := by
        by_contra hle
        rcases eq_or_lt_of_le (show j ≤ i + k by omega) with rfl | hlt
        · omega
        · have := (List.pairwise_iff_getElem.mp ha) j (i + k) hj hik hlt; omega
      have hik1 : i + (k + 1) < a.length := by omega
      have h1 := (List.pairwise_iff_getElem.mp ha) (i + k) (i + (k + 1)) hik hik1 (by omega)
      have h2 : a[i + (k + 1)]'hik1 ≤ a[j]'hj := by
        rcases eq_or_lt_of_le (show i + (k + 1) ≤ j by omega) with heq | hlt
        · subst heq; exact le_rfl
        · exact ((List.pairwise_iff_getElem.mp ha) (i + (k + 1)) j hik1 hj hlt).le
      exact ⟨hik1, by omega⟩
  have hlen : i + (y - x + 1) ≤ a.length := by
    rcases hstep (y - x) le_rfl with ⟨hlt, _⟩; omega
  refine ⟨a.take i, a.drop (i + (y - x + 1)), ?_⟩
  have hslice : (a.drop i).take (y - x + 1) = List.range' x (y - x + 1) := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      rw [List.getElem_take, List.getElem_drop, List.getElem_range']
      rcases hstep k (by simp at hk2; omega) with ⟨_, hval⟩
      simp [hval]
  rw [← hslice, List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

private theorem exists_maximal_interval_containing {a : List ℕ} (hpos : ∀ w ∈ a, 1 ≤ w)
    {N : ℕ} (hhi : ∀ w ∈ a, w ≤ N) {u : ℕ} (hu : u ∈ a) (hu1 : u + 1 ∈ a) :
    ∃ x y : ℕ, x ≤ u ∧ u + 1 ≤ y ∧
      (∀ w, x ≤ w → w ≤ y → w ∈ a) ∧ x - 1 ∉ a ∧ y + 1 ∉ a := by
  have hleft : ∀ x, x ≤ u → (∀ w, x ≤ w → w ≤ u → w ∈ a) →
      ∃ x', x' ≤ x ∧ (∀ w, x' ≤ w → w ≤ u → w ∈ a) ∧ x' - 1 ∉ a := by
    intro x
    induction x with
    | zero =>
      intro hx hsub
      exfalso
      have h0 := hpos 0 (hsub 0 le_rfl hx)
      omega
    | succ x ihx =>
      intro hx hsub
      by_cases hx_mem : x ∈ a
      · rcases ihx (by omega) (fun w h1 h2 ↦ by
          rcases eq_or_lt_of_le h1 with rfl | hlt
          · exact hx_mem
          · exact hsub w (by omega) h2) with ⟨x', hx'le, hx'sub, hx'not⟩
        exact ⟨x', by omega, hx'sub, hx'not⟩
      · exact ⟨x + 1, le_rfl, hsub, by simpa using hx_mem⟩
  have hright : ∀ k y, N - y ≤ k → u + 1 ≤ y → (∀ w, u + 1 ≤ w → w ≤ y → w ∈ a) →
      ∃ y', y ≤ y' ∧ (∀ w, u + 1 ≤ w → w ≤ y' → w ∈ a) ∧ y' + 1 ∉ a := by
    intro k
    induction k with
    | zero =>
      intro y hk huy hsub
      refine ⟨y, le_rfl, hsub, fun hmem ↦ ?_⟩
      have := hhi (y + 1) hmem
      omega
    | succ k ihk =>
      intro y hk huy hsub
      by_cases hy1 : y + 1 ∈ a
      · have hy1_le : y + 1 ≤ N := hhi (y + 1) hy1
        rcases ihk (y + 1) (by omega) (by omega) (fun w h1 h2 ↦ by
          rcases eq_or_lt_of_le h2 with rfl | hlt
          · exact hy1
          · exact hsub w h1 (by omega)) with ⟨y', hy'le, hy'sub, hy'not⟩
        exact ⟨y', by omega, hy'sub, hy'not⟩
      · exact ⟨y, le_rfl, hsub, hy1⟩
  rcases hleft u le_rfl (fun w h1 h2 ↦ by rw [show w = u by omega]; exact hu) with
    ⟨x, hxu, hxsub, hxnot⟩
  rcases hright (N - (u + 1)) (u + 1) le_rfl le_rfl
    (fun w h1 h2 ↦ by rw [show w = u + 1 by omega]; exact hu1) with
    ⟨y, huy, hysub, hynot⟩
  refine ⟨x, y, hxu, huy, fun w h1 h2 ↦ ?_, hxnot, hynot⟩
  by_cases hwu : w ≤ u
  · exact hxsub w h1 hwu
  · exact hysub w (by omega) h2

private theorem isSymplecticCol_range'_iff {b L : ℕ} :
    IsSymplecticCol (List.range' b L) ↔ L ≤ b := by
  rw [isSymplecticCol_iff]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos L with rfl | hpos
    · omega
    · have hlast := h (L - 1) (by simp; omega)
      simp only [List.getElem_range'] at hlast
      omega
  · intro h k hk
    simp only [List.length_range'] at hk
    simp only [List.getElem_range']
    omega

/-- **Maximal intervals in symplectic columns (part 1)**: if a symplectic column `T` fails
`NoOddEvenPair`, it contains a maximal interval `I = [x, y]` (`x < y`) not of the form `(2m, 2m+1)`,
and `I` takes one of the four forms `(a)-(d)` around a maximal odd-starting even-length interval
`A₁ = List.range' a₁ t₁`. -/
theorem cor_maximalinterval_one {n t : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical t))
    (hnot : ¬ NoOddEvenPair T.colList) (hsym : T.IsKingSymplectic) :
    ∃ x y : ℕ, x < y ∧ (List.range' x (y - x + 1)).IsInfix T.colList ∧
      (x - 1 ∉ T.colList) ∧ (y + 1 ∉ T.colList) ∧
      ¬ (x = y ∨ Even x ∧ y = x + 1 ∧ ¬ Even y) ∧
      ∃ a₁ t₁ : ℕ, ¬ Even a₁ ∧ Even t₁ ∧ 2 ≤ t₁ ∧ t₁ ≤ t ∧
        ((List.range' x (y - x + 1) = List.range' a₁ t₁ ∧
            a₁ - 1 ∉ T.colList ∧ a₁ + t₁ ∉ T.colList ∧ t₁ + 1 ≤ a₁) ∨
         (List.range' x (y - x + 1) = (a₁ - 1) :: List.range' a₁ t₁ ∧
            Nat.paritySwap (a₁ - 1) ∉ T.colList ∧ a₁ + t₁ ∉ T.colList ∧ t₁ + 2 + 1 ≤ a₁) ∨
         (List.range' x (y - x + 1) = List.range' a₁ t₁ ++ [a₁ + t₁] ∧
            a₁ - 1 ∉ T.colList ∧ Nat.paritySwap (a₁ + t₁) ∉ T.colList ∧ t₁ + 1 ≤ a₁) ∨
         (List.range' x (y - x + 1) = (a₁ - 1) :: List.range' a₁ t₁ ++ [a₁ + t₁] ∧
            Nat.paritySwap (a₁ - 1) ∉ T.colList ∧ Nat.paritySwap (a₁ + t₁) ∉ T.colList ∧
            t₁ + 2 + 1 ≤ a₁)) := by
  have hsym_col : IsSymplecticCol T.colList :=
    BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp hsym
  have hex_pair : ∃ u, ¬ Even u ∧ u ∈ T.colList ∧ u + 1 ∈ T.colList := by
    rw [noOddEvenPair_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨z, hz, hzswap⟩
    by_cases hze : Even z
    · have hz1 : 1 ≤ z := (T.mem_colList_bounds z hz).1
      rw [Nat.paritySwap_apply_even hze] at hzswap
      refine ⟨z - 1, ?_, hzswap, by rwa [show z - 1 + 1 = z by omega]⟩
      intro ⟨k, hk⟩
      rcases hze with ⟨m, hm⟩
      omega
    · rw [Nat.paritySwap_apply_odd hze] at hzswap
      exact ⟨z, hze, hz, hzswap⟩
  rcases hex_pair with ⟨u, hu_odd, hu_mem, hu1_mem⟩
  rcases exists_maximal_interval_containing
    (fun w hw ↦ (T.mem_colList_bounds w hw).1)
    (fun w hw ↦ (T.mem_colList_bounds w hw).2) hu_mem hu1_mem with
    ⟨x, y, hxu, huy, hsub, hxnot, hynot⟩
  have hinf : (List.range' x (y - x + 1)).IsInfix T.colList :=
    range'_isInfix_of_subset T.pairwise_lt_colList (by omega) hsub
  have hlen_le : y - x + 1 ≤ t := by
    have h1 := hinf.sublist.length_le
    simpa [T.length_colList] using h1
  have hsym_I : y - x + 1 ≤ x :=
    isSymplecticCol_range'_iff.mp (hsym_col.sublist hinf.sublist)
  have hnot_bad : ¬ (x = y ∨ Even x ∧ y = x + 1 ∧ ¬ Even y) := by
    rintro (hxy | ⟨hxe, rfl, _⟩)
    · omega
    · have : u = x := by omega
      exact hu_odd (this ▸ hxe)
  have hx_pos : 1 ≤ x := (T.mem_colList_bounds x (hsub x le_rfl (by omega))).1
  refine ⟨x, y, by omega, hinf, hxnot, hynot, hnot_bad, ?_⟩
  by_cases hxe : Even x <;> by_cases hye : Even y
  · -- Case (b): x even, y even
    have hy_ge : x + 2 ≤ y := by
      rcases hxe with ⟨r, hr⟩; rcases hye with ⟨s, hs⟩; omega
    refine ⟨x + 1, y - x, fun ⟨k, hk⟩ ↦ by rcases hxe with ⟨r, hr⟩; omega, ?_, by omega, by omega,
      Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)⟩
    · rcases hxe with ⟨r, hr⟩; rcases hye with ⟨s, hs⟩; exact ⟨s - r, by omega⟩
    · rw [show y - x + 1 = (y - x) + 1 by omega, List.range'_succ]; simp
    · simp only [Nat.add_sub_cancel, Nat.paritySwap_apply_even hxe]; exact hxnot
    · rwa [show x + 1 + (y - x) = y + 1 by omega]
    · rcases hxe with ⟨r, hr⟩; rcases hye with ⟨s, hs⟩; omega
  · -- Case (d): x even, y odd
    have hy_ge : x + 3 ≤ y := by
      rcases hxe with ⟨r, hr⟩
      rcases Nat.even_or_odd y with hye' | ⟨s, hs⟩
      · exact absurd hye' hye
      · have hne : y ≠ x + 1 := fun heq ↦ hnot_bad (Or.inr ⟨⟨r, hr⟩, heq, hye⟩)
        omega
    refine ⟨x + 1, y - x - 1, fun ⟨k, hk⟩ ↦ by rcases hxe with ⟨r, hr⟩; omega, ?_, by omega,
      by omega, Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩))⟩
    · rcases hxe with ⟨r, hr⟩
      rcases Nat.even_or_odd y with hye' | ⟨s, hs⟩
      · exact absurd hye' hye
      · exact ⟨s - r, by omega⟩
    · have h1 : y - x + 1 = (y - x - 1) + 1 + 1 := by omega
      rw [h1, List.range'_succ, List.range'_concat]
      simp [show x + 1 + (y - x - 1) = y by omega]
    · simp only [Nat.add_sub_cancel, Nat.paritySwap_apply_even hxe]; exact hxnot
    · rw [show x + 1 + (y - x - 1) = y by omega, Nat.paritySwap_apply_odd hye]; exact hynot
    · omega
  · -- Case (a): x odd, y even
    refine ⟨x, y - x + 1, hxe, ?_, by omega, hlen_le, Or.inl ⟨rfl, hxnot, ?_, ?_⟩⟩
    · rcases Nat.even_or_odd x with hxe' | ⟨r, hr⟩
      · exact absurd hxe' hxe
      · rcases hye with ⟨s, hs⟩; exact ⟨s - r, by omega⟩
    · rwa [show x + (y - x + 1) = y + 1 by omega]
    · rcases Nat.even_or_odd x with hxe' | ⟨r, hr⟩
      · exact absurd hxe' hxe
      · rcases hye with ⟨s, hs⟩; omega
  · -- Case (c): x odd, y odd
    have hy_ge : x + 2 ≤ y := by
      rcases Nat.even_or_odd x with hxe' | ⟨r, hr⟩
      · exact absurd hxe' hxe
      · rcases Nat.even_or_odd y with hye' | ⟨s, hs⟩
        · exact absurd hye' hye
        · omega
    refine ⟨x, y - x, hxe, ?_, by omega, by omega, Or.inr (Or.inr (Or.inl ⟨?_, hxnot, ?_, ?_⟩))⟩
    · rcases Nat.even_or_odd x with hxe' | ⟨r, hr⟩
      · exact absurd hxe' hxe
      · rcases Nat.even_or_odd y with hye' | ⟨s, hs⟩
        · exact absurd hye' hye
        · exact ⟨s - r, by omega⟩
    · rw [List.range'_concat]; simp [show x + (y - x) = y by omega]
    · rw [show x + (y - x) = y by omega, Nat.paritySwap_apply_odd hye]; exact hynot
    · omega

/-- **Maximal intervals in symplectic columns (part 2)**: any single-column tableau whose column
equals one of the four interval forms `(a)-(d)` with the corresponding start lower bound is King
symplectic. -/
theorem cor_maximalinterval_two {n t a₁ t₁ : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical t))
    (hform :
      (T.colList = List.range' a₁ t₁ ∧ t₁ + 1 ≤ a₁) ∨
      (T.colList = (a₁ - 1) :: List.range' a₁ t₁ ∧ t₁ + 2 + 1 ≤ a₁) ∨
      (T.colList = List.range' a₁ t₁ ++ [a₁ + t₁] ∧ t₁ + 1 ≤ a₁) ∨
      (T.colList = (a₁ - 1) :: List.range' a₁ t₁ ++ [a₁ + t₁] ∧ t₁ + 2 + 1 ≤ a₁)) :
    T.IsKingSymplectic := by
  rw [BoundedSSYT.isKingSymplectic_iff_isSymplecticCol]
  rcases hform with ⟨heq, hle⟩ | ⟨heq, hle⟩ | ⟨heq, hle⟩ | ⟨heq, hle⟩
  · rw [heq, isSymplecticCol_range'_iff]; omega
  · have hr : (a₁ - 1) :: List.range' a₁ t₁ = List.range' (a₁ - 1) (t₁ + 1) := by
      rw [List.range'_succ, show a₁ - 1 + 1 = a₁ by omega]
    rw [heq, hr, isSymplecticCol_range'_iff]; omega
  · have hr : List.range' a₁ t₁ ++ [a₁ + t₁] = List.range' a₁ (t₁ + 1) := by
      rw [List.range'_concat, Nat.one_mul]
    rw [heq, hr, isSymplecticCol_range'_iff]; omega
  · have hr : (a₁ - 1) :: List.range' a₁ t₁ ++ [a₁ + t₁] = List.range' (a₁ - 1) (t₁ + 2) := by
      rw [show t₁ + 2 = (t₁ + 1) + 1 by omega, List.range'_succ,
        show a₁ - 1 + 1 = a₁ by omega, List.range'_concat, Nat.one_mul, List.cons_append]
    rw [heq, hr, isSymplecticCol_range'_iff]; omega

/-- Paired-interval refinement of `cor_maximalinterval_two`: under `¬ Even a₁`, `Even t₁`,
`2 ≤ t₁`, any tableau of form `(a)-(d)` is King symplectic, fails `NoOddEvenPair`, and contains
the parity-swap-invariant core interval `List.range' a₁ t₁`. -/
theorem cor_maximalinterval_two_paired {n t a₁ t₁ : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical t))
    (ha1 : ¬ Even a₁) (ht1e : Even t₁) (ht12 : 2 ≤ t₁)
    (hform :
      (T.colList = List.range' a₁ t₁ ∧ t₁ + 1 ≤ a₁) ∨
      (T.colList = (a₁ - 1) :: List.range' a₁ t₁ ∧ t₁ + 2 + 1 ≤ a₁) ∨
      (T.colList = List.range' a₁ t₁ ++ [a₁ + t₁] ∧ t₁ + 1 ≤ a₁) ∨
      (T.colList = (a₁ - 1) :: List.range' a₁ t₁ ++ [a₁ + t₁] ∧ t₁ + 2 + 1 ≤ a₁)) :
    T.IsKingSymplectic ∧ ¬ NoOddEvenPair T.colList ∧
      (∀ x, x ∈ List.range' a₁ t₁ ↔ Nat.paritySwap x ∈ List.range' a₁ t₁) := by
  have ha1_pos : 1 ≤ a₁ := Nat.pos_of_ne_zero fun h0 ↦ ha1 (h0 ▸ Even.zero)
  have hsym := cor_maximalinterval_two T hform
  have hinv := (lem_interval ha1_pos (by omega)).mpr ⟨ht12, ht1e, ha1⟩
  have hsub : ∀ x ∈ List.range' a₁ t₁, x ∈ T.colList := by
    intro x hx
    rcases hform with ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ <;> rw [heq] <;> simp [hx]
  have hno : ¬ NoOddEvenPair T.colList := by
    intro h
    have ha1_mem : a₁ ∈ List.range' a₁ t₁ := List.mem_range'.mpr ⟨0, by omega, by simp⟩
    exact h a₁ (hsub a₁ ha1_mem) (hsub _ ((hinv a₁).mp ha1_mem))
  exact ⟨hsym, hno, hinv⟩

/-! ### 6. General symplectic column decomposition (`thm:symplecticdecomposition`) -/

/-- **General symplectic column decomposition** (column-list form): a strict bounded column `a` is
symplectic if and only if it admits a canonical `SymplecticBlockDecomp` of total length `≤ n`
satisfying the block-start lower bounds
`2 * d.prefixLen j + d.blocks[j].len + 1 ≤ d.blocks[j].start`. -/
theorem thm_symplecticdecomposition_col {n t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) :
    IsSymplecticCol a ↔
      ∃ d : SymplecticBlockDecomp,
        d.toList = a ∧ d.IsCanonical ∧ d.toList.length ≤ n ∧
        ∀ j (hj : j < d.blocks.length),
          2 * d.prefixLen j + d.blocks[j].len + 1 ≤ d.blocks[j].start := by
  constructor
  · intro hsym
    refine ⟨decomposeCol a, toList_decomposeCol a,
      isCanonical_decomposeCol ha.2.1 (fun x hx ↦ (ha.2.2 x hx).1), ?_, ?_⟩
    · rw [toList_decomposeCol]
      exact IsSymplecticCol.length_le_of_isStrictBoundedColumn ha hsym
    · intro j hj
      exact block_start_ge_of_isSymplecticCol ha.2.1 (fun x hx ↦ (ha.2.2 x hx).1) hsym hj
  · rintro ⟨d, hto, hd, _, hbound⟩
    have hsym := isSymplecticCol_of_isCanonical_block_start_ge hd hbound
    rwa [hto] at hsym

/-- **General symplectic column decomposition** (tableau form): a single-column tableau `T` is
King symplectic if and only if its column list admits a canonical `SymplecticBlockDecomp` of
length `≤ n` satisfying the block-start lower bounds. -/
theorem thm_symplecticdecomposition {n t : ℕ}
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical t)) :
    T.IsKingSymplectic ↔
      ∃ d : SymplecticBlockDecomp,
        d.toList = T.colList ∧ d.IsCanonical ∧ d.toList.length ≤ n ∧
        ∀ j (hj : j < d.blocks.length),
          2 * d.prefixLen j + d.blocks[j].len + 1 ≤ d.blocks[j].start := by
  rw [BoundedSSYT.isKingSymplectic_iff_isSymplecticCol]
  exact thm_symplecticdecomposition_col T.isStrictBoundedColumn_colList

/-- **Uniqueness and parity-involution set partition** for the canonical symplectic decomposition:
any canonical decomposition of `a` equals `decomposeCol a`, the paired blocks flatten to
`pairedSet a = {x ∈ a | s(x) ∈ a}`, and the unpaired words flatten to
`unpaired = {x ∈ a | s(x) ∉ a}`, which satisfies `NoOddEvenPair` and partitions `a` disjointly
with `pairedSet a`. -/
theorem thm_symplecticdecomposition_unique_and_partition {n t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) :
    let unpaired := a.filter fun x ↦ decide (Nat.paritySwap x ∉ a)
    (∀ d' : SymplecticBlockDecomp, d'.IsCanonical → d'.toList = a → d' = decomposeCol a) ∧
    pairedSet a =
      ((decomposeCol a).blocks.map fun blk ↦ List.range' blk.start blk.len).flatten ∧
    unpaired =
      (decomposeCol a).headWord ++ ((decomposeCol a).blocks.map PairedBlock.tail).flatten ∧
    NoOddEvenPair unpaired ∧
    Disjoint (pairedSet a).toFinset unpaired.toFinset ∧
    (pairedSet a).toFinset ∪ unpaired.toFinset = a.toFinset := by
  intro unpaired
  have hc : (decomposeCol a).IsCanonical :=
    isCanonical_decomposeCol ha.2.1 (fun x hx ↦ (ha.2.2 x hx).1)
  have hto : (decomposeCol a).toList = a := toList_decomposeCol a
  have hunp_eq : unpaired =
      (decomposeCol a).headWord ++ ((decomposeCol a).blocks.map PairedBlock.tail).flatten := by
    let p : ℕ → Bool := fun x ↦ decide (Nat.paritySwap x ∉ a)
    have hhead : (decomposeCol a).headWord.filter p = (decomposeCol a).headWord := by
      rw [List.filter_eq_self]
      intro x hx
      have hnot := hc.2.2.1 x hx
      rw [hto] at hnot
      simp [p, hnot]
    have hblks : ∀ blks : List PairedBlock,
        (∀ blk ∈ blks, ¬ Even blk.start ∧ Even blk.len ∧ 2 ≤ blk.len ∧
          (∀ x ∈ List.range' blk.start blk.len, x ∈ a) ∧
          (∀ x ∈ blk.tail, Nat.paritySwap x ∉ a)) →
        (blks.map PairedBlock.toList).flatten.filter p =
          (blks.map PairedBlock.tail).flatten := by
      intro blks hblks
      induction blks with
      | nil => simp
      | cons blk bs ih =>
        rcases hblks blk (by simp) with ⟨hodd, hev, h2, hrsub, htsub⟩
        have hstart_pos : 1 ≤ blk.start := Nat.pos_of_ne_zero fun h0 ↦ hodd (h0 ▸ Even.zero)
        have hfr : (List.range' blk.start blk.len).filter p = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          have hs_mem := ((lem_interval hstart_pos (by omega)).mpr ⟨h2, hev, hodd⟩ x).mp hx
          simp [p, hrsub _ hs_mem]
        have hft : blk.tail.filter p = blk.tail := by
          rw [List.filter_eq_self]
          intro x hx
          simp [p, htsub x hx]
        simp only [List.map_cons, List.flatten_cons, PairedBlock.toList_def, List.filter_append,
          hfr, List.nil_append, hft]
        congr 1
        exact ih fun b hb ↦ hblks b (by simp [hb])
    have hblks_hyp : ∀ blk ∈ (decomposeCol a).blocks,
        ¬ Even blk.start ∧ Even blk.len ∧ 2 ≤ blk.len ∧
        (∀ x ∈ List.range' blk.start blk.len, x ∈ a) ∧
        (∀ x ∈ blk.tail, Nat.paritySwap x ∉ a) := by
      intro blk hblk
      rcases hc.2.2.2.1 blk hblk with ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rw [← hto, SymplecticBlockDecomp.toList_def, List.mem_append, List.mem_flatten]
        exact Or.inr ⟨blk.toList, List.mem_map.mpr ⟨blk, hblk, rfl⟩,
          by rw [PairedBlock.toList_def, List.mem_append]; exact Or.inl hx⟩
      · have := h4 x hx; rwa [hto] at this
    change a.filter p = _
    conv_lhs => rw [← hto, SymplecticBlockDecomp.toList_def]
    rw [List.filter_append, hhead, hblks _ hblks_hyp]
  refine ⟨fun d' hd' hto' ↦ decomposeCol_unique hd' hto',
    pairedSet_eq_blocks_flatten a, hunp_eq, ?_, ?_, ?_⟩
  · intro x hx hswap
    simp only [unpaired, List.mem_filter, decide_eq_true_eq] at hx hswap
    exact hx.2 hswap.1
  · rw [Finset.disjoint_left]
    intro x hxp hxu
    simp only [List.mem_toFinset, mem_pairedSet_iff, unpaired, List.mem_filter,
      decide_eq_true_eq] at hxp hxu
    exact hxu.2 hxp.2
  · ext x
    simp only [Finset.mem_union, List.mem_toFinset, mem_pairedSet_iff, unpaired, List.mem_filter,
      decide_eq_true_eq]
    by_cases hs : Nat.paritySwap x ∈ a <;> tauto

end Papers.arxiv_2606_24840
