module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hirotaka Yoneda, Masataka Yoneda, "Online
   Coloring for Graphs of Large Odd Girth", arXiv:2604.27690, https://arxiv.org/abs/2604.27690.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27690.Defs

import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith

/-!
# Group-Adjacency Graph `H⁺` and Even-Diameter Merging (Lemma `lem:x2-diameter`)

This module defines the group-adjacency graph `H⁺`, its distance layers `D₀, D₁, D₂`, the merged
base/group unions `mergeBases` and `mergeYPrime`, and proves the generalized walk-lifting and
even-diameter bounds (`evenDiam_merged_X_le` and `evenDiam_merged_Y_le`) corresponding to
Lemma `lem:x2-diameter` (`main.tex:421-438`) of H. Yoneda and M. Yoneda,
*Online Coloring for Graphs of Large Odd Girth* (`arXiv:2604.27690`).

## Main definitions

* `HPlus`: the group-adjacency graph `H⁺` on `{0, …, r - 1}` induced by the subsets `Y'_j`.
* `distZero`, `distOne`, `distTwo`: the sets `D₀, D₁, D₂` of vertices at distances `0, 1, 2` from
  a group `i` in `H⁺`.
* `mergeBases`, `mergeYPrime`: unions `⋃ j ∈ D, X_j` and `⋃ j ∈ D, Y'_j`.

## Main results

* `exists_walk_along_HPlus`: parity-preserving walk lifting from `H⁺` to `G`.
* `evenDiam_merged_X_le`: generalized Lemma `lem:x2-diameter` (part 1, bound `5 * d* + 12`).
* `evenDiam_merged_Y_le`: generalized Lemma `lem:x2-diameter` (part 2, bound `5 * d* + 14`).
-/

public section

namespace Papers.arxiv_2604_27690

open SimpleGraph

/-- The group-adjacency graph `H⁺` on `{0, …, r - 1}` (`main.tex:367`): groups `a` and `b` are
adjacent iff `a, b < r`, `a ≠ b`, and there is an edge of `G` between `yPrime a` and `yPrime b`. -/
def HPlus {V : Type*} (r : ℕ) (yPrime : ℕ → Finset V) (G : SimpleGraph V) : SimpleGraph ℕ where
  Adj a b := a < r ∧ b < r ∧ a ≠ b ∧ ∃ u ∈ yPrime a, ∃ w ∈ yPrime b, G.Adj u w
  symm := ⟨fun _ _ ⟨ha, hb, hne, u, hu, w, hw, hadj⟩ ↦
    ⟨hb, ha, hne.symm, w, hw, u, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `HPlus`. -/
theorem HPlus_adj {V : Type*} (r : ℕ) (yPrime : ℕ → Finset V) (G : SimpleGraph V) (a b : ℕ) :
    (HPlus r yPrime G).Adj a b ↔
      a < r ∧ b < r ∧ a ≠ b ∧ ∃ u ∈ yPrime a, ∃ w ∈ yPrime b, G.Adj u w := by
  rfl

/-- `D₀`: vertices at distance `0` from `i` in `H⁺`. -/
def distZero (i : ℕ) : Finset ℕ := {i}

/-- `D₁`: vertices at distance `1` from `i` in `H⁺` (the neighbors of `i` in `H⁺`). -/
noncomputable def distOne {V : Type*} (r : ℕ) (yPrime : ℕ → Finset V) (G : SimpleGraph V)
    (i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range r).filter fun j ↦ (HPlus r yPrime G).Adj i j

/-- `D₂`: vertices at distance `2` from `i` in `H⁺`. -/
noncomputable def distTwo {V : Type*} (r : ℕ) (yPrime : ℕ → Finset V) (G : SimpleGraph V)
    (i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range r).filter fun j ↦
    j ≠ i ∧ ¬ (HPlus r yPrime G).Adj i j ∧
      ∃ m ∈ distOne r yPrime G i, (HPlus r yPrime G).Adj m j

/-- Membership characterization for `distZero`. -/
theorem mem_distZero {i j : ℕ} : j ∈ distZero i ↔ j = i := by
  simp [distZero]

/-- Formula for `distZero`. -/
theorem distZero_eq (i : ℕ) : distZero i = {i} := by
  simp [distZero]

/-- Membership characterization for `distOne`. -/
theorem mem_distOne {V : Type*} {r : ℕ} {yPrime : ℕ → Finset V} {G : SimpleGraph V} {i j : ℕ} :
    j ∈ distOne r yPrime G i ↔ (HPlus r yPrime G).Adj i j := by
  classical
  simp only [distOne, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro hadj
  exact hadj.2.1

/-- Membership characterization for `distTwo`. -/
theorem mem_distTwo {V : Type*} {r : ℕ} {yPrime : ℕ → Finset V} {G : SimpleGraph V} {i j : ℕ} :
    j ∈ distTwo r yPrime G i ↔
      j ≠ i ∧ ¬ (HPlus r yPrime G).Adj i j ∧
        ∃ m, (HPlus r yPrime G).Adj i m ∧ (HPlus r yPrime G).Adj m j := by
  classical
  simp only [distTwo, Finset.mem_filter, Finset.mem_range, mem_distOne]
  constructor
  · rintro ⟨_, hne, hna, m, hm1, hm2⟩
    exact ⟨hne, hna, m, hm1, hm2⟩
  · rintro ⟨hne, hna, m, hm1, hm2⟩
    exact ⟨hm2.2.1, hne, hna, m, hm1, hm2⟩

/-- Walk-lifting lemma along `H⁺`: any walk `p` in `H⁺` from `a` to `b` lifts to a walk in `G`
between any `vs ∈ X a` and `ve ∈ X b` with `Even (w.length + p.length)` and length at most
`(p.length + 1) * dStar + 3 * p.length`. -/
theorem exists_walk_along_HPlus {V : Type*} {G : SimpleGraph V} {r dStar : ℕ}
    {X : ℕ → Finset V} {yPrime : ℕ → Finset V}
    (hX_diam : ∀ j < r, evenDiam G (X j : Set V) ≤ (dStar : ℕ∞))
    (hY_adj : ∀ j < r, ∀ u ∈ yPrime j, ∃ x ∈ X j, G.Adj u x)
    {a b : ℕ} (ha : a < r) (p : (HPlus r yPrime G).Walk a b)
    {vs ve : V} (hvs : vs ∈ X a) (hve : ve ∈ X b) :
    ∃ w : G.Walk vs ve,
      Even (w.length + p.length) ∧ w.length ≤ (p.length + 1) * dStar + 3 * p.length := by
  induction p generalizing vs with
  | nil =>
    obtain ⟨w, hweven, hwlen⟩ := (evenDiam_le_nat_iff.mp (hX_diam _ ha)) vs hvs ve hve
    exact ⟨w, by simpa using hweven, by simpa using hwlen⟩
  | @cons a c b hadj rest ih =>
    obtain ⟨_, hc, _, e, he, s, hs, hes⟩ := (HPlus_adj r yPrime G a c).mp hadj
    obtain ⟨e', he', hee'⟩ := hY_adj a ha e he
    obtain ⟨s', hs', hss'⟩ := hY_adj c hc s hs
    obtain ⟨w₁, hw₁_even, hw₁_len⟩ := (evenDiam_le_nat_iff.mp (hX_diam a ha)) vs hvs e' he'
    obtain ⟨w₂, hw₂_even, hw₂_len⟩ := ih hc hs' hve
    let w : G.Walk vs ve := w₁.append (.cons hee'.symm (.cons hes (.cons hss' w₂)))
    have hw_len : w.length = w₁.length + w₂.length + 3 := by
      simp only [w, Walk.length_append, Walk.length_cons]
      omega
    refine ⟨w, ?_, ?_⟩
    · have hsum : w.length + (Walk.cons hadj rest).length =
          w₁.length + (w₂.length + rest.length) + 4 := by
        rw [hw_len, Walk.length_cons]; omega
      rw [hsum]
      exact (hw₁_even.add hw₂_even).add ⟨2, rfl⟩
    · rw [hw_len, Walk.length_cons]
      nlinarith

/-- Union of bases `⋃ j ∈ D, X_j` indexed by a set `D` of group indices. -/
noncomputable def mergeBases {V : Type*} (bases : List (Finset V)) (D : Finset ℕ) : Finset V := by
  classical
  exact D.biUnion fun j ↦ bases.getD j ∅

/-- Union of `yPrime` sets `⋃ j ∈ D, Y'_j` indexed by a set `D` of group indices. -/
noncomputable def mergeYPrime {V : Type*} (yPrime : ℕ → Finset V) (D : Finset ℕ) : Finset V := by
  classical
  exact D.biUnion yPrime

/-- Membership characterization for `mergeBases`. -/
theorem mem_mergeBases {V : Type*} {bases : List (Finset V)} {D : Finset ℕ} {x : V} :
    x ∈ mergeBases bases D ↔ ∃ j ∈ D, ∃ hj : j < bases.length, x ∈ bases[j] := by
  classical
  simp only [mergeBases, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hjD, hxj⟩
    by_cases hj : j < bases.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at hxj
      exact ⟨j, hjD, hj, hxj⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)] at hxj
      exact absurd hxj (Finset.notMem_empty x)
  · rintro ⟨j, hjD, hj, hxj⟩
    refine ⟨j, hjD, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact hxj

/-- Membership characterization for `mergeYPrime`. -/
theorem mem_mergeYPrime {V : Type*} {yPrime : ℕ → Finset V} {D : Finset ℕ} {x : V} :
    x ∈ mergeYPrime yPrime D ↔ ∃ j ∈ D, x ∈ yPrime j := by
  classical
  simp [mergeYPrime]

/-- Generalized Lemma `lem:x2-diameter` (part 1, `main.tex:426-435`): if every vertex in `D` has a
walk of length `k ≤ 2` from `i` in `H⁺`, then `⋃ j ∈ D, X_j` has even-diameter at most
`5 * dStar + 12`. -/
theorem evenDiam_merged_X_le {V : Type*} {G : SimpleGraph V} {dStar : ℕ}
    {bases : List (Finset V)} {yPrime : ℕ → Finset V}
    (hX_diam : ∀ (j : ℕ) (hj : j < bases.length), evenDiam G (bases[j] : Set V) ≤ (dStar : ℕ∞))
    (hY_adj : ∀ (j : ℕ) (hj : j < bases.length), ∀ u ∈ yPrime j, ∃ x ∈ bases[j], G.Adj u x)
    {i k : ℕ} (hk : k ≤ 2) {D : Finset ℕ}
    (hD : ∀ j ∈ D, ∃ p : (HPlus bases.length yPrime G).Walk j i, p.length = k) :
    evenDiam G (mergeBases bases D : Set V) ≤ ((5 * dStar + 12 : ℕ) : ℕ∞) := by
  classical
  rw [evenDiam_le_nat_iff]
  intro vs hvs ve hve
  rw [Finset.mem_coe, mem_mergeBases] at hvs hve
  obtain ⟨gs, hgsD, hgs_lt, hvsX⟩ := hvs
  obtain ⟨ge, hgeD, hge_lt, hveX⟩ := hve
  obtain ⟨ps, hps_len⟩ := hD gs hgsD
  obtain ⟨pe, hpe_len⟩ := hD ge hgeD
  let Xfn : ℕ → Finset V := fun j ↦ bases.getD j ∅
  have hXfn_eq : ∀ (j : ℕ) (hj : j < bases.length), Xfn j = bases[j] := fun j hj ↦ by
    simp [Xfn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hXfn_diam : ∀ j < bases.length, evenDiam G (Xfn j : Set V) ≤ (dStar : ℕ∞) := by
    intro j hj; rw [hXfn_eq j hj]; exact hX_diam j hj
  have hYfn_adj : ∀ j < bases.length, ∀ u ∈ yPrime j, ∃ x ∈ Xfn j, G.Adj u x := by
    intro j hj u hu; rw [hXfn_eq j hj]; exact hY_adj j hj u hu
  let p : (HPlus bases.length yPrime G).Walk gs ge := ps.append pe.reverse
  have hp_len : p.length = 2 * k := by
    simp only [p, Walk.length_append, Walk.length_reverse, hps_len, hpe_len]
    omega
  obtain ⟨w, hweven, hwlen⟩ := exists_walk_along_HPlus hXfn_diam hYfn_adj hgs_lt p
    (by rwa [hXfn_eq gs hgs_lt]) (by rwa [hXfn_eq ge hge_lt])
  refine ⟨w, ?_, ?_⟩
  · rw [hp_len] at hweven
    exact (Nat.even_add.mp hweven).mpr ⟨k, by omega⟩
  · rw [hp_len] at hwlen
    have h2k : 2 * k ≤ 4 := by omega
    nlinarith

/-- Generalized Lemma `lem:x2-diameter` (part 2, `main.tex:437`): under the same hypotheses,
`⋃ j ∈ D, Y'_j` has even-diameter at most `5 * dStar + 14`. -/
theorem evenDiam_merged_Y_le {V : Type*} {G : SimpleGraph V} {dStar : ℕ}
    {bases : List (Finset V)} {yPrime : ℕ → Finset V}
    (hX_diam : ∀ (j : ℕ) (hj : j < bases.length), evenDiam G (bases[j] : Set V) ≤ (dStar : ℕ∞))
    (hY_adj : ∀ (j : ℕ) (hj : j < bases.length), ∀ u ∈ yPrime j, ∃ x ∈ bases[j], G.Adj u x)
    {i k : ℕ} (hi : i < bases.length) (hk : k ≤ 2) {D : Finset ℕ}
    (hD : ∀ j ∈ D, ∃ p : (HPlus bases.length yPrime G).Walk j i, p.length = k) :
    evenDiam G (mergeYPrime yPrime D : Set V) ≤ ((5 * dStar + 14 : ℕ) : ℕ∞) := by
  classical
  have hX_bound := evenDiam_merged_X_le hX_diam hY_adj hk hD
  rw [evenDiam_le_nat_iff] at hX_bound ⊢
  intro vs hvs ve hve
  rw [Finset.mem_coe, mem_mergeYPrime] at hvs hve
  obtain ⟨gs, hgsD, hvsY⟩ := hvs
  obtain ⟨ge, hgeD, hveY⟩ := hve
  obtain ⟨ps, _⟩ := hD gs hgsD
  obtain ⟨pe, _⟩ := hD ge hgeD
  have hgs_lt : gs < bases.length := by
    cases ps with
    | nil => exact hi
    | cons hadj _ => exact hadj.1
  have hge_lt : ge < bases.length := by
    cases pe with
    | nil => exact hi
    | cons hadj _ => exact hadj.1
  obtain ⟨xs, hxs, hvs_xs⟩ := hY_adj gs hgs_lt vs hvsY
  obtain ⟨xe, hxe, hve_xe⟩ := hY_adj ge hge_lt ve hveY
  have hxs_mem : xs ∈ (mergeBases bases D : Set V) :=
    Finset.mem_coe.mpr (mem_mergeBases.mpr ⟨gs, hgsD, hgs_lt, hxs⟩)
  have hxe_mem : xe ∈ (mergeBases bases D : Set V) :=
    Finset.mem_coe.mpr (mem_mergeBases.mpr ⟨ge, hgeD, hge_lt, hxe⟩)
  obtain ⟨w, hweven, hwlen⟩ := hX_bound xs hxs_mem xe hxe_mem
  let w' : G.Walk vs ve := Walk.cons hvs_xs (w.append (Walk.cons hve_xe.symm .nil))
  refine ⟨w', ?_, ?_⟩
  · have hlen : w'.length = w.length + 2 := by
      simp only [w', Walk.length_cons, Walk.length_append, Walk.length_nil]
    rw [hlen]
    exact hweven.add ⟨1, rfl⟩
  · simp only [w', Walk.length_cons, Walk.length_append, Walk.length_nil]
    omega

end Papers.arxiv_2604_27690
