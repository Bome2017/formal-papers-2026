module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanfang Chen, Jianfeng Hou, Xizhi Liu,
   Yixiao Zhang, Hongbin Zhao, "Turán numbers of $4$-uniform tight even cycles minus one edge",
   arXiv:2606.22828, https://arxiv.org/abs/2606.22828. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.TightPath
public import PaperLib.Combinatorics.Hypergraph.TuranDensity
public import PaperLib.Combinatorics.HypergraphRegularity.RemovalConsequences
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.ExtremalGraphTheory.MultipartiteSupersaturation
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for $4$-Uniform Tight Even Cycles and Odd-Bipartite Hypergraphs

This module develops the tight-cycle-minus-one-edge hypergraphs `tightCycleMinus`, expanded
triangles `expandedTriangle`, complete odd-bipartite templates `oddBipartite` and
`IsCompleteOddBipartite`, the extremal edge-count function `b4` (including its algebraic formula,
non-uniqueness, monotonicity, and asymptotic `1/2` density), and odd-bipartite lower bounds for
`C_{4k+2}^{4-}` and `C_\ell^4` (`4 \nmid \ell`), proved in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2606_22828.tightCycleMinus`, `expandedTriangle`,
  `expandedTriangle_two_embeds_tightCycleMinus_six`, `tightCycleMinus_erase_isIso`
- `Papers.arxiv_2606_22828.oddBipartite`, `IsCompleteOddBipartite`,
  `isCompleteOddBipartite_iff_parityLabeling`, `card_edges_oddBipartite_two`, `b4PartCount`, `b4`,
  `mul_48_b4PartCount_eq`, `exists_nonunique_extremal_oddBipartite`, `b4_mono`,
  `tendsto_b4_div_choose`, `abs_48_mul_b4_sub_pow4_le`, `exists_b4_sub_ge_choose3`
- `Papers.arxiv_2606_22828.not_embeds_tightCycleMinus_oddBipartite`,
  `b4_le_singleTuranNumber_tightCycleMinus`, `not_embeds_tightCycle_oddBipartite_of_not_dvd`,
  `one_half_le_singleTuranDensity_tightCycle_of_not_dvd`,
  `one_half_le_singleTuranDensity_tightCycleMinus`

## Source correspondence

All labels below refer to `main.tex`:

- `\label{SEC:Introduction}`: `tightCycleMinus`, `expandedTriangle`,
  `expandedTriangle_two_embeds_tightCycleMinus_six`, `oddBipartite`,
  `IsCompleteOddBipartite`, `b4PartCount`, `b4`, `mul_48_b4PartCount_eq`,
  `exists_nonunique_extremal_oddBipartite`, `b4_mono`, `tendsto_b4_div_choose`,
  `abs_48_mul_b4_sub_pow4_le`, `exists_b4_sub_ge_choose3`,
  `not_embeds_tightCycle_oddBipartite_of_not_dvd`,
  `b4_le_singleTuranNumber_tightCycle_of_not_dvd`,
  `one_half_le_singleTuranDensity_tightCycle_of_not_dvd`.
- `\label{FACT:odd-label}`:
  `isCompleteOddBipartite_iff_parityLabeling`.
- `\label{lem:odd-bip-Fk-free}`: `not_embeds_tightCycleMinus_oddBipartite`,
  `not_embeds_tightCycleMinus_of_isCompleteOddBipartite`,
  `b4_le_singleTuranNumber_tightCycleMinus`, `one_half_le_singleTuranDensity_tightCycleMinus`.

## Formalization Notes

None.
-/

public section

open Finset Filter
open scoped symmDiff

namespace Papers.arxiv_2606_22828

open TauCeti TauCeti.UniformHypergraph

/-! ### 1. Tight cycles minus one edge and expanded triangles -/

/-- The $r$-uniform tight cycle of length $m$ minus one edge $C_m^{r-}$ on `Fin m`, obtained for
`1 ≤ m` by deleting the last cyclic arc starting at `m - 1` from `tightCycle r m hrm`. -/
def tightCycleMinus (r m : ℕ) (hrm : r ≤ m) : UniformHypergraph r (Fin m) where
  edges :=
    if hm : 1 ≤ m then
      (tightCycle r m hrm).edges.erase (cyclicArcFinset m r ⟨m - 1, by omega⟩)
    else ∅
  edge_card e he := by
    split_ifs at he with hm
    · exact (tightCycle r m hrm).edge_card e (mem_of_mem_erase he)
    · exact absurd he (notMem_empty e)

/-- Definitional unfolding of `tightCycleMinus r m hrm`. -/
lemma tightCycleMinus_def (r m : ℕ) (hrm : r ≤ m) :
    tightCycleMinus r m hrm =
      ⟨if hm : 1 ≤ m then
          (tightCycle r m hrm).edges.erase (cyclicArcFinset m r ⟨m - 1, by omega⟩)
        else ∅,
        fun e he ↦ by
          split_ifs at he with hm
          · exact (tightCycle r m hrm).edge_card e (mem_of_mem_erase he)
          · exact absurd he (notMem_empty e)⟩ := by rfl

/-- When `1 ≤ m`, the edge finset of `tightCycleMinus r m hrm` is `(tightCycle r m hrm).edges`
with `cyclicArcFinset m r ⟨m - 1, _⟩` erased. -/
lemma edges_tightCycleMinus_of_pos {r m : ℕ} (hrm : r ≤ m) (hm : 1 ≤ m) :
    (tightCycleMinus r m hrm).edges =
      (tightCycle r m hrm).edges.erase (cyclicArcFinset m r ⟨m - 1, by omega⟩) := by
  rw [tightCycleMinus_def]
  dsimp only
  split_ifs
  rfl

/-- Membership characterization for `(tightCycleMinus r m hrm).edges`. -/
@[simp, grind =]
lemma mem_tightCycleMinus_edges_iff {r m : ℕ} {hrm : r ≤ m} {e : Finset (Fin m)} :
    e ∈ (tightCycleMinus r m hrm).edges ↔
      ∃ hm : 1 ≤ m, e ≠ cyclicArcFinset m r ⟨m - 1, by omega⟩ ∧
        e ∈ (tightCycle r m hrm).edges := by
  rw [tightCycleMinus_def]
  dsimp only
  split_ifs with hm
  · rw [mem_erase]
    exact ⟨fun h ↦ ⟨hm, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · simp [hm]

/-- Every hyperedge of `tightCycleMinus r m hrm` is a hyperedge of `tightCycle r m hrm`. -/
theorem tightCycleMinus_edges_subset_tightCycle (r m : ℕ) (hrm : r ≤ m) :
    (tightCycleMinus r m hrm).edges ⊆ (tightCycle r m hrm).edges :=
  fun _ he ↦ (mem_tightCycleMinus_edges_iff.mp he).2.2

/-- The tight cycle minus one edge embeds into the full tight cycle of the same uniformity and
length. -/
theorem tightCycleMinus_embeds_tightCycle (r m : ℕ) (hrm : r ≤ m) :
    (tightCycleMinus r m hrm).Embeds (tightCycle r m hrm) :=
  embeds_iff.mpr ⟨id, isEmbed_iff.mpr ⟨Function.injective_id,
    (isHom_id (tightCycle r m hrm)).mono_left (tightCycleMinus_edges_subset_tightCycle r m hrm)⟩⟩

/-- For `1 ≤ r < m`, the hypergraph `tightCycleMinus r m hrm.le` has `m - 1` hyperedges. -/
theorem card_edges_tightCycleMinus {r m : ℕ} (hr : 1 ≤ r) (hrm : r < m) :
    #(tightCycleMinus r m hrm.le).edges = m - 1 := by
  have hm : 1 ≤ m := by omega
  rw [edges_tightCycleMinus_of_pos hrm.le hm,
    card_erase_of_mem ((mem_tightCycle_edges_iff hrm.le).mpr ⟨⟨m - 1, by omega⟩, rfl⟩),
    card_edges_tightCycle hr hrm]

private def cyclicShiftEquiv {m : ℕ} (hm : 1 ≤ m) (s : ℕ) : Fin m ≃ Fin m where
  toFun x := ⟨(x.1 + s) % m, Nat.mod_lt _ hm⟩
  invFun y := ⟨(y.1 + (m - s % m)) % m, Nat.mod_lt _ hm⟩
  left_inv x := by
    ext
    dsimp only
    have hsm : s % m < m := Nat.mod_lt s hm
    have hdiv : s + (m - s % m) = m * (s / m + 1) := by
      have hdm := Nat.div_add_mod s m
      have hmul : m * (s / m + 1) = m * (s / m) + m := Nat.mul_add_one m (s / m)
      omega
    calc ((x.1 + s) % m + (m - s % m)) % m
        = (x.1 + (s + (m - s % m))) % m := by rw [Nat.mod_add_mod, Nat.add_assoc]
      _ = (x.1 + m * (s / m + 1)) % m := by rw [hdiv]
      _ = x.1 % m := Nat.add_mul_mod_self_left _ _ _
      _ = x.1 := Nat.mod_eq_of_lt x.2
  right_inv y := by
    ext
    dsimp only
    have hsm : s % m < m := Nat.mod_lt s hm
    have hdiv : (m - s % m) + s = m * (s / m + 1) := by
      have hdm := Nat.div_add_mod s m
      have hmul : m * (s / m + 1) = m * (s / m) + m := Nat.mul_add_one m (s / m)
      omega
    calc ((y.1 + (m - s % m)) % m + s) % m
        = (y.1 + ((m - s % m) + s)) % m := by rw [Nat.mod_add_mod, Nat.add_assoc]
      _ = (y.1 + m * (s / m + 1)) % m := by rw [hdiv]
      _ = y.1 % m := Nat.add_mul_mod_self_left _ _ _
      _ = y.1 := Nat.mod_eq_of_lt y.2

private lemma map_cyclicShiftEquiv_cyclicArcFinset {m q : ℕ} (hm : 1 ≤ m) (s : ℕ) (i : Fin m) :
    (cyclicArcFinset m q i).map (cyclicShiftEquiv hm s).toEmbedding =
      cyclicArcFinset m q (cyclicShiftEquiv hm s i) := by
  ext y
  rw [Finset.mem_map, mem_cyclicArcFinset_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases mem_cyclicArcFinset_iff.mp hx with ⟨j, hj, hxj⟩
    refine ⟨j, hj, ?_⟩
    dsimp only [cyclicShiftEquiv, Equiv.coe_toEmbedding]
    calc ((i.1 + s) % m + j) % m
        = (i.1 + s + j) % m := by rw [Nat.mod_add_mod]
      _ = (i.1 + j + s) % m := by congr 1; omega
      _ = ((i.1 + j) % m + s) % m := by rw [← Nat.mod_add_mod]
      _ = (x.1 + s) % m := by rw [hxj]
  · rintro ⟨j, hj, hy⟩
    refine ⟨⟨(i.1 + j) % m, Nat.mod_lt _ hm⟩, mem_cyclicArcFinset_iff.mpr ⟨j, hj, rfl⟩, ?_⟩
    ext
    dsimp only [cyclicShiftEquiv, Equiv.coe_toEmbedding]
    calc ((i.1 + j) % m + s) % m
        = (i.1 + j + s) % m := by rw [Nat.mod_add_mod]
      _ = (i.1 + s + j) % m := by congr 1; omega
      _ = ((i.1 + s) % m + j) % m := by rw [← Nat.mod_add_mod]
      _ = y.1 := hy

/-- Erasing any hyperedge `e` from `tightCycle r m hrm` yields an $r$-uniform hypergraph isomorphic
to `tightCycleMinus r m hrm` via a cyclic vertex shift. -/
theorem tightCycleMinus_erase_isIso {r m : ℕ} (hrm : r ≤ m) {e : Finset (Fin m)}
    (he : e ∈ (tightCycle r m hrm).edges) :
    (⟨(tightCycle r m hrm).edges.erase e,
      fun f hf ↦ (tightCycle r m hrm).edge_card f (mem_of_mem_erase hf)⟩ :
        UniformHypergraph r (Fin m)).IsIso (tightCycleMinus r m hrm) := by
  rcases (mem_tightCycle_edges_iff hrm).mp he with ⟨i₀, rfl⟩
  have hm : 1 ≤ m := Fin.pos i₀
  let s : ℕ := m - 1 - i₀.1
  let φ : Fin m ≃ Fin m := cyclicShiftEquiv hm s
  have hφi₀ : φ i₀ = ⟨m - 1, by omega⟩ := by
    ext
    change (i₀.1 + s) % m = m - 1
    have hadd : i₀.1 + s = m - 1 := by omega
    rw [hadd, Nat.mod_eq_of_lt (by omega)]
  have hauto : (tightCycle r m hrm).mapEquiv φ = tightCycle r m hrm := by
    ext f
    rw [mem_mapEquiv_edges_iff, mem_tightCycle_edges_iff hrm, mem_tightCycle_edges_iff hrm]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨φ i, ?_⟩
      have hmap : (f.map φ.symm.toEmbedding).map φ.toEmbedding = f := by ext x; simp
      rw [← hmap, hi, map_cyclicShiftEquiv_cyclicArcFinset (q := r) hm s i]
    · rintro ⟨j, rfl⟩
      refine ⟨φ.symm j, ?_⟩
      have h1 := map_cyclicShiftEquiv_cyclicArcFinset (q := r) hm s (φ.symm j)
      change (cyclicArcFinset m r (φ.symm j)).map φ.toEmbedding = cyclicArcFinset m r (φ (φ.symm j))
        at h1
      rw [φ.apply_symm_apply] at h1
      rw [← h1]
      ext x; simp
  refine isIso_iff.mpr ⟨⟨φ, fun f _ ↦ ?_⟩⟩
  rw [edges_tightCycleMinus_of_pos hrm hm, mem_erase, mem_erase, ← hφi₀,
    ← map_cyclicShiftEquiv_cyclicArcFinset (q := r) hm s i₀]
  have hne : f.map φ.toEmbedding ≠ (cyclicArcFinset m r i₀).map φ.toEmbedding ↔
      f ≠ cyclicArcFinset m r i₀ := (Finset.map_injective φ.toEmbedding).ne_iff
  have hmem : f.map φ.toEmbedding ∈ (tightCycle r m hrm).edges ↔
      f ∈ (tightCycle r m hrm).edges := by
    conv_lhs => rw [← hauto]
    exact map_mem_mapEquiv_edges_iff
  rw [hne, hmem]

/-- The $2r$-uniform expanded triangle $\mathcal{C}_3^{2r}$ on `Fin (3 * r)`, whose edges are the
three pairwise unions of the $r$-blocks `[0, r)`, `[r, 2r)`, and `[2r, 3r)`. -/
def expandedTriangle (r : ℕ) : UniformHypergraph (2 * r) (Fin (3 * r)) where
  edges :=
    { univ.filter (fun i : Fin (3 * r) ↦ i.1 < 2 * r),
      univ.filter (fun i : Fin (3 * r) ↦ r ≤ i.1),
      univ.filter (fun i : Fin (3 * r) ↦ i.1 < r ∨ 2 * r ≤ i.1) }
  edge_card e he := by
    rcases mem_insert.mp he with rfl | he
    · have hbij : #(univ.filter (fun i : Fin (3 * r) ↦ i.1 < 2 * r)) = #(range (2 * r)) :=
        card_bij (fun i _ ↦ i.1) (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, by have := mem_range.mp hk; omega⟩,
            mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩)
      rw [hbij, card_range]
    · rcases mem_insert.mp he with rfl | he
      · have hbij : #(univ.filter (fun i : Fin (3 * r) ↦ r ≤ i.1)) = #(range (2 * r)) :=
          card_bij (fun i _ ↦ i.1 - r)
            (fun i hi ↦ by have := (mem_filter.mp hi).2; exact mem_range.mpr (by omega))
            (fun i₁ h₁ i₂ h₂ h ↦ by
              have := (mem_filter.mp h₁).2; have := (mem_filter.mp h₂).2
              exact Fin.ext (by omega))
            (fun k hk ↦ by
              have := mem_range.mp hk
              exact ⟨⟨r + k, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
                by dsimp; omega⟩)
        rw [hbij, card_range]
      · rw [mem_singleton] at he
        subst he
        have hbij : #(univ.filter (fun i : Fin (3 * r) ↦ i.1 < r ∨ 2 * r ≤ i.1)) =
            #(range (2 * r)) :=
          card_bij (fun i _ ↦ if i.1 < r then i.1 else i.1 - r)
            (fun i hi ↦ by
              rcases (mem_filter.mp hi).2 with hlt | hge
              · simp only [hlt, ↓reduceIte]; exact mem_range.mpr (by omega)
              · have hnot : ¬ i.1 < r := by omega
                simp only [hnot, ↓reduceIte]; exact mem_range.mpr (by omega))
            (fun i₁ h₁ i₂ h₂ h ↦ by
              rcases (mem_filter.mp h₁).2 with h1 | h1 <;>
                rcases (mem_filter.mp h₂).2 with h2 | h2 <;>
                split_ifs at h <;> exact Fin.ext (by omega))
            (fun k hk ↦ by
              have hk2 : k < 2 * r := mem_range.mp hk
              by_cases hkr : k < r
              · exact ⟨⟨k, by omega⟩, mem_filter.mpr ⟨mem_univ _, Or.inl hkr⟩, by simp [hkr]⟩
              · refine ⟨⟨k + r, by omega⟩,
                  mem_filter.mpr ⟨mem_univ _, Or.inr (by dsimp; omega)⟩, ?_⟩
                dsimp only; split_ifs <;> omega)
        rw [hbij, card_range]

/-- Definitional unfolding of `expandedTriangle r`. -/
lemma expandedTriangle_def (r : ℕ) :
    (expandedTriangle r).edges =
      { univ.filter (fun i : Fin (3 * r) ↦ i.1 < 2 * r),
        univ.filter (fun i : Fin (3 * r) ↦ r ≤ i.1),
        univ.filter (fun i : Fin (3 * r) ↦ i.1 < r ∨ 2 * r ≤ i.1) } := by rfl

/-- For `1 ≤ r`, `expandedTriangle r` has exactly `3` hyperedges. -/
theorem card_edges_expandedTriangle {r : ℕ} (hr : 1 ≤ r) : #(expandedTriangle r).edges = 3 := by
  rw [expandedTriangle_def]
  have h12 : univ.filter (fun i : Fin (3 * r) ↦ i.1 < 2 * r) ≠
      univ.filter (fun i : Fin (3 * r) ↦ r ≤ i.1) := by
    intro h
    have hmem : (⟨0, by omega⟩ : Fin (3 * r)) ∈ univ.filter (fun i : Fin (3 * r) ↦ r ≤ i.1) :=
      h ▸ mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩
    have := (mem_filter.mp hmem).2; dsimp at this; omega
  have h13 : univ.filter (fun i : Fin (3 * r) ↦ i.1 < 2 * r) ≠
      univ.filter (fun i : Fin (3 * r) ↦ i.1 < r ∨ 2 * r ≤ i.1) := by
    intro h
    have hmem : (⟨r, by omega⟩ : Fin (3 * r)) ∈
        univ.filter (fun i : Fin (3 * r) ↦ i.1 < r ∨ 2 * r ≤ i.1) :=
      h ▸ mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩
    have hcond := (mem_filter.mp hmem).2
    dsimp only at hcond; omega
  have h23 : univ.filter (fun i : Fin (3 * r) ↦ r ≤ i.1) ≠
      univ.filter (fun i : Fin (3 * r) ↦ i.1 < r ∨ 2 * r ≤ i.1) := by
    intro h
    have hmem : (⟨r, by omega⟩ : Fin (3 * r)) ∈
        univ.filter (fun i : Fin (3 * r) ↦ i.1 < r ∨ 2 * r ≤ i.1) :=
      h ▸ mem_filter.mpr ⟨mem_univ _, le_rfl⟩
    have hcond := (mem_filter.mp hmem).2
    dsimp only at hcond; omega
  rw [card_insert_of_notMem, card_pair h23]
  simp [h12, h13]

/-- The $4$-uniform expanded triangle $\mathcal{C}_3^4$ embeds as a subhypergraph into
$C_6^{4-}$. -/
theorem expandedTriangle_two_embeds_tightCycleMinus_six :
    (expandedTriangle 2).Embeds (tightCycleMinus 4 6 (by decide)) := by
  refine embeds_iff.mpr ⟨id, isEmbed_iff.mpr ⟨Function.injective_id, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  rw [image_id, mem_tightCycleMinus_edges_iff]
  refine ⟨by decide, ?_⟩
  rw [mem_tightCycle_edges_iff (by decide)]
  have h5 : ∀ x : Fin 6, x ∈ cyclicArcFinset 6 4 ⟨5, by decide⟩ ↔
      x.1 = 5 ∨ x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by
    intro x; rw [mem_cyclicArcFinset_iff]; fin_cases x <;> decide
  rw [expandedTriangle_def] at he
  rcases mem_insert.mp he with rfl | he
  · refine ⟨fun h ↦ ?_, ⟨0, by decide⟩, ?_⟩
    · have hm : (⟨3, by decide⟩ : Fin 6) ∈ cyclicArcFinset 6 4 ⟨5, by decide⟩ :=
        h ▸ mem_filter.mpr ⟨mem_univ _, by decide⟩
      exact absurd ((h5 _).mp hm) (by decide)
    · ext x; rw [mem_filter, mem_cyclicArcFinset_iff]; fin_cases x <;> decide
  · rcases mem_insert.mp he with rfl | he
    · refine ⟨fun h ↦ ?_, ⟨2, by decide⟩, ?_⟩
      · have hm : (⟨3, by decide⟩ : Fin 6) ∈ cyclicArcFinset 6 4 ⟨5, by decide⟩ :=
          h ▸ mem_filter.mpr ⟨mem_univ _, by decide⟩
        exact absurd ((h5 _).mp hm) (by decide)
      · ext x; rw [mem_filter, mem_cyclicArcFinset_iff]; fin_cases x <;> decide
    · rw [mem_singleton] at he
      subst he
      refine ⟨fun h ↦ ?_, ⟨4, by decide⟩, ?_⟩
      · have hm : (⟨4, by decide⟩ : Fin 6) ∈ cyclicArcFinset 6 4 ⟨5, by decide⟩ :=
          h ▸ mem_filter.mpr ⟨mem_univ _, Or.inr (by decide)⟩
        exact absurd ((h5 _).mp hm) (by decide)
      · ext x; rw [mem_filter, mem_cyclicArcFinset_iff]; fin_cases x <;> decide

/-! ### 2. Complete odd-bipartite hypergraphs, parity labeling, and `b4` -/

/-- The odd-bipartite $2r$-uniform hypergraph $\mathbb{B}_{2r}^{\mathrm{odd}}(X, Y)$ on `V` whose
edges are all $2r$-element subsets of `X ∪ Y` meeting `X` in an odd number of vertices. -/
def oddBipartite (r : ℕ) {V : Type*} [DecidableEq V] (X Y : Finset V) :
    UniformHypergraph (2 * r) V where
  edges := ((X ∪ Y).powersetCard (2 * r)).filter (fun e ↦ Odd #(e ∩ X))
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `oddBipartite r X Y`. -/
lemma oddBipartite_def (r : ℕ) {V : Type*} [DecidableEq V] (X Y : Finset V) :
    oddBipartite r X Y =
      ⟨((X ∪ Y).powersetCard (2 * r)).filter (fun e ↦ Odd #(e ∩ X)),
        fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- Membership characterization for `(oddBipartite r X Y).edges`. -/
@[simp, grind =]
lemma mem_oddBipartite_edges_iff {r : ℕ} {V : Type*} [DecidableEq V] {X Y e : Finset V} :
    e ∈ (oddBipartite r X Y).edges ↔ e ⊆ X ∪ Y ∧ #e = 2 * r ∧ Odd #(e ∩ X) := by
  rw [oddBipartite_def, mem_filter, mem_powersetCard, and_assoc]

/-- Interchanging disjoint vertex parts `X` and `Y` leaves `oddBipartite r X Y` unchanged because
every edge has even size `2 * r`. -/
theorem oddBipartite_comm (r : ℕ) {V : Type*} [DecidableEq V] {X Y : Finset V}
    (hdisj : Disjoint X Y) : oddBipartite r X Y = oddBipartite r Y X := by
  ext e
  rw [mem_oddBipartite_edges_iff, mem_oddBipartite_edges_iff, union_comm X Y]
  refine and_congr_right fun hesub ↦ and_congr_right fun hecard ↦ ?_
  have hunion : e ∩ X ∪ e ∩ Y = e := by
    rw [← inter_union_distrib_left, union_comm X Y, inter_eq_left.mpr hesub]
  have hd : Disjoint (e ∩ X) (e ∩ Y) :=
    hdisj.mono inter_subset_right inter_subset_right
  have hsum : #(e ∩ X) + #(e ∩ Y) = 2 * r := by
    rw [← card_union_of_disjoint hd, hunion, hecard]
  simp only [Nat.odd_iff]
  omega

/-- A $4$-uniform hypergraph `G` on a finite vertex type `V` is **complete odd-bipartite** if `V`
admits a partition `X ⊔ Y = univ` with `G = oddBipartite 2 X Y`. -/
def IsCompleteOddBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 4 V) : Prop :=
  ∃ X Y : Finset V, Disjoint X Y ∧ X ∪ Y = univ ∧ G = oddBipartite 2 X Y

/-- Definitional unfolding of `IsCompleteOddBipartite G`. -/
lemma isCompleteOddBipartite_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 4 V) :
    IsCompleteOddBipartite G =
      ∃ X Y : Finset V, Disjoint X Y ∧ X ∪ Y = univ ∧ G = oddBipartite 2 X Y := by rfl

/-- Characterization of `IsCompleteOddBipartite G`. -/
@[grind =]
lemma isCompleteOddBipartite_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 4 V} :
    IsCompleteOddBipartite G ↔
      ∃ X Y : Finset V, Disjoint X Y ∧ X ∪ Y = univ ∧ G = oddBipartite 2 X Y := Iff.rfl

private lemma mapEquiv_oddBipartite {r : ℕ} {U V : Type*} [DecidableEq U] [DecidableEq V]
    (φ : U ≃ V) (X Y : Finset U) :
    (oddBipartite r X Y).mapEquiv φ =
      oddBipartite r (X.map φ.toEmbedding) (Y.map φ.toEmbedding) := by
  ext e
  rw [mem_mapEquiv_edges_iff, mem_oddBipartite_edges_iff, mem_oddBipartite_edges_iff]
  have hsub : e.map φ.symm.toEmbedding ⊆ X ∪ Y ↔
      e ⊆ X.map φ.toEmbedding ∪ Y.map φ.toEmbedding := by
    constructor
    · intro h v hv
      have hm := h (mem_map_of_mem φ.symm.toEmbedding hv)
      rcases mem_union.mp hm with hX | hY
      · exact mem_union_left _ (Finset.mem_map.mpr ⟨φ.symm v, hX, φ.apply_symm_apply v⟩)
      · exact mem_union_right _ (Finset.mem_map.mpr ⟨φ.symm v, hY, φ.apply_symm_apply v⟩)
    · intro h u hu
      rcases Finset.mem_map.mp hu with ⟨v, hv, rfl⟩
      rcases mem_union.mp (h hv) with hX | hY
      · rcases Finset.mem_map.mp hX with ⟨x, hx, hxv⟩
        have : φ.symm v = x := by rw [← hxv, Equiv.coe_toEmbedding, φ.symm_apply_apply]
        exact mem_union_left _ (this ▸ hx)
      · rcases Finset.mem_map.mp hY with ⟨y, hy, hyv⟩
        have : φ.symm v = y := by rw [← hyv, Equiv.coe_toEmbedding, φ.symm_apply_apply]
        exact mem_union_right _ (this ▸ hy)
  have hinter : #(e.map φ.symm.toEmbedding ∩ X) = #(e ∩ X.map φ.toEmbedding) := by
    refine card_bij (fun u _ ↦ φ u) ?_ (fun _ _ _ _ h ↦ φ.injective h) ?_
    · intro u hu
      rcases mem_inter.mp hu with ⟨hue, huX⟩
      rcases Finset.mem_map.mp hue with ⟨v, hv, huv⟩
      have hv_eq : φ u = v := by
        calc φ u = φ (φ.symm v) := congrArg φ huv.symm
          _ = v := φ.apply_symm_apply v
      exact mem_inter.mpr ⟨hv_eq ▸ hv, mem_map_of_mem φ.toEmbedding huX⟩
    · intro v hv
      rcases mem_inter.mp hv with ⟨hve, hvX⟩
      rcases Finset.mem_map.mp hvX with ⟨u, huX, rfl⟩
      refine ⟨u, mem_inter.mpr ⟨?_, huX⟩, rfl⟩
      exact Finset.mem_map.mpr ⟨φ u, hve, φ.symm_apply_apply u⟩
  rw [hsub, card_map, hinter]

/-- Complete odd-bipartiteness is preserved under hypergraph isomorphism. -/
theorem IsCompleteOddBipartite.of_isIso {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] {G₁ : UniformHypergraph 4 U} {G₂ : UniformHypergraph 4 V}
    (hG₁ : IsCompleteOddBipartite G₁) (hiso : G₁.IsIso G₂) : IsCompleteOddBipartite G₂ := by
  rcases hG₁ with ⟨X, Y, hdisj, hunion, rfl⟩
  rcases isIso_iff.mp hiso with ⟨φ⟩
  refine ⟨X.map φ.toEquiv.toEmbedding, Y.map φ.toEquiv.toEmbedding,
    disjoint_iff_ne.mpr fun _ hx _ hy hEq ↦ ?_, ?_, ?_⟩
  · rcases Finset.mem_map.mp hx with ⟨x, hxX, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y, hyY, hEq'⟩
    exact disjoint_iff_ne.mp hdisj x hxX y hyY
      (φ.toEquiv.toEmbedding.injective (hEq.trans hEq'.symm))
  · ext v
    simp only [mem_union, Finset.mem_map, Equiv.coe_toEmbedding, mem_univ, iff_true]
    have hmem : φ.toEquiv.symm v ∈ X ∪ Y := by rw [hunion]; exact mem_univ _
    rcases mem_union.mp hmem with hX | hY
    · exact Or.inl ⟨φ.toEquiv.symm v, hX, φ.toEquiv.apply_symm_apply v⟩
    · exact Or.inr ⟨φ.toEquiv.symm v, hY, φ.toEquiv.apply_symm_apply v⟩
  · exact φ.mapEquiv_eq.symm.trans (mapEquiv_oddBipartite φ.toEquiv X Y)

private lemma odd_iff_natCast_zmod_two_eq_one (n : ℕ) : Odd n ↔ (n : ZMod 2) = 1 := by
  rw [Nat.odd_iff]
  constructor
  · intro h
    have h1 : ((n % 2 : ℕ) : ZMod 2) = (1 : ZMod 2) := by rw [h, Nat.cast_one]
    rwa [ZMod.natCast_mod n 2] at h1
  · intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast] at hval
    exact hval

/-- Parity-labeling characterization of complete odd-bipartite $4$-graphs: `G` is complete
odd-bipartite if and only if there exists `χ : V → ZMod 2` such that a $4$-subset `e` is an edge of
`G` precisely when `∑ x ∈ e, χ x = 1`. -/
theorem isCompleteOddBipartite_iff_parityLabeling {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 4 V} :
    IsCompleteOddBipartite G ↔
      ∃ χ : V → ZMod 2, ∀ e : Finset V, #e = 4 → (e ∈ G.edges ↔ ∑ x ∈ e, χ x = 1) := by
  constructor
  · rintro ⟨X, Y, _, hunion, rfl⟩
    refine ⟨fun v ↦ if v ∈ X then 1 else 0, fun e he ↦ ?_⟩
    rw [mem_oddBipartite_edges_iff, hunion]
    have hsum : ∑ x ∈ e, (if x ∈ X then (1 : ZMod 2) else 0) = (#(e ∩ X) : ZMod 2) := by
      rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_one]
    rw [hsum, ← odd_iff_natCast_zmod_two_eq_one]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨subset_univ e, he, h⟩⟩
  · rintro ⟨χ, hχ⟩
    let X : Finset V := univ.filter (fun v ↦ χ v = 1)
    let Y : Finset V := univ.filter (fun v ↦ χ v ≠ 1)
    refine ⟨X, Y, disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁, filter_union_filter_not_eq _ univ, ?_⟩
    ext e
    by_cases he : #e = 4
    · rw [hχ e he, mem_oddBipartite_edges_iff, filter_union_filter_not_eq _ univ]
      have hval : ∀ x : V, χ x = if x ∈ X then 1 else 0 := fun x ↦ by
        simp only [X, mem_filter, mem_univ, true_and]
        split_ifs with hx
        · exact hx
        · have hc : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          exact (hc (χ x)).resolve_right hx
      have hsum : ∑ x ∈ e, χ x = (#(e ∩ X) : ZMod 2) := by
        calc ∑ x ∈ e, χ x
            = ∑ x ∈ e, (if x ∈ X then (1 : ZMod 2) else 0) := sum_congr rfl fun x _ ↦ hval x
          _ = (#(e ∩ X) : ZMod 2) := by
              rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_one]
      rw [hsum, ← odd_iff_natCast_zmod_two_eq_one]
      exact ⟨fun h ↦ ⟨subset_univ e, he, h⟩, fun h ↦ h.2.2⟩
    · refine ⟨fun h ↦ absurd (G.edge_card e h) he,
        fun h ↦ absurd ((oddBipartite 2 X Y).edge_card e h) he⟩

/-- For disjoint vertex sets `X` and `Y`, `(oddBipartite 2 X Y)` has
`#X * (#Y).choose 3 + #Y * (#X).choose 3` hyperedges. -/
theorem card_edges_oddBipartite_two {V : Type*} [DecidableEq V] {X Y : Finset V}
    (hdisj : Disjoint X Y) :
    #(oddBipartite 2 X Y).edges = #X * (#Y).choose 3 + #Y * (#X).choose 3 := by
  let S₁ : Finset (Finset V) :=
    (X.powersetCard 1 ×ˢ Y.powersetCard 3).image (fun p ↦ p.1 ∪ p.2)
  let S₃ : Finset (Finset V) :=
    (X.powersetCard 3 ×ˢ Y.powersetCard 1).image (fun p ↦ p.1 ∪ p.2)
  have hinter_left : ∀ {A B : Finset V}, A ⊆ X → B ⊆ Y → (A ∪ B) ∩ X = A := by
    intro A B hA hB
    have hd : Disjoint B X := hdisj.symm.mono_left hB
    rw [union_inter_distrib_right, inter_eq_left.mpr hA,
      disjoint_iff_inter_eq_empty.mp hd, union_empty]
  have hinter_right : ∀ {A B : Finset V}, A ⊆ X → B ⊆ Y → (A ∪ B) ∩ Y = B := by
    intro A B hA hB
    have hd : Disjoint A Y := hdisj.mono_left hA
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hd,
      inter_eq_left.mpr hB, empty_union]
  have heq : (oddBipartite 2 X Y).edges = S₁ ∪ S₃ := by
    ext e
    rw [mem_oddBipartite_edges_iff, mem_union]
    constructor
    · rintro ⟨hesub, he4, hodd⟩
      have hunion : (e ∩ X) ∪ (e ∩ Y) = e := by
        rw [← inter_union_distrib_left, inter_eq_left.mpr hesub]
      have hd : Disjoint (e ∩ X) (e ∩ Y) := hdisj.mono inter_subset_right inter_subset_right
      have hsum : #(e ∩ X) + #(e ∩ Y) = 4 := by
        rw [← card_union_of_disjoint hd, hunion, he4]
      have h13 : #(e ∩ X) = 1 ∧ #(e ∩ Y) = 3 ∨ #(e ∩ X) = 3 ∧ #(e ∩ Y) = 1 := by
        rw [Nat.odd_iff] at hodd
        omega
      rcases h13 with ⟨h1, h3⟩ | ⟨h3, h1⟩
      · exact Or.inl <| mem_image.mpr ⟨(e ∩ X, e ∩ Y), mem_product.mpr
          ⟨mem_powersetCard.mpr ⟨inter_subset_right, h1⟩,
           mem_powersetCard.mpr ⟨inter_subset_right, h3⟩⟩, hunion⟩
      · exact Or.inr <| mem_image.mpr ⟨(e ∩ X, e ∩ Y), mem_product.mpr
          ⟨mem_powersetCard.mpr ⟨inter_subset_right, h3⟩,
           mem_powersetCard.mpr ⟨inter_subset_right, h1⟩⟩, hunion⟩
    · rintro (hS₁ | hS₃)
      · rcases mem_image.mp hS₁ with ⟨⟨A, B⟩, hp, rfl⟩
        rcases mem_product.mp hp with ⟨hA, hB⟩
        rcases mem_powersetCard.mp hA with ⟨hAX, hA1⟩
        rcases mem_powersetCard.mp hB with ⟨hBY, hB3⟩
        refine ⟨union_subset_union hAX hBY, ?_, ?_⟩
        · rw [card_union_of_disjoint (hdisj.mono hAX hBY), hA1, hB3]
        · rw [hinter_left hAX hBY, hA1]; decide
      · rcases mem_image.mp hS₃ with ⟨⟨A, B⟩, hp, rfl⟩
        rcases mem_product.mp hp with ⟨hA, hB⟩
        rcases mem_powersetCard.mp hA with ⟨hAX, hA3⟩
        rcases mem_powersetCard.mp hB with ⟨hBY, hB1⟩
        refine ⟨union_subset_union hAX hBY, ?_, ?_⟩
        · rw [card_union_of_disjoint (hdisj.mono hAX hBY), hA3, hB1]
        · rw [hinter_left hAX hBY, hA3]; decide
  have hdisjS : Disjoint S₁ S₃ := by
    rw [disjoint_left]
    intro e he₁ he₃
    rcases mem_image.mp he₁ with ⟨⟨A₁, B₁⟩, hp₁, rfl⟩
    rcases mem_image.mp he₃ with ⟨⟨A₃, B₃⟩, hp₃, hEq⟩
    have hA₁ := mem_powersetCard.mp (mem_product.mp hp₁).1
    have hB₁ := mem_powersetCard.mp (mem_product.mp hp₁).2
    have hA₃ := mem_powersetCard.mp (mem_product.mp hp₃).1
    have hB₃ := mem_powersetCard.mp (mem_product.mp hp₃).2
    have hc₁ : #((A₁ ∪ B₁) ∩ X) = 1 := by rw [hinter_left hA₁.1 hB₁.1, hA₁.2]
    have hc₃ : #((A₃ ∪ B₃) ∩ X) = 3 := by rw [hinter_left hA₃.1 hB₃.1, hA₃.2]
    dsimp only at hEq
    rw [hEq] at hc₃
    omega
  have hinj_union : ∀ i j : ℕ,
      Set.InjOn (fun p : Finset V × Finset V ↦ p.1 ∪ p.2)
        ((X.powersetCard i ×ˢ Y.powersetCard j : Finset _) : Set _) := by
    intro i j p₁ hp₁ p₂ hp₂ hEq
    have h₁X := (mem_powersetCard.mp (mem_product.mp (mem_coe.mp hp₁)).1).1
    have h₁Y := (mem_powersetCard.mp (mem_product.mp (mem_coe.mp hp₁)).2).1
    have h₂X := (mem_powersetCard.mp (mem_product.mp (mem_coe.mp hp₂)).1).1
    have h₂Y := (mem_powersetCard.mp (mem_product.mp (mem_coe.mp hp₂)).2).1
    dsimp only at hEq
    exact Prod.ext
      (by rw [← hinter_left h₁X h₁Y, ← hinter_left h₂X h₂Y, hEq])
      (by rw [← hinter_right h₁X h₁Y, ← hinter_right h₂X h₂Y, hEq])
  have hcS₁ : #S₁ = #X * (#Y).choose 3 := by
    rw [card_image_of_injOn (hinj_union 1 3), card_product, card_powersetCard, card_powersetCard,
      Nat.choose_one_right]
  have hcS₃ : #S₃ = #Y * (#X).choose 3 := by
    rw [card_image_of_injOn (hinj_union 3 1), card_product, card_powersetCard, card_powersetCard,
      Nat.choose_one_right, mul_comm]
  rw [heq, card_union_of_disjoint hdisjS, hcS₁, hcS₃]

/-- Edge count `a * (n - a).choose 3 + (n - a) * a.choose 3` of a complete odd-bipartite $4$-graph
on $n$ vertices with part sizes `a` and `n - a` (`0 ≤ a ≤ n`). -/
def b4PartCount (n a : ℕ) : ℕ := a * (n - a).choose 3 + (n - a) * a.choose 3

/-- Definitional unfolding of `b4PartCount n a`. -/
lemma b4PartCount_def (n a : ℕ) :
    b4PartCount n a = a * (n - a).choose 3 + (n - a) * a.choose 3 := by rfl

/-- Symmetry `b4PartCount n (n - a) = b4PartCount n a` for `a ≤ n`. -/
lemma b4PartCount_sub (n a : ℕ) (ha : a ≤ n) : b4PartCount n (n - a) = b4PartCount n a := by
  rw [b4PartCount_def, b4PartCount_def, Nat.sub_sub_self ha, add_comm]

/-- Maximum number of edges $b(n) = b_4(n) = \max_{0 \le a \le n} b_4(a, n - a)$ in a complete
odd-bipartite $4$-graph on $n$ vertices. -/
def b4 (n : ℕ) : ℕ := (range (n + 1)).sup (b4PartCount n)

/-- Definitional unfolding of `b4 n`. -/
lemma b4_def (n : ℕ) : b4 n = (range (n + 1)).sup (b4PartCount n) := by rfl

/-- For every `a ≤ n`, `b4PartCount n a ≤ b4 n`. -/
lemma b4PartCount_le_b4 {n a : ℕ} (ha : a ≤ n) : b4PartCount n a ≤ b4 n :=
  le_sup (f := b4PartCount n) (mem_range.mpr (by omega))

/-- Every `n : ℕ` admits an optimal part size `a ≤ n` with `b4PartCount n a = b4 n`. -/
lemma exists_b4PartCount_eq_b4 (n : ℕ) : ∃ a ≤ n, b4PartCount n a = b4 n := by
  rcases exists_mem_eq_sup (range (n + 1)) ⟨0, mem_range.mpr (by omega)⟩ (b4PartCount n) with
    ⟨a, ha, hEq⟩
  exact ⟨a, by have := mem_range.mp ha; omega, hEq.symm.trans (b4_def n).symm⟩

/-- Every complete odd-bipartite $4$-graph on a finite type `V` has at most `b4 (Fintype.card V)`
hyperedges. -/
theorem card_edges_le_b4_of_isCompleteOddBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 4 V} (hG : IsCompleteOddBipartite G) :
    #G.edges ≤ b4 (Fintype.card V) := by
  rcases hG with ⟨X, Y, hdisj, hunion, rfl⟩
  have hsum : #X + #Y = Fintype.card V := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ]
  have hY : #Y = Fintype.card V - #X := by omega
  rw [card_edges_oddBipartite_two hdisj, hY, ← b4PartCount_def]
  exact b4PartCount_le_b4 (by omega)

/-- On every finite vertex type `V`, there exists a complete odd-bipartite $4$-graph `G` with
`#G.edges = b4 (Fintype.card V)`. -/
theorem exists_isCompleteOddBipartite_card_edges_eq_b4 (V : Type*) [Fintype V] [DecidableEq V] :
    ∃ G : UniformHypergraph 4 V, IsCompleteOddBipartite G ∧ #G.edges = b4 (Fintype.card V) := by
  rcases exists_b4PartCount_eq_b4 (Fintype.card V) with ⟨a, ha, hEq⟩
  rcases exists_subset_card_eq (s := (univ : Finset V)) (by simpa using ha) with ⟨X, _, hX⟩
  let Y : Finset V := univ \ X
  have hdisj : Disjoint X Y := disjoint_sdiff_self_right
  have hunion : X ∪ Y = univ := union_sdiff_of_subset (subset_univ X)
  have hY : #Y = Fintype.card V - a := by
    rw [card_sdiff_of_subset (subset_univ X), card_univ, hX]
  refine ⟨oddBipartite 2 X Y, ⟨X, Y, hdisj, hunion, rfl⟩, ?_⟩
  rw [card_edges_oddBipartite_two hdisj, hX, hY, ← b4PartCount_def, hEq]

private lemma six_mul_choose_three_int (k : ℕ) :
    6 * (k.choose 3 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2) := by
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose k 3
  have hd3 : k.descFactorial 3 = k * (k - 1) * (k - 2) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    ring
  have hfac : (3 : ℕ).factorial = 6 := by decide
  rw [hd3, hfac] at hdesc
  rcases k with _ | _ | k'
  · decide
  · decide
  · have hcast : (6 : ℤ) * ((k' + 2).choose 3 : ℤ) =
        ((k' + 2 : ℕ) : ℤ) * ((k' + 1 : ℕ) : ℤ) * (k' : ℤ) := by
      exact_mod_cast hdesc.symm
    push_cast at hcast ⊢
    linarith

/-- Polynomial identities expressing `48 * b4PartCount n a` in terms of `n` and the part imbalance
`d = |2 * a - n|` for `a ≤ n`. -/
theorem mul_48_b4PartCount_eq {n a : ℕ} (ha : a ≤ n) :
    let d : ℤ := |2 * (a : ℤ) - (n : ℤ)|
    48 * (b4PartCount n a : ℤ) =
        ((n : ℤ) ^ 2 - d ^ 2) * ((n : ℤ) ^ 2 + d ^ 2 - 6 * (n : ℤ) + 8) ∧
      48 * (b4PartCount n a : ℤ) =
        ((n : ℤ) ^ 2 - 3 * (n : ℤ) + 4) ^ 2 - (d ^ 2 - (3 * (n : ℤ) - 4)) ^ 2 := by
  intro d
  have h1 := six_mul_choose_three_int (n - a)
  have h2 := six_mul_choose_three_int a
  have hsub : ((n - a : ℕ) : ℤ) = (n : ℤ) - (a : ℤ) := Nat.cast_sub ha
  rw [hsub] at h1
  have hd2 : d ^ 2 = (2 * (a : ℤ) - (n : ℤ)) ^ 2 := sq_abs _
  have h48 : 48 * (b4PartCount n a : ℤ) =
      8 * (a : ℤ) * (6 * ((n - a).choose 3 : ℤ)) +
        8 * ((n : ℤ) - (a : ℤ)) * (6 * (a.choose 3 : ℤ)) := by
    rw [b4PartCount_def]
    push_cast [ha]
    ring
  rw [h48, h1, h2, hd2]
  constructor <;> ring

private lemma gap_sq_ge_of_even_odd {d m : ℤ} (hd0 : 0 ≤ d) (hpar : d % 2 = 0)
    (hm_pos : 1 ≤ m) (hm_par : m % 2 = 1) : (4 : ℤ) * m ^ 2 ≤ (d ^ 2 - (m ^ 2 + 1)) ^ 2 := by
  have hne : d ≠ m := by omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : d ≤ m - 1 := by omega
    have hsq : d ^ 2 ≤ (m - 1) ^ 2 :=
      mul_self_le_mul_self hd0 hle |> fun h ↦ by simpa [sq] using h
    have hdiff : 2 * m ≤ (m ^ 2 + 1) - d ^ 2 := by linarith
    have hmul := mul_self_le_mul_self (by omega : (0 : ℤ) ≤ 2 * m) hdiff
    calc (4 : ℤ) * m ^ 2 = (2 * m) * (2 * m) := by ring
      _ ≤ ((m ^ 2 + 1) - d ^ 2) * ((m ^ 2 + 1) - d ^ 2) := hmul
      _ = (d ^ 2 - (m ^ 2 + 1)) ^ 2 := by ring
  · have hge : m + 1 ≤ d := by omega
    have hsq : (m + 1) ^ 2 ≤ d ^ 2 :=
      mul_self_le_mul_self (by omega) hge |> fun h ↦ by simpa [sq] using h
    have hdiff : 2 * m ≤ d ^ 2 - (m ^ 2 + 1) := by linarith
    have hmul := mul_self_le_mul_self (by omega : (0 : ℤ) ≤ 2 * m) hdiff
    calc (4 : ℤ) * m ^ 2 = (2 * m) * (2 * m) := by ring
      _ ≤ (d ^ 2 - (m ^ 2 + 1)) * (d ^ 2 - (m ^ 2 + 1)) := hmul
      _ = (d ^ 2 - (m ^ 2 + 1)) ^ 2 := by ring

private lemma exists_nonunique_extremal_aux (t : ℕ) {n : ℕ}
    (hn_eq : n = 12 * t ^ 2 + 20 * t + 10) :
    ∃ G₁ G₂ : UniformHypergraph 4 (Fin n),
      IsCompleteOddBipartite G₁ ∧ IsCompleteOddBipartite G₂ ∧
      #G₁.edges = b4 n ∧ #G₂.edges = b4 n ∧ ¬ G₁.IsIso G₂ := by
  let m : ℕ := 6 * t + 5
  let a₁ : ℕ := 6 * t ^ 2 + 7 * t + 3
  let a₂ : ℕ := 6 * t ^ 2 + 7 * t + 2
  have ha₁_le : a₁ ≤ n := by rw [hn_eq]; dsimp only [a₁]; omega
  have ha₂_le : a₂ ≤ n := by rw [hn_eq]; dsimp only [a₂]; omega
  have hd₁ : |2 * (a₁ : ℤ) - (n : ℤ)| = (m : ℤ) - 1 := by
    rw [hn_eq]; dsimp only [a₁, m]
    have hneg : 2 * ((6 * t ^ 2 + 7 * t + 3 : ℕ) : ℤ) -
        ((12 * t ^ 2 + 20 * t + 10 : ℕ) : ℤ) = -(((6 * t + 5 : ℕ) : ℤ) - 1) := by
      push_cast; ring
    rw [hneg, abs_neg, abs_of_nonneg (by push_cast; omega)]
  have hd₂ : |2 * (a₂ : ℤ) - (n : ℤ)| = (m : ℤ) + 1 := by
    rw [hn_eq]; dsimp only [a₂, m]
    have hneg : 2 * ((6 * t ^ 2 + 7 * t + 2 : ℕ) : ℤ) -
        ((12 * t ^ 2 + 20 * t + 10 : ℕ) : ℤ) = -(((6 * t + 5 : ℕ) : ℤ) + 1) := by
      push_cast; ring
    rw [hneg, abs_neg, abs_of_nonneg (by push_cast; omega)]
  have h3n_int : 3 * (n : ℤ) - 4 = (m : ℤ) ^ 2 + 1 := by
    rw [hn_eq]; dsimp only [m]; push_cast; ring
  have hmax : ∀ a ≤ n, b4PartCount n a ≤ b4PartCount n a₁ := fun a ha ↦ by
    have heq_a := (mul_48_b4PartCount_eq ha).2
    have heq_a₁ := (mul_48_b4PartCount_eq ha₁_le).2
    rw [hd₁] at heq_a₁
    set d : ℤ := |2 * (a : ℤ) - (n : ℤ)|
    have hpar : d % 2 = 0 := by
      have hd_even : (2 * (a : ℤ) - (n : ℤ)) % 2 = 0 := by
        have hn_even : (n : ℤ) % 2 = 0 := by
          rw [hn_eq]
          have : (12 * t ^ 2 + 20 * t + 10) % 2 = 0 := by omega
          exact_mod_cast this
        omega
      rcases abs_choice (2 * (a : ℤ) - (n : ℤ)) with h | h <;> omega
    have hm_pos : (1 : ℤ) ≤ (m : ℤ) := by dsimp only [m]; push_cast; omega
    have hm_par : (m : ℤ) % 2 = 1 := by dsimp only [m]; push_cast; omega
    have hgap := gap_sq_ge_of_even_odd (abs_nonneg _) hpar hm_pos hm_par
    have hrhs₁ : (((m : ℤ) - 1) ^ 2 - ((m : ℤ) ^ 2 + 1)) ^ 2 = 4 * (m : ℤ) ^ 2 := by ring
    have h48_le : 48 * (b4PartCount n a : ℤ) ≤ 48 * (b4PartCount n a₁ : ℤ) := by
      rw [heq_a, heq_a₁, h3n_int, hrhs₁]
      linarith
    exact_mod_cast le_of_mul_le_mul_left h48_le (by decide : (0 : ℤ) < 48)
  have hb4_eq₁ : b4PartCount n a₁ = b4 n :=
    le_antisymm (b4PartCount_le_b4 ha₁_le) (by
      rw [b4_def]
      exact Finset.sup_le fun a ha ↦ hmax a (by have := mem_range.mp ha; omega))
  have hb4_eq₂ : b4PartCount n a₂ = b4 n := by
    have heq₁ := (mul_48_b4PartCount_eq ha₁_le).2
    have heq₂ := (mul_48_b4PartCount_eq ha₂_le).2
    rw [hd₁] at heq₁
    rw [hd₂] at heq₂
    have h48 : 48 * (b4PartCount n a₂ : ℤ) = 48 * (b4PartCount n a₁ : ℤ) := by
      rw [heq₁, heq₂, h3n_int]; ring
    have ha₂₁ : b4PartCount n a₂ = b4PartCount n a₁ := by
      exact_mod_cast mul_left_cancel₀ (by decide : (48 : ℤ) ≠ 0) h48
    exact ha₂₁.trans hb4_eq₁
  let X₁ : Finset (Fin n) := univ.filter (fun i : Fin n ↦ i.1 < a₁)
  let Y₁ : Finset (Fin n) := univ.filter (fun i : Fin n ↦ a₁ ≤ i.1)
  let X₂ : Finset (Fin n) := univ.filter (fun i : Fin n ↦ i.1 < a₂)
  let Y₂ : Finset (Fin n) := univ.filter (fun i : Fin n ↦ a₂ ≤ i.1)
  have hcard_lt : ∀ k ≤ n, #(univ.filter (fun i : Fin n ↦ i.1 < k)) = k := fun k hk ↦
    (card_bij (fun i _ ↦ i.1) (fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, (mem_range.mp hj).trans_le hk⟩,
        mem_filter.mpr ⟨mem_univ _, mem_range.mp hj⟩, rfl⟩)).trans (card_range k)
  have hX₁ : #X₁ = a₁ := hcard_lt a₁ ha₁_le
  have hX₂ : #X₂ = a₂ := hcard_lt a₂ ha₂_le
  have hdisj₁ : Disjoint X₁ Y₁ := disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by omega
  have hdisj₂ : Disjoint X₂ Y₂ := disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by omega
  have hunion₁ : X₁ ∪ Y₁ = univ := by
    ext i
    simp only [X₁, Y₁, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact lt_or_ge i.1 a₁
  have hunion₂ : X₂ ∪ Y₂ = univ := by
    ext i
    simp only [X₂, Y₂, mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact lt_or_ge i.1 a₂
  have hY₁ : #Y₁ = n - a₁ := by
    have := card_union_of_disjoint hdisj₁
    rw [hunion₁, card_univ, Fintype.card_fin, hX₁] at this; omega
  have hY₂ : #Y₂ = n - a₂ := by
    have := card_union_of_disjoint hdisj₂
    rw [hunion₂, card_univ, Fintype.card_fin, hX₂] at this; omega
  let G₁ : UniformHypergraph 4 (Fin n) := oddBipartite 2 X₁ Y₁
  let G₂ : UniformHypergraph 4 (Fin n) := oddBipartite 2 X₂ Y₂
  refine ⟨G₁, G₂, ⟨X₁, Y₁, hdisj₁, hunion₁, rfl⟩, ⟨X₂, Y₂, hdisj₂, hunion₂, rfl⟩, ?_, ?_, ?_⟩
  · rw [card_edges_oddBipartite_two hdisj₁, hX₁, hY₁, ← b4PartCount_def, hb4_eq₁]
  · rw [card_edges_oddBipartite_two hdisj₂, hX₂, hY₂, ← b4PartCount_def, hb4_eq₂]
  · intro hiso
    rcases isIso_iff.mp hiso.symm with ⟨φ⟩
    let S : Finset (Fin n) := Y₂.map φ.toEquiv.toEmbedding
    have hScard : #S = n - a₂ := by rw [card_map, hY₂]
    have hS_indep : ∀ e ∈ G₁.edges, ¬ e ⊆ S := by
      intro e he hsub
      have hpre : e.map φ.toEquiv.symm.toEmbedding ⊆ Y₂ := by
        intro u hu
        rcases Finset.mem_map.mp hu with ⟨v, hv, rfl⟩
        rcases Finset.mem_map.mp (hsub hv) with ⟨y, hy, hyv⟩
        have : φ.toEquiv.symm v = y := by rw [← hyv]; exact φ.toEquiv.symm_apply_apply y
        exact this ▸ hy
      have heG₂ : e.map φ.toEquiv.symm.toEmbedding ∈ G₂.edges := by
        have hm := φ.symm.map_mem_edges_iff (e := e)
        rw [Iso.symm_toEquiv] at hm
        exact hm.mpr he
      rcases mem_oddBipartite_edges_iff.mp heG₂ with ⟨_, _, hodd⟩
      have hd : Disjoint (e.map φ.toEquiv.symm.toEmbedding) X₂ := hdisj₂.symm.mono_left hpre
      rw [disjoint_iff_inter_eq_empty.mp hd, card_empty] at hodd
      exact Nat.not_odd_zero hodd
    have hSX_SY : #(S ∩ X₁) + #(S ∩ Y₁) = n - a₂ := by
      have hu : (S ∩ X₁) ∪ (S ∩ Y₁) = S := by
        rw [← inter_union_distrib_left, hunion₁, inter_univ]
      rw [← card_union_of_disjoint (hdisj₁.mono inter_subset_right inter_subset_right), hu, hScard]
    have hSY_le : #(S ∩ Y₁) ≤ n - a₁ := by
      rw [← hY₁]; exact card_le_card inter_subset_right
    have hSX_le : #(S ∩ X₁) ≤ a₁ := by
      rw [← hX₁]; exact card_le_card inter_subset_right
    have hn_sub_a₂ : n - a₂ = 6 * t ^ 2 + 13 * t + 8 := by rw [hn_eq]; dsimp only [a₂]; omega
    have hn_sub_a₁ : n - a₁ = 6 * t ^ 2 + 13 * t + 7 := by rw [hn_eq]; dsimp only [a₁]; omega
    have ha₁_def : a₁ = 6 * t ^ 2 + 7 * t + 3 := rfl
    have hSX_pos : 1 ≤ #(S ∩ X₁) := by omega
    have h3 : 3 ≤ #(S ∩ X₁) ∨ 3 ≤ #(S ∩ Y₁) := by omega
    rcases h3 with h3X | h3Y
    · have h1Y : 1 ≤ #(S ∩ Y₁) := by omega
      rcases exists_subset_card_eq h3X with ⟨A, hA, hA3⟩
      rcases exists_subset_card_eq h1Y with ⟨B, hB, hB1⟩
      have hdAB : Disjoint A B :=
        hdisj₁.mono (hA.trans inter_subset_right) (hB.trans inter_subset_right)
      have heG₁ : A ∪ B ∈ G₁.edges := by
        rw [mem_oddBipartite_edges_iff, hunion₁]
        have hdBX : Disjoint B X₁ := hdisj₁.symm.mono_left (hB.trans inter_subset_right)
        have hinter : (A ∪ B) ∩ X₁ = A := by
          rw [union_inter_distrib_right, inter_eq_left.mpr (hA.trans inter_subset_right),
            disjoint_iff_inter_eq_empty.mp hdBX, union_empty]
        refine ⟨subset_univ _, ?_, ?_⟩
        · rw [card_union_of_disjoint hdAB, hA3, hB1]
        · rw [hinter, hA3]; decide
      exact hS_indep (A ∪ B) heG₁
        (union_subset (hA.trans inter_subset_left) (hB.trans inter_subset_left))
    · rcases exists_subset_card_eq hSX_pos with ⟨A, hA, hA1⟩
      rcases exists_subset_card_eq h3Y with ⟨B, hB, hB3⟩
      have hdAB : Disjoint A B :=
        hdisj₁.mono (hA.trans inter_subset_right) (hB.trans inter_subset_right)
      have heG₁ : A ∪ B ∈ G₁.edges := by
        rw [mem_oddBipartite_edges_iff, hunion₁]
        have hdBX : Disjoint B X₁ := hdisj₁.symm.mono_left (hB.trans inter_subset_right)
        have hinter : (A ∪ B) ∩ X₁ = A := by
          rw [union_inter_distrib_right, inter_eq_left.mpr (hA.trans inter_subset_right),
            disjoint_iff_inter_eq_empty.mp hdBX, union_empty]
        refine ⟨subset_univ _, ?_, ?_⟩
        · rw [card_union_of_disjoint hdAB, hA1, hB3]
        · rw [hinter, hA1]; decide
      exact hS_indep (A ∪ B) heG₁
        (union_subset (hA.trans inter_subset_left) (hB.trans inter_subset_left))

/-- Non-uniqueness up to isomorphism of extremal complete odd-bipartite $4$-graphs: for every
`t : ℕ`, setting `m = 6 * t + 5` and `n = (m ^ 2 + 5) / 3`, we have `3 * n - 5 = m ^ 2` and there
exist two non-isomorphic complete odd-bipartite $4$-graphs on `Fin n` both attaining `b4 n`
hyperedges. -/
theorem exists_nonunique_extremal_oddBipartite (t : ℕ) :
    let m : ℕ := 6 * t + 5
    let n : ℕ := (m ^ 2 + 5) / 3
    3 * n - 5 = m ^ 2 ∧
      ∃ G₁ G₂ : UniformHypergraph 4 (Fin n),
        IsCompleteOddBipartite G₁ ∧ IsCompleteOddBipartite G₂ ∧
        #G₁.edges = b4 n ∧ #G₂.edges = b4 n ∧ ¬ G₁.IsIso G₂ := by
  intro m n
  have hm2 : m ^ 2 + 5 = 3 * (12 * t ^ 2 + 20 * t + 10) := by dsimp only [m]; ring
  have hn_eq : n = 12 * t ^ 2 + 20 * t + 10 := by
    dsimp only [n]
    rw [hm2, Nat.mul_div_right _ (by decide : 0 < 3)]
  exact ⟨by omega, exists_nonunique_extremal_aux t hn_eq⟩

/-- Monotonicity of `b4`: `m ≤ n → b4 m ≤ b4 n`. -/
theorem b4_mono {m n : ℕ} (hmn : m ≤ n) : b4 m ≤ b4 n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine ih.trans ?_
    rw [b4_def k]
    refine Finset.sup_le fun a ha ↦ ?_
    have hak : a ≤ k := by have := mem_range.mp ha; omega
    have hle : b4PartCount k a ≤ b4PartCount (k + 1) a := by
      rw [b4PartCount_def, b4PartCount_def]
      have hsub : k - a ≤ k + 1 - a := by omega
      exact add_le_add (Nat.mul_le_mul_left a (Nat.choose_le_choose 3 hsub))
        (Nat.mul_le_mul_right (a.choose 3) hsub)
    exact hle.trans (b4PartCount_le_b4 (by omega))

private lemma mul_48_b4_bounds (n : ℕ) :
    ((n : ℤ) ^ 2 - 3 * (n : ℤ) + 4) ^ 2 - (96 * (n : ℤ) + 32) ≤ 48 * (b4 n : ℤ) ∧
      48 * (b4 n : ℤ) ≤ ((n : ℤ) ^ 2 - 3 * (n : ℤ) + 4) ^ 2 := by
  have hup : 48 * (b4 n : ℤ) ≤ ((n : ℤ) ^ 2 - 3 * (n : ℤ) + 4) ^ 2 := by
    rcases exists_b4PartCount_eq_b4 n with ⟨a, ha, hEq⟩
    rw [← hEq, (mul_48_b4PartCount_eq ha).2]
    have hsq : 0 ≤ (|2 * (a : ℤ) - (n : ℤ)| ^ 2 - (3 * (n : ℤ) - 4)) ^ 2 := sq_nonneg _
    linarith
  refine ⟨?_, hup⟩
  rcases n with _ | _ | _ | _ | n'
  · have hb : b4 0 = 0 := by decide
    rw [hb]; norm_num
  · have hb : b4 1 = 0 := by decide
    rw [hb]; norm_num
  · have hb : b4 2 = 0 := by decide
    rw [hb]; norm_num
  · have hb : b4 3 = 0 := by decide
    rw [hb]; norm_num
  · set n : ℕ := n' + 4
    have hn4 : 4 ≤ n := by omega
    let s : ℕ := Nat.sqrt (3 * n)
    have hs_sq_le : s * s ≤ 3 * n := Nat.sqrt_le (3 * n)
    have hlt_succ : 3 * n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (3 * n)
    have hs_ge : 3 ≤ s := by
      by_contra hs_lt
      have : (s + 1) * (s + 1) ≤ 9 := by nlinarith
      omega
    let m : ℕ := if s % 2 = n % 2 then s else s - 1
    have hm_par : m % 2 = n % 2 := by dsimp only [m]; split_ifs with hp <;> [exact hp; omega]
    have hm_le_s : m ≤ s := by dsimp only [m]; split_ifs <;> omega
    have hs_le_m1 : s ≤ m + 1 := by dsimp only [m]; split_ifs <;> omega
    have hm_le_n : m ≤ n := by nlinarith
    let a : ℕ := (n - m) / 2
    have ha_le : a ≤ n := by omega
    have hd_eq : |2 * (a : ℤ) - (n : ℤ)| = (m : ℤ) := by
      have h1 : 2 * (a : ℤ) - (n : ℤ) = -(m : ℤ) := by omega
      rw [h1, abs_neg, abs_of_nonneg (Nat.cast_nonneg m)]
    have hpart_le : 48 * (b4PartCount n a : ℤ) ≤ 48 * (b4 n : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left 48 (b4PartCount_le_b4 ha_le)
    have hid := (mul_48_b4PartCount_eq ha_le).2
    rw [hd_eq] at hid
    have hm_sq_le : (m : ℤ) ^ 2 ≤ 3 * (n : ℤ) := by
      have : m * m ≤ 3 * n := (Nat.mul_le_mul hm_le_s hm_le_s).trans hs_sq_le
      have hcast : ((m * m : ℕ) : ℤ) ≤ ((3 * n : ℕ) : ℤ) := by exact_mod_cast this
      push_cast at hcast; nlinarith
    have h3n_lt : 3 * (n : ℤ) < ((m : ℤ) + 2) ^ 2 := by
      have : 3 * n < (m + 2) * (m + 2) :=
        hlt_succ.trans_le (Nat.mul_le_mul (by omega) (by omega))
      have hcast : ((3 * n : ℕ) : ℤ) < (((m + 2) * (m + 2) : ℕ) : ℤ) := by exact_mod_cast this
      push_cast at hcast; nlinarith
    have hdiff_abs : |(m : ℤ) ^ 2 - (3 * (n : ℤ) - 4)| ≤ 4 * (m : ℤ) + 4 := by
      rw [abs_le]; constructor <;> nlinarith
    have hdiff_sq : ((m : ℤ) ^ 2 - (3 * (n : ℤ) - 4)) ^ 2 ≤ 96 * (n : ℤ) + 32 := by
      have h4m_nonneg : (0 : ℤ) ≤ 4 * (m : ℤ) + 4 := by omega
      have h1 : ((m : ℤ) ^ 2 - (3 * (n : ℤ) - 4)) ^ 2 ≤ (4 * (m : ℤ) + 4) ^ 2 := by
        have hmul := mul_self_le_mul_self (abs_nonneg _) hdiff_abs
        calc ((m : ℤ) ^ 2 - (3 * (n : ℤ) - 4)) ^ 2
            = |(m : ℤ) ^ 2 - (3 * (n : ℤ) - 4)| * |(m : ℤ) ^ 2 - (3 * (n : ℤ) - 4)| := by
                rw [← sq, sq_abs]
          _ ≤ (4 * (m : ℤ) + 4) * (4 * (m : ℤ) + 4) := hmul
          _ = (4 * (m : ℤ) + 4) ^ 2 := by ring
      have h2m : 2 * (m : ℤ) ≤ (m : ℤ) ^ 2 + 1 := by nlinarith [sq_nonneg ((m : ℤ) - 1)]
      nlinarith
    linarith

/-- Cubic error bound comparing `48 * b4 n` with `n ^ 4`. -/
theorem abs_48_mul_b4_sub_pow4_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |48 * (b4 n : ℝ) - (n : ℝ) ^ 4| ≤ C * (n : ℝ) ^ 3 := by
  refine ⟨200, by norm_num, fun n ↦ ?_⟩
  rcases eq_zero_or_pos n with rfl | hn_pos
  · have hb0 : b4 0 = 0 := by decide
    rw [hb0]; norm_num
  · have hb := mul_48_b4_bounds n
    have hlo : (((n : ℝ) ^ 2 - 3 * (n : ℝ) + 4) ^ 2 - (96 * (n : ℝ) + 32)) ≤
        48 * (b4 n : ℝ) := by exact_mod_cast hb.1
    have hhi : 48 * (b4 n : ℝ) ≤ ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 4) ^ 2 := by
      exact_mod_cast hb.2
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hn2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
    have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith

/-- Asymptotic edge density of extremal complete odd-bipartite $4$-graphs:
`b4 n / n.choose 4 → 1 / 2` as `n → ∞`. -/
theorem tendsto_b4_div_choose :
    Tendsto (fun n : ℕ ↦ (b4 n : ℝ) / (n.choose 4 : ℝ)) atTop (nhds (1 / 2)) := by
  rcases abs_48_mul_b4_sub_pow4_le with ⟨C, _, hC⟩
  have hpow : Tendsto (fun n : ℕ ↦ 48 * (b4 n : ℝ) / (n : ℝ) ^ 4) atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 1 (⌈C / ε⌉₊ + 1), fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn4_pos : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos hn_pos 4
    have hdiff : |48 * (b4 n : ℝ) / (n : ℝ) ^ 4 - 1| ≤ C / (n : ℝ) := by
      have hrew : 48 * (b4 n : ℝ) / (n : ℝ) ^ 4 - 1 =
          (48 * (b4 n : ℝ) - (n : ℝ) ^ 4) / (n : ℝ) ^ 4 := by field_simp
      rw [hrew, abs_div, abs_of_pos hn4_pos]
      calc |48 * (b4 n : ℝ) - (n : ℝ) ^ 4| / (n : ℝ) ^ 4
          ≤ (C * (n : ℝ) ^ 3) / (n : ℝ) ^ 4 :=
            div_le_div_of_nonneg_right (hC n) hn4_pos.le
        _ = C / (n : ℝ) := by field_simp
    have hCn : C / (n : ℝ) < ε := by
      have hgt : C / ε < (n : ℝ) :=
        (Nat.le_ceil (C / ε)).trans_lt (by exact_mod_cast (le_max_right 1 _).trans hn)
      exact (div_lt_iff₀ hn_pos).mpr ((div_lt_iff₀ hε).mp hgt |> fun h ↦ by linarith)
    rw [Real.dist_eq]
    exact hdiff.trans_lt hCn
  have hch := tendsto_factorial_mul_choose_div_pow 4
  have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
  rw [hfac] at hch
  have hdiv := (hpow.div hch one_ne_zero).const_mul (1 / 2 : ℝ)
  rw [div_one, mul_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hc0 : (n.choose 4 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  simp only [Pi.div_apply]
  field_simp [hn0, hc0]
  ring

/-- Step difference lower bound for `b4`: for every `δ > 0`, eventually
`(1 / 2 - δ) * (n - 1).choose 3 ≤ b4 n - b4 (n - 1)`. -/
theorem exists_b4_sub_ge_choose3 {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (1 / 2 - δ) * ((n - 1).choose 3 : ℝ) ≤ ((b4 n - b4 (n - 1) : ℕ) : ℝ) := by
  refine ⟨max 14 (⌈(48 : ℝ) / δ⌉₊ + 4), fun n hn ↦ ?_⟩
  have hn14 : 14 ≤ n := (le_max_left _ _).trans hn
  let m : ℕ := n - 1
  have hm_eq : n = m + 1 := by omega
  have hm13 : 13 ≤ m := by omega
  have hb_n := (mul_48_b4_bounds (m + 1)).1
  have hb_m := (mul_48_b4_bounds m).2
  have hch3 := six_mul_choose_three_int m
  have hdiff_int : 24 * (m.choose 3 : ℤ) - (84 * (m : ℤ) + 140) ≤
      48 * ((b4 (m + 1) : ℤ) - (b4 m : ℤ)) := by
    have hpoly : (((m + 1 : ℕ) : ℤ) ^ 2 - 3 * ((m + 1 : ℕ) : ℤ) + 4) ^ 2 -
        ((m : ℤ) ^ 2 - 3 * (m : ℤ) + 4) ^ 2 =
        4 * ((m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2)) + 12 * (m : ℤ) - 12 := by
      push_cast; ring
    have h4 : 4 * ((m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2)) = 24 * (m.choose 3 : ℤ) := by
      linarith
    have h96 : 96 * ((m + 1 : ℕ) : ℤ) + 32 = 96 * (m : ℤ) + 128 := by push_cast; ring
    linarith
  have hmono : b4 m ≤ b4 (m + 1) := b4_mono (Nat.le_succ m)
  have hdiff_real : 24 * (m.choose 3 : ℝ) - (84 * (m : ℝ) + 140) ≤
      48 * ((b4 (m + 1) - b4 m : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmono]
    exact_mod_cast hdiff_int
  have hch_real : 6 * (m.choose 3 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
    exact_mod_cast hch3
  have hm_gt : (48 : ℝ) / δ ≤ (m : ℝ) - 2 := by
    have h1 : (⌈(48 : ℝ) / δ⌉₊ : ℝ) + 3 ≤ (m : ℝ) := by
      have : ⌈(48 : ℝ) / δ⌉₊ + 3 ≤ m := by
        have := (le_max_right 14 _).trans hn
        omega
      exact_mod_cast this
    have h2 : (48 : ℝ) / δ ≤ (⌈(48 : ℝ) / δ⌉₊ : ℝ) := Nat.le_ceil _
    linarith
  have hδ_mul : 48 ≤ δ * ((m : ℝ) - 2) := by
    have := (div_le_iff₀ hδ).mp hm_gt
    linarith
  have hm_real : (13 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm13
  have hquad : 84 * (m : ℝ) + 140 ≤ 8 * (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
  have hδ_ch : 84 * (m : ℝ) + 140 ≤ 48 * δ * (m.choose 3 : ℝ) := by
    calc 84 * (m : ℝ) + 140
        ≤ 8 * (m : ℝ) * ((m : ℝ) - 1) := hquad
      _ = 48 * ((m : ℝ) * ((m : ℝ) - 1) / 6) := by ring
      _ ≤ (δ * ((m : ℝ) - 2)) * ((m : ℝ) * ((m : ℝ) - 1) / 6) :=
          mul_le_mul_of_nonneg_right hδ_mul (by nlinarith)
      _ = δ * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2)) / 6 := by ring
      _ = δ * (6 * (m.choose 3 : ℝ)) / 6 := by rw [hch_real]
      _ = δ * (m.choose 3 : ℝ) := by ring
      _ ≤ 48 * δ * (m.choose 3 : ℝ) := by
          have : 0 ≤ δ * (m.choose 3 : ℝ) := by positivity
          linarith
  rw [hm_eq, Nat.add_sub_cancel]
  linarith

/-! ### 3. Freeness of odd-bipartite $4$-graphs and Turán density lower bounds -/

private lemma cyclicArcFinset_shift_four {m : ℕ} (hm : 5 ≤ m) (s : ℕ) :
    cyclicArcFinset m 4 ⟨(s + 1) % m, Nat.mod_lt _ (by omega)⟩ =
      insert (⟨(s + 4) % m, Nat.mod_lt _ (by omega)⟩ : Fin m)
        ((cyclicArcFinset m 4 ⟨s % m, Nat.mod_lt _ (by omega)⟩).erase
          ⟨s % m, Nat.mod_lt _ (by omega)⟩) := by
  have hdisj : ∀ j ∈ ({1, 2, 3} : Finset ℕ), (s + j) % m ≠ s % m := fun j hj hEq ↦ by
    have hj_lt : 1 ≤ j ∧ j ≤ 3 := by simp only [mem_insert, mem_singleton] at hj; omega
    have h1 := Nat.div_add_mod (s + j) m
    have h2 := Nat.div_add_mod s m
    rw [hEq] at h1
    have hmul : m * ((s + j) / m - s / m) = j := by
      have hle : s / m ≤ (s + j) / m := Nat.div_le_div_right (by omega)
      rw [Nat.mul_sub_left_distrib]; omega
    rcases eq_zero_or_pos ((s + j) / m - s / m) with hz | hp
    · rw [hz, mul_zero] at hmul; omega
    · have := Nat.le_mul_of_pos_right m hp; omega
  ext x
  rw [mem_cyclicArcFinset_iff, mem_insert, mem_erase, mem_cyclicArcFinset_iff]
  constructor
  · rintro ⟨j, hj, hxj⟩
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl
    · have hx1 : x.1 = (s + 1) % m := by rw [← hxj, add_zero, Nat.mod_mod]
      exact Or.inr ⟨fun hxs ↦ hdisj 1 (by simp) (hx1.symm.trans (congrArg Fin.val hxs)),
        1, by omega, by rw [Nat.mod_add_mod, hx1]⟩
    · have hx2 : x.1 = (s + 2) % m := by
        rw [← hxj, Nat.mod_add_mod, show s + 1 + 1 = s + 2 by omega]
      exact Or.inr ⟨fun hxs ↦ hdisj 2 (by simp) (hx2.symm.trans (congrArg Fin.val hxs)),
        2, by omega, by rw [Nat.mod_add_mod, hx2]⟩
    · have hx3 : x.1 = (s + 3) % m := by
        rw [← hxj, Nat.mod_add_mod, show s + 1 + 2 = s + 3 by omega]
      exact Or.inr ⟨fun hxs ↦ hdisj 3 (by simp) (hx3.symm.trans (congrArg Fin.val hxs)),
        3, by omega, by rw [Nat.mod_add_mod, hx3]⟩
    · exact Or.inl <| Fin.ext (by rw [← hxj, Nat.mod_add_mod, show s + 1 + 3 = s + 4 by omega])
  · rintro (rfl | ⟨hne, j, hj, hxj⟩)
    · exact ⟨3, by omega, by rw [Nat.mod_add_mod, show s + 1 + 3 = s + 4 by omega]⟩
    · have hj0 : j ≠ 0 := fun h0 ↦ hne <| Fin.ext (by subst h0; rw [← hxj, add_zero, Nat.mod_mod])
      have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hj_cases with rfl | rfl | rfl
      · exact ⟨0, by omega, by rw [add_zero, Nat.mod_mod, ← hxj, Nat.mod_add_mod]⟩
      · exact ⟨1, by omega,
          by rw [Nat.mod_add_mod, ← hxj, Nat.mod_add_mod, show s + 1 + 1 = s + 2 by omega]⟩
      · exact ⟨2, by omega,
          by rw [Nat.mod_add_mod, ← hxj, Nat.mod_add_mod, show s + 1 + 2 = s + 3 by omega]⟩

private lemma arc_sum_step_eq {m : ℕ} (hm : 5 ≤ m) (c : Fin m → ZMod 2) (s : ℕ)
    (hs0 : ∑ x ∈ cyclicArcFinset m 4 ⟨s % m, Nat.mod_lt _ (by omega)⟩, c x = 1)
    (hs1 : ∑ x ∈ cyclicArcFinset m 4 ⟨(s + 1) % m, Nat.mod_lt _ (by omega)⟩, c x = 1) :
    c ⟨s % m, Nat.mod_lt _ (by omega)⟩ = c ⟨(s + 4) % m, Nat.mod_lt _ (by omega)⟩ := by
  let u0 : Fin m := ⟨s % m, Nat.mod_lt _ (by omega)⟩
  let u4 : Fin m := ⟨(s + 4) % m, Nat.mod_lt _ (by omega)⟩
  have h4_not : u4 ∉ (cyclicArcFinset m 4 u0).erase u0 := by
    rw [mem_erase, mem_cyclicArcFinset_iff]
    rintro ⟨hne, j, hj, hxj⟩
    have hj_pos : 1 ≤ j ∧ j ≤ 3 := ⟨by
      by_contra hj0
      have : j = 0 := by omega
      exact hne <| Fin.ext (by subst this; rw [← hxj, add_zero, Nat.mod_mod]), by omega⟩
    have hmod_eq : (s + 4) % m = (s + j) % m := by
      change (s % m + j) % m = (s + 4) % m at hxj
      rw [← hxj, Nat.mod_add_mod]
    have h1 := Nat.div_add_mod (s + 4) m
    have h2 := Nat.div_add_mod (s + j) m
    rw [hmod_eq] at h1
    have hmul : m * ((s + 4) / m - (s + j) / m) = 4 - j := by
      have hle : (s + j) / m ≤ (s + 4) / m := Nat.div_le_div_right (by omega)
      rw [Nat.mul_sub_left_distrib]; omega
    rcases eq_zero_or_pos ((s + 4) / m - (s + j) / m) with hz | hp
    · rw [hz, mul_zero] at hmul; omega
    · have := Nat.le_mul_of_pos_right m hp; omega
  have hs_mem : u0 ∈ cyclicArcFinset m 4 u0 := mem_cyclicArcFinset_self (by omega) _
  rw [cyclicArcFinset_shift_four hm s] at hs1
  change ∑ x ∈ insert u4 ((cyclicArcFinset m 4 u0).erase u0), c x = 1 at hs1
  rw [sum_insert h4_not] at hs1
  have hsplit := add_sum_erase (cyclicArcFinset m 4 u0) c hs_mem
  change _ + _ = ∑ x ∈ cyclicArcFinset m 4 u0, c x at hsplit
  rw [hs0] at hsplit
  have hsub : c u4 - c u0 = 0 := by
    calc c u4 - c u0
        = (c u4 + ∑ x ∈ (cyclicArcFinset m 4 u0).erase u0, c x) -
          (c u0 + ∑ x ∈ (cyclicArcFinset m 4 u0).erase u0, c x) := by ring
      _ = 1 - 1 := by rw [hs1, hsplit]
      _ = 0 := sub_self 1
  exact (sub_eq_zero.mp hsub).symm

private lemma cyclicArcFinset_four_zero {m : ℕ} (hm : 5 ≤ m) :
    cyclicArcFinset m 4 ⟨0, by omega⟩ =
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := by
  ext x
  rw [mem_cyclicArcFinset_iff]
  simp only [mem_insert, mem_singleton, Fin.ext_iff, zero_add]
  refine ⟨fun ⟨j, hj, hxj⟩ ↦ by rw [Nat.mod_eq_of_lt (by omega)] at hxj; omega, ?_⟩
  rintro (hx | hx | hx | hx)
  · exact ⟨0, by omega, by rw [hx, Nat.mod_eq_of_lt (by omega)]⟩
  · exact ⟨1, by omega, by rw [hx, Nat.mod_eq_of_lt (by omega)]⟩
  · exact ⟨2, by omega, by rw [hx, Nat.mod_eq_of_lt (by omega)]⟩
  · exact ⟨3, by omega, by rw [hx, Nat.mod_eq_of_lt (by omega)]⟩

private lemma arc_zero_sum_pair_ne_one {m : ℕ} (hm : 5 ≤ m) (c : Fin m → ZMod 2)
    (hc2 : c ⟨2, by omega⟩ = c ⟨0, by omega⟩) (hc3 : c ⟨3, by omega⟩ = c ⟨1, by omega⟩) :
    ∑ x ∈ cyclicArcFinset m 4 ⟨0, by omega⟩, c x ≠ 1 := by
  rw [cyclicArcFinset_four_zero hm, sum_insert (by simp [Fin.ext_iff]),
    sum_insert (by simp [Fin.ext_iff]), sum_insert (by simp [Fin.ext_iff]),
    sum_singleton, hc2, hc3]
  have h2z : ∀ z : ZMod 2, z + z = 0 := by decide
  have hz : c ⟨0, by omega⟩ + (c ⟨1, by omega⟩ + (c ⟨0, by omega⟩ + c ⟨1, by omega⟩)) = 0 := by
    calc c ⟨0, by omega⟩ + (c ⟨1, by omega⟩ + (c ⟨0, by omega⟩ + c ⟨1, by omega⟩))
        = (c ⟨0, by omega⟩ + c ⟨0, by omega⟩) + (c ⟨1, by omega⟩ + c ⟨1, by omega⟩) := by ring
      _ = 0 + 0 := by rw [h2z, h2z]
      _ = 0 := add_zero 0
  rw [hz]
  exact zero_ne_one

/-- Every odd-bipartite $4$-graph $\mathbb{B}_4^{\mathrm{odd}}(X, Y)$ is $C_{4k+2}^{4-}$-free for
every $k \ge 1$. -/
theorem not_embeds_tightCycleMinus_oddBipartite {k : ℕ} (hk : 1 ≤ k)
    {V : Type*} [DecidableEq V] (X Y : Finset V) :
    ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds (oddBipartite 2 X Y) := by
  let m : ℕ := 4 * k + 2
  have hm5 : 5 ≤ m := by dsimp only [m]; omega
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  let c : Fin m → ZMod 2 := fun i ↦ if f i ∈ X then 1 else 0
  have harc : ∀ i : ℕ, (hi : i < m - 1) →
      ∑ x ∈ cyclicArcFinset m 4 ⟨i, by omega⟩, c x = 1 := by
    intro i hi
    have hne_arc : cyclicArcFinset m 4 ⟨i, by omega⟩ ≠ cyclicArcFinset m 4 ⟨m - 1, by omega⟩ :=
      fun hEq ↦ by
        have hval := congrArg Fin.val (cyclicArcFinset_injective (by omega) (by omega) hEq)
        dsimp only at hval
        omega
    have hmem : cyclicArcFinset m 4 ⟨i, by omega⟩ ∈ (tightCycleMinus 4 m (by omega)).edges :=
      mem_tightCycleMinus_edges_iff.mpr
        ⟨by omega, hne_arc, (mem_tightCycle_edges_iff (by omega)).mpr ⟨⟨i, by omega⟩, rfl⟩⟩
    rcases mem_oddBipartite_edges_iff.mp (isHom_iff.mp hfhom _ hmem) with ⟨_, _, hodd⟩
    have hsum_img : ∑ v ∈ (cyclicArcFinset m 4 ⟨i, by omega⟩).image f,
        (if v ∈ X then (1 : ZMod 2) else 0) =
        (#((cyclicArcFinset m 4 ⟨i, by omega⟩).image f ∩ X) : ZMod 2) := by
      rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_one]
    rw [sum_image (fun _ _ _ _ h ↦ hfinj h)] at hsum_img
    exact hsum_img.trans ((odd_iff_natCast_zmod_two_eq_one _).mp hodd)
  have hstep : ∀ s : ℕ, (hs : s ≤ m - 3) →
      c ⟨s, by omega⟩ = c ⟨(s + 4) % m, Nat.mod_lt _ (by omega)⟩ := fun s hs ↦ by
    have hs_mod : (⟨s % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨s, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hs1_mod : (⟨(s + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨s + 1, by omega⟩ :=
      Fin.ext (Nat.mod_eq_of_lt (by omega))
    have h := arc_sum_step_eq hm5 c s (by rw [hs_mod]; exact harc s (by omega))
      (by rw [hs1_mod]; exact harc (s + 1) (by omega))
    rwa [hs_mod] at h
  have hmul4 : ∀ (j r : ℕ), j ≤ k → r < 4 → (hlt : r + 4 * j < m) →
      c ⟨r + 4 * j, hlt⟩ = c ⟨r, by omega⟩ := by
    intro j; induction j with
    | zero => intro r _ _ _; simp
    | succ j' ih =>
      intro r hj' hr4 hlt
      have h1 := hstep (r + 4 * j') (by dsimp only [m] at hlt ⊢; omega)
      have hmod : (⟨(r + 4 * j' + 4) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) =
          ⟨r + 4 * (j' + 1), hlt⟩ := by
        ext; dsimp only
        rw [show r + 4 * j' + 4 = r + 4 * (j' + 1) by ring, Nat.mod_eq_of_lt hlt]
      rw [← hmod, ← h1]
      exact ih r (by omega) hr4 (by omega)
  have hc2 : c ⟨2, by omega⟩ = c ⟨0, by omega⟩ := by
    have h := hstep (4 * k - 2) (by dsimp only [m]; omega)
    have hmod : (⟨(4 * k - 2 + 4) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
      ext; dsimp only
      rw [show 4 * k - 2 + 4 = m by dsimp only [m]; omega, Nat.mod_self]
    rw [hmod] at h
    have hprev : c ⟨4 * k - 2, by omega⟩ = c ⟨2, by omega⟩ := by
      have hk1 := hmul4 (k - 1) 2 (by omega) (by omega) (by dsimp only [m]; omega)
      have heq : (⟨2 + 4 * (k - 1), by dsimp only [m]; omega⟩ : Fin m) = ⟨4 * k - 2, by omega⟩ := by
        ext; dsimp only; omega
      rwa [heq] at hk1
    exact hprev.symm.trans h
  have hc3 : c ⟨3, by omega⟩ = c ⟨1, by omega⟩ := by
    have h := hstep (4 * k - 1) (by dsimp only [m]; omega)
    have hmod : (⟨(4 * k - 1 + 4) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨1, by omega⟩ := by
      ext; dsimp only
      rw [show 4 * k - 1 + 4 = 1 + m * 1 by dsimp only [m]; omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by dsimp only [m]; omega)]
    rw [hmod] at h
    have hprev : c ⟨4 * k - 1, by omega⟩ = c ⟨3, by omega⟩ := by
      have hk1 := hmul4 (k - 1) 3 (by omega) (by omega) (by dsimp only [m]; omega)
      have heq : (⟨3 + 4 * (k - 1), by dsimp only [m]; omega⟩ : Fin m) = ⟨4 * k - 1, by omega⟩ := by
        ext; dsimp only; omega
      rwa [heq] at hk1
    exact hprev.symm.trans h
  exact arc_zero_sum_pair_ne_one hm5 c hc2 hc3 (harc 0 (by dsimp only [m]; omega))

/-- Every complete odd-bipartite $4$-graph is $C_{4k+2}^{4-}$-free for every $k \ge 1$. -/
theorem not_embeds_tightCycleMinus_of_isCompleteOddBipartite {k : ℕ} (hk : 1 ≤ k)
    {V : Type*} [Fintype V] [DecidableEq V] {G : UniformHypergraph 4 V}
    (hG : IsCompleteOddBipartite G) :
    ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds G := by
  rcases hG with ⟨X, Y, _, _, rfl⟩
  exact not_embeds_tightCycleMinus_oddBipartite hk X Y

/-- Lower bound `b4 n ≤ ex(n, C_{4k+2}^{4-})` for all `k ≥ 1` and `n : ℕ`. -/
theorem b4_le_singleTuranNumber_tightCycleMinus {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    b4 n ≤ singleTuranNumber (tightCycleMinus 4 (4 * k + 2) (by omega)) n := by
  rcases exists_isCompleteOddBipartite_card_edges_eq_b4 (Fin n) with ⟨G, hG, hcard⟩
  rw [Fintype.card_fin] at hcard
  rw [← hcard]
  exact card_edges_le_singleTuranNumber (not_embeds_tightCycleMinus_of_isCompleteOddBipartite hk hG)

/-- Every odd-bipartite $4$-graph $\mathbb{B}_4^{\mathrm{odd}}(X, Y)$ is $C_\ell^4$-free whenever
`4 ≤ ℓ` and `¬ 4 ∣ ℓ`. -/
theorem not_embeds_tightCycle_oddBipartite_of_not_dvd {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hndvd : ¬ 4 ∣ ℓ)
    {V : Type*} [DecidableEq V] (X Y : Finset V) :
    ¬ (tightCycle 4 ℓ hℓ).Embeds (oddBipartite 2 X Y) := by
  have hℓ5 : 5 ≤ ℓ := by omega
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  let c : Fin ℓ → ZMod 2 := fun i ↦ if f i ∈ X then 1 else 0
  have harc : ∀ i : Fin ℓ, ∑ x ∈ cyclicArcFinset ℓ 4 i, c x = 1 := fun i ↦ by
    have hmem : cyclicArcFinset ℓ 4 i ∈ (tightCycle 4 ℓ hℓ).edges :=
      (mem_tightCycle_edges_iff hℓ).mpr ⟨i, rfl⟩
    rcases mem_oddBipartite_edges_iff.mp (isHom_iff.mp hfhom _ hmem) with ⟨_, _, hodd⟩
    have hsum_img : ∑ v ∈ (cyclicArcFinset ℓ 4 i).image f,
        (if v ∈ X then (1 : ZMod 2) else 0) =
        (#((cyclicArcFinset ℓ 4 i).image f ∩ X) : ZMod 2) := by
      rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_one]
    rw [sum_image (fun _ _ _ _ h ↦ hfinj h)] at hsum_img
    exact hsum_img.trans ((odd_iff_natCast_zmod_two_eq_one _).mp hodd)
  have hper : ∀ (q s : ℕ),
      c ⟨(s + 4 * q) % ℓ, Nat.mod_lt _ (by omega)⟩ = c ⟨s % ℓ, Nat.mod_lt _ (by omega)⟩ := by
    intro q; induction q with
    | zero => intro s; simp
    | succ q' ih =>
      intro s
      have h1 : s + 4 * (q' + 1) = (s + 4 * q') + 4 := by ring
      rw [h1, ← arc_sum_step_eq hℓ5 c (s + 4 * q') (harc _) (harc _), ih s]
  have hrem : ℓ % 4 = 1 ∨ ℓ % 4 = 2 ∨ ℓ % 4 = 3 := by omega
  rcases hrem with hr1 | hr2 | hr3
  · let q : ℕ := ℓ / 4
    have hconst : ∀ i : Fin ℓ, c i = c ⟨0, by omega⟩ := by
      intro ⟨i, hi⟩; induction i with
      | zero => rfl
      | succ i' ih =>
        have h := hper q (i' + 1)
        have hm1 : (i' + 1 + 4 * q) % ℓ = i' := by
          rw [show i' + 1 + 4 * q = i' + ℓ * 1 by omega, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (by omega)]
        have hm2 : (i' + 1) % ℓ = i' + 1 := Nat.mod_eq_of_lt hi
        have heq : c ⟨i', by omega⟩ = c ⟨i' + 1, hi⟩ := by
          convert h using 2 <;> ext <;> [exact hm1.symm; exact hm2.symm]
        exact heq.symm.trans (ih (by omega))
    exact arc_zero_sum_pair_ne_one hℓ5 c (hconst _)
      ((hconst _).trans (hconst _).symm) (harc ⟨0, by omega⟩)
  · let q : ℕ := ℓ / 4
    have hc2 : c ⟨2, by omega⟩ = c ⟨0, by omega⟩ := by
      have h := hper q 2
      have hm1 : (2 + 4 * q) % ℓ = 0 := by rw [show 2 + 4 * q = ℓ by omega, Nat.mod_self]
      have hm2 : 2 % ℓ = 2 := Nat.mod_eq_of_lt (by omega)
      exact (by convert h using 2 <;> ext <;> [exact hm1.symm; exact hm2.symm] :
        c ⟨0, by omega⟩ = c ⟨2, by omega⟩).symm
    have hc3 : c ⟨3, by omega⟩ = c ⟨1, by omega⟩ := by
      have h := hper q 3
      have hm1 : (3 + 4 * q) % ℓ = 1 := by
        rw [show 3 + 4 * q = 1 + ℓ * 1 by omega, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega)]
      have hm2 : 3 % ℓ = 3 := Nat.mod_eq_of_lt (by omega)
      exact (by convert h using 2 <;> ext <;> [exact hm1.symm; exact hm2.symm] :
        c ⟨1, by omega⟩ = c ⟨3, by omega⟩).symm
    exact arc_zero_sum_pair_ne_one hℓ5 c hc2 hc3 (harc ⟨0, by omega⟩)
  · let q : ℕ := ℓ / 4
    have hconst : ∀ i : Fin ℓ, c i = c ⟨0, by omega⟩ := by
      intro ⟨i, hi⟩; induction i with
      | zero => rfl
      | succ i' ih =>
        have h := hper (q + 1) i'
        have hm1 : (i' + 4 * (q + 1)) % ℓ = i' + 1 := by
          rw [show i' + 4 * (q + 1) = (i' + 1) + ℓ * 1 by omega, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hi]
        have hm2 : i' % ℓ = i' := Nat.mod_eq_of_lt (by omega)
        have heq : c ⟨i' + 1, hi⟩ = c ⟨i', by omega⟩ := by
          convert h using 2 <;> ext <;> [exact hm1.symm; exact hm2.symm]
        exact heq.trans (ih (by omega))
    exact arc_zero_sum_pair_ne_one hℓ5 c (hconst _)
      ((hconst _).trans (hconst _).symm) (harc ⟨0, by omega⟩)

/-- Lower bound `b4 n ≤ ex(n, C_ℓ^4)` whenever `4 ≤ ℓ` and `¬ 4 ∣ ℓ`. -/
theorem b4_le_singleTuranNumber_tightCycle_of_not_dvd {ℓ : ℕ} (hℓ : 4 ≤ ℓ) (hndvd : ¬ 4 ∣ ℓ)
    (n : ℕ) :
    b4 n ≤ singleTuranNumber (tightCycle 4 ℓ hℓ) n := by
  rcases exists_isCompleteOddBipartite_card_edges_eq_b4 (Fin n) with ⟨G, ⟨X, Y, _, _, rfl⟩, hcard⟩
  rw [Fintype.card_fin] at hcard
  rw [← hcard]
  exact card_edges_le_singleTuranNumber (not_embeds_tightCycle_oddBipartite_of_not_dvd hℓ hndvd X Y)

/-- For every `4 ≤ ℓ` with `¬ 4 ∣ ℓ`, the $4$-uniform tight cycle $C_\ell^4$ has Turán density
at least `1 / 2`. -/
theorem one_half_le_singleTuranDensity_tightCycle_of_not_dvd {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    (hndvd : ¬ 4 ∣ ℓ) :
    (1 / 2 : ℝ) ≤ singleTuranDensity (tightCycle 4 ℓ hℓ) :=
  le_of_tendsto_of_tendsto tendsto_b4_div_choose
    (tendsto_singleTuranNumber_div_choose (tightCycle 4 ℓ hℓ)) <|
    Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (b4_le_singleTuranNumber_tightCycle_of_not_dvd hℓ hndvd n))
      (Nat.cast_nonneg _)

/-- For every `k ≥ 1`, the $4$-uniform tight even cycle minus one edge $C_{4k+2}^{4-}$ has Turán
density at least `1 / 2`. -/
theorem one_half_le_singleTuranDensity_tightCycleMinus {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2 : ℝ) ≤ singleTuranDensity (tightCycleMinus 4 (4 * k + 2) (by omega)) :=
  le_of_tendsto_of_tendsto tendsto_b4_div_choose
    (tendsto_singleTuranNumber_div_choose (tightCycleMinus 4 (4 * k + 2) (by omega))) <|
    Eventually.of_forall fun n ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (b4_le_singleTuranNumber_tightCycleMinus hk n))
      (Nat.cast_nonneg _)

end Papers.arxiv_2606_22828
