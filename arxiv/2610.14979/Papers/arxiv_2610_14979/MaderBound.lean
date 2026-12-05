module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junran Yu, Gregory Gutin, Hong-Jian Lai,
   Xiaoyan Zhang, "Sharp bounds and extremal structure of minimally strongly $k$-connected
   digraphs", arXiv:2610.14979, https://arxiv.org/abs/2610.14979v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Fragment
import Papers.arxiv_2610_14979.ExtremalStructure
import Papers.arxiv_2610_14979.Preliminaries
import Papers.arxiv_2610_14979.SizeBound

/-!
# Mader's 1985 Arc-Count Bound and Extremal Characterization

This module formalizes Mader's 1985 theorem recalled in Section 1 of Yu, Gutin, Lai, and Zhang
(`arXiv:2610.14979v1`):

1. For every `k ≥ 2` and every finite loopless minimally `k`-vertex-strong digraph `D` of order
   `n`, `|A(D)| ≤ 2kn - k(k + 1)`, with equality if and only if `D` is isomorphic to the
   bidirected complete digraph `(⊤ : SimpleGraph (Fin (k + 1))).toDigraph`.
2. When `n ≥ 4k + max(5 - k, 0)`, `|A(D)| ≤ 2k(n - k)` with equality if and only if `D` is
   isomorphic to `Digraph.completeBipartiteGraph (Fin k) (Fin (n - k))`.
3. Every `(⊤ : SimpleGraph (Fin (k + 1))).toDigraph` is minimally `k`-vertex-strong, witnessing the
   sharpness of the general bound.

## Main declarations

- `isMinimallyStrong_completeGraph_toDigraph`
- `arcCount_lt_maderBound_of_add_two_le`
- `arcCount_le_maderBound`
- `arcCount_eq_maderBound_iff_iso_completeGraph`
- `theorem_mader`

## Source correspondence

- `mader_revise.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_14979

open Finset Function Relation

section CompleteDigraphWitness

private lemma outNeighborSet_completeGraph_toDigraph (m : ℕ) (v : Fin m) :
    ((⊤ : SimpleGraph (Fin m)).toDigraph).outNeighborSet v = {v}ᶜ := by
  ext w
  simp [Digraph.mem_outNeighborSet_iff, SimpleGraph.toDigraph_adj, ne_comm]

private lemma outDegree_completeGraph_toDigraph (m : ℕ) (v : Fin m) :
    ((⊤ : SimpleGraph (Fin m)).toDigraph).outDegree v = m - 1 := by
  rw [Digraph.outDegree_def, outNeighborSet_completeGraph_toDigraph]
  have h1 := Set.ncard_union_eq (disjoint_compl_right : Disjoint ({v} : Set (Fin m)) {v}ᶜ)
    (Set.toFinite _) (Set.toFinite _)
  rw [Set.union_compl_self, Set.ncard_univ, Nat.card_fin, Set.ncard_singleton] at h1
  omega

private lemma arcCount_completeGraph_toDigraph (m : ℕ) :
    ((⊤ : SimpleGraph (Fin m)).toDigraph).arcCount = m * (m - 1) := by
  rw [← Digraph.sum_outDegree_eq_arcCount]
  simp [outDegree_completeGraph_toDigraph]

/-- The complete bidirected digraph on `Fin (k + 1)` is minimally `k`-vertex-strong for every
`k : ℕ`. -/
theorem isMinimallyStrong_completeGraph_toDigraph (k : ℕ) :
    ((⊤ : SimpleGraph (Fin (k + 1))).toDigraph).IsMinimallyStrong k := by
  let D := (⊤ : SimpleGraph (Fin (k + 1))).toDigraph
  have hloop : D.IsLoopless := SimpleGraph.isLoopless_toDigraph _
  refine ⟨?_, fun u v huv ↦ ?_⟩
  · rw [Digraph.isVertexStrong_iff_card_and_induce_compl]
    refine ⟨by simp, fun S _ ↦ ?_⟩
    intro ⟨x, hx⟩ ⟨y, hy⟩
    by_cases hxy : x = y
    · subst hxy; exact .refl
    · exact .single (Digraph.induce_adj.mpr (by simp [hxy]))
  · exact (hloop.isCriticalArc_of_outDegree_eq huv
      (by simpa using outDegree_completeGraph_toDigraph (k + 1) u)).2

end CompleteDigraphWitness

section MaderBoundProofs

private lemma outDegree_le_card_pred {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (v : V) : D.outDegree v ≤ Fintype.card V - 1 := by
  rw [Digraph.outDegree_def, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  have hsub : D.outNeighborSet v ⊆ Set.univ \ {v} := fun w hw ↦
    ⟨Set.mem_univ w, fun hwv ↦ hloop v (hwv ▸ hw)⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hsd := Set.ncard_sdiff_singleton_add_one (Set.mem_univ v) (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hsd ⊢
  omega

private lemma arcCount_le_outDegree_split_local {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {k : ℕ} (hstrong : TauCeti.IsVertexStrong D.AdjHom k) :
    D.arcCount ≤ k * (Fintype.card V - outHeavyCount D k) +
      outHeavyCount D k * (Fintype.card V - 1) := by
  classical
  have hsum : D.arcCount = ∑ v : V, D.outDegree v := (D.sum_outDegree_eq_arcCount).symm
  have hpart : ∑ v : V, D.outDegree v =
      ∑ v ∈ (outMinSet D k).toFinset, D.outDegree v +
      ∑ v ∈ (outHeavySet D k).toFinset, D.outDegree v := by
    rw [← Finset.sum_union]
    · congr 1; ext v
      have hv : v ∈ outMinSet D k ∪ outHeavySet D k :=
        outMinSet_union_outHeavySet_of_isVertexStrong hloop hstrong ▸ Set.mem_univ v
      simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, true_iff]
      exact hv
    · rw [Finset.disjoint_left]; intro v hv1 hv2
      exact Set.disjoint_left.mp (disjoint_outMinSet_outHeavySet D k)
        (Set.mem_toFinset.mp hv1) (Set.mem_toFinset.mp hv2)
  have h1 : ∑ v ∈ (outMinSet D k).toFinset, D.outDegree v =
      k * (Fintype.card V - outHeavyCount D k) := by
    have hnX := ncard_outMinSet_add_outHeavyCount hloop hstrong
    calc ∑ v ∈ (outMinSet D k).toFinset, D.outDegree v
        = ∑ _v ∈ (outMinSet D k).toFinset, k :=
          Finset.sum_congr rfl fun v hv ↦ (Set.mem_toFinset.mp hv).out
      _ = k * #(outMinSet D k).toFinset := by simp [mul_comm]
      _ = k * (outMinSet D k).ncard := by rw [Set.ncard_eq_toFinset_card']
      _ = k * (Fintype.card V - outHeavyCount D k) := by congr 1; omega
  have h2 : ∑ v ∈ (outHeavySet D k).toFinset, D.outDegree v ≤
      outHeavyCount D k * (Fintype.card V - 1) := by
    calc ∑ v ∈ (outHeavySet D k).toFinset, D.outDegree v
        ≤ ∑ _v ∈ (outHeavySet D k).toFinset, (Fintype.card V - 1) :=
          Finset.sum_le_sum fun v _ ↦ outDegree_le_card_pred hloop v
      _ = #(outHeavySet D k).toFinset * (Fintype.card V - 1) := by simp
      _ = outHeavyCount D k * (Fintype.card V - 1) := by
          rw [outHeavyCount_def, Set.ncard_eq_toFinset_card']
  omega

private lemma arcCount_lt_maderBound_of_outHeavyCount_lt {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {k : ℕ} (hstrong : TauCeti.IsVertexStrong D.AdjHom k)
    (hn : k + 2 ≤ Fintype.card V) (hr : outHeavyCount D k < k) :
    D.arcCount < 2 * k * Fintype.card V - k * (k + 1) := by
  have hdeg := arcCount_le_outDegree_split_local hloop hstrong
  have hrn : outHeavyCount D k ≤ Fintype.card V := outHeavyCount_le_card D k
  have hdeg_z : (D.arcCount : ℤ) ≤
      (k : ℤ) * ((Fintype.card V : ℤ) - (outHeavyCount D k : ℤ)) +
        (outHeavyCount D k : ℤ) * ((Fintype.card V : ℤ) - 1) := by
    have h1 : ((Fintype.card V - outHeavyCount D k : ℕ) : ℤ) =
        (Fintype.card V : ℤ) - (outHeavyCount D k : ℤ) := Int.ofNat_sub hrn
    have h2 : ((Fintype.card V - 1 : ℕ) : ℤ) = (Fintype.card V : ℤ) - 1 :=
      Int.ofNat_sub (by omega)
    have hdeg' : (D.arcCount : ℤ) ≤
        (k : ℤ) * ((Fintype.card V - outHeavyCount D k : ℕ) : ℤ) +
          (outHeavyCount D k : ℤ) * ((Fintype.card V - 1 : ℕ) : ℤ) := by
      exact_mod_cast hdeg
    rw [h1, h2] at hdeg'
    exact hdeg'
  have hid1 : (k : ℤ) * ((Fintype.card V : ℤ) - (outHeavyCount D k : ℤ)) +
      (outHeavyCount D k : ℤ) * ((Fintype.card V : ℤ) - 1) =
      (k : ℤ) * (Fintype.card V : ℤ) +
        (outHeavyCount D k : ℤ) * ((Fintype.card V : ℤ) - (k : ℤ) - 1) := by ring
  have hmul : (outHeavyCount D k : ℤ) * ((Fintype.card V : ℤ) - (k : ℤ) - 1) ≤
      ((k : ℤ) - 1) * ((Fintype.card V : ℤ) - (k : ℤ) - 1) :=
    mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hid2 : (k : ℤ) * (Fintype.card V : ℤ) +
      ((k : ℤ) - 1) * ((Fintype.card V : ℤ) - (k : ℤ) - 1) =
      2 * (k : ℤ) * (Fintype.card V : ℤ) - (k : ℤ) * ((k : ℤ) + 1) -
        ((Fintype.card V : ℤ) - (k : ℤ) - 1) := by ring
  have hlt_z : (D.arcCount : ℤ) <
      2 * (k : ℤ) * (Fintype.card V : ℤ) - (k : ℤ) * ((k : ℤ) + 1) := by omega
  have hmul_sub : k * (k + 1) ≤ 2 * k * Fintype.card V := by
    have h2 : k + 1 ≤ 2 * Fintype.card V := by omega
    calc k * (k + 1) ≤ k * (2 * Fintype.card V) := Nat.mul_le_mul_left k h2
      _ = 2 * k * Fintype.card V := by ring
  have hsub_z : ((2 * k * Fintype.card V - k * (k + 1) : ℕ) : ℤ) =
      2 * (k : ℤ) * (Fintype.card V : ℤ) - (k : ℤ) * ((k : ℤ) + 1) := by
    rw [Int.ofNat_sub hmul_sub]; push_cast; ring
  omega

/-- Strict Mader 1985 arc-count bound for orders `n ≥ k + 2`: every finite loopless minimally
`k`-vertex-strong digraph (`k ≥ 2`) of order `n ≥ k + 2` satisfies
`|A(D)| < 2kn - k(k + 1)`. -/
theorem arcCount_lt_maderBound_of_add_two_le {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {k : ℕ} (hk : 2 ≤ k) (hmin : D.IsMinimallyStrong k)
    (hn : k + 2 ≤ Fintype.card V) :
    D.arcCount < 2 * k * Fintype.card V - k * (k + 1) := by
  by_cases hr : outHeavyCount D k < k
  · exact arcCount_lt_maderBound_of_outHeavyCount_lt hloop hmin.1 hn hr
  · by_cases hs : inHeavyCount D k < k
    · have hrev := arcCount_lt_maderBound_of_outHeavyCount_lt
        (Digraph.isLoopless_reverse_iff.mpr hloop) (Digraph.isVertexStrong_reverse.mpr hmin.1)
        hn (by simpa using hs)
      simpa using hrev
    · have hm := master_arcCount_eq_int hloop hmin.1
      have hmul_sub : k * (k + 1) ≤ 2 * k * Fintype.card V := by
        have h2 : k + 1 ≤ 2 * Fintype.card V := by omega
        calc k * (k + 1) ≤ k * (2 * Fintype.card V) := Nat.mul_le_mul_left k h2
          _ = 2 * k * Fintype.card V := by ring
      have hsub_z : ((2 * k * Fintype.card V - k * (k + 1) : ℕ) : ℤ) =
          2 * (k : ℤ) * (Fintype.card V : ℤ) - (k : ℤ) * ((k : ℤ) + 1) := by
        rw [Int.ofNat_sub hmul_sub]; push_cast; ring
      have hstrict : (k : ℤ) * ((k : ℤ) + 1) + (heavyArcCount D k : ℤ) <
          (k : ℤ) * ((outHeavyCount D k : ℤ) + (inHeavyCount D k : ℤ)) +
            (lightArcCount D k : ℤ) := by
        rcases Nat.eq_zero_or_pos (heavyArcCount D k) with hh0 | hhpos
        · have hmul1 : (k : ℤ) * (2 * (k : ℤ)) ≤
              (k : ℤ) * ((outHeavyCount D k : ℤ) + (inHeavyCount D k : ℤ)) :=
            mul_le_mul_of_nonneg_left (by omega) (by omega)
          have hmul2 : 2 * (k : ℤ) ≤ (k : ℤ) * (k : ℤ) := by nlinarith
          have hid : (k : ℤ) * (2 * (k : ℤ)) - (k : ℤ) * ((k : ℤ) + 1) =
              (k : ℤ) * (k : ℤ) - (k : ℤ) := by ring
          omega
        · rcases Nat.lt_or_eq_of_le hk with hk3 | rfl
          · have hfor : heavyArcCount D k + 1 ≤ outHeavyCount D k + inHeavyCount D k :=
              heavyArcCount_add_one_le_of_pos hloop (by omega) hmin hhpos
            have hmul1 : ((k : ℤ) - 1) * (2 * (k : ℤ)) ≤
                ((k : ℤ) - 1) * ((outHeavyCount D k : ℤ) + (inHeavyCount D k : ℤ)) :=
              mul_le_mul_of_nonneg_left (by omega) (by omega)
            have hquad : 0 ≤ ((k : ℤ) - 3) * (k : ℤ) := mul_nonneg (by omega) (by omega)
            have hid : ((k : ℤ) - 1) * ((outHeavyCount D k : ℤ) + (inHeavyCount D k : ℤ)) =
                (k : ℤ) * ((outHeavyCount D k : ℤ) + (inHeavyCount D k : ℤ)) -
                  ((outHeavyCount D k : ℤ) + (inHeavyCount D k : ℤ)) := by ring
            have hid2 : ((k : ℤ) - 1) * (2 * (k : ℤ)) - (k : ℤ) * ((k : ℤ) + 1) =
                ((k : ℤ) - 3) * (k : ℤ) := by ring
            omega
          · have hfor : heavyArcCount D 2 + 1 ≤ outHeavyCount D 2 + inHeavyCount D 2 :=
              heavyArcCount_add_one_le_of_pos hloop (by omega) hmin hhpos
            by_cases hr2 : outHeavyCount D 2 = 2
            · have hnd := heavyArcCount_le_negDefect_of_k2 hloop hmin
              have hneg := negDefect_eq_int hloop hmin.1
              have hbp := biHeavyCount_le_outHeavyCount D 2
              rw [hr2] at hneg hbp
              omega
            · by_cases hs2 : inHeavyCount D 2 = 2
              · have hpd := heavyArcCount_le_posDefect_of_k2 hloop hmin
                have hpos := posDefect_eq_int hloop hmin.1
                have hbp := biHeavyCount_le_inHeavyCount D 2
                rw [hs2] at hpos hbp
                omega
              · omega
      omega

private lemma outDegree_eq_of_card_eq_succ {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {k : ℕ} (hstrong : TauCeti.IsVertexStrong D.AdjHom k)
    (hcard : Fintype.card V = k + 1) (v : V) :
    D.outDegree v = k := by
  have hge := hloop.le_outDegree_of_isVertexStrong hstrong v
  have hle := outDegree_le_card_pred hloop v
  omega

private lemma arcCount_eq_of_card_eq_succ {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {k : ℕ} (hstrong : TauCeti.IsVertexStrong D.AdjHom k)
    (hcard : Fintype.card V = k + 1) :
    D.arcCount = 2 * k * Fintype.card V - k * (k + 1) := by
  have hsum : D.arcCount = ∑ v : V, D.outDegree v := (D.sum_outDegree_eq_arcCount).symm
  have hcongr : ∑ v : V, D.outDegree v = ∑ _v : V, k :=
    Finset.sum_congr rfl fun v _ ↦ outDegree_eq_of_card_eq_succ hloop hstrong hcard v
  rw [hsum, hcongr, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard]
  have hid : (k + 1) * k = 2 * k * (k + 1) - k * (k + 1) := by
    have h2 : 2 * k * (k + 1) = k * (k + 1) + (k + 1) * k := by ring
    omega
  exact hid

/-- **Mader's 1985 Arc-Count Upper Bound**: for every `k ≥ 2`, every finite loopless minimally
`k`-vertex-strong digraph `D` of order `n` satisfies `|A(D)| ≤ 2kn - k(k + 1)`. -/
theorem arcCount_le_maderBound {V : Type*} [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hk : 2 ≤ k) (hmin : D.IsMinimallyStrong k) :
    D.arcCount ≤ 2 * k * Fintype.card V - k * (k + 1) := by
  have hlt : k < Fintype.card V :=
    (Digraph.isVertexStrong_iff_card_and_induce_compl.mp hmin.1).1
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hcard | hgt
  · exact (arcCount_eq_of_card_eq_succ hloop hmin.1 hcard.symm).le
  · exact (arcCount_lt_maderBound_of_add_two_le hloop hk hmin hgt).le

/-- **Mader's 1985 Equality Characterization**: for every `k ≥ 2`, a finite loopless minimally
`k`-vertex-strong digraph `D` of order `n` satisfies `|A(D)| = 2kn - k(k + 1)` if and only if
`D` is isomorphic to `(⊤ : SimpleGraph (Fin (k + 1))).toDigraph`. -/
theorem arcCount_eq_maderBound_iff_iso_completeGraph {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {k : ℕ} (hk : 2 ≤ k) (hmin : D.IsMinimallyStrong k) :
    D.arcCount = 2 * k * Fintype.card V - k * (k + 1) ↔
      Nonempty (D.Iso ((⊤ : SimpleGraph (Fin (k + 1))).toDigraph)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ ?_⟩
  · have hlt : k < Fintype.card V :=
      (Digraph.isVertexStrong_iff_card_and_induce_compl.mp hmin.1).1
    have hcard : Fintype.card V = k + 1 := by
      by_contra hne
      have h2 : k + 2 ≤ Fintype.card V := by omega
      exact (arcCount_lt_maderBound_of_add_two_le hloop hk hmin h2).ne heq
    have hout : ∀ v : V, D.outNeighborSet v = {v}ᶜ := fun v ↦ by
      have hsub : D.outNeighborSet v ⊆ {v}ᶜ := fun w hw hvw ↦ hloop v (hvw ▸ hw)
      have h1 := Set.ncard_union_eq (disjoint_compl_right : Disjoint ({v} : Set V) {v}ᶜ)
        (Set.toFinite _) (Set.toFinite _)
      rw [Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card, hcard,
        Set.ncard_singleton] at h1
      have hdeg := outDegree_eq_of_card_eq_succ hloop hmin.1 hcard v
      rw [Digraph.outDegree_def] at hdeg
      exact Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
    have hadj : ∀ u v : V, D.Adj u v ↔ u ≠ v := fun u v ↦ by
      refine ⟨fun huv ↦ hloop.ne_of_adj huv, fun huv ↦ ?_⟩
      have hv : v ∈ ({u}ᶜ : Set V) := huv.symm
      rw [← hout u, Digraph.mem_outNeighborSet_iff] at hv
      exact hv
    let e : V ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hcard
    refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
    intro u v
    simp only [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj, e.injective.ne_iff]
    exact (hadj u v).symm
  · have hcard : Fintype.card V = k + 1 := by
      simpa using Fintype.card_congr φ.toEquiv
    rw [← φ.arcCount_eq, arcCount_completeGraph_toDigraph, hcard]
    have hid : (k + 1) * k = 2 * k * (k + 1) - k * (k + 1) := by
      have h2 : 2 * k * (k + 1) = k * (k + 1) + (k + 1) * k := by ring
      omega
    simpa using hid

/-- **Mader's 1985 Bound and Extremal Characterization**: for every `k ≥ 2` and every finite
loopless minimally `k`-vertex-strong digraph `D` of order `n`, `|A(D)| ≤ 2kn - k(k + 1)` with
equality if and only if `D ≅ (⊤ : SimpleGraph (Fin (k + 1))).toDigraph`. Moreover, if
`n ≥ 4k + (5 - k)` (i.e. `n ≥ 4k + max(5 - k, 0)`), then `|A(D)| ≤ 2k(n - k)` with equality if
and only if `D ≅ Digraph.completeBipartiteGraph (Fin k) (Fin (n - k))`. -/
theorem theorem_mader {V : Type*} [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    {k : ℕ} (hk : 2 ≤ k) (hmin : D.IsMinimallyStrong k) :
    (D.arcCount ≤ 2 * k * Fintype.card V - k * (k + 1) ∧
      (D.arcCount = 2 * k * Fintype.card V - k * (k + 1) ↔
        Nonempty (D.Iso ((⊤ : SimpleGraph (Fin (k + 1))).toDigraph)))) ∧
    (4 * k + (5 - k) ≤ Fintype.card V →
      D.arcCount ≤ 2 * k * (Fintype.card V - k) ∧
        (D.arcCount = 2 * k * (Fintype.card V - k) ↔
          Nonempty (D.Iso (Digraph.completeBipartiteGraph (Fin k) (Fin (Fintype.card V - k)))))) :=
  ⟨⟨arcCount_le_maderBound hloop hk hmin,
    arcCount_eq_maderBound_iff_iso_completeGraph hloop hk hmin⟩,
   fun hn ↦
    ⟨arcCount_le_two_mul_mul_sub hloop hk hmin (by omega),
     arcCount_eq_iff_iso_completeBipartiteGraph hloop hk hmin (by omega)⟩⟩

end MaderBoundProofs

end Papers.arxiv_2610_14979
