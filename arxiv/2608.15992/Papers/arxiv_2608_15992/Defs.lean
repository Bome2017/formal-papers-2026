module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Metrose Metsidik, Xian'an Jin, "Two
   conjectures on graphs and their edge-path matrices", arXiv:2608.15992,
   https://arxiv.org/abs/2608.15992. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.ModuleMetric.Matrix
public import PaperLib.Combinatorics.CactusGraph.Basic
public import PaperLib.Combinatorics.EdgeConnectivity.Mader
public import PaperLib.Combinatorics.EdgeConnectivity.RainbowExtremal
public import PaperLib.Combinatorics.SimpleGraph.Eulerian
public import PaperLib.Combinatorics.SimpleGraph.TwoEdgeComponent.Branch
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Combinatorics.Graph.Connectivity.Menger.Edge
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

import Mathlib.Data.Nat.Find

/-!
# Core Definitions for Edge-Path Matrices, $k$-Cacti, Super $q$-Wheels, and Eulerian Graphs

This module provides the foundational definitions and structural bridges for the formalization of
Metrose Metsidik and Xian'an Jin, "Two conjectures on graphs and their edge-path matrices"
(`arXiv:2608.15992`).

## Main declarations

- **Off-diagonal ones matrix and edge-path matrix**: `offDiagOnes`, `edgePathMatrix`, their entry
  characterizations, Menger path-packing equivalences, matrix order bridges, and the tree
  characterization `isTree_iff_edgePathMatrix_eq_offDiagOnes`.
- **Block restriction, cacti, and block-cut sums**: `edgePathMatrix_induce_isBlock`,
  `IsTwoCactus`, `IsKCactus`, `sum_block_card_sub_one`,
  `sum_block_ncard_edgeSet`, `isBlock_univ_iff_blockCount_eq_one`, and
  `edgePathMatrix_cycleGraph`.
- **Circulant parameters, super $q$-wheels, and Eulerian graphs**: `IsValidConnectionSet`,
  `circulantGraphFin`, `isRegularOfDegree_circulantGraphFin`,
  `two_mul_ncard_edgeSet_circulantGraphFin`, `circulantParamL`, `circulantParamR`, `superWheel`,
  `IsSuperWheel`, `IsCirculantWheel`, `two_mul_ncard_edgeSet_superWheel`, and
  `IsEulerianGraph`.

## Source correspondence

Corresponds to the definitions, introductory observations, and auxiliary block/circulant lemmas of
`arXiv:2608.15992` (Sections 1–3).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15992

open Finset Matrix SimpleGraph
open scoped PaperLib.MatrixEntrywiseOrder

section OffDiagOnes

/-- The `V × V` natural-number matrix with `0` on the diagonal and `1` off the diagonal
(corresponding to `J - I`). -/
def offDiagOnes (V : Type*) [DecidableEq V] : Matrix V V ℕ :=
  Matrix.of fun u v ↦ if u = v then 0 else 1

/-- Definitional expansion of `offDiagOnes`. -/
theorem offDiagOnes_def (V : Type*) [DecidableEq V] :
    offDiagOnes V = Matrix.of fun u v ↦ if u = v then 0 else 1 := rfl

/-- Entry formula for `offDiagOnes`. -/
@[simp, grind =]
theorem offDiagOnes_apply {V : Type*} [DecidableEq V] (u v : V) :
    offDiagOnes V u v = if u = v then 0 else 1 := rfl

/-- Diagonal entries of `offDiagOnes` are `0`. -/
theorem offDiagOnes_diag {V : Type*} [DecidableEq V] (u : V) :
    offDiagOnes V u u = 0 := by simp [offDiagOnes_apply]

/-- Off-diagonal entries of `offDiagOnes` are `1`. -/
theorem offDiagOnes_of_ne {V : Type*} [DecidableEq V] {u v : V} (h : u ≠ v) :
    offDiagOnes V u v = 1 := by simp [offDiagOnes_apply, h]

/-- `offDiagOnes V` is symmetric. -/
theorem offDiagOnes_transpose (V : Type*) [DecidableEq V] :
    (offDiagOnes V)ᵀ = offDiagOnes V := by
  ext u v
  by_cases h : u = v
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Casting `offDiagOnes V` to `ℤ` gives `J - I`. -/
theorem map_natCast_offDiagOnes_eq_ones_sub_one (V : Type*) [DecidableEq V] :
    (offDiagOnes V).map (Nat.cast : ℕ → ℤ) = Matrix.of (fun _ _ ↦ (1 : ℤ)) - 1 := by
  ext u v
  by_cases h : u = v
  · subst h; simp
  · simp [h, Matrix.one_apply_ne]

end OffDiagOnes

section EdgePathMatrix

variable {V W : Type*}

/-- The **edge-path matrix** `EP(G)` of a simple graph `G`: diagonal entries are `0`, and each
off-diagonal `(u, v)`-entry records `(G.edgeReachability u v).toNat` (the maximum number of
pairwise edge-disjoint `u`–`v` paths in `G` when `V` is finite). -/
noncomputable def edgePathMatrix (G : SimpleGraph V) : Matrix V V ℕ :=
  Matrix.of fun u v ↦ by classical exact if u = v then 0 else (G.edgeReachability u v).toNat

/-- Definitional expansion of `edgePathMatrix`. -/
theorem edgePathMatrix_def (G : SimpleGraph V) :
    edgePathMatrix G = Matrix.of fun u v ↦ by
      classical exact if u = v then 0 else (G.edgeReachability u v).toNat := rfl

/-- Diagonal entries of `edgePathMatrix G` are `0`. -/
@[simp, grind =]
theorem edgePathMatrix_diag (G : SimpleGraph V) (u : V) :
    edgePathMatrix G u u = 0 := by
  classical
  simp [edgePathMatrix_def]

/-- Off-diagonal entry formula for `edgePathMatrix G`. -/
theorem edgePathMatrix_of_ne (G : SimpleGraph V) {u v : V} (h : u ≠ v) :
    edgePathMatrix G u v = (G.edgeReachability u v).toNat := by
  classical
  simp [edgePathMatrix_def, h]

/-- For distinct vertices `u ≠ v` in a finite simple graph, `edgePathMatrix G u v` cast to `ℕ∞`
equals `G.edgeReachability u v`. -/
theorem coe_edgePathMatrix_of_ne [Finite V] (G : SimpleGraph V) {u v : V} (h : u ≠ v) :
    ((edgePathMatrix G u v : ℕ) : ℕ∞) = G.edgeReachability u v := by
  have := Fintype.ofFinite V
  classical
  rw [edgePathMatrix_of_ne G h]
  have hle : G.edgeReachability u v ≤ G.degree u := edgeReachability_le_degree h
  have hne_top : G.edgeReachability u v ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  exact ENat.natCast_toNat hne_top

/-- `edgePathMatrix G` is symmetric entrywise. -/
theorem edgePathMatrix_symm (G : SimpleGraph V) (u v : V) :
    edgePathMatrix G u v = edgePathMatrix G v u := by
  by_cases huv : u = v
  · subst huv; rfl
  · rw [edgePathMatrix_of_ne G huv, edgePathMatrix_of_ne G (Ne.symm huv),
      edgeReachability_comm]

/-- `edgePathMatrix G` equals its transpose. -/
theorem edgePathMatrix_transpose (G : SimpleGraph V) :
    (edgePathMatrix G)ᵀ = edgePathMatrix G := by
  ext u v
  exact edgePathMatrix_symm G v u

/-- Graph isomorphisms preserve the edge-path matrix entrywise. -/
theorem edgePathMatrix_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) :
    edgePathMatrix H (e u) (e v) = edgePathMatrix G u v := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [edgePathMatrix_of_ne H (e.injective.ne huv), edgePathMatrix_of_ne G huv,
      e.edgeReachability_eq]

/-- `edgePathMatrix` is monotone with respect to subgraph inclusion. -/
theorem edgePathMatrix_mono [Finite V] {G H : SimpleGraph V} (hGH : G ≤ H) (u v : V) :
    edgePathMatrix G u v ≤ edgePathMatrix H u v := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [edgePathMatrix_of_ne G huv, edgePathMatrix_of_ne H huv]
    have := Fintype.ofFinite V
    classical
    have hH' : H.edgeReachability u v ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) (edgeReachability_le_degree (G := H) huv)
    exact ENat.toNat_le_of_le_natCast (by
      rw [ENat.natCast_toNat hH']
      exact edgeReachability_mono hGH u v)

/-- Every entry `edgePathMatrix G u v` is bounded above by `G.degree u`. -/
theorem edgePathMatrix_le_degree [Finite V] (G : SimpleGraph V) {u : V}
    [Fintype (G.neighborSet u)] (v : V) :
    edgePathMatrix G u v ≤ G.degree u := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [← Nat.cast_le (α := ℕ∞), coe_edgePathMatrix_of_ne G huv]
    exact edgeReachability_le_degree huv

/-- For distinct vertices `u ≠ v`, `k ≤ edgePathMatrix G u v` holds iff `u` and `v` are
`k`-edge-reachable in `G`. -/
theorem le_edgePathMatrix_iff_isEdgeReachable [Finite V] (G : SimpleGraph V) {u v : V}
    (h : u ≠ v) (k : ℕ) :
    k ≤ edgePathMatrix G u v ↔ G.IsEdgeReachable k u v := by
  rw [isEdgeReachable_iff_le_edgeReachability, ← coe_edgePathMatrix_of_ne G h, Nat.cast_le]

/-- **Menger path-packing equivalence** for `edgePathMatrix`: for distinct vertices `u ≠ v`,
`k ≤ edgePathMatrix G u v` holds iff there exists a `Finset` of `k` pairwise edge-disjoint
`u`–`v` paths in `G`. -/
theorem le_edgePathMatrix_iff_exists_paths [Finite V] (G : SimpleGraph V) {u v : V}
    (h : u ≠ v) (k : ℕ) :
    k ≤ edgePathMatrix G u v ↔
      ∃ P : Finset {p : G.Walk u v // p.IsPath}, P.card = k ∧
        ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1.edges.Disjoint q.1.edges := by
  classical
  rw [le_edgePathMatrix_iff_isEdgeReachable G h k, isEdgeReachable_iff_exists_paths]
  constructor
  · rintro ⟨P, hpath, hdisj⟩
    have hinj : Function.Injective (fun i : Fin k ↦ (⟨P i, hpath i⟩ :
        {p : G.Walk u v // p.IsPath})) := by
      intro i j hij
      by_contra hne
      have hne_nil : ¬(P i).Nil := Walk.not_nil_of_ne h
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil (P i).edges (by
        intro hemp
        exact hne_nil (Walk.nil_iff_support_eq.mpr (by
          cases hP : P i with
          | nil => rfl
          | cons _ _ => simp [hP] at hemp)))
      have hej : e ∈ (P j).edges := by
        have hval : P i = P j := congrArg Subtype.val hij
        rwa [← hval]
      exact hdisj hne he hej
    refine ⟨Finset.univ.image (fun i : Fin k ↦ (⟨P i, hpath i⟩ :
        {p : G.Walk u v // p.IsPath})), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    · intro p hp q hq hpq
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp hq
      obtain ⟨i, rfl⟩ := hp
      obtain ⟨j, rfl⟩ := hq
      have hij : i ≠ j := fun heq ↦ hpq (by subst heq; rfl)
      exact hdisj hij
  · rintro ⟨P, hcard, hdisj⟩
    let e : Fin k ≃ P := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    refine ⟨fun i ↦ (e i).1.1, fun i ↦ (e i).1.2, fun i j hij ↦ ?_⟩
    have hne : (e i).1 ≠ (e j).1 := fun heq ↦ hij (e.injective (Subtype.ext heq))
    exact hdisj (e i).1 (e i).2 (e j).1 (e j).2 hne

/-- `edgePathMatrix G u v` is the greatest cardinality of a family of pairwise edge-disjoint
`u`–`v` paths for `u ≠ v`. -/
theorem isGreatest_edgePathMatrix [Finite V] (G : SimpleGraph V) {u v : V} (h : u ≠ v) :
    IsGreatest {k : ℕ | ∃ P : Finset {p : G.Walk u v // p.IsPath}, P.card = k ∧
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1.edges.Disjoint q.1.edges} (edgePathMatrix G u v) := by
  refine ⟨(le_edgePathMatrix_iff_exists_paths G h (edgePathMatrix G u v)).mp le_rfl, ?_⟩
  intro k hk
  exact (le_edgePathMatrix_iff_exists_paths G h k).mpr hk

/-- Matrix inequality `edgePathMatrix G ≤ q • offDiagOnes V` is equivalent to
`G.upperEdgeConnectivity ≤ q`. -/
theorem edgePathMatrix_le_smul_offDiagOnes_iff_upperEdgeConnectivity_le [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (q : ℕ) :
    edgePathMatrix G ≤ q • offDiagOnes V ↔ G.upperEdgeConnectivity ≤ q := by
  rw [PaperLib.Matrix.entrywise_le_iff, upperEdgeConnectivity_def, iSup₂_le_iff]
  constructor
  · intro h u v
    rw [iSup_le_iff]
    intro huv
    have hle := h u v
    simp only [Matrix.smul_apply, smul_eq_mul, offDiagOnes_of_ne huv, mul_one] at hle
    rw [← coe_edgePathMatrix_of_ne G huv, Nat.cast_le]
    exact hle
  · intro h u v
    by_cases huv : u = v
    · subst huv; simp
    · simp only [Matrix.smul_apply, smul_eq_mul, offDiagOnes_of_ne huv, mul_one]
      have hle := iSup_le_iff.mp (h u v) huv
      rw [← coe_edgePathMatrix_of_ne G huv, Nat.cast_le] at hle
      exact hle

/-- Equality `edgePathMatrix G = q • offDiagOnes V` means every off-diagonal entry equals `q`. -/
theorem edgePathMatrix_eq_smul_offDiagOnes_iff [DecidableEq V]
    (G : SimpleGraph V) (q : ℕ) :
    edgePathMatrix G = q • offDiagOnes V ↔ ∀ u v, u ≠ v → edgePathMatrix G u v = q := by
  constructor
  · intro h u v huv
    have := congrFun (congrFun h u) v
    simpa [Matrix.smul_apply, offDiagOnes_of_ne huv, huv] using this
  · intro h
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · simp [Matrix.smul_apply, huv, h u v huv]

/-- Strict matrix inequality `edgePathMatrix G < q • offDiagOnes V` holds iff
`edgePathMatrix G ≤ q • offDiagOnes V` and some off-diagonal entry is strictly less than `q`. -/
theorem edgePathMatrix_lt_smul_offDiagOnes_iff [DecidableEq V]
    (G : SimpleGraph V) (q : ℕ) :
    edgePathMatrix G < q • offDiagOnes V ↔
      edgePathMatrix G ≤ q • offDiagOnes V ∧ ∃ u v, u ≠ v ∧ edgePathMatrix G u v < q := by
  rw [PaperLib.Matrix.entrywise_lt_iff]
  constructor
  · rintro ⟨hle, u, v, huv⟩
    refine ⟨PaperLib.Matrix.entrywise_le_iff.mpr hle, u, v, ?_, ?_⟩
    · rintro rfl; simp at huv
    · have hne : u ≠ v := by rintro rfl; simp at huv
      simpa [Matrix.smul_apply, hne] using huv
  · rintro ⟨hle, u, v, hne, huv⟩
    exact ⟨PaperLib.Matrix.entrywise_le_iff.mp hle, u, v, by simpa [Matrix.smul_apply, hne]⟩

/-- Introduction observation: a finite graph on a nonempty vertex type is a tree iff its edge-path
matrix equals `J - I` (`offDiagOnes V`). -/
theorem isTree_iff_edgePathMatrix_eq_offDiagOnes [Finite V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) :
    G.IsTree ↔ edgePathMatrix G = offDiagOnes V := by
  have h1 : (1 : ℕ) • offDiagOnes V = offDiagOnes V := one_smul ℕ _
  rw [← h1, edgePathMatrix_eq_smul_offDiagOnes_iff]
  constructor
  · intro hT u v huv
    have hle : edgePathMatrix G u v ≤ 1 := by
      have hconn : G.edgeReachability u v ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have h2 : (2 : ℕ∞) ≤ G.edgeReachability u v := Order.add_one_le_of_lt hgt
        have hreach2 : G.IsEdgeReachable 2 u v :=
          isEdgeReachable_iff_le_edgeReachability.mpr h2
        obtain ⟨P, hpath, hdisj⟩ := (isEdgeReachable_iff_exists_paths (k := 2)).mp hreach2
        have hp0 : (P 0).IsPath := hpath 0
        have hp1 : (P 1).IsPath := hpath 1
        have hne : P 0 ≠ P 1 := by
          intro heq
          have hne_nil : ¬(P 0).Nil := Walk.not_nil_of_ne huv
          obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil (P 0).edges (by
            intro hemp
            exact hne_nil (Walk.nil_iff_support_eq.mpr (by
              cases hP : P 0 with
              | nil => rfl
              | cons _ _ => simp [hP] at hemp)))
          exact hdisj (by decide : (0 : Fin 2) ≠ 1) he (heq ▸ he)
        have heq := (hT.isAcyclic.subsingleton_path u v).elim ⟨P 0, hp0⟩ ⟨P 1, hp1⟩
        exact hne (congrArg Subtype.val heq)
      rw [← coe_edgePathMatrix_of_ne G huv] at hconn
      exact Nat.cast_le.mp hconn
    have hge : 1 ≤ edgePathMatrix G u v := by
      rw [le_edgePathMatrix_iff_isEdgeReachable G huv 1]
      exact isEdgeReachable_one.mpr (hT.connected u v)
    omega
  · intro h
    refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
    · by_cases huv : u = v
      · subst huv; rfl
      · have hge : 1 ≤ edgePathMatrix G u v := by rw [h u v huv]
        exact isEdgeReachable_one.mp ((le_edgePathMatrix_iff_isEdgeReachable G huv 1).mp hge)
    · intro v c hc
      have hu : ¬c.Nil :=
        Walk.not_nil_iff_lt_length.mpr (Nat.lt_of_lt_of_le (by omega) hc.three_le_length)
      have hadj : G.Adj v c.snd := c.adj_snd hu
      have hne : v ≠ c.snd := hadj.ne
      have h2 : G.IsEdgeReachable 2 v c.snd := by
        rw [isEdgeReachable_two]
        intro e
        by_cases he : e = s(v, c.snd)
        · subst he
          refine Walk.reachable (c.tail.toDeleteEdges {s(v, c.snd)} ?_).reverse
          intro f hf hfe
          rw [Set.mem_singleton_iff] at hfe
          have hnd := hc.isTrail.edges_nodup
          have hcons : c = Walk.cons hadj c.tail := (c.cons_tail_eq hu).symm
          rw [hcons, Walk.edges_cons, List.nodup_cons] at hnd
          exact hnd.1 (hfe ▸ by simpa [Sym2.eq_swap] using hf)
        · exact (deleteEdges_adj.mpr
            ⟨hadj, by simpa [Set.mem_singleton_iff] using Ne.symm he⟩).reachable
      have hle : 2 ≤ edgePathMatrix G v c.snd :=
        (le_edgePathMatrix_iff_isEdgeReachable G hne 2).mpr h2
      rw [h v c.snd hne] at hle
      omega

end EdgePathMatrix

section BlocksAndCacti

variable {V W : Type*}

/-- **Block restriction of the edge-path matrix**: for any block `B` of a finite simple graph `G`,
every path in `G` between vertices of `B` stays inside `B` (by `IsBlock.hasNoExternalBypass`),
so `edgePathMatrix (G.induce B)` agrees entrywise with `edgePathMatrix G`. -/
theorem edgePathMatrix_induce_isBlock [Finite V] {G : SimpleGraph V} {B : Set V}
    (hB : G.IsBlock B) (u v : B) :
    edgePathMatrix (G.induce B) u v = edgePathMatrix G u.1 v.1 := by
  by_cases huv : u = v
  · subst huv; simp
  · have huv' : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    refine le_antisymm ?_ ?_
    · rw [le_edgePathMatrix_iff_exists_paths G huv']
      obtain ⟨P, hcard, hdisj⟩ :=
        (le_edgePathMatrix_iff_exists_paths (G.induce B) huv
          (edgePathMatrix (G.induce B) u v)).mp le_rfl
      have hinj : Function.Injective (fun p : {q : (G.induce B).Walk u v // q.IsPath} ↦
          (⟨p.1.map (Embedding.induce (G := G) B).toHom,
            p.2.map (Embedding.induce (G := G) B).injective⟩ :
            {q : G.Walk u.1 v.1 // q.IsPath})) := by
        intro p₁ p₂ hp
        exact Subtype.ext (Walk.map_injective_of_injective
          (Embedding.induce (G := G) B).injective _ _ (congrArg Subtype.val hp))
      classical
      refine ⟨P.image (fun p ↦ ⟨p.1.map (Embedding.induce (G := G) B).toHom,
        p.2.map (Embedding.induce (G := G) B).injective⟩), ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ hinj, hcard]
      · intro p hp q hq hpq
        simp only [Finset.mem_image] at hp hq
        obtain ⟨p₀, hp₀, rfl⟩ := hp
        obtain ⟨q₀, hq₀, rfl⟩ := hq
        have hpq₀ : p₀ ≠ q₀ := fun heq ↦ hpq (by subst heq; rfl)
        have hdisj₀ := hdisj p₀ hp₀ q₀ hq₀ hpq₀
        rw [List.disjoint_left] at hdisj₀ ⊢
        intro e he₁ he₂
        change e ∈ (p₀.1.map (Embedding.induce (G := G) B).toHom).edges at he₁
        change e ∈ (q₀.1.map (Embedding.induce (G := G) B).toHom).edges at he₂
        rw [Walk.edges_map, List.mem_map] at he₁ he₂
        obtain ⟨e₁, he₁', rfl⟩ := he₁
        obtain ⟨e₂, he₂', heq⟩ := he₂
        have he12 : e₁ = e₂ :=
          Sym2.map.injective (Embedding.induce (G := G) B).injective heq.symm
        exact hdisj₀ he₁' (he12 ▸ he₂')
    · rw [le_edgePathMatrix_iff_exists_paths (G.induce B) huv]
      obtain ⟨P, hcard, hdisj⟩ :=
        (le_edgePathMatrix_iff_exists_paths G huv' (edgePathMatrix G u.1 v.1)).mp le_rfl
      have hsupp : ∀ p : {q : G.Walk u.1 v.1 // q.IsPath}, ∀ z ∈ p.1.support, z ∈ B :=
        fun p z hz ↦
          (PaperLib.SimpleGraph.hasNoExternalBypass_iff.mp
            (PaperLib.SimpleGraph.IsBlock.hasNoExternalBypass hB)) u.2 v.2 p.2 z hz
      let liftPath : {q : G.Walk u.1 v.1 // q.IsPath} →
          {q : (G.induce B).Walk u v // q.IsPath} := fun p ↦
        ⟨p.1.induce B (hsupp p), by
          rw [← Walk.isPath_map_iff_of_injective
            (f := (Embedding.induce (G := G) B).toHom)
            (Embedding.induce (G := G) B).injective, Walk.map_induce]
          exact p.2⟩
      have hinj : Function.Injective liftPath := by
        intro p₁ p₂ hp
        apply Subtype.ext
        have hval :=
          congrArg (Walk.map (Embedding.induce (G := G) B).toHom) (congrArg Subtype.val hp)
        simpa [liftPath, Walk.map_induce] using hval
      classical
      refine ⟨P.image liftPath, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ hinj, hcard]
      · intro p hp q hq hpq
        simp only [Finset.mem_image] at hp hq
        obtain ⟨p₀, hp₀, rfl⟩ := hp
        obtain ⟨q₀, hq₀, rfl⟩ := hq
        have hpq₀ : p₀ ≠ q₀ := fun heq ↦ hpq (by subst heq; rfl)
        have hdisj₀ := hdisj p₀ hp₀ q₀ hq₀ hpq₀
        rw [List.disjoint_left] at hdisj₀ ⊢
        intro e hep heq
        have hep' : Sym2.map (Embedding.induce (G := G) B).toHom e ∈ p₀.1.edges := by
          have hmem : Sym2.map (Embedding.induce (G := G) B).toHom e ∈
              ((p₀.1.induce B (hsupp p₀)).map (Embedding.induce (G := G) B).toHom).edges := by
            rw [Walk.edges_map]
            exact List.mem_map_of_mem hep
          rwa [Walk.map_induce] at hmem
        have heq' : Sym2.map (Embedding.induce (G := G) B).toHom e ∈ q₀.1.edges := by
          have hmem : Sym2.map (Embedding.induce (G := G) B).toHom e ∈
              ((q₀.1.induce B (hsupp q₀)).map (Embedding.induce (G := G) B).toHom).edges := by
            rw [Walk.edges_map]
            exact List.mem_map_of_mem heq
          rwa [Walk.map_induce] at hmem
        exact hdisj₀ hep' heq'

/-- A **2-cactus** is a connected simple graph in which every block is a cycle block. -/
def IsTwoCactus (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ B, G.IsBlock B → G.IsCycleBlock B

/-- Definitional expansion of `IsTwoCactus`. -/
theorem isTwoCactus_def (G : SimpleGraph V) :
    IsTwoCactus G = (G.Connected ∧ ∀ B, G.IsBlock B → G.IsCycleBlock B) := rfl

/-- Logical characterization of `IsTwoCactus`. -/
@[simp, grind =]
theorem isTwoCactus_iff (G : SimpleGraph V) :
    IsTwoCactus G ↔ G.Connected ∧ ∀ B, G.IsBlock B → G.IsCycleBlock B := Iff.rfl

/-- Every 2-cactus is a cactus graph. -/
theorem IsTwoCactus.isCactus {G : SimpleGraph V} (h : IsTwoCactus G) : G.IsCactus :=
  ⟨h.1, fun B hB ↦ Or.inr (Or.inr (h.2 B hB))⟩

/-- Isomorphic graphs satisfy `IsTwoCactus` together. -/
theorem IsTwoCactus.iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsTwoCactus G ↔ IsTwoCactus H := by
  simp only [isTwoCactus_iff, e.connected_iff]
  refine and_congr_right fun _ ↦ ⟨fun h C hC ↦ ?_, fun h B hB ↦ ?_⟩
  · have hB := h (e.symm '' C) ((e.symm.isBlock_image_iff (B := C)).mpr hC)
    have hcyc := (e.isCycleBlock_image_iff (e.symm '' C)).mpr hB
    simpa [Set.image_image] using hcyc
  · exact (e.isCycleBlock_image_iff B).mp (h (e '' B) ((e.isBlock_image_iff (B := B)).mpr hB))

/-- A **`k`-cactus** is a connected simple graph in which every block `B` has edge-path
matrix `k • offDiagOnes B`. -/
def IsKCactus (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.Connected ∧ ∀ B, G.IsBlock B →
    by classical exact edgePathMatrix (G.induce B) = k • offDiagOnes B

/-- Definitional expansion of `IsKCactus`. -/
theorem isKCactus_def (G : SimpleGraph V) (k : ℕ) :
    IsKCactus G k =
      (G.Connected ∧ ∀ B, G.IsBlock B →
        by classical exact edgePathMatrix (G.induce B) = k • offDiagOnes B) := rfl

/-- Logical characterization of `IsKCactus`. -/
theorem isKCactus_iff (G : SimpleGraph V) (k : ℕ) :
    IsKCactus G k ↔
      G.Connected ∧ ∀ B, G.IsBlock B →
        by classical exact edgePathMatrix (G.induce B) = k • offDiagOnes B := Iff.rfl

private lemma isKCactus_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} (h : IsKCactus G k) : IsKCactus H k := by
  classical
  refine ⟨e.connected_iff.mp h.1, fun C hC ↦ ?_⟩
  have hB : edgePathMatrix (G.induce (e.symm '' C)) = k • offDiagOnes (e.symm '' C) :=
    h.2 (e.symm '' C) ((e.symm.isBlock_image_iff (B := C)).mpr hC)
  let ψ : H.induce C ≃g G.induce (e.symm '' C) :=
    e.symm.induce e.symm.injective.injOn.bijOn_image
  ext u v
  have hiso := edgePathMatrix_iso ψ u v
  have hmat := congrFun (congrFun hB (ψ u)) (ψ v)
  rw [← hiso, hmat]
  by_cases huv : u = v
  · subst huv; simp
  · have hψ : ψ u ≠ ψ v := ψ.injective.ne huv
    simp [Matrix.smul_apply, huv, hψ]

/-- Isomorphic graphs satisfy `IsKCactus · k` together. -/
theorem IsKCactus.iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) :
    IsKCactus G k ↔ IsKCactus H k :=
  ⟨isKCactus_of_iso e, isKCactus_of_iso e.symm⟩

/-- Finite set of all blocks of a finite simple graph `G`. -/
noncomputable def blockFinset [Finite V] (G : SimpleGraph V) : Finset (Set V) :=
  (Set.toFinite {B : Set V | G.IsBlock B}).toFinset

/-- Definitional expansion of `blockFinset`. -/
theorem blockFinset_def [Finite V] (G : SimpleGraph V) :
    blockFinset G = (Set.toFinite {B : Set V | G.IsBlock B}).toFinset := rfl

/-- Membership characterization for `blockFinset`. -/
@[simp, grind =]
theorem mem_blockFinset [Finite V] (G : SimpleGraph V) (B : Set V) :
    B ∈ blockFinset G ↔ G.IsBlock B := by
  simp [blockFinset_def]

/-- The cardinality of `blockFinset G` equals `G.blockCount`. -/
theorem card_blockFinset [Finite V] (G : SimpleGraph V) :
    (blockFinset G).card = G.blockCount := by
  rw [blockFinset_def, blockCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext B
  simp

/-- In a connected finite graph, `G.blockCount = 1 ↔ G.IsBlock Set.univ`. -/
theorem isBlock_univ_iff_blockCount_eq_one [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    G.blockCount = 1 ↔ G.IsBlock Set.univ := by
  constructor
  · intro h1
    rw [← card_blockFinset, Finset.card_eq_one] at h1
    obtain ⟨B, hB⟩ := h1
    have hB_is : G.IsBlock B := (mem_blockFinset G B).mp (hB ▸ Finset.mem_singleton_self B)
    have huniv : B = Set.univ := by
      ext v
      simp only [Set.mem_univ, iff_true]
      obtain ⟨C, hC, hvC⟩ := G.exists_isBlock_mem v
      have hCin : C ∈ blockFinset G := (mem_blockFinset G C).mpr hC
      rw [hB, Finset.mem_singleton] at hCin
      rwa [← hCin]
    exact huniv ▸ hB_is
  · intro huniv
    refine blockCount_eq_one_of_forall_not_isCutVertex hconn fun v hcut ↦ ?_
    have hnot : ¬(G.induce Set.univ).IsCutVertex ⟨v, Set.mem_univ v⟩ :=
      huniv.not_isCutVertex ⟨v, Set.mem_univ v⟩
    have hcut' : G.IsCutVertex (G.induceUnivIso ⟨v, Set.mem_univ v⟩) := hcut
    exact hnot ((G.induceUnivIso.isCutVertex_iff (v := ⟨v, Set.mem_univ v⟩)).mp hcut')

/-- **Block-cut vertex-count identity**: in a connected finite graph `G` on `n` vertices, the sum
of `|B| - 1` over all blocks `B` of `G` equals `n - 1`. -/
theorem sum_block_card_sub_one [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    ∑ B ∈ blockFinset G, (B.ncard - 1) = Nat.card V - 1 := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite G.BlockVertex
  have := Fintype.ofFinite G.CutVertex
  have htree : G.blockCutGraph.IsTree := G.blockCutGraph_isTree_iff.mpr hconn
  have htree_edges : G.blockCutGraph.edgeSet.ncard + 1 = Nat.card G.BlockCutVertex :=
    htree.ncard_edgeSet_add_one
  have hcard_bcv : Nat.card G.BlockCutVertex =
      Fintype.card G.BlockVertex + Fintype.card G.CutVertex := by
    rw [Nat.card_eq_fintype_card]
    convert Fintype.card_sum
  have hdeg_cut :
      ∑ c : G.CutVertex, G.blockCutGraph.degree (.inr c) = G.blockCutGraph.edgeSet.ncard := by
    rw [← G.blockCutGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have hbij :
        G.blockCutGraph.edgeFinset.card =
          ∑ c : G.CutVertex, (G.blockCutGraph.neighborFinset (.inr c)).card := by
      rw [← Finset.card_sigma]
      symm
      refine Finset.card_bij
        (fun (p : (c : G.CutVertex) × G.BlockCutVertex) _ ↦ s(Sum.inr p.1, p.2)) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_sigma] at hp
        rw [mem_edgeFinset, G.blockCutGraph.mem_edgeSet]
        exact (G.blockCutGraph.mem_neighborFinset (.inr p.1) p.2).mp hp.2
      · rintro ⟨c₁, x₁⟩ ha₁ ⟨c₂, x₂⟩ ha₂ heq
        rw [Finset.mem_sigma, mem_neighborFinset] at ha₁ ha₂
        rcases x₁ with B₁ | w₁
        · rcases x₂ with B₂ | w₂
          · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
            · obtain rfl : c₁ = c₂ := Sum.inr.inj h1
              obtain rfl : B₁ = B₂ := Sum.inl.inj h2
              rfl
            · exact (Sum.inr_ne_inl h1).elim
          · exact (G.not_blockCutGraph_adj_cutVertex_cutVertex c₂ w₂ ha₂.2).elim
        · exact (G.not_blockCutGraph_adj_cutVertex_cutVertex c₁ w₁ ha₁.2).elim
      · intro e he
        rw [mem_edgeFinset] at he
        induction e using Sym2.ind with | _ a b =>
          rw [mem_edgeSet] at he
          rcases a with B | c <;> rcases b with C | d
          · exact (G.not_blockCutGraph_adj_block_block B C he).elim
          · refine ⟨⟨d, .inl B⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              (G.blockCutGraph.mem_neighborFinset _ _).mpr he.symm⟩, Sym2.eq_swap⟩
          · refine ⟨⟨c, .inl C⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              (G.blockCutGraph.mem_neighborFinset _ _).mpr he⟩, rfl⟩
          · exact (G.not_blockCutGraph_adj_cutVertex_cutVertex c d he).elim
    rw [hbij]
    refine Finset.sum_congr rfl fun c _ ↦ G.blockCutGraph.card_neighborFinset_eq_degree (.inr c)
  let inc : Finset (G.BlockVertex × V) := Finset.univ.filter fun p ↦ p.2 ∈ p.1.1
  have hinc_left : inc.card = ∑ B : G.BlockVertex, B.1.ncard := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [← Finset.card_filter]
    have hcoe : (↑(Finset.univ.filter fun v : V ↦ v ∈ B.1) : Set V) = B.1 := by
      ext v; simp
    rw [← hcoe, Set.ncard_coe_finset]
  have hinc_right :
      inc.card =
        ∑ v : V, if h : G.IsCutVertex v then G.blockCutGraph.degree (.inr ⟨v, h⟩) else 1 := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.card_filter]
    by_cases hv : G.IsCutVertex v
    · simp only [hv, ↓reduceDIte, ← G.blockCutGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij
        (fun B _ ↦ (.inl B : G.BlockCutVertex))
        (fun B hB ↦ (G.blockCutGraph.mem_neighborFinset _ _).mpr
          ((G.blockCutGraph_adj_cutVertex_block ⟨v, hv⟩ B).mpr (Finset.mem_filter.mp hB).2))
        (fun _ _ _ _ h ↦ Sum.inl.inj h)
        (fun x hx ↦ ?_)
      rw [mem_neighborFinset] at hx
      rcases x with B | w
      · exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (G.blockCutGraph_adj_cutVertex_block ⟨v, hv⟩ B).mp hx⟩, rfl⟩
      · exact (G.not_blockCutGraph_adj_cutVertex_cutVertex ⟨v, hv⟩ w hx).elim
    · simp only [hv, ↓reduceDIte, Finset.card_eq_one]
      obtain ⟨B, ⟨hB, hvB⟩, huniq⟩ := G.not_isCutVertex_iff_existsUnique_isBlock_mem.mp hv
      refine ⟨⟨B, hB⟩, ?_⟩
      ext ⟨C, hC⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Subtype.mk.injEq]
      exact ⟨fun hvC ↦ huniq C ⟨hC, hvC⟩, fun hCB ↦ hCB ▸ hvB⟩
  have hsum_cut :
      (∑ v : V, if h : G.IsCutVertex v then G.blockCutGraph.degree (.inr ⟨v, h⟩) else 1) +
        Fintype.card G.CutVertex =
        Fintype.card V + ∑ c : G.CutVertex, G.blockCutGraph.degree (.inr c) := by
    have hcut_eq :
        ∑ c : G.CutVertex, G.blockCutGraph.degree (.inr c) =
          ∑ v : V, if h : G.IsCutVertex v then G.blockCutGraph.degree (.inr ⟨v, h⟩) else 0 := by
      have hbij :
          (∑ c : G.CutVertex, G.blockCutGraph.degree (.inr c)) =
            ∑ v ∈ Finset.univ.filter G.IsCutVertex,
              if h : G.IsCutVertex v then G.blockCutGraph.degree (.inr ⟨v, h⟩) else 0 := by
        refine Finset.sum_bij (fun c _ ↦ c.1)
          (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
          (fun c _ ↦ by simp [c.2])
      rw [hbij, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> rfl
    have hcard_cut : Fintype.card G.CutVertex = ∑ v : V, if G.IsCutVertex v then 1 else 0 := by
      rw [Fintype.card_subtype, Finset.card_filter]
    have hcard_v : Fintype.card V = ∑ _v : V, 1 := by simp
    rw [hcut_eq, hcard_cut, hcard_v, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : G.IsCutVertex v <;> simp [hv, Nat.add_comm]
  have hblock_sum :
      ∑ B ∈ blockFinset G, (B.ncard - 1) =
        ∑ B : G.BlockVertex, (B.1.ncard - 1) := by
    symm
    refine Finset.sum_bij (fun B _ ↦ B.1)
      (fun B _ ↦ (mem_blockFinset G B.1).mpr B.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun B hB ↦ ⟨⟨B, (mem_blockFinset G B).mp hB⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hinc_sub :
      inc.card = (∑ B : G.BlockVertex, (B.1.ncard - 1)) + Fintype.card G.BlockVertex := by
    rw [hinc_left]
    have h1 : ∀ B : G.BlockVertex, B.1.ncard = (B.1.ncard - 1) + 1 := fun B ↦ by
      have hne : 1 ≤ B.1.ncard := Set.ncard_pos (Set.toFinite B.1) |>.mpr B.2.nonempty
      omega
    calc
      ∑ B : G.BlockVertex, B.1.ncard = ∑ B : G.BlockVertex, ((B.1.ncard - 1) + 1) :=
        Finset.sum_congr rfl fun B _ ↦ h1 B
      _ = (∑ B : G.BlockVertex, (B.1.ncard - 1)) + Fintype.card G.BlockVertex := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have hpos_block : 1 ≤ Fintype.card G.BlockVertex := by
    obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨B₀, hB₀, -⟩ := G.exists_isBlock_mem v₀
    exact Fintype.card_pos_iff.mpr ⟨⟨B₀, hB₀⟩⟩
  have hpos_v : 1 ≤ Nat.card V := Nat.card_pos_iff.mpr ⟨hconn.nonempty, inferInstance⟩
  rw [hblock_sum]
  rw [Nat.card_eq_fintype_card] at hpos_v ⊢
  omega

/-- **Block edge-count partition**: for any finite simple graph `G`, its total number of edges
equals the sum of `(G.induce B).edgeSet.ncard` over all blocks `B` of `G`. -/
theorem sum_block_ncard_edgeSet [Finite V] (G : SimpleGraph V) :
    G.edgeSet.ncard = ∑ B ∈ blockFinset G, (G.induce B).edgeSet.ncard := by
  classical
  have := Fintype.ofFinite V
  let E : Set V → Finset (Sym2 V) := fun B ↦
    (G.induce B).edgeFinset.image (Sym2.map Subtype.val)
  have hdisj : Set.PairwiseDisjoint (blockFinset G : Set (Set V)) E := by
    intro B₁ hB₁ B₂ hB₂ hne
    rw [Finset.mem_coe, mem_blockFinset] at hB₁ hB₂
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    simp only [E, Finset.mem_image, mem_edgeFinset] at he₁ he₂
    obtain ⟨e₁, he₁', rfl⟩ := he₁
    obtain ⟨e₂, he₂', heq⟩ := he₂
    induction e₁ using Sym2.ind with | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with | _ x₂ y₂ =>
        simp only [Sym2.map_mk] at heq
        have hadj : G.Adj x₁.1 y₁.1 := he₁'
        have hx₂ : x₁.1 ∈ B₂ := by
          rcases Sym2.eq_iff.mp heq.symm with ⟨h, _⟩ | ⟨h, _⟩
          · exact h ▸ x₂.2
          · exact h ▸ y₂.2
        have hy₂ : y₁.1 ∈ B₂ := by
          rcases Sym2.eq_iff.mp heq.symm with ⟨_, h⟩ | ⟨_, h⟩
          · exact h ▸ y₂.2
          · exact h ▸ x₂.2
        exact hne (hB₁.eq_of_adj_mem hB₂ hadj x₁.2 y₁.2 hx₂ hy₂)
  have hunion : (blockFinset G).biUnion E = G.edgeFinset := by
    ext e
    simp only [Finset.mem_biUnion, mem_blockFinset, E, Finset.mem_image, mem_edgeFinset]
    constructor
    · rintro ⟨B, _, e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with | _ x y => exact he₀
    · intro he
      induction e using Sym2.ind with | _ x y =>
        obtain ⟨B, ⟨hB, hsub⟩, -⟩ := (he : G.Adj x y).existsUnique_isBlock_superset_pair
        refine ⟨B, hB, s(⟨x, hsub (by simp)⟩, ⟨y, hsub (by simp)⟩), ?_, rfl⟩
        exact he
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, ← hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [← (G.induce B).coe_edgeFinset, Set.ncard_coe_finset]
  exact Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)

/-- For `n ≥ 3`, the edge-path matrix of `cycleGraph n` equals `2 • offDiagOnes (Fin n)`. -/
theorem edgePathMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    edgePathMatrix (cycleGraph n) = 2 • offDiagOnes (Fin n) := by
  rw [edgePathMatrix_eq_smul_offDiagOnes_iff]
  intro u v huv
  have hle : edgePathMatrix (cycleGraph n) u v ≤ 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hdeg := edgePathMatrix_le_degree (cycleGraph (m + 3)) (u := u) v
    rwa [cycleGraph_degree_three_le] at hdeg
  have hge : 2 ≤ edgePathMatrix (cycleGraph n) u v := by
    rw [le_edgePathMatrix_iff_isEdgeReachable (cycleGraph n) huv 2]
    have hB : (cycleGraph n).IsBlock Set.univ := (isBlock_cycleGraph_iff hn).mpr rfl
    have hcard : (3 : ℕ∞) ≤ (Set.univ : Set (Fin n)).encard := by
      rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      exact Nat.cast_le.mpr hn
    have hv2 : ((cycleGraph n).induce Set.univ).IsVertexConnected 2 :=
      hB.isVertexConnected_two hcard
    have hg2 : (cycleGraph n).IsVertexConnected 2 :=
      ((cycleGraph n).induceUnivIso.isVertexConnected_iff (k := 2)).mpr hv2
    exact hg2.isEdgeConnected u v
  omega

end BlocksAndCacti

section CirculantsAndWheels

/-- A finite subset `S ⊆ ZMod n` is a **valid circulant connection set** if `0 ∉ S` and
`S` is closed under negation (`s ∈ S → -s ∈ S`). -/
def IsValidConnectionSet (n : ℕ) (S : Finset (ZMod n)) : Prop :=
  (0 : ZMod n) ∉ S ∧ ∀ s ∈ S, -s ∈ S

/-- Definitional expansion of `IsValidConnectionSet`. -/
theorem isValidConnectionSet_def (n : ℕ) (S : Finset (ZMod n)) :
    IsValidConnectionSet n S = ((0 : ZMod n) ∉ S ∧ ∀ s ∈ S, -s ∈ S) := rfl

/-- Logical characterization of `IsValidConnectionSet`. -/
@[simp, grind =]
theorem isValidConnectionSet_iff (n : ℕ) (S : Finset (ZMod n)) :
    IsValidConnectionSet n S ↔ (0 : ZMod n) ∉ S ∧ ∀ s ∈ S, -s ∈ S := Iff.rfl

/-- Circulant graph on `ZMod n` generated by connection finset `S : Finset (ZMod n)`. -/
def circulantGraphFin (n : ℕ) (S : Finset (ZMod n)) : SimpleGraph (ZMod n) :=
  SimpleGraph.circulantGraph (S : Set (ZMod n))

/-- Definitional expansion of `circulantGraphFin`. -/
theorem circulantGraphFin_def (n : ℕ) (S : Finset (ZMod n)) :
    circulantGraphFin n S = SimpleGraph.circulantGraph (S : Set (ZMod n)) := rfl

/-- Adjacency characterization of `circulantGraphFin`. -/
@[simp, grind =]
theorem circulantGraphFin_adj (n : ℕ) (S : Finset (ZMod n)) (u v : ZMod n) :
    (circulantGraphFin n S).Adj u v ↔ u ≠ v ∧ (u - v ∈ S ∨ v - u ∈ S) := by
  simp [circulantGraphFin_def, SimpleGraph.circulantGraph_adj]

/-- Decidable adjacency instance for `circulantGraphFin`. -/
instance instDecidableRelCirculantGraphFinAdj (n : ℕ) (S : Finset (ZMod n)) :
    DecidableRel (circulantGraphFin n S).Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ (u - v ∈ S ∨ v - u ∈ S)) (circulantGraphFin_adj n S u v).symm

/-- For a valid connection set `S`, `circulantGraphFin n S` is `S.card`-regular. -/
theorem isRegularOfDegree_circulantGraphFin (n : ℕ) [NeZero n] {S : Finset (ZMod n)}
    (hS : IsValidConnectionSet n S) :
    (circulantGraphFin n S).IsRegularOfDegree S.card := by
  intro u
  rw [← (circulantGraphFin n S).card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun v _ ↦ v - u) ?_ ?_ ?_
  · intro v hv
    rw [mem_neighborFinset, circulantGraphFin_adj] at hv
    rcases hv.2 with h1 | h2
    · simpa [neg_sub] using hS.2 (u - v) h1
    · exact h2
  · intro v₁ _ v₂ _ heq
    exact sub_left_injective heq
  · intro s hs
    refine ⟨u + s, ?_, add_sub_cancel_left u s⟩
    rw [mem_neighborFinset, circulantGraphFin_adj]
    refine ⟨fun heq ↦ hS.1 ?_, Or.inr (by simp [hs])⟩
    have : s = 0 := by
      have := congrArg (· - u) heq.symm
      simpa using this
    exact this ▸ hs

/-- Twice the number of edges of `circulantGraphFin n S` equals `S.card * n`. -/
theorem two_mul_ncard_edgeSet_circulantGraphFin (n : ℕ) [NeZero n] {S : Finset (ZMod n)}
    (hS : IsValidConnectionSet n S) :
    2 * (circulantGraphFin n S).edgeSet.ncard = S.card * n := by
  rw [← (circulantGraphFin n S).coe_edgeFinset, Set.ncard_coe_finset,
    ← (circulantGraphFin n S).sum_degrees_eq_twice_card_edges]
  have hreg := isRegularOfDegree_circulantGraphFin n hS
  rw [Finset.sum_congr rfl fun u _ ↦ hreg u, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul, Nat.mul_comm]

/-- The largest integer at most `⌊n / 2⌋` that is coprime to `n` (for `n ≥ 3`). -/
def circulantParamL (n : ℕ) : ℕ :=
  if n % 2 = 1 then (n - 1) / 2
  else if n % 4 = 0 then n / 2 - 1
  else n / 2 - 2

/-- Definitional expansion of `circulantParamL`. -/
theorem circulantParamL_def (n : ℕ) :
    circulantParamL n =
      if n % 2 = 1 then (n - 1) / 2
      else if n % 4 = 0 then n / 2 - 1
      else n / 2 - 2 := rfl

/-- Upper bound `circulantParamL n ≤ n / 2`. -/
theorem circulantParamL_le_div_two (n : ℕ) : circulantParamL n ≤ n / 2 := by
  rw [circulantParamL_def]
  split_ifs <;> omega

/-- For `n ≥ 3`, `circulantParamL n` lies in `1 .. n / 2` and is coprime to `n`. -/
theorem coprime_circulantParamL {n : ℕ} (hn : 3 ≤ n) : Nat.Coprime (circulantParamL n) n := by
  rw [circulantParamL_def]
  refine Nat.coprime_of_dvd fun p hp hpl hpn ↦ ?_
  by_cases hmod2 : n % 2 = 1
  · simp only [hmod2, ↓reduceIte] at hpl
    have h2 : 2 * ((n - 1) / 2) + 1 = n := by omega
    have h1 : p ∣ 1 := by
      have := dvd_mul_of_dvd_right hpl 2
      exact (Nat.dvd_add_right this).mp (h2.symm ▸ hpn)
    exact hp.not_dvd_one h1
  · by_cases hmod4 : n % 4 = 0
    · simp only [hmod2, hmod4, ↓reduceIte] at hpl
      have hp_odd : p ≠ 2 := by
        intro h2; subst h2
        have h1 : (n / 2 - 1) % 2 = 1 := by omega
        have := Nat.dvd_of_mod_eq_zero (Nat.mod_eq_zero_of_dvd hpl)
        omega
      have hdiv2 : p ∣ n / 2 := by
        have h4 : 2 * (n / 2) = n := by omega
        exact (hp.dvd_mul.mp (h4.symm ▸ hpn)).resolve_left (fun h ↦ hp_odd (Nat.dvd_prime
          Nat.prime_two |>.mp h |>.resolve_left hp.ne_one))
      have hsub : (n / 2 - 1) + 1 = n / 2 := by omega
      exact hp.not_dvd_one ((Nat.dvd_add_right hpl).mp (hsub.symm ▸ hdiv2))
    · simp only [hmod2, hmod4, ↓reduceIte] at hpl
      have hp_odd : p ≠ 2 := by
        intro h2; subst h2
        have h1 : (n / 2 - 2) % 2 = 1 := by omega
        have := Nat.dvd_of_mod_eq_zero (Nat.mod_eq_zero_of_dvd hpl)
        omega
      have hdiv2 : p ∣ n / 2 := by
        have h4 : 2 * (n / 2) = n := by omega
        exact (hp.dvd_mul.mp (h4.symm ▸ hpn)).resolve_left (fun h ↦ hp_odd (Nat.dvd_prime
          Nat.prime_two |>.mp h |>.resolve_left hp.ne_one))
      have hsub : (n / 2 - 2) + 2 = n / 2 := by omega
      have hp2 : p ∣ 2 := (Nat.dvd_add_right hpl).mp (hsub.symm ▸ hdiv2)
      exact hp_odd ((Nat.dvd_prime Nat.prime_two).mp hp2 |>.resolve_left hp.ne_one)

/-- For `n ≥ 3`, `(circulantParamL n : ZMod n) ≠ 0`. -/
theorem circulantParamL_zmod_ne_zero {n : ℕ} (hn : 3 ≤ n) :
    (circulantParamL n : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have hpos : 1 ≤ circulantParamL n := by rw [circulantParamL_def]; split_ifs <;> omega
  have hle := Nat.le_of_dvd hpos hdvd
  have hhalf := circulantParamL_le_div_two n
  omega

/-- The auxiliary circulant parameter `r(n)` used for even orders `n` in super `$q$-wheel`
constructions: `2` if `4 ∣ n`, `4` if `n = 10`, and `3` otherwise. -/
def circulantParamR (n : ℕ) : ℕ :=
  if n % 4 = 0 then 2
  else if n = 10 then 4
  else 3

/-- Definitional expansion of `circulantParamR`. -/
theorem circulantParamR_def (n : ℕ) :
    circulantParamR n =
      if n % 4 = 0 then 2
      else if n = 10 then 4
      else 3 := rfl

/-- The cone over the circulant graph `circulantGraphFin m S`, forming the concrete carrier of
super `$q$-wheels`. -/
def superWheel (m : ℕ) (S : Finset (ZMod m)) : SimpleGraph (Option (ZMod m)) :=
  SimpleGraph.coneGraph (circulantGraphFin m S)

/-- Definitional expansion of `superWheel`. -/
theorem superWheel_def (m : ℕ) (S : Finset (ZMod m)) :
    superWheel m S = SimpleGraph.coneGraph (circulantGraphFin m S) := rfl

/-- Adjacency characterization of `superWheel`. -/
@[simp, grind =]
theorem superWheel_adj (m : ℕ) (S : Finset (ZMod m)) (u v : Option (ZMod m)) :
    (superWheel m S).Adj u v ↔
      match u, v with
      | none, none => False
      | none, some _ => True
      | some _, none => True
      | some x, some y => (circulantGraphFin m S).Adj x y := by
  cases u <;> cases v <;> simp [superWheel_def]

/-- Decidable adjacency instance for `superWheel`. -/
instance instDecidableRelSuperWheelAdj (m : ℕ) (S : Finset (ZMod m)) :
    DecidableRel (superWheel m S).Adj :=
  SimpleGraph.instDecidableRelConeGraphAdj (circulantGraphFin m S)

/-- Every `superWheel m S` is connected. -/
theorem connected_superWheel (m : ℕ) (S : Finset (ZMod m)) : (superWheel m S).Connected :=
  SimpleGraph.connected_coneGraph (circulantGraphFin m S)

/-- Twice the number of edges of `superWheel m S` equals `(S.card + 2) * m`. -/
theorem two_mul_ncard_edgeSet_superWheel (m : ℕ) [NeZero m] {S : Finset (ZMod m)}
    (hS : IsValidConnectionSet m S) :
    2 * (superWheel m S).edgeSet.ncard = (S.card + 2) * m := by
  rw [superWheel_def, SimpleGraph.ncard_edgeSet_coneGraph, Nat.mul_add,
    two_mul_ncard_edgeSet_circulantGraphFin m hS, ZMod.card]
  ring

/-- A graph is a **super `$q$-wheel`** (`Q_{m+1}^q`) if it is isomorphic to `superWheel m S` for
some `m ≥ 3` and valid connection set `S` of cardinality `q - 1` containing `circulantParamL m`
(and `circulantParamR m` when `m` is even). -/
def IsSuperWheel {W : Type*} (G : SimpleGraph W) (q : ℕ) : Prop :=
  ∃ (m : ℕ) (S : Finset (ZMod m)),
    3 ≤ m ∧ IsValidConnectionSet m S ∧ S.card + 1 = q ∧
      (circulantParamL m : ZMod m) ∈ S ∧
      (Even m → (circulantParamR m : ZMod m) ∈ S) ∧
      Nonempty (G ≃g superWheel m S)

/-- Definitional expansion of `IsSuperWheel`. -/
theorem isSuperWheel_def {W : Type*} (G : SimpleGraph W) (q : ℕ) :
    IsSuperWheel G q =
      ∃ (m : ℕ) (S : Finset (ZMod m)),
        3 ≤ m ∧ IsValidConnectionSet m S ∧ S.card + 1 = q ∧
          (circulantParamL m : ZMod m) ∈ S ∧
          (Even m → (circulantParamR m : ZMod m) ∈ S) ∧
          Nonempty (G ≃g superWheel m S) := rfl

/-- Logical characterization of `IsSuperWheel`. -/
@[simp, grind =]
theorem isSuperWheel_iff {W : Type*} (G : SimpleGraph W) (q : ℕ) :
    IsSuperWheel G q ↔
      ∃ (m : ℕ) (S : Finset (ZMod m)),
        3 ≤ m ∧ IsValidConnectionSet m S ∧ S.card + 1 = q ∧
          (circulantParamL m : ZMod m) ∈ S ∧
          (Even m → (circulantParamR m : ZMod m) ∈ S) ∧
          Nonempty (G ≃g superWheel m S) := Iff.rfl

/-- Isomorphisms preserve `IsSuperWheel`. -/
theorem IsSuperWheel.iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (q : ℕ) : IsSuperWheel G q ↔ IsSuperWheel H q := by
  simp only [isSuperWheel_iff]
  refine exists_congr fun m ↦ exists_congr fun S ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun ⟨ψ⟩ ↦ ⟨e.symm.trans ψ⟩, fun ⟨ψ⟩ ↦ ⟨e.trans ψ⟩⟩

/-- General **circulant wheel** `Cir(m, S) ∨ K_1` with `1 ≤ m` and `|S| + 1 = q`. -/
def IsCirculantWheel {W : Type*} (G : SimpleGraph W) (q : ℕ) : Prop :=
  ∃ (m : ℕ) (S : Finset (ZMod m)),
    1 ≤ m ∧ IsValidConnectionSet m S ∧ S.card + 1 = q ∧ Nonempty (G ≃g superWheel m S)

/-- Definitional expansion of `IsCirculantWheel`. -/
theorem isCirculantWheel_def {W : Type*} (G : SimpleGraph W) (q : ℕ) :
    IsCirculantWheel G q =
      ∃ (m : ℕ) (S : Finset (ZMod m)),
        1 ≤ m ∧ IsValidConnectionSet m S ∧ S.card + 1 = q ∧
          Nonempty (G ≃g superWheel m S) := rfl

/-- Logical characterization of `IsCirculantWheel`. -/
@[simp, grind =]
theorem isCirculantWheel_iff {W : Type*} (G : SimpleGraph W) (q : ℕ) :
    IsCirculantWheel G q ↔
      ∃ (m : ℕ) (S : Finset (ZMod m)),
        1 ≤ m ∧ IsValidConnectionSet m S ∧ S.card + 1 = q ∧
          Nonempty (G ≃g superWheel m S) := Iff.rfl

/-- Every super `$q$-wheel` is a circulant wheel. -/
theorem IsSuperWheel.isCirculantWheel {W : Type*} {G : SimpleGraph W} {q : ℕ}
    (h : IsSuperWheel G q) : IsCirculantWheel G q := by
  obtain ⟨m, S, hm, hS, hcard, -, -, he⟩ := h
  exact ⟨m, S, by omega, hS, hcard, he⟩

/-- A circulant wheel on `[Finite W]` has `2 * G.edgeSet.ncard = (q + 1) * (Nat.card W - 1)`. -/
theorem IsCirculantWheel.two_mul_ncard_edgeSet {W : Type*} [Finite W] {G : SimpleGraph W} {q : ℕ}
    (h : IsCirculantWheel G q) : 2 * G.edgeSet.ncard = (q + 1) * (Nat.card W - 1) := by
  obtain ⟨m, S, hm, hS, hcard, ⟨e⟩⟩ := h
  have : NeZero m := ⟨by omega⟩
  have hnc_vert : Nat.card W = m + 1 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]
  have hnc_edge : G.edgeSet.ncard = (superWheel m S).edgeSet.ncard := by
    classical
    have := Fintype.ofFinite W
    rw [← G.coe_edgeFinset, ← (superWheel m S).coe_edgeFinset, Set.ncard_coe_finset,
      Set.ncard_coe_finset, e.card_edgeFinset_eq]
  rw [hnc_edge, two_mul_ncard_edgeSet_superWheel m hS, hnc_vert,
    show S.card + 2 = S.card + 1 + 1 by omega, hcard]
  simp

/-- A super `$q$-wheel` on `[Finite W]` has `2 * G.edgeSet.ncard = (q + 1) * (Nat.card W - 1)`. -/
theorem IsSuperWheel.two_mul_ncard_edgeSet {W : Type*} [Finite W] {G : SimpleGraph W} {q : ℕ}
    (h : IsSuperWheel G q) : 2 * G.edgeSet.ncard = (q + 1) * (Nat.card W - 1) :=
  h.isCirculantWheel.two_mul_ncard_edgeSet

end CirculantsAndWheels

section EulerianDefs

/-- A simple graph `G` is **Eulerian** if it admits a closed Eulerian trail covering every edge of
`G` exactly once. -/
def IsEulerianGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (p : G.Walk u u), by classical exact p.IsEulerian

/-- Definitional expansion of `IsEulerianGraph`. -/
theorem isEulerianGraph_def {V : Type*} (G : SimpleGraph V) :
    IsEulerianGraph G = ∃ (u : V) (p : G.Walk u u), by classical exact p.IsEulerian := rfl

/-- Logical characterization of `IsEulerianGraph`. -/
theorem isEulerianGraph_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    IsEulerianGraph G ↔ ∃ (u : V) (p : G.Walk u u), p.IsEulerian := by
  simp only [IsEulerianGraph]
  exact exists_congr fun u ↦ exists_congr fun p ↦ by
    classical
    exact iff_of_eq (congrArg (fun inst ↦ @Walk.IsEulerian V G u u inst p) (Subsingleton.elim _ _))

/-- Graph isomorphisms preserve `IsEulerianGraph`. -/
theorem IsEulerianGraph.iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsEulerianGraph G ↔ IsEulerianGraph H := by
  classical
  simp only [isEulerianGraph_iff]
  constructor
  · rintro ⟨u, p, hp⟩
    refine ⟨e u, p.map e.toHom, fun f hf ↦ ?_⟩
    have hf' : Sym2.map e.toHom (Sym2.map e.symm.toHom f) = f := by
      induction f using Sym2.ind with | _ a b => simp
    rw [Walk.edges_map, ← hf', List.count_map_of_injective p.edges (Sym2.map ⇑e.toHom)
      (Sym2.map.injective (f := ⇑e.toHom) e.injective) (Sym2.map ⇑e.symm.toHom f)]
    refine hp _ ?_
    induction f using Sym2.ind with | _ a b =>
      rw [Sym2.map_mk, G.mem_edgeSet, ← e.map_adj_iff]
      simpa using H.mem_edgeSet.mp hf
  · rintro ⟨u, p, hp⟩
    refine ⟨e.symm u, p.map e.symm.toHom, fun f hf ↦ ?_⟩
    have hf' : Sym2.map e.symm.toHom (Sym2.map e.toHom f) = f := by
      induction f using Sym2.ind with | _ a b => simp
    rw [Walk.edges_map, ← hf', List.count_map_of_injective p.edges (Sym2.map ⇑e.symm.toHom)
      (Sym2.map.injective (f := ⇑e.symm.toHom) e.symm.injective) (Sym2.map ⇑e.toHom f)]
    refine hp _ ?_
    induction f using Sym2.ind with | _ a b =>
      rw [Sym2.map_mk, H.mem_edgeSet]
      simpa [e.map_adj_iff] using G.mem_edgeSet.mp hf

end EulerianDefs

end Papers.arxiv_2608_15992
