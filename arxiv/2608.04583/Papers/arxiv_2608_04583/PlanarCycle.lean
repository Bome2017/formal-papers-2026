module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Bülte, Philip Mayer, Lars Müller,
   Petra Mutzel, "A Separator-based Algorithm for the Graph Edit Distance Problem",
   arXiv:2608.04583, https://arxiv.org/abs/2608.04583. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.JordanCurve
import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
import PaperLib.Combinatorics.StructuralDecomposition.PlanarTwoSum
import Papers.arxiv_2608_04583.PlanarMap

/-!
# Lipton–Tarjan Weighted Fundamental Cycle Separator Lemma

This module proves Lipton–Tarjan's weighted fundamental cycle separator lemma on any finite
Wagner-planar graph equipped with a spanning tree `T`, using the combinatorial planar-map and
$\mathbb{F}_2$ cycle-space machinery from `Papers.arxiv_2608_04583.PlanarMap`.

## Main definitions

* `Papers.arxiv_2608_04583.setWeight`: total weight `∑ v ∈ S, wt v` of a vertex set `S`.

## Main results

* `Papers.arxiv_2608_04583.exists_balanced_fundamental_cycle`: for any finite Wagner-planar
  graph `G` on at least `3` vertices, spanning tree `T ≤ G`, and `0`/`1`-valued vertex weights
  `wt` summing to at least `3`, there exists a tree path `p_T(y, x)` whose removal splits
  `V \ p_T.support` into two non-adjacent parts each of weight at most `2/3 * ∑ v, wt v`.
-/

public section

namespace Papers.arxiv_2608_04583

open scoped BigOperators
open SimpleGraph Equiv Equiv.Perm

section FundamentalCycleDescent

section SetWeight

variable {V : Type*} [Fintype V]

/-- Total weight of a vertex set `S : Set V` under weights `wt : V → ℕ`. -/
noncomputable def setWeight (wt : V → ℕ) (S : Set V) : ℕ := by
  classical
  exact ∑ v ∈ Finset.univ.filter (fun v ↦ v ∈ S), wt v

/-- Formula for `setWeight` under any `DecidablePred` instance for membership in `S`. -/
theorem setWeight_eq_sum (wt : V → ℕ) (S : Set V) [DecidablePred (· ∈ S)] :
    setWeight wt S = ∑ v ∈ Finset.univ.filter (fun v ↦ v ∈ S), wt v := by
  classical
  unfold setWeight
  congr 1
  ext v
  simp

/-- Weight of a set under the indicator weight of `A` equals the cardinality of `S ∩ A`. -/
theorem setWeight_indicator (A S : Set V) [DecidablePred (· ∈ A)] :
    setWeight (fun v ↦ if v ∈ A then 1 else 0) S = (S ∩ A).ncard := by
  classical
  rw [setWeight_eq_sum]
  have h1 : (∑ v ∈ Finset.univ.filter (fun v ↦ v ∈ S), if v ∈ A then (1 : ℕ) else 0) =
      (Finset.univ.filter (fun v ↦ v ∈ S ∩ A)).card := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext v
    simp [Set.mem_inter_iff]
  rw [h1, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp

/-- Weight of a set under constant unit weight equals its cardinality. -/
theorem setWeight_const_one (S : Set V) : setWeight (fun _ ↦ 1) S = S.ncard := by
  classical
  simpa using setWeight_indicator (A := Set.univ) S

private lemma setWeight_mono {wt : V → ℕ} {S₁ S₂ : Set V} (h : S₁ ⊆ S₂) :
    setWeight wt S₁ ≤ setWeight wt S₂ := by
  classical
  rw [setWeight_eq_sum, setWeight_eq_sum]
  refine Finset.sum_le_sum_of_subset (fun v hv ↦ ?_)
  rw [Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, h hv.2⟩

private lemma setWeight_le_total (wt : V → ℕ) (S : Set V) :
    setWeight wt S ≤ ∑ v : V, wt v := by
  classical
  rw [setWeight_eq_sum]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private lemma setWeight_add_of_disjoint (wt : V → ℕ) {S₁ S₂ : Set V} (hd : Disjoint S₁ S₂) :
    setWeight wt (S₁ ∪ S₂) = setWeight wt S₁ + setWeight wt S₂ := by
  classical
  rw [setWeight_eq_sum, setWeight_eq_sum, setWeight_eq_sum]
  have hunion : Finset.univ.filter (fun v ↦ v ∈ S₁ ∪ S₂) =
      Finset.univ.filter (fun v ↦ v ∈ S₁) ∪ Finset.univ.filter (fun v ↦ v ∈ S₂) := by
    ext v; simp [Set.mem_union]
  have hdisj : Disjoint (Finset.univ.filter (fun v ↦ v ∈ S₁))
      (Finset.univ.filter (fun v ↦ v ∈ S₂)) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    exact Set.disjoint_left.mp hd (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [hunion, Finset.sum_union hdisj]

private lemma setWeight_union_add_inter (wt : V → ℕ) (S₁ S₂ : Set V) :
    setWeight wt (S₁ ∪ S₂) + setWeight wt (S₁ ∩ S₂) = setWeight wt S₁ + setWeight wt S₂ := by
  classical
  rw [setWeight_eq_sum, setWeight_eq_sum, setWeight_eq_sum, setWeight_eq_sum]
  have hunion : Finset.univ.filter (fun v ↦ v ∈ S₁ ∪ S₂) =
      Finset.univ.filter (fun v ↦ v ∈ S₁) ∪ Finset.univ.filter (fun v ↦ v ∈ S₂) := by
    ext v; simp [Set.mem_union]
  have hinter : Finset.univ.filter (fun v ↦ v ∈ S₁ ∩ S₂) =
      Finset.univ.filter (fun v ↦ v ∈ S₁) ∩ Finset.univ.filter (fun v ↦ v ∈ S₂) := by
    ext v; simp [Set.mem_inter_iff]
  rw [hunion, hinter, Finset.sum_union_inter]

private lemma setWeight_insert_le (wt : V → ℕ) (S : Set V) (x : V) :
    setWeight wt (insert x S) ≤ setWeight wt S + wt x := by
  classical
  rw [setWeight_eq_sum, setWeight_eq_sum]
  have hsub : Finset.univ.filter (fun v ↦ v ∈ insert x S) ⊆
      insert x (Finset.univ.filter (fun v ↦ v ∈ S)) := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with rfl | hvS
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS⟩)
  refine (Finset.sum_le_sum_of_subset hsub).trans ?_
  by_cases hx : x ∈ Finset.univ.filter (fun v ↦ v ∈ S)
  · rw [Finset.insert_eq_of_mem hx]; omega
  · rw [Finset.sum_insert hx]; omega

end SetWeight

section FundCycleBasic

variable {V : Type*}

/-- Fundamental cycle `C(d)` of a non-tree dart `d` with respect to a spanning tree `T ≤ H`. -/
private noncomputable def fundCycle {H T : SimpleGraph V} (hTH : T ≤ H) (hT : T.IsTree)
    (d : H.Dart) : H.Walk d.fst d.fst :=
  SimpleGraph.Walk.cons d.adj
    (((hT.existsUnique_path d.snd d.fst).choose).map (SimpleGraph.Hom.ofLE hTH))

private lemma fundCycle_isCycle {H T : SimpleGraph V} (hTH : T ≤ H) (hT : T.IsTree)
    {d : H.Dart} (hnt : ¬ T.Adj d.fst d.snd) :
    (fundCycle hTH hT d).IsCycle := by
  let pT := (hT.existsUnique_path d.snd d.fst).choose
  have hpT : pT.IsPath := (hT.existsUnique_path d.snd d.fst).choose_spec.1
  let pH := pT.map (SimpleGraph.Hom.ofLE hTH)
  have hpH : pH.IsPath := hpT.map Function.injective_id
  have hnot_mem : s(d.fst, d.snd) ∉ pH.edges := by
    intro hmem
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
    rcases hmem with ⟨e, he, hEq⟩
    have hEq' : e = s(d.fst, d.snd) := by simpa using hEq
    rw [hEq'] at he
    exact hnt (SimpleGraph.Walk.adj_of_mem_edges pT he)
  have htrail : (SimpleGraph.Walk.cons d.adj pH).IsTrail := by
    rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons]
    exact ⟨hnot_mem, hpH.isTrail.edges_nodup⟩
  exact ⟨⟨htrail, fun h ↦ by cases h⟩, hpH.support_nodup⟩

private lemma fundCycle_fst_mem {H T : SimpleGraph V} (hTH : T ≤ H) (hT : T.IsTree)
    (d : H.Dart) : d.fst ∈ (fundCycle hTH hT d).support :=
  SimpleGraph.Walk.start_mem_support _

private lemma fundCycle_snd_mem {H T : SimpleGraph V} (hTH : T ≤ H) (hT : T.IsTree)
    (d : H.Dart) : d.snd ∈ (fundCycle hTH hT d).support := by
  rw [fundCycle, SimpleGraph.Walk.support_cons, List.mem_cons]
  exact Or.inr (SimpleGraph.Walk.start_mem_support _)

private lemma fundCycle_edges_subset {H T : SimpleGraph V} (hTH : T ≤ H) (hT : T.IsTree)
    (d : H.Dart) {e : Sym2 V} (he : e ∈ (fundCycle hTH hT d).edges) :
    e = s(d.fst, d.snd) ∨ e ∈ T.edgeSet := by
  rw [fundCycle, SimpleGraph.Walk.edges_cons, List.mem_cons] at he
  rcases he with rfl | hmem
  · exact Or.inl rfl
  · rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
    rcases hmem with ⟨e', he', rfl⟩
    right
    simpa using SimpleGraph.Walk.edges_subset_edgeSet _ he'

private lemma fundCycle_symm_edges_eq {H T : SimpleGraph V} (hTH : T ≤ H) (hT : T.IsTree)
    (d : H.Dart) (e : Sym2 V) :
    e ∈ (fundCycle hTH hT d.symm).edges ↔ e ∈ (fundCycle hTH hT d).edges := by
  let p1 := (hT.existsUnique_path d.snd d.fst).choose
  let p2 := (hT.existsUnique_path d.fst d.snd).choose
  have hp1 : p1.IsPath := (hT.existsUnique_path d.snd d.fst).choose_spec.1
  have hp2_eq : p2 = p1.reverse :=
    ((hT.existsUnique_path d.fst d.snd).choose_spec.2 p1.reverse hp1.reverse).symm
  have hswap : s(d.symm.fst, d.symm.snd) = s(d.fst, d.snd) := Sym2.eq_swap
  simp only [fundCycle, SimpleGraph.Walk.edges_cons, List.mem_cons]
  have hmap : ∀ x, x ∈ (p2.map (SimpleGraph.Hom.ofLE hTH)).edges ↔
      x ∈ (p1.map (SimpleGraph.Hom.ofLE hTH)).edges := fun x ↦ by
    rw [hp2_eq, SimpleGraph.Walk.edges_map, SimpleGraph.Walk.edges_reverse, List.map_reverse,
      List.mem_reverse, ← SimpleGraph.Walk.edges_map]
  constructor <;> rintro (h | h)
  · exact Or.inl (h.trans hswap)
  · exact Or.inr ((hmap e).mp h)
  · exact Or.inl (h.trans hswap.symm)
  · exact Or.inr ((hmap e).mpr h)

private lemma fundCycle_symm_support_eq {H T : SimpleGraph V} (hTH : T ≤ H) (hT : T.IsTree)
    (d : H.Dart) (v : V) :
    v ∈ (fundCycle hTH hT d.symm).support ↔ v ∈ (fundCycle hTH hT d).support := by
  let p1 := (hT.existsUnique_path d.snd d.fst).choose
  let p2 := (hT.existsUnique_path d.fst d.snd).choose
  have hp1 : p1.IsPath := (hT.existsUnique_path d.snd d.fst).choose_spec.1
  have hp2_eq : p2 = p1.reverse :=
    ((hT.existsUnique_path d.fst d.snd).choose_spec.2 p1.reverse hp1.reverse).symm
  simp only [fundCycle, SimpleGraph.Walk.support_cons, List.mem_cons]
  have hsup : v ∈ (p2.map (SimpleGraph.Hom.ofLE hTH)).support ↔
      v ∈ (p1.map (SimpleGraph.Hom.ofLE hTH)).support := by
    rw [hp2_eq, SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_reverse, List.map_reverse,
      List.mem_reverse, ← SimpleGraph.Walk.support_map]
  constructor
  · rintro (rfl | h)
    · exact Or.inr (SimpleGraph.Walk.start_mem_support _)
    · exact Or.inr (hsup.mp h)
  · rintro (rfl | h)
    · exact Or.inr (SimpleGraph.Walk.start_mem_support _)
    · exact Or.inr (hsup.mpr h)

end FundCycleBasic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical face side `Side(d)` of `C(d)` containing `CM.faceOf d` (and excluding
`CM.faceOf d.symm`). -/
private noncomputable def fundSide {H T : SimpleGraph V}
    [Fintype H.Dart] [DecidableEq H.Dart] (h2 : H.IsVertexConnected 2) (M : PlanarMap H)
    (hTH : T ≤ H) (hT : T.IsTree) {d : H.Dart} (hnt : ¬ T.Adj d.fst d.snd) :
    Set (planarMapToCombMap M).Face :=
  let CM := planarMapToCombMap M
  have hconn : CM.toSimpleGraph.Connected := by
    rw [planarMapToCombMap_toSimpleGraph]; exact h2.connected (by decide)
  have _ : Nonempty H.Dart := ⟨d⟩
  let φ : H →g CM.toSimpleGraph :=
    { toFun := id, map_rel' := fun hadj ↦ by rw [planarMapToCombMap_toSimpleGraph]; exact hadj }
  have hex := CM.jordan_cycle_partition hconn (planarMapToCombMap_isPlanar h2 M)
    (planarMapToCombMap_isSimple M) (CM.faceOf d.symm)
    (((fundCycle hTH hT d).copy rfl rfl).map φ)
    ((fundCycle_isCycle hTH hT hnt).map Function.injective_id)
  hex.choose

private lemma fundSide_spec {H T : SimpleGraph V}
    [Fintype H.Dart] [DecidableEq H.Dart] (h2 : H.IsVertexConnected 2) (M : PlanarMap H)
    (hTH : T ≤ H) (hT : T.IsTree) {d : H.Dart} (hnt : ¬ T.Adj d.fst d.snd) :
    let CM := planarMapToCombMap M
    let S := fundSide h2 M hTH hT hnt
    CM.faceOf d.symm ∉ S ∧ CM.faceOf d ∈ S ∧
      ∀ e : H.Dart, (CM.faceOf e ∈ S ↔ CM.faceOf e.symm ∉ S) ↔
        s(e.fst, e.snd) ∈ (fundCycle hTH hT d).edges := by
  let CM := planarMapToCombMap M
  have hconn : CM.toSimpleGraph.Connected := by
    rw [planarMapToCombMap_toSimpleGraph]; exact h2.connected (by decide)
  have _ : Nonempty H.Dart := ⟨d⟩
  let φ : H →g CM.toSimpleGraph :=
    { toFun := id, map_rel' := fun hadj ↦ by rw [planarMapToCombMap_toSimpleGraph]; exact hadj }
  have hex := CM.jordan_cycle_partition hconn (planarMapToCombMap_isPlanar h2 M)
    (planarMapToCombMap_isSimple M) (CM.faceOf d.symm)
    (((fundCycle hTH hT d).copy rfl rfl).map φ)
    ((fundCycle_isCycle hTH hT hnt).map Function.injective_id)
  have hsp := hex.choose_spec.1
  have hedges : ∀ e : H.Dart,
      s(CM.src e, CM.tgt e) ∈ (((fundCycle hTH hT d).copy rfl rfl).map φ).edges ↔
        s(e.fst, e.snd) ∈ (fundCycle hTH hT d).edges := fun e ↦ by
    rw [SimpleGraph.Walk.edges_map, List.mem_map]
    have hmap_id : ∀ a : Sym2 V, Sym2.map φ a = a := fun a ↦ by
      change Sym2.map id a = a; exact congrFun Sym2.map_id' a
    simp only [hmap_id, exists_eq_right, SimpleGraph.Walk.edges_copy]
    rfl
  have hcross : ∀ e : H.Dart, (CM.faceOf e ∈ hex.choose ↔ CM.faceOf e.symm ∉ hex.choose) ↔
      s(e.fst, e.snd) ∈ (fundCycle hTH hT d).edges := fun e ↦ by
    have h1 := hsp.2 e
    rwa [hedges e] at h1
  have hfd : CM.faceOf d ∈ hex.choose := by
    have hmem : s(d.fst, d.snd) ∈ (fundCycle hTH hT d).edges := by
      simp [fundCycle]
    exact ((hcross d).mpr hmem).mpr hsp.1
  exact ⟨hsp.1, hfd, hcross⟩

private lemma fundSide_unique {H T : SimpleGraph V}
    [Fintype H.Dart] [DecidableEq H.Dart] (h2 : H.IsVertexConnected 2) (M : PlanarMap H)
    (hTH : T ≤ H) (hT : T.IsTree) {d : H.Dart} (hnt : ¬ T.Adj d.fst d.snd)
    {S : Set (planarMapToCombMap M).Face}
    (hout : (planarMapToCombMap M).faceOf d.symm ∉ S)
    (hcross : ∀ e : H.Dart,
      ((planarMapToCombMap M).faceOf e ∈ S ↔ (planarMapToCombMap M).faceOf e.symm ∉ S) ↔
        s(e.fst, e.snd) ∈ (fundCycle hTH hT d).edges) :
    S = fundSide h2 M hTH hT hnt := by
  let CM := planarMapToCombMap M
  have hconn : CM.toSimpleGraph.Connected := by
    rw [planarMapToCombMap_toSimpleGraph]; exact h2.connected (by decide)
  have _ : Nonempty H.Dart := ⟨d⟩
  let φ : H →g CM.toSimpleGraph :=
    { toFun := id, map_rel' := fun hadj ↦ by rw [planarMapToCombMap_toSimpleGraph]; exact hadj }
  have hex := CM.jordan_cycle_partition hconn (planarMapToCombMap_isPlanar h2 M)
    (planarMapToCombMap_isSimple M) (CM.faceOf d.symm)
    (((fundCycle hTH hT d).copy rfl rfl).map φ)
    ((fundCycle_isCycle hTH hT hnt).map Function.injective_id)
  refine hex.choose_spec.2 S ⟨hout, fun e ↦ ?_⟩
  have hedges : s(CM.src e, CM.tgt e) ∈ (((fundCycle hTH hT d).copy rfl rfl).map φ).edges ↔
      s(e.fst, e.snd) ∈ (fundCycle hTH hT d).edges := by
    rw [SimpleGraph.Walk.edges_map, List.mem_map]
    have hmap_id : ∀ a : Sym2 V, Sym2.map φ a = a := fun a ↦ by
      change Sym2.map id a = a; exact congrFun Sym2.map_id' a
    simp only [hmap_id, exists_eq_right, SimpleGraph.Walk.edges_copy]
    rfl
  rw [hedges]
  exact hcross e

private lemma fundSide_symm {H T : SimpleGraph V}
    [Fintype H.Dart] [DecidableEq H.Dart] (h2 : H.IsVertexConnected 2) (M : PlanarMap H)
    (hTH : T ≤ H) (hT : T.IsTree) {d : H.Dart} (hnt : ¬ T.Adj d.fst d.snd) :
    fundSide h2 M hTH hT (d := d.symm) (fun h ↦ hnt h.symm) = (fundSide h2 M hTH hT hnt)ᶜ := by
  have hsp := fundSide_spec h2 M hTH hT hnt
  symm
  refine fundSide_unique h2 M hTH hT (d := d.symm) (fun h ↦ hnt h.symm) ?_ ?_
  · simp [hsp.2.1]
  · intro e
    rw [fundCycle_symm_edges_eq]
    have hc := hsp.2.2 e
    change ((planarMapToCombMap M).faceOf e ∉ fundSide h2 M hTH hT hnt ↔
      ¬ (planarMapToCombMap M).faceOf e.symm ∉ fundSide h2 M hTH hT hnt) ↔ _
    rw [← hc]
    tauto

/-- Interior vertices of `C(d)`: vertices not on `C(d)` whose incident darts lie in `fundSide d`. -/
private def fundInV {H T : SimpleGraph V}
    [Fintype H.Dart] [DecidableEq H.Dart] (h2 : H.IsVertexConnected 2) (M : PlanarMap H)
    (hTH : T ≤ H) (hT : T.IsTree) {d : H.Dart} (hnt : ¬ T.Adj d.fst d.snd) : Set V :=
  {v : V | v ∉ (fundCycle hTH hT d).support ∧
    ∀ e : H.Dart, e.fst = v → (planarMapToCombMap M).faceOf e ∈ fundSide h2 M hTH hT hnt}

/-- Exterior vertices of `C(d)`: vertices not on `C(d)` whose incident darts lie outside
`fundSide d`. -/
private def fundOutV {H T : SimpleGraph V}
    [Fintype H.Dart] [DecidableEq H.Dart] (h2 : H.IsVertexConnected 2) (M : PlanarMap H)
    (hTH : T ≤ H) (hT : T.IsTree) {d : H.Dart} (hnt : ¬ T.Adj d.fst d.snd) : Set V :=
  {v : V | v ∉ (fundCycle hTH hT d).support ∧
    ∀ e : H.Dart, e.fst = v → (planarMapToCombMap M).faceOf e ∉ fundSide h2 M hTH hT hnt}

private lemma faceOf_eq_side_of_not_mem_cycle {H T : SimpleGraph V}
    [Fintype H.Dart] [DecidableEq H.Dart] (h2 : H.IsVertexConnected 2) (M : PlanarMap H)
    (hTH : T ≤ H) (hT : T.IsTree) {d : H.Dart} (hnt : ¬ T.Adj d.fst d.snd)
    {v : V} (hv : v ∉ (fundCycle hTH hT d).support) {e₁ e₂ : H.Dart}
    (h1 : e₁.fst = v) (h2' : e₂.fst = v) :
    (planarMapToCombMap M).faceOf e₁ ∈ fundSide h2 M hTH hT hnt ↔
      (planarMapToCombMap M).faceOf e₂ ∈ fundSide h2 M hTH hT hnt := by
  let CM := planarMapToCombMap M
  have hsp := fundSide_spec h2 M hTH hT hnt
  obtain ⟨k, hk⟩ := CM.σ_trans e₁ e₂ (h1.trans h2'.symm)
  rw [← hk]
  clear hk h2'
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    have hsrc : ((CM.σ ^ k) e₁).fst = v := (CM.src_σ_pow k e₁).trans h1
    have hnot_edge : s(((CM.σ ^ k) e₁).fst, ((CM.σ ^ k) e₁).snd) ∉
        (fundCycle hTH hT d).edges := by
      intro hmem
      exact hv (hsrc ▸ SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hmem)
    have hsame : CM.faceOf ((CM.σ ^ k) e₁) ∈ fundSide h2 M hTH hT hnt ↔
        CM.faceOf (((CM.σ ^ k) e₁).symm) ∈ fundSide h2 M hTH hT hnt := by
      have hc := (hsp.2.2 ((CM.σ ^ k) e₁)).not.mpr hnot_edge
      tauto
    have hstep : CM.faceOf (CM.σ ((CM.σ ^ k) e₁)) = CM.faceOf (((CM.σ ^ k) e₁).symm) :=
      (CM.faceOf_α_eq_faceOf_σ _).symm
    rw [hstep]
    exact ih.trans hsame

private lemma fundInV_outV_props {H T : SimpleGraph V}
    [Fintype H.Dart] [DecidableEq H.Dart] (h2 : H.IsVertexConnected 2) (M : PlanarMap H)
    (hTH : T ≤ H) (hT : T.IsTree) {d : H.Dart} (hnt : ¬ T.Adj d.fst d.snd) :
    Disjoint (fundInV h2 M hTH hT hnt) (fundOutV h2 M hTH hT hnt) ∧
      fundInV h2 M hTH hT hnt ∪ fundOutV h2 M hTH hT hnt =
        {v : V | v ∈ (fundCycle hTH hT d).support}ᶜ ∧
      ∀ ⦃u v : V⦄, u ∈ fundInV h2 M hTH hT hnt → v ∈ fundOutV h2 M hTH hT hnt → ¬ H.Adj u v := by
  let CM := planarMapToCombMap M
  have hsp := fundSide_spec h2 M hTH hT hnt
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro v hvIn hvOut
    obtain ⟨e, he⟩ := exists_dart_of_twoConnected h2 v
    exact hvOut.2 e he (hvIn.2 e he)
  · ext v
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, fundInV, fundOutV]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      obtain ⟨e₀, he₀⟩ := exists_dart_of_twoConnected h2 v
      by_cases hin : CM.faceOf e₀ ∈ fundSide h2 M hTH hT hnt
      · exact Or.inl ⟨hv, fun e he ↦
          (faceOf_eq_side_of_not_mem_cycle h2 M hTH hT hnt hv he₀ he).mp hin⟩
      · exact Or.inr ⟨hv, fun e he h ↦
          hin ((faceOf_eq_side_of_not_mem_cycle h2 M hTH hT hnt hv he₀ he).mpr h)⟩
  · intro u v hu hv hadj
    let e : H.Dart := ⟨(u, v), hadj⟩
    have hnot_edge : s(u, v) ∉ (fundCycle hTH hT d).edges := fun hmem ↦
      hu.1 (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hmem)
    have hin : CM.faceOf e ∈ fundSide h2 M hTH hT hnt := hu.2 e rfl
    have hout : CM.faceOf e.symm ∉ fundSide h2 M hTH hT hnt := hv.2 e.symm rfl
    have hc := (hsp.2.2 e).mp ⟨fun _ ↦ hout, fun _ ↦ hin⟩
    exact hnot_edge hc

private lemma fundInV_symm {H T : SimpleGraph V}
    [Fintype H.Dart] [DecidableEq H.Dart] (h2 : H.IsVertexConnected 2) (M : PlanarMap H)
    (hTH : T ≤ H) (hT : T.IsTree) {d : H.Dart} (hnt : ¬ T.Adj d.fst d.snd) :
    fundInV h2 M hTH hT (d := d.symm) (fun h ↦ hnt h.symm) = fundOutV h2 M hTH hT hnt ∧
      fundOutV h2 M hTH hT (d := d.symm) (fun h ↦ hnt h.symm) = fundInV h2 M hTH hT hnt := by
  constructor <;> ext v <;>
    simp only [fundInV, fundOutV, Set.mem_ofPred_eq, fundSide_symm, Set.mem_compl_iff,
      fundCycle_symm_support_eq, not_not]

/-- Every vertex on `C(d)` has an incident dart whose face lies outside `fundSide d`. -/
private lemma exists_dart_notMem_fundSide_of_mem_cycle {H T : SimpleGraph V}
    [Fintype H.Dart] [DecidableEq H.Dart] (h2 : H.IsVertexConnected 2) (M : PlanarMap H)
    (hTH : T ≤ H) (hT : T.IsTree) {d : H.Dart} (hnt : ¬ T.Adj d.fst d.snd)
    {v : V} (hv : v ∈ (fundCycle hTH hT d).support) :
    ∃ e : H.Dart, e.fst = v ∧ (planarMapToCombMap M).faceOf e ∉ fundSide h2 M hTH hT hnt := by
  let CM := planarMapToCombMap M
  have hsp := fundSide_spec h2 M hTH hT hnt
  have hcyc := fundCycle_isCycle hTH hT hnt
  have hex_e : ∃ u : V, H.Adj v u ∧ s(v, u) ∈ (fundCycle hTH hT d).edges := by
    let C' := (fundCycle hTH hT d).rotate v hv
    have hC'cyc : C'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hv).mpr hcyc
    cases hC' : C' with
    | nil => exact (hC'cyc.ne_nil hC').elim
    | @cons _ u _ hvu _ =>
      refine ⟨u, hvu, (SimpleGraph.Walk.rotate_edges _ v hv).perm.mem_iff.mp ?_⟩
      change s(v, u) ∈ C'.edges
      rw [hC', SimpleGraph.Walk.edges_cons]
      exact List.mem_cons_self
  obtain ⟨u, hvu, hedge⟩ := hex_e
  let e : H.Dart := ⟨(v, u), hvu⟩
  have hcross := (hsp.2.2 e).mpr hedge
  by_cases hin : CM.faceOf e ∈ fundSide h2 M hTH hT hnt
  · refine ⟨CM.σ e, M.rot_fst e, ?_⟩
    rw [← CM.faceOf_α_eq_faceOf_σ]
    exact hcross.mp hin
  · exact ⟨e, rfl, hin⟩

/-- Evaluation of `faceVec` on `planarMapToCombMap M` written in terms of `e` and `e.symm`. -/
private lemma combMap_faceVec_apply {H : SimpleGraph V}
    [Fintype H.Dart] [DecidableEq H.Dart] (M : PlanarMap H)
    [DecidableEq (planarMapToCombMap M).Face]
    (f : (planarMapToCombMap M).Face) (e : H.Dart) :
    (planarMapToCombMap M).faceVec f ((planarMapToCombMap M).edgeOf e) =
      (if (planarMapToCombMap M).faceOf e = f then (1 : ZMod 2) else 0) +
      (if (planarMapToCombMap M).faceOf e.symm = f then (1 : ZMod 2) else 0) :=
  (planarMapToCombMap M).faceVec_edgeOf f e

/-- Coboundary vector `∑ g ∈ S, CM.faceVec g` evaluated at `CM.edgeOf e`. -/
private lemma sum_faceVec_edgeOf {H : SimpleGraph V}
    [Fintype H.Dart] [DecidableEq H.Dart] (M : PlanarMap H)
    [Fintype (planarMapToCombMap M).Face]
    (S : Set (planarMapToCombMap M).Face) [DecidablePred (· ∈ S)] (e : H.Dart) :
    (∑ g ∈ Finset.univ.filter (fun g ↦ g ∈ S), (planarMapToCombMap M).faceVec g)
      ((planarMapToCombMap M).edgeOf e) =
      (if (planarMapToCombMap M).faceOf e ∈ S then (1 : ZMod 2) else 0) +
      (if (planarMapToCombMap M).faceOf e.symm ∈ S then (1 : ZMod 2) else 0) := by
  classical
  rw [Finset.sum_apply]
  simp_rw [combMap_faceVec_apply, Finset.sum_add_distrib]
  congr 1
  · by_cases h : (planarMapToCombMap M).faceOf e ∈ S
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_eq_single ((planarMapToCombMap M).faceOf e)]
      · simp
      · intro g _ hne; simp [Ne.symm hne]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_eq_zero]
      intro g hg
      have hne : (planarMapToCombMap M).faceOf e ≠ g :=
        fun hEq ↦ h (hEq ▸ (Finset.mem_filter.mp hg).2)
      simp [hne]
  · by_cases h : (planarMapToCombMap M).faceOf e.symm ∈ S
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_eq_single ((planarMapToCombMap M).faceOf e.symm)]
      · simp
      · intro g _ hne; simp [Ne.symm hne]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_eq_zero]
      intro g hg
      have hne : (planarMapToCombMap M).faceOf e.symm ≠ g :=
        fun hEq ↦ h (hEq ▸ (Finset.mem_filter.mp hg).2)
      simp [hne]

/-- The coboundary of `fundSide d` equals the edge indicator of `fundCycle d`. -/
private lemma sum_faceVec_fundSide_eq_one_iff {H T : SimpleGraph V}
    [Fintype H.Dart] [DecidableEq H.Dart] (h2 : H.IsVertexConnected 2) (M : PlanarMap H)
    (hTH : T ≤ H) (hT : T.IsTree) {d : H.Dart} (hnt : ¬ T.Adj d.fst d.snd)
    [Fintype (planarMapToCombMap M).Face]
    [DecidablePred (· ∈ fundSide h2 M hTH hT hnt)] (e : H.Dart) :
    (∑ g ∈ Finset.univ.filter (fun g ↦ g ∈ fundSide h2 M hTH hT hnt),
      (planarMapToCombMap M).faceVec g) ((planarMapToCombMap M).edgeOf e) =
      if s(e.fst, e.snd) ∈ (fundCycle hTH hT d).edges then (1 : ZMod 2) else 0 := by
  rw [sum_faceVec_edgeOf]
  have hsp := (fundSide_spec h2 M hTH hT hnt).2.2 e
  by_cases h1 : (planarMapToCombMap M).faceOf e ∈ fundSide h2 M hTH hT hnt <;>
    by_cases h2' : (planarMapToCombMap M).faceOf e.symm ∈ fundSide h2 M hTH hT hnt
  · have hno : s(e.fst, e.snd) ∉ (fundCycle hTH hT d).edges := fun h ↦ (hsp.mpr h).mp h1 h2'
    simp only [h1, h2', hno, ↓reduceIte]; decide
  · have hyes : s(e.fst, e.snd) ∈ (fundCycle hTH hT d).edges := hsp.mp ⟨fun _ ↦ h2', fun _ ↦ h1⟩
    simp only [h1, h2', hyes, ↓reduceIte, add_zero]
  · have hyes : s(e.fst, e.snd) ∈ (fundCycle hTH hT d).edges :=
      hsp.mp ⟨fun h ↦ absurd h h1, fun h ↦ absurd h2' h⟩
    simp only [h1, h2', hyes, ↓reduceIte, zero_add]
  · have hno : s(e.fst, e.snd) ∉ (fundCycle hTH hT d).edges :=
      fun h ↦ h1 ((hsp.mpr h).mpr h2')
    simp only [h1, h2', hno, ↓reduceIte, add_zero]

/-- Core `ZMod 2` inclusion lemma for Subcase 3: if `d₁` is a non-tree dart on the triangle face
`f = faceOf d` (with `d₁' = d₁.symm`), then `fundSide d₁' ⊆ fundSide d \ {f}`. -/
private lemma fundSide_child_subset {H T : SimpleGraph V}
    [Fintype H.Dart] [DecidableEq H.Dart] (h2 : H.IsVertexConnected 2) (M : PlanarMap H)
    (htri : ∀ e : H.Dart, (M.facePerm ^ 3) e = e)
    (hTH : T ≤ H) (hT : T.IsTree) {d : H.Dart} (hnt : ¬ T.Adj d.fst d.snd)
    {d₁ : H.Dart} (hd₁_face : (planarMapToCombMap M).faceOf d₁ = (planarMapToCombMap M).faceOf d)
    (hd₁_ne_edge : s(d₁.fst, d₁.snd) ≠ s(d.fst, d.snd))
    (hd₁_nt : ¬ T.Adj d₁.fst d₁.snd) :
    fundSide h2 M hTH hT (d := d₁.symm) (fun h ↦ hd₁_nt h.symm) ⊆
      fundSide h2 M hTH hT hnt \ {(planarMapToCombMap M).faceOf d} := by
  classical
  let CM := planarMapToCombMap M
  have _ : Finite CM.Face := Quotient.finite _
  have _ : Fintype CM.Face := Fintype.ofFinite _
  let Sd := fundSide h2 M hTH hT hnt
  let d₁' := d₁.symm
  have hd₁'_nt : ¬ T.Adj d₁'.fst d₁'.snd := fun h ↦ hd₁_nt h.symm
  let Sd₁ := fundSide h2 M hTH hT hd₁'_nt
  let f := CM.faceOf d
  have hsp_d := fundSide_spec h2 M hTH hT hnt
  have hsp_1 := fundSide_spec h2 M hTH hT hd₁'_nt
  have hf_not_Sd1 : f ∉ Sd₁ := by
    have h1 := hsp_1.1
    simpa [d₁', hd₁_face, f] using h1
  let U : Set CM.Face := Sd₁ \ Sd
  have hf_not_U : f ∉ U := fun h ↦ h.2 hsp_d.2.1
  have hd_not_C1 : s(d.fst, d.snd) ∉ (fundCycle hTH hT d₁').edges := by
    intro hmem
    rcases fundCycle_edges_subset hTH hT d₁' hmem with hEq | hTmem
    · apply hd₁_ne_edge
      have : s(d₁'.fst, d₁'.snd) = s(d₁.fst, d₁.snd) := by simp [d₁', Sym2.eq_swap]
      exact this.symm.trans hEq.symm
    · exact hnt hTmem
  have hg_not_Sd1 : CM.faceOf d.symm ∉ Sd₁ := by
    have hc := (hsp_1.2.2 d).not.mpr hd_not_C1
    have hfd_not : CM.faceOf d ∉ Sd₁ := hf_not_Sd1
    tauto
  have hC1_edge_or : ∀ e : H.Dart, s(e.fst, e.snd) ∈ (fundCycle hTH hT d₁').edges →
      s(e.fst, e.snd) ∉ (fundCycle hTH hT d).edges →
      CM.faceOf e ∈ Sd ∨ CM.faceOf e.symm ∈ Sd := by
    intro e heC1 heNotCd
    by_cases hEd1 : s(e.fst, e.snd) = s(d₁.fst, d₁.snd)
    · rw [Sym2.eq_iff] at hEd1
      rcases hEd1 with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · have : e = d₁ := Dart.ext _ _ (Prod.ext h1 h2')
        left; rw [this, hd₁_face]; exact hsp_d.2.1
      · have : e.symm = d₁ := Dart.ext _ _ (Prod.ext h2' h1)
        right; rw [this, hd₁_face]; exact hsp_d.2.1
    · have htri_info := triangle_face_darts h2 M htri d
      have hd1_cases := htri_info.2.2.2.2.2.2 d₁ hd₁_face
      have hendpoints : (d₁.fst ∈ (fundCycle hTH hT d).support ∧
          (d₁.snd ∈ (fundCycle hTH hT d).support ∨ d₁.snd ∈ fundInV h2 M hTH hT hnt)) ∨
          (d₁.snd ∈ (fundCycle hTH hT d).support ∧
          (d₁.fst ∈ (fundCycle hTH hT d).support ∨ d₁.fst ∈ fundInV h2 M hTH hT hnt)) := by
        have hmem_fst : d.fst ∈ (fundCycle hTH hT d).support :=
          SimpleGraph.Walk.start_mem_support _
        have hmem_snd : d.snd ∈ (fundCycle hTH hT d).support := by simp [fundCycle]
        have hmem_or_in : ∀ (w : V) (dw : H.Dart), dw.fst = w → CM.faceOf dw = f →
            w ∈ (fundCycle hTH hT d).support ∨ w ∈ fundInV h2 M hTH hT hnt :=
          fun w dw hdw hfw ↦ by
            by_cases hw : w ∈ (fundCycle hTH hT d).support
            · exact Or.inl hw
            · refine Or.inr ⟨hw, fun e' he' ↦ ?_⟩
              exact (faceOf_eq_side_of_not_mem_cycle h2 M hTH hT hnt hw hdw he').mp
                (hfw ▸ hsp_d.2.1)
        rcases hd1_cases with rfl | rfl | rfl
        · exact (hd₁_ne_edge rfl).elim
        · left
          refine ⟨htri_info.1 ▸ hmem_snd, hmem_or_in _ ((M.facePerm ^ 2) d) htri_info.2.1 ?_⟩
          change CM.faceOf (CM.φ (CM.φ d)) = f
          rw [CM.faceOf_φ, CM.faceOf_φ]
        · right
          have h2fst : ((M.facePerm ^ 2) d).snd = d.fst := htri_info.2.2.1
          refine ⟨h2fst.symm ▸ hmem_fst, hmem_or_in _ ((M.facePerm ^ 2) d) rfl ?_⟩
          change CM.faceOf (CM.φ (CM.φ d)) = f
          rw [CM.faceOf_φ, CM.faceOf_φ]
      -- If both endpoints of a tree path `p` lie on `C(d)`, all edges of `p` lie in `C(d)`.
      have hboth_C : ∀ {a b : V} (p : T.Walk a b), p.IsPath →
          a ∈ (fundCycle hTH hT d).support → b ∈ (fundCycle hTH hT d).support →
          s(e.fst, e.snd) ∈ p.edges → False := by
        intro a b p hp ha hb he_p
        let pCd := (hT.existsUnique_path d.snd d.fst).choose
        have hpCd : pCd.IsPath := (hT.existsUnique_path d.snd d.fst).choose_spec.1
        have hsupp_eq : ∀ x, x ∈ (fundCycle hTH hT d).support → x ∈ pCd.support := by
          intro x hx
          rw [fundCycle, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact pCd.end_mem_support
          · rw [SimpleGraph.Walk.support_map, List.mem_map] at hx'
            rcases hx' with ⟨y, hy, rfl⟩; exact hy
        obtain ⟨q, hq, hq_sub⟩ :=
          exists_subpath_of_mem_support pCd hpCd (hsupp_eq a ha) (hsupp_eq b hb)
        have hp_eq_q : p = q := (hT.existsUnique_path a b).unique hp hq
        have he_pCd : s(e.fst, e.snd) ∈ pCd.edges := hq_sub _ (hp_eq_q ▸ he_p)
        apply heNotCd
        rw [fundCycle, SimpleGraph.Walk.edges_cons, List.mem_cons]
        right
        rw [SimpleGraph.Walk.edges_map, List.mem_map]
        exact ⟨s(e.fst, e.snd), he_pCd, by simp⟩
      have hwalk_from_in : ∀ {x y : V} (r : T.Walk x y), r.IsPath →
          y ∈ (fundCycle hTH hT d).support → x ∈ fundInV h2 M hTH hT hnt →
          s(e.fst, e.snd) ∈ r.edges →
          e.fst ∈ fundInV h2 M hTH hT hnt ∨ e.snd ∈ fundInV h2 M hTH hT hnt := by
        intro x y r hr hyC hxIn he_r
        induction r with
        | nil => simp at he_r
        | @cons u v w huv r' ih =>
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he_r
          rcases he_r with hEq | he_r'
          · rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, _⟩ | ⟨_, h2'⟩
            · exact Or.inl (h1 ▸ hxIn)
            · exact Or.inr (h2' ▸ hxIn)
          · by_cases hvC : v ∈ (fundCycle hTH hT d).support
            · exact (hboth_C r'.reverse hr.of_cons.reverse hyC hvC
                (by rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]; exact he_r')).elim
            · have hvIn : v ∈ fundInV h2 M hTH hT hnt := by
                have hpart := fundInV_outV_props h2 M hTH hT hnt
                have hvu : v ∈ fundInV h2 M hTH hT hnt ∪ fundOutV h2 M hTH hT hnt := by
                  rw [hpart.2.1]; exact hvC
                exact hvu.resolve_right (fun hvOut ↦ hpart.2.2 hxIn hvOut (hTH huv))
              exact ih hr.of_cons hyC hvIn he_r'
      have htree_edge_in : ∀ {a b : V} (p : T.Walk a b), p.IsPath →
          a ∈ (fundCycle hTH hT d).support →
          (b ∈ (fundCycle hTH hT d).support ∨ b ∈ fundInV h2 M hTH hT hnt) →
          s(e.fst, e.snd) ∈ p.edges →
          e.fst ∈ fundInV h2 M hTH hT hnt ∨ e.snd ∈ fundInV h2 M hTH hT hnt := by
        intro a b p hp ha hb he_p
        rcases hb with hbC | hbIn
        · exact (hboth_C p hp ha hbC he_p).elim
        · exact hwalk_from_in p.reverse hp.reverse ha hbIn
            (by rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]; exact he_p)
      have he_p1 : s(e.fst, e.snd) ∈ ((hT.existsUnique_path d₁'.snd d₁'.fst).choose).edges := by
        rw [fundCycle, SimpleGraph.Walk.edges_cons, List.mem_cons] at heC1
        have hne1 : s(e.fst, e.snd) ≠ s(d₁'.fst, d₁'.snd) := by
          simpa [d₁', Sym2.eq_swap] using hEd1
        have hmem := heC1.resolve_left hne1
        rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
        rcases hmem with ⟨e', he', hEq⟩
        have hEq' : e' = s(e.fst, e.snd) := by simpa using hEq
        rwa [← hEq']
      have hpin : e.fst ∈ fundInV h2 M hTH hT hnt ∨ e.snd ∈ fundInV h2 M hTH hT hnt := by
        let p1 := (hT.existsUnique_path d₁'.snd d₁'.fst).choose
        have hp1 : p1.IsPath := (hT.existsUnique_path d₁'.snd d₁'.fst).choose_spec.1
        rcases hendpoints with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · exact htree_edge_in p1 hp1 h1 h2' he_p1
        · exact htree_edge_in p1.reverse hp1.reverse h1 h2'
            (by rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]; exact he_p1)
      rcases hpin with hin | hin
      · exact Or.inl (hin.2 e rfl)
      · exact Or.inr (hin.2 e.symm rfl)
  let zU : CM.Edge → ZMod 2 := ∑ h ∈ Finset.univ.filter (fun h ↦ h ∈ U), CM.faceVec h
  have hzU_ker : zU ∈ LinearMap.ker CM.boundaryMap :=
    Submodule.sum_mem _ (fun h _ ↦ CM.faceVec_mem_ker_boundaryMap h)
  have hzU_supp : ∀ e : H.Dart, zU (CM.edgeOf e) ≠ 0 →
      s(e.fst, e.snd) ∈ (fundCycle hTH hT d).edges ∧ s(e.fst, e.snd) ≠ s(d.fst, d.snd) := by
    intro e hnz
    have heval := sum_faceVec_edgeOf M U e
    have hdiff : CM.faceOf e ∈ U ↔ CM.faceOf e.symm ∉ U := by
      by_cases h1 : CM.faceOf e ∈ U <;> by_cases h2' : CM.faceOf e.symm ∈ U
      · exfalso; apply hnz
        rw [show zU (CM.edgeOf e) = _ from heval]
        dsimp only [CM] at h1 h2'
        simp only [h1, h2', ↓reduceIte]; decide
      · exact ⟨fun _ ↦ h2', fun _ ↦ h1⟩
      · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h2' h⟩
      · exfalso; apply hnz
        rw [show zU (CM.edgeOf e) = _ from heval]
        dsimp only [CM] at h1 h2'
        simp only [h1, h2', ↓reduceIte, add_zero]
    have hne_d : s(e.fst, e.snd) ≠ s(d.fst, d.snd) := by
      intro hEq
      have hnot1 : CM.faceOf e ∉ U := by
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · have : e = d := Dart.ext _ _ (Prod.ext h1 h2'); rw [this]; exact hf_not_U
        · have : e = d.symm := Dart.ext _ _ (Prod.ext h1 h2')
          rw [this]; exact fun h ↦ hg_not_Sd1 h.1
      have hnot2 : CM.faceOf e.symm ∉ U := by
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · have : e.symm = d.symm := Dart.ext _ _ (Prod.ext h2' h1)
          rw [this]; exact fun h ↦ hg_not_Sd1 h.1
        · have : e.symm = d := Dart.ext _ _ (Prod.ext h2' h1); rw [this]; exact hf_not_U
      exact hnot1 (hdiff.mpr hnot2)
    have hmem_Cd : s(e.fst, e.snd) ∈ (fundCycle hTH hT d).edges := by
      by_contra hnotCd
      have hsame_Sd : CM.faceOf e ∈ Sd ↔ CM.faceOf e.symm ∈ Sd := by
        have hc := (hsp_d.2.2 e).not.mpr hnotCd; tauto
      by_cases heSd : CM.faceOf e ∈ Sd
      · have he2Sd : CM.faceOf e.symm ∈ Sd := hsame_Sd.mp heSd
        have hnot1 : CM.faceOf e ∉ U := fun h ↦ h.2 heSd
        have hnot2 : CM.faceOf e.symm ∉ U := fun h ↦ h.2 he2Sd
        exact hnot1 (hdiff.mpr hnot2)
      · have he2Sd : CM.faceOf e.symm ∉ Sd := fun h ↦ heSd (hsame_Sd.mpr h)
        have hnotC1 : s(e.fst, e.snd) ∉ (fundCycle hTH hT d₁').edges := fun hC1 ↦
          (hC1_edge_or e hC1 hnotCd).elim heSd he2Sd
        have hsame_Sd1 : CM.faceOf e ∈ Sd₁ ↔ CM.faceOf e.symm ∈ Sd₁ := by
          have hc := (hsp_1.2.2 e).not.mpr hnotC1; tauto
        have hsame_U : CM.faceOf e ∈ U ↔ CM.faceOf e.symm ∈ U := by
          simp only [U, Set.mem_sdiff, heSd, he2Sd, not_false_eq_true, and_true]
          exact hsame_Sd1
        tauto
    exact ⟨hmem_Cd, hne_d⟩
  have hzU_zero : zU = 0 := by
    refine eq_zero_of_mem_ker_of_isAcyclic M
      (isAcyclic_cycle_erase (fundCycle_isCycle hTH hT hnt)
        (by rw [fundCycle, SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self)) hzU_ker ?_
    intro e hnz
    have h := hzU_supp e hnz
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨h, e.adj.ne⟩
  have hconn : CM.toSimpleGraph.Connected := by
    rw [planarMapToCombMap_toSimpleGraph]; exact h2.connected (by decide)
  have hlin := CM.linearIndependent_faceVec hconn f
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Fintype.linearIndependent_iff] at hlin
  let g : {x : CM.Face // x ≠ f} → ZMod 2 := fun x ↦ if x.1 ∈ U then 1 else 0
  have hg_zero : ∑ x : {x : CM.Face // x ≠ f}, g x •
      (⟨CM.faceVec x.1, CM.faceVec_mem_ker_boundaryMap x.1⟩ :
        LinearMap.ker CM.boundaryMap) = 0 := by
    apply Subtype.ext
    simp only [ZeroMemClass.coe_zero, Submodule.coe_sum, SetLike.val_smul]
    rw [← hzU_zero]
    dsimp only [zU, g]
    have h1 : ∑ x : {x : CM.Face // x ≠ f},
          (if x.1 ∈ U then (1 : ZMod 2) else 0) • CM.faceVec x.1 =
        ∑ x ∈ Finset.univ.filter (fun x : {x : CM.Face // x ≠ f} ↦ x.1 ∈ U),
          CM.faceVec x.1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun x _ ↦ ?_)
      by_cases hx : x.1 ∈ U <;> simp [hx]
    rw [h1]
    refine Finset.sum_bij (fun x _ ↦ x.1)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, fun hEq ↦ hf_not_U (hEq ▸ (Finset.mem_filter.mp hy).2)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  intro x hxSd1
  have hxSd : x ∈ Sd := by
    by_contra hxnotSd
    have hxU : x ∈ U := ⟨hxSd1, hxnotSd⟩
    have hxne : x ≠ f := fun hEq ↦ hf_not_U (hEq ▸ hxU)
    have h0 := hlin g hg_zero ⟨x, hxne⟩
    simp [g, hxU] at h0
  exact ⟨hxSd, fun hEq ↦ hf_not_Sd1 (by
    have h' : x = f := Set.mem_singleton_iff.mp hEq
    rwa [← h'])⟩

end FundamentalCycleDescent

/-- **Lipton–Tarjan Weighted Fundamental Cycle Separator Lemma**: for any finite Wagner-planar
graph `G` on `|V| ≥ 3` vertices, any spanning tree `T ≤ G`, and any vertex weights `wt : V → ℕ`
with `∀ v, wt v ≤ 1` and `3 ≤ ∑ v, wt v`, there exist `x, y : V` whose tree path `p_T(y, x)`
separates `V \ p_T(y, x).support` into two disjoint sets `V₁, V₂` with no cross-edges in `G` and
both of weight at most `2/3 * ∑ v, wt v`. -/
theorem exists_balanced_fundamental_cycle {V : Type*} [Fintype V] {G T : SimpleGraph V}
    (hcard : 3 ≤ Nat.card V) (hW : G.IsWagnerPlanar) (hTG : T ≤ G) (hT : T.IsTree)
    (wt : V → ℕ) (hwt1 : ∀ v, wt v ≤ 1) (hW3 : 3 ≤ ∑ v : V, wt v) :
    ∃ (x y : V) (V₁ V₂ : Set V),
      let pT := (hT.existsUnique_path y x).choose
      Disjoint V₁ V₂ ∧
        V₁ ∪ V₂ = {v : V | v ∈ pT.support}ᶜ ∧
        (∀ ⦃u v : V⦄, u ∈ V₁ → v ∈ V₂ → ¬ G.Adj u v) ∧
        3 * setWeight wt V₁ ≤ 2 * ∑ v : V, wt v ∧
        3 * setWeight wt V₂ ≤ 2 * ∑ v : V, wt v := by
  classical
  obtain ⟨H, M, hGH, h2, htri⟩ := exists_planarTriangulation hcard hW
  have hTH : T ≤ H := hTG.trans hGH
  let CM := planarMapToCombMap M
  have _ : Finite CM.Face := Quotient.finite _
  have _ : Fintype CM.Face := Fintype.ofFinite _
  let W : ℕ := ∑ v : V, wt v
  have hdescent : ∀ (k : ℕ) (d : H.Dart) (hnt : ¬ T.Adj d.fst d.snd),
      (fundSide h2 M hTH hT hnt).ncard ≤ k →
      2 * W < 3 * setWeight wt (fundInV h2 M hTH hT hnt) →
      ∃ (d' : H.Dart) (hnt' : ¬ T.Adj d'.fst d'.snd),
        3 * setWeight wt (fundInV h2 M hTH hT hnt') ≤ 2 * W ∧
        3 * setWeight wt (fundOutV h2 M hTH hT hnt') ≤ 2 * W := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro d hnt hk hheavy
      have hprops := fundInV_outV_props h2 M hTH hT hnt
      have hout_small : 3 * setWeight wt (fundOutV h2 M hTH hT hnt) < W := by
        have hsum : setWeight wt (fundInV h2 M hTH hT hnt) +
            setWeight wt (fundOutV h2 M hTH hT hnt) ≤ W := by
          rw [← setWeight_add_of_disjoint wt hprops.1]
          exact setWeight_le_total wt _
        omega
      let f := CM.faceOf d
      let d₁ := M.facePerm d
      let d₂ := (M.facePerm ^ 2) d
      have htri_d := triangle_face_darts h2 M htri d
      have hf1 : CM.faceOf d₁ = f := CM.faceOf_φ d
      have hf2 : CM.faceOf d₂ = f := by
        change CM.faceOf (CM.φ (CM.φ d)) = f; rw [CM.faceOf_φ, CM.faceOf_φ]
      have hsp_d := fundSide_spec h2 M hTH hT hnt
      have hf_in_Sd : f ∈ fundSide h2 M hTH hT hnt := hsp_d.2.1
      have hsubcase2 : ∀ (e_nt e_t : H.Dart),
          CM.faceOf e_nt = f → CM.faceOf e_t = f →
          s(e_nt.fst, e_nt.snd) ≠ s(d.fst, d.snd) →
          ¬ T.Adj e_nt.fst e_nt.snd → T.Adj e_t.fst e_t.snd →
          (∀ e : H.Dart, CM.faceOf e = f →
            s(e.fst, e.snd) = s(d.fst, d.snd) ∨
            s(e.fst, e.snd) = s(e_nt.fst, e_nt.snd) ∨
            s(e.fst, e.snd) = s(e_t.fst, e_t.snd)) →
          (∃ (u : V), ∀ e : H.Dart, CM.faceOf e = f →
            e.fst = e_nt.fst ∨ e.fst = e_nt.snd ∨ e.fst = u) →
          ∃ (d' : H.Dart) (hnt' : ¬ T.Adj d'.fst d'.snd),
            3 * setWeight wt (fundInV h2 M hTH hT hnt') ≤ 2 * W ∧
            3 * setWeight wt (fundOutV h2 M hTH hT hnt') ≤ 2 * W := by
        intro e_nt e_t hf_nt _ hne_d hnt_e ht_e h3edges ⟨u, hu3⟩
        let e' := e_nt.symm
        have he'_nt : ¬ T.Adj e'.fst e'.snd := fun h ↦ hnt_e h.symm
        have hside_eq : fundSide h2 M hTH hT he'_nt = fundSide h2 M hTH hT hnt \ {f} := by
          let z : CM.Edge → ZMod 2 :=
            (∑ g ∈ Finset.univ.filter (fun g ↦ g ∈ fundSide h2 M hTH hT hnt), CM.faceVec g) +
            CM.faceVec f +
            (∑ g ∈ Finset.univ.filter (fun g ↦ g ∈ fundSide h2 M hTH hT he'_nt), CM.faceVec g)
          have hz_ker : z ∈ LinearMap.ker CM.boundaryMap :=
            Submodule.add_mem _ (Submodule.add_mem _
              (Submodule.sum_mem _ (fun g _ ↦ CM.faceVec_mem_ker_boundaryMap g))
              (CM.faceVec_mem_ker_boundaryMap f))
              (Submodule.sum_mem _ (fun g _ ↦ CM.faceVec_mem_ker_boundaryMap g))
          have hz_zero : z = 0 := by
            refine eq_zero_of_mem_ker_of_isAcyclic M hT.isAcyclic hz_ker (fun e hnz ↦ ?_)
            by_contra hnotT
            apply hnz
            dsimp only [z, CM]
            simp only [Pi.add_apply]
            rw [sum_faceVec_fundSide_eq_one_iff, sum_faceVec_fundSide_eq_one_iff]
            have h1 : s(e.fst, e.snd) ∈ (fundCycle hTH hT d).edges ↔
                s(e.fst, e.snd) = s(d.fst, d.snd) :=
              ⟨fun hm ↦ (fundCycle_edges_subset hTH hT d hm).resolve_right hnotT,
               fun hEq ↦ by rw [hEq]; simp [fundCycle]⟩
            have h2' : s(e.fst, e.snd) ∈ (fundCycle hTH hT e').edges ↔
                s(e.fst, e.snd) = s(e_nt.fst, e_nt.snd) :=
              ⟨fun hm ↦ by
                 have := (fundCycle_edges_subset hTH hT e' hm).resolve_right hnotT
                 simpa [e', Sym2.eq_swap] using this,
               fun hEq ↦ by
                 rw [hEq, show s(e_nt.fst, e_nt.snd) = s(e'.fst, e'.snd) from by
                   simp [e', Sym2.eq_swap]]
                 simp [fundCycle]⟩
            have hfv : (planarMapToCombMap M).faceVec f ((planarMapToCombMap M).edgeOf e) =
                (if s(e.fst, e.snd) = s(d.fst, d.snd) then (1 : ZMod 2) else 0) +
                (if s(e.fst, e.snd) = s(e_nt.fst, e_nt.snd) then (1 : ZMod 2) else 0) := by
              rw [combMap_faceVec_apply]
              by_cases hf_e : CM.faceOf e = f
              · have hf_es : CM.faceOf e.symm ≠ f := fun h ↦
                  faceOf_ne_faceOf_symm h2 M e (hf_e.trans h.symm)
                have hor := h3edges e hf_e
                have hne_t : s(e.fst, e.snd) ≠ s(e_t.fst, e_t.snd) := fun hEq ↦
                  hnotT (by rw [← mem_edgeSet, hEq]; exact ht_e)
                rcases hor with heq | heq | heq
                · simp only [CM] at hf_e hf_es
                  simp only [hf_e, hf_es, heq, Ne.symm hne_d, ↓reduceIte, add_zero]
                · simp only [CM] at hf_e hf_es
                  simp only [hf_e, hf_es, heq, hne_d, ↓reduceIte, add_zero, zero_add]
                · exact (hne_t heq).elim
              · by_cases hf_es : CM.faceOf e.symm = f
                · have hor := h3edges e.symm hf_es
                  have hne_t : s(e.fst, e.snd) ≠ s(e_t.fst, e_t.snd) := fun hEq ↦
                    hnotT (by rw [← mem_edgeSet, hEq]; exact ht_e)
                  have hsw : s(e.symm.fst, e.symm.snd) = s(e.fst, e.snd) := Sym2.eq_swap
                  rw [hsw] at hor
                  rcases hor with heq | heq | heq
                  · simp only [CM] at hf_e hf_es
                    simp only [hf_e, hf_es, heq, Ne.symm hne_d, ↓reduceIte, zero_add, add_zero]
                  · simp only [CM] at hf_e hf_es
                    simp only [hf_e, hf_es, heq, hne_d, ↓reduceIte, zero_add]
                  · exact (hne_t heq).elim
                · have hne1 : s(e.fst, e.snd) ≠ s(d.fst, d.snd) := by
                    intro hEq; rw [Sym2.eq_iff] at hEq
                    rcases hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
                    · exact hf_e (congrArg CM.faceOf (Dart.ext _ _ (Prod.ext ha hb)))
                    · exact hf_es (congrArg CM.faceOf (Dart.ext _ _ (Prod.ext hb ha)))
                  have hne2 : s(e.fst, e.snd) ≠ s(e_nt.fst, e_nt.snd) := by
                    intro hEq; rw [Sym2.eq_iff] at hEq
                    rcases hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
                    · exact hf_e ((congrArg CM.faceOf (Dart.ext _ _ (Prod.ext ha hb))).trans hf_nt)
                    · exact hf_es ((congrArg CM.faceOf (Dart.ext _ _ (Prod.ext hb ha))).trans hf_nt)
                  simp only [CM] at hf_e hf_es
                  simp only [hf_e, hf_es, hne1, hne2, ↓reduceIte, add_zero]
            simp only [h1, h2', hfv]
            have hcancel : ∀ a b : ZMod 2, a + (a + b) + b = 0 := fun a b ↦ by
              rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
                rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide
            exact hcancel _ _
          symm
          refine fundSide_unique h2 M hTH hT he'_nt
            (by
              simp only [Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not]
              intro _; exact hf_nt) (fun e ↦ ?_)
          have hz_e := congrFun hz_zero (CM.edgeOf e)
          dsimp only [z, CM] at hz_e
          simp only [Pi.add_apply, Pi.zero_apply] at hz_e
          rw [sum_faceVec_edgeOf, combMap_faceVec_apply, sum_faceVec_fundSide_eq_one_iff] at hz_e
          have heq_f :
              (if CM.faceOf e ∈ fundSide h2 M hTH hT hnt \ {f} then (1 : ZMod 2) else 0) =
              (if CM.faceOf e ∈ fundSide h2 M hTH hT hnt then 1 else 0) +
              (if CM.faceOf e = f then 1 else 0) := by
            by_cases h1 : CM.faceOf e ∈ fundSide h2 M hTH hT hnt <;>
              by_cases h2' : CM.faceOf e = f
            · rw [h2'] at h1 ⊢
              simp only [Set.mem_sdiff, Set.mem_singleton_iff, h1, not_true_eq_false,
                and_false, ↓reduceIte]; decide
            · simp only [Set.mem_sdiff, Set.mem_singleton_iff, h1, h2', not_false_eq_true,
                and_true, ↓reduceIte, add_zero]
            · exact (h1 (h2'.symm ▸ hf_in_Sd)).elim
            · simp only [Set.mem_sdiff, Set.mem_singleton_iff, h1, h2', false_and, ↓reduceIte,
                add_zero]
          have heq_fs :
              (if CM.faceOf e.symm ∈ fundSide h2 M hTH hT hnt \ {f} then (1 : ZMod 2) else 0) =
              (if CM.faceOf e.symm ∈ fundSide h2 M hTH hT hnt then 1 else 0) +
              (if CM.faceOf e.symm = f then 1 else 0) := by
            by_cases h1 : CM.faceOf e.symm ∈ fundSide h2 M hTH hT hnt <;>
              by_cases h2' : CM.faceOf e.symm = f
            · rw [h2'] at h1 ⊢
              simp only [Set.mem_sdiff, Set.mem_singleton_iff, h1, not_true_eq_false,
                and_false, ↓reduceIte]; decide
            · simp only [Set.mem_sdiff, Set.mem_singleton_iff, h1, h2', not_false_eq_true,
                and_true, ↓reduceIte, add_zero]
            · exact (h1 (h2'.symm ▸ hf_in_Sd)).elim
            · simp only [Set.mem_sdiff, Set.mem_singleton_iff, h1, h2', false_and, ↓reduceIte,
                add_zero]
          have hsum_eq :
              (if CM.faceOf e ∈ fundSide h2 M hTH hT hnt \ {f} then (1 : ZMod 2) else 0) +
              (if CM.faceOf e.symm ∈ fundSide h2 M hTH hT hnt \ {f} then (1 : ZMod 2) else 0) =
              (if s(e.fst, e.snd) ∈ (fundCycle hTH hT e').edges then (1 : ZMod 2) else 0) := by
            have hadd0 : ∀ a b : ZMod 2, a + b = 0 → a = b := fun a b h ↦ by
              rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
                rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp_all
            refine hadd0 _ _ ?_
            rw [heq_f, heq_fs]
            have hrearr :
                ((if CM.faceOf e ∈ fundSide h2 M hTH hT hnt then (1 : ZMod 2) else 0) +
                    if CM.faceOf e = f then 1 else 0) +
                  ((if CM.faceOf e.symm ∈ fundSide h2 M hTH hT hnt then 1 else 0) +
                    if CM.faceOf e.symm = f then 1 else 0) +
                  (if s(e.fst, e.snd) ∈ (fundCycle hTH hT e').edges then 1 else 0) =
                ((if CM.faceOf e ∈ fundSide h2 M hTH hT hnt then 1 else 0) +
                    if CM.faceOf e.symm ∈ fundSide h2 M hTH hT hnt then 1 else 0) +
                  ((if CM.faceOf e = f then 1 else 0) +
                    if CM.faceOf e.symm = f then 1 else 0) +
                  (if s(e.fst, e.snd) ∈ (fundCycle hTH hT e').edges then 1 else 0) := by ring
            rw [hrearr]
            exact hz_e
          change ((CM.faceOf e ∈ fundSide h2 M hTH hT hnt \ {f} ↔
              CM.faceOf e.symm ∉ fundSide h2 M hTH hT hnt \ {f}) ↔
            s(e.fst, e.snd) ∈ (fundCycle hTH hT e').edges)
          by_cases h1 : CM.faceOf e ∈ fundSide h2 M hTH hT hnt \ {f} <;>
            by_cases h2' : CM.faceOf e.symm ∈ fundSide h2 M hTH hT hnt \ {f} <;>
            by_cases h3 : s(e.fst, e.snd) ∈ (fundCycle hTH hT e').edges <;>
            simp only [h1, h2', h3, ↓reduceIte, add_zero, zero_add] at hsum_eq ⊢
          all_goals revert hsum_eq; decide
        have hout_sub : fundOutV h2 M hTH hT he'_nt ⊆ insert u (fundOutV h2 M hTH hT hnt) := by
          intro v hvOut'
          by_cases hvu : v = u
          · exact Or.inl hvu
          · right
            have hv_ne1 : v ≠ e_nt.fst := fun hEq ↦
              hvOut'.1 (hEq ▸ fundCycle_snd_mem hTH hT e')
            have hv_ne2 : v ≠ e_nt.snd := fun hEq ↦
              hvOut'.1 (hEq ▸ fundCycle_fst_mem hTH hT e')
            have hv_notf : ∀ ed : H.Dart, ed.fst = v → CM.faceOf ed ≠ f := fun ed hed hfe ↦ by
              rcases hu3 ed hfe with h | h | h
              · exact hv_ne1 (hed.symm.trans h)
              · exact hv_ne2 (hed.symm.trans h)
              · exact hvu (hed.symm.trans h)
            have hv_notSd : ∀ ed : H.Dart, ed.fst = v →
                CM.faceOf ed ∉ fundSide h2 M hTH hT hnt := by
              intro ed hed hin
              have hnot' := hvOut'.2 ed hed
              rw [hside_eq] at hnot'
              exact hnot' ⟨hin, hv_notf ed hed⟩
            have hv_notCd : v ∉ (fundCycle hTH hT d).support := by
              intro hvC
              have hsp_rev := exists_dart_notMem_fundSide_of_mem_cycle h2 M hTH hT (d := d.symm)
                (fun h ↦ hnt h.symm) ((fundCycle_symm_support_eq hTH hT d v).mpr hvC)
              obtain ⟨ed, hed, hnot⟩ := hsp_rev
              rw [fundSide_symm, Set.mem_compl_iff, not_not] at hnot
              exact hv_notSd ed hed hnot
            exact ⟨hv_notCd, hv_notSd⟩
        have hout'_le : 3 * setWeight wt (fundOutV h2 M hTH hT he'_nt) ≤ 2 * W := by
          have h1 := (setWeight_mono hout_sub).trans (setWeight_insert_le wt _ u)
          have h2' := hwt1 u
          omega
        by_cases hwin : 3 * setWeight wt (fundInV h2 M hTH hT he'_nt) ≤ 2 * W
        · exact ⟨e', he'_nt, hwin, hout'_le⟩
        · have hlt : (fundSide h2 M hTH hT he'_nt).ncard < k := by
            rw [hside_eq]
            have hss : fundSide h2 M hTH hT hnt \ {f} ⊂ fundSide h2 M hTH hT hnt :=
              Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, fun hEq ↦ by
                have : f ∈ fundSide h2 M hTH hT hnt \ {f} := hEq.symm ▸ hf_in_Sd
                exact this.2 rfl⟩
            exact (Set.ncard_lt_ncard hss (Set.toFinite _)).trans_le hk
          exact ih _ hlt e' he'_nt le_rfl (by omega)
      have hne_d1 : s(d₁.fst, d₁.snd) ≠ s(d.fst, d.snd) := by
        intro hEq; rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, _⟩ | ⟨_, h2'⟩
        · exact htri_d.2.2.2.1 h1.symm
        · exact htri_d.2.2.2.2.1 (h2'.symm.trans htri_d.2.1.symm)
      have hne_d2 : s(d₂.fst, d₂.snd) ≠ s(d.fst, d.snd) := by
        intro hEq; rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact htri_d.2.2.2.2.1 h1.symm
        · exact htri_d.2.2.2.2.2.1 (htri_d.1.trans h1.symm)
      have h3e : ∀ e : H.Dart, CM.faceOf e = f →
          s(e.fst, e.snd) = s(d.fst, d.snd) ∨
          s(e.fst, e.snd) = s(d₁.fst, d₁.snd) ∨
          s(e.fst, e.snd) = s(d₂.fst, d₂.snd) := fun e he ↦ by
        rcases htri_d.2.2.2.2.2.2 e he with h | h | h <;> rw [h]
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      by_cases ht1 : T.Adj d₁.fst d₁.snd
      · by_cases ht2 : T.Adj d₂.fst d₂.snd
        · exfalso
          have h1adj : T.Adj d.snd d₁.snd := htri_d.1 ▸ ht1
          have h2adj : T.Adj d₁.snd d.fst := htri_d.2.1 ▸ htri_d.2.2.1 ▸ ht2
          have hTpath_eq : (hT.existsUnique_path d.snd d.fst).choose =
              SimpleGraph.Walk.cons h1adj (SimpleGraph.Walk.cons h2adj .nil) := by
            symm
            refine (hT.existsUnique_path d.snd d.fst).choose_spec.2 _ ?_
            refine SimpleGraph.Walk.IsPath.cons
              (SimpleGraph.Walk.IsPath.cons .nil (by simp [h2adj.ne])) ?_
            simp [h1adj.ne, d.adj.ne.symm]
          have hSd_eq : fundSide h2 M hTH hT hnt = {f} := by
            symm
            refine fundSide_unique h2 M hTH hT hnt
              (fun hEq ↦ faceOf_ne_faceOf_symm h2 M d hEq.symm) (fun e ↦ ?_)
            have hedges : (fundCycle hTH hT d).edges =
                [s(d.fst, d.snd), s(d₁.fst, d₁.snd), s(d₂.fst, d₂.snd)] := by
              rw [fundCycle, hTpath_eq]
              dsimp only [SimpleGraph.Walk.map, SimpleGraph.Hom.ofLE_apply,
                SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
              rw [htri_d.1, ← htri_d.2.1, ← htri_d.2.2.1]
            rw [hedges]
            simp only [Set.mem_singleton_iff, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · intro hcross
              have hmem : CM.faceOf e = f ∨ CM.faceOf e.symm = f := by
                by_cases h1 : CM.faceOf e = f
                · exact Or.inl h1
                · exact Or.inr (by_contra fun h2' ↦ h1 (hcross.mpr h2'))
              rcases hmem with h1 | h2'
              · exact h3e e h1
              · have := h3e e.symm h2'; simpa [Sym2.eq_swap] using this
            · intro hor
              have hmem : CM.faceOf e = f ∨ CM.faceOf e.symm = f := by
                rcases hor with hEq | hEq | hEq <;> rw [Sym2.eq_iff] at hEq
                · rcases hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
                  · exact Or.inl (congrArg CM.faceOf (Dart.ext _ _ (Prod.ext ha hb)))
                  · exact Or.inr (congrArg CM.faceOf (Dart.ext _ _ (Prod.ext hb ha)))
                · rcases hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
                  · exact Or.inl ((congrArg CM.faceOf (Dart.ext _ _ (Prod.ext ha hb))).trans hf1)
                  · exact Or.inr ((congrArg CM.faceOf (Dart.ext _ _ (Prod.ext hb ha))).trans hf1)
                · rcases hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
                  · exact Or.inl ((congrArg CM.faceOf (Dart.ext _ _ (Prod.ext ha hb))).trans hf2)
                  · exact Or.inr ((congrArg CM.faceOf (Dart.ext _ _ (Prod.ext hb ha))).trans hf2)
              rcases hmem with h1 | h2'
              · exact ⟨fun _ h2' ↦ faceOf_ne_faceOf_symm h2 M e (h1.trans h2'.symm), fun _ ↦ h1⟩
              · exact ⟨fun h1 _ ↦ faceOf_ne_faceOf_symm h2 M e (h1.trans h2'.symm),
                  fun h ↦ absurd h2' h⟩
          have hInV_empty : fundInV h2 M hTH hT hnt = ∅ := by
            ext v; simp only [Set.mem_empty_iff_false, iff_false]
            intro hvIn
            obtain ⟨e, he⟩ := exists_dart_of_twoConnected h2 v
            have hfe : CM.faceOf e = f := by have := hvIn.2 e he; rwa [hSd_eq] at this
            rcases htri_d.2.2.2.2.2.2 e hfe with heq | heq | heq
            · exact hvIn.1 ((heq ▸ he) ▸ fundCycle_fst_mem hTH hT d)
            · exact hvIn.1 ((heq ▸ he) ▸ htri_d.1.symm ▸ fundCycle_snd_mem hTH hT d)
            · exact hvIn.1 (by
                rw [← he, heq, htri_d.2.1, fundCycle, hTpath_eq]
                simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_map,
                  List.mem_cons, List.mem_map]
                exact Or.inr ⟨d₁.snd, Or.inr (Or.inl rfl), rfl⟩)
          rw [hInV_empty] at hheavy
          simp [setWeight] at hheavy
        · exact hsubcase2 d₂ d₁ hf2 hf1 hne_d2 ht2 ht1
            (fun e he ↦ by
              rcases h3e e he with h | h | h
              exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)])
            ⟨d.snd, fun e he ↦ by
              rcases htri_d.2.2.2.2.2.2 e he with rfl | rfl | rfl
              · exact Or.inr (Or.inl htri_d.2.2.1.symm)
              · exact Or.inr (Or.inr htri_d.1)
              · exact Or.inl rfl⟩
      · by_cases ht2 : T.Adj d₂.fst d₂.snd
        · exact hsubcase2 d₁ d₂ hf1 hf2 hne_d1 ht1 ht2 h3e
            ⟨d.fst, fun e he ↦ by
              rcases htri_d.2.2.2.2.2.2 e he with rfl | rfl | rfl
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inl htri_d.2.1)⟩
        · let d₁' := d₁.symm
          let d₂' := d₂.symm
          have hd₁'_nt : ¬ T.Adj d₁'.fst d₁'.snd := fun h ↦ ht1 h.symm
          have hd₂'_nt : ¬ T.Adj d₂'.fst d₂'.snd := fun h ↦ ht2 h.symm
          have hsub1 := fundSide_child_subset h2 M htri hTH hT hnt hf1 hne_d1 ht1
          have hsub2 := fundSide_child_subset h2 M htri hTH hT hnt hf2 hne_d2 ht2
          have hunion_sides :
              fundSide h2 M hTH hT hd₁'_nt ∪ fundSide h2 M hTH hT hd₂'_nt =
                fundSide h2 M hTH hT hnt \ {f} := by
            let z : CM.Edge → ZMod 2 :=
              (∑ g ∈ Finset.univ.filter (fun g ↦ g ∈ fundSide h2 M hTH hT hnt), CM.faceVec g) +
              CM.faceVec f +
              (∑ g ∈ Finset.univ.filter (fun g ↦ g ∈ fundSide h2 M hTH hT hd₁'_nt), CM.faceVec g) +
              (∑ g ∈ Finset.univ.filter (fun g ↦ g ∈ fundSide h2 M hTH hT hd₂'_nt), CM.faceVec g)
            have hz_ker : z ∈ LinearMap.ker CM.boundaryMap :=
              Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
                (Submodule.sum_mem _ (fun g _ ↦ CM.faceVec_mem_ker_boundaryMap g))
                (CM.faceVec_mem_ker_boundaryMap f))
                (Submodule.sum_mem _ (fun g _ ↦ CM.faceVec_mem_ker_boundaryMap g)))
                (Submodule.sum_mem _ (fun g _ ↦ CM.faceVec_mem_ker_boundaryMap g))
            have hne12 : s(d₁.fst, d₁.snd) ≠ s(d₂.fst, d₂.snd) := by
              intro hEq; rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact htri_d.2.2.2.2.2.1 h1
              · exact htri_d.2.2.2.1 (htri_d.2.2.1.symm.trans h1.symm)
            have hz_zero : z = 0 := by
              refine eq_zero_of_mem_ker_of_isAcyclic M hT.isAcyclic hz_ker (fun e hnz ↦ ?_)
              by_contra hnotT
              apply hnz
              dsimp only [z, CM]
              simp only [Pi.add_apply]
              rw [sum_faceVec_fundSide_eq_one_iff, sum_faceVec_fundSide_eq_one_iff,
                sum_faceVec_fundSide_eq_one_iff]
              have h0 : s(e.fst, e.snd) ∈ (fundCycle hTH hT d).edges ↔
                  s(e.fst, e.snd) = s(d.fst, d.snd) :=
                ⟨fun hm ↦ (fundCycle_edges_subset hTH hT d hm).resolve_right hnotT,
                 fun hEq ↦ by rw [hEq]; simp [fundCycle]⟩
              have h1 : s(e.fst, e.snd) ∈ (fundCycle hTH hT d₁').edges ↔
                  s(e.fst, e.snd) = s(d₁.fst, d₁.snd) :=
                ⟨fun hm ↦ by
                   have := (fundCycle_edges_subset hTH hT d₁' hm).resolve_right hnotT
                   simpa [d₁', Sym2.eq_swap] using this,
                 fun hEq ↦ by
                   rw [hEq, show s(d₁.fst, d₁.snd) = s(d₁'.fst, d₁'.snd) from by
                     simp [d₁', Sym2.eq_swap]]
                   simp [fundCycle]⟩
              have h2' : s(e.fst, e.snd) ∈ (fundCycle hTH hT d₂').edges ↔
                  s(e.fst, e.snd) = s(d₂.fst, d₂.snd) :=
                ⟨fun hm ↦ by
                   have := (fundCycle_edges_subset hTH hT d₂' hm).resolve_right hnotT
                   simpa [d₂', Sym2.eq_swap] using this,
                 fun hEq ↦ by
                   rw [hEq, show s(d₂.fst, d₂.snd) = s(d₂'.fst, d₂'.snd) from by
                     simp [d₂', Sym2.eq_swap]]
                   simp [fundCycle]⟩
              have hfv : (planarMapToCombMap M).faceVec f ((planarMapToCombMap M).edgeOf e) =
                  (if s(e.fst, e.snd) = s(d.fst, d.snd) then (1 : ZMod 2) else 0) +
                  (if s(e.fst, e.snd) = s(d₁.fst, d₁.snd) then (1 : ZMod 2) else 0) +
                  (if s(e.fst, e.snd) = s(d₂.fst, d₂.snd) then (1 : ZMod 2) else 0) := by
                rw [combMap_faceVec_apply]
                by_cases hf_e : CM.faceOf e = f
                · have hf_es : CM.faceOf e.symm ≠ f := fun h ↦
                    faceOf_ne_faceOf_symm h2 M e (hf_e.trans h.symm)
                  rcases h3e e hf_e with heq | heq | heq
                  · simp only [CM] at hf_e hf_es
                    simp only [hf_e, hf_es, heq, Ne.symm hne_d1, Ne.symm hne_d2, ↓reduceIte,
                      add_zero]
                  · simp only [CM] at hf_e hf_es
                    simp only [hf_e, hf_es, heq, hne_d1, hne12, ↓reduceIte, add_zero, zero_add]
                  · simp only [CM] at hf_e hf_es
                    simp only [hf_e, hf_es, heq, hne_d2, Ne.symm hne12, ↓reduceIte, add_zero,
                      zero_add]
                · by_cases hf_es : CM.faceOf e.symm = f
                  · have hor := h3e e.symm hf_es
                    rw [show s(e.symm.fst, e.symm.snd) = s(e.fst, e.snd) from Sym2.eq_swap] at hor
                    rcases hor with heq | heq | heq
                    · simp only [CM] at hf_e hf_es
                      simp only [hf_e, hf_es, heq, Ne.symm hne_d1, Ne.symm hne_d2, ↓reduceIte,
                        add_zero, zero_add]
                    · simp only [CM] at hf_e hf_es
                      simp only [hf_e, hf_es, heq, hne_d1, hne12, ↓reduceIte, add_zero, zero_add]
                    · simp only [CM] at hf_e hf_es
                      simp only [hf_e, hf_es, heq, hne_d2, Ne.symm hne12, ↓reduceIte, zero_add]
                  · have hn0 : s(e.fst, e.snd) ≠ s(d.fst, d.snd) := by
                      intro hEq; rw [Sym2.eq_iff] at hEq
                      rcases hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
                      · exact hf_e (congrArg CM.faceOf (Dart.ext _ _ (Prod.ext ha hb)))
                      · exact hf_es (congrArg CM.faceOf (Dart.ext _ _ (Prod.ext hb ha)))
                    have hn1 : s(e.fst, e.snd) ≠ s(d₁.fst, d₁.snd) := by
                      intro hEq; rw [Sym2.eq_iff] at hEq
                      rcases hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
                      · exact hf_e ((congrArg CM.faceOf (Dart.ext _ _ (Prod.ext ha hb))).trans hf1)
                      · exact hf_es ((congrArg CM.faceOf (Dart.ext _ _ (Prod.ext hb ha))).trans hf1)
                    have hn2 : s(e.fst, e.snd) ≠ s(d₂.fst, d₂.snd) := by
                      intro hEq; rw [Sym2.eq_iff] at hEq
                      rcases hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
                      · exact hf_e ((congrArg CM.faceOf (Dart.ext _ _ (Prod.ext ha hb))).trans hf2)
                      · exact hf_es ((congrArg CM.faceOf (Dart.ext _ _ (Prod.ext hb ha))).trans hf2)
                    simp only [CM] at hf_e hf_es
                    simp only [hf_e, hf_es, hn0, hn1, hn2, ↓reduceIte, add_zero]
              simp only [h0, h1, h2', hfv]
              have hcancel : ∀ a b c : ZMod 2, a + (a + b + c) + b + c = 0 := fun a b c ↦ by
                rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
                  rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
                  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> decide
              exact hcancel _ _ _
            have hconn : CM.toSimpleGraph.Connected := by
              rw [planarMapToCombMap_toSimpleGraph]; exact h2.connected (by decide)
            have hlin := CM.linearIndependent_faceVec hconn f
            have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
            rw [Fintype.linearIndependent_iff] at hlin
            let coeff : {x : CM.Face // x ≠ f} → ZMod 2 := fun x ↦
              (if x.1 ∈ fundSide h2 M hTH hT hnt then 1 else 0) +
              (if x.1 ∈ fundSide h2 M hTH hT hd₁'_nt then 1 else 0) +
              (if x.1 ∈ fundSide h2 M hTH hT hd₂'_nt then 1 else 0)
            have hsum_coeff : ∑ x : {x : CM.Face // x ≠ f}, coeff x •
                (⟨CM.faceVec x.1, CM.faceVec_mem_ker_boundaryMap x.1⟩ :
                  LinearMap.ker CM.boundaryMap) = 0 := by
              apply Subtype.ext
              simp only [ZeroMemClass.coe_zero, Submodule.coe_sum, SetLike.val_smul]
              rw [← hz_zero]
              dsimp only [z, coeff]
              have hsplit : ∀ (S : Set CM.Face),
                  (∑ g ∈ Finset.univ.filter (fun g ↦ g ∈ S), CM.faceVec g) =
                    (if f ∈ S then CM.faceVec f else 0) +
                      ∑ x : {x : CM.Face // x ≠ f},
                        (if x.1 ∈ S then (1 : ZMod 2) else 0) • CM.faceVec x.1 := fun S ↦ by
                have hfull : (∑ g ∈ Finset.univ.filter (fun g ↦ g ∈ S), CM.faceVec g) =
                    ∑ g : CM.Face, (if g ∈ S then (1 : ZMod 2) else 0) • CM.faceVec g := by
                  rw [Finset.sum_filter]
                  exact Finset.sum_congr rfl (fun g _ ↦ by by_cases hg : g ∈ S <;> simp [hg])
                rw [hfull, ← Finset.add_sum_erase _ _ (Finset.mem_univ f)]
                congr 1
                · by_cases hfS : f ∈ S <;> simp [hfS]
                · refine Finset.sum_bij (fun g hg ↦ ⟨g, (Finset.mem_erase.mp hg).1⟩)
                    (fun _ _ ↦ Finset.mem_univ _)
                    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                    (fun x _ ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, rfl⟩)
                    (fun _ _ ↦ rfl)
              rw [hsplit (fundSide h2 M hTH hT hnt), hsplit (fundSide h2 M hTH hT hd₁'_nt),
                hsplit (fundSide h2 M hTH hT hd₂'_nt)]
              have hf1_out : f ∉ fundSide h2 M hTH hT hd₁'_nt := fun h ↦ (hsub1 h).2 rfl
              have hf2_out : f ∉ fundSide h2 M hTH hT hd₂'_nt := fun h ↦ (hsub2 h).2 rfl
              simp only [hf_in_Sd, hf1_out, hf2_out, ↓reduceIte, zero_add]
              ext e
              simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_smul,
                Finset.sum_add_distrib]
              have hff : CM.faceVec f e + CM.faceVec f e = 0 := by
                rcases zmod2_eq_zero_or_one (CM.faceVec f e) with h | h <;> rw [h] <;> decide
              have hrearr :
                  (CM.faceVec f e + ∑ x : {x : CM.Face // x ≠ f},
                      (if x.1 ∈ fundSide h2 M hTH hT hnt then (1 : ZMod 2) else 0) *
                        CM.faceVec x.1 e) +
                    CM.faceVec f e +
                    (∑ x : {x : CM.Face // x ≠ f},
                      (if x.1 ∈ fundSide h2 M hTH hT hd₁'_nt then 1 else 0) * CM.faceVec x.1 e) +
                    (∑ x : {x : CM.Face // x ≠ f},
                      (if x.1 ∈ fundSide h2 M hTH hT hd₂'_nt then 1 else 0) * CM.faceVec x.1 e) =
                  (CM.faceVec f e + CM.faceVec f e) +
                    ((∑ x : {x : CM.Face // x ≠ f},
                      (if x.1 ∈ fundSide h2 M hTH hT hnt then 1 else 0) * CM.faceVec x.1 e) +
                    (∑ x : {x : CM.Face // x ≠ f},
                      (if x.1 ∈ fundSide h2 M hTH hT hd₁'_nt then 1 else 0) * CM.faceVec x.1 e) +
                    (∑ x : {x : CM.Face // x ≠ f},
                      (if x.1 ∈ fundSide h2 M hTH hT hd₂'_nt then 1 else 0) * CM.faceVec x.1 e)) :=
                by ring
              rw [hrearr, hff, zero_add]
            ext g
            constructor
            · rintro (hg | hg); exacts [hsub1 hg, hsub2 hg]
            · rintro ⟨hgSd, hgne⟩
              have hc0 := hlin coeff hsum_coeff ⟨g, hgne⟩
              dsimp only [coeff] at hc0
              by_cases h1 : g ∈ fundSide h2 M hTH hT hd₁'_nt
              · exact Or.inl h1
              · by_cases h2' : g ∈ fundSide h2 M hTH hT hd₂'_nt
                · exact Or.inr h2'
                · simp [hgSd, h1, h2'] at hc0
          by_cases hheavy1 : 2 * W < 3 * setWeight wt (fundInV h2 M hTH hT hd₁'_nt)
          · have hlt : (fundSide h2 M hTH hT hd₁'_nt).ncard < k := by
              have hss : fundSide h2 M hTH hT hd₁'_nt ⊂ fundSide h2 M hTH hT hnt :=
                Set.ssubset_iff_subset_ne.mpr ⟨hsub1.trans Set.sdiff_subset, fun hEq ↦
                  (hsub1 (hEq.symm ▸ hf_in_Sd)).2 rfl⟩
              exact (Set.ncard_lt_ncard hss (Set.toFinite _)).trans_le hk
            exact ih _ hlt d₁' hd₁'_nt le_rfl hheavy1
          · by_cases hheavy2 : 2 * W < 3 * setWeight wt (fundInV h2 M hTH hT hd₂'_nt)
            · have hlt : (fundSide h2 M hTH hT hd₂'_nt).ncard < k := by
                have hss : fundSide h2 M hTH hT hd₂'_nt ⊂ fundSide h2 M hTH hT hnt :=
                  Set.ssubset_iff_subset_ne.mpr ⟨hsub2.trans Set.sdiff_subset, fun hEq ↦
                    (hsub2 (hEq.symm ▸ hf_in_Sd)).2 rfl⟩
                exact (Set.ncard_lt_ncard hss (Set.toFinite _)).trans_le hk
              exact ih _ hlt d₂' hd₂'_nt le_rfl hheavy2
            · have hinter_sub :
                  fundOutV h2 M hTH hT hd₁'_nt ∩ fundOutV h2 M hTH hT hd₂'_nt ⊆
                    fundOutV h2 M hTH hT hnt := by
                rintro v ⟨hv1, hv2⟩
                have hv_notf : ∀ ed : H.Dart, ed.fst = v → CM.faceOf ed ≠ f := fun ed hed hfe ↦ by
                  rcases htri_d.2.2.2.2.2.2 ed hfe with rfl | rfl | rfl
                  · exact hv2.1 (hed ▸ htri_d.2.2.1.symm ▸ fundCycle_fst_mem hTH hT d₂')
                  · exact hv1.1 (hed ▸ fundCycle_snd_mem hTH hT d₁')
                  · exact hv2.1 (hed ▸ fundCycle_snd_mem hTH hT d₂')
                have hv_notSd : ∀ ed : H.Dart, ed.fst = v →
                    CM.faceOf ed ∉ fundSide h2 M hTH hT hnt := by
                  intro ed hed hin
                  have hin' : CM.faceOf ed ∈ fundSide h2 M hTH hT hnt \ {f} :=
                    ⟨hin, hv_notf ed hed⟩
                  rw [← hunion_sides] at hin'
                  exact hin'.elim (hv1.2 ed hed) (hv2.2 ed hed)
                have hv_notCd : v ∉ (fundCycle hTH hT d).support := by
                  intro hvC
                  obtain ⟨ed, hed, hnot⟩ := exists_dart_notMem_fundSide_of_mem_cycle h2 M hTH hT
                    (d := d.symm) (fun h ↦ hnt h.symm)
                    ((fundCycle_symm_support_eq hTH hT d v).mpr hvC)
                  rw [fundSide_symm, Set.mem_compl_iff, not_not] at hnot
                  exact hv_notSd ed hed hnot
                exact ⟨hv_notCd, hv_notSd⟩
              have hsum_out : setWeight wt (fundOutV h2 M hTH hT hd₁'_nt) +
                  setWeight wt (fundOutV h2 M hTH hT hd₂'_nt) ≤
                  W + setWeight wt (fundOutV h2 M hTH hT hnt) := by
                rw [← setWeight_union_add_inter]
                exact Nat.add_le_add (setWeight_le_total wt _) (setWeight_mono hinter_sub)
              by_cases hout1 : 3 * setWeight wt (fundOutV h2 M hTH hT hd₁'_nt) ≤ 2 * W
              · exact ⟨d₁', hd₁'_nt, by omega, hout1⟩
              · exact ⟨d₂', hd₂'_nt, by omega, by omega⟩
  have hex_nt : ∃ d₀ : H.Dart, ¬ T.Adj d₀.fst d₀.snd := by
    by_contra hall
    push Not at hall
    have hHT : H ≤ T := fun u v huv ↦ hall ⟨(u, v), huv⟩
    have hH_acyc : H.IsAcyclic := fun _ p hp ↦
      hT.isAcyclic (p.map (SimpleGraph.Hom.ofLE hHT)) (hp.map Function.injective_id)
    obtain ⟨v₀⟩ := (h2.connected (by decide)).nonempty
    obtain ⟨d₀, hd₀⟩ := exists_dart_of_twoConnected h2 v₀
    let lens : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter
      (fun k ↦ ∃ (a b : V) (p : H.Walk a b), p.IsPath ∧ p.length = k)
    have hlen_le : ∀ (a b : V) (p : H.Walk a b), p.IsPath → p.length ≤ Fintype.card V :=
      fun a b p hp ↦ by
        have hle := hp.support_nodup.length_le_card
        rw [SimpleGraph.Walk.length_support] at hle; omega
    have h1_mem : 1 ∈ lens := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (by
        have := hlen_le d₀.fst d₀.snd (SimpleGraph.Walk.cons d₀.adj .nil)
          (SimpleGraph.Walk.IsPath.cons .nil (by simp [d₀.adj.ne]))
        simpa using this)),
      d₀.fst, d₀.snd, SimpleGraph.Walk.cons d₀.adj .nil,
      SimpleGraph.Walk.IsPath.cons .nil (by simp [d₀.adj.ne]), rfl⟩
    let kMax := lens.max' ⟨1, h1_mem⟩
    have hkMax_ge1 : 1 ≤ kMax := Finset.le_max' lens 1 h1_mem
    obtain ⟨a, b, p, hp, hplen⟩ := (Finset.mem_filter.mp (Finset.max'_mem lens ⟨1, h1_mem⟩)).2
    have hrev_len : p.reverse.length = kMax := by
      rw [SimpleGraph.Walk.length_reverse]; exact hplen
    cases hrev : p.reverse with
    | nil => rw [hrev] at hrev_len; simp at hrev_len; omega
    | @cons _ prev _ hbp q =>
      have hdeg : 2 ≤ H.degree b := h2.two_le_degree_of_two b
      have hcard_nb : 1 < (H.neighborFinset b).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
      obtain ⟨c₁, c₂, hc1, hc2, hcne⟩ := Finset.one_lt_card_iff.mp hcard_nb
      obtain ⟨c, hc_mem, hc_ne⟩ : ∃ c ∈ H.neighborFinset b, c ≠ prev :=
        if h : c₁ = prev then ⟨c₂, hc2, fun h2' ↦ hcne (h.trans h2'.symm)⟩ else ⟨c₁, hc1, h⟩
      have hbc : H.Adj b c := (H.mem_neighborFinset b c).mp hc_mem
      have hrev_path : (SimpleGraph.Walk.cons hbp q).IsPath := hrev ▸ hp.reverse
      by_cases hc_supp : c ∈ (SimpleGraph.Walk.cons hbp q).support
      · have hc_q : c ∈ q.support := by
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hc_supp
          exact hc_supp.resolve_left hbc.ne.symm
        let seg := q.takeUntil c hc_q
        have hseg_path : seg.IsPath := hrev_path.of_cons.takeUntil hc_q
        have hb_not_seg : b ∉ seg.support := fun hb ↦
          (List.nodup_cons.mp hrev_path.support_nodup).1
            (SimpleGraph.Walk.support_takeUntil_subset_support q hc_q hb)
        let cyc : H.Walk b b := SimpleGraph.Walk.cons hbp (seg.concat hbc.symm)
        have hcyc_ne : cyc ≠ .nil := by simp [cyc]
        have hcyc_tail : cyc.support.tail.Nodup := by
          change (seg.concat hbc.symm).support.Nodup
          rw [SimpleGraph.Walk.support_concat, List.nodup_append]
          refine ⟨hseg_path.support_nodup, List.nodup_singleton b, fun x hx y hy hxy ↦ ?_⟩
          rw [List.mem_singleton] at hy; subst hy; subst hxy; exact hb_not_seg hx
        have hcyc_edge : ¬ s(b, prev) ∈ (seg.concat hbc.symm).edges := by
          intro hmem
          rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
            List.mem_singleton] at hmem
          rcases hmem with hs | hEq
          · exact hb_not_seg (SimpleGraph.Walk.fst_mem_support_of_mem_edges seg hs)
          · rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hbc.ne h1
            · exact hc_ne h2.symm
        have hcyc_trail : cyc.IsTrail := by
          rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons]
          refine ⟨hcyc_edge, ?_⟩
          rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.nodup_append]
          refine ⟨hseg_path.isTrail.edges_nodup, List.nodup_singleton _,
            fun e he e' he' hEq ↦ ?_⟩
          rw [List.mem_singleton] at he'; subst he'; subst hEq
          exact hb_not_seg (SimpleGraph.Walk.snd_mem_support_of_mem_edges seg he)
        exact hH_acyc cyc ⟨⟨hcyc_trail, hcyc_ne⟩, hcyc_tail⟩
      · let p' : H.Walk c a := SimpleGraph.Walk.cons hbc.symm (SimpleGraph.Walk.cons hbp q)
        have hp' : p'.IsPath := SimpleGraph.Walk.IsPath.cons hrev_path hc_supp
        have hp'_len : p'.length = kMax + 1 := by
          have hcons_len : (SimpleGraph.Walk.cons hbp q).length = kMax := hrev ▸ hrev_len
          change (SimpleGraph.Walk.cons hbc.symm (SimpleGraph.Walk.cons hbp q)).length = kMax + 1
          rw [SimpleGraph.Walk.length_cons, hcons_len]
        have hmem_l : kMax + 1 ∈ lens := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hp'_len ▸ hlen_le c a p' hp')),
            c, a, p', hp', hp'_len⟩
        have := Finset.le_max' lens (kMax + 1) hmem_l; omega
  obtain ⟨d₀, hnt₀⟩ := hex_nt
  have hfinal : ∃ (d' : H.Dart) (hnt' : ¬ T.Adj d'.fst d'.snd),
      3 * setWeight wt (fundInV h2 M hTH hT hnt') ≤ 2 * W ∧
      3 * setWeight wt (fundOutV h2 M hTH hT hnt') ≤ 2 * W := by
    by_cases h1 : 2 * W < 3 * setWeight wt (fundInV h2 M hTH hT hnt₀)
    · exact hdescent (fundSide h2 M hTH hT hnt₀).ncard d₀ hnt₀ le_rfl h1
    · by_cases h2' : 2 * W < 3 * setWeight wt (fundOutV h2 M hTH hT hnt₀)
      · have hheavy_symm : 2 * W < 3 * setWeight wt
            (fundInV h2 M hTH hT (d := d₀.symm) (fun h ↦ hnt₀ h.symm)) := by
          rw [(fundInV_symm h2 M hTH hT hnt₀).1]; exact h2'
        exact hdescent _ d₀.symm (fun h ↦ hnt₀ h.symm) le_rfl hheavy_symm
      · exact ⟨d₀, hnt₀, by omega, by omega⟩
  obtain ⟨d', hnt', hin_le, hout_le⟩ := hfinal
  have hpr := fundInV_outV_props h2 M hTH hT hnt'
  have hsupp_eq : {v : V | v ∈ (fundCycle hTH hT d').support} =
      {v : V | v ∈ ((hT.existsUnique_path d'.snd d'.fst).choose).support} := by
    ext v
    simp only [Set.mem_ofPred_eq, fundCycle, SimpleGraph.Walk.support_cons, List.mem_cons,
      SimpleGraph.Walk.support_map, List.mem_map]
    constructor
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · exact ((hT.existsUnique_path d'.snd d'.fst).choose).end_mem_support
      · exact hy
    · intro hv
      exact Or.inr ⟨v, hv, rfl⟩
  refine ⟨d'.fst, d'.snd, fundInV h2 M hTH hT hnt', fundOutV h2 M hTH hT hnt',
    hpr.1, hpr.2.1.trans (by rw [hsupp_eq]), fun u v hu hv hadj ↦ hpr.2.2 hu hv (hGH hadj),
    hin_le, hout_le⟩

end Papers.arxiv_2608_04583
