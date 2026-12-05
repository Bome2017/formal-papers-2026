module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Valentin Clarisse,
   "Kruskal-style algorithm for cubic Schrödinger equation molecule reduction",
   arXiv:2603.23298, https://arxiv.org/abs/2603.23298. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Kruskal
public import Papers.arxiv_2603_23298.AcyclicSteps
public import Papers.arxiv_2603_23298.TreesAndMolecules
public import TauCeti.Combinatorics.Graph.Orientation.Subgraph

import Mathlib.Data.List.Dedup
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
import TauCeti.Combinatorics.Graph.Connectivity.Component
import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut

/-!
# Explicit 24-Atom Molecule Reduction and Spanning Tree Construction (Section 3.3)

Formalization of Section 3.3 (`\subsection{Example of spanning tree}`, lines 2152–3144) of
*Kruskal-style algorithm for cubic Schrödinger equation molecule reduction* (`arXiv:2603.23298v1`)
inside `namespace Papers.arxiv_2603_23298`:
* **24-atom, 47-bond base molecule**: `ExampleAtom`, `ExampleBond`, `example24Endpoints`,
  `example24Graph`, `example24Orient`, `example24Molecule`, `example24Molecule_isBase`,
  `example24Molecule_connected`, and `example24Molecule_degrees` (two degree-`3` atoms `1t` and
  `4t`, and twenty-two degree-`4` atoms).
* **Step-by-step Deng–Hani reduction trace**: `example24Active`, `example24StepMolecule`,
  individual transition theorems `example24_step_1` through `example24_step_18`, and the complete
  `ReductionTrace` `example24_reductionTrace` terminating at
  `E((example24StepMolecule 18).graph) = ∅`.
* **Disconnected intermediate forests and final spanning tree**: `example24ForestEdges`,
  `example24Forest`, `example24_intermediate_disconnected` (`¬ (example24Forest 3).Connected`
  with `19` components and `¬ (example24Forest 6).Connected` with `10` components, illustrating
  the multi-component growth highlighted at TeX line 2149), and `example24_final_isSpanningTree`
  (`example24SpanningTree.IsSpanningTree example24Molecule.graph` with `23` edges).

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2603_23298

open Set Graph
open scoped BigOperators Graph

/-! ### 1. The 24-Atom, 47-Bond Base Molecule of Section 3.3 -/

/-- Atom labels `Fin 24` encoding `-1t..-4b` (`0..7`), `1t..4b` (`8..15`), and `+1t..+4b`
(`16..23`) in the Section 3.3 example (`Algorithme_kruskal_NLS.tex`, lines 2336–2359). -/
abbrev ExampleAtom : Type := Fin 24

/-- Bond labels `Fin 47` encoding the `47` directed bonds in the Section 3.3 example
(`Algorithme_kruskal_NLS.tex`, lines 2362–2408). -/
abbrev ExampleBond : Type := Fin 47

/-- Directed `(tail, head)` endpoint table for all `47` bonds of the Section 3.3 molecule. -/
def example24Endpoints (e : ExampleBond) : ExampleAtom × ExampleAtom :=
  match e.1 with
  | 0 => (0, 8) | 1 => (8, 9) | 2 => (8, 10) | 3 => (11, 9) | 4 => (9, 11)
  | 5 => (11, 10) | 6 => (10, 12) | 7 => (10, 12) | 8 => (13, 11) | 9 => (0, 1)
  | 10 => (1, 2) | 11 => (1, 2) | 12 => (3, 0) | 13 => (2, 3) | 14 => (2, 0)
  | 15 => (3, 1) | 16 => (7, 3) | 17 => (5, 4) | 18 => (6, 5) | 19 => (6, 5)
  | 20 => (4, 7) | 21 => (7, 6) | 22 => (4, 6) | 23 => (5, 7) | 24 => (9, 4)
  | 25 => (12, 13) | 26 => (14, 15) | 27 => (12, 14) | 28 => (13, 15) | 29 => (15, 13)
  | 30 => (16, 17) | 31 => (17, 18) | 32 => (17, 18) | 33 => (19, 16) | 34 => (18, 19)
  | 35 => (18, 16) | 36 => (19, 17) | 37 => (23, 19) | 38 => (21, 20) | 39 => (22, 21)
  | 40 => (22, 21) | 41 => (20, 23) | 42 => (23, 22) | 43 => (20, 22) | 44 => (21, 23)
  | 45 => (16, 14) | _ => (15, 20)

private theorem example24Endpoints_ne (e : ExampleBond) :
    (example24Endpoints e).1 ≠ (example24Endpoints e).2 := by
  revert e; decide

/-- Underlying undirected multigraph of the 24-atom Section 3.3 molecule. -/
def example24Graph : Graph ExampleAtom ExampleBond where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y :=
    (x = (example24Endpoints e).1 ∧ y = (example24Endpoints e).2) ∨
    (x = (example24Endpoints e).2 ∧ y = (example24Endpoints e).1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun h ↦ .inr ⟨h.2, h.1⟩) (fun h ↦ .inl ⟨h.2, h.1⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨(example24Endpoints e).1, (example24Endpoints e).2, .inl ⟨rfl, rfl⟩⟩,
     fun _ ↦ Set.mem_univ e⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp] theorem vertexSet_example24Graph : V(example24Graph) = Set.univ := rfl
@[simp] theorem edgeSet_example24Graph : E(example24Graph) = Set.univ := rfl

theorem example24Graph_isLink_endpoints (e : ExampleBond) :
    example24Graph.IsLink e (example24Endpoints e).1 (example24Endpoints e).2 :=
  .inl ⟨rfl, rfl⟩

theorem example24Graph_not_isLoopAt (e : ExampleBond) (v : ExampleAtom) :
    ¬ example24Graph.IsLoopAt e v := by
  rw [← Graph.isLink_self_iff]
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact example24Endpoints_ne e (h1.symm.trans h2)
  · exact example24Endpoints_ne e (h2.symm.trans h1)

/-- Chosen bond orientation of `example24Graph` matching `example24Endpoints`. -/
def example24Orient : example24Graph.Orientation where
  tail e := ⟨(example24Endpoints e.1).1, Set.mem_univ _⟩
  head e := ⟨(example24Endpoints e.1).2, Set.mem_univ _⟩
  isLink _ := .inl ⟨rfl, rfl⟩

@[simp] theorem example24Orient_tail (e : E(example24Graph)) :
    (example24Orient.tail e : ExampleAtom) = (example24Endpoints e.1).1 := rfl

@[simp] theorem example24Orient_head (e : E(example24Graph)) :
    (example24Orient.head e : ExampleAtom) = (example24Endpoints e.1).2 := rfl

private theorem example24_inEdgeSet_ncard (v : ExampleAtom) :
    (inEdgeSet example24Orient v).ncard =
      (Finset.univ.filter fun e : ExampleBond ↦ (example24Endpoints e).2 = v).card := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_congr (fun e _ ↦ e.1)
    (fun _ he ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun e he ↦ ⟨⟨e, Set.mem_univ e⟩, (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2, rfl⟩)

private theorem example24_outEdgeSet_ncard (v : ExampleAtom) :
    (outEdgeSet example24Orient v).ncard =
      (Finset.univ.filter fun e : ExampleBond ↦ (example24Endpoints e).1 = v).card := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_congr (fun e _ ↦ e.1)
    (fun _ he ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun e he ↦ ⟨⟨e, Set.mem_univ e⟩, (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2, rfl⟩)

private theorem example24Graph_reachable_8 (v : ExampleAtom) :
    example24Graph.Reachable 8 v := by
  have h0 := (example24Graph_isLink_endpoints 0).reachable.symm
  have h1 := (example24Graph_isLink_endpoints 1).reachable
  have h2 := (example24Graph_isLink_endpoints 2).reachable
  have h5 := (example24Graph_isLink_endpoints 5).reachable.symm
  have h6 := (example24Graph_isLink_endpoints 6).reachable
  have h9 := (example24Graph_isLink_endpoints 9).reachable
  have h12 := (example24Graph_isLink_endpoints 12).reachable.symm
  have h13 := (example24Graph_isLink_endpoints 13).reachable.symm
  have h16 := (example24Graph_isLink_endpoints 16).reachable.symm
  have h17 := (example24Graph_isLink_endpoints 17).reachable.symm
  have h22 := (example24Graph_isLink_endpoints 22).reachable
  have h24 := (example24Graph_isLink_endpoints 24).reachable
  have h25 := (example24Graph_isLink_endpoints 25).reachable
  have h27 := (example24Graph_isLink_endpoints 27).reachable
  have h28 := (example24Graph_isLink_endpoints 28).reachable
  have h30 := (example24Graph_isLink_endpoints 30).reachable
  have h33 := (example24Graph_isLink_endpoints 33).reachable.symm
  have h34 := (example24Graph_isLink_endpoints 34).reachable.symm
  have h37 := (example24Graph_isLink_endpoints 37).reachable.symm
  have h38 := (example24Graph_isLink_endpoints 38).reachable.symm
  have h42 := (example24Graph_isLink_endpoints 42).reachable
  have h45 := (example24Graph_isLink_endpoints 45).reachable.symm
  have h46 := (example24Graph_isLink_endpoints 46).reachable
  have r0 : example24Graph.Reachable 8 0 := h0
  have r1 : example24Graph.Reachable 8 1 := r0.trans h9
  have r3 : example24Graph.Reachable 8 3 := r0.trans h12
  have r2 : example24Graph.Reachable 8 2 := r3.trans h13
  have r7 : example24Graph.Reachable 8 7 := r3.trans h16
  have r9 : example24Graph.Reachable 8 9 := h1
  have r4 : example24Graph.Reachable 8 4 := r9.trans h24
  have r5 : example24Graph.Reachable 8 5 := r4.trans h17
  have r6 : example24Graph.Reachable 8 6 := r4.trans h22
  have r10 : example24Graph.Reachable 8 10 := h2
  have r11 : example24Graph.Reachable 8 11 := r10.trans h5
  have r12 : example24Graph.Reachable 8 12 := r10.trans h6
  have r13 : example24Graph.Reachable 8 13 := r12.trans h25
  have r14 : example24Graph.Reachable 8 14 := r12.trans h27
  have r15 : example24Graph.Reachable 8 15 := r13.trans h28
  have r16 : example24Graph.Reachable 8 16 := r14.trans h45
  have r17 : example24Graph.Reachable 8 17 := r16.trans h30
  have r19 : example24Graph.Reachable 8 19 := r16.trans h33
  have r18 : example24Graph.Reachable 8 18 := r19.trans h34
  have r23 : example24Graph.Reachable 8 23 := r19.trans h37
  have r22 : example24Graph.Reachable 8 22 := r23.trans h42
  have r20 : example24Graph.Reachable 8 20 := r15.trans h46
  have r21 : example24Graph.Reachable 8 21 := r20.trans h38
  fin_cases v <;> first | exact Reachable.refl trivial | assumption

theorem example24Graph_connected : example24Graph.Connected :=
  Graph.connected_iff_forall_reachable.mpr ⟨⟨8, trivial⟩, fun u w _ _ ↦
    (example24Graph_reachable_8 u).symm.trans (example24Graph_reachable_8 w)⟩

/-- Helper constructing a restricted sub-molecule of `example24Graph` on active bonds `A`. -/
def example24SubMolecule (A : Finset ExampleBond) : Molecule ExampleAtom ExampleBond where
  graph := example24Graph.restrict (A : Set ExampleBond)
  orient := example24Orient.restrict (example24Graph.restrict_le (E₀ := (A : Set ExampleBond)))
  is_molecule := by
    refine ⟨Set.finite_univ, Set.finite_univ.subset (Set.subset_univ _), fun v _ ↦ ?_,
      fun v _ ↦ ?_, fun C hall ↦ ?_⟩
    · have hsub : (fun e : E(example24Graph.restrict (A : Set ExampleBond)) ↦ e.1) ''
          inEdgeSet (example24Orient.restrict
            (example24Graph.restrict_le (E₀ := (A : Set ExampleBond)))) v ⊆
          (fun e : E(example24Graph) ↦ e.1) '' inEdgeSet example24Orient v := by
        rintro _ ⟨⟨e, he⟩, h, rfl⟩
        simp only [mem_inEdgeSet_iff, Graph.Orientation.coe_restrict_head] at h
        exact ⟨⟨e, trivial⟩, h, rfl⟩
      have hb : (Finset.univ.filter fun e : ExampleBond ↦
          (example24Endpoints e).2 = v).card ≤ 2 := by
        have h : ∀ u : ExampleAtom, (Finset.univ.filter fun e : ExampleBond ↦
            (example24Endpoints e).2 = u).card ≤ 2 := by decide
        exact h v
      calc (inEdgeSet _ v).ncard
          = ((fun e : E(example24Graph.restrict (A : Set ExampleBond)) ↦ e.1) ''
              inEdgeSet _ v).ncard :=
            (Set.ncard_image_of_injective _ Subtype.val_injective).symm
        _ ≤ ((fun e : E(example24Graph) ↦ e.1) '' inEdgeSet example24Orient v).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ (inEdgeSet example24Orient v).ncard := Set.ncard_image_le (Set.toFinite _)
        _ ≤ 2 := by rw [example24_inEdgeSet_ncard]; exact hb
    · have hsub : (fun e : E(example24Graph.restrict (A : Set ExampleBond)) ↦ e.1) ''
          outEdgeSet (example24Orient.restrict
            (example24Graph.restrict_le (E₀ := (A : Set ExampleBond)))) v ⊆
          (fun e : E(example24Graph) ↦ e.1) '' outEdgeSet example24Orient v := by
        rintro _ ⟨⟨e, he⟩, h, rfl⟩
        simp only [mem_outEdgeSet_iff, Graph.Orientation.coe_restrict_tail] at h
        exact ⟨⟨e, trivial⟩, h, rfl⟩
      have hb : (Finset.univ.filter fun e : ExampleBond ↦
          (example24Endpoints e).1 = v).card ≤ 2 := by
        have h : ∀ u : ExampleAtom, (Finset.univ.filter fun e : ExampleBond ↦
            (example24Endpoints e).1 = u).card ≤ 2 := by decide
        exact h v
      calc (outEdgeSet _ v).ncard
          = ((fun e : E(example24Graph.restrict (A : Set ExampleBond)) ↦ e.1) ''
              outEdgeSet _ v).ncard :=
            (Set.ncard_image_of_injective _ Subtype.val_injective).symm
        _ ≤ ((fun e : E(example24Graph) ↦ e.1) '' outEdgeSet example24Orient v).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ (outEdgeSet example24Orient v).ncard := Set.ncard_image_le (Set.toFinite _)
        _ ≤ 2 := by rw [example24_outEdgeSet_ncard]; exact hb
    · obtain ⟨v₀, hv₀⟩ := C.property.nonempty
      have h8C : (8 : ExampleAtom) ∈ V(C.1) := by
        have hr0 : example24Graph.Reachable v₀ 8 :=
          example24Graph_connected.reachable trivial trivial
        have hcl : C.1 ≤c example24Graph := by
          refine IsClosedSubgraph.mk'
            (C.property.le.trans example24Graph.restrict_le)
            fun e x hinc hx ↦ ?_
          obtain ⟨y, hxy⟩ := hinc
          have hincA : e ∈ (example24Graph.restrict (A : Set ExampleBond)).incidenceSet x := by
            have hdeg4 : (example24Graph.restrict (A : Set ExampleBond)).degree x = 4 := hall x hx
            have hle_inc : (example24Graph.restrict (A : Set ExampleBond)).incidenceSet x ⊆
                example24Graph.incidenceSet x :=
              fun f ⟨y, hf⟩ ↦ ⟨y, hf.2⟩
            have hcard_r :
                ((example24Graph.restrict (A : Set ExampleBond)).incidenceSet x).ncard = 4 := by
              have hloop : (example24Graph.restrict (A : Set ExampleBond)).loopSet x = ∅ :=
                Set.eq_empty_of_forall_notMem fun f hf ↦
                  example24Graph_not_isLoopAt f x hf.2
              have hd := (example24Graph.restrict
                (A : Set ExampleBond)).degree_eq_ncard_add_ncard_of_finite x
              rw [hloop, Set.ncard_empty, add_zero] at hd; omega
            have hcard_g : (example24Graph.incidenceSet x).ncard ≤ 4 := by
              have hloop : example24Graph.loopSet x = ∅ :=
                Set.eq_empty_of_forall_notMem fun f hf ↦ example24Graph_not_isLoopAt f x hf
              have hd := example24Graph.degree_eq_ncard_add_ncard_of_finite x
              rw [hloop, Set.ncard_empty, add_zero] at hd
              have hin := example24_inEdgeSet_ncard x
              have hout := example24_outEdgeSet_ncard x
              have hb1_all : ∀ v : ExampleAtom,
                  (Finset.univ.filter fun e : ExampleBond ↦
                    (example24Endpoints e).2 = v).card ≤ 2 := by
                decide
              have hb2_all : ∀ v : ExampleAtom,
                  (Finset.univ.filter fun e : ExampleBond ↦
                    (example24Endpoints e).1 = v).card ≤ 2 := by
                decide
              have hsum : (inEdgeSet example24Orient x).ncard +
                  (outEdgeSet example24Orient x).ncard = example24Graph.degree x := by
                classical
                have hfinE : Finite E(example24Graph) := inferInstance
                let _ : Fintype E(example24Graph) := Fintype.ofFinite E(example24Graph)
                have hi : (inEdgeSet example24Orient x).ncard =
                    example24Orient.indegree ⟨x, trivial⟩ := by
                  rw [example24Orient.indegree_def, ← Set.ncard_coe_finset]
                  refine congrArg Set.ncard ?_; ext f
                  rw [mem_inEdgeSet_iff, Finset.mem_coe, Finset.mem_filter]
                  simp only [example24Orient, Subtype.ext_iff]
                  exact ⟨fun h ↦ ⟨Finset.mem_univ f, h⟩, fun h ↦ h.2⟩
                have ho : (outEdgeSet example24Orient x).ncard =
                    example24Orient.outdegree ⟨x, trivial⟩ := by
                  rw [example24Orient.outdegree_def, ← Set.ncard_coe_finset]
                  refine congrArg Set.ncard ?_; ext f
                  rw [mem_outEdgeSet_iff, Finset.mem_coe, Finset.mem_filter]
                  simp only [example24Orient, Subtype.ext_iff]
                  exact ⟨fun h ↦ ⟨Finset.mem_univ f, h⟩, fun h ↦ h.2⟩
                rw [hi, ho]; exact example24Orient.indegree_add_outdegree_eq_degree ⟨x, trivial⟩
              have hb1 : (inEdgeSet example24Orient x).ncard ≤ 2 := hin ▸ hb1_all x
              have hb2 : (outEdgeSet example24Orient x).ncard ≤ 2 := hout ▸ hb2_all x
              omega
            have heq := Set.eq_of_subset_of_ncard_le hle_inc (by omega) (Set.toFinite _)
            exact heq ▸ ⟨y, hxy⟩
          obtain ⟨z, hz⟩ := hincA
          have heq_y : z = y := hz.2.right_unique hxy
          exact C.property.isClosedSubgraph.closed ⟨y, heq_y ▸ hz⟩ hx
        exact hcl.mem_vertexSet_of_reachable hv₀ hr0
      have h8_inc_le :
          ((example24Graph.restrict (A : Set ExampleBond)).incidenceSet 8).ncard ≤
          (example24Graph.incidenceSet 8).ncard :=
        Set.ncard_le_ncard
          (fun f ⟨y, hf⟩ ↦ ⟨y, hf.2⟩)
          (Set.toFinite _)
      have h8_r :
          (example24Graph.restrict (A : Set ExampleBond)).degree 8 =
          ((example24Graph.restrict (A : Set ExampleBond)).incidenceSet 8).ncard := by
        have hloop : (example24Graph.restrict (A : Set ExampleBond)).loopSet 8 = ∅ :=
          Set.eq_empty_of_forall_notMem fun f hf ↦ example24Graph_not_isLoopAt f 8 hf.2
        have hd :=
          (example24Graph.restrict (A : Set ExampleBond)).degree_eq_ncard_add_ncard_of_finite 8
        rw [hloop, Set.ncard_empty, add_zero] at hd; exact hd
      have h8_inc : (example24Graph.incidenceSet 8).ncard =
          (Finset.univ.filter fun e : ExampleBond ↦
            (example24Endpoints e).1 = 8 ∨ (example24Endpoints e).2 = 8).card := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_congr (fun e _ ↦ e) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ h) (fun e he ↦ ?_)
        · obtain ⟨y, hxy⟩ := he
          rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact .inl h1.symm
          · exact .inr h1.symm
        · rw [Finset.mem_coe, Finset.mem_filter] at he
          rcases he.2 with h1 | h2
          · exact ⟨e, ⟨(example24Endpoints e).2, .inl ⟨h1.symm, rfl⟩⟩, rfl⟩
          · exact ⟨e, ⟨(example24Endpoints e).1, .inr ⟨h2.symm, rfl⟩⟩, rfl⟩
      have h8_card : (Finset.univ.filter fun e : ExampleBond ↦
          (example24Endpoints e).1 = 8 ∨ (example24Endpoints e).2 = 8).card = 3 := by decide
      have := hall 8 h8C; omega

/-- The initial 24-atom, 47-bond molecule of Section 3.3 (`Algorithme_kruskal_NLS.tex`,
lines 2332–2411). -/
def example24Molecule : Molecule ExampleAtom ExampleBond := example24SubMolecule Finset.univ

theorem example24Molecule_isBase : example24Molecule.IsBase := by
  refine ⟨⟨8, trivial⟩, ?_⟩
  simp [example24Molecule, example24SubMolecule]

theorem example24Molecule_connected : example24Molecule.graph.Connected :=
  example24Molecule_isBase.connected

private theorem subMolecule_degree_eq (A : Finset ExampleBond) (v : ExampleAtom) :
    (example24SubMolecule A).graph.degree v =
      (A.filter fun e ↦ (example24Endpoints e).1 = v ∨ (example24Endpoints e).2 = v).card := by
  change (example24Graph.restrict (A : Set ExampleBond)).degree v = _
  have hloop : (example24Graph.restrict (A : Set ExampleBond)).loopSet v = ∅ :=
    Set.eq_empty_of_forall_notMem fun f hf ↦ example24Graph_not_isLoopAt f v hf.2
  have hd :=
    (example24Graph.restrict (A : Set ExampleBond)).degree_eq_ncard_add_ncard_of_finite v
  rw [hloop, Set.ncard_empty, add_zero] at hd; rw [hd, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun e _ ↦ e) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ h) (fun e he ↦ ?_)
  · obtain ⟨y, heA, hxy⟩ := he
    rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨heA, ?_⟩
    rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact .inl h1.symm
    · exact .inr h1.symm
  · rw [Finset.mem_coe, Finset.mem_filter] at he
    rcases he.2 with h1 | h2
    · exact ⟨e, ⟨(example24Endpoints e).2, he.1, .inl ⟨h1.symm, rfl⟩⟩, rfl⟩
    · exact ⟨e, ⟨(example24Endpoints e).1, he.1, .inr ⟨h2.symm, rfl⟩⟩, rfl⟩

private theorem subMolecule_edgeMultiplicity_eq (A : Finset ExampleBond) (u w : ExampleAtom) :
    (example24SubMolecule A).graph.edgeMultiplicity u w =
      (A.filter fun e ↦
        ((example24Endpoints e).1 = u ∧ (example24Endpoints e).2 = w) ∨
        ((example24Endpoints e).1 = w ∧ (example24Endpoints e).2 = u)).card := by
  rw [Graph.edgeMultiplicity_def, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun e _ ↦ e) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ h) (fun e he ↦ ?_)
  · obtain ⟨heA, hxy⟩ := (Graph.mem_linkEdgeSet_iff _ u w e).mp he
    rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨heA, ?_⟩
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1.symm, h2.symm⟩
    · exact .inr ⟨h2.symm, h1.symm⟩
  · rw [Finset.mem_coe, Finset.mem_filter] at he
    refine ⟨e, (Graph.mem_linkEdgeSet_iff _ u w e).mpr ?_, rfl⟩
    rcases he.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨he.1, .inl ⟨h1.symm, h2.symm⟩⟩
    · exact ⟨he.1, .inr ⟨h2.symm, h1.symm⟩⟩

private theorem subMolecule_hasNoTripleBond (A : Finset ExampleBond) :
    (example24SubMolecule A).HasNoTripleBond := by
  intro u w _
  rw [subMolecule_edgeMultiplicity_eq]
  have hle : (A.filter fun e ↦
      ((example24Endpoints e).1 = u ∧ (example24Endpoints e).2 = w) ∨
      ((example24Endpoints e).1 = w ∧ (example24Endpoints e).2 = u)).card ≤
      (Finset.univ.filter fun e : ExampleBond ↦
        ((example24Endpoints e).1 = u ∧ (example24Endpoints e).2 = w) ∨
        ((example24Endpoints e).1 = w ∧ (example24Endpoints e).2 = u)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ A))
  have hb : ∀ x y : ExampleAtom,
      (Finset.univ.filter fun e : ExampleBond ↦
        ((example24Endpoints e).1 = x ∧ (example24Endpoints e).2 = y) ∨
        ((example24Endpoints e).1 = y ∧ (example24Endpoints e).2 = x)).card ≤ 2 := by decide
  exact hle.trans (hb u w)

theorem example24Molecule_degrees :
    V(example24Molecule.graph).ncard = 24 ∧ E(example24Molecule.graph).ncard = 47 ∧
    example24Molecule.graph.degree 8 = 3 ∧ example24Molecule.graph.degree 14 = 3 ∧
    ∀ v : ExampleAtom, v ≠ 8 → v ≠ 14 → example24Molecule.graph.degree v = 4 := by
  refine ⟨?_, ?_, ?_, ?_, fun v hv8 hv14 ↦ ?_⟩
  · simp [example24Molecule, example24SubMolecule]
  · simp [example24Molecule, example24SubMolecule]
  · rw [example24Molecule, subMolecule_degree_eq]; decide
  · rw [example24Molecule, subMolecule_degree_eq]; decide
  · rw [example24Molecule, subMolecule_degree_eq]
    revert v hv8 hv14; decide

/-! ### 2. Computable List-Backed Finsets, Cuts, Walks, and Transitions -/

/-- Computable `Finset ExampleBond` backed by `l.dedup`, reducing membership and cardinality
directly on `l`. -/
def finsetOfBonds (l : List ExampleBond) : Finset ExampleBond :=
  ⟨Multiset.ofList l.dedup, Multiset.coe_nodup.mpr (List.nodup_dedup l)⟩

@[simp] private theorem mem_finsetOfBonds (l : List ExampleBond) (e : ExampleBond) :
    e ∈ finsetOfBonds l ↔ e ∈ l :=
  List.mem_dedup

@[simp] private theorem card_finsetOfBonds (l : List ExampleBond) :
    (finsetOfBonds l).card = l.dedup.length := rfl

private theorem card_filter_finsetOfBonds (l : List ExampleBond) (P : ExampleBond → Prop)
    [DecidablePred P] :
    ((finsetOfBonds l).filter P).card = (l.filter fun e ↦ decide (P e)).dedup.length := by
  have h : (finsetOfBonds l).filter P = finsetOfBonds (l.filter fun e ↦ decide (P e)) := by
    ext e; simp
  rw [h, card_finsetOfBonds]

private theorem insert_finsetOfBonds (e : ExampleBond) (l : List ExampleBond) :
    insert e (finsetOfBonds l) = finsetOfBonds (e :: l) := by
  ext x; simp

private theorem not_reachable_restrict_of_finsetCut {l : List ExampleBond}
    {S : Finset ExampleAtom} {u w : ExampleAtom} (hu : u ∈ S) (hw : w ∉ S)
    (hcut : ∀ e ∈ l, ((example24Endpoints e).1 ∈ S) = ((example24Endpoints e).2 ∈ S)) :
    ¬ (example24Graph.restrict (finsetOfBonds l : Set ExampleBond)).Reachable u w := by
  intro hr
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr
  have hmem : ∀ {a b : ExampleAtom},
      (example24Graph.restrict (finsetOfBonds l : Set ExampleBond)).Walk a b → a ∈ S → b ∈ S :=
    fun walk ha ↦ by
      induction walk with
      | nil => exact ha
      | cons e he _ ih =>
        obtain ⟨heB, hxy⟩ := he
        have heq := hcut e ((mem_finsetOfBonds l e).mp (Finset.mem_coe.mp heB))
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ih (heq ▸ ha)
        · exact ih (heq.symm ▸ ha)
  exact hw (hmem p hu)

private def isEdgeChain (l : List ExampleBond) (u w : ExampleAtom) : List ExampleBond → Bool
  | [] => u == w
  | e :: es =>
    (e ∈ l) &&
      (((example24Endpoints e).1 == u && isEdgeChain l (example24Endpoints e).2 w es) ||
       ((example24Endpoints e).2 == u && isEdgeChain l (example24Endpoints e).1 w es))

private theorem reachable_of_isEdgeChain {l : List ExampleBond} {u w : ExampleAtom}
    {es : List ExampleBond} (h : isEdgeChain l u w es = true) :
    (example24Graph.restrict (finsetOfBonds l : Set ExampleBond)).Reachable u w := by
  induction es generalizing u with
  | nil =>
    simp only [isEdgeChain, beq_iff_eq] at h; subst h; exact Graph.Reachable.refl trivial
  | cons e es ih =>
    simp only [isEdgeChain, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with ⟨heB, ⟨hu1, hrest⟩ | ⟨hu2, hrest⟩⟩
    · have hl : (example24Graph.restrict (finsetOfBonds l : Set ExampleBond)).IsLink e u
          (example24Endpoints e).2 :=
        ⟨Finset.mem_coe.mpr ((mem_finsetOfBonds l e).mpr heB), .inl ⟨hu1.symm, rfl⟩⟩
      exact hl.reachable.trans (ih hrest)
    · have hl : (example24Graph.restrict (finsetOfBonds l : Set ExampleBond)).IsLink e u
          (example24Endpoints e).1 :=
        ⟨Finset.mem_coe.mpr ((mem_finsetOfBonds l e).mpr heB), .inr ⟨hu2.symm, rfl⟩⟩
      exact hl.reachable.trans (ih hrest)

private theorem subMolecule_isBridge_of_cut {A : Finset ExampleBond} {e : ExampleBond}
    (he : e ∈ A) {S : Finset ExampleAtom}
    (hx : (example24Endpoints e).1 ∈ S) (hy : (example24Endpoints e).2 ∉ S)
    (hcut : ∀ f ∈ A, f ≠ e → ((example24Endpoints f).1 ∈ S) = ((example24Endpoints f).2 ∈ S)) :
    (example24SubMolecule A).graph.IsBridge e := by
  have hlink : (example24SubMolecule A).graph.IsLink e
      (example24Endpoints e).1 (example24Endpoints e).2 :=
    ⟨Finset.mem_coe.mpr he, .inl ⟨rfl, rfl⟩⟩
  rw [hlink.isBridge_iff_not_reachable_deleteEdges]
  have hdel : (example24SubMolecule A).graph.deleteEdges {e} =
      example24Graph.restrict (finsetOfBonds (A.erase e).toList : Set ExampleBond) := by
    refine Graph.ext_iff.mpr ⟨by simp [example24SubMolecule], fun f a b ↦ ?_⟩
    simp only [example24SubMolecule, Graph.deleteEdges_isLink, Graph.restrict_isLink,
      Finset.mem_coe, mem_finsetOfBonds, Finset.mem_toList, Finset.mem_erase, Set.mem_singleton_iff]
    tauto
  rw [hdel]
  refine not_reachable_restrict_of_finsetCut hx hy fun f hf ↦ ?_
  rw [Finset.mem_toList, Finset.mem_erase] at hf
  exact hcut f hf.2 hf.1

private theorem subMolecule_isBridge_of_cut_rev {A : Finset ExampleBond} {e : ExampleBond}
    (he : e ∈ A) {S : Finset ExampleAtom}
    (hx : (example24Endpoints e).1 ∉ S) (hy : (example24Endpoints e).2 ∈ S)
    (hcut : ∀ f ∈ A, f ≠ e → ((example24Endpoints f).1 ∈ S) = ((example24Endpoints f).2 ∈ S)) :
    (example24SubMolecule A).graph.IsBridge e := by
  have hlink : (example24SubMolecule A).graph.IsLink e
      (example24Endpoints e).2 (example24Endpoints e).1 :=
    ⟨Finset.mem_coe.mpr he, .inr ⟨rfl, rfl⟩⟩
  rw [hlink.isBridge_iff_not_reachable_deleteEdges]
  have hdel : (example24SubMolecule A).graph.deleteEdges {e} =
      example24Graph.restrict (finsetOfBonds (A.erase e).toList : Set ExampleBond) := by
    refine Graph.ext_iff.mpr ⟨by simp [example24SubMolecule], fun f a b ↦ ?_⟩
    simp only [example24SubMolecule, Graph.deleteEdges_isLink, Graph.restrict_isLink,
      Finset.mem_coe, mem_finsetOfBonds, Finset.mem_toList, Finset.mem_erase, Set.mem_singleton_iff]
    tauto
  rw [hdel]
  refine not_reachable_restrict_of_finsetCut hy hx fun f hf ↦ ?_
  rw [Finset.mem_toList, Finset.mem_erase] at hf
  exact hcut f hf.2 hf.1

private theorem orientation_eq_rec_of_coe_head {G₁ G₂ : Graph ExampleAtom ExampleBond}
    (hEq : G₁ = G₂) (o₁ : G₁.Orientation) (o₂ : G₂.Orientation)
    (hh : ∀ e : E(G₁), (o₁.head e : ExampleAtom) = o₂.head ⟨e.1, hEq ▸ e.2⟩) :
    o₁ = hEq ▸ o₂ := by
  subst hEq
  exact Graph.Orientation.ext_of_head fun e ↦ Subtype.ext (hh e)

private theorem subMolecule_isolatedTransition
    {A A' : Finset ExampleBond} {U : Finset ExampleAtom}
    (hA' : ∀ e, e ∈ A' ↔ e ∈ A ∧ (example24Endpoints e).1 ∉ U ∧ (example24Endpoints e).2 ∉ U) :
    (example24SubMolecule A).IsolatedTransition
      (example24SubMolecule A') (U : Set ExampleAtom) := by
  have hEq : (example24SubMolecule A').graph =
      isolateVerts (example24SubMolecule A).graph (U : Set ExampleAtom) := by
    refine Graph.ext_iff.mpr ⟨by simp [example24SubMolecule], fun e a b ↦ ?_⟩
    simp only [example24SubMolecule, isolateVerts_def, Graph.deleteEdges_isLink,
      Graph.restrict_isLink, Set.mem_iUnion, Finset.mem_coe, hA']
    constructor
    · rintro ⟨⟨heA, h1, h2⟩, hlink⟩
      refine ⟨⟨heA, hlink⟩, ?_⟩
      rintro ⟨v, hvU, y, _, hvy⟩
      rcases hvy with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact h1 hvU
      · exact h2 hvU
    · rintro ⟨⟨heA, hlink⟩, hnot⟩
      refine ⟨⟨heA, fun h1 ↦ hnot ⟨_, h1, (example24Endpoints e).2, heA, .inl ⟨rfl, rfl⟩⟩,
        fun h2 ↦ hnot ⟨_, h2, (example24Endpoints e).1, heA, .inr ⟨rfl, rfl⟩⟩⟩, hlink⟩
  refine ⟨hEq, orientation_eq_rec_of_coe_head hEq _ _ fun ⟨e, heA'⟩ ↦ by
    simp only [Graph.Orientation.coe_restrict_head]
    dsimp only [example24SubMolecule]
    simp only [Graph.Orientation.coe_restrict_head]⟩

private theorem subMolecule_deleteEdge_transition {A A' : Finset ExampleBond} {e : ExampleBond}
    (hA' : ∀ f, f ∈ A' ↔ f ≠ e ∧ f ∈ A) :
    ∃ hEq : (example24SubMolecule A').graph = (example24SubMolecule A).graph.deleteEdges {e},
      (example24SubMolecule A').orient =
        hEq ▸ (example24SubMolecule A).orient.restrict Graph.deleteEdges_le := by
  have hEq : (example24SubMolecule A').graph = (example24SubMolecule A).graph.deleteEdges {e} := by
    refine Graph.ext_iff.mpr ⟨by simp [example24SubMolecule], fun f a b ↦ ?_⟩
    simp only [example24SubMolecule, Graph.deleteEdges_isLink, Graph.restrict_isLink,
      Finset.mem_coe, hA', Set.mem_singleton_iff]
    tauto
  refine ⟨hEq, orientation_eq_rec_of_coe_head hEq _ _ fun ⟨f, hf⟩ ↦ by
    simp only [Graph.Orientation.coe_restrict_head]
    dsimp only [example24SubMolecule]
    simp only [Graph.Orientation.coe_restrict_head]⟩

private theorem subMolecule_isolatedTransition_list {l l' : List ExampleBond}
    {U : Finset ExampleAtom}
    (hA' : ∀ e, e ∈ l' ↔ e ∈ l ∧ (example24Endpoints e).1 ∉ U ∧ (example24Endpoints e).2 ∉ U) :
    (example24SubMolecule (finsetOfBonds l)).IsolatedTransition
      (example24SubMolecule (finsetOfBonds l')) (U : Set ExampleAtom) :=
  subMolecule_isolatedTransition fun e ↦ by
    simp only [mem_finsetOfBonds]; exact hA' e

private theorem subMolecule_deleteEdge_transition_list {l l' : List ExampleBond} {e : ExampleBond}
    (hA' : ∀ f, f ∈ l' ↔ f ≠ e ∧ f ∈ l) :
    ∃ hEq : (example24SubMolecule (finsetOfBonds l')).graph =
        (example24SubMolecule (finsetOfBonds l)).graph.deleteEdges {e},
      (example24SubMolecule (finsetOfBonds l')).orient =
        hEq ▸ (example24SubMolecule (finsetOfBonds l)).orient.restrict Graph.deleteEdges_le :=
  subMolecule_deleteEdge_transition fun f ↦ by
    simp only [mem_finsetOfBonds]; exact hA' f

private theorem subMolecule_isBridge_of_cut_list {l : List ExampleBond} {e : ExampleBond}
    (he : e ∈ l) {S : Finset ExampleAtom}
    (hx : (example24Endpoints e).1 ∈ S) (hy : (example24Endpoints e).2 ∉ S)
    (hcut : ∀ f ∈ l, f ≠ e → ((example24Endpoints f).1 ∈ S) = ((example24Endpoints f).2 ∈ S)) :
    (example24SubMolecule (finsetOfBonds l)).graph.IsBridge e :=
  subMolecule_isBridge_of_cut ((mem_finsetOfBonds l e).mpr he) hx hy fun f hf ↦
    hcut f ((mem_finsetOfBonds l f).mp hf)

private theorem subMolecule_isBridge_of_cut_rev_list {l : List ExampleBond} {e : ExampleBond}
    (he : e ∈ l) {S : Finset ExampleAtom}
    (hx : (example24Endpoints e).1 ∉ S) (hy : (example24Endpoints e).2 ∈ S)
    (hcut : ∀ f ∈ l, f ≠ e → ((example24Endpoints f).1 ∈ S) = ((example24Endpoints f).2 ∈ S)) :
    (example24SubMolecule (finsetOfBonds l)).graph.IsBridge e :=
  subMolecule_isBridge_of_cut_rev ((mem_finsetOfBonds l e).mpr he) hx hy fun f hf ↦
    hcut f ((mem_finsetOfBonds l f).mp hf)

/-! ### 3. Explicit 18-Step Deng–Hani Reduction Trace on `example24Molecule` -/

/-- Cumulative active-bond lists for stages `0..18` of the Section 3.3 reduction. -/
def example24ActiveTable : List (List ExampleBond) :=
  [ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
     24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46],
    [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
     24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46],
    [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
     25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46],
    [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23,
     25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46],
    [3, 4, 5, 6, 7, 8, 10, 11, 17, 18, 19, 20, 21, 22, 23,
     25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46],
    [3, 4, 5, 6, 7, 8, 10, 11, 18, 19,
     25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46],
    [3, 4, 8, 10, 11, 18, 19, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42,
     43, 44, 45, 46],
    [3, 4, 10, 11, 18, 19, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42,
     43, 44, 45, 46],
    [3, 4, 10, 11, 18, 19, 26, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46],
    [3, 4, 10, 11, 18, 19, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46],
    [3, 4, 10, 11, 18, 19, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44],
    [3, 4, 10, 11, 18, 19, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44],
    [10, 11, 18, 19, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 44],
    [10, 11, 18, 19, 31, 32, 38, 39, 40, 41, 42, 43, 44],
    [10, 11, 18, 19, 31, 32, 39, 40],
    [18, 19, 31, 32, 39, 40],
    [31, 32, 39, 40],
    [39, 40],
    [] ]

/-- List representation of active bond sets across the `18` reduction steps of Section 3.3. -/
def example24ActiveList (k : ℕ) : List ExampleBond :=
  example24ActiveTable.getD k []

/-- Active bond sets `A₀, A₁, ..., A₁₈` across the `18` reduction steps of Section 3.3. -/
def example24Active (k : ℕ) : Finset ExampleBond :=
  finsetOfBonds (example24ActiveList k)

/-- Intermediate molecule `Mₖ` (`k = 0..18`) in the Section 3.3 reduction. -/
def example24StepMolecule (k : ℕ) : Molecule ExampleAtom ExampleBond :=
  example24SubMolecule (example24Active k)

private theorem stepMolecule_degree_eq (k : ℕ) (v : ExampleAtom) :
    (example24StepMolecule k).graph.degree v =
      ((example24ActiveList k).filter fun e ↦
        (example24Endpoints e).1 = v ∨ (example24Endpoints e).2 = v).dedup.length := by
  rw [example24StepMolecule, subMolecule_degree_eq, example24Active, card_filter_finsetOfBonds]

private theorem stepMolecule_edgeMultiplicity_eq (k : ℕ) (u w : ExampleAtom) :
    (example24StepMolecule k).graph.edgeMultiplicity u w =
      ((example24ActiveList k).filter fun e ↦
        ((example24Endpoints e).1 = u ∧ (example24Endpoints e).2 = w) ∨
        ((example24Endpoints e).1 = w ∧ (example24Endpoints e).2 = u)).dedup.length := by
  rw [example24StepMolecule, subMolecule_edgeMultiplicity_eq, example24Active,
    card_filter_finsetOfBonds]

private theorem stepMolecule_isolatedTransition (k k' : ℕ) (S : Set ExampleAtom)
    (U : Finset ExampleAtom) (hSU : (U : Set ExampleAtom) = S)
    (hA' : ∀ e, e ∈ example24ActiveList k' ↔
      e ∈ example24ActiveList k ∧ (example24Endpoints e).1 ∉ U ∧ (example24Endpoints e).2 ∉ U) :
    (example24StepMolecule k).IsolatedTransition (example24StepMolecule k') S :=
  hSU ▸ subMolecule_isolatedTransition_list hA'

private theorem example24Active_zero : example24Active 0 = Finset.univ := by
  ext e; simp only [example24Active, mem_finsetOfBonds, Finset.mem_univ, iff_true]; revert e; decide

theorem example24_step_1 :
    ReductionStep ∅ .threeROne example24Molecule (example24StepMolecule 1) := by
  have hm0 : example24Molecule = example24StepMolecule 0 := by
    simp [example24Molecule, example24StepMolecule, example24Active_zero]
  rw [hm0]
  exact .threeROne 8 0 9 10 trivial
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_degree_eq]; decide)
    ⟨0, Finset.mem_coe.mpr ((mem_finsetOfBonds _ _).mpr (by decide)), .inr ⟨rfl, rfl⟩⟩
    ⟨1, Finset.mem_coe.mpr ((mem_finsetOfBonds _ _).mpr (by decide)), .inl ⟨rfl, rfl⟩⟩
    ⟨2, Finset.mem_coe.mpr ((mem_finsetOfBonds _ _).mpr (by decide)), .inl ⟨rfl, rfl⟩⟩
    (stepMolecule_isolatedTransition 0 1 {8} {8} (by simp) (by decide))

theorem example24_step_2 :
    ReductionStep ∅ .br (example24StepMolecule 1) (example24StepMolecule 2) := by
  obtain ⟨hEq, hOr⟩ := subMolecule_deleteEdge_transition_list
    (l := example24ActiveList 1) (l' := example24ActiveList 2) (e := 24) (by decide)
  exact .br 9 4 24 (subMolecule_hasNoTripleBond _)
    ⟨Finset.mem_coe.mpr ((mem_finsetOfBonds _ _).mpr (by decide)), .inl ⟨rfl, rfl⟩⟩
    (subMolecule_isBridge_of_cut_rev_list (by decide) (S := {0, 1, 2, 3, 4, 5, 6, 7})
      (by decide) (by decide) (by decide)) hEq hOr

theorem example24_step_3 :
    ReductionStep ∅ .br (example24StepMolecule 2) (example24StepMolecule 3) := by
  obtain ⟨hEq, hOr⟩ := subMolecule_deleteEdge_transition_list
    (l := example24ActiveList 2) (l' := example24ActiveList 3) (e := 16) (by decide)
  exact .br 7 3 16 (subMolecule_hasNoTripleBond _)
    ⟨Finset.mem_coe.mpr ((mem_finsetOfBonds _ _).mpr (by decide)), .inl ⟨rfl, rfl⟩⟩
    (subMolecule_isBridge_of_cut_rev_list (by decide) (S := {0, 1, 2, 3})
      (by decide) (by decide) (by decide)) hEq hOr

theorem example24_step_4 :
    ReductionStep ∅ .threeSThreeFiveG (example24StepMolecule 3) (example24StepMolecule 4) :=
  .threeSThreeFiveG 0 3 (by decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_edgeMultiplicity_eq]; decide)
    (stepMolecule_isolatedTransition 3 4 {0, 3} {0, 3} (by simp) (by decide))

theorem example24_step_5 :
    ReductionStep ∅ .threeSThreeFiveG (example24StepMolecule 4) (example24StepMolecule 5) :=
  .threeSThreeFiveG 4 7 (by decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_edgeMultiplicity_eq]; decide)
    (stepMolecule_isolatedTransition 4 5 {4, 7} {4, 7} (by simp) (by decide))

theorem example24_step_6 :
    ReductionStep ∅ .threeDFourG (example24StepMolecule 5) (example24StepMolecule 6) :=
  .threeDFourG 10 12 (by decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_edgeMultiplicity_eq]; decide)
    (stepMolecule_isolatedTransition 5 6 {10, 12} {10, 12} (by simp) (by decide))

theorem example24_step_7 :
    ReductionStep ∅ .br (example24StepMolecule 6) (example24StepMolecule 7) := by
  obtain ⟨hEq, hOr⟩ := subMolecule_deleteEdge_transition_list
    (l := example24ActiveList 6) (l' := example24ActiveList 7) (e := 8) (by decide)
  exact .br 13 11 8 (subMolecule_hasNoTripleBond _)
    ⟨Finset.mem_coe.mpr ((mem_finsetOfBonds _ _).mpr (by decide)), .inl ⟨rfl, rfl⟩⟩
    (subMolecule_isBridge_of_cut_rev_list (by decide) (S := {9, 11})
      (by decide) (by decide) (by decide)) hEq hOr

theorem example24_step_8 :
    ReductionStep ∅ .twoROne (example24StepMolecule 7) (example24StepMolecule 8) := by
  have he28 : (28 : ExampleBond) ∈ E((example24StepMolecule 7).graph) := by
    simp only [example24StepMolecule, example24SubMolecule, example24Active, Graph.edgeSet_restrict]
    refine ⟨trivial, Finset.mem_coe.mpr ?_⟩
    exact (mem_finsetOfBonds (example24ActiveList 7) 28).mpr (by decide)
  have he29 : (29 : ExampleBond) ∈ E((example24StepMolecule 7).graph) := by
    simp only [example24StepMolecule, example24SubMolecule, example24Active, Graph.edgeSet_restrict]
    refine ⟨trivial, Finset.mem_coe.mpr ?_⟩
    exact (mem_finsetOfBonds (example24ActiveList 7) 29).mpr (by decide)
  exact .twoROne 13 15 ⟨28, he28⟩ ⟨29, he29⟩ (by decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_edgeMultiplicity_eq]; decide)
    (by rw [mem_outEdgeSet_iff]
        simp only [example24StepMolecule, example24SubMolecule, example24Orient,
          Graph.Orientation.coe_restrict_tail]
        decide)
    (by rw [mem_inEdgeSet_iff]
        simp only [example24StepMolecule, example24SubMolecule, example24Orient,
          Graph.Orientation.coe_restrict_head]
        decide)
    (by rw [mem_outEdgeSet_iff]
        simp only [example24StepMolecule, example24SubMolecule, example24Orient,
          Graph.Orientation.coe_restrict_tail]
        decide)
    (by rw [mem_inEdgeSet_iff]
        simp only [example24StepMolecule, example24SubMolecule, example24Orient,
          Graph.Orientation.coe_restrict_head]
        decide)
    (stepMolecule_isolatedTransition 7 8 {13} {13} (by simp) (by decide))

theorem example24_step_9 :
    ReductionStep ∅ .twoRThree (example24StepMolecule 8) (example24StepMolecule 9) :=
  .twoRThree 14 16 15 (by decide) (by decide) (by decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (.inl (by rw [stepMolecule_degree_eq]; decide))
    (by rw [stepMolecule_edgeMultiplicity_eq]; decide)
    (by rw [stepMolecule_edgeMultiplicity_eq]; decide)
    (stepMolecule_isolatedTransition 8 9 {14} {14} (by simp) (by decide))

theorem example24_step_10 :
    ReductionStep ∅ .br (example24StepMolecule 9) (example24StepMolecule 10) := by
  obtain ⟨hEq, hOr⟩ := subMolecule_deleteEdge_transition_list
    (l := example24ActiveList 9) (l' := example24ActiveList 10) (e := 46) (by decide)
  exact .br 15 20 46 (subMolecule_hasNoTripleBond _)
    ⟨Finset.mem_coe.mpr ((mem_finsetOfBonds _ _).mpr (by decide)), .inl ⟨rfl, rfl⟩⟩
    (subMolecule_isBridge_of_cut_list (by decide) (S := {15})
      (by decide) (by decide) (by decide)) hEq hOr

theorem example24_step_11 :
    ReductionStep ∅ .br (example24StepMolecule 10) (example24StepMolecule 11) := by
  obtain ⟨hEq, hOr⟩ := subMolecule_deleteEdge_transition_list
    (l := example24ActiveList 10) (l' := example24ActiveList 11) (e := 37) (by decide)
  exact .br 23 19 37 (subMolecule_hasNoTripleBond _)
    ⟨Finset.mem_coe.mpr ((mem_finsetOfBonds _ _).mpr (by decide)), .inl ⟨rfl, rfl⟩⟩
    (subMolecule_isBridge_of_cut_rev_list (by decide) (S := {16, 17, 18, 19})
      (by decide) (by decide) (by decide)) hEq hOr

theorem example24_step_12 :
    ReductionStep ∅ .twoRFive (example24StepMolecule 11) (example24StepMolecule 12) :=
  .twoRFive 9 11 (by decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_edgeMultiplicity_eq]; decide)
    (stepMolecule_isolatedTransition 11 12 {9, 11} {9, 11} (by simp) (by decide))

theorem example24_step_13 :
    ReductionStep ∅ .threeSThreeFiveG (example24StepMolecule 12) (example24StepMolecule 13) :=
  .threeSThreeFiveG 16 19 (by decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_edgeMultiplicity_eq]; decide)
    (stepMolecule_isolatedTransition 12 13 {16, 19} {16, 19} (by simp) (by decide))

theorem example24_step_14 :
    ReductionStep ∅ .threeSThreeFiveG (example24StepMolecule 13) (example24StepMolecule 14) :=
  .threeSThreeFiveG 20 23 (by decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_edgeMultiplicity_eq]; decide)
    (stepMolecule_isolatedTransition 13 14 {20, 23} {20, 23} (by simp) (by decide))

theorem example24_step_15 :
    ReductionStep ∅ .twoRFive (example24StepMolecule 14) (example24StepMolecule 15) :=
  .twoRFive 1 2 (by decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_edgeMultiplicity_eq]; decide)
    (stepMolecule_isolatedTransition 14 15 {1, 2} {1, 2} (by simp) (by decide))

theorem example24_step_16 :
    ReductionStep ∅ .twoRFive (example24StepMolecule 15) (example24StepMolecule 16) :=
  .twoRFive 5 6 (by decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_edgeMultiplicity_eq]; decide)
    (stepMolecule_isolatedTransition 15 16 {5, 6} {5, 6} (by simp) (by decide))

theorem example24_step_17 :
    ReductionStep ∅ .twoRFive (example24StepMolecule 16) (example24StepMolecule 17) :=
  .twoRFive 17 18 (by decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_edgeMultiplicity_eq]; decide)
    (stepMolecule_isolatedTransition 16 17 {17, 18} {17, 18} (by simp) (by decide))

theorem example24_step_18 :
    ReductionStep ∅ .twoRFive (example24StepMolecule 17) (example24StepMolecule 18) :=
  .twoRFive 21 22 (by decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_degree_eq]; decide)
    (by rw [stepMolecule_edgeMultiplicity_eq]; decide)
    (stepMolecule_isolatedTransition 17 18 {21, 22} {21, 22} (by simp) (by decide))

/-- Complete 18-step `ReductionTrace` reducing `example24Molecule` to `24` isolated atoms. -/
def example24_reductionTrace :
    ReductionTrace ∅ example24Molecule (example24StepMolecule 18) :=
  .cons example24_step_1 (.cons example24_step_2 (.cons example24_step_3
    (.cons example24_step_4 (.cons example24_step_5 (.cons example24_step_6
    (.cons example24_step_7 (.cons example24_step_8 (.cons example24_step_9
    (.cons example24_step_10 (.cons example24_step_11 (.cons example24_step_12
    (.cons example24_step_13 (.cons example24_step_14 (.cons example24_step_15
    (.cons example24_step_16 (.cons example24_step_17 (.cons example24_step_18
      (.nil _))))))))))))))))))

theorem example24StepMolecule_18_edgeSet_empty :
    E((example24StepMolecule 18).graph) = ∅ := by
  have h18 : example24Active 18 = ∅ := by
    ext e; simp [example24Active, example24ActiveList, example24ActiveTable]
  simp [example24StepMolecule, example24SubMolecule, h18]

/-! ### 4. Disconnected Intermediate Forests and Final 23-Bond Spanning Tree -/

/-- Prepend-ordered cumulative safe-edge lists for stages `0..14` of the reduction. -/
def example24ForestTable : List (List ExampleBond) :=
  [ [],
    [2, 1, 0],
    [24, 2, 1, 0],
    [16, 24, 2, 1, 0],
    [13, 12, 9, 16, 24, 2, 1, 0],
    [22, 17, 13, 12, 9, 16, 24, 2, 1, 0],
    [27, 25, 6, 5, 22, 17, 13, 12, 9, 16, 24, 2, 1, 0],
    [27, 25, 6, 5, 22, 17, 13, 12, 9, 16, 24, 2, 1, 0],
    [28, 27, 25, 6, 5, 22, 17, 13, 12, 9, 16, 24, 2, 1, 0],
    [45, 28, 27, 25, 6, 5, 22, 17, 13, 12, 9, 16, 24, 2, 1, 0],
    [46, 45, 28, 27, 25, 6, 5, 22, 17, 13, 12, 9, 16, 24, 2, 1, 0],
    [37, 46, 45, 28, 27, 25, 6, 5, 22, 17, 13, 12, 9, 16, 24, 2, 1, 0],
    [37, 46, 45, 28, 27, 25, 6, 5, 22, 17, 13, 12, 9, 16, 24, 2, 1, 0],
    [34, 33, 30, 37, 46, 45, 28, 27, 25, 6, 5, 22, 17, 13, 12, 9, 16, 24, 2, 1, 0],
    [42, 38, 34, 33, 30, 37, 46, 45, 28, 27, 25, 6, 5, 22, 17, 13, 12, 9, 16, 24, 2, 1, 0] ]

/-- List representation of growing safe-edge sets across the `18` reduction steps. -/
def example24ForestList (k : ℕ) : List ExampleBond :=
  example24ForestTable.getD k
    [42, 38, 34, 33, 30, 37, 46, 45, 28, 27, 25, 6, 5, 22, 17, 13, 12, 9, 16, 24, 2, 1, 0]

/-- Growing safe-edge sets `B₀, B₁, ..., B₁₈` constructed across the `18` reduction steps. -/
def example24ForestEdges (k : ℕ) : Finset ExampleBond :=
  finsetOfBonds (example24ForestList k)

/-- The intermediate spanning forest `Fₖ` (`k = 0..18`) on all `24` atoms. -/
def example24Forest (k : ℕ) : Graph ExampleAtom ExampleBond :=
  example24Graph.restrict (example24ForestEdges k : Set ExampleBond)

/-- The final `23`-bond spanning tree `example24SpanningTree` of `example24Molecule`. -/
def example24SpanningTree : Graph ExampleAtom ExampleBond := example24Forest 18

private theorem scanSafeEdges_cons_insert {l : List ExampleBond}
    (hBF : (example24Graph.restrict (finsetOfBonds l : Set ExampleBond)).IsForest)
    {e : ExampleBond} (hel : e ∉ l) {S : Finset ExampleAtom}
    (hx : (example24Endpoints e).1 ∈ S) (hy : (example24Endpoints e).2 ∉ S)
    (hcut : ∀ f ∈ l, ((example24Endpoints f).1 ∈ S) = ((example24Endpoints f).2 ∈ S))
    (L : List ExampleBond) :
    example24Graph.scanSafeEdges (finsetOfBonds l : Set ExampleBond) (e :: L) =
      example24Graph.scanSafeEdges (finsetOfBonds (e :: l) : Set ExampleBond) L := by
  classical
  rw [Graph.scanSafeEdges_cons, ite_eq_left, ← insert_finsetOfBonds, Finset.coe_insert]
  refine ⟨Set.mem_univ e, ?_⟩
  rw [hBF.isForest_restrict_insert_iff_not_reachable
    (example24Graph_isLink_endpoints e)
    (mt Finset.mem_coe.mp (mt (mem_finsetOfBonds l e).mp hel))]
  exact not_reachable_restrict_of_finsetCut hx hy hcut

private theorem scanSafeEdges_cons_skip {l : List ExampleBond} {e : ExampleBond} (hel : e ∉ l)
    {es : List ExampleBond}
    (hchain : isEdgeChain l (example24Endpoints e).1 (example24Endpoints e).2 es = true)
    (L : List ExampleBond) :
    example24Graph.scanSafeEdges (finsetOfBonds l : Set ExampleBond) (e :: L) =
      example24Graph.scanSafeEdges (finsetOfBonds l : Set ExampleBond) L := by
  classical
  rw [Graph.scanSafeEdges_cons, ite_eq_right]
  rintro ⟨_, hF⟩
  exact Graph.not_isForest_restrict_insert_of_reachable
    (example24Graph_isLink_endpoints e)
    (mt Finset.mem_coe.mp (mt (mem_finsetOfBonds l e).mp hel))
    (reachable_of_isEdgeChain hchain) hF

/-- Table of removed-bond candidate lists `L₀..L₁₇` across the `18` reduction steps. -/
def example24BatchTable : List (List ExampleBond) :=
  [ [0, 1, 2],
    [24],
    [16],
    [9, 12, 13, 14, 15],
    [17, 22, 20, 21, 23],
    [5, 6, 25, 27, 7],
    [8],
    [28, 29],
    [45, 26],
    [46],
    [37],
    [3, 4],
    [30, 33, 34, 35, 36],
    [38, 42, 41, 43, 44],
    [10, 11],
    [18, 19],
    [31, 32],
    [39, 40] ]

/-- Removed-bond candidate list `Lₖ` processed at reduction step `k` (`k = 0..17`). -/
def example24Batch (k : ℕ) : List ExampleBond :=
  example24BatchTable.getD k []

/-- Concatenated edge-scan prefix `L₁ ++ ... ++ Lₖ` after `k` reduction steps (`k = 0..18`). -/
def example24PrefixList (k : ℕ) : List ExampleBond :=
  ((List.range k).map example24Batch).flatten

private theorem example24PrefixList_succ (k : ℕ) :
    example24PrefixList (k + 1) = example24PrefixList k ++ example24Batch k := by
  simp [example24PrefixList, List.range_succ]

private theorem isForest_restrict_of_scan {B : Finset ExampleBond} {L : List ExampleBond}
    (hscan : example24Graph.scanSafeEdges ∅ L = (B : Set ExampleBond)) :
    (example24Graph.restrict (B : Set ExampleBond)).IsForest := by
  have h0 : (example24Graph.restrict (∅ : Set ExampleBond)).IsForest := by
    refine Graph.isForest_def.mpr fun u c hc ↦ ?_
    cases c with
    | nil => simp at hc
    | cons e he _ => simp at he
  rw [← hscan]
  exact Graph.isForest_restrict_scanSafeEdges h0 L

private lemma insert_isForest_of_cut {l : List ExampleBond}
    (hBF : (example24Graph.restrict (finsetOfBonds l : Set ExampleBond)).IsForest)
    {e : ExampleBond} (hel : e ∉ l) {S : Finset ExampleAtom}
    (hx : (example24Endpoints e).1 ∈ S) (hy : (example24Endpoints e).2 ∉ S)
    (hcut : ∀ f ∈ l, ((example24Endpoints f).1 ∈ S) = ((example24Endpoints f).2 ∈ S)) :
    (example24Graph.restrict (finsetOfBonds (e :: l) : Set ExampleBond)).IsForest := by
  have h0 := hBF.isForest_restrict_insert_iff_not_reachable
    (example24Graph_isLink_endpoints e)
    (mt Finset.mem_coe.mp (mt (mem_finsetOfBonds l e).mp hel))
  rw [← Finset.coe_insert, insert_finsetOfBonds] at h0
  exact h0.mpr (not_reachable_restrict_of_finsetCut hx hy hcut)

private theorem example24_scan_0 :
    example24Graph.scanSafeEdges ∅ (example24PrefixList 0) =
      (example24ForestEdges 0 : Set ExampleBond) := by
  ext e; simp [example24PrefixList, example24ForestEdges, example24ForestList, example24ForestTable]

private theorem example24Batch_eq (k : ℕ) (L : List ExampleBond) (h : example24Batch k = L) :
    example24Batch k = L := h

private theorem example24_scan_1 :
    example24Graph.scanSafeEdges ∅ (example24PrefixList 1) =
      (example24ForestEdges 1 : Set ExampleBond) := by
  rw [example24PrefixList_succ, Graph.scanSafeEdges_append, example24_scan_0,
    example24Batch_eq 0 [0, 1, 2] rfl, example24ForestEdges]
  have h0 := isForest_restrict_of_scan example24_scan_0
  have h1 := insert_isForest_of_cut h0 (e := 0) (by decide) (S := {0})
    (by decide) (by decide) (by decide)
  have h2 := insert_isForest_of_cut h1 (e := 1) (by decide) (S := {0, 8})
    (by decide) (by decide) (by decide)
  rw [scanSafeEdges_cons_insert h0 (by decide) (S := {0}) (by decide) (by decide) (by decide),
    scanSafeEdges_cons_insert h1 (by decide) (S := {0, 8}) (by decide) (by decide) (by decide),
    scanSafeEdges_cons_insert h2 (by decide) (S := {0, 8, 9})
      (by decide) (by decide) (by decide),
    Graph.scanSafeEdges_nil]
  rfl

private theorem example24_scan_2 :
    example24Graph.scanSafeEdges ∅ (example24PrefixList 2) =
      (example24ForestEdges 2 : Set ExampleBond) := by
  rw [example24PrefixList_succ, Graph.scanSafeEdges_append, example24_scan_1,
    example24Batch_eq 1 [24] rfl, example24ForestEdges]
  have hF := isForest_restrict_of_scan example24_scan_1
  rw [scanSafeEdges_cons_insert hF (by decide) (S := {0, 8, 9, 10})
    (by decide) (by decide) (by decide), Graph.scanSafeEdges_nil]
  rfl

private theorem example24_scan_3 :
    example24Graph.scanSafeEdges ∅ (example24PrefixList 3) =
      (example24ForestEdges 3 : Set ExampleBond) := by
  rw [example24PrefixList_succ, Graph.scanSafeEdges_append, example24_scan_2,
    example24Batch_eq 2 [16] rfl, example24ForestEdges]
  have hF := isForest_restrict_of_scan example24_scan_2
  rw [scanSafeEdges_cons_insert hF (by decide) (S := {7})
    (by decide) (by decide) (by decide), Graph.scanSafeEdges_nil]
  rfl

private theorem example24_scan_4 :
    example24Graph.scanSafeEdges ∅ (example24PrefixList 4) =
      (example24ForestEdges 4 : Set ExampleBond) := by
  rw [example24PrefixList_succ, Graph.scanSafeEdges_append, example24_scan_3,
    example24Batch_eq 3 [9, 12, 13, 14, 15] rfl, example24ForestEdges]
  have hF0 := isForest_restrict_of_scan example24_scan_3
  have hF1 := insert_isForest_of_cut hF0 (e := 9) (by decide) (S := {0, 4, 8, 9, 10})
    (by decide) (by decide) (by decide)
  have hF2 := insert_isForest_of_cut hF1 (e := 12) (by decide) (S := {3, 7})
    (by decide) (by decide) (by decide)
  rw [scanSafeEdges_cons_insert hF0 (by decide) (S := {0, 4, 8, 9, 10})
      (by decide) (by decide) (by decide),
    scanSafeEdges_cons_insert hF1 (by decide) (S := {3, 7})
      (by decide) (by decide) (by decide),
    scanSafeEdges_cons_insert hF2 (by decide) (S := {2})
      (by decide) (by decide) (by decide),
    scanSafeEdges_cons_skip (by decide) (es := [13, 12]) (by decide),
    scanSafeEdges_cons_skip (by decide) (es := [12, 9]) (by decide),
    Graph.scanSafeEdges_nil]
  rfl

private theorem example24_scan_5 :
    example24Graph.scanSafeEdges ∅ (example24PrefixList 5) =
      (example24ForestEdges 5 : Set ExampleBond) := by
  rw [example24PrefixList_succ, Graph.scanSafeEdges_append, example24_scan_4,
    example24Batch_eq 4 [17, 22, 20, 21, 23] rfl, example24ForestEdges]
  have hF0 := isForest_restrict_of_scan example24_scan_4
  have hF1 := insert_isForest_of_cut hF0 (e := 17) (by decide) (S := {5})
    (by decide) (by decide) (by decide)
  rw [scanSafeEdges_cons_insert hF0 (by decide) (S := {5}) (by decide) (by decide) (by decide),
    scanSafeEdges_cons_insert hF1 (by decide) (S := Finset.univ.erase 6)
      (by decide) (by decide) (by decide),
    scanSafeEdges_cons_skip (by decide) (es := [24, 1, 0, 12, 16]) (by decide),
    scanSafeEdges_cons_skip (by decide) (es := [16, 12, 0, 1, 24, 22]) (by decide),
    scanSafeEdges_cons_skip (by decide) (es := [17, 24, 1, 0, 12, 16]) (by decide),
    Graph.scanSafeEdges_nil]
  rfl

private theorem example24_scan_6 :
    example24Graph.scanSafeEdges ∅ (example24PrefixList 6) =
      (example24ForestEdges 6 : Set ExampleBond) := by
  rw [example24PrefixList_succ, Graph.scanSafeEdges_append, example24_scan_5,
    example24Batch_eq 5 [5, 6, 25, 27, 7] rfl, example24ForestEdges]
  have hF0 := isForest_restrict_of_scan example24_scan_5
  have hF1 := insert_isForest_of_cut hF0 (e := 5) (by decide) (S := {11})
    (by decide) (by decide) (by decide)
  have hF2 := insert_isForest_of_cut hF1 (e := 6) (by decide) (S := Finset.univ.erase 12)
    (by decide) (by decide) (by decide)
  have hF3 := insert_isForest_of_cut hF2 (e := 25) (by decide) (S := Finset.univ.erase 13)
    (by decide) (by decide) (by decide)
  rw [scanSafeEdges_cons_insert hF0 (by decide) (S := {11}) (by decide) (by decide) (by decide),
    scanSafeEdges_cons_insert hF1 (by decide) (S := Finset.univ.erase 12)
      (by decide) (by decide) (by decide),
    scanSafeEdges_cons_insert hF2 (by decide) (S := Finset.univ.erase 13)
      (by decide) (by decide) (by decide),
    scanSafeEdges_cons_insert hF3 (by decide) (S := Finset.univ.erase 14)
      (by decide) (by decide) (by decide),
    scanSafeEdges_cons_skip (by decide) (es := [6]) (by decide),
    Graph.scanSafeEdges_nil]
  rfl

private theorem example24_scan_7 :
    example24Graph.scanSafeEdges ∅ (example24PrefixList 7) =
      (example24ForestEdges 7 : Set ExampleBond) := by
  rw [example24PrefixList_succ, Graph.scanSafeEdges_append, example24_scan_6,
    example24Batch_eq 6 [8] rfl, example24ForestEdges,
    scanSafeEdges_cons_skip (by decide) (es := [25, 6, 5]) (by decide), Graph.scanSafeEdges_nil]
  rfl

private theorem example24_scan_8 :
    example24Graph.scanSafeEdges ∅ (example24PrefixList 8) =
      (example24ForestEdges 8 : Set ExampleBond) := by
  rw [example24PrefixList_succ, Graph.scanSafeEdges_append, example24_scan_7,
    example24Batch_eq 7 [28, 29] rfl, example24ForestEdges]
  have hF0 := isForest_restrict_of_scan example24_scan_7
  rw [scanSafeEdges_cons_insert hF0 (by decide) (S := Finset.univ.erase 15)
      (by decide) (by decide) (by decide),
    scanSafeEdges_cons_skip (by decide) (es := [28]) (by decide), Graph.scanSafeEdges_nil]
  rfl

private theorem example24_scan_9 :
    example24Graph.scanSafeEdges ∅ (example24PrefixList 9) =
      (example24ForestEdges 9 : Set ExampleBond) := by
  rw [example24PrefixList_succ, Graph.scanSafeEdges_append, example24_scan_8,
    example24Batch_eq 8 [45, 26] rfl, example24ForestEdges]
  have hF0 := isForest_restrict_of_scan example24_scan_8
  rw [scanSafeEdges_cons_insert hF0 (by decide) (S := {16})
      (by decide) (by decide) (by decide),
    scanSafeEdges_cons_skip (by decide) (es := [27, 25, 28]) (by decide), Graph.scanSafeEdges_nil]
  rfl

private theorem example24_scan_10 :
    example24Graph.scanSafeEdges ∅ (example24PrefixList 10) =
      (example24ForestEdges 10 : Set ExampleBond) := by
  rw [example24PrefixList_succ, Graph.scanSafeEdges_append, example24_scan_9,
    example24Batch_eq 9 [46] rfl, example24ForestEdges]
  have hF0 := isForest_restrict_of_scan example24_scan_9
  rw [scanSafeEdges_cons_insert hF0 (by decide) (S := Finset.univ.erase 20)
      (by decide) (by decide) (by decide), Graph.scanSafeEdges_nil]
  rfl

private theorem example24_scan_11 :
    example24Graph.scanSafeEdges ∅ (example24PrefixList 11) =
      (example24ForestEdges 11 : Set ExampleBond) := by
  rw [example24PrefixList_succ, Graph.scanSafeEdges_append, example24_scan_10,
    example24Batch_eq 10 [37] rfl, example24ForestEdges]
  have hF0 := isForest_restrict_of_scan example24_scan_10
  rw [scanSafeEdges_cons_insert hF0 (by decide) (S := {23})
      (by decide) (by decide) (by decide), Graph.scanSafeEdges_nil]
  rfl

private theorem example24_scan_12 :
    example24Graph.scanSafeEdges ∅ (example24PrefixList 12) =
      (example24ForestEdges 12 : Set ExampleBond) := by
  rw [example24PrefixList_succ, Graph.scanSafeEdges_append, example24_scan_11,
    example24Batch_eq 11 [3, 4] rfl, example24ForestEdges,
    scanSafeEdges_cons_skip (by decide) (es := [5, 2, 1]) (by decide),
    scanSafeEdges_cons_skip (by decide) (es := [1, 2, 5]) (by decide), Graph.scanSafeEdges_nil]
  rfl

private theorem example24_scan_13 :
    example24Graph.scanSafeEdges ∅ (example24PrefixList 13) =
      (example24ForestEdges 13 : Set ExampleBond) := by
  rw [example24PrefixList_succ, Graph.scanSafeEdges_append, example24_scan_12,
    example24Batch_eq 12 [30, 33, 34, 35, 36] rfl, example24ForestEdges]
  have hF0 := isForest_restrict_of_scan example24_scan_12
  have hF1 := insert_isForest_of_cut hF0 (e := 30) (by decide) (S := Finset.univ.erase 17)
    (by decide) (by decide) (by decide)
  have hF2 := insert_isForest_of_cut hF1 (e := 33) (by decide) (S := {19, 23})
    (by decide) (by decide) (by decide)
  rw [scanSafeEdges_cons_insert hF0 (by decide) (S := Finset.univ.erase 17)
      (by decide) (by decide) (by decide),
    scanSafeEdges_cons_insert hF1 (by decide) (S := {19, 23})
      (by decide) (by decide) (by decide),
    scanSafeEdges_cons_insert hF2 (by decide) (S := {18})
      (by decide) (by decide) (by decide),
    scanSafeEdges_cons_skip (by decide) (es := [34, 33]) (by decide),
    scanSafeEdges_cons_skip (by decide) (es := [33, 30]) (by decide),
    Graph.scanSafeEdges_nil]
  rfl

private theorem example24_scan_14 :
    example24Graph.scanSafeEdges ∅ (example24PrefixList 14) =
      (example24ForestEdges 14 : Set ExampleBond) := by
  rw [example24PrefixList_succ, Graph.scanSafeEdges_append, example24_scan_13,
    example24Batch_eq 13 [38, 42, 41, 43, 44] rfl, example24ForestEdges]
  have hF0 := isForest_restrict_of_scan example24_scan_13
  have hF1 := insert_isForest_of_cut hF0 (e := 38) (by decide) (S := {21})
    (by decide) (by decide) (by decide)
  rw [scanSafeEdges_cons_insert hF0 (by decide) (S := {21}) (by decide) (by decide) (by decide),
    scanSafeEdges_cons_insert hF1 (by decide) (S := Finset.univ.erase 22)
      (by decide) (by decide) (by decide),
    scanSafeEdges_cons_skip (by decide) (es := [46, 28, 25, 27, 45, 33, 37]) (by decide),
    scanSafeEdges_cons_skip (by decide) (es := [46, 28, 25, 27, 45, 33, 37, 42]) (by decide),
    scanSafeEdges_cons_skip (by decide) (es := [38, 46, 28, 25, 27, 45, 33, 37]) (by decide),
    Graph.scanSafeEdges_nil]
  rfl

private theorem example24_scan_18 :
    example24Graph.scanSafeEdges ∅ (example24PrefixList 18) =
      (example24ForestEdges 18 : Set ExampleBond) := by
  have h15 : example24Graph.scanSafeEdges ∅ (example24PrefixList 15) =
      (example24ForestEdges 15 : Set ExampleBond) := by
    rw [example24PrefixList_succ, Graph.scanSafeEdges_append, example24_scan_14,
      example24Batch_eq 14 [10, 11] rfl, example24ForestEdges,
      scanSafeEdges_cons_skip (by decide) (es := [9, 12, 13]) (by decide),
      scanSafeEdges_cons_skip (by decide) (es := [9, 12, 13]) (by decide), Graph.scanSafeEdges_nil]
    rfl
  have h16 : example24Graph.scanSafeEdges ∅ (example24PrefixList 16) =
      (example24ForestEdges 16 : Set ExampleBond) := by
    rw [example24PrefixList_succ, Graph.scanSafeEdges_append, h15,
      example24Batch_eq 15 [18, 19] rfl, example24ForestEdges,
      scanSafeEdges_cons_skip (by decide) (es := [22, 17]) (by decide),
      scanSafeEdges_cons_skip (by decide) (es := [22, 17]) (by decide), Graph.scanSafeEdges_nil]
    rfl
  have h17 : example24Graph.scanSafeEdges ∅ (example24PrefixList 17) =
      (example24ForestEdges 17 : Set ExampleBond) := by
    rw [example24PrefixList_succ, Graph.scanSafeEdges_append, h16,
      example24Batch_eq 16 [31, 32] rfl, example24ForestEdges,
      scanSafeEdges_cons_skip (by decide) (es := [30, 33, 34]) (by decide),
      scanSafeEdges_cons_skip (by decide) (es := [30, 33, 34]) (by decide), Graph.scanSafeEdges_nil]
    rfl
  rw [example24PrefixList_succ, Graph.scanSafeEdges_append, h17,
    example24Batch_eq 17 [39, 40] rfl, example24ForestEdges,
    scanSafeEdges_cons_skip (by decide) (es := [42, 37, 33, 45, 27, 25, 28, 46, 38]) (by decide),
    scanSafeEdges_cons_skip (by decide) (es := [42, 37, 33, 45, 27, 25, 28, 46, 38]) (by decide),
    Graph.scanSafeEdges_nil]
  rfl

private theorem example24Forest_ncard_edgeSet (k : ℕ) :
    E(example24Forest k).ncard = (example24ForestEdges k).card := by
  change (Set.univ ∩ (example24ForestEdges k : Set ExampleBond)).ncard = _
  rw [Set.univ_inter, Set.ncard_coe_finset]

private theorem example24Forest_ncard_vertexSet (k : ℕ) :
    V(example24Forest k).ncard = 24 := by
  change (Set.univ : Set ExampleAtom).ncard = 24
  simp

/-- **Intermediate Forest Disconnectedness** (`Algorithme_kruskal_NLS.tex`, line 2149 & Figures
at lines 2694 & 2938): after Step 3 (`5` bonds) and after Step 6 (`14` bonds), the growing
forest has `19` and `10` connected components respectively (`¬ Connected`), demonstrating that
the Deng–Hani Kruskal-style construction grows multiple components simultaneously rather than a
single connected tree as in Prim's algorithm. -/
theorem example24_intermediate_disconnected :
    (example24Forest 3).IsForest ∧
    ¬ (example24Forest 3).Connected ∧ (example24Forest 3).componentCount = 19 ∧
    (example24Forest 6).IsForest ∧
    ¬ (example24Forest 6).Connected ∧ (example24Forest 6).componentCount = 10 := by
  have hF3 : (example24Forest 3).IsForest := isForest_restrict_of_scan example24_scan_3
  have hF6 : (example24Forest 6).IsForest := isForest_restrict_of_scan example24_scan_6
  have hV3 := example24Forest_ncard_vertexSet 3
  have hE3 : E(example24Forest 3).ncard = 5 := by
    rw [example24Forest_ncard_edgeSet, example24ForestEdges, card_finsetOfBonds]; decide
  have hc3 : (example24Forest 3).componentCount = 19 := by
    have h := hF3.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount; omega
  have hV6 := example24Forest_ncard_vertexSet 6
  have hE6 : E(example24Forest 6).ncard = 14 := by
    rw [example24Forest_ncard_edgeSet, example24ForestEdges, card_finsetOfBonds]; decide
  have hc6 : (example24Forest 6).componentCount = 10 := by
    have h := hF6.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount; omega
  refine ⟨hF3, fun hconn ↦ ?_, hc3, hF6, fun hconn ↦ ?_, hc6⟩
  · have := Graph.componentCount_eq_one_iff.mpr hconn; omega
  · have := Graph.componentCount_eq_one_iff.mpr hconn; omega

/-- **Final Spanning Tree Theorem for Section 3.3** (`Algorithme_kruskal_NLS.tex`,
lines 2152–3144): at termination of the 18-step reduction, `example24SpanningTree` is a
spanning tree of `example24Molecule.graph` on all `24` atoms with `23` bonds. -/
theorem example24_final_isSpanningTree :
    example24SpanningTree.IsSpanningTree example24Molecule.graph ∧
      E(example24SpanningTree).ncard = 23 := by
  have hF18 : example24SpanningTree.IsForest := isForest_restrict_of_scan example24_scan_18
  have hE18 : E(example24SpanningTree).ncard = 23 := by
    change E(example24Forest 18).ncard = 23
    rw [example24Forest_ncard_edgeSet, example24ForestEdges, card_finsetOfBonds]; decide
  have hV18 : V(example24SpanningTree).ncard = 24 := example24Forest_ncard_vertexSet 18
  have hTree : example24SpanningTree.IsTree :=
    Graph.isTree_iff_isForest_and_ncard_vertexSet_eq.mpr ⟨hF18, by omega⟩
  have hSub : example24SpanningTree ≤s example24Molecule.graph :=
    { le :=
        ⟨by simp [example24SpanningTree, example24Forest, example24Molecule, example24SubMolecule],
         fun e x y hxy ↦ ⟨Finset.mem_univ e, hxy.2⟩⟩,
      vertexSet_eq := rfl }
  exact ⟨(Graph.isSpanningTree_def _ _).mpr ⟨hSub, hTree⟩, hE18⟩

end arxiv_2603_23298
end Papers
