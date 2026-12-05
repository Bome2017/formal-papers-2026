module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Mubayi, Jacques Verstraete, "Kalai's
   Conjecture for Tight Trees", arXiv:2609.08012, https://arxiv.org/abs/2609.08012. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.TightTree
public import PaperLib.Combinatorics.Hypergraph.TuranDensity
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2609_08012.RootGluing
public import TauCeti.Combinatorics.Hypergraph.HomDensity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Kalai's Conjecture for Tight Trees and the Hypergraph Shadow Bound

This module completes the formalization of Kalai's conjecture for tight `r`-trees
(`r ≥ 2`, `t ≥ 1`), together with the tight-tree shadow bound, the `r = 2` Erdős–Sós
specialization for finite simple graph trees, and the counting conjectures of Mubayi and
Verstraëte.

## Main declarations

- `KalaiTightTrees.card_markedStates_le_goodStateCount_add`: inductive rooted count bound
  `M ≤ C(T, e) + (#T.edges - 1) * W` for every tight `r`-tree `T` and edge `e ∈ T.edges`.
- `KalaiTightTrees.card_edges_mul_le_of_isTightTree_activeCore_free`,
  `KalaiTightTrees.card_edges_mul_le_of_isTightTree_free`,
  `KalaiTightTrees.card_edges_le_of_isTightTree_free_real`,
  `KalaiTightTrees.card_edges_le_choose_of_isTightTree_free_real`,
  `KalaiTightTrees.card_edges_le_of_isTightTree_free_rat`: the tight-tree shadow and binomial
  bounds `#H.edges ≤ ((t - 1) / r) * #H.shadow ≤ ((t - 1) / r) * (|V|.choose (r - 1))`.
- `KalaiTightTrees.erdos_sos_of_isTree`, `KalaiTightTrees.erdos_sos_of_isTree_real`: specialization
  at `r = 2` proving the Erdős–Sós conjecture for all finite simple graph trees.
- `KalaiTightTrees.KalaiConjectureAt`, `KalaiTightTrees.KalaiConjecture`,
  `KalaiTightTrees.singleTuranNumber_le_of_isTightTree`, `KalaiTightTrees.kalaiConjecture`:
  formulation and unconditional proof of Kalai's conjecture via `singleTuranNumber`.
- `KalaiTightTrees.fallingPower`, `KalaiTightTrees.GraphTreeCountingConjecture`,
  `KalaiTightTrees.HypergraphCountingConjecture`,
  `KalaiTightTrees.hypergraphCountingConjecture_implies_kalaiConjecture`,
  `KalaiTightTrees.hypergraphCountingConjecture_implies_graphTreeCountingConjecture`,
  `KalaiTightTrees.graphTreeCountingConjecture_implies_erdos_sos`: the graph and hypergraph
  tree-counting conjectures (`d₀(t) = t - 1`) and their implications to Kalai's conjecture and the
  Erdős–Sós bound.
- `KalaiTightTrees.branchingTightTreeThreeFin6_complete_three_fin5_witness`,
  `KalaiTightTrees.starGraph_four_complete_two_fin3_witness`: concrete non-path equality witnesses
  in uniformities `3` and `2`.

## Source correspondence

- `TightTreesArxiv.tex` (Sections 2 and 4.4):
  - Kalai's Conjecture (, , lines 84–89):
    `KalaiTightTrees.KalaiConjectureAt`, `KalaiTightTrees.KalaiConjecture`,
    `KalaiTightTrees.singleTuranNumber_le_of_isTightTree`, `KalaiTightTrees.kalaiConjecture`.
  - Main Theorem (, , lines 127–134 and 664–676):
    `KalaiTightTrees.card_edges_mul_le_of_isTightTree_activeCore_free`,
    `KalaiTightTrees.card_edges_mul_le_of_isTightTree_free`,
    `KalaiTightTrees.card_edges_le_of_isTightTree_free_real`,
    `KalaiTightTrees.card_edges_le_choose_of_isTightTree_free_real`,
    `KalaiTightTrees.card_edges_le_of_isTightTree_free_rat`,
    `KalaiTightTrees.erdos_sos_of_isTree`, `KalaiTightTrees.erdos_sos_of_isTree_real`.
  - Graph and hypergraph counting conjectures (, ,
    lines 141–163): `KalaiTightTrees.fallingPower`,
    `KalaiTightTrees.GraphTreeCountingConjecture`, `KalaiTightTrees.HypergraphCountingConjecture`,
    `KalaiTightTrees.hypergraphCountingConjecture_implies_kalaiConjecture`,
    `KalaiTightTrees.hypergraphCountingConjecture_implies_graphTreeCountingConjecture`,
    `KalaiTightTrees.graphTreeCountingConjecture_implies_erdos_sos`.
  - Rooted count induction (, , lines 633–662):
    `KalaiTightTrees.card_markedStates_le_goodStateCount_add`.

## Formalization Notes

None.
-/

@[expose] public section

namespace KalaiTightTrees

open scoped Finset Nat

section InductionBound

/-- **Rooted count inequality** (`M ≤ C(T, e) + (#T.edges - 1) * W`): for every tight
`r`-tree `T` (`2 ≤ r`), host `r`-uniform hypergraph `H` on `V` (`r ≤ |V|`), and hyperedge
`e ∈ T.edges`, the number of marked states satisfies
`#(markedStates H hr hn) ≤ goodStateCount H hr hn T e +
  (#T.edges - 1) * #(goodPermutations H hr hn)`.
-/
theorem card_markedStates_le_goodStateCount_add {r : ℕ} {V U : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq U]
    (H : TauCeti.UniformHypergraph r V) (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    (T : TauCeti.UniformHypergraph r U) (hT : T.IsTightTree)
    {e : Finset U} (he : e ∈ T.edges) :
    #(markedStates H hr hn) ≤
      goodStateCount H hr hn T e + (#T.edges - 1) * #(goodPermutations H hr hn) := by
  have hrec : ∀ (t : ℕ) (T : TauCeti.UniformHypergraph r U) (hT : T.IsTightTree)
      (ht_eq : #T.edges = t) {e : Finset U} (he : e ∈ T.edges),
      #(markedStates H hr hn) ≤
        goodStateCount H hr hn T e + (#T.edges - 1) * #(goodPermutations H hr hn) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro T hT ht_eq e he
      have ht1 : 1 ≤ #T.edges := hT.one_le_card_edges
      by_cases ht2 : 2 ≤ #T.edges
      · rcases hT.decomp ht2 he with
          ⟨S, f, F, z, hS, hS_card, hfS, hFf, hF_card, hz, he_ins, hT_ins⟩ |
          ⟨T₁, T₂, hT₁, hT₂, ht₁, ht₂, hT_edges, hE_inter, hV_inter⟩
        · have hS_lt : #S.edges < t := by omega
          have hIH := ih #S.edges hS_lt S hS rfl hfS
          have he_card : #(insert z F) = r := by rw [← he_ins]; exact T.edge_card e he
          have hstep := goodStateCount_le_insertEdge_add H hr hn hfS hFf hF_card hz he_card
            (he_ins ▸ hT_ins)
          rw [← he_ins] at hstep
          have hS1 : 1 ≤ #S.edges := hS.one_le_card_edges
          have hsub : (#S.edges - 1) + 1 = #T.edges - 1 := by omega
          calc
            #(markedStates H hr hn)
                ≤ goodStateCount H hr hn S f + (#S.edges - 1) * #(goodPermutations H hr hn) := hIH
            _ ≤ (goodStateCount H hr hn T e + #(goodPermutations H hr hn)) +
                  (#S.edges - 1) * #(goodPermutations H hr hn) := Nat.add_le_add_right hstep _
            _ = goodStateCount H hr hn T e +
                  ((#S.edges - 1) + 1) * #(goodPermutations H hr hn) := by ring
            _ = goodStateCount H hr hn T e + (#T.edges - 1) * #(goodPermutations H hr hn) := by
                  rw [hsub]
        · have he_inter : e ∈ T₁.edges ∩ T₂.edges := hE_inter ▸ Finset.mem_singleton_self e
          have he₁ : e ∈ T₁.edges := (Finset.mem_inter.mp he_inter).1
          have he₂ : e ∈ T₂.edges := (Finset.mem_inter.mp he_inter).2
          have hIH₁ := ih #T₁.edges (ht_eq ▸ ht₁) T₁ hT₁ rfl he₁
          have hIH₂ := ih #T₂.edges (ht_eq ▸ ht₂) T₂ hT₂ rfl he₂
          have hglue := goodStateCount_add_le_of_union H hr hn hT_edges he₁ he₂ hV_inter
          have hcard_union : #T.edges + 1 = #T₁.edges + #T₂.edges := by
            have h := Finset.card_union_add_card_inter T₁.edges T₂.edges
            rw [← hT_edges, hE_inter, Finset.card_singleton] at h
            exact h
          have h1 : 1 ≤ #T₁.edges := hT₁.one_le_card_edges
          have h2 : 1 ≤ #T₂.edges := hT₂.one_le_card_edges
          have hsub : (#T₁.edges - 1) + (#T₂.edges - 1) = #T.edges - 1 := by omega
          have htwo :
              2 * #(markedStates H hr hn) ≤
                #(markedStates H hr hn) +
                  (goodStateCount H hr hn T e + (#T.edges - 1) * #(goodPermutations H hr hn)) := by
            calc
              2 * #(markedStates H hr hn)
                  = #(markedStates H hr hn) + #(markedStates H hr hn) := by ring
              _ ≤ (goodStateCount H hr hn T₁ e + (#T₁.edges - 1) * #(goodPermutations H hr hn)) +
                    (goodStateCount H hr hn T₂ e +
                      (#T₂.edges - 1) * #(goodPermutations H hr hn)) :=
                    Nat.add_le_add hIH₁ hIH₂
              _ = (goodStateCount H hr hn T₁ e + goodStateCount H hr hn T₂ e) +
                    ((#T₁.edges - 1) + (#T₂.edges - 1)) * #(goodPermutations H hr hn) := by ring
              _ ≤ (#(markedStates H hr hn) + goodStateCount H hr hn T e) +
                    (#T.edges - 1) * #(goodPermutations H hr hn) := by
                    rw [hsub]
                    exact Nat.add_le_add_right hglue _
              _ = #(markedStates H hr hn) +
                    (goodStateCount H hr hn T e +
                      (#T.edges - 1) * #(goodPermutations H hr hn)) := by
                    ring
          omega
      · have ht_one : #T.edges = 1 := by omega
        obtain ⟨e₀, hT_sing⟩ := Finset.card_eq_one.mp ht_one
        have he_eq : e = e₀ := Finset.mem_singleton.mp (hT_sing ▸ he)
        subst he_eq
        rw [goodStateCount_singleEdge H hr hn hT_sing, ht_one]
        simp
  exact hrec #T.edges T hT rfl he

end InductionBound

section MainShadowBound

private lemma card_edges_mul_le_of_isTightTree_activeCore_free_subtype {r : ℕ} {U V : Type*}
    [DecidableEq U] [DecidableEq V] (S : Finset V) (T : TauCeti.UniformHypergraph r U)
    (H : TauCeti.UniformHypergraph r ↥S) (hr : 2 ≤ r) (hT : T.IsTightTree)
    (hfree : ¬ T.activeCore.Embeds H) :
    r * #H.edges ≤ (#T.edges - 1) * #H.shadow := by
  by_cases hn : r ≤ Fintype.card ↥S
  · obtain ⟨e, he⟩ := hT.edges_nonempty
    have hM := card_markedStates_le_goodStateCount_add H hr hn T hT he
    have hno : ¬ ∃ psi : U → ↥S, Set.InjOn psi (T.edges.biUnion id) ∧
        ∀ f ∈ T.edges, f.image psi ∈ H.edges := by
      rintro ⟨psi, hpsi_inj, hpsi_hom⟩
      apply hfree
      rw [TauCeti.UniformHypergraph.embeds_iff]
      refine ⟨fun x : ↥T.activeVertices ↦ psi x.1,
        TauCeti.UniformHypergraph.isEmbed_iff.mpr ⟨?_, ?_⟩⟩
      · intro x₁ x₂ hEq
        exact Subtype.ext (hpsi_inj
          ((TauCeti.UniformHypergraph.activeVertices_def T) ▸ x₁.2)
          ((TauCeti.UniformHypergraph.activeVertices_def T) ▸ x₂.2) hEq)
      · rw [TauCeti.UniformHypergraph.isHom_iff]
        intro g hg
        rw [TauCeti.UniformHypergraph.edges_activeCore, Finset.mem_image] at hg
        rcases hg with ⟨f, hf, rfl⟩
        have him : (f.subtype (· ∈ T.activeVertices)).image
            (fun x : ↥T.activeVertices ↦ psi x.1) = f.image psi := by
          ext v
          simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists]
          exact ⟨fun ⟨u, _, hu, hv⟩ ↦ ⟨u, hu, hv⟩, fun ⟨u, hu, hv⟩ ↦
            ⟨u, TauCeti.UniformHypergraph.mem_activeVertices_iff.mpr ⟨f, hf, hu⟩, hu, hv⟩⟩
        rw [him]
        exact hpsi_hom f hf
    rw [goodStateCount_eq_zero_of_not_embeds H hr hn T e hno, zero_add,
      card_markedStates, card_goodPermutations] at hM
    have hfact : r * (r - 1)! = r ! := Nat.mul_factorial_pred (by omega)
    have hM' :
        (r * #H.edges) * ((r - 1)! * (Fintype.card ↥S - r + 1)!) ≤
          ((#T.edges - 1) * #H.shadow) * ((r - 1)! * (Fintype.card ↥S - r + 1)!) := by
      calc
        (r * #H.edges) * ((r - 1)! * (Fintype.card ↥S - r + 1)!)
            = (r * (r - 1)!) * #H.edges * (Fintype.card ↥S - r + 1)! := by ring
        _ = r ! * #H.edges * (Fintype.card ↥S - r + 1)! := by rw [hfact]
        _ ≤ (#T.edges - 1) * ((r - 1)! * #H.shadow * (Fintype.card ↥S - r + 1)!) := hM
        _ = ((#T.edges - 1) * #H.shadow) * ((r - 1)! * (Fintype.card ↥S - r + 1)!) := by ring
    have hpos : 0 < (r - 1)! * (Fintype.card ↥S - r + 1)! :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    exact Nat.le_of_mul_le_mul_right hM' hpos
  · have hem : H.edges = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have hcard : #e = r := H.edge_card e he
      have hle : #e ≤ Fintype.card ↥S := (Finset.card_le_univ e).trans_eq Finset.card_univ
      omega
    rw [hem, Finset.card_empty, mul_zero]
    exact Nat.zero_le _

/-- **Tight-tree shadow bound for arbitrary vertex types** (integral form via active core):
for `2 ≤ r`, any tight `r`-tree `T`, and any `r`-uniform hypergraph `H` containing no copy of
`T.activeCore`, `r * #H.edges ≤ (#T.edges - 1) * #H.shadow`. -/
theorem card_edges_mul_le_of_isTightTree_activeCore_free {r : ℕ} {U V : Type*}
    [DecidableEq U] [DecidableEq V]
    (T : TauCeti.UniformHypergraph r U) (H : TauCeti.UniformHypergraph r V)
    (hr : 2 ≤ r) (hT : T.IsTightTree) (hfree : ¬ T.activeCore.Embeds H) :
    r * #H.edges ≤ (#T.edges - 1) * #H.shadow := by
  let S : Finset V := H.edges.biUnion id
  let emb : ↥S ↪ V := Function.Embedding.subtype _
  let mapUp : Finset ↥S ↪ Finset V := (Finset.mapEmbedding emb).toEmbedding
  have hpre_map :
      ∀ e ∈ H.edges, (e.preimage Subtype.val Subtype.val_injective.injOn).map emb = e := by
    intro e he
    ext v
    simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coe_subtype, emb]
    exact ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ hu,
      fun hv ↦ ⟨⟨v, Finset.mem_biUnion.mpr ⟨e, he, hv⟩⟩, hv, rfl⟩⟩
  let H_S : TauCeti.UniformHypergraph r ↥S :=
    { edges := H.edges.attach.image fun e ↦
        e.1.preimage Subtype.val Subtype.val_injective.injOn
      edge_card f hf := by
        rcases Finset.mem_image.mp hf with ⟨e, _, rfl⟩
        rw [← Finset.card_map emb, hpre_map e.1 e.2]
        exact H.edge_card e.1 e.2 }
  have hEdges_eq : H.edges = H_S.edges.map mapUp := by
    ext e
    simp only [Finset.mem_map, H_S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · intro he
      refine ⟨e.preimage Subtype.val Subtype.val_injective.injOn, ⟨e, he, rfl⟩, ?_⟩
      change (e.preimage Subtype.val Subtype.val_injective.injOn).map emb = e
      exact hpre_map e he
    · rintro ⟨f, ⟨e', he', rfl⟩, rfl⟩
      change (e'.preimage Subtype.val Subtype.val_injective.injOn).map emb ∈ H.edges
      rwa [hpre_map e' he']
  have hShadow_eq : H.shadow = H_S.shadow.map mapUp := by
    ext A
    simp only [Finset.mem_map, TauCeti.UniformHypergraph.mem_shadow_iff_exists_erase]
    constructor
    · rintro ⟨e, he, x, hx, rfl⟩
      have he' : e ∈ H_S.edges.map mapUp := hEdges_eq ▸ he
      rcases Finset.mem_map.mp he' with ⟨f, hf, rfl⟩
      have hxf : x ∈ f.map emb := hx
      rw [Finset.mem_map] at hxf
      rcases hxf with ⟨y, hy, rfl⟩
      exact ⟨f.erase y, ⟨f, hf, y, hy, rfl⟩, Finset.map_erase emb f y⟩
    · rintro ⟨B, ⟨f, hf, y, hy, rfl⟩, rfl⟩
      have hmem : f.map emb ∈ H.edges := by rw [hEdges_eq]; exact Finset.mem_map.mpr ⟨f, hf, rfl⟩
      exact ⟨f.map emb, hmem, emb y, Finset.mem_map_of_mem emb hy, (Finset.map_erase emb f y).symm⟩
  have hfree_S : ¬ T.activeCore.Embeds H_S := by
    rw [TauCeti.UniformHypergraph.embeds_iff]
    rintro ⟨g, hg⟩
    obtain ⟨hginj, hghom⟩ := TauCeti.UniformHypergraph.isEmbed_iff.mp hg
    rw [TauCeti.UniformHypergraph.isHom_iff] at hghom
    apply hfree
    rw [TauCeti.UniformHypergraph.embeds_iff]
    refine ⟨Subtype.val ∘ g, TauCeti.UniformHypergraph.isEmbed_iff.mpr
      ⟨Subtype.val_injective.comp hginj, ?_⟩⟩
    rw [TauCeti.UniformHypergraph.isHom_iff]
    intro e he
    have him : mapUp (e.image g) ∈ H.edges := by
      rw [hEdges_eq]
      exact Finset.mem_map_of_mem mapUp (hghom e he)
    have hmap : mapUp (e.image g) = e.image (Subtype.val ∘ g) := by
      change (e.image g).map emb = _
      rw [Finset.map_eq_image, Finset.image_image]
      rfl
    rwa [← hmap]
  have hbound := card_edges_mul_le_of_isTightTree_activeCore_free_subtype S T H_S hr hT hfree_S
  rw [hEdges_eq, Finset.card_map, hShadow_eq, Finset.card_map]
  exact hbound

private lemma activeCore_embeds_iff_of_biUnion_eq_univ {r : ℕ} {U V : Type*}
    [Fintype U] [DecidableEq U] [DecidableEq V]
    {T : TauCeti.UniformHypergraph r U} (hV : T.edges.biUnion id = Finset.univ)
    {H : TauCeti.UniformHypergraph r V} :
    T.activeCore.Embeds H ↔ T.Embeds H := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases TauCeti.UniformHypergraph.embeds_iff.mp h with ⟨g, hg⟩
    obtain ⟨hginj, hghom⟩ := TauCeti.UniformHypergraph.isEmbed_iff.mp hg
    rw [TauCeti.UniformHypergraph.isHom_iff] at hghom
    have hmem : ∀ u : U, u ∈ T.activeVertices := fun u ↦ by
      rw [TauCeti.UniformHypergraph.activeVertices_def, hV]
      exact Finset.mem_univ u
    let f : U → V := fun u ↦ g ⟨u, hmem u⟩
    refine TauCeti.UniformHypergraph.embeds_iff.mpr ⟨f, TauCeti.UniformHypergraph.isEmbed_iff.mpr
      ⟨fun u₁ u₂ hEq ↦ congrArg Subtype.val (hginj hEq), ?_⟩⟩
    rw [TauCeti.UniformHypergraph.isHom_iff]
    intro e he
    have he_core : e.subtype (· ∈ T.activeVertices) ∈ T.activeCore.edges := by
      rw [TauCeti.UniformHypergraph.edges_activeCore]
      exact Finset.mem_image_of_mem _ he
    have him : e.image f = (e.subtype (· ∈ T.activeVertices)).image g := by
      ext v
      simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, f]
      exact ⟨fun ⟨u, hu, huv⟩ ↦ ⟨u, hmem u, hu, huv⟩, fun ⟨u, _, hu, hv⟩ ↦ ⟨u, hu, hv⟩⟩
    rw [him]
    exact hghom _ he_core
  · rcases TauCeti.UniformHypergraph.embeds_iff.mp T.activeCore_embeds_self with ⟨ι, hι⟩
    rcases TauCeti.UniformHypergraph.embeds_iff.mp h with ⟨f, hf⟩
    exact (hf.comp hι).embeds

/-- **Main Theorem (integral shadow bound)**: for `2 ≤ r` and every tight `r`-tree `T` with no
isolated vertices (`T.edges.biUnion id = Finset.univ`), every `T`-free `r`-uniform hypergraph `H`
satisfies `r * #H.edges ≤ (#T.edges - 1) * #H.shadow`. -/
theorem card_edges_mul_le_of_isTightTree_free {r : ℕ} {U V : Type*}
    [Fintype U] [DecidableEq U] [DecidableEq V]
    (T : TauCeti.UniformHypergraph r U) (H : TauCeti.UniformHypergraph r V)
    (hr : 2 ≤ r) (hT : T.IsTightTree) (hV : T.edges.biUnion id = Finset.univ)
    (hfree : ¬ T.Embeds H) :
    r * #H.edges ≤ (#T.edges - 1) * #H.shadow :=
  card_edges_mul_le_of_isTightTree_activeCore_free T H hr hT
    (fun h ↦ hfree ((activeCore_embeds_iff_of_biUnion_eq_univ hV).mp h))

/-- **Main Theorem (shadow and binomial bounds over `ℝ`)**: for `2 ≤ r` and every tight `r`-tree
`T` with `T.edges.biUnion id = Finset.univ`, every `T`-free `r`-uniform hypergraph `H` on a finite
vertex type `V` satisfies
`(#H.edges : ℝ) ≤ (((#T.edges : ℝ) - 1) / r) * (#H.shadow : ℝ)` and
`(((#T.edges : ℝ) - 1) / r) * (#H.shadow : ℝ) ≤
  (((#T.edges : ℝ) - 1) / r) * ((|V|).choose (r - 1) : ℝ)`. -/
theorem card_edges_le_of_isTightTree_free_real {r : ℕ} {U V : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (T : TauCeti.UniformHypergraph r U) (H : TauCeti.UniformHypergraph r V)
    (hr : 2 ≤ r) (hT : T.IsTightTree) (hV : T.edges.biUnion id = Finset.univ)
    (hfree : ¬ T.Embeds H) :
    (#H.edges : ℝ) ≤ (((#T.edges : ℝ) - 1) / (r : ℝ)) * (#H.shadow : ℝ) ∧
      (((#T.edges : ℝ) - 1) / (r : ℝ)) * (#H.shadow : ℝ) ≤
        (((#T.edges : ℝ) - 1) / (r : ℝ)) * ((Fintype.card V).choose (r - 1) : ℝ) := by
  have ht1 : 1 ≤ #T.edges := hT.one_le_card_edges
  have hnat := card_edges_mul_le_of_isTightTree_free T H hr hT hV hfree
  have hreal : (r : ℝ) * (#H.edges : ℝ) ≤ ((#T.edges : ℝ) - 1) * (#H.shadow : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast [Nat.cast_sub ht1] at h
    exact h
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hcoef_nonneg : 0 ≤ ((#T.edges : ℝ) - 1) / (r : ℝ) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast ht1)) hr_pos.le
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos, mul_comm (#H.edges : ℝ) (r : ℝ)]
    exact hreal
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast H.card_shadow_le) hcoef_nonneg

/-- **Main Theorem (binomial bound over `ℝ`)**: for `2 ≤ r` and every tight `r`-tree `T` with
`T.edges.biUnion id = Finset.univ`, every `T`-free `r`-uniform hypergraph `H` on a finite vertex
type `V` satisfies `(#H.edges : ℝ) ≤ (((#T.edges : ℝ) - 1) / r) * ((|V|).choose (r - 1) : ℝ)`. -/
theorem card_edges_le_choose_of_isTightTree_free_real {r : ℕ} {U V : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (T : TauCeti.UniformHypergraph r U) (H : TauCeti.UniformHypergraph r V)
    (hr : 2 ≤ r) (hT : T.IsTightTree) (hV : T.edges.biUnion id = Finset.univ)
    (hfree : ¬ T.Embeds H) :
    (#H.edges : ℝ) ≤ (((#T.edges : ℝ) - 1) / (r : ℝ)) * ((Fintype.card V).choose (r - 1) : ℝ) :=
  let h := card_edges_le_of_isTightTree_free_real T H hr hT hV hfree
  h.1.trans h.2

/-- **Main Theorem (shadow and binomial bounds over `ℚ`)**: for `2 ≤ r` and every tight `r`-tree
`T` with `T.edges.biUnion id = Finset.univ`, every `T`-free `r`-uniform hypergraph `H` on a finite
vertex type `V` satisfies the exact rational shadow and binomial bounds. -/
theorem card_edges_le_of_isTightTree_free_rat {r : ℕ} {U V : Type*}
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (T : TauCeti.UniformHypergraph r U) (H : TauCeti.UniformHypergraph r V)
    (hr : 2 ≤ r) (hT : T.IsTightTree) (hV : T.edges.biUnion id = Finset.univ)
    (hfree : ¬ T.Embeds H) :
    (#H.edges : ℚ) ≤ (((#T.edges : ℚ) - 1) / (r : ℚ)) * (#H.shadow : ℚ) ∧
      (((#T.edges : ℚ) - 1) / (r : ℚ)) * (#H.shadow : ℚ) ≤
        (((#T.edges : ℚ) - 1) / (r : ℚ)) * ((Fintype.card V).choose (r - 1) : ℚ) := by
  have ht1 : 1 ≤ #T.edges := hT.one_le_card_edges
  have hnat := card_edges_mul_le_of_isTightTree_free T H hr hT hV hfree
  have hrat : (r : ℚ) * (#H.edges : ℚ) ≤ ((#T.edges : ℚ) - 1) * (#H.shadow : ℚ) := by
    have h := (Nat.cast_le (α := ℚ)).mpr hnat
    push_cast [Nat.cast_sub ht1] at h
    exact h
  have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
  have hcoef_nonneg : 0 ≤ ((#T.edges : ℚ) - 1) / (r : ℚ) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast ht1)) hr_pos.le
  refine ⟨?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos, mul_comm (#H.edges : ℚ) (r : ℚ)]
    exact hrat
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast H.card_shadow_le) hcoef_nonneg

private lemma card_edges_toUniformHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #G.toUniformHypergraph.edges = #G.edgeFinset := by
  have hclique : G.toUniformHypergraph.edges = G.cliqueFinset 2 := by
    ext e
    rw [SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.mem_cliqueFinset_iff]
  have h2 : 2 * #G.toUniformHypergraph.edges = 2 * #G.edgeFinset := by
    calc
      2 * #G.toUniformHypergraph.edges
          = (Fintype.card (Fin 2)).factorial * #(G.cliqueFinset (Fintype.card (Fin 2))) := by
            rw [hclique, Fintype.card_fin]
            rfl
      _ = Nat.card ((⊤ : SimpleGraph (Fin 2)) →g G) :=
            (SimpleGraph.card_top_hom (V := Fin 2) (G := G)).symm
      _ = 2 * #G.edgeFinset := SimpleGraph.card_top_fin_two_hom G
  omega

/-- **Erdős–Sós theorem (`r = 2` specialization, integral form)**: if `T` is a finite simple-graph
tree with at least two vertices (`1 ≤ #T.edgeFinset`) and `G` is a finite simple graph admitting no
injective graph homomorphism from `T`, then `2 * #G.edgeFinset ≤ (#T.edgeFinset - 1) * |V|`. -/
theorem erdos_sos_of_isTree {U V : Type*} [Fintype U] [Fintype V]
    (T : SimpleGraph U) [DecidableRel T.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : T.IsTree) (hU : 2 ≤ Fintype.card U)
    (hfree : ¬ ∃ f : U → V, Function.Injective f ∧ ∀ ⦃a b⦄, T.Adj a b → G.Adj (f a) (f b)) :
    2 * #G.edgeFinset ≤ (#T.edgeFinset - 1) * Fintype.card V := by
  classical
  have hfree2 : ¬ T.toUniformHypergraph.Embeds G.toUniformHypergraph := by
    rw [TauCeti.UniformHypergraph.embeds_iff]
    rintro ⟨f, hf⟩
    obtain ⟨hfinj, hfhom⟩ := TauCeti.UniformHypergraph.isEmbed_iff.mp hf
    exact hfree ⟨f, hfinj, fun a b hab ↦ SimpleGraph.isHom_toUniformHypergraph_iff.mp hfhom a b hab⟩
  have hbound := card_edges_mul_le_of_isTightTree_free T.toUniformHypergraph G.toUniformHypergraph
    le_rfl (hT.toUniformHypergraph_isTightTree hU)
    (hT.biUnion_toUniformHypergraph_eq_univ hU) hfree2
  have hsh : #G.toUniformHypergraph.shadow ≤ Fintype.card V := by
    have h := G.toUniformHypergraph.card_shadow_le
    simpa using h
  rw [card_edges_toUniformHypergraph T, card_edges_toUniformHypergraph G] at hbound
  exact hbound.trans (Nat.mul_le_mul_left _ hsh)

/-- **Erdős–Sós theorem (`r = 2` specialization, real form)**: if `T` is a finite simple-graph tree
with at least two vertices and `G` admits no injective graph homomorphism from `T`, then
`(#G.edgeFinset : ℝ) ≤ (((#T.edgeFinset : ℝ) - 1) / 2) * (Fintype.card V : ℝ)`. -/
theorem erdos_sos_of_isTree_real {U V : Type*} [Fintype U] [Fintype V]
    (T : SimpleGraph U) [DecidableRel T.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : T.IsTree) (hU : 2 ≤ Fintype.card U)
    (hfree : ¬ ∃ f : U → V, Function.Injective f ∧ ∀ ⦃a b⦄, T.Adj a b → G.Adj (f a) (f b)) :
    (#G.edgeFinset : ℝ) ≤ (((#T.edgeFinset : ℝ) - 1) / 2) * (Fintype.card V : ℝ) := by
  have hnat := erdos_sos_of_isTree T G hT hU hfree
  have hT_card : #T.edgeFinset + 1 = Fintype.card U := by
    have hcard := hT.card_edgeFinset
    simpa using hcard
  have ht1 : 1 ≤ #T.edgeFinset := by omega
  have hreal :
      (2 : ℝ) * (#G.edgeFinset : ℝ) ≤ ((#T.edgeFinset : ℝ) - 1) * (Fintype.card V : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast [Nat.cast_sub ht1] at h
    exact h
  linarith

end MainShadowBound

section KalaiConjecture

/-- Parameter-indexed **Kalai's conjecture** predicate at `(r, n, t)`: for every tight `r`-tree
`T` with `t` edges and `T.edges.biUnion id = Finset.univ`,
`ex(n, T) ≤ ((t - 1) / r) * n.choose (r - 1)`. -/
def KalaiConjectureAt (r n t : ℕ) : Prop :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] (T : TauCeti.UniformHypergraph r U),
    T.IsTightTree → T.edges.biUnion id = Finset.univ → #T.edges = t →
      (TauCeti.UniformHypergraph.singleTuranNumber T n : ℝ) ≤
        (((t : ℝ) - 1) / (r : ℝ)) * (n.choose (r - 1) : ℝ)

/-- Definitional unfolding of `KalaiConjectureAt r n t`. -/
lemma kalaiConjectureAt_def (r n t : ℕ) :
    KalaiConjectureAt r n t =
      ∀ {U : Type} [Fintype U] [DecidableEq U] (T : TauCeti.UniformHypergraph r U),
        T.IsTightTree → T.edges.biUnion id = Finset.univ → #T.edges = t →
          (TauCeti.UniformHypergraph.singleTuranNumber T n : ℝ) ≤
            (((t : ℝ) - 1) / (r : ℝ)) * (n.choose (r - 1) : ℝ) :=
  rfl

/-- **Kalai's Conjecture**: for all `n ≥ r ≥ 2` and every tight `r`-tree `T` with `t` edges,
`ex(n, T) ≤ ((t - 1) / r) * n.choose (r - 1)`. -/
def KalaiConjecture : Prop :=
  ∀ {r n t : ℕ}, 2 ≤ r → r ≤ n → KalaiConjectureAt r n t

/-- Definitional unfolding of `KalaiConjecture`. -/
lemma kalaiConjecture_def :
    KalaiConjecture = ∀ {r n t : ℕ}, 2 ≤ r → r ≤ n → KalaiConjectureAt r n t :=
  rfl

/-- Universe-polymorphic Turán-number bound for tight `r`-trees: for any `2 ≤ r`, any `n : ℕ`,
and any tight `r`-tree `T` with `T.edges.biUnion id = Finset.univ`,
`(singleTuranNumber T n : ℝ) ≤ (((#T.edges : ℝ) - 1) / r) * (n.choose (r - 1) : ℝ)`. -/
theorem singleTuranNumber_le_of_isTightTree {r n : ℕ} {U : Type*} [Fintype U] [DecidableEq U]
    (hr : 2 ≤ r) (T : TauCeti.UniformHypergraph r U) (hT : T.IsTightTree)
    (hV : T.edges.biUnion id = Finset.univ) :
    (TauCeti.UniformHypergraph.singleTuranNumber T n : ℝ) ≤
      (((#T.edges : ℝ) - 1) / (r : ℝ)) * (n.choose (r - 1) : ℝ) := by
  have hnot_empty : ¬ T.Embeds (TauCeti.UniformHypergraph.empty r (Fin n)) := by
    rw [TauCeti.UniformHypergraph.embeds_iff]
    rintro ⟨f, hf⟩
    obtain ⟨e, he⟩ := hT.edges_nonempty
    have hmem := (TauCeti.UniformHypergraph.isHom_iff.mp
      (TauCeti.UniformHypergraph.isEmbed_iff.mp hf).2) e he
    rw [TauCeti.UniformHypergraph.edges_empty] at hmem
    exact Finset.notMem_empty _ hmem
  rcases TauCeti.UniformHypergraph.exists_not_embeds_card_edges_eq_singleTuranNumber hnot_empty with
    ⟨H, hHfree, hHcard⟩
  rw [← hHcard]
  simpa [Fintype.card_fin] using card_edges_le_choose_of_isTightTree_free_real T H hr hT hV hHfree

/-- **Unconditional proof of Kalai's Conjecture**. -/
theorem kalaiConjecture : KalaiConjecture := by
  intro r n t hr _ U _ _ T hT hV ht
  subst ht
  exact singleTuranNumber_le_of_isTightTree hr T hT hV

end KalaiConjecture

section CountingConjectures

/-- Real falling factorial `(d)_t = d (d - 1) ... (d - t + 1) = ∏ i ∈ range t, (d - i)`. -/
def fallingPower (d : ℝ) (t : ℕ) : ℝ :=
  ∏ i ∈ Finset.range t, (d - (i : ℝ))

/-- Definitional unfolding of `fallingPower d t`. -/
lemma fallingPower_def (d : ℝ) (t : ℕ) :
    fallingPower d t = ∏ i ∈ Finset.range t, (d - (i : ℝ)) :=
  rfl

/-- Zero-length falling power equals `1`. -/
@[simp, grind =]
lemma fallingPower_zero (d : ℝ) : fallingPower d 0 = 1 := by
  simp [fallingPower_def]

/-- Inductive recurrence for `fallingPower d (t + 1)`. -/
lemma fallingPower_succ (d : ℝ) (t : ℕ) :
    fallingPower d (t + 1) = fallingPower d t * (d - (t : ℝ)) := by
  rw [fallingPower_def, Finset.prod_range_succ, fallingPower_def]

/-- Whenever `(t : ℝ) - 1 < d`, every factor `d - i` (`i < t`) is positive, so
`0 < fallingPower d t`. -/
lemma fallingPower_pos_of_lt {d : ℝ} {t : ℕ} (hd : (t : ℝ) - 1 < d) :
    0 < fallingPower d t := by
  rw [fallingPower_def]
  refine Finset.prod_pos fun i hi ↦ ?_
  have hit : i < t := Finset.mem_range.mp hi
  have hi_le : (i : ℝ) ≤ (t : ℝ) - 1 := by
    have h1 : i + 1 ≤ t := hit
    have h2 : (i : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast h1
    linarith
  linarith

/-- Equivalence between positive injective homomorphism count
(`TauCeti.UniformHypergraph.injHomCount`) and `F.Embeds H`. -/
theorem injHomCount_pos_iff_embeds {r : ℕ} {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    {F : TauCeti.UniformHypergraph r U} {H : TauCeti.UniformHypergraph r V} :
    0 < F.injHomCount H ↔ F.Embeds H := by
  classical
  rw [TauCeti.UniformHypergraph.injHomCount_def, Finset.card_pos,
    TauCeti.UniformHypergraph.embeds_iff]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, TauCeti.UniformHypergraph.isEmbed_iff.mpr
      ⟨f.injective, (Finset.mem_filter.mp hf).2⟩⟩
  · rintro ⟨f, hf⟩
    obtain ⟨hinj, hhom⟩ := TauCeti.UniformHypergraph.isEmbed_iff.mp hf
    exact ⟨⟨f, hinj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhom⟩⟩

/-- **Graph Tree-Counting Conjecture** (`d₀(t) = t - 1`): for every finite simple-graph tree `T`
with `t = #T.edgeFinset ≥ 1` edges (`2 ≤ |U|`), every `n`-vertex graph `G` with average degree at
least `d ≥ t - 1` (expressed as `(d / 2) * n ≤ #G.edgeFinset`) contains at least `n * (d)_t`
labeled copies (`G.labelledCopyCount T`). -/
def GraphTreeCountingConjecture : Prop :=
  ∀ {n : ℕ} (d : ℝ) {U : Type} [Fintype U] [DecidableEq U]
    (T : SimpleGraph U) [DecidableRel T.Adj],
    T.IsTree → 2 ≤ Fintype.card U → (#T.edgeFinset : ℝ) - 1 ≤ d →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (d / 2) * (n : ℝ) ≤ (#G.edgeFinset : ℝ) →
      (n : ℝ) * fallingPower d #T.edgeFinset ≤ (G.labelledCopyCount T : ℝ)

/-- Definitional unfolding of `GraphTreeCountingConjecture`. -/
lemma graphTreeCountingConjecture_def :
    GraphTreeCountingConjecture =
      (∀ {n : ℕ} (d : ℝ) {U : Type} [Fintype U] [DecidableEq U]
        (T : SimpleGraph U) [DecidableRel T.Adj],
        T.IsTree → 2 ≤ Fintype.card U → (#T.edgeFinset : ℝ) - 1 ≤ d →
        ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          (d / 2) * (n : ℝ) ≤ (#G.edgeFinset : ℝ) →
          (n : ℝ) * fallingPower d #T.edgeFinset ≤ (G.labelledCopyCount T : ℝ)) :=
  rfl

/-- **Hypergraph Tree-Counting Conjecture** (`conj:hypcount`): for `n ≥ r ≥ 2`, `d ≥ t - 1 ≥ 0`,
and every tight `r`-tree `T` with `t = #T.edges` edges and `T.edges.biUnion id = Finset.univ`,
any `n`-vertex `r`-uniform hypergraph `H` with at least `(d / r) * n.choose (r - 1)` edges contains
at least `(r - 1)! * n.choose (r - 1) * (d)_t` labeled copies (`T.injHomCount H`). -/
def HypergraphCountingConjecture : Prop :=
  ∀ {r n : ℕ}, 2 ≤ r → r ≤ n →
    ∀ (d : ℝ) {U : Type} [Fintype U] [DecidableEq U]
      (T : TauCeti.UniformHypergraph r U),
      T.IsTightTree → T.edges.biUnion id = Finset.univ → (#T.edges : ℝ) - 1 ≤ d →
      ∀ (H : TauCeti.UniformHypergraph r (Fin n)),
        (d / (r : ℝ)) * (n.choose (r - 1) : ℝ) ≤ (#H.edges : ℝ) →
        ((r - 1)! : ℝ) * (n.choose (r - 1) : ℝ) * fallingPower d #T.edges ≤
          (T.injHomCount H : ℝ)

/-- Definitional unfolding of `HypergraphCountingConjecture`. -/
lemma hypergraphCountingConjecture_def :
    HypergraphCountingConjecture =
      (∀ {r n : ℕ}, 2 ≤ r → r ≤ n →
        ∀ (d : ℝ) {U : Type} [Fintype U] [DecidableEq U]
          (T : TauCeti.UniformHypergraph r U),
          T.IsTightTree → T.edges.biUnion id = Finset.univ → (#T.edges : ℝ) - 1 ≤ d →
          ∀ (H : TauCeti.UniformHypergraph r (Fin n)),
            (d / (r : ℝ)) * (n.choose (r - 1) : ℝ) ≤ (#H.edges : ℝ) →
            ((r - 1)! : ℝ) * (n.choose (r - 1) : ℝ) * fallingPower d #T.edges ≤
              (T.injHomCount H : ℝ)) :=
  rfl

/-- `HypergraphCountingConjecture` implies `KalaiConjecture`. -/
theorem hypergraphCountingConjecture_implies_kalaiConjecture
    (hconj : HypergraphCountingConjecture) : KalaiConjecture := by
  intro r n t hr hrn U _ _ T hT hV ht
  have hnot_empty : ¬ T.Embeds (TauCeti.UniformHypergraph.empty r (Fin n)) := by
    rw [TauCeti.UniformHypergraph.embeds_iff]
    rintro ⟨f, hf⟩
    obtain ⟨e, he⟩ := hT.edges_nonempty
    have hmem := (TauCeti.UniformHypergraph.isHom_iff.mp
      (TauCeti.UniformHypergraph.isEmbed_iff.mp hf).2) e he
    rw [TauCeti.UniformHypergraph.edges_empty] at hmem
    exact Finset.notMem_empty _ hmem
  rcases TauCeti.UniformHypergraph.exists_not_embeds_card_edges_eq_singleTuranNumber hnot_empty with
    ⟨H, hHfree, hHcard⟩
  rw [← hHcard, ← ht]
  by_contra hlt
  push Not at hlt
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hch_pos : (0 : ℝ) < (n.choose (r - 1) : ℝ) :=
    by exact_mod_cast Nat.choose_pos (by omega : r - 1 ≤ n)
  let d : ℝ := (r : ℝ) * (#H.edges : ℝ) / (n.choose (r - 1) : ℝ)
  have hd_gt : (#T.edges : ℝ) - 1 < d := by
    dsimp [d]
    rw [lt_div_iff₀ hch_pos]
    have hmul := mul_lt_mul_of_pos_left hlt hr_pos
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    have hdiv : (r : ℝ) * ((((#T.edges : ℝ) - 1) / (r : ℝ)) * (n.choose (r - 1) : ℝ)) =
        ((#T.edges : ℝ) - 1) * (n.choose (r - 1) : ℝ) := by
      field_simp [hr_ne]
    linarith
  have hd_eq : (d / (r : ℝ)) * (n.choose (r - 1) : ℝ) ≤ (#H.edges : ℝ) := by
    dsimp [d]
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    have hch_ne : (n.choose (r - 1) : ℝ) ≠ 0 := hch_pos.ne'
    field_simp [hr_ne, hch_ne]
    exact le_rfl
  have hcount := hconj hr hrn d T hT hV hd_gt.le H hd_eq
  have hfac_pos : (0 : ℝ) < ((r - 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos (r - 1)
  have hfall_pos : 0 < fallingPower d #T.edges := fallingPower_pos_of_lt hd_gt
  have hpos : (0 : ℝ) < (T.injHomCount H : ℝ) := by
    have hprod : (0 : ℝ) < ((r - 1)! : ℝ) * (n.choose (r - 1) : ℝ) * fallingPower d #T.edges :=
      mul_pos (mul_pos hfac_pos hch_pos) hfall_pos
    linarith
  have hinj_pos : 0 < T.injHomCount H := by exact_mod_cast hpos
  exact hHfree (injHomCount_pos_iff_embeds.mp hinj_pos)

/-- `HypergraphCountingConjecture` implies `GraphTreeCountingConjecture` (`r = 2`). -/
theorem hypergraphCountingConjecture_implies_graphTreeCountingConjecture
    (hconj : HypergraphCountingConjecture) : GraphTreeCountingConjecture := by
  intro n d U _ _ T _ hT hU hd G _ hG
  have hT_card : #T.edgeFinset + 1 = Fintype.card U := by
    have hcard := hT.card_edgeFinset
    simpa using hcard
  have ht1 : 1 ≤ #T.edgeFinset := by omega
  by_cases hn2 : 2 ≤ n
  · have hT_edges_eq : #T.toUniformHypergraph.edges = #T.edgeFinset :=
      card_edges_toUniformHypergraph T
    have hG_edges_eq : #G.toUniformHypergraph.edges = #G.edgeFinset :=
      card_edges_toUniformHypergraph G
    have hG' : (d / (2 : ℝ)) * (n.choose (2 - 1) : ℝ) ≤ (#G.toUniformHypergraph.edges : ℝ) := by
      simpa [hG_edges_eq] using hG
    have hd' : (#T.toUniformHypergraph.edges : ℝ) - 1 ≤ d := by rwa [hT_edges_eq]
    have hcount := hconj (r := 2) (n := n) le_rfl hn2 d T.toUniformHypergraph
      (hT.toUniformHypergraph_isTightTree hU) (hT.biUnion_toUniformHypergraph_eq_univ hU)
      hd' G.toUniformHypergraph hG'
    rw [hT_edges_eq, SimpleGraph.injHomCount_toUniformHypergraph] at hcount
    simpa using hcount
  · rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
    · simp only [Nat.cast_zero, zero_mul]
      exact Nat.cast_nonneg _
    · have hG0 : #G.edgeFinset = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro s hs
        induction s using Sym2.ind with | _ a b =>
          have hab := SimpleGraph.mem_edgeFinset.mp hs
          exact hab.ne (Subsingleton.elim a b)
      rw [hG0, Nat.cast_zero, Nat.cast_one, mul_one] at hG
      have hd_nonpos : d ≤ 0 := by linarith
      have ht_one : #T.edgeFinset = 1 := by
        have hle : (#T.edgeFinset : ℝ) - 1 ≤ 0 := hd.trans hd_nonpos
        have ht_le : #T.edgeFinset ≤ 1 := by exact_mod_cast (by linarith : (#T.edgeFinset : ℝ) ≤ 1)
        omega
      have hd0 : d = 0 := by
        have h0 : (0 : ℝ) ≤ d := by
          have : (0 : ℝ) ≤ (#T.edgeFinset : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast ht1)
          exact this.trans hd
        linarith
      subst hd0
      rw [ht_one, fallingPower_succ, fallingPower_zero, Nat.cast_zero, sub_zero, mul_zero,
        mul_zero]
      exact Nat.cast_nonneg _

/-- `GraphTreeCountingConjecture` implies the Erdős–Sós bound for all finite simple-graph
trees. -/
theorem graphTreeCountingConjecture_implies_erdos_sos
    (hconj : GraphTreeCountingConjecture) {U V : Type*} [Fintype U] [Fintype V]
    (T : SimpleGraph U) [DecidableRel T.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : T.IsTree) (hU : 2 ≤ Fintype.card U)
    (hfree : ¬ ∃ f : U → V, Function.Injective f ∧ ∀ ⦃a b⦄, T.Adj a b → G.Adj (f a) (f b)) :
    2 * #G.edgeFinset ≤ (#T.edgeFinset - 1) * Fintype.card V := by
  classical
  by_cases hV0 : Fintype.card V = 0
  · have hG0 : #G.edgeFinset = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro s hs
      induction s using Sym2.ind with | _ a b =>
        have hpos := Fintype.card_pos_iff.mpr ⟨a⟩
        omega
    rw [hG0, mul_zero]
    exact Nat.zero_le _
  · have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV0)
    have hT_card : #T.edgeFinset + 1 = Fintype.card U := by
      have hcard := hT.card_edgeFinset
      simpa using hcard
    have ht1 : 1 ≤ #T.edgeFinset := by omega
    by_contra hlt
    push Not at hlt
    have hlt_real : ((#T.edgeFinset : ℝ) - 1) * (Fintype.card V : ℝ) <
        (2 : ℝ) * (#G.edgeFinset : ℝ) := by
      have h := (Nat.cast_lt (α := ℝ)).mpr hlt
      push_cast [Nat.cast_sub ht1] at h
      linarith
    let eU : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
    let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let T' : SimpleGraph (Fin (Fintype.card U)) := T.map eU.toEmbedding
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.map eV.toEmbedding
    have hT' : T'.IsTree := (SimpleGraph.Iso.map eU T).isTree_iff.mp hT
    have hT'_card : #T'.edgeFinset = #T.edgeFinset := SimpleGraph.card_edgeFinset_map _ T
    have hG'_card : #G'.edgeFinset = #G.edgeFinset := SimpleGraph.card_edgeFinset_map _ G
    let d : ℝ := (2 : ℝ) * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)
    have hd_gt : (#T'.edgeFinset : ℝ) - 1 < d := by
      dsimp [d]
      rw [lt_div_iff₀ hVpos, hT'_card]
      exact hlt_real
    have hd_edge : (d / 2) * (Fintype.card V : ℝ) ≤ (#G'.edgeFinset : ℝ) := by
      dsimp [d]
      rw [hG'_card]
      have hVne : (Fintype.card V : ℝ) ≠ 0 := hVpos.ne'
      field_simp [hVne]
      exact le_rfl
    have hcount := hconj d T' hT' (by simpa [Fintype.card_fin] using hU) hd_gt.le G' hd_edge
    have hfall_pos : 0 < fallingPower d #T'.edgeFinset := fallingPower_pos_of_lt hd_gt
    have hpos : (0 : ℝ) < (G'.labelledCopyCount T' : ℝ) := by
      have hprod : (0 : ℝ) < (Fintype.card V : ℝ) * fallingPower d #T'.edgeFinset :=
        mul_pos hVpos hfall_pos
      linarith
    have hNat : 0 < Nat.card {f : T' →g G' // Function.Injective f} := by
      rw [SimpleGraph.card_injective_hom_eq_labelledCopyCount]
      exact_mod_cast hpos
    obtain ⟨⟨f, hfinj⟩, _⟩ := Nat.card_pos_iff.mp hNat
    apply hfree
    refine ⟨eV.symm ∘ f ∘ eU,
      eV.symm.injective.comp (hfinj.comp eU.injective), fun a b hab ↦ ?_⟩
    have h1 : T'.Adj (eU a) (eU b) := SimpleGraph.map_adj_apply.mpr hab
    have h2 : G'.Adj (f (eU a)) (f (eU b)) := f.map_rel h1
    rcases h2 with ⟨_, x, y, hxy, hx, hy⟩
    have hx' : eV.symm (f (eU a)) = x := eV.symm_apply_eq.mpr hx.symm
    have hy' : eV.symm (f (eU b)) = y := eV.symm_apply_eq.mpr hy.symm
    simpa [hx', hy'] using hxy

end CountingConjectures

section Witnesses

/-- Concrete intended-domain non-vacuity and full-equality witness in uniformity `3`: the
non-path `4`-edge branching tight `3`-tree `branchingTightTreeThreeFin6` on `Fin 6` cannot embed
into `H = complete 3 (Fin 5)`, and `H` attains equality in both the shadow and binomial bounds
(`#H.edges = 10`, `#H.shadow = 10`, `3 * 10 = (4 - 1) * 10`). -/
theorem branchingTightTreeThreeFin6_complete_three_fin5_witness :
    let T := TauCeti.UniformHypergraph.branchingTightTreeThreeFin6
    let H := TauCeti.UniformHypergraph.complete 3 (Fin 5)
    T.IsTightTree ∧
      T.edges.biUnion id = Finset.univ ∧
      #T.edges = 4 ∧
      ¬ T.Embeds H ∧
      #H.edges = 10 ∧
      #H.shadow = 10 ∧
      3 * #H.edges = (#T.edges - 1) * #H.shadow ∧
      (#H.edges : ℝ) = (((#T.edges : ℝ) - 1) / 3) * (#H.shadow : ℝ) ∧
      (((#T.edges : ℝ) - 1) / 3) * (#H.shadow : ℝ) =
        (((#T.edges : ℝ) - 1) / 3) * ((Fintype.card (Fin 5)).choose (3 - 1) : ℝ) := by
  intro T H
  obtain ⟨hT, hedT, hbiT, _⟩ := TauCeti.UniformHypergraph.branchingTightTreeThreeFin6_isTightTree
  have hfree : ¬ T.Embeds H := by
    rw [TauCeti.UniformHypergraph.embeds_iff]
    rintro ⟨f, hf⟩
    have hinj := (TauCeti.UniformHypergraph.isEmbed_iff.mp hf).1
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hle
    omega
  have hedH : #H.edges = 10 := by
    rw [TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]
    decide
  have hsh_eq : H.shadow = (Finset.univ : Finset (Fin 5)).powersetCard 2 := by
    ext A
    rw [TauCeti.UniformHypergraph.mem_shadow_iff (by decide), Finset.mem_powersetCard]
    refine ⟨fun ⟨hA, _⟩ ↦ ⟨Finset.subset_univ A, hA⟩, fun ⟨_, hA⟩ ↦ ⟨hA, ?_⟩⟩
    have hcompl : 0 < #(Finset.univ \ A) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
        hA]
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hcompl
    have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
    refine ⟨insert v A, ?_, Finset.subset_insert v A⟩
    rw [TauCeti.UniformHypergraph.mem_edges_complete, Finset.card_insert_of_notMem hvA, hA]
  have hshH : #H.shadow = 10 := by
    rw [hsh_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have hc52 : (Fintype.card (Fin 5)).choose (3 - 1) = 10 := by
    rw [Fintype.card_fin]
    decide
  refine ⟨hT, hbiT, hedT, hfree, hedH, hshH, ?_, ?_, ?_⟩
  · rw [hedH, hedT, hshH]
  · rw [hedH, hedT, hshH]
    norm_num
  · rw [hshH, hc52]

/-- Concrete `r = 2` Erdős–Sós equality witness: the non-path `3`-edge star tree `K_{1,3}` on
`Fin 4` does not embed into `K_3 = (⊤ : SimpleGraph (Fin 3))`, which attains exact equality
`2 * #G.edgeFinset = (#T.edgeFinset - 1) * Fintype.card (Fin 3)` (`6 = (3 - 1) * 3`). -/
theorem starGraph_four_complete_two_fin3_witness :
    let T := SimpleGraph.starGraph (0 : Fin 4)
    let G : SimpleGraph (Fin 3) := ⊤
    T.IsTree ∧
      #T.edgeFinset = 3 ∧
      (¬ ∃ f : Fin 4 → Fin 3, Function.Injective f ∧ ∀ ⦃a b⦄, T.Adj a b → G.Adj (f a) (f b)) ∧
      #G.edgeFinset = 3 ∧
      2 * #G.edgeFinset = (#T.edgeFinset - 1) * Fintype.card (Fin 3) := by
  intro T G
  have hT := SimpleGraph.isTree_starGraph (0 : Fin 4)
  have hT_card : #T.edgeFinset = 3 := by
    have hed := hT.card_edgeFinset
    simpa [Fintype.card_fin] using hed
  have hfree : ¬ ∃ f : Fin 4 → Fin 3,
      Function.Injective f ∧ ∀ ⦃a b⦄, T.Adj a b → G.Adj (f a) (f b) := by
    rintro ⟨f, hinj, _⟩
    have hle := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hle
    omega
  have hG_card : #G.edgeFinset = 3 := by
    have hed : G.edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by
      ext s
      induction s using Sym2.ind with | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        fin_cases a <;> fin_cases b <;> decide
    rw [hed]
    decide
  refine ⟨hT, hT_card, hfree, hG_card, ?_⟩
  rw [hG_card, hT_card, Fintype.card_fin]

end Witnesses

end KalaiTightTrees
