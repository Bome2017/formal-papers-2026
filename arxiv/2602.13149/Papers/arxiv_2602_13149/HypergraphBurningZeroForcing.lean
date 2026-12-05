module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Pax Mallee, "Propagation
   processes on (hyper)graphs: where zero forcing and burning meet", arXiv:2602.13149 (v1),
   https://arxiv.org/abs/2602.13149v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.ZeroForcingComponents
public import PaperLib.Combinatorics.Hypergraph.BergePath
public import PaperLib.Combinatorics.Hypergraph.Burning
public import Papers.arxiv_2602_13149.HypergraphLeviBound

import PaperLib.Combinatorics.Hypergraph.ListColoring

/-!
# Improved Component Bound for Incidence Zero Forcing (`arXiv:2602.13149`, Theorem 3.3)

Formalizes the main improved upper bound from Section 3 of Aida Abiad
and Pax Mallee, *Propagation processes on (hyper)graphs: where zero forcing and burning meet*
(`main.tex`, `arXiv:2602.13149v1`):

- `nontrivialEdgeComponents`: connected components `C ∈ H.components` containing at least one
  non-singleton hyperedge `e ∈ E(H)`.
- `zeroForcingNumber_leviGraph_eq_sum_components`: connected-component additivity of `Z(IG(H))`.
- `zeroForcingNumber_leviGraph_add_nontrivialEdgeComponents_le` and
  `zeroForcingNumber_leviGraph_le_improved`: `Z(IG(H)) ≤ b_L(H) + |E(H)| - k` for every
  hypergraph `H` on a finite vertex set `V(H)`.

## Main declarations

- `nontrivialEdgeComponents`, `mem_nontrivialEdgeComponents_iff`
- `zeroForcingNumber_leviGraph_eq_sum_components`
- `zeroForcingNumber_leviGraph_add_nontrivialEdgeComponents_le`,
  `zeroForcingNumber_leviGraph_le_improved`

## Source correspondence

`main.tex` (`arXiv:2602.13149v1`), Section 3
(`\label{thm:improved bound}`, lines 965–1011).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_13149

open Hypergraph

/-! ### Component Decomposition and the Improved Incidence Bound -/

section ImprovedBound

/-- The set of connected components `C ∈ H.components` that contain at least one non-singleton
hyperedge (`|e| ≥ 2`) of `H`. -/
def nontrivialEdgeComponents {V : Type*} (H : Hypergraph V) : Set (Set V) :=
  {C ∈ H.components | ∃ e ∈ E(H), e ⊆ C ∧ e.Nontrivial}

/-- Membership characterization for `nontrivialEdgeComponents`. -/
lemma mem_nontrivialEdgeComponents_iff {V : Type*} {H : Hypergraph V} {C : Set V} :
    C ∈ nontrivialEdgeComponents H ↔ C ∈ H.components ∧ ∃ e ∈ E(H), e ⊆ C ∧ e.Nontrivial :=
  Iff.rfl

private lemma exists_ne_adj_of_reflTransGen {V : Type*} {H : Hypergraph V} {x y : V}
    (hrel : Relation.ReflTransGen H.Adj x y) (hne : x ≠ y) :
    ∃ w, x ≠ w ∧ H.Adj x w := by
  induction hrel with
  | refl => exact absurd rfl hne
  | @tail y' z _ hyz ih =>
    by_cases hxy : x = y'
    · exact ⟨z, hxy ▸ hne, hxy ▸ hyz⟩
    · exact ih hxy

private lemma exists_nontrivial_mem_edgeSet_of_isConnected {V : Type*} {H : Hypergraph V}
    (hconn : H.IsConnected) {e₀ : Set V} (he₀ : e₀ ∈ E(H)) (hnt₀ : e₀.Nontrivial)
    {v : V} (hv : v ∈ V(H)) :
    ∃ h ∈ E(H), v ∈ h ∧ h.Nontrivial := by
  by_cases hve₀ : v ∈ e₀
  · exact ⟨e₀, he₀, hve₀, hnt₀⟩
  · obtain ⟨a, ha⟩ := hnt₀.nonempty
    have hva : v ≠ a := fun h ↦ hve₀ (h ▸ ha)
    have hreach : Relation.ReflTransGen H.Adj v a :=
      ((isConnected_def H).mp hconn |>.2 hv (H.mem_vertexSet_of_mem_edgeSet he₀ ha)).2.2
    obtain ⟨w, hvw, e, he, hve, hwe⟩ := exists_ne_adj_of_reflTransGen hreach hva
    exact ⟨e, he, hve, ⟨v, hve, w, hwe, hvw⟩⟩

private lemma zeroForcingNumber_leviGraph_le_sub_one_of_isConnected {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) (hconn : H.IsConnected) {e₀ : Set V} (he₀ : e₀ ∈ E(H))
    (hnt₀ : e₀.Nontrivial) :
    H.leviGraph.zeroForcingNumber + 1 ≤ H.lazyBurningNumber + H.size := by
  classical
  have _ : Finite V(H) := hV.to_subtype
  have _ : Finite E(H) := (H.finite_edgeSet_of_finite_vertexSet hV).to_subtype
  obtain ⟨B, hB, hBcard⟩ := H.exists_isLazyBurningSet_ncard_eq
  have hLB : H.leviGraph.IsZeroForcingSet (H.leviLift B) :=
    (isLazyBurningSet_iff_isZeroForcingSet_leviGraph hB.subset_vertexSet).mp hB
  have hcardL : (H.leviLift B).ncard = H.lazyBurningNumber + H.size := by
    rw [H.ncard_leviLift hV hB.subset_vertexSet, hBcard]
  have hexZ' : ∃ Z' : Set (V(H) ⊕ E(H)),
      H.leviGraph.IsZeroForcingSet Z' ∧ Z'.ncard + 1 = H.lazyBurningNumber + H.size := by
    rcases B.eq_empty_or_nonempty with rfl | ⟨v, hvB⟩
    · obtain ⟨x₀, hx₀⟩ := (isConnected_def H).mp hconn |>.1
      have hne_step : (H.lazyBurnStep ∅).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hiter : ∀ n, (H.lazyBurnStep)^[n] ∅ = ∅ := fun n ↦ by
          induction n with
          | zero => rfl
          | succ n ih => rw [Function.iterate_succ_apply', ih, hemp]
        obtain ⟨n, hn⟩ := mem_lazyBurnClosure.mp (hB.vertexSet_subset hx₀)
        rw [hiter n] at hn
        exact hn
      obtain ⟨v, hvstep⟩ := hne_step
      have hvs : ∃ s ∈ E(H), v ∈ s ∧ s = {v} := by
        rcases mem_lazyBurnStep.mp hvstep with hv0 | ⟨s, hs, hvs, hs0⟩
        · exact False.elim hv0
        · refine ⟨s, hs, hvs, Set.eq_singleton_iff_unique_mem.mpr ⟨hvs, fun w hws ↦ ?_⟩⟩
          by_contra hwv
          exact hs0 ⟨hws, hwv⟩
      obtain ⟨s, hs, hvs, hseq⟩ := hvs
      have hvV : v ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet hs hvs
      obtain ⟨h, hh, hvh, hnt⟩ := exists_nontrivial_mem_edgeSet_of_isConnected hconn he₀ hnt₀ hvV
      have hsh : (⟨s, hs⟩ : E(H)) ≠ ⟨h, hh⟩ := by
        intro heq
        have hss : s.Subsingleton := hseq ▸ Set.subsingleton_singleton
        have hsheq : s = h := congrArg Subtype.val heq
        exact hnt.not_subsingleton (hsheq ▸ hss)
      let vNode : V(H) ⊕ E(H) := Sum.inl ⟨v, hvV⟩
      let sNode : V(H) ⊕ E(H) := Sum.inr ⟨s, hs⟩
      let hNode : V(H) ⊕ E(H) := Sum.inr ⟨h, hh⟩
      let Z' : Set (V(H) ⊕ E(H)) := H.leviLift ∅ \ {hNode}
      have hsZ' : sNode ∈ Z' := ⟨mem_leviLift_inr, fun eq ↦ hsh (Sum.inr.inj eq)⟩
      have hv1 : vNode ∈ H.leviGraph.zeroForcingStep Z' := by
        rw [SimpleGraph.mem_zeroForcingStep]
        refine Or.inr ⟨sNode, hsZ', fun hv ↦ absurd hv.1 (by simp [vNode]),
          H.leviGraph_adj_inr_inl.mpr hvs, fun w hw _ ↦ ?_⟩
        rcases w with w' | e
        · have hw's : w'.1 ∈ s := H.leviGraph_adj_inr_inl.mp hw
          rw [hseq, Set.mem_singleton_iff] at hw's
          exact congrArg Sum.inl (Subtype.ext hw's)
        · exact absurd hw H.not_leviGraph_adj_inr_inr
      have hZ1_sub : H.leviLift ∅ ⊆ (H.leviGraph.zeroForcingStep)^[2] Z' := by
        intro x hx
        rw [Function.iterate_succ_apply', Function.iterate_one]
        by_cases hxh : x = hNode
        · subst hxh
          by_cases hh1 : hNode ∈ H.leviGraph.zeroForcingStep Z'
          · exact H.leviGraph.subset_zeroForcingStep _ hh1
          · rw [SimpleGraph.mem_zeroForcingStep]
            refine Or.inr ⟨vNode, hv1, hh1, H.leviGraph_adj_inl_inr.mpr hvh, fun w hw hw1 ↦ ?_⟩
            rcases w with w' | e
            · exact absurd hw H.not_leviGraph_adj_inl_inl
            · by_contra hne
              exact hw1 (H.leviGraph.subset_zeroForcingStep Z' ⟨mem_leviLift_inr, hne⟩)
        · exact H.leviGraph.subset_zeroForcingStep _
            (H.leviGraph.subset_zeroForcingStep Z' ⟨hx, hxh⟩)
      have hcardZ' : Z'.ncard + 1 = (H.leviLift ∅).ncard :=
        Set.ncard_sdiff_singleton_add_one (mem_leviLift_inr : hNode ∈ H.leviLift ∅)
          (Set.toFinite _)
      exact ⟨Z', isZeroForcingSet_of_subset_zeroForcingStep_iterate hLB 2 hZ1_sub,
        hcardZ'.trans hcardL⟩
    · have hvV : v ∈ V(H) := hB.subset_vertexSet hvB
      obtain ⟨h, hh, hvh, -⟩ := exists_nontrivial_mem_edgeSet_of_isConnected hconn he₀ hnt₀ hvV
      let vNode : V(H) ⊕ E(H) := Sum.inl ⟨v, hvV⟩
      let hNode : V(H) ⊕ E(H) := Sum.inr ⟨h, hh⟩
      let Z' : Set (V(H) ⊕ E(H)) := H.leviLift B \ {hNode}
      have hvZ' : vNode ∈ Z' := ⟨mem_leviLift_inl.mpr hvB, (by simp [vNode, hNode])⟩
      have hstep : H.leviLift B ⊆ H.leviGraph.zeroForcingStep Z' := by
        intro x hx
        by_cases hxh : x = hNode
        · rw [hxh, SimpleGraph.mem_zeroForcingStep]
          refine Or.inr ⟨vNode, hvZ', fun hhZ' ↦ hhZ'.2 rfl,
            H.leviGraph_adj_inl_inr.mpr hvh, fun w hw hwZ' ↦ ?_⟩
          rcases w with w' | e
          · exact absurd hw H.not_leviGraph_adj_inl_inl
          · by_contra hne
            exact hwZ' ⟨mem_leviLift_inr, hne⟩
        · exact H.leviGraph.subset_zeroForcingStep Z' ⟨hx, hxh⟩
      have hcardZ' : Z'.ncard + 1 = (H.leviLift B).ncard :=
        Set.ncard_sdiff_singleton_add_one (mem_leviLift_inr : hNode ∈ H.leviLift B)
          (Set.toFinite _)
      exact ⟨Z', isZeroForcingSet_of_subset_zeroForcingStep_iterate hLB 1 (by simpa using hstep),
        hcardZ'.trans hcardL⟩
  obtain ⟨Z', hZ', hZ'card⟩ := hexZ'
  have hle := H.leviGraph.zeroForcingNumber_le_of_isZeroForcingSet hZ'
  omega

private def compSlice {V : Type*} (H : Hypergraph V) (C : Set V) : Set (V(H) ⊕ E(H)) :=
  {x | (∀ v, x = Sum.inl v → v.1 ∈ C) ∧ (∀ e, x = Sum.inr e → e.1 ⊆ C)}

private lemma compSlice_closed {V : Type*} (H : Hypergraph V) {C : Set V}
    (hC : C ∈ H.components) :
    ∀ u ∈ compSlice H C, ∀ v, H.leviGraph.Adj u v → v ∈ compSlice H C := by
  intro u hu v hadj
  rcases u with u' | e <;> rcases v with v' | f
  · exact absurd hadj H.not_leviGraph_adj_inl_inl
  · have huC : u'.1 ∈ C := hu.1 u' rfl
    have huf : u'.1 ∈ f.1 := H.leviGraph_adj_inl_inr.mp hadj
    have hfC : f.1 ⊆ C := H.subset_of_mem_components_of_mem_edgeSet hC f.2 huC huf
    exact ⟨fun _ h ↦ (by cases h), fun g h ↦ (Sum.inr.inj h) ▸ hfC⟩
  · have heC : e.1 ⊆ C := hu.2 e rfl
    have hve : v'.1 ∈ e.1 := H.leviGraph_adj_inr_inl.mp hadj
    exact ⟨fun w h ↦ (Sum.inl.inj h) ▸ heC hve, fun _ h ↦ (by cases h)⟩
  · exact absurd hadj H.not_leviGraph_adj_inr_inr

private def compSliceLeviIso {V : Type*} (H : Hypergraph V) {C : Set V} (hC : C ∈ H.components) :
    H.leviGraph.induce (compSlice H C) ≃g (H.induce C).leviGraph where
  toFun x :=
    match x with
    | ⟨Sum.inl v, hx⟩ =>
      Sum.inl ⟨v.1, by rw [H.induce_vertexSet_of_mem_components hC]; exact hx.1 v rfl⟩
    | ⟨Sum.inr e, hx⟩ => Sum.inr ⟨e.1, mem_induce_edgeSet_iff.mpr ⟨e.2, hx.2 e rfl⟩⟩
  invFun y :=
    match y with
    | Sum.inl v => ⟨Sum.inl ⟨v.1, H.subset_vertexSet_of_mem_components hC
        ((H.induce_vertexSet_of_mem_components hC).subset v.2)⟩,
        ⟨fun _ h ↦ (Sum.inl.inj h) ▸
          ((H.induce_vertexSet_of_mem_components hC).subset v.2),
          fun _ h ↦ (by cases h)⟩⟩
    | Sum.inr e => ⟨Sum.inr ⟨e.1, (mem_induce_edgeSet_iff.mp e.2).1⟩,
        ⟨fun _ h ↦ (by cases h), fun _ h ↦ (Sum.inr.inj h) ▸
          (mem_induce_edgeSet_iff.mp e.2).2⟩⟩
  left_inv x := by
    rcases x with ⟨v | e, hx⟩ <;> rfl
  right_inv y := by
    rcases y with v | e <;> rfl
  map_rel_iff' := by
    rintro ⟨u | e, hu⟩ ⟨v | f, hv⟩
    · dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
      simp only [SimpleGraph.induce_adj]
      exact iff_of_false ((H.induce C).not_leviGraph_adj_inl_inl) H.not_leviGraph_adj_inl_inl
    · dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
      simp only [SimpleGraph.induce_adj, (H.induce C).leviGraph_adj_inl_inr,
        H.leviGraph_adj_inl_inr]
    · dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
      simp only [SimpleGraph.induce_adj, (H.induce C).leviGraph_adj_inr_inl,
        H.leviGraph_adj_inr_inl]
    · dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
      simp only [SimpleGraph.induce_adj]
      exact iff_of_false ((H.induce C).not_leviGraph_adj_inr_inr) H.not_leviGraph_adj_inr_inr

private lemma zeroForcingNumber_eq_sum_of_closed_partition {α ι : Type*} [Finite α]
    (G : SimpleGraph α) (ℱ : Finset ι) (S : ι → Set α)
    (hclosed : ∀ i ∈ ℱ, ∀ u ∈ S i, ∀ v, G.Adj u v → v ∈ S i)
    (hdisj : (ℱ : Set ι).PairwiseDisjoint S)
    (hcov : ∀ x : α, ∃ i ∈ ℱ, x ∈ S i) :
    G.zeroForcingNumber = ∑ i ∈ ℱ, (G.induce (S i)).zeroForcingNumber := by
  classical
  have hisZF : ∀ B : Set α,
      G.IsZeroForcingSet B ↔ ∀ i ∈ ℱ, (G.induce (S i)).IsZeroForcingSet (Subtype.val ⁻¹' B) := by
    intro B
    simp only [SimpleGraph.isZeroForcingSet_iff, Set.eq_univ_iff_forall]
    refine ⟨fun h i hi x ↦ ?_, fun h x ↦ ?_⟩
    · have hx : x.1 ∈ G.zeroForcingClosure B ∩ S i := ⟨h x.1, x.2⟩
      rw [G.zeroForcingClosure_inter_of_closed (hclosed i hi) B] at hx
      exact Subtype.val_injective.mem_set_image.mp hx
    · obtain ⟨i, hi, hxi⟩ := hcov x
      have hx : x ∈ Subtype.val '' ((G.induce (S i)).zeroForcingClosure (Subtype.val ⁻¹' B)) :=
        ⟨⟨x, hxi⟩, h i hi ⟨x, hxi⟩, rfl⟩
      rw [← G.zeroForcingClosure_inter_of_closed (hclosed i hi) B] at hx
      exact hx.1
  have hncard_sum : ∀ B : Set α,
      B.ncard = ∑ i ∈ ℱ, (Subtype.val ⁻¹' B : Set (S i)).ncard := by
    intro B
    let f : ι → Set α := fun i ↦ B ∩ S i
    have hf_disj : (ℱ : Set ι).PairwiseDisjoint f :=
      fun i hi j hj hne ↦ (hdisj hi hj hne).mono Set.inter_subset_right Set.inter_subset_right
    have hf_eq : B = ⋃ i ∈ ℱ, f i := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_prop, f]
      exact ⟨fun hx ↦ let ⟨i, hi, hxi⟩ := hcov x; ⟨i, hi, hx, hxi⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
    have hsum_bi : B.ncard = ∑ i ∈ ℱ, (B ∩ S i).ncard := by
      have hfin : ∀ i ∈ ℱ, (B ∩ S i).Finite := fun _ _ ↦ Set.toFinite _
      let _ := Fintype.ofFinite α
      have hcard_eq : (B.toFinset.card : ℕ) = ∑ i ∈ ℱ, ((B ∩ S i).toFinset.card : ℕ) := by
        have hdisjF : (ℱ : Set ι).PairwiseDisjoint (fun i ↦ (B ∩ S i).toFinset) :=
          fun i hi j hj hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
            Set.disjoint_left.mp (hf_disj hi hj hne) (Set.mem_toFinset.mp hx₁)
              (Set.mem_toFinset.mp hx₂)
        have hU : B.toFinset = ℱ.biUnion (fun i ↦ (B ∩ S i).toFinset) := by
          ext x
          simp only [Set.mem_toFinset, Finset.mem_biUnion]
          exact ⟨fun hx ↦ let ⟨i, hi, hxi⟩ := hcov x; ⟨i, hi, hx, hxi⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
        rw [hU, Finset.card_biUnion hdisjF]
      simpa [Set.ncard_eq_toFinset_card'] using hcard_eq
    rw [hsum_bi]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Set.ncard_image_of_injective (Subtype.val ⁻¹' B : Set (S i)) Subtype.val_injective,
      Subtype.image_preimage_coe, Set.inter_comm]
  refine le_antisymm ?_ ?_
  · choose Bi hBi hBicard using fun i : ι ↦ (G.induce (S i)).exists_isZeroForcingSet_ncard_eq
    let B : Set α := ⋃ i ∈ ℱ, Subtype.val '' Bi i
    have hpre : ∀ i ∈ ℱ, (Subtype.val ⁻¹' B : Set (S i)) = Bi i := by
      intro i hi
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Subtype.exists, B]
      refine ⟨?_, fun hx ↦ ⟨i, hi, x.1, x.2, hx, rfl⟩⟩
      rintro ⟨j, hj, v, hv, hvBj, hvx⟩
      have hij : j = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hj hi hne) hv (hvx ▸ x.2)
      subst hij
      rcases x with ⟨xval, hxval⟩
      dsimp at hvx
      subst hvx
      exact hvBj
    have hB : G.IsZeroForcingSet B := (hisZF B).mpr fun i hi ↦ hpre i hi ▸ hBi i
    have hBcard : B.ncard = ∑ i ∈ ℱ, (G.induce (S i)).zeroForcingNumber := by
      rw [hncard_sum B]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hpre i hi, hBicard i]
    exact hBcard ▸ G.zeroForcingNumber_le_of_isZeroForcingSet hB
  · obtain ⟨B, hB, hcard⟩ := G.exists_isZeroForcingSet_ncard_eq
    have hBi := (hisZF B).mp hB
    rw [← hcard, hncard_sum B]
    exact Finset.sum_le_sum fun i hi ↦ (G.induce (S i)).zeroForcingNumber_le_of_isZeroForcingSet
      (hBi i hi)

/-- When `H` has finite vertex set and nonempty hyperedges, the zero forcing number of
`H.leviGraph` splits additively over the connected components `H.components`. -/
lemma zeroForcingNumber_leviGraph_eq_sum_components {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    H.leviGraph.zeroForcingNumber =
      ∑ C ∈ (H.finite_components hV).toFinset, (H.induce C).leviGraph.zeroForcingNumber := by
  classical
  let ℱ := (H.finite_components hV).toFinset
  have _ : Finite (V(H) ⊕ E(H)) := by
    have _ : Finite V(H) := hV.to_subtype
    have _ : Finite E(H) := (H.finite_edgeSet_of_finite_vertexSet hV).to_subtype
    infer_instance
  have hclosed : ∀ C ∈ ℱ, ∀ u ∈ compSlice H C, ∀ v,
      H.leviGraph.Adj u v → v ∈ compSlice H C := fun C hC ↦
    compSlice_closed H ((Set.Finite.mem_toFinset _).mp hC)
  have hdisj : (ℱ : Set (Set V)).PairwiseDisjoint (compSlice H) := by
    intro C₁ hC₁ C₂ hC₂ hneC
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 : C₁ ∈ H.components := (Set.Finite.mem_toFinset _).mp hC₁
    have h2 : C₂ ∈ H.components := (Set.Finite.mem_toFinset _).mp hC₂
    rcases x with v | e
    · exact Set.disjoint_left.mp (H.pairwiseDisjoint_components h1 h2 hneC)
        (hx₁.1 v rfl) (hx₂.1 v rfl)
    · obtain ⟨u, hue⟩ := (hasNonemptyEdges_def H).mp hne e.1 e.2
      exact Set.disjoint_left.mp (H.pairwiseDisjoint_components h1 h2 hneC)
        (hx₁.2 e rfl hue) (hx₂.2 e rfl hue)
  have hcov : ∀ x : V(H) ⊕ E(H), ∃ C ∈ ℱ, x ∈ compSlice H C := by
    intro x
    rcases x with v | e
    · refine ⟨H.componentOf v.1,
        (Set.Finite.mem_toFinset _).mpr (H.componentOf_mem_components v.2),
        fun w h ↦ (Sum.inl.inj h) ▸ H.mem_componentOf_self v.2, fun _ h ↦ (by cases h)⟩
    · obtain ⟨C, ⟨hC, heC⟩, -⟩ := H.existsUnique_mem_components_of_mem_edgeSet hne e.2
      exact ⟨C, (Set.Finite.mem_toFinset _).mpr hC, fun _ h ↦ (by cases h),
        fun f h ↦ (Sum.inr.inj h) ▸ heC⟩
  rw [zeroForcingNumber_eq_sum_of_closed_partition H.leviGraph ℱ (compSlice H) hclosed hdisj hcov]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  exact (compSliceLeviIso H ((Set.Finite.mem_toFinset _).mp hC)).zeroForcingNumber_eq

private lemma zeroForcingNumber_leviGraph_add_nontrivial_of_nonempty {V : Type*}
    {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    H.leviGraph.zeroForcingNumber + (nontrivialEdgeComponents H).ncard ≤
      H.lazyBurningNumber + H.size := by
  classical
  let ℱ := (H.finite_components hV).toFinset
  let ℱ_nt := ℱ.filter fun C ↦ ∃ e ∈ E(H), e ⊆ C ∧ e.Nontrivial
  have hntFin : (nontrivialEdgeComponents H).Finite :=
    (H.finite_components hV).subset (fun _ h ↦ h.1)
  have hnt_finset : ℱ_nt = hntFin.toFinset := by
    ext C
    simp only [ℱ_nt, ℱ, Finset.mem_filter, Set.Finite.mem_toFinset, nontrivialEdgeComponents,
      Set.mem_ofPred_eq]
  have hnt_card : (nontrivialEdgeComponents H).ncard = ℱ_nt.card := by
    rw [hnt_finset, Set.ncard_eq_toFinset_card _ hntFin]
  have hbound : ∀ C ∈ ℱ,
      (H.induce C).leviGraph.zeroForcingNumber + (if C ∈ ℱ_nt then 1 else 0) ≤
        (H.induce C).lazyBurningNumber + (H.induce C).size := by
    intro C hC
    have hC' : C ∈ H.components := (Set.Finite.mem_toFinset _).mp hC
    have hVC : V(H.induce C).Finite := by
      rw [H.induce_vertexSet_of_mem_components hC']
      exact hV.subset (H.subset_vertexSet_of_mem_components hC')
    by_cases hCnt : C ∈ ℱ_nt
    · simp only [hCnt, ↓reduceIte]
      have hmem := (Finset.mem_filter.mp hCnt).2
      obtain ⟨e₀, he₀, he₀C, hnt₀⟩ := hmem
      exact zeroForcingNumber_leviGraph_le_sub_one_of_isConnected hVC
        (H.isConnected_induce_of_mem_components hC') (mem_induce_edgeSet_iff.mpr ⟨he₀, he₀C⟩)
        hnt₀
    · simp only [hCnt, ↓reduceIte, add_zero]
      exact (H.induce C).zeroForcingNumber_leviGraph_le_lazyBurningNumber_add_size hVC
  have hsum := Finset.sum_le_sum hbound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← zeroForcingNumber_leviGraph_eq_sum_components hV hne,
    ← H.lazyBurningNumber_eq_sum_components hV,
    ← H.size_eq_sum_induce_components hV hne] at hsum
  have hsum_nt : (∑ C ∈ ℱ, if C ∈ ℱ_nt then 1 else 0) = ℱ_nt.card := by
    have hsub : ℱ_nt ⊆ ℱ := Finset.filter_subset _ _
    simp [Finset.inter_eq_right.mpr hsub]
  rw [hsum_nt, ← hnt_card] at hsum
  exact hsum

private def stripEmptyEdges {V : Type*} (H : Hypergraph V) : Hypergraph V where
  vertexSet := V(H)
  edgeSet := E(H) \ {∅}
  subset_vertexSet_of_mem_edgeSet' := fun _ he ↦ H.subset_vertexSet_of_mem_edgeSet he.1

private lemma stripEmptyEdges_hasNonemptyEdges {V : Type*} (H : Hypergraph V) :
    (stripEmptyEdges H).HasNonemptyEdges := fun _ he ↦
  Set.nonempty_iff_ne_empty.mpr he.2

private lemma stripEmptyEdges_adj {V : Type*} (H : Hypergraph V) (u v : V) :
    (stripEmptyEdges H).Adj u v ↔ H.Adj u v := by
  constructor
  · rintro ⟨e, he, hu, hv⟩
    exact ⟨e, he.1, hu, hv⟩
  · rintro ⟨e, he, hu, hv⟩
    exact ⟨e, ⟨he, Set.nonempty_iff_ne_empty.mp ⟨u, hu⟩⟩, hu, hv⟩

private lemma stripEmptyEdges_components {V : Type*} (H : Hypergraph V) :
    (stripEmptyEdges H).components = H.components := by
  have hreach : ∀ u v : V, (stripEmptyEdges H).VertReachable u v ↔ H.VertReachable u v := by
    intro u v
    change (u ∈ V(H) ∧ v ∈ V(H) ∧ Relation.ReflTransGen (stripEmptyEdges H).Adj u v) ↔
      (u ∈ V(H) ∧ v ∈ V(H) ∧ Relation.ReflTransGen H.Adj u v)
    have hrel : Relation.ReflTransGen (stripEmptyEdges H).Adj = Relation.ReflTransGen H.Adj := by
      congr 1; funext x y; exact propext (stripEmptyEdges_adj H x y)
    rw [hrel]
  have hcompOf : ∀ u : V, (stripEmptyEdges H).componentOf u = H.componentOf u := fun u ↦ by
    ext v; simp [mem_componentOf_iff, hreach u v]
  ext C
  simp only [mem_components_iff]
  refine ⟨fun ⟨u, hu, hC⟩ ↦ ⟨u, hu, hcompOf u ▸ hC⟩, fun ⟨u, hu, hC⟩ ↦ ⟨u, hu, ?_⟩⟩
  rwa [hcompOf]

private lemma stripEmptyEdges_nontrivialEdgeComponents {V : Type*} (H : Hypergraph V) :
    nontrivialEdgeComponents (stripEmptyEdges H) = nontrivialEdgeComponents H := by
  ext C
  simp only [mem_nontrivialEdgeComponents_iff]
  rw [stripEmptyEdges_components]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨e, he, heC, hnt⟩
    exact ⟨e, he.1, heC, hnt⟩
  · rintro ⟨e, he, heC, hnt⟩
    exact ⟨e, ⟨he, Set.nonempty_iff_ne_empty.mp hnt.nonempty⟩, heC, hnt⟩

private lemma stripEmptyEdges_lazyBurnStep {V : Type*} (H : Hypergraph V) (S : Set V) :
    (stripEmptyEdges H).lazyBurnStep S = H.lazyBurnStep S := by
  ext v
  simp only [mem_lazyBurnStep, stripEmptyEdges, Set.mem_sdiff, Set.mem_singleton_iff]
  refine or_congr_right ⟨fun ⟨e, he, hve, hsub⟩ ↦ ⟨e, he.1, hve, hsub⟩,
    fun ⟨e, he, hve, hsub⟩ ↦ ⟨e, ⟨he, Set.nonempty_iff_ne_empty.mp ⟨v, hve⟩⟩, hve, hsub⟩⟩

private lemma stripEmptyEdges_lazyBurningNumber {V : Type*} (H : Hypergraph V) :
    (stripEmptyEdges H).lazyBurningNumber = H.lazyBurningNumber := by
  have hcl : ∀ B : Set V, (stripEmptyEdges H).lazyBurnClosure B = H.lazyBurnClosure B := by
    intro B
    have hiter : ∀ n, ((stripEmptyEdges H).lazyBurnStep)^[n] B = (H.lazyBurnStep)^[n] B := fun n ↦
      Nat.rec rfl (fun _ ih ↦ by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          stripEmptyEdges_lazyBurnStep]) n
    ext v; simp [mem_lazyBurnClosure, hiter]
  have hLB : ∀ B : Set V, (stripEmptyEdges H).IsLazyBurningSet B ↔ H.IsLazyBurningSet B := by
    intro B
    simp only [isLazyBurningSet_iff]
    rw [show V(stripEmptyEdges H) = V(H) from rfl, hcl]
  simp only [lazyBurningNumber_def, hLB]

private lemma zeroForcingNumber_leviGraph_of_empty_mem {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) (h0 : ∅ ∈ E(H)) :
    H.leviGraph.zeroForcingNumber = (stripEmptyEdges H).leviGraph.zeroForcingNumber + 1 := by
  classical
  have _ : Finite V(H) := hV.to_subtype
  have _ : Finite E(H) := (H.finite_edgeSet_of_finite_vertexSet hV).to_subtype
  have _ : Finite V(stripEmptyEdges H) := hV.to_subtype
  have _ : Finite E(stripEmptyEdges H) :=
    ((stripEmptyEdges H).finite_edgeSet_of_finite_vertexSet hV).to_subtype
  let emptyE : E(H) := ⟨∅, h0⟩
  let iso : H.leviGraph ≃g ((stripEmptyEdges H).leviGraph ⊕g (⊥ : SimpleGraph Unit)) :=
    { toFun := fun x ↦
        match x with
        | Sum.inl v => Sum.inl (Sum.inl v)
        | Sum.inr f =>
          if hf : f.1 = ∅ then Sum.inr () else Sum.inl (Sum.inr ⟨f.1, f.2, hf⟩)
      invFun := fun y ↦
        match y with
        | Sum.inl (Sum.inl v) => Sum.inl v
        | Sum.inl (Sum.inr f) => Sum.inr ⟨f.1, f.2.1⟩
        | Sum.inr () => Sum.inr emptyE
      left_inv := fun x ↦ by
        rcases x with v | f
        · rfl
        · by_cases hf : f.1 = ∅
          · simp only [hf, ↓reduceDIte]
            exact congrArg Sum.inr (Subtype.ext hf.symm)
          · simp [hf]
      right_inv := fun y ↦ by
        rcases y with (v | f) | u
        · rfl
        · have hne0 : f.1 ≠ ∅ := f.2.2
          simp [hne0]
        · rcases u with ⟨⟩; simp [emptyE]
      map_rel_iff' := by
        intro x y
        dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
        rcases x with u | e <;> rcases y with v | f
        · rw [SimpleGraph.sum_adj]
          exact iff_of_false ((stripEmptyEdges H).not_leviGraph_adj_inl_inl)
            H.not_leviGraph_adj_inl_inl
        · by_cases hf : f.1 = ∅
          · simp only [hf, ↓reduceDIte]
            refine iff_of_false (by simp [SimpleGraph.sum_adj]) ?_
            rw [H.leviGraph_adj_inl_inr, hf]
            exact Set.notMem_empty _
          · simp only [hf, ↓reduceDIte, SimpleGraph.sum_adj]
            exact (stripEmptyEdges H).leviGraph_adj_inl_inr.trans H.leviGraph_adj_inl_inr.symm
        · by_cases he : e.1 = ∅
          · simp only [he, ↓reduceDIte]
            refine iff_of_false (by simp) ?_
            rw [H.leviGraph_adj_inr_inl, he]
            exact Set.notMem_empty _
          · simp only [he, ↓reduceDIte, SimpleGraph.sum_adj]
            exact (stripEmptyEdges H).leviGraph_adj_inr_inl.trans H.leviGraph_adj_inr_inl.symm
        · by_cases he : e.1 = ∅ <;> by_cases hf : f.1 = ∅ <;> simp only [he, hf, ↓reduceDIte]
          · exact iff_of_false (by simp) H.not_leviGraph_adj_inr_inr
          · exact iff_of_false (by simp) H.not_leviGraph_adj_inr_inr
          · exact iff_of_false (by simp) H.not_leviGraph_adj_inr_inr
          · rw [SimpleGraph.sum_adj]
            exact iff_of_false ((stripEmptyEdges H).not_leviGraph_adj_inr_inr)
              H.not_leviGraph_adj_inr_inr }
  rw [iso.zeroForcingNumber_eq, SimpleGraph.zeroForcingNumber_sum,
    SimpleGraph.zeroForcingNumber_bot, Nat.card_unique]

/-- Additive form of the improved incidence zero forcing bound: for every hypergraph `H` on a
finite vertex set `V(H)`, letting `k = (nontrivialEdgeComponents H).ncard` be the number of
connected components containing at least one non-singleton hyperedge,
`Z(IG(H)) + k ≤ b_L(H) + |E(H)|`. -/
theorem zeroForcingNumber_leviGraph_add_nontrivialEdgeComponents_le {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) :
    H.leviGraph.zeroForcingNumber + (nontrivialEdgeComponents H).ncard ≤
      H.lazyBurningNumber + H.size := by
  by_cases h0 : (∅ : Set V) ∈ E(H)
  · have hH' := zeroForcingNumber_leviGraph_add_nontrivial_of_nonempty
      (H := stripEmptyEdges H) hV (stripEmptyEdges_hasNonemptyEdges H)
    have hEcard : H.size = (stripEmptyEdges H).size + 1 := by
      have hfinE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
      rw [size_def, size_def, show E(stripEmptyEdges H) = E(H) \ {∅} from rfl,
        ← Set.ncard_sdiff_singleton_add_one h0 hfinE]
    rw [zeroForcingNumber_leviGraph_of_empty_mem hV h0,
      ← stripEmptyEdges_nontrivialEdgeComponents H, ← stripEmptyEdges_lazyBurningNumber H, hEcard]
    omega
  · have hne : H.HasNonemptyEdges := hasNonemptyEdges_iff_empty_notMem.mpr h0
    exact zeroForcingNumber_leviGraph_add_nontrivial_of_nonempty hV hne

/-- Improved sharp incidence zero forcing upper bound: for every hypergraph `H` on a finite vertex
set `V(H)`, letting `k = (nontrivialEdgeComponents H).ncard` be the number of connected
components containing at least one non-singleton hyperedge, `Z(IG(H)) ≤ b_L(H) + |E(H)| - k`. -/
theorem zeroForcingNumber_leviGraph_le_improved {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) :
    H.leviGraph.zeroForcingNumber ≤
      H.lazyBurningNumber + H.size - (nontrivialEdgeComponents H).ncard :=
  Nat.le_sub_of_add_le (zeroForcingNumber_leviGraph_add_nontrivialEdgeComponents_le hV)

end ImprovedBound

end Papers.arxiv_2602_13149
