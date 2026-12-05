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
public import PaperLib.Combinatorics.Hypergraph.Burning
public import Papers.arxiv_2602_13149.HypergraphBurningZeroForcing

import PaperLib.Combinatorics.Hypergraph.ListColoring
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Tightness of the Improved Incidence Bound (`arXiv:2602.13149`, Section 3)

Formalizes the tightness examples and infinite equality family from Section 3 of Aida Abiad and
Pax Mallee, *Propagation processes on (hyper)graphs:
where zero forcing and burning meet* (`main.tex`,
`arXiv:2602.13149v1`):

1. **Example 3.4**:
   `exampleThreeFourHypergraph` on `Fin 7` with hyperedges `{0, 1, 2}` and `{3, 4, 5, 6}`,
   satisfying `b_L = 5`, `Z(IG) = 5`, `|E| = 2`, `k = 2`, and `Z(IG) = b_L + |E| - k`.
2. **Proposition 3.5**:
   general multi-component single-full-edge equality theorem
   `eq_improved_bound_of_single_full_edge_components` and explicit pairwise non-isomorphic infinite
   equality family `exists_infinite_hypergraphs_eq_improved_bound`.
3. **Example 3.6**:
   `exampleThreeSixHypergraph` on `Fin 4` with hyperedges `{1, 2, 3}` and `{0, 1, 2, 3}`,
   satisfying `b_L = 2`, `Z(IG) = 3`, `|E| = 2`, `k = 1`, and attaining equality with more than one
   hyperedge in a single connected component.

## Main declarations

- `exampleThreeFourHypergraph`, `exampleThreeFour_eq_improved_bound`,
  `lazyBurningNumber_exampleThreeFour`, `zeroForcingNumber_leviGraph_exampleThreeFour`
- `eq_improved_bound_of_single_full_edge_components`,
  `exists_infinite_hypergraphs_eq_improved_bound`
- `exampleThreeSixHypergraph`, `lazyBurningNumber_exampleThreeSix`,
  `zeroForcingNumber_leviGraph_exampleThreeSix`, `exampleThreeSix_eq_improved_bound`

## Source correspondence

`main.tex` (`arXiv:2602.13149v1`), Section 3
(`\label{sec:burning}`, lines 1013–1251).

## Formalization Notes

None (in `Example 3.6`, the text specifies `h₁ = {v₂, v₃, v₄}` and `h₂ = {v₁, v₂, v₃, v₄}` while
`\label{fig:hypergraph-equality}` labels `h₁` around `{v₁, v₂, v₃}`, which is isomorphic via
swapping `v₁` and `v₄`; the formalization follows the text specification).
-/

@[expose] public section

namespace Papers.arxiv_2602_13149

open Hypergraph

/-! ### Tightness Examples and Infinite Equality Family -/

section TightnessExamples

/-- The 7-vertex hypergraph on `Fin 7` (`v_k ↦ k - 1`) with disjoint hyperedges `h₁ = {0, 1, 2}`
and `h₂ = {3, 4, 5, 6}`. -/
def exampleThreeFourHypergraph : Hypergraph (Fin 7) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {3, 4, 5, 6}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

private lemma exampleThreeFour_comp012 :
    ({0, 1, 2} : Set (Fin 7)) ∈ exampleThreeFourHypergraph.components := by
  have he1 : ({0, 1, 2} : Set (Fin 7)) ∈ E(exampleThreeFourHypergraph) := Or.inl rfl
  have hcomp : exampleThreeFourHypergraph.componentOf 0 = {0, 1, 2} := by
    ext v
    rw [mem_componentOf_iff, vertReachable_def]
    constructor
    · rintro ⟨-, -, hrel⟩
      have key : ∀ {x y : Fin 7}, Relation.ReflTransGen exampleThreeFourHypergraph.Adj x y →
          x ∈ ({0, 1, 2} : Set (Fin 7)) → y ∈ ({0, 1, 2} : Set (Fin 7)) := by
        intro x y hrel hx
        induction hrel with
        | refl => exact hx
        | @tail a b _ hab ih =>
          rcases hab with ⟨e, rfl | rfl, hae, hbe⟩
          · exact hbe
          · exfalso
            have ha1 : a ∈ ({0, 1, 2} : Set (Fin 7)) := ih
            rcases ha1 with rfl | rfl | rfl <;> simp at hae
      exact key hrel (Or.inl rfl)
    · intro hv
      exact ⟨Set.mem_univ _, Set.mem_univ _,
        Relation.ReflTransGen.single ⟨_, he1, Or.inl rfl, hv⟩⟩
  exact hcomp ▸ exampleThreeFourHypergraph.componentOf_mem_components (Set.mem_univ 0)

private lemma exampleThreeFour_comp3456 :
    ({3, 4, 5, 6} : Set (Fin 7)) ∈ exampleThreeFourHypergraph.components := by
  have he2 : ({3, 4, 5, 6} : Set (Fin 7)) ∈ E(exampleThreeFourHypergraph) := Or.inr rfl
  have hcomp : exampleThreeFourHypergraph.componentOf 3 = {3, 4, 5, 6} := by
    ext v
    rw [mem_componentOf_iff, vertReachable_def]
    constructor
    · rintro ⟨-, -, hrel⟩
      have key : ∀ {x y : Fin 7}, Relation.ReflTransGen exampleThreeFourHypergraph.Adj x y →
          x ∈ ({3, 4, 5, 6} : Set (Fin 7)) → y ∈ ({3, 4, 5, 6} : Set (Fin 7)) := by
        intro x y hrel hx
        induction hrel with
        | refl => exact hx
        | @tail a b _ hab ih =>
          rcases hab with ⟨e, rfl | rfl, hae, hbe⟩
          · exfalso
            have ha1 : a ∈ ({3, 4, 5, 6} : Set (Fin 7)) := ih
            rcases hae with rfl | rfl | rfl <;> simp at ha1
          · exact hbe
      exact key hrel (Or.inl rfl)
    · intro hv
      exact ⟨Set.mem_univ _, Set.mem_univ _,
        Relation.ReflTransGen.single ⟨_, he2, Or.inl rfl, hv⟩⟩
  exact hcomp ▸ exampleThreeFourHypergraph.componentOf_mem_components (Set.mem_univ 3)

private lemma exampleThreeFour_components_eq :
    exampleThreeFourHypergraph.components =
      {({0, 1, 2} : Set (Fin 7)), ({3, 4, 5, 6} : Set (Fin 7))} := by
  ext C
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hC
    obtain ⟨u, _, rfl⟩ := (mem_components_iff).mp hC
    fin_cases u
    · exact Or.inl (exampleThreeFourHypergraph.componentOf_eq_of_mem_components
        exampleThreeFour_comp012 (by simp))
    · exact Or.inl (exampleThreeFourHypergraph.componentOf_eq_of_mem_components
        exampleThreeFour_comp012 (by simp))
    · exact Or.inl (exampleThreeFourHypergraph.componentOf_eq_of_mem_components
        exampleThreeFour_comp012 (by simp))
    · exact Or.inr (exampleThreeFourHypergraph.componentOf_eq_of_mem_components
        exampleThreeFour_comp3456 (by simp))
    · exact Or.inr (exampleThreeFourHypergraph.componentOf_eq_of_mem_components
        exampleThreeFour_comp3456 (by simp))
    · exact Or.inr (exampleThreeFourHypergraph.componentOf_eq_of_mem_components
        exampleThreeFour_comp3456 (by simp))
    · exact Or.inr (exampleThreeFourHypergraph.componentOf_eq_of_mem_components
        exampleThreeFour_comp3456 (by simp))
  · rintro (rfl | rfl)
    · exact exampleThreeFour_comp012
    · exact exampleThreeFour_comp3456

private lemma starGraph_leviGraph_of_edgeSet_eq_singleton {V : Type*} {H : Hypergraph V}
    {C : Set V} (hC : C ∈ H.components) (hE : E(H.induce C) = {C}) :
    let e₀ : E(H.induce C) := ⟨C, hE ▸ Set.mem_singleton C⟩
    (H.induce C).leviGraph = SimpleGraph.starGraph (Sum.inr e₀) := by
  intro e₀
  ext x y
  rcases x with v | e <;> rcases y with w | f
  · exact iff_of_false ((H.induce C).not_leviGraph_adj_inl_inl)
      (by simp [SimpleGraph.starGraph_adj])
  · have hf : f = e₀ := Subtype.ext (Set.mem_singleton_iff.mp (hE ▸ f.2))
    have hvC : v.1 ∈ C := (H.induce_vertexSet_of_mem_components hC).subset v.2
    rw [(H.induce C).leviGraph_adj_inl_inr, SimpleGraph.starGraph_adj, hf]
    exact ⟨fun _ ↦ ⟨by simp, Or.inr rfl⟩, fun _ ↦ hvC⟩
  · have he : e = e₀ := Subtype.ext (Set.mem_singleton_iff.mp (hE ▸ e.2))
    have hwC : w.1 ∈ C := (H.induce_vertexSet_of_mem_components hC).subset w.2
    rw [(H.induce C).leviGraph_adj_inr_inl, SimpleGraph.starGraph_adj, he]
    exact ⟨fun _ ↦ ⟨by simp, Or.inl rfl⟩, fun _ ↦ hwC⟩
  · have he : e = e₀ := Subtype.ext (Set.mem_singleton_iff.mp (hE ▸ e.2))
    have hf : f = e₀ := Subtype.ext (Set.mem_singleton_iff.mp (hE ▸ f.2))
    exact iff_of_false ((H.induce C).not_leviGraph_adj_inr_inr) (by simp [he, hf])

private lemma single_full_edge_component_eval {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) {C : Set V} (hC : C ∈ H.components)
    (hE : E(H.induce C) = {C}) (hC2 : 2 ≤ C.ncard) :
    (H.induce C).lazyBurningNumber = C.ncard - 1 ∧
      (H.induce C).leviGraph.zeroForcingNumber = C.ncard - 1 ∧
      (H.induce C).size = 1 ∧
      C ∈ nontrivialEdgeComponents H := by
  have hVC_eq : V(H.induce C) = C := H.induce_vertexSet_of_mem_components hC
  have hVC : V(H.induce C).Finite := by
    rw [hVC_eq]
    exact hV.subset (H.subset_vertexSet_of_mem_components hC)
  have hneC : V(H.induce C).Nonempty := by
    rw [hVC_eq]
    exact H.nonempty_of_mem_components hC
  have hE' : E(H.induce C) = {V(H.induce C)} := by rwa [hVC_eq]
  have hbl : (H.induce C).lazyBurningNumber = C.ncard - 1 := by
    rw [lazyBurningNumber_eq_order_sub_one_of_edgeSet_eq_singleton hVC hneC hE',
      order_def, hVC_eq]
  have hz : (H.induce C).leviGraph.zeroForcingNumber = C.ncard - 1 := by
    let e₀ : E(H.induce C) := ⟨C, hE ▸ Set.mem_singleton C⟩
    have _ : Finite V(H.induce C) := hVC.to_subtype
    have _ : Finite E(H.induce C) :=
      ((H.induce C).finite_edgeSet_of_finite_vertexSet hVC).to_subtype
    have hEcard : Nat.card E(H.induce C) = 1 := by
      rw [Nat.card_coe_set_eq, hE, Set.ncard_singleton]
    have hVcard : Nat.card V(H.induce C) = C.ncard := by
      rw [Nat.card_coe_set_eq, hVC_eq]
    have hsum_card : Nat.card (V(H.induce C) ⊕ E(H.induce C)) = C.ncard + 1 := by
      rw [Nat.card_sum, hVcard, hEcard]
    have h3 : 3 ≤ Nat.card (V(H.induce C) ⊕ E(H.induce C)) := by omega
    rw [starGraph_leviGraph_of_edgeSet_eq_singleton hC hE,
      SimpleGraph.zeroForcingNumber_starGraph (Sum.inr e₀) h3, hsum_card]
    omega
  have hsize : (H.induce C).size = 1 := by
    rw [size_def, hE, Set.ncard_singleton]
  have heC : C ∈ E(H) := (mem_induce_edgeSet_iff.mp (hE ▸ Set.mem_singleton C)).1
  have hntC : C.Nontrivial :=
    (Set.one_lt_ncard (hV.subset (H.subset_vertexSet_of_mem_components hC))).mp (by omega)
  exact ⟨hbl, hz, hsize, ⟨hC, C, heC, Set.Subset.rfl, hntC⟩⟩

/-- If `H` has finite vertex set, nonempty hyperedges, and every connected component
`C ∈ H.components` contains a single non-singleton hyperedge equal to `C` (`E(H.induce C) = {C}`,
`2 ≤ C.ncard`), then `Z(IG(H)) = b_L(H) + |E(H)| - (nontrivialEdgeComponents H).ncard`. -/
theorem eq_improved_bound_of_single_full_edge_components {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) (hne : H.HasNonemptyEdges)
    (hcomp : ∀ C ∈ H.components, E(H.induce C) = {C} ∧ 2 ≤ C.ncard) :
    (nontrivialEdgeComponents H).ncard = H.componentCount ∧
      H.leviGraph.zeroForcingNumber =
        H.lazyBurningNumber + H.size - (nontrivialEdgeComponents H).ncard := by
  classical
  let ℱ := (H.finite_components hV).toFinset
  have hnt_eq : nontrivialEdgeComponents H = H.components := by
    ext C
    simp only [mem_nontrivialEdgeComponents_iff]
    refine ⟨fun h ↦ h.1, fun hC ↦ ?_⟩
    obtain ⟨hE, hC2⟩ := hcomp C hC
    exact (single_full_edge_component_eval hV hC hE hC2).2.2.2
  have hk : (nontrivialEdgeComponents H).ncard = H.componentCount := by
    rw [hnt_eq, componentCount_def]
  have hz_sum :
      H.leviGraph.zeroForcingNumber = ∑ C ∈ ℱ, (C.ncard - 1) := by
    rw [zeroForcingNumber_leviGraph_eq_sum_components hV hne]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    have hC' : C ∈ H.components := (Set.Finite.mem_toFinset _).mp hC
    exact (single_full_edge_component_eval hV hC' (hcomp C hC').1 (hcomp C hC').2).2.1
  have hbl_sum :
      H.lazyBurningNumber = ∑ C ∈ ℱ, (C.ncard - 1) := by
    rw [H.lazyBurningNumber_eq_sum_components hV]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    have hC' : C ∈ H.components := (Set.Finite.mem_toFinset _).mp hC
    exact (single_full_edge_component_eval hV hC' (hcomp C hC').1 (hcomp C hC').2).1
  have hsize_sum : H.size = ℱ.card := by
    rw [H.size_eq_sum_induce_components hV hne]
    have h1 : ∀ C ∈ ℱ, (H.induce C).size = 1 := fun C hC ↦ by
      have hC' : C ∈ H.components := (Set.Finite.mem_toFinset _).mp hC
      exact (single_full_edge_component_eval hV hC' (hcomp C hC').1 (hcomp C hC').2).2.2.1
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hk_card : (nontrivialEdgeComponents H).ncard = ℱ.card := by
    rw [hk, componentCount_def, Set.ncard_eq_toFinset_card H.components (H.finite_components hV)]
  refine ⟨hk, ?_⟩
  rw [hz_sum, hbl_sum, hsize_sum, hk_card, Nat.add_sub_cancel]

/-- Exact values and equality in the improved bound for `exampleThreeFourHypergraph`:
`b_L(H) = 5`, `Z(IG(H)) = 5`, `|E(H)| = 2`, `k = 2`, and `Z(IG(H)) = b_L(H) + |E(H)| - k`. -/
theorem exampleThreeFour_eq_improved_bound :
    exampleThreeFourHypergraph.lazyBurningNumber = 5 ∧
      exampleThreeFourHypergraph.leviGraph.zeroForcingNumber = 5 ∧
      exampleThreeFourHypergraph.size = 2 ∧
      (nontrivialEdgeComponents exampleThreeFourHypergraph).ncard = 2 ∧
      exampleThreeFourHypergraph.leviGraph.zeroForcingNumber =
        exampleThreeFourHypergraph.lazyBurningNumber + exampleThreeFourHypergraph.size -
          (nontrivialEdgeComponents exampleThreeFourHypergraph).ncard := by
  have hne : exampleThreeFourHypergraph.HasNonemptyEdges := by
    rintro e (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨3, by simp⟩
  have hcomp : ∀ C ∈ exampleThreeFourHypergraph.components,
      E(exampleThreeFourHypergraph.induce C) = {C} ∧ 2 ≤ C.ncard := by
    intro C hC
    rw [exampleThreeFour_components_eq] at hC
    rcases hC with rfl | rfl
    · refine ⟨?_, ?_⟩
      · ext e
        simp only [mem_induce_edgeSet_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl, he⟩
          · rfl
          · exfalso; have h3 : (3 : Fin 7) ∈ ({0, 1, 2} : Set (Fin 7)) := he (by simp); simp at h3
        · rintro rfl; exact ⟨Or.inl rfl, Set.Subset.rfl⟩
      · have h3 : ({0, 1, 2} : Set (Fin 7)).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
        omega
    · refine ⟨?_, ?_⟩
      · ext e
        simp only [mem_induce_edgeSet_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl, he⟩
          · exfalso
            have h0 : (0 : Fin 7) ∈ ({3, 4, 5, 6} : Set (Fin 7)) := he (by simp)
            simp at h0
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, Set.Subset.rfl⟩
      · have h4 : ({3, 4, 5, 6} : Set (Fin 7)).ncard = 4 := by
          rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
            Set.ncard_pair (by decide)]
        omega
  have hres := eq_improved_bound_of_single_full_edge_components (Set.toFinite _) hne hcomp
  have hk2 : (nontrivialEdgeComponents exampleThreeFourHypergraph).ncard = 2 := by
    rw [hres.1, componentCount_def, exampleThreeFour_components_eq, Set.ncard_pair]
    intro h
    have h0 : (0 : Fin 7) ∈ ({3, 4, 5, 6} : Set (Fin 7)) := by rw [← h]; simp
    simp at h0
  have hsize2 : exampleThreeFourHypergraph.size = 2 := by
    rw [size_def, show E(exampleThreeFourHypergraph) =
      {({0, 1, 2} : Set (Fin 7)), {3, 4, 5, 6}} from rfl, Set.ncard_pair]
    intro h
    have h0 : (0 : Fin 7) ∈ ({3, 4, 5, 6} : Set (Fin 7)) := by rw [← h]; simp
    simp at h0
  have hbl5 : exampleThreeFourHypergraph.lazyBurningNumber = 5 := by
    classical
    rw [exampleThreeFourHypergraph.lazyBurningNumber_eq_sum_components (Set.toFinite _)]
    let c1 : Set (Fin 7) := {0, 1, 2}
    let c2 : Set (Fin 7) := {3, 4, 5, 6}
    have hfin : (exampleThreeFourHypergraph.finite_components (Set.toFinite _)).toFinset =
        {c1, c2} := by
      ext C
      simp [exampleThreeFour_components_eq, c1, c2]
    have hc12 : c1 ≠ c2 := fun h ↦ by
      have h0 : (0 : Fin 7) ∈ c2 := by rw [← h]; simp [c1]
      simp [c2] at h0
    rw [hfin, Finset.sum_pair hc12,
      (single_full_edge_component_eval (Set.toFinite _) exampleThreeFour_comp012
        (hcomp c1 exampleThreeFour_comp012).1 (hcomp c1 exampleThreeFour_comp012).2).1,
      (single_full_edge_component_eval (Set.toFinite _) exampleThreeFour_comp3456
        (hcomp c2 exampleThreeFour_comp3456).1 (hcomp c2 exampleThreeFour_comp3456).2).1]
    have hc1 : c1.ncard = 3 := by
      rw [show c1 = {0, 1, 2} from rfl, Set.ncard_insert_of_notMem (by simp),
        Set.ncard_pair (by decide)]
    have hc2 : c2.ncard = 4 := by
      rw [show c2 = {3, 4, 5, 6} from rfl, Set.ncard_insert_of_notMem (by simp),
        Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
    rw [hc1, hc2]
  have hz5 : exampleThreeFourHypergraph.leviGraph.zeroForcingNumber = 5 := by
    rw [hres.2, hbl5, hsize2, hk2]
  exact ⟨hbl5, hz5, hsize2, hk2, hres.2⟩

/-- The lazy burning number of `exampleThreeFourHypergraph` is `5`. -/
theorem lazyBurningNumber_exampleThreeFour : exampleThreeFourHypergraph.lazyBurningNumber = 5 :=
  exampleThreeFour_eq_improved_bound.1

/-- The zero forcing number of `exampleThreeFourHypergraph.leviGraph` is `5`. -/
theorem zeroForcingNumber_leviGraph_exampleThreeFour :
    exampleThreeFourHypergraph.leviGraph.zeroForcingNumber = 5 :=
  exampleThreeFour_eq_improved_bound.2.1

/-- There exist infinitely many pairwise non-isomorphic hypergraphs `H n` (specifically on
`Fin (n + 2)` with single full hyperedge `{Set.univ}`) attaining equality
`Z(IG(H n)) = b_L(H n) + |E(H n)| - (nontrivialEdgeComponents (H n)).ncard`, with `b_L = n + 1`,
`Z(IG) = n + 1`, `|E| = 1`, and `k = 1`. -/
theorem exists_infinite_hypergraphs_eq_improved_bound :
    ∃ H : ∀ n : ℕ, Hypergraph (Fin (n + 2)),
      (∀ n : ℕ,
        (H n).lazyBurningNumber = n + 1 ∧
        (H n).leviGraph.zeroForcingNumber = n + 1 ∧
        (H n).size = 1 ∧
        (nontrivialEdgeComponents (H n)).ncard = 1 ∧
        (H n).leviGraph.zeroForcingNumber =
          (H n).lazyBurningNumber + (H n).size - (nontrivialEdgeComponents (H n)).ncard) ∧
      (∀ {m n : ℕ}, m ≠ n → IsEmpty ((H m).Iso (H n))) := by
  let H : ∀ n : ℕ, Hypergraph (Fin (n + 2)) := fun n ↦
    { vertexSet := Set.univ
      edgeSet := {Set.univ}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  refine ⟨H, fun n ↦ ?_, fun {m n} hmn ↦ ⟨fun φ ↦ ?_⟩⟩
  · have hne : (H n).HasNonemptyEdges := fun e he ↦ by
      rw [show E(H n) = {Set.univ} from rfl, Set.mem_singleton_iff] at he
      exact he ▸ ⟨0, Set.mem_univ 0⟩
    have hunivC : (Set.univ : Set (Fin (n + 2))) ∈ (H n).components := by
      have he0 : (Set.univ : Set (Fin (n + 2))) ∈ E(H n) := rfl
      have hcomp0 : (H n).componentOf 0 = Set.univ := by
        ext v
        rw [mem_componentOf_iff, vertReachable_def]
        exact ⟨fun _ ↦ Set.mem_univ v, fun _ ↦
          ⟨Set.mem_univ 0, Set.mem_univ v, Relation.ReflTransGen.single
            ⟨Set.univ, he0, Set.mem_univ 0, Set.mem_univ v⟩⟩⟩
      exact hcomp0 ▸ (H n).componentOf_mem_components (Set.mem_univ 0)
    have hcomps : (H n).components = {(Set.univ : Set (Fin (n + 2)))} := by
      ext C
      rw [Set.mem_singleton_iff, mem_components_iff]
      constructor
      · rintro ⟨u, _, rfl⟩
        exact (H n).componentOf_eq_of_mem_components hunivC (Set.mem_univ u)
      · rintro rfl
        have hcomp0 : (H n).componentOf 0 = Set.univ :=
          (H n).componentOf_eq_of_mem_components hunivC (Set.mem_univ 0)
        exact ⟨0, Set.mem_univ 0, hcomp0⟩
    have hcomp_prop : ∀ C ∈ (H n).components, E((H n).induce C) = {C} ∧ 2 ≤ C.ncard := by
      intro C hC
      rw [hcomps, Set.mem_singleton_iff] at hC
      subst hC
      refine ⟨?_, ?_⟩
      · ext e
        simp only [mem_induce_edgeSet_iff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ show e = Set.univ from h.1, fun h ↦ by subst h; exact ⟨rfl, Set.Subset.rfl⟩⟩
      · rw [Set.ncard_univ, Nat.card_fin]
        omega
    have hres := eq_improved_bound_of_single_full_edge_components (Set.toFinite _) hne hcomp_prop
    have hcard : (Set.univ : Set (Fin (n + 2))).ncard = n + 2 := by
      rw [Set.ncard_univ, Nat.card_fin]
    have hsingle := single_full_edge_component_eval (Set.toFinite _) hunivC
      (hcomp_prop Set.univ hunivC).1 (hcomp_prop Set.univ hunivC).2
    have hk1 : (nontrivialEdgeComponents (H n)).ncard = 1 := by
      rw [hres.1, componentCount_def, hcomps, Set.ncard_singleton]
    have hbl : (H n).lazyBurningNumber = n + 1 := by
      classical
      rw [(H n).lazyBurningNumber_eq_sum_components (Set.toFinite _)]
      have hfin : ((H n).finite_components (Set.toFinite _)).toFinset = {Set.univ} := by
        ext C; simp [hcomps]
      rw [hfin, Finset.sum_singleton, hsingle.1, hcard]
      omega
    have hsize : (H n).size = 1 := by
      rw [size_def, show E(H n) = {Set.univ} from rfl, Set.ncard_singleton]
    have hz : (H n).leviGraph.zeroForcingNumber = n + 1 := by
      rw [hres.2, hbl, hsize, hk1]
      omega
    exact ⟨hbl, hz, hsize, hk1, hres.2⟩
  · have hcard := Fintype.card_congr φ.toEquiv
    have hVm : Fintype.card V(H m) = m + 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, show V(H m) = Set.univ from rfl,
        Set.ncard_univ, Nat.card_fin]
    have hVn : Fintype.card V(H n) = n + 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, show V(H n) = Set.univ from rfl,
        Set.ncard_univ, Nat.card_fin]
    rw [hVm, hVn] at hcard
    exact hmn (by omega)

/-- The 4-vertex connected hypergraph on `Fin 4` (`v_k ↦ k - 1`) with two hyperedges
`h₁ = {1, 2, 3}` and `h₂ = {0, 1, 2, 3}`. -/
def exampleThreeSixHypergraph : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {{1, 2, 3}, {0, 1, 2, 3}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

private def ex36E1 : E(exampleThreeSixHypergraph) := ⟨{1, 2, 3}, Or.inl rfl⟩
private def ex36E2 : E(exampleThreeSixHypergraph) := ⟨{0, 1, 2, 3}, Or.inr rfl⟩

private lemma ex36E_cases (e : E(exampleThreeSixHypergraph)) : e = ex36E1 ∨ e = ex36E2 := by
  rcases e with ⟨s, hs | hs⟩
  · exact Or.inl (Subtype.ext hs)
  · exact Or.inr (Subtype.ext hs)

/-- The lazy burning number of `exampleThreeSixHypergraph` is `2`. -/
theorem lazyBurningNumber_exampleThreeSix : exampleThreeSixHypergraph.lazyBurningNumber = 2 := by
  have hLB : exampleThreeSixHypergraph.IsLazyBurningSet {1, 2} := by
    refine ⟨Set.subset_univ _, fun v _ ↦ ?_⟩
    have h3 : (3 : Fin 4) ∈ exampleThreeSixHypergraph.lazyBurnStep {1, 2} := by
      refine mem_lazyBurnStep.mpr (Or.inr ⟨{1, 2, 3}, Or.inl rfl, by simp, fun x hx ↦ ?_⟩)
      rcases hx with ⟨rfl | rfl | rfl, hne⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hne
    have h0 : (0 : Fin 4) ∈ (exampleThreeSixHypergraph.lazyBurnStep)^[2] {1, 2} := by
      rw [Function.iterate_succ_apply', Function.iterate_one]
      refine mem_lazyBurnStep.mpr (Or.inr ⟨{0, 1, 2, 3}, Or.inr rfl, by simp, fun x hx ↦ ?_⟩)
      rcases hx with ⟨rfl | rfl | rfl | rfl, hne⟩
      · exact absurd rfl hne
      · exact exampleThreeSixHypergraph.subset_lazyBurnStep _ (Or.inl rfl)
      · exact exampleThreeSixHypergraph.subset_lazyBurnStep _ (Or.inr rfl)
      · exact h3
    rw [mem_lazyBurnClosure]
    fin_cases v
    · exact ⟨2, h0⟩
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨0, Or.inr rfl⟩
    · exact ⟨1, h3⟩
  refine le_antisymm ?_ ?_
  · exact (exampleThreeSixHypergraph.lazyBurningNumber_le_of_isLazyBurningSet hLB).trans_eq
      (Set.ncard_pair (by decide))
  · rw [le_lazyBurningNumber_iff]
    intro B hB
    by_contra! hlt
    have hle1 : B.ncard ≤ 1 := Nat.lt_succ_iff.mp hlt
    obtain ⟨x, hx⟩ : ∃ x : Fin 4, B ⊆ {x} := by
      rcases B.eq_empty_or_nonempty with rfl | ⟨x, hxB⟩
      · exact ⟨0, Set.empty_subset _⟩
      · exact ⟨x, fun y hy ↦
          ((Set.ncard_le_one_iff (Set.toFinite B)).mp hle1 hy hxB).symm ▸ Set.mem_singleton x⟩
    have hfix : exampleThreeSixHypergraph.lazyBurnStep {x} = {x} := by
      refine Set.Subset.antisymm (fun v hv ↦ ?_) (exampleThreeSixHypergraph.subset_lazyBurnStep _)
      rcases mem_lazyBurnStep.mp hv with hvx | ⟨e, he, hve, hsub⟩
      · exact hvx
      · exfalso
        rcases he with rfl | rfl
        · fin_cases v
          · simp at hve
          · have h2 : (2 : Fin 4) = x := Set.mem_singleton_iff.mp (hsub ⟨by simp, by decide⟩)
            have h3 : (3 : Fin 4) = x := Set.mem_singleton_iff.mp (hsub ⟨by simp, by decide⟩)
            exact absurd (h2.trans h3.symm) (by decide)
          · have h1 : (1 : Fin 4) = x := Set.mem_singleton_iff.mp (hsub ⟨by simp, by decide⟩)
            have h3 : (3 : Fin 4) = x := Set.mem_singleton_iff.mp (hsub ⟨by simp, by decide⟩)
            exact absurd (h1.trans h3.symm) (by decide)
          · have h1 : (1 : Fin 4) = x := Set.mem_singleton_iff.mp (hsub ⟨by simp, by decide⟩)
            have h2 : (2 : Fin 4) = x := Set.mem_singleton_iff.mp (hsub ⟨by simp, by decide⟩)
            exact absurd (h1.trans h2.symm) (by decide)
        · fin_cases v
          · have h1 : (1 : Fin 4) = x := Set.mem_singleton_iff.mp (hsub ⟨by simp, by decide⟩)
            have h2 : (2 : Fin 4) = x := Set.mem_singleton_iff.mp (hsub ⟨by simp, by decide⟩)
            exact absurd (h1.trans h2.symm) (by decide)
          · have h0 : (0 : Fin 4) = x := Set.mem_singleton_iff.mp (hsub ⟨by simp, by decide⟩)
            have h2 : (2 : Fin 4) = x := Set.mem_singleton_iff.mp (hsub ⟨by simp, by decide⟩)
            exact absurd (h0.trans h2.symm) (by decide)
          · have h0 : (0 : Fin 4) = x := Set.mem_singleton_iff.mp (hsub ⟨by simp, by decide⟩)
            have h1 : (1 : Fin 4) = x := Set.mem_singleton_iff.mp (hsub ⟨by simp, by decide⟩)
            exact absurd (h0.trans h1.symm) (by decide)
          · have h0 : (0 : Fin 4) = x := Set.mem_singleton_iff.mp (hsub ⟨by simp, by decide⟩)
            have h1 : (1 : Fin 4) = x := Set.mem_singleton_iff.mp (hsub ⟨by simp, by decide⟩)
            exact absurd (h0.trans h1.symm) (by decide)
    have hcl_x : exampleThreeSixHypergraph.lazyBurnClosure {x} = {x} := by
      have hiter : ∀ n, (exampleThreeSixHypergraph.lazyBurnStep)^[n] {x} = {x} := fun n ↦
        Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, hfix]) n
      ext v; simp [mem_lazyBurnClosure, hiter]
    have hsub_cl := exampleThreeSixHypergraph.lazyBurnClosure_mono hx
    rw [hcl_x] at hsub_cl
    have ⟨y, hyx⟩ : ∃ y : Fin 4, y ≠ x := by
      fin_cases x
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    exact hyx (Set.mem_singleton_iff.mp (hsub_cl (hB.vertexSet_subset (Set.mem_univ y))))

private def ex36LeviBool (u v : Fin 6) : Bool :=
  let p : ℕ × ℕ := if u.val ≤ v.val then (u.val, v.val) else (v.val, u.val)
  p == (0, 5) || p == (1, 4) || p == (1, 5) || p == (2, 4) ||
    p == (2, 5) || p == (3, 4) || p == (3, 5)

private lemma ex36LeviBool_symm (u v : Fin 6) :
    ex36LeviBool u v = ex36LeviBool v u := by
  fin_cases u <;> fin_cases v <;> rfl

private lemma ex36LeviBool_irrefl (u : Fin 6) : ex36LeviBool u u = false := by
  fin_cases u <;> rfl

private def ex36LeviGraph : SimpleGraph (Fin 6) where
  Adj u v := ex36LeviBool u v = true
  symm := ⟨fun u v h ↦ by rwa [ex36LeviBool_symm]⟩
  loopless := ⟨fun u h ↦ by
    have hirr : ex36LeviBool u u = false := ex36LeviBool_irrefl u
    rw [hirr] at h
    cases h⟩

private instance instDecidableRelEx36LeviGraphAdj : DecidableRel ex36LeviGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (ex36LeviBool u v = true))

private noncomputable def ex36EdgeToFin6 (e : E(exampleThreeSixHypergraph)) : Fin 6 :=
  @ite _ ((0 : Fin 4) ∈ e.1) (Classical.propDecidable _) 5 4

private lemma ex36EdgeToFin6_E1 : ex36EdgeToFin6 ex36E1 = 4 := by
  dsimp only [ex36EdgeToFin6]
  split_ifs with h
  · exfalso; simp [ex36E1] at h
  · rfl

private lemma ex36EdgeToFin6_E2 : ex36EdgeToFin6 ex36E2 = 5 := by
  dsimp only [ex36EdgeToFin6]
  split_ifs with h
  · rfl
  · exfalso; simp [ex36E2] at h

private noncomputable def ex36LeviIso : exampleThreeSixHypergraph.leviGraph ≃g ex36LeviGraph where
  toFun x :=
    match x with
    | Sum.inl v => v.1.castAdd 2
    | Sum.inr e => ex36EdgeToFin6 e
  invFun k :=
    if hk : k.val < 4 then Sum.inl ⟨⟨k.val, hk⟩, Set.mem_univ _⟩
    else if k = 4 then Sum.inr ex36E1 else Sum.inr ex36E2
  left_inv x := by
    rcases x with ⟨v, hv⟩ | e
    · simp [v.isLt]
    · rcases ex36E_cases e with rfl | rfl
      · dsimp; rw [ex36EdgeToFin6_E1]; rfl
      · dsimp; rw [ex36EdgeToFin6_E2]; rfl
  right_inv k := by
    fin_cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · dsimp; exact ex36EdgeToFin6_E1
    · dsimp; exact ex36EdgeToFin6_E2
  map_rel_iff' := by
    intro x y
    rcases x with ⟨u, hu⟩ | e <;> rcases y with ⟨v, hv⟩ | f
    · have hfalse : ¬ ex36LeviGraph.Adj (u.castAdd 2) (v.castAdd 2) := by
        fin_cases u <;> fin_cases v <;> decide
      exact iff_of_false hfalse exampleThreeSixHypergraph.not_leviGraph_adj_inl_inl
    · rcases ex36E_cases f with rfl | rfl
      · dsimp; rw [ex36EdgeToFin6_E1, exampleThreeSixHypergraph.leviGraph_adj_inl_inr]
        simp only [ex36E1, Set.mem_insert_iff, Set.mem_singleton_iff]
        fin_cases u <;> decide
      · dsimp; rw [ex36EdgeToFin6_E2, exampleThreeSixHypergraph.leviGraph_adj_inl_inr]
        simp only [ex36E2, Set.mem_insert_iff, Set.mem_singleton_iff]
        fin_cases u <;> decide
    · rcases ex36E_cases e with rfl | rfl
      · dsimp; rw [ex36EdgeToFin6_E1, exampleThreeSixHypergraph.leviGraph_adj_inr_inl]
        simp only [ex36E1, Set.mem_insert_iff, Set.mem_singleton_iff]
        fin_cases v <;> decide
      · dsimp; rw [ex36EdgeToFin6_E2, exampleThreeSixHypergraph.leviGraph_adj_inr_inl]
        simp only [ex36E2, Set.mem_insert_iff, Set.mem_singleton_iff]
        fin_cases v <;> decide
    · rcases ex36E_cases e with rfl | rfl <;> rcases ex36E_cases f with rfl | rfl <;> dsimp
      · rw [ex36EdgeToFin6_E1]
        exact iff_of_false (by decide) exampleThreeSixHypergraph.not_leviGraph_adj_inr_inr
      · rw [ex36EdgeToFin6_E1, ex36EdgeToFin6_E2]
        exact iff_of_false (by decide) exampleThreeSixHypergraph.not_leviGraph_adj_inr_inr
      · rw [ex36EdgeToFin6_E2, ex36EdgeToFin6_E1]
        exact iff_of_false (by decide) exampleThreeSixHypergraph.not_leviGraph_adj_inr_inr
      · rw [ex36EdgeToFin6_E2]
        exact iff_of_false (by decide) exampleThreeSixHypergraph.not_leviGraph_adj_inr_inr

private def ex36BoolStep (S : Finset (Fin 6)) : Finset (Fin 6) :=
  S ∪ Finset.univ.filter fun v ↦ v ∉ S ∧ ∃ u ∈ S, ex36LeviGraph.Adj u v ∧
    ∀ w : Fin 6, ex36LeviGraph.Adj u w → w ∉ S → w = v

private lemma ex36BoolStep_coe (S : Finset (Fin 6)) :
    (ex36BoolStep S : Set (Fin 6)) = ex36LeviGraph.zeroForcingStep (S : Set (Fin 6)) := by
  ext v
  simp only [Finset.mem_coe, ex36BoolStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, SimpleGraph.mem_zeroForcingStep, SimpleGraph.zeroForces_iff]
  constructor
  · rintro (hv | ⟨hvS, u, hu, hadj, huniq⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨u, hu, hvS, hadj, huniq⟩
  · rintro (hv | ⟨u, hu, hvS, hadj, huniq⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨hvS, u, hu, hadj, huniq⟩

/-- The zero forcing number of `exampleThreeSixHypergraph.leviGraph` is `3`. -/
theorem zeroForcingNumber_leviGraph_exampleThreeSix :
    exampleThreeSixHypergraph.leviGraph.zeroForcingNumber = 3 := by
  rw [ex36LeviIso.zeroForcingNumber_eq]
  refine le_antisymm ?_ ?_
  · have h3 : (ex36BoolStep^[3] ({1, 2, 5} : Finset (Fin 6))) = Finset.univ := by decide
    have hiter : ∀ n, ((ex36BoolStep^[n] ({1, 2, 5} : Finset (Fin 6)) : Finset (Fin 6)) :
        Set (Fin 6)) = (ex36LeviGraph.zeroForcingStep)^[n] ({1, 2, 5} : Set (Fin 6)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ex36BoolStep_coe, ih]
    have hzf : ex36LeviGraph.IsZeroForcingSet ({1, 2, 5} : Set (Fin 6)) := by
      refine Set.eq_univ_iff_forall.mpr fun v ↦ (ex36LeviGraph.mem_zeroForcingClosure _ v).mpr
        ⟨3, ?_⟩
      rw [← hiter 3, h3]
      exact Finset.mem_univ v
    have hle := ex36LeviGraph.zeroForcingNumber_le_of_isZeroForcingSet hzf
    have hcard : ({1, 2, 5} : Set (Fin 6)).ncard ≤ 3 := by
      refine (Set.ncard_insert_le _ _).trans ?_
      refine Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans ?_)
      rw [Set.ncard_singleton]
    exact hle.trans hcard
  · rw [SimpleGraph.le_zeroForcingNumber_iff]
    intro B hB
    by_contra! hlt
    have hle2 : B.ncard ≤ 2 := Nat.lt_succ_iff.mp hlt
    have hpair : ∃ a b : Fin 6, B ⊆ ({a, b} : Set (Fin 6)) := by
      rcases B.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · exact ⟨0, 0, Set.empty_subset _⟩
      · have hdiff : (B \ {a}).ncard ≤ 1 := by
          have := Set.ncard_sdiff_singleton_add_one ha (Set.toFinite B)
          omega
        rcases (B \ {a}).eq_empty_or_nonempty with hemp | ⟨b, hb⟩
        · refine ⟨a, a, fun x hx ↦ ?_⟩
          by_cases hxa : x = a
          · exact Or.inl hxa
          · exact False.elim ((Set.ext_iff.mp hemp x).mp ⟨hx, hxa⟩)
        · refine ⟨a, b, fun x hx ↦ ?_⟩
          by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr ((Set.ncard_le_one_iff (Set.toFinite _)).mp hdiff ⟨hx, hxa⟩ hb)
    obtain ⟨a, b, hab⟩ := hpair
    have hzf : ex36LeviGraph.IsZeroForcingSet ({a, b} : Set (Fin 6)) := hB.mono hab
    have hstab : (ex36BoolStep^[6] ({a, b} : Finset (Fin 6)) : Finset (Fin 6)) ≠ Finset.univ := by
      fin_cases a <;> fin_cases b <;> decide
    have hiter : ∀ n, ((ex36BoolStep^[n] ({a, b} : Finset (Fin 6)) : Finset (Fin 6)) :
        Set (Fin 6)) = (ex36LeviGraph.zeroForcingStep)^[n] ({a, b} : Set (Fin 6)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ex36BoolStep_coe, ih]
    have hcl6 := ex36LeviGraph.zeroForcingStep_iterate_natCard_eq_zeroForcingClosure
      ({a, b} : Set (Fin 6))
    rw [Nat.card_fin] at hcl6
    rw [SimpleGraph.isZeroForcingSet_iff, ← hcl6, ← hiter 6, Finset.coe_eq_univ] at hzf
    exact hstab hzf

/-- Exact values and equality in the improved bound for `exampleThreeSixHypergraph`:
`b_L(H) = 2`, `Z(IG(H)) = 3`, `|E(H)| = 2`, `k = 1`, and `Z(IG(H)) = b_L(H) + |E(H)| - k`. -/
theorem exampleThreeSix_eq_improved_bound :
    exampleThreeSixHypergraph.lazyBurningNumber = 2 ∧
      exampleThreeSixHypergraph.leviGraph.zeroForcingNumber = 3 ∧
      exampleThreeSixHypergraph.size = 2 ∧
      (nontrivialEdgeComponents exampleThreeSixHypergraph).ncard = 1 ∧
      exampleThreeSixHypergraph.leviGraph.zeroForcingNumber =
        exampleThreeSixHypergraph.lazyBurningNumber + exampleThreeSixHypergraph.size -
          (nontrivialEdgeComponents exampleThreeSixHypergraph).ncard := by
  have he2 : ({0, 1, 2, 3} : Set (Fin 4)) ∈ E(exampleThreeSixHypergraph) := Or.inr rfl
  have hcomp0 : exampleThreeSixHypergraph.componentOf 0 = Set.univ := by
    ext v
    rw [mem_componentOf_iff, vertReachable_def]
    exact ⟨fun _ ↦ Set.mem_univ v, fun _ ↦
      ⟨Set.mem_univ 0, Set.mem_univ v, Relation.ReflTransGen.single
        ⟨{0, 1, 2, 3}, he2, by simp, by fin_cases v <;> simp⟩⟩⟩
  have hunivC : (Set.univ : Set (Fin 4)) ∈ exampleThreeSixHypergraph.components :=
    hcomp0 ▸ exampleThreeSixHypergraph.componentOf_mem_components (Set.mem_univ 0)
  have hcomps : exampleThreeSixHypergraph.components = {Set.univ} := by
    ext C
    rw [Set.mem_singleton_iff, mem_components_iff]
    constructor
    · rintro ⟨u, _, rfl⟩
      exact exampleThreeSixHypergraph.componentOf_eq_of_mem_components hunivC (Set.mem_univ u)
    · rintro rfl
      exact ⟨0, Set.mem_univ 0, hcomp0⟩
  have hk1 : (nontrivialEdgeComponents exampleThreeSixHypergraph).ncard = 1 := by
    have hnt : nontrivialEdgeComponents exampleThreeSixHypergraph = {Set.univ} := by
      ext C
      simp only [mem_nontrivialEdgeComponents_iff, hcomps, Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.1, fun hC ↦ ⟨hC, ?_⟩⟩
      subst hC
      exact ⟨{0, 1, 2, 3}, he2, Set.subset_univ _, ⟨0, by simp, 1, by simp, by decide⟩⟩
    rw [hnt, Set.ncard_singleton]
  have hsize2 : exampleThreeSixHypergraph.size = 2 := by
    rw [size_def, show E(exampleThreeSixHypergraph) = {({1, 2, 3} : Set (Fin 4)), {0, 1, 2, 3}}
      from rfl, Set.ncard_pair]
    intro h
    have h0 : (0 : Fin 4) ∈ ({1, 2, 3} : Set (Fin 4)) := by rw [h]; simp
    simp at h0
  refine ⟨lazyBurningNumber_exampleThreeSix, zeroForcingNumber_leviGraph_exampleThreeSix,
    hsize2, hk1, ?_⟩
  rw [lazyBurningNumber_exampleThreeSix, zeroForcingNumber_leviGraph_exampleThreeSix,
    hsize2, hk1]

end TightnessExamples

end Papers.arxiv_2602_13149
