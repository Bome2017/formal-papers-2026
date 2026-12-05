module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Paul Zerafa, "A tris of perfect
   matchings in bridgeless claw-free cubic graphs", arXiv:2609.28118,
   https://arxiv.org/abs/2609.28118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_28118.Constructions
public import Papers.arxiv_2609_28118.Defs
public import Papers.arxiv_2609_28118.OumIso

import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FinCases
import Papers.arxiv_2609_28118.DigonReduction
import Papers.arxiv_2609_28118.OumContraction
import Papers.arxiv_2609_28118.OumTriangle
import Papers.arxiv_2609_28118.Replacements
import Papers.arxiv_2609_28118.TriangleExpansion
import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut

/-!
# Main Theorems: Fan--Raspaud Conjecture for Bridgeless Claw-Free Cubic Graphs

This module assembles the complete proof of the Fan--Raspaud conjecture for finite bridgeless
claw-free cubic graphs (both simple graphs and multigraphs), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_28118.oum_classification`: Oum's (2011) structural classification of
  finite connected simple bridgeless claw-free cubic graphs into `K₄`, rings of `k ≥ 2` diamonds,
  and graphs obtained from a triangle expansion by single-edge diamond replacements.
* `Papers.arxiv_2609_28118.hasFRTriple_of_simple_clawFree_cubic`: Theorem 1 (`thm:claw-free-FR`)
  in the `Graph` setting — every finite simple bridgeless claw-free cubic graph admits an FR-triple.
* `Papers.arxiv_2609_28118.hasSimpleFRTriple_of_clawFree_cubic`: Theorem 1 (`thm:claw-free-FR`)
  in the `SimpleGraph` setting.
* `Papers.arxiv_2609_28118.hasFRTriple_of_clawFree_cubic`: Corollary (`Manuscript.tex:497-499`) —
  every finite loopless bridgeless claw-free cubic multigraph admits an FR-triple.
* `Papers.arxiv_2609_28118.isFRTriple_of_four_perfectMatchings_cover`: Introduction observation
  (`Manuscript.tex:79`) — any three matchings in a 4-perfect-matching edge cover of a cubic graph
  form an FR-triple.
* Non-vacuity witnesses showing the standing hypotheses are jointly inhabited on `K₄` and `K₂³`.

## Source correspondence

Corresponds to Section 1 (`Manuscript.tex:79`) and Section 2 (`Manuscript.tex:352-503`,
`thm:claw-free-FR` and its multigraph Corollary) of `arXiv:2609.28118`.

## Formalization Notes

None.
-/

public section

open Set Function
open scoped Graph Sym2

universe u v u' v'

namespace Papers.arxiv_2609_28118

/-! ### Oum's Classification and FR-Triples on Diamond-Generated Graphs -/

section OumClassification

private theorem isClawFree_of_iso {α₁ : Type u} {β₁ : Type v} {α₂ : Type u'} {β₂ : Type v'}
    {G : Graph α₁ β₁} {H : Graph α₂ β₂} [G.Loopless] [H.Loopless]
    (Φ : G.Iso H) (hG : IsClawFree G) : IsClawFree H := by
  rw [isClawFree_iff_forall_adj] at hG ⊢
  intro v a b c hva hvb hvc hab hac hbc
  have hadj : ∀ (x y : V(H)),
      H.Adj x.1 y.1 ↔ G.Adj (Φ.vertexEquiv.symm x).1 (Φ.vertexEquiv.symm y).1 := fun x y ↦ by
    constructor
    · rintro ⟨e, he⟩
      refine ⟨(Φ.edgeEquiv.symm ⟨e, he.edge_mem⟩).1, ?_⟩
      have hmap := Φ.map_isLink_iff (Φ.edgeEquiv.symm ⟨e, he.edge_mem⟩)
        (Φ.vertexEquiv.symm x) (Φ.vertexEquiv.symm y)
      exact hmap.mp (by
        simpa [Φ.edgeEquiv.apply_symm_apply, Φ.vertexEquiv.apply_symm_apply] using he)
    · rintro ⟨e, he⟩
      refine ⟨(Φ.edgeEquiv ⟨e, he.edge_mem⟩).1, ?_⟩
      have hmap := (Φ.map_isLink_iff ⟨e, he.edge_mem⟩
        (Φ.vertexEquiv.symm x) (Φ.vertexEquiv.symm y)).mpr he
      simpa [Φ.vertexEquiv.apply_symm_apply] using hmap
  let v' : V(H) := ⟨v, hva.left_mem⟩
  let a' : V(H) := ⟨a, hva.right_mem⟩
  let b' : V(H) := ⟨b, hvb.right_mem⟩
  let c' : V(H) := ⟨c, hvc.right_mem⟩
  have hab' : (Φ.vertexEquiv.symm a').1 ≠ (Φ.vertexEquiv.symm b').1 := fun h ↦
    hab (congrArg Subtype.val (Φ.vertexEquiv.symm.injective (Subtype.ext h)))
  have hac' : (Φ.vertexEquiv.symm a').1 ≠ (Φ.vertexEquiv.symm c').1 := fun h ↦
    hac (congrArg Subtype.val (Φ.vertexEquiv.symm.injective (Subtype.ext h)))
  have hbc' : (Φ.vertexEquiv.symm b').1 ≠ (Φ.vertexEquiv.symm c').1 := fun h ↦
    hbc (congrArg Subtype.val (Φ.vertexEquiv.symm.injective (Subtype.ext h)))
  rcases hG _ _ _ _ ((hadj v' a').mp hva) ((hadj v' b').mp hvb) ((hadj v' c').mp hvc)
      hab' hac' hbc' with h1 | h2 | h3
  · exact Or.inl ((hadj a' b').mpr h1)
  · exact Or.inr (Or.inl ((hadj a' c').mpr h2))
  · exact Or.inr (Or.inr ((hadj b' c').mpr h3))

/-- **Oum's structural classification (2011)**: every finite connected simple bridgeless claw-free
cubic graph `G` is isomorphic to `K₄`, isomorphic to a ring of `k ≥ 2` diamonds, or obtained from
the triangle expansion of a finite connected loopless bridgeless cubic multigraph by a finite
sequence of single-edge diamond replacements up to isomorphism (`DiamondGenerated G`). -/
theorem oum_classification {α : Type u} {β : Type v} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] [G.Simple]
    (hconn : G.Connected) (hcubic : IsCubic G) (hbr : IsBridgeless G) (hcf : IsClawFree G) :
    Nonempty (G.Iso k4Graph) ∨
    (∃ (k : ℕ) (hk : 2 ≤ k), Nonempty (G.Iso (ringOfDiamonds k hk))) ∨
    DiamondGenerated G := by
  suffices ∀ n : ℕ, ∀ (G : Graph α β) [Finite V(G)] [Finite E(G)] [G.Simple],
      V(G).ncard = n → G.Connected → IsCubic G → IsBridgeless G → IsClawFree G →
      Nonempty (G.Iso k4Graph) ∨
      (∃ (k : ℕ) (hk : 2 ≤ k), Nonempty (G.Iso (ringOfDiamonds k hk))) ∨
      DiamondGenerated G from
    this V(G).ncard G rfl hconn hcubic hbr hcf
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ _ hn hconn hcubic hbr hcf
    by_cases hdiam : ∃ x p q y, G.Adj x p ∧ G.Adj x q ∧ G.Adj p q ∧
        G.Adj y p ∧ G.Adj y q ∧ x ≠ y
    · rcases hdiam with ⟨x, p, q, y, hxp, hxq, hpq, hyp, hyq, hxy⟩
      rcases diamond_contraction_reduction hconn hcubic hbr hcf hxp hxq hpq hyp hyq hxy with
        hk4 | ⟨G', e₀, u, v, huv, hfinV', hfinE', hS', hconn', hcubic', hbr', hcf', hlt, ⟨Φ⟩⟩
      · exact Or.inl hk4
      · have : Finite V(G') := hfinV'
        have : Finite E(G') := hfinE'
        have : G'.Simple := hS'
        rcases ih V(G').ncard (hn ▸ hlt) G' rfl hconn' hcubic' hbr' hcf' with
          hk4' | ⟨k, hk, hring'⟩ | hgen
        · obtain ⟨Φk4⟩ := hk4'
          have : k4Graph.Simple := k4Graph_simple
          obtain ⟨Ψ1⟩ := diamondReplace_iso_of_iso Φk4 huv
          obtain ⟨Ψ2⟩ := diamondReplace_k4_iso_ring2
            ((Φk4.map_isLink_iff ⟨e₀, huv.edge_mem⟩ ⟨u, huv.left_mem⟩ ⟨v, huv.right_mem⟩).mpr huv)
          exact Or.inr (Or.inl ⟨2, le_rfl, ⟨Φ.symm.trans (Ψ1.trans Ψ2)⟩⟩)
        · obtain ⟨Φring⟩ := hring'
          have : (ringOfDiamonds k hk).Simple := ringOfDiamonds_simple k hk
          have : (diamondReplace G' huv).Simple := diamondReplace_simple G' huv
          let e₀' := (Φring.edgeEquiv ⟨e₀, huv.edge_mem⟩).1
          let u' := (Φring.vertexEquiv ⟨u, huv.left_mem⟩).1
          let v' := (Φring.vertexEquiv ⟨v, huv.right_mem⟩).1
          have huv' : (ringOfDiamonds k hk).IsLink e₀' u' v' :=
            (Φring.map_isLink_iff ⟨e₀, huv.edge_mem⟩ ⟨u, huv.left_mem⟩ ⟨v, huv.right_mem⟩).mpr huv
          have : (diamondReplace (ringOfDiamonds k hk) huv').Simple :=
            diamondReplace_simple (ringOfDiamonds k hk) huv'
          obtain ⟨Ψ1⟩ := diamondReplace_iso_of_iso Φring huv
          have hcf_rep : IsClawFree (diamondReplace (ringOfDiamonds k hk) huv') :=
            isClawFree_of_iso (Φ.symm.trans Ψ1) hcf
          have hlink_eq : e₀'.2 = .link :=
            diamondReplace_ring_clawFree_edge_eq_link k hk huv' hcf_rep
          have he₀'_eq : e₀' = (e₀'.1, .link) := Prod.ext rfl hlink_eq
          have huv'' : (ringOfDiamonds k hk).IsLink (e₀'.1, .link) u' v' := he₀'_eq ▸ huv'
          obtain ⟨Ψcongr⟩ :=
            diamondReplace_congr_iso (ringOfDiamonds k hk) huv' huv'' he₀'_eq rfl rfl
          obtain ⟨Ψsucc⟩ := diamondReplace_ring_link_iso_ring_succ k hk e₀'.1 huv''
          exact Or.inr (Or.inl ⟨k + 1, by omega, ⟨Φ.symm.trans (Ψ1.trans (Ψcongr.trans Ψsucc))⟩⟩)
        · exact Or.inr (Or.inr (DiamondGenerated.iso Φ (DiamondGenerated.replace huv hgen)))
    · push Not at hdiam
      obtain ⟨G₀, hfinV₀, hfinE₀, hloop₀, hconn₀, hcubic₀, hbr₀, ⟨Φ⟩⟩ :=
        diamond_free_iso_triangleExpansion hconn hcubic hbr hcf hdiam
      have : Finite V(G₀) := hfinV₀
      have : Finite E(G₀) := hfinE₀
      have : G₀.Loopless := hloop₀
      exact Or.inr (Or.inr (DiamondGenerated.of_triangleExpansion G₀ hconn₀ hcubic₀ hbr₀ Φ))

/-- Every graph generated from the triangle expansion of a finite connected loopless bridgeless
cubic multigraph by single-edge diamond replacements admits an FR-triple. -/
theorem DiamondGenerated.hasFRTriple {α : Type u} {β : Type v} {G : Graph α β}
    (h : DiamondGenerated G) : HasFRTriple G := by
  induction h with
  | of_triangleExpansion G₀ _ hcubic hbr Φ =>
    exact HasFRTriple.of_iso Φ (hasFRTriple_triangleExpansion hcubic hbr)
  | replace huv _ ih =>
    exact hasFRTriple_diamondReplace huv ih
  | iso Φ _ ih =>
    exact HasFRTriple.of_iso Φ ih

end OumClassification

/-! ### Theorem 1 (Simple Graphs) and Corollary (Multigraphs) -/

section MainResults

/-- Every finite connected simple bridgeless claw-free cubic graph admits an FR-triple. -/
theorem hasFRTriple_of_connected_simple_clawFree_cubic {α : Type u} {β : Type v} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] [G.Simple]
    (hconn : G.Connected) (hcubic : IsCubic G) (hbr : IsBridgeless G) (hcf : IsClawFree G) :
    HasFRTriple G := by
  rcases oum_classification hconn hcubic hbr hcf with hk4 | ⟨k, hk, hring⟩ | hgen
  · obtain ⟨Φ⟩ := hk4
    exact HasFRTriple.of_iso Φ.symm hasFRTriple_k4Graph
  · obtain ⟨Φ⟩ := hring
    exact HasFRTriple.of_iso Φ.symm (hasFRTriple_ringOfDiamonds k hk)
  · exact hgen.hasFRTriple

/-- Every finite simple bridgeless claw-free cubic graph admits an FR-triple (three perfect
matchings with empty common intersection). -/
theorem hasFRTriple_of_simple_clawFree_cubic {α : Type u} {β : Type v} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] [G.Simple]
    (hcubic : IsCubic G) (hbr : IsBridgeless G) (hcf : IsClawFree G) :
    HasFRTriple G := by
  refine HasFRTriple.of_components (fun C ↦ ?_)
  have hcl : C.1 ≤c G := C.property.isClosedSubgraph
  have : Finite V(C.1) := Set.Finite.to_subtype ((Set.toFinite V(G)).subset hcl.le.vertexSet_mono)
  have : Finite E(C.1) := Set.Finite.to_subtype ((Set.toFinite E(G)).subset hcl.le.edgeSet_mono)
  have : C.1.Simple := Graph.Simple.anti hcl.le
  exact hasFRTriple_of_connected_simple_clawFree_cubic C.property.connected
    (hcubic.of_isClosedSubgraph hcl) (hbr.of_isClosedSubgraph hcl) (hcf.of_isClosedSubgraph hcl)

private theorem ofSimpleGraph_simple {V : Type u} (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).Simple :=
  { not_isLoopAt := fun e x h ↦ by
      rw [← Graph.isLink_self_iff, Graph.ofSimpleGraph_isLink] at h
      have h2 := h.2
      rw [h.1] at h2
      exact G.loopless.irrefl x h2
    eq_of_isLink := fun e f x y he hf ↦ by
      rw [Graph.ofSimpleGraph_isLink] at he hf
      exact he.1.trans hf.1.symm }

/-- Every finite bridgeless claw-free `3`-regular `SimpleGraph` admits three `Subgraph` perfect
matchings with empty common edge intersection. -/
theorem hasSimpleFRTriple_of_clawFree_cubic {V : Type u} {G : SimpleGraph V}
    [Finite V] [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e)
    (hcf : G.IsClawFree) :
    HasSimpleFRTriple G := by
  have : Finite V(Graph.ofSimpleGraph G) := Set.Finite.to_subtype (Set.toFinite _)
  have : Finite E(Graph.ofSimpleGraph G) := Set.Finite.to_subtype (Set.toFinite _)
  have : (Graph.ofSimpleGraph G).Simple := ofSimpleGraph_simple G
  exact hasSimpleFRTriple_of_ofSimpleGraph
    (hasFRTriple_of_simple_clawFree_cubic
      (isCubic_ofSimpleGraph hreg) (isBridgeless_ofSimpleGraph hbr) (isClawFree_ofSimpleGraph hcf))

/-- Every finite connected loopless bridgeless claw-free cubic multigraph admits an FR-triple. -/
theorem hasFRTriple_of_connected_clawFree_cubic {α : Type u} {β : Type v} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hconn : G.Connected) (hcubic : IsCubic G) (hbr : IsBridgeless G) (hcf : IsClawFree G) :
    HasFRTriple G := by
  suffices ∀ n : ℕ, ∀ (G : Graph α β) [Finite V(G)] [Finite E(G)] [G.Loopless],
      V(G).ncard = n → G.Connected → IsCubic G → IsBridgeless G → IsClawFree G →
      HasFRTriple G from
    this V(G).ncard G rfl hconn hcubic hbr hcf
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ _ hn hconn hcubic hbr hcf
    rcases digon_smoothing_reduction hconn hcubic hbr hcf with
      hsimp | hk23 | ⟨G', e₀, u, v, huv, hfinV', hfinE', hloop', hconn', hcubic', hbr', hcf',
        hlt, ⟨Φ⟩⟩
    · have : G.Simple := hsimp
      exact hasFRTriple_of_connected_simple_clawFree_cubic hconn hcubic hbr hcf
    · obtain ⟨Φ⟩ := hk23
      exact HasFRTriple.of_iso Φ.symm hasFRTriple_k2ThreeGraph
    · have : Finite V(G') := hfinV'
      have : Finite E(G') := hfinE'
      have : G'.Loopless := hloop'
      have hFR' : HasFRTriple G' := ih V(G').ncard (hn ▸ hlt) G' rfl hconn' hcubic' hbr' hcf'
      exact HasFRTriple.of_iso Φ.symm (hasFRTriple_digonReplace huv hFR')

/-- Every finite loopless bridgeless claw-free cubic multigraph admits an FR-triple (three perfect
matchings with empty common intersection). -/
theorem hasFRTriple_of_clawFree_cubic {α : Type u} {β : Type v} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hcubic : IsCubic G) (hbr : IsBridgeless G) (hcf : IsClawFree G) :
    HasFRTriple G := by
  refine HasFRTriple.of_components (fun C ↦ ?_)
  have hcl : C.1 ≤c G := C.property.isClosedSubgraph
  have : Finite V(C.1) := Set.Finite.to_subtype ((Set.toFinite V(G)).subset hcl.le.vertexSet_mono)
  have : Finite E(C.1) := Set.Finite.to_subtype ((Set.toFinite E(G)).subset hcl.le.edgeSet_mono)
  have : C.1.Loopless := Graph.Loopless.anti hcl.le
  exact hasFRTriple_of_connected_clawFree_cubic C.property.connected
    (hcubic.of_isClosedSubgraph hcl) (hbr.of_isClosedSubgraph hcl) (hcf.of_isClosedSubgraph hcl)

/-- If four perfect matchings `M₁, M₂, M₃, M₄` cover the edge set of a finite loopless cubic
multigraph `G`, then `M₁, M₂, M₃` form an FR-triple (`M₁ ∩ M₂ ∩ M₃ = ∅`). -/
theorem isFRTriple_of_four_perfectMatchings_cover {α : Type u} {β : Type v} {G : Graph α β}
    [Finite E(G)] [G.Loopless] (hcubic : IsCubic G)
    {M₁ M₂ M₃ M₄ : Set E(G)}
    (h1 : G.IsPerfectMatching M₁) (h2 : G.IsPerfectMatching M₂)
    (h3 : G.IsPerfectMatching M₃) (h4 : G.IsPerfectMatching M₄)
    (hcov : M₁ ∪ M₂ ∪ M₃ ∪ M₄ = Set.univ) :
    IsFRTriple G M₁ M₂ M₃ := by
  rw [isFRTriple_def]
  refine ⟨h1, h2, h3, ?_⟩
  ext e
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨he1, he2⟩, he3⟩
  obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet e.2
  have hinc_card : (G.incidenceSet u).ncard = 3 := ncard_incidenceSet_eq_three hcubic huv.left_mem
  have hfin : (G.incidenceSet u).Finite := G.finite_incidenceSet u
  have hdiff : (G.incidenceSet u \ {e.1}).ncard + ({e.1} : Set β).ncard = 3 := by
    rw [← hinc_card]
    exact Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr huv.inc_left) hfin
  rw [Set.ncard_singleton] at hdiff
  have htwo : (G.incidenceSet u \ {e.1}).ncard = 2 := by omega
  obtain ⟨f₁, f₂, hf12, hpair⟩ := Set.ncard_eq_two.mp htwo
  have hf1_mem : f₁ ∈ G.incidenceSet u \ {e.1} := by rw [hpair]; exact Or.inl rfl
  have hf2_mem : f₂ ∈ G.incidenceSet u \ {e.1} := by rw [hpair]; exact Or.inr rfl
  let e₁ : E(G) := ⟨f₁, hf1_mem.1.edge_mem⟩
  let e₂ : E(G) := ⟨f₂, hf2_mem.1.edge_mem⟩
  have he1_ne : e₁ ≠ e := fun h ↦ hf1_mem.2 (congrArg Subtype.val h)
  have he2_ne : e₂ ≠ e := fun h ↦ hf2_mem.2 (congrArg Subtype.val h)
  have he12_ne : e₁ ≠ e₂ := fun h ↦ hf12 (congrArg Subtype.val h)
  have hnot_in : ∀ {M : Set E(G)}, G.IsPerfectMatching M → e ∈ M →
      ∀ {f : E(G)}, G.Inc f.1 u → f ≠ e → f ∉ M := fun {M} hM heM {f} hfinc hne hfM ↦
    hne ((Graph.isPerfectMatching_def.mp hM).1.eq_of_inc hfM heM hfinc huv.inc_left)
  have he1_M4 : e₁ ∈ M₄ := by
    have hmem : e₁ ∈ M₁ ∪ M₂ ∪ M₃ ∪ M₄ := by rw [hcov]; trivial
    rcases hmem with ((h | h) | h) | h
    · exact absurd h (hnot_in h1 he1 hf1_mem.1 he1_ne)
    · exact absurd h (hnot_in h2 he2 hf1_mem.1 he1_ne)
    · exact absurd h (hnot_in h3 he3 hf1_mem.1 he1_ne)
    · exact h
  have he2_M4 : e₂ ∈ M₄ := by
    have hmem : e₂ ∈ M₁ ∪ M₂ ∪ M₃ ∪ M₄ := by rw [hcov]; trivial
    rcases hmem with ((h | h) | h) | h
    · exact absurd h (hnot_in h1 he1 hf2_mem.1 he2_ne)
    · exact absurd h (hnot_in h2 he2 hf2_mem.1 he2_ne)
    · exact absurd h (hnot_in h3 he3 hf2_mem.1 he2_ne)
    · exact h
  exact he12_ne ((Graph.isPerfectMatching_def.mp h4).1.eq_of_inc he1_M4 he2_M4 hf1_mem.1 hf2_mem.1)

end MainResults

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

/-- Non-vacuity witness in the simple graph setting: the complete graph `K₄` is finite,
`3`-regular, bridgeless, and claw-free, and therefore admits a simple FR-triple. -/
theorem witness_k4_simpleGraph :
    (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 ∧
    (∀ e ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet, ¬ (⊤ : SimpleGraph (Fin 4)).IsBridge e) ∧
    (⊤ : SimpleGraph (Fin 4)).IsClawFree ∧
    HasSimpleFRTriple (⊤ : SimpleGraph (Fin 4)) := by
  have hreg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := by
    intro v
    fin_cases v <;> decide
  have hbr : ∀ e ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet, ¬ (⊤ : SimpleGraph (Fin 4)).IsBridge e := by
    intro e he hbridge
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa using he
      have hreach : ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(u, v)}).Reachable u v := by
        obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin 4, w ≠ u ∧ w ≠ v := by
          fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | decide
        have h1 : ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(u, v)}).Adj u w := by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨hwu.symm, ?_⟩
          rw [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨_, h2⟩ | ⟨_, h2⟩)
          · exact hwv h2
          · exact hwu h2
        have h2 : ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(u, v)}).Adj w v := by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨hwv, ?_⟩
          rw [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨h1, _⟩ | ⟨h1, _⟩)
          · exact hwu h1
          · exact hwv h1
        exact h1.reachable.trans h2.reachable
      exact (SimpleGraph.isBridge_iff.mp hbridge) hreach
  have hcf : (⊤ : SimpleGraph (Fin 4)).IsClawFree := by
    rw [SimpleGraph.isClawFree_iff]
    rintro v t _ ⟨ht_indep, ht_card⟩
    rw [Finset.card_eq_three] at ht_card
    rcases ht_card with ⟨a, b, _, hab, _, _, rfl⟩
    exact ht_indep (by simp) (by simp) hab hab
  exact ⟨hreg, hbr, hcf, hasSimpleFRTriple_of_clawFree_cubic hreg hbr hcf⟩

/-- Non-vacuity witness in the multigraph setting: the triple-edge multigraph `K₂³` is finite,
loopless, non-simple, connected, cubic, bridgeless, and claw-free, and admits an FR-triple. -/
theorem witness_k2Three_multigraph :
    k2ThreeGraph.Loopless ∧ ¬ k2ThreeGraph.Simple ∧ k2ThreeGraph.Connected ∧
    IsCubic k2ThreeGraph ∧ IsBridgeless k2ThreeGraph ∧ IsClawFree k2ThreeGraph ∧
    HasFRTriple k2ThreeGraph := by
  have hloop : k2ThreeGraph.Loopless := by
    rw [k2ThreeGraph_def]
    refine ⟨fun e x hx ↦ ?_⟩
    simp [Graph.banana_isLoopAt] at hx
  have hnsimp : ¬ k2ThreeGraph.Simple := by
    intro hS
    have h0 : k2ThreeGraph.IsLink (0 : Fin 3) false true := by
      rw [k2ThreeGraph_def, Graph.banana_isLink]
      exact ⟨Set.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
    have h1 : k2ThreeGraph.IsLink (1 : Fin 3) false true := by
      rw [k2ThreeGraph_def, Graph.banana_isLink]
      exact ⟨Set.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
    have : (0 : Fin 3) = 1 := hS.eq_of_isLink h0 h1
    exact absurd this (by decide)
  have hconn : k2ThreeGraph.Connected := by
    rw [Graph.connected_iff_forall_reachable]
    have hlink0 : k2ThreeGraph.IsLink (0 : Fin 3) false true := by
      rw [k2ThreeGraph_def, Graph.banana_isLink]
      exact ⟨Set.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
    refine ⟨⟨false, hlink0.left_mem⟩, fun a b ha hb ↦ ?_⟩
    cases a <;> cases b
    · exact (Graph.reachable_self_iff (G := k2ThreeGraph)).mpr ha
    · exact hlink0.reachable
    · exact hlink0.symm.reachable
    · exact (Graph.reachable_self_iff (G := k2ThreeGraph)).mpr ha
  have hcubic : IsCubic k2ThreeGraph := by
    rw [isCubic_def]
    intro v _
    have : k2ThreeGraph.Loopless := hloop
    rw [Graph.degree_eq_ncard_add_ncard_of_finite, Graph.loopSet_eq_empty, Set.ncard_empty,
      add_zero]
    have hinc : k2ThreeGraph.incidenceSet v = Set.univ := by
      ext e
      simp only [Graph.mem_incidenceSet, Set.mem_univ, iff_true]
      rw [k2ThreeGraph_def, Graph.banana_inc]
      exact ⟨Set.mem_univ e, by cases v <;> simp⟩
    rw [hinc, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hbr : IsBridgeless k2ThreeGraph := by
    rw [isBridgeless_def]
    intro e hbe
    obtain ⟨S, hcutS⟩ := Graph.isEdgeCut_iff.mp hbe.isEdgeCut_singleton
    have he_mem : e ∈ k2ThreeGraph.edgeCut S := by rw [hcutS]; exact Set.mem_singleton e
    have hlink_all : ∀ f : Fin 3, k2ThreeGraph.IsLink f false true := fun f ↦ by
      rw [k2ThreeGraph_def, Graph.banana_isLink]
      exact ⟨Set.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
    rw [(hlink_all e).mem_edgeCut_iff] at he_mem
    obtain ⟨f, hfe⟩ : ∃ f : Fin 3, f ≠ e := by
      fin_cases e
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    have hf_mem : f ∈ k2ThreeGraph.edgeCut S := (hlink_all f).mem_edgeCut_iff.mpr he_mem
    rw [hcutS, Set.mem_singleton_iff] at hf_mem
    exact hfe hf_mem
  have hcf : IsClawFree k2ThreeGraph := by
    have : k2ThreeGraph.Loopless := hloop
    rw [isClawFree_iff_forall_adj]
    intro v a b c _ _ _ hab hac hbc
    cases a <;> cases b <;> cases c <;> simp at hab hac hbc
  exact ⟨hloop, hnsimp, hconn, hcubic, hbr, hcf,
    @hasFRTriple_of_clawFree_cubic _ _ _ _ _ hloop hcubic hbr hcf⟩

end NonVacuity

end Papers.arxiv_2609_28118
