module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuj Mukherjee, Sagnik Chatterjee, Alhad
   Sethi, "Perfect Secret Key Generation for a class of Hypergraphical Sources",
   arXiv:2601.10697 (v3), https://arxiv.org/abs/2601.10697. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10697.HamiltonianPacking
import Mathlib.Tactic.Ring

/-!
# Multigraph Hamiltonian Packings and Multiset Hyperedge Cycle Assignment

This module generalizes the simple-graph Hamiltonian packing framework of
`Papers.arxiv_2601_10697.HamiltonianPacking` to multigraphs and multiset hypergraphs
`(E : Finset α) (verts : α → Finset M)` for `arXiv:2601.10697v3`.

## Main definitions

* `IsMultigraphHamiltonianPacking`: Definition 5 (`def:Hamilton`, Section IV line 329) for a
  multigraph `(E_G : Finset β)` with endpoint map `verts_G : β → Finset M` on vertex set `V`.
* `IsMultigraphHamiltonianDecomposition`: exact-multiplicity Hamiltonian decomposition of `k`
  copies of a multigraph `(E_G, verts_G)`.

## Main results

* `IsMultigraphHamiltonianPacking.mul_card_le`,
  `IsMultigraphHamiltonianDecomposition.mul_card_edges`,
  `IsMultigraphHamiltonianDecomposition.card_edges_of_one`,
  `IsMultigraphHamiltonianPacking.isMultigraphHamiltonianDecomposition_of_card_eq`: double-counting
  identities and inequalities relating cycle count `p`, vertex count `|V|`, copy count `k`, and
  multigraph edge count `|E_G|`.
* `isMultigraphHamiltonianPacking_simple_iff`, `isMultigraphHamiltonianDecomposition_simple_iff`,
  `isMultigraphHamiltonianPacking_projected_iff`,
  `isMultigraphHamiltonianDecomposition_projected_iff`:
  exact equivalences with `IsHamiltonianPacking` and `IsHamiltonianDecomposition` on simple
  graphs and star projections `projectedEdges`.
* `exists_multiset_lifted_cycle_assignment`: lifts a multigraph Hamiltonian packing of the projected
  multigraph `(E_i, fun e ↦ (verts e).erase i)` to `p` cycle-inducing 3-uniform sub-hypergraphs
  `L_edge s ⊆ E_i` on which `verts` is injective and every multiset edge `e ∈ E` is reused at most
  `k` times if `i ∈ verts e` (and `0` times otherwise).

## References

* Manuj Mukherjee, Sagnik Chatterjee, and Alhad Sethi, *"Perfect Secret Key Generation for a Class
  of Hypergraphical Sources"* (`arXiv:2601.10697v3`), Section IV (`def:Hamilton`, `th:3unif`,
  `lem:generic_hamdecomp`) and Appendix C.
-/

public section

namespace Papers.arxiv_2601_10697

open scoped BigOperators

/-! ## Section 1: Multigraph Hamiltonian Packings and Decompositions -/

section MultigraphHamiltonian

private theorem nat_mul_sum {γ : Type*} (s : Finset γ) (k : ℕ) (f : γ → ℕ) :
    k * ∑ x ∈ s, f x = ∑ x ∈ s, k * f x := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.mul_add, ih]

/-- A Hamiltonian packing of size `p` in `k` copies of a multigraph `(E_G, verts_G)` on vertex
set `V` (with `3 ≤ |V|`): `p` Hamiltonian cycles on `V` whose edges lie in `E_G.image verts_G`
such that each 2-subset `d` participates in at most `k` times its edge multiplicity in `E_G`. -/
def IsMultigraphHamiltonianPacking {M β : Type*} [DecidableEq M]
    (V : Finset M) (E_G : Finset β) (verts_G : β → Finset M) (k p : ℕ)
    (C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})) : Prop :=
  3 ≤ V.card ∧
  (∀ e ∈ E_G, verts_G e ⊆ V ∧ (verts_G e).card = 2) ∧
  (∀ s : Fin p, cycleEdgeSet (fun j ↦ (C s j).1) ⊆ E_G.image verts_G) ∧
  (∀ d ∈ E_G.image verts_G,
    ((Finset.univ : Finset (Fin p)).filter
      (fun s ↦ d ∈ cycleEdgeSet (fun j ↦ (C s j).1))).card ≤
      k * (E_G.filter (fun e ↦ verts_G e = d)).card)

/-- Definitional characterization of `IsMultigraphHamiltonianPacking`. -/
theorem IsMultigraphHamiltonianPacking_def {M β : Type*} [DecidableEq M]
    (V : Finset M) (E_G : Finset β) (verts_G : β → Finset M) (k p : ℕ)
    (C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})) :
    IsMultigraphHamiltonianPacking V E_G verts_G k p C ↔
      3 ≤ V.card ∧
      (∀ e ∈ E_G, verts_G e ⊆ V ∧ (verts_G e).card = 2) ∧
      (∀ s : Fin p, cycleEdgeSet (fun j ↦ (C s j).1) ⊆ E_G.image verts_G) ∧
      (∀ d ∈ E_G.image verts_G,
        ((Finset.univ : Finset (Fin p)).filter
          (fun s ↦ d ∈ cycleEdgeSet (fun j ↦ (C s j).1))).card ≤
          k * (E_G.filter (fun e ↦ verts_G e = d)).card) := by rfl

/-- A Hamiltonian decomposition of `k` copies of a multigraph `(E_G, verts_G)` on vertex set `V`
into `p` Hamiltonian cycles: every 2-subset `d ∈ E_G.image verts_G` participates in exactly
`k` times its multiplicity in `E_G`. -/
def IsMultigraphHamiltonianDecomposition {M β : Type*} [DecidableEq M]
    (V : Finset M) (E_G : Finset β) (verts_G : β → Finset M) (k p : ℕ)
    (C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})) : Prop :=
  3 ≤ V.card ∧
  (∀ e ∈ E_G, verts_G e ⊆ V ∧ (verts_G e).card = 2) ∧
  (∀ s : Fin p, cycleEdgeSet (fun j ↦ (C s j).1) ⊆ E_G.image verts_G) ∧
  (∀ d ∈ E_G.image verts_G,
    ((Finset.univ : Finset (Fin p)).filter
      (fun s ↦ d ∈ cycleEdgeSet (fun j ↦ (C s j).1))).card =
      k * (E_G.filter (fun e ↦ verts_G e = d)).card)

/-- Definitional characterization of `IsMultigraphHamiltonianDecomposition`. -/
theorem IsMultigraphHamiltonianDecomposition_def {M β : Type*} [DecidableEq M]
    (V : Finset M) (E_G : Finset β) (verts_G : β → Finset M) (k p : ℕ)
    (C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})) :
    IsMultigraphHamiltonianDecomposition V E_G verts_G k p C ↔
      3 ≤ V.card ∧
      (∀ e ∈ E_G, verts_G e ⊆ V ∧ (verts_G e).card = 2) ∧
      (∀ s : Fin p, cycleEdgeSet (fun j ↦ (C s j).1) ⊆ E_G.image verts_G) ∧
      (∀ d ∈ E_G.image verts_G,
        ((Finset.univ : Finset (Fin p)).filter
          (fun s ↦ d ∈ cycleEdgeSet (fun j ↦ (C s j).1))).card =
          k * (E_G.filter (fun e ↦ verts_G e = d)).card) := by rfl

/-- Vertex-count lower bound `3 ≤ V.card` from a multigraph Hamiltonian packing. -/
theorem IsMultigraphHamiltonianPacking.three_le_card {M β : Type*} [DecidableEq M]
    {V : Finset M} {E_G : Finset β} {verts_G : β → Finset M} {k p : ℕ}
    {C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})}
    (h : IsMultigraphHamiltonianPacking V E_G verts_G k p C) : 3 ≤ V.card := h.1

/-- Every edge of `E_G` in a multigraph Hamiltonian packing maps to a 2-subset of `V`. -/
theorem IsMultigraphHamiltonianPacking.subset_and_card_two {M β : Type*} [DecidableEq M]
    {V : Finset M} {E_G : Finset β} {verts_G : β → Finset M} {k p : ℕ}
    {C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})}
    (h : IsMultigraphHamiltonianPacking V E_G verts_G k p C) {e : β} (he : e ∈ E_G) :
    verts_G e ⊆ V ∧ (verts_G e).card = 2 := h.2.1 e he

/-- Every cycle in a multigraph Hamiltonian packing has its edge set inside `E_G.image verts_G`. -/
theorem IsMultigraphHamiltonianPacking.cycleEdgeSet_subset {M β : Type*} [DecidableEq M]
    {V : Finset M} {E_G : Finset β} {verts_G : β → Finset M} {k p : ℕ}
    {C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})}
    (h : IsMultigraphHamiltonianPacking V E_G verts_G k p C) (s : Fin p) :
    cycleEdgeSet (fun j ↦ (C s j).1) ⊆ E_G.image verts_G := h.2.2.1 s

/-- Multiplicity bound for any 2-subset `d ∈ E_G.image verts_G` in a multigraph packing. -/
theorem IsMultigraphHamiltonianPacking.card_filter_le {M β : Type*} [DecidableEq M]
    {V : Finset M} {E_G : Finset β} {verts_G : β → Finset M} {k p : ℕ}
    {C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})}
    (h : IsMultigraphHamiltonianPacking V E_G verts_G k p C) {d : Finset M}
    (hd : d ∈ E_G.image verts_G) :
    ((Finset.univ : Finset (Fin p)).filter
      (fun s ↦ d ∈ cycleEdgeSet (fun j ↦ (C s j).1))).card ≤
      k * (E_G.filter (fun e ↦ verts_G e = d)).card := h.2.2.2 d hd

/-- Every multigraph Hamiltonian decomposition is a multigraph Hamiltonian packing. -/
theorem IsMultigraphHamiltonianDecomposition.isMultigraphHamiltonianPacking {M β : Type*}
    [DecidableEq M] {V : Finset M} {E_G : Finset β} {verts_G : β → Finset M} {k p : ℕ}
    {C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})}
    (h : IsMultigraphHamiltonianDecomposition V E_G verts_G k p C) :
    IsMultigraphHamiltonianPacking V E_G verts_G k p C :=
  ⟨h.1, h.2.1, h.2.2.1, fun d hd ↦ le_of_eq (h.2.2.2 d hd)⟩

/-- Partitioning `E_G` by its fibers under `verts_G` sums fiber cardinalities to `E_G.card`. -/
theorem sum_card_filter_verts_eq {M β : Type*} [DecidableEq M]
    (E_G : Finset β) (verts_G : β → Finset M) :
    ∑ d ∈ E_G.image verts_G, (E_G.filter (fun e ↦ verts_G e = d)).card = E_G.card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ e ∈ E_G, ∑ d ∈ E_G.image verts_G, (if verts_G e = d then 1 else 0)
      = ∑ e ∈ E_G, ((E_G.image verts_G).filter (fun d ↦ verts_G e = d)).card :=
          Finset.sum_congr rfl fun e _ ↦ (Finset.card_filter _ _).symm
    _ = ∑ _e ∈ E_G, 1 := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have hfilt : (E_G.image verts_G).filter (fun d ↦ verts_G e = d) = {verts_G e} := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ Finset.mem_image_of_mem verts_G he, h.symm⟩⟩
          rw [hfilt, Finset.card_singleton]
    _ = E_G.card := by simp

/-- In a multigraph Hamiltonian packing of size `p` in `k` copies of `(E_G, verts_G)` on `V`,
`p * |V| ≤ k * |E_G|`. -/
theorem IsMultigraphHamiltonianPacking.mul_card_le {M β : Type*} [DecidableEq M]
    {V : Finset M} {E_G : Finset β} {verts_G : β → Finset M} {k p : ℕ}
    {C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})}
    (h : IsMultigraphHamiltonianPacking V E_G verts_G k p C) :
    p * V.card ≤ k * E_G.card := by
  rw [← sum_cycle_multiplicity_eq h.1 h.2.2.1]
  calc ∑ d ∈ E_G.image verts_G, ((Finset.univ : Finset (Fin p)).filter
          (fun s ↦ d ∈ cycleEdgeSet (fun j ↦ (C s j).1))).card
      ≤ ∑ d ∈ E_G.image verts_G, k * (E_G.filter (fun e ↦ verts_G e = d)).card :=
          Finset.sum_le_sum fun d hd ↦ h.2.2.2 d hd
    _ = k * ∑ d ∈ E_G.image verts_G, (E_G.filter (fun e ↦ verts_G e = d)).card :=
          (nat_mul_sum _ _ _).symm
    _ = k * E_G.card := by rw [sum_card_filter_verts_eq]

/-- In a multigraph Hamiltonian decomposition of `k` copies of `(E_G, verts_G)` on `V` into
`p` cycles, `k * |E_G| = p * |V|`. -/
theorem IsMultigraphHamiltonianDecomposition.mul_card_edges {M β : Type*} [DecidableEq M]
    {V : Finset M} {E_G : Finset β} {verts_G : β → Finset M} {k p : ℕ}
    {C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})}
    (h : IsMultigraphHamiltonianDecomposition V E_G verts_G k p C) :
    k * E_G.card = p * V.card := by
  rw [← sum_cycle_multiplicity_eq h.1 h.2.2.1]
  calc k * E_G.card
      = k * ∑ d ∈ E_G.image verts_G, (E_G.filter (fun e ↦ verts_G e = d)).card := by
          rw [sum_card_filter_verts_eq]
    _ = ∑ d ∈ E_G.image verts_G, k * (E_G.filter (fun e ↦ verts_G e = d)).card :=
          nat_mul_sum _ _ _
    _ = ∑ d ∈ E_G.image verts_G, ((Finset.univ : Finset (Fin p)).filter
          (fun s ↦ d ∈ cycleEdgeSet (fun j ↦ (C s j).1))).card :=
          Finset.sum_congr rfl fun d hd ↦ (h.2.2.2 d hd).symm

/-- For `k = 1`, a multigraph Hamiltonian decomposition of `(E_G, verts_G)` on `V` into `p`
cycles satisfies `|E_G| = p * |V|`. -/
theorem IsMultigraphHamiltonianDecomposition.card_edges_of_one {M β : Type*} [DecidableEq M]
    {V : Finset M} {E_G : Finset β} {verts_G : β → Finset M} {p : ℕ}
    {C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})}
    (h : IsMultigraphHamiltonianDecomposition V E_G verts_G 1 p C) :
    E_G.card = p * V.card := by
  simpa using h.mul_card_edges

/-- A multigraph Hamiltonian packing of size `p` in `k` copies of `(E_G, verts_G)` satisfying
`k * |E_G| = p * |V|` is automatically a multigraph Hamiltonian decomposition. -/
theorem IsMultigraphHamiltonianPacking.isMultigraphHamiltonianDecomposition_of_card_eq
    {M β : Type*} [DecidableEq M] {V : Finset M} {E_G : Finset β} {verts_G : β → Finset M}
    {k p : ℕ} {C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})}
    (h : IsMultigraphHamiltonianPacking V E_G verts_G k p C) (hcard : k * E_G.card = p * V.card) :
    IsMultigraphHamiltonianDecomposition V E_G verts_G k p C := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun d hd ↦ ?_⟩
  by_contra hne
  have hlt : ((Finset.univ : Finset (Fin p)).filter
        (fun s ↦ d ∈ cycleEdgeSet (fun j ↦ (C s j).1))).card <
      k * (E_G.filter (fun e ↦ verts_G e = d)).card :=
    lt_of_le_of_ne (h.2.2.2 d hd) hne
  have hsum_lt :
      ∑ d' ∈ E_G.image verts_G, ((Finset.univ : Finset (Fin p)).filter
        (fun s ↦ d' ∈ cycleEdgeSet (fun j ↦ (C s j).1))).card <
      ∑ d' ∈ E_G.image verts_G, k * (E_G.filter (fun e ↦ verts_G e = d')).card :=
    Finset.sum_lt_sum (fun d' hd' ↦ h.2.2.2 d' hd') ⟨d, hd, hlt⟩
  rw [sum_cycle_multiplicity_eq h.1 h.2.2.1, ← nat_mul_sum,
    sum_card_filter_verts_eq, hcard] at hsum_lt
  exact lt_irrefl _ hsum_lt

end MultigraphHamiltonian

/-! ## Section 2: Bridges with Simple Graphs and Star Projections -/

section Bridges

private theorem card_filter_id_eq_one {M : Type*} [DecidableEq M]
    {E_G : Finset (Finset M)} {d : Finset M} (hd : d ∈ E_G) :
    (E_G.filter (fun e ↦ id e = d)).card = 1 := by
  have hfilt : E_G.filter (fun e ↦ id e = d) = {d} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton, id_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hd, h⟩⟩
  rw [hfilt, Finset.card_singleton]

private theorem card_filter_erase_star_eq_one {M : Type*} [DecidableEq M]
    {E : Finset (Finset M)} {i : M} {d : Finset M} (hd : d ∈ projectedEdges E i) :
    ((E.filter fun e ↦ i ∈ e).filter (fun e ↦ e.erase i = d)).card = 1 := by
  have hfilt : (E.filter fun e ↦ i ∈ e).filter (fun e ↦ e.erase i = d) = {insert i d} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he, rfl⟩
      exact (insert_erase_of_mem_starEdges (mem_starEdges.mpr he)).symm
    · rintro rfl
      have hins := mem_starEdges.mp (insert_mem_starEdges_of_mem_projectedEdges hd)
      exact ⟨hins, erase_insert_of_mem_projectedEdges hd⟩
  rw [hfilt, Finset.card_singleton]

/-- On a simple graph `E_G : Finset (Finset M)` (`verts_G = id`),
`IsMultigraphHamiltonianPacking` coincides with `IsHamiltonianPacking`. -/
theorem isMultigraphHamiltonianPacking_simple_iff {M : Type*} [DecidableEq M]
    (V : Finset M) (E_G : Finset (Finset M)) (k p : ℕ)
    (C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})) :
    IsMultigraphHamiltonianPacking V E_G id k p C ↔ IsHamiltonianPacking V E_G k p C := by
  simp only [IsMultigraphHamiltonianPacking_def, IsHamiltonianPacking_def, Finset.image_id, id_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun d hd ↦ ?_
  have hcard : (E_G.filter (fun e ↦ e = d)).card = 1 := card_filter_id_eq_one hd
  rw [hcard, mul_one]

/-- On a simple graph `E_G : Finset (Finset M)` (`verts_G = id`),
`IsMultigraphHamiltonianDecomposition` coincides with `IsHamiltonianDecomposition`. -/
theorem isMultigraphHamiltonianDecomposition_simple_iff {M : Type*} [DecidableEq M]
    (V : Finset M) (E_G : Finset (Finset M)) (k p : ℕ)
    (C : Fin p → (ZMod V.card ≃ {x : M // x ∈ V})) :
    IsMultigraphHamiltonianDecomposition V E_G id k p C ↔
      IsHamiltonianDecomposition V E_G k p C := by
  simp only [IsMultigraphHamiltonianDecomposition_def, IsHamiltonianDecomposition_def,
    Finset.image_id, id_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun d hd ↦ ?_
  have hcard : (E_G.filter (fun e ↦ e = d)).card = 1 := card_filter_id_eq_one hd
  rw [hcard, mul_one]

/-- On the star projection of a simple hypergraph `E : Finset (Finset M)` at anchor `i`,
`IsMultigraphHamiltonianPacking` coincides with `IsHamiltonianPacking` on `projectedEdges E i`. -/
theorem isMultigraphHamiltonianPacking_projected_iff {M : Type*} [Fintype M] [DecidableEq M]
    (E : Finset (Finset M)) (i : M) (k p : ℕ)
    (C : Fin p → (ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)})) :
    IsMultigraphHamiltonianPacking (Finset.univ.erase i) (E.filter fun e ↦ i ∈ e)
      (fun e ↦ e.erase i) k p C ↔
      IsHamiltonianPacking (Finset.univ.erase i) (projectedEdges E i) k p C := by
  have himg : (E.filter fun e ↦ i ∈ e).image (fun e ↦ e.erase i) = projectedEdges E i := by
    rw [projectedEdges_def, starEdges_def]
  rw [IsMultigraphHamiltonianPacking_def, IsHamiltonianPacking_def, himg]
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr Iff.rfl ?_)
  · rw [← himg, Finset.forall_mem_image]
  · refine forall₂_congr fun d hd ↦ ?_
    rw [card_filter_erase_star_eq_one hd, mul_one]

/-- On the star projection of a simple hypergraph `E : Finset (Finset M)` at anchor `i`,
`IsMultigraphHamiltonianDecomposition` coincides with `IsHamiltonianDecomposition` on
`projectedEdges E i`. -/
theorem isMultigraphHamiltonianDecomposition_projected_iff {M : Type*} [Fintype M] [DecidableEq M]
    (E : Finset (Finset M)) (i : M) (k p : ℕ)
    (C : Fin p → (ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)})) :
    IsMultigraphHamiltonianDecomposition (Finset.univ.erase i) (E.filter fun e ↦ i ∈ e)
      (fun e ↦ e.erase i) k p C ↔
      IsHamiltonianDecomposition (Finset.univ.erase i) (projectedEdges E i) k p C := by
  have himg : (E.filter fun e ↦ i ∈ e).image (fun e ↦ e.erase i) = projectedEdges E i := by
    rw [projectedEdges_def, starEdges_def]
  rw [IsMultigraphHamiltonianDecomposition_def, IsHamiltonianDecomposition_def, himg]
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr Iff.rfl ?_)
  · rw [← himg, Finset.forall_mem_image]
  · refine forall₂_congr fun d hd ↦ ?_
    rw [card_filter_erase_star_eq_one hd, mul_one]

/-- If a multiset hypergraph `(E, verts)` is anchored at `i` (`∀ e ∈ E, i ∈ verts e`) and its
projected multigraph admits a `1`-copy Hamiltonian decomposition into `p` cycles, then
`|E| = p * (|M| - 1)`. -/
theorem card_edges_of_star_projected_decomposition {α M : Type*} [Fintype M] [DecidableEq M]
    {E : Finset α} {verts : α → Finset M} {i : M} {p : ℕ}
    {C : Fin p → (ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)})}
    (hstar : ∀ e ∈ E, i ∈ verts e)
    (hdec : IsMultigraphHamiltonianDecomposition (Finset.univ.erase i)
      (E.filter fun e ↦ i ∈ verts e) (fun e ↦ (verts e).erase i) 1 p C) :
    E.card = p * (Fintype.card M - 1) := by
  have hcard := hdec.card_edges_of_one
  rw [Finset.filter_true_of_mem hstar, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ] at hcard
  exact hcard

end Bridges

/-! ## Section 3: Multiset Hyperedge Cycle Assignment -/

section MultisetAssignment

/-- Given a multigraph Hamiltonian packing `C` of size `p` in `k` copies of the projected
multigraph `(E_i, fun e ↦ (verts e).erase i)` on `M \ {i}`, there exists an assignment
`L_edge : Fin p → Finset α` selecting one multiset hyperedge `e ∈ E_i` per cycle edge of
`C s`, such that each `(L_edge s).image verts` equals `liftedCycleEdges i (C s)` (hence is a
cycle-inducing 3-uniform hypergraph with anchor `i`), `verts` is injective on `L_edge s`,
`(L_edge s).card = |M| - 1`, and each `e ∈ E` is used at most `k` times if `i ∈ verts e`
(and `0` times otherwise). -/
theorem exists_multiset_lifted_cycle_assignment
    {α M : Type*} [Fintype M] [DecidableEq M] [DecidableEq α]
    {E : Finset α} {verts : α → Finset M} {i : M} {k p : ℕ}
    {C : Fin p → (ZMod (Finset.univ.erase i : Finset M).card ≃
      {x : M // x ∈ (Finset.univ.erase i : Finset M)})}
    (hpack : IsMultigraphHamiltonianPacking (Finset.univ.erase i)
      (E.filter fun e ↦ i ∈ verts e) (fun e ↦ (verts e).erase i) k p C) :
    ∃ L_edge : Fin p → Finset α,
      (∀ s : Fin p, L_edge s ⊆ E.filter fun e ↦ i ∈ verts e) ∧
      (∀ s : Fin p, IsCycleInducing3Uniform ((L_edge s).image verts) i) ∧
      (∀ s : Fin p, (L_edge s).image verts = liftedCycleEdges i (C s)) ∧
      (∀ s : Fin p, Set.InjOn verts (L_edge s : Set α)) ∧
      (∀ s : Fin p, (L_edge s).card = Fintype.card M - 1) ∧
      (∀ e ∈ E, ((Finset.univ : Finset (Fin p)).filter (fun s ↦ e ∈ L_edge s)).card ≤
        if i ∈ verts e then k else 0) := by
  classical
  let E_i : Finset α := E.filter fun e ↦ i ∈ verts e
  let verts_i : α → Finset M := fun e ↦ (verts e).erase i
  have hm : 4 ≤ Fintype.card M := by
    have hV := hpack.three_le_card
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at hV
    omega
  let S_d : Finset M → Finset (Fin p) := fun d ↦
    (Finset.univ : Finset (Fin p)).filter (fun s ↦ d ∈ cycleEdgeSet (fun j ↦ (C s j).1))
  let F_d : Finset M → Finset α := fun d ↦ E_i.filter (fun e ↦ verts_i e = d)
  have hcard_le : ∀ (d : Finset M), d ∈ E_i.image verts_i →
      Fintype.card ↥(S_d d) ≤ Fintype.card (↥(F_d d) × Fin k) := fun d hd ↦ by
    rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]
    exact hpack.card_filter_le hd
  let assign : ∀ (d : Finset M), d ∈ E_i.image verts_i →
      ↥(S_d d) → ↥(F_d d) × Fin k := fun d hd x ↦
    (Fintype.equivFin (↥(F_d d) × Fin k)).symm
      (Fin.castLE (hcard_le d hd) (Fintype.equivFin ↥(S_d d) x))
  have hassign_inj : ∀ (d : Finset M) (hd : d ∈ E_i.image verts_i),
      Function.Injective (assign d hd) := fun d hd x₁ x₂ h ↦ by
    have hfin := (Fintype.equivFin (↥(F_d d) × Fin k)).symm.injective h
    have hval : (Fin.castLE (hcard_le d hd) (Fintype.equivFin ↥(S_d d) x₁)).1 =
        (Fin.castLE (hcard_le d hd) (Fintype.equivFin ↥(S_d d) x₂)).1 :=
      congrArg Fin.val hfin
    exact (Fintype.equivFin ↥(S_d d)).injective (Fin.ext hval)
  let L_edge : Fin p → Finset α := fun s ↦
    (cycleEdgeSet (fun j ↦ (C s j).1)).attach.image fun d ↦
      (assign d.1 (hpack.cycleEdgeSet_subset s d.2)
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, d.2⟩⟩).1.1
  have hL_spec : ∀ {s : Fin p} {e : α}, e ∈ L_edge s →
      e ∈ E_i ∧ ∃ hd : verts_i e ∈ cycleEdgeSet (fun j ↦ (C s j).1),
        (assign (verts_i e) (hpack.cycleEdgeSet_subset s hd)
          ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hd⟩⟩).1.1 = e := by
    intro s e he
    simp only [L_edge, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he
    rcases he with ⟨d, hd, hassign_eq⟩
    have hmem_Fd :
        (assign d (hpack.cycleEdgeSet_subset s hd)
          ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hd⟩⟩).1.1 ∈ F_d d :=
      (assign d (hpack.cycleEdgeSet_subset s hd)
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hd⟩⟩).1.2
    rw [hassign_eq] at hmem_Fd
    rcases Finset.mem_filter.mp hmem_Fd with ⟨heEi, hverts_d⟩
    subst hverts_d
    exact ⟨heEi, hd, hassign_eq⟩
  have hsub : ∀ s : Fin p, L_edge s ⊆ E_i := fun s e he ↦ (hL_spec he).1
  have himg : ∀ s : Fin p, (L_edge s).image verts = liftedCycleEdges i (C s) := fun s ↦ by
    ext x
    rw [Finset.mem_image, liftedCycleEdges_def, Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      rcases hL_spec he with ⟨heEi, hd, _⟩
      exact ⟨verts_i e, hd, Finset.insert_erase (Finset.mem_filter.mp heEi).2⟩
    · rintro ⟨d, hd, rfl⟩
      let e := (assign d (hpack.cycleEdgeSet_subset s hd)
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hd⟩⟩).1.1
      have heL : e ∈ L_edge s := by
        simp only [L_edge, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨d, hd, rfl⟩
      have hmem_Fd : e ∈ F_d d :=
        (assign d (hpack.cycleEdgeSet_subset s hd)
          ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hd⟩⟩).1.2
      rcases Finset.mem_filter.mp hmem_Fd with ⟨heEi, hverts_d⟩
      refine ⟨e, heL, ?_⟩
      calc verts e = insert i ((verts e).erase i) :=
            (Finset.insert_erase (Finset.mem_filter.mp heEi).2).symm
        _ = insert i d := by rw [← hverts_d]
  have hcyc : ∀ s : Fin p, IsCycleInducing3Uniform ((L_edge s).image verts) i := fun s ↦ by
    rw [himg s]
    exact isCycleInducing3Uniform_liftedCycleEdges hm i (C s)
  have hinj : ∀ s : Fin p, Set.InjOn verts (L_edge s : Set α) := by
    intro s e₁ he₁ e₂ he₂ hveq
    rcases hL_spec he₁ with ⟨_, hd₁, ha₁⟩
    rcases hL_spec he₂ with ⟨_, hd₂, ha₂⟩
    have hvi : verts_i e₁ = verts_i e₂ := congrArg (fun t : Finset M ↦ t.erase i) hveq
    have hdep : ∀ {d₁ d₂ : Finset M} (h₁ : d₁ ∈ E_i.image verts_i)
        (h₂ : d₂ ∈ E_i.image verts_i) (hs₁ : s ∈ S_d d₁) (hs₂ : s ∈ S_d d₂),
        d₁ = d₂ →
        (assign d₁ h₁ ⟨s, hs₁⟩).1.1 = (assign d₂ h₂ ⟨s, hs₂⟩).1.1 := by
      rintro d₁ _ h₁ h₂ hs₁ hs₂ rfl
      rfl
    exact ha₁.symm.trans ((hdep (hpack.cycleEdgeSet_subset s hd₁)
      (hpack.cycleEdgeSet_subset s hd₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hd₁⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hd₂⟩) hvi).trans ha₂)
  have hcard : ∀ s : Fin p, (L_edge s).card = Fintype.card M - 1 := fun s ↦ by
    rw [← Finset.card_image_of_injOn (hinj s), (hcyc s).card_edges]
  have hmult : ∀ e ∈ E, ((Finset.univ : Finset (Fin p)).filter (fun s ↦ e ∈ L_edge s)).card ≤
      if i ∈ verts e then k else 0 := fun e he ↦ by
    by_cases hie : i ∈ verts e
    · simp only [hie, ↓reduceIte]
      let d : Finset M := verts_i e
      let T : Finset (Fin p) :=
        (Finset.univ : Finset (Fin p)).filter (fun s ↦ e ∈ L_edge s)
      have heEi : e ∈ E_i := Finset.mem_filter.mpr ⟨he, hie⟩
      have hd_img : d ∈ E_i.image verts_i := Finset.mem_image_of_mem verts_i heEi
      have hT_mem : ∀ s ∈ T, ∃ hs : s ∈ S_d d,
          (assign d hd_img ⟨s, hs⟩).1.1 = e := fun s hs ↦ by
        have heL : e ∈ L_edge s := (Finset.mem_filter.mp hs).2
        rcases hL_spec heL with ⟨_, hd_cyc, ha_eq⟩
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ s, hd_cyc⟩, ha_eq⟩
      choose hs_T hassign_T using hT_mem
      let cOf : ↥T → Fin k := fun s ↦ (assign d hd_img ⟨s.1, hs_T s.1 s.2⟩).2
      have hcOf_inj : Function.Injective cOf := fun s₁ s₂ hceq ↦ by
        have hfst : (assign d hd_img ⟨s₁.1, hs_T s₁.1 s₁.2⟩).1 =
            (assign d hd_img ⟨s₂.1, hs_T s₂.1 s₂.2⟩).1 :=
          Subtype.ext ((hassign_T s₁.1 s₁.2).trans (hassign_T s₂.1 s₂.2).symm)
        have hprod : assign d hd_img ⟨s₁.1, hs_T s₁.1 s₁.2⟩ =
            assign d hd_img ⟨s₂.1, hs_T s₂.1 s₂.2⟩ := Prod.ext hfst hceq
        have hs_eq := hassign_inj d hd_img hprod
        exact Subtype.ext (congrArg (fun x : ↥(S_d d) ↦ x.1) hs_eq)
      have hcard_T := Fintype.card_le_of_injective cOf hcOf_inj
      simpa [Fintype.card_coe, Fintype.card_fin] using hcard_T
    · simp only [hie, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
        Finset.mem_univ, true_implies]
      intro s heL
      exact hie (Finset.mem_filter.mp (hsub s heL)).2
  exact ⟨L_edge, hsub, hcyc, himg, hinj, hcard, hmult⟩

end MultisetAssignment

end Papers.arxiv_2601_10697
