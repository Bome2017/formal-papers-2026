module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu and Bo Zhou, "On k-connected
   vertex-pancyclic graphs without pancyclic edges", arXiv:2605.21165,
   https://arxiv.org/abs/2605.21165. Original paper copyright (c) 2026 Leyou Xu and Bo Zhou,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.LocalPancyclicity
public import Papers.arxiv_2605_21165.Construction

/-!
# Absence of Pancyclic Edges in $G_k$

Formalization of Subsection 3.2 of Leyou Xu and Bo Zhou,
*On $k$-connected vertex-pancyclic graphs without pancyclic edges* (`arXiv:2605.21165`), proving
that `SimpleGraph.portTriangleGraph k` ($G_k$) contains no pancyclic edges when `0 < k`:

1. **External edges avoid triangles**: Using `SimpleGraph.isSumFree_portFinset`, no external edge
   of `SimpleGraph.portTriangleGraph k` lies in a `3`-cycle.
2. **Internal edges avoid $4$-cycles**: Using `SimpleGraph.disjoint_portFinset`, no internal edge
   of `SimpleGraph.portTriangleGraph k` lies in a `4`-cycle.
3. **No pancyclic edges**: Combining both exclusions shows that every edge of
   `SimpleGraph.portTriangleGraph k` (`0 < k`) fails to be pancyclic.

## Main declarations

- `SimpleGraph.not_isCycle_three_mem_edges_external`: no external edge lies in a `3`-cycle.
- `SimpleGraph.not_isCycle_four_mem_edges_internal`: no internal edge lies in a `4`-cycle.
- `SimpleGraph.not_isPancyclicEdge_portTriangleGraph`: no edge of `portTriangleGraph k` (`0 < k`)
  is pancyclic.
- `SimpleGraph.not_exists_isPancyclicEdge_portTriangleGraph`: `portTriangleGraph k` (`0 < k`)
  contains no pancyclic edge.

## Source correspondence

`pancyclic0518.tex`:
- Subsection 3.2 (`\label{sec:noedge}`, lines 555–601):
  - Triangle avoidance for external edges: `SimpleGraph.not_isCycle_three_mem_edges_external`.
  - $4$-cycle avoidance for internal edges: `SimpleGraph.not_isCycle_four_mem_edges_internal`.
  - Lemma 4 (`\label{lem:no-pancyclic-edge}`, lines 559–601):
    `SimpleGraph.not_isPancyclicEdge_portTriangleGraph`,
    `SimpleGraph.not_exists_isPancyclicEdge_portTriangleGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace SimpleGraph

private lemma not_exists_common_neighbor_external {k : ℕ} {x y : Fin 3 → ZMod 2} {i : Fin 3}
    {r s : Fin k} (hxy : x ≠ y) (hsum : x + y ∈ portFinset i)
    (z : (Fin 3 → ZMod 2) × Fin 3 × Fin k)
    (hadjX : (portTriangleGraph k).Adj (x, i, r) z)
    (hadjY : (portTriangleGraph k).Adj (y, i, s) z) : False := by
  rcases z with ⟨z₁, j, q⟩
  rcases portTriangleGraph_adj.mp hadjX with ⟨hxz, _, hij⟩ | ⟨_, hij, hsumX⟩
  · change x = z₁ at hxz
    subst hxz
    have hne : (y, i, s).1 ≠ (x, j, q).1 := hxy.symm
    have hij' : i = j := ((portTriangleGraph_adj_ne_label hne).mp hadjY).1
    exact hij hij'
  · change i = j at hij
    change x + z₁ ∈ portFinset i at hsumX
    rcases portTriangleGraph_adj.mp hadjY with ⟨_, _, hij'⟩ | ⟨_, _, hsumY⟩
    · exact hij' hij
    · change y + z₁ ∈ portFinset i at hsumY
      have hsf := Set.isSumFree_iff.mp (isSumFree_portFinset i) hsumX hsumY
      have heq : (x + z₁) + (y + z₁) = x + y := by
        rw [add_add_add_comm, add_self_eq_zero_binary, add_zero]
      exact hsf (heq ▸ hsum)

/-- No external edge `s((x, i, r), (y, i, s))` (`x ≠ y` and `x + y ∈ portFinset i`) of
`portTriangleGraph k` belongs to the edge list of any `3`-cycle in `portTriangleGraph k`. -/
theorem not_isCycle_three_mem_edges_external {k : ℕ} {x y : Fin 3 → ZMod 2} {i : Fin 3}
    {r s : Fin k} (hxy : x ≠ y) (hsum : x + y ∈ portFinset i)
    {u : (Fin 3 → ZMod 2) × Fin 3 × Fin k} (c : (portTriangleGraph k).Walk u u)
    (hc : c.IsCycle) (hlen : c.length = 3) :
    s((x, i, r), (y, i, s)) ∉ c.edges := by
  intro hmem
  let v₀ : (Fin 3 → ZMod 2) × Fin 3 × Fin k := (x, i, r)
  have hv0_supp : v₀ ∈ c.support := c.fst_mem_support_of_mem_edges hmem
  let c' := c.rotate v₀ hv0_supp
  have hc' : c'.IsCycle := (c.isCycle_rotate hv0_supp).mpr hc
  have hlen' : c'.length = 3 := (c.length_rotate v₀ hv0_supp).trans hlen
  have hmem' : s(v₀, (y, i, s)) ∈ c'.edges := (c.rotate_edges v₀ hv0_supp).mem_iff.mpr hmem
  have hadj01 : (portTriangleGraph k).Adj v₀ (c'.getVert 1) := c'.adj_snd hc'.not_nil
  have hadj12 : (portTriangleGraph k).Adj (c'.getVert 1) (c'.getVert 2) :=
    c'.adj_getVert_succ (by omega : 1 < c'.length)
  have hadj20 : (portTriangleGraph k).Adj (c'.getVert 2) v₀ := by
    simpa only [Walk.penultimate, hlen'] using c'.adj_penultimate hc'.not_nil
  rcases hc'.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges hmem' with h1 | h2
  · have hv1 : c'.getVert 1 = (y, i, s) := h1.symm
    exact not_exists_common_neighbor_external hxy hsum (c'.getVert 2) hadj20.symm (hv1 ▸ hadj12)
  · have hv2 : c'.getVert 2 = (y, i, s) := by
      simpa only [Walk.penultimate, hlen'] using h2.symm
    exact not_exists_common_neighbor_external hxy hsum (c'.getVert 1) hadj01 (hv2 ▸ hadj12.symm)

private lemma not_internal_first_of_path_three {k : ℕ} {x : Fin 3 → ZMod 2} {i j : Fin 3}
    {r : Fin k} (hij : i ≠ j) {a b : (Fin 3 → ZMod 2) × Fin 3 × Fin k}
    (h2 : (portTriangleGraph k).Adj a b) (h3 : (portTriangleGraph k).Adj b (x, j, r))
    (ha3 : a ≠ (x, j, r)) (hb0 : b ≠ (x, i, r)) (hb3 : b ≠ (x, j, r)) :
    ¬ (x = a.1 ∧ r = a.2.2 ∧ i ≠ a.2.1) := by
  rintro ⟨hxa, hra, hia⟩
  rcases a with ⟨a₁, ha, p⟩
  rcases b with ⟨b₁, hb, q⟩
  dsimp only at hxa hra hia
  subst hxa
  subst hra
  have haj : ha ≠ j := fun h ↦ ha3 (by subst h; rfl)
  rcases portTriangleGraph_adj.mp h2 with ⟨hab, hpq, hab_port⟩ | ⟨hab, hab_port, _⟩
  · dsimp only at hab hpq hab_port
    subst hab
    subst hpq
    have hbi : hb ≠ i := fun h ↦ hb0 (by subst h; rfl)
    have hbj : hb ≠ j := fun h ↦ hb3 (by subst h; rfl)
    have hi_lt : i.val < 3 := i.isLt
    have hj_lt : j.val < 3 := j.isLt
    have ha_lt : ha.val < 3 := ha.isLt
    have hb_lt : hb.val < 3 := hb.isLt
    have hij_val : i.val ≠ j.val := Fin.val_ne_of_ne hij
    have hia_val : i.val ≠ ha.val := Fin.val_ne_of_ne hia
    have haj_val : ha.val ≠ j.val := Fin.val_ne_of_ne haj
    have hbi_val : hb.val ≠ i.val := Fin.val_ne_of_ne hbi
    have hbj_val : hb.val ≠ j.val := Fin.val_ne_of_ne hbj
    have hba_val : ha.val ≠ hb.val := Fin.val_ne_of_ne hab_port
    omega
  · dsimp only at hab hab_port
    have hbx : (b₁, hb, q).1 ≠ (x, j, r).1 := hab.symm
    have hbj : hb = j := ((portTriangleGraph_adj_ne_label hbx).mp h3).1
    exact haj (hab_port.trans hbj)

private lemma not_exists_path_three_internal {k : ℕ} {x : Fin 3 → ZMod 2} {i j : Fin 3}
    {r : Fin k} (hij : i ≠ j) {a b : (Fin 3 → ZMod 2) × Fin 3 × Fin k}
    (h1 : (portTriangleGraph k).Adj (x, i, r) a)
    (h2 : (portTriangleGraph k).Adj a b)
    (h3 : (portTriangleGraph k).Adj b (x, j, r))
    (ha0 : a ≠ (x, i, r)) (ha3 : a ≠ (x, j, r))
    (hb0 : b ≠ (x, i, r)) (hb3 : b ≠ (x, j, r)) : False := by
  have h1_not := not_internal_first_of_path_three hij h2 h3 ha3 hb0 hb3
  have h3_not := not_internal_first_of_path_three hij.symm h2.symm h1.symm hb0 ha3 ha0
  have h1_ext : x ≠ a.1 ∧ i = a.2.1 ∧ x + a.1 ∈ portFinset i :=
    (portTriangleGraph_adj.mp h1).resolve_left h1_not
  have h3_ext : x ≠ b.1 ∧ j = b.2.1 ∧ x + b.1 ∈ portFinset j :=
    (portTriangleGraph_adj.mp h3.symm).resolve_left h3_not
  rcases portTriangleGraph_adj.mp h2 with ⟨hab, _, _⟩ | ⟨_, hab_port, _⟩
  · have hmem_i : x + a.1 ∈ portFinset i := h1_ext.2.2
    have hmem_j : x + a.1 ∈ portFinset j := hab ▸ h3_ext.2.2
    exact Finset.disjoint_left.mp (disjoint_portFinset hij) hmem_i hmem_j
  · exact hij (h1_ext.2.1.trans (hab_port.trans h3_ext.2.1.symm))

/-- No internal edge `s((x, i, r), (x, j, r))` (`i ≠ j`) of `portTriangleGraph k` belongs to the
edge list of any `4`-cycle in `portTriangleGraph k`. -/
theorem not_isCycle_four_mem_edges_internal {k : ℕ} {x : Fin 3 → ZMod 2} {i j : Fin 3}
    {r : Fin k} (hij : i ≠ j) {u : (Fin 3 → ZMod 2) × Fin 3 × Fin k}
    (c : (portTriangleGraph k).Walk u u) (hc : c.IsCycle) (hlen : c.length = 4) :
    s((x, i, r), (x, j, r)) ∉ c.edges := by
  intro hmem
  let v₀ : (Fin 3 → ZMod 2) × Fin 3 × Fin k := (x, i, r)
  have hv0_supp : v₀ ∈ c.support := c.fst_mem_support_of_mem_edges hmem
  let c' := c.rotate v₀ hv0_supp
  have hc' : c'.IsCycle := (c.isCycle_rotate hv0_supp).mpr hc
  have hlen' : c'.length = 4 := (c.length_rotate v₀ hv0_supp).trans hlen
  have hmem' : s(v₀, (x, j, r)) ∈ c'.edges := (c.rotate_edges v₀ hv0_supp).mem_iff.mpr hmem
  have hne : ∀ a b : ℕ, a ≤ 3 → b ≤ 3 → a ≠ b → c'.getVert a ≠ c'.getVert b :=
    fun a b ha hb hab heq ↦ hab (hc'.getVert_injOn' (by rw [Set.mem_ofPred_eq, hlen']; omega)
      (by rw [Set.mem_ofPred_eq, hlen']; omega) heq)
  have hv0 : c'.getVert 0 = v₀ := c'.getVert_zero
  have hadj01 : (portTriangleGraph k).Adj v₀ (c'.getVert 1) := c'.adj_snd hc'.not_nil
  have hadj12 : (portTriangleGraph k).Adj (c'.getVert 1) (c'.getVert 2) :=
    c'.adj_getVert_succ (by omega : 1 < c'.length)
  have hadj23 : (portTriangleGraph k).Adj (c'.getVert 2) (c'.getVert 3) :=
    c'.adj_getVert_succ (by omega : 2 < c'.length)
  have hadj30 : (portTriangleGraph k).Adj (c'.getVert 3) v₀ := by
    simpa only [Walk.penultimate, hlen'] using c'.adj_penultimate hc'.not_nil
  have hne10 : c'.getVert 1 ≠ v₀ :=
    fun h ↦ hne 1 0 (by omega) (by omega) (by omega) (h.trans hv0.symm)
  have hne20 : c'.getVert 2 ≠ v₀ :=
    fun h ↦ hne 2 0 (by omega) (by omega) (by omega) (h.trans hv0.symm)
  have hne30 : c'.getVert 3 ≠ v₀ :=
    fun h ↦ hne 3 0 (by omega) (by omega) (by omega) (h.trans hv0.symm)
  rcases hc'.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges hmem' with h1 | h3
  · have hv1 : c'.getVert 1 = (x, j, r) := h1.symm
    have hne21 : c'.getVert 2 ≠ (x, j, r) := hv1 ▸ hne 2 1 (by omega) (by omega) (by omega)
    have hne31 : c'.getVert 3 ≠ (x, j, r) := hv1 ▸ hne 3 1 (by omega) (by omega) (by omega)
    exact not_exists_path_three_internal hij.symm (hv1 ▸ hadj12) hadj23 hadj30
      hne21 hne20 hne31 hne30
  · have hv3 : c'.getVert 3 = (x, j, r) := by
      simpa only [Walk.penultimate, hlen'] using h3.symm
    have hne13 : c'.getVert 1 ≠ (x, j, r) := hv3 ▸ hne 1 3 (by omega) (by omega) (by omega)
    have hne23 : c'.getVert 2 ≠ (x, j, r) := hv3 ▸ hne 2 3 (by omega) (by omega) (by omega)
    exact not_exists_path_three_internal hij hadj01 hadj12 (hv3 ▸ hadj23)
      hne10 hne13 hne20 hne23

/-- For every `0 < k`, no edge `e ∈ (portTriangleGraph k).edgeSet` is a pancyclic edge of
`portTriangleGraph k`. -/
theorem not_isPancyclicEdge_portTriangleGraph {k : ℕ} (hk : 0 < k)
    {e : Sym2 ((Fin 3 → ZMod 2) × Fin 3 × Fin k)} (he : e ∈ (portTriangleGraph k).edgeSet) :
    ¬ (portTriangleGraph k).IsPancyclicEdge e := by
  induction e using Sym2.ind with
  | _ u v =>
    rcases u with ⟨x, i, r⟩
    rcases v with ⟨y, j, s⟩
    have hadj : (portTriangleGraph k).Adj (x, i, r) (y, j, s) :=
      (portTriangleGraph k).mem_edgeSet.mp he
    have hcard : Fintype.card ((Fin 3 → ZMod 2) × Fin 3 × Fin k) = 24 * k :=
      card_portTriangleVertex k
    intro hpan
    rcases portTriangleGraph_adj.mp hadj with ⟨hxy, hrs, hij⟩ | ⟨hxy, hij, hsum⟩
    · dsimp only at hxy hrs hij
      subst hxy
      subst hrs
      obtain ⟨w, c, hc, hlen, hmem⟩ := (isPancyclicEdge_iff.mp hpan).2 4 (by omega)
        (by rw [hcard]; omega)
      exact not_isCycle_four_mem_edges_internal hij c hc hlen hmem
    · dsimp only at hxy hij hsum
      subst hij
      obtain ⟨w, c, hc, hlen, hmem⟩ := (isPancyclicEdge_iff.mp hpan).2 3 (by omega)
        (by rw [hcard]; omega)
      exact not_isCycle_three_mem_edges_external hxy hsum c hc hlen hmem

/-- For every `0 < k`, `portTriangleGraph k` contains no pancyclic edge. -/
theorem not_exists_isPancyclicEdge_portTriangleGraph {k : ℕ} (hk : 0 < k) :
    ¬ ∃ e ∈ (portTriangleGraph k).edgeSet, (portTriangleGraph k).IsPancyclicEdge e := by
  rintro ⟨e, he, hpan⟩
  exact not_isPancyclicEdge_portTriangleGraph hk he hpan

end SimpleGraph
