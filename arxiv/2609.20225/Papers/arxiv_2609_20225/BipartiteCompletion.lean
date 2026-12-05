module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yongtao Li, Lele Liu, and Bo Ning, "The spectral Erdős book theorem: sharp bounds and stability",
arXiv:2609.20225, https://arxiv.org/abs/2609.20225. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.SpectralTuran

/-!
# Bipartite Completion and Spectral Perturbation Bounds

This module formalizes complete bipartite subgraphs on explicit vertex subsets, symmetric-difference
edge edit distance, the bipartite completion lemma relating edge edit distance to the spectral
deficit `m - λ(G) ^ 2`, and the Rayleigh–Frobenius spectral perturbation bound for subgraphs.

## Main declarations

- **Complete bipartite graphs on subsets & edge edit distance**:
  - `SimpleGraph.SpectralBook.completeBipartiteOn`,
    `SimpleGraph.SpectralBook.completeBipartiteOn_def`,
    `SimpleGraph.SpectralBook.instDecidableRelCompleteBipartiteOnAdj`,
    `SimpleGraph.SpectralBook.completeBipartiteOn_adj`,
    `SimpleGraph.SpectralBook.completeBipartiteOn_adj_of_disjoint`,
    `SimpleGraph.SpectralBook.card_edgeFinset_completeBipartiteOn_of_disjoint`,
    `SimpleGraph.SpectralBook.isCompleteBipartite_completeBipartiteOn`,
    `SimpleGraph.SpectralBook.iso_turanGraph_two_of_completeBipartiteOn`.
  - `SimpleGraph.SpectralBook.edgeEditDist`,
    `SimpleGraph.SpectralBook.edgeEditDist_def`,
    `SimpleGraph.SpectralBook.edgeEditDist_comm`,
    `SimpleGraph.SpectralBook.edgeEditDist_self`,
    `SimpleGraph.SpectralBook.edgeEditDist_triangle`,
    `SimpleGraph.SpectralBook.edgeEditDist_eq_card_sdiff_of_le`.
- **Bipartite completion**:
  - `SimpleGraph.SpectralBook.bipartite_completion_of_edge`,
    `SimpleGraph.SpectralBook.bipartite_completion`.
- **Rayleigh–Frobenius spectral perturbation bound**:
  - `SimpleGraph.SpectralBook.adjSpectralRadius_sub_le_sqrt_two_mul_card_sdiff`.

## Source correspondence

Corresponds to `Sharp_spectral_booksize-9-16.tex`:
- `\label{lem:bipartite-completion}` (lines 2347–2440):
  `SimpleGraph.SpectralBook.bipartite_completion_of_edge`,
  `SimpleGraph.SpectralBook.bipartite_completion`.
- Spectral perturbation bound (lines 2593–2598):
  `SimpleGraph.SpectralBook.adjSpectralRadius_sub_le_sqrt_two_mul_card_sdiff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Matrix

namespace SimpleGraph.SpectralBook

/-! ### 1. Complete Bipartite Graph on Vertex Subsets and Edge Edit Distance -/

section CompleteBipartiteOn

/-- The complete bipartite simple graph with parts `X, Y : Finset V` on vertex type `V`: two
distinct vertices are adjacent if and only if one belongs to `X` and the other belongs to `Y`. -/
def completeBipartiteOn {V : Type*} (X Y : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦
    ⟨hne.symm, h.elim (fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩) (fun ⟨hu, hv⟩ ↦ Or.inl ⟨hv, hu⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `completeBipartiteOn`. -/
theorem completeBipartiteOn_def {V : Type*} (X Y : Finset V) :
    completeBipartiteOn X Y =
      { Adj := fun u v ↦ u ≠ v ∧ ((u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X))
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦
          ⟨hne.symm, h.elim (fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩) (fun ⟨hu, hv⟩ ↦ Or.inl ⟨hv, hu⟩)⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } :=
  rfl

/-- Decidable adjacency instance for `completeBipartiteOn`. -/
instance instDecidableRelCompleteBipartiteOnAdj {V : Type*} [DecidableEq V]
    (X Y : Finset V) : DecidableRel (completeBipartiteOn X Y).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X))))

/-- Adjacency characterization for `completeBipartiteOn`. -/
@[simp, grind =]
theorem completeBipartiteOn_adj {V : Type*} {X Y : Finset V} {u v : V} :
    (completeBipartiteOn X Y).Adj u v ↔ u ≠ v ∧ ((u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) :=
  Iff.rfl

/-- When `X` and `Y` are disjoint, adjacency in `completeBipartiteOn X Y` reduces to having one
endpoint in `X` and the other in `Y`. -/
theorem completeBipartiteOn_adj_of_disjoint {V : Type*} {X Y : Finset V}
    (hXY : Disjoint X Y) {u v : V} :
    (completeBipartiteOn X Y).Adj u v ↔ (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X) := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  rcases h with ⟨huX, huY⟩ | ⟨huY, huX⟩
  · exact Finset.disjoint_left.mp hXY huX huY
  · exact Finset.disjoint_left.mp hXY huX huY

/-- When `X` and `Y` are disjoint, the number of edges of `completeBipartiteOn X Y` equals
`#X * #Y`. -/
theorem card_edgeFinset_completeBipartiteOn_of_disjoint {V : Type*} {X Y : Finset V}
    [Fintype (completeBipartiteOn X Y).edgeSet] (hXY : Disjoint X Y) :
    #(completeBipartiteOn X Y).edgeFinset = #X * #Y := by
  rw [← Finset.card_product]
  refine (Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_).symm
  · intro p hp
    rw [Finset.mem_product] at hp
    exact mem_edgeFinset.mpr ((completeBipartiteOn_adj_of_disjoint hXY).mpr (Or.inl hp))
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_product] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact False.elim (Finset.disjoint_left.mp hXY hp₁.1 (h1 ▸ hp₂.2))
  · intro e he
    induction e using Sym2.ind with | _ u v =>
    have hadj := (completeBipartiteOn_adj_of_disjoint hXY).mp (mem_edgeFinset.mp he)
    rcases hadj with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
    · exact ⟨(u, v), Finset.mem_product.mpr ⟨huX, hvY⟩, rfl⟩
    · exact ⟨(v, u), Finset.mem_product.mpr ⟨hvX, huY⟩, Sym2.eq_swap⟩

/-- If `X` and `Y` are nonempty disjoint finsets partitioning `Finset.univ`, then
`completeBipartiteOn X Y` satisfies `SimpleGraph.IsCompleteBipartite`. -/
theorem isCompleteBipartite_completeBipartiteOn {V : Type*} [Fintype V] [DecidableEq V]
    {X Y : Finset V} (hXY : Disjoint X Y) (hunion : X ∪ Y = Finset.univ)
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    (completeBipartiteOn X Y).IsCompleteBipartite := by
  refine (isCompleteBipartite_iff (completeBipartiteOn X Y)).mpr
    ⟨(X : Set V), (Y : Set V), hX, hY, Finset.disjoint_coe.mpr hXY, ?_, fun u v ↦ ?_⟩
  · rw [← Finset.coe_union, hunion, Finset.coe_univ]
  · simpa only [Finset.mem_coe] using completeBipartiteOn_adj_of_disjoint hXY

/-- If `X` and `Y` are disjoint finsets partitioning `Finset.univ` with `#X = |V| / 2` and
`#Y = (|V| + 1) / 2`, then `completeBipartiteOn X Y` is isomorphic to `turanGraph |V| 2`. -/
theorem iso_turanGraph_two_of_completeBipartiteOn {V : Type*} [Fintype V] [DecidableEq V]
    {X Y : Finset V} (hXY : Disjoint X Y) (hunion : X ∪ Y = Finset.univ)
    (hX : #X = Fintype.card V / 2) (hY : #Y = (Fintype.card V + 1) / 2) :
    Nonempty (completeBipartiteOn X Y ≃g turanGraph (Fintype.card V) 2) := by
  let eX : {v : V // v ∈ X} ≃ Fin (Fintype.card V / 2) :=
    Fintype.equivFinOfCardEq (by simp [hX])
  let eY : {v : V // v ∈ Y} ≃ Fin ((Fintype.card V + 1) / 2) :=
    Fintype.equivFinOfCardEq (by simp [hY])
  have hnotX : ∀ v : V, v ∉ X ↔ v ∈ Y := fun v ↦
    ⟨(Finset.mem_union.mp (hunion ▸ Finset.mem_univ v)).resolve_left,
      fun hvY hvX ↦ Finset.disjoint_left.mp hXY hvX hvY⟩
  let toF : V → Fin (Fintype.card V) := fun v ↦
    if hv : v ∈ X then ⟨2 * (eX ⟨v, hv⟩).1 + 1, by omega⟩
    else ⟨2 * (eY ⟨v, (hnotX v).mp hv⟩).1, by omega⟩
  let invF : Fin (Fintype.card V) → V := fun k ↦
    if hk : k.1 % 2 = 1 then (eX.symm ⟨k.1 / 2, by omega⟩).1
    else (eY.symm ⟨k.1 / 2, by omega⟩).1
  have htoF_pos : ∀ {w : V} (hw : w ∈ X), (toF w).1 = 2 * (eX ⟨w, hw⟩).1 + 1 := fun hw ↦ by
    simp [toF, hw]
  have htoF_neg : ∀ {w : V} (hw : w ∉ X), (toF w).1 = 2 * (eY ⟨w, (hnotX w).mp hw⟩).1 :=
    fun hw ↦ by simp [toF, hw]
  have hmod : ∀ w : V, (toF w).1 % 2 = if w ∈ X then 1 else 0 := fun w ↦ by
    by_cases hw : w ∈ X
    · rw [htoF_pos hw]; simp only [hw, ↓reduceIte]; omega
    · rw [htoF_neg hw]; simp only [hw, ↓reduceIte]; omega
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun v ↦ by
      dsimp [invF]
      split_ifs with hm
      · have hv : v ∈ X := by
          by_contra hv'
          have h0 : (toF v).1 % 2 = 0 := by rw [hmod v]; simp only [hv', ↓reduceIte]
          omega
        have h1 : (toF v).1 = 2 * (eX ⟨v, hv⟩).1 + 1 := htoF_pos hv
        have hfin : (⟨(toF v).1 / 2, by omega⟩ : Fin (Fintype.card V / 2)) = eX ⟨v, hv⟩ :=
          Fin.ext (by simp only; omega)
        rw [hfin, eX.symm_apply_apply]
      · have hv : v ∉ X := fun hv' ↦ by
          have h1 : (toF v).1 % 2 = 1 := by rw [hmod v]; simp only [hv', ↓reduceIte]
          omega
        have h0 : (toF v).1 = 2 * (eY ⟨v, (hnotX v).mp hv⟩).1 := htoF_neg hv
        have hfin : (⟨(toF v).1 / 2, by omega⟩ : Fin ((Fintype.card V + 1) / 2)) =
            eY ⟨v, (hnotX v).mp hv⟩ := Fin.ext (by simp only; omega)
        rw [hfin, eY.symm_apply_apply]
    right_inv := fun k ↦ by
      apply Fin.ext
      dsimp [invF]
      split_ifs with hk
      · have hmem : (eX.symm ⟨k.1 / 2, by omega⟩).1 ∈ X := (eX.symm ⟨k.1 / 2, by omega⟩).2
        rw [htoF_pos hmem]
        have heq := congrArg Fin.val (eX.apply_symm_apply ⟨k.1 / 2, by omega⟩)
        change (eX ⟨(eX.symm ⟨k.1 / 2, _⟩).1, hmem⟩).1 = k.1 / 2 at heq
        omega
      · have hmem : (eY.symm ⟨k.1 / 2, by omega⟩).1 ∉ X :=
          (hnotX _).mpr (eY.symm ⟨k.1 / 2, by omega⟩).2
        rw [htoF_neg hmem]
        have heq := congrArg Fin.val (eY.apply_symm_apply ⟨k.1 / 2, by omega⟩)
        change (eY ⟨(eY.symm ⟨k.1 / 2, _⟩).1, (hnotX _).mp hmem⟩).1 = k.1 / 2 at heq
        omega
    map_rel_iff' := fun {u v} ↦ by
      change (turanGraph (Fintype.card V) 2).Adj (toF u) (toF v) ↔
        (completeBipartiteOn X Y).Adj u v
      rw [turanGraph_adj, completeBipartiteOn_adj_of_disjoint hXY, hmod u, hmod v]
      by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
      · have huY : u ∉ Y := fun h ↦ Finset.disjoint_left.mp hXY hu h
        have hvY : v ∉ Y := fun h ↦ Finset.disjoint_left.mp hXY hv h
        simp [hu, hv, huY, hvY]
      · simp [hu, hv, (hnotX v).mp hv]
      · simp [hu, hv, (hnotX u).mp hu]
      · simp [hu, hv] }⟩

end CompleteBipartiteOn

section EdgeEditDist

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The symmetric-difference edge edit distance `|E(G) ∆ E(H)|` between two finite simple graphs
on a common vertex type `V`. -/
def edgeEditDist (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] : ℕ :=
  #(symmDiff G.edgeFinset H.edgeFinset)

/-- Definitional unfolding of `edgeEditDist`. -/
theorem edgeEditDist_def (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    edgeEditDist G H = #(symmDiff G.edgeFinset H.edgeFinset) :=
  rfl

/-- Symmetry of `edgeEditDist`: `edgeEditDist G H = edgeEditDist H G`. -/
theorem edgeEditDist_comm (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    edgeEditDist G H = edgeEditDist H G := by
  rw [edgeEditDist_def, edgeEditDist_def, symmDiff_comm]

/-- The edge edit distance from any finite simple graph to itself is `0`. -/
@[simp, grind =]
theorem edgeEditDist_self (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeEditDist G G = 0 := by
  rw [edgeEditDist_def, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty]

/-- Triangle inequality for `edgeEditDist`. -/
theorem edgeEditDist_triangle (G H K : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel K.Adj] :
    edgeEditDist G K ≤ edgeEditDist G H + edgeEditDist H K := by
  rw [edgeEditDist_def, edgeEditDist_def, edgeEditDist_def]
  have hsub : symmDiff G.edgeFinset K.edgeFinset ⊆
      symmDiff G.edgeFinset H.edgeFinset ∪ symmDiff H.edgeFinset K.edgeFinset := by
    intro e he
    simp only [Finset.mem_symmDiff, Finset.mem_union] at he ⊢
    tauto
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- When `G ≤ H`, `edgeEditDist G H` equals `#(H.edgeFinset \ G.edgeFinset)`. -/
theorem edgeEditDist_eq_card_sdiff_of_le {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hGH : G ≤ H) :
    edgeEditDist G H = #(H.edgeFinset \ G.edgeFinset) := by
  rw [edgeEditDist_def, symmDiff_of_le (edgeFinset_mono hGH)]

private lemma edgeEditDist_eq_card_sdiff_add_card_sdiff (G H : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel H.Adj] :
    edgeEditDist G H = #(G.edgeFinset \ H.edgeFinset) + #(H.edgeFinset \ G.edgeFinset) := by
  rw [edgeEditDist_def, symmDiff_def, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro e he1 he2
  rw [Finset.mem_sdiff] at he1 he2
  exact he2.2 he1.1

end EdgeEditDist

/-! ### 2. Bipartite Completion Lemma -/

section BipartiteCompletion

private lemma exists_bipartition_finset_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsBipartite) :
    ∃ U W : Finset V, Disjoint U W ∧ U ∪ W = Finset.univ ∧
      ∀ u v : V, G.Adj u v → (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U) := by
  obtain ⟨c⟩ := hG
  let U : Finset V := Finset.univ.filter fun v ↦ c v = 0
  let W : Finset V := Finset.univ.filter fun v ↦ c v = 1
  refine ⟨U, W, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hvU hvW
    simp only [U, W, Finset.mem_filter, Finset.mem_univ, true_and] at hvU hvW
    omega
  · ext v
    simp only [U, W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  · intro u v huv
    have hne : c u ≠ c v := c.valid huv
    simp only [U, W, Finset.mem_filter, Finset.mem_univ, true_and]
    omega

private lemma card_bipartite_edges_eq_card_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U W : Finset V} (hUW : Disjoint U W)
    (hEdges : ∀ u v : V, G.Adj u v → (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U)) :
    #((U ×ˢ W).filter fun p ↦ G.Adj p.1 p.2) = #G.edgeFinset := by
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact mem_edgeFinset.mpr hp.2
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact False.elim (Finset.disjoint_left.mp hUW hp₁.1.1 (h1 ▸ hp₂.1.2))
  · intro e he
    induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := mem_edgeFinset.mp he
    rcases hEdges u v hadj with ⟨huU, hvW⟩ | ⟨huW, hvU⟩
    · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huU, hvW⟩, hadj⟩, rfl⟩
    · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvU, huW⟩, hadj.symm⟩,
        Sym2.eq_swap⟩

private lemma quarter_minor_sum_eq {V : Type*} (U W : Finset V) (M : V → V → ℝ)
    (hM01 : ∀ u w : V, M u w = 0 ∨ M u w = 1) :
    (1 / 4 : ℝ) * ∑ u ∈ U, ∑ u' ∈ U, ∑ v ∈ W, ∑ v' ∈ W,
        (M u v * M u' v' - M u v' * M u' v) ^ 2 =
      ((∑ u ∈ U, ∑ w ∈ W, M u w) ^ 2 -
        ∑ u ∈ U, ∑ u' ∈ U, (∑ w ∈ W, M u w * M u' w) ^ 2) / 2 := by
  have hMsq : ∀ u w : V, M u w ^ 2 = M u w := fun u w ↦ by
    rcases hM01 u w with h | h <;> simp [h]
  have hexp : ∀ u u' : V,
      ∑ v ∈ W, ∑ v' ∈ W, (M u v * M u' v' - M u v' * M u' v) ^ 2 =
        (∑ v ∈ W, M u v) * (∑ v' ∈ W, M u' v') +
          (∑ v ∈ W, M u' v) * (∑ v' ∈ W, M u v') -
          2 * (∑ w ∈ W, M u w * M u' w) ^ 2 := fun u u' ↦ by
    have hpt : ∀ v v' : V, (M u v * M u' v' - M u v' * M u' v) ^ 2 =
        M u v * M u' v' + M u' v * M u v' -
          2 * ((M u v * M u' v) * (M u v' * M u' v')) := fun v v' ↦ by
      calc
        (M u v * M u' v' - M u v' * M u' v) ^ 2
            = M u v ^ 2 * M u' v' ^ 2 + M u' v ^ 2 * M u v' ^ 2 -
                2 * ((M u v * M u' v) * (M u v' * M u' v')) := by ring
        _ = M u v * M u' v' + M u' v * M u v' -
              2 * ((M u v * M u' v) * (M u v' * M u' v')) := by
          rw [hMsq u v, hMsq u' v', hMsq u v', hMsq u' v]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    rw [sq]
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 :
      ∑ u ∈ U, ∑ u' ∈ U, (∑ v ∈ W, M u v) * (∑ v' ∈ W, M u' v') =
        (∑ u ∈ U, ∑ w ∈ W, M u w) ^ 2 := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
  have h2 :
      ∑ u ∈ U, ∑ u' ∈ U, (∑ v ∈ W, M u' v) * (∑ v' ∈ W, M u v') =
        (∑ u ∈ U, ∑ w ∈ W, M u w) ^ 2 := by
    rw [Finset.sum_comm, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u' _ ↦ (Finset.mul_sum _ _ _).symm
  rw [h1, h2]
  simp_rw [← Finset.mul_sum]
  ring

private lemma sum_sq_biadj_gram_ge_adjSpectralRadius_pow_four {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {U W : Finset V}
    (hUW : Disjoint U W) (hunion : U ∪ W = Finset.univ)
    (hEdges : ∀ u v : V, G.Adj u v → (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U))
    (hρ : 0 < G.adjSpectralRadius) :
    let M : V → V → ℝ := fun u w ↦ if G.Adj u w then 1 else 0
    G.adjSpectralRadius ^ 4 ≤ ∑ u ∈ U, ∑ u' ∈ U, (∑ w ∈ W, M u w * M u' w) ^ 2 := by
  intro M
  obtain ⟨x, _, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  let ρ : ℝ := G.adjSpectralRadius
  have hrowU : ∀ u ∈ U, ∑ w ∈ W, M u w * x w = ρ * x u := fun u hu ↦ by
    have he := congrFun heig u
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at he
    have hsplit : ∑ w ∈ G.neighborFinset u, x w = ∑ w ∈ W, M u w * x w := by
      rw [neighborFinset_eq_filter, Finset.sum_filter, ← hunion, Finset.sum_union hUW]
      have hU0 : ∑ z ∈ U, (if G.Adj u z then x z else 0) = 0 := Finset.sum_eq_zero fun z hz ↦ by
        have hnz : ¬ G.Adj u z := fun hadj ↦ by
          rcases hEdges u z hadj with ⟨_, hzW⟩ | ⟨huW, _⟩
          · exact Finset.disjoint_left.mp hUW hz hzW
          · exact Finset.disjoint_left.mp hUW hu huW
        simp [hnz]
      rw [hU0, zero_add]
      exact Finset.sum_congr rfl fun w _ ↦ by simp [M]
    exact hsplit.symm.trans he
  have hrowW : ∀ w ∈ W, ∑ u ∈ U, M u w * x u = ρ * x w := fun w hw ↦ by
    have he := congrFun heig w
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at he
    have hsplit : ∑ u ∈ G.neighborFinset w, x u = ∑ u ∈ U, M u w * x u := by
      rw [neighborFinset_eq_filter, Finset.sum_filter, ← hunion, Finset.sum_union hUW]
      have hW0 : ∑ z ∈ W, (if G.Adj w z then x z else 0) = 0 := Finset.sum_eq_zero fun z hz ↦ by
        have hnz : ¬ G.Adj w z := fun hadj ↦ by
          rcases hEdges w z hadj with ⟨hwU, _⟩ | ⟨_, hzU⟩
          · exact Finset.disjoint_left.mp hUW hwU hw
          · exact Finset.disjoint_left.mp hUW hzU hz
        simp [hnz]
      rw [hW0, add_zero]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [M, adj_comm]
    exact hsplit.symm.trans he
  have hquad_eq : ρ * ∑ u ∈ U, x u ^ 2 = ρ * ∑ w ∈ W, x w ^ 2 := by
    have hL : ρ * ∑ u ∈ U, x u ^ 2 = ∑ u ∈ U, ∑ w ∈ W, M u w * x u * x w := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have h1 : x u * ∑ w ∈ W, M u w * x w = x u * (ρ * x u) := by rw [hrowU u hu]
      rw [Finset.mul_sum] at h1
      calc
        ρ * x u ^ 2 = x u * (ρ * x u) := by ring
        _ = ∑ w ∈ W, x u * (M u w * x w) := h1.symm
        _ = ∑ w ∈ W, M u w * x u * x w := Finset.sum_congr rfl fun _ _ ↦ by ring
    have hR : ρ * ∑ w ∈ W, x w ^ 2 = ∑ w ∈ W, ∑ u ∈ U, M u w * x u * x w := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have h1 : x w * ∑ u ∈ U, M u w * x u = x w * (ρ * x w) := by rw [hrowW w hw]
      rw [Finset.mul_sum] at h1
      calc
        ρ * x w ^ 2 = x w * (ρ * x w) := by ring
        _ = ∑ u ∈ U, x w * (M u w * x u) := h1.symm
        _ = ∑ u ∈ U, M u w * x u * x w := Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hL, hR, Finset.sum_comm]
  have hsum_half_U : ∑ u ∈ U, x u ^ 2 = 1 / 2 := by
    have heq : ∑ u ∈ U, x u ^ 2 = ∑ w ∈ W, x w ^ 2 := mul_left_cancel₀ hρ.ne' hquad_eq
    have htot : ∑ u ∈ U, x u ^ 2 + ∑ w ∈ W, x w ^ 2 = 1 := by
      rw [← Finset.sum_union hUW, hunion]
      simpa [dotProduct, sq] using hx1
    linarith
  have hsum_half_W : ∑ w ∈ W, x w ^ 2 = 1 / 2 := by
    have heq : ∑ u ∈ U, x u ^ 2 = ∑ w ∈ W, x w ^ 2 := mul_left_cancel₀ hρ.ne' hquad_eq
    linarith
  let y : V → ℝ := fun u ↦ Real.sqrt 2 * x u
  have hy_norm : ∑ u ∈ U, y u ^ 2 = 1 := by
    have hpt : ∀ u ∈ U, y u ^ 2 = 2 * x u ^ 2 := fun u _ ↦ by
      dsimp [y]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, hsum_half_U]
    norm_num
  have hgram : ∑ u ∈ U, ∑ u' ∈ U, (∑ w ∈ W, M u w * M u' w) * (y u * y u') = ρ ^ 2 := by
    have h1 :
        ∑ u ∈ U, ∑ u' ∈ U, (∑ w ∈ W, M u w * M u' w) * (y u * y u') =
          ∑ w ∈ W, (∑ u ∈ U, M u w * y u) ^ 2 := by
      calc
        ∑ u ∈ U, ∑ u' ∈ U, (∑ w ∈ W, M u w * M u' w) * (y u * y u')
            = ∑ u ∈ U, ∑ u' ∈ U, ∑ w ∈ W, (M u w * y u) * (M u' w * y u') := by
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun u' _ ↦ ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ u ∈ U, ∑ w ∈ W, ∑ u' ∈ U, (M u w * y u) * (M u' w * y u') := by
              refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ w ∈ W, ∑ u ∈ U, ∑ u' ∈ U, (M u w * y u) * (M u' w * y u') := Finset.sum_comm
        _ = ∑ w ∈ W, (∑ u ∈ U, M u w * y u) ^ 2 := by
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              rw [sq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
    rw [h1]
    have h2 : ∀ w ∈ W, (∑ u ∈ U, M u w * y u) ^ 2 = 2 * ρ ^ 2 * x w ^ 2 := fun w hw ↦ by
      have hlin : ∑ u ∈ U, M u w * y u = Real.sqrt 2 * (ρ * x w) := by
        calc
          ∑ u ∈ U, M u w * (Real.sqrt 2 * x u) = Real.sqrt 2 * ∑ u ∈ U, M u w * x u := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = Real.sqrt 2 * (ρ * x w) := by rw [hrowW w hw]
      rw [hlin, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, hsum_half_W]
    ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (U ×ˢ U)
    (fun p ↦ ∑ w ∈ W, M p.1 w * M p.2 w) (fun p ↦ y p.1 * y p.2)
  rw [Finset.sum_product, hgram, show (ρ ^ 2) ^ 2 = ρ ^ 4 by ring] at hcs
  have hy_prod : ∑ p ∈ U ×ˢ U, (y p.1 * y p.2) ^ 2 = 1 := by
    rw [Finset.sum_product]
    have hpt : ∀ u u' : V, (y u * y u') ^ 2 = y u ^ 2 * y u' ^ 2 := fun _ _ ↦ by ring
    simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul, hy_norm, mul_one]
  rw [hy_prod, mul_one, Finset.sum_product] at hcs
  exact hcs

private lemma card_sdiff_completeBipartiteOn_of_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U W : Finset V} (hUW : Disjoint U W)
    (hEdges : ∀ a b : V, G.Adj a b → (a ∈ U ∧ b ∈ W) ∨ (a ∈ W ∧ b ∈ U))
    {u v : V} (huU : u ∈ U) (hvW : v ∈ W) :
    let H := completeBipartiteOn (G.neighborFinset v) (G.neighborFinset u)
    Disjoint (G.neighborFinset v) (G.neighborFinset u) ∧
      #(G.edgeFinset \ H.edgeFinset) =
        #((U ×ˢ W).filter fun p ↦ G.Adj p.1 p.2 ∧ ¬ (G.Adj p.1 v ∧ G.Adj u p.2)) ∧
      #(H.edgeFinset \ G.edgeFinset) =
        #((U ×ˢ W).filter fun p ↦ ¬ G.Adj p.1 p.2 ∧ G.Adj p.1 v ∧ G.Adj u p.2) := by
  intro H
  have hXsub : G.neighborFinset v ⊆ U := fun a ha ↦ by
    rw [mem_neighborFinset] at ha
    rcases hEdges v a ha with ⟨hvU, _⟩ | ⟨_, haU⟩
    · exact False.elim (Finset.disjoint_left.mp hUW hvU hvW)
    · exact haU
  have hYsub : G.neighborFinset u ⊆ W := fun b hb ↦ by
    rw [mem_neighborFinset] at hb
    rcases hEdges u b hb with ⟨_, hbW⟩ | ⟨huW, _⟩
    · exact hbW
    · exact False.elim (Finset.disjoint_left.mp hUW huU huW)
  have hXY : Disjoint (G.neighborFinset v) (G.neighborFinset u) := hUW.mono hXsub hYsub
  have hH_iff : ∀ a ∈ U, ∀ b ∈ W, s(a, b) ∈ H.edgeFinset ↔ G.Adj a v ∧ G.Adj u b := by
    intro a haU b hbW
    rw [mem_edgeFinset, mem_edgeSet, completeBipartiteOn_adj_of_disjoint hXY]
    constructor
    · rintro (⟨haX, hbY⟩ | ⟨haY, hbX⟩)
      · rw [mem_neighborFinset] at haX hbY
        exact ⟨haX.symm, hbY⟩
      · exact False.elim (Finset.disjoint_left.mp hUW haU (hYsub haY))
    · rintro ⟨hav, hub⟩
      exact Or.inl ⟨(mem_neighborFinset G v a).mpr hav.symm, (mem_neighborFinset G u b).mpr hub⟩
  have hH_edges : ∀ a b : V, H.Adj a b → (a ∈ U ∧ b ∈ W) ∨ (a ∈ W ∧ b ∈ U) := by
    intro a b hab
    rcases (completeBipartiteOn_adj_of_disjoint hXY).mp hab with ⟨haX, hbY⟩ | ⟨haY, hbX⟩
    · exact Or.inl ⟨hXsub haX, hYsub hbY⟩
    · exact Or.inr ⟨hYsub haY, hXsub hbX⟩
  refine ⟨hXY, ?_, ?_⟩
  · refine (Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_sdiff, hH_iff p.1 hp.1.1 p.2 hp.1.2, mem_edgeFinset, mem_edgeSet]
      exact hp.2
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exact False.elim (Finset.disjoint_left.mp hUW hp₁.1.1 (h1 ▸ hp₂.1.2))
    · intro e he
      induction e using Sym2.ind with | _ a b =>
      rw [Finset.mem_sdiff, mem_edgeFinset] at he
      rcases hEdges a b he.1 with ⟨haU, hbW⟩ | ⟨haW, hbU⟩
      · rw [hH_iff a haU b hbW] at he
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haU, hbW⟩, he⟩, rfl⟩
      · have he' : s(b, a) ∈ G.edgeFinset \ H.edgeFinset := by simpa [Sym2.eq_swap] using he
        rw [Finset.mem_sdiff, mem_edgeFinset, hH_iff b hbU a haW] at he'
        exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbU, haW⟩, he'⟩,
          Sym2.eq_swap⟩
  · refine (Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_sdiff, hH_iff p.1 hp.1.1 p.2 hp.1.2, mem_edgeFinset, mem_edgeSet]
      exact ⟨hp.2.2, hp.2.1⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exact False.elim (Finset.disjoint_left.mp hUW hp₁.1.1 (h1 ▸ hp₂.1.2))
    · intro e he
      induction e using Sym2.ind with | _ a b =>
      rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he
      rcases hH_edges a b he.1 with ⟨haU, hbW⟩ | ⟨haW, hbU⟩
      · have hmem := (hH_iff a haU b hbW).mp (mem_edgeFinset.mpr he.1)
        exact ⟨(a, b), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨haU, hbW⟩, he.2, hmem⟩, rfl⟩
      · have he1 : s(b, a) ∈ H.edgeFinset := by simpa [Sym2.eq_swap] using mem_edgeFinset.mpr he.1
        have hmem := (hH_iff b hbU a haW).mp he1
        exact ⟨(b, a), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hbU, haW⟩, fun h ↦ he.2 h.symm, hmem⟩, Sym2.eq_swap⟩

private lemma sum_sdiff_left_eq_two_mul_D {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U W : Finset V} (hUW : Disjoint U W)
    (hEdges : ∀ a b : V, G.Adj a b → (a ∈ U ∧ b ∈ W) ∨ (a ∈ W ∧ b ∈ U)) :
    let S := (U ×ˢ W).filter fun p ↦ G.Adj p.1 p.2
    let M : V → V → ℝ := fun u w ↦ if G.Adj u w then 1 else 0
    let D : ℝ := (1 / 4) * ∑ u ∈ U, ∑ u' ∈ U, ∑ v ∈ W, ∑ v' ∈ W,
      (M u v * M u' v' - M u v' * M u' v) ^ 2
    ∑ p ∈ S, (#(G.edgeFinset \
      (completeBipartiteOn (G.neighborFinset p.2) (G.neighborFinset p.1)).edgeFinset) : ℝ) =
      2 * D := by
  intro S M D
  let S₁ : ℝ := ∑ u ∈ U, ∑ u' ∈ U, ∑ v ∈ W, ∑ v' ∈ W,
    M u v * M u' v' * (1 - M u v' * M u' v)
  have hS₁_sum :
      ∑ p ∈ S, (#(G.edgeFinset \
        (completeBipartiteOn (G.neighborFinset p.2)
          (G.neighborFinset p.1)).edgeFinset) : ℝ) = S₁ := by
    have hterm : ∀ p ∈ S, (#(G.edgeFinset \
        (completeBipartiteOn (G.neighborFinset p.2) (G.neighborFinset p.1)).edgeFinset) : ℝ) =
        ∑ u' ∈ U, ∑ v' ∈ W, M p.1 p.2 * M u' v' * (1 - M p.1 v' * M u' p.2) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      have hcard := (card_sdiff_completeBipartiteOn_of_bipartite hUW hEdges hp.1.1 hp.1.2).2.1
      rw [hcard, Finset.card_filter, Finset.sum_product]
      push_cast
      refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun v' _ ↦ ?_
      dsimp [M]
      by_cases h2 : G.Adj u' v' <;> by_cases h3 : G.Adj u' p.2 <;> by_cases h4 : G.Adj p.1 v' <;>
        simp [hp.2, h2, h3, h4]
    rw [Finset.sum_congr rfl hterm]
    dsimp [S]
    rw [Finset.sum_filter, Finset.sum_product]
    have hzero : ∀ u ∈ U, ∀ v ∈ W,
        (if G.Adj u v then
          ∑ u' ∈ U, ∑ v' ∈ W, M u v * M u' v' * (1 - M u v' * M u' v) else 0) =
          ∑ u' ∈ U, ∑ v' ∈ W, M u v * M u' v' * (1 - M u v' * M u' v) := by
      intro u _ v _
      split_ifs with huv
      · rfl
      · simp [M, huv]
    rw [Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ hzero u hu v hv]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
  have hS₁_eq : 2 * S₁ = 4 * D := by
    have hswap :
        ∑ u ∈ U, ∑ u' ∈ U, ∑ v ∈ W, ∑ v' ∈ W, (1 - M u v * M u' v') * (M u v' * M u' v) =
          S₁ := by
      calc
        ∑ u ∈ U, ∑ u' ∈ U, ∑ v ∈ W, ∑ v' ∈ W, (1 - M u v * M u' v') * (M u v' * M u' v)
            = ∑ u ∈ U, ∑ u' ∈ U, ∑ v' ∈ W, ∑ v ∈ W,
                M u v' * M u' v * (1 - M u v * M u' v') := by
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun u' _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v' _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
        _ = S₁ := rfl
    have hid : ∀ u u' v v' : V, (M u v * M u' v' - M u v' * M u' v) ^ 2 =
        M u v * M u' v' * (1 - M u v' * M u' v) + (1 - M u v * M u' v') * (M u v' * M u' v) := by
      intro u u' v v'
      dsimp [M]
      split_ifs <;> norm_num
    have hD4 : 4 * D =
        ∑ u ∈ U, ∑ u' ∈ U, ∑ v ∈ W, ∑ v' ∈ W, (M u v * M u' v' - M u v' * M u' v) ^ 2 := by
      dsimp [D]; ring
    rw [hD4]
    simp_rw [hid, Finset.sum_add_distrib]
    linarith [hswap]
  linarith [hS₁_sum, hS₁_eq]

private lemma sum_sdiff_right_le_D {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U W : Finset V} (hUW : Disjoint U W)
    (hEdges : ∀ a b : V, G.Adj a b → (a ∈ U ∧ b ∈ W) ∨ (a ∈ W ∧ b ∈ U)) :
    let S := (U ×ˢ W).filter fun p ↦ G.Adj p.1 p.2
    let M : V → V → ℝ := fun u w ↦ if G.Adj u w then 1 else 0
    let D : ℝ := (1 / 4) * ∑ u ∈ U, ∑ u' ∈ U, ∑ v ∈ W, ∑ v' ∈ W,
      (M u v * M u' v' - M u v' * M u' v) ^ 2
    ∑ p ∈ S, (#((completeBipartiteOn (G.neighborFinset p.2) (G.neighborFinset p.1)).edgeFinset \
      G.edgeFinset) : ℝ) ≤ D := by
  intro S M D
  let S₂ : ℝ := ∑ u ∈ U, ∑ u' ∈ U, ∑ v ∈ W, ∑ v' ∈ W,
    M u v * (1 - M u' v') * M u v' * M u' v
  have hS₂_sum :
      ∑ p ∈ S, (#((completeBipartiteOn (G.neighborFinset p.2) (G.neighborFinset p.1)).edgeFinset \
        G.edgeFinset) : ℝ) = S₂ := by
    have hterm : ∀ p ∈ S, (#((completeBipartiteOn (G.neighborFinset p.2)
        (G.neighborFinset p.1)).edgeFinset \ G.edgeFinset) : ℝ) =
        ∑ u' ∈ U, ∑ v' ∈ W, M p.1 p.2 * (1 - M u' v') * M p.1 v' * M u' p.2 := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      have hcard := (card_sdiff_completeBipartiteOn_of_bipartite hUW hEdges hp.1.1 hp.1.2).2.2
      rw [hcard, Finset.card_filter, Finset.sum_product]
      push_cast
      refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun v' _ ↦ ?_
      dsimp [M]
      by_cases h2 : G.Adj u' v' <;> by_cases h3 : G.Adj u' p.2 <;> by_cases h4 : G.Adj p.1 v' <;>
        simp [hp.2, h2, h3, h4]
    rw [Finset.sum_congr rfl hterm]
    dsimp [S]
    rw [Finset.sum_filter, Finset.sum_product]
    have hzero : ∀ u ∈ U, ∀ v ∈ W,
        (if G.Adj u v then
          ∑ u' ∈ U, ∑ v' ∈ W, M u v * (1 - M u' v') * M u v' * M u' v else 0) =
          ∑ u' ∈ U, ∑ v' ∈ W, M u v * (1 - M u' v') * M u v' * M u' v := by
      intro u _ v _
      split_ifs with huv
      · rfl
      · simp [M, huv]
    rw [Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ hzero u hu v hv]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
  have hS₂_le : 4 * S₂ ≤ 4 * D := by
    let T2 : ℝ := ∑ u ∈ U, ∑ u' ∈ U, ∑ v ∈ W, ∑ v' ∈ W,
      (1 - M u v) * M u' v' * M u v' * M u' v
    let T3 : ℝ := ∑ u ∈ U, ∑ u' ∈ U, ∑ v ∈ W, ∑ v' ∈ W,
      M u v * M u' v' * (1 - M u v') * M u' v
    let T4 : ℝ := ∑ u ∈ U, ∑ u' ∈ U, ∑ v ∈ W, ∑ v' ∈ W,
      M u v * M u' v' * M u v' * (1 - M u' v)
    have hT2 : T2 = S₂ := by
      dsimp [T2, S₂]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v' _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    have hT3 : T3 = S₂ := by
      rw [← hT2]
      dsimp [T3, T2]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun u' _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v' _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    have hT4 : T4 = S₂ := by
      rw [← hT2]
      dsimp [T4, T2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun v' _ ↦ by ring
    have hpt_le : ∀ u u' v v' : V,
        M u v * (1 - M u' v') * M u v' * M u' v +
          (1 - M u v) * M u' v' * M u v' * M u' v +
          M u v * M u' v' * (1 - M u v') * M u' v +
          M u v * M u' v' * M u v' * (1 - M u' v) ≤
        (M u v * M u' v' - M u v' * M u' v) ^ 2 := by
      intro u u' v v'
      dsimp [M]
      split_ifs <;> norm_num
    have hD4 : 4 * D =
        ∑ u ∈ U, ∑ u' ∈ U, ∑ v ∈ W, ∑ v' ∈ W, (M u v * M u' v' - M u v' * M u' v) ^ 2 := by
      dsimp [D]; ring
    have hsum_le : S₂ + T2 + T3 + T4 ≤ 4 * D := by
      rw [hD4]
      dsimp [S₂, T2, T3, T4]
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun u' _ ↦
        Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun v' _ ↦ hpt_le u u' v v'
    linarith [hT2, hT3, hT4]
  linarith [hS₂_sum, hS₂_le]

private lemma sum_edgeEditDist_le_three_mul_D {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U W : Finset V} (hUW : Disjoint U W)
    (hEdges : ∀ a b : V, G.Adj a b → (a ∈ U ∧ b ∈ W) ∨ (a ∈ W ∧ b ∈ U)) :
    let S := (U ×ˢ W).filter fun p ↦ G.Adj p.1 p.2
    let M : V → V → ℝ := fun u w ↦ if G.Adj u w then 1 else 0
    let D : ℝ := (1 / 4) * ∑ u ∈ U, ∑ u' ∈ U, ∑ v ∈ W, ∑ v' ∈ W,
      (M u v * M u' v' - M u v' * M u' v) ^ 2
    ∑ p ∈ S,
      (edgeEditDist G (completeBipartiteOn (G.neighborFinset p.2) (G.neighborFinset p.1)) : ℝ) ≤
      3 * D := by
  intro S M D
  have h1 := sum_sdiff_left_eq_two_mul_D hUW hEdges
  have h2 := sum_sdiff_right_le_D hUW hEdges
  have hsplit :
      ∑ p ∈ S, (edgeEditDist G
        (completeBipartiteOn (G.neighborFinset p.2) (G.neighborFinset p.1)) : ℝ) =
        ∑ p ∈ S, (#(G.edgeFinset \
          (completeBipartiteOn (G.neighborFinset p.2) (G.neighborFinset p.1)).edgeFinset) : ℝ) +
        ∑ p ∈ S, (#((completeBipartiteOn (G.neighborFinset p.2)
          (G.neighborFinset p.1)).edgeFinset \ G.edgeFinset) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact_mod_cast edgeEditDist_eq_card_sdiff_add_card_sdiff G
      (completeBipartiteOn (G.neighborFinset p.2) (G.neighborFinset p.1))
  change ∑ p ∈ S, _ = 2 * D at h1
  change ∑ p ∈ S, _ ≤ D at h2
  linarith [hsplit, h1, h2]

/-- **Bipartite completion lemma (edge form)**: for any bipartite finite simple graph `G` with
`1 ≤ #G.edgeFinset`, there exists an edge `uv ∈ E(G)` such that `N_G(v)` and `N_G(u)` are disjoint
and the edge edit distance from `G` to `completeBipartiteOn (G.neighborFinset v)
(G.neighborFinset u)` is at most `3 * (#G.edgeFinset - G.adjSpectralRadius ^ 2)`. -/
theorem bipartite_completion_of_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) (hm : 1 ≤ #G.edgeFinset) :
    ∃ u v : V, G.Adj u v ∧ Disjoint (G.neighborFinset v) (G.neighborFinset u) ∧
      (edgeEditDist G
        (completeBipartiteOn (G.neighborFinset v) (G.neighborFinset u)) : ℝ) ≤
        3 * ((#G.edgeFinset : ℝ) - G.adjSpectralRadius ^ 2) := by
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hm
  have hneV : Nonempty V := by induction e₀ using Sym2.ind with | _ a _ => exact ⟨a⟩
  obtain ⟨U, W, hUW, hunion, hEdges⟩ := exists_bipartition_finset_of_isBipartite hG
  let S := (U ×ˢ W).filter fun p ↦ G.Adj p.1 p.2
  have hS_card : #S = #G.edgeFinset := card_bipartite_edges_eq_card_edgeFinset hUW hEdges
  have hS_ne : S.Nonempty := Finset.card_pos.mp (hS_card ▸ hm)
  have hρ_ge1 : 1 ≤ G.adjSpectralRadius := one_le_adjSpectralRadius_of_card_edgeFinset_pos hm
  have hρ_pos : 0 < G.adjSpectralRadius := lt_of_lt_of_le zero_lt_one hρ_ge1
  let M : V → V → ℝ := fun u w ↦ if G.Adj u w then 1 else 0
  let B : V → V → ℝ := fun u u' ↦ ∑ w ∈ W, M u w * M u' w
  let D : ℝ := (1 / 4) * ∑ u ∈ U, ∑ u' ∈ U, ∑ v ∈ W, ∑ v' ∈ W,
    (M u v * M u' v' - M u v' * M u' v) ^ 2
  have hm_sum : ∑ u ∈ U, ∑ w ∈ W, M u w = (#G.edgeFinset : ℝ) := by
    have hboole : ∑ u ∈ U, ∑ w ∈ W, M u w = (#S : ℝ) := by
      dsimp [S, M]
      rw [Finset.card_filter, Finset.sum_product]
      push_cast
      rfl
    rw [hboole, hS_card]
  have hD_eq : D = ((#G.edgeFinset : ℝ) ^ 2 - ∑ u ∈ U, ∑ u' ∈ U, B u u' ^ 2) / 2 := by
    have hq := quarter_minor_sum_eq U W M (fun u w ↦ by dsimp [M]; split_ifs <;> simp)
    simpa [D, B, hm_sum] using hq
  have hB_ge : G.adjSpectralRadius ^ 4 ≤ ∑ u ∈ U, ∑ u' ∈ U, B u u' ^ 2 :=
    sum_sq_biadj_gram_ge_adjSpectralRadius_pow_four hUW hunion hEdges hρ_pos
  have hD_nonneg : 0 ≤ D := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hρ4_le : G.adjSpectralRadius ^ 4 ≤ (#G.edgeFinset : ℝ) ^ 2 := by linarith
  have hm_pos : (0 : ℝ) < (#G.edgeFinset : ℝ) := Nat.cast_pos.mpr hm
  have hρ2_le : G.adjSpectralRadius ^ 2 ≤ (#G.edgeFinset : ℝ) := by
    have hfac : ((#G.edgeFinset : ℝ) - G.adjSpectralRadius ^ 2) *
        ((#G.edgeFinset : ℝ) + G.adjSpectralRadius ^ 2) ≥ 0 := by nlinarith
    have hsum_pos : 0 < (#G.edgeFinset : ℝ) + G.adjSpectralRadius ^ 2 := by positivity
    nlinarith
  have hD_le : D ≤ (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) - G.adjSpectralRadius ^ 2) := by
    have hD_le1 : D ≤ ((#G.edgeFinset : ℝ) ^ 2 - G.adjSpectralRadius ^ 4) / 2 := by linarith
    have hfac : ((#G.edgeFinset : ℝ) ^ 2 - G.adjSpectralRadius ^ 4) / 2 =
        (((#G.edgeFinset : ℝ) + G.adjSpectralRadius ^ 2) / 2) *
          ((#G.edgeFinset : ℝ) - G.adjSpectralRadius ^ 2) := by ring
    have hhalf : ((#G.edgeFinset : ℝ) + G.adjSpectralRadius ^ 2) / 2 ≤ (#G.edgeFinset : ℝ) := by
      linarith
    have hmul : (((#G.edgeFinset : ℝ) + G.adjSpectralRadius ^ 2) / 2) *
        ((#G.edgeFinset : ℝ) - G.adjSpectralRadius ^ 2) ≤
        (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) - G.adjSpectralRadius ^ 2) :=
      mul_le_mul_of_nonneg_right hhalf (sub_nonneg.mpr hρ2_le)
    linarith
  have hsum_dist :
      ∑ p ∈ S, (edgeEditDist G
        (completeBipartiteOn (G.neighborFinset p.2) (G.neighborFinset p.1)) : ℝ) ≤
        3 * (#G.edgeFinset : ℝ) * ((#G.edgeFinset : ℝ) - G.adjSpectralRadius ^ 2) := by
    have hs := sum_edgeEditDist_le_three_mul_D hUW hEdges
    change ∑ p ∈ S, (edgeEditDist G
      (completeBipartiteOn (G.neighborFinset p.2) (G.neighborFinset p.1)) : ℝ) ≤ 3 * D at hs
    linarith
  have hex : ∃ p ∈ S, (edgeEditDist G
      (completeBipartiteOn (G.neighborFinset p.2) (G.neighborFinset p.1)) : ℝ) ≤
      3 * ((#G.edgeFinset : ℝ) - G.adjSpectralRadius ^ 2) := by
    by_contra! hgt
    have hlt := Finset.sum_lt_sum_of_nonempty hS_ne hgt
    rw [Finset.sum_const, nsmul_eq_mul, hS_card] at hlt
    linarith
  obtain ⟨⟨u, v⟩, huv_mem, hdist⟩ := hex
  rw [Finset.mem_filter, Finset.mem_product] at huv_mem
  have hdisj := (card_sdiff_completeBipartiteOn_of_bipartite hUW hEdges huv_mem.1.1 huv_mem.1.2).1
  exact ⟨u, v, huv_mem.2, hdisj, hdist⟩

/-- **Bipartite completion lemma**: every bipartite finite simple graph `G` admits disjoint vertex
subsets `X, Y : Finset V` such that
`edgeEditDist G (completeBipartiteOn X Y) ≤ 3 * (#G.edgeFinset - G.adjSpectralRadius ^ 2)`. -/
theorem bipartite_completion {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsBipartite) :
    ∃ X Y : Finset V, Disjoint X Y ∧
      (edgeEditDist G (completeBipartiteOn X Y) : ℝ) ≤
        3 * ((#G.edgeFinset : ℝ) - G.adjSpectralRadius ^ 2) := by
  rcases Nat.eq_zero_or_pos #G.edgeFinset with hm0 | hm_pos
  · have hGbot : G = ⊥ := edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp hm0)
    have hKbot : completeBipartiteOn (∅ : Finset V) ∅ = ⊥ := by
      ext u v; simp
    refine ⟨∅, ∅, Finset.disjoint_empty_left _, ?_⟩
    have hdist0 : edgeEditDist G (completeBipartiteOn (∅ : Finset V) ∅) = 0 := by
      have hG_eq : G.edgeFinset = ∅ := Finset.card_eq_zero.mp hm0
      have hK_eq : (completeBipartiteOn (∅ : Finset V) ∅).edgeFinset = ∅ := by
        rw [edgeFinset_eq_empty]; exact hKbot
      rw [edgeEditDist_def, hG_eq, hK_eq, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty]
    have hρ0 : G.adjSpectralRadius = 0 := by
      subst hGbot; exact adjSpectralRadius_bot
    rw [hdist0, hm0, hρ0]
    norm_num
  · obtain ⟨u, v, _, hdisj, hdist⟩ := bipartite_completion_of_edge hG hm_pos
    exact ⟨G.neighborFinset v, G.neighborFinset u, hdisj, hdist⟩

end BipartiteCompletion

/-! ### 3. Rayleigh–Frobenius Spectral Perturbation Bound -/

section PerturbationBound

/-- **Rayleigh–Frobenius spectral perturbation bound**: if `F ≤ G` are finite simple graphs on `V`,
then `G.adjSpectralRadius - F.adjSpectralRadius ≤ √(2 * #(G.edgeFinset \ F.edgeFinset))`. -/
theorem adjSpectralRadius_sub_le_sqrt_two_mul_card_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {F G : SimpleGraph V} [DecidableRel F.Adj] [DecidableRel G.Adj] (hFG : F ≤ G) :
    G.adjSpectralRadius - F.adjSpectralRadius ≤
      Real.sqrt (2 * (#(G.edgeFinset \ F.edgeFinset) : ℝ)) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [adjSpectralRadius_isEmpty, adjSpectralRadius_isEmpty, sub_self]
    exact Real.sqrt_nonneg _
  · obtain ⟨x, _, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
    have hG_ray : G.adjSpectralRadius = x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
      rw [heig, dotProduct_smul, smul_eq_mul, hx1, mul_one]
    have hF_ray : x ⬝ᵥ (F.adjMatrix ℝ *ᵥ x) ≤ F.adjSpectralRadius := by
      simpa [hx1] using F.adjSpectralRadius_dotProduct_mulVec_le x
    let D : V → V → ℝ := fun u v ↦ G.adjMatrix ℝ u v - F.adjMatrix ℝ u v
    have hsub_le : G.adjSpectralRadius - F.adjSpectralRadius ≤
        ∑ p : V × V, D p.1 p.2 * (x p.1 * x p.2) := by
      have hdiff : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) - x ⬝ᵥ (F.adjMatrix ℝ *ᵥ x) =
          ∑ p : V × V, D p.1 p.2 * (x p.1 * x p.2) := by
        rw [Fintype.sum_prod_type]
        simp only [dotProduct, Matrix.mulVec, D, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        ring
      linarith
    have hD_iff : ∀ u v : V, D u v = if (G \ F).Adj u v then 1 else 0 := fun u v ↦ by
      dsimp [D]
      simp only [sdiff_adj]
      by_cases hGuv : G.Adj u v <;> by_cases hFuv : F.Adj u v
      · simp [hGuv, hFuv]
      · simp [hGuv, hFuv]
      · exact absurd (hFG hFuv) hGuv
      · simp [hGuv, hFuv]
    have hD_sq : ∑ p : V × V, D p.1 p.2 ^ 2 = 2 * (#(G.edgeFinset \ F.edgeFinset) : ℝ) := by
      have hpt : ∀ p : V × V, D p.1 p.2 ^ 2 = ((G \ F).adjMatrix ℝ) p.1 p.2 := fun p ↦ by
        rw [hD_iff p.1 p.2, adjMatrix_apply]
        split_ifs <;> norm_num
      rw [Finset.sum_congr rfl fun p _ ↦ hpt p, Fintype.sum_prod_type]
      have hsum_deg : ∑ u : V, ∑ v : V, ((G \ F).adjMatrix ℝ) u v =
          ((∑ u : V, (G \ F).degree u : ℕ) : ℝ) := by
        push_cast
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp [adjMatrix_apply]
      rw [hsum_deg, (G \ F).sum_degrees_eq_twice_card_edges]
      have hcard_eq : ∀ {inst : Fintype (G \ F).edgeSet},
          @Finset.card (Sym2 V) (@edgeFinset V (G \ F) inst) = #(G.edgeFinset \ F.edgeFinset) := by
        intro inst
        have h := edgeFinset_sdiff (G₁ := G) (G₂ := F)
        rw [← h]
        congr 2
        exact Subsingleton.elim _ _
      rw [Nat.cast_mul, Nat.cast_two, hcard_eq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V))
      (fun p ↦ D p.1 p.2) (fun p ↦ x p.1 * x p.2)
    have hx_prod : ∑ p : V × V, (x p.1 * x p.2) ^ 2 = 1 := by
      rw [Fintype.sum_prod_type]
      have hpt : ∀ u v : V, (x u * x v) ^ 2 = x u ^ 2 * x v ^ 2 := fun _ _ ↦ by ring
      simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul]
      have hx2 : ∑ u : V, x u ^ 2 = 1 := by simpa [dotProduct, sq] using hx1
      rw [hx2, mul_one]
    rw [hD_sq, hx_prod, mul_one] at hcs
    exact hsub_le.trans (Real.le_sqrt_of_sq_le hcs)

end PerturbationBound

end SimpleGraph.SpectralBook
