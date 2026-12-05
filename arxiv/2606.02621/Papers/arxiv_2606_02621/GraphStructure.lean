module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel-Alejandro Reyes Jiménez, "A
   Fibonacci theorem for Collatz trajectories via modular graph structure", arXiv:2606.02621,
   https://arxiv.org/abs/2606.02621. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02621.ModularGraph
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Strongly Connected Components, Simple Cycles, Avoiding Subgraphs, and Spectra

This module formalizes Section 3 and the graph-structural and spectral results of Section 4 of
arXiv:2606.02621 under standard Lean axioms (`0 sorry`, zero custom axioms):

1. **Strongly connected components of $G$**: strong connectivity of $G' = G[\{1, 2, 4, 5\}]$,
   decomposition of $G$ into $V_1 = \{0\}$, $V_2 = \{3\}$, and $V_3 = \{1, 2, 4, 5\}$, non-closure
   of $V_1$ and $V_2$ via $0 \to 3$ and $3 \to 2, 3 \to 5$, and uniqueness of $V_3$ as the sink
   component.
2. **Simple cycles of $G$**: complete classification of directed simple cycles of $G$ up to
   cyclic rotation (`[0]`, `[5]`, `[2, 1]`, `[2, 4]`, `[2, 1, 5]`, `[2, 4, 5]`), showing no
   simple cycle has length $\ge 4$.
3. **Avoiding subgraphs and isomorphisms**: induced subdigraphs
   $\mathcal{H}_v = G' \setminus \{v\}$, concrete `Fin`-indexed models `effectiveGraphFin4`,
   `graphH4`, `graphH1`, `graphH5`, `graphH2`, digraph isomorphisms onto the induced subgraphs,
   and $\mathcal{H}_4 \cong \mathcal{H}_1$.
4. **Adjacency matrices, characteristic polynomials, and spectral radii**: characteristic
   polynomials and real spectral radii $\rho(G') = 2$,
   $\rho(\mathcal{H}_4) = \rho(\mathcal{H}_1) = \varphi = (1 + \sqrt{5})/2$,
   $\rho(\mathcal{H}_5) = \sqrt{2}$, $\rho(\mathcal{H}_2) = 1$, the hierarchy
   $1 < \sqrt{2} < \varphi < 2$, $\varphi / 2 < 1$, and simple cycle classification of
   $\mathcal{H}_5$.

## Main declarations

- **SCCs**: `effOne`, `effTwo`, `effFour`, `effFive`,
  `effectiveVertexSet_eq_cases`, `isStronglyConnected_effectiveGraph`, `sccZero`, `sccThree`,
  `sccEffective`, `carrier_sccZero`, `carrier_sccThree`, `carrier_sccEffective`,
  `sccZero_ne_sccThree`, `sccZero_ne_sccEffective`, `sccThree_ne_sccEffective`,
  `scc_eq_cases`, `instFintypeModularGraphSCC`, `card_modularGraph_scc`,
  `modularGraph_adj_zero_three`, `not_isSink_sccZero`, `modularGraph_adj_three_two`,
  `modularGraph_adj_three_five`, `not_isSink_sccThree`, `isSink_sccEffective`, `isSink_scc_iff`
- **Simple cycles**: `isDirectedCycle_zero`,
  `isDirectedCycle_five`, `isDirectedCycle_two_one`, `isDirectedCycle_two_four`,
  `isDirectedCycle_two_one_five`, `isDirectedCycle_two_four_five`,
  `modularGraph_isDirectedCycle_length_le_three`, `modularGraph_isDirectedCycle_iff_isRotated`
- **Avoiding subgraphs**:
  `avoidingGraph`, `avoidingGraph_def`, `avoidingGraph_adj`, `effectiveGraphFin4`, `graphH4`,
  `graphH1`, `graphH5`, `graphH2`, `isoEffectiveGraph`, `mkAvoidingIso3`, `isoAvoidingFour`,
  `isoAvoidingOne`, `isoAvoidingFive`, `isoAvoidingTwo`, `isoH4H1`, `isoAvoidingFourOne`
- **Spectra (`\label{prop:spectral}`,
  `\label{thm:indispensabilidad}`(i))**: `adjMatrixG'`, `adjMatrixH4`, `adjMatrixH1`,
  `adjMatrixH5`, `adjMatrixH2`, `charpoly_adjMatrixG'`, `charpoly_adjMatrixH4`,
  `charpoly_adjMatrixH1`, `charpoly_adjMatrixH5`, `charpoly_adjMatrixH2`,
  `realSpectralRadius_adjMatrixG'`, `realSpectralRadius_adjMatrixH4`,
  `realSpectralRadius_adjMatrixH1`, `realSpectralRadius_adjMatrixH5`,
  `realSpectralRadius_adjMatrixH2`, `spectralRadius_hierarchy`, `goldenRatio_div_two_lt_one`,
  `realSpectralRadius_avoidingGraph_lt_two`, `isDirectedCycle_graphH5_two_one`,
  `isDirectedCycle_graphH5_two_four`, `graphH5_isDirectedCycle_iff_isRotated`

## Source correspondence

- `sec3_new.tex`:
  `\label{prop:scc}`, `\label{prop:spectral}`.
- `sec4_block_structure.tex`:
  `\label{def:avoiding-subgraphs}`,
  `\label{thm:indispensabilidad}` (part (i)).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2606_02621

/-! ### 1. Strongly Connected Components of the Modular Collatz Graph -/

/-- Vertex `1` in `effectiveVertexSet`. -/
def effOne : effectiveVertexSet := ⟨1, by decide⟩
/-- Vertex `2` in `effectiveVertexSet`. -/
def effTwo : effectiveVertexSet := ⟨2, by decide⟩
/-- Vertex `4` in `effectiveVertexSet`. -/
def effFour : effectiveVertexSet := ⟨4, by decide⟩
/-- Vertex `5` in `effectiveVertexSet`. -/
def effFive : effectiveVertexSet := ⟨5, by decide⟩

/-- Exhaustive case split on `effectiveVertexSet`. -/
theorem effectiveVertexSet_eq_cases (v : effectiveVertexSet) :
    v = effOne ∨ v = effTwo ∨ v = effFour ∨ v = effFive := by
  rcases v with ⟨x, hx⟩; revert x hx; decide

private lemma effectiveVertexSet_closed {u : ZMod 6} (hu : u ∈ effectiveVertexSet) {v : ZMod 6}
    (huv : modularGraph.Adj u v) : v ∈ effectiveVertexSet := by revert u v; decide

/-- The effective subgraph `effectiveGraph` on `{1, 2, 4, 5}` is strongly connected. -/
theorem isStronglyConnected_effectiveGraph : Digraph.IsStronglyConnected effectiveGraph := by
  have h_to_two : ∀ u : effectiveVertexSet, Relation.ReflTransGen effectiveGraph.Adj u effTwo := by
    intro u; rcases effectiveVertexSet_eq_cases u with rfl | rfl | rfl | rfl
    exacts [Relation.ReflTransGen.single (by decide), .refl,
      Relation.ReflTransGen.single (by decide), Relation.ReflTransGen.single (by decide)]
  have h_from_two :
      ∀ v : effectiveVertexSet, Relation.ReflTransGen effectiveGraph.Adj effTwo v := by
    intro v; rcases effectiveVertexSet_eq_cases v with rfl | rfl | rfl | rfl
    exacts [Relation.ReflTransGen.single (by decide), .refl,
      Relation.ReflTransGen.single (by decide),
      (Relation.ReflTransGen.single (by decide : effectiveGraph.Adj effTwo effFour)).tail
        (by decide)]
  exact fun u v ↦ (h_to_two u).trans (h_from_two v)

private lemma effectiveVertexSet_mutual_reach {u : ZMod 6} (hu : u ∈ effectiveVertexSet)
    {v : ZMod 6} (hv : v ∈ effectiveVertexSet) :
    Relation.ReflTransGen modularGraph.Adj u v := by
  have hgen : ∀ b : effectiveVertexSet, Relation.ReflTransGen effectiveGraph.Adj ⟨u, hu⟩ b →
      Relation.ReflTransGen modularGraph.Adj u b.1 := by
    intro b hb; induction hb with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail ((effectiveGraph_adj _ _).mp hadj)
  exact hgen ⟨v, hv⟩ (isStronglyConnected_effectiveGraph ⟨u, hu⟩ ⟨v, hv⟩)

/-- The singleton strongly connected component `{0}` of `modularGraph`. -/
def sccZero : modularGraph.SCC := modularGraph.toSCC 0
/-- The singleton strongly connected component `{3}` of `modularGraph`. -/
def sccThree : modularGraph.SCC := modularGraph.toSCC 3
/-- The absorbing strongly connected component `{1, 2, 4, 5}` of `modularGraph`. -/
def sccEffective : modularGraph.SCC := modularGraph.toSCC 1

private theorem sccEffective_carrier_and_isSink :
    sccEffective.carrier = effectiveVertexSet ∧ sccEffective.IsSink :=
  Digraph.isSink_of_closed_adj (fun _ hu _ hv ↦ effectiveVertexSet_mutual_reach hu hv)
    (fun _ hu _ huv ↦ effectiveVertexSet_closed hu huv)
    (by decide : (1 : ZMod 6) ∈ effectiveVertexSet)

/-- The carrier of `sccEffective` is `effectiveVertexSet = {1, 2, 4, 5}`. -/
theorem carrier_sccEffective : sccEffective.carrier = effectiveVertexSet :=
  sccEffective_carrier_and_isSink.1
/-- `sccEffective` is a sink (closed / absorbing) strongly connected component of `modularGraph`. -/
theorem isSink_sccEffective : sccEffective.IsSink := sccEffective_carrier_and_isSink.2

private lemma modularGraph_ne_zero_closed {u : ZMod 6} (hu : u ≠ 0) {v : ZMod 6}
    (huv : modularGraph.Adj u v) : v ≠ 0 := by
  revert u v; decide

private lemma modularGraph_not_reflTransGen_zero {u : ZMod 6} (hu : u ≠ 0) :
    ¬ Relation.ReflTransGen modularGraph.Adj u 0 := by
  have hclosed : ∀ w, Relation.ReflTransGen modularGraph.Adj u w → w ≠ 0 := by
    intro w h; induction h with
    | refl => exact hu
    | tail _ hadj ih => exact modularGraph_ne_zero_closed ih hadj
  exact fun h0 ↦ hclosed 0 h0 rfl

/-- The carrier of `sccZero` is `{0}`. -/
theorem carrier_sccZero : sccZero.carrier = {0} := by
  ext v
  simp only [Digraph.SCC.mem_carrier, sccZero, Digraph.toSCC_eq_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hv0, _⟩ ↦ ?_, fun hv ↦ hv ▸ ⟨.refl, .refl⟩⟩
  by_contra hne; exact modularGraph_not_reflTransGen_zero hne hv0

private lemma mem_effectiveVertexSet_of_ne_zero_ne_three {v : ZMod 6} (hv0 : v ≠ 0) (hv3 : v ≠ 3) :
    v ∈ effectiveVertexSet := by
  revert v; decide

/-- The carrier of `sccThree` is `{3}`. -/
theorem carrier_sccThree : sccThree.carrier = {3} := by
  ext v
  simp only [Digraph.SCC.mem_carrier, sccThree, Digraph.toSCC_eq_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hv3, h3v⟩ ↦ ?_, fun hv ↦ hv ▸ ⟨.refl, .refl⟩⟩
  by_cases hv0 : v = 0
  · exact (modularGraph_not_reflTransGen_zero (by decide : (3 : ZMod 6) ≠ 0) (hv0 ▸ h3v)).elim
  · by_cases hv3' : v = 3
    · exact hv3'
    · have hveff := mem_effectiveVertexSet_of_ne_zero_ne_three hv0 hv3'
      have hmem : (3 : ZMod 6) ∈ sccEffective.carrier :=
        isSink_sccEffective.mem_carrier_of_reflTransGen
          (by rw [carrier_sccEffective]; exact hveff) hv3
      rw [carrier_sccEffective] at hmem; exact absurd hmem (by decide)

private lemma scc_ne_of_notMem_carrier {C₁ C₂ : modularGraph.SCC} {x : ZMod 6}
    (hx₁ : x ∈ C₁.carrier) (hx₂ : x ∉ C₂.carrier) : C₁ ≠ C₂ :=
  fun h ↦ hx₂ (h ▸ hx₁)

/-- `sccZero` and `sccThree` are distinct strongly connected components. -/
theorem sccZero_ne_sccThree : sccZero ≠ sccThree :=
  scc_ne_of_notMem_carrier (by rw [carrier_sccZero]; rfl) (by rw [carrier_sccThree]; decide)

/-- `sccZero` and `sccEffective` are distinct strongly connected components. -/
theorem sccZero_ne_sccEffective : sccZero ≠ sccEffective :=
  scc_ne_of_notMem_carrier (by rw [carrier_sccZero]; rfl) (by rw [carrier_sccEffective]; decide)

/-- `sccThree` and `sccEffective` are distinct strongly connected components. -/
theorem sccThree_ne_sccEffective : sccThree ≠ sccEffective :=
  scc_ne_of_notMem_carrier (by rw [carrier_sccThree]; rfl) (by rw [carrier_sccEffective]; decide)

/-- Every strongly connected component of `modularGraph` is one of `sccZero`, `sccThree`, or
`sccEffective`. -/
theorem scc_eq_cases (C : modularGraph.SCC) :
    C = sccZero ∨ C = sccThree ∨ C = sccEffective := by
  obtain ⟨v, rfl⟩ := modularGraph.toSCC_surjective C
  by_cases hv0 : v = 0
  · exact Or.inl (hv0 ▸ rfl)
  · by_cases hv3 : v = 3
    · exact Or.inr (Or.inl (hv3 ▸ rfl))
    · have hveff : v ∈ effectiveVertexSet := by revert v hv0 hv3; decide
      exact Or.inr (Or.inr (sccEffective.mem_carrier.mp
        (by rw [carrier_sccEffective]; exact hveff)))

/-- `Fintype` instance on `modularGraph.SCC` induced by surjectivity of `modularGraph.toSCC`. -/
noncomputable instance instFintypeModularGraphSCC : Fintype modularGraph.SCC := by
  classical exact Fintype.ofSurjective modularGraph.toSCC modularGraph.toSCC_surjective

/-- `modularGraph` has exactly `3` strongly connected components. -/
theorem card_modularGraph_scc : Fintype.card modularGraph.SCC = 3 := by
  classical
  have huniv : (Finset.univ : Finset modularGraph.SCC) = {sccZero, sccThree, sccEffective} := by
    ext C; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact scc_eq_cases C
  rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [sccThree_ne_sccEffective]
  · simp [sccZero_ne_sccThree, sccZero_ne_sccEffective]

private lemma not_isSink_of_adj_notMem {C : modularGraph.SCC} {u v : ZMod 6}
    (hu : u ∈ C.carrier) (huv : modularGraph.Adj u v) (hv : v ∉ C.carrier) : ¬ C.IsSink := by
  rw [Digraph.SCC.isSink_iff_forall_adj]; exact fun h ↦ hv (h u hu v huv)

/-- The directed arc `0 → 3` leaves `sccZero`. -/
theorem modularGraph_adj_zero_three : modularGraph.Adj 0 3 := by decide
/-- `sccZero` is not a sink component because the arc `0 → 3` leaves `{0}`. -/
theorem not_isSink_sccZero : ¬ sccZero.IsSink :=
  not_isSink_of_adj_notMem (by rw [carrier_sccZero]; rfl) modularGraph_adj_zero_three
    (by rw [carrier_sccZero]; decide)
/-- The directed arc `3 → 2` leaves `sccThree` into `sccEffective`. -/
theorem modularGraph_adj_three_two : modularGraph.Adj 3 2 := by decide
/-- The directed arc `3 → 5` leaves `sccThree` into `sccEffective`. -/
theorem modularGraph_adj_three_five : modularGraph.Adj 3 5 := by decide
/-- `sccThree` is not a sink component because the arc `3 → 2` leaves `{3}`. -/
theorem not_isSink_sccThree : ¬ sccThree.IsSink :=
  not_isSink_of_adj_notMem (by rw [carrier_sccThree]; rfl) modularGraph_adj_three_two
    (by rw [carrier_sccThree]; decide)

/-- `sccEffective` is the unique sink strongly connected component of `modularGraph`. -/
theorem isSink_scc_iff (C : modularGraph.SCC) : C.IsSink ↔ C = sccEffective := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isSink_sccEffective⟩
  rcases scc_eq_cases C with rfl | rfl | rfl
  exacts [absurd h not_isSink_sccZero, absurd h not_isSink_sccThree, rfl]

/-! ### 2. Simple Cycles of the Modular Collatz Graph -/

/-- The self-loop `0 → 0` is a directed simple cycle of `modularGraph`. -/
theorem isDirectedCycle_zero : modularGraph.IsDirectedCycle [0] :=
  ⟨by decide, by decide, by decide, by decide⟩
/-- The self-loop `5 → 5` is a directed simple cycle of `modularGraph`. -/
theorem isDirectedCycle_five : modularGraph.IsDirectedCycle [5] :=
  ⟨by decide, by decide, by decide, by decide⟩
/-- The $2$-cycle `2 → 1 → 2` is a directed simple cycle of `modularGraph`. -/
theorem isDirectedCycle_two_one : modularGraph.IsDirectedCycle [2, 1] :=
  ⟨by decide, by decide, by decide, by decide⟩
/-- The $2$-cycle `2 → 4 → 2` is a directed simple cycle of `modularGraph`. -/
theorem isDirectedCycle_two_four : modularGraph.IsDirectedCycle [2, 4] :=
  ⟨by decide, by decide, by decide, by decide⟩
/-- The $3$-cycle `2 → 1 → 5 → 2` is a directed simple cycle of `modularGraph`. -/
theorem isDirectedCycle_two_one_five : modularGraph.IsDirectedCycle [2, 1, 5] :=
  ⟨by decide, by decide, by decide, by decide⟩
/-- The $3$-cycle `2 → 4 → 5 → 2` is a directed simple cycle of `modularGraph`. -/
theorem isDirectedCycle_two_four_five : modularGraph.IsDirectedCycle [2, 4, 5] :=
  ⟨by decide, by decide, by decide, by decide⟩

private lemma modularGraph_pred_two_of_one_or_four {u v : ZMod 6}
    (hv : v = 1 ∨ v = 4) (huv : modularGraph.Adj u v) : u = 2 := by revert u v; decide

private lemma modularGraph_pred_zero_of_zero_or_three {u v : ZMod 6}
    (hv : v = 0 ∨ v = 3) (huv : modularGraph.Adj u v) : u = 0 := by revert u v; decide

private lemma exists_pred_in_cycle {V : Type*} {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) {x : V} (hx : x ∈ C) : ∃ u ∈ C, D.Adj u x := by
  obtain ⟨hne, _, hchain, hclose⟩ := hC; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · exact ⟨C.getLast hne, List.getLast_mem hne, by simpa [List.head_eq_getElem_zero] using hclose⟩
  · have hstep := List.isChain_iff_getElem.mp hchain (i - 1) (by omega)
    simp only [Nat.sub_add_cancel hipos] at hstep
    exact ⟨C[i - 1]'(by omega), List.getElem_mem (by omega), hstep⟩

private lemma eq_of_unique_pred_in_cycle {V : Type*} {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) {u x y : V} (hx : x ∈ C) (hy : y ∈ C)
    (hpredx : ∀ w ∈ C, D.Adj w x → w = u) (hpredy : ∀ w ∈ C, D.Adj w y → w = u) : x = y := by
  obtain ⟨hne, hnd, hchain, hclose⟩ := hC
  have hlen : 0 < C.length := List.length_pos_iff.mpr hne
  have hprev : ∀ {k : ℕ} (hk : k < C.length),
      ∃ p : ℕ, ∃ hp : p < C.length, D.Adj (C[p]'hp) (C[k]'hk) ∧ (p + 1) % C.length = k := by
    intro k hk; rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact ⟨C.length - 1, by omega,
        by simpa [List.getLast_eq_getElem, List.head_eq_getElem_zero] using hclose,
        by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]⟩
    · have hstep := List.isChain_iff_getElem.mp hchain (k - 1) (by omega)
      simp only [Nat.sub_add_cancel hkpos] at hstep
      exact ⟨k - 1, by omega, hstep, by rw [Nat.sub_add_cancel hkpos, Nat.mod_eq_of_lt hk]⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  obtain ⟨p, hp, hpx, hp_succ⟩ := hprev hi; obtain ⟨q, hq, hqy, hq_succ⟩ := hprev hj
  have hpq : p = q := by
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have heq : (fun idx : Fin C.length ↦ C[idx.1]'idx.2) ⟨p, hp⟩ =
        (fun idx : Fin C.length ↦ C[idx.1]'idx.2) ⟨q, hq⟩ :=
      (hpredx _ (List.getElem_mem hp) hpx).trans (hpredy _ (List.getElem_mem hq) hqy).symm
    exact congrArg Fin.val (hinj heq)
  congr 1; rw [← hp_succ, ← hq_succ, hpq]

private lemma isChain_reflTransGen_getLast {V : Type*} {R : V → V → Prop} :
    ∀ {L : List V} (hne : L ≠ []) (_ : L.IsChain R) {x : V} (_ : x ∈ L),
      Relation.ReflTransGen R x (L.getLast hne)
  | [], hne, _, _, _ => absurd rfl hne
  | [_], _, _, _, hx => by rw [List.mem_singleton] at hx; subst hx; exact .refl
  | _ :: b :: rest, _, hchain, x, hx => by
    rw [List.isChain_cons_cons] at hchain; rw [List.getLast_cons_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact (Relation.ReflTransGen.single hchain.1).trans
        (isChain_reflTransGen_getLast (List.cons_ne_nil b rest) hchain.2 (List.mem_cons_self ..))
    · exact isChain_reflTransGen_getLast (List.cons_ne_nil b rest) hchain.2 hx'

private lemma isChain_head_reflTransGen {V : Type*} {R : V → V → Prop} :
    ∀ {L : List V} (hne : L ≠ []) (_ : L.IsChain R) {y : V} (_ : y ∈ L),
      Relation.ReflTransGen R (L.head hne) y
  | [], hne, _, _, _ => absurd rfl hne
  | [_], _, _, _, hy => by rw [List.mem_singleton] at hy; subst hy; exact .refl
  | _ :: b :: rest, _, hchain, y, hy => by
    rw [List.isChain_cons_cons] at hchain; rw [List.head_cons]
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact .refl
    · exact (Relation.ReflTransGen.single hchain.1).trans
        (isChain_head_reflTransGen (List.cons_ne_nil b rest) hchain.2 hy')

private lemma isDirectedCycle_reflTransGen {V : Type*} {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    Relation.ReflTransGen D.Adj x y :=
  ((isChain_reflTransGen_getLast hC.1 hC.2.2.1 hx).tail hC.2.2.2).trans
    (isChain_head_reflTransGen hC.1 hC.2.2.1 hy)

private lemma mem_one_two_five_of_ne {x : ZMod 6} (h0 : x ≠ 0) (h3 : x ≠ 3) (h4 : x ≠ 4) :
    x ∈ ({1, 2, 5} : Finset (ZMod 6)) := by revert x; decide
private lemma mem_two_four_five_of_ne {x : ZMod 6} (h0 : x ≠ 0) (h3 : x ≠ 3) (h1 : x ≠ 1) :
    x ∈ ({2, 4, 5} : Finset (ZMod 6)) := by revert x; decide

/-- Every simple directed cycle in `modularGraph` has length at most `3`. -/
theorem modularGraph_isDirectedCycle_length_le_three {C : List (ZMod 6)}
    (hC : modularGraph.IsDirectedCycle C) : C.length ≤ 3 := by
  have h3 : (3 : ZMod 6) ∉ C := fun h3C ↦ by
    obtain ⟨u, huC, hu3⟩ := exists_pred_in_cycle hC h3C
    have hu0 := modularGraph_pred_zero_of_zero_or_three (Or.inr rfl) hu3
    have h03 : (0 : ZMod 6) = 3 := eq_of_unique_pred_in_cycle hC (hu0 ▸ huC) h3C
      (fun _ _ hw ↦ modularGraph_pred_zero_of_zero_or_three (Or.inl rfl) hw)
      (fun _ _ hw ↦ modularGraph_pred_zero_of_zero_or_three (Or.inr rfl) hw)
    revert h03; decide
  by_cases h0 : (0 : ZMod 6) ∈ C
  · have hsub : C.toFinset ⊆ ({0} : Finset (ZMod 6)) := fun x hx ↦ by
      rw [List.mem_toFinset] at hx
      have hx0 : x = 0 := by
        by_contra hne
        exact modularGraph_not_reflTransGen_zero hne (isDirectedCycle_reflTransGen hC hx h0)
      simp [hx0]
    rw [← List.toFinset_card_of_nodup hC.nodup]
    exact (Finset.card_le_card hsub).trans (by decide)
  · have h14 : ¬ ((1 : ZMod 6) ∈ C ∧ (4 : ZMod 6) ∈ C) := by
      rintro ⟨h1C, h4C⟩
      have h14_eq : (1 : ZMod 6) = 4 := eq_of_unique_pred_in_cycle hC h1C h4C
        (fun _ _ hw ↦ modularGraph_pred_two_of_one_or_four (Or.inl rfl) hw)
        (fun _ _ hw ↦ modularGraph_pred_two_of_one_or_four (Or.inr rfl) hw)
      revert h14_eq; decide
    have hsub : C.toFinset ⊆ ({2, 4, 5} : Finset (ZMod 6)) ∨
        C.toFinset ⊆ ({1, 2, 5} : Finset (ZMod 6)) := by
      by_cases h1C : (1 : ZMod 6) ∈ C
      · right; intro x hx; rw [List.mem_toFinset] at hx
        exact mem_one_two_five_of_ne (fun h ↦ h0 (h ▸ hx)) (fun h ↦ h3 (h ▸ hx))
          (fun h ↦ h14 ⟨h1C, h ▸ hx⟩)
      · left; intro x hx; rw [List.mem_toFinset] at hx
        exact mem_two_four_five_of_ne (fun h ↦ h0 (h ▸ hx)) (fun h ↦ h3 (h ▸ hx))
          (fun h ↦ h1C (h ▸ hx))
    rw [← List.toFinset_card_of_nodup hC.nodup]
    rcases hsub with hs | hs <;> exact (Finset.card_le_card hs).trans (by decide)

private def isMod3Cycle (x y z : ZMod 6) : Bool :=
  decide ([x, y, z].Nodup ∧ List.IsChain modularGraph.Adj [x, y, z] ∧ modularGraph.Adj z x)

/-- Complete classification of simple directed cycles in `modularGraph` up to cyclic rotation. -/
theorem modularGraph_isDirectedCycle_iff_isRotated {C : List (ZMod 6)} :
    modularGraph.IsDirectedCycle C ↔
      C ~r [0] ∨ C ~r [5] ∨ C ~r [2, 1] ∨ C ~r [2, 4] ∨ C ~r [2, 1, 5] ∨ C ~r [2, 4, 5] := by
  constructor
  · intro hC
    have hlen := modularGraph_isDirectedCycle_length_le_three hC
    obtain ⟨hne, hnd, hchain, hclose⟩ := hC
    rcases C with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    · exact absurd rfl hne
    · dsimp only [List.getLast_singleton, List.head_cons] at hclose
      have ha : ∀ x : ZMod 6, modularGraph.Adj x x → x = 0 ∨ x = 5 := by decide
      rcases ha a hclose with rfl | rfl; exacts [Or.inl (.refl _), Or.inr (Or.inl (.refl _))]
    · dsimp only [List.getLast_cons_cons, List.getLast_singleton, List.head_cons] at hclose
      have hab : ∀ x y : ZMod 6, [x, y].Nodup → List.IsChain modularGraph.Adj [x, y] →
          modularGraph.Adj y x →
          (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 2) := by decide
      rcases hab a b hnd hchain hclose with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inr (Or.inr (Or.inl (.refl _))), Or.inr (Or.inr (Or.inl ⟨1, rfl⟩)),
        Or.inr (Or.inr (Or.inr (Or.inl (.refl _)))), Or.inr (Or.inr (Or.inr (Or.inl ⟨1, rfl⟩)))]
    · dsimp only [List.getLast_cons_cons, List.getLast_singleton, List.head_cons] at hclose
      have h3 : isMod3Cycle a b c = true := decide_eq_true ⟨hnd, hchain, hclose⟩
      have habc : ∀ x y z : ZMod 6, isMod3Cycle x y z = true →
          (x = 2 ∧ y = 1 ∧ z = 5) ∨ (x = 1 ∧ y = 5 ∧ z = 2) ∨
          (x = 5 ∧ y = 2 ∧ z = 1) ∨ (x = 2 ∧ y = 4 ∧ z = 5) ∨
          (x = 4 ∧ y = 5 ∧ z = 2) ∨ (x = 5 ∧ y = 2 ∧ z = 4) := by decide
      rcases habc a b c h3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      exacts [Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (.refl _))))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨2, rfl⟩)))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, rfl⟩)))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (.refl _))))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨2, rfl⟩)))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨1, rfl⟩))))]
    · simp at hlen; omega
  · rintro (h | h | h | h | h | h)
    exacts [isDirectedCycle_zero.of_isRotated h.symm, isDirectedCycle_five.of_isRotated h.symm,
      isDirectedCycle_two_one.of_isRotated h.symm, isDirectedCycle_two_four.of_isRotated h.symm,
      isDirectedCycle_two_one_five.of_isRotated h.symm,
      isDirectedCycle_two_four_five.of_isRotated h.symm]

/-! ### 3. Avoiding Subgraphs and Isomorphisms -/

/-- The avoiding subdigraph $\mathcal{H}_v = G' \setminus \{v\}$ obtained by removing `v` from
`effectiveGraph`. -/
def avoidingGraph (v : effectiveVertexSet) : Digraph {w : effectiveVertexSet // w ≠ v} :=
  effectiveGraph.induce {w : effectiveVertexSet | w ≠ v}

/-- Definitional equality for `avoidingGraph`. -/
lemma avoidingGraph_def (v : effectiveVertexSet) :
    avoidingGraph v = effectiveGraph.induce {w : effectiveVertexSet | w ≠ v} := rfl

/-- Adjacency in `avoidingGraph v` agrees with adjacency in `effectiveGraph`. -/
@[simp]
theorem avoidingGraph_adj (v : effectiveVertexSet) (u w : {w : effectiveVertexSet // w ≠ v}) :
    (avoidingGraph v).Adj u w ↔ effectiveGraph.Adj u.1 w.1 := Digraph.induce_adj

/-- Decidability of adjacency in `avoidingGraph v`. -/
instance instDecidableRelAvoidingGraphAdj (v : effectiveVertexSet) :
    DecidableRel (avoidingGraph v).Adj :=
  fun u w ↦ decidable_of_iff (effectiveGraph.Adj u.1 w.1) (avoidingGraph_adj v u w).symm

/-- Concrete model of $G'$ on `Fin 4` in vertex order `(1, 2, 4, 5)`. -/
def effectiveGraphFin4 : Digraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
    (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 3)

/-- Adjacency characterization for `effectiveGraphFin4`. -/
@[simp] theorem effectiveGraphFin4_adj (i j : Fin 4) : effectiveGraphFin4.Adj i j ↔
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
    (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 3) := Iff.rfl

/-- Decidability of adjacency in `effectiveGraphFin4`. -/
instance instDecidableRelEffectiveGraphFin4Adj : DecidableRel effectiveGraphFin4.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Concrete model of $\mathcal{H}_4 = G'[\{1, 2, 5\}]$ on `Fin 3` in vertex order `(1, 2, 5)`. -/
def graphH4 : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨
    (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2)

/-- Adjacency characterization for `graphH4`. -/
@[simp] theorem graphH4_adj (i j : Fin 3) : graphH4.Adj i j ↔
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨
    (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2) := Iff.rfl

/-- Decidability of adjacency in `graphH4`. -/
instance instDecidableRelGraphH4Adj : DecidableRel graphH4.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Concrete model of $\mathcal{H}_1 = G'[\{2, 4, 5\}]$ on `Fin 3` in vertex order `(2, 4, 5)`. -/
def graphH1 : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
    (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 2)

/-- Adjacency characterization for `graphH1`. -/
@[simp] theorem graphH1_adj (i j : Fin 3) : graphH1.Adj i j ↔
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
    (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 2) := Iff.rfl

/-- Decidability of adjacency in `graphH1`. -/
instance instDecidableRelGraphH1Adj : DecidableRel graphH1.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Concrete model of $\mathcal{H}_5 = G'[\{1, 2, 4\}]$ on `Fin 3` in vertex order `(1, 2, 4)`. -/
def graphH5 : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)

/-- Adjacency characterization for `graphH5`. -/
@[simp] theorem graphH5_adj (i j : Fin 3) : graphH5.Adj i j ↔
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := Iff.rfl

/-- Decidability of adjacency in `graphH5`. -/
instance instDecidableRelGraphH5Adj : DecidableRel graphH5.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Concrete model of $\mathcal{H}_2 = G'[\{1, 4, 5\}]$ on `Fin 3` in vertex order `(1, 4, 5)`. -/
def graphH2 : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2)

/-- Adjacency characterization for `graphH2`. -/
@[simp] theorem graphH2_adj (i j : Fin 3) : graphH2.Adj i j ↔
    (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) := Iff.rfl

/-- Decidability of adjacency in `graphH2`. -/
instance instDecidableRelGraphH2Adj : DecidableRel graphH2.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Digraph isomorphism `effectiveGraphFin4 ≃g effectiveGraph` via `(0, 1, 2, 3) ↦ (1, 2, 4, 5)`. -/
def isoEffectiveGraph : effectiveGraphFin4.Iso effectiveGraph where
  toFun | 0 => effOne | 1 => effTwo | 2 => effFour | 3 => effFive
  invFun v := if v.1 = 1 then 0 else if v.1 = 2 then 1 else if v.1 = 4 then 2 else 3
  left_inv i := by fin_cases i <;> decide
  right_inv v := by rcases effectiveVertexSet_eq_cases v with rfl | rfl | rfl | rfl <;> decide
  map_rel_iff' {a b} := by fin_cases a <;> fin_cases b <;> decide

/-- Helper assembling a `Digraph.Iso` from `H : Digraph (Fin 3)` onto `avoidingGraph v`. -/
def mkAvoidingIso3 {H : Digraph (Fin 3)} {v : effectiveVertexSet}
    (f : Fin 3 → {w : effectiveVertexSet // w ≠ v}) (g : {w : effectiveVertexSet // w ≠ v} → Fin 3)
    (hl : ∀ i : Fin 3, g (f i) = i)
    (hr1 : (h : effOne ≠ v) → f (g ⟨effOne, h⟩) = ⟨effOne, h⟩)
    (hr2 : (h : effTwo ≠ v) → f (g ⟨effTwo, h⟩) = ⟨effTwo, h⟩)
    (hr4 : (h : effFour ≠ v) → f (g ⟨effFour, h⟩) = ⟨effFour, h⟩)
    (hr5 : (h : effFive ≠ v) → f (g ⟨effFive, h⟩) = ⟨effFive, h⟩)
    (hm : ∀ a b : Fin 3, (avoidingGraph v).Adj (f a) (f b) ↔ H.Adj a b) :
    H.Iso (avoidingGraph v) where
  toFun := f; invFun := g; left_inv := hl
  right_inv := by
    rintro ⟨w, hw⟩; rcases effectiveVertexSet_eq_cases w with rfl | rfl | rfl | rfl
    exacts [hr1 hw, hr2 hw, hr4 hw, hr5 hw]
  map_rel_iff' {a b} := hm a b

/-- Digraph isomorphism `graphH4 ≃g avoidingGraph effFour` via `(0, 1, 2) ↦ (1, 2, 5)`. -/
def isoAvoidingFour : graphH4.Iso (avoidingGraph effFour) := mkAvoidingIso3
  (fun | 0 => ⟨effOne, by decide⟩ | 1 => ⟨effTwo, by decide⟩ | 2 => ⟨effFive, by decide⟩)
  (fun v ↦ if v.1.1 = 1 then 0 else if v.1.1 = 2 then 1 else 2)
  (fun i ↦ by fin_cases i <;> decide)
  (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl)
  (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide)

/-- Digraph isomorphism `graphH1 ≃g avoidingGraph effOne` via `(0, 1, 2) ↦ (2, 4, 5)`. -/
def isoAvoidingOne : graphH1.Iso (avoidingGraph effOne) := mkAvoidingIso3
  (fun | 0 => ⟨effTwo, by decide⟩ | 1 => ⟨effFour, by decide⟩ | 2 => ⟨effFive, by decide⟩)
  (fun v ↦ if v.1.1 = 2 then 0 else if v.1.1 = 4 then 1 else 2)
  (fun i ↦ by fin_cases i <;> decide)
  (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide)

/-- Digraph isomorphism `graphH5 ≃g avoidingGraph effFive` via `(0, 1, 2) ↦ (1, 2, 4)`. -/
def isoAvoidingFive : graphH5.Iso (avoidingGraph effFive) := mkAvoidingIso3
  (fun | 0 => ⟨effOne, by decide⟩ | 1 => ⟨effTwo, by decide⟩ | 2 => ⟨effFour, by decide⟩)
  (fun v ↦ if v.1.1 = 1 then 0 else if v.1.1 = 2 then 1 else 2)
  (fun i ↦ by fin_cases i <;> decide)
  (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun h ↦ absurd rfl h)
  (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide)

/-- Digraph isomorphism `graphH2 ≃g avoidingGraph effTwo` via `(0, 1, 2) ↦ (1, 4, 5)`. -/
def isoAvoidingTwo : graphH2.Iso (avoidingGraph effTwo) := mkAvoidingIso3
  (fun | 0 => ⟨effOne, by decide⟩ | 1 => ⟨effFour, by decide⟩ | 2 => ⟨effFive, by decide⟩)
  (fun v ↦ if v.1.1 = 1 then 0 else if v.1.1 = 4 then 1 else 2)
  (fun i ↦ by fin_cases i <;> decide)
  (fun _ ↦ rfl) (fun h ↦ absurd rfl h) (fun _ ↦ rfl) (fun _ ↦ rfl)
  (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide)

/-- Digraph isomorphism `graphH4 ≃g graphH1` exchanging vertices `1 ↔ 4` and fixing `2, 5`. -/
def isoH4H1 : graphH4.Iso graphH1 where
  toFun | 0 => 1 | 1 => 0 | 2 => 2
  invFun | 0 => 1 | 1 => 0 | 2 => 2
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide
  map_rel_iff' {a b} := by fin_cases a <;> fin_cases b <;> decide

/-- Digraph isomorphism `avoidingGraph effFour ≃g avoidingGraph effOne` swapping `1 ↔ 4`. -/
noncomputable def isoAvoidingFourOne : (avoidingGraph effFour).Iso (avoidingGraph effOne) :=
  isoAvoidingFour.symm.trans (isoH4H1.trans isoAvoidingOne)

/-! ### 4. Adjacency Matrices, Characteristic Polynomials, and Spectral Radii -/

/-- The `(0, 1)`-adjacency matrix $A_{G'}$ of `effectiveGraphFin4` in vertex order
`(1, 2, 4, 5)`. -/
noncomputable def adjMatrixG' (R : Type*) [Zero R] [One R] : Matrix (Fin 4) (Fin 4) R :=
  effectiveGraphFin4.adjMatrix R
/-- Explicit `Matrix.of` representation of `adjMatrixG'`. -/
theorem adjMatrixG'_eq_of (R : Type*) [Zero R] [One R] : adjMatrixG' R = Matrix.of fun i j : Fin 4 ↦
    if (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
       (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 3) then 1 else 0 :=
  Digraph.adjMatrix_def effectiveGraphFin4 R
/-- Entry evaluation for `adjMatrixG'`. -/
@[simp] theorem adjMatrixG'_apply (R : Type*) [Zero R] [One R] (i j : Fin 4) :
    adjMatrixG' R i j = if effectiveGraphFin4.Adj i j then 1 else 0 :=
  Digraph.adjMatrix_apply effectiveGraphFin4 R i j

/-- The `(0, 1)`-adjacency matrix $A_{\mathcal{H}_4}$ in vertex order `(1, 2, 5)`. -/
noncomputable def adjMatrixH4 (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R :=
  graphH4.adjMatrix R
/-- Explicit `Matrix.of` representation of `adjMatrixH4`. -/
theorem adjMatrixH4_eq_of (R : Type*) [Zero R] [One R] : adjMatrixH4 R = Matrix.of fun i j : Fin 3 ↦
    if (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨
       (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1 else 0 :=
  Digraph.adjMatrix_def graphH4 R
/-- Entry evaluation for `adjMatrixH4`. -/
@[simp] theorem adjMatrixH4_apply (R : Type*) [Zero R] [One R] (i j : Fin 3) :
    adjMatrixH4 R i j = if graphH4.Adj i j then 1 else 0 :=
  Digraph.adjMatrix_apply graphH4 R i j

/-- The `(0, 1)`-adjacency matrix $A_{\mathcal{H}_1}$ in vertex order `(2, 4, 5)`. -/
noncomputable def adjMatrixH1 (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R :=
  graphH1.adjMatrix R
/-- Explicit `Matrix.of` representation of `adjMatrixH1`. -/
theorem adjMatrixH1_eq_of (R : Type*) [Zero R] [One R] : adjMatrixH1 R = Matrix.of fun i j : Fin 3 ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
       (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then 1 else 0 :=
  Digraph.adjMatrix_def graphH1 R
/-- Entry evaluation for `adjMatrixH1`. -/
@[simp] theorem adjMatrixH1_apply (R : Type*) [Zero R] [One R] (i j : Fin 3) :
    adjMatrixH1 R i j = if graphH1.Adj i j then 1 else 0 :=
  Digraph.adjMatrix_apply graphH1 R i j

/-- The `(0, 1)`-adjacency matrix $A_{\mathcal{H}_5}$ in vertex order `(1, 2, 4)`. -/
noncomputable def adjMatrixH5 (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R :=
  graphH5.adjMatrix R
/-- Explicit `Matrix.of` representation of `adjMatrixH5`. -/
theorem adjMatrixH5_eq_of (R : Type*) [Zero R] [One R] : adjMatrixH5 R = Matrix.of fun i j : Fin 3 ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0 :=
  Digraph.adjMatrix_def graphH5 R
/-- Entry evaluation for `adjMatrixH5`. -/
@[simp] theorem adjMatrixH5_apply (R : Type*) [Zero R] [One R] (i j : Fin 3) :
    adjMatrixH5 R i j = if graphH5.Adj i j then 1 else 0 :=
  Digraph.adjMatrix_apply graphH5 R i j

/-- The `(0, 1)`-adjacency matrix $A_{\mathcal{H}_2}$ in vertex order `(1, 4, 5)`. -/
noncomputable def adjMatrixH2 (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R :=
  graphH2.adjMatrix R
/-- Explicit `Matrix.of` representation of `adjMatrixH2`. -/
theorem adjMatrixH2_eq_of (R : Type*) [Zero R] [One R] : adjMatrixH2 R = Matrix.of fun i j : Fin 3 ↦
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) then 1 else 0 :=
  Digraph.adjMatrix_def graphH2 R
/-- Entry evaluation for `adjMatrixH2`. -/
@[simp] theorem adjMatrixH2_apply (R : Type*) [Zero R] [One R] (i j : Fin 3) :
    adjMatrixH2 R i j = if graphH2.Adj i j then 1 else 0 :=
  Digraph.adjMatrix_apply graphH2 R i j

private lemma charmatrix_entry_of_adj {n : Type*} [DecidableEq n] [Fintype n]
    (D : Digraph n) [DecidableRel D.Adj] (i j : n) :
    (D.adjMatrix ℝ).charmatrix i j =
      (if i = j then Polynomial.X else 0) - if D.Adj i j then 1 else 0 := by
  rw [Matrix.charmatrix_apply, Matrix.diagonal_apply, Digraph.adjMatrix_apply]; split_ifs <;> simp

private lemma poly_C_one : (Polynomial.C (1 : ℝ) : Polynomial ℝ) = 1 := map_one _

private lemma poly_C_two : (Polynomial.C (2 : ℝ) : Polynomial ℝ) = 2 := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, map_natCast, Nat.cast_ofNat]

/-- The characteristic polynomial of $A_{G'}$ over $\mathbb{R}$ is $X^2 (X - 2)(X + 1)$. -/
theorem charpoly_adjMatrixG' :
    (adjMatrixG' ℝ).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C 2) * (Polynomial.X + Polynomial.C 1) := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove]
  dsimp only [adjMatrixG']; simp only [charmatrix_entry_of_adj]; rw [poly_C_one, poly_C_two]
  simp [Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]; ring

/-- The characteristic polynomial of $A_{\mathcal{H}_4}$ over $\mathbb{R}$ is $X(X^2 - X - 1)$. -/
theorem charpoly_adjMatrixH4 :
    (adjMatrixH4 ℝ).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 - Polynomial.X - Polynomial.C 1) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]; dsimp only [adjMatrixH4]
  simp only [charmatrix_entry_of_adj]; rw [poly_C_one]; simp; ring

/-- The characteristic polynomial of $A_{\mathcal{H}_1}$ over $\mathbb{R}$ is $X(X^2 - X - 1)$. -/
theorem charpoly_adjMatrixH1 :
    (adjMatrixH1 ℝ).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 - Polynomial.X - Polynomial.C 1) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]; dsimp only [adjMatrixH1]
  simp only [charmatrix_entry_of_adj]; rw [poly_C_one]; simp; ring

/-- The characteristic polynomial of $A_{\mathcal{H}_5}$ over $\mathbb{R}$ is $X(X^2 - 2)$. -/
theorem charpoly_adjMatrixH5 :
    (adjMatrixH5 ℝ).charpoly = Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C 2) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]; dsimp only [adjMatrixH5]
  simp only [charmatrix_entry_of_adj]; rw [poly_C_two]; simp; ring

/-- The characteristic polynomial of $A_{\mathcal{H}_2}$ over $\mathbb{R}$ is $X^2(X - 1)$. -/
theorem charpoly_adjMatrixH2 :
    (adjMatrixH2 ℝ).charpoly = Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C 1) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]; dsimp only [adjMatrixH2]
  simp only [charmatrix_entry_of_adj]; rw [poly_C_one]
  simp only [graphH2_adj, Fin.reduceEq, and_self, and_false, false_and, or_self, false_or,
    or_false, ↓reduceIte]
  ring

private lemma mulVec_fin3_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    (M *ᵥ v) i = M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]

private lemma mulVec_fin4_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) (i : Fin 4) :
    (M *ᵥ v) i = M i 0 * v 0 + M i 1 * v 1 + M i 2 * v 2 + M i 3 * v 3 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_assoc]

private lemma adjMatrix_fin3_nonneg (D : Digraph (Fin 3)) (i j : Fin 3) :
    0 ≤ D.adjMatrix ℝ i j := by
  classical simp only [Digraph.adjMatrix_apply]; split_ifs <;> norm_num

private lemma realSpectralRadius_digraph_fin3 {D : Digraph (Fin 3)} {r : ℝ} {w : Fin 3 → ℝ}
    (hw : ∀ i, 0 < w i) (hDw : D.adjMatrix ℝ *ᵥ w = r • w) :
    (D.adjMatrix ℝ).realSpectralRadius = r :=
  Matrix.realSpectralRadius_eq_of_mulVec_eq_smul (adjMatrix_fin3_nonneg D) hw hDw

private lemma adjMatrixG'_mulVec :
    adjMatrixG' ℝ *ᵥ (fun _ : Fin 4 ↦ (1 : ℝ)) = (2 : ℝ) • (fun _ : Fin 4 ↦ (1 : ℝ)) := by
  ext i; rw [mulVec_fin4_apply]; fin_cases i <;> simp [adjMatrixG'_apply] <;> norm_num

/-- The real spectral radius of $A_{G'}$ is $\rho(G') = 2$. -/
theorem realSpectralRadius_adjMatrixG' : (adjMatrixG' ℝ).realSpectralRadius = 2 :=
  Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (fun i j ↦ by simp only [adjMatrixG'_apply]; split_ifs <;> norm_num)
    (fun _ ↦ zero_lt_one) adjMatrixG'_mulVec

private noncomputable def eigVecH4 : Fin 3 → ℝ
  | 0 => Real.goldenRatio | 1 => 1 | 2 => Real.goldenRatio
private lemma eigVecH4_pos (i : Fin 3) : 0 < eigVecH4 i := by
  fin_cases i; exacts [Real.goldenRatio_pos, zero_lt_one, Real.goldenRatio_pos]
private lemma adjMatrixH4_mulVec : adjMatrixH4 ℝ *ᵥ eigVecH4 = Real.goldenRatio • eigVecH4 := by
  ext i; rw [mulVec_fin3_apply]; fin_cases i <;> simp [adjMatrixH4_apply, eigVecH4] <;>
    linarith [Real.goldenRatio_sq, sq Real.goldenRatio]
/-- The real spectral radius of $A_{\mathcal{H}_4}$ is $\rho(\mathcal{H}_4) = \varphi$. -/
theorem realSpectralRadius_adjMatrixH4 : (adjMatrixH4 ℝ).realSpectralRadius = Real.goldenRatio :=
  realSpectralRadius_digraph_fin3 eigVecH4_pos adjMatrixH4_mulVec

private noncomputable def eigVecH1 : Fin 3 → ℝ
  | 0 => 1 | 1 => Real.goldenRatio | 2 => Real.goldenRatio
private lemma eigVecH1_pos (i : Fin 3) : 0 < eigVecH1 i := by
  fin_cases i; exacts [zero_lt_one, Real.goldenRatio_pos, Real.goldenRatio_pos]
private lemma adjMatrixH1_mulVec : adjMatrixH1 ℝ *ᵥ eigVecH1 = Real.goldenRatio • eigVecH1 := by
  ext i; rw [mulVec_fin3_apply]; fin_cases i <;> simp [adjMatrixH1_apply, eigVecH1] <;>
    linarith [Real.goldenRatio_sq, sq Real.goldenRatio]
/-- The real spectral radius of $A_{\mathcal{H}_1}$ is $\rho(\mathcal{H}_1) = \varphi$. -/
theorem realSpectralRadius_adjMatrixH1 : (adjMatrixH1 ℝ).realSpectralRadius = Real.goldenRatio :=
  realSpectralRadius_digraph_fin3 eigVecH1_pos adjMatrixH1_mulVec

private noncomputable def eigVecH5 : Fin 3 → ℝ
  | 0 => 1 | 1 => Real.sqrt 2 | 2 => 1
private lemma eigVecH5_pos (i : Fin 3) : 0 < eigVecH5 i := by
  fin_cases i; exacts [zero_lt_one, Real.sqrt_pos.mpr (by norm_num), zero_lt_one]
private lemma adjMatrixH5_mulVec : adjMatrixH5 ℝ *ᵥ eigVecH5 = Real.sqrt 2 • eigVecH5 := by
  ext i; rw [mulVec_fin3_apply]; fin_cases i <;> simp [adjMatrixH5_apply, eigVecH5]; norm_num
/-- The real spectral radius of $A_{\mathcal{H}_5}$ is $\rho(\mathcal{H}_5) = \sqrt{2}$. -/
theorem realSpectralRadius_adjMatrixH5 : (adjMatrixH5 ℝ).realSpectralRadius = Real.sqrt 2 :=
  realSpectralRadius_digraph_fin3 eigVecH5_pos adjMatrixH5_mulVec

private lemma adjMatrixH2_mulVec :
    adjMatrixH2 ℝ *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : Fin 3 ↦ (1 : ℝ)) := by
  ext i; rw [mulVec_fin3_apply]; fin_cases i <;> simp [adjMatrixH2_apply]
/-- The real spectral radius of $A_{\mathcal{H}_2}$ is $\rho(\mathcal{H}_2) = 1$. -/
theorem realSpectralRadius_adjMatrixH2 : (adjMatrixH2 ℝ).realSpectralRadius = 1 :=
  realSpectralRadius_digraph_fin3 (fun _ ↦ zero_lt_one) adjMatrixH2_mulVec

/-- The strict spectral-radius hierarchy $1 < \sqrt{2} < \varphi < 2$. -/
theorem spectralRadius_hierarchy :
    1 < Real.sqrt 2 ∧ Real.sqrt 2 < Real.goldenRatio ∧ Real.goldenRatio < 2 := by
  have h1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 2 < Real.goldenRatio := by
    have hsq : (2 * Real.sqrt 2 - 1) ^ 2 < (Real.sqrt 5) ^ 2 := by
      have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have hs5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num); nlinarith
    have hpos5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    have hlt5 : 2 * Real.sqrt 2 - 1 < Real.sqrt 5 := by nlinarith
    rw [Real.goldenRatio]; linarith
  exact ⟨h1, h2, Real.goldenRatio_lt_two⟩

/-- The exponential decay ratio $\varphi / 2$ of vertex-$4$-avoiding paths is strictly less than
$1$. -/
theorem goldenRatio_div_two_lt_one : Real.goldenRatio / 2 < 1 := by
  linarith [Real.goldenRatio_lt_two]

private lemma realSpectralRadius_avoiding_of_iso {v : effectiveVertexSet} {H : Digraph (Fin 3)}
    (iso : H.Iso (avoidingGraph v)) {r : ℝ} {w : Fin 3 → ℝ}
    (hw : ∀ i, 0 < w i) (hHw : H.adjMatrix ℝ *ᵥ w = r • w) :
    ((avoidingGraph v).adjMatrix ℝ).realSpectralRadius = r := by
  have : Nonempty {w : effectiveVertexSet // w ≠ v} := ⟨iso.toFun 0⟩
  rw [← iso.reindex_adjMatrix ℝ]
  refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (fun i j ↦ adjMatrix_fin3_nonneg H (iso.toEquiv.symm i) (iso.toEquiv.symm j))
    (fun i ↦ hw (iso.toEquiv.symm i)) ?_
  ext i
  simpa [Matrix.mulVec, dotProduct, ← iso.toEquiv.symm.sum_comp] using
    congrFun hHw (iso.toEquiv.symm i)

/-- Every avoiding subdigraph $\mathcal{H}_v$ ($v \in \{1, 2, 4, 5\}$) has real spectral radius
strictly less than $\rho(G') = 2$. -/
theorem realSpectralRadius_avoidingGraph_lt_two (v : effectiveVertexSet) :
    ((avoidingGraph v).adjMatrix ℝ).realSpectralRadius < (adjMatrixG' ℝ).realSpectralRadius := by
  rw [realSpectralRadius_adjMatrixG']; obtain ⟨_, _, h3⟩ := spectralRadius_hierarchy
  rcases effectiveVertexSet_eq_cases v with rfl | rfl | rfl | rfl
  · exact (realSpectralRadius_avoiding_of_iso isoAvoidingOne eigVecH1_pos
      adjMatrixH1_mulVec).trans_lt h3
  · exact (realSpectralRadius_avoiding_of_iso isoAvoidingTwo (fun _ ↦ zero_lt_one)
      adjMatrixH2_mulVec).trans_lt (by linarith)
  · exact (realSpectralRadius_avoiding_of_iso isoAvoidingFour eigVecH4_pos
      adjMatrixH4_mulVec).trans_lt h3
  · exact (realSpectralRadius_avoiding_of_iso isoAvoidingFive eigVecH5_pos
      adjMatrixH5_mulVec).trans_lt (by linarith)

/-- The $2$-cycle `2 → 1 → 2` (in vertex order `(1, 2, 4)`) is a simple cycle in `graphH5`. -/
theorem isDirectedCycle_graphH5_two_one : graphH5.IsDirectedCycle [1, 0] :=
  ⟨by decide, by decide, by decide, by decide⟩
/-- The $2$-cycle `2 → 4 → 2` (in vertex order `(1, 2, 4)`) is a simple cycle in `graphH5`. -/
theorem isDirectedCycle_graphH5_two_four : graphH5.IsDirectedCycle [1, 2] :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- The simple directed cycles of `graphH5` are up to cyclic rotation `[1, 0]` (`2 → 1 → 2`) and
`[1, 2]` (`2 → 4 → 2`). -/
theorem graphH5_isDirectedCycle_iff_isRotated {C : List (Fin 3)} :
    graphH5.IsDirectedCycle C ↔ C ~r [1, 0] ∨ C ~r [1, 2] := by
  constructor
  · intro hC
    have hlen : C.length ≤ 3 := (List.toFinset_card_of_nodup hC.nodup).symm.trans_le
      ((Finset.card_le_univ C.toFinset).trans (by decide))
    obtain ⟨hne, hnd, hchain, hclose⟩ := hC
    rcases C with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
    · exact absurd rfl hne
    · dsimp only [List.getLast_singleton, List.head_cons] at hclose
      clear hne; revert hclose; fin_cases a <;> decide
    · dsimp only [List.getLast_cons_cons, List.getLast_singleton, List.head_cons] at hclose
      clear hne
      have hab : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
        revert hnd hchain hclose; fin_cases a <;> fin_cases b <;> decide
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [Or.inl (.refl _), Or.inl ⟨1, rfl⟩, Or.inr (.refl _), Or.inr ⟨1, rfl⟩]
    · dsimp only [List.getLast_cons_cons, List.getLast_singleton, List.head_cons] at hclose
      clear hne; revert hnd hchain hclose; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    · simp at hlen; omega
  · rintro (h | h)
    exacts [isDirectedCycle_graphH5_two_one.of_isRotated h.symm,
      isDirectedCycle_graphH5_two_four.of_isRotated h.symm]

end Papers.arxiv_2606_02621
