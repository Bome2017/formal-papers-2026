module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorik Jooken, Carol T. Zamfirescu,
   "Counting Hamiltonian paths between prescribed vertices in traceable graphs with a forbidden
   induced subgraph", arXiv:2606.02279, https://arxiv.org/abs/2606.02279. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02279.MainAlphaBound
public import Papers.arxiv_2606_02279.SecondHamCycleAlgo

import Papers.arxiv_2606_02279.Families
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Counting Hamiltonian Cycles and Linear-Time Second-Cycle Detection (Section 5)

This module formalizes Section 5 of Jooken and Zamfirescu (*Counting Hamiltonian paths between
prescribed vertices in traceable graphs with a forbidden induced subgraph*): the forbidden-subgraph
characterization of graphs not induced-contained in $P_4 + s P_1$, the resulting Hamiltonian cycle
counting dichotomy, the non-uniquely-Hamiltonian property of $P_4$-free Hamiltonian graphs on at
least $5$ vertices, and the linear-time algorithmic consequence for `Second Hamiltonian cycle in
sP_1-free graphs`.

## Main declarations

* `Papers.arxiv_2606_02279.not_isIndContained_p4PlusSP1_iff`: exact characterization of finite
  graphs `F` not embedding into `p4PlusSP1 s` for any `s` as those containing a cycle, a vertex of
  degree at least `3`, or an induced `2 P_2`.
* `Papers.arxiv_2606_02279.cor_countingCycles_of_p3PlusSP1`: every Hamiltonian
  `(P_3 + s P_1)`-free finite graph has at least
  `2 ^ (Fintype.card V / SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10))` Hamiltonian cycles.
* `Papers.arxiv_2606_02279.cor_countingCycles`: Section 5 dichotomy for Hamiltonian cycles in
  Hamiltonian `F`-free graphs.
* `Papers.arxiv_2606_02279.obs_p4Free_not_isUniquelyHamiltonian`: every Hamiltonian `P₄`-free
  graph on at least `5` vertices is not uniquely Hamiltonian, together with the `4`-vertex
  sharpness witness `c4_p4Free_isUniquelyHamiltonian`.
* `Papers.arxiv_2606_02279.prop_secondHamCycle_linearTime`: for every fixed `s ≥ 1`,
  `findSecondHamCycle s` solves the second Hamiltonian cycle search problem in `(s P_1)`-free
  graphs in `O(|V(G)| + |E(G)|)` steps.

## Source correspondence

Corresponds to `main__3_.tex`, Section 5
(`\label{sec:hamCycles}`, lines 751–785):
* Dichotomy Corollary (lines 756–759): `not_isIndContained_p4PlusSP1_iff`,
  `cor_countingCycles_of_p3PlusSP1`, `cor_countingCycles`.
* Observation on Hamiltonian `P₄`-free graphs (lines 763–768):
  `obs_p4Free_not_isUniquelyHamiltonian`, `c4_p4Free_isUniquelyHamiltonian`.
* Algorithmic Proposition (lines 779–784): `prop_secondHamCycle_linearTime`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02279

open SimpleGraph

/-! ### 1. Characterization of Induced Subgraphs of $P_4 + s P_1$ -/

section ForbiddenP4PlusSP1

private lemma p4PlusSP1_adj_inl_iff {s : ℕ} {a b : Fin 4} :
    (p4PlusSP1 s).Adj (.inl a) (.inl b) ↔ (pathGraph 4).Adj a b := by
  rw [p4PlusSP1_def]
  simp

private lemma not_p4PlusSP1_adj_inr_left {s : ℕ} {x : Fin s} (y : Fin 4 ⊕ Fin s) :
    ¬ (p4PlusSP1 s).Adj (.inr x) y := by
  rw [p4PlusSP1_def]
  cases y <;> simp

private lemma p4PlusSP1_isAcyclic (s : ℕ) : (p4PlusSP1 s).IsAcyclic := by
  let h : Fin 4 ⊕ Fin s → ℕ
    | .inl i => i.val
    | .inr _ => 0
  refine isAcyclic_of_forall_adj_le_eq h fun v u w hvu hvw hu hw ↦ ?_
  cases v with
  | inr _ => exact absurd hvu (not_p4PlusSP1_adj_inr_left u)
  | inl i =>
    cases u with
    | inr _ => exact absurd hvu.symm (not_p4PlusSP1_adj_inr_left _)
    | inl j =>
      cases w with
      | inr _ => exact absurd hvw.symm (not_p4PlusSP1_adj_inr_left _)
      | inl k =>
        rw [p4PlusSP1_adj_inl_iff, pathGraph_adj] at hvu hvw
        dsimp only [h] at hu hw
        exact congrArg Sum.inl (Fin.ext (by omega))

private lemma p4PlusSP1_ncard_neighborSet_le_two (s : ℕ) (v : Fin 4 ⊕ Fin s) :
    ((p4PlusSP1 s).neighborSet v).ncard ≤ 2 := by
  rw [p4PlusSP1_def]
  cases v with
  | inr j =>
    have hemp : (pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin s))).neighborSet (.inr j) = ∅ := by
      ext x; cases x <;> simp
    rw [hemp, Set.ncard_empty]
    decide
  | inl i =>
    let S : Finset (Fin 4 ⊕ Fin s) :=
      {.inl ⟨i.1 - 1, by omega⟩, .inl ⟨min (i.1 + 1) 3, by omega⟩}
    have hsub : (pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin s))).neighborSet (.inl i) ⊆ (S : Set _) := by
      intro x hx
      cases x with
      | inr _ => simp at hx
      | inl k =>
        rw [mem_neighborSet, sum_adj_inl, pathGraph_adj] at hx
        simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, Sum.inl.injEq, Fin.ext_iff]
        omega
    exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_coe_finset S).symm ▸ Finset.card_le_two)

private lemma not_twoP2_isIndContained_p4PlusSP1 (s : ℕ) :
    ¬ ((pathGraph 2 ⊕g pathGraph 2) ⊴ p4PlusSP1 s) := by
  rintro ⟨e⟩
  have hinl : ∀ {x y : Fin 2 ⊕ Fin 2}, (pathGraph 2 ⊕g pathGraph 2).Adj x y →
      ∃ a : Fin 4, e x = .inl a := fun {x y} h ↦ by
    cases hx : e x with
    | inl a => exact ⟨a, rfl⟩
    | inr _ =>
      have hadj := e.map_rel_iff.mpr h
      rw [hx] at hadj
      exact absurd hadj (not_p4PlusSP1_adj_inr_left _)
  have h01 : (pathGraph 2 ⊕g pathGraph 2).Adj (.inl 0) (.inl 1) := by simp [pathGraph_adj]
  have h23 : (pathGraph 2 ⊕g pathGraph 2).Adj (.inr 0) (.inr 1) := by simp [pathGraph_adj]
  obtain ⟨a₀, ha₀⟩ := hinl h01
  obtain ⟨a₁, ha₁⟩ := hinl h01.symm
  obtain ⟨b₀, hb₀⟩ := hinl h23
  obtain ⟨b₁, hb₁⟩ := hinl h23.symm
  have hne02 : a₀ ≠ b₀ := fun h ↦ by
    have : (.inl 0 : Fin 2 ⊕ Fin 2) = .inr 0 :=
      e.injective (ha₀.trans ((congrArg Sum.inl h).trans hb₀.symm))
    simp at this
  have hne03 : a₀ ≠ b₁ := fun h ↦ by
    have : (.inl 0 : Fin 2 ⊕ Fin 2) = .inr 1 :=
      e.injective (ha₀.trans ((congrArg Sum.inl h).trans hb₁.symm))
    simp at this
  have hne12 : a₁ ≠ b₀ := fun h ↦ by
    have : (.inl 1 : Fin 2 ⊕ Fin 2) = .inr 0 :=
      e.injective (ha₁.trans ((congrArg Sum.inl h).trans hb₀.symm))
    simp at this
  have hne13 : a₁ ≠ b₁ := fun h ↦ by
    have : (.inl 1 : Fin 2 ⊕ Fin 2) = .inr 1 :=
      e.injective (ha₁.trans ((congrArg Sum.inl h).trans hb₁.symm))
    simp at this
  have he01 : (pathGraph 4).Adj a₀ a₁ := by
    have h := e.map_rel_iff.mpr h01
    rw [ha₀, ha₁] at h
    exact p4PlusSP1_adj_inl_iff.mp h
  have he23 : (pathGraph 4).Adj b₀ b₁ := by
    have h := e.map_rel_iff.mpr h23
    rw [hb₀, hb₁] at h
    exact p4PlusSP1_adj_inl_iff.mp h
  have hn02 : ¬ (pathGraph 4).Adj a₀ b₀ := fun h ↦ by
    have h1 : (p4PlusSP1 s).Adj (e (.inl 0)) (e (.inr 0)) := by
      rw [ha₀, hb₀]; exact p4PlusSP1_adj_inl_iff.mpr h
    have h' := e.map_rel_iff.mp h1
    simp at h'
  have hn03 : ¬ (pathGraph 4).Adj a₀ b₁ := fun h ↦ by
    have h1 : (p4PlusSP1 s).Adj (e (.inl 0)) (e (.inr 1)) := by
      rw [ha₀, hb₁]; exact p4PlusSP1_adj_inl_iff.mpr h
    have h' := e.map_rel_iff.mp h1
    simp at h'
  have hn12 : ¬ (pathGraph 4).Adj a₁ b₀ := fun h ↦ by
    have h1 : (p4PlusSP1 s).Adj (e (.inl 1)) (e (.inr 0)) := by
      rw [ha₁, hb₀]; exact p4PlusSP1_adj_inl_iff.mpr h
    have h' := e.map_rel_iff.mp h1
    simp at h'
  have hn13 : ¬ (pathGraph 4).Adj a₁ b₁ := fun h ↦ by
    have h1 : (p4PlusSP1 s).Adj (e (.inl 1)) (e (.inr 1)) := by
      rw [ha₁, hb₁]; exact p4PlusSP1_adj_inl_iff.mpr h
    have h' := e.map_rel_iff.mp h1
    simp at h'
  rw [pathGraph_adj] at he01 he23 hn02 hn03 hn12 hn13
  omega

private def pathGraphEmbLe {m n : ℕ} (hmn : m ≤ n) : pathGraph m ↪g pathGraph n where
  toEmbedding := Fin.castLEEmb hmn
  map_rel_iff' {u v} := by simp [pathGraph_adj]

private def compToSimpleGraphEmb {W : Type*} {F : SimpleGraph W} (C : F.ConnectedComponent) :
    C.toSimpleGraph ↪g F where
  toFun x := x.1
  inj' := Subtype.val_injective
  map_rel_iff' {x y} := C.toSimpleGraph_adj x.2 y.2

private lemma component_iso_pathGraph {W : Type*} [Finite W] {F : SimpleGraph W}
    (hacyc : F.IsAcyclic) (hdeg : ∀ u : W, (F.neighborSet u).ncard ≤ 2)
    (C : F.ConnectedComponent) :
    ∃ _ : Fintype C, Nonempty (C.toSimpleGraph ≃g pathGraph (Nat.card C)) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let _ : Fintype C := inferInstance
  have htree : C.toSimpleGraph.IsTree := hacyc.isTree_connectedComponent C
  have hdegC : ∀ x : C, C.toSimpleGraph.degree x ≤ 2 := fun x ↦ by
    rw [← ncard_neighborSet]
    have hsub : Subtype.val '' C.toSimpleGraph.neighborSet x ⊆ F.neighborSet x.1 := by
      rintro y ⟨z, hz, rfl⟩
      rw [mem_neighborSet] at hz ⊢
      exact (C.toSimpleGraph_adj x.2 z.2).mp hz
    have hle := Set.ncard_le_ncard hsub
    rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hle
    exact hle.trans (hdeg x.1)
  have hiso := htree.nonempty_iso_pathGraph_of_degree_le_two hdegC
  rw [Nat.card_eq_fintype_card]
  exact ⟨inferInstance, hiso⟩

/-- A finite graph `F` fails to embed as an induced subgraph of `p4PlusSP1 s` for all `s : ℕ`
if and only if `F` contains a cycle, a vertex of degree at least `3`, or an induced `2 P_2`. -/
theorem not_isIndContained_p4PlusSP1_iff {W : Type*} [Finite W] (F : SimpleGraph W) :
    (∀ s : ℕ, ¬ (F ⊴ p4PlusSP1 s)) ↔
      (∃ (u : W) (c : F.Walk u u), c.IsCycle) ∨
        (∃ u : W, 3 ≤ (F.neighborSet u).ncard) ∨
        ((pathGraph 2 ⊕g pathGraph 2) ⊴ F) := by
  constructor
  · intro hnot
    by_contra! hcond
    rcases hcond with ⟨hcyc, hdeg, h2P2⟩
    have hacyc : F.IsAcyclic := SimpleGraph.isAcyclic_iff_forall_not_isCycle.mpr hcyc
    have hdeg2 : ∀ u : W, (F.neighborSet u).ncard ≤ 2 := fun u ↦ Nat.lt_succ_iff.mp (hdeg u)
    let _ : Fintype W := Fintype.ofFinite W
    classical
    have hcard_le : ∀ C : F.ConnectedComponent, Nat.card C ≤ 4 := fun C ↦ by
      by_contra! h5
      obtain ⟨_, ⟨eC⟩⟩ := component_iso_pathGraph hacyc hdeg2 C
      let emb : (pathGraph 2 ⊕g pathGraph 2) ↪g F :=
        (compToSimpleGraphEmb C).comp
          (eC.symm.toEmbedding.comp
            ((pathGraphEmbLe (by omega : 5 ≤ Nat.card C)).comp
              (twoK2GraphEmbeddingPathGraphFive.comp
                twoK2GraphIsoSumPathGraphTwo.symm.toEmbedding)))
      exact h2P2 ⟨emb⟩
    have huniq_nontriv : ∀ C₁ C₂ : F.ConnectedComponent,
        2 ≤ Nat.card C₁ → 2 ≤ Nat.card C₂ → C₁ = C₂ := fun C₁ C₂ h1 h2 ↦ by
      by_contra hne
      obtain ⟨_, ⟨e₁⟩⟩ := component_iso_pathGraph hacyc hdeg2 C₁
      obtain ⟨_, ⟨e₂⟩⟩ := component_iso_pathGraph hacyc hdeg2 C₂
      let u₀ := (e₁.symm ⟨0, by omega⟩).1
      let u₁ := (e₁.symm ⟨1, by omega⟩).1
      let v₀ := (e₂.symm ⟨0, by omega⟩).1
      let v₁ := (e₂.symm ⟨1, by omega⟩).1
      have hadj_u : F.Adj u₀ u₁ := by
        rw [← C₁.toSimpleGraph_adj (e₁.symm ⟨0, by omega⟩).2 (e₁.symm ⟨1, by omega⟩).2]
        exact e₁.symm.map_adj_iff.mpr (by simp [pathGraph_adj])
      have hadj_v : F.Adj v₀ v₁ := by
        rw [← C₂.toSimpleGraph_adj (e₂.symm ⟨0, by omega⟩).2 (e₂.symm ⟨1, by omega⟩).2]
        exact e₂.symm.map_adj_iff.mpr (by simp [pathGraph_adj])
      have hno_cross : ∀ {x y : W}, x ∈ C₁ → y ∈ C₂ → ¬ F.Adj x y := fun {x y} hx hy hadj ↦
        hne (by
          rw [← (C₁.mem_supp_iff x).mp hx, ← (C₂.mem_supp_iff y).mp hy]
          exact ConnectedComponent.connectedComponentMk_eq_of_adj hadj)
      let emb : (pathGraph 2 ⊕g pathGraph 2) ↪g F :=
        (twoK2GraphEmbedding hadj_u hadj_v
          (hno_cross (e₁.symm ⟨0, by omega⟩).2 (e₂.symm ⟨0, by omega⟩).2)
          (hno_cross (e₁.symm ⟨0, by omega⟩).2 (e₂.symm ⟨1, by omega⟩).2)
          (hno_cross (e₁.symm ⟨1, by omega⟩).2 (e₂.symm ⟨0, by omega⟩).2)
          (hno_cross (e₁.symm ⟨1, by omega⟩).2 (e₂.symm ⟨1, by omega⟩).2)).comp
          twoK2GraphIsoSumPathGraphTwo.symm.toEmbedding
      exact h2P2 ⟨emb⟩
    have hcard_two_of_adj : ∀ {u v : W}, F.Adj u v →
        2 ≤ Nat.card (F.connectedComponentMk u) := fun {u v} hadj ↦ by
      let C := F.connectedComponentMk u
      have hu : u ∈ C := ConnectedComponent.connectedComponentMk_mem
      have hv : v ∈ C := C.mem_supp_of_adj_mem_supp hu hadj
      have hnt : Nontrivial C := ⟨⟨⟨u, hu⟩, ⟨v, hv⟩, fun h ↦ hadj.ne (congrArg Subtype.val h)⟩⟩
      exact Finite.one_lt_card_iff_nontrivial.mpr hnt
    by_cases hex : ∃ C₀ : F.ConnectedComponent, 2 ≤ Nat.card C₀
    · obtain ⟨C₀, h2⟩ := hex
      have h4 : Nat.card C₀ ≤ 4 := hcard_le C₀
      obtain ⟨_, ⟨e₀⟩⟩ := component_iso_pathGraph hacyc hdeg2 C₀
      let φ : W → Fin 4 ⊕ Fin (Fintype.card W) := fun v ↦
        if hv : v ∈ C₀ then .inl (Fin.castLE h4 (e₀ ⟨v, hv⟩))
        else .inr (Fintype.equivFin W v)
      have hφ_inj : Function.Injective φ := fun u v heq ↦ by
        dsimp only [φ] at heq
        by_cases hu : u ∈ C₀ <;> by_cases hv : v ∈ C₀
        · simp only [hu, hv, ↓reduceDIte, Sum.inl.injEq] at heq
          exact congrArg Subtype.val
            (e₀.injective (Fin.castLE_injective h4 heq))
        · simp only [hu, hv, ↓reduceDIte] at heq
          exact absurd heq (by simp)
        · simp only [hu, hv, ↓reduceDIte] at heq
          exact absurd heq (by simp)
        · simp only [hu, hv, ↓reduceDIte, Sum.inr.injEq] at heq
          exact (Fintype.equivFin W).injective heq
      have hφ_adj : ∀ {u v : W}, (p4PlusSP1 (Fintype.card W)).Adj (φ u) (φ v) ↔ F.Adj u v := by
        intro u v
        rw [p4PlusSP1_def]
        dsimp only [φ]
        by_cases hu : u ∈ C₀ <;> by_cases hv : v ∈ C₀
        · simp only [hu, hv, ↓reduceDIte, sum_adj_inl, pathGraph_adj, Fin.val_castLE]
          rw [← C₀.toSimpleGraph_adj hu hv]
          simpa [pathGraph_adj] using e₀.map_rel_iff (a := ⟨u, hu⟩) (b := ⟨v, hv⟩)
        · simp only [hu, hv, ↓reduceDIte, not_adj_sum_inl_inr, false_iff]
          intro hadj
          exact hv (C₀.mem_supp_of_adj_mem_supp hu hadj)
        · simp only [hu, hv, ↓reduceDIte]
          have hno : ¬ ((pathGraph 4 ⊕g (⊥ : SimpleGraph (Fin (Fintype.card W)))).Adj
              (.inr (Fintype.equivFin W u)) (.inl (Fin.castLE h4 (e₀ ⟨v, hv⟩)))) := by simp
          simp only [hno, false_iff]
          intro hadj
          exact hu (C₀.mem_supp_of_adj_mem_supp hv hadj.symm)
        · simp only [hu, hv, ↓reduceDIte, sum_adj_inr, bot_adj, false_iff]
          intro hadj
          have hmk := huniq_nontriv (F.connectedComponentMk u) C₀ (hcard_two_of_adj hadj) h2
          exact hu ((C₀.mem_supp_iff u).mpr hmk)
      exact hnot (Fintype.card W) ⟨{ toFun := φ, inj' := hφ_inj, map_rel_iff' := hφ_adj }⟩
    · have hno_edge : ∀ {u v : W}, ¬ F.Adj u v := fun {u v} hadj ↦
        hex ⟨F.connectedComponentMk u, hcard_two_of_adj hadj⟩
      let emb : F ↪g p4PlusSP1 (Fintype.card W) :=
        { toFun := fun v ↦ .inr (Fintype.equivFin W v)
          inj' := Sum.inr_injective.comp (Fintype.equivFin W).injective
          map_rel_iff' := fun {u v} ↦ by
            change (p4PlusSP1 (Fintype.card W)).Adj
              (.inr (Fintype.equivFin W u)) (.inr (Fintype.equivFin W v)) ↔ F.Adj u v
            rw [p4PlusSP1_def, sum_adj_inr, bot_adj]
            simp [hno_edge] }
      exact hnot (Fintype.card W) ⟨emb⟩
  · rintro (⟨u, c, hc⟩ | ⟨u, hu⟩ | h2P2) s ⟨e⟩
    · exact p4PlusSP1_isAcyclic s (c.map e.toHom) (hc.map e.injective)
    · have hsub : e '' F.neighborSet u ⊆ (p4PlusSP1 s).neighborSet (e u) := by
        rintro _ ⟨w, hw, rfl⟩
        exact e.map_adj_iff.mpr hw
      have hle : (F.neighborSet u).ncard ≤ ((p4PlusSP1 s).neighborSet (e u)).ncard := by
        rw [← Set.ncard_image_of_injective (F.neighborSet u) e.injective]
        exact Set.ncard_le_ncard hsub
      have h2 := p4PlusSP1_ncard_neighborSet_le_two s (e u)
      omega
    · exact not_twoP2_isIndContained_p4PlusSP1 s (h2P2.trans ⟨e⟩)

end ForbiddenP4PlusSP1

/-! ### 2. Counting Hamiltonian Cycles in Hamiltonian `F`-Free Graphs -/

section CountingCycles

universe u w

/-- Every Hamiltonian `(P_3 + s P_1)`-free finite graph has at least
`2 ^ (Fintype.card V / SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10))` Hamiltonian cycles. -/
theorem cor_countingCycles_of_p3PlusSP1 {V : Type*} [Fintype V] {G : SimpleGraph V} {s : ℕ}
    (hfree : G.IsInducedSubgraphFree (p3PlusSP1 s)) (hham : G.HasHamiltonianCycle) :
    2 ^ (Fintype.card V / SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10)) ≤
      G.hamCycleCount := by
  classical
  obtain ⟨r, c, hc⟩ := (hasHamiltonianCycle_iff G).mp hham
  have hnot_nil := hc.isCycle.not_nil
  have hadj : G.Adj r c.snd := c.adj_snd hnot_nil
  have he : s(r, c.snd) ∈ c.edges := Walk.mk_start_snd_mem_edges hnot_nil
  have hp1 : 1 ≤ G.hamPathCount r c.snd :=
    one_le_hamPathCount_of_mem_edges_isHamiltonianCycle hc he
  exact (cor_countingsP3PlussP1 hfree hp1).trans
    (hamPathCount_le_hamCycleCount hham.three_le_card hadj)

/-- **Section 5 dichotomy for Hamiltonian cycles in Hamiltonian `F`-free graphs**:
if `F` is not an induced subgraph of `P_4 + s P_1` for any `s : ℕ`, then arbitrarily large
uniquely Hamiltonian `F`-free graphs exist; if `F` is an induced subgraph of `P_3 + s P_1`,
then every Hamiltonian `F`-free finite graph has at least `2 ^ (Fintype.card V / c s)`
Hamiltonian cycles for a constant `c s = 2^{Θ(s)}`. -/
theorem cor_countingCycles {W : Type w} [Finite W] (F : SimpleGraph W) :
    ((∀ s : ℕ, ¬ (F ⊴ p4PlusSP1 s)) →
      ∀ N : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        N ≤ n ∧ G.IsInducedSubgraphFree F ∧ G.IsUniquelyHamiltonian) ∧
    (∃ c : ℕ → ℕ,
      (∀ s : ℕ, 1 ≤ c s) ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ s : ℕ, 1 ≤ s →
        (2 : ℝ) ^ (c₁ * s) ≤ (c s : ℝ) ∧ (c s : ℝ) ≤ (2 : ℝ) ^ (c₂ * s)) ∧
      ∀ s : ℕ, F ⊴ p3PlusSP1 s →
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
          G.IsInducedSubgraphFree F → G.HasHamiltonianCycle →
          2 ^ (Fintype.card V / c s) ≤ G.hamCycleCount) := by
  constructor
  · intro hnot N
    rcases (not_isIndContained_p4PlusSP1_iff F).mp hnot with hcyc | hdeg | h2P2
    · exact obs_infFam1 (Or.inl hcyc) N
    · exact obs_infFam1 (Or.inr hdeg) N
    · obtain ⟨n, G, hn, hfree2P2, huniq⟩ := obs_infFam2 N
      exact ⟨n, G, hn, hfree2P2.mono_right h2P2, huniq⟩
  · refine ⟨fun s ↦ SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10), fun s ↦ ?_,
      obs_Ramsey2ThetaS, fun s hF V _ G hG hham ↦ ?_⟩
    · have h2 : 8 ≤ SimpleGraph.cliqueRamsey (5 * s + 7) (5 * s + 10) := by
        have hlo := two_pow_le_ramsey_5s7 s
        have hpow : (8 : ℕ) ≤ 2 ^ (2 * s + 3) := by
          calc 8 = 2 ^ 3 := by decide
            _ ≤ 2 ^ (2 * s + 3) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
        exact le_trans hpow hlo
      exact le_trans (by decide : 1 ≤ 8) h2
    · exact cor_countingCycles_of_p3PlusSP1 (hG.mono_right hF) hham

/-- Every Hamiltonian `P₄`-free graph on at least `5` vertices is not uniquely Hamiltonian. -/
theorem obs_p4Free_not_isUniquelyHamiltonian {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn : 5 ≤ Fintype.card V) (hham : G.HasHamiltonianCycle)
    (hp4 : G.IsInducedSubgraphFree (pathGraph 4)) :
    ¬ G.IsUniquelyHamiltonian := by
  have hcograph : G.IsCograph := (isCograph_iff_isInducedSubgraphFree G).mpr hp4
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact hcograph.hasTwinPair.not_isUniquelyHamiltonian hn hham

/-- Sharpness witness for `obs_p4Free_not_isUniquelyHamiltonian`: on `4` vertices, `cycleGraph 4`
is `P₄`-free, Hamiltonian, and uniquely Hamiltonian. -/
theorem c4_p4Free_isUniquelyHamiltonian :
    Fintype.card (Fin 4) = 4 ∧
      (cycleGraph 4).IsInducedSubgraphFree (pathGraph 4) ∧
      (cycleGraph 4).IsUniquelyHamiltonian :=
  ⟨Fintype.card_fin 4, (isCograph_iff_isInducedSubgraphFree _).mp isCograph_cycleGraph_four,
    isUniquelyHamiltonian_cycleGraph (by decide)⟩

end CountingCycles

/-! ### 3. Linear-Time Second Hamiltonian Cycle Problem in $s P_1$-Free Graphs -/

section LinearAlgoTheorem

/-- For every fixed integer `s ≥ 1`, the problem `Second Hamiltonian cycle in s P_1-free graphs`
can be solved in `O(|V(G)| + |E(G)|)` steps: given an adjacency-list representation `A` of an
`(s P_1)`-free graph `G` on `Fin n` and a Hamiltonian cycle `cyc`, `solve n A cyc` produces a
second Hamiltonian cycle with a distinct edge set whenever one exists, returns `none` if and only
if `G` is uniquely Hamiltonian, and takes at most `C * (Fintype.card (Fin n) + G.edgeFinset.card)`
steps for a constant `C` depending only on `s`. -/
theorem prop_secondHamCycle_linearTime {s : ℕ} (hs : 1 ≤ s) :
    ∃ (solve : ∀ n : ℕ, SimpleGraph.AdjListGraph n → List (Fin n) →
        Option (List (Fin n)) × ℕ) (C : ℕ),
      ∀ (n : ℕ) (A : SimpleGraph.AdjListGraph n) (G : SimpleGraph (Fin n))
        [DecidableRel G.Adj] (cyc : List (Fin n)),
        A.Represents G →
        G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin s)) →
        IsHamCycleList G cyc →
        (∀ cyc', (solve n A cyc).1 = some cyc' →
          IsHamCycleList G cyc' ∧ cycleListEdges cyc' ≠ cycleListEdges cyc) ∧
        ((solve n A cyc).1 = none ↔ G.IsUniquelyHamiltonian) ∧
        (solve n A cyc).2 ≤ C * (Fintype.card (Fin n) + G.edgeFinset.card) := by
  obtain ⟨C, hC⟩ := findSecondHamCycle_steps_le s
  refine ⟨findSecondHamCycle s, C, fun n A G _ cyc hA hfree hcyc ↦ ?_⟩
  exact ⟨fun cyc' hsome ↦ findSecondHamCycle_sound hA hcyc hsome,
    findSecondHamCycle_eq_none_iff hs hA hfree hcyc,
    hC n A G cyc hA hcyc⟩

end LinearAlgoTheorem

end Papers.arxiv_2606_02279
