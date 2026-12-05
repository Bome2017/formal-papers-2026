module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Valentin Clarisse,
   "Kruskal-style algorithm for Boltzmann equation molecule reduction", arXiv:2609.38061,
   https://arxiv.org/abs/2609.38061v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38061.ToyModels

/-!
# Toy Model I and Toy Model I+ Cutting Algorithms

This module formalizes the complete cutting algorithms for Toy model I (`[DHM25a, Definition
11.4]`, `main.tex` lines 1822–1932) and Toy model I+ (`main.tex` lines 2802–2854), proving both
soundness (`cuttingTrace`) and exhaustive execution (`exists_exhaustive`).

## Main declarations

* `ToyModelITrace`, `ToyModelITrace.cuttingTrace`, `ToyModelITrace.exists_exhaustive`: Steps (1)–(6)
  of Toy model I (`{33}`, `{343} → {3} + {33}`, lowest-`M_U` pair/single cuts, and Step (6) `M_D`
  reduction, incorporating the `cutMDLowDeg` repair documented in `README.md#formalization-notes`).
* `ToyModelIPlusBlockTrace`, `ToyModelIPlusTrace`, `ToyModelIPlusTrace.cuttingTrace`,
  `ToyModelIPlusTrace.exists_exhaustive`: Steps (1)–(6) of Toy model I+ (degree-2 `M_U` cuts,
  `S_n` block processing via `X ∪ deg3` selection with interleaved `M_D` properness repair, and
  Step (6) `M_D` reduction).

## Source correspondence

* Section 3.1 (`main.tex` lines 1822–1932): `ToyModelITrace`, `ToyModelITrace.cuttingTrace`,
  `ToyModelITrace.exists_exhaustive`.
* Section 3.2 (`main.tex` lines 2802–2854): `ToyModelIPlusBlockTrace`, `ToyModelIPlusTrace`,
  `ToyModelIPlusTrace.cuttingTrace`, `ToyModelIPlusTrace.exists_exhaustive`.

## Formalization Notes

* Toy model I Step (2) (`main.tex` line 1834): in the first case (`{n, m}` with `m ∈ M_D` of
  degree `3`), keeping only bonds linked to `m` can omit bridge bonds incident to `n` and fail to
  connect `M.bondGraph`; `cutUMPair3` and `cutUMPair43` retain maximal acyclic subsets from all
  bonds removed by the cut (`M.removedBonds {n, m}` and `M.removedBonds {m}` followed by
  `(M.cutAtoms {m}).removedBonds {n}`), matching `Proposition \ref{main_proposition}` (`main.tex`
  lines 1328–1330) and Toy model I+ Step (3) (`main.tex` line 2818).
* Toy model I Steps (4), (6) and Toy model I+ Steps (4), (6) (`main.tex` lines 1892, 1928–1930,
  2846, 2851–2852): cutting `M_U` and `{33}`/`{343}` submolecules in `M_D` can create degree `≤ 2`
  atoms in `M_D` (`cutMDLowDeg`), which `IsProper` forbids yet Steps (3)–(4) alone cannot remove;
  `cutMDLowDeg` models the repaired `IsProper` restoration and Step (6) completion (see
  `Counterexamples.lean` and `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2609_38061

open Set Relation
open scoped Graph

section SharedHelpers

private lemma exists_boundary_edge_of_walk_bondGraph {α β : Type*} {G : Graph α β}
    {R : Finset α} {u v : α} (p : G.Walk u v) (hu : u ∈ R) (hv : v ∉ R) :
    ∃ y ∈ R, ∃ w, w ∉ R ∧ G.Adj y w := by
  classical
  induction p with
  | nil => exact False.elim (hv hu)
  | @cons u w v e hlink q ih =>
    by_cases hwR : w ∈ R
    · exact ih hwR hv
    · exact ⟨u, hu, w, hwR, ⟨e, hlink⟩⟩

private noncomputable def canonicalOrder {β : Type*} (R : Finset β) :
    Fin R.card ≃ ↥R := by
  classical
  exact (finCongr (Fintype.card_coe R).symm).trans (Fintype.equivFin ↥R).symm

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private lemma cuttingTrace_cons_and {M : Molecule α β} {G : Graph α β}
    {S : Finset α} {rest : List (Finset α)} {K : Finset β}
    (hKsub : K ⊆ M.removedBonds S) (hKdisj : Disjoint E(G) (K : Set β))
    (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
    (hKmax : ∀ e ∈ M.removedBonds S \ K,
      ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
        ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
    {G_final : Graph α β} {P : Prop}
    (ih : CuttingTrace (M.cutAtoms S) (augmentGraph G M (K : Set β) hKdisj) rest G_final ∧ P) :
    CuttingTrace M G (S :: rest) G_final ∧ P :=
  ⟨CuttingTrace.cons M G S rest K hKsub hKdisj hKforest hKmax G_final ih.1, ih.2⟩

private lemma cuttingTrace_cons2_and {M : Molecule α β} {G : Graph α β}
    {S₁ S₂ : Finset α} {rest : List (Finset α)} {K₁ K₂ : Finset β}
    (hK₁sub : K₁ ⊆ M.removedBonds S₁) (hK₁disj : Disjoint E(G) (K₁ : Set β))
    (hK₁forest : (augmentGraph G M (K₁ : Set β) hK₁disj).IsForest)
    (hK₁max : ∀ e ∈ M.removedBonds S₁ \ K₁,
      ∀ hK₁ins : Disjoint E(G) ((insert e K₁ : Finset β) : Set β),
        ¬ (augmentGraph G M ((insert e K₁ : Finset β) : Set β) hK₁ins).IsForest)
    (hK₂sub : K₂ ⊆ (M.cutAtoms S₁).removedBonds S₂)
    (hK₂disj : Disjoint E(augmentGraph G M (K₁ : Set β) hK₁disj) (K₂ : Set β))
    (hK₂forest : (augmentGraph (augmentGraph G M (K₁ : Set β) hK₁disj) (M.cutAtoms S₁)
      (K₂ : Set β) hK₂disj).IsForest)
    (hK₂max : ∀ e ∈ (M.cutAtoms S₁).removedBonds S₂ \ K₂,
      ∀ hK₂ins : Disjoint E(augmentGraph G M (K₁ : Set β) hK₁disj)
          ((insert e K₂ : Finset β) : Set β),
        ¬ (augmentGraph (augmentGraph G M (K₁ : Set β) hK₁disj) (M.cutAtoms S₁)
          ((insert e K₂ : Finset β) : Set β) hK₂ins).IsForest)
    {G_final : Graph α β} {P : Prop}
    (ih : CuttingTrace ((M.cutAtoms S₁).cutAtoms S₂)
      (augmentGraph (augmentGraph G M (K₁ : Set β) hK₁disj) (M.cutAtoms S₁)
        (K₂ : Set β) hK₂disj) rest G_final ∧ P) :
    CuttingTrace M G (S₁ :: S₂ :: rest) G_final ∧ P :=
  ⟨CuttingTrace.cons M G S₁ (S₂ :: rest) K₁ hK₁sub hK₁disj hK₁forest hK₁max G_final
    (CuttingTrace.cons (M.cutAtoms S₁) _ S₂ rest K₂ hK₂sub hK₂disj hK₂forest hK₂max
      G_final ih.1), ih.2⟩

private lemma residualMolecule_layer (M : Molecule α β) (steps : List (Finset α)) :
    (residualMolecule M steps).layer = M.layer := by
  induction steps generalizing M with
  | nil => rfl
  | cons S rest ih =>
    rw [residualMolecule_cons, ih (M.cutAtoms S), Molecule.cutAtoms_layer]

private lemma exists_deg_le_three_of_residual_upper_empty (M₀ : Molecule α β) {ℓD ℓU : ℕ}
    (h2₀ : M₀.isTwoLayer ℓD ℓU) (hcomp : M₀.EveryComponentReachesUpperOrLtFour ℓU)
    (steps : List (Finset α)) (hUempty : (residualMolecule M₀ steps).layerAtoms ℓU = ∅)
    (hne : (residualMolecule M₀ steps).atoms.Nonempty) :
    ∃ d ∈ (residualMolecule M₀ steps).layerAtoms ℓD,
      (residualMolecule M₀ steps).degree d ≤ 3 := by
  set M := residualMolecule M₀ steps
  have h2 : M.isTwoLayer ℓD ℓU := by
    refine ⟨h2₀.1, fun a ha ↦ ?_⟩
    rw [residualMolecule_layer]
    exact h2₀.2 a (residualMolecule_atoms_subset M₀ steps ha)
  have hM_atoms : M.atoms = M.layerAtoms ℓD := by
    rw [← h2.union_eq, hUempty, Finset.empty_union]
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy₀, hreach, hycond⟩ := hcomp x (residualMolecule_atoms_subset M₀ steps hx)
  by_cases hyM : y ∈ M.atoms
  · have hy_notU : y ∉ M₀.layerAtoms ℓU := by
      intro hyU
      have hy_layer : y ∈ M.layerAtoms ℓU := by
        rw [Molecule.mem_layerAtoms_iff, residualMolecule_layer]
        exact ⟨hyM, (Molecule.mem_layerAtoms_iff.mp hyU).2⟩
      rw [hUempty] at hy_layer
      exact Finset.notMem_empty y hy_layer
    have hy4 : M₀.degree y < 4 := by
      rcases hycond with hyU | hlt
      · exact False.elim (hy_notU hyU)
      · exact hlt
    have hle : M.degree y ≤ M₀.degree y := residualMolecule_degree_le M₀ steps hyM
    exact ⟨y, hM_atoms ▸ hyM, by omega⟩
  · obtain ⟨p, _⟩ := hreach.exists_isPath
    obtain ⟨u, huM, w, hw_notM, hadj⟩ :=
      exists_boundary_edge_of_walk_bondGraph p hx hyM
    have hw₀ : w ∈ M₀.atoms := by
      simpa [Molecule.vertexSet_bondGraph] using hadj.symm.left_mem
    have hlt : M.degree u < M₀.degree u :=
      residualMolecule_degree_lt_of_adj M₀ steps (Finset.mem_sdiff.mpr ⟨hw₀, hw_notM⟩) huM hadj.symm
    have hle4 : M₀.degree u ≤ 4 := M₀.degree_le_four (residualMolecule_atoms_subset M₀ steps huM)
    exact ⟨u, hM_atoms ▸ huM, by omega⟩

private lemma greedyStep_params {M₀ M : Molecule α β} {G : Graph α β} (S : Finset α)
    (hMle : M.bondGraph ≤ M₀.bondGraph) (hGspan : G ≤s M₀.bondGraph)
    (hGF : G.IsForest) (hGdisj : Disjoint E(G) (M.bonds : Set β)) :
    let R := M.removedBonds S
    let hdisjR : Disjoint E(G) (R : Set β) :=
      hGdisj.mono_right (Finset.coe_subset.mpr (M.removedBonds_subset_bonds S))
    let K := (stepExtensionMatroid G M R hdisjR).greedyFinsetOn R (canonicalOrder R)
    K ⊆ R ∧
    (∃ hK : Disjoint E(G) (K : Set β), (augmentGraph G M (K : Set β) hK).IsForest ∧
      augmentGraph G M (K : Set β) hK ≤s M₀.bondGraph ∧
      Disjoint E(augmentGraph G M (K : Set β) hK) ((M.cutAtoms S).bonds : Set β) ∧
      (M.cutAtoms S).bondGraph ≤ M₀.bondGraph) ∧
    (∀ e ∈ R \ K, ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
      ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest) := by
  have hGV : (M.atoms : Set α) ⊆ V(G) := by
    rw [hGspan.vertexSet_eq, ← Molecule.vertexSet_bondGraph]
    exact hMle.vertexSet_mono
  let R := M.removedBonds S
  have hdisjR : Disjoint E(G) (R : Set β) :=
    hGdisj.mono_right (Finset.coe_subset.mpr (M.removedBonds_subset_bonds S))
  let K := (stepExtensionMatroid G M R hdisjR).greedyFinsetOn R (canonicalOrder R)
  obtain ⟨hKsub, ⟨hKdisj, hKforest⟩, _, hKmax, -⟩ :=
    main_proposition_greedy hGF hGV hGdisj S (canonicalOrder R)
  have hKB : (K : Set β) ⊆ (M.bonds : Set β) :=
    Finset.coe_subset.mpr (hKsub.trans (M.removedBonds_subset_bonds S))
  have hG'eq : augmentGraph G M (K : Set β) hKdisj =
      M₀.bondGraph.restrict (E(G) ∪ (K : Set β)) :=
    augmentGraph_eq_restrict hGspan hMle hKB hKdisj
  have hG'span : augmentGraph G M (K : Set β) hKdisj ≤s M₀.bondGraph := by
    rw [hG'eq]; exact M₀.bondGraph.restrict_isSpanningSubgraph _
  have hdisj' : Disjoint E(augmentGraph G M (K : Set β) hKdisj)
      ((M.cutAtoms S).bonds : Set β) := by
    rw [edgeSet_augmentGraph hKdisj hKB]
    refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
    · exact hGdisj.mono_right (Finset.coe_subset.mpr (by
        rw [M.cutAtoms_bonds S]; exact Finset.sdiff_subset))
    · rw [Set.disjoint_right]
      intro e heC heK
      exact Finset.disjoint_right.mp (M.cutAtoms_disjoint_bonds_removedBonds S)
        (hKsub (Finset.mem_coe.mp heK)) (Finset.mem_coe.mp heC)
  exact ⟨hKsub, ⟨hKdisj, hKforest, hG'span, hdisj', (cutAtoms_bondGraph_le M S).trans hMle⟩,
    fun e he hKins ↦ hKmax e he hKins⟩

private lemma cutAtoms_atoms_card_le {M : Molecule α β} {S : Finset α} {a : α} {k : ℕ}
    (hk : M.atoms.card ≤ k + 1) (haM : a ∈ M.atoms) (haS : a ∈ S) :
    (M.cutAtoms S).atoms.card ≤ k := by
  rw [Molecule.cutAtoms_atoms]
  have hsub : M.atoms \ S ⊆ M.atoms.erase a := fun x hx ↦ by
    rw [Finset.mem_sdiff] at hx
    exact Finset.mem_erase.mpr ⟨fun hEq ↦ hx.2 (hEq ▸ haS), hx.1⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem haM] at hle
  omega

private lemma cutAtoms_double_card_le {M : Molecule α β} (S₁ S₂ : Finset α) {a : α} {k : ℕ}
    (hk : M.atoms.card ≤ k + 1) (haM : a ∈ M.atoms) (haS₁ : a ∈ S₁) :
    ((M.cutAtoms S₁).cutAtoms S₂).atoms.card ≤ k := by
  have h1 : ((M.cutAtoms S₁).cutAtoms S₂).atoms ⊆ (M.cutAtoms S₁).atoms := by
    rw [Molecule.cutAtoms_atoms]; exact Finset.sdiff_subset
  exact (Finset.card_le_card h1).trans (cutAtoms_atoms_card_le hk haM haS₁)

end SharedHelpers

/-! ### Toy model I (`[DHM25a, Definition 11.4]`, `main.tex` lines 1822–1932) -/

section ToyModelI

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Cutting trace for Toy model I (`[DHM25a, Definition 11.4]`, `main.tex` lines 1822–1932, and
`Table 3` priority order, `main.tex` lines 1960–1978):
* Steps (1)–(2): when `M_D` is proper (`M.IsProper (M.layerAtoms ℓD)`), choose a lowest surviving
  `n ∈ M_U` (`cutUMSingle`, `cutUMPair3`, `cutUMPair43`).
* Steps (3)–(4) and degree-`≤ 2` repair: when `M_D` is non-proper, cut a `{33}` pair in `M_D`
  (`cutMD33`, Priority 1), or when no `{33}` pair or degree-`≤ 2` atom exists in `M_D`, cut a
  `{343} → {3} + {33}` triple in `M_D` (`cutMD343`, Priority 2), or clean up a degree-`≤ 2` atom
  in `M_D` (`cutMDLowDeg`).
* Step (6): when `M_U = ∅` and `M_D` is proper, cut a degree-3 atom in `M_D` (`cutMD3`,
  Priority 4) or an isolated degree-`≤ 2` atom (`cutMDLowDeg`). -/
inductive ToyModelITrace (ℓD ℓU : ℕ) :
    Molecule α β → Graph α β → List (Finset α) → Graph α β → Prop
  | nil (M : Molecule α β) (G : Graph α β) (hempty : M.atoms = ∅) :
      ToyModelITrace ℓD ℓU M G [] G
  | cutUMSingle (M : Molecule α β) (G : Graph α β) (n : α)
      (hprop : M.IsProper (M.layerAtoms ℓD))
      (hn : n ∈ M.layerAtoms ℓU)
      (hlowest : ∀ x ∈ M.layerAtoms ℓU, ¬ M.parentDigraph.Adj x n)
      (hnot3 : ¬ ∃ m ∈ M.layerAtoms ℓD, M.degree m = 3 ∧ M.bondGraph.Adj n m)
      (K : Finset β) (hKsub : K ⊆ M.removedBonds {n})
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds {n} \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ToyModelITrace ℓD ℓU (M.cutAtoms {n})
        (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      ToyModelITrace ℓD ℓU M G ({n} :: rest) G_final
  | cutUMPair3 (M : Molecule α β) (G : Graph α β) (n m : α)
      (hprop : M.IsProper (M.layerAtoms ℓD))
      (hn : n ∈ M.layerAtoms ℓU)
      (hlowest : ∀ x ∈ M.layerAtoms ℓU, ¬ M.parentDigraph.Adj x n)
      (hdeg_ne4 : M.degree n ≠ 4)
      (hm : m ∈ M.layerAtoms ℓD) (hdegm : M.degree m = 3) (hadj : M.bondGraph.Adj n m)
      (K : Finset β) (hKsub : K ⊆ M.removedBonds {n, m})
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds {n, m} \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ToyModelITrace ℓD ℓU (M.cutAtoms {n, m})
        (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      ToyModelITrace ℓD ℓU M G ({n, m} :: rest) G_final
  | cutUMPair43 (M : Molecule α β) (G : Graph α β) (n m : α)
      (hprop : M.IsProper (M.layerAtoms ℓD))
      (hn : n ∈ M.layerAtoms ℓU)
      (hlowest : ∀ x ∈ M.layerAtoms ℓU, ¬ M.parentDigraph.Adj x n)
      (hdegn : M.degree n = 4)
      (hm : m ∈ M.layerAtoms ℓD) (hdegm : M.degree m = 3) (hadj : M.bondGraph.Adj n m)
      (K₁ : Finset β) (hK₁sub : K₁ ⊆ M.removedBonds {m})
      (hK₁disj : Disjoint E(G) (K₁ : Set β))
      (hK₁forest : (augmentGraph G M (K₁ : Set β) hK₁disj).IsForest)
      (hK₁max : ∀ e ∈ M.removedBonds {m} \ K₁,
        ∀ hK₁ins : Disjoint E(G) ((insert e K₁ : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K₁ : Finset β) : Set β) hK₁ins).IsForest)
      (K₂ : Finset β) (hK₂sub : K₂ ⊆ (M.cutAtoms {m}).removedBonds {n})
      (hK₂disj : Disjoint E(augmentGraph G M (K₁ : Set β) hK₁disj) (K₂ : Set β))
      (hK₂forest : (augmentGraph (augmentGraph G M (K₁ : Set β) hK₁disj) (M.cutAtoms {m})
        (K₂ : Set β) hK₂disj).IsForest)
      (hK₂max : ∀ e ∈ (M.cutAtoms {m}).removedBonds {n} \ K₂,
        ∀ hK₂ins : Disjoint E(augmentGraph G M (K₁ : Set β) hK₁disj)
            ((insert e K₂ : Finset β) : Set β),
          ¬ (augmentGraph (augmentGraph G M (K₁ : Set β) hK₁disj) (M.cutAtoms {m})
            ((insert e K₂ : Finset β) : Set β) hK₂ins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ToyModelITrace ℓD ℓU ((M.cutAtoms {m}).cutAtoms {n})
        (augmentGraph (augmentGraph G M (K₁ : Set β) hK₁disj) (M.cutAtoms {m})
          (K₂ : Set β) hK₂disj)
        rest G_final) :
      ToyModelITrace ℓD ℓU M G ({m} :: {n} :: rest) G_final
  | cutMD33 (M : Molecule α β) (G : Graph α β) (r r' : α)
      (hnotprop : ¬ M.IsProper (M.layerAtoms ℓD))
      (hr : r ∈ M.layerAtoms ℓD) (hr' : r' ∈ M.layerAtoms ℓD) (hrr' : r ≠ r')
      (hdegr : M.degree r = 3) (hdegr' : M.degree r' = 3) (hadj : M.bondGraph.Adj r r')
      (K : Finset β) (hKsub : K ⊆ M.removedBonds {r, r'})
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds {r, r'} \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ToyModelITrace ℓD ℓU (M.cutAtoms {r, r'})
        (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      ToyModelITrace ℓD ℓU M G ({r, r'} :: rest) G_final
  | cutMD343 (M : Molecule α β) (G : Graph α β) (r r' r'' : α)
      (hnotprop : ¬ M.IsProper (M.layerAtoms ℓD))
      (hno33 : ¬ M.HasAdjacentDegThree (M.layerAtoms ℓD))
      (hge3 : ∀ d ∈ M.layerAtoms ℓD, 3 ≤ M.degree d)
      (hr : r ∈ M.layerAtoms ℓD) (hr' : r' ∈ M.layerAtoms ℓD) (hr'' : r'' ∈ M.layerAtoms ℓD)
      (h12 : r ≠ r') (h23 : r' ≠ r'') (h13 : r ≠ r'')
      (hdegr : M.degree r = 3) (hdegr' : M.degree r' = 4) (hdegr'' : M.degree r'' = 3)
      (hadj1 : M.bondGraph.Adj r r') (hadj2 : M.bondGraph.Adj r' r'')
      (K₁ : Finset β) (hK₁sub : K₁ ⊆ M.removedBonds {r})
      (hK₁disj : Disjoint E(G) (K₁ : Set β))
      (hK₁forest : (augmentGraph G M (K₁ : Set β) hK₁disj).IsForest)
      (hK₁max : ∀ e ∈ M.removedBonds {r} \ K₁,
        ∀ hK₁ins : Disjoint E(G) ((insert e K₁ : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K₁ : Finset β) : Set β) hK₁ins).IsForest)
      (K₂ : Finset β) (hK₂sub : K₂ ⊆ (M.cutAtoms {r}).removedBonds {r', r''})
      (hK₂disj : Disjoint E(augmentGraph G M (K₁ : Set β) hK₁disj) (K₂ : Set β))
      (hK₂forest : (augmentGraph (augmentGraph G M (K₁ : Set β) hK₁disj) (M.cutAtoms {r})
        (K₂ : Set β) hK₂disj).IsForest)
      (hK₂max : ∀ e ∈ (M.cutAtoms {r}).removedBonds {r', r''} \ K₂,
        ∀ hK₂ins : Disjoint E(augmentGraph G M (K₁ : Set β) hK₁disj)
            ((insert e K₂ : Finset β) : Set β),
          ¬ (augmentGraph (augmentGraph G M (K₁ : Set β) hK₁disj) (M.cutAtoms {r})
            ((insert e K₂ : Finset β) : Set β) hK₂ins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ToyModelITrace ℓD ℓU ((M.cutAtoms {r}).cutAtoms {r', r''})
        (augmentGraph (augmentGraph G M (K₁ : Set β) hK₁disj) (M.cutAtoms {r})
          (K₂ : Set β) hK₂disj)
        rest G_final) :
      ToyModelITrace ℓD ℓU M G ({r} :: {r', r''} :: rest) G_final
  | cutMDLowDeg (M : Molecule α β) (G : Graph α β) (d : α)
      (hguard : ¬ M.IsProper (M.layerAtoms ℓD) ∨ M.layerAtoms ℓU = ∅)
      (hd : d ∈ M.layerAtoms ℓD) (hdeg : M.degree d ≤ 2)
      (K : Finset β) (hKsub : K ⊆ M.removedBonds {d})
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds {d} \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ToyModelITrace ℓD ℓU (M.cutAtoms {d})
        (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      ToyModelITrace ℓD ℓU M G ({d} :: rest) G_final
  | cutMD3 (M : Molecule α β) (G : Graph α β) (d : α)
      (hemptyU : M.layerAtoms ℓU = ∅) (hprop : M.IsProper (M.layerAtoms ℓD))
      (hd : d ∈ M.layerAtoms ℓD) (hdeg : M.degree d = 3)
      (K : Finset β) (hKsub : K ⊆ M.removedBonds {d})
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds {d} \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ToyModelITrace ℓD ℓU (M.cutAtoms {d})
        (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      ToyModelITrace ℓD ℓU M G ({d} :: rest) G_final

/-- Every `ToyModelITrace` yields an exhaustive `CuttingTrace`. -/
theorem ToyModelITrace.cuttingTrace {ℓD ℓU : ℕ} {M : Molecule α β} {G G_final : Graph α β}
    {steps : List (Finset α)} (ht : ToyModelITrace ℓD ℓU M G steps G_final) :
    CuttingTrace M G steps G_final ∧ (residualMolecule M steps).atoms = ∅ := by
  induction ht with
  | nil M G hempty => exact ⟨CuttingTrace.nil M G, hempty⟩
  | cutUMSingle _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ _ ih =>
    exact cuttingTrace_cons_and h1 h2 h3 h4 ih
  | cutUMPair3 _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ _ ih =>
    exact cuttingTrace_cons_and h1 h2 h3 h4 ih
  | cutUMPair43 _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ h5 h6 h7 h8 _ _ _ ih =>
    exact cuttingTrace_cons2_and h1 h2 h3 h4 h5 h6 h7 h8 ih
  | cutMD33 _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ _ ih =>
    exact cuttingTrace_cons_and h1 h2 h3 h4 ih
  | cutMD343 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ h5 h6 h7 h8 _ _ _ ih =>
    exact cuttingTrace_cons2_and h1 h2 h3 h4 h5 h6 h7 h8 ih
  | cutMDLowDeg _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ _ ih =>
    exact cuttingTrace_cons_and h1 h2 h3 h4 ih
  | cutMD3 _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ _ ih =>
    exact cuttingTrace_cons_and h1 h2 h3 h4 ih

/-- `Table 3` priority invariant (`\label{tab:submolecule-priority}`, `main.tex` lines 1960–1978)
for `ToyModelITrace`:
1. **Priority 1 (`{33}` in `M_D`)**: when `M_D` has all degrees `≥ 3` and contains an adjacent
   degree-3 pair, `steps` begins with a `{33}` pair cut `{r, r'}` in `M_D`.
2. **Priority 2 (`{343}` in `M_D`)**: when `M_D` is non-proper with all degrees `≥ 3` and no
   `{33}` pair, `steps` begins with a `{343} → {3} + {33}` cut `{r} :: {r', r''}` in `M_D`.
3. **Priority 3 (lowest `n ∈ M_U`)**: when `M_D` is proper and `M_U` is nonempty, `steps` begins
   by cutting a lowest atom `n ∈ M_U` (`{n}`, `{n, m}`, or `{m} :: {n}`).
4. **Priority 4 (`{3}` in `M_D`)**: when `M_D` is proper with all degrees `≥ 3`, `M_U = ∅`, and
   `M` is nonempty, `steps` begins with a singleton `{3}` cut `{d}` in `M_D`. -/
theorem ToyModelITrace.table3_priority {ℓD ℓU : ℕ} {M : Molecule α β} {G G_final : Graph α β}
    {steps : List (Finset α)} (ht : ToyModelITrace ℓD ℓU M G steps G_final) :
    ((M.HasAdjacentDegThree (M.layerAtoms ℓD) ∧ ∀ d ∈ M.layerAtoms ℓD, 3 ≤ M.degree d) →
      ∃ r ∈ M.layerAtoms ℓD, ∃ r' ∈ M.layerAtoms ℓD, r ≠ r' ∧ M.degree r = 3 ∧
        M.degree r' = 3 ∧ M.bondGraph.Adj r r' ∧ ∃ rest, steps = {r, r'} :: rest) ∧
    ((¬ M.IsProper (M.layerAtoms ℓD) ∧ ¬ M.HasAdjacentDegThree (M.layerAtoms ℓD) ∧
        ∀ d ∈ M.layerAtoms ℓD, 3 ≤ M.degree d) →
      ∃ r ∈ M.layerAtoms ℓD, ∃ r' ∈ M.layerAtoms ℓD, ∃ r'' ∈ M.layerAtoms ℓD,
        r ≠ r' ∧ r' ≠ r'' ∧ r ≠ r'' ∧
        M.degree r = 3 ∧ M.degree r' = 4 ∧ M.degree r'' = 3 ∧
        M.bondGraph.Adj r r' ∧ M.bondGraph.Adj r' r'' ∧
        ∃ rest, steps = {r} :: {r', r''} :: rest) ∧
    ((M.IsProper (M.layerAtoms ℓD) ∧ (M.layerAtoms ℓU).Nonempty) →
      ∃ n ∈ M.layerAtoms ℓU, (∀ x ∈ M.layerAtoms ℓU, ¬ M.parentDigraph.Adj x n) ∧
        ((∃ rest, steps = {n} :: rest) ∨
          ∃ m ∈ M.layerAtoms ℓD, M.degree m = 3 ∧ M.bondGraph.Adj n m ∧
            ((∃ rest, steps = {n, m} :: rest) ∨ (∃ rest, steps = {m} :: {n} :: rest)))) ∧
    ((M.IsProper (M.layerAtoms ℓD) ∧ M.layerAtoms ℓU = ∅ ∧ M.atoms.Nonempty ∧
        ∀ d ∈ M.layerAtoms ℓD, 3 ≤ M.degree d) →
      ∃ d ∈ M.layerAtoms ℓD, M.degree d = 3 ∧ ∃ rest, steps = {d} :: rest) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h33, hge3⟩
    cases ht with
    | nil _ _ hempty =>
      obtain ⟨r, hrD, -⟩ := h33
      exact False.elim (Finset.notMem_empty r (hempty ▸ M.layerAtoms_subset_atoms ℓD hrD))
    | cutUMSingle _ _ _ hprop => exact False.elim (M.not_hasAdjacentDegThree_of_isProper hprop h33)
    | cutUMPair3 _ _ _ _ hprop => exact False.elim (M.not_hasAdjacentDegThree_of_isProper hprop h33)
    | cutUMPair43 _ _ _ _ hprop =>
      exact False.elim (M.not_hasAdjacentDegThree_of_isProper hprop h33)
    | cutMD33 _ _ r r' _ hr hr' hrr' hdegr hdegr' hadj _ _ _ _ _ rest =>
      exact ⟨r, hr, r', hr', hrr', hdegr, hdegr', hadj, rest, rfl⟩
    | cutMD343 _ _ _ _ _ _ hno33 => exact False.elim (hno33 h33)
    | cutMDLowDeg _ _ d _ hd hdeg => have := hge3 d hd; omega
    | cutMD3 _ _ _ _ hprop => exact False.elim (M.not_hasAdjacentDegThree_of_isProper hprop h33)
  · rintro ⟨hnotprop, hno33, hge3⟩
    cases ht with
    | nil _ _ hempty =>
      have hemptyD : M.layerAtoms ℓD = ∅ :=
        Finset.subset_empty.mp (hempty ▸ M.layerAtoms_subset_atoms ℓD)
      refine False.elim (hnotprop ⟨?_, ?_, ?_⟩) <;> simp [hemptyD]
    | cutUMSingle _ _ _ hprop => exact False.elim (hnotprop hprop)
    | cutUMPair3 _ _ _ _ hprop => exact False.elim (hnotprop hprop)
    | cutUMPair43 _ _ _ _ hprop => exact False.elim (hnotprop hprop)
    | cutMD33 _ _ r r' _ hr hr' hrr' hdegr hdegr' hadj =>
      exact False.elim (hno33 ⟨r, hr, r', hr', hrr', hdegr, hdegr', hadj⟩)
    | cutMD343 _ _ r r' r'' _ _ _ hr hr' hr'' h12 h23 h13 hdr hdr' hdr'' hadj1 hadj2
        _ _ _ _ _ _ _ _ _ _ rest =>
      exact ⟨r, hr, r', hr', r'', hr'', h12, h23, h13, hdr, hdr', hdr'', hadj1, hadj2, rest, rfl⟩
    | cutMDLowDeg _ _ d _ hd hdeg => have := hge3 d hd; omega
    | cutMD3 _ _ _ _ hprop => exact False.elim (hnotprop hprop)
  · rintro ⟨hprop, hUne⟩
    cases ht with
    | nil _ _ hempty =>
      obtain ⟨u, huU⟩ := hUne
      exact False.elim (Finset.notMem_empty u (hempty ▸ M.layerAtoms_subset_atoms ℓU huU))
    | cutUMSingle _ _ n _ hn hlowest _ _ _ _ _ _ rest =>
      exact ⟨n, hn, hlowest, Or.inl ⟨rest, rfl⟩⟩
    | cutUMPair3 _ _ n m _ hn hlowest _ hm hdegm hadj _ _ _ _ _ rest =>
      exact ⟨n, hn, hlowest, Or.inr ⟨m, hm, hdegm, hadj, Or.inl ⟨rest, rfl⟩⟩⟩
    | cutUMPair43 _ _ n m _ hn hlowest _ hm hdegm hadj _ _ _ _ _ _ _ _ _ _ rest =>
      exact ⟨n, hn, hlowest, Or.inr ⟨m, hm, hdegm, hadj, Or.inr ⟨rest, rfl⟩⟩⟩
    | cutMD33 _ _ _ _ hnotprop => exact False.elim (hnotprop hprop)
    | cutMD343 _ _ _ _ _ hnotprop => exact False.elim (hnotprop hprop)
    | cutMDLowDeg _ _ _ hguard =>
      rcases hguard with hnotprop | hemptyU
      · exact False.elim (hnotprop hprop)
      · exact False.elim (Finset.nonempty_iff_ne_empty.mp hUne hemptyU)
    | cutMD3 _ _ _ hemptyU => exact False.elim (Finset.nonempty_iff_ne_empty.mp hUne hemptyU)
  · rintro ⟨hprop, hemptyU, hne, hge3⟩
    cases ht with
    | nil _ _ hempty => exact False.elim (Finset.nonempty_iff_ne_empty.mp hne hempty)
    | cutUMSingle _ _ n _ hn => exact False.elim (Finset.notMem_empty n (hemptyU ▸ hn))
    | cutUMPair3 _ _ n _ _ hn => exact False.elim (Finset.notMem_empty n (hemptyU ▸ hn))
    | cutUMPair43 _ _ n _ _ hn => exact False.elim (Finset.notMem_empty n (hemptyU ▸ hn))
    | cutMD33 _ _ _ _ hnotprop => exact False.elim (hnotprop hprop)
    | cutMD343 _ _ _ _ _ hnotprop => exact False.elim (hnotprop hprop)
    | cutMDLowDeg _ _ d _ hd hdeg => have := hge3 d hd; omega
    | cutMD3 _ _ d _ _ hd hdeg _ _ _ _ _ rest => exact ⟨d, hd, hdeg, rest, rfl⟩

/-- Exhaustive `ToyModelITrace` execution for any two-layer molecule `M` whose components meet
`M_U` or contain an atom of degree `< 4` (in particular any connected molecule with nonempty `M_U`,
and any `IsToyModelI` molecule with connected bond graph and nonempty `M_U`). -/
theorem ToyModelITrace.exists_exhaustive (M : Molecule α β) {ℓD ℓU : ℕ}
    (h2 : M.isTwoLayer ℓD ℓU) (hcomp : M.EveryComponentReachesUpperOrLtFour ℓU) :
    ∃ steps G_final,
      ToyModelITrace ℓD ℓU M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      CuttingTrace M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      (residualMolecule M steps).atoms = ∅ := by
  have hmain : ∀ k : ℕ, ∀ (pfx : List (Finset α)) (G : Graph α β),
      (residualMolecule M pfx).atoms.card ≤ k →
      G ≤s M.bondGraph → G.IsForest →
      Disjoint E(G) ((residualMolecule M pfx).bonds : Set β) →
      ∃ steps G_final, ToyModelITrace ℓD ℓU (residualMolecule M pfx) G steps G_final := by
    intro k
    induction k with
    | zero =>
      intro pfx G hk _ _ _
      exact ⟨[], G, ToyModelITrace.nil _ G
        (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk))⟩
    | succ k ih =>
      intro pfx G hk hGspan hGF hGdisj
      set M_cur := residualMolecule M pfx
      have hMle : M_cur.bondGraph ≤ M.bondGraph := residualMolecule_bondGraph_le M pfx
      by_cases hempty : M_cur.atoms = ∅
      · exact ⟨[], G, ToyModelITrace.nil M_cur G hempty⟩
      · have hne : M_cur.atoms.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
        by_cases hprop : M_cur.IsProper (M_cur.layerAtoms ℓD)
        · by_cases hUne : (M_cur.layerAtoms ℓU).Nonempty
          · obtain ⟨n, hnU, hlowest⟩ := M_cur.exists_lowest_in hUne
            have hnM : n ∈ M_cur.atoms := M_cur.layerAtoms_subset_atoms ℓU hnU
            by_cases hpair : ∃ m ∈ M_cur.layerAtoms ℓD, M_cur.degree m = 3 ∧ M_cur.bondGraph.Adj n m
            · obtain ⟨m, hmD, hdegm, hadj⟩ := hpair
              have hmM : m ∈ M_cur.atoms := M_cur.layerAtoms_subset_atoms ℓD hmD
              by_cases hdegn : M_cur.degree n = 4
              · obtain ⟨hK₁sub, ⟨hK₁disj, hK₁forest, hG₁span, hdisj₁, hM₁le⟩, hK₁max⟩ :=
                  greedyStep_params {m} hMle hGspan hGF hGdisj
                let K₁ := (stepExtensionMatroid G M_cur (M_cur.removedBonds {m})
                  (hGdisj.mono_right (Finset.coe_subset.mpr (M_cur.removedBonds_subset_bonds {m}))))
                  |>.greedyFinsetOn (M_cur.removedBonds {m}) (canonicalOrder _)
                let G₁ := augmentGraph G M_cur (K₁ : Set β) hK₁disj
                obtain ⟨hK₂sub, ⟨hK₂disj, hK₂forest, hG₂span, hdisj₂, _⟩, hK₂max⟩ :=
                  greedyStep_params (M₀ := M) {n} hM₁le hG₁span hK₁forest hdisj₁
                let K₂ := (stepExtensionMatroid G₁ (M_cur.cutAtoms {m})
                  ((M_cur.cutAtoms {m}).removedBonds {n})
                  (hdisj₁.mono_right (Finset.coe_subset.mpr
                    ((M_cur.cutAtoms {m}).removedBonds_subset_bonds {n}))))
                  |>.greedyFinsetOn ((M_cur.cutAtoms {m}).removedBonds {n}) (canonicalOrder _)
                let G₂ := augmentGraph G₁ (M_cur.cutAtoms {m}) (K₂ : Set β) hK₂disj
                have hres_eq : residualMolecule M (pfx ++ [{m}, {n}]) =
                    (M_cur.cutAtoms {m}).cutAtoms {n} := by
                  rw [residualMolecule_append, residualMolecule_cons, residualMolecule_cons,
                    residualMolecule_nil]
                have hcard' : (residualMolecule M (pfx ++ [{m}, {n}])).atoms.card ≤ k :=
                  hres_eq ▸ cutAtoms_double_card_le {m} {n} hk hmM (Finset.mem_singleton_self m)
                obtain ⟨rest, G_final, htail⟩ := ih (pfx ++ [{m}, {n}]) G₂ hcard' hG₂span hK₂forest
                  (hres_eq ▸ hdisj₂)
                rw [hres_eq] at htail
                exact ⟨{m} :: {n} :: rest, G_final,
                  ToyModelITrace.cutUMPair43 M_cur G n m hprop hnU hlowest hdegn hmD hdegm hadj
                    K₁ hK₁sub hK₁disj hK₁forest hK₁max
                    K₂ hK₂sub hK₂disj hK₂forest hK₂max rest G_final htail⟩
              · obtain ⟨hKsub, ⟨hKdisj, hKforest, hG'span, hdisj', _⟩, hKmax⟩ :=
                  greedyStep_params {n, m} hMle hGspan hGF hGdisj
                let K := (stepExtensionMatroid G M_cur (M_cur.removedBonds {n, m})
                  (hGdisj.mono_right
                    (Finset.coe_subset.mpr (M_cur.removedBonds_subset_bonds {n, m}))))
                  |>.greedyFinsetOn (M_cur.removedBonds {n, m}) (canonicalOrder _)
                let G' := augmentGraph G M_cur (K : Set β) hKdisj
                have hres_eq : residualMolecule M (pfx ++ [{n, m}]) = M_cur.cutAtoms {n, m} := by
                  rw [residualMolecule_append, residualMolecule_cons, residualMolecule_nil]
                have hcard' : (residualMolecule M (pfx ++ [{n, m}])).atoms.card ≤ k :=
                  hres_eq ▸ cutAtoms_atoms_card_le hk hnM (Finset.mem_insert_self n {m})
                obtain ⟨rest, G_final, htail⟩ := ih (pfx ++ [{n, m}]) G' hcard' hG'span hKforest
                  (hres_eq ▸ hdisj')
                rw [hres_eq] at htail
                exact ⟨{n, m} :: rest, G_final,
                  ToyModelITrace.cutUMPair3 M_cur G n m hprop hnU hlowest hdegn hmD hdegm hadj
                    K hKsub hKdisj hKforest hKmax rest G_final htail⟩
            · obtain ⟨hKsub, ⟨hKdisj, hKforest, hG'span, hdisj', _⟩, hKmax⟩ :=
                greedyStep_params {n} hMle hGspan hGF hGdisj
              let K := (stepExtensionMatroid G M_cur (M_cur.removedBonds {n})
                (hGdisj.mono_right (Finset.coe_subset.mpr (M_cur.removedBonds_subset_bonds {n}))))
                |>.greedyFinsetOn (M_cur.removedBonds {n}) (canonicalOrder _)
              let G' := augmentGraph G M_cur (K : Set β) hKdisj
              have hres_eq : residualMolecule M (pfx ++ [{n}]) = M_cur.cutAtoms {n} := by
                rw [residualMolecule_append, residualMolecule_cons, residualMolecule_nil]
              have hcard' : (residualMolecule M (pfx ++ [{n}])).atoms.card ≤ k := by
                rw [hres_eq, Molecule.cutAtoms_atoms,
                  Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hnM),
                  Finset.card_singleton]
                omega
              obtain ⟨rest, G_final, htail⟩ := ih (pfx ++ [{n}]) G' hcard' hG'span hKforest
                (hres_eq ▸ hdisj')
              rw [hres_eq] at htail
              exact ⟨{n} :: rest, G_final,
                ToyModelITrace.cutUMSingle M_cur G n hprop hnU hlowest hpair
                  K hKsub hKdisj hKforest hKmax rest G_final htail⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hUne
            by_cases hlow : ∃ d ∈ M_cur.layerAtoms ℓD, M_cur.degree d ≤ 2
            · obtain ⟨d, hdD, hdegd⟩ := hlow
              have hdM : d ∈ M_cur.atoms := M_cur.layerAtoms_subset_atoms ℓD hdD
              obtain ⟨hKsub, ⟨hKdisj, hKforest, hG'span, hdisj', _⟩, hKmax⟩ :=
                greedyStep_params {d} hMle hGspan hGF hGdisj
              let K := (stepExtensionMatroid G M_cur (M_cur.removedBonds {d})
                (hGdisj.mono_right (Finset.coe_subset.mpr (M_cur.removedBonds_subset_bonds {d}))))
                |>.greedyFinsetOn (M_cur.removedBonds {d}) (canonicalOrder _)
              let G' := augmentGraph G M_cur (K : Set β) hKdisj
              have hres_eq : residualMolecule M (pfx ++ [{d}]) = M_cur.cutAtoms {d} := by
                rw [residualMolecule_append, residualMolecule_cons, residualMolecule_nil]
              have hcard' : (residualMolecule M (pfx ++ [{d}])).atoms.card ≤ k := by
                rw [hres_eq, Molecule.cutAtoms_atoms,
                  Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hdM),
                  Finset.card_singleton]
                omega
              obtain ⟨rest, G_final, htail⟩ := ih (pfx ++ [{d}]) G' hcard' hG'span hKforest
                (hres_eq ▸ hdisj')
              rw [hres_eq] at htail
              exact ⟨{d} :: rest, G_final,
                ToyModelITrace.cutMDLowDeg M_cur G d (Or.inr hUne) hdD hdegd
                  K hKsub hKdisj hKforest hKmax rest G_final htail⟩
            · push Not at hlow
              obtain ⟨d, hdD, hdegle3⟩ :=
                exists_deg_le_three_of_residual_upper_empty M h2 hcomp pfx hUne hne
              have hdegle3' : M_cur.degree d ≤ 3 := hdegle3
              have hdge3 : 3 ≤ M_cur.degree d := by have := hlow d hdD; omega
              have hd3 : M_cur.degree d = 3 := by omega
              have hdM : d ∈ M_cur.atoms := M_cur.layerAtoms_subset_atoms ℓD hdD
              obtain ⟨hKsub, ⟨hKdisj, hKforest, hG'span, hdisj', _⟩, hKmax⟩ :=
                greedyStep_params {d} hMle hGspan hGF hGdisj
              let K := (stepExtensionMatroid G M_cur (M_cur.removedBonds {d})
                (hGdisj.mono_right (Finset.coe_subset.mpr (M_cur.removedBonds_subset_bonds {d}))))
                |>.greedyFinsetOn (M_cur.removedBonds {d}) (canonicalOrder _)
              let G' := augmentGraph G M_cur (K : Set β) hKdisj
              have hres_eq : residualMolecule M (pfx ++ [{d}]) = M_cur.cutAtoms {d} := by
                rw [residualMolecule_append, residualMolecule_cons, residualMolecule_nil]
              have hcard' : (residualMolecule M (pfx ++ [{d}])).atoms.card ≤ k := by
                rw [hres_eq, Molecule.cutAtoms_atoms,
                  Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hdM),
                  Finset.card_singleton]
                omega
              obtain ⟨rest, G_final, htail⟩ := ih (pfx ++ [{d}]) G' hcard' hG'span hKforest
                (hres_eq ▸ hdisj')
              rw [hres_eq] at htail
              exact ⟨{d} :: rest, G_final,
                ToyModelITrace.cutMD3 M_cur G d hUne hprop hdD hd3 K hKsub hKdisj hKforest hKmax
                  rest G_final htail⟩
        · by_cases hlow : ∃ d ∈ M_cur.layerAtoms ℓD, M_cur.degree d ≤ 2
          · obtain ⟨d, hdD, hdegd⟩ := hlow
            have hdM : d ∈ M_cur.atoms := M_cur.layerAtoms_subset_atoms ℓD hdD
            obtain ⟨hKsub, ⟨hKdisj, hKforest, hG'span, hdisj', _⟩, hKmax⟩ :=
              greedyStep_params {d} hMle hGspan hGF hGdisj
            let K := (stepExtensionMatroid G M_cur (M_cur.removedBonds {d})
              (hGdisj.mono_right (Finset.coe_subset.mpr (M_cur.removedBonds_subset_bonds {d}))))
              |>.greedyFinsetOn (M_cur.removedBonds {d}) (canonicalOrder _)
            let G' := augmentGraph G M_cur (K : Set β) hKdisj
            have hres_eq : residualMolecule M (pfx ++ [{d}]) = M_cur.cutAtoms {d} := by
              rw [residualMolecule_append, residualMolecule_cons, residualMolecule_nil]
            have hcard' : (residualMolecule M (pfx ++ [{d}])).atoms.card ≤ k := by
              rw [hres_eq, Molecule.cutAtoms_atoms,
                Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hdM),
                Finset.card_singleton]
              omega
            obtain ⟨rest, G_final, htail⟩ := ih (pfx ++ [{d}]) G' hcard' hG'span hKforest
              (hres_eq ▸ hdisj')
            rw [hres_eq] at htail
            exact ⟨{d} :: rest, G_final,
              ToyModelITrace.cutMDLowDeg M_cur G d (Or.inl hprop) hdD hdegd
                K hKsub hKdisj hKforest hKmax rest G_final htail⟩
          · push Not at hlow
            have hge3 : ∀ a ∈ M_cur.layerAtoms ℓD, 3 ≤ M_cur.degree a := fun a ha ↦ by
              have := hlow a ha; omega
            by_cases h33 : M_cur.HasAdjacentDegThree (M_cur.layerAtoms ℓD)
            · obtain ⟨r, hrD, r', hr'D, hrr', hdr, hdr', hadj⟩ := h33
              have hrM : r ∈ M_cur.atoms := M_cur.layerAtoms_subset_atoms ℓD hrD
              obtain ⟨hKsub, ⟨hKdisj, hKforest, hG'span, hdisj', _⟩, hKmax⟩ :=
                greedyStep_params {r, r'} hMle hGspan hGF hGdisj
              let K := (stepExtensionMatroid G M_cur (M_cur.removedBonds {r, r'})
                (hGdisj.mono_right
                  (Finset.coe_subset.mpr (M_cur.removedBonds_subset_bonds {r, r'}))))
                |>.greedyFinsetOn (M_cur.removedBonds {r, r'}) (canonicalOrder _)
              let G' := augmentGraph G M_cur (K : Set β) hKdisj
              have hres_eq : residualMolecule M (pfx ++ [{r, r'}]) = M_cur.cutAtoms {r, r'} := by
                rw [residualMolecule_append, residualMolecule_cons, residualMolecule_nil]
              have hcard' : (residualMolecule M (pfx ++ [{r, r'}])).atoms.card ≤ k :=
                hres_eq ▸ cutAtoms_atoms_card_le hk hrM (Finset.mem_insert_self r {r'})
              obtain ⟨rest, G_final, htail⟩ := ih (pfx ++ [{r, r'}]) G' hcard' hG'span hKforest
                (hres_eq ▸ hdisj')
              rw [hres_eq] at htail
              exact ⟨{r, r'} :: rest, G_final,
                ToyModelITrace.cutMD33 M_cur G r r' hprop hrD hr'D hrr' hdr hdr' hadj
                  K hKsub hKdisj hKforest hKmax rest G_final htail⟩
            · rcases M_cur.exists_pair_or_triple_of_not_isProper hprop hge3 with
                  hpair33 |
                  ⟨r, hrD, r', hr'D, r'', hr''D, h12, h23, h13, hdr, hdr', hdr'', hadj1, hadj2⟩
              · exact False.elim (h33 hpair33)
              · have hrM : r ∈ M_cur.atoms := M_cur.layerAtoms_subset_atoms ℓD hrD
                obtain ⟨hK₁sub, ⟨hK₁disj, hK₁forest, hG₁span, hdisj₁, hM₁le⟩, hK₁max⟩ :=
                  greedyStep_params {r} hMle hGspan hGF hGdisj
                let K₁ := (stepExtensionMatroid G M_cur (M_cur.removedBonds {r})
                  (hGdisj.mono_right (Finset.coe_subset.mpr (M_cur.removedBonds_subset_bonds {r}))))
                  |>.greedyFinsetOn (M_cur.removedBonds {r}) (canonicalOrder _)
                let G₁ := augmentGraph G M_cur (K₁ : Set β) hK₁disj
                obtain ⟨hK₂sub, ⟨hK₂disj, hK₂forest, hG₂span, hdisj₂, _⟩, hK₂max⟩ :=
                  greedyStep_params (M₀ := M) {r', r''} hM₁le hG₁span hK₁forest hdisj₁
                let K₂ := (stepExtensionMatroid G₁ (M_cur.cutAtoms {r})
                  ((M_cur.cutAtoms {r}).removedBonds {r', r''})
                  (hdisj₁.mono_right (Finset.coe_subset.mpr
                    ((M_cur.cutAtoms {r}).removedBonds_subset_bonds {r', r''}))))
                  |>.greedyFinsetOn ((M_cur.cutAtoms {r}).removedBonds {r', r''})
                    (canonicalOrder _)
                let G₂ := augmentGraph G₁ (M_cur.cutAtoms {r}) (K₂ : Set β) hK₂disj
                have hres_eq : residualMolecule M (pfx ++ [{r}, {r', r''}]) =
                    (M_cur.cutAtoms {r}).cutAtoms {r', r''} := by
                  rw [residualMolecule_append, residualMolecule_cons, residualMolecule_cons,
                    residualMolecule_nil]
                have hcard' : (residualMolecule M (pfx ++ [{r}, {r', r''}])).atoms.card ≤ k :=
                  hres_eq ▸ cutAtoms_double_card_le {r} {r', r''} hk hrM
                    (Finset.mem_singleton_self r)
                obtain ⟨rest, G_final, htail⟩ := ih (pfx ++ [{r}, {r', r''}]) G₂ hcard'
                  hG₂span hK₂forest (hres_eq ▸ hdisj₂)
                rw [hres_eq] at htail
                exact ⟨{r} :: {r', r''} :: rest, G_final,
                  ToyModelITrace.cutMD343 M_cur G r r' r'' hprop h33 hge3
                    hrD hr'D hr''D h12 h23 h13 hdr hdr' hdr'' hadj1 hadj2
                    K₁ hK₁sub hK₁disj hK₁forest hK₁max
                    K₂ hK₂sub hK₂disj hK₂forest hK₂max rest G_final htail⟩
  let G₀ := Graph.noEdge (M.atoms : Set α) β
  have hG0_span : G₀ ≤s M.bondGraph :=
    ⟨Graph.noEdge_le_iff.mpr (M.vertexSet_bondGraph ▸ Set.Subset.rfl),
      by rw [Graph.vertexSet_noEdge, M.vertexSet_bondGraph]⟩
  have hG0_F : G₀.IsForest := Graph.isForest_noEdge _
  have hG0_disj : Disjoint E(G₀) (M.bonds : Set β) := by
    rw [Graph.edgeSet_noEdge]; exact Set.empty_disjoint _
  obtain ⟨steps, G_final, ht⟩ := hmain M.atoms.card [] G₀ le_rfl hG0_span
    hG0_F (by simpa using hG0_disj)
  rw [residualMolecule_nil] at ht
  obtain ⟨hct, hempty⟩ := ht.cuttingTrace
  exact ⟨steps, G_final, ht, hct, hempty⟩

end ToyModelI

/-! ### Toy model I+ (`[DHM25a, Definition 11.13]`, `main.tex` lines 2802–2854) -/

section ToyModelIPlus

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Inner loop (Steps (3)–(4)) of Toy model I+ on a fixed descendant set `S₀ ⊆ M_U`:
if `M_D` becomes non-proper, repair `M_D` (`cutMD33`, `cutMD343`, or `cutMDLowDeg`); otherwise,
once `M.atoms ∩ S₀ = ∅` with `M_D` proper, exit (`done`), else choose a highest atom
`p ∈ M.atoms ∩ S₀` and cut `{p, q}` (`deg p ≠ 4`), `{q} :: {p}` (`deg p = 4`), or `{p}`. -/
inductive ToyModelIPlusBlockTrace (ℓD ℓU : ℕ) :
    Molecule α β → Finset α → Graph α β → List (Finset α) → Graph α β → Prop
  | done (M : Molecule α β) (S₀ : Finset α) (G : Graph α β)
      (hprop : M.IsProper (M.layerAtoms ℓD))
      (hdone : M.atoms ∩ S₀ = ∅) :
      ToyModelIPlusBlockTrace ℓD ℓU M S₀ G [] G
  | cutMD33 (M : Molecule α β) (S₀ : Finset α) (G : Graph α β) (r r' : α)
      (hnotprop : ¬ M.IsProper (M.layerAtoms ℓD))
      (hr : r ∈ M.layerAtoms ℓD) (hr' : r' ∈ M.layerAtoms ℓD) (hrr' : r ≠ r')
      (hdegr : M.degree r = 3) (hdegr' : M.degree r' = 3) (hadj : M.bondGraph.Adj r r')
      (K : Finset β) (hKsub : K ⊆ M.removedBonds {r, r'})
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds {r, r'} \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ToyModelIPlusBlockTrace ℓD ℓU (M.cutAtoms {r, r'}) S₀
        (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      ToyModelIPlusBlockTrace ℓD ℓU M S₀ G ({r, r'} :: rest) G_final
  | cutMD343 (M : Molecule α β) (S₀ : Finset α) (G : Graph α β) (r r' r'' : α)
      (hnotprop : ¬ M.IsProper (M.layerAtoms ℓD))
      (hno33 : ¬ M.HasAdjacentDegThree (M.layerAtoms ℓD))
      (hge3 : ∀ d ∈ M.layerAtoms ℓD, 3 ≤ M.degree d)
      (hr : r ∈ M.layerAtoms ℓD) (hr' : r' ∈ M.layerAtoms ℓD) (hr'' : r'' ∈ M.layerAtoms ℓD)
      (h12 : r ≠ r') (h23 : r' ≠ r'') (h13 : r ≠ r'')
      (hdegr : M.degree r = 3) (hdegr' : M.degree r' = 4) (hdegr'' : M.degree r'' = 3)
      (hadj1 : M.bondGraph.Adj r r') (hadj2 : M.bondGraph.Adj r' r'')
      (K₁ : Finset β) (hK₁sub : K₁ ⊆ M.removedBonds {r})
      (hK₁disj : Disjoint E(G) (K₁ : Set β))
      (hK₁forest : (augmentGraph G M (K₁ : Set β) hK₁disj).IsForest)
      (hK₁max : ∀ e ∈ M.removedBonds {r} \ K₁,
        ∀ hK₁ins : Disjoint E(G) ((insert e K₁ : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K₁ : Finset β) : Set β) hK₁ins).IsForest)
      (K₂ : Finset β) (hK₂sub : K₂ ⊆ (M.cutAtoms {r}).removedBonds {r', r''})
      (hK₂disj : Disjoint E(augmentGraph G M (K₁ : Set β) hK₁disj) (K₂ : Set β))
      (hK₂forest : (augmentGraph (augmentGraph G M (K₁ : Set β) hK₁disj) (M.cutAtoms {r})
        (K₂ : Set β) hK₂disj).IsForest)
      (hK₂max : ∀ e ∈ (M.cutAtoms {r}).removedBonds {r', r''} \ K₂,
        ∀ hK₂ins : Disjoint E(augmentGraph G M (K₁ : Set β) hK₁disj)
            ((insert e K₂ : Finset β) : Set β),
          ¬ (augmentGraph (augmentGraph G M (K₁ : Set β) hK₁disj) (M.cutAtoms {r})
            ((insert e K₂ : Finset β) : Set β) hK₂ins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ToyModelIPlusBlockTrace ℓD ℓU ((M.cutAtoms {r}).cutAtoms {r', r''}) S₀
        (augmentGraph (augmentGraph G M (K₁ : Set β) hK₁disj) (M.cutAtoms {r})
          (K₂ : Set β) hK₂disj)
        rest G_final) :
      ToyModelIPlusBlockTrace ℓD ℓU M S₀ G ({r} :: {r', r''} :: rest) G_final
  | cutMDLowDeg (M : Molecule α β) (S₀ : Finset α) (G : Graph α β) (d : α)
      (hnotprop : ¬ M.IsProper (M.layerAtoms ℓD))
      (hd : d ∈ M.layerAtoms ℓD) (hdeg : M.degree d ≤ 2)
      (K : Finset β) (hKsub : K ⊆ M.removedBonds {d})
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds {d} \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ToyModelIPlusBlockTrace ℓD ℓU (M.cutAtoms {d}) S₀
        (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      ToyModelIPlusBlockTrace ℓD ℓU M S₀ G ({d} :: rest) G_final
  | stepSingle (M : Molecule α β) (S₀ : Finset α) (G : Graph α β) (p : α)
      (hprop : M.IsProper (M.layerAtoms ℓD))
      (hp : p ∈ M.atoms ∩ S₀)
      (hhighest : ∀ x ∈ M.atoms ∩ S₀, ¬ M.parentDigraph.Adj p x)
      (hnot3 : ¬ ∃ q ∈ M.layerAtoms ℓD, M.degree q = 3 ∧ M.bondGraph.Adj p q)
      (K : Finset β) (hKsub : K ⊆ M.removedBonds {p})
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds {p} \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ToyModelIPlusBlockTrace ℓD ℓU (M.cutAtoms {p}) S₀
        (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      ToyModelIPlusBlockTrace ℓD ℓU M S₀ G ({p} :: rest) G_final
  | stepPair3 (M : Molecule α β) (S₀ : Finset α) (G : Graph α β) (p q : α)
      (hprop : M.IsProper (M.layerAtoms ℓD))
      (hp : p ∈ M.atoms ∩ S₀)
      (hhighest : ∀ x ∈ M.atoms ∩ S₀, ¬ M.parentDigraph.Adj p x)
      (hdeg_ne4 : M.degree p ≠ 4)
      (hq : q ∈ M.layerAtoms ℓD) (hdegq : M.degree q = 3) (hadj : M.bondGraph.Adj p q)
      (K : Finset β) (hKsub : K ⊆ M.removedBonds {p, q})
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds {p, q} \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ToyModelIPlusBlockTrace ℓD ℓU (M.cutAtoms {p, q}) S₀
        (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      ToyModelIPlusBlockTrace ℓD ℓU M S₀ G ({p, q} :: rest) G_final
  | stepPair43 (M : Molecule α β) (S₀ : Finset α) (G : Graph α β) (p q : α)
      (hprop : M.IsProper (M.layerAtoms ℓD))
      (hp : p ∈ M.atoms ∩ S₀)
      (hhighest : ∀ x ∈ M.atoms ∩ S₀, ¬ M.parentDigraph.Adj p x)
      (hdegp : M.degree p = 4)
      (hq : q ∈ M.layerAtoms ℓD) (hdegq : M.degree q = 3) (hadj : M.bondGraph.Adj p q)
      (K₁ : Finset β) (hK₁sub : K₁ ⊆ M.removedBonds {q})
      (hK₁disj : Disjoint E(G) (K₁ : Set β))
      (hK₁forest : (augmentGraph G M (K₁ : Set β) hK₁disj).IsForest)
      (hK₁max : ∀ e ∈ M.removedBonds {q} \ K₁,
        ∀ hK₁ins : Disjoint E(G) ((insert e K₁ : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K₁ : Finset β) : Set β) hK₁ins).IsForest)
      (K₂ : Finset β) (hK₂sub : K₂ ⊆ (M.cutAtoms {q}).removedBonds {p})
      (hK₂disj : Disjoint E(augmentGraph G M (K₁ : Set β) hK₁disj) (K₂ : Set β))
      (hK₂forest : (augmentGraph (augmentGraph G M (K₁ : Set β) hK₁disj) (M.cutAtoms {q})
        (K₂ : Set β) hK₂disj).IsForest)
      (hK₂max : ∀ e ∈ (M.cutAtoms {q}).removedBonds {p} \ K₂,
        ∀ hK₂ins : Disjoint E(augmentGraph G M (K₁ : Set β) hK₁disj)
            ((insert e K₂ : Finset β) : Set β),
          ¬ (augmentGraph (augmentGraph G M (K₁ : Set β) hK₁disj) (M.cutAtoms {q})
            ((insert e K₂ : Finset β) : Set β) hK₂ins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ToyModelIPlusBlockTrace ℓD ℓU ((M.cutAtoms {q}).cutAtoms {p}) S₀
        (augmentGraph (augmentGraph G M (K₁ : Set β) hK₁disj) (M.cutAtoms {q})
          (K₂ : Set β) hK₂disj)
        rest G_final) :
      ToyModelIPlusBlockTrace ℓD ℓU M S₀ G ({q} :: {p} :: rest) G_final

/-- Full cutting trace for Toy model I+ (`main.tex` lines 2810–2853). -/
inductive ToyModelIPlusTrace (ℓD ℓU : ℕ) (X₀ : Finset α) :
    Molecule α β → Graph α β → List (Finset α) → Graph α β → Prop
  | nil (M : Molecule α β) (G : Graph α β) (hempty : M.atoms = ∅) :
      ToyModelIPlusTrace ℓD ℓU X₀ M G [] G
  | cutUMDegTwo (M : Molecule α β) (G : Graph α β) (n : α)
      (hprop : M.IsProper (M.layerAtoms ℓD))
      (hn : n ∈ M.layerAtoms ℓU) (hdeg : M.degree n = 2)
      (K : Finset β) (hKsub : K ⊆ M.removedBonds {n})
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds {n} \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ToyModelIPlusTrace ℓD ℓU X₀ (M.cutAtoms {n})
        (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      ToyModelIPlusTrace ℓD ℓU X₀ M G ({n} :: rest) G_final
  | cutBlock (M : Molecule α β) (G : Graph α β) (n : α)
      (hprop : M.IsProper (M.layerAtoms ℓD))
      (hno2 : ∀ a ∈ M.layerAtoms ℓU, M.degree a ≠ 2)
      (hn : n ∈ M.layerAtoms ℓU)
      (hchoice :
        ((n ∈ X₀ ∨ M.degree n = 3) ∧
          ∀ a ∈ M.layerAtoms ℓU, (a ∈ X₀ ∨ M.degree a = 3) →
            ¬ TransGen M.parentDigraph.Adj a n) ∨
        ((∀ a ∈ M.layerAtoms ℓU, a ∉ X₀ ∧ M.degree a ≠ 3) ∧
          ∀ a ∈ M.layerAtoms ℓU, ¬ TransGen M.parentDigraph.Adj a n))
      (steps_b rest : List (Finset α)) (G_mid G_final : Graph α β)
      (hblock : ToyModelIPlusBlockTrace ℓD ℓU M (M.descendantsIn (M.layerAtoms ℓU) n) G
        steps_b G_mid)
      (htail : ToyModelIPlusTrace ℓD ℓU X₀ (residualMolecule M steps_b) G_mid rest G_final) :
      ToyModelIPlusTrace ℓD ℓU X₀ M G (steps_b ++ rest) G_final
  | cutMD33 (M : Molecule α β) (G : Graph α β) (r r' : α)
      (hnotprop : ¬ M.IsProper (M.layerAtoms ℓD))
      (hr : r ∈ M.layerAtoms ℓD) (hr' : r' ∈ M.layerAtoms ℓD) (hrr' : r ≠ r')
      (hdegr : M.degree r = 3) (hdegr' : M.degree r' = 3) (hadj : M.bondGraph.Adj r r')
      (K : Finset β) (hKsub : K ⊆ M.removedBonds {r, r'})
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds {r, r'} \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ToyModelIPlusTrace ℓD ℓU X₀ (M.cutAtoms {r, r'})
        (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      ToyModelIPlusTrace ℓD ℓU X₀ M G ({r, r'} :: rest) G_final
  | cutMD343 (M : Molecule α β) (G : Graph α β) (r r' r'' : α)
      (hnotprop : ¬ M.IsProper (M.layerAtoms ℓD))
      (hno33 : ¬ M.HasAdjacentDegThree (M.layerAtoms ℓD))
      (hge3 : ∀ d ∈ M.layerAtoms ℓD, 3 ≤ M.degree d)
      (hr : r ∈ M.layerAtoms ℓD) (hr' : r' ∈ M.layerAtoms ℓD) (hr'' : r'' ∈ M.layerAtoms ℓD)
      (h12 : r ≠ r') (h23 : r' ≠ r'') (h13 : r ≠ r'')
      (hdegr : M.degree r = 3) (hdegr' : M.degree r' = 4) (hdegr'' : M.degree r'' = 3)
      (hadj1 : M.bondGraph.Adj r r') (hadj2 : M.bondGraph.Adj r' r'')
      (K₁ : Finset β) (hK₁sub : K₁ ⊆ M.removedBonds {r})
      (hK₁disj : Disjoint E(G) (K₁ : Set β))
      (hK₁forest : (augmentGraph G M (K₁ : Set β) hK₁disj).IsForest)
      (hK₁max : ∀ e ∈ M.removedBonds {r} \ K₁,
        ∀ hK₁ins : Disjoint E(G) ((insert e K₁ : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K₁ : Finset β) : Set β) hK₁ins).IsForest)
      (K₂ : Finset β) (hK₂sub : K₂ ⊆ (M.cutAtoms {r}).removedBonds {r', r''})
      (hK₂disj : Disjoint E(augmentGraph G M (K₁ : Set β) hK₁disj) (K₂ : Set β))
      (hK₂forest : (augmentGraph (augmentGraph G M (K₁ : Set β) hK₁disj) (M.cutAtoms {r})
        (K₂ : Set β) hK₂disj).IsForest)
      (hK₂max : ∀ e ∈ (M.cutAtoms {r}).removedBonds {r', r''} \ K₂,
        ∀ hK₂ins : Disjoint E(augmentGraph G M (K₁ : Set β) hK₁disj)
            ((insert e K₂ : Finset β) : Set β),
          ¬ (augmentGraph (augmentGraph G M (K₁ : Set β) hK₁disj) (M.cutAtoms {r})
            ((insert e K₂ : Finset β) : Set β) hK₂ins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ToyModelIPlusTrace ℓD ℓU X₀ ((M.cutAtoms {r}).cutAtoms {r', r''})
        (augmentGraph (augmentGraph G M (K₁ : Set β) hK₁disj) (M.cutAtoms {r})
          (K₂ : Set β) hK₂disj)
        rest G_final) :
      ToyModelIPlusTrace ℓD ℓU X₀ M G ({r} :: {r', r''} :: rest) G_final
  | cutMDLowDeg (M : Molecule α β) (G : Graph α β) (d : α)
      (hguard : ¬ M.IsProper (M.layerAtoms ℓD) ∨ M.layerAtoms ℓU = ∅)
      (hd : d ∈ M.layerAtoms ℓD) (hdeg : M.degree d ≤ 2)
      (K : Finset β) (hKsub : K ⊆ M.removedBonds {d})
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds {d} \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ToyModelIPlusTrace ℓD ℓU X₀ (M.cutAtoms {d})
        (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      ToyModelIPlusTrace ℓD ℓU X₀ M G ({d} :: rest) G_final
  | cutMD3 (M : Molecule α β) (G : Graph α β) (d : α)
      (hemptyU : M.layerAtoms ℓU = ∅) (hprop : M.IsProper (M.layerAtoms ℓD))
      (hd : d ∈ M.layerAtoms ℓD) (hdeg : M.degree d = 3)
      (K : Finset β) (hKsub : K ⊆ M.removedBonds {d})
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds {d} \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ToyModelIPlusTrace ℓD ℓU X₀ (M.cutAtoms {d})
        (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      ToyModelIPlusTrace ℓD ℓU X₀ M G ({d} :: rest) G_final

/-- Every `ToyModelIPlusBlockTrace` yields a valid `CuttingTrace` clearing `S₀` with `M_D`
restored to a proper submolecule. -/
theorem ToyModelIPlusBlockTrace.cuttingTrace {ℓD ℓU : ℕ} {M : Molecule α β} {S₀ : Finset α}
    {G G_final : Graph α β} {steps : List (Finset α)}
    (hb : ToyModelIPlusBlockTrace ℓD ℓU M S₀ G steps G_final) :
    CuttingTrace M G steps G_final ∧
      (residualMolecule M steps).atoms ∩ S₀ = ∅ ∧
      (residualMolecule M steps).IsProper ((residualMolecule M steps).layerAtoms ℓD) := by
  induction hb with
  | done M S₀ G hprop hdone => exact ⟨CuttingTrace.nil M G, hdone, hprop⟩
  | cutMD33 _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ _ ih =>
    exact cuttingTrace_cons_and h1 h2 h3 h4 ih
  | cutMD343 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ h5 h6 h7 h8 _ _ _ ih =>
    exact cuttingTrace_cons2_and h1 h2 h3 h4 h5 h6 h7 h8 ih
  | cutMDLowDeg _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ _ ih =>
    exact cuttingTrace_cons_and h1 h2 h3 h4 ih
  | stepSingle _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ _ ih =>
    exact cuttingTrace_cons_and h1 h2 h3 h4 ih
  | stepPair3 _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ _ ih =>
    exact cuttingTrace_cons_and h1 h2 h3 h4 ih
  | stepPair43 _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ h5 h6 h7 h8 _ _ _ ih =>
    exact cuttingTrace_cons2_and h1 h2 h3 h4 h5 h6 h7 h8 ih

/-- Every `ToyModelIPlusTrace` yields an exhaustive `CuttingTrace`. -/
theorem ToyModelIPlusTrace.cuttingTrace {ℓD ℓU : ℕ} {X₀ : Finset α} {M : Molecule α β}
    {G G_final : Graph α β} {steps : List (Finset α)}
    (ht : ToyModelIPlusTrace ℓD ℓU X₀ M G steps G_final) :
    CuttingTrace M G steps G_final ∧ (residualMolecule M steps).atoms = ∅ := by
  induction ht with
  | nil M G hempty => exact ⟨CuttingTrace.nil M G, hempty⟩
  | cutUMDegTwo _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ _ ih =>
    exact cuttingTrace_cons_and h1 h2 h3 h4 ih
  | cutBlock _ _ _ _ _ _ _ _ _ _ _ hblock _ ih =>
    rw [residualMolecule_append]
    exact ⟨cuttingTrace_append hblock.cuttingTrace.1 ih.1, ih.2⟩
  | cutMD33 _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ _ ih =>
    exact cuttingTrace_cons_and h1 h2 h3 h4 ih
  | cutMD343 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ h5 h6 h7 h8 _ _ _ ih =>
    exact cuttingTrace_cons2_and h1 h2 h3 h4 h5 h6 h7 h8 ih
  | cutMDLowDeg _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ _ ih =>
    exact cuttingTrace_cons_and h1 h2 h3 h4 ih
  | cutMD3 _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ _ ih => exact cuttingTrace_cons_and h1 h2 h3 h4 ih

private lemma exists_toyModelIPlusBlockTrace (M₀ : Molecule α β) {ℓD ℓU : ℕ}
    (S₀ : Finset α) :
    ∀ k : ℕ, ∀ (M : Molecule α β) (G : Graph α β),
      M.atoms.card ≤ k → M.bondGraph ≤ M₀.bondGraph → G ≤s M₀.bondGraph →
      G.IsForest → Disjoint E(G) (M.bonds : Set β) →
      ∃ steps_b G_mid, ToyModelIPlusBlockTrace ℓD ℓU M S₀ G steps_b G_mid := by
  intro k
  induction k with
  | zero =>
    intro M G hk _ _ _ _
    have hempty : M.atoms = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    have hemptyD : M.layerAtoms ℓD = ∅ :=
      Finset.subset_empty.mp (hempty ▸ M.layerAtoms_subset_atoms ℓD)
    have hprop : M.IsProper (M.layerAtoms ℓD) := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [hemptyD]
    exact ⟨[], G, ToyModelIPlusBlockTrace.done M S₀ G hprop (by rw [hempty, Finset.empty_inter])⟩
  | succ k ih =>
    intro M G hk hMle hGspan hGF hGdisj
    by_cases hprop : M.IsProper (M.layerAtoms ℓD)
    · by_cases hdone : M.atoms ∩ S₀ = ∅
      · exact ⟨[], G, ToyModelIPlusBlockTrace.done M S₀ G hprop hdone⟩
      · have hneS : (M.atoms ∩ S₀).Nonempty := Finset.nonempty_iff_ne_empty.mpr hdone
        obtain ⟨p, hpS, hhighest⟩ := M.exists_highest_in hneS
        have hpM : p ∈ M.atoms := (Finset.mem_inter.mp hpS).1
        by_cases hpair : ∃ q ∈ M.layerAtoms ℓD, M.degree q = 3 ∧ M.bondGraph.Adj p q
        · obtain ⟨q, hqD, hdegq, hadj⟩ := hpair
          have hqM : q ∈ M.atoms := M.layerAtoms_subset_atoms ℓD hqD
          by_cases hdegp : M.degree p = 4
          · obtain ⟨hK₁sub, ⟨hK₁disj, hK₁forest, hG₁span, hdisj₁, hM₁le⟩, hK₁max⟩ :=
              greedyStep_params {q} hMle hGspan hGF hGdisj
            let K₁ := (stepExtensionMatroid G M (M.removedBonds {q})
              (hGdisj.mono_right (Finset.coe_subset.mpr (M.removedBonds_subset_bonds {q}))))
              |>.greedyFinsetOn (M.removedBonds {q}) (canonicalOrder _)
            let G₁ := augmentGraph G M (K₁ : Set β) hK₁disj
            obtain ⟨hK₂sub, ⟨hK₂disj, hK₂forest, hG₂span, hdisj₂, hM₂le⟩, hK₂max⟩ :=
              greedyStep_params (M₀ := M₀) {p} hM₁le hG₁span hK₁forest hdisj₁
            let K₂ := (stepExtensionMatroid G₁ (M.cutAtoms {q})
              ((M.cutAtoms {q}).removedBonds {p})
              (hdisj₁.mono_right (Finset.coe_subset.mpr
                ((M.cutAtoms {q}).removedBonds_subset_bonds {p}))))
              |>.greedyFinsetOn ((M.cutAtoms {q}).removedBonds {p}) (canonicalOrder _)
            let G₂ := augmentGraph G₁ (M.cutAtoms {q}) (K₂ : Set β) hK₂disj
            have hcard' : ((M.cutAtoms {q}).cutAtoms {p}).atoms.card ≤ k :=
              cutAtoms_double_card_le {q} {p} hk hqM (Finset.mem_singleton_self q)
            obtain ⟨rest, G_mid, htail⟩ := ih ((M.cutAtoms {q}).cutAtoms {p}) G₂ hcard'
              hM₂le hG₂span hK₂forest hdisj₂
            exact ⟨{q} :: {p} :: rest, G_mid,
              ToyModelIPlusBlockTrace.stepPair43 M S₀ G p q hprop hpS hhighest hdegp hqD hdegq
                hadj K₁ hK₁sub hK₁disj hK₁forest hK₁max
                K₂ hK₂sub hK₂disj hK₂forest hK₂max rest G_mid htail⟩
          · obtain ⟨hKsub, ⟨hKdisj, hKforest, hG'span, hdisj', hM'le⟩, hKmax⟩ :=
              greedyStep_params {p, q} hMle hGspan hGF hGdisj
            let K := (stepExtensionMatroid G M (M.removedBonds {p, q})
              (hGdisj.mono_right (Finset.coe_subset.mpr (M.removedBonds_subset_bonds {p, q}))))
              |>.greedyFinsetOn (M.removedBonds {p, q}) (canonicalOrder _)
            let G' := augmentGraph G M (K : Set β) hKdisj
            have hcard' : (M.cutAtoms {p, q}).atoms.card ≤ k :=
              cutAtoms_atoms_card_le hk hpM (Finset.mem_insert_self p {q})
            obtain ⟨rest, G_mid, htail⟩ := ih (M.cutAtoms {p, q}) G' hcard' hM'le hG'span
              hKforest hdisj'
            exact ⟨{p, q} :: rest, G_mid,
              ToyModelIPlusBlockTrace.stepPair3 M S₀ G p q hprop hpS hhighest hdegp hqD hdegq hadj
                K hKsub hKdisj hKforest hKmax rest G_mid htail⟩
        · obtain ⟨hKsub, ⟨hKdisj, hKforest, hG'span, hdisj', hM'le⟩, hKmax⟩ :=
            greedyStep_params {p} hMle hGspan hGF hGdisj
          let K := (stepExtensionMatroid G M (M.removedBonds {p})
            (hGdisj.mono_right (Finset.coe_subset.mpr (M.removedBonds_subset_bonds {p}))))
            |>.greedyFinsetOn (M.removedBonds {p}) (canonicalOrder _)
          let G' := augmentGraph G M (K : Set β) hKdisj
          have hcard' : (M.cutAtoms {p}).atoms.card ≤ k := by
            rw [Molecule.cutAtoms_atoms,
              Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hpM),
              Finset.card_singleton]
            omega
          obtain ⟨rest, G_mid, htail⟩ := ih (M.cutAtoms {p}) G' hcard' hM'le hG'span
            hKforest hdisj'
          exact ⟨{p} :: rest, G_mid,
            ToyModelIPlusBlockTrace.stepSingle M S₀ G p hprop hpS hhighest hpair
              K hKsub hKdisj hKforest hKmax rest G_mid htail⟩
    · by_cases hlow : ∃ d ∈ M.layerAtoms ℓD, M.degree d ≤ 2
      · obtain ⟨d, hdD, hdegd⟩ := hlow
        have hdM : d ∈ M.atoms := M.layerAtoms_subset_atoms ℓD hdD
        obtain ⟨hKsub, ⟨hKdisj, hKforest, hG'span, hdisj', hM'le⟩, hKmax⟩ :=
          greedyStep_params {d} hMle hGspan hGF hGdisj
        let K := (stepExtensionMatroid G M (M.removedBonds {d})
          (hGdisj.mono_right (Finset.coe_subset.mpr (M.removedBonds_subset_bonds {d}))))
          |>.greedyFinsetOn (M.removedBonds {d}) (canonicalOrder _)
        let G' := augmentGraph G M (K : Set β) hKdisj
        have hcard' : (M.cutAtoms {d}).atoms.card ≤ k := by
          rw [Molecule.cutAtoms_atoms,
            Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hdM),
            Finset.card_singleton]
          omega
        obtain ⟨rest, G_mid, htail⟩ := ih (M.cutAtoms {d}) G' hcard' hM'le hG'span
          hKforest hdisj'
        exact ⟨{d} :: rest, G_mid,
          ToyModelIPlusBlockTrace.cutMDLowDeg M S₀ G d hprop hdD hdegd
            K hKsub hKdisj hKforest hKmax rest G_mid htail⟩
      · push Not at hlow
        have hge3 : ∀ a ∈ M.layerAtoms ℓD, 3 ≤ M.degree a := fun a ha ↦ by
          have := hlow a ha; omega
        by_cases h33 : M.HasAdjacentDegThree (M.layerAtoms ℓD)
        · obtain ⟨r, hrD, r', hr'D, hrr', hdr, hdr', hadj⟩ := h33
          have hrM : r ∈ M.atoms := M.layerAtoms_subset_atoms ℓD hrD
          obtain ⟨hKsub, ⟨hKdisj, hKforest, hG'span, hdisj', hM'le⟩, hKmax⟩ :=
            greedyStep_params {r, r'} hMle hGspan hGF hGdisj
          let K := (stepExtensionMatroid G M (M.removedBonds {r, r'})
            (hGdisj.mono_right (Finset.coe_subset.mpr (M.removedBonds_subset_bonds {r, r'}))))
            |>.greedyFinsetOn (M.removedBonds {r, r'}) (canonicalOrder _)
          let G' := augmentGraph G M (K : Set β) hKdisj
          have hcard' : (M.cutAtoms {r, r'}).atoms.card ≤ k :=
            cutAtoms_atoms_card_le hk hrM (Finset.mem_insert_self r {r'})
          obtain ⟨rest, G_mid, htail⟩ := ih (M.cutAtoms {r, r'}) G' hcard' hM'le hG'span
            hKforest hdisj'
          exact ⟨{r, r'} :: rest, G_mid,
            ToyModelIPlusBlockTrace.cutMD33 M S₀ G r r' hprop hrD hr'D hrr' hdr hdr' hadj
              K hKsub hKdisj hKforest hKmax rest G_mid htail⟩
        · rcases M.exists_pair_or_triple_of_not_isProper hprop hge3 with
              hpair33 |
              ⟨r, hrD, r', hr'D, r'', hr''D, h12, h23, h13, hdr, hdr', hdr'', hadj1, hadj2⟩
          · exact False.elim (h33 hpair33)
          · have hrM : r ∈ M.atoms := M.layerAtoms_subset_atoms ℓD hrD
            obtain ⟨hK₁sub, ⟨hK₁disj, hK₁forest, hG₁span, hdisj₁, hM₁le⟩, hK₁max⟩ :=
              greedyStep_params {r} hMle hGspan hGF hGdisj
            let K₁ := (stepExtensionMatroid G M (M.removedBonds {r})
              (hGdisj.mono_right (Finset.coe_subset.mpr (M.removedBonds_subset_bonds {r}))))
              |>.greedyFinsetOn (M.removedBonds {r}) (canonicalOrder _)
            let G₁ := augmentGraph G M (K₁ : Set β) hK₁disj
            obtain ⟨hK₂sub, ⟨hK₂disj, hK₂forest, hG₂span, hdisj₂, hM₂le⟩, hK₂max⟩ :=
              greedyStep_params (M₀ := M₀) {r', r''} hM₁le hG₁span hK₁forest hdisj₁
            let K₂ := (stepExtensionMatroid G₁ (M.cutAtoms {r})
              ((M.cutAtoms {r}).removedBonds {r', r''})
              (hdisj₁.mono_right (Finset.coe_subset.mpr
                ((M.cutAtoms {r}).removedBonds_subset_bonds {r', r''}))))
              |>.greedyFinsetOn ((M.cutAtoms {r}).removedBonds {r', r''}) (canonicalOrder _)
            let G₂ := augmentGraph G₁ (M.cutAtoms {r}) (K₂ : Set β) hK₂disj
            have hcard' : ((M.cutAtoms {r}).cutAtoms {r', r''}).atoms.card ≤ k :=
              cutAtoms_double_card_le {r} {r', r''} hk hrM (Finset.mem_singleton_self r)
            obtain ⟨rest, G_mid, htail⟩ := ih ((M.cutAtoms {r}).cutAtoms {r', r''}) G₂ hcard'
              hM₂le hG₂span hK₂forest hdisj₂
            exact ⟨{r} :: {r', r''} :: rest, G_mid,
              ToyModelIPlusBlockTrace.cutMD343 M S₀ G r r' r'' hprop h33 hge3
                hrD hr'D hr''D h12 h23 h13 hdr hdr' hdr'' hadj1 hadj2
                K₁ hK₁sub hK₁disj hK₁forest hK₁max
                K₂ hK₂sub hK₂disj hK₂forest hK₂max rest G_mid htail⟩

/-- Exhaustive `ToyModelIPlusTrace` execution for any two-layer molecule `M` whose components
meet `M_U` or contain an atom of degree `< 4` (in particular any connected molecule with
nonempty `M_U`, and any `IsToyModelIPlusRegime` molecule satisfying that condition). -/
theorem ToyModelIPlusTrace.exists_exhaustive (M : Molecule α β) {ℓD ℓU : ℕ}
    (h2 : M.isTwoLayer ℓD ℓU) (hcomp : M.EveryComponentReachesUpperOrLtFour ℓU) :
    ∃ steps G_final,
      ToyModelIPlusTrace ℓD ℓU (M.connectingSet ℓD ℓU) M (Graph.noEdge (M.atoms : Set α) β)
        steps G_final ∧
      CuttingTrace M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      (residualMolecule M steps).atoms = ∅ := by
  let X₀ := M.connectingSet ℓD ℓU
  have hmain : ∀ k : ℕ, ∀ (pfx : List (Finset α)) (G : Graph α β),
      (residualMolecule M pfx).atoms.card ≤ k →
      G ≤s M.bondGraph → G.IsForest →
      Disjoint E(G) ((residualMolecule M pfx).bonds : Set β) →
      ∃ steps G_final, ToyModelIPlusTrace ℓD ℓU X₀ (residualMolecule M pfx) G steps G_final := by
    intro k
    induction k with
    | zero =>
      intro pfx G hk _ _ _
      exact ⟨[], G, ToyModelIPlusTrace.nil _ G
        (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk))⟩
    | succ k ih =>
      intro pfx G hk hGspan hGF hGdisj
      set M_cur := residualMolecule M pfx
      have hMle : M_cur.bondGraph ≤ M.bondGraph := residualMolecule_bondGraph_le M pfx
      by_cases hempty : M_cur.atoms = ∅
      · exact ⟨[], G, ToyModelIPlusTrace.nil M_cur G hempty⟩
      · have hne : M_cur.atoms.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
        by_cases hprop : M_cur.IsProper (M_cur.layerAtoms ℓD)
        · by_cases hdeg2U : ∃ n ∈ M_cur.layerAtoms ℓU, M_cur.degree n = 2
          · obtain ⟨n, hnU, hdegn⟩ := hdeg2U
            have hnM : n ∈ M_cur.atoms := M_cur.layerAtoms_subset_atoms ℓU hnU
            obtain ⟨hKsub, ⟨hKdisj, hKforest, hG'span, hdisj', _⟩, hKmax⟩ :=
              greedyStep_params {n} hMle hGspan hGF hGdisj
            let K := (stepExtensionMatroid G M_cur (M_cur.removedBonds {n})
              (hGdisj.mono_right (Finset.coe_subset.mpr (M_cur.removedBonds_subset_bonds {n}))))
              |>.greedyFinsetOn (M_cur.removedBonds {n}) (canonicalOrder _)
            let G' := augmentGraph G M_cur (K : Set β) hKdisj
            have hres_eq : residualMolecule M (pfx ++ [{n}]) = M_cur.cutAtoms {n} := by
              rw [residualMolecule_append, residualMolecule_cons, residualMolecule_nil]
            have hcard' : (residualMolecule M (pfx ++ [{n}])).atoms.card ≤ k := by
              rw [hres_eq, Molecule.cutAtoms_atoms,
                Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hnM),
                Finset.card_singleton]
              omega
            obtain ⟨rest, G_final, htail⟩ := ih (pfx ++ [{n}]) G' hcard' hG'span hKforest
              (hres_eq ▸ hdisj')
            rw [hres_eq] at htail
            exact ⟨{n} :: rest, G_final,
              ToyModelIPlusTrace.cutUMDegTwo M_cur G n hprop hnU hdegn
                K hKsub hKdisj hKforest hKmax rest G_final htail⟩
          · push Not at hdeg2U
            by_cases hUne : (M_cur.layerAtoms ℓU).Nonempty
            · have hchoice_ex : ∃ n ∈ M_cur.layerAtoms ℓU,
                  ((n ∈ X₀ ∨ M_cur.degree n = 3) ∧
                    ∀ a ∈ M_cur.layerAtoms ℓU, (a ∈ X₀ ∨ M_cur.degree a = 3) →
                      ¬ TransGen M_cur.parentDigraph.Adj a n) ∨
                  ((∀ a ∈ M_cur.layerAtoms ℓU, a ∉ X₀ ∧ M_cur.degree a ≠ 3) ∧
                    ∀ a ∈ M_cur.layerAtoms ℓU, ¬ TransGen M_cur.parentDigraph.Adj a n) := by
                classical
                let T := (M_cur.layerAtoms ℓU).filter (fun a ↦ a ∈ X₀ ∨ M_cur.degree a = 3)
                by_cases hTne : T.Nonempty
                · obtain ⟨n, hnT, hmin⟩ := M_cur.exists_minimal_transGen_in hTne
                  have hnT' : n ∈ M_cur.layerAtoms ℓU ∧ (n ∈ X₀ ∨ M_cur.degree n = 3) :=
                    Finset.mem_filter.mp hnT
                  exact ⟨n, hnT'.1, Or.inl ⟨hnT'.2, fun a haU haC ↦
                    hmin a (Finset.mem_filter.mpr ⟨haU, haC⟩)⟩⟩
                · rw [Finset.not_nonempty_iff_eq_empty] at hTne
                  obtain ⟨n, hnU, hmin⟩ := M_cur.exists_minimal_transGen_in hUne
                  refine ⟨n, hnU, Or.inr ⟨fun a haU ↦ ?_, hmin⟩⟩
                  by_contra hC
                  push Not at hC
                  have haT : a ∈ T := Finset.mem_filter.mpr ⟨haU, or_iff_not_imp_left.mpr hC⟩
                  rw [hTne] at haT
                  exact Finset.notMem_empty a haT
              obtain ⟨n, hnU, hchoice⟩ := hchoice_ex
              have hnM : n ∈ M_cur.atoms := M_cur.layerAtoms_subset_atoms ℓU hnU
              let S₀ := M_cur.descendantsIn (M_cur.layerAtoms ℓU) n
              obtain ⟨steps_b, G_mid, hblock⟩ :=
                exists_toyModelIPlusBlockTrace M (ℓD := ℓD) (ℓU := ℓU) S₀ M_cur.atoms.card
                  M_cur G le_rfl hMle hGspan hGF hGdisj
              obtain ⟨hct_b, hempty_S, -⟩ := hblock.cuttingTrace
              obtain ⟨hF_mid, hspan_mid, _, _⟩ := hct_b.invariant hMle hGspan hGF hGdisj
              obtain ⟨hdisj_mid, hatoms_mid, _⟩ := cuttingTrace_state_invariants hct_b hGdisj
              have hn_notin : n ∉ (residualMolecule M_cur steps_b).atoms := by
                intro hmem
                have hmem2 : n ∈ (residualMolecule M_cur steps_b).atoms ∩ S₀ :=
                  Finset.mem_inter.mpr ⟨hmem, Molecule.mem_descendantsIn_self hnU⟩
                rw [hempty_S] at hmem2
                exact Finset.notMem_empty n hmem2
              have hres_eq :
                  residualMolecule M (pfx ++ steps_b) = residualMolecule M_cur steps_b := by
                rw [residualMolecule_append]
              have hcard_mid : (residualMolecule M (pfx ++ steps_b)).atoms.card ≤ k := by
                rw [hres_eq]
                have hsub : (residualMolecule M_cur steps_b).atoms ⊆ M_cur.atoms.erase n :=
                  fun a ha ↦ Finset.mem_erase.mpr ⟨fun hEq ↦ hn_notin (hEq ▸ ha), hatoms_mid ha⟩
                have hle := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem hnM] at hle
                omega
              obtain ⟨rest, G_final, htail⟩ := ih (pfx ++ steps_b) G_mid hcard_mid hspan_mid hF_mid
                (hres_eq ▸ hdisj_mid)
              rw [hres_eq] at htail
              exact ⟨steps_b ++ rest, G_final,
                ToyModelIPlusTrace.cutBlock M_cur G n hprop hdeg2U hnU hchoice steps_b rest G_mid
                  G_final hblock htail⟩
            · rw [Finset.not_nonempty_iff_eq_empty] at hUne
              by_cases hlow : ∃ d ∈ M_cur.layerAtoms ℓD, M_cur.degree d ≤ 2
              · obtain ⟨d, hdD, hdegd⟩ := hlow
                have hdM : d ∈ M_cur.atoms := M_cur.layerAtoms_subset_atoms ℓD hdD
                obtain ⟨hKsub, ⟨hKdisj, hKforest, hG'span, hdisj', _⟩, hKmax⟩ :=
                  greedyStep_params {d} hMle hGspan hGF hGdisj
                let K := (stepExtensionMatroid G M_cur (M_cur.removedBonds {d})
                  (hGdisj.mono_right (Finset.coe_subset.mpr (M_cur.removedBonds_subset_bonds {d}))))
                  |>.greedyFinsetOn (M_cur.removedBonds {d}) (canonicalOrder _)
                let G' := augmentGraph G M_cur (K : Set β) hKdisj
                have hres_eq : residualMolecule M (pfx ++ [{d}]) = M_cur.cutAtoms {d} := by
                  rw [residualMolecule_append, residualMolecule_cons, residualMolecule_nil]
                have hcard' : (residualMolecule M (pfx ++ [{d}])).atoms.card ≤ k := by
                  rw [hres_eq, Molecule.cutAtoms_atoms,
                    Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hdM),
                    Finset.card_singleton]
                  omega
                obtain ⟨rest, G_final, htail⟩ := ih (pfx ++ [{d}]) G' hcard' hG'span hKforest
                  (hres_eq ▸ hdisj')
                rw [hres_eq] at htail
                exact ⟨{d} :: rest, G_final,
                  ToyModelIPlusTrace.cutMDLowDeg M_cur G d (Or.inr hUne) hdD hdegd
                    K hKsub hKdisj hKforest hKmax rest G_final htail⟩
              · push Not at hlow
                obtain ⟨d, hdD, hdegle3⟩ :=
                  exists_deg_le_three_of_residual_upper_empty M h2 hcomp pfx hUne hne
                have hdegle3' : M_cur.degree d ≤ 3 := hdegle3
                have hdge3 : 3 ≤ M_cur.degree d := by have := hlow d hdD; omega
                have hd3 : M_cur.degree d = 3 := by omega
                have hdM : d ∈ M_cur.atoms := M_cur.layerAtoms_subset_atoms ℓD hdD
                obtain ⟨hKsub, ⟨hKdisj, hKforest, hG'span, hdisj', _⟩, hKmax⟩ :=
                  greedyStep_params {d} hMle hGspan hGF hGdisj
                let K := (stepExtensionMatroid G M_cur (M_cur.removedBonds {d})
                  (hGdisj.mono_right (Finset.coe_subset.mpr (M_cur.removedBonds_subset_bonds {d}))))
                  |>.greedyFinsetOn (M_cur.removedBonds {d}) (canonicalOrder _)
                let G' := augmentGraph G M_cur (K : Set β) hKdisj
                have hres_eq : residualMolecule M (pfx ++ [{d}]) = M_cur.cutAtoms {d} := by
                  rw [residualMolecule_append, residualMolecule_cons, residualMolecule_nil]
                have hcard' : (residualMolecule M (pfx ++ [{d}])).atoms.card ≤ k := by
                  rw [hres_eq, Molecule.cutAtoms_atoms,
                    Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hdM),
                    Finset.card_singleton]
                  omega
                obtain ⟨rest, G_final, htail⟩ := ih (pfx ++ [{d}]) G' hcard' hG'span hKforest
                  (hres_eq ▸ hdisj')
                rw [hres_eq] at htail
                exact ⟨{d} :: rest, G_final,
                  ToyModelIPlusTrace.cutMD3 M_cur G d hUne hprop hdD hd3
                    K hKsub hKdisj hKforest hKmax rest G_final htail⟩
        · by_cases hlow : ∃ d ∈ M_cur.layerAtoms ℓD, M_cur.degree d ≤ 2
          · obtain ⟨d, hdD, hdegd⟩ := hlow
            have hdM : d ∈ M_cur.atoms := M_cur.layerAtoms_subset_atoms ℓD hdD
            obtain ⟨hKsub, ⟨hKdisj, hKforest, hG'span, hdisj', _⟩, hKmax⟩ :=
              greedyStep_params {d} hMle hGspan hGF hGdisj
            let K := (stepExtensionMatroid G M_cur (M_cur.removedBonds {d})
              (hGdisj.mono_right (Finset.coe_subset.mpr (M_cur.removedBonds_subset_bonds {d}))))
              |>.greedyFinsetOn (M_cur.removedBonds {d}) (canonicalOrder _)
            let G' := augmentGraph G M_cur (K : Set β) hKdisj
            have hres_eq : residualMolecule M (pfx ++ [{d}]) = M_cur.cutAtoms {d} := by
              rw [residualMolecule_append, residualMolecule_cons, residualMolecule_nil]
            have hcard' : (residualMolecule M (pfx ++ [{d}])).atoms.card ≤ k := by
              rw [hres_eq, Molecule.cutAtoms_atoms,
                Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hdM),
                Finset.card_singleton]
              omega
            obtain ⟨rest, G_final, htail⟩ := ih (pfx ++ [{d}]) G' hcard' hG'span hKforest
              (hres_eq ▸ hdisj')
            rw [hres_eq] at htail
            exact ⟨{d} :: rest, G_final,
              ToyModelIPlusTrace.cutMDLowDeg M_cur G d (Or.inl hprop) hdD hdegd
                K hKsub hKdisj hKforest hKmax rest G_final htail⟩
          · push Not at hlow
            have hge3 : ∀ a ∈ M_cur.layerAtoms ℓD, 3 ≤ M_cur.degree a := fun a ha ↦ by
              have := hlow a ha; omega
            by_cases h33 : M_cur.HasAdjacentDegThree (M_cur.layerAtoms ℓD)
            · obtain ⟨r, hrD, r', hr'D, hrr', hdr, hdr', hadj⟩ := h33
              have hrM : r ∈ M_cur.atoms := M_cur.layerAtoms_subset_atoms ℓD hrD
              obtain ⟨hKsub, ⟨hKdisj, hKforest, hG'span, hdisj', _⟩, hKmax⟩ :=
                greedyStep_params {r, r'} hMle hGspan hGF hGdisj
              let K := (stepExtensionMatroid G M_cur (M_cur.removedBonds {r, r'})
                (hGdisj.mono_right
                  (Finset.coe_subset.mpr (M_cur.removedBonds_subset_bonds {r, r'}))))
                |>.greedyFinsetOn (M_cur.removedBonds {r, r'}) (canonicalOrder _)
              let G' := augmentGraph G M_cur (K : Set β) hKdisj
              have hres_eq : residualMolecule M (pfx ++ [{r, r'}]) =
                  M_cur.cutAtoms {r, r'} := by
                rw [residualMolecule_append, residualMolecule_cons, residualMolecule_nil]
              have hcard' : (residualMolecule M (pfx ++ [{r, r'}])).atoms.card ≤ k :=
                hres_eq ▸ cutAtoms_atoms_card_le hk hrM (Finset.mem_insert_self r {r'})
              obtain ⟨rest, G_final, htail⟩ := ih (pfx ++ [{r, r'}]) G' hcard' hG'span hKforest
                (hres_eq ▸ hdisj')
              rw [hres_eq] at htail
              exact ⟨{r, r'} :: rest, G_final,
                ToyModelIPlusTrace.cutMD33 M_cur G r r' hprop hrD hr'D hrr' hdr hdr' hadj
                  K hKsub hKdisj hKforest hKmax rest G_final htail⟩
            · rcases M_cur.exists_pair_or_triple_of_not_isProper hprop hge3 with
                  hpair33 |
                  ⟨r, hrD, r', hr'D, r'', hr''D, h12, h23, h13, hdr, hdr', hdr'', hadj1, hadj2⟩
              · exact False.elim (h33 hpair33)
              · have hrM : r ∈ M_cur.atoms := M_cur.layerAtoms_subset_atoms ℓD hrD
                obtain ⟨hK₁sub, ⟨hK₁disj, hK₁forest, hG₁span, hdisj₁, hM₁le⟩, hK₁max⟩ :=
                  greedyStep_params {r} hMle hGspan hGF hGdisj
                let K₁ := (stepExtensionMatroid G M_cur (M_cur.removedBonds {r})
                  (hGdisj.mono_right
                    (Finset.coe_subset.mpr (M_cur.removedBonds_subset_bonds {r}))))
                  |>.greedyFinsetOn (M_cur.removedBonds {r}) (canonicalOrder _)
                let G₁ := augmentGraph G M_cur (K₁ : Set β) hK₁disj
                obtain ⟨hK₂sub, ⟨hK₂disj, hK₂forest, hG₂span, hdisj₂, _⟩, hK₂max⟩ :=
                  greedyStep_params (M₀ := M) {r', r''} hM₁le hG₁span hK₁forest hdisj₁
                let K₂ := (stepExtensionMatroid G₁ (M_cur.cutAtoms {r})
                  ((M_cur.cutAtoms {r}).removedBonds {r', r''})
                  (hdisj₁.mono_right (Finset.coe_subset.mpr
                    ((M_cur.cutAtoms {r}).removedBonds_subset_bonds {r', r''}))))
                  |>.greedyFinsetOn ((M_cur.cutAtoms {r}).removedBonds {r', r''})
                    (canonicalOrder _)
                let G₂ := augmentGraph G₁ (M_cur.cutAtoms {r}) (K₂ : Set β) hK₂disj
                have hres_eq : residualMolecule M (pfx ++ [{r}, {r', r''}]) =
                    (M_cur.cutAtoms {r}).cutAtoms {r', r''} := by
                  rw [residualMolecule_append, residualMolecule_cons, residualMolecule_cons,
                    residualMolecule_nil]
                have hcard' : (residualMolecule M (pfx ++ [{r}, {r', r''}])).atoms.card ≤ k :=
                  hres_eq ▸ cutAtoms_double_card_le {r} {r', r''} hk hrM
                    (Finset.mem_singleton_self r)
                obtain ⟨rest, G_final, htail⟩ := ih (pfx ++ [{r}, {r', r''}]) G₂ hcard'
                  hG₂span hK₂forest (hres_eq ▸ hdisj₂)
                rw [hres_eq] at htail
                exact ⟨{r} :: {r', r''} :: rest, G_final,
                  ToyModelIPlusTrace.cutMD343 M_cur G r r' r'' hprop h33 hge3
                    hrD hr'D hr''D h12 h23 h13 hdr hdr' hdr'' hadj1 hadj2
                    K₁ hK₁sub hK₁disj hK₁forest hK₁max
                    K₂ hK₂sub hK₂disj hK₂forest hK₂max rest G_final htail⟩
  let G₀ := Graph.noEdge (M.atoms : Set α) β
  have hG0_span : G₀ ≤s M.bondGraph :=
    ⟨Graph.noEdge_le_iff.mpr (M.vertexSet_bondGraph ▸ Set.Subset.rfl),
      by rw [Graph.vertexSet_noEdge, M.vertexSet_bondGraph]⟩
  have hG0_F : G₀.IsForest := Graph.isForest_noEdge _
  have hG0_disj : Disjoint E(G₀) (M.bonds : Set β) := by
    rw [Graph.edgeSet_noEdge]; exact Set.empty_disjoint _
  obtain ⟨steps, G_final, ht⟩ := hmain M.atoms.card [] G₀ le_rfl hG0_span
    hG0_F (by simpa using hG0_disj)
  rw [residualMolecule_nil] at ht
  obtain ⟨hct, hempty⟩ := ht.cuttingTrace
  exact ⟨steps, G_final, ht, hct, hempty⟩

end ToyModelIPlus

end Papers.arxiv_2609_38061
