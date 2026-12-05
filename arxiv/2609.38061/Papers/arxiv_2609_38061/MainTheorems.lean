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

public import Papers.arxiv_2609_38061.ToyModelITraces
public import Papers.arxiv_2609_38061.ToyModelIITraces

/-!
# Main Theorems: `main_proposition`, `main_theorem`, and `thm:Kruskal`

This module combines the cutting traces and Kruskal matroid-greedy equivalence into the headline
statements of Bruned–Clarisse (`arXiv:2609.38061v1`):

* `proposition_main_proposition`: `Proposition \ref{main_proposition}` (`main.tex` lines
  1323–1331) — maximal acyclic step extension and greedy optimality for every cutting step `S`,
  together with verification that every step of `UP`, `DOWN`, `3COMPUP`, and Toy models I, I+, II,
  and III forms a valid `CuttingTrace`.
* `main_theorem_toyModelI`, `main_theorem_toyModelIPlus`, `main_theorem_toyModelII`,
  `main_theorem_toyModelIII`, `main_theorem_toyModelIII_literal_connected`: individual
  spanning-forest, spanning-tree (when connected), Kruskal greedy base equivalence
  (`M.bondGraph.cycleMatroid.greedyFinsetOn`), and step-weight minimization theorems across all
  four toy models.
* `main_theorem_up`, `main_theorem_down`, `main_theorem_threeCompUp`: Kruskal spanning-forest /
  spanning-tree theorems for the `UP`, `DOWN`, and `3COMPUP` sub-algorithms.
* `main_theorem` & `theorem_kruskal`: unified `Theorem \ref{main_theorem}` (`main.tex` lines
  1311–1315) and `Theorem \ref{thm:Kruskal}` (`main.tex` lines 1768–1770) across all four toy
  model regimes.
* `table1_submolecule_classification`, `triple343_decomposes_to_normal_and_good`,
  `toyModelI_table3_priority`: `Table 1`, `{343} → {3} + {33}`, and `Table 3` priority theorems
  on `Molecule` and `ToyModelITrace`.

## Source correspondence

* Section 1, `Proposition \ref{main_proposition}` (`main.tex` lines 1323–1331):
  `proposition_main_proposition`.
* Section 1 & Section 3, `Theorem \ref{main_theorem}` & `Theorem \ref{thm:Kruskal}`
  (`main.tex` lines 1311–1315, 1768–1770): `main_theorem_toyModelI`,
  `main_theorem_toyModelIPlus`, `main_theorem_toyModelII`, `main_theorem_toyModelIII`,
  `main_theorem_toyModelIII_literal_connected`, `main_theorem`, `theorem_kruskal`.
* `Table 1`, `{343} → {3} + {33}` & `Table 3` (`main.tex` lines 1773–1807, 1882, 1960–1978):
  `table1_submolecule_classification`, `triple343_decomposes_to_normal_and_good`,
  `toyModelI_table3_priority`.

## Formalization Notes

* Toy model I Step (2) retains maximal acyclic bond subsets across both cut atoms `{n, m}`,
  Toy model I / I+ incorporate the repaired degree `≤ 2` step `cutMDLowDeg` in `M_D`, Toy model II
  uses the combinatorial regime `IsToyModelIIRegime` (`M_U` induces a forest) rather than the false
  literal inequality `#comp(X) > |X|`, and Toy model III covers both literal `#2-conn > |X|`
  molecules (`IsToyModelIIILiteral`) and multi-cross-bond two-layer molecules
  (`IsToyModelIIIRegime`) without fixed-end restrictions (see `Counterexamples.lean` and
  `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2609_38061

open Set Matroid
open scoped Graph Matroid

section SharedKruskalHelpers

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private lemma kruskal_bundle_of_cuttingTrace {M : Molecule α β} {steps : List (Finset α)}
    {G_final : Graph α β}
    (ht : CuttingTrace M (Graph.noEdge (M.atoms : Set α) β) steps G_final)
    (hempty : (residualMolecule M steps).atoms = ∅) :
    ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
      G_final.IsSpanningForest M.bondGraph ∧
      (M.bondGraph.Connected → G_final.IsSpanningTree M.bondGraph) ∧
      E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
      (∀ (w : ℕ → ℝ), Monotone w →
        ∀ c : β → ℝ,
          (∀ i, ∀ hlen : i < (stepRemovedBonds M steps).length,
            ∀ e ∈ (stepRemovedBonds M steps)[i], c e = w i) →
          Monotone (fun k ↦ c (σ k)) ∧
          ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
            ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e) :=
  ht.trace_eq_kruskalGreedy hempty

private lemma connected_kruskal_bundle_of_cuttingTrace {M : Molecule α β} {steps : List (Finset α)}
    {G_final : Graph α β}
    (ht : CuttingTrace M (Graph.noEdge (M.atoms : Set α) β) steps G_final)
    (hempty : (residualMolecule M steps).atoms = ∅)
    (hconn : M.bondGraph.Connected) :
    ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
      G_final.IsSpanningTree M.bondGraph ∧
      E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
      (∀ (w : ℕ → ℝ), Monotone w →
        ∀ c : β → ℝ,
          (∀ i, ∀ hlen : i < (stepRemovedBonds M steps).length,
            ∀ e ∈ (stepRemovedBonds M steps)[i], c e = w i) →
          Monotone (fun k ↦ c (σ k)) ∧
          ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
            ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e) := by
  obtain ⟨σ, _, htree, hgr, hopt⟩ := kruskal_bundle_of_cuttingTrace ht hempty
  exact ⟨σ, htree hconn, hgr, hopt⟩

end SharedKruskalHelpers

/-! ### `Proposition \ref{main_proposition}` -/

section MainPropositionStatement

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- **`Proposition \ref{main_proposition}`** (`main.tex` lines 1323–1331):
1. For any acyclic graph `G` whose vertex set contains `M.atoms` and whose edge set is disjoint
   from `M.bonds`, and any cutting step `S : Finset α`, one can greedily add a maximum-cardinality
   subset `K ⊆ M.removedBonds S` keeping `augmentGraph G M K` acyclic (`IsForest`), and this
   extension minimizes any greedy-monotone cost function over all maximal acyclic extensions.
2. Every execution trace of `UP`, `DOWN`, `3COMPUP`, and Toy models I, I+, II, and III realizes a
   stepwise `CuttingTrace` (adding a maximal acyclic extension at every cut step) that cuts all
   atoms of `M`. -/
theorem proposition_main_proposition :
    (∀ (G : Graph α β) (M : Molecule α β),
      G.IsForest → (M.atoms : Set α) ⊆ V(G) → Disjoint E(G) (M.bonds : Set β) →
      ∀ S : Finset α,
        ∃ K ⊆ M.removedBonds S, ∃ hK : Disjoint E(G) (K : Set β),
          (augmentGraph G M (K : Set β) hK).IsForest ∧
          (∀ K' ⊆ M.removedBonds S, ∀ hK' : Disjoint E(G) (K' : Set β),
            (augmentGraph G M (K' : Set β) hK').IsForest → K'.card ≤ K.card)) ∧
    (∀ (M : Molecule α β) (G G_final : Graph α β) (steps : List (Finset α)),
      UpTrace M G steps G_final →
      CuttingTrace M G steps G_final ∧ (residualMolecule M steps).atoms = ∅) ∧
    (∀ (M : Molecule α β) (G G_final : Graph α β) (steps : List (Finset α)),
      DownTrace M G steps G_final →
      CuttingTrace M G steps G_final ∧ (residualMolecule M steps).atoms = ∅) ∧
    (∀ (M : Molecule α β) (G G_final : Graph α β) (steps : List (Finset α)),
      ThreeCompUpTrace M G steps G_final → M.noTopFixedEnd →
      CuttingTrace M G steps G_final ∧ (residualMolecule M steps).atoms = ∅) ∧
    (∀ (ℓD ℓU : ℕ) (M : Molecule α β) (G G_final : Graph α β) (steps : List (Finset α)),
      ToyModelITrace ℓD ℓU M G steps G_final →
      CuttingTrace M G steps G_final ∧ (residualMolecule M steps).atoms = ∅) ∧
    (∀ (ℓD ℓU : ℕ) (X₀ : Finset α) (M : Molecule α β) (G G_final : Graph α β)
      (steps : List (Finset α)),
      ToyModelIPlusTrace ℓD ℓU X₀ M G steps G_final →
      CuttingTrace M G steps G_final ∧ (residualMolecule M steps).atoms = ∅) ∧
    (∀ (ℓD ℓU : ℕ) (M : Molecule α β) (G G_final : Graph α β) (steps : List (Finset α)),
      ToyModelIITrace ℓD ℓU M G steps G_final → M.isTwoLayer ℓD ℓU → M.noTopFixedEnd →
      CuttingTrace M G steps G_final ∧ (residualMolecule M steps).atoms = ∅) ∧
    (∀ (ℓD ℓU : ℕ) (M : Molecule α β) (G G_final : Graph α β) (steps : List (Finset α)),
      ToyModelIIITrace ℓD ℓU M G steps G_final →
      CuttingTrace M G steps G_final ∧ (residualMolecule M steps).atoms = ∅) :=
  ⟨fun _ _ hG hV hdisj S ↦ main_proposition_step hG hV hdisj S,
    fun _ _ _ _ hu ↦ hu.cuttingTrace,
    fun _ _ _ _ hd ↦ hd.cuttingTrace,
    fun _ _ _ _ ht hno ↦ ht.cuttingTrace hno,
    fun _ _ _ _ _ _ ht ↦ ht.cuttingTrace,
    fun _ _ _ _ _ _ _ ht ↦ ht.cuttingTrace,
    fun _ _ _ _ _ _ ht h2 hnoT ↦ ht.cuttingTrace h2 hnoT,
    fun _ _ _ _ _ _ ht ↦ ht.cuttingTrace⟩

end MainPropositionStatement

/-! ### Per-algorithm and per-toy-model Kruskal spanning theorems -/

section SubAlgorithmTheorems

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Kruskal spanning-forest / spanning-tree theorem for the `UP` cutting algorithm
(`[DHM25a, Definition 12.1]`, `main.tex` lines 4625–4653). -/
theorem main_theorem_up (M : Molecule α β) (hno : M.noTopFixedEnd) :
    ∃ steps G_final, ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
      UpTrace M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      G_final.IsSpanningForest M.bondGraph ∧
      (M.bondGraph.Connected → G_final.IsSpanningTree M.bondGraph) ∧
      E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
      (∀ (w : ℕ → ℝ), Monotone w →
        ∀ c : β → ℝ,
          (∀ i, ∀ hlen : i < (stepRemovedBonds M steps).length,
            ∀ e ∈ (stepRemovedBonds M steps)[i], c e = w i) →
          Monotone (fun k ↦ c (σ k)) ∧
          ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
            ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e) := by
  obtain ⟨steps, G_final, hu, hct, hempty⟩ := UpTrace.exists_exhaustive M hno
  obtain ⟨σ, hsf, htree, hgr, hopt⟩ := kruskal_bundle_of_cuttingTrace hct hempty
  exact ⟨steps, G_final, σ, hu, hsf, htree, hgr, hopt⟩

/-- Kruskal spanning-forest / spanning-tree theorem for the `DOWN` cutting algorithm
(`main.tex` line 5209). -/
theorem main_theorem_down (M : Molecule α β) (hnoBot : M.noBottomFixedEnd) :
    ∃ steps G_final, ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
      DownTrace M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      G_final.IsSpanningForest M.bondGraph ∧
      (M.bondGraph.Connected → G_final.IsSpanningTree M.bondGraph) ∧
      E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
      (∀ (w : ℕ → ℝ), Monotone w →
        ∀ c : β → ℝ,
          (∀ i, ∀ hlen : i < (stepRemovedBonds M steps).length,
            ∀ e ∈ (stepRemovedBonds M steps)[i], c e = w i) →
          Monotone (fun k ↦ c (σ k)) ∧
          ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
            ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e) := by
  obtain ⟨steps, G_final, hd, hct, hempty⟩ := DownTrace.exists_exhaustive M hnoBot
  obtain ⟨σ, hsf, htree, hgr, hopt⟩ := kruskal_bundle_of_cuttingTrace hct hempty
  exact ⟨steps, G_final, σ, hd, hsf, htree, hgr, hopt⟩

/-- Kruskal spanning-tree theorem for `3COMPUP` (`[DHM25a, Definition 11.17]`, `main.tex` lines
5205–5242). -/
theorem main_theorem_threeCompUp (M : Molecule α β)
    (hF : M.bondGraph.IsForest) (hnoTop : M.noTopFixedEnd) :
    ∃ steps G_final, ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
      ThreeCompUpTrace M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      G_final.IsSpanningForest M.bondGraph ∧
      (M.bondGraph.Connected → G_final.IsSpanningTree M.bondGraph) ∧
      E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
      (∀ (w : ℕ → ℝ), Monotone w →
        ∀ c : β → ℝ,
          (∀ i, ∀ hlen : i < (stepRemovedBonds M steps).length,
            ∀ e ∈ (stepRemovedBonds M steps)[i], c e = w i) →
          Monotone (fun k ↦ c (σ k)) ∧
          ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
            ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e) := by
  obtain ⟨steps, G_final, ht, hct, hempty⟩ := ThreeCompUpTrace.exists_exhaustive M hF hnoTop
  obtain ⟨σ, hsf, htree, hgr, hopt⟩ := kruskal_bundle_of_cuttingTrace hct hempty
  exact ⟨steps, G_final, σ, ht, hsf, htree, hgr, hopt⟩

end SubAlgorithmTheorems

section ToyModelTheorems

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- **Toy model I (`Theorem \ref{main_theorem}` / `Theorem \ref{thm:Kruskal}`)**:
any `IsToyModelI` molecule whose components reach `M_U` or contain an atom of degree `< 4` admits
an exhaustive `ToyModelITrace` yielding a Kruskal spanning forest (and spanning tree when
connected) minimizing monotone step weights. -/
theorem main_theorem_toyModelI (M : Molecule α β) {ℓD ℓU : ℕ}
    (hI : M.IsToyModelI ℓD ℓU) (hcomp : M.EveryComponentReachesUpperOrLtFour ℓU) :
    ∃ steps G_final, ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
      ToyModelITrace ℓD ℓU M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      G_final.IsSpanningForest M.bondGraph ∧
      (M.bondGraph.Connected → G_final.IsSpanningTree M.bondGraph) ∧
      E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
      (∀ (w : ℕ → ℝ), Monotone w →
        ∀ c : β → ℝ,
          (∀ i, ∀ hlen : i < (stepRemovedBonds M steps).length,
            ∀ e ∈ (stepRemovedBonds M steps)[i], c e = w i) →
          Monotone (fun k ↦ c (σ k)) ∧
          ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
            ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e) := by
  obtain ⟨steps, G_final, ht, hct, hempty⟩ := ToyModelITrace.exists_exhaustive M hI.1 hcomp
  obtain ⟨σ, hsf, htree, hgr, hopt⟩ := kruskal_bundle_of_cuttingTrace hct hempty
  exact ⟨steps, G_final, σ, ht, hsf, htree, hgr, hopt⟩

/-- Connected specialization of `main_theorem_toyModelI`: any connected `IsToyModelI` molecule
with nonempty `M_U` builds a Kruskal spanning tree `G_final.IsSpanningTree M.bondGraph`. -/
theorem main_theorem_toyModelI_connected (M : Molecule α β) {ℓD ℓU : ℕ}
    (hI : M.IsToyModelI ℓD ℓU) (hconn : M.bondGraph.Connected)
    (hUne : (M.layerAtoms ℓU).Nonempty) :
    ∃ steps G_final, ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
      ToyModelITrace ℓD ℓU M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      G_final.IsSpanningTree M.bondGraph ∧
      E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
      (∀ (w : ℕ → ℝ), Monotone w →
        ∀ c : β → ℝ,
          (∀ i, ∀ hlen : i < (stepRemovedBonds M steps).length,
            ∀ e ∈ (stepRemovedBonds M steps)[i], c e = w i) →
          Monotone (fun k ↦ c (σ k)) ∧
          ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
            ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e) := by
  obtain ⟨steps, G_final, ht, hct, hempty⟩ := ToyModelITrace.exists_exhaustive M hI.1
    (Molecule.everyComponentReachesUpperOrLtFour_of_connected hconn hUne)
  obtain ⟨σ, htree, hgr, hopt⟩ := connected_kruskal_bundle_of_cuttingTrace hct hempty hconn
  exact ⟨steps, G_final, σ, ht, htree, hgr, hopt⟩

/-- **Toy model I+ (`Theorem \ref{main_theorem}` / `Theorem \ref{thm:Kruskal}`)**:
any `IsToyModelIPlusRegime` molecule whose components reach `M_U` or contain an atom of degree `< 4`
admits an exhaustive `ToyModelIPlusTrace` yielding a Kruskal spanning forest (and spanning tree
when connected) minimizing monotone step weights. -/
theorem main_theorem_toyModelIPlus (M : Molecule α β) {ℓD ℓU : ℕ}
    (hIPlus : M.IsToyModelIPlusRegime ℓD ℓU) (hcomp : M.EveryComponentReachesUpperOrLtFour ℓU) :
    ∃ steps G_final, ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
      ToyModelIPlusTrace ℓD ℓU (M.connectingSet ℓD ℓU) M
        (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      G_final.IsSpanningForest M.bondGraph ∧
      (M.bondGraph.Connected → G_final.IsSpanningTree M.bondGraph) ∧
      E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
      (∀ (w : ℕ → ℝ), Monotone w →
        ∀ c : β → ℝ,
          (∀ i, ∀ hlen : i < (stepRemovedBonds M steps).length,
            ∀ e ∈ (stepRemovedBonds M steps)[i], c e = w i) →
          Monotone (fun k ↦ c (σ k)) ∧
          ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
            ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e) := by
  obtain ⟨steps, G_final, ht, hct, hempty⟩ :=
    ToyModelIPlusTrace.exists_exhaustive M hIPlus.1 hcomp
  obtain ⟨σ, hsf, htree, hgr, hopt⟩ := kruskal_bundle_of_cuttingTrace hct hempty
  exact ⟨steps, G_final, σ, ht, hsf, htree, hgr, hopt⟩

/-- Connected specialization of `main_theorem_toyModelIPlus`: any connected `IsToyModelIPlusRegime`
molecule with nonempty `M_U` builds a Kruskal spanning tree `G_final.IsSpanningTree M.bondGraph`. -/
theorem main_theorem_toyModelIPlus_connected (M : Molecule α β) {ℓD ℓU : ℕ}
    (hIPlus : M.IsToyModelIPlusRegime ℓD ℓU) (hconn : M.bondGraph.Connected)
    (hUne : (M.layerAtoms ℓU).Nonempty) :
    ∃ steps G_final, ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
      ToyModelIPlusTrace ℓD ℓU (M.connectingSet ℓD ℓU) M
        (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      G_final.IsSpanningTree M.bondGraph ∧
      E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
      (∀ (w : ℕ → ℝ), Monotone w →
        ∀ c : β → ℝ,
          (∀ i, ∀ hlen : i < (stepRemovedBonds M steps).length,
            ∀ e ∈ (stepRemovedBonds M steps)[i], c e = w i) →
          Monotone (fun k ↦ c (σ k)) ∧
          ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
            ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e) := by
  obtain ⟨steps, G_final, ht, hct, hempty⟩ := ToyModelIPlusTrace.exists_exhaustive M hIPlus.1
    (Molecule.everyComponentReachesUpperOrLtFour_of_connected hconn hUne)
  obtain ⟨σ, htree, hgr, hopt⟩ := connected_kruskal_bundle_of_cuttingTrace hct hempty hconn
  exact ⟨steps, G_final, σ, ht, htree, hgr, hopt⟩

/-- **Toy model II (`Theorem \ref{main_theorem}` / `Theorem \ref{thm:Kruskal}`)**:
any fixed-end-free `IsToyModelIIRegime` molecule (`M_U` induces a forest) admits an exhaustive
`ToyModelIITrace` (`DOWN` on `M_D` followed by `3COMPUP` on `M_U`) yielding a Kruskal spanning
forest (and spanning tree when connected) minimizing monotone step weights. -/
theorem main_theorem_toyModelII (M : Molecule α β) {ℓD ℓU : ℕ}
    (hII : M.IsToyModelIIRegime ℓD ℓU)
    (hnoTop : M.noTopFixedEnd) (hnoBot : M.noBottomFixedEnd) :
    ∃ steps G_final, ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
      ToyModelIITrace ℓD ℓU M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      G_final.IsSpanningForest M.bondGraph ∧
      (M.bondGraph.Connected → G_final.IsSpanningTree M.bondGraph) ∧
      E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
      (∀ (w : ℕ → ℝ), Monotone w →
        ∀ c : β → ℝ,
          (∀ i, ∀ hlen : i < (stepRemovedBonds M steps).length,
            ∀ e ∈ (stepRemovedBonds M steps)[i], c e = w i) →
          Monotone (fun k ↦ c (σ k)) ∧
          ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
            ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e) := by
  obtain ⟨steps, G_final, ht, hct, hempty⟩ :=
    ToyModelIITrace.exists_exhaustive M hII.1 hII.2.2 hnoTop hnoBot
  obtain ⟨σ, hsf, htree, hgr, hopt⟩ := kruskal_bundle_of_cuttingTrace hct hempty
  exact ⟨steps, G_final, σ, ht, hsf, htree, hgr, hopt⟩

/-- Connected specialization of `main_theorem_toyModelII`. -/
theorem main_theorem_toyModelII_connected (M : Molecule α β) {ℓD ℓU : ℕ}
    (hII : M.IsToyModelIIRegime ℓD ℓU) (hconn : M.bondGraph.Connected)
    (hnoTop : M.noTopFixedEnd) (hnoBot : M.noBottomFixedEnd) :
    ∃ steps G_final, ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
      ToyModelIITrace ℓD ℓU M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      G_final.IsSpanningTree M.bondGraph ∧
      E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
      (∀ (w : ℕ → ℝ), Monotone w →
        ∀ c : β → ℝ,
          (∀ i, ∀ hlen : i < (stepRemovedBonds M steps).length,
            ∀ e ∈ (stepRemovedBonds M steps)[i], c e = w i) →
          Monotone (fun k ↦ c (σ k)) ∧
          ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
            ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e) := by
  obtain ⟨steps, G_final, ht, hct, hempty⟩ :=
    ToyModelIITrace.exists_exhaustive M hII.1 hII.2.2 hnoTop hnoBot
  obtain ⟨σ, htree, hgr, hopt⟩ := connected_kruskal_bundle_of_cuttingTrace hct hempty hconn
  exact ⟨steps, G_final, σ, ht, htree, hgr, hopt⟩

/-- **Toy model III (`Theorem \ref{main_theorem}` / `Theorem \ref{thm:Kruskal}`)**:
any `IsToyModelIIIRegime` molecule admits an exhaustive `ToyModelIIITrace` (`Z_n` blocks in `M_D`
paired with degree-3 parents in `M_U`, followed by `UP` on `M_U`) yielding a Kruskal spanning
forest (and spanning tree when connected) minimizing monotone step weights. -/
theorem main_theorem_toyModelIII (M : Molecule α β) {ℓD ℓU : ℕ}
    (hIII : M.IsToyModelIIIRegime ℓD ℓU) :
    ∃ steps G_final, ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
      ToyModelIIITrace ℓD ℓU M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      G_final.IsSpanningForest M.bondGraph ∧
      (M.bondGraph.Connected → G_final.IsSpanningTree M.bondGraph) ∧
      E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
      (∀ (w : ℕ → ℝ), Monotone w →
        ∀ c : β → ℝ,
          (∀ i, ∀ hlen : i < (stepRemovedBonds M steps).length,
            ∀ e ∈ (stepRemovedBonds M steps)[i], c e = w i) →
          Monotone (fun k ↦ c (σ k)) ∧
          ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
            ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e) := by
  obtain ⟨steps, G_final, ht, hct, hempty⟩ := ToyModelIIITrace.exists_exhaustive M hIII.1
  obtain ⟨σ, hsf, htree, hgr, hopt⟩ := kruskal_bundle_of_cuttingTrace hct hempty
  exact ⟨steps, G_final, σ, ht, hsf, htree, hgr, hopt⟩

/-- Connected specialization of `main_theorem_toyModelIII` (zero fixed-end assumptions). -/
theorem main_theorem_toyModelIII_connected (M : Molecule α β) {ℓD ℓU : ℕ}
    (hIII : M.IsToyModelIIIRegime ℓD ℓU) (hconn : M.bondGraph.Connected) :
    ∃ steps G_final, ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
      ToyModelIIITrace ℓD ℓU M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      G_final.IsSpanningTree M.bondGraph ∧
      E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
      (∀ (w : ℕ → ℝ), Monotone w →
        ∀ c : β → ℝ,
          (∀ i, ∀ hlen : i < (stepRemovedBonds M steps).length,
            ∀ e ∈ (stepRemovedBonds M steps)[i], c e = w i) →
          Monotone (fun k ↦ c (σ k)) ∧
          ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
            ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e) := by
  obtain ⟨steps, G_final, ht, hct, hempty⟩ := ToyModelIIITrace.exists_exhaustive M hIII.1
  obtain ⟨σ, htree, hgr, hopt⟩ := connected_kruskal_bundle_of_cuttingTrace hct hempty hconn
  exact ⟨steps, G_final, σ, ht, htree, hgr, hopt⟩

/-- Specialization of `main_theorem_toyModelIII_connected` to literal `#2-conn > |X|` molecules
(`IsToyModelIIILiteral`). -/
theorem main_theorem_toyModelIII_literal_connected (M : Molecule α β) {ℓD ℓU : ℕ}
    (hIII : M.IsToyModelIIILiteral ℓD ℓU) (hconn : M.bondGraph.Connected) :
    ∃ steps G_final, ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
      ToyModelIIITrace ℓD ℓU M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      G_final.IsSpanningTree M.bondGraph ∧
      E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
      (∀ (w : ℕ → ℝ), Monotone w →
        ∀ c : β → ℝ,
          (∀ i, ∀ hlen : i < (stepRemovedBonds M steps).length,
            ∀ e ∈ (stepRemovedBonds M steps)[i], c e = w i) →
          Monotone (fun k ↦ c (σ k)) ∧
          ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
            ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e) :=
  main_theorem_toyModelIII_connected M hIII.isToyModelIIIRegime hconn

end ToyModelTheorems

/-! ### Unified `Theorem \ref{main_theorem}` and `Theorem \ref{thm:Kruskal}` -/

section UnifiedMainTheorems

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- **`Theorem \ref{main_theorem}`** (`main.tex` lines 1311–1315):
For all four toy models (`IsToyModelI`, `IsToyModelIPlusRegime`, `IsToyModelIIRegime`,
`IsToyModelIIIRegime`, including `IsToyModelIIILiteral`), on any connected two-layer molecule `M`
with nonempty upper layer `M_U` (with `noTopFixedEnd` and `noBottomFixedEnd` scoped solely to the
Toy model II `DOWN` + `3COMPUP` branch, `main.tex` lines 4626, 5206, 5209), the cutting algorithm
builds a spanning tree `G_final.IsSpanningTree M.bondGraph` agreeing with
`M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ` in a Kruskal manner and minimizing monotone
step-weight costs over all spanning trees. -/
theorem main_theorem (M : Molecule α β) {ℓD ℓU : ℕ}
    (hconn : M.bondGraph.Connected) (hUne : (M.layerAtoms ℓU).Nonempty) :
    (M.IsToyModelI ℓD ℓU →
      ∃ steps G_final, ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
        ToyModelITrace ℓD ℓU M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
        G_final.IsSpanningTree M.bondGraph ∧
        E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
        (∀ (w : ℕ → ℝ), Monotone w →
          ∀ c : β → ℝ,
            (∀ i, ∀ hlen : i < (stepRemovedBonds M steps).length,
              ∀ e ∈ (stepRemovedBonds M steps)[i], c e = w i) →
            Monotone (fun k ↦ c (σ k)) ∧
            ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
              ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e)) ∧
    (M.IsToyModelIPlusRegime ℓD ℓU →
      ∃ steps G_final, ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
        ToyModelIPlusTrace ℓD ℓU (M.connectingSet ℓD ℓU) M
          (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
        G_final.IsSpanningTree M.bondGraph ∧
        E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
        (∀ (w : ℕ → ℝ), Monotone w →
          ∀ c : β → ℝ,
            (∀ i, ∀ hlen : i < (stepRemovedBonds M steps).length,
              ∀ e ∈ (stepRemovedBonds M steps)[i], c e = w i) →
            Monotone (fun k ↦ c (σ k)) ∧
            ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
              ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e)) ∧
    (M.IsToyModelIIRegime ℓD ℓU → M.noTopFixedEnd → M.noBottomFixedEnd →
      ∃ steps G_final, ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
        ToyModelIITrace ℓD ℓU M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
        G_final.IsSpanningTree M.bondGraph ∧
        E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
        (∀ (w : ℕ → ℝ), Monotone w →
          ∀ c : β → ℝ,
            (∀ i, ∀ hlen : i < (stepRemovedBonds M steps).length,
              ∀ e ∈ (stepRemovedBonds M steps)[i], c e = w i) →
            Monotone (fun k ↦ c (σ k)) ∧
            ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
              ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e)) ∧
    (M.IsToyModelIIIRegime ℓD ℓU →
      ∃ steps G_final, ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
        ToyModelIIITrace ℓD ℓU M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
        G_final.IsSpanningTree M.bondGraph ∧
        E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
        (∀ (w : ℕ → ℝ), Monotone w →
          ∀ c : β → ℝ,
            (∀ i, ∀ hlen : i < (stepRemovedBonds M steps).length,
              ∀ e ∈ (stepRemovedBonds M steps)[i], c e = w i) →
            Monotone (fun k ↦ c (σ k)) ∧
            ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
              ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e)) :=
  ⟨fun hI ↦ main_theorem_toyModelI_connected M hI hconn hUne,
    fun hIPlus ↦ main_theorem_toyModelIPlus_connected M hIPlus hconn hUne,
    fun hII hnoTop hnoBot ↦ main_theorem_toyModelII_connected M hII hconn hnoTop hnoBot,
    fun hIII ↦ main_theorem_toyModelIII_connected M hIII hconn⟩

private lemma kruskal_compat_bundle {M : Molecule α β} {steps : List (Finset α)}
    {G_final : Graph α β}
    (ht : CuttingTrace M (Graph.noEdge (M.atoms : Set α) β) steps G_final)
    (hempty : (residualMolecule M steps).atoms = ∅) (hconn : M.bondGraph.Connected) :
    G_final.IsSpanningTree M.bondGraph ∧
      ∀ c : β → ℝ,
        (∀ i j, i < j → ∀ hi : i < (stepRemovedBonds M steps).length,
          ∀ hj : j < (stepRemovedBonds M steps).length,
          ∀ e₁ ∈ (stepRemovedBonds M steps)[i],
          ∀ e₂ ∈ (stepRemovedBonds M steps)[j], c e₁ ≤ c e₂) →
        (∀ R ∈ stepRemovedBonds M steps,
          ∀ e₁ ∈ R, e₁ ∈ E(G_final) → ∀ e₂ ∈ R, e₂ ∉ E(G_final) → c e₁ ≤ c e₂) →
        ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
          E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
          ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
            ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e :=
  ⟨ht.isSpanningTree hempty hconn, fun c hmono hintra ↦
    ht.trace_min_weight_of_compatible hempty c hmono hintra⟩

/-- **`Theorem \ref{thm:Kruskal}`** (`main.tex` lines 1768–1770): exact Kruskal spanning-tree and
adaptive step-cost minimization form across all four `[DHM25a]` cutting definitions
(Definitions 11.4, 11.13, 11.17, 11.21), allowing arbitrary distinct edge costs inside each cut
step whenever retained bonds have cost at most rejected bonds in that step. -/
theorem theorem_kruskal (M : Molecule α β) {ℓD ℓU : ℕ}
    (hconn : M.bondGraph.Connected) (hUne : (M.layerAtoms ℓU).Nonempty) :
    (M.IsToyModelI ℓD ℓU →
      ∃ steps G_final,
        ToyModelITrace ℓD ℓU M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
        G_final.IsSpanningTree M.bondGraph ∧
        ∀ c : β → ℝ,
          (∀ i j, i < j → ∀ hi : i < (stepRemovedBonds M steps).length,
            ∀ hj : j < (stepRemovedBonds M steps).length,
            ∀ e₁ ∈ (stepRemovedBonds M steps)[i],
            ∀ e₂ ∈ (stepRemovedBonds M steps)[j], c e₁ ≤ c e₂) →
          (∀ R ∈ stepRemovedBonds M steps,
            ∀ e₁ ∈ R, e₁ ∈ E(G_final) → ∀ e₂ ∈ R, e₂ ∉ E(G_final) → c e₁ ≤ c e₂) →
          ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
            E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
            ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
              ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e) ∧
    (M.IsToyModelIPlusRegime ℓD ℓU →
      ∃ steps G_final,
        ToyModelIPlusTrace ℓD ℓU (M.connectingSet ℓD ℓU) M
          (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
        G_final.IsSpanningTree M.bondGraph ∧
        ∀ c : β → ℝ,
          (∀ i j, i < j → ∀ hi : i < (stepRemovedBonds M steps).length,
            ∀ hj : j < (stepRemovedBonds M steps).length,
            ∀ e₁ ∈ (stepRemovedBonds M steps)[i],
            ∀ e₂ ∈ (stepRemovedBonds M steps)[j], c e₁ ≤ c e₂) →
          (∀ R ∈ stepRemovedBonds M steps,
            ∀ e₁ ∈ R, e₁ ∈ E(G_final) → ∀ e₂ ∈ R, e₂ ∉ E(G_final) → c e₁ ≤ c e₂) →
          ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
            E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
            ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
              ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e) ∧
    (M.IsToyModelIIRegime ℓD ℓU → M.noTopFixedEnd → M.noBottomFixedEnd →
      ∃ steps G_final,
        ToyModelIITrace ℓD ℓU M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
        G_final.IsSpanningTree M.bondGraph ∧
        ∀ c : β → ℝ,
          (∀ i j, i < j → ∀ hi : i < (stepRemovedBonds M steps).length,
            ∀ hj : j < (stepRemovedBonds M steps).length,
            ∀ e₁ ∈ (stepRemovedBonds M steps)[i],
            ∀ e₂ ∈ (stepRemovedBonds M steps)[j], c e₁ ≤ c e₂) →
          (∀ R ∈ stepRemovedBonds M steps,
            ∀ e₁ ∈ R, e₁ ∈ E(G_final) → ∀ e₂ ∈ R, e₂ ∉ E(G_final) → c e₁ ≤ c e₂) →
          ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
            E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
            ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
              ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e) ∧
    (M.IsToyModelIIIRegime ℓD ℓU →
      ∃ steps G_final,
        ToyModelIIITrace ℓD ℓU M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
        G_final.IsSpanningTree M.bondGraph ∧
        ∀ c : β → ℝ,
          (∀ i j, i < j → ∀ hi : i < (stepRemovedBonds M steps).length,
            ∀ hj : j < (stepRemovedBonds M steps).length,
            ∀ e₁ ∈ (stepRemovedBonds M steps)[i],
            ∀ e₂ ∈ (stepRemovedBonds M steps)[j], c e₁ ≤ c e₂) →
          (∀ R ∈ stepRemovedBonds M steps,
            ∀ e₁ ∈ R, e₁ ∈ E(G_final) → ∀ e₂ ∈ R, e₂ ∉ E(G_final) → c e₁ ≤ c e₂) →
          ∃ σ : Fin M.bonds.card ≃ ↥M.bonds,
            E(G_final) = (M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ : Set β) ∧
            ∀ B : Finset β, M.bondGraph.cycleMatroid.IsBase (B : Set β) →
              ∑ e ∈ M.bondGraph.cycleMatroid.greedyFinsetOn M.bonds σ, c e ≤ ∑ e ∈ B, c e) := by
  refine ⟨fun hI ↦ ?_, fun hIPlus ↦ ?_, fun hII hnoTop hnoBot ↦ ?_, fun hIII ↦ ?_⟩
  · obtain ⟨steps, G_final, ht, hct, hempty⟩ := ToyModelITrace.exists_exhaustive M hI.1
      (Molecule.everyComponentReachesUpperOrLtFour_of_connected hconn hUne)
    obtain ⟨htree, hmin⟩ := kruskal_compat_bundle hct hempty hconn
    exact ⟨steps, G_final, ht, htree, hmin⟩
  · obtain ⟨steps, G_final, ht, hct, hempty⟩ := ToyModelIPlusTrace.exists_exhaustive M hIPlus.1
      (Molecule.everyComponentReachesUpperOrLtFour_of_connected hconn hUne)
    obtain ⟨htree, hmin⟩ := kruskal_compat_bundle hct hempty hconn
    exact ⟨steps, G_final, ht, htree, hmin⟩
  · obtain ⟨steps, G_final, ht, hct, hempty⟩ :=
      ToyModelIITrace.exists_exhaustive M hII.1 hII.2.2 hnoTop hnoBot
    obtain ⟨htree, hmin⟩ := kruskal_compat_bundle hct hempty hconn
    exact ⟨steps, G_final, ht, htree, hmin⟩
  · obtain ⟨steps, G_final, ht, hct, hempty⟩ := ToyModelIIITrace.exists_exhaustive M hIII.1
    obtain ⟨htree, hmin⟩ := kruskal_compat_bundle hct hempty hconn
    exact ⟨steps, G_final, ht, htree, hmin⟩

end UnifiedMainTheorems

/-! ### Submolecule classification (`Table 1`), `{343} → {3} + {33}`, and `Table 3` priority -/

section ClassificationAndPriority

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
/-- Summary of `Table 1` (`\label{tab:submolecule-classification}`, `main.tex` lines 1773–1807) on
genuine `Molecule` cuts and empty ends:
* singleton `{a}` cut as free is `.normal` when `M.degree a ≤ 3` (`{2}`, `{3}`) and `.bad` when
  `M.degree a = 4` (`{4}`);
* any `{33}` pair `a ≠ b ∈ M.atoms` has `1` fixed end on each `3`-atom (`2` total) and `.good`
  quality;
* any `{44}` pair linked by `≥ 2` parallel bonds has `.good` quality;
* an empty end `e` is `.good` iff it belongs to an initial link `p ∈ M.initialLinks` (and `.bad`
  otherwise). -/
theorem table1_submolecule_classification (M : Molecule α β) :
    (∀ a, M.degree a ≤ 3 → M.freeCutQuality {a} = .normal) ∧
    (∀ a, M.degree a = 4 → M.freeCutQuality {a} = .bad) ∧
    (∀ a ∈ M.atoms, ∀ b ∈ M.atoms, a ≠ b → M.degree a = 3 → M.degree b = 3 →
      M.bondGraph.Adj a b →
      (M.fixedEndsAt a).card = 1 ∧ (M.fixedEndsAt b).card = 1 ∧
        M.freeCutQuality {a, b} = .good) ∧
    (∀ a b, a ≠ b → M.degree a = 4 → M.degree b = 4 → M.bondGraph.Adj a b →
      2 ≤ (M.internalBonds {a, b}).card → M.freeCutQuality {a, b} = .good) ∧
    (∀ e, M.emptyEndQuality e = .good ↔ ∃ p ∈ M.initialLinks, p.1 = e ∨ p.2 = e) := by
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_, fun a ha b hb hab hda hdb hadj ↦
    M.freeCutQuality_pair33 ha hb hab hda hdb hadj,
    fun a b hab hda hdb hadj h2 ↦ M.freeCutQuality_pair44_of_doubleBond hab hda hdb hadj h2,
    fun e ↦ M.emptyEndQuality_eq_good_iff⟩
  · simp [M.freeCutQuality_singleton, ha]
  · simp [M.freeCutQuality_singleton, ha]

/-- Step (4) decomposition `{343} → {3} + {33}` (`main.tex` lines 1882–1892): when `r, r', r'' ∈
M.atoms` form a `{343}` chain (`deg r = 3`, `deg r' = 4`, `deg r'' = 3`, `Adj r' r''`,
`¬ Adj r r''`) with a single bond between `r` and `r'`, cutting `{r}` first is a `.normal` `{3}`
cut and leaves `{r', r''}` as a `.good` `{33}` pair in `M.cutAtoms {r}`. -/
theorem triple343_decomposes_to_normal_and_good (M : Molecule α β) {r r' r'' : α}
    (hr' : r' ∈ M.atoms) (hr'' : r'' ∈ M.atoms)
    (h12 : r ≠ r') (h23 : r' ≠ r'') (h13 : r ≠ r'')
    (hdr : M.degree r = 3) (hdr' : M.degree r' = 4) (hdr'' : M.degree r'' = 3)
    (hadj2 : M.bondGraph.Adj r' r'') (hnoadj13 : ¬ M.bondGraph.Adj r r'')
    (hsingle12 : (M.internalBonds {r, r'}).card = 1) :
    M.freeCutQuality {r} = .normal ∧
      (M.cutAtoms {r}).degree r' = 3 ∧
      (M.cutAtoms {r}).degree r'' = 3 ∧
      (M.cutAtoms {r}).bondGraph.Adj r' r'' ∧
      (M.cutAtoms {r}).freeCutQuality {r', r''} = .good := by
  have hnorm : M.freeCutQuality {r} = .normal := by simp [M.freeCutQuality_singleton, hdr]
  have hr'_sdiff : r' ∈ M.atoms \ {r} := Finset.mem_sdiff.mpr ⟨hr', by simp [h12.symm]⟩
  have hr''_sdiff : r'' ∈ M.atoms \ {r} := Finset.mem_sdiff.mpr ⟨hr'', by simp [h13.symm]⟩
  have hcross_r' : ((M.incidentEdges r').filter (fun e ↦
      (M.edgeChild e = some r' ∧ ∃ b ∈ ({r} : Finset α), M.edgeParent e = some b) ∨
      (M.edgeParent e = some r' ∧ ∃ b ∈ ({r} : Finset α), M.edgeChild e = some b))) =
      M.internalBonds {r, r'} := by
    ext e
    simp only [Finset.mem_filter, Molecule.mem_incidentEdges_iff, Finset.mem_singleton,
      exists_eq_left, Molecule.mem_internalBonds_iff, Molecule.mem_bonds_iff,
      Finset.mem_insert]
    constructor
    · rintro ⟨⟨he, _⟩, ⟨hc, hp⟩ | ⟨hp, hc⟩⟩
      · exact ⟨⟨he, by simp [hc], by simp [hp]⟩, ⟨r', Or.inr rfl, hc⟩, ⟨r, Or.inl rfl, hp⟩⟩
      · exact ⟨⟨he, by simp [hc], by simp [hp]⟩, ⟨r, Or.inl rfl, hc⟩, ⟨r', Or.inr rfl, hp⟩⟩
    · rintro ⟨⟨he, _, _⟩, ⟨x, hx, hc⟩, ⟨y, hy, hp⟩⟩
      rcases hx with hxr | hxr' <;> rcases hy with hyr | hyr'
      · exfalso
        rw [hxr] at hc; rw [hyr] at hp
        exact M.loopless_bondGraph.not_isLoopAt e r
          (Graph.isLink_self_iff.mpr (M.bondGraph_isLink_iff.mpr ⟨he, Or.inl ⟨hc, hp⟩⟩))
      · rw [hxr] at hc; rw [hyr'] at hp
        exact ⟨⟨he, Or.inr hp⟩, Or.inr ⟨hp, hc⟩⟩
      · rw [hxr'] at hc; rw [hyr] at hp
        exact ⟨⟨he, Or.inl hc⟩, Or.inl ⟨hc, hp⟩⟩
      · exfalso
        rw [hxr'] at hc; rw [hyr'] at hp
        exact M.loopless_bondGraph.not_isLoopAt e r'
          (Graph.isLink_self_iff.mpr (M.bondGraph_isLink_iff.mpr ⟨he, Or.inl ⟨hc, hp⟩⟩))
  have hdeg_r' : (M.cutAtoms {r}).degree r' = 3 := by
    have hadd := M.cutAtoms_degree_add_card_crossBonds hr'_sdiff
    rw [hcross_r', hsingle12, hdr'] at hadd
    omega
  have hcross_r'' : ((M.incidentEdges r'').filter (fun e ↦
      (M.edgeChild e = some r'' ∧ ∃ b ∈ ({r} : Finset α), M.edgeParent e = some b) ∨
      (M.edgeParent e = some r'' ∧ ∃ b ∈ ({r} : Finset α), M.edgeChild e = some b))) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    simp only [Finset.mem_filter, Molecule.mem_incidentEdges_iff, Finset.mem_singleton,
      exists_eq_left] at he
    rcases he.2 with ⟨hc, hp⟩ | ⟨hp, hc⟩
    · exact hnoadj13 ⟨e, M.bondGraph_isLink_iff.mpr ⟨he.1.1, Or.inr ⟨hc, hp⟩⟩⟩
    · exact hnoadj13 ⟨e, M.bondGraph_isLink_iff.mpr ⟨he.1.1, Or.inl ⟨hc, hp⟩⟩⟩
  have hdeg_r'' : (M.cutAtoms {r}).degree r'' = 3 := by
    have hadd := M.cutAtoms_degree_add_card_crossBonds hr''_sdiff
    rw [hcross_r'', Finset.card_empty, hdr''] at hadd
    omega
  have hadj2_cut : (M.cutAtoms {r}).bondGraph.Adj r' r'' := by
    obtain ⟨e, he⟩ := hadj2
    rw [M.cutAtoms_bondGraph_eq_deleteVerts]
    refine ⟨e, ?_⟩
    rw [Graph.deleteVerts_isLink]
    exact ⟨he, by simp [h12.symm], by simp [h13.symm]⟩
  have hr'_cut : r' ∈ (M.cutAtoms {r}).atoms := by rw [Molecule.cutAtoms_atoms]; exact hr'_sdiff
  have hr''_cut : r'' ∈ (M.cutAtoms {r}).atoms := by
    rw [Molecule.cutAtoms_atoms]; exact hr''_sdiff
  have hgood :=
    ((M.cutAtoms {r}).freeCutQuality_pair33 hr'_cut hr''_cut h23 hdeg_r' hdeg_r'' hadj2_cut).2.2
  exact ⟨hnorm, hdeg_r', hdeg_r'', hadj2_cut, hgood⟩

/-- `Table 3` priority hierarchy (`\label{tab:submolecule-priority}`, `main.tex` lines 1960–1978)
certified directly on `ToyModelITrace`: `{33}` in `M_D` (Priority 1) precedes `{343}` in `M_D`
(Priority 2), which precedes lowest-`M_U` cuts (Priority 3), which precedes `{3}` in `M_D`
(Priority 4). -/
theorem toyModelI_table3_priority {ℓD ℓU : ℕ} {M : Molecule α β} {G G_final : Graph α β}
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
      ∃ d ∈ M.layerAtoms ℓD, M.degree d = 3 ∧ ∃ rest, steps = {d} :: rest) :=
  ht.table3_priority

end ClassificationAndPriority

end Papers.arxiv_2609_38061
