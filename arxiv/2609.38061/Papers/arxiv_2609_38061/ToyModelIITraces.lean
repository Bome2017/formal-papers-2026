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
# Toy Model II and Toy Model III Cutting Algorithms

This module formalizes the complete cutting algorithms for Toy model II (`DOWN` on `M_D`
followed by `3COMPUP` on `M_U`, `[DHM25a, Definition 11.17]`, `main.tex` lines 4616–5310) and
Toy model III (`[DHM25a, Definition 11.21]`, `main.tex` lines 5922–6065), proving both soundness
(`cuttingTrace`) and exhaustive execution (`exists_exhaustive`).

## Main declarations

* `ToyModelIITrace`, `ToyModelIITrace.cuttingTrace`, `ToyModelIITrace.exists_exhaustive`: two-phase
  Toy model II cutting execution (`DOWN` on `M_D` followed by `3COMPUP` on the residual upper
  forest `M_U`).
* `ToyModelIIIBlockTrace`, `ToyModelIIITrace`, `ToyModelIIITrace.cuttingTrace`,
  `ToyModelIIITrace.exists_exhaustive`: Steps (1)–(4) of Toy model III (degree-2 `M_D` cuts,
  `Z_n` ancestor-block processing pairing `{m, p}` across `M_D` and `M_U` when both have
  degree `3`, and `UP` on residual `M_U`).

## Source correspondence

* Section 3.3 (`main.tex` lines 4616–5242): `ToyModelIITrace`, `ToyModelIITrace.cuttingTrace`,
  `ToyModelIITrace.exists_exhaustive`.
* Section 3.4 (`main.tex` lines 5922–5990): `ToyModelIIIBlockTrace`, `ToyModelIIITrace`,
  `ToyModelIIITrace.cuttingTrace`, `ToyModelIIITrace.exists_exhaustive`.

## Formalization Notes

* Toy model II (`main.tex` lines 1302, 4619) describes `#comp(X) ≫ |X|`, whereas
  `numComponentsX_le_card` shows `#comp(X) ≤ |X|` always holds; `ToyModelIITrace` operates under
  the actual combinatorial regime hypothesis `IsToyModelIIRegime` (`M_U` induces a forest).
* Toy model III (`main.tex` lines 5923–5926 vs 6068–6177): `ToyModelIIITrace` and its soundness /
  exhaustive-execution theorems require only `M.isTwoLayer ℓD ℓU` (zero fixed-end restrictions), so
  they apply both to literal `#2-conn > |X|` molecules (`IsToyModelIIILiteral`) and to multi-bond
  fixed-end-free two-layer molecules (`IsToyModelIIIRegime`, such as `typeIIIMolecule`).
-/

@[expose] public section

namespace Papers.arxiv_2609_38061

open Set Relation
open scoped Graph

section SharedHelpers

private lemma init_noEdge_invariants {α β : Type*} (M : Molecule α β) :
    Graph.noEdge (M.atoms : Set α) β ≤s M.bondGraph ∧
    (Graph.noEdge (M.atoms : Set α) β).IsForest ∧
    Disjoint E(Graph.noEdge (M.atoms : Set α) β) (M.bonds : Set β) :=
  ⟨⟨Graph.noEdge_le_iff.mpr (M.vertexSet_bondGraph ▸ Set.Subset.rfl),
      by rw [Graph.vertexSet_noEdge, M.vertexSet_bondGraph]⟩,
    Graph.isForest_noEdge _,
    by rw [Graph.edgeSet_noEdge]; exact Set.empty_disjoint _⟩

private noncomputable def canonicalOrder {β : Type*} (R : Finset β) :
    Fin R.card ≃ ↥R := by
  classical
  exact (finCongr (Fintype.card_coe R).symm).trans (Fintype.equivFin ↥R).symm

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private lemma residualMolecule_layer (M : Molecule α β) (steps : List (Finset α)) :
    (residualMolecule M steps).layer = M.layer := by
  induction steps generalizing M with
  | nil => rfl
  | cons S rest ih =>
    rw [residualMolecule_cons, ih (M.cutAtoms S), Molecule.cutAtoms_layer]

private lemma residualMolecule_isTwoLayer {M : Molecule α β} {ℓD ℓU : ℕ}
    (h2 : M.isTwoLayer ℓD ℓU) (steps : List (Finset α)) :
    (residualMolecule M steps).isTwoLayer ℓD ℓU := by
  refine ⟨h2.1, fun a ha ↦ ?_⟩
  rw [residualMolecule_layer]
  exact h2.2 a (residualMolecule_atoms_subset M steps ha)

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

private lemma cutAtoms_inter_card_le {M : Molecule α β} {Z₀ S : Finset α} {m : α} {k : ℕ}
    (hk : (M.atoms ∩ Z₀).card ≤ k + 1) (hm : m ∈ M.atoms ∩ Z₀) (hmS : m ∈ S) :
    ((M.cutAtoms S).atoms ∩ Z₀).card ≤ k := by
  have hsub : (M.cutAtoms S).atoms ∩ Z₀ ⊆ (M.atoms ∩ Z₀).erase m := by
    intro a ha
    rw [Molecule.cutAtoms_atoms, Finset.mem_inter, Finset.mem_sdiff] at ha
    exact Finset.mem_erase.mpr ⟨fun hEq ↦ ha.1.2 (hEq ▸ hmS), Finset.mem_inter.mpr ⟨ha.1.1, ha.2⟩⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hm] at hle
  omega

private lemma residual_after_down_eq_upper (M : Molecule α β) {ℓD ℓU : ℕ}
    (h2 : M.isTwoLayer ℓD ℓU) (steps_d : List (Finset α)) {G_sub_mid : Graph α β}
    (hd : DownTrace (M.cutSubmolecule (M.layerAtoms ℓD))
      (Graph.noEdge ((M.cutSubmolecule (M.layerAtoms ℓD)).atoms : Set α) β) steps_d G_sub_mid) :
    (∀ T ∈ steps_d, T ⊆ M.layerAtoms ℓD) ∧
      (residualMolecule M steps_d).atoms = M.layerAtoms ℓU := by
  have hd_empty : (residualMolecule (M.cutSubmolecule (M.layerAtoms ℓD)) steps_d).atoms = ∅ :=
    hd.cuttingTrace.2
  have hsteps : ∀ T ∈ steps_d, T ⊆ M.layerAtoms ℓD := fun T hT ↦
    (Molecule.downTrace_steps_subset hd T hT).trans
      (by rw [Molecule.cutSubmolecule_atoms]; exact Finset.inter_subset_right)
  have hsdiff := M.residualMolecule_atoms_eq_sdiff_of_exhaustive
    (M.layerAtoms ℓD) steps_d hsteps hd_empty
  refine ⟨hsteps, ?_⟩
  rw [hsdiff]
  ext a
  simp only [Finset.mem_sdiff, Molecule.mem_layerAtoms_iff]
  constructor
  · rintro ⟨haM, ha_notD⟩
    rcases h2.2 a haM with hU | hD
    · exact ⟨haM, hU⟩
    · exact False.elim (ha_notD ⟨haM, hD⟩)
  · rintro ⟨haM, hU⟩
    refine ⟨haM, fun ⟨_, hD⟩ ↦ ?_⟩
    have hlt := h2.1
    omega

end SharedHelpers

/-! ### Toy model II (`DOWN` on `M_D` followed by `3COMPUP` on `M_U`) -/

section ToyModelII

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Cutting trace for Toy model II (`main.tex` lines 4616–5242): first exhaust `M_D` via `DOWN`
(`DownTrace`) while collecting greedy acyclic extensions in `M`, then exhaust the remaining
upper-layer forest `M_U` via `3COMPUP` (`ThreeCompUpTrace`). -/
inductive ToyModelIITrace (ℓD ℓU : ℕ) :
    Molecule α β → Graph α β → List (Finset α) → Graph α β → Prop
  | run (M : Molecule α β) (G : Graph α β)
      (steps_d steps_u : List (Finset α)) (G_sub_mid G_mid G_final : Graph α β)
      (hd : DownTrace (M.cutSubmolecule (M.layerAtoms ℓD))
        (Graph.noEdge ((M.cutSubmolecule (M.layerAtoms ℓD)).atoms : Set α) β)
        steps_d G_sub_mid)
      (hct_d : CuttingTrace M G steps_d G_mid)
      (hu : ThreeCompUpTrace (residualMolecule M steps_d) G_mid steps_u G_final) :
      ToyModelIITrace ℓD ℓU M G (steps_d ++ steps_u) G_final

/-- Every `ToyModelIITrace` on a two-layer molecule with no top fixed ends yields an exhaustive
`CuttingTrace`. -/
theorem ToyModelIITrace.cuttingTrace {ℓD ℓU : ℕ} {M : Molecule α β} {G G_final : Graph α β}
    {steps : List (Finset α)} (ht : ToyModelIITrace ℓD ℓU M G steps G_final)
    (h2 : M.isTwoLayer ℓD ℓU) (hnoTop : M.noTopFixedEnd) :
    CuttingTrace M G steps G_final ∧ (residualMolecule M steps).atoms = ∅ := by
  cases ht with
  | run steps_d steps_u _ G_mid _ hd hct_d hu =>
    obtain ⟨hsteps, hmid_eqU⟩ := residual_after_down_eq_upper M h2 steps_d hd
    have hnoTop_mid : (residualMolecule M steps_d).noTopFixedEnd :=
      M.residualMolecule_noTopFixedEnd_of_upper h2 hnoTop steps_d hsteps
        (hmid_eqU ▸ Finset.Subset.rfl)
    obtain ⟨hct_u, hempty_u⟩ := hu.cuttingTrace hnoTop_mid
    rw [residualMolecule_append]
    exact ⟨cuttingTrace_append hct_d hct_u, hempty_u⟩

/-- Exhaustive `ToyModelIITrace` execution for any fixed-end-free two-layer molecule whose upper
layer `M_U` induces a forest (in particular any fixed-end-free `IsToyModelIIRegime` molecule). -/
theorem ToyModelIITrace.exists_exhaustive (M : Molecule α β) {ℓD ℓU : ℕ}
    (h2 : M.isTwoLayer ℓD ℓU)
    (hUF : (M.bondGraph.induce (M.layerAtoms ℓU : Set α)).IsForest)
    (hnoTop : M.noTopFixedEnd) (hnoBot : M.noBottomFixedEnd) :
    ∃ steps G_final,
      ToyModelIITrace ℓD ℓU M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      CuttingTrace M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      (residualMolecule M steps).atoms = ∅ := by
  let M_D := M.cutSubmolecule (M.layerAtoms ℓD)
  have hnoBot_D : M_D.noBottomFixedEnd :=
    M.cutSubmolecule_noBottomFixedEnd_of_noFixed hnoTop hnoBot (M.layerAtoms ℓD)
  obtain ⟨steps_d, G_sub_mid, hd, -, _⟩ := DownTrace.exists_exhaustive M_D hnoBot_D
  obtain ⟨hG0_span, hG0_F, hG0_disj⟩ := init_noEdge_invariants M
  let G₀ := Graph.noEdge (M.atoms : Set α) β
  obtain ⟨G_mid, hct_d⟩ :=
    M.cuttingTrace_exists_of_steps steps_d M G₀ le_rfl hG0_span hG0_F hG0_disj
  obtain ⟨hsteps, hmid_eqU⟩ := residual_after_down_eq_upper M h2 steps_d hd
  have hnoTop_mid : (residualMolecule M steps_d).noTopFixedEnd :=
    M.residualMolecule_noTopFixedEnd_of_upper h2 hnoTop steps_d hsteps
      (hmid_eqU ▸ Finset.Subset.rfl)
  have hMF_mid : (residualMolecule M steps_d).bondGraph.IsForest := by
    rw [M.residualMolecule_bondGraph_eq_induce steps_d, hmid_eqU]
    exact hUF
  obtain ⟨hGF_mid, hGspan_mid, -, -⟩ := hct_d.invariant le_rfl hG0_span hG0_F hG0_disj
  obtain ⟨hGdisj_mid, -, hMle_mid⟩ := cuttingTrace_state_invariants hct_d hG0_disj
  obtain ⟨steps_u, G_final, hu⟩ :=
    ThreeCompUpTrace.exists_from M (residualMolecule M steps_d) G_mid hMF_mid hnoTop_mid
      hMle_mid hGspan_mid hGF_mid hGdisj_mid
  have ht : ToyModelIITrace ℓD ℓU M G₀ (steps_d ++ steps_u) G_final :=
    ToyModelIITrace.run M G₀ steps_d steps_u G_sub_mid G_mid G_final hd hct_d hu
  obtain ⟨hct, hempty⟩ := ht.cuttingTrace h2 hnoTop
  exact ⟨steps_d ++ steps_u, G_final, ht, hct, hempty⟩

end ToyModelII

/-! ### Toy model III (`[DHM25a, Definition 11.21]`, `main.tex` lines 5922–5990) -/

section ToyModelIII

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Step-3 inner cutting loop of Toy model III inside an ancestor set `Z₀ = Z_n ⊆ M_D`
(`main.tex` line 5959): repeatedly pick a lowest remaining `m ∈ M.atoms ∩ Z₀`; if `deg m = 3`
and `m` has a parent `p ∈ M_U` with `deg p = 3`, cut `{m, p}` as free, otherwise cut `{m}` as
free, until `M.atoms ∩ Z₀ = ∅`. -/
inductive ToyModelIIIBlockTrace (ℓD ℓU : ℕ) :
    Molecule α β → Finset α → Graph α β → List (Finset α) → Graph α β → Prop
  | done (M : Molecule α β) (Z₀ : Finset α) (G : Graph α β)
      (hdone : M.atoms ∩ Z₀ = ∅) :
      ToyModelIIIBlockTrace ℓD ℓU M Z₀ G [] G
  | stepSingle (M : Molecule α β) (Z₀ : Finset α) (G : Graph α β) (m : α)
      (hm : m ∈ M.atoms ∩ Z₀)
      (hlowest : ∀ x ∈ M.atoms ∩ Z₀, ¬ M.parentDigraph.Adj x m)
      (hnotPair : ¬ (M.degree m = 3 ∧ ∃ p ∈ M.layerAtoms ℓU,
        M.degree p = 3 ∧ M.parentDigraph.Adj m p))
      (K : Finset β) (hKsub : K ⊆ M.removedBonds {m})
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds {m} \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ToyModelIIIBlockTrace ℓD ℓU (M.cutAtoms {m}) Z₀
        (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      ToyModelIIIBlockTrace ℓD ℓU M Z₀ G ({m} :: rest) G_final
  | stepPair33 (M : Molecule α β) (Z₀ : Finset α) (G : Graph α β) (m p : α)
      (hm : m ∈ M.atoms ∩ Z₀)
      (hlowest : ∀ x ∈ M.atoms ∩ Z₀, ¬ M.parentDigraph.Adj x m)
      (hdegm : M.degree m = 3)
      (hp : p ∈ M.layerAtoms ℓU) (hdegp : M.degree p = 3)
      (hadj : M.parentDigraph.Adj m p)
      (K : Finset β) (hKsub : K ⊆ M.removedBonds {m, p})
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds {m, p} \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ToyModelIIIBlockTrace ℓD ℓU (M.cutAtoms {m, p}) Z₀
        (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      ToyModelIIIBlockTrace ℓD ℓU M Z₀ G ({m, p} :: rest) G_final

/-- Full cutting trace for Toy model III (`[DHM25a, Definition 11.21]`, `main.tex` lines
5935–5989):
* Step (1): cut degree-2 atoms in `M_D` (`cutMDDegTwo`).
* Steps (2)–(3): pick a highest degree-3 atom `n ∈ M_D` (or highest atom in `M_D` if none), and
  exhaust `Z_n = M.ancestorsIn (M.layerAtoms ℓD) n` via `ToyModelIIIBlockTrace` (`cutBlock`).
* Step (4): once `M_D = ∅`, finish off `M_U` via `UP` (`finishUp`). -/
inductive ToyModelIIITrace (ℓD ℓU : ℕ) :
    Molecule α β → Graph α β → List (Finset α) → Graph α β → Prop
  | finishUp (M : Molecule α β) (G : Graph α β)
      (hemptyD : M.layerAtoms ℓD = ∅)
      (honlyU : M.atoms = M.layerAtoms ℓU)
      (steps : List (Finset α)) (G_final : Graph α β)
      (hup : UpTrace M G steps G_final) :
      ToyModelIIITrace ℓD ℓU M G steps G_final
  | cutMDDegTwo (M : Molecule α β) (G : Graph α β) (n : α)
      (hn : n ∈ M.layerAtoms ℓD) (hdeg : M.degree n = 2)
      (K : Finset β) (hKsub : K ⊆ M.removedBonds {n})
      (hKdisj : Disjoint E(G) (K : Set β))
      (hKforest : (augmentGraph G M (K : Set β) hKdisj).IsForest)
      (hKmax : ∀ e ∈ M.removedBonds {n} \ K,
        ∀ hKins : Disjoint E(G) ((insert e K : Finset β) : Set β),
          ¬ (augmentGraph G M ((insert e K : Finset β) : Set β) hKins).IsForest)
      (rest : List (Finset α)) (G_final : Graph α β)
      (htail : ToyModelIIITrace ℓD ℓU (M.cutAtoms {n})
        (augmentGraph G M (K : Set β) hKdisj) rest G_final) :
      ToyModelIIITrace ℓD ℓU M G ({n} :: rest) G_final
  | cutBlock (M : Molecule α β) (G : Graph α β) (n : α)
      (hno2 : ∀ a ∈ M.layerAtoms ℓD, M.degree a ≠ 2)
      (hn : n ∈ M.layerAtoms ℓD)
      (hchoice :
        (M.degree n = 3 ∧
          ∀ a ∈ M.layerAtoms ℓD, M.degree a = 3 → ¬ TransGen M.parentDigraph.Adj n a) ∨
        ((∀ a ∈ M.layerAtoms ℓD, M.degree a ≠ 3) ∧
          ∀ a ∈ M.layerAtoms ℓD, ¬ TransGen M.parentDigraph.Adj n a))
      (steps_b rest : List (Finset α)) (G_mid G_final : Graph α β)
      (hblock : ToyModelIIIBlockTrace ℓD ℓU M (M.ancestorsIn (M.layerAtoms ℓD) n) G
        steps_b G_mid)
      (htail : ToyModelIIITrace ℓD ℓU (residualMolecule M steps_b) G_mid rest G_final) :
      ToyModelIIITrace ℓD ℓU M G (steps_b ++ rest) G_final

/-- Every `ToyModelIIIBlockTrace` yields a valid `CuttingTrace` clearing `Z₀`. -/
theorem ToyModelIIIBlockTrace.cuttingTrace {ℓD ℓU : ℕ} {M : Molecule α β} {Z₀ : Finset α}
    {G G_final : Graph α β} {steps : List (Finset α)}
    (hb : ToyModelIIIBlockTrace ℓD ℓU M Z₀ G steps G_final) :
    CuttingTrace M G steps G_final ∧ (residualMolecule M steps).atoms ∩ Z₀ = ∅ := by
  induction hb with
  | done M Z₀ G hdone => exact ⟨CuttingTrace.nil M G, hdone⟩
  | stepSingle M Z₀ G m _ _ _ K hKsub hKdisj hKforest hKmax rest G_final _ ih =>
    exact ⟨CuttingTrace.cons M G {m} rest K hKsub hKdisj hKforest hKmax G_final ih.1, ih.2⟩
  | stepPair33 M Z₀ G m p _ _ _ _ _ _ K hKsub hKdisj hKforest hKmax rest G_final _ ih =>
    exact ⟨CuttingTrace.cons M G {m, p} rest K hKsub hKdisj hKforest hKmax G_final ih.1, ih.2⟩

/-- Every `ToyModelIIITrace` yields an exhaustive `CuttingTrace`. -/
theorem ToyModelIIITrace.cuttingTrace {ℓD ℓU : ℕ} {M : Molecule α β} {G G_final : Graph α β}
    {steps : List (Finset α)} (ht : ToyModelIIITrace ℓD ℓU M G steps G_final) :
    CuttingTrace M G steps G_final ∧ (residualMolecule M steps).atoms = ∅ := by
  induction ht with
  | finishUp _ _ _ _ _ _ hup => exact hup.cuttingTrace
  | cutMDDegTwo M G n _ _ K hKsub hKdisj hKforest hKmax rest G_final _ ih =>
    exact ⟨CuttingTrace.cons M G {n} rest K hKsub hKdisj hKforest hKmax G_final ih.1, ih.2⟩
  | cutBlock _ _ _ _ _ _ _ _ _ _ hblock _ ih =>
    rw [residualMolecule_append]
    exact ⟨cuttingTrace_append hblock.cuttingTrace.1 ih.1, ih.2⟩

private lemma exists_toyModelIIIBlockTrace (M₀ : Molecule α β) {ℓD ℓU : ℕ}
    (Z₀ : Finset α) :
    ∀ k : ℕ, ∀ (M : Molecule α β) (G : Graph α β),
      (M.atoms ∩ Z₀).card ≤ k → M.bondGraph ≤ M₀.bondGraph → G ≤s M₀.bondGraph →
      G.IsForest → Disjoint E(G) (M.bonds : Set β) →
      ∃ steps_b G_mid, ToyModelIIIBlockTrace ℓD ℓU M Z₀ G steps_b G_mid := by
  intro k
  induction k with
  | zero =>
    intro M G hk _ _ _ _
    have hdone : M.atoms ∩ Z₀ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    exact ⟨[], G, ToyModelIIIBlockTrace.done M Z₀ G hdone⟩
  | succ k ih =>
    intro M G hk hMle hGspan hGF hGdisj
    by_cases hdone : M.atoms ∩ Z₀ = ∅
    · exact ⟨[], G, ToyModelIIIBlockTrace.done M Z₀ G hdone⟩
    · have hne : (M.atoms ∩ Z₀).Nonempty := Finset.nonempty_iff_ne_empty.mpr hdone
      obtain ⟨m, hm, hlowest⟩ := M.exists_lowest_in hne
      by_cases hpair : M.degree m = 3 ∧ ∃ p ∈ M.layerAtoms ℓU,
          M.degree p = 3 ∧ M.parentDigraph.Adj m p
      · obtain ⟨hdegm, p, hpU, hdegp, hadj⟩ := hpair
        obtain ⟨hKsub, ⟨hKdisj, hKforest, hG'span, hdisj', hM'le⟩, hKmax⟩ :=
          greedyStep_params {m, p} hMle hGspan hGF hGdisj
        let K := (stepExtensionMatroid G M (M.removedBonds {m, p})
          (hGdisj.mono_right (Finset.coe_subset.mpr (M.removedBonds_subset_bonds {m, p}))))
          |>.greedyFinsetOn (M.removedBonds {m, p}) (canonicalOrder _)
        let G' := augmentGraph G M (K : Set β) hKdisj
        have hcard' : ((M.cutAtoms {m, p}).atoms ∩ Z₀).card ≤ k :=
          cutAtoms_inter_card_le hk hm (Finset.mem_insert_self m {p})
        obtain ⟨rest, G_mid, htail⟩ := ih (M.cutAtoms {m, p}) G' hcard' hM'le hG'span
          hKforest hdisj'
        exact ⟨{m, p} :: rest, G_mid,
          ToyModelIIIBlockTrace.stepPair33 M Z₀ G m p hm hlowest hdegm hpU hdegp hadj
            K hKsub hKdisj hKforest hKmax rest G_mid htail⟩
      · obtain ⟨hKsub, ⟨hKdisj, hKforest, hG'span, hdisj', hM'le⟩, hKmax⟩ :=
          greedyStep_params {m} hMle hGspan hGF hGdisj
        let K := (stepExtensionMatroid G M (M.removedBonds {m})
          (hGdisj.mono_right (Finset.coe_subset.mpr (M.removedBonds_subset_bonds {m}))))
          |>.greedyFinsetOn (M.removedBonds {m}) (canonicalOrder _)
        let G' := augmentGraph G M (K : Set β) hKdisj
        have hcard' : ((M.cutAtoms {m}).atoms ∩ Z₀).card ≤ k :=
          cutAtoms_inter_card_le hk hm (Finset.mem_singleton_self m)
        obtain ⟨rest, G_mid, htail⟩ := ih (M.cutAtoms {m}) G' hcard' hM'le hG'span
          hKforest hdisj'
        exact ⟨{m} :: rest, G_mid,
          ToyModelIIIBlockTrace.stepSingle M Z₀ G m hm hlowest hpair
            K hKsub hKdisj hKforest hKmax rest G_mid htail⟩

/-- Exhaustive `ToyModelIIITrace` execution for any two-layer molecule (with or without fixed ends,
covering both `IsToyModelIIILiteral` and `IsToyModelIIIRegime`). -/
theorem ToyModelIIITrace.exists_exhaustive (M : Molecule α β) {ℓD ℓU : ℕ}
    (h2 : M.isTwoLayer ℓD ℓU) :
    ∃ steps G_final,
      ToyModelIIITrace ℓD ℓU M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      CuttingTrace M (Graph.noEdge (M.atoms : Set α) β) steps G_final ∧
      (residualMolecule M steps).atoms = ∅ := by
  have hmain : ∀ k : ℕ, ∀ (M_cur : Molecule α β) (G : Graph α β),
      M_cur.atoms.card ≤ k → M_cur.isTwoLayer ℓD ℓU →
      M_cur.bondGraph ≤ M.bondGraph → G ≤s M.bondGraph →
      G.IsForest → Disjoint E(G) (M_cur.bonds : Set β) →
      ∃ steps G_final, ToyModelIIITrace ℓD ℓU M_cur G steps G_final := by
    intro k
    induction k with
    | zero =>
      intro M_cur G hk h2_cur _ _ _ _
      have hempty : M_cur.atoms = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      have hemptyD : M_cur.layerAtoms ℓD = ∅ :=
        Finset.subset_empty.mp ((M_cur.layerAtoms_subset_atoms ℓD).trans hempty.subset)
      have honlyU : M_cur.atoms = M_cur.layerAtoms ℓU := by
        rw [← h2_cur.union_eq, hemptyD, Finset.union_empty]
      exact ⟨[], G,
        ToyModelIIITrace.finishUp M_cur G hemptyD honlyU [] G (UpTrace.nil M_cur G hempty)⟩
    | succ k ih =>
      intro M_cur G hk h2_cur hMle hGspan hGF hGdisj
      by_cases hemptyD : M_cur.layerAtoms ℓD = ∅
      · have honlyU : M_cur.atoms = M_cur.layerAtoms ℓU := by
          rw [← h2_cur.union_eq, hemptyD, Finset.union_empty]
        obtain ⟨steps_u, G_final, hup⟩ :=
          UpTrace.exists_from_any M M_cur G hMle hGspan hGF hGdisj
        exact ⟨steps_u, G_final,
          ToyModelIIITrace.finishUp M_cur G hemptyD honlyU steps_u G_final hup⟩
      · have hDne : (M_cur.layerAtoms ℓD).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemptyD
        by_cases hdeg2 : ∃ n ∈ M_cur.layerAtoms ℓD, M_cur.degree n = 2
        · obtain ⟨n, hnD, hdegn⟩ := hdeg2
          have hnM : n ∈ M_cur.atoms := M_cur.layerAtoms_subset_atoms ℓD hnD
          obtain ⟨hKsub, ⟨hKdisj, hKforest, hG'span, hdisj', hM'le⟩, hKmax⟩ :=
            greedyStep_params {n} hMle hGspan hGF hGdisj
          let K := (stepExtensionMatroid G M_cur (M_cur.removedBonds {n})
            (hGdisj.mono_right (Finset.coe_subset.mpr (M_cur.removedBonds_subset_bonds {n}))))
            |>.greedyFinsetOn (M_cur.removedBonds {n}) (canonicalOrder _)
          let G' := augmentGraph G M_cur (K : Set β) hKdisj
          have hcard' : (M_cur.cutAtoms {n}).atoms.card ≤ k := by
            rw [Molecule.cutAtoms_atoms,
              Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hnM),
              Finset.card_singleton]
            omega
          obtain ⟨rest, G_final, htail⟩ := ih (M_cur.cutAtoms {n}) G' hcard'
            (h2_cur.cutAtoms {n}) hM'le hG'span hKforest hdisj'
          exact ⟨{n} :: rest, G_final,
            ToyModelIIITrace.cutMDDegTwo M_cur G n hnD hdegn K hKsub hKdisj hKforest hKmax
              rest G_final htail⟩
        · push Not at hdeg2
          have hchoice_ex : ∃ n ∈ M_cur.layerAtoms ℓD,
              (M_cur.degree n = 3 ∧
                ∀ a ∈ M_cur.layerAtoms ℓD, M_cur.degree a = 3 →
                  ¬ TransGen M_cur.parentDigraph.Adj n a) ∨
              ((∀ a ∈ M_cur.layerAtoms ℓD, M_cur.degree a ≠ 3) ∧
                ∀ a ∈ M_cur.layerAtoms ℓD, ¬ TransGen M_cur.parentDigraph.Adj n a) := by
            classical
            let T := (M_cur.layerAtoms ℓD).filter (fun a ↦ M_cur.degree a = 3)
            by_cases hTne : T.Nonempty
            · obtain ⟨n, hnT, hmax⟩ := M_cur.exists_maximal_transGen_in hTne
              rw [Finset.mem_filter] at hnT
              exact ⟨n, hnT.1, Or.inl ⟨hnT.2, fun a haD ha3 ↦
                hmax a (Finset.mem_filter.mpr ⟨haD, ha3⟩)⟩⟩
            · rw [Finset.not_nonempty_iff_eq_empty] at hTne
              obtain ⟨n, hnD, hmax⟩ := M_cur.exists_maximal_transGen_in hDne
              refine ⟨n, hnD, Or.inr ⟨fun a haD ha3 ↦ ?_, hmax⟩⟩
              have haT : a ∈ T := Finset.mem_filter.mpr ⟨haD, ha3⟩
              rw [hTne] at haT
              exact Finset.notMem_empty a haT
          obtain ⟨n, hnD, hchoice⟩ := hchoice_ex
          have hnM : n ∈ M_cur.atoms := M_cur.layerAtoms_subset_atoms ℓD hnD
          let Z₀ := M_cur.ancestorsIn (M_cur.layerAtoms ℓD) n
          obtain ⟨steps_b, G_mid, hblock⟩ :=
            exists_toyModelIIIBlockTrace M (ℓD := ℓD) (ℓU := ℓU) Z₀ M_cur.atoms.card
              M_cur G (Finset.card_le_card Finset.inter_subset_left |>.trans le_rfl)
              hMle hGspan hGF hGdisj
          obtain ⟨hct_b, hempty_Z⟩ := hblock.cuttingTrace
          obtain ⟨hF_mid, hspan_mid, _, _⟩ := hct_b.invariant hMle hGspan hGF hGdisj
          obtain ⟨hdisj_mid, hatoms_mid, hM_mid_le⟩ := cuttingTrace_state_invariants hct_b hGdisj
          have hn_notin : n ∉ (residualMolecule M_cur steps_b).atoms := by
            intro hmem
            have hmem2 : n ∈ (residualMolecule M_cur steps_b).atoms ∩ Z₀ :=
              Finset.mem_inter.mpr ⟨hmem, Molecule.mem_ancestorsIn_self hnD⟩
            rw [hempty_Z] at hmem2
            exact Finset.notMem_empty n hmem2
          have hcard_mid : (residualMolecule M_cur steps_b).atoms.card ≤ k := by
            have hsub : (residualMolecule M_cur steps_b).atoms ⊆ M_cur.atoms.erase n :=
              fun a ha ↦ Finset.mem_erase.mpr ⟨fun hEq ↦ hn_notin (hEq ▸ ha), hatoms_mid ha⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hnM] at hle
            omega
          obtain ⟨rest, G_final, htail⟩ := ih (residualMolecule M_cur steps_b) G_mid hcard_mid
            (residualMolecule_isTwoLayer h2_cur steps_b)
            (hM_mid_le.trans hMle) hspan_mid hF_mid hdisj_mid
          exact ⟨steps_b ++ rest, G_final,
            ToyModelIIITrace.cutBlock M_cur G n hdeg2 hnD hchoice steps_b rest G_mid G_final
              hblock htail⟩
  obtain ⟨hG0_span, hG0_F, hG0_disj⟩ := init_noEdge_invariants M
  let G₀ := Graph.noEdge (M.atoms : Set α) β
  obtain ⟨steps, G_final, ht⟩ := hmain M.atoms.card M G₀ le_rfl h2 le_rfl hG0_span hG0_F hG0_disj
  obtain ⟨hct, hempty⟩ := ht.cuttingTrace
  exact ⟨steps, G_final, ht, hct, hempty⟩

end ToyModelIII

end Papers.arxiv_2609_38061
