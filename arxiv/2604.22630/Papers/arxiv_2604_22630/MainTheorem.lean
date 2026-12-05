module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weichan Liu, Xiangxiang Nie, Simón Piga,
   Bjarne Schülke, "Upper bounds on the running time of bootstrap percolation",
   arXiv:2604.22630v1, https://arxiv.org/abs/2604.22630. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStoneSimonovits
public import PaperLib.Combinatorics.Hypergraph.Supersaturation
public import Papers.arxiv_2604_22630.SimpleBound

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Proof of the Main Hypergraph Theorem (Theorem 1.3)

This module formalizes Section 3 (`Proof of Theorem 1.3`) of
*Upper bounds on the running time of bootstrap percolation* (`arXiv:2604.22630v1`):

1. **Step indices and completion edge**: for every copy `D ∈ (F.eraseEdge e).copiesIn G` (where `G`
   is the step-edge hypergraph of an `F`-process `H`), we define the largest and second-largest
   edge-addition steps `copyMaxStep` (`i(D)`) and `copySecondStep` (`j(D)`), together with a
   completion hyperedge `copyCompletionEdge` (`e_D`) completing `D` to a copy of `F`.
2. **Four-type partition**: `typeOneCopies`, `typeTwoCopies`, `typeThreeCopies`, `typeFourCopies`
   (`ℱ_1, ℱ_2, ℱ_3, ℱ_4`) and their fibers `stepFiber` (`ℱ_α^r`) according to how
   `H.bootstrapAddStep F e_D` compares with `j(D)` and `i(D)`.
3. **Claim 3.2 (`cl:F1`)**: every `D ∈ ℱ_1` satisfies `i(D) = j(D) + 1`
   (`copyMaxStep_eq_copySecondStep_add_one_of_mem_typeOne`), yielding the general copy bound
   `card_typeOneCopies_le` (`#ℱ_1 ≤ (card U).descFactorial (k + 1) * n ^ (v - 1)`), together with
   exact constant-`1` bounds for distinct vertex sets (`card_vertexSets_typeOneCopies_le`),
   three-edge hypergraphs (`card_typeOneCopies_le_of_card_edges_eq_three`), and `(k + 1)`-vertex
   hypergraphs (`card_typeOneCopies_le_of_card_eq_add_one`).
4. **Claim 3.3 (`cl:disjointsets`)** (`disjoint_completionEdges_typeTwo`,
   `disjoint_completionEdges_typeThree`, `disjoint_completionEdges_typeFour`): for each
   `α ∈ {2, 3, 4}`, the completion-edge sets `{e_D : D ∈ ℱ_α^r}` are pairwise disjoint across
   distinct `r`, yielding the upper bounds `card_typeTwoCopies_le`, `card_typeThreeCopies_le`,
   and `card_typeFourCopies_le`.
5. **Theorem 1.3 (`thm:main`, `maxBootstrapTime_le_turanDensity_eraseEdge_add_eps`)**:
   for every `k ≥ 2`, every finite `k`-graph `F`, every `e ∈ F.edges`, and every `ε > 0`,
   `M_F(n) ≤ (π(F - e) + ε) * n.choose k` for all sufficiently large `n`.

All declarations in this file rely only on standard Lean axioms.
-/

public section

open Filter Finset TauCeti
open scoped Topology

namespace Papers.arxiv_2604_22630

/-! ### 1. Step Indices `i(D)`, `j(D)` and Completion Edge `e_D` -/

/-- The largest edge-addition step `i(D)` among the edges of a copy `D`. -/
noncomputable def copyMaxStep {k : ℕ} {U V : Type*} [Fintype V]
    (H : UniformHypergraph k V) (F : UniformHypergraph k U)
    (D : Finset V × Finset (Finset V)) : ℕ :=
  if h : (D.2.image (H.bootstrapAddStep F)).Nonempty then
    (D.2.image (H.bootstrapAddStep F)).max' h
  else 0

/-- Definitional equation for `copyMaxStep`. -/
lemma copyMaxStep_def {k : ℕ} {U V : Type*} [Fintype V]
    (H : UniformHypergraph k V) (F : UniformHypergraph k U)
    (D : Finset V × Finset (Finset V)) :
    copyMaxStep H F D =
      if h : (D.2.image (H.bootstrapAddStep F)).Nonempty then
        (D.2.image (H.bootstrapAddStep F)).max' h
      else 0 := by
  unfold copyMaxStep; rfl

/-- The second-largest edge-addition step `j(D)` among the edges of a copy `D`. -/
noncomputable def copySecondStep {k : ℕ} {U V : Type*} [Fintype V]
    (H : UniformHypergraph k V) (F : UniformHypergraph k U)
    (D : Finset V × Finset (Finset V)) : ℕ :=
  if h : ((D.2.image (H.bootstrapAddStep F)).erase (copyMaxStep H F D)).Nonempty then
    ((D.2.image (H.bootstrapAddStep F)).erase (copyMaxStep H F D)).max' h
  else 0

/-- Definitional equation for `copySecondStep`. -/
lemma copySecondStep_def {k : ℕ} {U V : Type*} [Fintype V]
    (H : UniformHypergraph k V) (F : UniformHypergraph k U)
    (D : Finset V × Finset (Finset V)) :
    copySecondStep H F D =
      if h : ((D.2.image (H.bootstrapAddStep F)).erase (copyMaxStep H F D)).Nonempty then
        ((D.2.image (H.bootstrapAddStep F)).erase (copyMaxStep H F D)).max' h
      else 0 := by
  unfold copySecondStep; rfl

/-- A chosen completion hyperedge `e_D ∈ V^{(k)}` such that `D ∪ {e_D}` is a copy of `F`, when
`D` is an unlabelled copy of `F.eraseEdge e` in `G` (and `∅` otherwise). -/
noncomputable def copyCompletionEdge {k : ℕ} {U V : Type*} [Fintype U]
    [Fintype V] [DecidableEq V] (F : UniformHypergraph k U) (e : Finset U)
    (G : UniformHypergraph k V) (D : Finset V × Finset (Finset V)) : Finset V :=
  if hD : D ∈ (F.eraseEdge e).copiesIn G then
    e.map (Classical.choose (exists_emb_of_mem_copiesIn hD))
  else ∅

/-- Definitional equation for `copyCompletionEdge`. -/
lemma copyCompletionEdge_def {k : ℕ} {U V : Type*} [Fintype U]
    [Fintype V] [DecidableEq V] (F : UniformHypergraph k U) (e : Finset U)
    (G : UniformHypergraph k V) (D : Finset V × Finset (Finset V)) :
    copyCompletionEdge F e G D =
      if hD : D ∈ (F.eraseEdge e).copiesIn G then
        e.map (Classical.choose (exists_emb_of_mem_copiesIn hD))
      else ∅ := by
  unfold copyCompletionEdge; rfl

private lemma copyStep_props {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] {H : UniformHypergraph k V} {F : UniformHypergraph k U} {e : Finset U}
    (heF : e ∈ F.edges) (hF : 3 ≤ #F.edges)
    {e_step : Fin (H.bootstrapTime F) → Finset V} {hcard : ∀ i, #(e_step i) = k}
    (he_step : ∀ i, e_step i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧
      e_step i ∉ (H.bootstrapIter F i.1).edges)
    {D : Finset V × Finset (Finset V)}
    (hD : D ∈ (F.eraseEdge e).copiesIn (stepGraph e_step hcard)) :
    let i := copyMaxStep H F D
    let j := copySecondStep H F D
    1 ≤ j ∧ j < i ∧ i ≤ H.bootstrapTime F ∧
      (∃ hi : i - 1 < H.bootstrapTime F, e_step ⟨i - 1, hi⟩ ∈ D.2) ∧
      (∃ hj : j - 1 < H.bootstrapTime F, e_step ⟨j - 1, hj⟩ ∈ D.2) ∧
      (∀ d ∈ D.2, H.bootstrapAddStep F d ≤ i) ∧
      (∀ d ∈ D.2, ∀ hi : i - 1 < H.bootstrapTime F, d ≠ e_step ⟨i - 1, hi⟩ →
        H.bootstrapAddStep F d ≤ j) := by
  classical
  obtain ⟨hD_sub, hD_card, -⟩ := mem_copiesIn_props hD
  have hFminus_card : 2 ≤ #(F.eraseEdge e).edges := by
    have hcard_er := UniformHypergraph.card_edges_eraseEdge_of_mem heF
    omega
  set S := D.2.image (H.bootstrapAddStep F)
  have hinj := (bootstrapAddStep_injOn_stepGraph he_step).mono hD_sub
  have hcardS : #S = #(F.eraseEdge e).edges := by
    rw [card_image_of_injOn hinj, hD_card]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hi_eq : copyMaxStep H F D = S.max' hS_ne := by
    dsimp only [copyMaxStep]
    exact dite_eq_left_of_eq_true (eq_true hS_ne)
  set i := copyMaxStep H F D
  have hiS : i ∈ S := hi_eq ▸ max'_mem S hS_ne
  have hSerase_card : #(S.erase i) = #S - 1 := card_erase_of_mem hiS
  have hSerase_ne : (S.erase i).Nonempty := Finset.card_pos.mp (by omega)
  have hj_eq : copySecondStep H F D = (S.erase i).max' hSerase_ne := by
    dsimp only [copySecondStep]
    exact dite_eq_left_of_eq_true (eq_true hSerase_ne)
  set j := copySecondStep H F D
  have hjS_erase : j ∈ S.erase i := hj_eq ▸ max'_mem (S.erase i) hSerase_ne
  have hj_ne_i : j ≠ i := (mem_erase.mp hjS_erase).1
  have hjS : j ∈ S := (mem_erase.mp hjS_erase).2
  have hS_bounds : ∀ s ∈ S, 1 ≤ s ∧ s ≤ H.bootstrapTime F ∧
      ∃ hs : s - 1 < H.bootstrapTime F, e_step ⟨s - 1, hs⟩ ∈ D.2 := by
    intro s hs
    rcases mem_image.mp hs with ⟨d, hd, rfl⟩
    rcases (mem_stepGraph_edges_iff hcard).mp (hD_sub hd) with ⟨m, rfl⟩
    rw [bootstrapAddStep_stepEdge he_step m]
    refine ⟨by omega, by omega, by omega, ?_⟩
    have hm_eq : (⟨m.1 + 1 - 1, by omega⟩ : Fin (H.bootstrapTime F)) = m := Fin.ext (by dsimp)
    rw [hm_eq]
    exact hd
  obtain ⟨_, hi_le, hi_ex⟩ := hS_bounds i hiS
  obtain ⟨hj_ge, _, hj_ex⟩ := hS_bounds j hjS
  have hj_le_i : j ≤ i := hi_eq ▸ le_max' S j hjS
  have hj_lt_i : j < i := lt_of_le_of_ne hj_le_i hj_ne_i
  refine ⟨hj_ge, hj_lt_i, hi_le, hi_ex, hj_ex, ?_, ?_⟩
  · intro d hd
    exact hi_eq ▸ le_max' S _ (mem_image.mpr ⟨d, hd, rfl⟩)
  · intro d hd hi hne
    have hsd : H.bootstrapAddStep F d ∈ S := mem_image.mpr ⟨d, hd, rfl⟩
    have hsd_ne : H.bootstrapAddStep F d ≠ i := by
      intro hEq
      have h1 : H.bootstrapAddStep F (e_step ⟨i - 1, hi⟩) = i := by
        rw [bootstrapAddStep_stepEdge he_step]
        dsimp
        omega
      rcases hi_ex with ⟨hi', hmem_i⟩
      have hidx : (⟨i - 1, hi⟩ : Fin (H.bootstrapTime F)) = ⟨i - 1, hi'⟩ := Fin.ext rfl
      exact hne (hinj hd (hidx ▸ hmem_i) (hEq.trans h1.symm))
    exact hj_eq ▸ le_max' (S.erase i) _ (mem_erase.mpr ⟨hsd_ne, hsd⟩)

private lemma copyCompletionEdge_props {k : ℕ} {U V : Type*} [Fintype U]
    [Fintype V] [DecidableEq V] {H : UniformHypergraph k V} {F : UniformHypergraph k U}
    {e : Finset U} (heF : e ∈ F.edges)
    {e_step : Fin (H.bootstrapTime F) → Finset V} {hcard : ∀ i, #(e_step i) = k}
    (he_step : ∀ i, e_step i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧
      e_step i ∉ (H.bootstrapIter F i.1).edges)
    {D : Finset V × Finset (Finset V)}
    (hD : D ∈ (F.eraseEdge e).copiesIn (stepGraph e_step hcard)) :
    let eD := copyCompletionEdge F e (stepGraph e_step hcard) D;
    #eD = k ∧ eD ⊆ D.1 ∧ eD ∉ D.2 ∧ eD ∈ (H.bootstrapClosure F).edges ∧
      (∀ K : UniformHypergraph k V, D.2 ⊆ K.edges → eD ∈ (K.bootstrapStep F).edges) ∧
      (∀ d ∈ D.2, ∀ K : UniformHypergraph k V, eD ∈ K.edges → D.2.erase d ⊆ K.edges →
        d ∈ (K.bootstrapStep F).edges) := by
  classical
  set G := stepGraph e_step hcard
  set φ := Classical.choose (exists_emb_of_mem_copiesIn hD)
  have hφ : D.1 = (univ : Finset U).map φ ∧ D.2 = (F.eraseEdge e).edges.image (fun f ↦ f.map φ) :=
    Classical.choose_spec (exists_emb_of_mem_copiesIn hD)
  have heD_eq : copyCompletionEdge F e G D = e.map φ := by
    dsimp only [copyCompletionEdge]
    exact dite_eq_left_of_eq_true (eq_true hD)
  have hcard_eD : #(e.map φ) = k := by rw [card_map, F.edge_card e heF]
  have hsub_eD : e.map φ ⊆ D.1 := by
    rw [hφ.1]
    exact map_subset_map.mpr (subset_univ e)
  have hnot_eD : e.map φ ∉ D.2 := by
    rw [hφ.2]
    intro hmem
    rcases mem_image.mp hmem with ⟨f, hf, hfe⟩
    have hf_eq : f = e := Finset.map_injective φ hfe
    exact (UniformHypergraph.mem_eraseEdge_edges_iff.mp hf).1 hf_eq
  have hstep_eD : ∀ K : UniformHypergraph k V, D.2 ⊆ K.edges →
      e.map φ ∈ (K.bootstrapStep F).edges := by
    intro K hDK
    refine UniformHypergraph.mem_bootstrapStep_edges_iff.mpr (.inr ⟨e, heF, φ, rfl, ?_⟩)
    intro f' hf' hne
    have hf'_er : f' ∈ (F.eraseEdge e).edges :=
      UniformHypergraph.mem_eraseEdge_edges_iff.mpr ⟨hne, hf'⟩
    exact hDK (hφ.2 ▸ mem_image.mpr ⟨f', hf'_er, rfl⟩)
  have hclos_eD : e.map φ ∈ (H.bootstrapClosure F).edges := by
    obtain ⟨hD_sub, -, -⟩ := mem_copiesIn_props hD
    have hsub_clos : D.2 ⊆ (H.bootstrapClosure F).edges :=
      hD_sub.trans (stepGraph_edges_subset_bootstrapClosure he_step)
    have hmem_step := hstep_eD (H.bootstrapClosure F) hsub_clos
    have hstab : (H.bootstrapClosure F).bootstrapStep F = H.bootstrapClosure F :=
      UniformHypergraph.isBootstrapStable_iff.mp (H.isBootstrapStable_bootstrapClosure F)
    rwa [hstab] at hmem_step
  have hstep_d : ∀ d ∈ D.2, ∀ K : UniformHypergraph k V, e.map φ ∈ K.edges →
      D.2.erase d ⊆ K.edges → d ∈ (K.bootstrapStep F).edges := by
    intro d hd K heK hDK
    have hd_img : d ∈ (F.eraseEdge e).edges.image (fun f ↦ f.map φ) := hφ.2 ▸ hd
    rcases mem_image.mp hd_img with ⟨f_d, hf_d, hfd_eq⟩
    have hf_dF : f_d ∈ F.edges := UniformHypergraph.edges_eraseEdge_subset F e hf_d
    refine UniformHypergraph.mem_bootstrapStep_edges_iff.mpr (.inr ⟨f_d, hf_dF, φ, hfd_eq, ?_⟩)
    intro f' hf' hne
    by_cases hfe : f' = e
    · exact hfe ▸ heK
    · have hf'_er : f' ∈ (F.eraseEdge e).edges :=
        UniformHypergraph.mem_eraseEdge_edges_iff.mpr ⟨hfe, hf'⟩
      have hf'_D : f'.map φ ∈ D.2 := hφ.2 ▸ mem_image.mpr ⟨f', hf'_er, rfl⟩
      have hf'_ne : f'.map φ ≠ d := fun hEq ↦ hne (Finset.map_injective φ (hEq.trans hfd_eq.symm))
      exact hDK (mem_erase.mpr ⟨hf'_ne, hf'_D⟩)
  rw [heD_eq]
  exact ⟨hcard_eD, hsub_eD, hnot_eD, hclos_eD, hstep_eD, hstep_d⟩

/-! ### 2. The Four-Type Partition `ℱ_1, ℱ_2, ℱ_3, ℱ_4` and Fibers `ℱ_α^r` -/

/-- Type 1 copies `ℱ_1`: copies `D ∈ (F - e).copiesIn G` with `s(e_D) ≤ j(D)`. -/
noncomputable def typeOneCopies {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (H : UniformHypergraph k V) (F : UniformHypergraph k U) (e : Finset U)
    (G : UniformHypergraph k V) : Finset (Finset V × Finset (Finset V)) :=
  ((F.eraseEdge e).copiesIn G).filter fun D ↦
    H.bootstrapAddStep F (copyCompletionEdge F e G D) ≤ copySecondStep H F D

/-- Membership characterization for `typeOneCopies`. -/
@[simp]
lemma mem_typeOneCopies_iff {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] {H : UniformHypergraph k V} {F : UniformHypergraph k U} {e : Finset U}
    {G : UniformHypergraph k V} {D : Finset V × Finset (Finset V)} :
    D ∈ typeOneCopies H F e G ↔
      D ∈ (F.eraseEdge e).copiesIn G ∧
        H.bootstrapAddStep F (copyCompletionEdge F e G D) ≤ copySecondStep H F D := by
  simp only [typeOneCopies, mem_filter]

/-- Type 2 copies `ℱ_2`: copies `D ∈ (F - e).copiesIn G` with `j(D) < s(e_D) < i(D)`. -/
noncomputable def typeTwoCopies {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (H : UniformHypergraph k V) (F : UniformHypergraph k U) (e : Finset U)
    (G : UniformHypergraph k V) : Finset (Finset V × Finset (Finset V)) :=
  ((F.eraseEdge e).copiesIn G).filter fun D ↦
    copySecondStep H F D < H.bootstrapAddStep F (copyCompletionEdge F e G D) ∧
      H.bootstrapAddStep F (copyCompletionEdge F e G D) < copyMaxStep H F D

/-- Type 3 copies `ℱ_3`: copies `D ∈ (F - e).copiesIn G` with `i(D) < s(e_D)`. -/
noncomputable def typeThreeCopies {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (H : UniformHypergraph k V) (F : UniformHypergraph k U) (e : Finset U)
    (G : UniformHypergraph k V) : Finset (Finset V × Finset (Finset V)) :=
  ((F.eraseEdge e).copiesIn G).filter fun D ↦
    copyMaxStep H F D < H.bootstrapAddStep F (copyCompletionEdge F e G D)

/-- Type 4 copies `ℱ_4`: copies `D ∈ (F - e).copiesIn G` with `s(e_D) = i(D)`. -/
noncomputable def typeFourCopies {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] (H : UniformHypergraph k V) (F : UniformHypergraph k U) (e : Finset U)
    (G : UniformHypergraph k V) : Finset (Finset V × Finset (Finset V)) :=
  ((F.eraseEdge e).copiesIn G).filter fun D ↦
    H.bootstrapAddStep F (copyCompletionEdge F e G D) = copyMaxStep H F D

/-- The fiber `{D ∈ 𝒮 : i(D) = r}` of a family of copies `𝒮` at maximum step `r`. -/
noncomputable def stepFiber {k : ℕ} {U V : Type*} [Fintype V]
    (H : UniformHypergraph k V) (F : UniformHypergraph k U)
    (𝒮 : Finset (Finset V × Finset (Finset V))) (r : ℕ) :
    Finset (Finset V × Finset (Finset V)) :=
  𝒮.filter fun D ↦ copyMaxStep H F D = r

/-- Membership characterization for `stepFiber`. -/
@[simp]
lemma mem_stepFiber_iff {k : ℕ} {U V : Type*} [Fintype V]
    {H : UniformHypergraph k V} {F : UniformHypergraph k U}
    {𝒮 : Finset (Finset V × Finset (Finset V))} {r : ℕ}
    {D : Finset V × Finset (Finset V)} :
    D ∈ stepFiber H F 𝒮 r ↔ D ∈ 𝒮 ∧ copyMaxStep H F D = r := by
  simp only [stepFiber, mem_filter]

/-- The four types `ℱ_1, ℱ_2, ℱ_3, ℱ_4` cover all of `(F.eraseEdge e).copiesIn G`. -/
lemma card_copiesIn_le_sum_four_types {k : ℕ} {U V : Type*} [Fintype U]
    [Fintype V] [DecidableEq V] (H : UniformHypergraph k V) (F : UniformHypergraph k U)
    (e : Finset U) (G : UniformHypergraph k V) :
    #((F.eraseEdge e).copiesIn G) ≤
      #(typeOneCopies H F e G) + #(typeTwoCopies H F e G) +
        #(typeThreeCopies H F e G) + #(typeFourCopies H F e G) := by
  have hsub : (F.eraseEdge e).copiesIn G ⊆
      typeOneCopies H F e G ∪ typeTwoCopies H F e G ∪
        typeThreeCopies H F e G ∪ typeFourCopies H F e G := by
    intro D hD
    simp only [mem_union, typeOneCopies, typeTwoCopies, typeThreeCopies, typeFourCopies,
      mem_filter]
    set s := H.bootstrapAddStep F (copyCompletionEdge F e G D)
    set i := copyMaxStep H F D
    set j := copySecondStep H F D
    by_cases h1 : s ≤ j
    · exact .inl (.inl (.inl ⟨hD, h1⟩))
    · by_cases h2 : s < i
      · exact .inl (.inl (.inr ⟨hD, by omega, h2⟩))
      · by_cases h3 : i < s
        · exact .inl (.inr ⟨hD, h3⟩)
        · exact .inr ⟨hD, by omega⟩
  calc
    #((F.eraseEdge e).copiesIn G)
        ≤ #(typeOneCopies H F e G ∪ typeTwoCopies H F e G ∪
            typeThreeCopies H F e G ∪ typeFourCopies H F e G) := card_le_card hsub
    _ ≤ #(typeOneCopies H F e G ∪ typeTwoCopies H F e G ∪ typeThreeCopies H F e G) +
          #(typeFourCopies H F e G) := card_union_le _ _
    _ ≤ #(typeOneCopies H F e G ∪ typeTwoCopies H F e G) + #(typeThreeCopies H F e G) +
          #(typeFourCopies H F e G) := by
          have := card_union_le (typeOneCopies H F e G ∪ typeTwoCopies H F e G)
            (typeThreeCopies H F e G)
          omega
    _ ≤ #(typeOneCopies H F e G) + #(typeTwoCopies H F e G) +
          #(typeThreeCopies H F e G) + #(typeFourCopies H F e G) := by
          have := card_union_le (typeOneCopies H F e G) (typeTwoCopies H F e G)
          omega

/-! ### 3. Claim 3.2: Upper Bound on Type 1 Copies -/

/-- Every Type 1 copy `D ∈ ℱ_1` satisfies `i(D) = j(D) + 1` (equivalently `e_{j(D)} = e_{i(D)-1}`).
-/
theorem copyMaxStep_eq_copySecondStep_add_one_of_mem_typeOne {k : ℕ} {U V : Type*}
    [Fintype U] [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {F : UniformHypergraph k U} {e : Finset U}
    (heF : e ∈ F.edges) (hF : 3 ≤ #F.edges)
    {e_step : Fin (H.bootstrapTime F) → Finset V} {hcard : ∀ i, #(e_step i) = k}
    (he_step : ∀ i, e_step i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧
      e_step i ∉ (H.bootstrapIter F i.1).edges)
    {D : Finset V × Finset (Finset V)}
    (hD : D ∈ typeOneCopies H F e (stepGraph e_step hcard)) :
    copyMaxStep H F D = copySecondStep H F D + 1 := by
  set G := stepGraph e_step hcard
  rcases mem_filter.mp hD with ⟨hDF, hs_le⟩
  obtain ⟨_, hj_lt_i, _, ⟨hi, hmem_i⟩, _, _, hother_le⟩ := copyStep_props heF hF he_step hDF
  obtain ⟨_, _, _, hclos_eD, _, hstep_d⟩ := copyCompletionEdge_props heF he_step hDF
  set i := copyMaxStep H F D
  set j := copySecondStep H F D
  have heD_mem : copyCompletionEdge F e G D ∈ (H.bootstrapIter F j).edges :=
    UniformHypergraph.mem_bootstrapIter_of_bootstrapAddStep_le hclos_eD hs_le
  have hD_er_sub : D.2.erase (e_step ⟨i - 1, hi⟩) ⊆ (H.bootstrapIter F j).edges := by
    intro d hd
    rcases mem_erase.mp hd with ⟨hne, hdD⟩
    obtain ⟨hD_sub, -, -⟩ := mem_copiesIn_props hDF
    have hd_clos : d ∈ (H.bootstrapClosure F).edges :=
      stepGraph_edges_subset_bootstrapClosure he_step (hD_sub hdD)
    exact UniformHypergraph.mem_bootstrapIter_of_bootstrapAddStep_le hd_clos
      (hother_le d hdD hi hne)
  have hadd : e_step ⟨i - 1, hi⟩ ∈ ((H.bootstrapIter F j).bootstrapStep F).edges :=
    hstep_d (e_step ⟨i - 1, hi⟩) hmem_i (H.bootstrapIter F j) heD_mem hD_er_sub
  rw [← UniformHypergraph.bootstrapIter_succ] at hadd
  have hnot_lt : ¬ (j + 1 < i) := by
    intro hlt
    have hmem_prev : e_step ⟨i - 1, hi⟩ ∈ (H.bootstrapIter F (i - 1)).edges :=
      UniformHypergraph.bootstrapIter_mono_nat H F (by omega) hadd
    exact (he_step ⟨i - 1, hi⟩).2 hmem_prev
  omega

private lemma stepFiber_typeOne_partition {k : ℕ} {U V : Type*} [Fintype U]
    [Fintype V] [DecidableEq V] {H : UniformHypergraph k V} {F : UniformHypergraph k U}
    {e : Finset U} (heF : e ∈ F.edges) (hF : 3 ≤ #F.edges)
    {e_step : Fin (H.bootstrapTime F) → Finset V} {hcard : ∀ i, #(e_step i) = k}
    (he_step : ∀ i, e_step i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧
      e_step i ∉ (H.bootstrapIter F i.1).edges) :
    #(typeOneCopies H F e (stepGraph e_step hcard)) =
      ∑ r ∈ Icc 2 (H.bootstrapTime F),
        #(stepFiber H F (typeOneCopies H F e (stepGraph e_step hcard)) r) := by
  set G := stepGraph e_step hcard
  set ℱ₁ := typeOneCopies H F e G
  rw [← card_biUnion]
  · congr 1
    ext D
    simp only [mem_biUnion, mem_Icc, stepFiber, mem_filter]
    refine ⟨fun hD1 ↦ ?_, fun ⟨_, _, hD1, _⟩ ↦ hD1⟩
    have hDF : D ∈ (F.eraseEdge e).copiesIn G := (mem_filter.mp hD1).1
    obtain ⟨hj_ge, hj_lt_i, hi_le, _, _, _, _⟩ := copyStep_props heF hF he_step hDF
    exact ⟨copyMaxStep H F D, ⟨by omega, hi_le⟩, hD1, rfl⟩
  · intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro D h₁ h₂
    exact hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)

private lemma stepFiber_typeOne_contains_consec {k : ℕ} {U V : Type*} [Fintype U]
    [Fintype V] [DecidableEq V] {H : UniformHypergraph k V} {F : UniformHypergraph k U}
    {e : Finset U} (heF : e ∈ F.edges) (hF : 3 ≤ #F.edges)
    {e_step : Fin (H.bootstrapTime F) → Finset V} {hcard : ∀ i, #(e_step i) = k}
    (he_step : ∀ i, e_step i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧
      e_step i ∉ (H.bootstrapIter F i.1).edges)
    {r : ℕ} (hr : r ∈ Icc 2 (H.bootstrapTime F)) :
    let i_cur : Fin (H.bootstrapTime F) := ⟨r - 1, by have := mem_Icc.mp hr; omega⟩
    let i_prev : Fin (H.bootstrapTime F) := ⟨r - 2, by have := mem_Icc.mp hr; omega⟩
    e_step i_prev ≠ e_step i_cur ∧
      ∃ T : Finset V, #T = k + 1 ∧
        ∀ D ∈ stepFiber H F (typeOneCopies H F e (stepGraph e_step hcard)) r,
          D ∈ (F.eraseEdge e).copiesIn (stepGraph e_step hcard) ∧
          e_step i_cur ∈ D.2 ∧ e_step i_prev ∈ D.2 ∧ T ⊆ D.1 := by
  have hr2 : 2 ≤ r := (mem_Icc.mp hr).1
  have hrτ : r ≤ H.bootstrapTime F := (mem_Icc.mp hr).2
  let i_cur : Fin (H.bootstrapTime F) := ⟨r - 1, by omega⟩
  let i_prev : Fin (H.bootstrapTime F) := ⟨r - 2, by omega⟩
  have hne_e : e_step i_prev ≠ e_step i_cur := fun hEq ↦ by
    have := congrArg Fin.val (stepEdges_injective he_step hEq)
    dsimp only [i_prev, i_cur] at this
    omega
  have hc_prev : #(e_step i_prev) = k :=
    (H.bootstrapIter F (i_prev.1 + 1)).edge_card _ (he_step i_prev).1
  have hc_cur : #(e_step i_cur) = k :=
    (H.bootstrapIter F (i_cur.1 + 1)).edge_card _ (he_step i_cur).1
  have hnot_sub : ¬ e_step i_prev ⊆ e_step i_cur := fun hsub ↦
    hne_e (Finset.eq_of_subset_of_card_le hsub (by omega))
  obtain ⟨v, hv_prev, hv_not_cur⟩ := Finset.not_subset.mp hnot_sub
  refine ⟨hne_e, insert v (e_step i_cur), by rw [card_insert_of_notMem hv_not_cur, hc_cur],
    fun D hD ↦ ?_⟩
  rcases mem_filter.mp hD with ⟨hD1, hDr⟩
  have hDF : D ∈ (F.eraseEdge e).copiesIn (stepGraph e_step hcard) :=
    (mem_filter.mp hD1).1
  obtain ⟨_, _, _, ⟨hi, hmem_i⟩, ⟨hj, hmem_j⟩, _, _⟩ := copyStep_props heF hF he_step hDF
  have hconsec : copyMaxStep H F D = copySecondStep H F D + 1 :=
    copyMaxStep_eq_copySecondStep_add_one_of_mem_typeOne heF hF he_step hD1
  obtain ⟨_, _, hsub_V⟩ := mem_copiesIn_props hDF
  have he_cur_mem : e_step i_cur ∈ D.2 := by
    have hidx : (⟨copyMaxStep H F D - 1, hi⟩ : Fin (H.bootstrapTime F)) = i_cur :=
      Fin.ext (by simp [i_cur, hDr])
    exact hidx ▸ hmem_i
  have he_prev_mem : e_step i_prev ∈ D.2 := by
    have hidx : (⟨copySecondStep H F D - 1, hj⟩ : Fin (H.bootstrapTime F)) = i_prev :=
      Fin.ext (by dsimp only [i_prev]; omega)
    exact hidx ▸ hmem_j
  exact ⟨hDF, he_cur_mem, he_prev_mem,
    insert_subset (hsub_V (e_step i_prev) he_prev_mem hv_prev) (hsub_V (e_step i_cur) he_cur_mem)⟩

/-- **Claim 3.2 (`arXiv:2604.22630v1`, Section 3)**:
`#ℱ_1 ≤ (Fintype.card U).descFactorial (k + 1) * (Fintype.card V) ^ (Fintype.card U - 1)`.

Note: the source paper writes `|ℱ_1| ≤ n^{v(F) - 1}` via the intermediate step
`|ℱ_1^j| ≤ n^{v(F) - (k + 1)}`, suppressing the `F`-dependent multiplicity factor for unlabelled
copies containing `k + 1` fixed vertices (see `exists_stepFiber_typeOne_gt_pow`). Here we track
the explicit `F`-dependent factor `(Fintype.card U).descFactorial (k + 1)`, which is absorbed by
the constant hierarchy in Theorem 1.3; exact constant-`1` bounds for vertex sets, three-edge
hypergraphs, and `(k + 1)`-vertex hypergraphs are proved immediately below. -/
theorem card_typeOneCopies_le {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] {H : UniformHypergraph k V} {F : UniformHypergraph k U} {e : Finset U}
    (heF : e ∈ F.edges) (hF : 3 ≤ #F.edges)
    {e_step : Fin (H.bootstrapTime F) → Finset V} {hcard : ∀ i, #(e_step i) = k}
    (he_step : ∀ i, e_step i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧
      e_step i ∉ (H.bootstrapIter F i.1).edges) :
    #(typeOneCopies H F e (stepGraph e_step hcard)) ≤
      (Fintype.card U).descFactorial (k + 1) * (Fintype.card V) ^ (Fintype.card U - 1) := by
  classical
  set G := stepGraph e_step hcard
  set ℱ₁ := typeOneCopies H F e G
  set C := (Fintype.card U).descFactorial (k + 1)
  have hv_ge : k + 1 ≤ Fintype.card U := card_le_of_two_le_edges (by omega : 2 ≤ #F.edges)
  have hfiber : ∀ r ∈ Icc 2 (H.bootstrapTime F),
      #(stepFiber H F ℱ₁ r) ≤ C * (Fintype.card V) ^ (Fintype.card U - (k + 1)) := by
    intro r hr
    obtain ⟨-, T, hT_card, hT_all⟩ := stepFiber_typeOne_contains_consec heF hF he_step hr
    have hsub_T : stepFiber H F ℱ₁ r ⊆ ((F.eraseEdge e).copiesIn G).filter (fun D ↦ T ⊆ D.1) := by
      intro D hD
      obtain ⟨hDF, -, -, hTD⟩ := hT_all D hD
      exact mem_filter.mpr ⟨hDF, hTD⟩
    exact (card_le_card hsub_T).trans
      (card_copiesIn_containing_le (F.eraseEdge e) G (le_of_eq hT_card.symm))
  have hτ_le : H.bootstrapTime F ≤ (Fintype.card V) ^ k :=
    (H.bootstrapTime_le_choose F).trans (choose_le_pow (Fintype.card V) k)
  calc
    #ℱ₁ = ∑ r ∈ Icc 2 (H.bootstrapTime F), #(stepFiber H F ℱ₁ r) :=
          stepFiber_typeOne_partition heF hF he_step
    _ ≤ ∑ _r ∈ Icc 2 (H.bootstrapTime F), C * (Fintype.card V) ^ (Fintype.card U - (k + 1)) :=
          Finset.sum_le_sum hfiber
    _ = #(Icc 2 (H.bootstrapTime F)) * (C * (Fintype.card V) ^ (Fintype.card U - (k + 1))) := by
          rw [sum_const, smul_eq_mul]
    _ ≤ (Fintype.card V) ^ k * (C * (Fintype.card V) ^ (Fintype.card U - (k + 1))) := by
          refine Nat.mul_le_mul_right _ ?_
          rw [Nat.card_Icc]
          omega
    _ = C * ((Fintype.card V) ^ k * (Fintype.card V) ^ (Fintype.card U - (k + 1))) := by ring
    _ = C * (Fintype.card V) ^ (k + (Fintype.card U - (k + 1))) := by rw [pow_add]
    _ = C * (Fintype.card V) ^ (Fintype.card U - 1) := by congr 2; omega

/-- Exact constant-`1` vertex-set companion to Claim 3.2: the number of distinct vertex sets
`V(D)` of Type 1 copies `D ∈ ℱ_1` is at most `(Fintype.card V) ^ (Fintype.card U - 1)`. -/
theorem card_vertexSets_typeOneCopies_le {k : ℕ} {U V : Type*} [Fintype U]
    [Fintype V] [DecidableEq V] {H : UniformHypergraph k V} {F : UniformHypergraph k U}
    {e : Finset U} (heF : e ∈ F.edges) (hF : 3 ≤ #F.edges)
    {e_step : Fin (H.bootstrapTime F) → Finset V} {hcard : ∀ i, #(e_step i) = k}
    (he_step : ∀ i, e_step i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧
      e_step i ∉ (H.bootstrapIter F i.1).edges) :
    #((typeOneCopies H F e (stepGraph e_step hcard)).image Prod.fst) ≤
      (Fintype.card V) ^ (Fintype.card U - 1) := by
  classical
  set G := stepGraph e_step hcard
  set ℱ₁ := typeOneCopies H F e G
  have hv_ge : k + 1 ≤ Fintype.card U := card_le_of_two_le_edges (by omega : 2 ≤ #F.edges)
  have hcov : ℱ₁.image Prod.fst ⊆
      (Icc 2 (H.bootstrapTime F)).biUnion fun r ↦ (stepFiber H F ℱ₁ r).image Prod.fst := by
    intro S hS
    rcases mem_image.mp hS with ⟨D, hD1, rfl⟩
    have hDF : D ∈ (F.eraseEdge e).copiesIn G := (mem_filter.mp hD1).1
    obtain ⟨hj_ge, hj_lt_i, hi_le, _, _, _, _⟩ := copyStep_props heF hF he_step hDF
    refine mem_biUnion.mpr ⟨copyMaxStep H F D, mem_Icc.mpr ⟨by omega, hi_le⟩, ?_⟩
    exact mem_image.mpr ⟨D, mem_filter.mpr ⟨hD1, rfl⟩, rfl⟩
  have hfiber : ∀ r ∈ Icc 2 (H.bootstrapTime F),
      #((stepFiber H F ℱ₁ r).image Prod.fst) ≤ (Fintype.card V) ^ (Fintype.card U - (k + 1)) := by
    intro r hr
    obtain ⟨-, T, hT_card, hT_all⟩ := stepFiber_typeOne_contains_consec heF hF he_step hr
    have hsub : (stepFiber H F ℱ₁ r).image Prod.fst ⊆
        (((F.eraseEdge e).copiesIn G).image Prod.fst).filter fun S ↦ T ⊆ S := by
      intro S hS
      rcases mem_image.mp hS with ⟨D, hD, rfl⟩
      obtain ⟨hDF, -, -, hTD⟩ := hT_all D hD
      exact mem_filter.mpr ⟨mem_image.mpr ⟨D, hDF, rfl⟩, hTD⟩
    exact (card_le_card hsub).trans
      (card_vertexSets_containing_le (F.eraseEdge e) G (le_of_eq hT_card.symm))
  have hτ_le : H.bootstrapTime F ≤ (Fintype.card V) ^ k :=
    (H.bootstrapTime_le_choose F).trans (choose_le_pow (Fintype.card V) k)
  calc
    #(ℱ₁.image Prod.fst)
        ≤ #((Icc 2 (H.bootstrapTime F)).biUnion fun r ↦ (stepFiber H F ℱ₁ r).image Prod.fst) :=
          card_le_card hcov
    _ ≤ ∑ r ∈ Icc 2 (H.bootstrapTime F), #((stepFiber H F ℱ₁ r).image Prod.fst) :=
          card_biUnion_le
    _ ≤ ∑ _r ∈ Icc 2 (H.bootstrapTime F), (Fintype.card V) ^ (Fintype.card U - (k + 1)) :=
          Finset.sum_le_sum hfiber
    _ = #(Icc 2 (H.bootstrapTime F)) * (Fintype.card V) ^ (Fintype.card U - (k + 1)) := by
          rw [sum_const, smul_eq_mul]
    _ ≤ (Fintype.card V) ^ k * (Fintype.card V) ^ (Fintype.card U - (k + 1)) := by
          refine Nat.mul_le_mul_right _ ?_
          rw [Nat.card_Icc]
          omega
    _ = (Fintype.card V) ^ (k + (Fintype.card U - (k + 1))) := (pow_add ..).symm
    _ = (Fintype.card V) ^ (Fintype.card U - 1) := by congr 1; omega

/-- Exact constant-`1` Claim 3.2 bound when `F` has exactly three edges (`#F.edges = 3`):
every `D ∈ ℱ_1^r` has unique edge set `{e_r, e_{r-1}}`, so
`#ℱ_1 ≤ (Fintype.card V) ^ (Fintype.card U - 1)`. -/
theorem card_typeOneCopies_le_of_card_edges_eq_three {k : ℕ} {U V : Type*} [Fintype U]
    [Fintype V] [DecidableEq V] {H : UniformHypergraph k V}
    {F : UniformHypergraph k U} {e : Finset U} (heF : e ∈ F.edges) (hF : #F.edges = 3)
    {e_step : Fin (H.bootstrapTime F) → Finset V} {hcard : ∀ i, #(e_step i) = k}
    (he_step : ∀ i, e_step i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧
      e_step i ∉ (H.bootstrapIter F i.1).edges) :
    #(typeOneCopies H F e (stepGraph e_step hcard)) ≤
      (Fintype.card V) ^ (Fintype.card U - 1) := by
  classical
  set G := stepGraph e_step hcard
  set ℱ₁ := typeOneCopies H F e G
  have hF3 : 3 ≤ #F.edges := by omega
  have hv_ge : k + 1 ≤ Fintype.card U := card_le_of_two_le_edges (by omega : 2 ≤ #F.edges)
  have hfiber : ∀ r ∈ Icc 2 (H.bootstrapTime F),
      #(stepFiber H F ℱ₁ r) ≤ (Fintype.card V) ^ (Fintype.card U - (k + 1)) := by
    intro r hr
    obtain ⟨hne_e, T, hT_card, hT_all⟩ := stepFiber_typeOne_contains_consec heF hF3 he_step hr
    let i_cur : Fin (H.bootstrapTime F) := ⟨r - 1, by have := mem_Icc.mp hr; omega⟩
    let i_prev : Fin (H.bootstrapTime F) := ⟨r - 2, by have := mem_Icc.mp hr; omega⟩
    have hedge_eq : ∀ D ∈ stepFiber H F ℱ₁ r, D.2 = {e_step i_prev, e_step i_cur} := by
      intro D hD
      obtain ⟨hDF, hcur, hprev, -⟩ := hT_all D hD
      obtain ⟨-, hcardD2, -⟩ := mem_copiesIn_props hDF
      have hcard_pair : #({e_step i_prev, e_step i_cur} : Finset (Finset V)) = 2 :=
        card_pair hne_e
      have hcard_er : #(F.eraseEdge e).edges = 2 := by
        have hcard_sub := UniformHypergraph.card_edges_eraseEdge_of_mem heF
        omega
      have hsub_pair : ({e_step i_prev, e_step i_cur} : Finset (Finset V)) ⊆ D.2 :=
        insert_subset hprev (singleton_subset_iff.mpr hcur)
      exact (Finset.eq_of_subset_of_card_le hsub_pair (by omega)).symm
    have hinj : Set.InjOn Prod.fst (stepFiber H F ℱ₁ r : Set (Finset V × Finset (Finset V))) := by
      intro D₁ hD₁ D₂ hD₂ hfst
      exact Prod.ext hfst ((hedge_eq D₁ hD₁).trans (hedge_eq D₂ hD₂).symm)
    have hsub : (stepFiber H F ℱ₁ r).image Prod.fst ⊆
        (((F.eraseEdge e).copiesIn G).image Prod.fst).filter fun S ↦ T ⊆ S := by
      intro S hS
      rcases mem_image.mp hS with ⟨D, hD, rfl⟩
      obtain ⟨hDF, -, -, hTD⟩ := hT_all D hD
      exact mem_filter.mpr ⟨mem_image.mpr ⟨D, hDF, rfl⟩, hTD⟩
    calc
      #(stepFiber H F ℱ₁ r) = #((stepFiber H F ℱ₁ r).image Prod.fst) :=
        (card_image_of_injOn hinj).symm
      _ ≤ #((((F.eraseEdge e).copiesIn G).image Prod.fst).filter fun S ↦ T ⊆ S) := card_le_card hsub
      _ ≤ (Fintype.card V) ^ (Fintype.card U - (k + 1)) :=
        card_vertexSets_containing_le (F.eraseEdge e) G (le_of_eq hT_card.symm)
  have hτ_le : H.bootstrapTime F ≤ (Fintype.card V) ^ k :=
    (H.bootstrapTime_le_choose F).trans (choose_le_pow (Fintype.card V) k)
  calc
    #ℱ₁ = ∑ r ∈ Icc 2 (H.bootstrapTime F), #(stepFiber H F ℱ₁ r) :=
          stepFiber_typeOne_partition heF hF3 he_step
    _ ≤ ∑ _r ∈ Icc 2 (H.bootstrapTime F), (Fintype.card V) ^ (Fintype.card U - (k + 1)) :=
          Finset.sum_le_sum hfiber
    _ = #(Icc 2 (H.bootstrapTime F)) * (Fintype.card V) ^ (Fintype.card U - (k + 1)) := by
          rw [sum_const, smul_eq_mul]
    _ ≤ (Fintype.card V) ^ k * (Fintype.card V) ^ (Fintype.card U - (k + 1)) := by
          refine Nat.mul_le_mul_right _ ?_
          rw [Nat.card_Icc]
          omega
    _ = (Fintype.card V) ^ (k + (Fintype.card U - (k + 1))) := (pow_add ..).symm
    _ = (Fintype.card V) ^ (Fintype.card U - 1) := by congr 1; omega

private lemma two_pow_sub_one_le_factorial {k : ℕ} (hk : 2 ≤ k) : 2 ^ (k - 1) ≤ k.factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = 1 + (m - 1) by omega, pow_add, pow_one]
    rw [hpow]
    exact Nat.mul_le_mul (by omega) ih

/-- Exact constant-`1` Claim 3.2 bound when `Fintype.card U = k + 1` (covering `K_3`, `K_4^{(3)}`,
and every `(k + 1)`-vertex `k`-graph): `#ℱ_1 ≤ (Fintype.card V) ^ (Fintype.card U - 1)`. -/
theorem card_typeOneCopies_le_of_card_eq_add_one {k : ℕ} (hk : 2 ≤ k) {U V : Type*} [Fintype U]
    [Fintype V] [DecidableEq V] {H : UniformHypergraph k V}
    {F : UniformHypergraph k U} {e : Finset U} (heF : e ∈ F.edges) (hF : 3 ≤ #F.edges)
    (hU : Fintype.card U = k + 1)
    {e_step : Fin (H.bootstrapTime F) → Finset V} {hcard : ∀ i, #(e_step i) = k}
    (he_step : ∀ i, e_step i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧
      e_step i ∉ (H.bootstrapIter F i.1).edges) :
    #(typeOneCopies H F e (stepGraph e_step hcard)) ≤
      (Fintype.card V) ^ (Fintype.card U - 1) := by
  classical
  set G := stepGraph e_step hcard
  set ℱ₁ := typeOneCopies H F e G
  have hfiber : ∀ r ∈ Icc 2 (H.bootstrapTime F), #(stepFiber H F ℱ₁ r) ≤ k.factorial := by
    intro r hr
    obtain ⟨hne_e, T, hT_card, hT_all⟩ := stepFiber_typeOne_contains_consec heF hF he_step hr
    let i_cur : Fin (H.bootstrapTime F) := ⟨r - 1, by have := mem_Icc.mp hr; omega⟩
    let i_prev : Fin (H.bootstrapTime F) := ⟨r - 2, by have := mem_Icc.mp hr; omega⟩
    let P : Finset (Finset V) := {e_step i_prev, e_step i_cur}
    have hP_card : #P = 2 := card_pair hne_e
    by_cases hne : (stepFiber H F ℱ₁ r).Nonempty
    · rcases hne with ⟨D₀, hD₀⟩
      have hP_sub : P ⊆ T.powersetCard k := by
        obtain ⟨hDF₀, hcur₀, hprev₀, hTD₀⟩ := hT_all D₀ hD₀
        obtain ⟨φ₀, hD₁₀, -⟩ := exists_emb_of_mem_copiesIn hDF₀
        have hcardD₁₀ : #D₀.1 = k + 1 := by rw [hD₁₀, card_map, card_univ, hU]
        have hTeq : T = D₀.1 := Finset.eq_of_subset_of_card_le hTD₀ (by omega)
        obtain ⟨-, -, hsub_V₀⟩ := mem_copiesIn_props hDF₀
        intro d hd
        rcases mem_insert.mp hd with rfl | hd'
        · exact mem_powersetCard.mpr ⟨hTeq ▸ hsub_V₀ _ hprev₀,
            (H.bootstrapIter F (i_prev.1 + 1)).edge_card _ (he_step i_prev).1⟩
        · rw [mem_singleton.mp hd']
          exact mem_powersetCard.mpr ⟨hTeq ▸ hsub_V₀ _ hcur₀,
            (H.bootstrapIter F (i_cur.1 + 1)).edge_card _ (he_step i_cur).1⟩
      let rem : Finset (Finset V) := (T.powersetCard k) \ P
      have hmap : (stepFiber H F ℱ₁ r).image (fun D ↦ D.2 \ P) ⊆ rem.powerset := by
        intro A hA
        rcases mem_image.mp hA with ⟨D, hD, rfl⟩
        obtain ⟨hDF, -, -, hTD⟩ := hT_all D hD
        obtain ⟨φ, hD1, -⟩ := exists_emb_of_mem_copiesIn hDF
        have hcardD1 : #D.1 = k + 1 := by rw [hD1, card_map, card_univ, hU]
        have hTeq : T = D.1 := Finset.eq_of_subset_of_card_le hTD (by omega)
        obtain ⟨hDsub, -, hsubV⟩ := mem_copiesIn_props hDF
        rw [mem_powerset]
        intro d hd
        rcases mem_sdiff.mp hd with ⟨hdD, hdP⟩
        refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hTeq ▸ hsubV d hdD, ?_⟩, hdP⟩
        exact (stepGraph e_step hcard).edge_card d (hDsub hdD)
      have hinj : Set.InjOn (fun D : Finset V × Finset (Finset V) ↦ D.2 \ P)
          (stepFiber H F ℱ₁ r : Set (Finset V × Finset (Finset V))) := by
        intro D₁ hD₁ D₂ hD₂ hEq
        dsimp only at hEq
        obtain ⟨hDF₁, hcur₁, hprev₁, hTD₁⟩ := hT_all D₁ hD₁
        obtain ⟨hDF₂, hcur₂, hprev₂, hTD₂⟩ := hT_all D₂ hD₂
        obtain ⟨φ₁, hD1₁, -⟩ := exists_emb_of_mem_copiesIn hDF₁
        obtain ⟨φ₂, hD1₂, -⟩ := exists_emb_of_mem_copiesIn hDF₂
        have h1 : T = D₁.1 :=
          Finset.eq_of_subset_of_card_le hTD₁ (by rw [hD1₁, card_map, card_univ, hU, hT_card])
        have h2 : T = D₂.1 :=
          Finset.eq_of_subset_of_card_le hTD₂ (by rw [hD1₂, card_map, card_univ, hU, hT_card])
        have hP1 : P ⊆ D₁.2 := insert_subset hprev₁ (singleton_subset_iff.mpr hcur₁)
        have hP2 : P ⊆ D₂.2 := insert_subset hprev₂ (singleton_subset_iff.mpr hcur₂)
        exact Prod.ext (h1.symm.trans h2)
          (by rw [← sdiff_union_of_subset hP1, ← sdiff_union_of_subset hP2, hEq])
      have hcard_rem : #rem = k - 1 := by
        rw [card_sdiff_of_subset hP_sub, card_powersetCard, hT_card, hP_card,
          Nat.choose_succ_self_right]
        omega
      calc
        #(stepFiber H F ℱ₁ r) = #((stepFiber H F ℱ₁ r).image fun D ↦ D.2 \ P) :=
          (card_image_of_injOn hinj).symm
        _ ≤ #(rem.powerset) := card_le_card hmap
        _ = 2 ^ #rem := card_powerset rem
        _ = 2 ^ (k - 1) := by rw [hcard_rem]
        _ ≤ k.factorial := two_pow_sub_one_le_factorial hk
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]
      exact Nat.zero_le _
  have hτ_le : H.bootstrapTime F ≤ (Fintype.card V).choose k := H.bootstrapTime_le_choose F
  calc
    #ℱ₁ = ∑ r ∈ Icc 2 (H.bootstrapTime F), #(stepFiber H F ℱ₁ r) :=
          stepFiber_typeOne_partition heF hF he_step
    _ ≤ ∑ _r ∈ Icc 2 (H.bootstrapTime F), k.factorial := Finset.sum_le_sum hfiber
    _ = #(Icc 2 (H.bootstrapTime F)) * k.factorial := by rw [sum_const, smul_eq_mul]
    _ ≤ (Fintype.card V).choose k * k.factorial := by
          refine Nat.mul_le_mul_right _ ?_
          rw [Nat.card_Icc]
          omega
    _ = (Fintype.card V).descFactorial k := by
          rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ (Fintype.card V) ^ k := Nat.descFactorial_le_pow _ _
    _ = (Fintype.card V) ^ (Fintype.card U - 1) := by congr 1; omega

/-! ### 4. Claim 3.3 and Upper Bounds on Types 2, 3, and 4 -/

/-- Every Type 2 copy `D ∈ ℱ_2` satisfies `s(e_D) + 1 = i(D)`. -/
theorem bootstrapAddStep_completionEdge_of_mem_typeTwo {k : ℕ} {U V : Type*}
    [Fintype U] [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {F : UniformHypergraph k U} {e : Finset U}
    (heF : e ∈ F.edges) (hF : 3 ≤ #F.edges)
    {e_step : Fin (H.bootstrapTime F) → Finset V} {hcard : ∀ i, #(e_step i) = k}
    (he_step : ∀ i, e_step i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧
      e_step i ∉ (H.bootstrapIter F i.1).edges)
    {D : Finset V × Finset (Finset V)}
    (hD : D ∈ typeTwoCopies H F e (stepGraph e_step hcard)) :
    H.bootstrapAddStep F (copyCompletionEdge F e (stepGraph e_step hcard) D) + 1 =
      copyMaxStep H F D := by
  set G := stepGraph e_step hcard
  rcases mem_filter.mp hD with ⟨hDF, hj_lt_s, hs_lt_i⟩
  obtain ⟨_, _, _, ⟨hi, hmem_i⟩, _, _, hother_le⟩ := copyStep_props heF hF he_step hDF
  obtain ⟨_, _, _, hclos_eD, _, hstep_d⟩ := copyCompletionEdge_props heF he_step hDF
  set s := H.bootstrapAddStep F (copyCompletionEdge F e G D)
  set i := copyMaxStep H F D
  have heD_mem : copyCompletionEdge F e G D ∈ (H.bootstrapIter F s).edges :=
    UniformHypergraph.mem_bootstrapIter_of_bootstrapAddStep_le hclos_eD le_rfl
  have hD_er_sub : D.2.erase (e_step ⟨i - 1, hi⟩) ⊆ (H.bootstrapIter F s).edges := by
    intro d hd
    rcases mem_erase.mp hd with ⟨hne, hdD⟩
    obtain ⟨hD_sub, -, -⟩ := mem_copiesIn_props hDF
    have hd_clos : d ∈ (H.bootstrapClosure F).edges :=
      stepGraph_edges_subset_bootstrapClosure he_step (hD_sub hdD)
    have hle : H.bootstrapAddStep F d ≤ s := le_trans (hother_le d hdD hi hne) (le_of_lt hj_lt_s)
    exact UniformHypergraph.mem_bootstrapIter_of_bootstrapAddStep_le hd_clos hle
  have hadd : e_step ⟨i - 1, hi⟩ ∈ ((H.bootstrapIter F s).bootstrapStep F).edges :=
    hstep_d (e_step ⟨i - 1, hi⟩) hmem_i (H.bootstrapIter F s) heD_mem hD_er_sub
  rw [← UniformHypergraph.bootstrapIter_succ] at hadd
  have hnot_lt : ¬ (s + 1 < i) := by
    intro hlt
    have hmem_prev : e_step ⟨i - 1, hi⟩ ∈ (H.bootstrapIter F (i - 1)).edges :=
      UniformHypergraph.bootstrapIter_mono_nat H F (by omega) hadd
    exact (he_step ⟨i - 1, hi⟩).2 hmem_prev
  omega

/-- Every Type 3 copy `D ∈ ℱ_3` satisfies `s(e_D) = i(D) + 1`. -/
theorem bootstrapAddStep_completionEdge_of_mem_typeThree {k : ℕ} {U V : Type*}
    [Fintype U] [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {F : UniformHypergraph k U} {e : Finset U}
    (heF : e ∈ F.edges) (hF : 3 ≤ #F.edges)
    {e_step : Fin (H.bootstrapTime F) → Finset V} {hcard : ∀ i, #(e_step i) = k}
    (he_step : ∀ i, e_step i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧
      e_step i ∉ (H.bootstrapIter F i.1).edges)
    {D : Finset V × Finset (Finset V)}
    (hD : D ∈ typeThreeCopies H F e (stepGraph e_step hcard)) :
    H.bootstrapAddStep F (copyCompletionEdge F e (stepGraph e_step hcard) D) =
      copyMaxStep H F D + 1 := by
  set G := stepGraph e_step hcard
  rcases mem_filter.mp hD with ⟨hDF, hi_lt_s⟩
  obtain ⟨_, _, _, _, _, hall_le, _⟩ := copyStep_props heF hF he_step hDF
  obtain ⟨_, _, _, _, hstep_eD, _⟩ := copyCompletionEdge_props heF he_step hDF
  set i := copyMaxStep H F D
  have hD_sub_i : D.2 ⊆ (H.bootstrapIter F i).edges := by
    intro d hd
    obtain ⟨hD_sub, -, -⟩ := mem_copiesIn_props hDF
    have hd_clos : d ∈ (H.bootstrapClosure F).edges :=
      stepGraph_edges_subset_bootstrapClosure he_step (hD_sub hd)
    exact UniformHypergraph.mem_bootstrapIter_of_bootstrapAddStep_le hd_clos (hall_le d hd)
  have hadd : copyCompletionEdge F e G D ∈ ((H.bootstrapIter F i).bootstrapStep F).edges :=
    hstep_eD (H.bootstrapIter F i) hD_sub_i
  rw [← UniformHypergraph.bootstrapIter_succ] at hadd
  have hnot_lt : ¬ (i + 1 < H.bootstrapAddStep F (copyCompletionEdge F e G D)) := fun hlt ↦
    UniformHypergraph.notMem_bootstrapIter_of_lt_bootstrapAddStep hlt hadd
  omega

/-- Every Type 4 copy `D ∈ ℱ_4` satisfies `s(e_D) = i(D)`. -/
theorem bootstrapAddStep_completionEdge_of_mem_typeFour {k : ℕ} {U V : Type*}
    [Fintype U] [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {F : UniformHypergraph k U} {e : Finset U}
    {G : UniformHypergraph k V} {D : Finset V × Finset (Finset V)}
    (hD : D ∈ typeFourCopies H F e G) :
    H.bootstrapAddStep F (copyCompletionEdge F e G D) = copyMaxStep H F D :=
  (mem_filter.mp hD).2

private lemma disjoint_completionEdges_of_step_fn {k : ℕ} {U V : Type*} [Fintype U]
    [Fintype V] [DecidableEq V] {H : UniformHypergraph k V} {F : UniformHypergraph k U}
    {e : Finset U} {G : UniformHypergraph k V}
    {𝒮 : Finset (Finset V × Finset (Finset V))} (g : ℕ → ℕ)
    (hg : ∀ D ∈ 𝒮, g (H.bootstrapAddStep F (copyCompletionEdge F e G D)) = copyMaxStep H F D)
    {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
    Disjoint
      ((stepFiber H F 𝒮 r₁).image (copyCompletionEdge F e G))
      ((stepFiber H F 𝒮 r₂).image (copyCompletionEdge F e G)) := by
  rw [Finset.disjoint_left]
  intro d hd₁ hd₂
  rcases mem_image.mp hd₁ with ⟨D₁, hD₁, rfl⟩
  rcases mem_image.mp hd₂ with ⟨D₂, hD₂, hEq⟩
  rcases mem_filter.mp hD₁ with ⟨hD₁_S, hD₁_r⟩
  rcases mem_filter.mp hD₂ with ⟨hD₂_S, hD₂_r⟩
  have h1 : g (H.bootstrapAddStep F (copyCompletionEdge F e G D₁)) = r₁ :=
    (hg D₁ hD₁_S).trans hD₁_r
  have h2 : g (H.bootstrapAddStep F (copyCompletionEdge F e G D₁)) = r₂ := by
    rw [← hEq]
    exact (hg D₂ hD₂_S).trans hD₂_r
  exact hne (h1.symm.trans h2)

/-- **Claim 3.3 (Type 2)**: the completion-edge sets
`{e_D : D ∈ ℱ_2^r}` are pairwise disjoint for distinct `r₁, r₂`. -/
theorem disjoint_completionEdges_typeTwo {k : ℕ} {U V : Type*} [Fintype U]
    [Fintype V] [DecidableEq V] {H : UniformHypergraph k V} {F : UniformHypergraph k U}
    {e : Finset U} (heF : e ∈ F.edges) (hF : 3 ≤ #F.edges)
    {e_step : Fin (H.bootstrapTime F) → Finset V} {hcard : ∀ i, #(e_step i) = k}
    (he_step : ∀ i, e_step i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧
      e_step i ∉ (H.bootstrapIter F i.1).edges)
    {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
    Disjoint
      ((stepFiber H F (typeTwoCopies H F e (stepGraph e_step hcard)) r₁).image
        (copyCompletionEdge F e (stepGraph e_step hcard)))
      ((stepFiber H F (typeTwoCopies H F e (stepGraph e_step hcard)) r₂).image
        (copyCompletionEdge F e (stepGraph e_step hcard))) :=
  disjoint_completionEdges_of_step_fn (· + 1)
    (fun _ hD ↦ bootstrapAddStep_completionEdge_of_mem_typeTwo heF hF he_step hD) hne

/-- **Claim 3.3 (Type 3)**: the completion-edge sets
`{e_D : D ∈ ℱ_3^r}` are pairwise disjoint for distinct `r₁, r₂`. -/
theorem disjoint_completionEdges_typeThree {k : ℕ} {U V : Type*} [Fintype U]
    [Fintype V] [DecidableEq V] {H : UniformHypergraph k V} {F : UniformHypergraph k U}
    {e : Finset U} (heF : e ∈ F.edges) (hF : 3 ≤ #F.edges)
    {e_step : Fin (H.bootstrapTime F) → Finset V} {hcard : ∀ i, #(e_step i) = k}
    (he_step : ∀ i, e_step i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧
      e_step i ∉ (H.bootstrapIter F i.1).edges)
    {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
    Disjoint
      ((stepFiber H F (typeThreeCopies H F e (stepGraph e_step hcard)) r₁).image
        (copyCompletionEdge F e (stepGraph e_step hcard)))
      ((stepFiber H F (typeThreeCopies H F e (stepGraph e_step hcard)) r₂).image
        (copyCompletionEdge F e (stepGraph e_step hcard))) :=
  disjoint_completionEdges_of_step_fn (· - 1)
    (fun _ hD ↦ by rw [bootstrapAddStep_completionEdge_of_mem_typeThree heF hF he_step hD]; simp)
    hne

/-- **Claim 3.3 (Type 4)**: the completion-edge sets
`{e_D : D ∈ ℱ_4^r}` are pairwise disjoint for distinct `r₁, r₂`. -/
theorem disjoint_completionEdges_typeFour {k : ℕ} {U V : Type*} [Fintype U]
    [Fintype V] [DecidableEq V] {H : UniformHypergraph k V} {F : UniformHypergraph k U}
    {e : Finset U} {G : UniformHypergraph k V} {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
    Disjoint
      ((stepFiber H F (typeFourCopies H F e G) r₁).image (copyCompletionEdge F e G))
      ((stepFiber H F (typeFourCopies H F e G) r₂).image (copyCompletionEdge F e G)) :=
  disjoint_completionEdges_of_step_fn id
    (fun _ hD ↦ bootstrapAddStep_completionEdge_of_mem_typeFour hD) hne

private lemma card_type_le_of_disjoint_completionEdges {k : ℕ} {U V : Type*} [Fintype U]
    [Fintype V] [DecidableEq V] {H : UniformHypergraph k V}
    {F : UniformHypergraph k U} {e : Finset U} (heF : e ∈ F.edges) (hF : 3 ≤ #F.edges)
    {e_step : Fin (H.bootstrapTime F) → Finset V} {hcard : ∀ i, #(e_step i) = k}
    (he_step : ∀ i, e_step i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧
      e_step i ∉ (H.bootstrapIter F i.1).edges)
    {𝒮 : Finset (Finset V × Finset (Finset V))}
    (h𝒮_sub : 𝒮 ⊆ (F.eraseEdge e).copiesIn (stepGraph e_step hcard))
    (hdisj : ∀ r₁ r₂, r₁ ≠ r₂ →
      Disjoint
        ((stepFiber H F 𝒮 r₁).image (copyCompletionEdge F e (stepGraph e_step hcard)))
        ((stepFiber H F 𝒮 r₂).image (copyCompletionEdge F e (stepGraph e_step hcard)))) :
    #𝒮 ≤ (Fintype.card U).descFactorial (k + 1) * (Fintype.card V) ^ (Fintype.card U - 1) := by
  classical
  set G := stepGraph e_step hcard
  set C := (Fintype.card U).descFactorial (k + 1)
  have hv_ge : k + 1 ≤ Fintype.card U := card_le_of_two_le_edges (by omega : 2 ≤ #F.edges)
  let E : ℕ → Finset (Finset V) := fun r ↦ (stepFiber H F 𝒮 r).image (copyCompletionEdge F e G)
  have hfiber_le : ∀ r ∈ Icc 2 (H.bootstrapTime F),
      #(stepFiber H F 𝒮 r) ≤ #(E r) * (C * (Fintype.card V) ^ (Fintype.card U - (k + 1))) := by
    intro r hr
    have hr2 : 2 ≤ r := (mem_Icc.mp hr).1
    have hrτ : r ≤ H.bootstrapTime F := (mem_Icc.mp hr).2
    let i_cur : Fin (H.bootstrapTime F) := ⟨r - 1, by omega⟩
    have hsplit : #(stepFiber H F 𝒮 r) =
        ∑ d ∈ E r, #((stepFiber H F 𝒮 r).filter fun D ↦ copyCompletionEdge F e G D = d) := by
      rw [← card_biUnion]
      · congr 1
        ext D
        simp only [mem_biUnion, E, mem_image, mem_filter]
        refine ⟨fun hD ↦ ⟨copyCompletionEdge F e G D, ⟨D, hD, rfl⟩, hD, rfl⟩,
          fun ⟨_, _, hD, _⟩ ↦ hD⟩
      · intro d₁ _ d₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro D h₁ h₂
        exact hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
    rw [hsplit]
    calc
      ∑ d ∈ E r, #((stepFiber H F 𝒮 r).filter fun D ↦ copyCompletionEdge F e G D = d)
          ≤ ∑ _d ∈ E r, C * (Fintype.card V) ^ (Fintype.card U - (k + 1)) := by
            refine Finset.sum_le_sum fun d hd ↦ ?_
            rcases mem_image.mp hd with ⟨D₀, hD₀_fib, rfl⟩
            rcases mem_filter.mp hD₀_fib with ⟨hD₀_S, hD₀_r⟩
            have hD₀_F : D₀ ∈ (F.eraseEdge e).copiesIn G := h𝒮_sub hD₀_S
            obtain ⟨_, _, _, ⟨hi₀, hmem_i₀⟩, _, _, _⟩ := copyStep_props heF hF he_step hD₀_F
            obtain ⟨hcard_d, _, hnot_d, _, _, _⟩ := copyCompletionEdge_props heF he_step hD₀_F
            have he_cur_mem₀ : e_step i_cur ∈ D₀.2 := by
              have hidx : (⟨copyMaxStep H F D₀ - 1, hi₀⟩ : Fin (H.bootstrapTime F)) = i_cur :=
                Fin.ext (by simp [i_cur, hD₀_r])
              exact hidx ▸ hmem_i₀
            have hd_ne : copyCompletionEdge F e G D₀ ≠ e_step i_cur := fun hEq ↦
              hnot_d (hEq.symm ▸ he_cur_mem₀)
            have hc_cur : #(e_step i_cur) = k :=
              (H.bootstrapIter F (i_cur.1 + 1)).edge_card _ (he_step i_cur).1
            set T := copyCompletionEdge F e G D₀ ∪ e_step i_cur
            have hT_card : k + 1 ≤ #T := by
              have hnot_sub : ¬ copyCompletionEdge F e G D₀ ⊆ e_step i_cur := fun hsub ↦ by
                have hcd : #(copyCompletionEdge F e G D₀) = k := hcard_d
                exact hd_ne (Finset.eq_of_subset_of_card_le hsub (by omega))
              obtain ⟨v, hv₁, hv₂⟩ := Finset.not_subset.mp hnot_sub
              have hsub_ins : insert v (e_step i_cur) ⊆ T :=
                insert_subset (mem_union_left _ hv₁) subset_union_right
              have hins_card : #(insert v (e_step i_cur)) = k + 1 := by
                rw [card_insert_of_notMem hv₂, hc_cur]
              exact hins_card ▸ card_le_card hsub_ins
            have hsub_T :
                (stepFiber H F 𝒮 r).filter
                    (fun D ↦ copyCompletionEdge F e G D = copyCompletionEdge F e G D₀) ⊆
                  ((F.eraseEdge e).copiesIn G).filter (fun D ↦ T ⊆ D.1) := by
              intro D hD
              rcases mem_filter.mp hD with ⟨hD_fib, hD_e⟩
              rcases mem_filter.mp hD_fib with ⟨hD_S, hD_r⟩
              have hDF : D ∈ (F.eraseEdge e).copiesIn G := h𝒮_sub hD_S
              refine mem_filter.mpr ⟨hDF, ?_⟩
              obtain ⟨_, _, _, ⟨hi, hmem_i⟩, _, _, _⟩ := copyStep_props heF hF he_step hDF
              obtain ⟨_, hsub_eD, _, _, _, _⟩ := copyCompletionEdge_props heF he_step hDF
              obtain ⟨_, _, hsub_V⟩ := mem_copiesIn_props hDF
              have he_cur_mem : e_step i_cur ∈ D.2 := by
                have hidx : (⟨copyMaxStep H F D - 1, hi⟩ : Fin (H.bootstrapTime F)) = i_cur :=
                  Fin.ext (by simp [i_cur, hD_r])
                exact hidx ▸ hmem_i
              exact union_subset (hD_e ▸ hsub_eD) (hsub_V (e_step i_cur) he_cur_mem)
            exact (card_le_card hsub_T).trans
              (card_copiesIn_containing_le (F.eraseEdge e) G hT_card)
      _ = #(E r) * (C * (Fintype.card V) ^ (Fintype.card U - (k + 1))) := by
            rw [sum_const, smul_eq_mul]
  have hsum_E : ∑ r ∈ Icc 2 (H.bootstrapTime F), #(E r) ≤ (Fintype.card V).choose k := by
    rw [← card_biUnion (fun r₁ _ r₂ _ hne ↦ hdisj r₁ r₂ hne)]
    have hsub_pow :
        (Icc 2 (H.bootstrapTime F)).biUnion E ⊆ (univ : Finset V).powersetCard k := by
      intro d hd
      rcases mem_biUnion.mp hd with ⟨r, _, hdr⟩
      rcases mem_image.mp hdr with ⟨D, hD_fib, rfl⟩
      have hDF : D ∈ (F.eraseEdge e).copiesIn G := h𝒮_sub (mem_filter.mp hD_fib).1
      obtain ⟨hcard_d, _, _, _, _, _⟩ := copyCompletionEdge_props heF he_step hDF
      exact mem_powersetCard.mpr ⟨subset_univ _, hcard_d⟩
    exact (card_le_card hsub_pow).trans (by rw [card_powersetCard, card_univ])
  have hpart : #𝒮 = ∑ r ∈ Icc 2 (H.bootstrapTime F), #(stepFiber H F 𝒮 r) := by
    rw [← card_biUnion]
    · congr 1
      ext D
      simp only [mem_biUnion, mem_Icc, stepFiber, mem_filter]
      refine ⟨fun hDS ↦ ?_, fun ⟨_, _, hDS, _⟩ ↦ hDS⟩
      obtain ⟨hj_ge, hj_lt_i, hi_le, _, _, _, _⟩ := copyStep_props heF hF he_step (h𝒮_sub hDS)
      exact ⟨copyMaxStep H F D, ⟨by omega, hi_le⟩, hDS, rfl⟩
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro D h₁ h₂
      exact hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  have hch_le : (Fintype.card V).choose k ≤ (Fintype.card V) ^ k :=
    choose_le_pow (Fintype.card V) k
  calc
    #𝒮 = ∑ r ∈ Icc 2 (H.bootstrapTime F), #(stepFiber H F 𝒮 r) := hpart
    _ ≤ ∑ r ∈ Icc 2 (H.bootstrapTime F),
          #(E r) * (C * (Fintype.card V) ^ (Fintype.card U - (k + 1))) :=
          Finset.sum_le_sum hfiber_le
    _ = (∑ r ∈ Icc 2 (H.bootstrapTime F), #(E r)) *
          (C * (Fintype.card V) ^ (Fintype.card U - (k + 1))) := (Finset.sum_mul ..).symm
    _ ≤ (Fintype.card V) ^ k * (C * (Fintype.card V) ^ (Fintype.card U - (k + 1))) :=
          Nat.mul_le_mul_right _ (hsum_E.trans hch_le)
    _ = C * ((Fintype.card V) ^ k * (Fintype.card V) ^ (Fintype.card U - (k + 1))) := by ring
    _ = C * (Fintype.card V) ^ (k + (Fintype.card U - (k + 1))) := by rw [pow_add]
    _ = C * (Fintype.card V) ^ (Fintype.card U - 1) := by congr 2; omega

/-- Upper bound on Type 2 copies (`eq:Falpha`, `α = 2`). -/
theorem card_typeTwoCopies_le {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] {H : UniformHypergraph k V} {F : UniformHypergraph k U} {e : Finset U}
    (heF : e ∈ F.edges) (hF : 3 ≤ #F.edges)
    {e_step : Fin (H.bootstrapTime F) → Finset V} {hcard : ∀ i, #(e_step i) = k}
    (he_step : ∀ i, e_step i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧
      e_step i ∉ (H.bootstrapIter F i.1).edges) :
    #(typeTwoCopies H F e (stepGraph e_step hcard)) ≤
      (Fintype.card U).descFactorial (k + 1) * (Fintype.card V) ^ (Fintype.card U - 1) :=
  card_type_le_of_disjoint_completionEdges heF hF he_step (filter_subset _ _)
    fun _ _ hne ↦ disjoint_completionEdges_typeTwo heF hF he_step hne

/-- Upper bound on Type 3 copies (`eq:Falpha`, `α = 3`). -/
theorem card_typeThreeCopies_le {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] {H : UniformHypergraph k V} {F : UniformHypergraph k U} {e : Finset U}
    (heF : e ∈ F.edges) (hF : 3 ≤ #F.edges)
    {e_step : Fin (H.bootstrapTime F) → Finset V} {hcard : ∀ i, #(e_step i) = k}
    (he_step : ∀ i, e_step i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧
      e_step i ∉ (H.bootstrapIter F i.1).edges) :
    #(typeThreeCopies H F e (stepGraph e_step hcard)) ≤
      (Fintype.card U).descFactorial (k + 1) * (Fintype.card V) ^ (Fintype.card U - 1) :=
  card_type_le_of_disjoint_completionEdges heF hF he_step (filter_subset _ _)
    fun _ _ hne ↦ disjoint_completionEdges_typeThree heF hF he_step hne

/-- Upper bound on Type 4 copies (`eq:Falpha`, `α = 4`). -/
theorem card_typeFourCopies_le {k : ℕ} {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq V] {H : UniformHypergraph k V} {F : UniformHypergraph k U} {e : Finset U}
    (heF : e ∈ F.edges) (hF : 3 ≤ #F.edges)
    {e_step : Fin (H.bootstrapTime F) → Finset V} {hcard : ∀ i, #(e_step i) = k}
    (he_step : ∀ i, e_step i ∈ (H.bootstrapIter F (i.1 + 1)).edges ∧
      e_step i ∉ (H.bootstrapIter F i.1).edges) :
    #(typeFourCopies H F e (stepGraph e_step hcard)) ≤
      (Fintype.card U).descFactorial (k + 1) * (Fintype.card V) ^ (Fintype.card U - 1) :=
  card_type_le_of_disjoint_completionEdges heF hF he_step (filter_subset _ _)
    fun _ _ hne ↦ disjoint_completionEdges_typeFour hne

/-! ### 5. Main Hypergraph Theorem (Theorem 1.3) -/

/-- **Theorem 1.3 (`arXiv:2604.22630v1`, Introduction & Section 3)**:
for every integer `k ≥ 2`, every finite `k`-uniform hypergraph `F`, every hyperedge `e ∈ F.edges`,
and every `ε > 0`, there exists `n₀ : ℕ` such that
`M_F(n) ≤ (π(F - e) + ε) * n.choose k` for all `n ≥ n₀`. -/
theorem maxBootstrapTime_le_turanDensity_eraseEdge_add_eps {k : ℕ} (hk : 2 ≤ k)
    {U : Type*} [Fintype U]
    (F : UniformHypergraph k U) {e : Finset U} (he : e ∈ F.edges)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (F.maxBootstrapTime n : ℝ) ≤
        ((F.eraseEdge e).singleTuranDensity + ε) * (n.choose k : ℝ) := by
  classical
  by_cases hsmall : #F.edges ≤ 2
  · rcases Nat.lt_or_eq_of_le hsmall with hlt2 | heq2
    · have h1 : #F.edges ≤ 1 := by omega
      refine ⟨max (k + 1) (Nat.ceil (1 / ε) + 1), fun n hn ↦ ?_⟩
      have hkn : k + 1 ≤ n := le_trans (le_max_left _ _) hn
      have hn_eps : (1 / ε) ≤ (n : ℝ) := by
        have hle : Nat.ceil (1 / ε) ≤ n := by
          have := le_trans (le_max_right _ _) hn
          omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
      have h1_le : (1 : ℝ) ≤ ε * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hn_eps (le_of_lt hε)
        rwa [mul_one_div_cancel (ne_of_gt hε)] at this
      have hch : (n : ℝ) ≤ (n.choose k : ℝ) := by
        exact_mod_cast choose_ge_self (by omega : 1 ≤ k) hkn
      have hpi : 0 ≤ (F.eraseEdge e).singleTuranDensity :=
        UniformHypergraph.singleTuranDensity_nonneg (F.eraseEdge e)
      have hbt : (F.maxBootstrapTime n : ℝ) ≤ 1 := by
        exact_mod_cast maxBootstrapTime_le_one_of_card_edges_le_one F h1 n
      have hch_nonneg : (0 : ℝ) ≤ (n.choose k : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hF2 : 2 ≤ #F.edges := by omega
      have hpiF : F.singleTuranDensity = 0 :=
        UniformHypergraph.singleTuranDensity_eq_zero_of_card_edges_le_two hsmall
      have htend : Tendsto (fun n : ℕ ↦ (F.singleTuranNumber n : ℝ) / (n.choose k : ℝ))
          atTop (𝓝 0) := hpiF ▸ UniformHypergraph.tendsto_singleTuranNumber_div_choose F
      have hev : ∀ᶠ n : ℕ in atTop,
          (F.singleTuranNumber n : ℝ) / (n.choose k : ℝ) < ε / 2 :=
        htend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))
      rcases Filter.eventually_atTop.mp hev with ⟨n₁, hn₁⟩
      refine ⟨max n₁ k, fun n hn ↦ ?_⟩
      have hn_ge₁ : n₁ ≤ n := le_trans (le_max_left _ _) hn
      have hkn : k ≤ n := le_trans (le_max_right _ _) hn
      have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
      have hdiv_lt : (F.singleTuranNumber n : ℝ) / (n.choose k : ℝ) < ε / 2 := hn₁ n hn_ge₁
      have hmul : (F.singleTuranNumber n : ℝ) < (ε / 2) * (n.choose k : ℝ) :=
        (div_lt_iff₀ hch_pos).mp hdiv_lt
      have hbt : (F.maxBootstrapTime n : ℝ) ≤ 2 * (F.singleTuranNumber n : ℝ) := by
        exact_mod_cast maxBootstrapTime_le_two_mul_singleTuranNumber F hF2 n
      have hpi : 0 ≤ (F.eraseEdge e).singleTuranDensity :=
        UniformHypergraph.singleTuranDensity_nonneg (F.eraseEdge e)
      nlinarith
  · have hF3 : 3 ≤ #F.edges := by omega
    have hv_ge : k + 1 ≤ Fintype.card U := card_le_of_two_le_edges (by omega : 2 ≤ #F.edges)
    set Fminus := F.eraseEdge e
    obtain ⟨δ, hδ, n₁, hsup⟩ := UniformHypergraph.exists_supersaturation_single.{0} Fminus hε
    set C : ℕ := (Fintype.card U).descFactorial (k + 1)
    refine ⟨max (max n₁ (k + 1)) (Nat.ceil ((4 * (C : ℝ)) / δ) + 1), fun n hn ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hn₁ : n₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
    have hn_pos : 0 < n := by
      have := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
      omega
    have hn_C : (4 * (C : ℝ)) / δ < (n : ℝ) := by
      have h1 : Nat.ceil ((4 * (C : ℝ)) / δ) < n := by
        have := le_trans (le_max_right _ _) hn
        omega
      exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
    obtain ⟨H, hH⟩ := F.exists_bootstrapTime_eq_maxBootstrapTime n
    obtain ⟨e_step, he_step⟩ := exists_stepEdges_of_bootstrapTime H F
    set G := stepGraph e_step (stepEdges_card he_step)
    have hG_edges : (Fminus.singleTuranDensity + ε) * ((Fintype.card (Fin n)).choose k : ℝ) ≤
        (#G.edges : ℝ) := by
      rw [Fintype.card_fin, card_edges_stepGraph he_step, hH]
      exact le_of_lt hlt
    have hlow : δ * (n : ℝ) ^ Fintype.card U ≤ (#(Fminus.copiesIn G) : ℝ) := by
      simpa [Fintype.card_fin] using (hsup G (by simpa using hn₁) hG_edges).1
    have h1 := card_typeOneCopies_le he hF3 (hcard := stepEdges_card he_step) he_step
    have h2 := card_typeTwoCopies_le he hF3 (hcard := stepEdges_card he_step) he_step
    have h3 := card_typeThreeCopies_le he hF3 (hcard := stepEdges_card he_step) he_step
    have h4 := card_typeFourCopies_le he hF3 (hcard := stepEdges_card he_step) he_step
    have hcov := card_copiesIn_le_sum_four_types H F e G
    have hupper_nat : #(Fminus.copiesIn G) ≤ 4 * C * n ^ (Fintype.card U - 1) := by
      simp only [Fintype.card_fin] at h1 h2 h3 h4
      change #(Fminus.copiesIn G) ≤ _ at hcov
      linarith
    have hupper : (#(Fminus.copiesIn G) : ℝ) ≤ 4 * (C : ℝ) * (n : ℝ) ^ (Fintype.card U - 1) := by
      exact_mod_cast hupper_nat
    have hpow_split : (n : ℝ) ^ Fintype.card U = (n : ℝ) * (n : ℝ) ^ (Fintype.card U - 1) := by
      conv_lhs => rw [show Fintype.card U = 1 + (Fintype.card U - 1) by omega, pow_add, pow_one]
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (Fintype.card U - 1) := by positivity
    have hcomb : δ * (n : ℝ) * (n : ℝ) ^ (Fintype.card U - 1) ≤
        4 * (C : ℝ) * (n : ℝ) ^ (Fintype.card U - 1) := by
      have := hlow.trans hupper
      rw [hpow_split] at this
      linarith
    have hδn_le : δ * (n : ℝ) ≤ 4 * (C : ℝ) := le_of_mul_le_mul_right hcomb hpow_pos
    have hδn_gt : 4 * (C : ℝ) < δ * (n : ℝ) := by
      have := mul_lt_mul_of_pos_left hn_C hδ
      rwa [mul_div_cancel₀ _ (ne_of_gt hδ)] at this
    linarith

end Papers.arxiv_2604_22630
