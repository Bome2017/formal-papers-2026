module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtas, Magda Dettlaff, Hanna
   Furmanczyk, Aleksandra Laskowska, "Majority C-coloring of graphs", arXiv:2604.20752,
   https://arxiv.org/abs/2604.20752. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2604_20752.Basic
public import Papers.arxiv_2604_20752.BasicGraphClasses
public import Papers.arxiv_2604_20752.BoundsAndEdgeDeletion

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Sufficient Conditions, Edge-Stability, and Edge-Criticality

This module formalizes Section 6 (`thm:partitionable` / `thm:girth`, `cor:4reg`) and Section 7.2
($\overline{\chi}_{\geqslant}$-edge-stability, $\overline{\chi}_{\geqslant}$-edge-criticality,
`prop:critical`, and `conj:criticality` with supporting families) from Csilla Bujtás, Magda
Dettlaff, Hanna Furmańczyk, and Aleksandra Laskowska, *"Majority C-coloring of graphs"*
(`arXiv:2604.20752`).

## Main declarations

- **Sufficient conditions for $\overline{\chi}_{\geqslant}(G) \ge 2$ (`sec:sufficient`)**:
  - `exists_two_coloring_of_cohesive_bound_step`, `exists_two_coloring_of_cohesive_bound`:
    greedy extension of a cohesive initial vertex set into a valid 2-coloring when the boundary
    cut-edge bound leaves an unabsorbed vertex.
  - `two_le_majorityCChromaticNum_of_cliqueNum` (`thm:partitionable` (i)):
    clique-number and order threshold implying $\overline{\chi}_{\geqslant}(G) \ge 2$.
  - `three_mul_egirth_lt_card_iff`, `two_le_majorityCChromaticNum_of_girth`,
    `two_le_majorityCChromaticNum_of_egirth` (`thm:partitionable` / `thm:girth` (ii)):
    maximum-degree $\le 4$ and girth threshold $3g(G) < |V(G)|$.
  - `not_isAcyclic_of_nonempty_isRegularOfDegree`, `two_mul_egirth_add_one_le_card_iff`,
    `two_le_majorityCChromaticNum_of_four_regular_girth`,
    `two_le_majorityCChromaticNum_of_four_regular_egirth` (`cor:4reg`):
    $4$-regular graphs with $|V(G)| \ge 2g(G) + 1$.
- **$\overline{\chi}_{\geqslant}$-edge-stability and $\overline{\chi}_{\geqslant}$-edge-criticality
  (Section 7.2)**:
  - `edgeStabilityMC`, `majorityCChromaticNum_deleteEdges_eq_of_lt_edgeStabilityMC`,
    `edgeStabilityMC_pos_iff`, `edgeStabilityMC_eq_of_minimal`: edge-stability parameter
    $es_{\overline{\chi}_{\geqslant}}(G)$ and path evaluations `edgeStabilityMC_pathGraph_one`,
    `edgeStabilityMC_pathGraph_two`, `majorityCChromaticNum_pathGraph_odd_delete_pendant`,
    `edgeStabilityMC_pathGraph_odd`, `edgeStabilityMC_pathGraph_four`,
    `majorityCChromaticNum_pathGraph_six_deleteEdge`, `edgeStabilityMC_pathGraph_six`,
    `edgeStabilityMC_pathGraph_even_ge_six`, `edgeStabilityMC_pathGraph_ge_five`.
  - `IsMCEdgeCritical`, `isMCEdgeCritical_subdividedStar_odd`,
    `not_isMCEdgeCritical_subdividedStar_even`, `exists_deleteEdge_ge_majorityCChromaticNum`
    (`prop:critical`).
  - `CriticalityConjectureAt`, `CriticalityConjecture` (`conj:criticality`), with proofs for
    odd subdivided stars (`criticalityConjectureAt_subdividedStar_odd`) and cycles
    (`majorityCChromaticNum_cycleGraph_deleteEdge`, `criticalityConjectureAt_cycleGraph`).

## Source correspondence

Corresponds to Section 6 (`thm:partitionable`, `thm:girth`, `cor:4reg`, lines 1059–1120) and
Section 7.2 (`prop:critical`, `conj:criticality`, and accompanying examples, lines 1145–1200) of
`arXiv:2604.20752`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_20752

open SimpleGraph

/-! ### Section 6: Sufficient Conditions for $\overline{\chi}_{\geqslant}(G) \ge 2$ -/

section SufficientConditions

private lemma card_neighborFinset_inter_add_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (v : V) :
    #(G.neighborFinset v ∩ X) + #(G.neighborFinset v \ X) = G.degree v := by
  rw [Finset.card_inter_add_card_sdiff (G.neighborFinset v) X,
    SimpleGraph.card_neighborFinset_eq_degree]

private lemma card_interedges_eq_sum_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    #(G.interedges X (Finset.univ \ X)) = ∑ u ∈ X, #(G.neighborFinset u \ X) := by
  have heq : G.interedges X (Finset.univ \ X) =
      X.biUnion fun u ↦ (G.neighborFinset u \ X).map ⟨(u, ·), Prod.mk_right_injective u⟩ := by
    ext ⟨a, b⟩
    simp only [SimpleGraph.mk_mem_interedges_iff, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_map, SimpleGraph.mem_neighborFinset,
      Function.Embedding.coeFn_mk, Prod.ext_iff]
    constructor
    · rintro ⟨ha, hb, hadj⟩
      exact ⟨a, ha, b, ⟨hadj, hb⟩, rfl, rfl⟩
    · rintro ⟨u, hu, w, ⟨hadj, hw⟩, rfl, rfl⟩
      exact ⟨hu, hw, hadj⟩
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ ↦ Finset.card_map _
  · intro u _ v _ huv
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨b₁, _, rfl⟩ := Finset.mem_map.mp hp1
    obtain ⟨b₂, _, heq'⟩ := Finset.mem_map.mp hp2
    exact huv (Prod.ext_iff.mp heq').1.symm

private lemma card_interedges_insert_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X : Finset V} {v₀ : V} (hv₀ : v₀ ∉ X) :
    #(G.interedges (insert v₀ X) (Finset.univ \ insert v₀ X)) + #(G.neighborFinset v₀ ∩ X) =
      #(G.interedges X (Finset.univ \ X)) + #(G.neighborFinset v₀ \ X) := by
  let E₁ := G.interedges X (Finset.univ \ X)
  let E₂ := G.interedges (insert v₀ X) (Finset.univ \ insert v₀ X)
  have hsplit₁ : #{p ∈ E₁ | p.2 = v₀} + #{p ∈ E₁ | p.2 ≠ v₀} = #E₁ :=
    Finset.card_filter_add_card_filter_not (fun p : V × V ↦ p.2 = v₀)
  have hsplit₂ : #{p ∈ E₂ | p.1 = v₀} + #{p ∈ E₂ | p.1 ≠ v₀} = #E₂ :=
    Finset.card_filter_add_card_filter_not (fun p : V × V ↦ p.1 = v₀)
  have hcard₁ : #{p ∈ E₁ | p.2 = v₀} = #(G.neighborFinset v₀ ∩ X) := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpE, hp2⟩ := Finset.mem_filter.mp hp
      rw [SimpleGraph.mem_interedges_iff] at hpE
      refine Finset.mem_inter.mpr ⟨?_, hpE.1⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hp2 ▸ hpE.2.2.symm
    · intro p₁ hp₁ p₂ hp₂ heq
      exact Prod.ext heq ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
    · intro u hu
      obtain ⟨hadj, huX⟩ := Finset.mem_inter.mp hu
      rw [SimpleGraph.mem_neighborFinset] at hadj
      refine ⟨(u, v₀), Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
      rw [SimpleGraph.mk_mem_interedges_iff]
      exact ⟨huX, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₀, hv₀⟩, hadj.symm⟩
  have hcard₂ : #{p ∈ E₂ | p.1 = v₀} = #(G.neighborFinset v₀ \ X) := by
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpE, hp1⟩ := Finset.mem_filter.mp hp
      rw [SimpleGraph.mem_interedges_iff] at hpE
      have hp2_not : p.2 ∉ X := fun hx ↦
        (Finset.mem_sdiff.mp hpE.2.1).2 (Finset.mem_insert_of_mem hx)
      refine Finset.mem_sdiff.mpr ⟨?_, hp2_not⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hp1 ▸ hpE.2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
    · intro w hw
      obtain ⟨hadj, hwX⟩ := Finset.mem_sdiff.mp hw
      rw [SimpleGraph.mem_neighborFinset] at hadj
      refine ⟨(v₀, w), Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
      rw [SimpleGraph.mk_mem_interedges_iff]
      refine ⟨Finset.mem_insert_self v₀ X, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩, hadj⟩
      simp [hadj.ne.symm, hwX]
  have hmid : {p ∈ E₂ | p.1 ≠ v₀} = {p ∈ E₁ | p.2 ≠ v₀} := by
    ext ⟨a, b⟩
    simp only [E₁, E₂, Finset.mem_filter, SimpleGraph.mk_mem_interedges_iff, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨⟨ha | ha, hb, hadj⟩, hane⟩
      · exact absurd ha hane
      · exact ⟨⟨ha, fun hbX ↦ hb (Or.inr hbX), hadj⟩, fun hbv ↦ hb (Or.inl hbv)⟩
    · rintro ⟨⟨ha, hbX, hadj⟩, hbne⟩
      refine ⟨⟨Or.inr ha, ?_, hadj⟩, fun h ↦ hv₀ (h ▸ ha)⟩
      rintro (rfl | h)
      · exact hbne rfl
      · exact hbX h
  have hmid_card : #{p ∈ E₂ | p.1 ≠ v₀} = #{p ∈ E₁ | p.2 ≠ v₀} := congrArg Finset.card hmid
  change #E₂ + #(G.neighborFinset v₀ ∩ X) = #E₁ + #(G.neighborFinset v₀ \ X)
  omega

/-- Parameterized greedy-extension lemma: starting from a nonempty set `X₁` whose vertices each
have at least half of their neighbors inside `X₁`, if every boundary augmentation step drops the
cut-edge count by at least `step ≥ 1` and `step * #X₁ + m₁ < step * |V|`, then greedy extension
terminates with a proper superset `X_f ≠ Finset.univ` yielding a 2-color majority $C$-coloring. -/
theorem exists_two_coloring_of_cohesive_bound_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {step : ℕ} (hstep_pos : 1 ≤ step)
    {X₁ : Finset V} (hX₁_ne : X₁.Nonempty)
    (hX₁_coh : ∀ u ∈ X₁, G.degree u ≤ 2 * #(G.neighborFinset u ∩ X₁))
    (hstep : ∀ X : Finset V, X₁ ⊆ X → ∀ v ∉ X,
      G.degree v < 2 * #(G.neighborFinset v ∩ X) →
      #(G.neighborFinset v \ X) + step ≤ #(G.neighborFinset v ∩ X))
    (hbound : step * #X₁ + #(G.interedges X₁ (Finset.univ \ X₁)) < step * Fintype.card V) :
    2 ≤ majorityCChromaticNum G := by
  let m₁ := #(G.interedges X₁ (Finset.univ \ X₁))
  let ℱ : Finset (Finset V) := Finset.univ.filter fun X ↦
    X₁ ⊆ X ∧ (∀ u ∈ X, G.degree u ≤ 2 * #(G.neighborFinset u ∩ X)) ∧
      step * #X + #(G.interedges X (Finset.univ \ X)) ≤ step * #X₁ + m₁
  have hX₁_mem : X₁ ∈ ℱ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ X₁, Finset.Subset.rfl, hX₁_coh, le_rfl⟩
  obtain ⟨Xf, hXf_mem, hXf_max⟩ := Finset.exists_max_image ℱ Finset.card ⟨X₁, hX₁_mem⟩
  obtain ⟨hX₁_sub, hXf_coh, hXf_inv⟩ := (Finset.mem_filter.mp hXf_mem).2
  let B : Finset V := Finset.univ \ Xf
  have hXf_lt_card : #Xf < Fintype.card V := by
    have hmul : step * #Xf < step * Fintype.card V := by
      calc step * #Xf
          ≤ step * #Xf + #(G.interedges Xf (Finset.univ \ Xf)) := Nat.le_add_right _ _
        _ ≤ step * #X₁ + m₁ := hXf_inv
        _ < step * Fintype.card V := hbound
    exact (Nat.mul_lt_mul_left hstep_pos).mp hmul
  have hB_ne : B.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hB_empty
    have hXf_univ : Xf = Finset.univ := by
      ext v
      simp only [Finset.mem_univ, iff_true]
      by_contra hv
      have hmem : v ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      rw [hB_empty] at hmem
      exact Finset.notMem_empty v hmem
    rw [hXf_univ, Finset.card_univ] at hXf_lt_card
    exact (lt_irrefl _) hXf_lt_card
  have hB_coh : ∀ v ∈ B, 2 * #(G.neighborFinset v ∩ Xf) ≤ G.degree v := by
    intro v hvB
    by_contra hlt
    push Not at hlt
    have hv_not : v ∉ Xf := (Finset.mem_sdiff.mp hvB).2
    let X' := insert v Xf
    have hX'_sub : Xf ⊆ X' := Finset.subset_insert v Xf
    have hX'_coh : ∀ u ∈ X', G.degree u ≤ 2 * #(G.neighborFinset u ∩ X') := by
      intro u hu
      have hle : #(G.neighborFinset u ∩ Xf) ≤ #(G.neighborFinset u ∩ X') :=
        Finset.card_le_card (Finset.inter_subset_inter_left hX'_sub)
      rcases Finset.mem_insert.mp hu with rfl | huXf
      · omega
      · have hu_coh := hXf_coh u huXf; omega
    have hcut_drop : #(G.interedges X' (Finset.univ \ X')) + #(G.neighborFinset v ∩ Xf) =
        #(G.interedges Xf (Finset.univ \ Xf)) + #(G.neighborFinset v \ Xf) :=
      card_interedges_insert_sdiff G hv_not
    have hgap := hstep Xf hX₁_sub v hv_not hlt
    have hdrop : step + #(G.interedges X' (Finset.univ \ X')) ≤
        #(G.interedges Xf (Finset.univ \ Xf)) := by omega
    have hcard_X' : #X' = #Xf + 1 := Finset.card_insert_of_notMem hv_not
    have hX'_inv : step * #X' + #(G.interedges X' (Finset.univ \ X')) ≤ step * #X₁ + m₁ := by
      calc step * #X' + #(G.interedges X' (Finset.univ \ X'))
          = step * #Xf + (step + #(G.interedges X' (Finset.univ \ X'))) := by
            rw [hcard_X', mul_add, mul_one, add_assoc]
        _ ≤ step * #Xf + #(G.interedges Xf (Finset.univ \ Xf)) := Nat.add_le_add_left hdrop _
        _ ≤ step * #X₁ + m₁ := hXf_inv
    have hX'_mem : X' ∈ ℱ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ X', hX₁_sub.trans hX'_sub, hX'_coh, hX'_inv⟩
    have hle := hXf_max X' hX'_mem
    omega
  rw [← hasInternalPartition_iff_two_le_majorityCChromaticNum, hasInternalPartition_iff]
  refine ⟨Xf, B, ?_⟩
  rw [isInternalPartition_iff_card_neighborFinset_inter]
  refine ⟨hX₁_ne.mono hX₁_sub, hB_ne, Finset.disjoint_sdiff, fun v ↦ ?_, fun v hv ↦ ?_,
    fun v hv ↦ ?_⟩
  · by_cases hv : v ∈ Xf
    · exact Or.inl hv
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
  · have hsum : #(G.neighborFinset v ∩ Xf) + #(G.neighborFinset v ∩ B) = G.degree v := by
      have heq : G.neighborFinset v ∩ B = G.neighborFinset v \ Xf := by ext w; simp [B]
      rw [heq]; exact card_neighborFinset_inter_add_sdiff G Xf v
    have hcoh := hXf_coh v hv
    omega
  · have hsum : #(G.neighborFinset v ∩ Xf) + #(G.neighborFinset v ∩ B) = G.degree v := by
      have heq : G.neighborFinset v ∩ B = G.neighborFinset v \ Xf := by ext w; simp [B]
      rw [heq]; exact card_neighborFinset_inter_add_sdiff G Xf v
    have hcoh := hB_coh v hv
    omega

/-- General greedy-extension lemma: starting from a nonempty cohesive set `X₁` satisfying
`#X₁ + #(G.interedges X₁ (Finset.univ \ X₁)) < Fintype.card V`, greedy augmentation produces a
2-color majority $C$-coloring, so `2 ≤ majorityCChromaticNum G`. -/
theorem exists_two_coloring_of_cohesive_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X₁ : Finset V}
    (hX₁_ne : X₁.Nonempty)
    (hX₁_coh : ∀ u ∈ X₁, G.degree u ≤ 2 * #(G.neighborFinset u ∩ X₁))
    (hbound : #X₁ + #(G.interedges X₁ (Finset.univ \ X₁)) < Fintype.card V) :
    2 ≤ majorityCChromaticNum G := by
  refine exists_two_coloring_of_cohesive_bound_step G (step := 1) le_rfl hX₁_ne hX₁_coh ?_ ?_
  · intro X _ v _ hlt
    have hsum := card_neighborFinset_inter_add_sdiff G X v
    omega
  · simpa using hbound

/-- Clique-number sufficient condition (`thm:partitionable` (i)): if
`(G.maxDegree + 1) / 2 + 1 ≤ G.cliqueNum` and
`((G.maxDegree + 1) / 2 + 1) * (G.maxDegree / 2 + 1) < Fintype.card V`, then
`2 ≤ majorityCChromaticNum G`. -/
theorem two_le_majorityCChromaticNum_of_cliqueNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hclique : (G.maxDegree + 1) / 2 + 1 ≤ G.cliqueNum)
    (hcard : ((G.maxDegree + 1) / 2 + 1) * (G.maxDegree / 2 + 1) < Fintype.card V) :
    2 ≤ majorityCChromaticNum G := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  let r : ℕ := (G.maxDegree + 1) / 2 + 1
  have hr_le : r ≤ #s := hs.card_eq.symm ▸ hclique
  obtain ⟨X₁, hX₁_sub, hX₁_card⟩ := Finset.exists_subset_card_eq hr_le
  have hX₁_clique : G.IsClique (X₁ : Set V) := hs.isClique.subset (Finset.coe_subset.mpr hX₁_sub)
  have hX₁_ne : X₁.Nonempty := Finset.card_pos.mp (by omega)
  have hX₁_in : ∀ u ∈ X₁, #(G.neighborFinset u ∩ X₁) = (G.maxDegree + 1) / 2 := by
    intro u hu
    have heq : G.neighborFinset u ∩ X₁ = X₁.erase u := by
      ext w
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      exact ⟨fun ⟨hadj, hw⟩ ↦ ⟨hadj.ne.symm, hw⟩,
        fun ⟨hne, hw⟩ ↦ ⟨hX₁_clique hu hw hne.symm, hw⟩⟩
    rw [heq, Finset.card_erase_of_mem hu, hX₁_card]
    omega
  have hX₁_coh : ∀ u ∈ X₁, G.degree u ≤ 2 * #(G.neighborFinset u ∩ X₁) := by
    intro u hu
    rw [hX₁_in u hu]
    have hdeg := G.degree_le_maxDegree u
    omega
  have hcut_le : #(G.interedges X₁ (Finset.univ \ X₁)) ≤ #X₁ * (G.maxDegree / 2) := by
    rw [card_interedges_eq_sum_sdiff]
    calc ∑ u ∈ X₁, #(G.neighborFinset u \ X₁)
        ≤ ∑ _u ∈ X₁, (G.maxDegree / 2) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hsum := card_neighborFinset_inter_add_sdiff G X₁ u
          have hin := hX₁_in u hu
          have hdeg := G.degree_le_maxDegree u
          omega
      _ = #X₁ * (G.maxDegree / 2) := by simp
  have hbound : #X₁ + #(G.interedges X₁ (Finset.univ \ X₁)) < Fintype.card V := by
    have hmul : #X₁ + #X₁ * (G.maxDegree / 2) =
        ((G.maxDegree + 1) / 2 + 1) * (G.maxDegree / 2 + 1) := by
      rw [hX₁_card]; ring
    omega
  exact exists_two_coloring_of_cohesive_bound G hX₁_ne hX₁_coh hbound

private lemma egirth_eq_girth_of_not_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hacyc : ¬ G.IsAcyclic) : G.egirth = G.girth := by
  obtain ⟨a, w, hw, hgw⟩ := exists_girth_eq_length.mpr hacyc
  exact le_antisymm (hgw ▸ hw.egirth_le_length) natCast_girth_le_egirth

/-- Equivalence relating the extended-girth threshold `(3 * G.egirth : ℕ∞) < Fintype.card V` to
non-acyclicity and the `ℕ`-valued girth threshold `3 * G.girth < Fintype.card V`. -/
theorem three_mul_egirth_lt_card_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (3 * G.egirth : ℕ∞) < Fintype.card V ↔ ¬ G.IsAcyclic ∧ 3 * G.girth < Fintype.card V := by
  constructor
  · intro hlt
    have hacyc : ¬ G.IsAcyclic := by
      intro ha
      rw [ha.egirth_eq_top, ENat.mul_top (by decide)] at hlt
      exact (not_lt_of_ge le_top) hlt
    rw [egirth_eq_girth_of_not_isAcyclic hacyc] at hlt
    exact ⟨hacyc, by exact_mod_cast hlt⟩
  · rintro ⟨hacyc, hlt⟩
    rw [egirth_eq_girth_of_not_isAcyclic hacyc]
    exact_mod_cast hlt

private lemma card_support_toFinset_of_isCycle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a : V} {w : G.Walk a a} (hw : w.IsCycle) : #w.support.toFinset = w.length := by
  have hmem : ∀ z : V, z ∈ w.support ↔ z ∈ w.support.tail := by
    cases w with
    | nil => exact False.elim (hw.not_nil Walk.Nil.nil)
    | cons _ w' =>
      intro z
      simp only [Walk.support_cons, List.tail_cons, List.mem_cons]
      exact ⟨fun hz ↦ hz.elim (fun hza ↦ hza ▸ w'.end_mem_support) id, Or.inr⟩
  have hfin : w.support.toFinset = w.support.tail.toFinset := by
    ext z; simpa [List.mem_toFinset] using hmem z
  rw [hfin, List.toFinset_card_of_nodup hw.support_nodup, List.length_tail, w.length_support,
    Nat.add_sub_cancel]

private lemma two_le_card_neighborFinset_inter_of_isCycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : V} {w : G.Walk a a} (hw : w.IsCycle) :
    ∀ u ∈ w.support.toFinset, 2 ≤ #(G.neighborFinset u ∩ w.support.toFinset) := by
  intro u hu
  have hu_supp : u ∈ w.support := List.mem_toFinset.mp hu
  let w' := w.rotate u hu_supp
  have hw' : w'.IsCycle := hw.rotate hu_supp
  have hadj1 : G.Adj u w'.snd := w'.adj_snd hw'.not_nil
  have hadj2 : G.Adj u w'.penultimate := (w'.adj_penultimate hw'.not_nil).symm
  have hsnd_mem : w'.snd ∈ w.support.toFinset := by
    rw [List.mem_toFinset, ← w.mem_support_rotate_iff u hu_supp]
    exact w'.getVert_mem_support 1
  have hpen_mem : w'.penultimate ∈ w.support.toFinset := by
    rw [List.mem_toFinset, ← w.mem_support_rotate_iff u hu_supp]
    exact w'.getVert_mem_support (w'.length - 1)
  have hsub : {w'.snd, w'.penultimate} ⊆ G.neighborFinset u ∩ w.support.toFinset := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u _).mpr hadj1, hsnd_mem⟩
    · rw [Finset.mem_singleton.mp hz']
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u _).mpr hadj2, hpen_mem⟩
  calc 2
      = #({w'.snd, w'.penultimate} : Finset V) := (Finset.card_pair hw'.snd_ne_penultimate).symm
    _ ≤ #(G.neighborFinset u ∩ w.support.toFinset) := Finset.card_le_card hsub

/-- Maximum-degree and girth sufficient condition (`thm:partitionable` / `thm:girth` (ii)):
if `G` is not acyclic, `G.maxDegree ≤ 4`, and `3 * G.girth < Fintype.card V`, then
`2 ≤ majorityCChromaticNum G`. -/
theorem two_le_majorityCChromaticNum_of_girth {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hacyc : ¬ G.IsAcyclic) (hdeg : G.maxDegree ≤ 4)
    (hcard : 3 * G.girth < Fintype.card V) :
    2 ≤ majorityCChromaticNum G := by
  classical
  obtain ⟨a, w, hw, hg⟩ := exists_girth_eq_length.mpr hacyc
  let X₁ : Finset V := w.support.toFinset
  have hX₁_ne : X₁.Nonempty := ⟨a, List.mem_toFinset.mpr w.start_mem_support⟩
  have hX₁_card : #X₁ = G.girth := by rw [card_support_toFinset_of_isCycle hw, ← hg]
  have hX₁_in : ∀ u ∈ X₁, 2 ≤ #(G.neighborFinset u ∩ X₁) :=
    two_le_card_neighborFinset_inter_of_isCycle G hw
  have hX₁_coh : ∀ u ∈ X₁, G.degree u ≤ 2 * #(G.neighborFinset u ∩ X₁) := by
    intro u hu
    have h1 := hX₁_in u hu
    have h2 : G.degree u ≤ 4 := (G.degree_le_maxDegree u).trans hdeg
    omega
  have hcut_le : #(G.interedges X₁ (Finset.univ \ X₁)) ≤ 2 * #X₁ := by
    rw [card_interedges_eq_sum_sdiff]
    calc ∑ u ∈ X₁, #(G.neighborFinset u \ X₁)
        ≤ ∑ _u ∈ X₁, 2 := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hsum := card_neighborFinset_inter_add_sdiff G X₁ u
          have h1 := hX₁_in u hu
          have h2 : G.degree u ≤ 4 := (G.degree_le_maxDegree u).trans hdeg
          omega
      _ = 2 * #X₁ := by simp [mul_comm]
  exact exists_two_coloring_of_cohesive_bound G hX₁_ne hX₁_coh (by omega)

/-- Extended-girth form of `thm:partitionable` / `thm:girth` (ii): if `G.maxDegree ≤ 4` and
`(3 * G.egirth : ℕ∞) < Fintype.card V`, then `2 ≤ majorityCChromaticNum G`. -/
theorem two_le_majorityCChromaticNum_of_egirth {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : G.maxDegree ≤ 4) (hcard : (3 * G.egirth : ℕ∞) < Fintype.card V) :
    2 ≤ majorityCChromaticNum G := by
  obtain ⟨hacyc, hlt⟩ := (three_mul_egirth_lt_card_iff G).mp hcard
  exact two_le_majorityCChromaticNum_of_girth G hacyc hdeg hlt

/-- Every nonempty finite regular graph of degree `r ≥ 2` contains a cycle. -/
theorem not_isAcyclic_of_nonempty_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hreg : G.IsRegularOfDegree r) : ¬ G.IsAcyclic := by
  classical
  intro hacyc
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hdeg_sum : ∑ v : V, G.degree v = r * Fintype.card V := by
    simp [hreg.degree_eq, mul_comm]
  have hedge := hacyc.ncard_edgeSet_add_one_le_card
  have hcard_eq : G.edgeSet.ncard = #G.edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard]
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hnat : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  nlinarith

/-- Equivalence relating `(2 * G.egirth + 1 : ℕ∞) ≤ Fintype.card V` to non-acyclicity and the
`ℕ`-valued bound `2 * G.girth + 1 ≤ Fintype.card V`. -/
theorem two_mul_egirth_add_one_le_card_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (2 * G.egirth + 1 : ℕ∞) ≤ Fintype.card V ↔
      ¬ G.IsAcyclic ∧ 2 * G.girth + 1 ≤ Fintype.card V := by
  constructor
  · intro hle
    have hacyc : ¬ G.IsAcyclic := by
      intro ha
      rw [ha.egirth_eq_top, ENat.mul_top (by decide), top_add] at hle
      exact ENat.natCast_ne_top (Fintype.card V) (le_antisymm hle le_top).symm
    rw [egirth_eq_girth_of_not_isAcyclic hacyc] at hle
    exact ⟨hacyc, by exact_mod_cast hle⟩
  · rintro ⟨hacyc, hle⟩
    rw [egirth_eq_girth_of_not_isAcyclic hacyc]
    exact_mod_cast hle

private lemma card_neighborFinset_inter_eq_two_of_shortest_isCycle {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {a : V} {w : G.Walk a a}
    (hw : w.IsCycle) (hmin : ∀ (b : V) (c : G.Walk b b), c.IsCycle → w.length ≤ c.length) :
    ∀ u ∈ w.support.toFinset, #(G.neighborFinset u ∩ w.support.toFinset) = 2 := by
  intro u hu
  apply le_antisymm _ (two_le_card_neighborFinset_inter_of_isCycle G hw u hu)
  have hu_supp : u ∈ w.support := List.mem_toFinset.mp hu
  let w' := w.rotate u hu_supp
  have hw' : w'.IsCycle := hw.rotate hu_supp
  have hlen : w'.length = w.length := w.length_rotate u hu_supp
  have hsub : G.neighborFinset u ∩ w.support.toFinset ⊆ {w'.snd, w'.penultimate} := by
    intro v hv
    obtain ⟨hadj, hv_supp⟩ := Finset.mem_inter.mp hv
    rw [SimpleGraph.mem_neighborFinset] at hadj
    have hv_w' : v ∈ w'.support := (w.mem_support_rotate_iff u hu_supp).mpr
      (List.mem_toFinset.mp hv_supp)
    let p := w'.dropLast
    have hp : p.IsPath := hw'.isPath_dropLast
    have hv_p : v ∈ p.support := by
      have hcat := w'.support_dropLast_concat hw'.not_nil
      rw [← hcat, List.mem_append, List.mem_singleton] at hv_w'
      exact hv_w'.resolve_right hadj.ne.symm
    let p₁ := p.takeUntil v hv_p
    let p₂ := p.dropUntil v hv_p
    have hp₁ : p₁.IsPath := hp.takeUntil hv_p
    have hsum_len : p₁.length + p₂.length = w'.length - 1 := by
      rw [← Walk.length_append, Walk.take_spec]; exact w'.length_dropLast
    rcases Nat.eq_zero_or_pos p₂.length with hp₂0 | hp₂_pos
    · rw [(Walk.length_eq_zero_iff.mp hp₂0).eq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · have hp₁_ne0 : p₁.length ≠ 0 := fun hp₁0 ↦
        hadj.ne (Walk.length_eq_zero_iff.mp hp₁0).eq
      rcases Nat.lt_or_ge p₁.length 2 with hp₁_lt2 | hp₁_ge2
      · have hp₁_one : p₁.length = 1 := by omega
        have hv_end : v = p₁.snd := by
          have hgv : p₁.getVert p₁.length = v := p₁.getVert_length
          rw [hp₁_one] at hgv
          simpa [Walk.snd] using hgv.symm
        have hsnd_eq : p₁.snd = p.snd := Walk.snd_takeUntil hadj.ne.symm p hv_p
        have hsnd_w' : p.snd = w'.snd :=
          Walk.snd_dropLast_eq_snd (by have := hw'.three_le_length; omega)
        rw [hv_end, hsnd_eq, hsnd_w']
        exact Finset.mem_insert_self _ _
      · exfalso
        let c : G.Walk v v := Walk.cons hadj.symm p₁
        have hedge : s(v, u) ∉ p₁.edges := by
          intro hmem
          rw [Sym2.eq_swap] at hmem
          have hgv1 : p₁.getVert 1 = p₁.getVert p₁.length := by
            rw [p₁.getVert_length]; exact (hp₁.eq_snd_of_mem_edges hmem).symm
          have hinj := hp₁.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
            (by simp only [Set.mem_ofPred_eq]; exact le_rfl) hgv1
          omega
        have hc : c.IsCycle := (Walk.cons_isCycle_iff p₁ hadj.symm).mpr ⟨hp₁, hedge⟩
        have hcle := hmin v c hc
        have hclen : c.length = p₁.length + 1 := Walk.length_cons hadj.symm p₁
        omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Proposition `cor:4reg` (`ℕ`-valued girth form): if `G` is `4`-regular and
`2 * G.girth + 1 ≤ Fintype.card V`, then `2 ≤ majorityCChromaticNum G`. -/
theorem two_le_majorityCChromaticNum_of_four_regular_girth {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) (hcard : 2 * G.girth + 1 ≤ Fintype.card V) :
    2 ≤ majorityCChromaticNum G := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hacyc : ¬ G.IsAcyclic := not_isAcyclic_of_nonempty_isRegularOfDegree G (by decide) hreg
  obtain ⟨a, w, hw, hg⟩ := exists_girth_eq_length.mpr hacyc
  let X₁ : Finset V := w.support.toFinset
  have hX₁_ne : X₁.Nonempty := ⟨a, List.mem_toFinset.mpr w.start_mem_support⟩
  have hX₁_card : #X₁ = G.girth := by rw [card_support_toFinset_of_isCycle hw, ← hg]
  have hmin : ∀ (b : V) (c : G.Walk b b), c.IsCycle → w.length ≤ c.length := by
    intro b c hc; rw [← hg]; exact hc.girth_le_length
  have hX₁_in : ∀ u ∈ X₁, #(G.neighborFinset u ∩ X₁) = 2 :=
    card_neighborFinset_inter_eq_two_of_shortest_isCycle G hw hmin
  have hX₁_coh : ∀ u ∈ X₁, G.degree u ≤ 2 * #(G.neighborFinset u ∩ X₁) := fun u hu ↦ by
    rw [hX₁_in u hu, hreg u]
  have hcut_eq : #(G.interedges X₁ (Finset.univ \ X₁)) = 2 * G.girth := by
    rw [card_interedges_eq_sum_sdiff]
    have hsum_sdiff : ∑ u ∈ X₁, #(G.neighborFinset u \ X₁) = ∑ _u ∈ X₁, 2 := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hsum := card_neighborFinset_inter_add_sdiff G X₁ u
      have hin := hX₁_in u hu
      have hdeg := hreg u
      omega
    rw [hsum_sdiff]
    simp [hX₁_card, mul_comm]
  have hstep : ∀ X : Finset V, X₁ ⊆ X → ∀ v ∉ X,
      G.degree v < 2 * #(G.neighborFinset v ∩ X) →
      #(G.neighborFinset v \ X) + 2 ≤ #(G.neighborFinset v ∩ X) := by
    intro X _ v _ hlt
    have hsum := card_neighborFinset_inter_add_sdiff G X v
    have hdeg := hreg v
    omega
  have hbound : 2 * #X₁ + #(G.interedges X₁ (Finset.univ \ X₁)) < 2 * Fintype.card V := by
    rw [hX₁_card, hcut_eq]; omega
  exact exists_two_coloring_of_cohesive_bound_step G (step := 2) (by decide) hX₁_ne hX₁_coh
    hstep hbound

/-- Extended-girth form of Proposition `cor:4reg`: if `G` is `4`-regular and
`(2 * G.egirth + 1 : ℕ∞) ≤ Fintype.card V`, then `2 ≤ majorityCChromaticNum G`. -/
theorem two_le_majorityCChromaticNum_of_four_regular_egirth {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) (hcard : (2 * G.egirth + 1 : ℕ∞) ≤ Fintype.card V) :
    2 ≤ majorityCChromaticNum G := by
  obtain ⟨_, hle⟩ := (two_mul_egirth_add_one_le_card_iff G).mp hcard
  exact two_le_majorityCChromaticNum_of_four_regular_girth G hreg hle

end SufficientConditions

/-! ### Section 7.2: $\overline{\chi}_{\geqslant}$-Edge-Stability -/

section EdgeStability

/-- The $\overline{\chi}_{\geqslant}$-edge-stability $es_{\overline{\chi}_{\geqslant}}(G)$:
the minimum number of edges of `G` whose deletion changes `majorityCChromaticNum G` (returning `0`
if no subset of edges changes `majorityCChromaticNum G`). -/
noncomputable def edgeStabilityMC {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ F : Finset (Sym2 V), (F : Set (Sym2 V)) ⊆ G.edgeSet ∧ F.card = k ∧
    majorityCChromaticNum (G.deleteEdges F) ≠ majorityCChromaticNum G}

/-- Definitional expansion of `edgeStabilityMC`. -/
theorem edgeStabilityMC_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    edgeStabilityMC G = sInf {k : ℕ | ∃ F : Finset (Sym2 V), (F : Set (Sym2 V)) ⊆ G.edgeSet ∧
      F.card = k ∧ majorityCChromaticNum (G.deleteEdges F) ≠ majorityCChromaticNum G} :=
  rfl

/-- Deleting strictly fewer than `edgeStabilityMC G` edges from `G` leaves
`majorityCChromaticNum G` unchanged. -/
theorem majorityCChromaticNum_deleteEdges_eq_of_lt_edgeStabilityMC {V : Type*} [Fintype V]
    (G : SimpleGraph V) {F : Finset (Sym2 V)} (hF : (F : Set (Sym2 V)) ⊆ G.edgeSet)
    (hlt : F.card < edgeStabilityMC G) :
    majorityCChromaticNum (G.deleteEdges F) = majorityCChromaticNum G := by
  by_contra hne
  have hle : edgeStabilityMC G ≤ F.card := Nat.sInf_le ⟨F, hF, rfl, hne⟩
  omega

/-- `0 < edgeStabilityMC G` if and only if some finite edge subset of `G` changes
`majorityCChromaticNum G` when deleted. -/
theorem edgeStabilityMC_pos_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 < edgeStabilityMC G ↔ ∃ F : Finset (Sym2 V), (F : Set (Sym2 V)) ⊆ G.edgeSet ∧
      majorityCChromaticNum (G.deleteEdges F) ≠ majorityCChromaticNum G := by
  constructor
  · intro hpos
    have hne : {k : ℕ | ∃ F : Finset (Sym2 V), (F : Set (Sym2 V)) ⊆ G.edgeSet ∧ F.card = k ∧
        majorityCChromaticNum (G.deleteEdges F) ≠ majorityCChromaticNum G}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [edgeStabilityMC, hempty, Nat.sInf_empty] at hpos
      exact (lt_irrefl 0) hpos
    obtain ⟨F, hF, _, hdiff⟩ := Nat.sInf_mem hne
    exact ⟨F, hF, hdiff⟩
  · rintro ⟨F, hF, hdiff⟩
    have hne : {k : ℕ | ∃ F' : Finset (Sym2 V), (F' : Set (Sym2 V)) ⊆ G.edgeSet ∧ F'.card = k ∧
        majorityCChromaticNum (G.deleteEdges F') ≠ majorityCChromaticNum G}.Nonempty :=
      ⟨F.card, F, hF, rfl, hdiff⟩
    obtain ⟨F', _, hcard, hdiff'⟩ := Nat.sInf_mem hne
    by_contra hle
    have h0 : edgeStabilityMC G = 0 := by omega
    change F'.card = edgeStabilityMC G at hcard
    rw [h0] at hcard
    have hF'_empty : F' = ∅ := Finset.card_eq_zero.mp hcard
    subst hF'_empty
    simp only [Finset.coe_empty, deleteEdges_empty, ne_eq, not_true_eq_false] at hdiff'

/-- Minimality characterization of `edgeStabilityMC G = m`: every subset of fewer than `m` edges
preserves `majorityCChromaticNum G`, while some `m`-element edge subset changes it. -/
theorem edgeStabilityMC_eq_of_minimal {V : Type*} [Fintype V] (G : SimpleGraph V) {m : ℕ}
    (hmin : ∀ F : Finset (Sym2 V), (F : Set (Sym2 V)) ⊆ G.edgeSet → F.card < m →
      majorityCChromaticNum (G.deleteEdges F) = majorityCChromaticNum G)
    (hex : ∃ F : Finset (Sym2 V), (F : Set (Sym2 V)) ⊆ G.edgeSet ∧ F.card = m ∧
      majorityCChromaticNum (G.deleteEdges F) ≠ majorityCChromaticNum G) :
    edgeStabilityMC G = m := by
  apply le_antisymm
  · obtain ⟨F, hF, hcard, hdiff⟩ := hex
    exact Nat.sInf_le ⟨F, hF, hcard, hdiff⟩
  · refine le_csInf ?_ ?_
    · obtain ⟨F, hF, hcard, hdiff⟩ := hex
      exact ⟨m, F, hF, hcard, hdiff⟩
    · rintro k ⟨F, hF, rfl, hdiff⟩
      by_contra hlt
      push Not at hlt
      exact hdiff (hmin F hF hlt)

private def pathGraph_deleteEdge_iso {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    pathGraph k ⊕g pathGraph (n - k) ≃g
      (pathGraph n).deleteEdges {s(⟨k - 1, by omega⟩, ⟨k, hkn⟩)} := by
  let toFun : Fin k ⊕ Fin (n - k) → Fin n :=
    Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun j ↦ ⟨k + j.val, by omega⟩)
  let invFun : Fin n → Fin k ⊕ Fin (n - k) := fun v ↦
    if h : v.val < k then .inl ⟨v.val, h⟩ else .inr ⟨v.val - k, by omega⟩
  have hleft : Function.LeftInverse invFun toFun := by
    rintro (i | j)
    · simp [toFun, invFun, i.isLt]
    · have hnot : ¬ k + j.val < k := by omega
      simp [toFun, invFun, hnot]
  have hright : Function.RightInverse invFun toFun := by
    intro v
    dsimp [invFun]
    split_ifs with h
    · exact Fin.ext rfl
    · exact Fin.ext (by dsimp [toFun]; omega)
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n := ⟨toFun, invFun, hleft, hright⟩
  refine { toEquiv := e, map_rel_iff' := ?_ }
  rintro (a₁ | b₁) (a₂ | b₂)
  · simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, SimpleGraph.sum_adj,
      SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, SimpleGraph.pathGraph_adj, Fin.ext_iff,
      Sym2.eq_iff, toFun]
    refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
    rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> omega
  · simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, SimpleGraph.sum_adj,
      SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, SimpleGraph.pathGraph_adj,
      Sym2.eq_iff, Fin.ext_iff, toFun, iff_false, not_and, not_not]
    intro h
    rcases h with h1 | h2
    · exact Or.inl ⟨by omega, by omega⟩
    · omega
  · simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, SimpleGraph.sum_adj,
      SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, SimpleGraph.pathGraph_adj,
      Sym2.eq_iff, Fin.ext_iff, toFun, iff_false, not_and, not_not]
    intro h
    rcases h with h1 | h2
    · omega
    · exact Or.inr ⟨by omega, by omega⟩
  · simp only [e, Equiv.coe_fn_mk, Sum.elim_inr, SimpleGraph.sum_adj,
      SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, SimpleGraph.pathGraph_adj, Fin.ext_iff,
      Sym2.eq_iff, toFun]
    constructor
    · rintro ⟨h, _⟩; omega
    · intro h
      refine ⟨by omega, ?_⟩
      rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> omega

private lemma pathGraph_edge_eq_split {n : ℕ} {e : Sym2 (Fin n)} (he : e ∈ (pathGraph n).edgeSet) :
    ∃ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n), e = s(⟨k - 1, by omega⟩, ⟨k, hkn⟩) := by
  induction e using Sym2.ind with | _ u v =>
  have hadj : (pathGraph n).Adj u v := he
  rw [SimpleGraph.pathGraph_adj] at hadj
  rcases hadj with h1 | h2
  · refine ⟨v.val, by omega, v.isLt, ?_⟩
    simp only [Sym2.eq_iff, Fin.ext_iff, and_true]
    left; omega
  · refine ⟨u.val, by omega, u.isLt, ?_⟩
    rw [Sym2.eq_swap]
    simp only [Sym2.eq_iff, Fin.ext_iff, and_true]
    left; omega

private lemma majorityCChromaticNum_pathGraph_deleteEdge_split {n k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < n) :
    majorityCChromaticNum ((pathGraph n).deleteEdges {s(⟨k - 1, by omega⟩, ⟨k, hkn⟩)}) =
      majorityCChromaticNum (pathGraph k) + majorityCChromaticNum (pathGraph (n - k)) := by
  rw [← Iso.majorityCChromaticNum_eq (pathGraph_deleteEdge_iso hk1 hkn), majorityCChromaticNum_sum]

private lemma edgeStabilityMC_eq_one_of_edge {V : Type*} [Fintype V] (G : SimpleGraph V)
    (e : Sym2 V) (he : e ∈ G.edgeSet)
    (hdiff : majorityCChromaticNum (G.deleteEdges {e}) ≠ majorityCChromaticNum G) :
    edgeStabilityMC G = 1 := by
  refine edgeStabilityMC_eq_of_minimal G (fun F _ hlt ↦ ?_)
    ⟨{e}, by simpa using he, Finset.card_singleton _, ?_⟩
  · have h0 : F = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [h0]; simp
  · simpa using hdiff

/-- For `P₁`, there are no edges, so no edge deletion alters `majorityCChromaticNum` and
`edgeStabilityMC (pathGraph 1) = 0`. -/
theorem edgeStabilityMC_pathGraph_one : edgeStabilityMC (pathGraph 1) = 0 := by
  by_contra hne
  obtain ⟨F, hF, hdiff⟩ := (edgeStabilityMC_pos_iff (pathGraph 1)).mp (Nat.pos_of_ne_zero hne)
  have h0 : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
    induction e using Sym2.ind with | _ u v =>
    have hadj : (pathGraph 1).Adj u v := hF he
    rw [SimpleGraph.pathGraph_adj] at hadj; omega
  subst h0; simp at hdiff

/-- For `P₂ = K₂`, deleting the single edge changes `majorityCChromaticNum` from `1` to `2`, so
`edgeStabilityMC (pathGraph 2) = 1`. -/
theorem edgeStabilityMC_pathGraph_two : edgeStabilityMC (pathGraph 2) = 1 := by
  refine edgeStabilityMC_eq_one_of_edge (pathGraph 2) s((0 : Fin 2), 1)
    (by change (pathGraph 2).Adj 0 1; rw [SimpleGraph.pathGraph_adj]; decide) ?_
  have hbot : (pathGraph 2).deleteEdges {s((0 : Fin 2), 1)} = ⊥ := by
    ext u v; fin_cases u <;> fin_cases v <;> simp [SimpleGraph.pathGraph_adj]
  rw [hbot]
  have hmc2 : majorityCChromaticNum (pathGraph 2) = 1 :=
    majorityCChromaticNum_pathGraph_of_le_two (by omega) le_rfl
  have h2_le : 2 ≤ majorityCChromaticNum (⊥ : SimpleGraph (Fin 2)) :=
    IsMajorityCKColoring.le_majorityCChromaticNum ⟨Function.surjective_id, fun v ↦ by simp⟩
  omega

/-- For odd `n ≥ 3`, deleting a pendant edge `s(0, 1)` of `pathGraph n` decomposes the path into
`P₁ ⊕g P_{n-1}`, increasing `majorityCChromaticNum` by `1` (rather than decreasing it). -/
theorem majorityCChromaticNum_pathGraph_odd_delete_pendant {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    majorityCChromaticNum ((pathGraph n).deleteEdges {s(⟨0, by omega⟩, ⟨1, by omega⟩)}) =
      majorityCChromaticNum (pathGraph n) + 1 := by
  have hsplit := majorityCChromaticNum_pathGraph_deleteEdge_split (n := n) (k := 1) le_rfl
    (by omega)
  rw [show (⟨1 - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ from Fin.ext rfl] at hsplit
  rw [hsplit, majorityCChromaticNum_pathGraph_of_le_two le_rfl (by decide),
    majorityCChromaticNum_pathGraph hn]
  rcases eq_or_lt_of_le hn with rfl | hn4
  · rw [majorityCChromaticNum_pathGraph_of_le_two (by omega) le_rfl]
  · obtain ⟨r, hr⟩ := hodd
    rw [majorityCChromaticNum_pathGraph (by omega : 3 ≤ n - 1)]; omega

/-- For odd `n ≥ 3`, deleting a pendant edge of `pathGraph n` increases `majorityCChromaticNum`
from `n / 2` to `n / 2 + 1`, so `edgeStabilityMC (pathGraph n) = 1`. -/
theorem edgeStabilityMC_pathGraph_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    edgeStabilityMC (pathGraph n) = 1 := by
  refine edgeStabilityMC_eq_one_of_edge (pathGraph n) s(⟨0, by omega⟩, ⟨1, by omega⟩) ?_ ?_
  · change (pathGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [SimpleGraph.pathGraph_adj]; left; rfl
  · rw [majorityCChromaticNum_pathGraph_odd_delete_pendant hn hodd]; omega

/-- For `P₄`, no single edge deletion changes `majorityCChromaticNum`, whereas deleting the two
pendant edges raises `majorityCChromaticNum` from `2` to `3`, so
`edgeStabilityMC (pathGraph 4) = 2`. -/
theorem edgeStabilityMC_pathGraph_four : edgeStabilityMC (pathGraph 4) = 2 := by
  refine edgeStabilityMC_eq_of_minimal (pathGraph 4) ?_ ?_
  · intro F hF hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : F.card < 1 + 1) with h0 | h1
    · have hz : F = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hz]; simp
    · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
      obtain ⟨k, hk1, hk4, rfl⟩ := pathGraph_edge_eq_split (hF (Finset.mem_singleton_self e))
      simp only [Finset.coe_singleton]
      rw [majorityCChromaticNum_pathGraph_deleteEdge_split hk1 hk4,
        majorityCChromaticNum_pathGraph (by omega : 3 ≤ 4)]
      have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · rw [majorityCChromaticNum_pathGraph_of_le_two le_rfl (by omega),
          majorityCChromaticNum_pathGraph (by omega : 3 ≤ 4 - 1)]
      · rw [majorityCChromaticNum_pathGraph_of_le_two (by omega) le_rfl]
      · rw [majorityCChromaticNum_pathGraph (by omega : 3 ≤ 3),
          majorityCChromaticNum_pathGraph_of_le_two le_rfl (by omega)]
  · let F : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
    have hF_sub : (F : Set (Sym2 (Fin 4))) ⊆ (pathGraph 4).edgeSet := by
      intro e he
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, F] at he
      rcases he with rfl | rfl <;> simp [SimpleGraph.pathGraph_adj]
    refine ⟨F, hF_sub, Finset.card_pair (by decide), ?_⟩
    let φ : Fin 4 → Fin 3 := ![0, 2, 2, 1]
    have hsurj : Function.Surjective φ := fun c ↦ by
      fin_cases c
      · exact ⟨0, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨1, rfl⟩
    have hmaj : IsMajorityCColoring ((pathGraph 4).deleteEdges F) φ := by
      classical
      rw [isMajorityCColoring_iff_card]
      intro v
      fin_cases v <;> decide
    have h3 : 3 ≤ majorityCChromaticNum ((pathGraph 4).deleteEdges F) :=
      IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj, hmaj⟩
    rw [majorityCChromaticNum_pathGraph (by omega : 3 ≤ 4)]
    omega

/-- Splitting `P₆` at its middle edge `s(2, 3)` yields `P₃ ⊕g P₃`, lowering
`majorityCChromaticNum` from `3` to `2` (`edgeStabilityMC (pathGraph 6) = 1`). -/
theorem majorityCChromaticNum_pathGraph_six_deleteEdge :
    majorityCChromaticNum ((pathGraph 6).deleteEdges {s((2 : Fin 6), 3)}) = 2 := by
  have heq : s((2 : Fin 6), 3) = s(⟨3 - 1, by omega⟩, ⟨3, by omega⟩) := by decide
  rw [heq, majorityCChromaticNum_pathGraph_deleteEdge_split (n := 6) (k := 3) (by omega) (by omega),
    majorityCChromaticNum_pathGraph (by omega : 3 ≤ 3)]

/-- Concrete counterexample at `n = 6` to the paper's claim that `edgeStabilityMC (pathGraph n) = 2`
for all even `n`: `edgeStabilityMC (pathGraph 6) = 1`. -/
theorem edgeStabilityMC_pathGraph_six : edgeStabilityMC (pathGraph 6) = 1 := by
  refine edgeStabilityMC_eq_one_of_edge (pathGraph 6) s((2 : Fin 6), 3)
    (by change (pathGraph 6).Adj 2 3; rw [SimpleGraph.pathGraph_adj]; decide) ?_
  rw [majorityCChromaticNum_pathGraph_six_deleteEdge,
    majorityCChromaticNum_pathGraph (by omega : 3 ≤ 6)]; decide

/-- For all even `n ≥ 6`, deleting the edge `s(2, 3)` decomposes `pathGraph n` into
`pathGraph 3 ⊕g pathGraph (n - 3)`, lowering `majorityCChromaticNum` from `n / 2` to `n / 2 - 1`;
hence `edgeStabilityMC (pathGraph n) = 1`. -/
theorem edgeStabilityMC_pathGraph_even_ge_six {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    edgeStabilityMC (pathGraph n) = 1 := by
  refine edgeStabilityMC_eq_one_of_edge (pathGraph n) s(⟨2, by omega⟩, ⟨3, by omega⟩) ?_ ?_
  · change (pathGraph n).Adj ⟨2, by omega⟩ ⟨3, by omega⟩
    rw [SimpleGraph.pathGraph_adj]; left; rfl
  · have hsplit := majorityCChromaticNum_pathGraph_deleteEdge_split (n := n) (k := 3)
      (by omega) (by omega)
    rw [show (⟨3 - 1, by omega⟩ : Fin n) = ⟨2, by omega⟩ from Fin.ext rfl] at hsplit
    rw [hsplit, majorityCChromaticNum_pathGraph (by omega : 3 ≤ 3),
      majorityCChromaticNum_pathGraph (by omega : 3 ≤ n - 3),
      majorityCChromaticNum_pathGraph (by omega : 3 ≤ n)]
    obtain ⟨r, hr⟩ := heven; omega

/-- Every path `pathGraph n` with `n ≥ 5` has `edgeStabilityMC (pathGraph n) = 1`. -/
theorem edgeStabilityMC_pathGraph_ge_five {n : ℕ} (hn : 5 ≤ n) :
    edgeStabilityMC (pathGraph n) = 1 := by
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨r, hr⟩ := heven
    exact edgeStabilityMC_pathGraph_even_ge_six (by omega) ⟨r, hr⟩
  · exact edgeStabilityMC_pathGraph_odd (by omega) hodd

end EdgeStability

/-! ### Section 7.2: $\overline{\chi}_{\geqslant}$-Edge-Criticality and Conjecture -/

section EdgeCriticality

/-- A finite simple graph `G` is *$\overline{\chi}_{\geqslant}$-edge-critical* if `G` has at
least one edge and deleting any single edge changes `majorityCChromaticNum G`. -/
def IsMCEdgeCritical {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.edgeSet.Nonempty ∧
    ∀ e ∈ G.edgeSet, majorityCChromaticNum (G.deleteEdges {e}) ≠ majorityCChromaticNum G

/-- Definitional expansion of `IsMCEdgeCritical`. -/
theorem isMCEdgeCritical_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsMCEdgeCritical G = (G.edgeSet.Nonempty ∧
      ∀ e ∈ G.edgeSet, majorityCChromaticNum (G.deleteEdges {e}) ≠ majorityCChromaticNum G) :=
  rfl

/-- Logical characterization of `IsMCEdgeCritical`. -/
@[simp, grind =]
theorem isMCEdgeCritical_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    IsMCEdgeCritical G ↔ G.edgeSet.Nonempty ∧
      ∀ e ∈ G.edgeSet, majorityCChromaticNum (G.deleteEdges {e}) ≠ majorityCChromaticNum G :=
  Iff.rfl

private lemma subdividedStar_edge_cases {n : ℕ} {e : Sym2 (Option (Fin n × Bool))}
    (he : e ∈ (subdividedStar n).edgeSet) :
    ∃ i : Fin n, e = s(none, some (i, false)) ∨ e = s(some (i, false), some (i, true)) := by
  induction e using Sym2.ind with | _ u v =>
  have hadj : (subdividedStar n).Adj u v := he
  rw [subdividedStar_adj] at hadj
  rcases u with _ | ⟨i, _ | _⟩ <;> rcases v with _ | ⟨j, _ | _⟩
  · exact False.elim hadj
  · exact ⟨j, Or.inl rfl⟩
  · exact False.elim hadj
  · exact ⟨i, Or.inl Sym2.eq_swap⟩
  · exact False.elim hadj
  · dsimp at hadj; subst hadj; exact ⟨i, Or.inr rfl⟩
  · exact False.elim hadj
  · dsimp at hadj; subst hadj; exact ⟨i, Or.inr Sym2.eq_swap⟩
  · exact False.elim hadj

private def subdividedStar_swap_equiv {n : ℕ} [NeZero n] (i₀ : Fin n) :
    Option (Fin n × Bool) ≃ Option (Fin n × Bool) :=
  Equiv.optionCongr (Equiv.prodCongr (Equiv.swap i₀ 0) (Equiv.refl Bool))

private def subdividedStar_swap_delete_iso {n : ℕ} [NeZero n] (i₀ : Fin n)
    (e : Sym2 (Option (Fin n × Bool))) :
    (subdividedStar n).deleteEdges {e} ≃g
      (subdividedStar n).deleteEdges {Sym2.map (subdividedStar_swap_equiv i₀) e} where
  toEquiv := subdividedStar_swap_equiv i₀
  map_rel_iff' := by
    intro u v
    have hinj : Function.Injective (subdividedStar_swap_equiv i₀) :=
      (subdividedStar_swap_equiv i₀).injective
    have hmap : ∀ {x y : Option (Fin n × Bool)},
        (subdividedStar n).Adj (subdividedStar_swap_equiv i₀ x) (subdividedStar_swap_equiv i₀ y) ↔
          (subdividedStar n).Adj x y := by
      intro x y
      rcases x with _ | ⟨i, _ | _⟩ <;> rcases y with _ | ⟨j, _ | _⟩ <;>
        simp [subdividedStar_swap_equiv, subdividedStar_adj]
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, hmap]
    refine and_congr_right fun _ ↦ not_congr ?_
    have hmk : s(subdividedStar_swap_equiv i₀ u, subdividedStar_swap_equiv i₀ v) =
        Sym2.map (subdividedStar_swap_equiv i₀) s(u, v) := rfl
    rw [hmk, (Sym2.map.injective hinj).eq_iff]

private def subdividedStar_delete_center_zero_iso (m : ℕ) :
    subdividedStar m ⊕g pathGraph 2 ≃g
      (subdividedStar (m + 1)).deleteEdges {s(none, some (0, false))} := by
  let toFun : Option (Fin m × Bool) ⊕ Fin 2 → Option (Fin (m + 1) × Bool)
    | .inl none => none
    | .inl (some (j, b)) => some (j.succ, b)
    | .inr c => some (0, c.val != 0)
  let invFun : Option (Fin (m + 1) × Bool) → Option (Fin m × Bool) ⊕ Fin 2
    | none => .inl none
    | some (i, b) =>
      if h : i.val = 0 then .inr (if b then 1 else 0)
      else .inl (some (⟨i.val - 1, by omega⟩, b))
  have hleft : Function.LeftInverse invFun toFun := by
    rintro (x | c)
    · rcases x with _ | ⟨j, _ | _⟩
      · rfl
      · simp [toFun, invFun]
      · simp [toFun, invFun]
    · fin_cases c <;> simp [toFun, invFun]
  have hright : Function.RightInverse invFun toFun := by
    rintro (_ | ⟨i, _ | _⟩)
    · rfl
    · dsimp [invFun]
      split_ifs with hi
      · simp [toFun, Fin.ext_iff, hi]
      · simp [toFun, show i.val - 1 + 1 = i.val by omega]
    · dsimp [invFun]
      split_ifs with hi
      · simp [toFun, Fin.ext_iff, hi]
      · simp [toFun, show i.val - 1 + 1 = i.val by omega]
  let e : Option (Fin m × Bool) ⊕ Fin 2 ≃ Option (Fin (m + 1) × Bool) :=
    ⟨toFun, invFun, hleft, hright⟩
  refine { toEquiv := e, map_rel_iff' := ?_ }
  rintro (x | c₁) (y | c₂)
  · rcases x with _ | ⟨j₁, _ | _⟩ <;> rcases y with _ | ⟨j₂, _ | _⟩ <;>
      simp [e, toFun, subdividedStar_adj, SimpleGraph.deleteEdges_adj, Fin.succ_ne_zero]
  · rcases x with _ | ⟨j₁, _ | _⟩ <;> fin_cases c₂ <;>
      simp [e, toFun, subdividedStar_adj, SimpleGraph.deleteEdges_adj, Fin.succ_ne_zero]
  · fin_cases c₁ <;> rcases y with _ | ⟨j₂, _ | _⟩ <;>
      simp [e, toFun, subdividedStar_adj, SimpleGraph.deleteEdges_adj,
        Ne.symm (Fin.succ_ne_zero _)]
  · fin_cases c₁ <;> fin_cases c₂ <;>
      simp [e, toFun, subdividedStar_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.pathGraph_adj]

private lemma subdividedStar_delete_center_mc {m : ℕ} (i₀ : Fin (m + 1)) :
    majorityCChromaticNum ((subdividedStar (m + 1)).deleteEdges {s(none, some (i₀, false))}) =
      m / 2 + 2 := by
  have heq : Sym2.map (subdividedStar_swap_equiv i₀) s(none, some (i₀, false)) =
      s(none, some (0, false)) := by
    simp [subdividedStar_swap_equiv]
  have hiso := subdividedStar_swap_delete_iso i₀ s(none, some (i₀, false))
  rw [heq] at hiso
  rw [Iso.majorityCChromaticNum_eq hiso,
    ← Iso.majorityCChromaticNum_eq (subdividedStar_delete_center_zero_iso m),
    majorityCChromaticNum_sum, majorityCChromaticNum_subdividedStar m,
    majorityCChromaticNum_pathGraph_of_le_two (by omega) le_rfl]

private lemma subdividedStar_delete_leaf_zero_degree_none (n : ℕ) [NeZero n]
    [DecidableRel ((subdividedStar n).deleteEdges
      {s(some ((0 : Fin n), false), some ((0 : Fin n), true))}).Adj] :
    ((subdividedStar n).deleteEdges
      {s(some ((0 : Fin n), false), some ((0 : Fin n), true))}).degree none = n := by
  let G' := (subdividedStar n).deleteEdges
    {s(some ((0 : Fin n), false), some ((0 : Fin n), true))}
  change G'.degree none = n
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : G'.neighborFinset none = Finset.univ.image (fun j : Fin n ↦ some (j, false)) := by
    ext w
    rcases w with _ | ⟨j, _ | _⟩ <;> simp [G', SimpleGraph.deleteEdges_adj]
  rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp (Option.some.inj h)).1),
    Finset.card_univ, Fintype.card_fin]

private lemma subdividedStar_delete_leaf_zero_degree_mid0 (n : ℕ) [NeZero n]
    [DecidableRel ((subdividedStar n).deleteEdges
      {s(some ((0 : Fin n), false), some ((0 : Fin n), true))}).Adj] :
    ((subdividedStar n).deleteEdges
      {s(some ((0 : Fin n), false), some ((0 : Fin n), true))}).degree (some (0, false)) = 1 := by
  let G' := (subdividedStar n).deleteEdges
    {s(some ((0 : Fin n), false), some ((0 : Fin n), true))}
  change G'.degree (some (0, false)) = 1
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  refine ⟨none, by simp [G', SimpleGraph.deleteEdges_adj], fun w hw ↦ ?_⟩
  dsimp only at hw
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hw
  rcases w with _ | ⟨j, _ | _⟩
  · rfl
  · simp [subdividedStar_adj] at hw
  · simp only [subdividedStar_adj] at hw
    exfalso
    have hj : j = 0 := hw.1.symm
    subst hj
    simp at hw

private lemma subdividedStar_delete_leaf_zero_degree_other {n : ℕ} [NeZero n] {j : Fin n}
    (hj : j ≠ 0)
    [DecidableRel ((subdividedStar n).deleteEdges
      {s(some ((0 : Fin n), false), some ((0 : Fin n), true))}).Adj] :
    ((subdividedStar n).deleteEdges
      {s(some ((0 : Fin n), false), some ((0 : Fin n), true))}).degree (some (j, true)) = 1 := by
  let G' := (subdividedStar n).deleteEdges
    {s(some ((0 : Fin n), false), some ((0 : Fin n), true))}
  change G'.degree (some (j, true)) = 1
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  refine ⟨some (j, false), by simp [G', SimpleGraph.deleteEdges_adj, hj], fun w hw ↦ ?_⟩
  dsimp only at hw
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hw
  rcases w with _ | ⟨j', _ | _⟩
  · simp at hw
  · simp only [subdividedStar_adj] at hw
    rw [hw.1]
  · simp at hw

private lemma subdividedStar_odd_delete_leaf_zero_mc (r : ℕ) :
    majorityCChromaticNum
        ((subdividedStar (2 * r + 1)).deleteEdges
          {s(some ((0 : Fin (2 * r + 1)), false),
            some ((0 : Fin (2 * r + 1)), true))}) =
      r + 2 := by
  let n := 2 * r + 1
  let G' := (subdividedStar n).deleteEdges
    {s(some ((0 : Fin n), false), some ((0 : Fin n), true))}
  suffices h : ∀ [DecidableRel G'.Adj], majorityCChromaticNum G' = r + 2 from
    @h (Classical.decRel _)
  intro _
  apply le_antisymm
  · rw [majorityCChromaticNum_le_iff]
    intro k φ hφ
    have hφ' : IsMajorityCKColoring G' k φ := hφ
    have hleaf_eq : ∀ j : Fin n, j ≠ 0 → φ (some (j, true)) = φ (some (j, false)) := fun j hj ↦
      obs_basic_leaf hφ'.2 (subdividedStar_delete_leaf_zero_degree_other hj)
        (by simp [G', SimpleGraph.deleteEdges_adj, hj])
    have hnone_deg : G'.degree none = n := subdividedStar_delete_leaf_zero_degree_none n
    have hmaj_none := isMajorityCColoring_iff_card.mp hφ'.2 none
    let sameSet := {u ∈ G'.neighborFinset none | φ u = φ none}
    let diffSet := {u ∈ G'.neighborFinset none | φ u ≠ φ none}
    have hsum : #sameSet + #diffSet = 2 * r + 1 := by
      have h1 := Finset.card_filter_add_card_filter_not (s := G'.neighborFinset none)
        (fun u ↦ φ u = φ none)
      rw [SimpleGraph.card_neighborFinset_eq_degree, hnone_deg] at h1
      exact h1
    have hmaj' : 2 * r + 1 ≤ 2 * #sameSet := by
      rw [hnone_deg] at hmaj_none
      convert hmaj_none
    have hdiff_le : #diffSet ≤ r := by omega
    have himg : (Finset.univ : Finset (Fin k)) ⊆
        insert (φ none) (insert (φ (some (0, true))) (diffSet.image φ)) := by
      intro c _
      obtain ⟨v, rfl⟩ := hφ.1 c
      rcases v with _ | ⟨j, _ | _⟩
      · exact Finset.mem_insert_self _ _
      · by_cases hEq : φ (some (j, false)) = φ none
        · rw [hEq]; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_))
          refine ⟨some (j, false), Finset.mem_filter.mpr ⟨?_, hEq⟩, rfl⟩
          simp [G', SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj]
      · by_cases hj : j = 0
        · subst hj; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · rw [hleaf_eq j hj]
          by_cases hEq : φ (some (j, false)) = φ none
          · rw [hEq]; exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_))
            refine ⟨some (j, false), Finset.mem_filter.mpr ⟨?_, hEq⟩, rfl⟩
            simp [G', SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj]
    calc k
        = #(Finset.univ : Finset (Fin k)) := (Finset.card_fin k).symm
      _ ≤ #(insert (φ none) (insert (φ (some (0, true))) (diffSet.image φ))) :=
          Finset.card_le_card himg
      _ ≤ #(insert (φ (some (0, true))) (diffSet.image φ)) + 1 := Finset.card_insert_le _ _
      _ ≤ #(diffSet.image φ) + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ #diffSet + 2 := Nat.add_le_add_right Finset.card_image_le 2
      _ ≤ r + 2 := Nat.add_le_add_right hdiff_le 2
  · let φ : Option (Fin n × Bool) → Fin (r + 2)
      | none => 0
      | some (j, b) =>
        if j.val = 0 then (if b then ⟨r + 1, by omega⟩ else 0)
        else if h : j.val ≤ r then ⟨j.val, by omega⟩ else 0
    have hsurj : Function.Surjective φ := by
      intro c
      by_cases hc0 : c = 0
      · subst hc0; exact ⟨none, rfl⟩
      · by_cases hc_last : c.val = r + 1
        · refine ⟨some (0, true), ?_⟩
          dsimp [φ]
          exact Fin.ext (by simpa using hc_last.symm)
        · refine ⟨some (⟨c.val, by omega⟩, false), ?_⟩
          have hc_pos : 0 < c.val := Nat.pos_of_ne_zero (fun h ↦ hc0 (Fin.ext h))
          dsimp [φ]
          split_ifs with h1 h2
          · exfalso; omega
          · exact Fin.ext rfl
          · exfalso; omega
    have hmaj : IsMajorityCColoring G' φ := by
      rw [isMajorityCColoring_iff_card]
      rintro (_ | ⟨j, _ | _⟩)
      · have hdeg : G'.degree none = n := subdividedStar_delete_leaf_zero_degree_none n
        let S : Finset (Option (Fin n × Bool)) :=
          insert (some (0, false))
            ((Finset.univ.filter (fun j : Fin n ↦ r + 1 ≤ j.val)).image
              (fun j ↦ some (j, false)))
        have hS_sub : S ⊆ {u ∈ G'.neighborFinset none | φ u = φ none} := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · refine Finset.mem_filter.mpr
              ⟨by simp [G', SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj], ?_⟩
            simp [φ]
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu'
            have hj_ge : r + 1 ≤ j.val := (Finset.mem_filter.mp hj).2
            refine Finset.mem_filter.mpr
              ⟨by simp [G', SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj], ?_⟩
            dsimp [φ]
            split_ifs with h1 h2 <;> omega
        have hnotMem : some (0, false) ∉
            (Finset.univ.filter (fun j : Fin n ↦ r + 1 ≤ j.val)).image
              (fun j ↦ some (j, false)) := by
          intro hmem
          obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hmem
          have hj_ge : r + 1 ≤ j.val := (Finset.mem_filter.mp hj).2
          have hj0 : j = 0 := (Prod.ext_iff.mp (Option.some.inj heq)).1
          subst hj0
          simp at hj_ge
        have hS_card : #S = r + 1 := by
          dsimp only [S]
          rw [Finset.card_insert_of_notMem hnotMem, Finset.card_image_of_injective _
            (fun _ _ h ↦ (Prod.ext_iff.mp (Option.some.inj h)).1)]
          have hflt : #(Finset.univ.filter (fun j : Fin n ↦ r + 1 ≤ j.val)) = r := by
            have hbij : #(Finset.univ.filter (fun j : Fin n ↦ r + 1 ≤ j.val)) =
                #(Finset.univ : Finset (Fin r)) := by
              refine Finset.card_bij
                (fun j hj ↦ ⟨j.val - (r + 1), by have := (Finset.mem_filter.mp hj).2; omega⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun j₁ hj₁ j₂ hj₂ h ↦ Fin.ext (by
                  have h1 := (Finset.mem_filter.mp hj₁).2
                  have h2 := (Finset.mem_filter.mp hj₂).2
                  have hv := Fin.mk.inj h
                  omega))
                (fun a _ ↦ ⟨⟨a.val + (r + 1), by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Fin.ext (by simp)⟩)
            rw [hbij, Finset.card_fin]
          rw [hflt]
        have hle := (Finset.card_le_card hS_sub).trans_eq' hS_card
        rw [hdeg]
        change n ≤ _
        omega
      · by_cases hj : j = 0
        · subst hj
          have hdeg : G'.degree (some (0, false)) = 1 :=
            subdividedStar_delete_leaf_zero_degree_mid0 n
          have hcol : φ none = φ (some (0, false)) := by simp [φ]
          have hmem : none ∈ {u ∈ G'.neighborFinset (some (0, false)) |
              φ u = φ (some (0, false))} :=
            Finset.mem_filter.mpr
              ⟨by simp [G', SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj], hcol⟩
          have hpos : 1 ≤ #{u ∈ G'.neighborFinset (some (0, false)) |
              φ u = φ (some (0, false))} := Finset.card_pos.mpr ⟨none, hmem⟩
          rw [hdeg]; omega
        · have hset : G'.neighborFinset (some (j, false)) = {none, some (j, true)} := by
            ext w
            rcases w with _ | ⟨j', _ | _⟩ <;>
              simp [G', SimpleGraph.deleteEdges_adj, hj, eq_comm]
          have hdeg : G'.degree (some (j, false)) = 2 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_pair (by simp)]
          have hcol_eq : φ (some (j, true)) = φ (some (j, false)) := by
            dsimp [φ]
            split_ifs with h0 <;> first | exact False.elim (hj (Fin.ext h0)) | rfl
          have hmem : some (j, true) ∈ {u ∈ G'.neighborFinset (some (j, false)) |
              φ u = φ (some (j, false))} :=
            Finset.mem_filter.mpr ⟨by rw [hset]; simp, hcol_eq⟩
          have hpos : 1 ≤ #{u ∈ G'.neighborFinset (some (j, false)) |
              φ u = φ (some (j, false))} := Finset.card_pos.mpr ⟨some (j, true), hmem⟩
          rw [hdeg]; omega
      · by_cases hj : j = 0
        · subst hj
          have hdeg : G'.degree (some (0, true)) = 0 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
              SimpleGraph.neighborFinset_eq_empty]
            intro w hw
            rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hw
            rcases w with _ | ⟨j', _ | _⟩
            · simp at hw
            · simp only [subdividedStar_adj] at hw
              have heq : j' = 0 := hw.1.symm
              subst heq
              simp at hw
            · simp at hw
          rw [hdeg]; omega
        · have hdeg : G'.degree (some (j, true)) = 1 :=
            subdividedStar_delete_leaf_zero_degree_other hj
          have hcol_eq : φ (some (j, false)) = φ (some (j, true)) := by
            dsimp [φ]
            split_ifs with h0 <;> first | exact False.elim (hj (Fin.ext h0)) | rfl
          have hmem : some (j, false) ∈ {u ∈ G'.neighborFinset (some (j, true)) |
              φ u = φ (some (j, true))} :=
            Finset.mem_filter.mpr
              ⟨by simp [G', SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, hj],
               hcol_eq⟩
          have hpos : 1 ≤ #{u ∈ G'.neighborFinset (some (j, true)) |
              φ u = φ (some (j, true))} := Finset.card_pos.mpr ⟨some (j, false), hmem⟩
          rw [hdeg]; omega
    exact IsMajorityCKColoring.le_majorityCChromaticNum ⟨hsurj, hmaj⟩

private lemma subdividedStar_odd_delete_leaf_mc {r : ℕ} (i₀ : Fin (2 * r + 1)) :
    majorityCChromaticNum
        ((subdividedStar (2 * r + 1)).deleteEdges {s(some (i₀, false), some (i₀, true))}) =
      r + 2 := by
  have heq : Sym2.map (subdividedStar_swap_equiv i₀) s(some (i₀, false), some (i₀, true)) =
      s(some ((0 : Fin (2 * r + 1)), false), some ((0 : Fin (2 * r + 1)), true)) := by
    simp [subdividedStar_swap_equiv]
  have hiso := subdividedStar_swap_delete_iso i₀ s(some (i₀, false), some (i₀, true))
  rw [heq] at hiso
  rw [Iso.majorityCChromaticNum_eq hiso]
  exact subdividedStar_odd_delete_leaf_zero_mc r

/-- Every subdivided star `subdividedStar n` with `Odd n` is
$\overline{\chi}_{\geqslant}$-edge-critical, and deleting any edge increases
`majorityCChromaticNum` by exactly `1`. -/
theorem isMCEdgeCritical_subdividedStar_odd {n : ℕ} (hodd : Odd n) :
    IsMCEdgeCritical (subdividedStar n) ∧
      ∀ e ∈ (subdividedStar n).edgeSet,
        majorityCChromaticNum ((subdividedStar n).deleteEdges {e}) =
          majorityCChromaticNum (subdividedStar n) + 1 := by
  obtain ⟨r, rfl⟩ := hodd
  have hmc : ∀ e ∈ (subdividedStar (2 * r + 1)).edgeSet,
      majorityCChromaticNum ((subdividedStar (2 * r + 1)).deleteEdges {e}) =
        majorityCChromaticNum (subdividedStar (2 * r + 1)) + 1 := by
    intro e he
    rw [majorityCChromaticNum_subdividedStar]
    have hdiv : (2 * r + 1) / 2 + 1 + 1 = r + 2 := by omega
    rw [hdiv]
    obtain ⟨i₀, rfl | rfl⟩ := subdividedStar_edge_cases he
    · rw [subdividedStar_delete_center_mc i₀]; omega
    · exact subdividedStar_odd_delete_leaf_mc i₀
  refine ⟨⟨⟨s(none, some (⟨0, by omega⟩, false)), by simp⟩, fun e he ↦ ?_⟩, hmc⟩
  rw [hmc e he]
  omega

/-- Every subdivided star `subdividedStar n` with `Even n` fails to be
$\overline{\chi}_{\geqslant}$-edge-critical. -/
theorem not_isMCEdgeCritical_subdividedStar_even {n : ℕ} (heven : Even n) :
    ¬ IsMCEdgeCritical (subdividedStar n) := by
  intro hcrit
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · obtain ⟨e, he⟩ := hcrit.1
    obtain ⟨i, _⟩ := subdividedStar_edge_cases he
    exact Fin.elim0 i
  · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    subst hm
    let e : Sym2 (Option (Fin (m + 1) × Bool)) := s(none, some (0, false))
    have he : e ∈ (subdividedStar (m + 1)).edgeSet := by simp [e]
    have hdiff := hcrit.2 e he
    rw [subdividedStar_delete_center_mc 0, majorityCChromaticNum_subdividedStar] at hdiff
    obtain ⟨r, hr⟩ := heven
    omega

/-- Proposition `prop:critical`: every finite graph `G` with at least one edge contains an edge
`e` whose deletion does not decrease `majorityCChromaticNum G`. -/
theorem exists_deleteEdge_ge_majorityCChromaticNum {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hne : G.edgeSet.Nonempty) :
    ∃ e ∈ G.edgeSet, majorityCChromaticNum G ≤ majorityCChromaticNum (G.deleteEdges {e}) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_isMaxMajorityCColoring G
  by_cases hex : ∃ a b : V, G.Adj a b ∧ φ a ≠ φ b
  · obtain ⟨a, b, hadj, hcol⟩ := hex
    refine ⟨s(a, b), hadj, ?_⟩
    have hmaj' : IsMajorityCColoring (G.deleteEdges {s(a, b)}) φ := by
      rw [isMajorityCColoring_iff_card]
      have hmaj := isMajorityCColoring_iff_card.mp hφ.2
      intro z
      have hsub : {w ∈ G.neighborFinset z | φ w = φ z} ⊆
          {w ∈ (G.deleteEdges {s(a, b)}).neighborFinset z | φ w = φ z} := by
        intro w hw
        obtain ⟨hw_adj, hw_col⟩ := Finset.mem_filter.mp hw
        rw [SimpleGraph.mem_neighborFinset] at hw_adj
        refine Finset.mem_filter.mpr ⟨?_, hw_col⟩
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
          Sym2.eq_iff]
        refine ⟨hw_adj, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hcol hw_col.symm
        · exact hcol hw_col
      have hdeg_le : (G.deleteEdges {s(a, b)}).degree z ≤ G.degree z :=
        SimpleGraph.degree_le_of_le (SimpleGraph.deleteEdges_le _)
      exact hdeg_le.trans ((hmaj z).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)))
    exact IsMajorityCKColoring.le_majorityCChromaticNum ⟨hφ.1, hmaj'⟩
  · push Not at hex
    obtain ⟨e, he⟩ := hne
    refine ⟨e, he, ?_⟩
    have hmaj' : IsMajorityCColoring (G.deleteEdges {e}) φ := by
      rw [isMajorityCColoring_iff_card]
      intro z
      have heq : {w ∈ (G.deleteEdges {e}).neighborFinset z | φ w = φ z} =
          (G.deleteEdges {e}).neighborFinset z := by
        ext w
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
          and_iff_left_iff_imp]
        rintro ⟨hadj, _⟩
        exact (hex z w hadj).symm
      rw [heq, SimpleGraph.card_neighborFinset_eq_degree]
      omega
    exact IsMajorityCKColoring.le_majorityCChromaticNum ⟨hφ.1, hmaj'⟩

/-- Local instance of the criticality conjecture (`conj:criticality`) at a finite graph `G`:
if `G` is $\overline{\chi}_{\geqslant}$-edge-critical and has at least two edges, then no pair
of edges `e, f` of `G` satisfies
`majorityCChromaticNum (G.deleteEdges {e}) < majorityCChromaticNum G` and
`majorityCChromaticNum G < majorityCChromaticNum (G.deleteEdges {f})`. -/
def CriticalityConjectureAt {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  IsMCEdgeCritical G → 2 ≤ G.edgeSet.ncard →
    ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet,
      ¬ (majorityCChromaticNum (G.deleteEdges {e}) < majorityCChromaticNum G ∧
        majorityCChromaticNum G < majorityCChromaticNum (G.deleteEdges {f}))

/-- Definitional expansion of `CriticalityConjectureAt`. -/
theorem criticalityConjectureAt_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    CriticalityConjectureAt G =
      (IsMCEdgeCritical G → 2 ≤ G.edgeSet.ncard →
        ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet,
          ¬ (majorityCChromaticNum (G.deleteEdges {e}) < majorityCChromaticNum G ∧
            majorityCChromaticNum G < majorityCChromaticNum (G.deleteEdges {f}))) :=
  rfl

/-- Logical characterization of `CriticalityConjectureAt`. -/
@[simp, grind =]
theorem criticalityConjectureAt_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    CriticalityConjectureAt G ↔
      IsMCEdgeCritical G → 2 ≤ G.edgeSet.ncard →
        ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet,
          ¬ (majorityCChromaticNum (G.deleteEdges {e}) < majorityCChromaticNum G ∧
            majorityCChromaticNum G < majorityCChromaticNum (G.deleteEdges {f})) :=
  Iff.rfl

/-- Global criticality conjecture (`conj:criticality`): `CriticalityConjectureAt G` holds for
every finite simple graph `G`. -/
def CriticalityConjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), CriticalityConjectureAt G

/-- Definitional expansion of `CriticalityConjecture`. -/
theorem criticalityConjecture_def :
    CriticalityConjecture =
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V), CriticalityConjectureAt G :=
  rfl

/-- Logical characterization of `CriticalityConjecture`. -/
@[simp, grind =]
theorem criticalityConjecture_iff :
    CriticalityConjecture ↔
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V), CriticalityConjectureAt G :=
  Iff.rfl

/-- Supporting witness for `conj:criticality`: every odd subdivided star satisfies
`CriticalityConjectureAt (subdividedStar n)`. -/
theorem criticalityConjectureAt_subdividedStar_odd {n : ℕ} (hodd : Odd n) :
    CriticalityConjectureAt (subdividedStar n) := by
  intro _ _ e he _ _ ⟨hlt, _⟩
  have heq := (isMCEdgeCritical_subdividedStar_odd hodd).2 e he
  omega

private def cycleGraph_deleteEdge_iso {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    pathGraph n ≃g (cycleGraph n).deleteEdges {s(i, i + 1)} := by
  let e : Fin n ≃ Fin n := Equiv.addLeft (i + 1)
  refine { toEquiv := e, map_rel_iff' := ?_ }
  intro x y
  let last : Fin n := ⟨n - 1, by omega⟩
  have hone_val : (1 : Fin n).val = 1 := Fin.val_one_of_two_le (by omega)
  have hlast_add : last + 1 = 0 := Fin.ext (by
    rw [Fin.val_add, hone_val]
    dsimp [last]
    rw [show n - 1 + 1 = n by omega, Nat.mod_self])
  have hadj_shift : (cycleGraph n).Adj (i + 1 + x) (i + 1 + y) ↔ (cycleGraph n).Adj x y := by
    constructor <;> intro h
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with hxy | hyx
      · have h' := congrArg (fun z ↦ z - (i + 1)) hxy
        rw [add_assoc (i + 1) x 1, add_sub_cancel_left, add_sub_cancel_left] at h'
        rw [h']; exact TauCeti.cycleGraph_adj_add_one hn x
      · have h' := congrArg (fun z ↦ z - (i + 1)) hyx
        rw [add_assoc (i + 1) y 1, add_sub_cancel_left, add_sub_cancel_left] at h'
        rw [h']; exact (TauCeti.cycleGraph_adj_add_one hn y).symm
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with hxy | hyx
      · rw [hxy, ← add_assoc]; exact TauCeti.cycleGraph_adj_add_one hn (i + 1 + x)
      · rw [hyx, ← add_assoc]; exact (TauCeti.cycleGraph_adj_add_one hn (i + 1 + y)).symm
  have hnot_eq : s(i + 1 + x, i + 1 + y) = s(i, i + 1) ↔
      (x = last ∧ y = 0) ∨ (x = 0 ∧ y = last) := by
    have hshift_last : i + 1 + last = i := by
      rw [add_assoc, add_comm 1 last, hlast_add, add_zero]
    rw [Sym2.eq_iff]
    constructor
    · rintro (⟨hxi, hyi⟩ | ⟨hxi, hyi⟩)
      · have hy0 : i + 1 + y = i + 1 + 0 := by simpa using hyi
        exact Or.inl ⟨add_left_cancel (hxi.trans hshift_last.symm), add_left_cancel hy0⟩
      · have hx0 : i + 1 + x = i + 1 + 0 := by simpa using hxi
        exact Or.inr ⟨add_left_cancel hx0, add_left_cancel (hyi.trans hshift_last.symm)⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl ⟨hshift_last, add_zero _⟩
      · exact Or.inr ⟨add_zero _, hshift_last⟩
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  change ((cycleGraph n).Adj (i + 1 + x) (i + 1 + y) ∧
      s(i + 1 + x, i + 1 + y) ≠ s(i, i + 1)) ↔ (pathGraph n).Adj x y
  rw [ne_eq, hadj_shift, hnot_eq, SimpleGraph.pathGraph_adj]
  have hxlt := x.isLt
  have hylt := y.isLt
  constructor
  · rintro ⟨hadj, hne⟩
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · left
      by_cases hwrap : x.val + 1 = n
      · exfalso; apply hne; left
        refine ⟨Fin.ext (by dsimp [last]; omega), Fin.ext ?_⟩
        rw [Fin.val_add, hone_val, hwrap, Nat.mod_self, Fin.val_zero]
      · rw [Fin.val_add, hone_val, Nat.mod_eq_of_lt (by omega)]
    · right
      by_cases hwrap : y.val + 1 = n
      · exfalso; apply hne; right
        refine ⟨Fin.ext ?_, Fin.ext (by dsimp [last]; omega)⟩
        rw [Fin.val_add, hone_val, hwrap, Nat.mod_self, Fin.val_zero]
      · rw [Fin.val_add, hone_val, Nat.mod_eq_of_lt (by omega)]
  · intro h
    refine ⟨?_, ?_⟩
    · rcases h with hxy | hyx
      · rw [← Fin.ext (by rw [Fin.val_add, hone_val, hxy, Nat.mod_eq_of_lt hylt] :
          (x + 1).val = y.val)]
        exact TauCeti.cycleGraph_adj_add_one hn x
      · rw [← Fin.ext (by rw [Fin.val_add, hone_val, hyx, Nat.mod_eq_of_lt hxlt] :
          (y + 1).val = x.val)]
        exact (TauCeti.cycleGraph_adj_add_one hn y).symm
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> dsimp [last] at h <;> omega

/-- Deleting any single edge from `cycleGraph n` (`n ≥ 3`) yields a path graph `pathGraph n` and
therefore preserves `majorityCChromaticNum`. -/
theorem majorityCChromaticNum_cycleGraph_deleteEdge {n : ℕ} (hn : 3 ≤ n)
    {e : Sym2 (Fin n)} (he : e ∈ (cycleGraph n).edgeSet) :
    majorityCChromaticNum ((cycleGraph n).deleteEdges {e}) =
      majorityCChromaticNum (cycleGraph n) := by
  induction e using Sym2.ind with | _ u v =>
  have hadj : (cycleGraph n).Adj u v := he
  have _ : NeZero n := ⟨by omega⟩
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
  · rw [← Iso.majorityCChromaticNum_eq (cycleGraph_deleteEdge_iso hn u),
      majorityCChromaticNum_pathGraph hn, majorityCChromaticNum_cycleGraph hn]
  · rw [Sym2.eq_swap, ← Iso.majorityCChromaticNum_eq (cycleGraph_deleteEdge_iso hn v),
      majorityCChromaticNum_pathGraph hn, majorityCChromaticNum_cycleGraph hn]

/-- Supporting witness for `conj:criticality`: every cycle `cycleGraph n` (`3 ≤ n`) satisfies
`CriticalityConjectureAt (cycleGraph n)` (in particular for odd cycles). -/
theorem criticalityConjectureAt_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    CriticalityConjectureAt (cycleGraph n) := by
  intro _ _ e he _ _ ⟨hlt, _⟩
  rw [majorityCChromaticNum_cycleGraph_deleteEdge hn he] at hlt
  exact (lt_irrefl _) hlt

end EdgeCriticality

end Papers.arxiv_2604_20752
