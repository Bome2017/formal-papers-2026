module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, Saraswati Girish Nanoti, "On
   Eternal Connected Vertex Cover", arXiv:2609.39103, https://arxiv.org/abs/2609.39103. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Papers.arxiv_2609_39103.Counterexample

import Mathlib.Tactic.FinCases

/-!
# Modification of the Counterexample: Equality Without All Minimum Covers Winning

Construction and complete game-theoretic analysis of the 32-vertex, 59-edge modified graph
`modifiedGraph` ($G' = G - q_1 z_{13}$) under standard Lean axioms, proving that
$\mathrm{ecvc}(G') = \mathrm{cvc}(G') = 19$ and every vertex belongs to a minimum connected vertex
cover, yet Type A minimum connected vertex covers are not eternally winning.

## Main declarations

- `Papers.arxiv_2609_39103.modifiedGraph`, `Papers.arxiv_2609_39103.setZ1`,
  `Papers.arxiv_2609_39103.setZ2`, `Papers.arxiv_2609_39103.IsTypeECover`: the 59-edge graph
  $G'$, the new size-4 induced vertex covers $Z_1, Z_2$, and Type E minimum covers.
- `Papers.arxiv_2609_39103.induce_modifiedGraph_setQ_union_setZ_isVertexCover_ncard_three_iff`,
  `Papers.arxiv_2609_39103.cvc_modifiedGraph`,
  `Papers.arxiv_2609_39103.induce_modifiedGraph_setQ_union_setZ_isVertexCover_ncard_four_iff`,
  `Papers.arxiv_2609_39103.isConnectedVertexCover_modifiedGraph_ncard_nineteen_iff`,
  `Papers.arxiv_2609_39103.forall_mem_isMinConnectedVertexCover_modifiedGraph`: exact
  classification of size-3 and size-4 induced covers and the five minimum cover types (Types A–E).
- `Papers.arxiv_2609_39103.exists_type_BCDE_response_modifiedGraph`,
  `Papers.arxiv_2609_39103.isEternallyWinning_modifiedGraph_of_type_BCDE`,
  `Papers.arxiv_2609_39103.exists_play_type_BCDE_modifiedGraph`,
  `Papers.arxiv_2609_39103.ecvc_eq_cvc_modifiedGraph`,
  `Papers.arxiv_2609_39103.ecvc_modifiedGraph`: eternal winning invariant on Types B, C, D, and E
  establishing $\mathrm{ecvc}(G') = \mathrm{cvc}(G') = 19$.
- `Papers.arxiv_2609_39103.not_isLegalGuardMove_modifiedGraph_c0_u0_of_isTypeACover`,
  `Papers.arxiv_2609_39103.not_isEternallyWinning_modifiedGraph_of_isTypeACover`,
  `Papers.arxiv_2609_39103.exists_isMinConnectedVertexCover_modifiedGraph_not_isEternallyWinning`,
  and `exists_graph_ecvc_eq_cvc_and_exists_isMinConnectedVertexCover_not_isEternallyWinning`:
  one-round refutation of Type A covers and negative resolution of whether $\mathrm{ecvc} =
  \mathrm{cvc}$ forces every minimum connected vertex cover to be eternally winning.

## Source correspondence

Corresponds to `main.tex`, Section `sec:modified-example`
(lines 444–768 and 1123):
`lem:cvcnew`, `lem:sizefournew`, `lem:typeconfignew`, `lem:lemma13`, and `lem:type-A-loses-Gprime`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_39103

/-! ### 1. The Modified Graph $G'$ and Type E Configurations -/

/-- The 32-vertex, 59-edge modified graph $G' = G - q_1 z_{13}$ obtained from
`counterexampleGraph` by deleting the single edge `s(.q 0, .z (some .p13))`. -/
def modifiedGraph : SimpleGraph CounterexampleVertex :=
  counterexampleGraph.deleteEdges {s(.q 0, .z (some .p13))}

theorem modifiedGraph_def :
    modifiedGraph = counterexampleGraph.deleteEdges {s(.q 0, .z (some .p13))} :=
  rfl

@[simp, grind =]
theorem modifiedGraph_adj (u v : CounterexampleVertex) :
    modifiedGraph.Adj u v ↔ counterexampleGraph.Adj u v ∧ s(u, v) ≠ s(.q 0, .z (some .p13)) := by
  rw [modifiedGraph_def, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]

theorem modifiedGraph_le_counterexampleGraph : modifiedGraph ≤ counterexampleGraph := by
  rw [modifiedGraph_def]
  exact SimpleGraph.deleteEdges_le _

instance instDecidableRelModifiedGraphAdj : DecidableRel modifiedGraph.Adj :=
  fun u v ↦ decidable_of_iff
    (counterexampleGraph.Adj u v ∧ s(u, v) ≠ s(.q 0, .z (some .p13)))
    (modifiedGraph_adj u v).symm

/-- The modified graph $G'$ is connected. -/
theorem connected_modifiedGraph : modifiedGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.a 0, ?_⟩
  have ha : ∀ i : Fin 3, modifiedGraph.Reachable (.a 0) (.a i) := fun i ↦ by
    fin_cases i
    · exact SimpleGraph.Reachable.rfl
    · exact (SimpleGraph.Adj.reachable (by simp : modifiedGraph.Adj (.a 0)
        (.z (some .p12)))).trans (SimpleGraph.Adj.reachable (by simp))
    · exact (SimpleGraph.Adj.reachable (by simp : modifiedGraph.Adj (.a 0)
        (.z (some .p13)))).trans (SimpleGraph.Adj.reachable (by simp))
  have hc : ∀ i : Fin 3, modifiedGraph.Reachable (.a 0) (.c i) := fun i ↦
    (ha i).trans <|
      (SimpleGraph.Adj.reachable (by simp : modifiedGraph.Adj (.a i) (.q i))).trans
        (SimpleGraph.Adj.reachable (by simp))
  have step {u v} (hr : modifiedGraph.Reachable (.a 0) u) (h : modifiedGraph.Adj u v) :=
    hr.trans (SimpleGraph.Adj.reachable h)
  rintro (i | i | ⟨i, b⟩ | ⟨i, b⟩ | i | i | (_ | (_ | _ | _)) | (_ | (_ | _ | _))) <;>
    [exact ha i; exact hc i; exact step (ha i) (by simp); exact step (hc i) (by simp);
     exact step (ha i) (by simp); exact step (ha i) (by simp); exact step (ha 0) (by simp);
     exact step (ha 0) (by simp); exact step (ha 1) (by simp); exact step (ha 0) (by simp);
     exact step (hc 0) (by simp); exact step (hc 0) (by simp); exact step (hc 1) (by simp);
     exact step (hc 0) (by simp)]

/-- The modified graph $G'$ has exactly 59 edges. -/
theorem ncard_edgeSet_modifiedGraph : modifiedGraph.edgeSet.ncard = 59 := by
  have hmem : s(.q 0, .z (some .p13)) ∈ counterexampleGraph.edgeSet := by simp
  rw [modifiedGraph_def, SimpleGraph.edgeSet_deleteEdges,
    Set.ncard_sdiff_singleton_of_mem hmem, ncard_edgeSet_counterexampleGraph]

/-- Every vertex of `modifiedGraph` has degree at least two. -/
theorem two_le_degree_modifiedGraph (v : CounterexampleVertex) :
    2 ≤ (modifiedGraph.neighborSet v).ncard := by
  by_cases hp : (∃ i b, v = .privA i b) ∨ (∃ i b, v = .privC i b)
  · have hEq : modifiedGraph.neighborSet v = counterexampleGraph.neighborSet v := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, modifiedGraph_adj, and_iff_left_iff_imp]
      rintro _ hsym
      rcases hp with ⟨i, b, rfl⟩ | ⟨i, b, rfl⟩ <;> simp at hsym
    rw [hEq]
    exact two_le_degree_counterexampleGraph v
  · push Not at hp
    have h3 := three_le_degree_counterexampleGraph_of_nonprivate hp.1 hp.2
    let d : CounterexampleVertex := if v = .q 0 then .z (some .p13) else .q 0
    have hsub : counterexampleGraph.neighborSet v ⊆ insert d (modifiedGraph.neighborSet v) := by
      intro w hw
      by_cases hne : s(v, w) = s(.q 0, .z (some .p13))
      · left
        rcases Sym2.eq_iff.mp hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [d]
      · exact Or.inr ((modifiedGraph_adj v w).mpr ⟨hw, hne⟩)
    have hle := (Set.ncard_le_ncard hsub).trans (Set.ncard_insert_le d _)
    omega

/-- The size-4 vertex cover $Z_1 = \{z_0, z_{12}, z_{23}, q_3\}$ of $G'[Q \cup Z]$. -/
def setZ1 : Set CounterexampleVertex := {.z none, .z (some .p12), .z (some .p23), .q 2}

/-- The size-4 vertex cover $Z_2 = \{z_0, z_{12}, q_2, q_3\}$ of $G'[Q \cup Z]$. -/
def setZ2 : Set CounterexampleVertex := {.z none, .z (some .p12), .q 1, .q 2}

theorem setZ1_def : setZ1 = {.z none, .z (some .p12), .z (some .p23), .q 2} := rfl
theorem setZ2_def : setZ2 = {.z none, .z (some .p12), .q 1, .q 2} := rfl

@[simp, grind =]
theorem mem_setZ1 (v : CounterexampleVertex) :
    v ∈ setZ1 ↔ v = .z none ∨ v = .z (some .p12) ∨ v = .z (some .p23) ∨ v = .q 2 := by
  simp [setZ1_def]

@[simp, grind =]
theorem mem_setZ2 (v : CounterexampleVertex) :
    v ∈ setZ2 ↔ v = .z none ∨ v = .z (some .p12) ∨ v = .q 1 ∨ v = .q 2 := by
  simp [setZ2_def]

theorem setZ1_subset_setQ_union_setZ : setZ1 ⊆ setQ ∪ setZ := by
  rintro v (rfl | rfl | rfl | rfl) <;> simp

theorem setZ2_subset_setQ_union_setZ : setZ2 ⊆ setQ ∪ setZ := by
  rintro v (rfl | rfl | rfl | rfl) <;> simp

@[simp]
theorem ncard_setZ1 : setZ1.ncard = 4 := by
  rw [setZ1_def]; repeat rw [Set.ncard_insert_of_notMem (by simp)]
  rw [Set.ncard_singleton]

@[simp]
theorem ncard_setZ2 : setZ2.ncard = 4 := by
  rw [setZ2_def]; repeat rw [Set.ncard_insert_of_notMem (by simp)]
  rw [Set.ncard_singleton]

/-- Type E cover: $A \cup C \cup R \cup Z_1$ together with one private neighbor of each support
vertex. -/
def IsTypeECover (S : Set CounterexampleVertex) : Prop :=
  ∃ P₀, IsPrivateChoice P₀ ∧ S = setA ∪ setC ∪ setR ∪ setZ1 ∪ P₀

theorem isTypeECover_def (S : Set CounterexampleVertex) :
    IsTypeECover S = (∃ P₀, IsPrivateChoice P₀ ∧ S = setA ∪ setC ∪ setR ∪ setZ1 ∪ P₀) := rfl

private theorem ncard_upper_base {M P₀ : Set CounterexampleVertex}
    (hMsub : M ⊆ setQ ∪ setZ) (hMcard : M.ncard = 4) (hP₀ : IsPrivateChoice P₀) :
    (setA ∪ setC ∪ setR ∪ M ∪ P₀).ncard = 19 := by
  have hpSub : P₀ ⊆ setP := (isPrivateChoice_def P₀ ▸ hP₀).1
  have hdAC : Disjoint setA setC := by rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
  have hdACR : Disjoint (setA ∪ setC) setR := by
    rw [Set.disjoint_left]; rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩) ⟨_, h⟩ <;> cases h
  have hdACRM : Disjoint (setA ∪ setC ∪ setR) M := by
    rw [Set.disjoint_left]; intro v hv hM; rcases hMsub hM with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hv
  have hdAllP : Disjoint (setA ∪ setC ∪ setR ∪ M) P₀ := by
    rw [Set.disjoint_left]; intro v hv hP; have hp := hpSub hP
    rcases hv with hv1 | hM <;> [
      (rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at hv1);
      (rcases hMsub hM with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at hp)]
  rw [Set.ncard_union_eq hdAllP, Set.ncard_union_eq hdACRM, Set.ncard_union_eq hdACR,
    Set.ncard_union_eq hdAC, ncard_setA, ncard_setC, ncard_setR, hMcard, hP₀.ncard_eq]

theorem IsTypeECover.ncard_eq {S : Set CounterexampleVertex} (h : IsTypeECover S) :
    S.ncard = 19 := by
  obtain ⟨P₀, hP₀, rfl⟩ := h; exact ncard_upper_base setZ1_subset_setQ_union_setZ ncard_setZ1 hP₀

theorem IsTypeECover.u_none_notMem {S : Set CounterexampleVertex} (h : IsTypeECover S) :
    .u none ∉ S := by
  obtain ⟨P₀, hP₀, rfl⟩ := h; have hpSub : P₀ ⊆ setP := (isPrivateChoice_def P₀ ▸ hP₀).1
  rintro ((((h | h) | h) | h) | hP) <;>
    [simp at h; simp at h; simp at h; simp at h; (have := hpSub hP; simp at this)]

/-! ### 2. Induced Vertex Covers of $G'[Q \cup Z]$ and $G'[R \cup U]$ -/

private theorem induce_modifiedGraph_setR_union_setU :
    modifiedGraph.induce (setR ∪ setU) = counterexampleGraph.induce (setR ∪ setU) := by
  ext x y
  simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, modifiedGraph_adj,
    and_iff_left_iff_imp]
  rintro _ hsym
  rcases x.2 with ⟨i, hx⟩ | ⟨k, hx⟩ <;> rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    (rw [hx] at h1; cases h1)

/-- The unique vertex cover of $G'[R \cup U]$ of cardinality 3 is $R$. -/
theorem induce_modifiedGraph_setR_union_setU_isVertexCover_ncard_three_iff
    {S : Set CounterexampleVertex} :
    S ⊆ setR ∪ setU ∧
      (modifiedGraph.induce (setR ∪ setU)).IsVertexCover (Subtype.val ⁻¹' S) ∧
      S.ncard = 3 ↔ S = setR := by
  rw [induce_modifiedGraph_setR_union_setU]
  exact induce_setR_union_setU_isVertexCover_ncard_three_iff

/-- Classification of vertex covers of $G'[R \cup U]$ of cardinality 4: $R \cup \{u\}$ ($u \in U$),
$U$, and $U'$. -/
theorem induce_modifiedGraph_setR_union_setU_isVertexCover_ncard_four_iff
    {S : Set CounterexampleVertex} :
    S ⊆ setR ∪ setU ∧
      (modifiedGraph.induce (setR ∪ setU)).IsVertexCover (Subtype.val ⁻¹' S) ∧
      S.ncard = 4 ↔
      (∃ u ∈ setU, S = setR ∪ {u}) ∨ S = setU ∨ S = setUPrime := by
  rw [induce_modifiedGraph_setR_union_setU]
  exact induce_setR_union_setU_isVertexCover_ncard_four_iff

private theorem induce_modifiedGraph_setQ_union_setZ_bipartite {u v : CounterexampleVertex}
    (hu : u ∈ setQ ∪ setZ) (hv : v ∈ setQ ∪ setZ) (hadj : modifiedGraph.Adj u v) :
    (u ∈ setQ ∧ v ∈ setZ) ∨ (u ∈ setZ ∧ v ∈ setQ) := by
  have hadjG := modifiedGraph_le_counterexampleGraph hadj
  rcases hu with ⟨i, rfl⟩ | ⟨k₁, rfl⟩ <;> rcases hv with ⟨j, rfl⟩ | ⟨k₂, rfl⟩
  · exact False.elim ((by fin_cases i <;> fin_cases j <;> decide :
      ¬counterexampleGraph.Adj (.q i) (.q j)) hadjG)
  · exact Or.inl ⟨⟨i, rfl⟩, ⟨k₂, rfl⟩⟩
  · exact Or.inr ⟨⟨k₁, rfl⟩, ⟨j, rfl⟩⟩
  · exact False.elim ((by
      rcases k₁ with _ | (_ | _ | _) <;> rcases k₂ with _ | (_ | _ | _) <;> decide :
      ¬counterexampleGraph.Adj (.z k₁) (.z k₂)) hadjG)

private theorem z_neighbors_modifiedGraph_of_q0_notMem {S : Set CounterexampleVertex}
    (hvc : (modifiedGraph.induce (setQ ∪ setZ)).IsVertexCover (Subtype.val ⁻¹' S))
    (hq0 : .q 0 ∉ S) :
    ({.z none, .z (some .p12)} : Set CounterexampleVertex) ⊆ S := by
  have hcov : ∀ k, modifiedGraph.Adj (.q 0) (.z k) → .z k ∈ S := fun k h ↦
    (hvc (v := ⟨.q 0, by simp⟩) (w := ⟨.z k, by simp⟩) h).resolve_left hq0
  rintro v (rfl | rfl) <;> exact hcov _ (by simp)

private theorem z_neighbors_modifiedGraph_of_q1_notMem {S : Set CounterexampleVertex}
    (hvc : (modifiedGraph.induce (setQ ∪ setZ)).IsVertexCover (Subtype.val ⁻¹' S))
    (hq1 : .q 1 ∉ S) :
    ({.z none, .z (some .p12), .z (some .p23)} : Set CounterexampleVertex) ⊆ S := by
  have hcov : ∀ k, modifiedGraph.Adj (.q 1) (.z k) → .z k ∈ S := fun k h ↦
    (hvc (v := ⟨.q 1, by simp⟩) (w := ⟨.z k, by simp⟩) h).resolve_left hq1
  rintro v (rfl | rfl | rfl) <;> exact hcov _ (by simp)

/-- The unique vertex cover of $G'[Q \cup Z]$ of cardinality 3 is $Q$. -/
theorem induce_modifiedGraph_setQ_union_setZ_isVertexCover_ncard_three_iff
    {S : Set CounterexampleVertex} :
    S ⊆ setQ ∪ setZ ∧
      (modifiedGraph.induce (setQ ∪ setZ)).IsVertexCover (Subtype.val ⁻¹' S) ∧
      S.ncard = 3 ↔ S = setQ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, hvc, hcard⟩
    have hcov : ∀ u ∈ setQ ∪ setZ, ∀ v ∈ setQ ∪ setZ, modifiedGraph.Adj u v →
        u ∈ S ∨ v ∈ S := fun u hu v hv hadj ↦ hvc (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) hadj
    have hq0 : .q 0 ∈ S := by
      by_contra hq0
      have hz012 := z_neighbors_modifiedGraph_of_q0_notMem hvc hq0
      have hz0 : .z none ∈ S := hz012 (by simp)
      have hz12 : .z (some .p12) ∈ S := hz012 (by simp)
      obtain ⟨w₁, hw₁S, hw₁⟩ : ∃ w ∈ S, w = .q 1 ∨ w = .z (some .p23) := by
        rcases hcov (.q 1) (by simp) (.z (some .p23)) (by simp) (by simp) with h | h <;>
          [exact ⟨_, h, Or.inl rfl⟩; exact ⟨_, h, Or.inr rfl⟩]
      obtain ⟨w₂, hw₂S, hw₂⟩ : ∃ w ∈ S, w = .q 2 ∨ w = .z (some .p13) := by
        rcases hcov (.q 2) (by simp) (.z (some .p13)) (by simp) (by simp) with h | h <;>
          [exact ⟨_, h, Or.inl rfl⟩; exact ⟨_, h, Or.inr rfl⟩]
      have hsub : ({.z none, .z (some .p12), w₁, w₂} : Set CounterexampleVertex) ⊆ S := by
        rintro v (rfl | rfl | rfl | rfl) <;> assumption
      have h4 : ({.z none, .z (some .p12), w₁, w₂} : Set CounterexampleVertex).ncard = 4 := by
        rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl <;>
          (repeat rw [Set.ncard_insert_of_notMem (by simp)]) <;> rw [Set.ncard_singleton]
      have hle := Set.ncard_le_ncard hsub
      omega
    have hq1 : .q 1 ∈ S := by
      by_contra hq1
      have hz := z_neighbors_modifiedGraph_of_q1_notMem hvc hq1
      have hsub : ({.q 0, .z none, .z (some .p12), .z (some .p23)} :
          Set CounterexampleVertex) ⊆ S := by
        rintro v (rfl | hv) <;> [exact hq0; exact hz hv]
      have h4 : ({.q 0, .z none, .z (some .p12), .z (some .p23)} :
          Set CounterexampleVertex).ncard = 4 := by
        repeat rw [Set.ncard_insert_of_notMem (by simp)]
        rw [Set.ncard_singleton]
      have hle := Set.ncard_le_ncard hsub
      omega
    have hq2 : .q 2 ∈ S := by
      by_contra hq2
      have hz13 : .z (some .p13) ∈ S := (hcov _ (by simp) _ (by simp) (by simp)).resolve_left hq2
      have hz23 : .z (some .p23) ∈ S := (hcov _ (by simp) _ (by simp) (by simp)).resolve_left hq2
      have hsub : setZPrime ⊆ S := fun v hv ↦ by
        rcases mem_setZPrime v |>.mp hv with rfl | rfl | rfl | rfl <;> assumption
      have hle := Set.ncard_le_ncard hsub
      rw [ncard_setZPrime, hcard] at hle; omega
    have hQsub : setQ ⊆ S := by rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
    exact (Set.eq_of_subset_of_ncard_le hQsub (by simp [hcard])).symm
  · rintro rfl
    have hG := induce_setQ_union_setZ_isVertexCover_ncard_three_iff.mpr rfl
    exact ⟨hG.1, fun x y hadj ↦ hG.2.1 (modifiedGraph_le_counterexampleGraph hadj), hG.2.2⟩

/-- Classification of vertex covers of $G'[Q \cup Z]$ of cardinality 4: $Q \cup \{z\}$ ($z \in Z$),
$Z$, $Z'$, $Z_1$, and $Z_2$. -/
theorem induce_modifiedGraph_setQ_union_setZ_isVertexCover_ncard_four_iff
    {S : Set CounterexampleVertex} :
    S ⊆ setQ ∪ setZ ∧
      (modifiedGraph.induce (setQ ∪ setZ)).IsVertexCover (Subtype.val ⁻¹' S) ∧
      S.ncard = 4 ↔
      (∃ z ∈ setZ, S = setQ ∪ {z}) ∨ S = setZ ∨ S = setZPrime ∨ S = setZ1 ∨ S = setZ2 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hsub, hvc, hcard⟩
    have hcov : ∀ u ∈ setQ ∪ setZ, ∀ v ∈ setQ ∪ setZ, modifiedGraph.Adj u v →
        u ∈ S ∨ v ∈ S := fun u hu v hv hadj ↦ hvc (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) hadj
    by_cases hQ : setQ ⊆ S
    · obtain ⟨z, hzEq⟩ := Set.ncard_eq_one.mp
        (show (S \ setQ).ncard = 1 by rw [Set.ncard_sdiff hQ, hcard, ncard_setQ])
      have hz_mem : z ∈ S \ setQ := hzEq ▸ Set.mem_singleton z
      refine Or.inl ⟨z, (hsub hz_mem.1).resolve_left hz_mem.2, ?_⟩
      rw [← hzEq, Set.union_sdiff_self, Set.union_eq_right.mpr hQ]
    · by_cases hq2 : .q 2 ∈ S
      · by_cases hq1 : .q 1 ∈ S
        · have hq0 : .q 0 ∉ S := fun hq0 ↦ hQ (by rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption)
          have hz012 := z_neighbors_modifiedGraph_of_q0_notMem hvc hq0
          have hZ2sub : setZ2 ⊆ S := by
            rintro v (rfl | rfl | rfl | rfl) <;>
              [exact hz012 (by simp); exact hz012 (by simp); exact hq1; exact hq2]
          exact Or.inr (Or.inr (Or.inr (Or.inr
            (Set.eq_of_subset_of_ncard_le hZ2sub (by simp [hcard])).symm)))
        · have hz := z_neighbors_modifiedGraph_of_q1_notMem hvc hq1
          have hZ1sub : setZ1 ⊆ S := by
            rintro v (rfl | rfl | rfl | rfl) <;>
              [exact hz (by simp); exact hz (by simp); exact hz (by simp); exact hq2]
          exact Or.inr (Or.inr (Or.inr (Or.inl
            (Set.eq_of_subset_of_ncard_le hZ1sub (by simp [hcard])).symm)))
      · have hz13 : .z (some .p13) ∈ S := (hcov _ (by simp) _ (by simp) (by simp)).resolve_left hq2
        have hz23 : .z (some .p23) ∈ S := (hcov _ (by simp) _ (by simp) (by simp)).resolve_left hq2
        by_cases hZ : setZ ⊆ S
        · exact Or.inr (Or.inl (Set.eq_of_subset_of_ncard_le hZ (by simp [hcard])).symm)
        · have hnotZ012 : .z none ∉ S ∨ .z (some .p12) ∉ S := by
            by_contra! hboth; apply hZ
            rintro _ ⟨_ | (_ | _ | _), rfl⟩ <;>
              [exact hboth.1; exact hboth.2; exact hz23; exact hz13]
          have hq01 : .q 0 ∈ S ∧ .q 1 ∈ S := by
            rcases hnotZ012 with hz0 | hz12
            · exact ⟨(hcov _ (by simp) _ (by simp) (by simp)).resolve_right hz0,
                (hcov _ (by simp) _ (by simp) (by simp)).resolve_right hz0⟩
            · exact ⟨(hcov _ (by simp) _ (by simp) (by simp)).resolve_right hz12,
                (hcov _ (by simp) _ (by simp) (by simp)).resolve_right hz12⟩
          have hZPsub : setZPrime ⊆ S := fun v hv ↦ by
            rcases mem_setZPrime v |>.mp hv with rfl | rfl | rfl | rfl <;>
              [exact hq01.1; exact hq01.2; exact hz13; exact hz23]
          exact Or.inr (Or.inr (Or.inl
            (Set.eq_of_subset_of_ncard_le hZPsub (by simp [hcard])).symm))
  · have hbip (M : Set _) (hsub : M ⊆ setQ ∪ setZ) (hc : M.ncard = 4)
        (hchk : ∀ i : Fin 3, ∀ k : Option PairIdx,
          modifiedGraph.Adj (.q i) (.z k) → .q i ∈ M ∨ .z k ∈ M) :
        M ⊆ setQ ∪ setZ ∧
          (modifiedGraph.induce (setQ ∪ setZ)).IsVertexCover (Subtype.val ⁻¹' M) ∧ M.ncard = 4 := by
      refine ⟨hsub, fun x y hadj ↦ ?_, hc⟩
      change x.1 ∈ M ∨ y.1 ∈ M
      have hadjM : modifiedGraph.Adj x.1 y.1 := hadj
      rcases induce_modifiedGraph_setQ_union_setZ_bipartite x.2 y.2 hadjM with
        ⟨⟨i, hxi⟩, ⟨k, hyk⟩⟩ | ⟨⟨k, hxk⟩, ⟨i, hyi⟩⟩
      · rw [hxi, hyk] at hadjM ⊢; exact hchk i k hadjM
      · rw [hxk, hyi] at hadjM ⊢; exact (hchk i k hadjM.symm).symm
    have hfromG (hG_or : (∃ z ∈ setZ, S = setQ ∪ {z}) ∨ S = setZ ∨ S = setZPrime) :
        S ⊆ setQ ∪ setZ ∧
          (modifiedGraph.induce (setQ ∪ setZ)).IsVertexCover (Subtype.val ⁻¹' S) ∧ S.ncard = 4 := by
      have hG := induce_setQ_union_setZ_isVertexCover_ncard_four_iff.mpr hG_or
      exact ⟨hG.1, fun _ _ hadj ↦ hG.2.1 (modifiedGraph_le_counterexampleGraph hadj), hG.2.2⟩
    rintro (hz | rfl | rfl | rfl | rfl)
    · exact hfromG (Or.inl hz)
    · exact hfromG (Or.inr (Or.inl rfl))
    · exact hfromG (Or.inr (Or.inr rfl))
    · refine hbip setZ1 setZ1_subset_setQ_union_setZ ncard_setZ1 fun i k hqz ↦ ?_
      fin_cases i
      · rcases k with _ | (_ | _ | _) <;>
          [exact Or.inr (by simp); exact Or.inr (by simp); simp at hqz; simp at hqz]
      · rcases k with _ | (_ | _ | _) <;>
          [exact Or.inr (by simp); exact Or.inr (by simp); exact Or.inr (by simp); simp at hqz]
      · exact Or.inl (by simp)
    · refine hbip setZ2 setZ2_subset_setQ_union_setZ ncard_setZ2 fun i k hqz ↦ ?_
      fin_cases i
      · rcases k with _ | (_ | _ | _) <;>
          [exact Or.inr (by simp); exact Or.inr (by simp); simp at hqz; simp at hqz]
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)

/-! ### 3. Minimum Connected Vertex Covers of $G'$ ($\mathrm{cvc}(G') = 19$, Types A–E) -/

private theorem isVertexCover_modifiedGraph_of_counterexampleGraph {S : Set CounterexampleVertex}
    (hvc : counterexampleGraph.IsVertexCover S) : modifiedGraph.IsVertexCover S :=
  fun _ _ hadj ↦ hvc (modifiedGraph_le_counterexampleGraph hadj)

private theorem induce_modifiedGraph_eq_of_z_p13_notMem {S : Set CounterexampleVertex}
    (hz : .z (some .p13) ∉ S) : modifiedGraph.induce S = counterexampleGraph.induce S := by
  ext x y; simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, modifiedGraph_adj,
    and_iff_left_iff_imp]
  rintro _ hsym; rcases Sym2.eq_iff.mp hsym with ⟨_, hy⟩ | ⟨hx, _⟩ <;>
    [exact hz (hy ▸ y.2); exact hz (hx ▸ x.2)]

theorem IsTypeACover.isConnectedVertexCover_modifiedGraph {S : Set CounterexampleVertex}
    (h : IsTypeACover S) : IsConnectedVertexCover modifiedGraph S := by
  refine ⟨isVertexCover_modifiedGraph_of_counterexampleGraph h.isConnectedVertexCover.isVertexCover,
    ?_⟩
  obtain ⟨P₀, hP₀, rfl⟩ := h
  exact connected_induce_base_cover (H := modifiedGraph)
    (fun i hi ↦ (modifiedGraph_adj _ _).mpr ⟨(counterexampleGraph_adj_a_z i _).mpr hi, by simp⟩)
    (fun i hi ↦ (modifiedGraph_adj _ _).mpr ⟨(counterexampleGraph_adj_a_z i _).mpr hi, by simp⟩)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (isPrivateChoice_def P₀ ▸ hP₀).1 (by simp) (by simp) Set.subset_union_right

theorem IsTypeBCover.isConnectedVertexCover_modifiedGraph {S : Set CounterexampleVertex}
    (h : IsTypeBCover S) : IsConnectedVertexCover modifiedGraph S := by
  refine ⟨isVertexCover_modifiedGraph_of_counterexampleGraph h.isConnectedVertexCover.isVertexCover,
    ?_⟩
  obtain ⟨P₀, hP₀, rfl⟩ := h
  exact connected_induce_base_cover (H := modifiedGraph)
    (fun i hi ↦ (modifiedGraph_adj _ _).mpr ⟨(counterexampleGraph_adj_a_z i _).mpr hi, by simp⟩)
    (fun i hi ↦ (modifiedGraph_adj _ _).mpr ⟨(counterexampleGraph_adj_a_z i _).mpr hi, by simp⟩)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (isPrivateChoice_def P₀ ▸ hP₀).1 (by simp) (by simp) setZPrime_subset_setQ_union_setZ

theorem IsTypeCCover.isConnectedVertexCover_modifiedGraph {S : Set CounterexampleVertex}
    (h : IsTypeCCover S) : IsConnectedVertexCover modifiedGraph S := by
  have hz : .z (some .p13) ∉ S := by
    obtain ⟨P₀, hP₀, rfl⟩ := h; have hpSub : P₀ ⊆ setP := (isPrivateChoice_def P₀ ▸ hP₀).1
    rintro ((((h1 | h1) | h1) | h1) | hP) <;>
      [simp at h1; simp at h1; simp at h1; simp at h1; (have := hpSub hP; simp at this)]
  exact ⟨isVertexCover_modifiedGraph_of_counterexampleGraph h.isConnectedVertexCover.isVertexCover,
    induce_modifiedGraph_eq_of_z_p13_notMem hz ▸ h.isConnectedVertexCover.connected⟩

theorem IsTypeDCover.isConnectedVertexCover_modifiedGraph {S : Set CounterexampleVertex}
    (h : IsTypeDCover S) : IsConnectedVertexCover modifiedGraph S := by
  have hz : .z (some .p13) ∉ S := by
    obtain ⟨P₀, hP₀, rfl⟩ := h; have hpSub : P₀ ⊆ setP := (isPrivateChoice_def P₀ ▸ hP₀).1
    rintro ((((h1 | h1) | h1) | h1) | hP) <;>
      [simp at h1; simp at h1; simp at h1; simp at h1; (have := hpSub hP; simp at this)]
  exact ⟨isVertexCover_modifiedGraph_of_counterexampleGraph h.isConnectedVertexCover.isVertexCover,
    induce_modifiedGraph_eq_of_z_p13_notMem hz ▸ h.isConnectedVertexCover.connected⟩

theorem IsTypeECover.isConnectedVertexCover_modifiedGraph {S : Set CounterexampleVertex}
    (h : IsTypeECover S) : IsConnectedVertexCover modifiedGraph S := by
  obtain ⟨P₀, hP₀, rfl⟩ := h
  let T := setA ∪ setC ∪ setR ∪ setZ1 ∪ P₀
  let TA := setA ∪ setC ∪ setR ∪ setZ ∪ P₀
  have hTA_vc := (IsTypeACover.isConnectedVertexCover ⟨P₀, hP₀, rfl⟩).isVertexCover
  have hA : ∀ i, .a i ∈ T := fun i ↦ Or.inl (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
  have hC : ∀ i, .c i ∈ T := fun i ↦ Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  have hR : ∀ i, .r i ∈ T := fun i ↦ Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
  have hdiff : ∀ w ∈ TA, w ≠ .z (some .p13) → w ∈ T := by
    rintro w ((((hw | hw) | hw) | ⟨_ | (_ | _ | _), rfl⟩) | hw) hne <;>
      [exact Or.inl (Or.inl (Or.inl (Or.inl hw))); exact Or.inl (Or.inl (Or.inl (Or.inr hw)));
       exact Or.inl (Or.inl (Or.inr hw)); exact Or.inl (Or.inr (by simp));
       exact Or.inl (Or.inr (by simp)); exact Or.inl (Or.inr (by simp));
       exact absurd rfl hne; exact Or.inr hw]
  have hnb_zp13 : ∀ w, modifiedGraph.Adj (.z (some .p13)) w → w ∈ T := fun w hadj ↦ by
    have hchk : ∀ s : CounterexampleVertex.SumRep,
        modifiedGraph.Adj (.z (some .p13)) (CounterexampleVertex.equivSum.symm s) →
        CounterexampleVertex.equivSum.symm s = .a 0 ∨
          CounterexampleVertex.equivSum.symm s = .a 2 ∨
          CounterexampleVertex.equivSum.symm s = .q 2 := by decide
    have hw := hchk (CounterexampleVertex.equivSum w) (by simpa using hadj)
    rw [CounterexampleVertex.equivSum.symm_apply_apply] at hw
    rcases hw with rfl | rfl | rfl <;> [exact hA 0; exact hA 2; exact Or.inl (Or.inr (by simp))]
  refine ⟨fun u v hadj ↦ ?_, ?_⟩
  · by_cases hu13 : u = .z (some .p13)
    · exact Or.inr (hnb_zp13 v (hu13 ▸ hadj))
    · by_cases hv13 : v = .z (some .p13)
      · exact Or.inl (hnb_zp13 u (hv13 ▸ hadj.symm))
      · exact (hTA_vc (modifiedGraph_le_counterexampleGraph hadj)).imp
          (fun h ↦ hdiff u h hu13) (fun h ↦ hdiff v h hv13)
  · have hpSub : P₀ ⊆ setP := (isPrivateChoice_def P₀ ▸ hP₀).1
    let x₀ : ↥T := ⟨.a 0, hA 0⟩
    let xz12 : ↥T := ⟨.z (some .p12), Or.inl (Or.inr (by simp))⟩
    let xz23 : ↥T := ⟨.z (some .p23), Or.inl (Or.inr (by simp))⟩
    have hr_z12 : (modifiedGraph.induce T).Reachable x₀ xz12 :=
      SimpleGraph.Adj.reachable (by simp : modifiedGraph.Adj (.a 0) (.z (some .p12)))
    have hr_a1 : (modifiedGraph.induce T).Reachable x₀ ⟨.a 1, hA 1⟩ :=
      hr_z12.trans (SimpleGraph.Adj.reachable (by simp : modifiedGraph.Adj (.z (some .p12)) (.a 1)))
    have hr_z23 : (modifiedGraph.induce T).Reachable x₀ xz23 :=
      hr_a1.trans (SimpleGraph.Adj.reachable (by simp : modifiedGraph.Adj (.a 1) (.z (some .p23))))
    have hr_a2 : (modifiedGraph.induce T).Reachable x₀ ⟨.a 2, hA 2⟩ :=
      hr_z23.trans (SimpleGraph.Adj.reachable (by simp : modifiedGraph.Adj (.z (some .p23)) (.a 2)))
    have hrA : ∀ i : Fin 3, (modifiedGraph.induce T).Reachable x₀ ⟨.a i, hA i⟩ := fun i ↦ by
      fin_cases i <;> [exact SimpleGraph.Reachable.rfl; exact hr_a1; exact hr_a2]
    have hrR (i : Fin 3) : (modifiedGraph.induce T).Reachable x₀ ⟨.r i, hR i⟩ :=
      (hrA i).trans (SimpleGraph.Adj.reachable (by simp : modifiedGraph.Adj (.a i) (.r i)))
    have hrC (i : Fin 3) : (modifiedGraph.induce T).Reachable x₀ ⟨.c i, hC i⟩ :=
      (hrR i).trans (SimpleGraph.Adj.reachable (by simp : modifiedGraph.Adj (.r i) (.c i)))
    rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨x₀, fun ⟨v, hv⟩ ↦ ?_⟩
    rcases hv with ((((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hvZ1) | hvP)
    · exact hrA i
    · exact hrC i
    · exact hrR i
    · rcases mem_setZ1 v |>.mp hvZ1 with rfl | rfl | rfl | rfl <;>
        [exact SimpleGraph.Adj.reachable (by simp : modifiedGraph.Adj (.a 0) (.z none));
         exact hr_z12; exact hr_z23;
         exact (hrA 2).trans (SimpleGraph.Adj.reachable (by simp : modifiedGraph.Adj _ _))]
    · rcases hpSub hvP with ⟨i, b, rfl⟩ | ⟨i, b, rfl⟩ <;>
        [exact (hrA i).trans (SimpleGraph.Adj.reachable (by simp : modifiedGraph.Adj _ _));
         exact (hrC i).trans (SimpleGraph.Adj.reachable (by simp : modifiedGraph.Adj _ _))]

private theorem private_triangles_modifiedGraph :
    (∀ S, modifiedGraph.IsVertexCover S →
      (∀ i : Fin 3, 1 ≤ (S ∩ {.privA i 0, .privA i 1}).ncard) ∧
      (∀ i : Fin 3, 1 ≤ (S ∩ {.privC i 0, .privC i 1}).ncard)) ∧
    (∀ S, IsConnectedVertexCover modifiedGraph S → setA ∪ setC ⊆ S) ∧
    (∀ S, IsMinConnectedVertexCover modifiedGraph S →
      setA ∪ setC ⊆ S ∧ IsPrivateChoice (S ∩ setP)) :=
  private_triangle_cut_and_min modifiedGraph_le_counterexampleGraph
    (by simp) (by simp) (w₁ := .q 0) (w₂ := .z (some .p12)) (by simp) (by simp) (by simp)

private theorem isVertexCover_induce_modifiedGraph {U S : Set CounterexampleVertex}
    (hvc : modifiedGraph.IsVertexCover S) :
    (modifiedGraph.induce U).IsVertexCover (Subtype.val ⁻¹' (S ∩ U)) := fun x y hadj ↦ by
  rcases hvc hadj with hx | hy <;> [exact Or.inl ⟨hx, x.2⟩; exact Or.inr ⟨hy, y.2⟩]

private theorem eq_union_four_parts_mod (S : Set CounterexampleVertex) :
    S = (S ∩ (setA ∪ setC)) ∪ (S ∩ setP) ∪ (S ∩ (setQ ∪ setZ)) ∪ (S ∩ (setR ∪ setU)) := by
  ext v
  refine ⟨fun hv ↦ ?_, by rintro (((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv⟩
  rcases v with i | i | ⟨i, b⟩ | ⟨i, b⟩ | i | i | k | k <;>
    [exact Or.inl (Or.inl (Or.inl ⟨hv, by simp⟩)); exact Or.inl (Or.inl (Or.inl ⟨hv, by simp⟩));
     exact Or.inl (Or.inl (Or.inr ⟨hv, by simp⟩)); exact Or.inl (Or.inl (Or.inr ⟨hv, by simp⟩));
     exact Or.inl (Or.inr ⟨hv, by simp⟩); exact Or.inr ⟨hv, by simp⟩;
     exact Or.inl (Or.inr ⟨hv, by simp⟩); exact Or.inr ⟨hv, by simp⟩]

private theorem ncard_eq_sum_four_parts_mod (S : Set CounterexampleVertex) :
    S.ncard = (S ∩ (setA ∪ setC)).ncard + (S ∩ setP).ncard +
      (S ∩ (setQ ∪ setZ)).ncard + (S ∩ (setR ∪ setU)).ncard := by
  have hd1 : Disjoint (S ∩ (setA ∪ setC)) (S ∩ setP) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ ⟨_, hp⟩ <;> simp at hp
  have hd2 : Disjoint ((S ∩ (setA ∪ setC)) ∪ (S ∩ setP)) (S ∩ (setQ ∪ setZ)) := by
    rw [Set.disjoint_left]; rintro _ (⟨_, h⟩ | ⟨_, h⟩) ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> simp at h
  have hd3 : Disjoint (((S ∩ (setA ∪ setC)) ∪ (S ∩ setP)) ∪ (S ∩ (setQ ∪ setZ)))
      (S ∩ (setR ∪ setU)) := by
    rw [Set.disjoint_left]; rintro _ ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;>
      simp at h
  conv_lhs => rw [eq_union_four_parts_mod S]
  rw [Set.ncard_union_eq hd3, Set.ncard_union_eq hd2, Set.ncard_union_eq hd1]

private theorem three_le_priv_ncard {S U : Set CounterexampleVertex}
    (mkP : Fin 3 → Fin 2 → CounterexampleVertex)
    (hinj : ∀ i₁ b₁ i₂ b₂, mkP i₁ b₁ = mkP i₂ b₂ → i₁ = i₂)
    (hmemU : ∀ i b, mkP i b ∈ U)
    (h1 : ∀ i : Fin 3, 1 ≤ (S ∩ {mkP i 0, mkP i 1}).ncard) :
    3 ≤ (S ∩ U).ncard := by
  have hd01 : Disjoint (S ∩ {mkP 0 0, mkP 0 1}) (S ∩ {mkP 1 0, mkP 1 1}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, rfl | rfl⟩ ⟨_, h | h⟩ <;> exact Fin.ne_of_val_ne (by decide) (hinj _ _ _ _ h)
  have hd012 : Disjoint ((S ∩ {mkP 0 0, mkP 0 1}) ∪ (S ∩ {mkP 1 0, mkP 1 1}))
      (S ∩ {mkP 2 0, mkP 2 1}) := by
    rw [Set.disjoint_left]
    rintro _ (⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩) ⟨_, h | h⟩ <;>
      exact Fin.ne_of_val_ne (by decide) (hinj _ _ _ _ h)
  have hsub : ((S ∩ {mkP 0 0, mkP 0 1}) ∪ (S ∩ {mkP 1 0, mkP 1 1})) ∪
      (S ∩ {mkP 2 0, mkP 2 1}) ⊆ S ∩ U := by
    rintro v ((⟨hv, rfl | rfl⟩ | ⟨hv, rfl | rfl⟩) | ⟨hv, rfl | rfl⟩) <;> exact ⟨hv, hmemU _ _⟩
  have hle := Set.ncard_le_ncard hsub
  rw [Set.ncard_union_eq hd012, Set.ncard_union_eq hd01] at hle
  have := h1 0; have := h1 1; have := h1 2
  omega

private theorem six_le_ncard_inter_setP_modifiedGraph {S : Set CounterexampleVertex}
    (hvc : modifiedGraph.IsVertexCover S) : 6 ≤ (S ∩ setP).ncard := by
  obtain ⟨hA, hC⟩ := private_triangles_modifiedGraph.1 S hvc
  have h3A := three_le_priv_ncard (U := setPrivA) .privA
    (fun _ _ _ _ h ↦ (CounterexampleVertex.privA.inj h).1) (by simp) hA
  have h3C := three_le_priv_ncard (U := setPrivC) .privC
    (fun _ _ _ _ h ↦ (CounterexampleVertex.privC.inj h).1) (by simp) hC
  have hd : Disjoint (S ∩ setPrivA) (S ∩ setPrivC) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, _, rfl⟩ ⟨_, _, _, h⟩; cases h
  rw [show S ∩ setP = (S ∩ setPrivA) ∪ (S ∩ setPrivC) by
    rw [setP_def, Set.inter_union_distrib_left], Set.ncard_union_eq hd]; omega

private theorem ncard_setA_union_setC_mod : (setA ∪ setC).ncard = 6 := by
  have hd : Disjoint setA setC := by rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
  rw [Set.ncard_union_eq hd, ncard_setA, ncard_setC]

private theorem nineteen_le_ncard_of_isConnectedVertexCover_modifiedGraph
    {S : Set CounterexampleVertex} (hS : IsConnectedVertexCover modifiedGraph S) :
    19 ≤ S.ncard := by
  have hAC : S ∩ (setA ∪ setC) = setA ∪ setC :=
    Set.inter_eq_right.mpr (private_triangles_modifiedGraph.2.1 S hS)
  have hP := six_le_ncard_inter_setP_modifiedGraph hS.isVertexCover
  have hQZ := three_le_ncard_inter_setQ_union_setZ_of_adj
    (by simp) (by simp) (by simp) hS.isVertexCover
  have hRU := three_le_ncard_inter_setR_union_setU_of_adj
    (by simp) (by simp) (by simp) hS.isVertexCover
  have hsum := ncard_eq_sum_four_parts_mod S
  rw [hAC, ncard_setA_union_setC_mod] at hsum
  by_contra hlt
  have hSQ : S ∩ (setQ ∪ setZ) = setQ :=
    induce_modifiedGraph_setQ_union_setZ_isVertexCover_ncard_three_iff.mp
      ⟨Set.inter_subset_right, isVertexCover_induce_modifiedGraph hS.isVertexCover, by omega⟩
  have hSR : S ∩ (setR ∪ setU) = setR :=
    induce_modifiedGraph_setR_union_setU_isVertexCover_ncard_three_iff.mp
      ⟨Set.inter_subset_right, isVertexCover_induce_modifiedGraph hS.isVertexCover, by omega⟩
  have hSEq : S = setA ∪ setC ∪ setQ ∪ setR ∪ (S ∩ setP) := by
    conv_lhs => rw [eq_union_four_parts_mod S]
    rw [hAC, hSQ, hSR]; ext v; simp only [Set.mem_union]; tauto
  exact not_connected_induce_setQ_setR modifiedGraph_le_counterexampleGraph
    Set.inter_subset_right (hSEq ▸ hS.connected)

/-- The connected vertex cover number of `modifiedGraph` is 19. -/
theorem cvc_modifiedGraph : cvc modifiedGraph = 19 := by
  have hTypeA : IsTypeACover (setA ∪ setC ∪ setR ∪ setZ ∪ privateChoiceSet 0 0) :=
    ⟨privateChoiceSet 0 0, isPrivateChoice_privateChoiceSet 0 0, rfl⟩
  exact le_antisymm
    (hTypeA.ncard_eq ▸ hTypeA.isConnectedVertexCover_modifiedGraph.cvc_le_ncard)
    ((le_cvc_iff connected_modifiedGraph).mpr
      fun _ ↦ nineteen_le_ncard_of_isConnectedVertexCover_modifiedGraph)

private theorem not_connected_induce_modifiedGraph_setR_setZ2 {P₀ : Set CounterexampleVertex}
    (hP₀ : P₀ ⊆ setP) :
    ¬(modifiedGraph.induce (setA ∪ setC ∪ setR ∪ setZ2 ∪ P₀)).Connected := by
  refine not_connected_induce_of_isolated_slice modifiedGraph_le_counterexampleGraph 2
    (by simp) (by simp) (fun k hadj hm ↦ ?_) (fun k _ hm ↦ ?_)
  · rcases hm with ((((h | h) | h) | h) | hP)
    · simp at h
    · simp at h
    · simp at h
    · rcases mem_setZ2 (.z k) |>.mp h with hEq | hEq | hEq | hEq <;>
        [cases hEq; cases hEq; cases hEq; cases hEq] <;> simp at hadj
    · have := hP₀ hP; simp at this
  · rcases hm with ((((h | h) | h) | h) | hP) <;>
      [simp at h; simp at h; simp at h; simp at h; (have := hP₀ hP; simp at this)]

/-- Exact classification of minimum connected vertex covers (cardinality 19) of `modifiedGraph`
into Types A, B, C, D, and E. -/
theorem isConnectedVertexCover_modifiedGraph_ncard_nineteen_iff {S : Set CounterexampleVertex} :
    IsConnectedVertexCover modifiedGraph S ∧ S.ncard = 19 ↔
      IsTypeACover S ∨ IsTypeBCover S ∨ IsTypeCCover S ∨ IsTypeDCover S ∨ IsTypeECover S := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hScvc, hcard⟩
    have hmin : IsMinConnectedVertexCover modifiedGraph S :=
      (isMinConnectedVertexCover_iff_ncard_eq_cvc connected_modifiedGraph).mpr
        ⟨hScvc, hcard.trans cvc_modifiedGraph.symm⟩
    obtain ⟨hsubAC, hP₀⟩ := private_triangles_modifiedGraph.2.2 S hmin
    have hAC : S ∩ (setA ∪ setC) = setA ∪ setC := Set.inter_eq_right.mpr hsubAC
    have hQZ := three_le_ncard_inter_setQ_union_setZ_of_adj
      (by simp) (by simp) (by simp) hScvc.isVertexCover
    have hRU := three_le_ncard_inter_setR_union_setU_of_adj
      (by simp) (by simp) (by simp) hScvc.isVertexCover
    have hsum := ncard_eq_sum_four_parts_mod S
    rw [hcard, hAC, ncard_setA_union_setC_mod, hP₀.ncard_eq] at hsum
    have hcases : (S ∩ (setQ ∪ setZ)).ncard = 4 ∧ (S ∩ (setR ∪ setU)).ncard = 3 ∨
        (S ∩ (setQ ∪ setZ)).ncard = 3 ∧ (S ∩ (setR ∪ setU)).ncard = 4 := by omega
    rcases hcases with ⟨h4, h3⟩ | ⟨h3, h4⟩
    · have hSR : S ∩ (setR ∪ setU) = setR :=
        induce_modifiedGraph_setR_union_setU_isVertexCover_ncard_three_iff.mp
          ⟨Set.inter_subset_right, isVertexCover_induce_modifiedGraph hScvc.isVertexCover, h3⟩
      have hre (M : Set _) (hM : S ∩ (setQ ∪ setZ) = M) :
          S = setA ∪ setC ∪ setR ∪ M ∪ (S ∩ setP) := by
        conv_lhs => rw [eq_union_four_parts_mod S]
        rw [hAC, hM, hSR]; ext v; simp only [Set.mem_union]; tauto
      rcases induce_modifiedGraph_setQ_union_setZ_isVertexCover_ncard_four_iff.mp
          ⟨Set.inter_subset_right, isVertexCover_induce_modifiedGraph hScvc.isVertexCover, h4⟩
        with ⟨z, hz, hM⟩ | hM | hM | hM | hM
      · exact False.elim (not_connected_induce_setR_setQ_singleton_z
          modifiedGraph_le_counterexampleGraph Set.inter_subset_right hz
          (hre _ hM ▸ hScvc.connected))
      · exact Or.inl ⟨S ∩ setP, hP₀, hre _ hM⟩
      · exact Or.inr (Or.inl ⟨S ∩ setP, hP₀, hre _ hM⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨S ∩ setP, hP₀, hre _ hM⟩)))
      · exact False.elim (not_connected_induce_modifiedGraph_setR_setZ2
          Set.inter_subset_right (hre _ hM ▸ hScvc.connected))
    · have hSQ : S ∩ (setQ ∪ setZ) = setQ :=
        induce_modifiedGraph_setQ_union_setZ_isVertexCover_ncard_three_iff.mp
          ⟨Set.inter_subset_right, isVertexCover_induce_modifiedGraph hScvc.isVertexCover, h3⟩
      have hre (M : Set _) (hM : S ∩ (setR ∪ setU) = M) :
          S = setA ∪ setC ∪ setQ ∪ M ∪ (S ∩ setP) := by
        conv_lhs => rw [eq_union_four_parts_mod S]
        rw [hAC, hSQ, hM]; ext v; simp only [Set.mem_union]; tauto
      rcases induce_modifiedGraph_setR_union_setU_isVertexCover_ncard_four_iff.mp
          ⟨Set.inter_subset_right, isVertexCover_induce_modifiedGraph hScvc.isVertexCover, h4⟩
        with ⟨u, hu, hM⟩ | hM | hM
      · exact False.elim (not_connected_induce_setQ_setR_singleton_u
          modifiedGraph_le_counterexampleGraph Set.inter_subset_right hu
          (hre _ hM ▸ hScvc.connected))
      · exact Or.inr (Or.inr (Or.inl ⟨S ∩ setP, hP₀, hre _ hM⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨S ∩ setP, hP₀, hre _ hM⟩)))
  · rintro (h | h | h | h | h) <;>
      exact ⟨h.isConnectedVertexCover_modifiedGraph, h.ncard_eq⟩

/-- Every vertex of `modifiedGraph` belongs to at least one minimum connected vertex cover. -/
theorem forall_mem_isMinConnectedVertexCover_modifiedGraph (v : CounterexampleVertex) :
    ∃ S : Set CounterexampleVertex, IsMinConnectedVertexCover modifiedGraph S ∧ v ∈ S := by
  have hmkA (fA fC : Fin 3 → Fin 2) : IsMinConnectedVertexCover modifiedGraph
      (setA ∪ setC ∪ setR ∪ setZ ∪ privateChoiceSet fA fC) := by
    have hA : IsTypeACover (setA ∪ setC ∪ setR ∪ setZ ∪ privateChoiceSet fA fC) :=
      ⟨_, isPrivateChoice_privateChoiceSet fA fC, rfl⟩
    exact (isMinConnectedVertexCover_iff_ncard_eq_cvc connected_modifiedGraph).mpr
      ⟨hA.isConnectedVertexCover_modifiedGraph, hA.ncard_eq.trans cvc_modifiedGraph.symm⟩
  have hmkC : IsMinConnectedVertexCover modifiedGraph
      (setA ∪ setC ∪ setQ ∪ setU ∪ privateChoiceSet 0 0) := by
    have hC : IsTypeCCover (setA ∪ setC ∪ setQ ∪ setU ∪ privateChoiceSet 0 0) :=
      ⟨_, isPrivateChoice_privateChoiceSet 0 0, rfl⟩
    exact (isMinConnectedVertexCover_iff_ncard_eq_cvc connected_modifiedGraph).mpr
      ⟨hC.isConnectedVertexCover_modifiedGraph, hC.ncard_eq.trans cvc_modifiedGraph.symm⟩
  rcases v with i | i | ⟨i, b⟩ | ⟨i, b⟩ | i | i | k | k <;>
    [exact ⟨_, hmkA 0 0, by simp⟩; exact ⟨_, hmkA 0 0, by simp⟩;
     exact ⟨_, hmkA (fun _ ↦ b) 0, Or.inr (mem_privateChoiceSet.mpr (Or.inl ⟨i, rfl⟩))⟩;
     exact ⟨_, hmkA 0 (fun _ ↦ b), Or.inr (mem_privateChoiceSet.mpr (Or.inr ⟨i, rfl⟩))⟩;
     exact ⟨_, hmkC, by simp⟩; exact ⟨_, hmkA 0 0, by simp⟩;
     exact ⟨_, hmkA 0 0, by simp⟩; exact ⟨_, hmkC, by simp⟩]

/-! ### 4. Guard-Rerouting Invariant on Types B, C, D, and E -/

private def ChainList {α : Type*} (r : α → α → Prop) : List α → Prop
  | [] | [_] => True
  | x :: y :: zs => r x y ∧ ChainList r (y :: zs)

private def chainListBool {α : Type*} (rb : α → α → Bool) : List α → Bool
  | [] | [_] => true
  | x :: y :: zs => rb x y && chainListBool rb (y :: zs)

private theorem chainList_of_chainListBool {α : Type*} {rb : α → α → Bool} {r : α → α → Prop}
    (hr : ∀ x y, rb x y = true → r x y) : ∀ l : List α, chainListBool rb l = true → ChainList r l
  | [], _ | [_], _ => trivial
  | x :: y :: zs, h => by
    simp only [chainListBool, Bool.and_eq_true] at h
    exact ⟨hr x y h.1, chainList_of_chainListBool hr (y :: zs) h.2⟩

private theorem exists_perm_of_nodup_chainList {α : Type*} {r : α → α → Prop} :
    ∀ (a : α) (xs : List α), (a :: xs).Nodup → ChainList r (a :: xs) →
      ∃ σ : Equiv.Perm α, σ ((a :: xs).getLast (List.cons_ne_nil a xs)) = a ∧
        (∀ x, x ≠ (a :: xs).getLast (List.cons_ne_nil a xs) → x ∈ a :: xs → r x (σ x)) ∧
        (∀ x, x ∉ a :: xs → σ x = x)
  | a, [], _, _ =>
    ⟨Equiv.refl α, rfl, fun _ hx hmem ↦ absurd (List.mem_singleton.mp hmem) hx, fun _ _ ↦ rfl⟩
  | a, a₁ :: rest, hnd, hch => by
    classical
    obtain ⟨ha_not, hnd'⟩ := List.nodup_cons.mp hnd; obtain ⟨hra, hch'⟩ := hch
    obtain ⟨σ', hlast, hstep, hfix⟩ := exists_perm_of_nodup_chainList a₁ rest hnd' hch'
    have hσ'a : σ' a = a := hfix a ha_not
    let b := (a₁ :: rest).getLast (List.cons_ne_nil a₁ rest)
    have hgetLast : (a :: a₁ :: rest).getLast (List.cons_ne_nil a (a₁ :: rest)) = b := rfl
    refine ⟨σ'.trans (Equiv.swap a a₁), ?_, ?_, ?_⟩
    · rw [hgetLast, Equiv.trans_apply, hlast, Equiv.swap_apply_right]
    · intro x hxb hxmem; rw [hgetLast] at hxb
      rcases List.mem_cons.mp hxmem with rfl | hxrest
      · rw [Equiv.trans_apply, hσ'a, Equiv.swap_apply_left]; exact hra
      · have hxa : x ≠ a := fun h ↦ ha_not (h ▸ hxrest)
        have h1 : σ' x ≠ a := fun h ↦ hxa (σ'.injective (h.trans hσ'a.symm))
        have h2 : σ' x ≠ a₁ := fun h ↦ hxb (σ'.injective (h.trans hlast.symm))
        rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hstep x hxb hxrest
    · intro x hxnot
      have hxa : x ≠ a := fun h ↦ hxnot (h ▸ List.mem_cons_self ..)
      have hxrest : x ∉ a₁ :: rest := fun h ↦ hxnot (List.mem_cons_of_mem a h)
      have hxa₁ : x ≠ a₁ := fun h ↦ hxrest (h ▸ List.mem_cons_self ..)
      rw [Equiv.trans_apply, hfix x hxrest, Equiv.swap_apply_of_ne_of_ne hxa hxa₁]

private theorem suffix_from_chainList {α : Type*} {r : α → α → Prop} {a : α} :
    ∀ (c : α) (xs : List α), (c :: xs).Nodup → ChainList r (c :: xs) → a ∈ c :: xs →
      ∃ ys : List α, (a :: ys).Nodup ∧ ChainList r (a :: ys) ∧
        (a :: ys).getLast (List.cons_ne_nil a ys) = (c :: xs).getLast (List.cons_ne_nil c xs)
  | _, xs, hnd, hch, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact ⟨xs, hnd, hch, rfl⟩
    · cases xs with
      | nil => cases hmem'
      | cons d rest => exact suffix_from_chainList d rest (List.nodup_cons.mp hnd).2 hch.2 hmem'

private theorem exists_nodup_chainList_of_reflTransGen {α : Type*}
    {r : α → α → Prop} {a b : α} (h : Relation.ReflTransGen r a b) :
    ∃ xs : List α, (a :: xs).Nodup ∧ ChainList r (a :: xs) ∧
      (a :: xs).getLast (List.cons_ne_nil a xs) = b := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], List.nodup_singleton b, trivial, rfl⟩
  | @head a c hab _ ih =>
    obtain ⟨xs, hnd, hch, hlast⟩ := ih
    by_cases ha : a ∈ c :: xs
    · obtain ⟨ys, hnd', hch', hlast'⟩ := suffix_from_chainList c xs hnd hch ha
      exact ⟨ys, hnd', hch', hlast'.trans hlast⟩
    · exact ⟨c :: xs, List.nodup_cons.mpr ⟨ha, hnd⟩, ⟨hab, hch⟩, hlast⟩

private theorem reflTransGen_head_of_chainList {α : Type*} {r : α → α → Prop} :
    ∀ (w : α) (ws : List α), ChainList r (w :: ws) → ∀ z ∈ w :: ws, Relation.ReflTransGen r w z
  | _, [], _, _, hz => List.mem_singleton.mp hz ▸ .refl
  | _, w₁ :: rest, hch, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hz' <;>
      [exact .refl; exact .head hch.1 (reflTransGen_head_of_chainList w₁ rest hch.2 z hz')]

private theorem reflTransGen_getLast_of_chainList {α : Type*} {r : α → α → Prop} :
    ∀ (w : α) (ws : List α), ChainList r (w :: ws) → ∀ z ∈ w :: ws,
      Relation.ReflTransGen r z ((w :: ws).getLast (List.cons_ne_nil w ws))
  | _, [], _, _, hz => List.mem_singleton.mp hz ▸ .refl
  | _, w₁ :: rest, hch, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact .head hch.1
        (reflTransGen_getLast_of_chainList w₁ rest hch.2 w₁ (List.mem_cons_self ..))
    · exact reflTransGen_getLast_of_chainList w₁ rest hch.2 z hz'

private def dfRel {V : Type*} (G : SimpleGraph V) {S T : Set V} (f : ↥S ≃ ↥T) (x y : ↥S) : Prop :=
  x.1 = (f y : V) ∨ G.Adj x.1 (f y : V)

private theorem isLegalGuardMove_of_reroute {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (f : ↥S ≃ ↥T) (hf : ∀ x : ↥S, (f x : V) = x.1 ∨ G.Adj x.1 (f x : V))
    {u v : V} (huS : u ∈ S) (hvT : v ∈ T) (hadj : G.Adj u v)
    (hreach : Relation.ReflTransGen (dfRel G f) (f.symm ⟨v, hvT⟩) ⟨u, huS⟩) :
    IsLegalGuardMove G s(u, v) S T := by
  classical
  let x₀ : ↥S := f.symm ⟨v, hvT⟩; let x_u : ↥S := ⟨u, huS⟩
  have hfx₀ : (f x₀ : V) = v := congrArg Subtype.val (f.apply_symm_apply ⟨v, hvT⟩)
  obtain ⟨xs, hnd, hch, hlast⟩ := exists_nodup_chainList_of_reflTransGen hreach
  obtain ⟨σ, hσ_last, hσ_step, hσ_fix⟩ := exists_perm_of_nodup_chainList x₀ xs hnd hch
  rw [hlast] at hσ_last hσ_step; refine ⟨hadj, σ.trans f, fun x ↦ ?_, x_u, ?_⟩
  · by_cases hxu : x = x_u
    · rw [hxu, Equiv.trans_apply, hσ_last, hfx₀]; exact Or.inr hadj
    · by_cases hmem : x ∈ x₀ :: xs
      · exact (hσ_step x hxu hmem).imp Eq.symm id
      · rw [Equiv.trans_apply, hσ_fix x hmem]; exact hf x
  · rw [Equiv.trans_apply, hσ_last, hfx₀]

private theorem isLegalGuardMove_of_reroute_rev {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (f : ↥S ≃ ↥T) (hf : ∀ x : ↥S, (f x : V) = x.1 ∨ G.Adj x.1 (f x : V))
    {u v : V} (huT : u ∈ T) (hvS : v ∈ S) (hadj : G.Adj u v)
    (hreach : Relation.ReflTransGen (dfRel G f) (f.symm ⟨u, huT⟩) ⟨v, hvS⟩) :
    IsLegalGuardMove G s(u, v) T S := by
  have hf_symm : ∀ y : ↥T, (f.symm y : V) = y.1 ∨ G.Adj y.1 (f.symm y : V) := fun y ↦ by
    have h := hf (f.symm y); rw [f.apply_symm_apply] at h; exact h.imp Eq.symm (·.symm)
  have hrev : ∀ {a b : ↥S}, Relation.ReflTransGen (dfRel G f) a b →
      Relation.ReflTransGen (dfRel G f.symm) (f b) (f a) := fun h ↦ by
    induction h with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      refine Relation.ReflTransGen.head ?_ ih
      change (f c : V) = (f.symm (f b) : V) ∨ G.Adj (f c : V) (f.symm (f b) : V)
      rw [f.symm_apply_apply]; exact hbc.imp Eq.symm (·.symm)
  exact isLegalGuardMove_of_reroute f.symm hf_symm huT hvS hadj (by simpa using hrev hreach)

private def coreB : Set CounterexampleVertex := setA ∪ setC ∪ setR ∪ setZPrime
private def coreC : Set CounterexampleVertex := setA ∪ setC ∪ setQ ∪ setU
private def coreD : Set CounterexampleVertex := setA ∪ setC ∪ setQ ∪ setUPrime
private def coreE : Set CounterexampleVertex := setA ∪ setC ∪ setR ∪ setZ1

private def vecB : Fin 13 → CounterexampleVertex
  | ⟨0, _⟩ => .a 0 | ⟨1, _⟩ => .a 1 | ⟨2, _⟩ => .a 2 | ⟨3, _⟩ => .c 0 | ⟨4, _⟩ => .c 1
  | ⟨5, _⟩ => .c 2 | ⟨6, _⟩ => .r 0 | ⟨7, _⟩ => .r 1 | ⟨8, _⟩ => .r 2 | ⟨9, _⟩ => .q 0
  | ⟨10, _⟩ => .q 1 | ⟨11, _⟩ => .z (some .p13) | ⟨12, _⟩ => .z (some .p23)
private def vecC : Fin 13 → CounterexampleVertex
  | ⟨0, _⟩ => .a 0 | ⟨1, _⟩ => .a 1 | ⟨2, _⟩ => .a 2 | ⟨3, _⟩ => .c 0 | ⟨4, _⟩ => .c 1
  | ⟨5, _⟩ => .c 2 | ⟨6, _⟩ => .q 0 | ⟨7, _⟩ => .q 1 | ⟨8, _⟩ => .q 2 | ⟨9, _⟩ => .u none
  | ⟨10, _⟩ => .u (some .p12) | ⟨11, _⟩ => .u (some .p13) | ⟨12, _⟩ => .u (some .p23)
private def vecD : Fin 13 → CounterexampleVertex
  | ⟨0, _⟩ => .a 0 | ⟨1, _⟩ => .a 1 | ⟨2, _⟩ => .a 2 | ⟨3, _⟩ => .c 0 | ⟨4, _⟩ => .c 1
  | ⟨5, _⟩ => .c 2 | ⟨6, _⟩ => .q 0 | ⟨7, _⟩ => .q 1 | ⟨8, _⟩ => .q 2 | ⟨9, _⟩ => .r 0
  | ⟨10, _⟩ => .r 1 | ⟨11, _⟩ => .u (some .p13) | ⟨12, _⟩ => .u (some .p23)
private def vecE : Fin 13 → CounterexampleVertex
  | ⟨0, _⟩ => .a 0 | ⟨1, _⟩ => .a 1 | ⟨2, _⟩ => .a 2 | ⟨3, _⟩ => .c 0 | ⟨4, _⟩ => .c 1
  | ⟨5, _⟩ => .c 2 | ⟨6, _⟩ => .r 0 | ⟨7, _⟩ => .r 1 | ⟨8, _⟩ => .r 2 | ⟨9, _⟩ => .z none
  | ⟨10, _⟩ => .z (some .p12) | ⟨11, _⟩ => .q 2 | ⟨12, _⟩ => .z (some .p23)

private theorem vecB_injective : Function.Injective vecB := by intro i j; revert i j; decide
private theorem vecC_injective : Function.Injective vecC := by intro i j; revert i j; decide
private theorem vecD_injective : Function.Injective vecD := by intro i j; revert i j; decide
private theorem vecE_injective : Function.Injective vecE := by intro i j; revert i j; decide

private theorem mem_coreB_iff (v : CounterexampleVertex) :
    v ∈ coreB ↔ (∃ i, v = .a i) ∨ (∃ i, v = .c i) ∨ (∃ i, v = .r i) ∨
      v = .q 0 ∨ v = .q 1 ∨ v = .z (some .p13) ∨ v = .z (some .p23) := by
  simp only [coreB, Set.mem_union, mem_setA, mem_setC, mem_setR, mem_setZPrime]; tauto
private theorem mem_coreC_iff (v : CounterexampleVertex) :
    v ∈ coreC ↔ (∃ i, v = .a i) ∨ (∃ i, v = .c i) ∨ (∃ i, v = .q i) ∨ (∃ k, v = .u k) := by
  simp only [coreC, Set.mem_union, mem_setA, mem_setC, mem_setQ, mem_setU]; tauto
private theorem mem_coreD_iff (v : CounterexampleVertex) :
    v ∈ coreD ↔ (∃ i, v = .a i) ∨ (∃ i, v = .c i) ∨ (∃ i, v = .q i) ∨
      v = .r 0 ∨ v = .r 1 ∨ v = .u (some .p13) ∨ v = .u (some .p23) := by
  simp only [coreD, Set.mem_union, mem_setA, mem_setC, mem_setQ, mem_setUPrime]; tauto
private theorem mem_coreE_iff (v : CounterexampleVertex) :
    v ∈ coreE ↔ (∃ i, v = .a i) ∨ (∃ i, v = .c i) ∨ (∃ i, v = .r i) ∨
      v = .z none ∨ v = .z (some .p12) ∨ v = .z (some .p23) ∨ v = .q 2 := by
  simp only [coreE, Set.mem_union, mem_setA, mem_setC, mem_setR, mem_setZ1]; tauto

private theorem range_vecB : Set.range vecB = coreB := by
  ext v; rw [mem_coreB_iff]
  rcases v with i | i | ⟨i, b⟩ | ⟨i, b⟩ | i | i | (_ | (_ | _ | _)) | (_ | (_ | _ | _)) <;>
    first | (fin_cases i <;> decide) | decide +revert
private theorem range_vecC : Set.range vecC = coreC := by
  ext v; rw [mem_coreC_iff]
  rcases v with i | i | ⟨i, b⟩ | ⟨i, b⟩ | i | i | (_ | (_ | _ | _)) | (_ | (_ | _ | _)) <;>
    first | (fin_cases i <;> decide) | decide +revert
private theorem range_vecD : Set.range vecD = coreD := by
  ext v; rw [mem_coreD_iff]
  rcases v with i | i | ⟨i, b⟩ | ⟨i, b⟩ | i | i | (_ | (_ | _ | _)) | (_ | (_ | _ | _)) <;>
    first | (fin_cases i <;> decide) | decide +revert
private theorem range_vecE : Set.range vecE = coreE := by
  ext v; rw [mem_coreE_iff]
  rcases v with i | i | ⟨i, b⟩ | ⟨i, b⟩ | i | i | (_ | (_ | _ | _)) | (_ | (_ | _ | _)) <;>
    first | (fin_cases i <;> decide) | decide +revert

private noncomputable def mkCoreEquiv {S T : Set CounterexampleVertex}
    {vS vT : Fin 13 → CounterexampleVertex} (hvS_inj : Function.Injective vS)
    (hvS_rng : Set.range vS = S) (hvT_inj : Function.Injective vT) (hvT_rng : Set.range vT = T)
    (step : CounterexampleVertex → CounterexampleVertex)
    (hmem : ∀ i : Fin 13, ∃ j : Fin 13, step (vS i) = vT j)
    (hinj : ∀ i j : Fin 13, step (vS i) = step (vS j) → i = j) : ↥S ≃ ↥T := by
  let eS : Fin 13 ≃ ↥S := (Equiv.ofInjective vS hvS_inj).trans (Set.equivOfEq hvS_rng)
  let eT : Fin 13 ≃ ↥T := (Equiv.ofInjective vT hvT_inj).trans (Set.equivOfEq hvT_rng)
  have hstepT : ∀ x : ↥S, step x.1 ∈ T := fun x ↦ by
    obtain ⟨i, hi⟩ : x.1 ∈ Set.range vS := hvS_rng.symm ▸ x.2
    obtain ⟨j, hj⟩ := hmem i; exact hvT_rng ▸ ⟨j, hj.symm.trans (congrArg step hi)⟩
  let g : ↥S → ↥T := fun x ↦ ⟨step x.1, hstepT x⟩
  have hg_inj : Function.Injective g := fun x y hxy ↦ by
    obtain ⟨i, hi⟩ : x.1 ∈ Set.range vS := hvS_rng.symm ▸ x.2
    obtain ⟨j, hj⟩ : y.1 ∈ Set.range vS := hvS_rng.symm ▸ y.2
    have heq : step (vS i) = step (vS j) := by rw [hi, hj]; exact congrArg Subtype.val hxy
    exact Subtype.ext (hi.symm.trans ((congrArg vS (hinj i j heq)).trans hj))
  let h : Fin 13 → Fin 13 := fun i ↦ eT.symm (g (eS i))
  have hh_bij :=
    Finite.injective_iff_bijective.mp (eT.symm.injective.comp (hg_inj.comp eS.injective))
  exact eS.symm.trans ((Equiv.ofBijective h hh_bij).trans eT)

private theorem mkCoreEquiv_val {S T : Set CounterexampleVertex}
    {vS vT : Fin 13 → CounterexampleVertex} (hvS_inj : Function.Injective vS)
    (hvS_rng : Set.range vS = S) (hvT_inj : Function.Injective vT) (hvT_rng : Set.range vT = T)
    (step : CounterexampleVertex → CounterexampleVertex)
    (hmem : ∀ i : Fin 13, ∃ j : Fin 13, step (vS i) = vT j)
    (hinj : ∀ i j : Fin 13, step (vS i) = step (vS j) → i = j) (x : ↥S) :
    (mkCoreEquiv hvS_inj hvS_rng hvT_inj hvT_rng step hmem hinj x : CounterexampleVertex) =
      step x.1 := by
  let eS : Fin 13 ≃ ↥S := (Equiv.ofInjective vS hvS_inj).trans (Set.equivOfEq hvS_rng)
  let eT : Fin 13 ≃ ↥T := (Equiv.ofInjective vT hvT_inj).trans (Set.equivOfEq hvT_rng)
  change (eT (eT.symm ⟨step (eS (eS.symm x)).1, _⟩)).1 = step x.1
  rw [eT.apply_symm_apply, eS.apply_symm_apply]

private def dfStepBool (step : CounterexampleVertex → CounterexampleVertex)
    (x y : CounterexampleVertex) : Bool :=
  decide (x = step y) || decide (modifiedGraph.Adj x (step y))

private theorem getLast_val_eq {α : Type*} {p : α → Prop} :
    ∀ (x : Subtype p) (xs : List (Subtype p)),
      ((x :: xs).getLast (List.cons_ne_nil x xs)).1 =
        (x.1 :: xs.map Subtype.val).getLast (List.cons_ne_nil x.1 _)
  | _, [] => rfl
  | _, y :: ys => getLast_val_eq y ys

private theorem lift_chainList_dfRel {S T : Set CounterexampleVertex} (f : ↥S ≃ ↥T)
    (step : CounterexampleVertex → CounterexampleVertex)
    (hf_val : ∀ x : ↥S, (f x : CounterexampleVertex) = step x.1) :
    ∀ (l : List ↥S),
      ChainList (fun x y ↦ x = step y ∨ modifiedGraph.Adj x (step y)) (l.map Subtype.val) →
      ChainList (dfRel modifiedGraph f) l
  | [], _ | [_], _ => trivial
  | a :: b :: cs, h => ⟨by simpa [dfRel, hf_val] using h.1,
      lift_chainList_dfRel f step hf_val (b :: cs) h.2⟩

private theorem closedWalk_core_reroute {S T : Set CounterexampleVertex}
    {vS vT : Fin 13 → CounterexampleVertex} (hvS_inj : Function.Injective vS)
    (hvS_rng : Set.range vS = S) (hvT_inj : Function.Injective vT) (hvT_rng : Set.range vT = T)
    (step : CounterexampleVertex → CounterexampleVertex)
    (hmem : ∀ i : Fin 13, ∃ j : Fin 13, step (vS i) = vT j)
    (hinj : ∀ i j : Fin 13, step (vS i) = step (vS j) → i = j)
    (hleg : ∀ i : Fin 13, step (vS i) = vS i ∨ modifiedGraph.Adj (vS i) (step (vS i)))
    (w₀ : CounterexampleVertex) (ws : List CounterexampleVertex)
    (hw_sub : ∀ x ∈ w₀ :: ws, ∃ i : Fin 13, vS i = x)
    (hw_last : (w₀ :: ws).getLast (List.cons_ne_nil w₀ ws) = w₀)
    (hw_chain : chainListBool (dfStepBool step) (w₀ :: ws) = true) :
    let f := mkCoreEquiv hvS_inj hvS_rng hvT_inj hvT_rng step hmem hinj
    (∀ u ∈ S, ∀ (v : CounterexampleVertex) (hv : v ∈ T),
      modifiedGraph.Adj u v → (f.symm ⟨v, hv⟩).1 ∈ w₀ :: ws → u ∈ w₀ :: ws →
      IsLegalGuardMove modifiedGraph s(u, v) S T) ∧
    (∀ (u : CounterexampleVertex) (hu : u ∈ T), ∀ v ∈ S,
      modifiedGraph.Adj u v → (f.symm ⟨u, hu⟩).1 ∈ w₀ :: ws → v ∈ w₀ :: ws →
      IsLegalGuardMove modifiedGraph s(u, v) T S) := by
  intro f
  have hf_val := mkCoreEquiv_val hvS_inj hvS_rng hvT_inj hvT_rng step hmem hinj
  have hf_leg : ∀ x : ↥S, (f x : CounterexampleVertex) = x.1 ∨
      modifiedGraph.Adj x.1 (f x : CounterexampleVertex) := fun x ↦ by
    obtain ⟨i, hi⟩ : x.1 ∈ Set.range vS := hvS_rng.symm ▸ x.2; rw [hf_val, ← hi]; exact hleg i
  have hw_S : ∀ x ∈ w₀ :: ws, x ∈ S := fun x hx ↦ by
    obtain ⟨i, hi⟩ := hw_sub x hx; exact hvS_rng ▸ ⟨i, hi⟩
  let wS₀ : ↥S := ⟨w₀, hw_S w₀ (List.mem_cons_self ..)⟩
  let wsS : List ↥S := ws.pmap Subtype.mk fun x hx ↦ hw_S x (List.mem_cons_of_mem w₀ hx)
  have hmap_tl : wsS.map Subtype.val = ws := by simp [wsS, List.map_pmap]
  have hmap_val : (wS₀ :: wsS).map Subtype.val = w₀ :: ws := congrArg (w₀ :: ·) hmap_tl
  have hwS_last : (wS₀ :: wsS).getLast (List.cons_ne_nil wS₀ wsS) = wS₀ := by
    apply Subtype.ext; rw [getLast_val_eq wS₀ wsS]; simpa [hmap_tl, wS₀] using hw_last
  have hchV : ChainList (fun x y ↦ x = step y ∨ modifiedGraph.Adj x (step y)) (w₀ :: ws) := by
    refine chainList_of_chainListBool (fun x y h ↦ ?_) (w₀ :: ws) hw_chain
    simp only [dfStepBool, Bool.or_eq_true, decide_eq_true_eq] at h; exact h
  have hwS_chain := lift_chainList_dfRel f step hf_val (wS₀ :: wsS) (hmap_val.symm ▸ hchV)
  have hmem_lift : ∀ a : ↥S, a.1 ∈ w₀ :: ws → a ∈ wS₀ :: wsS := fun a ha ↦ by
    rw [← hmap_val, List.mem_map] at ha; obtain ⟨b, hb, hba⟩ := ha; exact Subtype.ext hba ▸ hb
  have hreach_all : ∀ a b : ↥S, a.1 ∈ w₀ :: ws → b.1 ∈ w₀ :: ws →
      Relation.ReflTransGen (dfRel modifiedGraph f) a b := fun a b ha hb ↦ by
    have h1 := reflTransGen_getLast_of_chainList wS₀ wsS hwS_chain a (hmem_lift a ha)
    rw [hwS_last] at h1
    exact h1.trans (reflTransGen_head_of_chainList wS₀ wsS hwS_chain b (hmem_lift b hb))
  exact ⟨fun u hu v hv hadj h1 h2 ↦
      isLegalGuardMove_of_reroute f hf_leg hu hv hadj (hreach_all _ _ h1 h2),
    fun u hu v hv hadj h1 h2 ↦
      isLegalGuardMove_of_reroute_rev f hf_leg hu hv hadj (hreach_all _ _ h1 h2)⟩

private theorem closedWalk_full_reroute {S T : Set CounterexampleVertex}
    {vS vT : Fin 13 → CounterexampleVertex} (hvS_inj : Function.Injective vS)
    (hvS_rng : Set.range vS = S) (hvT_inj : Function.Injective vT) (hvT_rng : Set.range vT = T)
    (step : CounterexampleVertex → CounterexampleVertex)
    (hmem : ∀ i : Fin 13, ∃ j : Fin 13, step (vS i) = vT j)
    (hinj : ∀ i j : Fin 13, step (vS i) = step (vS j) → i = j)
    (hleg : ∀ i : Fin 13, step (vS i) = vS i ∨ modifiedGraph.Adj (vS i) (step (vS i)))
    (w₀ : CounterexampleVertex) (ws : List CounterexampleVertex)
    (hw_sub : ∀ x ∈ w₀ :: ws, ∃ i : Fin 13, vS i = x) (hw_cov : ∀ i : Fin 13, vS i ∈ w₀ :: ws)
    (hw_last : (w₀ :: ws).getLast (List.cons_ne_nil w₀ ws) = w₀)
    (hw_chain : chainListBool (dfStepBool step) (w₀ :: ws) = true) :
    (∀ u ∈ S, ∀ v ∈ T, modifiedGraph.Adj u v → IsLegalGuardMove modifiedGraph s(u, v) S T) ∧
    (∀ u ∈ T, ∀ v ∈ S, modifiedGraph.Adj u v → IsLegalGuardMove modifiedGraph s(u, v) T S) := by
  have hmem_ws : ∀ x ∈ S, x ∈ w₀ :: ws := fun x hx ↦ by
    obtain ⟨i, rfl⟩ : x ∈ Set.range vS := hvS_rng.symm ▸ hx; exact hw_cov i
  have h := closedWalk_core_reroute hvS_inj hvS_rng hvT_inj hvT_rng step
    hmem hinj hleg w₀ ws hw_sub hw_last hw_chain
  exact ⟨fun u hu v hv hadj ↦ h.1 u hu v hv hadj (hmem_ws _ (Subtype.prop _)) (hmem_ws u hu),
    fun u hu v hv hadj ↦ h.2 u hu v hv hadj (hmem_ws _ (Subtype.prop _)) (hmem_ws v hv)⟩

private def stepEB : CounterexampleVertex → CounterexampleVertex
  | .q 2 => .z (some .p13) | .z none => .q 0 | .z (some .p12) => .q 1 | v => v
private def stepED : CounterexampleVertex → CounterexampleVertex
  | .z (some .p23) => .a 1 | .a 1 => .r 1 | .r 1 => .u (some .p23) | .r 2 => .u (some .p13)
  | .z none => .q 0 | .z (some .p12) => .q 1 | v => v
private def stepBD : CounterexampleVertex → CounterexampleVertex
  | .z (some .p23) => .a 1 | .a 1 => .r 1 | .r 1 => .u (some .p23) | .r 2 => .u (some .p13)
  | .z (some .p13) => .q 2 | v => v
private def stepBC : CounterexampleVertex → CounterexampleVertex
  | .z (some .p23) => .q 1 | .q 1 => .c 1 | .c 1 => .u (some .p23) | .z (some .p13) => .q 2
  | .r 0 => .u none | .r 1 => .u (some .p12) | .r 2 => .u (some .p13) | v => v
private def stepDC : CounterexampleVertex → CounterexampleVertex
  | .r 0 => .u none | .r 1 => .u (some .p12) | v => v
private def stepEC : CounterexampleVertex → CounterexampleVertex
  | .z (some .p23) => .q 2 | .q 2 => .c 2 | .c 2 => .u (some .p23)
  | .z none => .q 0 | .z (some .p12) => .q 1
  | .r 0 => .u none | .r 1 => .u (some .p12) | .r 2 => .u (some .p13) | v => v

private theorem move_EB_and_BE :
    (∀ u ∈ coreE, ∀ v ∈ coreB, modifiedGraph.Adj u v →
      IsLegalGuardMove modifiedGraph s(u, v) coreE coreB) ∧
    (∀ u ∈ coreB, ∀ v ∈ coreE, modifiedGraph.Adj u v →
      IsLegalGuardMove modifiedGraph s(u, v) coreB coreE) :=
  closedWalk_full_reroute vecE_injective range_vecE vecB_injective range_vecB stepEB
    (by decide) (by intro i j; revert i j; decide) (by decide) (.a 0)
    [.q 2, .c 2, .r 2, .a 2, .z (some .p23), .a 1, .r 1, .c 1, .z (some .p12),
      .a 0, .r 0, .c 0, .z none, .a 0] (by decide) (by decide) rfl (by decide)

private theorem move_ED_and_DE :
    (∀ u ∈ coreE, ∀ v ∈ coreD, modifiedGraph.Adj u v →
      IsLegalGuardMove modifiedGraph s(u, v) coreE coreD) ∧
    (∀ u ∈ coreD, ∀ v ∈ coreE, modifiedGraph.Adj u v →
      IsLegalGuardMove modifiedGraph s(u, v) coreD coreE) :=
  closedWalk_full_reroute vecE_injective range_vecE vecD_injective range_vecD stepED
    (by decide) (by intro i j; revert i j; decide) (by decide) (.a 0)
    [.r 0, .c 0, .r 2, .a 2, .q 2, .c 2, .r 1, .c 1, .a 1,
      .z (some .p23), .z (some .p12), .z none, .a 0] (by decide) (by decide) rfl (by decide)

private theorem move_BD_and_DB :
    (∀ u ∈ coreB, ∀ v ∈ coreD, modifiedGraph.Adj u v →
      IsLegalGuardMove modifiedGraph s(u, v) coreB coreD) ∧
    (∀ u ∈ coreD, ∀ v ∈ coreB, modifiedGraph.Adj u v →
      IsLegalGuardMove modifiedGraph s(u, v) coreD coreB) :=
  closedWalk_full_reroute vecB_injective range_vecB vecD_injective range_vecD stepBD
    (by decide) (by intro i j; revert i j; decide) (by decide) (.a 0)
    [.q 0, .c 0, .r 0, .r 2, .c 2, .r 1, .c 1, .a 1, .q 1,
      .z (some .p23), .a 2, .z (some .p13), .a 0] (by decide) (by decide) rfl (by decide)

private theorem move_BC_and_CB :
    (∀ u ∈ coreB, ∀ v ∈ coreC, modifiedGraph.Adj u v →
      IsLegalGuardMove modifiedGraph s(u, v) coreB coreC) ∧
    (∀ u ∈ coreC, ∀ v ∈ coreB, modifiedGraph.Adj u v →
      IsLegalGuardMove modifiedGraph s(u, v) coreC coreB) :=
  closedWalk_full_reroute vecB_injective range_vecB vecC_injective range_vecC stepBC
    (by decide) (by intro i j; revert i j; decide) (by decide) (.a 0)
    [.q 0, .c 0, .r 0, .r 2, .c 2, .c 1, .r 1, .q 1, .a 1,
      .z (some .p23), .a 2, .z (some .p13), .a 0] (by decide) (by decide) rfl (by decide)

private theorem move_DC :
    ∀ u ∈ coreD, ∀ v ∈ coreC, modifiedGraph.Adj u v →
      IsLegalGuardMove modifiedGraph s(u, v) coreD coreC :=
  (closedWalk_full_reroute vecD_injective range_vecD vecC_injective range_vecC stepDC
    (by decide) (by intro i j; revert i j; decide) (by decide) (.a 0)
    [.q 0, .c 0, .r 1, .a 1, .q 1, .c 1, .u (some .p23), .c 2, .q 2,
      .a 2, .q 2, .c 2, .u (some .p13), .c 0, .r 0, .a 0] (by decide) (by decide) rfl (by decide)).1

private theorem move_EC_u0_u12 :
    ∀ u ∈ coreE, ∀ v, (v = .u none ∨ v = .u (some .p12)) → modifiedGraph.Adj u v →
      IsLegalGuardMove modifiedGraph s(u, v) coreE coreC := by
  let ws : List CounterexampleVertex := [.r 0, .r 1, .c 1, .r 1, .r 0, .c 0]
  have hmem : ∀ i : Fin 13, ∃ j : Fin 13, stepEC (vecE i) = vecC j := by decide
  have hinj : ∀ i j : Fin 13, stepEC (vecE i) = stepEC (vecE j) → i = j := by
    intro i j; revert i j; decide
  have h := closedWalk_core_reroute vecE_injective range_vecE vecC_injective range_vecC stepEC
    hmem hinj (by decide) (.c 0) ws (by decide) rfl (by decide)
  let f := mkCoreEquiv vecE_injective range_vecE vecC_injective range_vecC stepEC hmem hinj
  have hf_val := mkCoreEquiv_val vecE_injective range_vecE vecC_injective range_vecC stepEC
    hmem hinj
  intro u huE v hv hadj
  have hvC : v ∈ coreC := by rcases hv with rfl | rfl <;> simp [mem_coreC_iff]
  have pre (w : CounterexampleVertex) (hw : w ∈ coreE) (hs : stepEC w = v)
      (hws : w ∈ .c 0 :: ws) : (f.symm ⟨v, hvC⟩).1 ∈ .c 0 :: ws := by
    have hfw : f ⟨w, hw⟩ = ⟨v, hvC⟩ := Subtype.ext ((hf_val ⟨w, hw⟩).trans hs)
    rw [← hfw, f.symm_apply_apply]; exact hws
  have hpre : (f.symm ⟨v, hvC⟩).1 ∈ (.c 0 :: ws) := by
    rcases hv with rfl | rfl <;>
      [exact pre (.r 0) (by simp [mem_coreE_iff]) rfl (by simp [ws]);
       exact pre (.r 1) (by simp [mem_coreE_iff]) rfl (by simp [ws])]
  have hu_ws : u ∈ (.c 0 :: ws) := by
    obtain ⟨i, rfl⟩ : u ∈ Set.range vecE := range_vecE.symm ▸ huE
    have hnb : ∀ i : Fin 13,
        (modifiedGraph.Adj (vecE i) (.u none) ∨ modifiedGraph.Adj (vecE i) (.u (some .p12))) →
        vecE i ∈ (.c 0 :: ws) := by decide
    exact hnb i (by rcases hv with rfl | rfl <;> [exact Or.inl hadj; exact Or.inr hadj])
  exact h.1 u huE v hvC hadj hpre hu_ws

private theorem move_CE_z0_z12 :
    ∀ u ∈ coreC, ∀ v, (v = .z none ∨ v = .z (some .p12)) → modifiedGraph.Adj u v →
      IsLegalGuardMove modifiedGraph s(u, v) coreC coreE := by
  let ws : List CounterexampleVertex :=
    [.z none, .z (some .p12), .a 1, .z (some .p12), .z none, .a 0]
  have hmem : ∀ i : Fin 13, ∃ j : Fin 13, stepEC (vecE i) = vecC j := by decide
  have hinj : ∀ i j : Fin 13, stepEC (vecE i) = stepEC (vecE j) → i = j := by
    intro i j; revert i j; decide
  have h := closedWalk_core_reroute vecE_injective range_vecE vecC_injective range_vecC stepEC
    hmem hinj (by decide) (.a 0) ws (by decide) rfl (by decide)
  let f := mkCoreEquiv vecE_injective range_vecE vecC_injective range_vecC stepEC hmem hinj
  have hf_val := mkCoreEquiv_val vecE_injective range_vecE vecC_injective range_vecC stepEC
    hmem hinj
  intro u huC v hv hadj
  have hvE : v ∈ coreE := by rcases hv with rfl | rfl <;> simp [mem_coreE_iff]
  have hv_ws : v ∈ (.a 0 :: ws) := by rcases hv with rfl | rfl <;> simp [ws]
  have pre (w : CounterexampleVertex) (hw : w ∈ coreE) (hs : stepEC w = u)
      (hws : w ∈ .a 0 :: ws) : (f.symm ⟨u, huC⟩).1 ∈ .a 0 :: ws := by
    have hfw : f ⟨w, hw⟩ = ⟨u, huC⟩ := Subtype.ext ((hf_val ⟨w, hw⟩).trans hs)
    rw [← hfw, f.symm_apply_apply]; exact hws
  have hpre : (f.symm ⟨u, huC⟩).1 ∈ (.a 0 :: ws) := by
    obtain ⟨j, hj⟩ : u ∈ Set.range vecC := range_vecC.symm ▸ huC
    have hnb : ∀ j : Fin 13,
        (modifiedGraph.Adj (vecC j) (.z none) ∨ modifiedGraph.Adj (vecC j) (.z (some .p12))) →
        vecC j = .a 0 ∨ vecC j = .a 1 ∨ vecC j = .q 0 ∨ vecC j = .q 1 := by decide
    have huc := hnb j (by
      rcases hv with rfl | rfl <;> [exact Or.inl (hj ▸ hadj); exact Or.inr (hj ▸ hadj)])
    rw [hj] at huc
    rcases huc with rfl | rfl | rfl | rfl <;>
      [exact pre (.a 0) (by simp [mem_coreE_iff]) rfl (by simp [ws]);
       exact pre (.a 1) (by simp [mem_coreE_iff]) rfl (by simp [ws]);
       exact pre (.z none) (by simp [mem_coreE_iff]) rfl (by simp [ws]);
       exact pre (.z (some .p12)) (by simp [mem_coreE_iff]) rfl (by simp [ws])]
  exact h.2 u huC v hvE hadj hpre hv_ws

private theorem disjoint_core_setP {C₀ : Set CounterexampleVertex}
    (hC₀ : C₀ = coreB ∨ C₀ = coreC ∨ C₀ = coreD ∨ C₀ = coreE) : Disjoint C₀ setP := by
  rw [Set.disjoint_left]; intro v hvC hvP
  rcases hvP with ⟨i, b, rfl⟩ | ⟨i, b, rfl⟩ <;> rcases hC₀ with rfl | rfl | rfl | rfl <;>
    simp [mem_coreB_iff, mem_coreC_iff, mem_coreD_iff, mem_coreE_iff] at hvC

private theorem private_triangle_step {S : Set CounterexampleVertex}
    {s₀ p u v : CounterexampleVertex} (hsS : s₀ ∈ S) (hpS : p ∈ S) (hvS : v ∉ S)
    (hps : modifiedGraph.Adj p s₀) (hu_or : u = s₀ ∨ u = p) (hadj : modifiedGraph.Adj u v) :
    IsLegalGuardMove modifiedGraph s(u, v) S (insert v S \ {p}) := by
  rcases hu_or with rfl | hup
  · have hpath : (SimpleGraph.Walk.cons hps .nil).IsPath := by simp [hps.ne]
    refine isLegalGuardMove_insert_diff_of_isPath (SimpleGraph.Walk.cons hps .nil) hpath ?_ hadj hvS
    intro x hx
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · subst hup
    exact isLegalGuardMove_insert_diff_of_isPath (.nil : modifiedGraph.Walk u u)
      SimpleGraph.Walk.IsPath.nil (fun x hx ↦ (List.mem_singleton.mp hx) ▸ hpS) hadj hvS

private theorem private_attack_response {C₀ P₀ : Set CounterexampleVertex}
    (hAC : setA ∪ setC ⊆ C₀) (hdC : Disjoint C₀ setP) (hP₀ : IsPrivateChoice P₀)
    {u v : CounterexampleVertex} (hv : v ∉ C₀ ∪ P₀) (hvP : v ∈ setP)
    (hadj : modifiedGraph.Adj u v) :
    ∃ P₁, IsPrivateChoice P₁ ∧ IsLegalGuardMove modifiedGraph s(u, v) (C₀ ∪ P₀) (C₀ ∪ P₁) := by
  obtain ⟨fA, fC, rfl⟩ := isPrivateChoice_iff_exists_choice.mp hP₀
  have hbit : ∀ b b' q : Fin 2, q ≠ b → b ≠ b' → b' = q := by
    intro b b' q; fin_cases b <;> fin_cases b' <;> fin_cases q <;> decide
  have hadjG := modifiedGraph_le_counterexampleGraph hadj
  rcases hvP with ⟨i, b, rfl⟩ | ⟨i, b, rfl⟩
  · let p : CounterexampleVertex := .privA i (fA i)
    have hpP₀ : p ∈ privateChoiceSet fA fC := mem_privateChoiceSet.mpr (Or.inl ⟨i, rfl⟩)
    have hfb_ne : fA i ≠ b := fun hEq ↦ hv (Or.inr (hEq ▸ hpP₀))
    have hvp : CounterexampleVertex.privA i b ≠ p :=
      fun hEq ↦ hfb_ne (CounterexampleVertex.privA.inj hEq).2.symm
    let fA' : Fin 3 → Fin 2 := Function.update fA i b
    have hset : insert (.privA i b) (C₀ ∪ privateChoiceSet fA fC) \ {p} =
        C₀ ∪ privateChoiceSet fA' fC := by
      ext w; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union,
        mem_privateChoiceSet]; refine ⟨?_, ?_⟩
      · rintro ⟨rfl | hwC | (⟨j, rfl⟩ | ⟨j, rfl⟩), hwp⟩
        · exact Or.inr (Or.inl ⟨i, by simp [fA']⟩)
        · exact Or.inl hwC
        · by_cases hji : j = i <;>
            [exact absurd (hji ▸ rfl) hwp; exact Or.inr (Or.inl ⟨j, by simp [fA', hji]⟩)]
        · exact Or.inr (Or.inr ⟨j, rfl⟩)
      · rintro (hwC | (⟨j, rfl⟩ | ⟨j, rfl⟩))
        · exact ⟨Or.inr (Or.inl hwC),
            fun hEq ↦ Set.disjoint_left.mp hdC hwC (hEq ▸ Or.inl ⟨i, fA i, rfl⟩)⟩
        · by_cases hji : j = i <;> [exact (by subst hji; simp [fA', hvp]);
            exact ⟨Or.inr (Or.inr (Or.inl ⟨j, by simp [fA', hji]⟩)), by simp [p, hji]⟩]
        · exact ⟨Or.inr (Or.inr (Or.inr ⟨j, rfl⟩)), by simp [p]⟩
    have hu_or : u = .a i ∨ u = p := by
      rcases (counterexampleGraph_adj_privA_iff i b u).mp hadjG.symm with rfl | ⟨b', hb', rfl⟩ <;>
        [exact Or.inl rfl;
         exact Or.inr (congrArg (CounterexampleVertex.privA i) (hbit b b' (fA i) hfb_ne hb'))]
    exact ⟨privateChoiceSet fA' fC, isPrivateChoice_privateChoiceSet fA' fC,
      hset ▸ private_triangle_step (Or.inl (hAC (Or.inl ⟨i, rfl⟩))) (Or.inr hpP₀) hv
        (by simp [p]) hu_or hadj⟩
  · let p : CounterexampleVertex := .privC i (fC i)
    have hpP₀ : p ∈ privateChoiceSet fA fC := mem_privateChoiceSet.mpr (Or.inr ⟨i, rfl⟩)
    have hfb_ne : fC i ≠ b := fun hEq ↦ hv (Or.inr (hEq ▸ hpP₀))
    have hvp : CounterexampleVertex.privC i b ≠ p :=
      fun hEq ↦ hfb_ne (CounterexampleVertex.privC.inj hEq).2.symm
    let fC' : Fin 3 → Fin 2 := Function.update fC i b
    have hset : insert (.privC i b) (C₀ ∪ privateChoiceSet fA fC) \ {p} =
        C₀ ∪ privateChoiceSet fA fC' := by
      ext w; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union,
        mem_privateChoiceSet]; refine ⟨?_, ?_⟩
      · rintro ⟨rfl | hwC | (⟨j, rfl⟩ | ⟨j, rfl⟩), hwp⟩
        · exact Or.inr (Or.inr ⟨i, by simp [fC']⟩)
        · exact Or.inl hwC
        · exact Or.inr (Or.inl ⟨j, rfl⟩)
        · by_cases hji : j = i <;>
            [exact absurd (hji ▸ rfl) hwp; exact Or.inr (Or.inr ⟨j, by simp [fC', hji]⟩)]
      · rintro (hwC | (⟨j, rfl⟩ | ⟨j, rfl⟩))
        · exact ⟨Or.inr (Or.inl hwC),
            fun hEq ↦ Set.disjoint_left.mp hdC hwC (hEq ▸ Or.inr ⟨i, fC i, rfl⟩)⟩
        · exact ⟨Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)), by simp [p]⟩
        · by_cases hji : j = i <;> [exact (by subst hji; simp [fC', hvp]);
            exact ⟨Or.inr (Or.inr (Or.inr ⟨j, by simp [fC', hji]⟩)), by simp [p, hji]⟩]
    have hu_or : u = .c i ∨ u = p := by
      rcases (counterexampleGraph_adj_privC_iff i b u).mp hadjG.symm with rfl | ⟨b', hb', rfl⟩ <;>
        [exact Or.inl rfl;
         exact Or.inr (congrArg (CounterexampleVertex.privC i) (hbit b b' (fC i) hfb_ne hb'))]
    exact ⟨privateChoiceSet fA fC', isPrivateChoice_privateChoiceSet fA fC',
      hset ▸ private_triangle_step (Or.inl (hAC (Or.inr ⟨i, rfl⟩))) (Or.inr hpP₀) hv
        (by simp [p]) hu_or hadj⟩

private theorem core_attack_response {C₀ : Set CounterexampleVertex}
    (hC₀ : C₀ = coreB ∨ C₀ = coreC ∨ C₀ = coreD ∨ C₀ = coreE) (hAC : setA ∪ setC ⊆ C₀)
    {u v : CounterexampleVertex} (hu : u ∈ C₀) (hv : v ∉ C₀) (hvP : v ∉ setP)
    (hadj : modifiedGraph.Adj u v) :
    ∃ C₁, (C₁ = coreB ∨ C₁ = coreC ∨ C₁ = coreD ∨ C₁ = coreE) ∧
      IsLegalGuardMove modifiedGraph s(u, v) C₀ C₁ := by
  have isB : coreB = coreB ∨ coreB = coreC ∨ coreB = coreD ∨ coreB = coreE := Or.inl rfl
  have isC : coreC = coreB ∨ coreC = coreC ∨ coreC = coreD ∨ coreC = coreE := Or.inr (Or.inl rfl)
  have isD : coreD = coreB ∨ coreD = coreC ∨ coreD = coreD ∨ coreD = coreE :=
    Or.inr (Or.inr (Or.inl rfl))
  have isE : coreE = coreB ∨ coreE = coreC ∨ coreE = coreD ∨ coreE = coreE :=
    Or.inr (Or.inr (Or.inr rfl))
  rcases v with i | i | ⟨i, b⟩ | ⟨i, b⟩ | i | i | k | k
  · exact absurd (hAC (Or.inl ⟨i, rfl⟩)) hv
  · exact absurd (hAC (Or.inr ⟨i, rfl⟩)) hv
  · exact absurd (by simp : .privA i b ∈ setP) hvP
  · exact absurd (by simp : .privC i b ∈ setP) hvP
  · rcases hC₀ with rfl | rfl | rfl | rfl
    · fin_cases i <;> [exact absurd (by simp [mem_coreB_iff]) hv;
        exact absurd (by simp [mem_coreB_iff]) hv;
        exact ⟨coreE, isE, move_EB_and_BE.2 u hu _ (by simp [mem_coreE_iff]) hadj⟩]
    · exact absurd (by simp [mem_coreC_iff] : .q i ∈ coreC) hv
    · exact absurd (by simp [mem_coreD_iff] : .q i ∈ coreD) hv
    · fin_cases i <;> [exact ⟨coreB, isB, move_EB_and_BE.1 u hu _ (by simp [mem_coreB_iff]) hadj⟩;
        exact ⟨coreB, isB, move_EB_and_BE.1 u hu _ (by simp [mem_coreB_iff]) hadj⟩;
        exact absurd (by simp [mem_coreE_iff]) hv]
  · rcases hC₀ with rfl | rfl | rfl | rfl
    · exact absurd (by simp [mem_coreB_iff] : .r i ∈ coreB) hv
    · exact ⟨coreB, isB, move_BC_and_CB.2 u hu _ (by simp [mem_coreB_iff]) hadj⟩
    · fin_cases i <;> [exact absurd (by simp [mem_coreD_iff]) hv;
        exact absurd (by simp [mem_coreD_iff]) hv;
        exact ⟨coreE, isE, move_ED_and_DE.2 u hu _ (by simp [mem_coreE_iff]) hadj⟩]
    · exact absurd (by simp [mem_coreE_iff] : .r i ∈ coreE) hv
  · rcases hC₀ with rfl | rfl | rfl | rfl
    · rcases k with _ | (_ | _ | _) <;>
        [exact ⟨coreE, isE, move_EB_and_BE.2 u hu _ (by simp [mem_coreE_iff]) hadj⟩;
         exact ⟨coreE, isE, move_EB_and_BE.2 u hu _ (by simp [mem_coreE_iff]) hadj⟩;
         exact absurd (by simp [mem_coreB_iff]) hv; exact absurd (by simp [mem_coreB_iff]) hv]
    · rcases k with _ | (_ | _ | _) <;>
        [exact ⟨coreE, isE, move_CE_z0_z12 u hu _ (Or.inl rfl) hadj⟩;
         exact ⟨coreE, isE, move_CE_z0_z12 u hu _ (Or.inr rfl) hadj⟩;
         exact ⟨coreB, isB, move_BC_and_CB.2 u hu _ (by simp [mem_coreB_iff]) hadj⟩;
         exact ⟨coreB, isB, move_BC_and_CB.2 u hu _ (by simp [mem_coreB_iff]) hadj⟩]
    · rcases k with _ | (_ | _ | _) <;>
        [exact ⟨coreE, isE, move_ED_and_DE.2 u hu _ (by simp [mem_coreE_iff]) hadj⟩;
         exact ⟨coreE, isE, move_ED_and_DE.2 u hu _ (by simp [mem_coreE_iff]) hadj⟩;
         exact ⟨coreB, isB, move_BD_and_DB.2 u hu _ (by simp [mem_coreB_iff]) hadj⟩;
         exact ⟨coreB, isB, move_BD_and_DB.2 u hu _ (by simp [mem_coreB_iff]) hadj⟩]
    · rcases k with _ | (_ | _ | _) <;>
        [exact absurd (by simp [mem_coreE_iff]) hv; exact absurd (by simp [mem_coreE_iff]) hv;
         exact absurd (by simp [mem_coreE_iff]) hv;
         exact ⟨coreB, isB, move_EB_and_BE.1 u hu _ (by simp [mem_coreB_iff]) hadj⟩]
  · rcases hC₀ with rfl | rfl | rfl | rfl
    · exact ⟨coreC, isC, move_BC_and_CB.1 u hu _ (by simp [mem_coreC_iff]) hadj⟩
    · exact absurd (by simp [mem_coreC_iff] : .u k ∈ coreC) hv
    · rcases k with _ | (_ | _ | _) <;>
        [exact ⟨coreC, isC, move_DC u hu _ (by simp [mem_coreC_iff]) hadj⟩;
         exact ⟨coreC, isC, move_DC u hu _ (by simp [mem_coreC_iff]) hadj⟩;
         exact absurd (by simp [mem_coreD_iff]) hv; exact absurd (by simp [mem_coreD_iff]) hv]
    · rcases k with _ | (_ | _ | _) <;>
        [exact ⟨coreC, isC, move_EC_u0_u12 u hu _ (Or.inl rfl) hadj⟩;
         exact ⟨coreC, isC, move_EC_u0_u12 u hu _ (Or.inr rfl) hadj⟩;
         exact ⟨coreD, isD, move_ED_and_DE.1 u hu _ (by simp [mem_coreD_iff]) hadj⟩;
         exact ⟨coreD, isD, move_ED_and_DE.1 u hu _ (by simp [mem_coreD_iff]) hadj⟩]

private theorem isTypeBCDE_iff_exists_core {S : Set CounterexampleVertex} :
    (IsTypeBCover S ∨ IsTypeCCover S ∨ IsTypeDCover S ∨ IsTypeECover S) ↔
      ∃ C₀ P₀, (C₀ = coreB ∨ C₀ = coreC ∨ C₀ = coreD ∨ C₀ = coreE) ∧
        IsPrivateChoice P₀ ∧ S = C₀ ∪ P₀ := by
  refine ⟨?_, ?_⟩
  · rintro (⟨P₀, hP₀, rfl⟩ | ⟨P₀, hP₀, rfl⟩ | ⟨P₀, hP₀, rfl⟩ | ⟨P₀, hP₀, rfl⟩) <;>
      [exact ⟨coreB, P₀, Or.inl rfl, hP₀, rfl⟩;
       exact ⟨coreC, P₀, Or.inr (Or.inl rfl), hP₀, rfl⟩;
       exact ⟨coreD, P₀, Or.inr (Or.inr (Or.inl rfl)), hP₀, rfl⟩;
       exact ⟨coreE, P₀, Or.inr (Or.inr (Or.inr rfl)), hP₀, rfl⟩]
  · rintro ⟨_, P₀, rfl | rfl | rfl | rfl, hP₀, rfl⟩ <;>
      [exact Or.inl ⟨P₀, hP₀, rfl⟩; exact Or.inr (Or.inl ⟨P₀, hP₀, rfl⟩);
       exact Or.inr (Or.inr (Or.inl ⟨P₀, hP₀, rfl⟩));
       exact Or.inr (Or.inr (Or.inr ⟨P₀, hP₀, rfl⟩))]

private theorem directed_type_BCDE_response {C₀ P₀ : Set CounterexampleVertex}
    (hC₀ : C₀ = coreB ∨ C₀ = coreC ∨ C₀ = coreD ∨ C₀ = coreE) (hP₀ : IsPrivateChoice P₀)
    {u v : CounterexampleVertex} (hu : u ∈ C₀ ∪ P₀) (hv : v ∉ C₀ ∪ P₀)
    (hadj : modifiedGraph.Adj u v) :
    ∃ T, (IsTypeBCover T ∨ IsTypeCCover T ∨ IsTypeDCover T ∨ IsTypeECover T) ∧
      IsLegalGuardMove modifiedGraph s(u, v) (C₀ ∪ P₀) T := by
  have hAC : setA ∪ setC ⊆ C₀ := by
    rcases hC₀ with rfl | rfl | rfl | rfl <;>
      (rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;>
        simp [mem_coreB_iff, mem_coreC_iff, mem_coreD_iff, mem_coreE_iff])
  have hdC := disjoint_core_setP hC₀; have hpSub : P₀ ⊆ setP := (isPrivateChoice_def P₀ ▸ hP₀).1
  by_cases hvP : v ∈ setP
  · obtain ⟨P₁, hP₁, hm⟩ := private_attack_response hAC hdC hP₀ hv hvP hadj
    exact ⟨C₀ ∪ P₁, isTypeBCDE_iff_exists_core.mpr ⟨C₀, P₁, hC₀, hP₁, rfl⟩, hm⟩
  · have huC : u ∈ C₀ := by
      rcases hu with huC | huP; · exact huC
      exfalso; have hadjG := modifiedGraph_le_counterexampleGraph hadj
      rcases hpSub huP with ⟨i, b, rfl⟩ | ⟨i, b, rfl⟩
      · rcases (counterexampleGraph_adj_privA_iff i b v).mp hadjG with rfl | ⟨b', _, rfl⟩ <;>
          [exact hv (Or.inl (hAC (Or.inl ⟨i, rfl⟩))); exact hvP (by simp)]
      · rcases (counterexampleGraph_adj_privC_iff i b v).mp hadjG with rfl | ⟨b', _, rfl⟩ <;>
          [exact hv (Or.inl (hAC (Or.inr ⟨i, rfl⟩))); exact hvP (by simp)]
    obtain ⟨C₁, hC₁, hmC⟩ := core_attack_response hC₀ hAC huC (fun h ↦ hv (Or.inl h)) hvP hadj
    exact ⟨C₁ ∪ P₀, isTypeBCDE_iff_exists_core.mpr ⟨C₁, P₀, hC₁, hP₀, rfl⟩,
      hmC.union_isGuardShift (hdC.mono_right hpSub) ((disjoint_core_setP hC₁).mono_right hpSub)
        (IsGuardShift.refl modifiedGraph P₀)⟩

/-- Every configuration of Type B, C, D, or E on `modifiedGraph` admits a one-round legal guard
response to any attacked edge ending in a configuration of Type B, C, D, or E. -/
theorem exists_type_BCDE_response_modifiedGraph {S : Set CounterexampleVertex}
    (hS : IsTypeBCover S ∨ IsTypeCCover S ∨ IsTypeDCover S ∨ IsTypeECover S)
    {e : Sym2 CounterexampleVertex} (he : e ∈ modifiedGraph.edgeSet) :
    ∃ T : Set CounterexampleVertex,
      (IsTypeBCover T ∨ IsTypeCCover T ∨ IsTypeDCover T ∨ IsTypeECover T) ∧
      IsLegalGuardMove modifiedGraph e S T := by
  have hScvc : IsConnectedVertexCover modifiedGraph S := by
    rcases hS with h | h | h | h <;> exact h.isConnectedVertexCover_modifiedGraph
  obtain ⟨C₀, P₀, hC₀, hP₀, rfl⟩ := isTypeBCDE_iff_exists_core.mp hS
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : modifiedGraph.Adj x y := he
    by_cases hx : x ∈ C₀ ∪ P₀
    · by_cases hy : y ∈ C₀ ∪ P₀
      · exact ⟨C₀ ∪ P₀, hS, isLegalGuardMove_self_of_mem_of_mem hadj hx hy⟩
      · exact directed_type_BCDE_response hC₀ hP₀ hx hy hadj
    · obtain ⟨T, hT, hm⟩ := directed_type_BCDE_response hC₀ hP₀
        ((hScvc.isVertexCover hadj).resolve_left hx) hx hadj.symm
      exact ⟨T, hT, Sym2.eq_swap ▸ hm⟩

/-- Every configuration of Type B, C, D, or E on `modifiedGraph` is eternally winning. -/
theorem isEternallyWinning_modifiedGraph_of_type_BCDE {S : Set CounterexampleVertex}
    (hS : IsTypeBCover S ∨ IsTypeCCover S ∨ IsTypeDCover S ∨ IsTypeECover S) :
    IsEternallyWinning modifiedGraph S := by
  refine isEternallyWinning_of_invariant_cvc
    (W := {T | IsTypeBCover T ∨ IsTypeCCover T ∨ IsTypeDCover T ∨ IsTypeECover T}) hS fun T hT ↦
    ⟨?_, fun _ he ↦ exists_type_BCDE_response_modifiedGraph hT he⟩
  rcases hT with h | h | h | h <;> exact h.isConnectedVertexCover_modifiedGraph

/-- Against any infinite sequence of edge attacks on `modifiedGraph`, starting from a Type B, C, D,
or E configuration, the defender has an infinite legal play using only configurations of Types B, C,
D, and E. -/
theorem exists_play_type_BCDE_modifiedGraph {S₀ : Set CounterexampleVertex}
    (hS₀ : IsTypeBCover S₀ ∨ IsTypeCCover S₀ ∨ IsTypeDCover S₀ ∨ IsTypeECover S₀)
    (seq : ℕ → {e : Sym2 CounterexampleVertex // e ∈ modifiedGraph.edgeSet}) :
    ∃ play : ℕ → Set CounterexampleVertex, play 0 = S₀ ∧
      (∀ t, IsTypeBCover (play t) ∨ IsTypeCCover (play t) ∨
        IsTypeDCover (play t) ∨ IsTypeECover (play t)) ∧
      ∀ t, IsLegalGuardMove modifiedGraph (seq t).1 (play t) (play (t + 1)) := by
  classical
  let step (t : ℕ) (st : {S : Set CounterexampleVertex //
      IsTypeBCover S ∨ IsTypeCCover S ∨ IsTypeDCover S ∨ IsTypeECover S}) :
      {S : Set CounterexampleVertex //
        IsTypeBCover S ∨ IsTypeCCover S ∨ IsTypeDCover S ∨ IsTypeECover S} :=
    let h := exists_type_BCDE_response_modifiedGraph st.2 (seq t).2; ⟨h.choose, h.choose_spec.1⟩
  let state := Nat.rec (motive := fun _ ↦ {S : Set CounterexampleVertex //
      IsTypeBCover S ∨ IsTypeCCover S ∨ IsTypeDCover S ∨ IsTypeECover S}) ⟨S₀, hS₀⟩ step
  exact ⟨fun t ↦ (state t).1, rfl, fun t ↦ (state t).2,
    fun t ↦ (exists_type_BCDE_response_modifiedGraph (state t).2 (seq t).2).choose_spec.2⟩

/-- On `modifiedGraph`, the eternal connected vertex cover number equals the connected vertex cover
number. -/
theorem ecvc_eq_cvc_modifiedGraph : ecvc modifiedGraph = cvc modifiedGraph := by
  let S₀ := setA ∪ setC ∪ setR ∪ setZPrime ∪ privateChoiceSet 0 0
  have hB : IsTypeBCover S₀ := ⟨privateChoiceSet 0 0, isPrivateChoice_privateChoiceSet 0 0, rfl⟩
  have hmin : IsMinConnectedVertexCover modifiedGraph S₀ :=
    (isMinConnectedVertexCover_iff_ncard_eq_cvc connected_modifiedGraph).mpr
      ⟨hB.isConnectedVertexCover_modifiedGraph, hB.ncard_eq.trans cvc_modifiedGraph.symm⟩
  exact ecvc_eq_cvc_of_exists_isMinConnectedVertexCover_isEternallyWinning
    connected_modifiedGraph ⟨S₀, hmin, isEternallyWinning_modifiedGraph_of_type_BCDE (Or.inl hB)⟩

/-- The eternal connected vertex cover number of `modifiedGraph` is 19. -/
theorem ecvc_modifiedGraph : ecvc modifiedGraph = 19 :=
  ecvc_eq_cvc_modifiedGraph.trans cvc_modifiedGraph

/-! ### 5. Defeat of Type A Configurations on $G'$ -/

private theorem isLegalGuardMove_mono {V : Type*} {G H : SimpleGraph V} (hGH : G ≤ H)
    {e : Sym2 V} {S T : Set V} (hm : IsLegalGuardMove G e S T) : IsLegalGuardMove H e S T := by
  rw [isLegalGuardMove_def] at hm ⊢; obtain ⟨he, f, hf, x, hx⟩ := hm
  exact ⟨SimpleGraph.edgeSet_mono hGH he, f, fun y ↦ (hf y).imp id (hGH ·), x, hx⟩

/-- No Type A cover of `modifiedGraph` admits a legal guard response to an attack on `s(.c 0, .u
none)` that remains a connected vertex cover of `modifiedGraph`. -/
theorem not_isLegalGuardMove_modifiedGraph_c0_u0_of_isTypeACover
    {S T : Set CounterexampleVertex} (hS : IsTypeACover S)
    (hT : IsConnectedVertexCover modifiedGraph T) :
    ¬IsLegalGuardMove modifiedGraph s(.c 0, .u none) S T := by
  intro hm
  have hTcard : T.ncard = 19 := hm.ncard_eq.trans hS.ncard_eq
  have huT : .u none ∈ T := hm.mem_right_of_notMem_left hS.u_none_notMem
  have hTC : IsTypeCCover T := by
    rcases isConnectedVertexCover_modifiedGraph_ncard_nineteen_iff.mp ⟨hT, hTcard⟩
      with h | h | h | h | h <;> first | exact h | exact absurd huT h.u_none_notMem
  exact not_isLegalGuardMove_c0_u0_of_isTypeACover hS hTC.isConnectedVertexCover
    (isLegalGuardMove_mono modifiedGraph_le_counterexampleGraph hm)

/-- No Type A configuration of `modifiedGraph` is eternally winning. -/
theorem not_isEternallyWinning_modifiedGraph_of_isTypeACover {S : Set CounterexampleVertex}
    (hS : IsTypeACover S) : ¬IsEternallyWinning modifiedGraph S :=
  not_isEternallyWinning_of_no_response_ncard (e := s(.c 0, .u none)) (by simp)
    fun _ hT _ ↦ not_isLegalGuardMove_modifiedGraph_c0_u0_of_isTypeACover hS hT

/-- `modifiedGraph` admits a minimum connected vertex cover that is not eternally winning. -/
theorem exists_isMinConnectedVertexCover_modifiedGraph_not_isEternallyWinning :
    ∃ S : Set CounterexampleVertex,
      IsMinConnectedVertexCover modifiedGraph S ∧ ¬IsEternallyWinning modifiedGraph S := by
  let S := setA ∪ setC ∪ setR ∪ setZ ∪ privateChoiceSet 0 0
  have hA : IsTypeACover S := ⟨privateChoiceSet 0 0, isPrivateChoice_privateChoiceSet 0 0, rfl⟩
  refine ⟨S, (isMinConnectedVertexCover_iff_ncard_eq_cvc connected_modifiedGraph).mpr
    ⟨hA.isConnectedVertexCover_modifiedGraph, hA.ncard_eq.trans cvc_modifiedGraph.symm⟩,
    not_isEternallyWinning_modifiedGraph_of_isTypeACover hA⟩

/-- Negative resolution of the all-minimum-covers-winning question: there exists a finite connected
graph of minimum degree at least two satisfying $\mathrm{ecvc}(G) = \mathrm{cvc}(G)$ that possesses
a minimum connected vertex cover which is not eternally winning. -/
theorem exists_graph_ecvc_eq_cvc_and_exists_isMinConnectedVertexCover_not_isEternallyWinning :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ (∀ v : V, 2 ≤ (G.neighborSet v).ncard) ∧ ecvc G = cvc G ∧
      ∃ S : Set V, IsMinConnectedVertexCover G S ∧ ¬IsEternallyWinning G S :=
  ⟨CounterexampleVertex, inferInstance, modifiedGraph, connected_modifiedGraph,
    two_le_degree_modifiedGraph, ecvc_eq_cvc_modifiedGraph,
    exists_isMinConnectedVertexCover_modifiedGraph_not_isEternallyWinning⟩

end Papers.arxiv_2609_39103
