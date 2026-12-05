module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, Christopher
   Hojny, Marco Lübbecke, "Branch-and-price strikes back for the k-vertex cut problem",
   arXiv:2602.04984, https://arxiv.org/abs/2602.04984v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Core Definitions and Structural Characterizations for the $k$-Vertex Cut Problem

Formalizes the foundational graph-cut definitions, cluster partition characterization, and
stability-number feasibility criterion from Ciccarelli, Furini, Hojny, and Lübbecke
(`arXiv:2602.04984v2`, Sections 1 and 3.1):

- **Subset families and clique covers** (Section 1.1.2): `nonemptySubsets` ($\mathscr{S}$),
  `intersectingSubsets` ($\mathscr{S}(U)$), `vertexSubsets` ($\mathscr{S}(v)$),
  `supersetSubsets` ($\mathscr{S}^{\subseteq}(U)$), `edgeSubsets` ($\mathscr{S}(e)$),
  `edgeSupersetSubsets` ($\mathscr{S}^{\subseteq}(e)$), `allCliques` ($\mathscr{C}$),
  `IsEdgeCoveringCliques`, and `IsVertexAndEdgeCoveringCliques`.
- **Graph cuts & cluster partitions** (Section 1): `remainingGraph`, `remainingComponents`,
  `IsKVertexCut`, `cutCost`, `cutCost_eq_sub_retainedCost`, `IsOptKVertexCut`,
  `IsDisconnectedClusterFamily`, and `isKVertexCut_iff_exists_clusterFamily`.
- **Stability-number feasibility**:
  `compl_isKVertexCut_of_isIndepSet` and `exists_isKVertexCut_iff_exists_isNIndepSet`.

## Formalization Notes

None for the foundational definitions in this file. See `Formulations.lean`, `Counterexamples.lean`,
and `README.md#formalization-notes` for discrepancies in later sections of `arXiv:2602.04984v2`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2602_04984

section GraphNotation

variable {V : Type*}

/-- The family `𝒮` of all nonempty subsets of vertices `V`. -/
def nonemptySubsets (V : Type*) [Fintype V] : Finset (Finset V) :=
  Finset.univ.filter Finset.Nonempty

lemma nonemptySubsets_def (V : Type*) [Fintype V] :
    nonemptySubsets V = Finset.univ.filter Finset.Nonempty := rfl

@[simp, grind =]
lemma mem_nonemptySubsets_iff [Fintype V] {S : Finset V} :
    S ∈ nonemptySubsets V ↔ S.Nonempty := by
  simp [nonemptySubsets]

/-- The subfamily `𝒮(U)` of nonempty vertex subsets intersecting `U`. -/
def intersectingSubsets [Fintype V] [DecidableEq V] (U : Finset V) : Finset (Finset V) :=
  (nonemptySubsets V).filter (fun S ↦ (S ∩ U).Nonempty)

lemma intersectingSubsets_def [Fintype V] [DecidableEq V] (U : Finset V) :
    intersectingSubsets U = (nonemptySubsets V).filter (fun S ↦ (S ∩ U).Nonempty) := rfl

@[simp, grind =]
lemma mem_intersectingSubsets_iff [Fintype V] [DecidableEq V] {U S : Finset V} :
    S ∈ intersectingSubsets U ↔ S.Nonempty ∧ (S ∩ U).Nonempty := by
  simp [intersectingSubsets]

/-- The subfamily `𝒮(v)` of nonempty vertex subsets containing `v`. -/
def vertexSubsets [Fintype V] [DecidableEq V] (v : V) : Finset (Finset V) :=
  (nonemptySubsets V).filter (fun S ↦ v ∈ S)

lemma vertexSubsets_def [Fintype V] [DecidableEq V] (v : V) :
    vertexSubsets v = (nonemptySubsets V).filter (fun S ↦ v ∈ S) := rfl

@[simp, grind =]
lemma mem_vertexSubsets_iff [Fintype V] [DecidableEq V] {v : V} {S : Finset V} :
    S ∈ vertexSubsets v ↔ v ∈ S := by
  simp only [vertexSubsets, Finset.mem_filter, mem_nonemptySubsets_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨v, h⟩, h⟩⟩

lemma vertexSubsets_eq_intersectingSubsets [Fintype V] [DecidableEq V] (v : V) :
    vertexSubsets v = intersectingSubsets {v} := by
  ext S
  simp only [mem_vertexSubsets_iff, mem_intersectingSubsets_iff]
  constructor
  · intro hv
    exact ⟨⟨v, hv⟩, v, Finset.mem_inter.mpr ⟨hv, Finset.mem_singleton_self v⟩⟩
  · rintro ⟨_, w, hw⟩
    obtain ⟨hwS, hws⟩ := Finset.mem_inter.mp hw
    simpa [Finset.mem_singleton.mp hws] using hwS

/-- The subfamily `𝒮^⊆(U)` of nonempty subsets containing `U`. -/
def supersetSubsets [Fintype V] [DecidableEq V] (U : Finset V) : Finset (Finset V) :=
  (nonemptySubsets V).filter (fun S ↦ U ⊆ S)

lemma supersetSubsets_def [Fintype V] [DecidableEq V] (U : Finset V) :
    supersetSubsets U = (nonemptySubsets V).filter (fun S ↦ U ⊆ S) := rfl

@[simp, grind =]
lemma mem_supersetSubsets_iff [Fintype V] [DecidableEq V] {U S : Finset V} :
    S ∈ supersetSubsets U ↔ S.Nonempty ∧ U ⊆ S := by
  simp [supersetSubsets]

/-- The subfamily `𝒮(e)` of nonempty subsets containing at least one endpoint of `e : Sym2 V`. -/
def edgeSubsets [Fintype V] [DecidableEq V] (e : Sym2 V) : Finset (Finset V) :=
  (nonemptySubsets V).filter (fun S ↦ (S ∩ e.toFinset).Nonempty)

lemma edgeSubsets_def [Fintype V] [DecidableEq V] (e : Sym2 V) :
    edgeSubsets e = (nonemptySubsets V).filter (fun S ↦ (S ∩ e.toFinset).Nonempty) := rfl

@[simp, grind =]
lemma mem_edgeSubsets_iff [Fintype V] [DecidableEq V] {e : Sym2 V} {S : Finset V} :
    S ∈ edgeSubsets e ↔ S.Nonempty ∧ ∃ u ∈ e, u ∈ S := by
  simp only [edgeSubsets, Finset.mem_filter, mem_nonemptySubsets_iff, Finset.Nonempty,
    Finset.mem_inter, Sym2.mem_toFinset]
  exact ⟨fun ⟨hS, u, huS, hue⟩ ↦ ⟨hS, u, hue, huS⟩, fun ⟨hS, u, hue, huS⟩ ↦ ⟨hS, u, huS, hue⟩⟩

/-- The subfamily `𝒮^⊆(e)` of nonempty subsets containing both endpoints of `e : Sym2 V`. -/
def edgeSupersetSubsets [Fintype V] [DecidableEq V] (e : Sym2 V) : Finset (Finset V) :=
  (nonemptySubsets V).filter (fun S ↦ e.toFinset ⊆ S)

lemma edgeSupersetSubsets_def [Fintype V] [DecidableEq V] (e : Sym2 V) :
    edgeSupersetSubsets e = (nonemptySubsets V).filter (fun S ↦ e.toFinset ⊆ S) := rfl

@[simp, grind =]
lemma mem_edgeSupersetSubsets_iff [Fintype V] [DecidableEq V] {e : Sym2 V} {S : Finset V} :
    S ∈ edgeSupersetSubsets e ↔ S.Nonempty ∧ ∀ u ∈ e, u ∈ S := by
  simp [edgeSupersetSubsets, Finset.subset_iff]

lemma edgeSubsets_symm_eq [Fintype V] [DecidableEq V] (u v : V) :
    edgeSubsets s(u, v) = intersectingSubsets {u, v} := by
  ext S
  simp only [mem_edgeSubsets_iff, Sym2.mem_iff, mem_intersectingSubsets_iff,
    Finset.Nonempty, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hS, w, hwu | hwv, hwS⟩
    · exact ⟨hS, u, hwu ▸ hwS, .inl rfl⟩
    · exact ⟨hS, v, hwv ▸ hwS, .inr rfl⟩
  · rintro ⟨hS, w, hwS, hwu | hwv⟩
    · exact ⟨hS, u, .inl rfl, hwu ▸ hwS⟩
    · exact ⟨hS, v, .inr rfl, hwv ▸ hwS⟩

lemma edgeSupersetSubsets_symm_eq [Fintype V] [DecidableEq V] (u v : V) :
    edgeSupersetSubsets s(u, v) = vertexSubsets u ∩ vertexSubsets v := by
  ext S
  simp only [mem_edgeSupersetSubsets_iff, Sym2.mem_iff, forall_eq_or_imp, forall_eq,
    Finset.mem_inter, mem_vertexSubsets_iff]
  exact ⟨fun ⟨_, hu, hv⟩ ↦ ⟨hu, hv⟩, fun ⟨hu, hv⟩ ↦ ⟨⟨u, hu⟩, hu, hv⟩⟩

lemma vertexSubsets_union_inter_identity [Fintype V] [DecidableEq V] (u v : V)
    (f : Finset V → ℝ) :
    ∑ S ∈ vertexSubsets u, f S + ∑ S ∈ vertexSubsets v, f S =
      ∑ S ∈ edgeSubsets s(u, v), f S + ∑ S ∈ edgeSupersetSubsets s(u, v), f S := by
  have hunion : vertexSubsets u ∪ vertexSubsets v = edgeSubsets s(u, v) := by
    ext S
    simp only [Finset.mem_union, mem_vertexSubsets_iff, mem_edgeSubsets_iff, Sym2.mem_iff]
    exact ⟨fun h ↦ h.elim (fun hu ↦ ⟨⟨u, hu⟩, u, .inl rfl, hu⟩)
        (fun hv ↦ ⟨⟨v, hv⟩, v, .inr rfl, hv⟩),
      fun ⟨_, w, hw, hwS⟩ ↦ hw.elim (fun hwu ↦ .inl (hwu ▸ hwS)) (fun hwv ↦ .inr (hwv ▸ hwS))⟩
  rw [← hunion, edgeSupersetSubsets_symm_eq, Finset.sum_union_inter]

/-- The family `𝒞` of all cliques of `G`. -/
noncomputable def allCliques [Fintype V] (G : SimpleGraph V) : Finset (Finset V) :=
  @Finset.filter (Finset V) (fun C ↦ G.IsClique (C : Set V)) (Classical.decPred _) Finset.univ

lemma allCliques_def [Fintype V] (G : SimpleGraph V) :
    allCliques G = @Finset.filter (Finset V) (fun C ↦ G.IsClique (C : Set V))
      (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_allCliques_iff [Fintype V] {G : SimpleGraph V} {C : Finset V} :
    C ∈ allCliques G ↔ G.IsClique (C : Set V) := by
  classical simp [allCliques_def]

/-- `C'` is an edge-covering family of cliques of `G` if every member of `C'` is a clique of `G`
and every edge of `G` has both endpoints inside at least one clique in `C'`. -/
def IsEdgeCoveringCliques (G : SimpleGraph V) (C' : Finset (Finset V)) : Prop :=
  (∀ C ∈ C', G.IsClique (C : Set V)) ∧ ∀ ⦃u v : V⦄, G.Adj u v → ∃ C ∈ C', u ∈ C ∧ v ∈ C

lemma isEdgeCoveringCliques_allCliques [Fintype V] (G : SimpleGraph V) :
    IsEdgeCoveringCliques G (allCliques G) := by
  classical
  refine ⟨fun C hC ↦ mem_allCliques_iff.mp hC, fun u v huv ↦ ⟨{u, v}, ?_, by simp⟩⟩
  rw [mem_allCliques_iff]
  intro a ha b hb hab
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · exact huv
  · exact huv.symm
  · exact (hab rfl).elim

/-- `C'` covers both all vertices and all edges of `G` by cliques. -/
def IsVertexAndEdgeCoveringCliques (G : SimpleGraph V) (C' : Finset (Finset V)) : Prop :=
  IsEdgeCoveringCliques G C' ∧ ∀ v : V, ∃ C ∈ C', v ∈ C

end GraphNotation

section KVCPDefs

variable {V : Type*}

/-- The residual induced subgraph `G[V \ V₀]` obtained by deleting `V₀`. -/
abbrev remainingGraph (G : SimpleGraph V) (V₀ : Finset V) : SimpleGraph ↑((V₀ : Set V)ᶜ) :=
  G.induce ((V₀ : Set V)ᶜ)

/-- Number of connected components of `G[V \ V₀]`. -/
noncomputable def remainingComponents (G : SimpleGraph V) (V₀ : Finset V) : ℕ :=
  Nat.card (remainingGraph G V₀).ConnectedComponent

lemma remainingComponents_def (G : SimpleGraph V) (V₀ : Finset V) :
    remainingComponents G V₀ = Nat.card (remainingGraph G V₀).ConnectedComponent := rfl

/-- `V₀` is a `k`-vertex cut of `G` if `G[V \ V₀]` contains at least `k` connected components. -/
def IsKVertexCut (G : SimpleGraph V) (k : ℕ) (V₀ : Finset V) : Prop :=
  k ≤ remainingComponents G V₀

lemma isKVertexCut_def (G : SimpleGraph V) (k : ℕ) (V₀ : Finset V) :
    IsKVertexCut G k V₀ = (k ≤ remainingComponents G V₀) := rfl

@[simp, grind =]
lemma isKVertexCut_iff {G : SimpleGraph V} {k : ℕ} {V₀ : Finset V} :
    IsKVertexCut G k V₀ ↔ k ≤ remainingComponents G V₀ := Iff.rfl

/-- Total vertex weight `∑ v ∈ V₀, c v` of a vertex subset `V₀`. -/
def cutCost (c : V → ℝ) (V₀ : Finset V) : ℝ := ∑ v ∈ V₀, c v

lemma cutCost_def (c : V → ℝ) (V₀ : Finset V) :
    cutCost c V₀ = ∑ v ∈ V₀, c v := rfl

/-- Complementary vertex-cost identity: cut cost plus retained weight equals total vertex weight.
-/
theorem cutCost_eq_sub_retainedCost [Fintype V] [DecidableEq V] (c : V → ℝ) (V₀ : Finset V) :
    cutCost c V₀ = (∑ v : V, c v) - ∑ v ∈ V₀ᶜ, c v := by
  rw [cutCost_def, ← Finset.sum_add_sum_compl V₀ c, add_sub_cancel_right]

/-- `V₀` is an optimal `k`-vertex cut for `(G, c)` if it is a `k`-vertex cut minimizing `cutCost`.
-/
def IsOptKVertexCut (G : SimpleGraph V) (c : V → ℝ) (k : ℕ) (V₀ : Finset V) : Prop :=
  IsKVertexCut G k V₀ ∧ ∀ V₀', IsKVertexCut G k V₀' → cutCost c V₀ ≤ cutCost c V₀'

/-- A family `P` of `k` nonempty, pairwise disjoint, pairwise non-adjacent subsets partitioning
`V \ V₀` (the clusters `𝒱₁, ..., 𝒱ₖ` of Section 1). -/
def IsDisconnectedClusterFamily [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    (V₀ : Finset V) (P : Finset (Finset V)) : Prop :=
  P.card = k ∧
  (∀ S ∈ P, S.Nonempty) ∧
  (P : Set (Finset V)).PairwiseDisjoint id ∧
  P.biUnion id = V₀ᶜ ∧
  ∀ S₁ ∈ P, ∀ S₂ ∈ P, S₁ ≠ S₂ → ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v

private lemma exists_merge_partition_eq_card {α : Type*} [DecidableEq α]
    (Q : Finset (Finset α)) (hQ_ne : ∀ S ∈ Q, S.Nonempty)
    (hQ_disj : (Q : Set (Finset α)).PairwiseDisjoint id)
    {k : ℕ} (hk1 : 1 ≤ k) (hkQ : k ≤ Q.card)
    (G : SimpleGraph α)
    (hQ_dis : ∀ S₁ ∈ Q, ∀ S₂ ∈ Q, S₁ ≠ S₂ → ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v) :
    ∃ P : Finset (Finset α),
      P.card = k ∧
      (∀ S ∈ P, S.Nonempty) ∧
      (P : Set (Finset α)).PairwiseDisjoint id ∧
      P.biUnion id = Q.biUnion id ∧
      ∀ S₁ ∈ P, ∀ S₂ ∈ P, S₁ ≠ S₂ → ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v := by
  classical
  have step : ∀ (n : ℕ) (Q : Finset (Finset α)),
      (∀ S ∈ Q, S.Nonempty) →
      (Q : Set (Finset α)).PairwiseDisjoint id →
      k ≤ Q.card →
      (∀ S₁ ∈ Q, ∀ S₂ ∈ Q, S₁ ≠ S₂ → ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v) →
      Q.card = k + n →
      ∃ P : Finset (Finset α),
        P.card = k ∧
        (∀ S ∈ P, S.Nonempty) ∧
        (P : Set (Finset α)).PairwiseDisjoint id ∧
        P.biUnion id = Q.biUnion id ∧
        ∀ S₁ ∈ P, ∀ S₂ ∈ P, S₁ ≠ S₂ → ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v := by
    intro n
    induction n with
    | zero =>
      intro Q hne hdisj _ hdis hcard
      exact ⟨Q, by omega, hne, hdisj, rfl, hdis⟩
    | succ n ih =>
      intro Q hne hdisj hkQ' hdis hcard
      obtain ⟨A, hAQ, B, hBQ, hAB⟩ := Finset.one_lt_card.mp (by omega : 1 < Q.card)
      let Q' : Finset (Finset α) := insert (A ∪ B) ((Q.erase A).erase B)
      have hAB_notMem : A ∪ B ∉ (Q.erase A).erase B := by
        intro hmem
        have hmemQ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
        have hneA : A ∪ B ≠ A := fun heq ↦ by
          obtain ⟨b, hb⟩ := hne B hBQ
          have hbA : b ∈ A := heq ▸ Finset.mem_union_right A hb
          exact Finset.disjoint_left.mp (hdisj hAQ hBQ hAB) hbA hb
        have hdisjA := hdisj hmemQ hAQ hneA
        obtain ⟨a, ha⟩ := hne A hAQ
        exact Finset.disjoint_left.mp hdisjA (Finset.mem_union_left B ha) ha
      have hQ'card : Q'.card = k + n := by
        have hB_erase : B ∈ Q.erase A := Finset.mem_erase.mpr ⟨hAB.symm, hBQ⟩
        rw [Finset.card_insert_of_notMem hAB_notMem, Finset.card_erase_of_mem hB_erase,
          Finset.card_erase_of_mem hAQ]
        omega
      have hQ'_ne : ∀ S ∈ Q', S.Nonempty := by
        intro S hS
        rcases Finset.mem_insert.mp hS with rfl | hS'
        · exact (hne A hAQ).mono Finset.subset_union_left
        · exact hne S (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hS'))
      have hQ'_disj : (Q' : Set (Finset α)).PairwiseDisjoint id := by
        intro S₁ hS₁ S₂ hS₂ hne'
        simp only [Finset.mem_coe, Q', Finset.mem_insert] at hS₁ hS₂
        rcases hS₁ with rfl | hS₁ <;> rcases hS₂ with rfl | hS₂
        · exact (hne' rfl).elim
        · have hS₂Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hS₂)
          have hS₂A : S₂ ≠ A := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hS₂)).1
          have hS₂B : S₂ ≠ B := (Finset.mem_erase.mp hS₂).1
          exact Finset.disjoint_union_left.mpr
            ⟨hdisj hAQ hS₂Q hS₂A.symm, hdisj hBQ hS₂Q hS₂B.symm⟩
        · have hS₁Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hS₁)
          have hS₁A : S₁ ≠ A := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hS₁)).1
          have hS₁B : S₁ ≠ B := (Finset.mem_erase.mp hS₁).1
          exact (Finset.disjoint_union_left.mpr
            ⟨hdisj hAQ hS₁Q hS₁A.symm, hdisj hBQ hS₁Q hS₁B.symm⟩).symm
        · exact hdisj (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hS₁))
            (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hS₂)) hne'
      have hQ'_union : Q'.biUnion id = Q.biUnion id := by
        ext x
        simp only [Q', Finset.mem_biUnion, id_eq, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨S, rfl | ⟨_, _, hSQ⟩, hx⟩
          · rcases Finset.mem_union.mp hx with hxA | hxB
            · exact ⟨A, hAQ, hxA⟩
            · exact ⟨B, hBQ, hxB⟩
          · exact ⟨S, hSQ, hx⟩
        · rintro ⟨S, hSQ, hx⟩
          by_cases hSA : S = A
          · rw [hSA] at hx; exact ⟨A ∪ B, .inl rfl, Finset.mem_union_left B hx⟩
          · by_cases hSB : S = B
            · rw [hSB] at hx; exact ⟨A ∪ B, .inl rfl, Finset.mem_union_right A hx⟩
            · exact ⟨S, .inr ⟨hSB, hSA, hSQ⟩, hx⟩
      have hQ'_dis : ∀ S₁ ∈ Q', ∀ S₂ ∈ Q', S₁ ≠ S₂ → ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v := by
        intro S₁ hS₁ S₂ hS₂ hne' u hu v hv
        rcases Finset.mem_insert.mp hS₁ with rfl | hS₁ <;>
          rcases Finset.mem_insert.mp hS₂ with rfl | hS₂
        · exact (hne' rfl).elim
        · have hS₂Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hS₂)
          have hS₂A : S₂ ≠ A := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hS₂)).1
          have hS₂B : S₂ ≠ B := (Finset.mem_erase.mp hS₂).1
          rcases Finset.mem_union.mp hu with huA | huB
          · exact hdis A hAQ S₂ hS₂Q hS₂A.symm u huA v hv
          · exact hdis B hBQ S₂ hS₂Q hS₂B.symm u huB v hv
        · have hS₁Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hS₁)
          have hS₁A : S₁ ≠ A := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hS₁)).1
          have hS₁B : S₁ ≠ B := (Finset.mem_erase.mp hS₁).1
          rcases Finset.mem_union.mp hv with hvA | hvB
          · exact hdis S₁ hS₁Q A hAQ hS₁A u hu v hvA
          · exact hdis S₁ hS₁Q B hBQ hS₁B u hu v hvB
        · exact hdis _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hS₁))
            _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hS₂)) hne' u hu v hv
      obtain ⟨P, hP⟩ := ih Q' hQ'_ne hQ'_disj (by omega) hQ'_dis hQ'card
      exact ⟨P, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1.trans hQ'_union, hP.2.2.2.2⟩
  exact step (Q.card - k) Q hQ_ne hQ_disj hkQ hQ_dis (by omega)

/-- Structural cluster characterization (Section 1): for `1 ≤ k`, `V₀` is a `k`-vertex cut iff
`V \ V₀` admits a partition into `k` nonempty pairwise disconnected clusters. -/
theorem isKVertexCut_iff_exists_clusterFamily [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} (hk : 1 ≤ k) {V₀ : Finset V} :
    IsKVertexCut G k V₀ ↔ ∃ P, IsDisconnectedClusterFamily G k V₀ P := by
  classical
  let H := remainingGraph G V₀
  have hH_fin : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk fun C ↦ C.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  constructor
  · intro hcut
    rw [isKVertexCut_iff, remainingComponents_def, Nat.card_eq_fintype_card] at hcut
    let compSet : H.ConnectedComponent → Finset V :=
      fun C ↦ Finset.univ.filter fun v ↦
        ∃ hv : v ∈ (V₀ : Set V)ᶜ, H.connectedComponentMk ⟨v, hv⟩ = C
    have hcomp_inj : Function.Injective compSet := by
      intro C₁ C₂ hEq
      obtain ⟨x, hx⟩ := C₁.exists_rep
      have hx_mem : x.1 ∈ compSet C₁ := by
        simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨x.2, hx⟩
      rw [hEq] at hx_mem
      simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx_mem
      obtain ⟨_, hx2⟩ := hx_mem
      exact hx.symm.trans hx2
    let Q : Finset (Finset V) := Finset.univ.image compSet
    have hQcard : Q.card = Fintype.card H.ConnectedComponent :=
      Finset.card_image_of_injective _ hcomp_inj
    have hQ_ne : ∀ S ∈ Q, S.Nonempty := by
      intro S hS
      obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨x, hx⟩ := C.exists_rep
      exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, hx⟩⟩
    have hQ_disj : (Q : Set (Finset V)).PairwiseDisjoint id := by
      intro S₁ hS₁ S₂ hS₂ hne
      obtain ⟨C₁, _, rfl⟩ := Finset.mem_image.mp hS₁
      obtain ⟨C₂, _, rfl⟩ := Finset.mem_image.mp hS₂
      dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      obtain ⟨_, h1⟩ := hv₁
      obtain ⟨_, h2⟩ := hv₂
      exact hne (congrArg compSet (h1.symm.trans h2))
    have hQ_union : Q.biUnion id = V₀ᶜ := by
      ext v
      simp only [Q, Finset.mem_biUnion, id_eq, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_compl]
      constructor
      · rintro ⟨S, ⟨C, rfl⟩, hv⟩
        simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact hv.1
      · intro hv
        refine ⟨compSet (H.connectedComponentMk ⟨v, hv⟩), ⟨_, rfl⟩, ?_⟩
        simp [compSet, hv]
    have hQ_dis : ∀ S₁ ∈ Q, ∀ S₂ ∈ Q, S₁ ≠ S₂ → ∀ u ∈ S₁, ∀ v ∈ S₂, ¬ G.Adj u v := by
      intro S₁ hS₁ S₂ hS₂ hne u hu v hv hadj
      obtain ⟨C₁, _, rfl⟩ := Finset.mem_image.mp hS₁
      obtain ⟨C₂, _, rfl⟩ := Finset.mem_image.mp hS₂
      simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      obtain ⟨hu', hC1⟩ := hu
      obtain ⟨hv', hC2⟩ := hv
      have hadjH : H.Adj ⟨u, hu'⟩ ⟨v, hv'⟩ := hadj
      have hCeq : H.connectedComponentMk ⟨u, hu'⟩ = H.connectedComponentMk ⟨v, hv'⟩ :=
        SimpleGraph.ConnectedComponent.eq.mpr hadjH.reachable
      exact hne (congrArg compSet (hC1.symm.trans (hCeq.trans hC2)))
    obtain ⟨P, hP⟩ := exists_merge_partition_eq_card Q hQ_ne hQ_disj hk (hQcard ▸ hcut) G hQ_dis
    exact ⟨P, hP.1, hP.2.1, hP.2.2.1, hQ_union ▸ hP.2.2.2.1, hP.2.2.2.2⟩
  · rintro ⟨P, hcard, hne, hdisj, hunion, hadj⟩
    rw [isKVertexCut_iff, remainingComponents_def, Nat.card_eq_fintype_card]
    have hex : ∀ S : P, ∃ x : ↑((V₀ : Set V)ᶜ), x.1 ∈ S.1 := fun S ↦ by
      obtain ⟨v, hv⟩ := hne S.1 S.2
      have hvc : v ∈ V₀ᶜ := hunion ▸ Finset.mem_biUnion.mpr ⟨S.1, S.2, hv⟩
      exact ⟨⟨v, Finset.mem_compl.mp hvc⟩, hv⟩
    let φ : P → H.ConnectedComponent :=
      fun S ↦ H.connectedComponentMk (hex S).choose
    have hinj : Function.Injective φ := by
      intro S₁ S₂ hφ
      have hreach : H.Reachable (hex S₁).choose (hex S₂).choose :=
        SimpleGraph.ConnectedComponent.exact hφ
      let x := (hex S₁).choose
      let y := (hex S₂).choose
      have hxS : x.1 ∈ S₁.1 := (hex S₁).choose_spec
      have hyS : y.1 ∈ S₂.1 := (hex S₂).choose_spec
      have hstep : ∀ {a b : ↑((V₀ : Set V)ᶜ)}, H.Walk a b →
          ∀ S ∈ P, a.1 ∈ S → b.1 ∈ S := by
        intro a b w
        induction w with
        | nil => intro S _ ha; exact ha
        | @cons a b c hab w ih =>
          intro S hS ha
          have hb_union : b.1 ∈ P.biUnion id := by
            rw [hunion]
            exact Finset.mem_compl.mpr b.2
          obtain ⟨S', hS', hbS'⟩ := Finset.mem_biUnion.mp hb_union
          have hSS' : S = S' := by
            by_contra hneS
            exact hadj S hS S' hS' hneS a.1 ha b.1 hbS' hab
          exact ih S hS (hSS' ▸ hbS')
      obtain ⟨w⟩ := hreach
      have hyS1 : y.1 ∈ S₁.1 := hstep w S₁.1 S₁.2 hxS
      by_contra hne_sub
      have hne_fin : S₁.1 ≠ S₂.1 := fun h ↦ hne_sub (Subtype.ext h)
      exact Finset.disjoint_left.mp (hdisj S₁.2 S₂.2 hne_fin) hyS1 hyS
    have hle : Fintype.card P ≤ Fintype.card H.ConnectedComponent :=
      Fintype.card_le_of_injective φ hinj
    simpa [hcard] using hle

/-- Lemma 3: `G` admits a `k`-vertex cut if and only if `G` admits an
independent set of size `k`, and for any independent set `S` of size `k`, `V \ S` is a
`k`-vertex cut. -/
theorem compl_isKVertexCut_of_isIndepSet [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) : IsKVertexCut G S.card Sᶜ := by
  classical
  let H := remainingGraph G Sᶜ
  have hH_fin : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk fun C ↦ C.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  rw [isKVertexCut_iff, remainingComponents_def, Nat.card_eq_fintype_card]
  have hnoAdj : ∀ a b : ↑((↑Sᶜ : Set V)ᶜ), ¬ H.Adj a b := fun a b hab ↦ by
    have ha : a.1 ∈ S := by simpa using a.2
    have hb : b.1 ∈ S := by simpa using b.2
    have hadj : G.Adj a.1 b.1 := hab
    exact hS ha hb hadj.ne hadj
  have hreach_eq : ∀ a b : ↑((↑Sᶜ : Set V)ᶜ), H.Reachable a b → a = b := by
    intro a b ⟨w⟩
    cases w with
    | nil => rfl
    | cons hab _ => exact (hnoAdj _ _ hab).elim
  let φ : S → H.ConnectedComponent :=
    fun x ↦ H.connectedComponentMk ⟨x.1, by simp⟩
  have hinj : Function.Injective φ := fun x y hxy ↦ by
    have heq := hreach_eq _ _ (SimpleGraph.ConnectedComponent.exact hxy)
    exact Subtype.ext (congrArg (fun z : ↑((↑Sᶜ : Set V)ᶜ) ↦ z.1) heq)
  simpa using Fintype.card_le_of_injective φ hinj

theorem exists_isKVertexCut_iff_exists_isNIndepSet [Finite V] {G : SimpleGraph V} {k : ℕ} :
    (∃ V₀ : Finset V, IsKVertexCut G k V₀) ↔ ∃ S : Finset V, G.IsNIndepSet k S := by
  classical
  let _ := Fintype.ofFinite V
  constructor
  · rintro ⟨V₀, hcut⟩
    let H := remainingGraph G V₀
    have hH_fin : Finite H.ConnectedComponent :=
      Finite.of_surjective H.connectedComponentMk fun C ↦ C.exists_rep
    let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
    rw [isKVertexCut_iff, remainingComponents_def, Nat.card_eq_fintype_card] at hcut
    have hex : ∀ C : H.ConnectedComponent, ∃ x : ↑((V₀ : Set V)ᶜ),
        H.connectedComponentMk x = C := fun C ↦ C.exists_rep
    let pick : H.ConnectedComponent → V := fun C ↦ (hex C).choose.1
    have hinj : Function.Injective pick := by
      intro C₁ C₂ hEq
      have hx₁ : (hex C₁).choose = (hex C₂).choose := Subtype.ext hEq
      have h1 := (hex C₁).choose_spec
      have h2 := (hex C₂).choose_spec
      rw [← h1, ← h2, hx₁]
    let Sfull : Finset V := Finset.univ.image pick
    have hcard : k ≤ Sfull.card := by
      simpa [Sfull, Finset.card_image_of_injective _ hinj] using hcut
    obtain ⟨S, hSSfull, hScard⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨S, ⟨fun u hu v hv huv hadj ↦ ?_, hScard⟩⟩
    obtain ⟨C₁, _, hu_eq⟩ := Finset.mem_image.mp (hSSfull hu)
    obtain ⟨C₂, _, hv_eq⟩ := Finset.mem_image.mp (hSSfull hv)
    have hadjH : H.Adj (hex C₁).choose (hex C₂).choose := by
      change G.Adj (pick C₁) (pick C₂)
      rwa [hu_eq, hv_eq]
    have hCeq : C₁ = C₂ := by
      rw [← (hex C₁).choose_spec, ← (hex C₂).choose_spec]
      exact SimpleGraph.ConnectedComponent.eq.mpr hadjH.reachable
    exact huv (hu_eq.symm.trans (congrArg pick hCeq |>.trans hv_eq))
  · rintro ⟨S, hS, hcard⟩
    exact ⟨Sᶜ, hcard ▸ compl_isKVertexCut_of_isIndepSet hS⟩

end KVCPDefs

end Papers.arxiv_2602_04984
