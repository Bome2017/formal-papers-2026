module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Iľkovič, "Maximum Forest Number of
   General Bipartite Graphs: Structural and Complexity Results", arXiv:2606.26761 (v1),
   https://arxiv.org/abs/2606.26761v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import Mathlib.Analysis.Real.Sqrt

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Induced Forests, Ore-Type Bipartite Families, and Extremal Forest Number Parameters

Core graph-theoretic definitions, complement dualities, complete-bipartite evaluations, Ore-type
same-side degree-sum invariants, and the closed-form discrete hyperbolic optimization quantities
for maximum induced forests in general bipartite graphs (`arXiv:2606.26761v1`), formalized under
standard Lean axioms.

## Main declarations

- **Induced forests & forest number**: `IsInducedForest`, `isInducedForest_def`,
  `isInducedForest_iff`, `isInducedForest_empty`, `isInducedForest_singleton`,
  `isInducedForest_univ`, `isInducedForest_bot`, `IsIndepSet.isInducedForest`,
  `IsInducedForest.subset`, `IsInducedForest.anti`, `isFeedbackVertexSet_compl_iff`,
  `isInducedForest_compl_iff`, `Iso.isInducedForest_image_iff`, `Iso.isInducedForest_preimage_iff`,
  `IsInducedForest.not_four_cycle`, `forestNum`, `forestNum_def`,
  `IsInducedForest.card_le_forestNum`, `IsInducedForest.ncard_le_forestNum`,
  `exists_isInducedForest_card_eq_forestNum`, `forestNum_le_iff`, `le_forestNum_iff`,
  `Iso.forestNum_eq`, `forestNum_anti`, `forestNum_le_natCard`, `forestNum_le_card`,
  `forestNum_eq_card_iff_isAcyclic`, `indepNum_le_forestNum`.
- **Feedback-vertex-set duality**: `forestNum_add_feedbackVertexNum`,
  `forestNum_add_toNat_feedbackVertexNum`.
- **Bipartite lower bounds & complete bipartite graphs**:
  `IsBipartiteWith.ncard_left_le_forestNum`, `IsBipartiteWith.ncard_right_le_forestNum`,
  `IsBipartiteWith.isInducedForest_union_singleton_left`,
  `IsBipartiteWith.isInducedForest_union_singleton_right`,
  `IsBipartiteWith.ncard_right_add_one_le_forestNum`,
  `IsBipartiteWith.ncard_left_add_one_le_forestNum`,
  `IsInducedForest.ncard_preimage_inl_le_one_or_inr_le_one`, `forestNum_completeBipartiteGraph`,
  `forestNum_completeBipartiteGraph_of_le`.
- **Ore-type degree-sum parameter & bipartite family**:
  `bipartiteSameSidePairs`, `bipartiteSameSidePairs_def`, `mem_bipartiteSameSidePairs_iff`,
  `bipartiteSameSidePairs_comm`, `bipartiteSameSidePairs_nonempty`, `bipartiteOreSigma2`,
  `bipartiteOreSigma2_def`, `bipartiteOreSigma2_eq_sInf_degree`, `bipartiteOreSigma2_comm`,
  `le_bipartiteOreSigma2_iff`, `le_bipartiteOreSigma2_iff'`, `le_bipartiteOreSigma2_iff_degree`,
  `bipartiteOreSigma2_le_of_mem_left`, `bipartiteOreSigma2_le_of_mem_right`,
  `exists_eq_bipartiteOreSigma2`, `bipartiteOreSigma2_mono`, `Iso.bipartiteOreSigma2_image`,
  `Iso.bipartiteOreSigma2_preimage`, `bipartiteOreFamily`, `bipartiteOreFamily_def`,
  `mem_bipartiteOreFamily_iff`, `completeBipartiteGraph_mem_bipartiteOreFamily`,
  `bipartiteOreFamily_nonempty`, `exists_mem_bipartiteOreFamily_iso`,
  `exists_mem_bipartiteOreFamily_forestNum_eq`.
- **Closed-form extremal forest number parameters**: `oreCritConst`, `oreCritConst_def`,
  `oreCritConst_eq_sub`, `oreCritPoint`, `oreCritPoint_def`, `one_le_oreCritPoint`,
  `oreTopIntersect`, `oreTopIntersect_def`, `oreCandidateSet`, `oreCandidateSet_def`,
  `mem_oreCandidateSet_iff`, `mem_Icc_of_mem_oreCandidateSet`, `two_mem_oreCandidateSet`,
  `self_mem_oreCandidateSet`, `oreCandidateSet_nonempty`, `alpha_add_two_mem_oreCandidateSet`,
  `oreTopIntersect_mem_oreCandidateSet`, `mem_oreCandidateSet_of_coe_eq_floor`,
  `mem_oreCandidateSet_of_coe_eq_ceil`, `card_oreCandidateSet_le_six`, `oreBoundR1`,
  `oreBoundR1_def`, `oreBoundR2`, `oreBoundR2_def`, `oreBoundR2_of_le`, `oreBoundR2_of_lt`,
  `oreRightBound`, `oreRightBound_def`, `coe_oreRightBound`, `le_oreRightBound_iff`,
  `oreRightBound_le_right`, `oreRightBound_le_oreBoundR1`, `coe_oreRightBound_le_oreBoundR2`,
  `oreRightBound_eq_ite`, `maxForestNumOre`, `maxForestNumOre_def`,
  `maxForestNumOre_two`, `maxForestNumOre_three_self`, `maxForestNumOre_of_rule1`,
  `maxForestNumOre_of_beta_eq_zero`, `maxForestNumOre_of_beta_pos`,
  `right_add_one_le_maxForestNumOre`, `add_oreRightBound_le_maxForestNumOre`.

## Source correspondence

Corresponds to `main2.tex` (`arXiv:2606.26761v1`):
- Section 1 (lines 44, 47): `forestNum_add_feedbackVertexNum` and
  `forestNum_add_toNat_feedbackVertexNum` ($f(G) + \nabla(G) = |V(G)|$);
  `IsBipartiteWith.ncard_left_le_forestNum` and `IsBipartiteWith.ncard_right_le_forestNum`
  ($f(B) \ge n$ for balanced bipartite graphs).
- Section 2 (lines 65–72): `bipartiteSameSidePairs`, `bipartiteOreSigma2` ($\sigma_2(B)$),
  `IsInducedForest`, `forestNum` ($f(B)$), and `isFeedbackVertexSet_compl_iff` /
  `isInducedForest_compl_iff` (complement duality with feedback vertex sets).
- Section 3 (`\label{thm:main}`, lines 78–97, 105): `bipartiteOreFamily`
  ($\mathcal{B}_{m,n,d}$), `forestNum_completeBipartiteGraph` and
  `forestNum_completeBipartiteGraph_of_le` ($f(K_{m,n}) = n + 1$), `oreCritConst` ($c$),
  `oreCritPoint` ($l_0$), `oreTopIntersect` ($l_n$), `oreCandidateSet` ($\mathcal{L}$),
  `oreBoundR1` ($r_1(l)$), `oreBoundR2` ($r_2(l)$), `oreRightBound` ($R(l)$), and
  `maxForestNumOre` (the closed-form formula for $\max_{B \in \mathcal{B}_{m,n,d}} f(B)$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_26761

open SimpleGraph

/-! ### 1. Induced Forests and Complement Duality -/

section InducedForest

variable {V W : Type*} {G G' : SimpleGraph V} {H : SimpleGraph W}

/-- A vertex subset `S` of `G` is an **induced forest** if `G.induce S` is acyclic. -/
def IsInducedForest (G : SimpleGraph V) (S : Set V) : Prop :=
  (G.induce S).IsAcyclic

lemma isInducedForest_def (G : SimpleGraph V) (S : Set V) :
    IsInducedForest G S = (G.induce S).IsAcyclic := rfl

@[grind =] theorem isInducedForest_iff {S : Set V} :
    IsInducedForest G S ↔ (G.induce S).IsAcyclic := Iff.rfl

@[simp] theorem isInducedForest_empty : IsInducedForest G ∅ := by
  rw [isInducedForest_iff]; exact IsAcyclic.of_subsingleton

@[simp] theorem isInducedForest_singleton (v : V) : IsInducedForest G {v} := by
  rw [isInducedForest_iff]; exact IsAcyclic.of_subsingleton

@[simp] theorem isInducedForest_univ : IsInducedForest G Set.univ ↔ G.IsAcyclic := by
  rw [isInducedForest_iff]; exact (induceUnivIso G).isAcyclic_iff

@[simp] theorem isInducedForest_bot (S : Set V) : IsInducedForest (⊥ : SimpleGraph V) S := by
  rw [isInducedForest_iff, show (⊥ : SimpleGraph V).induce S = ⊥ by ext; simp]
  exact isAcyclic_bot

/-- Every independent set of `G` induces an edgeless subgraph and is therefore an induced forest. -/
theorem IsIndepSet.isInducedForest {S : Set V} (hS : G.IsIndepSet S) : IsInducedForest G S := by
  have hbot : G.induce S = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨fun hadj ↦ hS hu hv (Subtype.coe_ne_coe.mpr hadj.ne) hadj, False.elim⟩
  rw [isInducedForest_iff, hbot]; exact isAcyclic_bot

/-- Any subset of an induced forest is an induced forest. -/
theorem IsInducedForest.subset {S T : Set V} (hT : IsInducedForest G T) (hST : S ⊆ T) :
    IsInducedForest G S :=
  hT.embedding (G.induceHomOfLE hST)

/-- An induced forest of `G'` remains an induced forest in any spanning subgraph `G ≤ G'`. -/
theorem IsInducedForest.anti {S : Set V} (hG : G ≤ G') (hS : IsInducedForest G' S) :
    IsInducedForest G S :=
  IsAcyclic.anti (fun _ _ hadj ↦ hG hadj) hS

/-- Complement duality: `Sᶜ` is a feedback vertex set of `G` iff `S` is an induced forest of `G`. -/
@[simp] theorem isFeedbackVertexSet_compl_iff {S : Set V} :
    G.IsFeedbackVertexSet Sᶜ ↔ IsInducedForest G S := by
  rw [isFeedbackVertexSet_iff, compl_compl, isInducedForest_iff]

/-- Complement duality: `Sᶜ` is an induced forest of `G` iff `S` is a feedback vertex set of `G`. -/
@[simp] theorem isInducedForest_compl_iff {S : Set V} :
    IsInducedForest G Sᶜ ↔ G.IsFeedbackVertexSet S := by
  rw [isFeedbackVertexSet_iff, isInducedForest_iff]

@[simp] theorem Iso.isInducedForest_preimage_iff (f : G ≃g H) {S : Set W} :
    IsInducedForest G (f ⁻¹' S) ↔ IsInducedForest H S := by
  rw [← isFeedbackVertexSet_compl_iff, ← Set.preimage_compl, isFeedbackVertexSet_preimage_iso,
    isFeedbackVertexSet_compl_iff]

@[simp] theorem Iso.isInducedForest_image_iff (f : G ≃g H) {S : Set V} :
    IsInducedForest H (f '' S) ↔ IsInducedForest G S := by
  simp [RelIso.image_eq_preimage_symm]

/-- No induced forest can contain four vertices `a₁ ≠ a₂` and `b₁ ≠ b₂` with all four cross edges
present, as they form a 4-cycle `a₁ - b₁ - a₂ - b₂ - a₁`. -/
theorem IsInducedForest.not_four_cycle {S : Set V} (hS : IsInducedForest G S)
    {a₁ a₂ b₁ b₂ : V} (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S) (hb₁ : b₁ ∈ S) (hb₂ : b₂ ∈ S)
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (h11 : G.Adj a₁ b₁) (h12 : G.Adj a₁ b₂) (h21 : G.Adj a₂ b₁) (h22 : G.Adj a₂ b₂) :
    False := by
  let u₁ : S := ⟨a₁, ha₁⟩; let u₂ : S := ⟨a₂, ha₂⟩
  let v₁ : S := ⟨b₁, hb₁⟩; let v₂ : S := ⟨b₂, hb₂⟩
  have hu : u₁ ≠ u₂ := fun h ↦ ha (congrArg Subtype.val h)
  have hv : v₁ ≠ v₂ := fun h ↦ hb (congrArg Subtype.val h)
  have hu₁v₁ : u₁ ≠ v₁ := fun h ↦ h11.ne (congrArg Subtype.val h)
  have hu₁v₂ : u₁ ≠ v₂ := fun h ↦ h12.ne (congrArg Subtype.val h)
  have hu₂v₁ : u₂ ≠ v₁ := fun h ↦ h21.ne (congrArg Subtype.val h)
  have hu₂v₂ : u₂ ≠ v₂ := fun h ↦ h22.ne (congrArg Subtype.val h)
  have e11 : (G.induce S).Adj u₁ v₁ := h11
  have e21 : (G.induce S).Adj v₁ u₂ := h21.symm
  have e22 : (G.induce S).Adj u₂ v₂ := h22
  have e12 : (G.induce S).Adj v₂ u₁ := h12.symm
  refine hS (.cons e11 (.cons e21 (.cons e22 (.cons e12 .nil)))) ?_
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨?_, by rintro ⟨⟩, ?_⟩
  · simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, Sym2.eq_iff, List.nodup_nil, and_true]
    grind
  · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    grind

end InducedForest

/-! ### 2. Forest Number and Feedback Vertex Number Duality -/

section ForestNum

variable {V W : Type*} {G G' : SimpleGraph V} {H : SimpleGraph W}

/-- The **forest number** `forestNum G` ($f(G)$) of a simple graph `G` is the supremum of the
cardinalities of finite vertex subsets inducing an acyclic subgraph. -/
noncomputable def forestNum (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ S : Finset V, IsInducedForest G (S : Set V) ∧ S.card = n}

/-- Definitional expansion of `forestNum`. -/
lemma forestNum_def (G : SimpleGraph V) :
    forestNum G = sSup {n | ∃ S : Finset V, IsInducedForest G (S : Set V) ∧ S.card = n} := rfl

private lemma forestNum_set_nonempty (G : SimpleGraph V) :
    {n | ∃ S : Finset V, IsInducedForest G (S : Set V) ∧ S.card = n}.Nonempty :=
  ⟨0, ∅, by simp⟩

private lemma forestNum_bddAbove [Finite V] (G : SimpleGraph V) :
    BddAbove {n | ∃ S : Finset V, IsInducedForest G (S : Set V) ∧ S.card = n} :=
  ⟨Nat.card V, fun _ ⟨S, _, hcard⟩ ↦ hcard ▸ S.card_le_natCard⟩

/-- On a finite vertex type, every finite induced forest has cardinality at most `forestNum G`. -/
theorem IsInducedForest.card_le_forestNum [Finite V] {S : Finset V}
    (hS : IsInducedForest G (S : Set V)) : S.card ≤ forestNum G :=
  le_csSup (forestNum_bddAbove G) ⟨S, hS, rfl⟩

/-- On a finite vertex type, every induced forest `S : Set V` satisfies `S.ncard ≤ forestNum G`. -/
theorem IsInducedForest.ncard_le_forestNum [Finite V] {S : Set V}
    (hS : IsInducedForest G S) : S.ncard ≤ forestNum G := by
  have hfin : S.Finite := S.toFinite
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact IsInducedForest.card_le_forestNum
    (show IsInducedForest G (hfin.toFinset : Set V) by simpa using hS)

/-- Every finite simple graph admits an induced forest attaining `forestNum G`. -/
theorem exists_isInducedForest_card_eq_forestNum [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, IsInducedForest G (S : Set V) ∧ S.card = forestNum G :=
  Nat.sSup_mem (forestNum_set_nonempty G) (forestNum_bddAbove G)

/-- Upper-bound characterization of `forestNum` on finite graphs. -/
theorem forestNum_le_iff [Finite V] {k : ℕ} :
    forestNum G ≤ k ↔ ∀ S : Finset V, IsInducedForest G (S : Set V) → S.card ≤ k :=
  ⟨fun hk _ hS ↦ (IsInducedForest.card_le_forestNum hS).trans hk,
    fun h ↦ csSup_le (forestNum_set_nonempty G) fun _ ⟨S, hS, hcard⟩ ↦ hcard ▸ h S hS⟩

/-- Lower-bound characterization of `forestNum` on finite graphs. -/
theorem le_forestNum_iff [Finite V] {k : ℕ} :
    k ≤ forestNum G ↔ ∃ S : Finset V, IsInducedForest G (S : Set V) ∧ k ≤ S.card := by
  refine ⟨fun hk ↦ ?_, fun ⟨_, hS, hk⟩ ↦ hk.trans (IsInducedForest.card_le_forestNum hS)⟩
  obtain ⟨S, hS, hcard⟩ := exists_isInducedForest_card_eq_forestNum G
  exact ⟨S, hS, hcard ▸ hk⟩

/-- Isomorphic graphs have equal forest numbers. -/
theorem Iso.forestNum_eq (f : G ≃g H) : forestNum G = forestNum H := by
  rw [forestNum_def, forestNum_def]
  congr 1; ext n
  refine ⟨fun ⟨S, hS, hcard⟩ ↦ ⟨S.map f.toEquiv.toEmbedding, ?_, by simp [hcard]⟩,
    fun ⟨T, hT, hcard⟩ ↦ ⟨T.map f.symm.toEquiv.toEmbedding, ?_, by simp [hcard]⟩⟩
  · simpa [Finset.coe_map] using (Iso.isInducedForest_image_iff f).mpr hS
  · simpa [Finset.coe_map] using (Iso.isInducedForest_image_iff f.symm).mpr hT

/-- The forest number is antitone with respect to spanning subgraph inclusion. -/
@[gcongr]
theorem forestNum_anti [Finite V] (h : G ≤ G') : forestNum G' ≤ forestNum G :=
  forestNum_le_iff.mpr fun _ hS ↦ IsInducedForest.card_le_forestNum (IsInducedForest.anti h hS)

/-- On a finite vertex type, `forestNum G` never exceeds `Nat.card V`. -/
theorem forestNum_le_natCard [Finite V] (G : SimpleGraph V) : forestNum G ≤ Nat.card V :=
  forestNum_le_iff.mpr fun S _ ↦ S.card_le_natCard

/-- On a `Fintype` vertex type, `forestNum G` never exceeds `Fintype.card V`. -/
theorem forestNum_le_card [Fintype V] (G : SimpleGraph V) : forestNum G ≤ Fintype.card V :=
  forestNum_le_iff.mpr fun S _ ↦ S.card_le_univ

/-- A finite simple graph has `forestNum G = Fintype.card V` if and only if `G` is acyclic. -/
@[simp]
theorem forestNum_eq_card_iff_isAcyclic [Fintype V] :
    forestNum G = Fintype.card V ↔ G.IsAcyclic := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm (forestNum_le_card G) ?_⟩
  · obtain ⟨S, hS, hcard⟩ := exists_isInducedForest_card_eq_forestNum G
    have hSU : S = Finset.univ := Finset.eq_univ_of_card S (hcard.trans h)
    rw [← isInducedForest_univ]; simpa [hSU] using hS
  · have hU : IsInducedForest G ((Finset.univ : Finset V) : Set V) := by simpa using h
    simpa using IsInducedForest.card_le_forestNum hU

/-- The independence number of a finite simple graph is at most its forest number. -/
theorem indepNum_le_forestNum [Finite V] (G : SimpleGraph V) : G.indepNum ≤ forestNum G := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isNIndepSet_indepNum
  exact hcard ▸ IsInducedForest.card_le_forestNum (IsIndepSet.isInducedForest hS)

/-- Complement duality identity $f(G) + \nabla(G) = |V(G)|$ in `ℕ∞` for finite graphs. -/
theorem forestNum_add_feedbackVertexNum [Finite V] (G : SimpleGraph V) :
    (forestNum G : ℕ∞) + G.feedbackVertexNum = Nat.card V := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS_for, hS_card⟩ := exists_isInducedForest_card_eq_forestNum G
    have hSc : G.IsFeedbackVertexSet (S : Set V)ᶜ := isFeedbackVertexSet_compl_iff.mpr hS_for
    calc (forestNum G : ℕ∞) + G.feedbackVertexNum
        ≤ (S.card : ℕ∞) + ((S : Set V)ᶜ).encard :=
          add_le_add (by simp [hS_card]) hSc.feedbackVertexNum_le
      _ = (S : Set V).encard + ((S : Set V)ᶜ).encard := by rw [Set.encard_coe_eq_coe_finsetCard]
      _ = (Set.univ : Set V).encard := by
          rw [← Set.encard_union_eq disjoint_compl_right, Set.union_compl_self]
      _ = Nat.card V := by rw [Set.encard_univ, ENat.card_eq_coe_natCard]
  · obtain ⟨T, hT_card, hT_fvs⟩ := G.feedbackVertexNum_exists
    have hTc : IsInducedForest G Tᶜ := isInducedForest_compl_iff.mpr hT_fvs
    calc (Nat.card V : ℕ∞)
        = (Set.univ : Set V).encard := by rw [Set.encard_univ, ENat.card_eq_coe_natCard]
      _ = Tᶜ.encard + T.encard := by
          rw [← Set.encard_union_eq disjoint_compl_left, Set.compl_union_self]
      _ = (Tᶜ.ncard : ℕ∞) + T.encard := by rw [Tᶜ.toFinite.cast_ncard_eq]
      _ ≤ (forestNum G : ℕ∞) + G.feedbackVertexNum :=
          add_le_add (Nat.cast_le.mpr (IsInducedForest.ncard_le_forestNum hTc)) (by rw [hT_card])

/-- Complement duality identity $f(G) + \nabla(G) = |V(G)|$ in `ℕ` for `Fintype` graphs. -/
theorem forestNum_add_toNat_feedbackVertexNum [Fintype V] (G : SimpleGraph V) :
    forestNum G + G.feedbackVertexNum.toNat = Fintype.card V := by
  have hfin : G.feedbackVertexNum ≠ ⊤ := feedbackVertexNum_ne_top_of_finite
  apply Nat.cast_injective (R := ℕ∞)
  rw [Nat.cast_add, ENat.natCast_toNat hfin, forestNum_add_feedbackVertexNum,
    Nat.card_eq_fintype_card]

end ForestNum

/-! ### 3. Bipartite Lower Bounds and Complete Bipartite Graphs -/

section BipartiteForest

variable {V : Type*} {G : SimpleGraph V}

private lemma isIndepSet_left_of_isBipartiteWith {X Y : Set V} (hB : G.IsBipartiteWith X Y) :
    G.IsIndepSet X :=
  fun _ hu _ hv _ hadj ↦ Set.disjoint_left.mp hB.disjoint hv (hB.mem_of_mem_adj hu hadj)

private lemma isIndepSet_right_of_isBipartiteWith {X Y : Set V} (hB : G.IsBipartiteWith X Y) :
    G.IsIndepSet Y :=
  isIndepSet_left_of_isBipartiteWith hB.symm

/-- On a finite graph with `G.IsBipartiteWith X Y`, `X.ncard ≤ forestNum G`. -/
theorem IsBipartiteWith.ncard_left_le_forestNum [Finite V] {X Y : Set V}
    (hB : G.IsBipartiteWith X Y) : X.ncard ≤ forestNum G :=
  IsInducedForest.ncard_le_forestNum
    (IsIndepSet.isInducedForest (isIndepSet_left_of_isBipartiteWith hB))

/-- On a finite graph with `G.IsBipartiteWith X Y`, `Y.ncard ≤ forestNum G`. -/
theorem IsBipartiteWith.ncard_right_le_forestNum [Finite V] {X Y : Set V}
    (hB : G.IsBipartiteWith X Y) : Y.ncard ≤ forestNum G :=
  IsBipartiteWith.ncard_left_le_forestNum hB.symm

/-- In a bipartite graph `G.IsBipartiteWith X Y`, adjoining any single vertex `x₀ : V` to `Y`
yields an induced star forest `Y ∪ {x₀}` since `Y` is an independent set. -/
theorem IsBipartiteWith.isInducedForest_union_singleton_left {X Y : Set V}
    (hB : G.IsBipartiteWith X Y) (x₀ : V) :
    IsInducedForest G (Y ∪ {x₀}) := by
  classical
  rw [isInducedForest_iff]
  refine isAcyclic_of_forall_adj_le_eq
    (f := fun v : (Y ∪ {x₀} : Set V) ↦ if v.1 = x₀ then (0 : ℕ) else 1) ?_
  intro v u w hvu hvw hu hw
  have hinc : ∀ a b : (Y ∪ {x₀} : Set V), G.Adj a.1 b.1 → a.1 = x₀ ∨ b.1 = x₀ := by
    intro a b hab
    rcases a.2 with ha | ha
    · rcases b.2 with hb | hb
      · exact absurd hab (isIndepSet_right_of_isBipartiteWith hB ha hb hab.ne)
      · exact Or.inr hb
    · exact Or.inl ha
  by_cases hv : v.1 = x₀
  · have hux : u.1 ≠ x₀ := fun h ↦ hvu.ne (Subtype.ext (hv.trans h.symm))
    simp [hv, hux] at hu
  · exact Subtype.ext (((hinc v u hvu).resolve_left hv).trans
      ((hinc v w hvw).resolve_left hv).symm)

/-- In a bipartite graph `G.IsBipartiteWith X Y`, adjoining any single vertex `y₀ : V` to `X`
yields an induced star forest `X ∪ {y₀}` since `X` is an independent set. -/
theorem IsBipartiteWith.isInducedForest_union_singleton_right {X Y : Set V}
    (hB : G.IsBipartiteWith X Y) (y₀ : V) :
    IsInducedForest G (X ∪ {y₀}) :=
  IsBipartiteWith.isInducedForest_union_singleton_left hB.symm y₀

/-- If `G.IsBipartiteWith X Y` on a finite vertex type and `X` is nonempty, then
`Y.ncard + 1 ≤ forestNum G`. -/
theorem IsBipartiteWith.ncard_right_add_one_le_forestNum [Finite V] {X Y : Set V}
    (hB : G.IsBipartiteWith X Y) (hX : X.Nonempty) : Y.ncard + 1 ≤ forestNum G := by
  obtain ⟨x₀, hx₀⟩ := hX
  have hx₀Y : x₀ ∉ Y := Set.disjoint_left.mp hB.disjoint hx₀
  have hcard : (Y ∪ {x₀}).ncard = Y.ncard + 1 := by
    rw [Set.union_singleton, Set.ncard_insert_of_notMem hx₀Y Y.toFinite]
  exact hcard ▸
    IsInducedForest.ncard_le_forestNum (IsBipartiteWith.isInducedForest_union_singleton_left hB x₀)

/-- If `G.IsBipartiteWith X Y` on a finite vertex type and `Y` is nonempty, then
`X.ncard + 1 ≤ forestNum G`. -/
theorem IsBipartiteWith.ncard_left_add_one_le_forestNum [Finite V] {X Y : Set V}
    (hB : G.IsBipartiteWith X Y) (hY : Y.Nonempty) : X.ncard + 1 ≤ forestNum G :=
  IsBipartiteWith.ncard_right_add_one_le_forestNum hB.symm hY

/-- In a finite complete bipartite graph `completeBipartiteGraph α β`, any induced forest meets at
least one side in at most one vertex (avoiding an induced 4-cycle). -/
theorem IsInducedForest.ncard_preimage_inl_le_one_or_inr_le_one {α β : Type*}
    [Finite α] [Finite β] {S : Set (α ⊕ β)}
    (hS : IsInducedForest (completeBipartiteGraph α β) S) :
    (Sum.inl ⁻¹' S).ncard ≤ 1 ∨ (Sum.inr ⁻¹' S).ncard ≤ 1 := by
  by_contra! h
  obtain ⟨a₁, a₂, ha₁, ha₂, ha⟩ := (Set.one_lt_ncard_iff (Sum.inl ⁻¹' S).toFinite).mp h.1
  obtain ⟨b₁, b₂, hb₁, hb₂, hb⟩ := (Set.one_lt_ncard_iff (Sum.inr ⁻¹' S).toFinite).mp h.2
  exact IsInducedForest.not_four_cycle hS ha₁ ha₂ hb₁ hb₂
    (Sum.inl_injective.ne ha) (Sum.inr_injective.ne hb)
    (by simp) (by simp) (by simp) (by simp)

/-- Exact forest number of `completeBipartiteGraph (Fin m) (Fin n)` for `1 ≤ m` and `1 ≤ n`. -/
theorem forestNum_completeBipartiteGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    forestNum (completeBipartiteGraph (Fin m) (Fin n)) = max m n + 1 := by
  set B := completeBipartiteGraph (Fin m) (Fin n)
  have hB : B.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    IsBipartiteWith.completeBipartiteGraph (Fin m) (Fin n)
  have hcardL : (Set.range (Sum.inl : Fin m → Fin m ⊕ Fin n)).ncard = m := by
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
  have hcardR : (Set.range (Sum.inr : Fin n → Fin m ⊕ Fin n)).ncard = n := by
    rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
  refine le_antisymm ?_ ?_
  · refine forestNum_le_iff.mpr fun S hS ↦ ?_
    have hsplit : S.card =
        (Sum.inl ⁻¹' (S : Set (Fin m ⊕ Fin n))).ncard +
          (Sum.inr ⁻¹' (S : Set (Fin m ⊕ Fin n))).ncard := by
      have hunion : (S : Set (Fin m ⊕ Fin n)) =
          Sum.inl '' (Sum.inl ⁻¹' (S : Set (Fin m ⊕ Fin n))) ∪
            Sum.inr '' (Sum.inr ⁻¹' (S : Set (Fin m ⊕ Fin n))) := by
        ext x; rcases x with a | b <;> simp
      have hdisj : Disjoint
          (Sum.inl '' (Sum.inl ⁻¹' (S : Set (Fin m ⊕ Fin n))))
          (Sum.inr '' (Sum.inr ⁻¹' (S : Set (Fin m ⊕ Fin n)))) := by
        rw [Set.disjoint_iff_forall_ne]
        rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; exact Sum.inl_ne_inr
      conv_lhs => rw [← Set.ncard_coe_finset S, hunion]
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective]
    have hleL : (Sum.inl ⁻¹' (S : Set (Fin m ⊕ Fin n))).ncard ≤ m :=
      (Set.ncard_le_card _).trans_eq (Nat.card_fin m)
    have hleR : (Sum.inr ⁻¹' (S : Set (Fin m ⊕ Fin n))).ncard ≤ n :=
      (Set.ncard_le_card _).trans_eq (Nat.card_fin n)
    rcases IsInducedForest.ncard_preimage_inl_le_one_or_inr_le_one hS with h1 | h1 <;> omega
  · have hXne : (Set.range (Sum.inl : Fin m → Fin m ⊕ Fin n)).Nonempty :=
      ⟨Sum.inl ⟨0, hm⟩, ⟨0, hm⟩, rfl⟩
    have hYne : (Set.range (Sum.inr : Fin n → Fin m ⊕ Fin n)).Nonempty :=
      ⟨Sum.inr ⟨0, hn⟩, ⟨0, hn⟩, rfl⟩
    have hle1 := IsBipartiteWith.ncard_right_add_one_le_forestNum hB hXne
    have hle2 := IsBipartiteWith.ncard_left_add_one_le_forestNum hB hYne
    rw [hcardR] at hle1; rw [hcardL] at hle2; omega

/-- Exact forest number $f(K_{m,n}) = n + 1$ when $1 \le m \le n$. -/
theorem forestNum_completeBipartiteGraph_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    forestNum (completeBipartiteGraph (Fin m) (Fin n)) = n + 1 := by
  rw [forestNum_completeBipartiteGraph hm (hm.trans hmn), Nat.max_eq_right hmn]

end BipartiteForest

/-! ### 4. Ore-Type Bipartite Degree-Sum Parameter and Family -/

section BipartiteOre

variable {V W : Type*} {G G' : SimpleGraph V} {H : SimpleGraph W}

/-- The set of ordered pairs of distinct vertices belonging to the same side (`X` or `Y`) of a
bipartition `(X, Y)`. -/
def bipartiteSameSidePairs (X Y : Set V) : Set (V × V) :=
  {p | p.1 ≠ p.2 ∧ ((p.1 ∈ X ∧ p.2 ∈ X) ∨ (p.1 ∈ Y ∧ p.2 ∈ Y))}

lemma bipartiteSameSidePairs_def (X Y : Set V) :
    bipartiteSameSidePairs X Y =
      {p | p.1 ≠ p.2 ∧ ((p.1 ∈ X ∧ p.2 ∈ X) ∨ (p.1 ∈ Y ∧ p.2 ∈ Y))} := rfl

@[simp, grind =] theorem mem_bipartiteSameSidePairs_iff {X Y : Set V} {p : V × V} :
    p ∈ bipartiteSameSidePairs X Y ↔
      p.1 ≠ p.2 ∧ ((p.1 ∈ X ∧ p.2 ∈ X) ∨ (p.1 ∈ Y ∧ p.2 ∈ Y)) := Iff.rfl

/-- Symmetry of `bipartiteSameSidePairs` in the two partition sides. -/
theorem bipartiteSameSidePairs_comm (X Y : Set V) :
    bipartiteSameSidePairs X Y = bipartiteSameSidePairs Y X := by
  ext p; simp [or_comm]

/-- When at least one side of `(X, Y)` has size at least `2` on a finite vertex type,
`bipartiteSameSidePairs X Y` is nonempty. -/
theorem bipartiteSameSidePairs_nonempty [Finite V] {X Y : Set V}
    (h : 2 ≤ X.ncard ∨ 2 ≤ Y.ncard) : (bipartiteSameSidePairs X Y).Nonempty := by
  rcases h with hX | hY
  · obtain ⟨u, v, hu, hv, hne⟩ := (Set.one_lt_ncard_iff X.toFinite).mp hX
    exact ⟨(u, v), hne, Or.inl ⟨hu, hv⟩⟩
  · obtain ⟨u, v, hu, hv, hne⟩ := (Set.one_lt_ncard_iff Y.toFinite).mp hY
    exact ⟨(u, v), hne, Or.inr ⟨hu, hv⟩⟩

/-- The **Ore-type bipartite degree-sum parameter** $\sigma_2(B)$ of `(G, X, Y)`, defined as the
minimum of `d(u) + d(v)` over distinct pairs `(u, v)` in the same partition class `X` or `Y`. -/
noncomputable def bipartiteOreSigma2 (G : SimpleGraph V) (X Y : Set V) : ℕ :=
  sInf ((fun p : V × V ↦ (G.neighborSet p.1).ncard + (G.neighborSet p.2).ncard) ''
    bipartiteSameSidePairs X Y)

lemma bipartiteOreSigma2_def (G : SimpleGraph V) (X Y : Set V) :
    bipartiteOreSigma2 G X Y =
      sInf ((fun p : V × V ↦ (G.neighborSet p.1).ncard + (G.neighborSet p.2).ncard) ''
        bipartiteSameSidePairs X Y) := rfl

/-- On `[Fintype V] [DecidableRel G.Adj]`, `bipartiteOreSigma2` coincides with the infimum of
`G.degree p.1 + G.degree p.2` over `bipartiteSameSidePairs X Y`. -/
theorem bipartiteOreSigma2_eq_sInf_degree (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (X Y : Set V) :
    bipartiteOreSigma2 G X Y =
      sInf ((fun p : V × V ↦ G.degree p.1 + G.degree p.2) '' bipartiteSameSidePairs X Y) := by
  simp [bipartiteOreSigma2_def]

/-- Symmetry of `bipartiteOreSigma2` under swapping the bipartition sides. -/
theorem bipartiteOreSigma2_comm (G : SimpleGraph V) (X Y : Set V) :
    bipartiteOreSigma2 G X Y = bipartiteOreSigma2 G Y X := by
  rw [bipartiteOreSigma2_def, bipartiteOreSigma2_def, bipartiteSameSidePairs_comm]

/-- Lower-bound characterization of `bipartiteOreSigma2 G X Y` when `2 ≤ X.ncard ∨ 2 ≤ Y.ncard`. -/
theorem le_bipartiteOreSigma2_iff [Finite V] {X Y : Set V}
    (hXY : 2 ≤ X.ncard ∨ 2 ≤ Y.ncard) {d : ℕ} :
    d ≤ bipartiteOreSigma2 G X Y ↔
      ∀ p ∈ bipartiteSameSidePairs X Y,
        d ≤ (G.neighborSet p.1).ncard + (G.neighborSet p.2).ncard := by
  refine ⟨fun hd p hp ↦ hd.trans (Nat.sInf_le ⟨p, hp, rfl⟩), fun h ↦ ?_⟩
  obtain ⟨p, hp, hmin⟩ := Nat.sInf_mem
    ((bipartiteSameSidePairs_nonempty hXY).image
      (fun p : V × V ↦ (G.neighborSet p.1).ncard + (G.neighborSet p.2).ncard))
  exact (bipartiteOreSigma2_def G X Y ▸ hmin) ▸ h p hp

/-- Unpacked two-sided characterization of `d ≤ bipartiteOreSigma2 G X Y`. -/
theorem le_bipartiteOreSigma2_iff' [Finite V] {X Y : Set V}
    (hXY : 2 ≤ X.ncard ∨ 2 ≤ Y.ncard) {d : ℕ} :
    d ≤ bipartiteOreSigma2 G X Y ↔
      (∀ u ∈ X, ∀ v ∈ X, u ≠ v → d ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard) ∧
        (∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → d ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard) := by
  rw [le_bipartiteOreSigma2_iff hXY]
  refine ⟨fun h ↦ ⟨fun u hu v hv hne ↦ h (u, v) ⟨hne, Or.inl ⟨hu, hv⟩⟩,
    fun u hu v hv hne ↦ h (u, v) ⟨hne, Or.inr ⟨hu, hv⟩⟩⟩, fun ⟨hX, hY⟩ ⟨u, v⟩ hp ↦ ?_⟩
  rcases hp with ⟨hne, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
  · exact hX u hu v hv hne
  · exact hY u hu v hv hne

/-- Degree-based lower-bound characterization of `bipartiteOreSigma2 G X Y` under
`[Fintype V] [DecidableRel G.Adj]`. -/
theorem le_bipartiteOreSigma2_iff_degree [Fintype V] [DecidableRel G.Adj] {X Y : Set V}
    (hXY : 2 ≤ X.ncard ∨ 2 ≤ Y.ncard) {d : ℕ} :
    d ≤ bipartiteOreSigma2 G X Y ↔
      ∀ p ∈ bipartiteSameSidePairs X Y, d ≤ G.degree p.1 + G.degree p.2 := by
  simpa using le_bipartiteOreSigma2_iff (G := G) hXY (d := d)

/-- Any two distinct vertices in the left part `X` bound `bipartiteOreSigma2 G X Y` from above. -/
theorem bipartiteOreSigma2_le_of_mem_left {X Y : Set V} {u v : V}
    (hu : u ∈ X) (hv : v ∈ X) (hne : u ≠ v) :
    bipartiteOreSigma2 G X Y ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard :=
  Nat.sInf_le ⟨(u, v), ⟨hne, Or.inl ⟨hu, hv⟩⟩, rfl⟩

/-- Any two distinct vertices in the right part `Y` bound `bipartiteOreSigma2 G X Y` from above. -/
theorem bipartiteOreSigma2_le_of_mem_right {X Y : Set V} {u v : V}
    (hu : u ∈ Y) (hv : v ∈ Y) (hne : u ≠ v) :
    bipartiteOreSigma2 G X Y ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard :=
  Nat.sInf_le ⟨(u, v), ⟨hne, Or.inr ⟨hu, hv⟩⟩, rfl⟩

/-- When `2 ≤ X.ncard ∨ 2 ≤ Y.ncard` on a finite vertex type, some same-side pair attains
`bipartiteOreSigma2 G X Y`. -/
theorem exists_eq_bipartiteOreSigma2 [Finite V] {X Y : Set V}
    (hXY : 2 ≤ X.ncard ∨ 2 ≤ Y.ncard) :
    ∃ p ∈ bipartiteSameSidePairs X Y,
      (G.neighborSet p.1).ncard + (G.neighborSet p.2).ncard = bipartiteOreSigma2 G X Y := by
  obtain ⟨p, hp, hval⟩ := Nat.sInf_mem
    ((bipartiteSameSidePairs_nonempty hXY).image
      (fun p : V × V ↦ (G.neighborSet p.1).ncard + (G.neighborSet p.2).ncard))
  exact ⟨p, hp, hval⟩

/-- Adding edges to a finite graph can only increase or preserve `bipartiteOreSigma2`. -/
@[gcongr]
theorem bipartiteOreSigma2_mono [Finite V] {X Y : Set V} (h : G ≤ G') :
    bipartiteOreSigma2 G X Y ≤ bipartiteOreSigma2 G' X Y := by
  by_cases hne : (bipartiteSameSidePairs X Y).Nonempty
  · obtain ⟨p, hp, hmin⟩ := Nat.sInf_mem
      (hne.image (fun p : V × V ↦ (G'.neighborSet p.1).ncard + (G'.neighborSet p.2).ncard))
    rw [bipartiteOreSigma2_def G X Y, bipartiteOreSigma2_def G' X Y, ← hmin]
    have hle : sInf ((fun p : V × V ↦ (G.neighborSet p.1).ncard + (G.neighborSet p.2).ncard) ''
        bipartiteSameSidePairs X Y) ≤ (G.neighborSet p.1).ncard + (G.neighborSet p.2).ncard :=
      Nat.sInf_le ⟨p, hp, rfl⟩
    exact hle.trans (add_le_add
      (Set.ncard_le_ncard (G.neighborSet_mono h p.1) (G'.neighborSet p.1).toFinite)
      (Set.ncard_le_ncard (G.neighborSet_mono h p.2) (G'.neighborSet p.2).toFinite))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [bipartiteOreSigma2_def, hne]

private lemma ncard_neighborSet_iso (f : G ≃g H) (u : V) :
    (H.neighborSet (f u)).ncard = (G.neighborSet u).ncard := by
  have heq : H.neighborSet (f u) = f '' G.neighborSet u := by
    ext w
    refine ⟨fun hw ↦ ⟨f.symm w, f.map_adj_iff.mp (by simpa using hw), f.apply_symm_apply w⟩,
      fun ⟨z, hz, hzw⟩ ↦ hzw ▸ f.map_adj_iff.mpr hz⟩
  rw [heq, Set.ncard_image_of_injective _ f.injective]

@[simp]
theorem Iso.bipartiteOreSigma2_image (f : G ≃g H) (X Y : Set V) :
    bipartiteOreSigma2 H (f '' X) (f '' Y) = bipartiteOreSigma2 G X Y := by
  rw [bipartiteOreSigma2_def, bipartiteOreSigma2_def]
  congr 1; ext k; refine ⟨?_, ?_⟩
  · rintro ⟨⟨u', v'⟩, ⟨hne, hmem⟩, rfl⟩
    refine ⟨(f.symm u', f.symm v'), ⟨f.symm.injective.ne hne, ?_⟩, ?_⟩
    · rcases hmem with ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩ | ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
      · exact Or.inl ⟨by simpa using hu, by simpa using hv⟩
      · exact Or.inr ⟨by simpa using hu, by simpa using hv⟩
    · dsimp only; rw [ncard_neighborSet_iso f.symm u', ncard_neighborSet_iso f.symm v']
  · rintro ⟨⟨u, v⟩, ⟨hne, hmem⟩, rfl⟩
    refine ⟨(f u, f v), ⟨f.injective.ne hne, ?_⟩, ?_⟩
    · rcases hmem with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
      · exact Or.inr ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    · dsimp only; rw [ncard_neighborSet_iso f u, ncard_neighborSet_iso f v]

@[simp]
theorem Iso.bipartiteOreSigma2_preimage (f : G ≃g H) (X Y : Set W) :
    bipartiteOreSigma2 G (f ⁻¹' X) (f ⁻¹' Y) = bipartiteOreSigma2 H X Y := by
  simpa [RelIso.image_eq_preimage_symm] using Iso.bipartiteOreSigma2_image f.symm X Y

/-- The canonical family $\mathcal{B}_{m,n,d}$ of simple bipartite graphs on `Fin m ⊕ Fin n` with
canonical bipartition `(Set.range Sum.inl, Set.range Sum.inr)` satisfying the Ore-type degree-sum
condition $\sigma_2(B) \ge d$. -/
def bipartiteOreFamily (m n d : ℕ) : Set (SimpleGraph (Fin m ⊕ Fin n)) :=
  {B | B.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
    d ≤ bipartiteOreSigma2 B (Set.range Sum.inl) (Set.range Sum.inr)}

/-- Definitional expansion of `bipartiteOreFamily`. -/
lemma bipartiteOreFamily_def (m n d : ℕ) :
    bipartiteOreFamily m n d =
      {B | B.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
        d ≤ bipartiteOreSigma2 B (Set.range Sum.inl) (Set.range Sum.inr)} := rfl

@[simp, grind =]
theorem mem_bipartiteOreFamily_iff {m n d : ℕ} {B : SimpleGraph (Fin m ⊕ Fin n)} :
    B ∈ bipartiteOreFamily m n d ↔
      B.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
        d ≤ bipartiteOreSigma2 B (Set.range Sum.inl) (Set.range Sum.inr) := Iff.rfl

private lemma neighborSet_completeBipartiteGraph_inl {α β : Type*} (a : α) :
    (completeBipartiteGraph α β).neighborSet (Sum.inl a) = Set.range Sum.inr := by
  ext w; cases w <;> simp

private lemma neighborSet_completeBipartiteGraph_inr {α β : Type*} (b : β) :
    (completeBipartiteGraph α β).neighborSet (Sum.inr b) = Set.range Sum.inl := by
  ext w; cases w <;> simp

/-- For `2 ≤ m ≤ n` and `d ≤ 2 * m`, `completeBipartiteGraph (Fin m) (Fin n)` belongs to
`bipartiteOreFamily m n d`. -/
theorem completeBipartiteGraph_mem_bipartiteOreFamily {m n d : ℕ}
    (hm : 2 ≤ m) (hmn : m ≤ n) (hd : d ≤ 2 * m) :
    completeBipartiteGraph (Fin m) (Fin n) ∈ bipartiteOreFamily m n d := by
  refine ⟨IsBipartiteWith.completeBipartiteGraph (Fin m) (Fin n), ?_⟩
  have hcardL : (Set.range (Sum.inl : Fin m → Fin m ⊕ Fin n)).ncard = m := by
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
  have hcardR : (Set.range (Sum.inr : Fin n → Fin m ⊕ Fin n)).ncard = n := by
    rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
  rw [le_bipartiteOreSigma2_iff' (Or.inl (hcardL.symm ▸ hm))]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a₁, rfl⟩ _ ⟨a₂, rfl⟩ _
    rw [neighborSet_completeBipartiteGraph_inl, neighborSet_completeBipartiteGraph_inl, hcardR]
    omega
  · rintro _ ⟨b₁, rfl⟩ _ ⟨b₂, rfl⟩ _
    rw [neighborSet_completeBipartiteGraph_inr, neighborSet_completeBipartiteGraph_inr, hcardL]
    omega

/-- The family `bipartiteOreFamily m n d` is nonempty whenever `2 ≤ m ≤ n` and `d ≤ 2 * m`. -/
theorem bipartiteOreFamily_nonempty {m n d : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (hd : d ≤ 2 * m) :
    (bipartiteOreFamily m n d).Nonempty :=
  ⟨completeBipartiteGraph (Fin m) (Fin n), completeBipartiteGraph_mem_bipartiteOreFamily hm hmn hd⟩

/-- Isomorphism transfer to the canonical model: every finite bipartite graph `(G, X, Y)` covering
`V` with `X.ncard = m`, `Y.ncard = n`, and `d ≤ bipartiteOreSigma2 G X Y` is isomorphic to a member
of `bipartiteOreFamily m n d`. -/
theorem exists_mem_bipartiteOreFamily_iso [Finite V] {X Y : Set V} {m n d : ℕ}
    (hB : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ)
    (hX : X.ncard = m) (hY : Y.ncard = n) (hd : d ≤ bipartiteOreSigma2 G X Y) :
    ∃ B ∈ bipartiteOreFamily m n d, Nonempty (G ≃g B) := by
  let eX : X ≃ Fin m := Finite.equivFinOfCardEq hX
  let eY : Y ≃ Fin n := Finite.equivFinOfCardEq hY
  let g : Fin m ⊕ Fin n → V := Sum.elim (Subtype.val ∘ eX.symm) (Subtype.val ∘ eY.symm)
  have hg : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro (i | i) (j | j) hij <;> dsimp [g] at hij
      · exact congrArg Sum.inl (eX.symm.injective (Subtype.ext hij))
      · exact False.elim (Set.disjoint_left.mp hB.disjoint (eX.symm i).2 (hij ▸ (eY.symm j).2))
      · exact False.elim (Set.disjoint_right.mp hB.disjoint (eY.symm i).2 (hij ▸ (eX.symm j).2))
      · exact congrArg Sum.inr (eY.symm.injective (Subtype.ext hij))
    · intro v
      rcases (hcov.symm ▸ Set.mem_univ v : v ∈ X ∪ Y) with hvX | hvY
      · exact ⟨Sum.inl (eX ⟨v, hvX⟩), by simp [g]⟩
      · exact ⟨Sum.inr (eY ⟨v, hvY⟩), by simp [g]⟩
  let e : Fin m ⊕ Fin n ≃ V := Equiv.ofBijective g hg
  let B : SimpleGraph (Fin m ⊕ Fin n) := G.comap e
  let f : B ≃g G := ⟨e, Iff.rfl⟩
  have heX : f ⁻¹' X = Set.range Sum.inl := by
    ext u; cases u with
    | inl i => exact iff_of_true (eX.symm i).2 ⟨i, rfl⟩
    | inr j => exact iff_of_false (Set.disjoint_right.mp hB.disjoint (eY.symm j).2) (by simp)
  have heY : f ⁻¹' Y = Set.range Sum.inr := by
    ext u; cases u with
    | inl i => exact iff_of_false (Set.disjoint_left.mp hB.disjoint (eX.symm i).2) (by simp)
    | inr j => exact iff_of_true (eY.symm j).2 ⟨j, rfl⟩
  have hB' : B.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
    refine ⟨(IsBipartiteWith.completeBipartiteGraph (Fin m) (Fin n)).disjoint, ?_⟩
    intro u w hadj; rw [← heX, ← heY]; exact hB.mem_of_adj hadj
  have hsig : d ≤ bipartiteOreSigma2 B (Set.range Sum.inl) (Set.range Sum.inr) := by
    rw [← heX, ← heY, Iso.bipartiteOreSigma2_preimage f]; exact hd
  exact ⟨B, ⟨hB', hsig⟩, ⟨f.symm⟩⟩

/-- Forest-number transfer to `bipartiteOreFamily m n d`: every finite bipartite graph `(G, X, Y)`
covering `V` with `X.ncard = m`, `Y.ncard = n`, and `d ≤ bipartiteOreSigma2 G X Y` has the same
forest number as some member of `bipartiteOreFamily m n d`. -/
theorem exists_mem_bipartiteOreFamily_forestNum_eq [Finite V] {X Y : Set V} {m n d : ℕ}
    (hB : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ)
    (hX : X.ncard = m) (hY : Y.ncard = n) (hd : d ≤ bipartiteOreSigma2 G X Y) :
    ∃ B ∈ bipartiteOreFamily m n d, forestNum G = forestNum B := by
  obtain ⟨B, hBmem, ⟨f⟩⟩ := exists_mem_bipartiteOreFamily_iso hB hcov hX hY hd
  exact ⟨B, hBmem, Iso.forestNum_eq f⟩

end BipartiteOre

/-! ### 5. Closed-Form Extremal Forest Number Parameters -/

section OreFormula

/-- The signed quadratic linear-coefficient constant $c = \beta' - \alpha \beta - \alpha'$ in `ℤ`,
where $p = \lceil d/2 \rceil = \lfloor (d + 1) / 2 \rfloor$, $\delta = d \bmod 2$,
$\alpha = m - p$, and $\beta = n - p$. -/
def oreCritConst (m n d : ℕ) : ℤ :=
  let p := (d + 1) / 2; let δ : ℤ := (d % 2 : ℕ)
  let α : ℤ := (m - p : ℕ); let β : ℤ := (n - p : ℕ)
  (β + δ) - α * β - (α + δ)

lemma oreCritConst_def (m n d : ℕ) :
    oreCritConst m n d =
      let p := (d + 1) / 2; let δ : ℤ := (d % 2 : ℕ)
      let α : ℤ := (m - p : ℕ); let β : ℤ := (n - p : ℕ)
      (β + δ) - α * β - (α + δ) := rfl

/-- Cancellation of $\delta$ in `oreCritConst`: $c = \beta - \alpha \beta - \alpha$. -/
theorem oreCritConst_eq_sub (m n d : ℕ) :
    oreCritConst m n d =
      ((n - (d + 1) / 2 : ℕ) : ℤ) -
        ((m - (d + 1) / 2 : ℕ) : ℤ) * ((n - (d + 1) / 2 : ℕ) : ℤ) -
        ((m - (d + 1) / 2 : ℕ) : ℤ) := by
  rw [oreCritConst_def]; ring

/-- The continuous hyperbolic intersection coordinate
$l_0 = 1 + \frac{-c + \sqrt{c^2 + 4 \alpha \beta \beta'}}{2 \beta}$ in `ℝ`. -/
noncomputable def oreCritPoint (m n d : ℕ) : ℝ :=
  let p := (d + 1) / 2; let α : ℝ := (m - p : ℕ); let β : ℝ := (n - p : ℕ)
  let β' : ℝ := (n - p + d % 2 : ℕ); let c : ℝ := oreCritConst m n d
  1 + (-c + Real.sqrt (c ^ 2 + 4 * α * β * β')) / (2 * β)

lemma oreCritPoint_def (m n d : ℕ) :
    oreCritPoint m n d =
      let p := (d + 1) / 2; let α : ℝ := (m - p : ℕ); let β : ℝ := (n - p : ℕ)
      let β' : ℝ := (n - p + d % 2 : ℕ); let c : ℝ := oreCritConst m n d
      1 + (-c + Real.sqrt (c ^ 2 + 4 * α * β * β')) / (2 * β) := rfl

/-- Whenever $\beta = n - \lceil d/2 \rceil > 0$, `1 ≤ oreCritPoint m n d`. -/
theorem one_le_oreCritPoint {m n d : ℕ} (hβ : 0 < n - (d + 1) / 2) :
    1 ≤ oreCritPoint m n d := by
  rw [oreCritPoint_def]; dsimp only
  set p := (d + 1) / 2
  set α : ℝ := ((m - p : ℕ) : ℝ); set β : ℝ := ((n - p : ℕ) : ℝ)
  set β' : ℝ := ((n - p + d % 2 : ℕ) : ℝ); set c : ℝ := (oreCritConst m n d : ℝ)
  have hβpos : 0 < 2 * β := by
    have : (0 : ℝ) < ((n - p : ℕ) : ℝ) := Nat.cast_pos.mpr hβ
    linarith
  have hprod : 0 ≤ 4 * α * β * β' := by positivity
  have hc_le : c ≤ Real.sqrt (c ^ 2 + 4 * α * β * β') := by
    calc c ≤ |c| := le_abs_self c
      _ = Real.sqrt (c ^ 2) := (Real.sqrt_sq_eq_abs c).symm
      _ ≤ Real.sqrt (c ^ 2 + 4 * α * β * β') := Real.sqrt_le_sqrt (by linarith)
  have hdiv : 0 ≤ (-c + Real.sqrt (c ^ 2 + 4 * α * β * β')) / (2 * β) :=
    div_nonneg (by linarith) hβpos.le
  linarith

/-- Discrete intersection point $l_n = 1 + \lfloor \beta' / (p - 1) \rfloor$. -/
def oreTopIntersect (n d : ℕ) : ℕ :=
  1 + (n - (d + 1) / 2 + d % 2) / ((d + 1) / 2 - 1)

lemma oreTopIntersect_def (n d : ℕ) :
    oreTopIntersect n d = 1 + (n - (d + 1) / 2 + d % 2) / ((d + 1) / 2 - 1) := rfl

/-- The discrete candidate set $\mathcal{L} \subseteq [2, m]$ of at most six critical left-part
sizes $\{2, m, \alpha + 2, l_n, \lfloor l_0 \rfloor, \lceil l_0 \rceil\} \cap [2, m]$. -/
noncomputable def oreCandidateSet (m n d : ℕ) : Finset ℕ :=
  (Finset.Icc 2 m).filter fun l : ℕ ↦
    (l : ℤ) ∈ ({2, (m : ℤ), ((m - (d + 1) / 2 + 2 : ℕ) : ℤ),
      (oreTopIntersect n d : ℤ), ⌊oreCritPoint m n d⌋, ⌈oreCritPoint m n d⌉} : Finset ℤ)

lemma oreCandidateSet_def (m n d : ℕ) :
    oreCandidateSet m n d =
      (Finset.Icc 2 m).filter fun l : ℕ ↦
        (l : ℤ) ∈ ({2, (m : ℤ), ((m - (d + 1) / 2 + 2 : ℕ) : ℤ),
          (oreTopIntersect n d : ℤ), ⌊oreCritPoint m n d⌋, ⌈oreCritPoint m n d⌉} : Finset ℤ) := rfl

theorem mem_oreCandidateSet_iff {m n d l : ℕ} :
    l ∈ oreCandidateSet m n d ↔
      (2 ≤ l ∧ l ≤ m) ∧
        (l = 2 ∨ l = m ∨ l = m - (d + 1) / 2 + 2 ∨
          l = oreTopIntersect n d ∨ (l : ℤ) = ⌊oreCritPoint m n d⌋ ∨
          (l : ℤ) = ⌈oreCritPoint m n d⌉) := by
  rw [oreCandidateSet_def, Finset.mem_filter, Finset.mem_Icc]
  simp only [Finset.mem_insert, Finset.mem_singleton, Nat.cast_inj]
  have h2 : ((l : ℤ) = 2 ↔ l = 2) := by omega
  rw [h2]

/-- Every element of `oreCandidateSet m n d` lies in `[2, m]`. -/
theorem mem_Icc_of_mem_oreCandidateSet {m n d l : ℕ} (hl : l ∈ oreCandidateSet m n d) :
    2 ≤ l ∧ l ≤ m :=
  (mem_oreCandidateSet_iff.mp hl).1

@[simp] theorem two_mem_oreCandidateSet {m n d : ℕ} (hm : 2 ≤ m) :
    2 ∈ oreCandidateSet m n d :=
  mem_oreCandidateSet_iff.mpr ⟨⟨le_rfl, hm⟩, Or.inl rfl⟩

@[simp] theorem self_mem_oreCandidateSet {m n d : ℕ} (hm : 2 ≤ m) :
    m ∈ oreCandidateSet m n d :=
  mem_oreCandidateSet_iff.mpr ⟨⟨hm, le_rfl⟩, Or.inr (Or.inl rfl)⟩

/-- Whenever `2 ≤ m`, `oreCandidateSet m n d` is nonempty. -/
theorem oreCandidateSet_nonempty {m n d : ℕ} (hm : 2 ≤ m) :
    (oreCandidateSet m n d).Nonempty :=
  ⟨2, two_mem_oreCandidateSet hm⟩

/-- `m - (d + 1) / 2 + 2` belongs to `oreCandidateSet m n d` whenever it is at most `m`. -/
theorem alpha_add_two_mem_oreCandidateSet {m n d : ℕ} (h : m - (d + 1) / 2 + 2 ≤ m) :
    m - (d + 1) / 2 + 2 ∈ oreCandidateSet m n d :=
  mem_oreCandidateSet_iff.mpr ⟨⟨by omega, h⟩, Or.inr (Or.inr (Or.inl rfl))⟩

/-- `oreTopIntersect n d` belongs to `oreCandidateSet m n d` whenever it lies in `[2, m]`. -/
theorem oreTopIntersect_mem_oreCandidateSet {m n d : ℕ}
    (h2 : 2 ≤ oreTopIntersect n d) (hm : oreTopIntersect n d ≤ m) :
    oreTopIntersect n d ∈ oreCandidateSet m n d :=
  mem_oreCandidateSet_iff.mpr ⟨⟨h2, hm⟩, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

/-- Any `l ∈ [2, m]` with `(l : ℤ) = ⌊oreCritPoint m n d⌋` lies in `oreCandidateSet m n d`. -/
theorem mem_oreCandidateSet_of_coe_eq_floor {m n d l : ℕ}
    (h2 : 2 ≤ l) (hm : l ≤ m) (hfl : (l : ℤ) = ⌊oreCritPoint m n d⌋) :
    l ∈ oreCandidateSet m n d :=
  mem_oreCandidateSet_iff.mpr ⟨⟨h2, hm⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hfl))))⟩

/-- Any `l ∈ [2, m]` with `(l : ℤ) = ⌈oreCritPoint m n d⌉` lies in `oreCandidateSet m n d`. -/
theorem mem_oreCandidateSet_of_coe_eq_ceil {m n d l : ℕ}
    (h2 : 2 ≤ l) (hm : l ≤ m) (hcl : (l : ℤ) = ⌈oreCritPoint m n d⌉) :
    l ∈ oreCandidateSet m n d :=
  mem_oreCandidateSet_iff.mpr ⟨⟨h2, hm⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hcl))))⟩

/-- The candidate set `oreCandidateSet m n d` contains at most `6` elements. -/
theorem card_oreCandidateSet_le_six (m n d : ℕ) :
    (oreCandidateSet m n d).card ≤ 6 := by
  let S₆ : Finset ℤ := {2, (m : ℤ), ((m - (d + 1) / 2 + 2 : ℕ) : ℤ),
    (oreTopIntersect n d : ℤ), ⌊oreCritPoint m n d⌋, ⌈oreCritPoint m n d⌉}
  have hsub : (oreCandidateSet m n d).map ⟨Nat.cast, Nat.cast_injective⟩ ⊆ S₆ := by
    intro z hz; rcases Finset.mem_map.mp hz with ⟨l, hl, rfl⟩; exact (Finset.mem_filter.mp hl).2
  have hS₆ : S₆.card ≤ 6 := by
    dsimp [S₆]; repeat' refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    simp
  calc (oreCandidateSet m n d).card
      = ((oreCandidateSet m n d).map ⟨Nat.cast, Nat.cast_injective⟩).card :=
        (Finset.card_map _).symm
    _ ≤ S₆.card := Finset.card_le_card hsub
    _ ≤ 6 := hS₆

/-- First hyperbolic upper bound $r_1(l) = \beta + 1 + \lfloor \beta' / (l - 1) \rfloor$. -/
def oreBoundR1 (n d l : ℕ) : ℕ :=
  (n - (d + 1) / 2) + 1 + (n - (d + 1) / 2 + d % 2) / (l - 1)

lemma oreBoundR1_def (n d l : ℕ) :
    oreBoundR1 n d l = (n - (d + 1) / 2) + 1 + (n - (d + 1) / 2 + d % 2) / (l - 1) := rfl

/-- Second hyperbolic upper bound $r_2(l) \in \mathbb{N}_\infty$, equal to
$1 + \lfloor \alpha' / (l - \alpha - 1) \rfloor$ for $l \ge \alpha + 2$ and $\infty$ otherwise. -/
def oreBoundR2 (m d l : ℕ) : ℕ∞ :=
  if m - (d + 1) / 2 + 2 ≤ l then
    ((1 + (m - (d + 1) / 2 + d % 2) / (l - (m - (d + 1) / 2) - 1) : ℕ) : ℕ∞)
  else ⊤

lemma oreBoundR2_def (m d l : ℕ) :
    oreBoundR2 m d l =
      if m - (d + 1) / 2 + 2 ≤ l then
        ((1 + (m - (d + 1) / 2 + d % 2) / (l - (m - (d + 1) / 2) - 1) : ℕ) : ℕ∞)
      else ⊤ := rfl

@[simp] theorem oreBoundR2_of_le {m d l : ℕ} (hl : m - (d + 1) / 2 + 2 ≤ l) :
    oreBoundR2 m d l =
      ((1 + (m - (d + 1) / 2 + d % 2) / (l - (m - (d + 1) / 2) - 1) : ℕ) : ℕ∞) := by
  rw [oreBoundR2_def, ite_eq_left hl]

@[simp] theorem oreBoundR2_of_lt {m d l : ℕ} (hl : l < m - (d + 1) / 2 + 2) :
    oreBoundR2 m d l = ⊤ := by
  rw [oreBoundR2_def, ite_eq_right (Nat.not_le.mpr hl)]

/-- Combined right-partition upper bound $R(l) = \min(n, r_1(l), r_2(l))$ in `ℕ`. -/
noncomputable def oreRightBound (m n d l : ℕ) : ℕ :=
  (min (n : ℕ∞) (min (oreBoundR1 n d l : ℕ∞) (oreBoundR2 m d l))).toNat

lemma oreRightBound_def (m n d l : ℕ) :
    oreRightBound m n d l =
      (min (n : ℕ∞) (min (oreBoundR1 n d l : ℕ∞) (oreBoundR2 m d l))).toNat := rfl

@[simp] theorem coe_oreRightBound (m n d l : ℕ) :
    (oreRightBound m n d l : ℕ∞) =
      min (n : ℕ∞) (min (oreBoundR1 n d l : ℕ∞) (oreBoundR2 m d l)) := by
  rw [oreRightBound_def, ENat.natCast_toNat]
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top n) (min_le_left _ _)

theorem le_oreRightBound_iff {m n d l r : ℕ} :
    r ≤ oreRightBound m n d l ↔
      r ≤ n ∧ r ≤ oreBoundR1 n d l ∧ (r : ℕ∞) ≤ oreBoundR2 m d l := by
  rw [← Nat.cast_le (α := ℕ∞), coe_oreRightBound, le_min_iff, le_min_iff, Nat.cast_le,
    Nat.cast_le]

/-- `oreRightBound m n d l` never exceeds `n`. -/
theorem oreRightBound_le_right (m n d l : ℕ) : oreRightBound m n d l ≤ n :=
  (le_oreRightBound_iff.mp le_rfl).1

/-- `oreRightBound m n d l` never exceeds `oreBoundR1 n d l`. -/
theorem oreRightBound_le_oreBoundR1 (m n d l : ℕ) :
    oreRightBound m n d l ≤ oreBoundR1 n d l :=
  (le_oreRightBound_iff.mp le_rfl).2.1

/-- `(oreRightBound m n d l : ℕ∞)` never exceeds `oreBoundR2 m d l`. -/
theorem coe_oreRightBound_le_oreBoundR2 (m n d l : ℕ) :
    (oreRightBound m n d l : ℕ∞) ≤ oreBoundR2 m d l :=
  (le_oreRightBound_iff.mp le_rfl).2.2

/-- Purely `ℕ`-valued piecewise expansion of `oreRightBound`. -/
theorem oreRightBound_eq_ite (m n d l : ℕ) :
    oreRightBound m n d l =
      if m - (d + 1) / 2 + 2 ≤ l then
        min n (min (oreBoundR1 n d l)
          (1 + (m - (d + 1) / 2 + d % 2) / (l - (m - (d + 1) / 2) - 1)))
      else
        min n (oreBoundR1 n d l) := by
  split_ifs with hl
  · refine le_antisymm ?_ ?_
    · have h := (le_oreRightBound_iff (m := m) (n := n) (d := d) (l := l)).mp le_rfl
      rw [oreBoundR2_of_le hl, Nat.cast_le] at h
      exact le_min h.1 (le_min h.2.1 h.2.2)
    · rw [le_oreRightBound_iff, oreBoundR2_of_le hl, Nat.cast_le]
      exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
  · refine le_antisymm ?_ ?_
    · have h := (le_oreRightBound_iff (m := m) (n := n) (d := d) (l := l)).mp le_rfl
      exact le_min h.1 h.2.1
    · rw [le_oreRightBound_iff, oreBoundR2_of_lt (Nat.lt_of_not_le hl)]
      exact ⟨min_le_left _ _, min_le_right _ _, le_top⟩

/-- Closed-form maximum forest number over $\mathcal{B}_{m,n,d}$ as a function of `(m, n, d)`. -/
noncomputable def maxForestNumOre (m n d : ℕ) : ℕ :=
  if d = 2 ∨ (d = 3 ∧ m = n) then m + n
  else if n - (d + 1) / 2 = 0 then n + 1
  else max (n + 1) ((oreCandidateSet m n d).sup fun l ↦ l + oreRightBound m n d l)

lemma maxForestNumOre_def (m n d : ℕ) :
    maxForestNumOre m n d =
      if d = 2 ∨ (d = 3 ∧ m = n) then m + n
      else if n - (d + 1) / 2 = 0 then n + 1
      else max (n + 1) ((oreCandidateSet m n d).sup fun l ↦ l + oreRightBound m n d l) := rfl

/-- In the acyclic regime `d = 2 ∨ (d = 3 ∧ m = n)`, `maxForestNumOre m n d = m + n`. -/
theorem maxForestNumOre_of_rule1 {m n d : ℕ} (h : d = 2 ∨ (d = 3 ∧ m = n)) :
    maxForestNumOre m n d = m + n := by
  rw [maxForestNumOre_def, ite_eq_left h]

@[simp] theorem maxForestNumOre_two (m n : ℕ) : maxForestNumOre m n 2 = m + n :=
  maxForestNumOre_of_rule1 (Or.inl rfl)

@[simp] theorem maxForestNumOre_three_self (n : ℕ) : maxForestNumOre n n 3 = n + n :=
  maxForestNumOre_of_rule1 (Or.inr ⟨rfl, rfl⟩)

/-- When `¬ (d = 2 ∨ (d = 3 ∧ m = n))` and `n - (d + 1) / 2 = 0`, `maxForestNumOre` equals
`n + 1`. -/
theorem maxForestNumOre_of_beta_eq_zero {m n d : ℕ}
    (h1 : ¬ (d = 2 ∨ (d = 3 ∧ m = n))) (hβ : n - (d + 1) / 2 = 0) :
    maxForestNumOre m n d = n + 1 := by
  rw [maxForestNumOre_def, ite_eq_right h1, ite_eq_left hβ]

/-- In the generic hyperbolic regime `¬ (d = 2 ∨ (d = 3 ∧ m = n))` and `0 < n - (d + 1) / 2`,
`maxForestNumOre` maximizes `l + oreRightBound m n d l` over `oreCandidateSet m n d` against
`n + 1`. -/
theorem maxForestNumOre_of_beta_pos {m n d : ℕ}
    (h1 : ¬ (d = 2 ∨ (d = 3 ∧ m = n))) (hβ : 0 < n - (d + 1) / 2) :
    maxForestNumOre m n d =
      max (n + 1) ((oreCandidateSet m n d).sup fun l ↦ l + oreRightBound m n d l) := by
  rw [maxForestNumOre_def, ite_eq_right h1, ite_eq_right (Nat.ne_of_gt hβ)]

/-- For `1 ≤ m`, `n + 1 ≤ maxForestNumOre m n d` holds across all branches. -/
theorem right_add_one_le_maxForestNumOre {m n d : ℕ} (hm : 1 ≤ m) :
    n + 1 ≤ maxForestNumOre m n d := by
  rw [maxForestNumOre_def]
  split_ifs with h1 hβ
  · omega
  · exact le_rfl
  · exact le_max_left _ _

/-- In the generic hyperbolic regime, every candidate `l ∈ oreCandidateSet m n d` satisfies
`l + oreRightBound m n d l ≤ maxForestNumOre m n d`. -/
theorem add_oreRightBound_le_maxForestNumOre {m n d l : ℕ}
    (h1 : ¬ (d = 2 ∨ (d = 3 ∧ m = n))) (hβ : 0 < n - (d + 1) / 2)
    (hl : l ∈ oreCandidateSet m n d) :
    l + oreRightBound m n d l ≤ maxForestNumOre m n d := by
  rw [maxForestNumOre_of_beta_pos h1 hβ]
  exact (Finset.le_sup (f := fun l ↦ l + oreRightBound m n d l) hl).trans (le_max_right _ _)

end OreFormula

end Papers.arxiv_2606_26761
