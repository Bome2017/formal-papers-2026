module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Approximate Counting for Mixed
   $p$-Spin Glasses in Weak External Fields via Cluster Expansion", arXiv:2610.37630,
   https://arxiv.org/abs/2610.37630v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37630.SKDecomposition
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

/-!
# Colorful SK Graphs and Dynamic Programming Walk Tables

Formalization under standard Lean axioms of colorful SK graphs and the dynamic programming path
tables $P_a(S, j)$ and $P_r^\circ(S, j)$ in Section 4.3 (`\label{subsec:sk-colorful}`, L984–1038)
of Qiang Wu, *"Approximate Counting for Mixed $p$-Spin Glasses in Weak External Fields via Cluster
Expansion"* (`arXiv:2610.37630v1`).

## Main declarations

- `Papers.arxiv_2610_37630.OutsideVertex`, `Papers.arxiv_2610_37630.SKColoring`,
  `Papers.arxiv_2610_37630.outsideUsedVertices`, `Papers.arxiv_2610_37630.IsColorfulGraph`,
  `Papers.arxiv_2610_37630.colorfulGraphs`, `Papers.arxiv_2610_37630.colorfulGraphSum`,
  `Papers.arxiv_2610_37630.augOutsideVertices`, `Papers.arxiv_2610_37630.augColorSet`,
  `Papers.arxiv_2610_37630.IsColorfulAugGraph`, `Papers.arxiv_2610_37630.augPieceWeight`.
- `Papers.arxiv_2610_37630.skPathTable`, `Papers.arxiv_2610_37630.skCyclePathTable`,
  `Papers.arxiv_2610_37630.skOutsideTailWalks`, `Papers.arxiv_2610_37630.skOutsideWalks`,
  `Papers.arxiv_2610_37630.skOutsideWalkWeight`,
  `Papers.arxiv_2610_37630.skOutsidePathWalkWeight`,
  `Papers.arxiv_2610_37630.skPathTable_eq_walk_sum`,
  `Papers.arxiv_2610_37630.skCyclePathTable_eq_walk_sum`.

## Source correspondence

- `main.tex` (`arXiv:2610.37630v1`), Section 4.3
  (`\label{subsec:sk-colorful}`, `\eqref{eq:sk-colorful-identity}` to
  `\eqref{eq:sk-cycle-recurrence}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_37630

open Finset
open scoped BigOperators

section ColorfulGraphs

/-- Vertex subtype $A^c = [N] \setminus A$ of original spin sites outside $A$. -/
abbrev OutsideVertex (N : ℕ) (A : Finset (Fin N)) : Type := { i : Fin N // i ∈ Finset.univ \ A }
/-- Coloring $\chi : A^c \to \{0, \ldots, 2L - 1\}$ of the outside vertices $A^c$. -/
abbrev SKColoring (N : ℕ) (A : Finset (Fin N)) (L : ℕ) : Type := OutsideVertex N A → Fin (2 * L)
/-- Cardinality $|A^c| = N - |A|$ of `OutsideVertex N A`. -/
lemma card_outsideVertex (N : ℕ) (A : Finset (Fin N)) :
    Fintype.card (OutsideVertex N A) = N - A.card := by
  rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
    Fintype.card_fin]
lemma succ_mem_outsideSet_of_outsideVertex {N : ℕ} {A : Finset (Fin N)} (v : OutsideVertex N A) :
    Fin.succ v.1 ∈ outsideSet A := (succ_mem_outsideSet_iff A v.1).mpr (Finset.mem_sdiff.mp v.2).2
lemma succ_notMem_enlargedSet_of_outsideVertex {N : ℕ} {A : Finset (Fin N)}
    (v : OutsideVertex N A) : Fin.succ v.1 ∉ enlargedSet A :=
  (mem_outsideSet_iff_notMem_enlargedSet A _).mp (succ_mem_outsideSet_of_outsideVertex v)
/-- Outside vertices $V(\Gamma) \setminus A$ used by an interaction cluster $\Gamma$. -/
def outsideUsedVertices {M : MixedSpinOrders} {N : ℕ} (A : Finset (Fin N))
    (Γ : Finset (Interaction M N)) : Finset (OutsideVertex N A) :=
  Finset.univ.filter fun v ↦ v.1 ∈ usedVertices Γ
lemma outsideUsedVertices_def {M : MixedSpinOrders} {N : ℕ} (A : Finset (Fin N))
    (Γ : Finset (Interaction M N)) :
    outsideUsedVertices A Γ = Finset.univ.filter fun v ↦ v.1 ∈ usedVertices Γ := by
  unfold outsideUsedVertices; rfl
@[simp] lemma mem_outsideUsedVertices_iff {M : MixedSpinOrders} {N : ℕ} (A : Finset (Fin N))
    (Γ : Finset (Interaction M N)) (v : OutsideVertex N A) :
    v ∈ outsideUsedVertices A Γ ↔ v.1 ∈ usedVertices Γ := by simp [outsideUsedVertices_def]
@[simp] lemma outsideUsedVertices_empty {M : MixedSpinOrders} {N : ℕ} (A : Finset (Fin N)) :
    outsideUsedVertices A (∅ : Finset (Interaction M N)) = ∅ := by ext v; simp
/-- The cardinality of `outsideUsedVertices A Γ` equals `|V(Γ) \ A|`. -/
@[simp] lemma card_outsideUsedVertices {M : MixedSpinOrders} {N : ℕ} (A : Finset (Fin N))
    (Γ : Finset (Interaction M N)) :
    (outsideUsedVertices A Γ).card = (usedVertices Γ \ A).card := by
  have hmap : (outsideUsedVertices A Γ).map (Function.Embedding.subtype _) =
      usedVertices Γ \ A := by
    ext i; simp only [Finset.mem_map, Function.Embedding.coe_subtype, mem_outsideUsedVertices_iff,
      Subtype.exists, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hi, hu, rfl⟩ ↦ ⟨hu, hi⟩, fun ⟨hu, hi⟩ ↦ ⟨i, hi, hu, rfl⟩⟩
  rw [← hmap, Finset.card_map]
/-- Predicate asserting that $\chi$ is injective on $V(\Gamma) \setminus A$. -/
def IsColorfulGraph {M : MixedSpinOrders} {N : ℕ} (A : Finset (Fin N)) {L : ℕ}
    (χ : SKColoring N A L) (Γ : Finset (Interaction M N)) : Prop :=
  ((outsideUsedVertices A Γ : Set (OutsideVertex N A))).InjOn χ
@[simp] lemma isColorfulGraph_iff {M : MixedSpinOrders} {N : ℕ} (A : Finset (Fin N)) {L : ℕ}
    (χ : SKColoring N A L) (Γ : Finset (Interaction M N)) :
    IsColorfulGraph A χ Γ ↔ ((outsideUsedVertices A Γ : Set (OutsideVertex N A))).InjOn χ := by
  unfold IsColorfulGraph; rfl
/-- Group $\mathcal G_A^\chi(k, S)$ of colorful clusters $\Gamma$ with branching set $A$, $k$
edges, and outside color image $\chi(V(\Gamma) \setminus A) = S$. -/
noncomputable def colorfulGraphs {M : MixedSpinOrders} {N : ℕ} (A : Finset (Fin N)) {L : ℕ}
    (χ : SKColoring N A L) (k : ℕ) (S : Finset (Fin (2 * L))) :
    Finset (Finset (Interaction M N)) := by
  classical exact Finset.univ.filter fun Γ ↦ IsColorfulGraph A χ Γ ∧
    branchingVertices Γ = A ∧ Γ.card = k ∧ (outsideUsedVertices A Γ).image χ = S
@[simp] lemma mem_colorfulGraphs_iff {M : MixedSpinOrders} {N : ℕ} (A : Finset (Fin N)) {L : ℕ}
    (χ : SKColoring N A L) (k : ℕ) (S : Finset (Fin (2 * L))) (Γ : Finset (Interaction M N)) :
    Γ ∈ colorfulGraphs A χ k S ↔ IsColorfulGraph A χ Γ ∧ branchingVertices Γ = A ∧ Γ.card = k ∧
    (outsideUsedVertices A Γ).image χ = S := by
  unfold colorfulGraphs; classical simp
/-- Every cluster $\Gamma \in \mathcal G_A^\chi(k, S)$ uses $|S|$ outside vertices. -/
lemma card_outsideUsedVertices_of_mem_colorfulGraphs {M : MixedSpinOrders} {N : ℕ}
    {A : Finset (Fin N)} {L : ℕ} {χ : SKColoring N A L} {k : ℕ} {S : Finset (Fin (2 * L))}
    {Γ : Finset (Interaction M N)} (hΓ : Γ ∈ colorfulGraphs A χ k S) :
    (outsideUsedVertices A Γ).card = S.card := by
  obtain ⟨hcol, -, -, himg⟩ := (mem_colorfulGraphs_iff A χ k S Γ).mp hΓ
  rw [← himg, Finset.card_image_of_injOn ((isColorfulGraph_iff A χ Γ).mp hcol)]
/-- Every cluster $\Gamma \in \mathcal G_A^\chi(k, S)$ satisfies $|V(\Gamma) \setminus A| = |S|$. -/
lemma card_usedVertices_sdiff_of_mem_colorfulGraphs {M : MixedSpinOrders} {N : ℕ}
    {A : Finset (Fin N)} {L : ℕ} {χ : SKColoring N A L} {k : ℕ} {S : Finset (Fin (2 * L))}
    {Γ : Finset (Interaction M N)} (hΓ : Γ ∈ colorfulGraphs A χ k S) :
    (usedVertices Γ \ A).card = S.card :=
  (card_outsideUsedVertices A Γ).symm.trans (card_outsideUsedVertices_of_mem_colorfulGraphs hΓ)
/-- Total weight $f_A^\chi(k, S) = \sum_{\Gamma \in \mathcal G_A^\chi(k, S)} W_h(\Gamma)$. -/
noncomputable def colorfulGraphSum {M : MixedSpinOrders} {N : ℕ} (h : ℝ) (ω : Interaction M N → ℝ)
    (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L) (k : ℕ) (S : Finset (Fin (2 * L))) : ℝ :=
  ∑ Γ ∈ colorfulGraphs A χ k S, clusterWeight h ω Γ
lemma colorfulGraphSum_def {M : MixedSpinOrders} {N : ℕ} (h : ℝ) (ω : Interaction M N → ℝ)
    (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L) (k : ℕ) (S : Finset (Fin (2 * L))) :
    colorfulGraphSum h ω A χ k S = ∑ Γ ∈ colorfulGraphs A χ k S, clusterWeight h ω Γ := by
  unfold colorfulGraphSum; rfl
/-- Outside vertices $V(H) \cap A^c$ used by an augmented edge set $H$. -/
def augOutsideVertices {N : ℕ} (A : Finset (Fin N)) (H : Finset (AugEdge N)) :
    Finset (OutsideVertex N A) := Finset.univ.filter fun v ↦ Fin.succ v.1 ∈ augUsedVertices H
@[simp] lemma mem_augOutsideVertices_iff {N : ℕ} (A : Finset (Fin N)) (H : Finset (AugEdge N))
    (v : OutsideVertex N A) : v ∈ augOutsideVertices A H ↔ Fin.succ v.1 ∈ augUsedVertices H := by
  unfold augOutsideVertices; simp
@[simp] lemma augOutsideVertices_empty {N : ℕ} (A : Finset (Fin N)) :
    augOutsideVertices A (∅ : Finset (AugEdge N)) = ∅ := by ext v; simp
@[simp] lemma augOutsideVertices_union {N : ℕ} (A : Finset (Fin N)) (H₁ H₂ : Finset (AugEdge N)) :
    augOutsideVertices A (H₁ ∪ H₂) = augOutsideVertices A H₁ ∪ augOutsideVertices A H₂ := by
  ext v; simp
lemma augOutsideVertices_biUnion {N : ℕ} {ι : Type*} (A : Finset (Fin N)) (s : Finset ι)
    (f : ι → Finset (AugEdge N)) :
    augOutsideVertices A (s.biUnion f) = s.biUnion (fun x ↦ augOutsideVertices A (f x)) := by
  ext v; simp [augUsedVertices_biUnion]
/-- Embedding of `OutsideVertex N A` into `Fin (N + 1)` via `Fin.succ`. -/
@[expose] def embedOutsideVertex {N : ℕ} {A : Finset (Fin N)} : OutsideVertex N A ↪ Fin (N + 1) :=
  ⟨fun v ↦ Fin.succ v.1, fun _ _ h ↦ Subtype.ext (Fin.succ_injective N h)⟩
@[simp] lemma embedOutsideVertex_apply {N : ℕ} {A : Finset (Fin N)} (v : OutsideVertex N A) :
    embedOutsideVertex v = Fin.succ v.1 := by unfold embedOutsideVertex; rfl
lemma map_succ_augOutsideVertices {N : ℕ} (A : Finset (Fin N)) (H : Finset (AugEdge N)) :
    (augOutsideVertices A H).map embedOutsideVertex = augUsedVertices H ∩ outsideSet A := by
  ext u; cases u using Fin.cases with
  | zero => simp
  | succ i =>
    simp only [Finset.mem_map, embedOutsideVertex_apply, mem_augOutsideVertices_iff, Fin.succ_inj,
      Subtype.exists, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter,
      succ_mem_outsideSet_iff]
    exact ⟨fun ⟨_, hi, hu, rfl⟩ ↦ ⟨hu, hi⟩, fun ⟨hu, hi⟩ ↦ ⟨i, hi, hu, rfl⟩⟩
lemma card_augOutsideVertices {N : ℕ} (A : Finset (Fin N)) (H : Finset (AugEdge N)) :
    (augOutsideVertices A H).card = (augUsedVertices H ∩ outsideSet A).card := by
  rw [← map_succ_augOutsideVertices A H, Finset.card_map]
lemma augOutsideVertices_nonempty_iff {N : ℕ} (A : Finset (Fin N)) (H : Finset (AugEdge N)) :
    (augOutsideVertices A H).Nonempty ↔ (augUsedVertices H ∩ outsideSet A).Nonempty := by
  rw [← map_succ_augOutsideVertices A H, Finset.map_nonempty]
lemma augOutsideVertices_eq_empty_iff {N : ℕ} (A : Finset (Fin N)) (H : Finset (AugEdge N)) :
    augOutsideVertices A H = ∅ ↔ augUsedVertices H ∩ outsideSet A = ∅ := by
  rw [← map_succ_augOutsideVertices A H, Finset.map_eq_empty]
@[simp] lemma augOutsideVertices_augmentSKGraph {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (A : Finset (Fin N)) (Γ : Finset (Interaction M N)) :
    augOutsideVertices A (augmentSKGraph hM Γ) = outsideUsedVertices A Γ := by
  ext v; simp [succ_mem_augUsedVertices_augmentSKGraph_iff hM]
/-- Outside color set $C_\chi(H) = \chi(V(H) \cap A^c)$ of an augmented edge set $H$. -/
def augColorSet {N : ℕ} (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    (H : Finset (AugEdge N)) : Finset (Fin (2 * L)) := (augOutsideVertices A H).image χ
lemma augColorSet_def {N : ℕ} (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    (H : Finset (AugEdge N)) : augColorSet A χ H = (augOutsideVertices A H).image χ := by
  unfold augColorSet; rfl
@[simp] lemma augColorSet_empty {N : ℕ} (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L) :
    augColorSet A χ ∅ = ∅ := by simp [augColorSet_def]
@[simp] lemma augColorSet_union {N : ℕ} (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    (H₁ H₂ : Finset (AugEdge N)) :
    augColorSet A χ (H₁ ∪ H₂) = augColorSet A χ H₁ ∪ augColorSet A χ H₂ := by
  simp [augColorSet_def, Finset.image_union]
lemma augColorSet_biUnion {N : ℕ} {ι : Type*} (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    (s : Finset ι) (f : ι → Finset (AugEdge N)) :
    augColorSet A χ (s.biUnion f) = s.biUnion (fun x ↦ augColorSet A χ (f x)) := by
  simp [augColorSet_def, augOutsideVertices_biUnion, Finset.biUnion_image]
@[simp] lemma augColorSet_augmentSKGraph {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L) (Γ : Finset (Interaction M N)) :
    augColorSet A χ (augmentSKGraph hM Γ) = (outsideUsedVertices A Γ).image χ := by
  simp [augColorSet_def, augOutsideVertices_augmentSKGraph hM]
/-- Predicate asserting that an augmented edge set $H$ has distinct colors on $V(H) \cap A^c$. -/
def IsColorfulAugGraph {N : ℕ} (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    (H : Finset (AugEdge N)) : Prop := ((augOutsideVertices A H : Set (OutsideVertex N A))).InjOn χ
@[simp] lemma isColorfulAugGraph_iff {N : ℕ} (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    (H : Finset (AugEdge N)) :
    IsColorfulAugGraph A χ H ↔ ((augOutsideVertices A H : Set (OutsideVertex N A))).InjOn χ := by
  unfold IsColorfulAugGraph; rfl
lemma isColorfulAugGraph_augmentSKGraph_iff {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L) (Γ : Finset (Interaction M N)) :
    IsColorfulAugGraph A χ (augmentSKGraph hM Γ) ↔ IsColorfulGraph A χ Γ := by
  simp [augOutsideVertices_augmentSKGraph hM]
/-- Edge-weight product $\prod_{e \in H} \omega_e$ of an augmented edge set $H$. -/
noncomputable def augPieceWeight {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (H : Finset (AugEdge N)) : ℝ := ∏ e ∈ H, augEdgeWeight hM h ω e
lemma augPieceWeight_def {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (H : Finset (AugEdge N)) :
    augPieceWeight hM h ω H = ∏ e ∈ H, augEdgeWeight hM h ω e := by
  unfold augPieceWeight; rfl
@[simp] lemma augPieceWeight_empty {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) : augPieceWeight hM h ω ∅ = 1 := by simp [augPieceWeight_def]
lemma augPieceWeight_union_of_disjoint {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) {H₁ H₂ : Finset (AugEdge N)} (hd : Disjoint H₁ H₂) :
    augPieceWeight hM h ω (H₁ ∪ H₂) = augPieceWeight hM h ω H₁ * augPieceWeight hM h ω H₂ := by
  simp [augPieceWeight_def, Finset.prod_union hd]
lemma augPieceWeight_biUnion_of_pairwiseDisjoint {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (h : ℝ) (ω : Interaction M N → ℝ) {ι : Type*} {s : Finset ι} {f : ι → Finset (AugEdge N)}
    (hd : (s : Set ι).PairwiseDisjoint f) :
    augPieceWeight hM h ω (s.biUnion f) = ∏ x ∈ s, augPieceWeight hM h ω (f x) := by
  simp [augPieceWeight_def, Finset.prod_biUnion hd]

end ColorfulGraphs

section PathAndCycleTables

/-- Dynamic programming path sum $P_a(S, j)$ from $a \in A^+$ to $j \in A^c$ across color set $S$.
-/
noncomputable def skPathTable {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    (a : enlargedSet A) (S : Finset (Fin (2 * L))) (j : OutsideVertex N A) : ℝ :=
  if χ j ∈ S then
    if S.card = 1 then augPairWeight hM h ω a.1 (Fin.succ j.1)
    else ∑ i ∈ Finset.univ.filter (fun i : OutsideVertex N A ↦ χ i ∈ S.erase (χ j)),
      skPathTable hM h ω A χ a (S.erase (χ j)) i *
        augPairWeight hM h ω (Fin.succ i.1) (Fin.succ j.1)
  else 0
termination_by S.card
decreasing_by rename_i hmem _; exact Finset.card_erase_lt_of_mem hmem
lemma skPathTable_of_notMem {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    (a : enlargedSet A) {S : Finset (Fin (2 * L))} {j : OutsideVertex N A} (hj : χ j ∉ S) :
    skPathTable hM h ω A χ a S j = 0 := by
  rw [skPathTable]; simp [hj]
lemma skPathTable_of_card_eq_one {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    (a : enlargedSet A) {S : Finset (Fin (2 * L))} (hS : S.card = 1) (j : OutsideVertex N A) :
    skPathTable hM h ω A χ a S j =
      if χ j ∈ S then augPairWeight hM h ω a.1 (Fin.succ j.1) else 0 := by
  rw [skPathTable]; by_cases hmem : χ j ∈ S <;> simp [hmem, hS]
lemma skPathTable_of_two_le {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    (a : enlargedSet A) {S : Finset (Fin (2 * L))} (hS : 2 ≤ S.card) {j : OutsideVertex N A}
    (hj : χ j ∈ S) : skPathTable hM h ω A χ a S j =
      ∑ i ∈ Finset.univ.filter (fun i : OutsideVertex N A ↦ χ i ∈ S.erase (χ j)),
        skPathTable hM h ω A χ a (S.erase (χ j)) i *
          augPairWeight hM h ω (Fin.succ i.1) (Fin.succ j.1) := by
  rw [skPathTable]; simp [hj, show S.card ≠ 1 by omega]
/-- Dynamic programming outside-walk sum $P_r^\circ(S, j)$ from $r \in A^c$ to $j \in A^c$. -/
noncomputable def skCyclePathTable {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    (r : OutsideVertex N A) (S : Finset (Fin (2 * L))) (j : OutsideVertex N A) : ℝ :=
  if S.card = 0 then 0
  else if S.card = 1 then if S = {χ r} ∧ j = r then 1 else 0
  else if χ r ∈ S ∧ χ j ∈ S.erase (χ r) then
    ∑ i ∈ Finset.univ.filter (fun i : OutsideVertex N A ↦ χ i ∈ S.erase (χ j)),
      skCyclePathTable hM h ω A χ r (S.erase (χ j)) i *
        augPairWeight hM h ω (Fin.succ i.1) (Fin.succ j.1)
  else 0
termination_by S.card
decreasing_by rename_i _ _ hmem; exact Finset.card_erase_lt_of_mem (Finset.mem_of_mem_erase hmem.2)
lemma skCyclePathTable_of_card_eq_zero {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    (r : OutsideVertex N A) {S : Finset (Fin (2 * L))} (hS : S.card = 0) (j : OutsideVertex N A) :
    skCyclePathTable hM h ω A χ r S j = 0 := by rw [skCyclePathTable]; simp [hS]
lemma skCyclePathTable_of_card_eq_one {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    (r : OutsideVertex N A) {S : Finset (Fin (2 * L))} (hS : S.card = 1) (j : OutsideVertex N A) :
    skCyclePathTable hM h ω A χ r S j = if S = {χ r} ∧ j = r then 1 else 0 := by
  rw [skCyclePathTable]; simp [hS]
lemma skCyclePathTable_of_two_le {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    (r : OutsideVertex N A) {S : Finset (Fin (2 * L))} (hS : 2 ≤ S.card) (j : OutsideVertex N A) :
    skCyclePathTable hM h ω A χ r S j = if χ r ∈ S ∧ χ j ∈ S.erase (χ r) then
      ∑ i ∈ Finset.univ.filter (fun i : OutsideVertex N A ↦ χ i ∈ S.erase (χ j)),
        skCyclePathTable hM h ω A χ r (S.erase (χ j)) i *
          augPairWeight hM h ω (Fin.succ i.1) (Fin.succ j.1) else 0 := by
  rw [skCyclePathTable]; simp [show S.card ≠ 0 by omega, show S.card ≠ 1 by omega]
/-- Simple $(s + 1)$-vertex walks in $A^c$ ending at $j$ whose vertex colors biject onto $S$. -/
noncomputable def skOutsideTailWalks {N : ℕ} (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    (s : ℕ) (S : Finset (Fin (2 * L))) (j : OutsideVertex N A) :
    Finset (Fin (s + 1) → OutsideVertex N A) := by
  classical exact Finset.univ.filter fun u ↦
    Function.Injective u ∧ u (Fin.last s) = j ∧ Finset.univ.image (χ ∘ u) = S
@[simp] lemma mem_skOutsideTailWalks_iff {N : ℕ} (A : Finset (Fin N)) {L : ℕ}
    (χ : SKColoring N A L) (s : ℕ) (S : Finset (Fin (2 * L))) (j : OutsideVertex N A)
    (u : Fin (s + 1) → OutsideVertex N A) :
    u ∈ skOutsideTailWalks A χ s S j ↔
      Function.Injective u ∧ u (Fin.last s) = j ∧ Finset.univ.image (χ ∘ u) = S := by
  unfold skOutsideTailWalks; classical simp
/-- Simple $(s + 1)$-vertex walks in $A^c$ from $r$ to $j$ whose vertex colors biject onto $S$. -/
noncomputable def skOutsideWalks {N : ℕ} (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    (s : ℕ) (r : OutsideVertex N A) (S : Finset (Fin (2 * L))) (j : OutsideVertex N A) :
    Finset (Fin (s + 1) → OutsideVertex N A) := by
  classical exact (skOutsideTailWalks A χ s S j).filter fun u ↦ u 0 = r
@[simp] lemma mem_skOutsideWalks_iff {N : ℕ} (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L)
    (s : ℕ) (r : OutsideVertex N A) (S : Finset (Fin (2 * L))) (j : OutsideVertex N A)
    (u : Fin (s + 1) → OutsideVertex N A) :
    u ∈ skOutsideWalks A χ s r S j ↔
      Function.Injective u ∧ u 0 = r ∧ u (Fin.last s) = j ∧ Finset.univ.image (χ ∘ u) = S := by
  unfold skOutsideWalks; classical simp only [Finset.mem_filter, mem_skOutsideTailWalks_iff]; tauto
/-- Internal edge-weight product along an outside walk $u : \mathrm{Fin}\,(s + 1) \to A^c$. -/
noncomputable def skOutsideWalkWeight {M : MixedSpinOrders} (hM : M.IsSK) {N s : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) {A : Finset (Fin N)} (u : Fin (s + 1) → OutsideVertex N A) : ℝ :=
  ∏ t : Fin s, augPairWeight hM h ω (Fin.succ (u t.castSucc).1) (Fin.succ (u t.succ).1)
/-- Edge-weight product of the walk starting at $a \in A^+$ followed by $u$ in $A^c$. -/
noncomputable def skOutsidePathWalkWeight {M : MixedSpinOrders} (hM : M.IsSK) {N s : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) {A : Finset (Fin N)} (a : enlargedSet A)
    (u : Fin (s + 1) → OutsideVertex N A) : ℝ :=
  augPairWeight hM h ω a.1 (Fin.succ (u 0).1) * skOutsideWalkWeight hM h ω u
lemma skOutsideWalkWeight_def {M : MixedSpinOrders} (hM : M.IsSK) {N s : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) {A : Finset (Fin N)} (u : Fin (s + 1) → OutsideVertex N A) :
    skOutsideWalkWeight hM h ω u =
      ∏ t : Fin s, augPairWeight hM h ω (Fin.succ (u t.castSucc).1) (Fin.succ (u t.succ).1) := by
  unfold skOutsideWalkWeight; rfl
lemma skOutsidePathWalkWeight_def {M : MixedSpinOrders} (hM : M.IsSK) {N s : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) {A : Finset (Fin N)} (a : enlargedSet A)
    (u : Fin (s + 1) → OutsideVertex N A) :
    skOutsidePathWalkWeight hM h ω a u =
      augPairWeight hM h ω a.1 (Fin.succ (u 0).1) * skOutsideWalkWeight hM h ω u := by
  unfold skOutsidePathWalkWeight; rfl
private def snocWalkFn {α : Type*} {n : ℕ} (j : α) (u : Fin n → α) (k : Fin (n + 1)) : α :=
  if hk : k.1 < n then u ⟨k.1, hk⟩ else j
private lemma snocWalkFn_injective {α : Type*} {n : ℕ} (j : α) :
    Function.Injective (snocWalkFn j : (Fin n → α) → Fin (n + 1) → α) :=
  fun _ _ h ↦ funext fun t ↦ by simpa [snocWalkFn, t.isLt] using congrFun h t.castSucc
private def snocWalkEmb {α : Type*} {n : ℕ} (j : α) : (Fin n → α) ↪ (Fin (n + 1) → α) :=
  ⟨snocWalkFn j, snocWalkFn_injective j⟩
@[simp] private lemma snocWalkEmb_castSucc {α : Type*} {n : ℕ} (j : α) (u : Fin n → α)
    (t : Fin n) : snocWalkEmb j u t.castSucc = u t := by simp [snocWalkEmb, snocWalkFn]
@[simp] private lemma snocWalkEmb_zero {α : Type*} {n : ℕ} (j : α) (u : Fin (n + 1) → α) :
    snocWalkEmb j u 0 = u 0 := snocWalkEmb_castSucc j u 0
@[simp] private lemma snocWalkEmb_last {α : Type*} {n : ℕ} (j : α) (u : Fin n → α) :
    snocWalkEmb j u (Fin.last n) = j := by simp [snocWalkEmb, snocWalkFn]
private lemma snocWalkEmb_init {α : Type*} {n : ℕ} (u : Fin (n + 1) → α) :
    snocWalkEmb (u (Fin.last n)) (Fin.init u) = u :=
  funext fun k ↦ Fin.lastCases (by simp [snocWalkEmb, snocWalkFn])
    (fun t ↦ by simp [snocWalkEmb, snocWalkFn, Fin.init]) k
private lemma image_univ_fin_succ {β : Type*} [DecidableEq β] {n : ℕ} (f : Fin (n + 1) → β) :
    Finset.univ.image f = insert (f (Fin.last n)) (Finset.univ.image (f ∘ Fin.castSucc)) := by
  ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Function.comp_apply]
  exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ Fin.lastCases (Or.inl rfl) (fun t ↦ Or.inr ⟨t, rfl⟩) k,
    fun h ↦ h.elim (fun hy ↦ ⟨Fin.last n, hy.symm⟩) fun ⟨t, ht⟩ ↦ ⟨t.castSucc, ht⟩⟩
private lemma injective_of_card_image_univ {α : Type*} [DecidableEq α] {n : ℕ} {f : Fin n → α}
    {S : Finset α} (himg : Finset.univ.image f = S) (hS : S.card = n) : Function.Injective f := by
  have hinj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).InjOn f :=
    Finset.injOn_of_card_image_eq (by rw [himg, hS, Finset.card_univ, Fintype.card_fin])
  exact fun x y hxy ↦ hinj (by simp) (by simp) hxy
private lemma snoc_mem_skOutsideTailWalks_iff {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    {χ : SKColoring N A L} {s : ℕ} {S : Finset (Fin (2 * L))} (hS : S.card = s + 2)
    {j : OutsideVertex N A} (hj : χ j ∈ S) (u' : Fin (s + 1) → OutsideVertex N A)
    (i : OutsideVertex N A) (hi : u' (Fin.last s) = i) :
    snocWalkEmb j u' ∈ skOutsideTailWalks A χ (s + 1) S j ↔
      u' ∈ skOutsideTailWalks A χ s (S.erase (χ j)) i := by
  rw [mem_skOutsideTailWalks_iff, mem_skOutsideTailWalks_iff]
  have hcomp : (χ ∘ snocWalkEmb j u') ∘ Fin.castSucc = χ ∘ u' := by ext t; simp
  have himg_snoc : Finset.univ.image (χ ∘ snocWalkEmb j u') =
      insert (χ j) (Finset.univ.image (χ ∘ u')) := by rw [image_univ_fin_succ, hcomp]; simp
  refine ⟨fun ⟨_, _, himg⟩ ↦ ?_, fun ⟨_, _, himg'⟩ ↦ ?_⟩
  · have hnot : χ j ∉ Finset.univ.image (χ ∘ u') := fun hmem ↦ by
      have hle : (Finset.univ.image (χ ∘ u')).card ≤ s + 1 := Finset.card_image_le.trans (by simp)
      rw [← Finset.insert_eq_of_mem hmem, ← himg_snoc, himg] at hle; omega
    have himg' : Finset.univ.image (χ ∘ u') = S.erase (χ j) := by
      rw [← himg, himg_snoc, Finset.erase_insert hnot]
    have hinj := injective_of_card_image_univ himg' (by rw [Finset.card_erase_of_mem hj, hS]; rfl)
    exact ⟨fun x y hxy ↦ hinj (congrArg χ hxy), hi, himg'⟩
  · have himg : Finset.univ.image (χ ∘ snocWalkEmb j u') = S := by
      rw [himg_snoc, himg', Finset.insert_erase hj]
    have hinj := injective_of_card_image_univ himg hS
    exact ⟨fun x y hxy ↦ hinj (congrArg χ hxy), snocWalkEmb_last j u', himg⟩
private lemma skOutsideTailWalks_snoc_biUnion {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    {χ : SKColoring N A L} {s : ℕ} {S : Finset (Fin (2 * L))} (hS : S.card = s + 2)
    {j : OutsideVertex N A} (hj : χ j ∈ S) :
    skOutsideTailWalks A χ (s + 1) S j =
      (Finset.univ.filter fun i : OutsideVertex N A ↦ χ i ∈ S.erase (χ j)).biUnion fun i ↦
        (skOutsideTailWalks A χ s (S.erase (χ j)) i).map (snocWalkEmb j) := by
  ext u; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_map]
  refine ⟨fun hu ↦ ?_, fun ⟨i, _, u', hu', heq⟩ ↦ heq ▸ (snoc_mem_skOutsideTailWalks_iff hS hj u' i
    ((mem_skOutsideTailWalks_iff A χ s _ i u').mp hu').2.1).mpr hu'⟩
  have hlast := ((mem_skOutsideTailWalks_iff A χ (s + 1) S j u).mp hu).2.1
  have hsnoc : snocWalkEmb j (Fin.init u) = u := by simpa [hlast] using snocWalkEmb_init u
  have hu' := (snoc_mem_skOutsideTailWalks_iff hS hj (Fin.init u) _ rfl).mp (hsnoc.symm ▸ hu)
  have himg' := ((mem_skOutsideTailWalks_iff A χ s _ _ (Fin.init u)).mp hu').2.2
  exact ⟨_, himg' ▸ Finset.mem_image_of_mem (χ ∘ Fin.init u) (Finset.mem_univ (Fin.last s)),
    Fin.init u, hu', hsnoc⟩
private lemma skOutsideTailWalks_snoc_disjoint {N : ℕ} {A : Finset (Fin N)} {L : ℕ}
    {χ : SKColoring N A L} {s : ℕ} {S : Finset (Fin (2 * L))} {j : OutsideVertex N A}
    {f : OutsideVertex N A → Finset (Fin (s + 1) → OutsideVertex N A)}
    (hf : ∀ i, f i ⊆ skOutsideTailWalks A χ s (S.erase (χ j)) i) :
    ((Finset.univ.filter fun i : OutsideVertex N A ↦ χ i ∈ S.erase (χ j)) :
      Set (OutsideVertex N A)).PairwiseDisjoint fun i ↦ (f i).map (snocWalkEmb j) := by
  intro i₁ _ i₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro u hu₁ hu₂
  obtain ⟨u₁, hu₁_m, rfl⟩ := Finset.mem_map.mp hu₁; obtain ⟨u₂, hu₂_m, heq⟩ := Finset.mem_map.mp hu₂
  obtain rfl := (snocWalkEmb j).injective heq
  exact hne (((mem_skOutsideTailWalks_iff A χ s _ i₁ u₂).mp (hf i₁ hu₁_m)).2.1.symm.trans
    ((mem_skOutsideTailWalks_iff A χ s _ i₂ u₂).mp (hf i₂ hu₂_m)).2.1)
private lemma skOutsideWalkWeight_snoc {M : MixedSpinOrders} (hM : M.IsSK) {N s : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) {A : Finset (Fin N)} (u' : Fin (s + 1) → OutsideVertex N A)
    (j : OutsideVertex N A) : skOutsideWalkWeight hM h ω (snocWalkEmb j u') =
      skOutsideWalkWeight hM h ω u' *
        augPairWeight hM h ω (Fin.succ (u' (Fin.last s)).1) (Fin.succ j.1) := by
  unfold skOutsideWalkWeight; rw [Fin.prod_univ_castSucc]; congr 1
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hc : (t.castSucc).castSucc = (t.castSucc : Fin (s + 1)).castSucc := rfl
    have hs : (t.castSucc).succ = (t.succ : Fin (s + 1)).castSucc := by ext; simp
    rw [hc, hs, snocWalkEmb_castSucc, snocWalkEmb_castSucc]
  · have hs : (Fin.last s).succ = Fin.last (s + 1) := by ext; simp
    rw [snocWalkEmb_castSucc, hs, snocWalkEmb_last]
/-- The dynamic programming entry $P_a(S, j)$ equals the sum of simple-walk weights from $a \in
A^+$ to $j \in A^c$ with outside vertex colors bijecting onto $S$. -/
theorem skPathTable_eq_walk_sum {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L) (s : ℕ)
    {S : Finset (Fin (2 * L))} (hS : S.card = s + 1) (a : enlargedSet A) (j : OutsideVertex N A) :
    skPathTable hM h ω A χ a S j =
      ∑ u ∈ skOutsideTailWalks A χ s S j, skOutsidePathWalkWeight hM h ω a u := by
  classical
  induction s generalizing S j with
  | zero =>
    rw [skPathTable_of_card_eq_one hM h ω A χ a hS j]; by_cases hj : χ j ∈ S
    · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hS; obtain rfl := Finset.mem_singleton.mp hj
      have hset : skOutsideTailWalks A χ 0 {χ j} j = {fun _ ↦ j} := by
        ext u; rw [mem_skOutsideTailWalks_iff, Finset.mem_singleton]
        exact ⟨fun ⟨_, hlast, _⟩ ↦ funext fun t ↦ by fin_cases t; exact hlast,
          fun hu ↦ hu ▸ ⟨fun x y _ ↦ by fin_cases x; fin_cases y; rfl, rfl, by ext c; simp⟩⟩
      simp [hset, skOutsidePathWalkWeight, skOutsideWalkWeight]
    · simp only [hj, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun u hu ↦ ?_
      obtain ⟨_, rfl, himg⟩ := (mem_skOutsideTailWalks_iff A χ 0 S _ u).mp hu
      exact absurd (himg ▸ Finset.mem_image_of_mem (χ ∘ u) (Finset.mem_univ (Fin.last 0))) hj
  | succ s ih =>
    by_cases hj : χ j ∈ S
    · rw [skPathTable_of_two_le hM h ω A χ a (by omega) hj, skOutsideTailWalks_snoc_biUnion hS hj,
        Finset.sum_biUnion (skOutsideTailWalks_snoc_disjoint fun _ ↦ Subset.rfl)]
      have hcard' : (S.erase (χ j)).card = s + 1 := by rw [Finset.card_erase_of_mem hj, hS]; rfl
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ih hcard' i, Finset.sum_mul, Finset.sum_map]; refine Finset.sum_congr rfl fun u' hu' ↦ ?_
      have hi := ((mem_skOutsideTailWalks_iff A χ s (S.erase (χ j)) i u').mp hu').2.1
      dsimp only [skOutsidePathWalkWeight]
      rw [snocWalkEmb_zero, skOutsideWalkWeight_snoc, hi, mul_assoc]
    · rw [skPathTable_of_notMem hM h ω A χ a hj, Finset.sum_eq_zero]; intro u hu
      obtain ⟨_, rfl, himg⟩ := (mem_skOutsideTailWalks_iff A χ (s + 1) S _ u).mp hu
      exact absurd (himg ▸ Finset.mem_image_of_mem (χ ∘ u) (Finset.mem_univ (Fin.last (s + 1)))) hj
/-- The dynamic programming entry $P_r^\circ(S, j)$ equals the sum of simple-walk weights in $A^c$
from $r$ to $j$ with vertex colors bijecting onto $S$. -/
theorem skCyclePathTable_eq_walk_sum {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (A : Finset (Fin N)) {L : ℕ} (χ : SKColoring N A L) (s : ℕ)
    {S : Finset (Fin (2 * L))} (hS : S.card = s + 1) (r j : OutsideVertex N A) :
    skCyclePathTable hM h ω A χ r S j =
      ∑ u ∈ skOutsideWalks A χ s r S j, skOutsideWalkWeight hM h ω u := by
  classical
  induction s generalizing S j with
  | zero =>
    rw [skCyclePathTable_of_card_eq_one hM h ω A χ r hS j]; by_cases hcond : S = {χ r} ∧ j = r
    · simp only [hcond, and_self, ↓reduceIte]
      have hset : skOutsideWalks A χ 0 r {χ r} r = {fun _ ↦ r} := by
        ext u; rw [mem_skOutsideWalks_iff, Finset.mem_singleton]
        exact ⟨fun ⟨_, h0, _, _⟩ ↦ funext fun t ↦ by fin_cases t; exact h0,
          fun hu ↦ hu ▸ ⟨fun x y _ ↦ by fin_cases x; fin_cases y; rfl, rfl, rfl, by ext c; simp⟩⟩
      simp [hset, skOutsideWalkWeight]
    · simp only [hcond, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun u hu ↦ ?_
      obtain ⟨_, h0, hlast, himg⟩ := (mem_skOutsideWalks_iff A χ 0 r S j u).mp hu
      have hSr : S = {χ r} := by
        rw [← himg]; ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and,
          Function.comp_apply, Finset.mem_singleton]
        exact ⟨fun ⟨t, ht⟩ ↦ by fin_cases t; exact ht.symm.trans (congrArg χ h0),
          fun hc ↦ ⟨0, by rw [h0, hc]⟩⟩
      exact absurd ⟨hSr, hlast.symm.trans h0⟩ hcond
  | succ s ih =>
    rw [skCyclePathTable_of_two_le hM h ω A χ r (by omega) j]
    by_cases hcond : χ r ∈ S ∧ χ j ∈ S.erase (χ r)
    · simp only [hcond, and_self, ↓reduceIte]
      have hj : χ j ∈ S := Finset.mem_of_mem_erase hcond.2
      have hcard' : (S.erase (χ j)).card = s + 1 := by rw [Finset.card_erase_of_mem hj, hS]; rfl
      have hpart : skOutsideWalks A χ (s + 1) r S j = (Finset.univ.filter fun i : OutsideVertex N A
        ↦ χ i ∈ S.erase (χ j)).biUnion fun i ↦ (skOutsideWalks A χ s r (S.erase (χ j)) i).map
        (snocWalkEmb j) := by
        unfold skOutsideWalks; rw [skOutsideTailWalks_snoc_biUnion hS hj, Finset.filter_biUnion]
        refine Finset.biUnion_congr rfl fun i _ ↦ ?_
        ext u; simp only [Finset.mem_filter, Finset.mem_map]
        exact ⟨fun ⟨⟨u', hu', hsn⟩, h0⟩ ↦ ⟨u', ⟨hu', by simpa [← hsn] using h0⟩, hsn⟩,
          fun ⟨u', ⟨hu', h0⟩, hsn⟩ ↦ ⟨⟨u', hu', hsn⟩, by simpa [← hsn] using h0⟩⟩
      rw [hpart, Finset.sum_biUnion (skOutsideTailWalks_snoc_disjoint
        (f := fun i ↦ skOutsideWalks A χ s r (S.erase (χ j)) i)
        fun i ↦ by unfold skOutsideWalks; exact filter_subset _ _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ih hcard' i, Finset.sum_mul, Finset.sum_map]; exact Finset.sum_congr rfl fun u' hu' ↦ by
        rw [← ((mem_skOutsideWalks_iff A χ s r _ i u').mp hu').2.2.1, ← skOutsideWalkWeight_snoc]
    · simp only [hcond, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun u hu ↦ ?_
      obtain ⟨_, h0, hlast, himg⟩ := (mem_skOutsideWalks_iff A χ (s + 1) r S j u).mp hu
      have hinj := injective_of_card_image_univ himg hS
      have hcr : χ r ∈ S := himg ▸ h0 ▸ Finset.mem_image_of_mem (χ ∘ u) (Finset.mem_univ 0)
      have hcj : χ j ∈ S :=
        himg ▸ hlast ▸ Finset.mem_image_of_mem (χ ∘ u) (Finset.mem_univ (Fin.last (s + 1)))
      have hne : χ j ≠ χ r := fun heq ↦ Fin.ne_of_val_ne
        (by simp : (Fin.last (s + 1) : ℕ) ≠ (0 : Fin (s + 2)))
        (hinj (by rwa [← hlast, ← h0] at heq))
      exact absurd ⟨hcr, Finset.mem_erase.mpr ⟨hne, hcj⟩⟩ hcond

end PathAndCycleTables


end Papers.arxiv_2610_37630
