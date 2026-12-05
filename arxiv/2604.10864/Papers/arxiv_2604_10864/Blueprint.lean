module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Shapiro, "A linear upper bound on
   zero-sum Ramsey numbers of $d$-degenerate graphs in $\mathbb{Z}_p$", arXiv:2604.10864,
   https://arxiv.org/abs/2604.10864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10864.Defs
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.Rat.Init

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blueprint Independent-Set Extraction and Degenerate Embedding (`arXiv:2604.10864`)

This module formalizes the two core structural graph lemmas and the forest-embedding remark from
Andrey Shapiro's paper *"A linear upper bound on zero-sum Ramsey numbers of $d$-degenerate graphs
in $\mathbb{Z}_p$"* (`arXiv:2604.10864`, `main.tex`):

1. **Blueprint extraction** (`\ref{blueprint_extraction}`, lines 309–314): any finite
   $d$-degenerate graph $G$ with $m$ edges contains an independent set $J$ of vertices with
   $1 \le d_G(v) \le 2d$ satisfying $m \le d(d+1)^2 |J|$ (and $m / (d(d+1)^2) \le |J|$ in
   $\mathbb{Q}$ when $1 \le d$).
2. **Repaired degenerate graph embedding** (`\ref{lem:mono}`, lines 352–363): any finite
   $d$-degenerate graph $G$ embeds into a finite host graph $H$ whenever joint neighborhoods satisfy
   $|N_H(Y)| \ge |V(G)| - |Y|$ for all $|Y| \le d$, as well as the repaired $|Y| = d$ formulation
   under $d = 0 \lor (d = 1 \land W \ne \emptyset) \lor (d < |V| \land d \le |W|)$, together with
   the $d = 1$ forest-embedding specialization (Remark, lines 357–359).

## Main declarations

- `Papers.arxiv_2604_10864.exists_isIndepSet_degree_le_of_isDegenerate`
- `Papers.arxiv_2604_10864.exists_isIndepSet_rat_div_le_of_isDegenerate`
- `Papers.arxiv_2604_10864.exists_copy_of_isDegenerate_of_card_le_jointNeighbor`
- `Papers.arxiv_2604_10864.exists_copy_of_isDegenerate_of_card_eq_jointNeighbor`
- `Papers.arxiv_2604_10864.exists_copy_of_isAcyclic_of_minDegree`

## Source correspondence

- `main.tex` (`arXiv:2604.10864`):
  - Section 2.2, Lemma 2.2 `\ref{blueprint_extraction}` (lines 309–314):
    `exists_isIndepSet_degree_le_of_isDegenerate`,
    `exists_isIndepSet_rat_div_le_of_isDegenerate`.
  - Section 3.1, Lemma 3.1 `\ref{lem:mono}` (lines 352–355, repaired):
    `exists_copy_of_isDegenerate_of_card_le_jointNeighbor`,
    `exists_copy_of_isDegenerate_of_card_eq_jointNeighbor`.
  - Section 3.1, Remark 3.2 (lines 357–359): `exists_copy_of_isAcyclic_of_minDegree`.

## Formalization Notes

Lemma 3.1 (`\ref{lem:mono}`, `main.tex` lines 352–355) requires either the joint-neighborhood
condition for all $|Y| \le d$ or the boundary condition $d = 0 \lor (d = 1 \land V(H) \ne \emptyset)
\lor (d < |V(G)| \land d \le |V(H)|)$ excluding $d = |V(G)|$. See
`Papers/arxiv_2604_10864/Errata.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2604_10864

open SimpleGraph
open scoped Finset

/-! ### Blueprint Independent-Set Extraction -/

section BlueprintExtraction

private lemma card_earlierNeighborFinset_add_card_forwardNeighborFinset
    {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (ord : Fin n ≃ V) (i : Fin n) [Fintype (G.neighborSet (ord i))] :
    #(G.earlierNeighborFinset ord i) + #(forwardNeighborFinset G ord i) = G.degree (ord i) := by
  classical
  have hdisj : Disjoint (G.earlierNeighborFinset ord i) (forwardNeighborFinset G ord i) := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    exact lt_asymm (mem_earlierNeighborFinset.mp hj₁).1 (mem_forwardNeighborFinset.mp hj₂).1
  have himg : (G.earlierNeighborFinset ord i ∪ forwardNeighborFinset G ord i).image ord =
      G.neighborFinset (ord i) := by
    ext v
    rw [Finset.mem_image, G.mem_neighborFinset]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases Finset.mem_union.mp hj with hj₁ | hj₂
      · exact (mem_earlierNeighborFinset.mp hj₁).2.symm
      · exact (mem_forwardNeighborFinset.mp hj₂).2
    · intro hv
      refine ⟨ord.symm v, Finset.mem_union.mpr ?_, ord.apply_symm_apply v⟩
      have hne : ord.symm v ≠ i := fun heq ↦
        G.loopless.irrefl (ord i) (by simp [← heq] at hv)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact Or.inl (mem_earlierNeighborFinset.mpr ⟨hlt, by simpa using hv.symm⟩)
      · exact Or.inr (mem_forwardNeighborFinset.mpr ⟨hlt, by simpa using hv⟩)
  rw [← G.card_neighborFinset_eq_degree, ← himg, Finset.card_image_of_injective _ ord.injective,
    Finset.card_union_of_disjoint hdisj]

private lemma exists_indep_subset_of_isForwardDegeneracyOrdering
    {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {d n : ℕ} {ord : Fin n ≃ V} (hord : IsForwardDegeneracyOrdering G d ord)
    (A : Finset (Fin n)) :
    ∃ I ⊆ A, G.IsIndepSet ((I.image ord : Finset V) : Set V) ∧ #A ≤ (d + 1) * #I := by
  classical
  suffices h : ∀ (m : ℕ) (B : Finset (Fin n)), #B = m →
      ∃ I ⊆ B, G.IsIndepSet ((I.image ord : Finset V) : Set V) ∧ #B ≤ (d + 1) * #I from
    h (#A) A rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro B hm
    by_cases hBne : B.Nonempty
    · let i₀ : Fin n := B.min' hBne
      have hi₀ : i₀ ∈ B := B.min'_mem hBne
      let B' : Finset (Fin n) := B.filter fun j ↦ j ≠ i₀ ∧ ¬ G.Adj (ord i₀) (ord j)
      have hB'sub : B' ⊆ B := Finset.filter_subset _ _
      have hi₀_not : i₀ ∉ B' := by simp [B']
      have hB'lt : #B' < m := hm ▸ Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hB'sub, fun heq ↦ hi₀_not (heq ▸ hi₀)⟩)
      obtain ⟨I', hI'sub, hI'ind, hI'card⟩ := ih (#B') hB'lt B' rfl
      have hi₀_not_I' : i₀ ∉ I' := fun hmem ↦ hi₀_not (hI'sub hmem)
      refine ⟨insert i₀ I', Finset.insert_subset_iff.mpr ⟨hi₀, hI'sub.trans hB'sub⟩, ?_, ?_⟩
      · rw [Finset.image_insert, Finset.coe_insert, G.isIndepSet_iff]
        intro u hu v hv huv
        simp only [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image] at hu hv
        rcases hu with rfl | ⟨i, hi, rfl⟩ <;> rcases hv with rfl | ⟨j, hj, rfl⟩
        · exact (huv rfl).elim
        · exact (Finset.mem_filter.mp (hI'sub hj)).2.2
        · exact fun hadj ↦ (Finset.mem_filter.mp (hI'sub hi)).2.2 hadj.symm
        · exact (G.isIndepSet_iff.mp hI'ind)
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem ord hi))
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem ord hj)) huv
      · rw [Finset.card_insert_of_notMem hi₀_not_I']
        have hcov : B ⊆ insert i₀ (B' ∪ forwardNeighborFinset G ord i₀) := by
          intro j hj
          rw [Finset.mem_insert, Finset.mem_union]
          by_cases hji : j = i₀
          · exact Or.inl hji
          · by_cases hadj : G.Adj (ord i₀) (ord j)
            · refine Or.inr (Or.inr (mem_forwardNeighborFinset.mpr ⟨?_, hadj⟩))
              exact lt_of_le_of_ne (B.min'_le j hj) (Ne.symm hji)
            · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hj, hji, hadj⟩))
        have hfwd : #(forwardNeighborFinset G ord i₀) ≤ d :=
          isForwardDegeneracyOrdering_iff_card_forwardNeighborFinset_le.mp hord i₀
        calc #B
            ≤ #(insert i₀ (B' ∪ forwardNeighborFinset G ord i₀)) := Finset.card_le_card hcov
          _ ≤ #(B' ∪ forwardNeighborFinset G ord i₀) + 1 := Finset.card_insert_le _ _
          _ ≤ #B' + #(forwardNeighborFinset G ord i₀) + 1 :=
              Nat.add_le_add_right (Finset.card_union_le _ _) 1
          _ ≤ (d + 1) * #I' + d + 1 := by omega
          _ = (d + 1) * (#I' + 1) := by ring
    · have hB : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne
      subst hB
      exact ⟨∅, Finset.Subset.rfl, by simp [IsIndepSet], by simp⟩

/-- **Blueprint independent-set extraction**: every finite `d`-degenerate graph `G` has an
independent set `J` of vertices of degree `1 ≤ G.degree v ≤ 2 * d` such that
`#G.edgeFinset ≤ d * (d + 1) ^ 2 * #J`. -/
theorem exists_isIndepSet_degree_le_of_isDegenerate
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hG : G.IsDegenerate d) :
    ∃ J : Finset V, G.IsIndepSet (J : Set V) ∧
      #G.edgeFinset ≤ d * (d + 1) ^ 2 * #J ∧
      ∀ v ∈ J, 1 ≤ G.degree v ∧ G.degree v ≤ 2 * d := by
  classical
  let S : Finset V := Finset.univ.filter fun v ↦ 0 < G.degree v
  let Sset : Set V := {v : V | 0 < G.degree v}
  let G' : SimpleGraph Sset := G.induce Sset
  have hScoe : (S : Set V) = Sset := by ext v; simp [S, Sset]
  have hG' : G'.IsDegenerate d := by
    change (G.induce Sset).IsDegenerate d
    rw [← hScoe]
    exact isDegenerate_induce_finset hG S
  have hsupp : G.support ⊆ Sset := by
    intro v ⟨w, hw⟩
    exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hw⟩
  have hedge_eq : #G'.edgeFinset = #G.edgeFinset := card_edgeFinset_nonisolated_eq G
  have hedge_le : #G'.edgeFinset ≤ d * Fintype.card Sset := hG'.card_edgeFinset_le
  obtain ⟨ord, hord⟩ := exists_forwardDegeneracyOrdering_fintype hG'
  let V₀ : Finset (Fin (Fintype.card Sset)) :=
    Finset.univ.filter fun i ↦ G'.degree (ord i) ≤ 2 * d
  let Y : Finset (Fin (Fintype.card Sset)) :=
    Finset.univ.filter fun i ↦ ¬ (G'.degree (ord i) ≤ 2 * d)
  have hVY : #V₀ + #Y = Fintype.card Sset := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hY_sum : #Y * (d + 1) ≤ #G'.edgeFinset := by
    have hle_each : ∀ i ∈ Y, d + 1 ≤ #(G'.earlierNeighborFinset ord i) := by
      intro i hi
      have hgt : 2 * d < G'.degree (ord i) := Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2
      have hdeg := card_earlierNeighborFinset_add_card_forwardNeighborFinset G' ord i
      have hfwd : #(forwardNeighborFinset G' ord i) ≤ d :=
        isForwardDegeneracyOrdering_iff_card_forwardNeighborFinset_le.mp hord i
      omega
    calc #Y * (d + 1)
        = ∑ _i ∈ Y, (d + 1) := by simp
      _ ≤ ∑ i ∈ Y, #(G'.earlierNeighborFinset ord i) := Finset.sum_le_sum hle_each
      _ ≤ ∑ i : Fin (Fintype.card Sset), #(G'.earlierNeighborFinset ord i) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = #G'.edgeFinset := (G'.card_edgeFinset_eq_sum_card_earlierNeighborFinset ord).symm
  have hcard_S_le : Fintype.card Sset ≤ (d + 1) * #V₀ := by
    have hmul : #Y * (d + 1) ≤ d * (#V₀ + #Y) := by
      calc #Y * (d + 1)
          ≤ #G'.edgeFinset := hY_sum
        _ ≤ d * Fintype.card Sset := hedge_le
        _ = d * (#V₀ + #Y) := by rw [hVY]
    have hY_le : #Y ≤ d * #V₀ := by
      have h1 : #Y * d + #Y = #Y * (d + 1) := by ring
      have h2 : d * (#V₀ + #Y) = d * #V₀ + #Y * d := by ring
      omega
    calc Fintype.card Sset
        = #V₀ + #Y := hVY.symm
      _ ≤ #V₀ + d * #V₀ := Nat.add_le_add_left hY_le _
      _ = (d + 1) * #V₀ := by ring
  obtain ⟨I, hIV₀, hIind, hIcard⟩ :=
    exists_indep_subset_of_isForwardDegeneracyOrdering hord V₀
  let J : Finset V := I.image fun i ↦ (ord i).1
  have hinj : Function.Injective (fun i ↦ (ord i).1) :=
    Subtype.val_injective.comp ord.injective
  have hJ_card : #J = #I := Finset.card_image_of_injective I hinj
  refine ⟨J, ?_, ?_, ?_⟩
  · rw [G.isIndepSet_iff]
    intro u hu v hv huv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    have hne : ord i ≠ ord j := fun heq ↦ huv (congrArg Subtype.val heq)
    have hnot : ¬ G'.Adj (ord i) (ord j) := (G'.isIndepSet_iff.mp hIind)
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem ord hi))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem ord hj)) hne
    simpa [G'] using hnot
  · calc #G.edgeFinset
        = #G'.edgeFinset := hedge_eq.symm
      _ ≤ d * Fintype.card Sset := hedge_le
      _ ≤ d * ((d + 1) * #V₀) := Nat.mul_le_mul_left d hcard_S_le
      _ ≤ d * ((d + 1) * ((d + 1) * #I)) :=
          Nat.mul_le_mul_left d (Nat.mul_le_mul_left (d + 1) hIcard)
      _ = d * (d + 1) ^ 2 * #J := by rw [hJ_card]; ring
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hvS : 0 < G.degree (ord i).1 := (ord i).2
    have hdeg_le : G'.degree (ord i) ≤ 2 * d := (Finset.mem_filter.mp (hIV₀ hi)).2
    have hdeg_eq : G'.degree (ord i) = G.degree (ord i).1 :=
      G.degree_induce_of_support_subset hsupp (ord i)
    exact ⟨hvS, hdeg_eq ▸ hdeg_le⟩

/-- Rational division form of `exists_isIndepSet_degree_le_of_isDegenerate` when `1 ≤ d`. -/
theorem exists_isIndepSet_rat_div_le_of_isDegenerate
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hG : G.IsDegenerate d) (hd : 1 ≤ d) :
    ∃ J : Finset V, G.IsIndepSet (J : Set V) ∧
      (#G.edgeFinset : ℚ) / (d * (d + 1) ^ 2) ≤ #J ∧
      ∀ v ∈ J, 1 ≤ G.degree v ∧ G.degree v ≤ 2 * d := by
  obtain ⟨J, hJind, hJcard, hJdeg⟩ := exists_isIndepSet_degree_le_of_isDegenerate hG
  refine ⟨J, hJind, ?_, hJdeg⟩
  have hden_pos : (0 : ℚ) < (d : ℚ) * ((d : ℚ) + 1) ^ 2 := by positivity
  rw [div_le_iff₀ hden_pos]
  have hle : (#G.edgeFinset : ℚ) ≤ (#J : ℚ) * ((d : ℚ) * ((d : ℚ) + 1) ^ 2) := by
    have hmul : #G.edgeFinset ≤ #J * (d * (d + 1) ^ 2) := by
      simpa [mul_comm] using hJcard
    exact_mod_cast hmul
  exact hle

end BlueprintExtraction

/-! ### Embedding $d$-Degenerate Graphs via Joint Neighborhoods -/

section DegenerateEmbedding

/-- **Repaired joint-neighborhood embedding lemma**: if `G` is `d`-degenerate and every subset
`Y ⊆ V(H)` of size `#Y ≤ d` has joint neighborhood of size at least `Fintype.card V - #Y`, then
`G ⊑ H`. -/
theorem exists_copy_of_isDegenerate_of_card_le_jointNeighbor
    {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    {d : ℕ} (hG : G.IsDegenerate d)
    (hN : ∀ Y : Finset W, #Y ≤ d → Fintype.card V - #Y ≤ #(jointNeighborFinset H Y)) :
    G ⊑ H := by
  classical
  obtain ⟨ord₀, hord₀⟩ := exists_forwardDegeneracyOrdering_fintype hG
  let ord : Fin (Fintype.card V) ≃ V := Fin.revPerm.trans ord₀
  have hord : G.IsDegeneracyOrdering d ord := by
    rw [← isForwardDegeneracyOrdering_revPerm_iff]
    have htrans : Fin.revPerm.trans ord = ord₀ := by
      ext i; simp [ord, Fin.revPerm]
    rw [htrans]
    exact hord₀
  have hstep : ∀ k (hk : k ≤ Fintype.card V),
      ∃ f : Fin k ↪ W,
        ∀ i j : Fin k,
          G.Adj (ord ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)
                (ord ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) →
          H.Adj (f i) (f j) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Function.Embedding.ofIsEmpty, fun i ↦ i.elim0⟩
    | succ k ih =>
      intro hk
      have hkn : k ≤ Fintype.card V := Nat.le_of_succ_le hk
      obtain ⟨f, hf_adj⟩ := ih hkn
      let kfin : Fin (Fintype.card V) := ⟨k, hk⟩
      let Jk : Finset (Fin k) := Finset.univ.filter fun j ↦
        G.Adj (ord ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩) (ord kfin)
      let Y : Finset W := Jk.image f
      have hJk_le : #Jk ≤ #(G.earlierNeighborFinset ord kfin) := by
        refine Finset.card_le_card_of_injOn (fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩) ?_ ?_
        · intro j hj
          exact mem_earlierNeighborFinset.mpr
            ⟨Fin.mk_lt_mk.mpr j.isLt, (Finset.mem_filter.mp hj).2⟩
        · intro j₁ _ j₂ _ heq
          exact Fin.ext (Fin.mk.inj heq)
      have hYd : #Y ≤ d := calc
        #Y ≤ #Jk := Finset.card_image_le
        _ ≤ #(G.earlierNeighborFinset ord kfin) := hJk_le
        _ ≤ d := isDegeneracyOrdering_iff_card_earlierNeighborFinset_le.mp hord kfin
      have hYk : #Y ≤ k := calc
        #Y ≤ #Jk := Finset.card_image_le
        _ ≤ #(Finset.univ : Finset (Fin k)) := Finset.card_le_univ _
        _ = k := by simp
      have hNY : Fintype.card V - #Y ≤ #(jointNeighborFinset H Y) := hN Y hYd
      let Sused : Finset W := Finset.univ.image f
      have hSused_card : #Sused = k := by
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
      have hYSused : Y ⊆ Sused := Finset.image_subset_image (Finset.subset_univ _)
      have hinter_le : #(Sused ∩ jointNeighborFinset H Y) ≤ k - #Y := by
        have hsub : Sused ∩ jointNeighborFinset H Y ⊆ Sused \ Y := by
          intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hwS, hwN⟩
          exact Finset.mem_sdiff.mpr ⟨hwS, fun hwY ↦
            Finset.disjoint_left.mp (disjoint_jointNeighborFinset H Y) hwY hwN⟩
        calc #(Sused ∩ jointNeighborFinset H Y)
            ≤ #(Sused \ Y) := Finset.card_le_card hsub
          _ = #Sused - #Y := Finset.card_sdiff_of_subset hYSused
          _ = k - #Y := by rw [hSused_card]
      have hlt_sub : k - #Y < Fintype.card V - #Y := Nat.sub_lt_sub_right hYk hk
      have hlt_card : #(Sused ∩ jointNeighborFinset H Y) < #(jointNeighborFinset H Y) := by
        omega
      have hnot_sub : ¬ jointNeighborFinset H Y ⊆ Sused := by
        intro hsub
        have heq : Sused ∩ jointNeighborFinset H Y = jointNeighborFinset H Y :=
          Finset.inter_eq_right.mpr hsub
        rw [heq] at hlt_card
        exact (lt_irrefl _ hlt_card).elim
      obtain ⟨w, hwN, hw_not_S⟩ := Finset.not_subset.mp hnot_sub
      have hw_not_range : w ∉ Set.range f := by
        rintro ⟨j, rfl⟩
        exact hw_not_S (Finset.mem_image_of_mem f (Finset.mem_univ j))
      refine ⟨Fin.Embedding.snoc f hw_not_range, ?_⟩
      intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact (G.loopless.irrefl _ hij).elim
        | cast j' =>
          have hj' : j' ∈ Jk := Finset.mem_filter.mpr
            ⟨Finset.mem_univ j', by simpa [kfin] using hij.symm⟩
          have hfw : H.Adj (f j') w :=
            (mem_jointNeighborFinset.mp hwN) (f j') (Finset.mem_image_of_mem f hj')
          simpa [Fin.Embedding.snoc_last, Fin.Embedding.snoc_castSucc] using hfw.symm
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          have hi' : i' ∈ Jk := Finset.mem_filter.mpr
            ⟨Finset.mem_univ i', by simpa [kfin] using hij⟩
          have hfw : H.Adj (f i') w :=
            (mem_jointNeighborFinset.mp hwN) (f i') (Finset.mem_image_of_mem f hi')
          simpa [Fin.Embedding.snoc_last, Fin.Embedding.snoc_castSucc] using hfw
        | cast j' =>
          simpa [Fin.Embedding.snoc_castSucc] using hf_adj i' j' (by simpa using hij)
  obtain ⟨f, hf⟩ := hstep (Fintype.card V) le_rfl
  refine ⟨⟨⟨fun v ↦ f (ord.symm v), ?_⟩, f.injective.comp ord.symm.injective⟩⟩
  intro u v huv
  exact hf (ord.symm u) (ord.symm v) (by simpa using huv)

/-- **Repaired joint-neighborhood embedding lemma (`|Y| = d` form)**: if `G` is `d`-degenerate,
`∀ Y : Finset W, #Y = d → Fintype.card V - d ≤ #(jointNeighborFinset H Y)`, and the non-degeneracy
side condition `d = 0 ∨ (d = 1 ∧ Nonempty W) ∨ (d < Fintype.card V ∧ d ≤ Fintype.card W)` holds,
then `G ⊑ H`. -/
theorem exists_copy_of_isDegenerate_of_card_eq_jointNeighbor
    {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    {d : ℕ} (hG : G.IsDegenerate d)
    (hN : ∀ Y : Finset W, #Y = d → Fintype.card V - d ≤ #(jointNeighborFinset H Y))
    (hcond : d = 0 ∨ (d = 1 ∧ Nonempty W) ∨ (d < Fintype.card V ∧ d ≤ Fintype.card W)) :
    G ⊑ H := by
  classical
  rcases hcond with rfl | ⟨rfl, hW⟩ | ⟨hd_lt, hd_le⟩
  · refine exists_copy_of_isDegenerate_of_card_le_jointNeighbor hG fun Y hY ↦ ?_
    have hY0 : Y = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hY)
    subst hY0
    simpa using hN ∅ rfl
  · refine exists_copy_of_isDegenerate_of_card_le_jointNeighbor hG fun Y hY ↦ ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hY with h0 | h1
    · have hY0 : Y = ∅ := Finset.card_eq_zero.mp h0
      subst hY0
      obtain ⟨w₀⟩ := hW
      have hw₀ : Fintype.card V - 1 ≤ #(jointNeighborFinset H {w₀}) := hN {w₀} (by simp)
      have hcard_le : #(jointNeighborFinset H {w₀}) ≤ Fintype.card W - 1 := by
        simpa using card_jointNeighborFinset_le H {w₀}
      have hW_pos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨w₀⟩
      simp only [Finset.card_empty, Nat.sub_zero, jointNeighborFinset_empty, Finset.card_univ]
      omega
    · simpa [h1] using hN Y h1
  · refine exists_copy_of_isDegenerate_of_card_le_jointNeighbor hG fun Y hY ↦ ?_
    rcases eq_or_lt_of_le hY with hYd | hYlt
    · simpa [hYd] using hN Y hYd
    · by_contra! hlt
      by_cases hM : d - #Y ≤ #(jointNeighborFinset H Y)
      · obtain ⟨S, hSM, hScard⟩ := Finset.exists_subset_card_eq hM
        have hdisj_YS : Disjoint Y S :=
          (disjoint_jointNeighborFinset H Y).mono_right hSM
        let Y' : Finset W := Y ∪ S
        have hY'card : #Y' = d := by
          rw [Finset.card_union_of_disjoint hdisj_YS, hScard]
          omega
        have hN_sub : jointNeighborFinset H Y' ⊆ jointNeighborFinset H Y \ S := by
          intro w hw
          have hwM : w ∈ jointNeighborFinset H Y :=
            jointNeighborFinset_anti H Finset.subset_union_left hw
          have hw_not_S : w ∉ S := fun hwS ↦
            notMem_jointNeighborFinset_of_mem H (Finset.mem_union_right Y hwS) hw
          exact Finset.mem_sdiff.mpr ⟨hwM, hw_not_S⟩
        have hY'N : Fintype.card V - d ≤ #(jointNeighborFinset H Y') := hN Y' hY'card
        have hle_M : #(jointNeighborFinset H Y') ≤ #(jointNeighborFinset H Y) - #S := by
          calc #(jointNeighborFinset H Y')
              ≤ #(jointNeighborFinset H Y \ S) := Finset.card_le_card hN_sub
            _ = #(jointNeighborFinset H Y) - #S := Finset.card_sdiff_of_subset hSM
        have hsplit : Fintype.card V - #Y = (Fintype.card V - d) + (d - #Y) := by omega
        omega
      · have hMlt : #(jointNeighborFinset H Y) < d - #Y := lt_of_not_ge hM
        let Z : Finset W := Y ∪ jointNeighborFinset H Y
        have hZcard : #Z ≤ d := by
          rw [Finset.card_union_of_disjoint (disjoint_jointNeighborFinset H Y)]
          omega
        have hZuniv : #(Finset.univ : Finset W) ≥ d := by simpa using hd_le
        obtain ⟨Y', hZY', _, hY'card⟩ :=
          Finset.exists_subsuperset_card_eq (Finset.subset_univ Z) hZcard hZuniv
        have hN_empty : jointNeighborFinset H Y' = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          have hwM : w ∈ jointNeighborFinset H Y :=
            jointNeighborFinset_anti H (Finset.subset_union_left.trans hZY') hw
          exact notMem_jointNeighborFinset_of_mem H
            (hZY' (Finset.mem_union_right Y hwM)) hw
        have hY'N : Fintype.card V - d ≤ #(jointNeighborFinset H Y') := hN Y' hY'card
        rw [hN_empty, Finset.card_empty] at hY'N
        omega

/-- Specialization of the degenerate embedding lemma to `d = 1`: any finite forest `G` on `n`
vertices embeds into any nonempty finite graph `H` of minimum degree at least `n - 1`. -/
theorem exists_copy_of_isAcyclic_of_minDegree
    {V W : Type*} [Fintype V] [Fintype W] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    (hG : G.IsAcyclic) (hdeg : ∀ w : W, Fintype.card V - 1 ≤ H.degree w) :
    G ⊑ H := by
  refine exists_copy_of_isDegenerate_of_card_eq_jointNeighbor hG.isDegenerate_one ?_
    (Or.inr (Or.inl ⟨rfl, inferInstance⟩))
  intro Y hY
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hY
  simpa [H.card_neighborFinset_eq_degree] using hdeg w

end DegenerateEmbedding

end Papers.arxiv_2604_10864
