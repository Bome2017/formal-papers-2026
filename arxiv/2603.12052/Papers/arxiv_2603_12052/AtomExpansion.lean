module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rasmussen Lolck, Mikkel Thorup, Shuyi
   Yan, "Pivot based correlation clustering in the presence of good clusters", arXiv:2603.12052,
   https://arxiv.org/abs/2603.12052. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12052.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Section 5.1: Optimal Cluster Containment and Atom Expansion

This file formalizes the deterministic structural results of Section 5 and Appendix B.1 of Lolck,
Thorup, and Yan (`arXiv:2603.12052`):
- **Lemma `lem:K-in-opt-cluster`** (`good_cluster_subset_opt`, proved unconditionally for
  `0 ≤ ε' < 1/6` on standard Lean axioms without external axioms);
- **Lemma `lem:C'-minus-K`** (`opt_cluster_sdiff_le_of_cross_edges`, `opt_cluster_sdiff_le`);
- Per-vertex parameters `alphaParamOn`, `betaParamOn`, `atomIncludeProbOn`, the greedy atom
  expansion procedure `expandAtomOn`, and **Lemma `lem:atom-expansion`** (`atom_expansion_spec`).
-/

public section

namespace Papers.arxiv_2603_12052

open Finset SimpleGraph
open scoped symmDiff

section PartitionSurgeryAndGoodCluster

variable {V : Type*} [DecidableEq V]

private lemma orderedDisagreeCostOn_int (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finpartition S) :
    (orderedDisagreeCostOn G S P : ℤ) =
      ∑ u ∈ S, ∑ v ∈ S, if pairDisagree G P u v then (1 : ℤ) else 0 := by
  rw [orderedDisagreeCostOn_eq_sum]
  push_cast
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_boole]

/-- If two partitions `P, P' : Finpartition S` agree on all pairs outside `T ⊆ S`, then the change
in ordered disagreement cost decomposes into `T × T` plus twice `T × (S \ T)`. -/
private lemma orderedDisagree_diff_of_agree_outside (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (hTS : T ⊆ S) (P P' : Finpartition S)
    (hagree : ∀ u ∈ S \ T, ∀ v ∈ S \ T, P'.part u = P'.part v ↔ P.part u = P.part v) :
    (orderedDisagreeCostOn G S P' : ℤ) - (orderedDisagreeCostOn G S P : ℤ) =
      (∑ u ∈ T, ∑ v ∈ T,
        ((if pairDisagree G P' u v then (1 : ℤ) else 0) -
          (if pairDisagree G P u v then (1 : ℤ) else 0))) +
      2 * (∑ u ∈ T, ∑ v ∈ S \ T,
        ((if pairDisagree G P' u v then (1 : ℤ) else 0) -
          (if pairDisagree G P u v then (1 : ℤ) else 0))) := by
  let Δ : V → V → ℤ := fun u v ↦
    (if pairDisagree G P' u v then (1 : ℤ) else 0) -
      (if pairDisagree G P u v then (1 : ℤ) else 0)
  have hsymm : ∀ u v, Δ u v = Δ v u := fun u v ↦ by
    dsimp [Δ]
    have h1 : pairDisagree G P' u v ↔ pairDisagree G P' v u :=
      ⟨pairDisagree_symm, pairDisagree_symm⟩
    have h2 : pairDisagree G P u v ↔ pairDisagree G P v u :=
      ⟨pairDisagree_symm, pairDisagree_symm⟩
    simp only [h1, h2]
  have hzero : ∀ u ∈ S \ T, ∀ v ∈ S \ T, Δ u v = 0 := fun u hu v hv ↦ by
    dsimp [Δ]
    have h1 : pairDisagree G P' u v ↔ pairDisagree G P u v := by
      simp only [pairDisagree_iff, ne_eq, hagree u hu v hv]
    simp only [h1, sub_self]
  rw [orderedDisagreeCostOn_int, orderedDisagreeCostOn_int, ← Finset.sum_sub_distrib]
  have hrow : ∑ u ∈ S, ((∑ v ∈ S, if pairDisagree G P' u v then (1 : ℤ) else 0) -
      (∑ v ∈ S, if pairDisagree G P u v then (1 : ℤ) else 0)) =
      ∑ u ∈ S, ∑ v ∈ S, Δ u v :=
    Finset.sum_congr rfl fun u _ ↦ (Finset.sum_sub_distrib _ _).symm
  rw [hrow, ← Finset.sum_sdiff hTS]
  have hsplit_inner : ∀ A : Finset V,
      ∑ u ∈ A, ∑ v ∈ S, Δ u v =
        (∑ u ∈ A, ∑ v ∈ S \ T, Δ u v) + (∑ u ∈ A, ∑ v ∈ T, Δ u v) := fun A ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_sdiff hTS).symm
  rw [hsplit_inner (S \ T), hsplit_inner T]
  have h0 : ∑ u ∈ S \ T, ∑ v ∈ S \ T, Δ u v = 0 :=
    Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ hzero u hu v hv
  have hswap : ∑ u ∈ S \ T, ∑ v ∈ T, Δ u v = ∑ u ∈ T, ∑ v ∈ S \ T, Δ u v := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hsymm v u
  rw [h0, zero_add, hswap]
  ring

/-- Split a part `C' ∈ P.parts` into `A` and `C' \ A`. -/
private def splitPart {S : Finset V} (P : Finpartition S) {C' A : Finset V}
    (hC' : C' ∈ P.parts) (hA : A ⊆ C') (hAne : A.Nonempty) (hBne : (C' \ A).Nonempty) :
    Finpartition S :=
  Finpartition.ofExistsUnique
    (insert A (insert (C' \ A) (P.parts.erase C')))
    (by
      intro B hB
      simp only [Finset.mem_insert, Finset.mem_erase] at hB
      rcases hB with rfl | rfl | ⟨_, hBP⟩
      · exact hA.trans (P.subset hC')
      · exact sdiff_subset.trans (P.subset hC')
      · exact P.subset hBP)
    (by
      intro a ha
      by_cases haC' : a ∈ C'
      · by_cases haA : a ∈ A
        · refine ⟨A, ⟨Finset.mem_insert_self _ _, haA⟩, ?_⟩
          rintro B ⟨hB, haB⟩
          simp only [Finset.mem_insert, Finset.mem_erase] at hB
          rcases hB with rfl | rfl | ⟨hBne', hBP⟩
          · rfl
          · exact absurd haA (Finset.mem_sdiff.mp haB).2
          · exact absurd (P.eq_of_mem_parts hBP hC' haB haC') hBne'
        · refine ⟨C' \ A, ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              Finset.mem_sdiff.mpr ⟨haC', haA⟩⟩, ?_⟩
          rintro B ⟨hB, haB⟩
          simp only [Finset.mem_insert, Finset.mem_erase] at hB
          rcases hB with rfl | rfl | ⟨hBne', hBP⟩
          · exact absurd haB haA
          · rfl
          · exact absurd (P.eq_of_mem_parts hBP hC' haB haC') hBne'
      · refine ⟨P.part a, ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨fun heq ↦ haC' (heq ▸ P.mem_part ha), P.part_mem.mpr ha⟩)),
            P.mem_part ha⟩, ?_⟩
        rintro B ⟨hB, haB⟩
        simp only [Finset.mem_insert, Finset.mem_erase] at hB
        rcases hB with rfl | rfl | ⟨_, hBP⟩
        · exact absurd (hA haB) haC'
        · exact absurd (Finset.mem_sdiff.mp haB).1 haC'
        · exact (P.part_eq_of_mem hBP haB).symm)
    (by
      simp only [Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨hAne.ne_empty.symm, hBne.ne_empty.symm, fun h ↦ P.empty_notMem_parts h.2⟩)

/-- Move a set `D ⊆ S` into `C₁ ∈ P.parts`. -/
private def moveIntoPart {S : Finset V} (P : Finpartition S) {C₁ D : Finset V}
    (hC₁ : C₁ ∈ P.parts) (hDS : D ⊆ S) :
    Finpartition S :=
  Finpartition.ofExistsUnique
    (insert (C₁ ∪ D) (((P.parts.erase C₁).image (· \ D)).filter Finset.Nonempty))
    (by
      intro B hB
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_image, Finset.mem_erase] at hB
      rcases hB with rfl | ⟨⟨C, ⟨_, hCP⟩, rfl⟩, _⟩
      · exact Finset.union_subset (P.subset hC₁) hDS
      · exact sdiff_subset.trans (P.subset hCP))
    (by
      intro a ha
      by_cases ha1 : a ∈ C₁ ∪ D
      · refine ⟨C₁ ∪ D, ⟨Finset.mem_insert_self _ _, ha1⟩, ?_⟩
        rintro B ⟨hB, haB⟩
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_image, Finset.mem_erase] at hB
        rcases hB with rfl | ⟨⟨C, ⟨hCne, hCP⟩, rfl⟩, _⟩
        · rfl
        · obtain ⟨haC, haD⟩ := Finset.mem_sdiff.mp haB
          rcases Finset.mem_union.mp ha1 with haC₁ | haD'
          · exact absurd (P.eq_of_mem_parts hCP hC₁ haC haC₁) hCne
          · exact absurd haD' haD
      · have haC₁ : a ∉ C₁ := fun h ↦ ha1 (Finset.mem_union_left _ h)
        have haD : a ∉ D := fun h ↦ ha1 (Finset.mem_union_right _ h)
        have haIn : a ∈ P.part a \ D := Finset.mem_sdiff.mpr ⟨P.mem_part ha, haD⟩
        have hmem : P.part a \ D ∈
            insert (C₁ ∪ D) (((P.parts.erase C₁).image (· \ D)).filter Finset.Nonempty) :=
          Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
            ⟨P.part a, Finset.mem_erase.mpr ⟨fun heq ↦ haC₁ (heq ▸ P.mem_part ha),
              P.part_mem.mpr ha⟩, rfl⟩, ⟨a, haIn⟩⟩)
        refine ⟨P.part a \ D, ⟨hmem, haIn⟩, ?_⟩
        rintro B ⟨hB, haB⟩
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_image, Finset.mem_erase] at hB
        rcases hB with rfl | ⟨⟨C, ⟨_, hCP⟩, rfl⟩, _⟩
        · exact absurd haB ha1
        · rw [P.part_eq_of_mem hCP (Finset.mem_sdiff.mp haB).1])
    (by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_image, not_or]
      refine ⟨?_, fun h ↦ Finset.not_nonempty_empty h.2⟩
      intro hemp
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hC₁)
      exact Finset.notMem_empty x (hemp ▸ Finset.mem_union_left _ hx))

/-- Extract a nonempty subset `K ⊆ S` as its own cluster in `Finpartition S`. -/
private def extractCluster {S : Finset V} (P : Finpartition S) {K : Finset V}
    (hKS : K ⊆ S) (hKne : K.Nonempty) : Finpartition S :=
  Finpartition.ofExistsUnique
    (insert K ((P.parts.image (· \ K)).filter Finset.Nonempty))
    (by
      intro B hB
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_image] at hB
      rcases hB with rfl | ⟨⟨C, hCP, rfl⟩, _⟩
      · exact hKS
      · exact sdiff_subset.trans (P.subset hCP))
    (by
      intro a ha
      by_cases haK : a ∈ K
      · refine ⟨K, ⟨Finset.mem_insert_self _ _, haK⟩, ?_⟩
        rintro B ⟨hB, haB⟩
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_image] at hB
        rcases hB with rfl | ⟨⟨C, _, rfl⟩, _⟩
        · rfl
        · exact absurd haK (Finset.mem_sdiff.mp haB).2
      · have haIn : a ∈ P.part a \ K := Finset.mem_sdiff.mpr ⟨P.mem_part ha, haK⟩
        have hmem : P.part a \ K ∈ insert K ((P.parts.image (· \ K)).filter Finset.Nonempty) :=
          Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨P.part a, P.part_mem.mpr ha, rfl⟩, ⟨a, haIn⟩⟩)
        refine ⟨P.part a \ K, ⟨hmem, haIn⟩, ?_⟩
        rintro B ⟨hB, haB⟩
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_image] at hB
        rcases hB with rfl | ⟨⟨C, hCP, rfl⟩, _⟩
        · exact absurd haB haK
        · rw [P.part_eq_of_mem hCP (Finset.mem_sdiff.mp haB).1])
    (by
      simp only [Finset.mem_insert, Finset.mem_filter, not_or]
      exact ⟨hKne.ne_empty.symm, fun h ↦ Finset.not_nonempty_empty h.2⟩)

/-- Optimality condition against splitting a part `C' ∈ P.parts` into `A` and `C' \ A`:
the number of edges between `A` and `C' \ A` is at least `(|A| · |C' \ A|) / 2`. -/
private theorem opt_split_part_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {P : Finpartition S} (hopt : IsOptimalClusteringOn G S P)
    {C' A : Finset V} (hC' : C' ∈ P.parts) (hA : A ⊆ C') :
    (#A : ℝ) * (#(C' \ A) : ℝ) ≤
      2 * ∑ u ∈ A, (#(closedNeighborOn G S u ∩ (C' \ A)) : ℝ) := by
  by_cases hAne : A.Nonempty
  · by_cases hBne : (C' \ A).Nonempty
    · set B := C' \ A
      set P' := splitPart P hC' hA hAne hBne
      have hord_le : (orderedDisagreeCostOn G S P : ℤ) ≤ (orderedDisagreeCostOn G S P' : ℤ) := by
        have hcost := (isOptimalClusteringOn_iff G).mp hopt P'
        have h1 := two_mul_clusteringCostOn G S P
        have h2 := two_mul_clusteringCostOn G S P'
        omega
      have hP'_A : ∀ x ∈ A, P'.part x = A := fun x hx ↦
        P'.part_eq_of_mem (Finset.mem_insert_self _ _) hx
      have hP'_B : ∀ x ∈ B, P'.part x = B := fun x hx ↦
        P'.part_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hx
      have hP'_out : ∀ x ∈ S, x ∉ C' → P'.part x = P.part x := fun x hx hxC' ↦
        P'.part_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨fun heq ↦ hxC' (heq ▸ P.mem_part hx), P.part_mem.mpr hx⟩)))
          (P.mem_part hx)
      have hdisj_AB : Disjoint A B := disjoint_sdiff_self_right
      have hA_ne_B : A ≠ B := fun heq ↦ by
        obtain ⟨x, hx⟩ := hAne; exact Finset.disjoint_left.mp hdisj_AB hx (heq ▸ hx)
      have hagree : ∀ u ∈ S \ A, ∀ v ∈ S \ A, P'.part u = P'.part v ↔ P.part u = P.part v := by
        intro u hu v hv
        obtain ⟨huS, huA⟩ := Finset.mem_sdiff.mp hu
        obtain ⟨hvS, hvA⟩ := Finset.mem_sdiff.mp hv
        by_cases huC' : u ∈ C' <;> by_cases hvC' : v ∈ C'
        · have huB : u ∈ B := Finset.mem_sdiff.mpr ⟨huC', huA⟩
          have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨hvC', hvA⟩
          rw [hP'_B u huB, hP'_B v hvB, P.part_eq_of_mem hC' huC', P.part_eq_of_mem hC' hvC']
          simp
        · have huB : u ∈ B := Finset.mem_sdiff.mpr ⟨huC', huA⟩
          rw [hP'_B u huB, hP'_out v hvS hvC', P.part_eq_of_mem hC' huC']
          constructor <;> intro heq
          · exact absurd (Finset.mem_sdiff.mp (heq ▸ P.mem_part hvS)).1 hvC'
          · exact absurd (heq ▸ P.mem_part hvS) hvC'
        · have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨hvC', hvA⟩
          rw [hP'_out u huS huC', hP'_B v hvB, P.part_eq_of_mem hC' hvC']
          constructor <;> intro heq
          · exact absurd (Finset.mem_sdiff.mp (heq ▸ P.mem_part huS)).1 huC'
          · exact absurd (heq ▸ P.mem_part huS) huC'
        · rw [hP'_out u huS huC', hP'_out v hvS hvC']
      have hdiff := orderedDisagree_diff_of_agree_outside G (hA.trans (P.subset hC')) P P' hagree
      have hAA : ∑ u ∈ A, ∑ v ∈ A,
          ((if pairDisagree G P' u v then (1 : ℤ) else 0) -
            (if pairDisagree G P u v then (1 : ℤ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
        have h1 : P'.part u = P'.part v := by rw [hP'_A u hu, hP'_A v hv]
        have h2 : P.part u = P.part v := by
          rw [P.part_eq_of_mem hC' (hA hu), P.part_eq_of_mem hC' (hA hv)]
        simp [pairDisagree_iff, h1, h2]
      have hcross : ∑ u ∈ A, ∑ v ∈ S \ A,
          ((if pairDisagree G P' u v then (1 : ℤ) else 0) -
            (if pairDisagree G P u v then (1 : ℤ) else 0)) =
          ∑ u ∈ A, (2 * (#(closedNeighborOn G S u ∩ B) : ℤ) - (#B : ℤ)) := by
        refine Finset.sum_congr rfl fun u huA ↦ ?_
        have hBsub : B ⊆ S \ A := fun x hx ↦
          Finset.mem_sdiff.mpr ⟨P.subset hC' (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
        have hred : ∑ v ∈ S \ A, ((if pairDisagree G P' u v then (1 : ℤ) else 0) -
              (if pairDisagree G P u v then (1 : ℤ) else 0)) =
            ∑ v ∈ B, ((if pairDisagree G P' u v then (1 : ℤ) else 0) -
              (if pairDisagree G P u v then (1 : ℤ) else 0)) := by
          symm
          refine Finset.sum_subset hBsub fun v hvSA hvB ↦ ?_
          obtain ⟨hvS, hvA⟩ := Finset.mem_sdiff.mp hvSA
          have hvC' : v ∉ C' := fun h ↦ hvB (Finset.mem_sdiff.mpr ⟨h, hvA⟩)
          have h1 : P.part u ≠ P.part v := by
            rw [P.part_eq_of_mem hC' (hA huA)]; exact fun heq ↦ hvC' (heq ▸ P.mem_part hvS)
          have h2 : P'.part u ≠ P'.part v := by
            rw [hP'_A u huA, hP'_out v hvS hvC']
            exact fun heq ↦ hvC' (hA (heq ▸ P.mem_part hvS))
          simp [pairDisagree_iff, h1, h2]
        rw [hred]
        have hval : ∀ v ∈ B, ((if pairDisagree G P' u v then (1 : ℤ) else 0) -
              (if pairDisagree G P u v then (1 : ℤ) else 0)) =
            2 * (if v ∈ closedNeighborOn G S u then (1 : ℤ) else 0) - 1 := by
          intro v hvB
          have hvS : v ∈ S := P.subset hC' (Finset.mem_sdiff.mp hvB).1
          have huv : u ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj_AB huA (h ▸ hvB)
          have h1 : P.part u = P.part v := by
            rw [P.part_eq_of_mem hC' (hA huA), P.part_eq_of_mem hC' (Finset.mem_sdiff.mp hvB).1]
          have h2 : P'.part u ≠ P'.part v := by rw [hP'_A u huA, hP'_B v hvB]; exact hA_ne_B
          have hmemN : v ∈ closedNeighborOn G S u ↔ G.Adj u v := by
            rw [mem_closedNeighborOn]; simp [hvS, huv.symm]
          by_cases hadj : G.Adj u v <;> simp [pairDisagree_iff, huv, h1, h2, hmemN, hadj]
        rw [Finset.sum_congr rfl hval, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hset : B.filter (· ∈ closedNeighborOn G S u) = closedNeighborOn G S u ∩ B := by
          ext v; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
        rw [hset]
      rw [hAA, zero_add, hcross, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul] at hdiff
      have hgeZ : (#A : ℤ) * (#B : ℤ) ≤ 2 * ∑ u ∈ A, (#(closedNeighborOn G S u ∩ B) : ℤ) := by
        linarith
      exact_mod_cast hgeZ
    · have hB0 : #(C' \ A) = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hBne)
      rw [hB0, Nat.cast_zero, mul_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  · have hA0 : #A = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hAne)
    rw [hA0, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Cost-change upper bound when moving a set `D ⊆ S` (disjoint from `C₁`) into `C₁ ∈ P.parts`:
`orderedCost(moveIntoPart P C₁ D) - orderedCost(P)` is bounded above by the internal non-edges
of `D` plus twice the `D × C₁` disagreement flip plus twice the `D × (S \ (C₁ ∪ D))` edges. -/
private theorem moveIntoPart_cost_diff_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (P : Finpartition S) {C₁ D : Finset V}
    (hC₁ : C₁ ∈ P.parts) (hDS : D ⊆ S) (hDC₁ : Disjoint D C₁) :
    (orderedDisagreeCostOn G S (moveIntoPart P hC₁ hDS) : ℤ) -
        (orderedDisagreeCostOn G S P : ℤ) ≤
      (∑ u ∈ D, (#(D \ closedNeighborOn G S u) : ℤ)) +
      2 * (∑ u ∈ D, ((#(C₁ \ closedNeighborOn G S u) : ℤ) -
            (#(C₁ ∩ closedNeighborOn G S u) : ℤ) +
            (#((S \ (C₁ ∪ D)) ∩ closedNeighborOn G S u) : ℤ))) := by
  set P' := moveIntoPart P hC₁ hDS
  have hP'_in : ∀ x ∈ C₁ ∪ D, P'.part x = C₁ ∪ D := fun x hx ↦
    P'.part_eq_of_mem (Finset.mem_insert_self _ _) hx
  have hP'_out : ∀ x ∈ S, x ∉ C₁ ∪ D → P'.part x = P.part x \ D := fun x hx hx1 ↦ by
    have hxC₁ : x ∉ C₁ := fun h ↦ hx1 (Finset.mem_union_left _ h)
    have hxD : x ∉ D := fun h ↦ hx1 (Finset.mem_union_right _ h)
    have hmem : P.part x \ D ∈ P'.parts :=
      Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨P.part x, Finset.mem_erase.mpr ⟨fun heq ↦ hxC₁ (heq ▸ P.mem_part hx),
          P.part_mem.mpr hx⟩, rfl⟩, ⟨x, Finset.mem_sdiff.mpr ⟨P.mem_part hx, hxD⟩⟩⟩)
    exact P'.part_eq_of_mem hmem (Finset.mem_sdiff.mpr ⟨P.mem_part hx, hxD⟩)
  have hagree : ∀ u ∈ S \ D, ∀ v ∈ S \ D, P'.part u = P'.part v ↔ P.part u = P.part v := by
    intro u hu v hv
    obtain ⟨huS, huD⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨hvS, hvD⟩ := Finset.mem_sdiff.mp hv
    by_cases huC₁ : u ∈ C₁ <;> by_cases hvC₁ : v ∈ C₁
    · rw [hP'_in u (Finset.mem_union_left _ huC₁), hP'_in v (Finset.mem_union_left _ hvC₁),
        P.part_eq_of_mem hC₁ huC₁, P.part_eq_of_mem hC₁ hvC₁]
      simp
    · have hv1 : v ∉ C₁ ∪ D := by simp [hvC₁, hvD]
      rw [hP'_in u (Finset.mem_union_left _ huC₁), hP'_out v hvS hv1, P.part_eq_of_mem hC₁ huC₁]
      constructor <;> intro heq
      · exact absurd (heq ▸ Finset.mem_sdiff.mpr ⟨P.mem_part hvS, hvD⟩) hv1
      · exact absurd (heq ▸ P.mem_part hvS) hvC₁
    · have hu1 : u ∉ C₁ ∪ D := by simp [huC₁, huD]
      rw [hP'_out u huS hu1, hP'_in v (Finset.mem_union_left _ hvC₁), P.part_eq_of_mem hC₁ hvC₁]
      constructor <;> intro heq
      · exact absurd (heq ▸ Finset.mem_sdiff.mpr ⟨P.mem_part huS, huD⟩) hu1
      · exact absurd (heq ▸ P.mem_part huS) huC₁
    · have hu1 : u ∉ C₁ ∪ D := by simp [huC₁, huD]
      have hv1 : v ∉ C₁ ∪ D := by simp [hvC₁, hvD]
      rw [hP'_out u huS hu1, hP'_out v hvS hv1]
      constructor
      · intro heq
        have hmem : u ∈ P.part v \ D := heq ▸ Finset.mem_sdiff.mpr ⟨P.mem_part huS, huD⟩
        exact P.eq_of_mem_parts (P.part_mem.mpr huS) (P.part_mem.mpr hvS) (P.mem_part huS)
          (Finset.mem_sdiff.mp hmem).1
      · intro heq; rw [heq]
  rw [orderedDisagree_diff_of_agree_outside G hDS P P' hagree]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · refine Finset.sum_le_sum fun u huD ↦ ?_
    have hrow : ∑ v ∈ D, ((if pairDisagree G P' u v then (1 : ℤ) else 0) -
          (if pairDisagree G P u v then (1 : ℤ) else 0)) ≤
        ∑ v ∈ D, if v ∉ closedNeighborOn G S u then (1 : ℤ) else 0 := by
      refine Finset.sum_le_sum fun v hvD ↦ ?_
      have hvS : v ∈ S := hDS hvD
      have h1 : P'.part u = P'.part v := by
        rw [hP'_in u (Finset.mem_union_right _ huD), hP'_in v (Finset.mem_union_right _ hvD)]
      have hpd : pairDisagree G P' u v ↔ v ∉ closedNeighborOn G S u := by
        simp only [pairDisagree_iff, h1, mem_closedNeighborOn]
        by_cases huv : u = v
        · subst huv; simp [hvS]
        · simp [huv, hvS, ne_comm]
      by_cases hp : pairDisagree G P u v <;> by_cases hp' : pairDisagree G P' u v <;>
        simp [hp, hp', ← hpd]
    refine hrow.trans_eq ?_
    rw [Finset.sum_boole]
    have hset : D.filter (· ∉ closedNeighborOn G S u) = D \ closedNeighborOn G S u := by
      ext v; simp [Finset.mem_filter, Finset.mem_sdiff]
    rw [hset]
  · refine Finset.sum_le_sum fun u huD ↦ ?_
    have hC₁_sub : C₁ ⊆ S \ D := fun x hx ↦
      Finset.mem_sdiff.mpr ⟨P.subset hC₁ hx, fun hxD ↦ Finset.disjoint_left.mp hDC₁ hxD hx⟩
    have hrest : (S \ D) \ C₁ = S \ (C₁ ∪ D) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    rw [← Finset.sum_sdiff hC₁_sub, hrest, add_comm]
    have h1 : ∑ v ∈ C₁, ((if pairDisagree G P' u v then (1 : ℤ) else 0) -
          (if pairDisagree G P u v then (1 : ℤ) else 0)) =
        (#(C₁ \ closedNeighborOn G S u) : ℤ) - (#(C₁ ∩ closedNeighborOn G S u) : ℤ) := by
      have hval : ∀ v ∈ C₁, ((if pairDisagree G P' u v then (1 : ℤ) else 0) -
            (if pairDisagree G P u v then (1 : ℤ) else 0)) =
          (if v ∉ closedNeighborOn G S u then (1 : ℤ) else 0) -
            (if v ∈ closedNeighborOn G S u then (1 : ℤ) else 0) := by
        intro v hvC₁
        have hvS : v ∈ S := P.subset hC₁ hvC₁
        have huv : u ≠ v := fun h ↦ Finset.disjoint_left.mp hDC₁ huD (h ▸ hvC₁)
        have hPdiff : P.part u ≠ P.part v := by
          rw [P.part_eq_of_mem hC₁ hvC₁]
          exact fun heq ↦ Finset.disjoint_left.mp hDC₁ huD (heq ▸ P.mem_part (hDS huD))
        have hP'same : P'.part u = P'.part v := by
          rw [hP'_in u (Finset.mem_union_right _ huD), hP'_in v (Finset.mem_union_left _ hvC₁)]
        have hmemN : v ∈ closedNeighborOn G S u ↔ G.Adj u v := by
          rw [mem_closedNeighborOn]; simp [hvS, huv.symm]
        by_cases hadj : G.Adj u v <;> simp [pairDisagree_iff, huv, hPdiff, hP'same, hmemN, hadj]
      rw [Finset.sum_congr rfl hval, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
      have hs1 : C₁.filter (· ∉ closedNeighborOn G S u) = C₁ \ closedNeighborOn G S u := by
        ext v; simp [Finset.mem_filter, Finset.mem_sdiff]
      have hs2 : C₁.filter (· ∈ closedNeighborOn G S u) = C₁ ∩ closedNeighborOn G S u := by
        ext v; simp [Finset.mem_filter, Finset.mem_inter]
      rw [hs1, hs2]
    have h2 : ∑ v ∈ S \ (C₁ ∪ D), ((if pairDisagree G P' u v then (1 : ℤ) else 0) -
          (if pairDisagree G P u v then (1 : ℤ) else 0)) ≤
        (#((S \ (C₁ ∪ D)) ∩ closedNeighborOn G S u) : ℤ) := by
      calc
        ∑ v ∈ S \ (C₁ ∪ D), ((if pairDisagree G P' u v then (1 : ℤ) else 0) -
              (if pairDisagree G P u v then (1 : ℤ) else 0))
            ≤ ∑ v ∈ S \ (C₁ ∪ D), if v ∈ closedNeighborOn G S u then (1 : ℤ) else 0 := by
              refine Finset.sum_le_sum fun v hv ↦ ?_
              obtain ⟨hvS, hv1⟩ := Finset.mem_sdiff.mp hv
              have huv : u ≠ v := fun h ↦ hv1 (h ▸ Finset.mem_union_right _ huD)
              have hP'diff : P'.part u ≠ P'.part v := by
                rw [hP'_in u (Finset.mem_union_right _ huD), hP'_out v hvS hv1]
                exact fun heq ↦ hv1 (heq ▸ Finset.mem_sdiff.mpr
                  ⟨P.mem_part hvS, fun h ↦ hv1 (Finset.mem_union_right _ h)⟩)
              have hmemN : v ∈ closedNeighborOn G S u ↔ G.Adj u v := by
                rw [mem_closedNeighborOn]; simp [hvS, huv.symm]
              have hp' : pairDisagree G P' u v ↔ G.Adj u v := by
                simp [pairDisagree_iff, huv, hP'diff]
              have hp_nn : (0 : ℤ) ≤ if pairDisagree G P u v then (1 : ℤ) else 0 := by
                split_ifs <;> norm_num
              by_cases hadj : G.Adj u v
              · simp only [hp', hmemN, hadj, ↓reduceIte]; linarith
              · simp only [hp', hmemN, hadj, ↓reduceIte]; linarith
        _ = (#((S \ (C₁ ∪ D)) ∩ closedNeighborOn G S u) : ℤ) := by
              rw [Finset.sum_boole]
              have hs : (S \ (C₁ ∪ D)).filter (· ∈ closedNeighborOn G S u) =
                  (S \ (C₁ ∪ D)) ∩ closedNeighborOn G S u := by
                ext v; simp [Finset.mem_filter, Finset.mem_inter]
              rw [hs]
    linarith

/-- **Lemma `lem:K-in-opt-cluster` (L685, citing [cao2025static] Lemma 26)**:
Proved unconditionally on standard Lean axioms! For `0 ≤ ε' < 1/6`, any nonempty `ε'`-good
cluster `K ⊆ S` is completely contained inside a single cluster `C' ∈ P.parts` of any optimal
clustering `P` on `S`. -/
theorem good_cluster_subset_opt (G : SimpleGraph V) [DecidableRel G.Adj]
    {S K : Finset V} (hKS : K ⊆ S) (hKne : K.Nonempty) {ε' : ℝ}
    (hε' : ε' < 1 / 6) (hgood : IsGoodClusterOn G S ε' K)
    {P : Finpartition S} (hopt : IsOptimalClusteringOn G S P) :
    ∃ C' ∈ P.parts, K ⊆ C' := by
  by_contra hnot
  push Not at hnot
  set P_K := P.parts.filter fun C ↦ (K ∩ C).Nonempty
  have hPK_ne : P_K.Nonempty := by
    obtain ⟨x, hxK⟩ := hKne
    exact ⟨P.part x, Finset.mem_filter.mpr
      ⟨P.part_mem.mpr (hKS hxK), ⟨x, Finset.mem_inter.mpr ⟨hxK, P.mem_part (hKS hxK)⟩⟩⟩⟩
  obtain ⟨C₁, hC₁_PK, hC₁_max⟩ := Finset.exists_max_image P_K (fun C ↦ #(K ∩ C)) hPK_ne
  have hC₁ : C₁ ∈ P.parts := (Finset.mem_filter.mp hC₁_PK).1
  set A₁ := K ∩ C₁
  set B₁ := C₁ \ K
  set D := K \ C₁
  have hA₁ne : A₁.Nonempty := (Finset.mem_filter.mp hC₁_PK).2
  have hDne : D.Nonempty := by
    obtain ⟨x, hxK, hxC₁⟩ := Finset.not_subset.mp (hnot C₁ hC₁)
    exact ⟨x, Finset.mem_sdiff.mpr ⟨hxK, hxC₁⟩⟩
  have hKpos : (0 : ℝ) < (#K : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hKne)
  -- Step 1: `|B₁| ≤ 2 ε' |K|` by `opt_split_part_le` applied to `A₁ ⊆ C₁`.
  have hB₁_le : (#B₁ : ℝ) ≤ 2 * ε' * (#K : ℝ) := by
    have hC₁sdiff : C₁ \ A₁ = B₁ := by
      ext x; simp only [A₁, B₁, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hsp := opt_split_part_le G hopt hC₁ (A := A₁) Finset.inter_subset_right
    rw [hC₁sdiff] at hsp
    have hsum_le : ∑ u ∈ A₁, (#(closedNeighborOn G S u ∩ B₁) : ℝ) ≤
        (#A₁ : ℝ) * (ε' * (#K : ℝ)) := by
      calc
        ∑ u ∈ A₁, (#(closedNeighborOn G S u ∩ B₁) : ℝ)
            ≤ ∑ _u ∈ A₁, (ε' * (#K : ℝ)) := by
              refine Finset.sum_le_sum fun u hu ↦ ?_
              have huK : u ∈ K := (Finset.mem_inter.mp hu).1
              have hsub : closedNeighborOn G S u ∩ B₁ ⊆ closedNeighborOn G S u ∆ K := fun x hx ↦
                Finset.mem_symmDiff.mpr (Or.inl ⟨(Finset.mem_inter.mp hx).1,
                  (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2⟩)
              exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
                ((isGoodClusterOn_iff G S ε' K).mp hgood u huK)
        _ = (#A₁ : ℝ) * (ε' * (#K : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hA₁pos : (0 : ℝ) < (#A₁ : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA₁ne)
    nlinarith
  -- Step 2: Case split on `|A₁| > 4 ε' |K|` vs `|A₁| ≤ 4 ε' |K|`.
  by_cases hbig : 4 * ε' * (#K : ℝ) < (#A₁ : ℝ)
  · -- Case 1: move `D = K \ C₁` into `C₁`; strictly decreases cost.
    have hDS : D ⊆ S := sdiff_subset.trans hKS
    have hDC₁ : Disjoint D C₁ := disjoint_sdiff_self_left
    set P' := moveIntoPart P hC₁ hDS
    have hord_le : (orderedDisagreeCostOn G S P : ℤ) ≤ (orderedDisagreeCostOn G S P' : ℤ) := by
      have hcost := (isOptimalClusteringOn_iff G).mp hopt P'
      have h1 := two_mul_clusteringCostOn G S P
      have h2 := two_mul_clusteringCostOn G S P'
      omega
    have hdiff := moveIntoPart_cost_diff_le G P hC₁ hDS hDC₁
    have hdiffR : (0 : ℝ) ≤ (∑ u ∈ D, (#(D \ closedNeighborOn G S u) : ℝ)) +
        2 * (∑ u ∈ D, ((#(C₁ \ closedNeighborOn G S u) : ℝ) -
              (#(C₁ ∩ closedNeighborOn G S u) : ℝ) +
              (#((S \ (C₁ ∪ D)) ∩ closedNeighborOn G S u) : ℝ))) := by
      have hnn : (0 : ℤ) ≤ _ := le_trans (sub_nonneg.mpr hord_le) hdiff
      exact_mod_cast hnn
    have hper : ∀ u ∈ D,
        (#(D \ closedNeighborOn G S u) : ℝ) +
        2 * ((#(C₁ \ closedNeighborOn G S u) : ℝ) -
              (#(C₁ ∩ closedNeighborOn G S u) : ℝ) +
              (#((S \ (C₁ ∪ D)) ∩ closedNeighborOn G S u) : ℝ)) < 0 := by
      intro u huD
      have huK : u ∈ K := (Finset.mem_sdiff.mp huD).1
      have hA₁_part : (#(A₁ \ closedNeighborOn G S u) : ℝ) +
          (#(A₁ ∩ closedNeighborOn G S u) : ℝ) = (#A₁ : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_inter A₁ (closedNeighborOn G S u)
      have hC₁_sub : C₁ \ closedNeighborOn G S u ⊆ (A₁ \ closedNeighborOn G S u) ∪ B₁ := by
        intro x hx; simp only [A₁, B₁, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at hx ⊢
        by_cases hxK : x ∈ K <;> tauto
      have hC₁_diff : (#(C₁ \ closedNeighborOn G S u) : ℝ) ≤
          (#(A₁ \ closedNeighborOn G S u) : ℝ) + (#B₁ : ℝ) := by
        exact_mod_cast (Finset.card_le_card hC₁_sub).trans (Finset.card_union_le _ _)
      have hC₁_inter : (#(A₁ ∩ closedNeighborOn G S u) : ℝ) ≤
          (#(C₁ ∩ closedNeighborOn G S u) : ℝ) :=
        Nat.cast_le.mpr
          (Finset.card_le_card (Finset.inter_subset_inter_right Finset.inter_subset_right))
      have hdisj_DA : Disjoint (D \ closedNeighborOn G S u) (A₁ \ closedNeighborOn G S u) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx1).1).2
            (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx2).1).2
      have hK_non : (#(D \ closedNeighborOn G S u) : ℝ) + (#(A₁ \ closedNeighborOn G S u) : ℝ) ≤
          (#(K \ closedNeighborOn G S u) : ℝ) := by
        have hsub : (D \ closedNeighborOn G S u) ∪ (A₁ \ closedNeighborOn G S u) ⊆
            K \ closedNeighborOn G S u := by
          intro x hx
          simp only [D, A₁, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at hx ⊢
          tauto
        rw [← Nat.cast_add, ← Finset.card_union_of_disjoint hdisj_DA]
        exact Nat.cast_le.mpr (Finset.card_le_card hsub)
      have hN_out : (#((S \ (C₁ ∪ D)) ∩ closedNeighborOn G S u) : ℝ) ≤
          (#(closedNeighborOn G S u \ K) : ℝ) := by
        refine Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦ ?_)
        simp only [D, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at hx ⊢
        exact ⟨hx.2, fun hxK ↦ hx.1.2 (by by_cases hxC₁ : x ∈ C₁ <;> tauto)⟩
      have hsymm : (#(K \ closedNeighborOn G S u) : ℝ) + (#(closedNeighborOn G S u \ K) : ℝ) =
          (#(closedNeighborOn G S u ∆ K) : ℝ) := by
        rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff,
          Nat.cast_add, add_comm]
      have hgu : (#(closedNeighborOn G S u ∆ K) : ℝ) ≤ ε' * (#K : ℝ) :=
        (isGoodClusterOn_iff G S ε' K).mp hgood u huK
      have hDnn : (0 : ℝ) ≤ (#(D \ closedNeighborOn G S u) : ℝ) := Nat.cast_nonneg _
      have hAnn : (0 : ℝ) ≤ (#(A₁ \ closedNeighborOn G S u) : ℝ) := Nat.cast_nonneg _
      linarith
    have hlt0 : (∑ u ∈ D, (#(D \ closedNeighborOn G S u) : ℝ)) +
        2 * (∑ u ∈ D, ((#(C₁ \ closedNeighborOn G S u) : ℝ) -
              (#(C₁ ∩ closedNeighborOn G S u) : ℝ) +
              (#((S \ (C₁ ∪ D)) ∩ closedNeighborOn G S u) : ℝ))) < 0 := by
      have hrew : (∑ u ∈ D, (#(D \ closedNeighborOn G S u) : ℝ)) +
          2 * (∑ u ∈ D, ((#(C₁ \ closedNeighborOn G S u) : ℝ) -
                (#(C₁ ∩ closedNeighborOn G S u) : ℝ) +
                (#((S \ (C₁ ∪ D)) ∩ closedNeighborOn G S u) : ℝ))) =
          ∑ u ∈ D, ((#(D \ closedNeighborOn G S u) : ℝ) +
            2 * ((#(C₁ \ closedNeighborOn G S u) : ℝ) -
                  (#(C₁ ∩ closedNeighborOn G S u) : ℝ) +
                  (#((S \ (C₁ ∪ D)) ∩ closedNeighborOn G S u) : ℝ))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [hrew]
      calc
        ∑ u ∈ D, _ < ∑ _u ∈ D, (0 : ℝ) := Finset.sum_lt_sum_of_nonempty hDne hper
        _ = 0 := Finset.sum_const_zero
    linarith
  · -- Case 2: `|A₁| ≤ 4 ε' |K|`; pull `K` out as its own cluster, strictly decreasing cost.
    push Not at hbig
    set P' := extractCluster P hKS hKne
    have hord_le : (orderedDisagreeCostOn G S P : ℤ) ≤ (orderedDisagreeCostOn G S P' : ℤ) := by
      have hcost := (isOptimalClusteringOn_iff G).mp hopt P'
      have h1 := two_mul_clusteringCostOn G S P
      have h2 := two_mul_clusteringCostOn G S P'
      omega
    have hP'_K : ∀ x ∈ K, P'.part x = K := fun x hx ↦
      P'.part_eq_of_mem (Finset.mem_insert_self _ _) hx
    have hP'_out : ∀ x ∈ S, x ∉ K → P'.part x = P.part x \ K := fun x hx hxK ↦
      P'.part_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨P.part x, P.part_mem.mpr hx, rfl⟩,
          ⟨x, Finset.mem_sdiff.mpr ⟨P.mem_part hx, hxK⟩⟩⟩))
        (Finset.mem_sdiff.mpr ⟨P.mem_part hx, hxK⟩)
    have hagree : ∀ u ∈ S \ K, ∀ v ∈ S \ K, P'.part u = P'.part v ↔ P.part u = P.part v := by
      intro u hu v hv
      obtain ⟨huS, huK⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨hvS, hvK⟩ := Finset.mem_sdiff.mp hv
      rw [hP'_out u huS huK, hP'_out v hvS hvK]
      constructor
      · intro heq
        have hmem : u ∈ P.part v \ K := heq ▸ Finset.mem_sdiff.mpr ⟨P.mem_part huS, huK⟩
        exact P.eq_of_mem_parts (P.part_mem.mpr huS) (P.part_mem.mpr hvS) (P.mem_part huS)
          (Finset.mem_sdiff.mp hmem).1
      · intro heq; rw [heq]
    have hdiff := orderedDisagree_diff_of_agree_outside G hKS P P' hagree
    have hKK : ∑ u ∈ K, ∑ v ∈ K,
        ((if pairDisagree G P' u v then (1 : ℤ) else 0) -
          (if pairDisagree G P u v then (1 : ℤ) else 0)) ≤
        ∑ u ∈ K, (2 * (#(K \ closedNeighborOn G S u) : ℤ) - (#(K \ P.part u) : ℤ)) := by
      refine Finset.sum_le_sum fun u huK ↦ ?_
      have hrow : ∑ v ∈ K, ((if pairDisagree G P' u v then (1 : ℤ) else 0) -
            (if pairDisagree G P u v then (1 : ℤ) else 0)) ≤
          ∑ v ∈ K, (2 * (if v ∉ closedNeighborOn G S u then (1 : ℤ) else 0) -
            (if v ∉ P.part u then (1 : ℤ) else 0)) := by
        refine Finset.sum_le_sum fun v hvK ↦ ?_
        have hvS : v ∈ S := hKS hvK
        have hP'same : P'.part u = P'.part v := by rw [hP'_K u huK, hP'_K v hvK]
        by_cases hsame : P.part u = P.part v
        · have hvP : v ∈ P.part u := hsame ▸ P.mem_part hvS
          have hnn : (0 : ℤ) ≤ if v ∉ closedNeighborOn G S u then (1 : ℤ) else 0 := by
            split_ifs <;> norm_num
          have hpd_iff : pairDisagree G P' u v ↔ pairDisagree G P u v := by
            simp [pairDisagree_iff, hP'same, hsame]
          simp only [hpd_iff, sub_self, hvP, not_true_eq_false, ↓reduceIte, sub_zero]
          linarith
        · have hvP : v ∉ P.part u := fun h ↦
            hsame (P.eq_of_mem_parts (P.part_mem.mpr (hKS huK)) (P.part_mem.mpr hvS) h
              (P.mem_part hvS))
          have huv : u ≠ v := fun h ↦ hsame (congrArg P.part h)
          have hmemN : v ∈ closedNeighborOn G S u ↔ G.Adj u v := by
            rw [mem_closedNeighborOn]; simp [hvS, huv.symm]
          by_cases hadj : G.Adj u v <;>
            simp [pairDisagree_iff, huv, hP'same, hsame, hvP, hmemN, hadj]
      refine hrow.trans_eq ?_
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole]
      have hs1 : K.filter (· ∉ closedNeighborOn G S u) = K \ closedNeighborOn G S u := by
        ext v; simp [Finset.mem_filter, Finset.mem_sdiff]
      have hs2 : K.filter (· ∉ P.part u) = K \ P.part u := by
        ext v; simp [Finset.mem_filter, Finset.mem_sdiff]
      rw [hs1, hs2]
    have hKout : ∑ u ∈ K, ∑ v ∈ S \ K,
        ((if pairDisagree G P' u v then (1 : ℤ) else 0) -
          (if pairDisagree G P u v then (1 : ℤ) else 0)) ≤
        ∑ u ∈ K, (#(closedNeighborOn G S u \ K) : ℤ) := by
      refine Finset.sum_le_sum fun u huK ↦ ?_
      calc
        ∑ v ∈ S \ K, ((if pairDisagree G P' u v then (1 : ℤ) else 0) -
              (if pairDisagree G P u v then (1 : ℤ) else 0))
            ≤ ∑ v ∈ S \ K, if v ∈ closedNeighborOn G S u then (1 : ℤ) else 0 := by
              refine Finset.sum_le_sum fun v hv ↦ ?_
              obtain ⟨hvS, hvK⟩ := Finset.mem_sdiff.mp hv
              have huv : u ≠ v := fun h ↦ hvK (h ▸ huK)
              have hP'diff : P'.part u ≠ P'.part v := by
                rw [hP'_K u huK, hP'_out v hvS hvK]
                exact fun heq ↦ hvK (heq ▸ Finset.mem_sdiff.mpr ⟨P.mem_part hvS, hvK⟩)
              have hmemN : v ∈ closedNeighborOn G S u ↔ G.Adj u v := by
                rw [mem_closedNeighborOn]; simp [hvS, huv.symm]
              have hp' : pairDisagree G P' u v ↔ G.Adj u v := by
                simp [pairDisagree_iff, huv, hP'diff]
              have hp_nn : (0 : ℤ) ≤ if pairDisagree G P u v then (1 : ℤ) else 0 := by
                split_ifs <;> norm_num
              by_cases hadj : G.Adj u v
              · simp only [hp', hmemN, hadj, ↓reduceIte]; linarith
              · simp only [hp', hmemN, hadj, ↓reduceIte]; linarith
        _ = (#(closedNeighborOn G S u \ K) : ℤ) := by
              rw [Finset.sum_boole]
              have hs : (S \ K).filter (· ∈ closedNeighborOn G S u) =
                  closedNeighborOn G S u \ K := by
                ext v; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_closedNeighborOn]; tauto
              rw [hs]
    have htotZ : (0 : ℤ) ≤
        (∑ u ∈ K, (2 * (#(K \ closedNeighborOn G S u) : ℤ) - (#(K \ P.part u) : ℤ))) +
        2 * ∑ u ∈ K, (#(closedNeighborOn G S u \ K) : ℤ) := by linarith
    have htotR : (0 : ℝ) ≤
        (∑ u ∈ K, (2 * (#(K \ closedNeighborOn G S u) : ℝ) - (#(K \ P.part u) : ℝ))) +
        2 * ∑ u ∈ K, (#(closedNeighborOn G S u \ K) : ℝ) := by exact_mod_cast htotZ
    have hsymm_sum :
        (∑ u ∈ K, 2 * (#(K \ closedNeighborOn G S u) : ℝ)) +
          2 * ∑ u ∈ K, (#(closedNeighborOn G S u \ K) : ℝ) =
        2 * ∑ u ∈ K, (#(closedNeighborOn G S u ∆ K) : ℝ) := by
      rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff, Nat.cast_add, add_comm]
    have hgood_sum : ∑ u ∈ K, (#(closedNeighborOn G S u ∆ K) : ℝ) ≤ ε' * (#K : ℝ) ^ 2 := by
      calc
        ∑ u ∈ K, (#(closedNeighborOn G S u ∆ K) : ℝ)
            ≤ ∑ _u ∈ K, (ε' * (#K : ℝ)) :=
              Finset.sum_le_sum fun u hu ↦ (isGoodClusterOn_iff G S ε' K).mp hgood u hu
        _ = ε' * (#K : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hsdiff_lb : (1 - 4 * ε') * (#K : ℝ) ^ 2 ≤ ∑ u ∈ K, (#(K \ P.part u) : ℝ) := by
      calc
        (1 - 4 * ε') * (#K : ℝ) ^ 2 = ∑ _u ∈ K, ((1 - 4 * ε') * (#K : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ u ∈ K, (#(K \ P.part u) : ℝ) := by
            refine Finset.sum_le_sum fun u huK ↦ ?_
            have hpart_PK : P.part u ∈ P_K := Finset.mem_filter.mpr
              ⟨P.part_mem.mpr (hKS huK), ⟨u, Finset.mem_inter.mpr ⟨huK, P.mem_part (hKS huK)⟩⟩⟩
            have hle_max : #(K ∩ P.part u) ≤ #A₁ := hC₁_max (P.part u) hpart_PK
            have hpart_eq : (#(K \ P.part u) : ℝ) + (#(K ∩ P.part u) : ℝ) = (#K : ℝ) := by
              exact_mod_cast Finset.card_sdiff_add_card_inter K (P.part u)
            have hle_maxR : (#(K ∩ P.part u) : ℝ) ≤ (#A₁ : ℝ) := Nat.cast_le.mpr hle_max
            linarith
    rw [Finset.sum_sub_distrib] at htotR
    have hneg : (6 * ε' - 1) * (#K : ℝ) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hKpos)
    linarith

/-- **Lemma `lem:C'-minus-K` (L692)** under the general cross-edge hypothesis (holds both before
and after atom expansion, L704): if `K ⊆ C' ∈ P.parts` for optimal `P` and
`∑_{u ∈ K} |N_S(u) \ K| ≤ ε' |K|^2`, then `|C' \ K| ≤ 2 ε' |K|`. -/
theorem opt_cluster_sdiff_le_of_cross_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    {S K C' : Finset V} (hKne : K.Nonempty) {P : Finpartition S}
    (hopt : IsOptimalClusteringOn G S P) (hC' : C' ∈ P.parts) (hKC' : K ⊆ C')
    {ε' : ℝ} (hcross : ∑ u ∈ K, (#(closedNeighborOn G S u \ K) : ℝ) ≤ ε' * (#K : ℝ) ^ 2) :
    (#(C' \ K) : ℝ) ≤ 2 * ε' * (#K : ℝ) := by
  have hsp := opt_split_part_le G hopt hC' hKC'
  have hsub : ∑ u ∈ K, (#(closedNeighborOn G S u ∩ (C' \ K)) : ℝ) ≤
      ∑ u ∈ K, (#(closedNeighborOn G S u \ K) : ℝ) := by
    refine Finset.sum_le_sum fun u _ ↦ Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦ ?_)
    exact Finset.mem_sdiff.mpr
      ⟨(Finset.mem_inter.mp hx).1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2⟩
  have hKpos : (0 : ℝ) < (#K : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hKne)
  nlinarith

/-- **Lemma `lem:C'-minus-K` (L692)**: for any nonempty `ε'`-good cluster `K ⊆ C' ∈ P.parts` in an
optimal clustering `P`, `|C' \ K| ≤ 2 ε' |K|`. -/
theorem opt_cluster_sdiff_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {S K C' : Finset V} (hKne : K.Nonempty) {P : Finpartition S}
    (hopt : IsOptimalClusteringOn G S P) (hC' : C' ∈ P.parts) (hKC' : K ⊆ C')
    {ε' : ℝ} (hgood : IsGoodClusterOn G S ε' K) :
    (#(C' \ K) : ℝ) ≤ 2 * ε' * (#K : ℝ) := by
  refine opt_cluster_sdiff_le_of_cross_edges G hKne hopt hC' hKC' ?_
  calc
    ∑ u ∈ K, (#(closedNeighborOn G S u \ K) : ℝ)
        ≤ ∑ u ∈ K, (#(closedNeighborOn G S u ∆ K) : ℝ) :=
          Finset.sum_le_sum fun u _ ↦ Nat.cast_le.mpr (Finset.card_le_card fun _ hx ↦
            Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx)))
    _ ≤ ∑ _u ∈ K, (ε' * (#K : ℝ)) :=
          Finset.sum_le_sum fun u hu ↦ (isGoodClusterOn_iff G S ε' K).mp hgood u hu
    _ = ε' * (#K : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end PartitionSurgeryAndGoodCluster

section AtomExpansion

variable {V : Type*} [DecidableEq V]

/-- Normalized external neighborhood size `α_v = |N_S(v) \ K| / |K|` (L702). -/
noncomputable def alphaParamOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S K : Finset V) (v : V) : ℝ :=
  (#(closedNeighborOn G S v \ K) : ℝ) / (#K : ℝ)

/-- Normalized internal neighborhood size `β_v = |N_S(v) ∩ K| / |K|` (L702). -/
noncomputable def betaParamOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S K : Finset V) (v : V) : ℝ :=
  (#(closedNeighborOn G S v ∩ K) : ℝ) / (#K : ℝ)

/-- Inclusion probability `p_v = β_v / (1 + α_v)` for `v ∈ S \ K` (L711). -/
noncomputable def atomIncludeProbOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S K : Finset V) (v : V) : ℝ :=
  betaParamOn G S K v / (1 + alphaParamOn G S K v)

theorem alphaParamOn_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (S K : Finset V) (v : V) :
    0 ≤ alphaParamOn G S K v :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem betaParamOn_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (S K : Finset V) (v : V) :
    0 ≤ betaParamOn G S K v :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem betaParamOn_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {K : Finset V} (hKne : K.Nonempty) (v : V) :
    betaParamOn G S K v ≤ 1 := by
  unfold betaParamOn
  have hKpos : (0 : ℝ) < (#K : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hKne)
  rw [div_le_one hKpos]
  exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)

theorem atomIncludeProbOn_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (S K : Finset V) (v : V) : 0 ≤ atomIncludeProbOn G S K v :=
  div_nonneg (betaParamOn_nonneg G S K v) (by linarith [alphaParamOn_nonneg G S K v])

theorem atomIncludeProbOn_le_beta (G : SimpleGraph V) [DecidableRel G.Adj]
    (S K : Finset V) (v : V) : atomIncludeProbOn G S K v ≤ betaParamOn G S K v := by
  unfold atomIncludeProbOn
  have h1 : 1 ≤ 1 + alphaParamOn G S K v := by linarith [alphaParamOn_nonneg G S K v]
  exact div_le_self (betaParamOn_nonneg G S K v) h1

theorem atomIncludeProbOn_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {K : Finset V} (hKne : K.Nonempty) (v : V) :
    atomIncludeProbOn G S K v ≤ 1 :=
  (atomIncludeProbOn_le_beta G S K v).trans (betaParamOn_le_one G S hKne v)

/-- Exact identity `α_v * |K| = |N_S(v) \ K|` when `K.Nonempty`. -/
theorem alphaParamOn_mul_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {K : Finset V} (hKne : K.Nonempty) (v : V) :
    alphaParamOn G S K v * (#K : ℝ) = (#(closedNeighborOn G S v \ K) : ℝ) := by
  unfold alphaParamOn
  have hKpos : (0 : ℝ) < (#K : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hKne)
  exact div_mul_cancel₀ _ (ne_of_gt hKpos)

/-- Exact identity `β_v * |K| = |N_S(v) ∩ K|` when `K.Nonempty`. -/
theorem betaParamOn_mul_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {K : Finset V} (hKne : K.Nonempty) (v : V) :
    betaParamOn G S K v * (#K : ℝ) = (#(closedNeighborOn G S v ∩ K) : ℝ) := by
  unfold betaParamOn
  have hKpos : (0 : ℝ) < (#K : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hKne)
  exact div_mul_cancel₀ _ (ne_of_gt hKpos)

/-- Exact identity `p_v * (1 + α_v) = β_v`. -/
theorem atomIncludeProbOn_mul_one_add_alpha (G : SimpleGraph V) [DecidableRel G.Adj]
    (S K : Finset V) (v : V) :
    atomIncludeProbOn G S K v * (1 + alphaParamOn G S K v) = betaParamOn G S K v := by
  unfold atomIncludeProbOn
  exact div_mul_cancel₀ _ (by linarith [alphaParamOn_nonneg G S K v])

/-- **Atom expansion procedure (L701–705)**: while there exists `v ∈ S \ K` with
`β_v > 1 - β_v + α_v + 2 ε'`, insert `v` into `K` and repeat. -/
noncomputable def expandAtomOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (ε' : ℝ) (K : Finset V) : Finset V :=
  @dite (Finset V)
    (∃ v ∈ S \ K,
      1 - betaParamOn G S K v + alphaParamOn G S K v + 2 * ε' < betaParamOn G S K v)
    (Classical.propDecidable _)
    (fun h ↦ expandAtomOn G S ε' (insert (Classical.choose h) K))
    (fun _ ↦ K)
termination_by #(S \ K)
decreasing_by
  have hv := Classical.choose_spec h
  have hss : S \ insert (Classical.choose h) K ⊂ S \ K := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.sdiff_subset_sdiff Subset.rfl (Finset.subset_insert _ _), fun heq ↦ ?_⟩
    have hmem : Classical.choose h ∈ S \ insert (Classical.choose h) K := heq.symm ▸ hv.1
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_self _ _)
  exact Finset.card_lt_card hss

/-- Single-step invariant of `expandAtomOn`: inserting a vertex `v ∈ S \ K` satisfying
`β_v > 1 - β_v + α_v + 2 ε'` preserves `K ⊆ C'` and the cross-edge bound `≤ ε' |K|^2`. -/
private theorem expandAtom_step_inv (G : SimpleGraph V) [DecidableRel G.Adj]
    {S K C' : Finset V} (hKS : K ⊆ S) (hKne : K.Nonempty)
    {P : Finpartition S} (hopt : IsOptimalClusteringOn G S P)
    (hC' : C' ∈ P.parts) (hKC' : K ⊆ C') {ε' : ℝ} (hε'0 : 0 ≤ ε')
    (hcross : ∑ u ∈ K, (#(closedNeighborOn G S u \ K) : ℝ) ≤ ε' * (#K : ℝ) ^ 2)
    {v : V} (hv : v ∈ S \ K)
    (hcond : 1 - betaParamOn G S K v + alphaParamOn G S K v + 2 * ε' < betaParamOn G S K v) :
    insert v K ⊆ C' ∧
      ∑ u ∈ insert v K, (#(closedNeighborOn G S u \ insert v K) : ℝ) ≤
        ε' * (#(insert v K) : ℝ) ^ 2 := by
  obtain ⟨hvS, hvK⟩ := Finset.mem_sdiff.mp hv
  have hKpos : (0 : ℝ) < (#K : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hKne)
  -- Part 1: `v ∈ C'`, else moving `{v}` into `C'` strictly improves `P`.
  have hvC' : v ∈ C' := by
    by_contra hv_notC'
    have hC'sdiff := opt_cluster_sdiff_le_of_cross_edges G hKne hopt hC' hKC' hcross
    have hdisj : Disjoint ({v} : Finset V) C' :=
      Finset.disjoint_singleton_left.mpr hv_notC'
    set P' := moveIntoPart P hC' (Finset.singleton_subset_iff.mpr hvS)
    have hord_le : (orderedDisagreeCostOn G S P : ℤ) ≤ (orderedDisagreeCostOn G S P' : ℤ) := by
      have hcost := (isOptimalClusteringOn_iff G).mp hopt P'
      have h1 := two_mul_clusteringCostOn G S P
      have h2 := two_mul_clusteringCostOn G S P'
      omega
    have hdiff := moveIntoPart_cost_diff_le G P hC' (Finset.singleton_subset_iff.mpr hvS) hdisj
    have hv_self : ({v} : Finset V) \ closedNeighborOn G S v = ∅ := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hnot⟩; exact hnot (mem_closedNeighborOn_self hvS)
    rw [Finset.sum_singleton, Finset.sum_singleton, hv_self, Finset.card_empty,
      Nat.cast_zero, zero_add] at hdiff
    have hgeR : (0 : ℝ) ≤ (#(C' \ closedNeighborOn G S v) : ℝ) -
        (#(C' ∩ closedNeighborOn G S v) : ℝ) +
        (#((S \ (C' ∪ {v})) ∩ closedNeighborOn G S v) : ℝ) := by
      have hnn : (0 : ℤ) ≤ _ := le_trans (sub_nonneg.mpr hord_le) hdiff
      have hnn2 : (0 : ℤ) ≤ (#(C' \ closedNeighborOn G S v) : ℤ) -
          (#(C' ∩ closedNeighborOn G S v) : ℤ) +
          (#((S \ (C' ∪ {v})) ∩ closedNeighborOn G S v) : ℤ) := by linarith
      exact_mod_cast hnn2
    have h1 : (#(closedNeighborOn G S v ∩ K) : ℝ) ≤ (#(C' ∩ closedNeighborOn G S v) : ℝ) := by
      refine Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦ ?_)
      rw [Finset.mem_inter] at hx ⊢; exact ⟨hKC' hx.2, hx.1⟩
    have h2 : (#(C' \ closedNeighborOn G S v) : ℝ) ≤
        (#(K \ closedNeighborOn G S v) : ℝ) + (#(C' \ K) : ℝ) := by
      have hsub : C' \ closedNeighborOn G S v ⊆ (K \ closedNeighborOn G S v) ∪ (C' \ K) := by
        intro x hx; simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
        by_cases hxK : x ∈ K <;> tauto
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h3 : (#((S \ (C' ∪ {v})) ∩ closedNeighborOn G S v) : ℝ) ≤
        (#(closedNeighborOn G S v \ K) : ℝ) := by
      refine Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦ ?_)
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at hx ⊢
      exact ⟨hx.2, fun hxK ↦ hx.1.2 (Or.inl (hKC' hxK))⟩
    have hKpart : (#(K \ closedNeighborOn G S v) : ℝ) +
        (#(closedNeighborOn G S v ∩ K) : ℝ) = (#K : ℝ) := by
      rw [Finset.inter_comm]
      exact_mod_cast Finset.card_sdiff_add_card_inter K (closedNeighborOn G S v)
    have hβ := (betaParamOn_mul_card G S hKne v).symm
    have hα := (alphaParamOn_mul_card G S hKne v).symm
    have hlt : (1 - betaParamOn G S K v + alphaParamOn G S K v + 2 * ε' -
        betaParamOn G S K v) * (#K : ℝ) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hKpos
    linarith
  -- Part 2: cross-edges decrease because `β_v > α_v`.
  refine ⟨Finset.insert_subset hvC' hKC', ?_⟩
  have hβ_le : betaParamOn G S K v ≤ 1 := betaParamOn_le_one G S hKne v
  have hα_lt_β : alphaParamOn G S K v < betaParamOn G S K v := by linarith
  have hcard_lt : (#(closedNeighborOn G S v \ K) : ℝ) < (#(closedNeighborOn G S v ∩ K) : ℝ) := by
    unfold alphaParamOn betaParamOn at hα_lt_β
    exact (div_lt_div_iff_of_pos_right hKpos).mp hα_lt_β
  have hsplit_sum :
      ∑ u ∈ insert v K, (#(closedNeighborOn G S u \ insert v K) : ℝ) =
        (#(closedNeighborOn G S v \ insert v K) : ℝ) +
          ∑ u ∈ K, (#(closedNeighborOn G S u \ insert v K) : ℝ) :=
    Finset.sum_insert hvK
  have hK_drop : ∑ u ∈ K, (#(closedNeighborOn G S u \ insert v K) : ℝ) =
      (∑ u ∈ K, (#(closedNeighborOn G S u \ K) : ℝ)) -
        (#(closedNeighborOn G S v ∩ K) : ℝ) := by
    have hrow : ∀ u ∈ K, (#(closedNeighborOn G S u \ insert v K) : ℝ) =
        (#(closedNeighborOn G S u \ K) : ℝ) -
          (if u ∈ closedNeighborOn G S v then (1 : ℝ) else 0) := by
      intro u huK
      have heq : closedNeighborOn G S u \ insert v K = (closedNeighborOn G S u \ K).erase v := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      rw [heq]
      have hcomm : v ∈ closedNeighborOn G S u ↔ u ∈ closedNeighborOn G S v :=
        mem_closedNeighborOn_comm (hKS huK) hvS
      by_cases hmem : u ∈ closedNeighborOn G S v
      · have hvin : v ∈ closedNeighborOn G S u \ K :=
          Finset.mem_sdiff.mpr ⟨hcomm.mpr hmem, hvK⟩
        rw [Finset.card_erase_of_mem hvin, Nat.cast_sub (Finset.card_pos.mpr ⟨v, hvin⟩)]
        simp [hmem]
      · have hvnot : v ∉ closedNeighborOn G S u \ K := fun h ↦
          hmem (hcomm.mp (Finset.mem_sdiff.mp h).1)
        rw [Finset.erase_eq_of_notMem hvnot]; simp [hmem]
    rw [Finset.sum_congr rfl hrow, Finset.sum_sub_distrib, Finset.sum_boole]
    have hset : K.filter (· ∈ closedNeighborOn G S v) = closedNeighborOn G S v ∩ K := by
      ext u; simp [Finset.mem_filter, Finset.mem_inter, and_comm]
    rw [hset]
  have hv_le : (#(closedNeighborOn G S v \ insert v K) : ℝ) ≤
      (#(closedNeighborOn G S v \ K) : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card
      (Finset.sdiff_subset_sdiff Subset.rfl (Finset.subset_insert _ _)))
  have hK_le : (#K : ℝ) ≤ (#(insert v K) : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_insert _ _))
  have hsq : ε' * (#K : ℝ) ^ 2 ≤ ε' * (#(insert v K) : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le 2) hε'0
  linarith

/-- **Lemma `lem:atom-expansion` (L706)**:
Starting from a nonempty `ε'`-good cluster `K ⊆ S` (`0 ≤ ε' < 1/6`), let
`K' = expandAtomOn G S ε' K`. Then `K ⊆ K' ⊆ S`, `K'` satisfies the stopping condition
`2 β_v ≤ 1 + α_v + 2 ε'` for all `v ∈ S \ K'`, `K'` is contained in the optimal cluster `C'`
containing `K`, and the cross-edges between `K'` and `S \ K'` are at most `ε' |K'|^2`. -/
theorem atom_expansion_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    {S K : Finset V} (hKS : K ⊆ S) (hKne : K.Nonempty)
    {ε' : ℝ} (hε'0 : 0 ≤ ε') (hε' : ε' < 1 / 6) (hgood : IsGoodClusterOn G S ε' K)
    {P : Finpartition S} (hopt : IsOptimalClusteringOn G S P) :
    let K' := expandAtomOn G S ε' K
    K ⊆ K' ∧ K' ⊆ S ∧
      (∀ v ∈ S \ K',
        2 * betaParamOn G S K' v ≤ 1 + alphaParamOn G S K' v + 2 * ε') ∧
      (∃ C' ∈ P.parts, K' ⊆ C') ∧
      ∑ u ∈ K', (#(closedNeighborOn G S u \ K') : ℝ) ≤ ε' * (#K' : ℝ) ^ 2 := by
  obtain ⟨C', hC', hKC'⟩ := good_cluster_subset_opt G hKS hKne hε' hgood hopt
  have hcross0 : ∑ u ∈ K, (#(closedNeighborOn G S u \ K) : ℝ) ≤ ε' * (#K : ℝ) ^ 2 := by
    calc
      ∑ u ∈ K, (#(closedNeighborOn G S u \ K) : ℝ)
          ≤ ∑ u ∈ K, (#(closedNeighborOn G S u ∆ K) : ℝ) :=
            Finset.sum_le_sum fun u _ ↦ Nat.cast_le.mpr (Finset.card_le_card fun _ hx ↦
              Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx)))
      _ ≤ ∑ _u ∈ K, (ε' * (#K : ℝ)) :=
            Finset.sum_le_sum fun u hu ↦ (isGoodClusterOn_iff G S ε' K).mp hgood u hu
      _ = ε' * (#K : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  suffices hrec : ∀ (n : ℕ) (A : Finset V), #(S \ A) = n → A ⊆ S → A.Nonempty → A ⊆ C' →
      (∑ u ∈ A, (#(closedNeighborOn G S u \ A) : ℝ) ≤ ε' * (#A : ℝ) ^ 2) →
      let K' := expandAtomOn G S ε' A
      A ⊆ K' ∧ K' ⊆ S ∧
        (∀ v ∈ S \ K', 2 * betaParamOn G S K' v ≤ 1 + alphaParamOn G S K' v + 2 * ε') ∧
        K' ⊆ C' ∧
        ∑ u ∈ K', (#(closedNeighborOn G S u \ K') : ℝ) ≤ ε' * (#K' : ℝ) ^ 2 by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hrec #(S \ K) K rfl hKS hKne hKC' hcross0
    exact ⟨h1, h2, h3, ⟨C', hC', h4⟩, h5⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hn hAS hAne hAC' hcr
    unfold expandAtomOn
    split_ifs with h
    · set v := Classical.choose h
      have hv := Classical.choose_spec h
      have hstep := expandAtom_step_inv G hAS hAne hopt hC' hAC' hε'0 hcr hv.1 hv.2
      have hvS : v ∈ S := (Finset.mem_sdiff.mp hv.1).1
      have hlt : #(S \ insert v A) < n := by
        rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq ↦ ?_⟩)
        · exact Finset.sdiff_subset_sdiff Subset.rfl (Finset.subset_insert _ _)
        · have : v ∈ S \ insert v A := heq.symm ▸ hv.1
          exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_self _ _)
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih #(S \ insert v A) hlt (insert v A) rfl
        (Finset.insert_subset hvS hAS) (Finset.insert_nonempty v A) hstep.1 hstep.2
      exact ⟨(Finset.subset_insert v A).trans h1, h2, h3, h4, h5⟩
    · refine ⟨Subset.rfl, hAS, ?_, hAC', hcr⟩
      intro v hv
      push Not at h
      linarith [h v hv]

end AtomExpansion

end Papers.arxiv_2603_12052

end
