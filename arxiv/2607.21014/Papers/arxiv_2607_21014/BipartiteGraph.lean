module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shodasakshari Vidya, Chandan Anand, Prasad
   Krishnan, "Weak Private Information Retrieval for Graph-based Storage", arXiv:2607.21014
   (v1), https://arxiv.org/abs/2607.21014. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2607_21014.Rate
public import Papers.arxiv_2607_21014.MIMonotonicity
public import Papers.arxiv_2607_21014.MaxLeakage

/-!
# Complete Bipartite Graphs ($K_{N_1, N_2}$): Structure, Tradeoff, and Star Boundary

This module formalizes Section V-C (`subsec:bipartite`) of `arXiv:2607.21014v1` on
$K_{N_1, N_2} = \mathrm{completeBipartiteGraph}\ (\mathrm{Fin}\ N_1)\ (\mathrm{Fin}\ N_2)$ with
$1 \le N_2 \le N_1$. All results rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_21014.card_edgeFinset_completeBipartiteGraph`,
  `Papers.arxiv_2607_21014.indepNum_completeBipartiteGraph`,
  `Papers.arxiv_2607_21014.bipartitePartition`,
  `Papers.arxiv_2607_21014.bipartitePartition_isLargest`: graph parameters and canonical
  two-part largest sequential independent-set partition.
* `Papers.arxiv_2607_21014.numParts_completeBipartiteGraph`,
  `Papers.arxiv_2607_21014.firstPart_lastPart_cases_completeBipartiteGraph`,
  `Papers.arxiv_2607_21014.firstPart_completeBipartiteGraph_of_lt`,
  `Papers.arxiv_2607_21014.lastPart_completeBipartiteGraph_of_lt`: structural classification and
  degrees for every `IsLargest` partition.
* `Papers.arxiv_2607_21014.miLeakage_completeBipartiteGraph_firstPart`,
  `Papers.arxiv_2607_21014.maxLeakage_completeBipartiteGraph_firstPart`,
  `Papers.arxiv_2607_21014.miLeakage_completeBipartiteGraph_eq`,
  `Papers.arxiv_2607_21014.maxLeakage_completeBipartiteGraph_eq`,
  `Papers.arxiv_2607_21014.miLeakage_completeBipartiteGraph_lastPart`,
  `Papers.arxiv_2607_21014.maxLeakage_completeBipartiteGraph_lastPart_closed`,
  `Papers.arxiv_2607_21014.maxLeakage_completeBipartiteGraph_lastPart_of_eq_one`,
  `Papers.arxiv_2607_21014.bipartiteDownloadFormula`,
  `Papers.arxiv_2607_21014.expectedDownload_completeBipartiteGraph`,
  `Papers.arxiv_2607_21014.rate_completeBipartiteGraph`: Theorem 5 (`thm:bip_tradeoff`) and the
  $N_2 = 1$ star boundary.
* `Papers.arxiv_2607_21014.expectedDownload_completeBipartiteGraph_half`,
  `Papers.arxiv_2607_21014.rate_completeBipartiteGraph_half`,
  `Papers.arxiv_2607_21014.expectedDownload_completeBipartiteGraph_one`,
  `Papers.arxiv_2607_21014.rate_completeBipartiteGraph_one`: Remark 7 (`eq:bip_boundary`).

## Source correspondence

* Section V-C (`subsec:bipartite`, `subsubsec:bip_partition`, `subsubsec:bip_leakage`), Theorem 5
  (`thm:bip_tradeoff`, `eq:bip_leak_A`, `eq:bip_max`, `eq:bip_mi`, `eq:bip_download`,
  `eq:bip_null_B`), and Remark 7 (`eq:bip_boundary`) of `main.tex`.

## Formalization Notes

* In Theorem 5(ii) (`eq:bip_max`), when $N_2 = 1$ (star $K_{N_1, 1}$), every side-$B$ hub has
  $U_n = N_1 = K$, so `eq:bip_max` strictly overestimates maximal leakage on $(1/2, 1)$; the exact
  value on $[1/2, 1]$ is $\log_2(\mathrm{maxLeakagePolySum}\ p\ (N_1 - 1))$ ($0$ if $N_1 = 1$).
  For $2 \le N_2$, `eq:bip_max` holds on $[1/2, 1)$ (and `maxLeakagePolySum p N₁` on $[1/2, 1]$).
-/

public section

namespace Papers.arxiv_2607_21014

open scoped BigOperators

section BipartiteStructure

/-- The edge set of `completeBipartiteGraph (Fin N₁) (Fin N₂)` has cardinality `N₁ * N₂`. -/
theorem card_edgeFinset_completeBipartiteGraph (N₁ N₂ : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj] :
    (completeBipartiteGraph (Fin N₁) (Fin N₂)).edgeFinset.card = N₁ * N₂ := by
  rw [← show (Finset.univ : Finset (Fin N₁ × Fin N₂)).card = N₁ * N₂ by simp]; symm
  refine Finset.card_bij (fun p _ ↦ s(Sum.inl p.1, Sum.inr p.2))
    (fun _ _ ↦ by simp [SimpleGraph.mem_edgeFinset, completeBipartiteGraph_adj])
    (fun _ _ _ _ h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
      · exact Prod.ext (Sum.inl.inj h₁) (Sum.inr.inj h₂)
      · exact absurd h₁ Sum.inl_ne_inr)
    fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj u v :=
      SimpleGraph.mem_edgeFinset.mp he
    rcases u with i | j <;> rcases v with k | l
    · simp [completeBipartiteGraph_adj] at hadj
    · exact ⟨(i, l), Finset.mem_univ _, rfl⟩
    · exact ⟨(k, j), Finset.mem_univ _, Sym2.eq_swap⟩
    · simp [completeBipartiteGraph_adj] at hadj

/-- `completeBipartiteGraph (Fin N₁) (Fin N₂)` has nonempty edge set when `1 ≤ N₁` and `1 ≤ N₂`.
-/
theorem edgeFinset_nonempty_completeBipartiteGraph {N₁ N₂ : ℕ} (h₁ : 1 ≤ N₁) (h₂ : 1 ≤ N₂)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj] :
    (completeBipartiteGraph (Fin N₁) (Fin N₂)).edgeFinset.Nonempty :=
  ⟨s(Sum.inl ⟨0, h₁⟩, Sum.inr ⟨0, h₂⟩), by
    simp [SimpleGraph.mem_edgeFinset, completeBipartiteGraph_adj]⟩

theorem neighborFinset_completeBipartiteGraph_inl {N₁ N₂ : ℕ} (i : Fin N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj] :
    (completeBipartiteGraph (Fin N₁) (Fin N₂)).neighborFinset (Sum.inl i) =
      Finset.univ.image Sum.inr := by
  ext v; rcases v with k | j <;> simp [SimpleGraph.mem_neighborFinset, completeBipartiteGraph_adj]

theorem neighborFinset_completeBipartiteGraph_inr {N₁ N₂ : ℕ} (j : Fin N₂)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj] :
    (completeBipartiteGraph (Fin N₁) (Fin N₂)).neighborFinset (Sum.inr j) =
      Finset.univ.image Sum.inl := by
  ext v; rcases v with i | l <;> simp [SimpleGraph.mem_neighborFinset, completeBipartiteGraph_adj]

theorem degree_completeBipartiteGraph_inl {N₁ N₂ : ℕ} (i : Fin N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj] :
    (completeBipartiteGraph (Fin N₁) (Fin N₂)).degree (Sum.inl i) = N₂ := by
  rw [SimpleGraph.degree, neighborFinset_completeBipartiteGraph_inl,
    Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]

theorem degree_completeBipartiteGraph_inr {N₁ N₂ : ℕ} (j : Fin N₂)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj] :
    (completeBipartiteGraph (Fin N₁) (Fin N₂)).degree (Sum.inr j) = N₁ := by
  rw [SimpleGraph.degree, neighborFinset_completeBipartiteGraph_inr,
    Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]

theorem isIndepSet_image_inl (N₁ N₂ : ℕ) :
    (completeBipartiteGraph (Fin N₁) (Fin N₂)).IsIndepSet
      ((Finset.univ.image Sum.inl : Finset (Fin N₁ ⊕ Fin N₂)) : Set (Fin N₁ ⊕ Fin N₂)) := by
  intro u hu v hv _
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
  obtain ⟨_, rfl⟩ := hu; obtain ⟨_, rfl⟩ := hv; simp [completeBipartiteGraph_adj]

theorem isIndepSet_image_inr (N₁ N₂ : ℕ) :
    (completeBipartiteGraph (Fin N₁) (Fin N₂)).IsIndepSet
      ((Finset.univ.image Sum.inr : Finset (Fin N₁ ⊕ Fin N₂)) : Set (Fin N₁ ⊕ Fin N₂)) := by
  intro u hu v hv _
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hu hv
  obtain ⟨_, rfl⟩ := hu; obtain ⟨_, rfl⟩ := hv; simp [completeBipartiteGraph_adj]

/-- Every independent set of a complete bipartite graph lies within one of the two parts. -/
theorem isIndepSet_subset_left_or_right {N₁ N₂ : ℕ} {S : Finset (Fin N₁ ⊕ Fin N₂)}
    (hS : (completeBipartiteGraph (Fin N₁) (Fin N₂)).IsIndepSet (S : Set (Fin N₁ ⊕ Fin N₂))) :
    S ⊆ Finset.univ.image Sum.inl ∨ S ⊆ Finset.univ.image Sum.inr := by
  by_cases hR : ∃ j : Fin N₂, Sum.inr j ∈ S
  · right; obtain ⟨j, hj⟩ := hR; intro v hv; rcases v with i | k
    · exact absurd (by simp [completeBipartiteGraph_adj] :
        (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj (Sum.inl i) (Sum.inr j))
        (hS hv hj Sum.inl_ne_inr)
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  · left; push Not at hR; intro v hv; rcases v with i | j
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · exact absurd hv (hR j)

theorem card_le_of_isIndepSet_completeBipartiteGraph {N₁ N₂ : ℕ} (h₁₂ : N₂ ≤ N₁)
    {S : Finset (Fin N₁ ⊕ Fin N₂)}
    (hS : (completeBipartiteGraph (Fin N₁) (Fin N₂)).IsIndepSet (S : Set (Fin N₁ ⊕ Fin N₂))) :
    S.card ≤ N₁ := by
  rcases isIndepSet_subset_left_or_right hS with hL | hR
  · exact (Finset.card_le_card hL).trans
      (by rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin])
  · exact ((Finset.card_le_card hR).trans
      (by rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin])).trans h₁₂

/-- Independence number of $K_{N_1, N_2}$: $\alpha(K_{N_1, N_2}) = N_1$ when $N_2 \le N_1$. -/
theorem indepNum_completeBipartiteGraph {N₁ N₂ : ℕ} (h₁₂ : N₂ ≤ N₁) :
    (completeBipartiteGraph (Fin N₁) (Fin N₂)).indepNum = N₁ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := (completeBipartiteGraph (Fin N₁) (Fin N₂)).exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    exact card_le_of_isIndepSet_completeBipartiteGraph h₁₂ hS.isIndepSet
  · calc N₁ = (Finset.univ.image (Sum.inl : Fin N₁ → Fin N₁ ⊕ Fin N₂)).card := by
          rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
      _ ≤ (completeBipartiteGraph (Fin N₁) (Fin N₂)).indepNum :=
          (isIndepSet_image_inl N₁ N₂).card_le_indepNum

/-- Canonical two-part sequential independent-set partition of `completeBipartiteGraph (Fin N₁)
(Fin N₂)` placing side $A$ (`Sum.inl`) first and side $B$ (`Sum.inr`) second. -/
def bipartitePartition (N₁ N₂ : ℕ) (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁) :
    SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂)) where
  numParts := 2
  parts s := if s.val = 0 then Finset.univ.image Sum.inl else Finset.univ.image Sum.inr
  parts_nonempty s := by
    fin_cases s
    · exact ⟨Sum.inl ⟨0, by omega⟩, by simp⟩
    · exact ⟨Sum.inr ⟨0, by omega⟩, by simp⟩
  pairwise_disjoint s t hst := by
    fin_cases s <;> fin_cases t
    · exact absurd rfl hst
    · exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by rcases v with i | j <;> simp at hv₁ hv₂
    · exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by rcases v with i | j <;> simp at hv₁ hv₂
    · exact absurd rfl hst
  biUnion_eq_univ := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    rcases v with i | j
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  isIndepSet_parts s := by
    fin_cases s
    · simpa using isIndepSet_image_inl N₁ N₂
    · simpa using isIndepSet_image_inr N₁ N₂
  exists_adj_of_lt s t hst v hv := by
    fin_cases s <;> fin_cases t
    · exact absurd hst (lt_irrefl _)
    · rcases v with i | j
      · simp at hv
      · exact ⟨Sum.inl ⟨0, by omega⟩, by simp, by simp [completeBipartiteGraph_adj]⟩
    · exact absurd hst (by decide)
    · exact absurd hst (lt_irrefl _)

theorem bipartitePartition_numParts (N₁ N₂ : ℕ) (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁) :
    (bipartitePartition N₁ N₂ h₂ h₁₂).numParts = 2 := by rfl

theorem bipartitePartition_parts_zero (N₁ N₂ : ℕ) (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    (h : 0 < (bipartitePartition N₁ N₂ h₂ h₁₂).numParts) :
    (bipartitePartition N₁ N₂ h₂ h₁₂).parts ⟨0, h⟩ = Finset.univ.image Sum.inl := by rfl

theorem bipartitePartition_parts_one (N₁ N₂ : ℕ) (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    (h : 1 < (bipartitePartition N₁ N₂ h₂ h₁₂).numParts) :
    (bipartitePartition N₁ N₂ h₂ h₁₂).parts ⟨1, h⟩ = Finset.univ.image Sum.inr := by rfl

theorem bipartitePartition_firstPart (N₁ N₂ : ℕ) (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁) :
    (bipartitePartition N₁ N₂ h₂ h₁₂).firstPart = Finset.univ.image Sum.inl := by
  have hpos : 0 < (bipartitePartition N₁ N₂ h₂ h₁₂).numParts := by
    rw [bipartitePartition_numParts]; decide
  rw [SeqIndepPartition.firstPart_of_pos _ hpos, bipartitePartition_parts_zero]

theorem bipartitePartition_lastPart (N₁ N₂ : ℕ) (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁) :
    (bipartitePartition N₁ N₂ h₂ h₁₂).lastPart = Finset.univ.image Sum.inr := by
  have hpos : 0 < (bipartitePartition N₁ N₂ h₂ h₁₂).numParts := by
    rw [bipartitePartition_numParts]; decide
  have hlast : (⟨(bipartitePartition N₁ N₂ h₂ h₁₂).numParts - 1, Nat.sub_lt hpos zero_lt_one⟩ :
      Fin (bipartitePartition N₁ N₂ h₂ h₁₂).numParts) =
      ⟨1, by rw [bipartitePartition_numParts]; decide⟩ := by
    apply Fin.ext
    change (bipartitePartition N₁ N₂ h₂ h₁₂).numParts - 1 = 1
    rw [bipartitePartition_numParts]
  rw [SeqIndepPartition.lastPart_of_pos _ hpos, hlast, bipartitePartition_parts_one]

/-- The canonical partition `bipartitePartition N₁ N₂ h₂ h₁₂` is a largest sequential
independent-set partition of $K_{N_1, N_2}$. -/
theorem bipartitePartition_isLargest (N₁ N₂ : ℕ) (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁) :
    (bipartitePartition N₁ N₂ h₂ h₁₂).IsLargest := by
  rw [SeqIndepPartition.isLargest_iff]; intro s S hS hle
  have hlt : s.val < 2 := (bipartitePartition_numParts N₁ N₂ h₂ h₁₂) ▸ s.isLt
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hs0 | hs1
  · rw [show s = ⟨0, by rw [bipartitePartition_numParts]; decide⟩ from
        Fin.ext (Nat.lt_one_iff.mp hs0),
      bipartitePartition_parts_zero,
      Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
    exact card_le_of_isIndepSet_completeBipartiteGraph h₁₂ hS
  · rw [show s = ⟨1, by rw [bipartitePartition_numParts]; decide⟩ from Fin.ext hs1,
      bipartitePartition_parts_one]
    refine Finset.card_le_card fun v hv ↦ ?_
    rcases v with i | j
    · have hmem : Sum.inl i ∈ (bipartitePartition N₁ N₂ h₂ h₁₂).firstPart := by
        rw [bipartitePartition_firstPart]; simp
      have h0 : ((bipartitePartition N₁ N₂ h₂ h₁₂).partIdx (Sum.inl i)).val = 0 :=
        ((bipartitePartition N₁ N₂ h₂ h₁₂).mem_firstPart_iff_partIdx_val_eq_zero _).mp hmem
      have h1 : s.val ≤ ((bipartitePartition N₁ N₂ h₂ h₁₂).partIdx (Sum.inl i)).val := hle _ hv
      omega
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

private lemma completeBipartiteGraph_structure_core {N₁ N₂ : ℕ} (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest) :
    P.numParts = 2 ∧
      ((P.firstPart = Finset.univ.image Sum.inl ∧ P.lastPart = Finset.univ.image Sum.inr) ∨
        (N₁ = N₂ ∧ P.firstPart = Finset.univ.image Sum.inr ∧
          P.lastPart = Finset.univ.image Sum.inl)) := by
  have hpos_N₁ : 0 < N₁ := by omega
  have hpos_N₂ : 0 < N₂ := by omega
  have : Nonempty (Fin N₁ ⊕ Fin N₂) := ⟨Sum.inl ⟨0, hpos_N₁⟩⟩
  have hne_idx : (P.partIdx (Sum.inl ⟨0, hpos_N₁⟩)).val ≠
      (P.partIdx (Sum.inr ⟨0, hpos_N₂⟩)).val :=
    Fin.val_ne_of_ne (P.partIdx_ne_of_adj (by simp [completeBipartiteGraph_adj]))
  have h2_le : 2 ≤ P.numParts := by
    have h₁ := (P.partIdx (Sum.inl ⟨0, hpos_N₁⟩)).isLt
    have h₂ := (P.partIdx (Sum.inr ⟨0, hpos_N₂⟩)).isLt; omega
  have h0 : 0 < P.numParts := by omega
  let s0 : Fin P.numParts := ⟨0, h0⟩
  let s1 : Fin P.numParts := ⟨1, by omega⟩
  have hfirst_card : P.firstPart.card = N₁ := by
    rw [hP.card_firstPart_eq_indepNum, indepNum_completeBipartiteGraph h₁₂]
  have hdisj01 : Disjoint P.firstPart (P.parts s1) := by
    rw [P.firstPart_of_pos h0]
    exact P.pairwise_disjoint (show s0 ≠ s1 by simp [s0, s1, Fin.ext_iff])
  have hfinish : ∀ (A B : Finset (Fin N₁ ⊕ Fin N₂)),
      P.firstPart = A → A ∪ B = Finset.univ → Disjoint A B →
        (completeBipartiteGraph (Fin N₁) (Fin N₂)).IsIndepSet (B : Set (Fin N₁ ⊕ Fin N₂)) →
        P.numParts = 2 ∧ P.lastPart = B := by
    intro A B hA huniv hAB hB_indep
    have hsub1 : P.parts s1 ⊆ B := fun v hv ↦
      (Finset.mem_union.mp (huniv ▸ Finset.mem_univ v)).resolve_left
        (hA ▸ Finset.disjoint_right.mp hdisj01 hv)
    have hle1 : ∀ v ∈ B, s1 ≤ P.partIdx v := fun v hv ↦ by
      have hne0 : (P.partIdx v).val ≠ 0 := mt (P.mem_firstPart_iff_partIdx_val_eq_zero v).mpr
        (hA ▸ Finset.disjoint_right.mp hAB hv)
      change 1 ≤ (P.partIdx v).val; omega
    have hparts1_eq : P.parts s1 = B :=
      Finset.eq_of_subset_of_card_le hsub1 (P.isLargest_iff.mp hP s1 B hB_indep hle1)
    have hnum : P.numParts = 2 := by
      by_contra hne2
      let s2 : Fin P.numParts := ⟨2, by omega⟩
      obtain ⟨w, hw⟩ := P.parts_nonempty s2
      rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ w) with hwA | hwB
      · exact Finset.disjoint_left.mp
          (P.pairwise_disjoint (show s0 ≠ s2 by simp [s0, s2, Fin.ext_iff]))
          (by rwa [← P.firstPart_of_pos h0, hA]) hw
      · exact Finset.disjoint_left.mp
          (P.pairwise_disjoint (show s1 ≠ s2 by simp [s1, s2, Fin.ext_iff]))
          (by rwa [hparts1_eq]) hw
    have hsl : (⟨P.numParts - 1, Nat.sub_lt h0 zero_lt_one⟩ : Fin P.numParts) = s1 :=
      Fin.ext (by dsimp [s1]; omega)
    exact ⟨hnum, by rw [P.lastPart_of_pos h0, hsl, hparts1_eq]⟩
  have huniv_LR : (Finset.univ.image (Sum.inl : Fin N₁ → Fin N₁ ⊕ Fin N₂)) ∪
      Finset.univ.image Sum.inr = Finset.univ := by ext v; rcases v with i | j <;> simp
  have hdisj_LR : Disjoint (Finset.univ.image (Sum.inl : Fin N₁ → Fin N₁ ⊕ Fin N₂))
      (Finset.univ.image Sum.inr) :=
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by rcases v with i | j <;> simp at hv₁ hv₂
  rcases isIndepSet_subset_left_or_right P.isIndepSet_firstPart with hL | hR
  · have hfirst_eq : P.firstPart = Finset.univ.image Sum.inl :=
      Finset.eq_of_subset_of_card_le hL
        (by rw [hfirst_card, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin])
    obtain ⟨hnum, hlast⟩ := hfinish _ _ hfirst_eq huniv_LR hdisj_LR (isIndepSet_image_inr N₁ N₂)
    exact ⟨hnum, Or.inl ⟨hfirst_eq, hlast⟩⟩
  · have hN1_le_N2 : N₁ ≤ N₂ := by
      calc N₁ = P.firstPart.card := hfirst_card.symm
        _ ≤ (Finset.univ.image (Sum.inr : Fin N₂ → Fin N₁ ⊕ Fin N₂)).card := Finset.card_le_card hR
        _ = N₂ := by rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
    have hN_eq : N₁ = N₂ := le_antisymm hN1_le_N2 h₁₂
    have hfirst_eq : P.firstPart = Finset.univ.image Sum.inr :=
      Finset.eq_of_subset_of_card_le hR (by
        rw [hfirst_card, Finset.card_image_of_injective _ Sum.inr_injective,
          Finset.card_fin, hN_eq])
    obtain ⟨hnum, hlast⟩ := hfinish _ _ hfirst_eq
      (by rw [Finset.union_comm]; exact huniv_LR) hdisj_LR.symm (isIndepSet_image_inl N₁ N₂)
    exact ⟨hnum, Or.inr ⟨hN_eq, hfirst_eq, hlast⟩⟩

/-- Every largest sequential independent-set partition of $K_{N_1, N_2}$ ($1 \le N_2 \le N_1$) has
exactly $\kappa = 2$ parts. -/
theorem numParts_completeBipartiteGraph {N₁ N₂ : ℕ} (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest) :
    P.numParts = 2 :=
  (completeBipartiteGraph_structure_core h₂ h₁₂ hP).1

/-- Classification of the first and last parts of any largest sequential independent-set partition
of $K_{N_1, N_2}$ ($1 \le N_2 \le N_1$). -/
theorem firstPart_lastPart_cases_completeBipartiteGraph {N₁ N₂ : ℕ} (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest) :
    (P.firstPart = Finset.univ.image Sum.inl ∧ P.lastPart = Finset.univ.image Sum.inr) ∨
      (N₁ = N₂ ∧ P.firstPart = Finset.univ.image Sum.inr ∧
        P.lastPart = Finset.univ.image Sum.inl) :=
  (completeBipartiteGraph_structure_core h₂ h₁₂ hP).2

/-- When $N_2 < N_1$, every largest sequential independent-set partition of $K_{N_1, N_2}$ has
unique first part $\mathcal{I}_1 = \mathrm{side}\ A$. -/
theorem firstPart_completeBipartiteGraph_of_lt {N₁ N₂ : ℕ} (h₂ : 1 ≤ N₂) (h₁₂ : N₂ < N₁)
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest) :
    P.firstPart = Finset.univ.image Sum.inl := by
  rcases firstPart_lastPart_cases_completeBipartiteGraph h₂ h₁₂.le hP with ⟨h, -⟩ | ⟨_, -⟩
  · exact h
  · omega

/-- When $N_2 < N_1$, every largest sequential independent-set partition of $K_{N_1, N_2}$ has
unique last part $\mathcal{I}_2 = \mathrm{side}\ B$. -/
theorem lastPart_completeBipartiteGraph_of_lt {N₁ N₂ : ℕ} (h₂ : 1 ≤ N₂) (h₁₂ : N₂ < N₁)
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest) :
    P.lastPart = Finset.univ.image Sum.inr := by
  rcases firstPart_lastPart_cases_completeBipartiteGraph h₂ h₁₂.le hP with ⟨-, h⟩ | ⟨_, -⟩
  · exact h
  · omega

theorem card_firstPart_completeBipartiteGraph {N₁ N₂ : ℕ} (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest) :
    P.firstPart.card = N₁ := by
  rcases firstPart_lastPart_cases_completeBipartiteGraph h₂ h₁₂ hP with ⟨h, -⟩ | ⟨rfl, h, -⟩
  · rw [h, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
  · rw [h, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]

theorem card_lastPart_completeBipartiteGraph {N₁ N₂ : ℕ} (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest) :
    P.lastPart.card = N₂ := by
  rcases firstPart_lastPart_cases_completeBipartiteGraph h₂ h₁₂ hP with ⟨-, h⟩ | ⟨rfl, -, h⟩
  · rw [h, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
  · rw [h, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]

private lemma swap_lastPart_adj_iff {N₁ N₂ : ℕ} (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest)
    {n₁ n₂ : Fin N₁ ⊕ Fin N₂} (hn₁ : n₁ ∈ P.lastPart) (hn₂ : n₂ ∈ P.lastPart)
    (u v : Fin N₁ ⊕ Fin N₂) :
    (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj (Equiv.swap n₁ n₂ u) (Equiv.swap n₁ n₂ v) ↔
      (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj u v := by
  have hside : ∀ w : Fin N₁ ⊕ Fin N₂,
      (Equiv.swap n₁ n₂ w).isLeft = w.isLeft ∧ (Equiv.swap n₁ n₂ w).isRight = w.isRight := by
    have hsame : n₁.isLeft = n₂.isLeft ∧ n₁.isRight = n₂.isRight := by
      rcases firstPart_lastPart_cases_completeBipartiteGraph h₂ h₁₂ hP with
        ⟨_, hL⟩ | ⟨_, _, hL⟩ <;> rw [hL] at hn₁ hn₂ <;>
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hn₁ hn₂ <;>
        obtain ⟨_, rfl⟩ := hn₁ <;> obtain ⟨_, rfl⟩ := hn₂ <;> exact ⟨rfl, rfl⟩
    intro w; by_cases hw₁ : w = n₁
    · subst hw₁; simp [Equiv.swap_apply_left, hsame.1, hsame.2]
    · by_cases hw₂ : w = n₂
      · subst hw₂; simp [Equiv.swap_apply_right, hsame.1, hsame.2]
      · rw [Equiv.swap_apply_of_ne_of_ne hw₁ hw₂]; exact ⟨rfl, rfl⟩
  simp only [completeBipartiteGraph_adj, (hside u).1, (hside u).2, (hside v).1, (hside v).2]

section DegreeStructure

variable {N₁ N₂ : ℕ}

theorem degree_completeBipartiteGraph_of_mem_firstPart (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest)
    {n : Fin N₁ ⊕ Fin N₂} (hn : n ∈ P.firstPart) :
    (completeBipartiteGraph (Fin N₁) (Fin N₂)).degree n = N₂ := by
  rcases firstPart_lastPart_cases_completeBipartiteGraph h₂ h₁₂ hP with ⟨h, -⟩ | ⟨rfl, h, -⟩
  · rw [h] at hn; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hn
    obtain ⟨i, rfl⟩ := hn; exact degree_completeBipartiteGraph_inl i
  · rw [h] at hn; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hn
    obtain ⟨j, rfl⟩ := hn; exact degree_completeBipartiteGraph_inr j

theorem downstreamDeg_completeBipartiteGraph_of_mem_firstPart (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest)
    {n : Fin N₁ ⊕ Fin N₂} (hn : n ∈ P.firstPart) :
    P.downstreamDeg n = N₂ := by
  rw [P.downstreamDeg_eq_degree_of_mem_firstPart hn,
    degree_completeBipartiteGraph_of_mem_firstPart h₂ h₁₂ hP hn]

theorem upstreamDeg_completeBipartiteGraph_of_mem_firstPart
    (P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂)))
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {n : Fin N₁ ⊕ Fin N₂} (hn : n ∈ P.firstPart) :
    P.upstreamDeg n = 0 :=
  P.upstreamDeg_eq_zero_of_mem_firstPart hn

theorem degree_completeBipartiteGraph_of_mem_lastPart (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest)
    {n : Fin N₁ ⊕ Fin N₂} (hn : n ∈ P.lastPart) :
    (completeBipartiteGraph (Fin N₁) (Fin N₂)).degree n = N₁ := by
  rcases firstPart_lastPart_cases_completeBipartiteGraph h₂ h₁₂ hP with ⟨-, h⟩ | ⟨rfl, -, h⟩
  · rw [h] at hn; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hn
    obtain ⟨j, rfl⟩ := hn; exact degree_completeBipartiteGraph_inr j
  · rw [h] at hn; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hn
    obtain ⟨i, rfl⟩ := hn; exact degree_completeBipartiteGraph_inl i

theorem downstreamDeg_completeBipartiteGraph_of_mem_lastPart
    (P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂)))
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {n : Fin N₁ ⊕ Fin N₂} (hn : n ∈ P.lastPart) :
    P.downstreamDeg n = 0 :=
  P.downstreamDeg_eq_zero_of_mem_lastPart hn

theorem upstreamDeg_completeBipartiteGraph_of_mem_lastPart (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest)
    {n : Fin N₁ ⊕ Fin N₂} (hn : n ∈ P.lastPart) :
    P.upstreamDeg n = N₁ := by
  rw [P.upstreamDeg_eq_degree_of_mem_lastPart hn,
    degree_completeBipartiteGraph_of_mem_lastPart h₂ h₁₂ hP hn]

theorem upstreamNeighbors_completeBipartiteGraph_of_mem_lastPart (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest)
    {n : Fin N₁ ⊕ Fin N₂} (hn : n ∈ P.lastPart) :
    P.upstreamNeighbors n = P.firstPart := by
  have hn_idx : (P.partIdx n).val = 1 := by
    rw [(P.mem_lastPart_iff_partIdx_val_eq_pred n).mp hn,
      numParts_completeBipartiteGraph h₂ h₁₂ hP]
  ext m; rw [P.mem_upstreamNeighbors_iff]; constructor
  · rintro ⟨-, hlt⟩; change (P.partIdx m).val < (P.partIdx n).val at hlt; rw [hn_idx] at hlt
    exact (P.mem_firstPart_iff_partIdx_val_eq_zero m).mpr (Nat.lt_one_iff.mp hlt)
  · intro hm
    refine ⟨?_, Fin.lt_def.mpr ?_⟩
    · rcases firstPart_lastPart_cases_completeBipartiteGraph h₂ h₁₂ hP with
        ⟨hF, hL⟩ | ⟨_, hF, hL⟩ <;>
      · rw [hF] at hm; rw [hL] at hn
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hm hn
        obtain ⟨_, rfl⟩ := hm; obtain ⟨_, rfl⟩ := hn; simp [completeBipartiteGraph_adj]
    · rw [(P.mem_firstPart_iff_partIdx_val_eq_zero m).mp hm, hn_idx]; decide

end DegreeStructure

end BipartiteStructure

section BipartiteLeakage

variable {N₁ N₂ : ℕ}

/-- Theorem 5(i) (`thm:bip_tradeoff`, `eq:bip_leak_A`): side-$A$ MI leakage vanishes on `[0, 1]`. -/
theorem miLeakage_completeBipartiteGraph_firstPart (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    (P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂)))
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {n : Fin N₁ ⊕ Fin N₂} (hn : n ∈ P.firstPart) :
    miLeakage P p n = 0 :=
  miLeakage_eq_zero_of_mem_firstPart P
    (edgeFinset_nonempty_completeBipartiteGraph (by omega) h₂) hp hn

/-- Theorem 5(i) (`thm:bip_tradeoff`, `eq:bip_leak_A`): side-$A$ maximal leakage vanishes on
`[0, 1]`. -/
theorem maxLeakage_completeBipartiteGraph_firstPart (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    (P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂)))
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {n : Fin N₁ ⊕ Fin N₂} (hn : n ∈ P.firstPart) :
    maxLeakage P p n = 0 :=
  maxLeakage_eq_zero_of_mem_firstPart P
    (edgeFinset_nonempty_completeBipartiteGraph (by omega) h₂) hp hn

/-- Theorem 5(ii) (`thm:bip_tradeoff`): all side-$B$ servers have equal MI leakage on `[0, 1]`. -/
theorem miLeakage_completeBipartiteGraph_eq (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {n₁ n₂ : Fin N₁ ⊕ Fin N₂}
    (hn₁ : n₁ ∈ P.lastPart) (hn₂ : n₂ ∈ P.lastPart) :
    miLeakage P p n₁ = miLeakage P p n₂ := by
  have hE := edgeFinset_nonempty_completeBipartiteGraph (by omega : 1 ≤ N₁) h₂
  exact miLeakage_eq_of_upstreamDeg_eq P P hE hE hp rfl
    ((upstreamDeg_completeBipartiteGraph_of_mem_lastPart h₂ h₁₂ hP hn₁).trans
      (upstreamDeg_completeBipartiteGraph_of_mem_lastPart h₂ h₁₂ hP hn₂).symm)

/-- Theorem 5(ii) (`thm:bip_tradeoff`): all side-$B$ servers have equal maximal leakage on `[0, 1]`.
-/
theorem maxLeakage_completeBipartiteGraph_eq (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {n₁ n₂ : Fin N₁ ⊕ Fin N₂}
    (hn₁ : n₁ ∈ P.lastPart) (hn₂ : n₂ ∈ P.lastPart) :
    maxLeakage P p n₁ = maxLeakage P p n₂ := by
  have hE := edgeFinset_nonempty_completeBipartiteGraph (by omega : 1 ≤ N₁) h₂
  have hup₁ := upstreamNeighbors_completeBipartiteGraph_of_mem_lastPart h₂ h₁₂ hP hn₁
  have hup₂ := upstreamNeighbors_completeBipartiteGraph_of_mem_lastPart h₂ h₁₂ hP hn₂
  let τ : ↥(P.upstreamNeighbors n₁) ≃ ↥(P.upstreamNeighbors n₂) :=
    ⟨fun m ↦ ⟨m.1, by rw [hup₂, ← hup₁]; exact m.2⟩,
     fun m ↦ ⟨m.1, by rw [hup₁, ← hup₂]; exact m.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let σ : Fin N₁ ⊕ Fin N₂ ≃ Fin N₁ ⊕ Fin N₂ := Equiv.swap n₁ n₂
  have hswap : ∀ e : Sym2 (Fin N₁ ⊕ Fin N₂), Sym2.map σ (Sym2.map σ e) = e := fun e ↦ by
    induction e using Sym2.ind with | _ a b => simp [σ]
  have hσ_mem : ∀ e ∈ (completeBipartiteGraph (Fin N₁) (Fin N₂)).edgeFinset,
      Sym2.map σ e ∈ (completeBipartiteGraph (Fin N₁) (Fin N₂)).edgeFinset := fun e he ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact (swap_lastPart_adj_iff h₂ h₁₂ hP hn₁ hn₂ u v).mpr he
  let φ : ↥(completeBipartiteGraph (Fin N₁) (Fin N₂)).edgeFinset ≃
      ↥(completeBipartiteGraph (Fin N₁) (Fin N₂)).edgeFinset :=
    ⟨fun e ↦ ⟨Sym2.map σ e.1, hσ_mem e.1 e.2⟩, fun e ↦ ⟨Sym2.map σ e.1, hσ_mem e.1 e.2⟩,
     fun e ↦ Subtype.ext (hswap e.1), fun e ↦ Subtype.ext (hswap e.1)⟩
  have hdisj : Disjoint P.firstPart P.lastPart :=
    P.disjoint_firstPart_lastPart (by rw [numParts_completeBipartiteGraph h₂ h₁₂ hP])
  have hσ_fix : ∀ m : ↥(P.upstreamNeighbors n₁), σ m.1 = m.1 := fun m ↦ by
    have hmF : m.1 ∈ P.firstPart := by rw [← hup₁]; exact m.2
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ Finset.disjoint_left.mp hdisj hmF (by rw [h]; exact hn₁))
      (fun h ↦ Finset.disjoint_left.mp hdisj hmF (by rw [h]; exact hn₂))
  have hcond : ∀ e (qu : ↥(P.upstreamNeighbors n₁) → ZMod 2),
      upQueryCondProb P p n₂ (φ e) (qu ∘ τ.symm) = upQueryCondProb P p n₁ e qu := fun e qu ↦ by
    rw [upQueryCondProb_def, upQueryCondProb_def, ← τ.prod_comp]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hrhs : s((τ m).1, n₂) = Sym2.map σ s(m.1, n₁) := by
      change s(m.1, n₂) = s(σ m.1, σ n₁); rw [hσ_fix m]; simp [σ]
    have hsym : (Sym2.map σ (e : Sym2 (Fin N₁ ⊕ Fin N₂)) = s((τ m).1, n₂)) ↔
        ((e : Sym2 (Fin N₁ ⊕ Fin N₂)) = s(m.1, n₁)) := by
      rw [hrhs]
      exact ⟨fun h ↦ by have h2 := congrArg (Sym2.map σ) h; rwa [hswap, hswap] at h2,
        congrArg (Sym2.map σ)⟩
    have hφ : (φ e : Sym2 (Fin N₁ ⊕ Fin N₂)) = Sym2.map σ (e : Sym2 (Fin N₁ ⊕ Fin N₂)) := rfl
    simp [hφ, hsym]
  let π : (↥(P.upstreamNeighbors n₁) → ZMod 2) ≃ (↥(P.upstreamNeighbors n₂) → ZMod 2) :=
    ⟨(· ∘ τ.symm), (· ∘ τ), fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  rw [maxLeakage_eq_logb_sum_sup_queryUp P hE hp n₁,
    maxLeakage_eq_logb_sum_sup_queryUp P hE hp n₂]
  congr 1; rw [← π.sum_comp]
  refine Finset.sum_congr rfl fun qu _ ↦
    le_antisymm (Finset.sup'_le _ _ fun e _ ↦ ?_) (Finset.sup'_le _ _ fun e _ ↦ ?_)
  · rw [← hcond e qu]
    exact Finset.le_sup' (fun e' ↦ upQueryCondProb P p n₂ e' (π qu)) (Finset.mem_univ (φ e))
  · have he := hcond (φ.symm e) qu; rw [φ.apply_symm_apply] at he
    change upQueryCondProb P p n₂ e (qu ∘ τ.symm) ≤ _
    rw [he]; exact Finset.le_sup' (fun e' ↦ upQueryCondProb P p n₁ e' qu) (Finset.mem_univ _)

/-- Theorem 5(ii) (`thm:bip_tradeoff`, `eq:bip_mi`): mutual information leakage at any side-$B$
server $n \in \mathcal{I}_2$. -/
theorem miLeakage_completeBipartiteGraph_lastPart (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {n : Fin N₁ ⊕ Fin N₂} (hn : n ∈ P.lastPart) :
    miLeakage P p n = queryUpEntropyBits P p n - (N₁ : ℝ) * binEntropyBits p := by
  have hE := edgeFinset_nonempty_completeBipartiteGraph (by omega : 1 ≤ N₁) h₂
  rw [miLeakage_eq_queryUpEntropyBits_sub P hE hp n,
    upstreamDeg_completeBipartiteGraph_of_mem_lastPart h₂ h₁₂ hP hn]

/-- Binomial-grouped expansion of $H(Q_n^{\uparrow})$ at a side-$B$ server $n \in \mathcal{I}_2$
using `upWeightProb (N₁ * N₂) N₁ p`. -/
theorem queryUpEntropyBits_completeBipartiteGraph_lastPart (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {n : Fin N₁ ⊕ Fin N₂} (hn : n ∈ P.lastPart) :
    queryUpEntropyBits P p n =
      - ∑ w ∈ Finset.range (N₁ + 1),
        (N₁.choose w : ℝ) *
          (upWeightProb (N₁ * N₂) N₁ p w * Real.logb 2 (upWeightProb (N₁ * N₂) N₁ p w)) := by
  have hE := edgeFinset_nonempty_completeBipartiteGraph (by omega : 1 ≤ N₁) h₂
  rw [queryUpEntropyBits_eq_sum_choose P hE hp n, card_edgeFinset_completeBipartiteGraph,
    upstreamDeg_completeBipartiteGraph_of_mem_lastPart h₂ h₁₂ hP hn]

/-- Theorem 5(ii) (`thm:bip_tradeoff`, `eq:bip_mi`): closed binomial-grouped MI leakage formula. -/
theorem miLeakage_completeBipartiteGraph_lastPart_eq_sum_choose (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {n : Fin N₁ ⊕ Fin N₂} (hn : n ∈ P.lastPart) :
    miLeakage P p n =
      (- ∑ w ∈ Finset.range (N₁ + 1),
        (N₁.choose w : ℝ) *
          (upWeightProb (N₁ * N₂) N₁ p w * Real.logb 2 (upWeightProb (N₁ * N₂) N₁ p w))) -
        (N₁ : ℝ) * binEntropyBits p := by
  rw [miLeakage_completeBipartiteGraph_lastPart h₂ h₁₂ hP hp hn,
    queryUpEntropyBits_completeBipartiteGraph_lastPart h₂ h₁₂ hP hp hn]

/-- Theorem 5(ii) polynomial form: for $2 \le N_2 \le N_1$, side-$B$ maximal leakage equals
$\log_2(\mathrm{maxLeakagePolySum}\ p\ N_1)$ on $[1/2, 1]$. -/
theorem maxLeakage_completeBipartiteGraph_lastPart_polySum (h₂ : 2 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest)
    {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) {n : Fin N₁ ⊕ Fin N₂} (hn : n ∈ P.lastPart) :
    maxLeakage P p n = Real.logb 2 (maxLeakagePolySum p N₁) := by
  have hE := edgeFinset_nonempty_completeBipartiteGraph (by omega : 1 ≤ N₁) (by omega : 1 ≤ N₂)
  have hU := upstreamDeg_completeBipartiteGraph_of_mem_lastPart (by omega : 1 ≤ N₂) h₁₂ hP hn
  have hlt : P.upstreamDeg n < (completeBipartiteGraph (Fin N₁) (Fin N₂)).edgeFinset.card := by
    rw [hU, card_edgeFinset_completeBipartiteGraph]; nlinarith
  rw [maxLeakage_eq_logb_polySum_of_upstreamDeg_lt P hE hp hlt, hU]

/-- Theorem 5(ii) (`thm:bip_tradeoff`, `eq:bip_max`): closed-form maximal leakage at any side-$B$
server when $2 \le N_2 \le N_1$ and $p \in [1/2, 1)$. -/
theorem maxLeakage_completeBipartiteGraph_lastPart_closed (h₂ : 2 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest)
    {p : ℝ} (hp : p ∈ Set.Ico (1 / 2 : ℝ) 1) {n : Fin N₁ ⊕ Fin N₂} (hn : n ∈ P.lastPart) :
    maxLeakage P p n = Real.logb 2 ((p + p ^ N₁ * (1 - 2 * p)) / (1 - p)) := by
  rw [maxLeakage_completeBipartiteGraph_lastPart_polySum h₂ h₁₂ hP ⟨hp.1, hp.2.le⟩ hn,
    maxLeakagePolySum_eq_div hp.2.ne]

/-- At $p = 1$, side-$B$ maximal leakage equals $\log_2(N_1 + 1)$ whenever $2 \le N_2 \le N_1$. -/
theorem maxLeakage_completeBipartiteGraph_lastPart_one (h₂ : 2 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest)
    {n : Fin N₁ ⊕ Fin N₂} (hn : n ∈ P.lastPart) :
    maxLeakage P 1 n = Real.logb 2 ((N₁ : ℝ) + 1) := by
  rw [maxLeakage_completeBipartiteGraph_lastPart_polySum h₂ h₁₂ hP (by norm_num) hn,
    maxLeakagePolySum_one]

/-- Star boundary $N_2 = 1$ ($U_n = N_1 = K$): on $K_{N_1, 1}$ ($1 \le N_1$), hub maximal leakage
equals $\log_2(\mathrm{maxLeakagePolySum}\ p\ (N_1 - 1))$ on $[1/2, 1]$. -/
theorem maxLeakage_completeBipartiteGraph_lastPart_of_eq_one (h₁ : 1 ≤ N₁) (hN₂ : N₂ = 1)
    [inst : DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest)
    {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) {n : Fin N₁ ⊕ Fin N₂} (hn : n ∈ P.lastPart) :
    maxLeakage P p n = Real.logb 2 (maxLeakagePolySum p (N₁ - 1)) := by
  subst hN₂
  have hE := edgeFinset_nonempty_completeBipartiteGraph h₁ le_rfl
  have hU := upstreamDeg_completeBipartiteGraph_of_mem_lastPart le_rfl h₁ hP hn
  have hUK : P.upstreamDeg n = (completeBipartiteGraph (Fin N₁) (Fin 1)).edgeFinset.card := by
    rw [hU, card_edgeFinset_completeBipartiteGraph, mul_one]
  rw [maxLeakage_eq_logb_polySum_of_upstreamDeg_eq P hE hp hUK, hU]

/-- Star boundary $N_1 = N_2 = 1$ ($K = 1$): hub maximal leakage vanishes for all $p \in [0, 1]$.
-/
theorem maxLeakage_completeBipartiteGraph_lastPart_one_one (hN₁ : N₁ = 1) (hN₂ : N₂ = 1)
    [inst : DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    (P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂)))
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (n : Fin N₁ ⊕ Fin N₂) :
    maxLeakage P p n = 0 := by
  subst hN₁ hN₂
  have hE := edgeFinset_nonempty_completeBipartiteGraph (N₁ := 1) (N₂ := 1) le_rfl le_rfl
  have hsub : Subsingleton ↥(completeBipartiteGraph (Fin 1) (Fin 1)).edgeFinset :=
    Fintype.card_le_one_iff_subsingleton.mp
      (by rw [Fintype.card_coe, card_edgeFinset_completeBipartiteGraph])
  have ⟨e₀, he₀⟩ := hE
  have hsup : ∀ qu : ↥(P.upstreamNeighbors n) → ZMod 2,
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Finset.Nonempty.to_subtype hE))
        (fun e ↦ upQueryCondProb P p n e qu) = upQueryCondProb P p n ⟨e₀, he₀⟩ qu := fun qu ↦
    le_antisymm (Finset.sup'_le _ _ fun e _ ↦ by rw [Subsingleton.elim e ⟨e₀, he₀⟩])
      (Finset.le_sup' (fun e ↦ upQueryCondProb P p n e qu) (Finset.mem_univ ⟨e₀, he₀⟩))
  rw [maxLeakage_eq_logb_sum_sup_queryUp P hE hp n]
  simp_rw [hsup, sum_upQueryCondProb_eq_one, Real.logb_one]

/-- Strict star-boundary gap for $N_2 = 1$ and $p \in (1/2, 1)$: hub maximal leakage is strictly
smaller than the paper's `eq:bip_max` expression. -/
theorem maxLeakage_completeBipartiteGraph_lastPart_lt_closed_of_eq_one (h₁ : 1 ≤ N₁) (hN₂ : N₂ = 1)
    [inst : DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest)
    {p : ℝ} (hp : p ∈ Set.Ioo (1 / 2 : ℝ) 1) {n : Fin N₁ ⊕ Fin N₂} (hn : n ∈ P.lastPart) :
    maxLeakage P p n < Real.logb 2 ((p + p ^ N₁ * (1 - 2 * p)) / (1 - p)) := by
  subst hN₂
  have hE := edgeFinset_nonempty_completeBipartiteGraph h₁ le_rfl
  have hU := upstreamDeg_completeBipartiteGraph_of_mem_lastPart le_rfl h₁ hP hn
  have hUK : P.upstreamDeg n = (completeBipartiteGraph (Fin N₁) (Fin 1)).edgeFinset.card := by
    rw [hU, card_edgeFinset_completeBipartiteGraph, mul_one]
  simpa [hU] using maxLeakage_lt_closed_of_upstreamDeg_eq P hE hp hUK

end BipartiteLeakage

section BipartiteDownloadAndRate

/-- Closed-form expected download formula (`eq:bip_download`) for $K_{N_1, N_2}$:
$N_1(1 - p) + N_2 - p^{N_1 - 1}[1 + p(N_2 - 2)]$. -/
noncomputable def bipartiteDownloadFormula (N₁ N₂ : ℕ) (p : ℝ) : ℝ :=
  (N₁ : ℝ) * (1 - p) + N₂ - p ^ (N₁ - 1) * (1 + p * ((N₂ : ℝ) - 2))

theorem bipartiteDownloadFormula_def (N₁ N₂ : ℕ) (p : ℝ) :
    bipartiteDownloadFormula N₁ N₂ p =
      (N₁ : ℝ) * (1 - p) + N₂ - p ^ (N₁ - 1) * (1 + p * ((N₂ : ℝ) - 2)) := by rfl

theorem bipartiteDownloadFormula_half {N₁ : ℕ} (h₁ : 1 ≤ N₁) (N₂ : ℕ) :
    bipartiteDownloadFormula N₁ N₂ (1 / 2) = (N₁ : ℝ) / 2 + N₂ - N₂ / 2 ^ N₁ := by
  rw [bipartiteDownloadFormula_def]
  have h2 : (1 / 2 : ℝ) ^ (N₁ - 1) * (1 / 2 : ℝ) = (2 ^ N₁ : ℝ)⁻¹ := by
    rw [← pow_succ, Nat.sub_add_cancel h₁, one_div, inv_pow]
  calc (N₁ : ℝ) * (1 - 1 / 2) + N₂ - (1 / 2 : ℝ) ^ (N₁ - 1) * (1 + 1 / 2 * ((N₂ : ℝ) - 2))
      = (N₁ : ℝ) / 2 + N₂ - N₂ * ((1 / 2 : ℝ) ^ (N₁ - 1) * (1 / 2 : ℝ)) := by ring
    _ = (N₁ : ℝ) / 2 + N₂ - N₂ / 2 ^ N₁ := by rw [h2, ← div_eq_mul_inv]

@[simp]
theorem bipartiteDownloadFormula_one (N₁ N₂ : ℕ) :
    bipartiteDownloadFormula N₁ N₂ 1 = 1 := by
  rw [bipartiteDownloadFormula_def]; ring

variable {N₁ N₂ : ℕ}

/-- Null-query probability $P(Q_n = \mathbf{0}) = p$ for any side-$A$ server $n \in \mathcal{I}_1$.
-/
theorem prob_query_eq_zero_completeBipartiteGraph_firstPart (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {n : Fin N₁ ⊕ Fin N₂} (hn : n ∈ P.firstPart) :
    (protocolMeasure (completeBipartiteGraph (Fin N₁) (Fin N₂)) p).real {ω | query P n ω = 0} =
      p := by
  have hE := edgeFinset_nonempty_completeBipartiteGraph (by omega : 1 ≤ N₁) h₂
  have hdeg : 0 < (completeBipartiteGraph (Fin N₁) (Fin N₂)).degree n := by
    rw [degree_completeBipartiteGraph_of_mem_firstPart h₂ h₁₂ hP hn]; omega
  exact prob_query_eq_zero_of_mem_firstPart_of_degree_pos P hE hp hn hdeg

/-- Exact null-query probability (`eq:bip_null_B`) for any side-$B$ server $n \in \mathcal{I}_2$:
$P(Q_n = \mathbf{0}) = p^{N_1 - 1}[1 + p(N_2 - 2)] / N_2$. -/
theorem prob_query_eq_zero_completeBipartiteGraph_lastPart (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {n : Fin N₁ ⊕ Fin N₂} (hn : n ∈ P.lastPart) :
    (protocolMeasure (completeBipartiteGraph (Fin N₁) (Fin N₂)) p).real {ω | query P n ω = 0} =
      p ^ (N₁ - 1) * (1 + p * ((N₂ : ℝ) - 2)) / N₂ := by
  have hE := edgeFinset_nonempty_completeBipartiteGraph (by omega : 1 ≤ N₁) h₂
  have hU := upstreamDeg_completeBipartiteGraph_of_mem_lastPart h₂ h₁₂ hP hn
  have h1U : 1 ≤ P.upstreamDeg n := by rw [hU]; omega
  rw [prob_query_eq_zero_of_downstreamDeg_zero P hE hp
      (P.downstreamDeg_eq_zero_of_mem_lastPart hn),
    upNullProb_eq_pow_pred_mul P h1U p, hU, card_edgeFinset_completeBipartiteGraph]
  have hN₁ : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN₂ : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hN₁, hN₂]; ring

/-- Theorem 5(iii) (`thm:bip_tradeoff`, `eq:bip_download`): expected total download on
$K_{N_1, N_2}$ for all $1 \le N_2 \le N_1$ and $p \in [1/2, 1]$. -/
theorem expectedDownload_completeBipartiteGraph (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest)
    {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    expectedDownload P p = bipartiteDownloadFormula N₁ N₂ p := by
  have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  have hE := edgeFinset_nonempty_completeBipartiteGraph (by omega : 1 ≤ N₁) h₂
  have hnum : P.numParts = 2 := numParts_completeBipartiteGraph h₂ h₁₂ hP
  have hpos : 0 < P.numParts := by omega
  let s0 : Fin P.numParts := ⟨0, hpos⟩
  let s1 : Fin P.numParts := ⟨P.numParts - 1, Nat.sub_lt hpos zero_lt_one⟩
  have hs_ne : s0 ≠ s1 := fun h ↦ by
    have hv := congrArg Fin.val h; change 0 = P.numParts - 1 at hv; omega
  let f : Fin N₁ ⊕ Fin N₂ → ℝ := fun n ↦
    (protocolMeasure (completeBipartiteGraph (Fin N₁) (Fin N₂)) p).real {ω | query P n ω = 0}
  have hsplit : (Finset.univ : Finset (Fin P.numParts)) = {s0, s1} := by
    ext s; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Fin.ext_iff]
    have hs : s.val < 2 := hnum ▸ s.isLt
    change s.val = 0 ∨ s.val = P.numParts - 1; omega
  have hsum_parts : (∑ n : Fin N₁ ⊕ Fin N₂, f n) =
      (∑ n ∈ P.firstPart, f n) + ∑ n ∈ P.lastPart, f n := by
    rw [P.sum_univ_eq_sum_parts, hsplit, Finset.sum_pair hs_ne,
      ← P.firstPart_of_pos hpos, ← P.lastPart_of_pos hpos]
  have hsum_first : (∑ n ∈ P.firstPart, f n) = (N₁ : ℝ) * p := by
    rw [Finset.sum_congr rfl fun n hn ↦
        prob_query_eq_zero_completeBipartiteGraph_firstPart h₂ h₁₂ hP hp01 hn,
      Finset.sum_const, card_firstPart_completeBipartiteGraph h₂ h₁₂ hP, nsmul_eq_mul]
  have hsum_last : (∑ n ∈ P.lastPart, f n) = p ^ (N₁ - 1) * (1 + p * ((N₂ : ℝ) - 2)) := by
    have hN₂ : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Finset.sum_congr rfl fun n hn ↦
        prob_query_eq_zero_completeBipartiteGraph_lastPart h₂ h₁₂ hP hp01 hn,
      Finset.sum_const, card_lastPart_completeBipartiteGraph h₂ h₁₂ hP, nsmul_eq_mul,
      mul_div_cancel₀ _ hN₂]
  rw [expectedDownload_eq_card_sub_sum_prob_query_eq_zero P hE hp01]
  change (Fintype.card (Fin N₁ ⊕ Fin N₂) : ℝ) - (∑ n : Fin N₁ ⊕ Fin N₂, f n) = _
  rw [hsum_parts, hsum_first, hsum_last, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    bipartiteDownloadFormula_def]
  push_cast; ring

/-- Theorem 5(iii) (`thm:bip_tradeoff`, `eq:bip_download`): achievable rate on $K_{N_1, N_2}$ for
all $1 \le N_2 \le N_1$ and $p \in [1/2, 1]$. -/
theorem rate_completeBipartiteGraph (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest)
    {p : ℝ} (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) :
    rate P p = 1 / bipartiteDownloadFormula N₁ N₂ p := by
  rw [rate_def, expectedDownload_completeBipartiteGraph h₂ h₁₂ hP hp]

/-- Remark 7 (`eq:bip_boundary`): expected download at the fair-coin boundary $p = 1/2$. -/
theorem expectedDownload_completeBipartiteGraph_half (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest) :
    expectedDownload P (1 / 2) = (N₁ : ℝ) / 2 + N₂ - N₂ / 2 ^ N₁ := by
  rw [expectedDownload_completeBipartiteGraph h₂ h₁₂ hP (by norm_num),
    bipartiteDownloadFormula_half (by omega : 1 ≤ N₁)]

/-- Remark 7 (`eq:bip_boundary`): achievable rate at the fair-coin boundary $p = 1/2$. -/
theorem rate_completeBipartiteGraph_half (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest) :
    rate P (1 / 2) = ((N₁ : ℝ) / 2 + N₂ - N₂ / 2 ^ N₁)⁻¹ := by
  rw [rate_def, expectedDownload_completeBipartiteGraph_half h₂ h₁₂ hP, one_div]

/-- Remark 7 (`eq:bip_boundary`): expected download at the deterministic endpoint $p = 1$. -/
theorem expectedDownload_completeBipartiteGraph_one (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest) :
    expectedDownload P 1 = 1 := by
  rw [expectedDownload_completeBipartiteGraph h₂ h₁₂ hP (by norm_num), bipartiteDownloadFormula_one]

/-- Remark 7 (`eq:bip_boundary`): achievable rate at the deterministic endpoint $p = 1$. -/
theorem rate_completeBipartiteGraph_one (h₂ : 1 ≤ N₂) (h₁₂ : N₂ ≤ N₁)
    [DecidableRel (completeBipartiteGraph (Fin N₁) (Fin N₂)).Adj]
    {P : SeqIndepPartition (completeBipartiteGraph (Fin N₁) (Fin N₂))} (hP : P.IsLargest) :
    rate P 1 = 1 := by
  rw [rate_def, expectedDownload_completeBipartiteGraph_one h₂ h₁₂ hP, div_one]

end BipartiteDownloadAndRate

end Papers.arxiv_2607_21014
