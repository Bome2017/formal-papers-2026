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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2607_21014.Rate

/-!
# Connected Six-Vertex Counterexample for `eq:download_exact`

This module constructs `counterexampleGraph6`, a connected 6-vertex simple graph with no isolated
vertices in which every largest sequential independent-set partition has $\kappa = 3$ and an
intermediate-block server ($4 \in \mathcal{I}_2$) with $d_4^{\downarrow} = 0$, proving that
`expectedDownload P (1 / 2) = 4 ≠ 33 / 8 = paperDownloadFormula counterexampleGraph6 P (1 / 2)`.
All results in this module rely solely on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_21014.counterexampleGraph6`,
  `Papers.arxiv_2607_21014.counterexampleGraph6_connected`,
  `Papers.arxiv_2607_21014.counterexampleGraph6_degree_pos`,
  `Papers.arxiv_2607_21014.counterexampleGraph6_indepNum`: connected 6-vertex simple graph with
  all degrees positive and $\alpha(\mathcal{G}) = 3$.
* `Papers.arxiv_2607_21014.counterexampleGraph6_firstPart_eq`,
  `Papers.arxiv_2607_21014.counterexampleGraph6_numParts_eq_three`,
  `Papers.arxiv_2607_21014.counterexampleGraph6_four_mem_secondPart`,
  `Papers.arxiv_2607_21014.counterexampleGraph6_downstreamDeg_four_eq_zero`: forced partition
  structure showing $4 \in \mathcal{I}_2$ with $\kappa = 3$ and $d_4^{\downarrow} = 0$ under every
  `IsLargest` partition.
* `Papers.arxiv_2607_21014.counterexampleGraph6_expectedDownload_half`,
  `Papers.arxiv_2607_21014.counterexampleGraph6_paperDownloadFormula_half`,
  `Papers.arxiv_2607_21014.counterexampleGraph6_expectedDownload_ne_paperDownloadFormula`:
  exact discrepancy `4 ≠ 33 / 8` at $p = 1/2$.

## Source correspondence

* Section III-B (`thm:mi_rate`, equation `eq:download_exact`, `main.tex:354–367`) and Section IV-A
  (`subsec:rate_biased`, equations `eq:null_mid`–`eq:null_last`, `main.tex:498–509`) of
  `main.tex`.
-/

public section

namespace Papers.arxiv_2607_21014

open scoped BigOperators

section Counterexample

/-- Explicit connected 6-vertex graph on `Fin 6` with edges
$\{\{0,1\}, \{0,2\}, \{0,3\}, \{1,2\}, \{1,3\}, \{2,4\}, \{4,5\}\}$, witnessing that an
intermediate server ($4 \in \mathcal{I}_2$ for $\kappa = 3$) can have zero downstream degree
under every `IsLargest` partition. -/
def counterexampleGraph6 : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 4)) ∨
    (u = 3 ∧ (v = 0 ∨ v = 1)) ∨
    (u = 4 ∧ (v = 2 ∨ v = 5)) ∨
    (u = 5 ∧ v = 4)
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp at h ⊢⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

theorem counterexampleGraph6_adj_def (u v : Fin 6) :
    counterexampleGraph6.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
      (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3)) ∨
      (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 4)) ∨
      (u = 3 ∧ (v = 0 ∨ v = 1)) ∨
      (u = 4 ∧ (v = 2 ∨ v = 5)) ∨
      (u = 5 ∧ v = 4) := by
  rfl

instance instDecidableRelCounterexampleGraph6Adj : DecidableRel counterexampleGraph6.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3)) ∨
    (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 4)) ∨
    (u = 3 ∧ (v = 0 ∨ v = 1)) ∨
    (u = 4 ∧ (v = 2 ∨ v = 5)) ∨
    (u = 5 ∧ v = 4)))

private lemma counterexampleGraph6_edgeFinset_eq :
    counterexampleGraph6.edgeFinset =
      {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 4), s(4, 5)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
      Finset.mem_singleton, Sym2.eq_iff]
    fin_cases u <;> fin_cases v <;> decide

theorem counterexampleGraph6_edgeFinset_card :
    counterexampleGraph6.edgeFinset.card = 7 := by
  rw [counterexampleGraph6_edgeFinset_eq]
  decide

theorem counterexampleGraph6_edgeFinset_nonempty :
    counterexampleGraph6.edgeFinset.Nonempty := by
  rw [← Finset.card_pos, counterexampleGraph6_edgeFinset_card]
  omega

theorem counterexampleGraph6_degree_pos (v : Fin 6) :
    0 < counterexampleGraph6.degree v := by
  have hadj : ∃ w : Fin 6, counterexampleGraph6.Adj v w := by
    fin_cases v
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨4, by decide⟩
  obtain ⟨w, hw⟩ := hadj
  exact Finset.card_pos.mpr ⟨w, (counterexampleGraph6.mem_neighborFinset v w).mpr hw⟩

theorem counterexampleGraph6_connected : counterexampleGraph6.Connected := by
  have h0 : ∀ v : Fin 6, counterexampleGraph6.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (u := 0) (v := 2) (by decide)).trans
        (SimpleGraph.Adj.reachable (u := 2) (v := 4) (by decide))
    · exact ((SimpleGraph.Adj.reachable (u := 0) (v := 2) (by decide)).trans
        (SimpleGraph.Adj.reachable (u := 2) (v := 4) (by decide))).trans
        (SimpleGraph.Adj.reachable (u := 4) (v := 5) (by decide))
  exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩

private lemma counterexampleGraph6_indepSet_235 :
    counterexampleGraph6.IsIndepSet (({2, 3, 5} : Finset (Fin 6)) : Set (Fin 6)) := by
  rw [SimpleGraph.isIndepSet_iff]
  intro u hu v hv _ hadj
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    exact absurd hadj (by decide)

private lemma counterexampleGraph6_indepSet_04 :
    counterexampleGraph6.IsIndepSet (({0, 4} : Finset (Fin 6)) : Set (Fin 6)) := by
  rw [SimpleGraph.isIndepSet_iff]
  intro u hu v hv _ hadj
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> exact absurd hadj (by decide)

private lemma card_le_two_of_avoid_pair {S : Finset (Fin 6)} (a b c : Fin 6)
    (hsub : S ⊆ {a, b, c}) (hbc : ¬ (b ∈ S ∧ c ∈ S)) : S.card ≤ 2 := by
  by_cases hb : b ∈ S
  · have hc : c ∉ S := fun hc ↦ hbc ⟨hb, hc⟩
    have hsub' : S ⊆ {a, b} := fun x hx ↦ by
      have hx' := hsub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
      rcases hx' with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hx hc
    exact (Finset.card_le_card hsub').trans Finset.card_le_two
  · have hsub' : S ⊆ {a, c} := fun x hx ↦ by
      have hx' := hsub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
      rcases hx' with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hx hb
      · exact Or.inr rfl
    exact (Finset.card_le_card hsub').trans Finset.card_le_two

private lemma counterexampleGraph6_indepSet_unique_three (S : Finset (Fin 6))
    (hS : counterexampleGraph6.IsIndepSet (S : Set (Fin 6))) (hcard : 3 ≤ S.card) :
    S = {2, 3, 5} := by
  rw [SimpleGraph.isIndepSet_iff] at hS
  have hno : ∀ u ∈ S, ∀ v ∈ S, ¬ counterexampleGraph6.Adj u v :=
    fun u hu v hv hadj ↦ hS hu hv hadj.ne hadj
  have h0 : (0 : Fin 6) ∉ S := fun h0 ↦ by
    have hdec : ∀ x : Fin 6, ¬ counterexampleGraph6.Adj 0 x →
        x ∈ ({0, 4, 5} : Finset (Fin 6)) := by decide
    have hsub : S ⊆ {0, 4, 5} := fun x hx ↦ hdec x (hno 0 h0 x hx)
    have h45 : ¬ ((4 : Fin 6) ∈ S ∧ (5 : Fin 6) ∈ S) :=
      fun ⟨h4, h5⟩ ↦ hno 4 h4 5 h5 (by decide)
    have := card_le_two_of_avoid_pair 0 4 5 hsub h45
    omega
  have h1 : (1 : Fin 6) ∉ S := fun h1 ↦ by
    have hdec : ∀ x : Fin 6, ¬ counterexampleGraph6.Adj 1 x →
        x ∈ ({1, 4, 5} : Finset (Fin 6)) := by decide
    have hsub : S ⊆ {1, 4, 5} := fun x hx ↦ hdec x (hno 1 h1 x hx)
    have h45 : ¬ ((4 : Fin 6) ∈ S ∧ (5 : Fin 6) ∈ S) :=
      fun ⟨h4, h5⟩ ↦ hno 4 h4 5 h5 (by decide)
    have := card_le_two_of_avoid_pair 1 4 5 hsub h45
    omega
  have h4 : (4 : Fin 6) ∉ S := fun h4 ↦ by
    have hdec : ∀ x : Fin 6, x ≠ 0 → x ≠ 1 → ¬ counterexampleGraph6.Adj 4 x →
        x ∈ ({3, 4} : Finset (Fin 6)) := by decide
    have hsub : S ⊆ {3, 4} := fun x hx ↦
      hdec x (fun h ↦ h0 (h ▸ hx)) (fun h ↦ h1 (h ▸ hx)) (hno 4 h4 x hx)
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  have hdec235 : ∀ x : Fin 6, x ≠ 0 → x ≠ 1 → x ≠ 4 →
      x ∈ ({2, 3, 5} : Finset (Fin 6)) := by decide
  have hsub235 : S ⊆ {2, 3, 5} := fun x hx ↦
    hdec235 x (fun h ↦ h0 (h ▸ hx)) (fun h ↦ h1 (h ▸ hx)) (fun h ↦ h4 (h ▸ hx))
  have hcard235 : ({2, 3, 5} : Finset (Fin 6)).card = 3 := by decide
  exact Finset.eq_of_subset_of_card_le hsub235 (by omega)

private lemma counterexampleGraph6_indepSet_sub_014 (S : Finset (Fin 6))
    (hsub : S ⊆ {0, 1, 4}) (hS : counterexampleGraph6.IsIndepSet (S : Set (Fin 6)))
    (hcard : 2 ≤ S.card) :
    S = {0, 4} ∨ S = {1, 4} := by
  rw [SimpleGraph.isIndepSet_iff] at hS
  have h01 : ¬ ((0 : Fin 6) ∈ S ∧ (1 : Fin 6) ∈ S) :=
    fun ⟨h0, h1⟩ ↦ hS h0 h1 (by decide) (by decide)
  by_cases h0 : (0 : Fin 6) ∈ S
  · left
    have h1 : (1 : Fin 6) ∉ S := fun h1 ↦ h01 ⟨h0, h1⟩
    have hsub' : S ⊆ {0, 4} := fun x hx ↦ by
      have hx' := hsub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
      rcases hx' with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hx h1
      · exact Or.inr rfl
    exact Finset.eq_of_subset_of_card_le hsub' (by simpa using hcard)
  · right
    have hsub' : S ⊆ {1, 4} := fun x hx ↦ by
      have hx' := hsub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
      rcases hx' with rfl | rfl | rfl
      · exact absurd hx h0
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact Finset.eq_of_subset_of_card_le hsub' (by simpa using hcard)

theorem counterexampleGraph6_indepNum : counterexampleGraph6.indepNum = 3 := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := counterexampleGraph6.exists_isNIndepSet_indepNum
    by_contra hlt
    have hcard : 3 ≤ S.card := by
      have h3 : 3 < counterexampleGraph6.indepNum := by omega
      rw [← hS.card_eq] at h3
      omega
    have heq := counterexampleGraph6_indepSet_unique_three S hS.isIndepSet hcard
    have hcard3 : S.card = 3 := by rw [heq]; decide
    have := hS.card_eq
    omega
  · have h3 : ({2, 3, 5} : Finset (Fin 6)).card = 3 := by decide
    rw [← h3]
    exact counterexampleGraph6_indepSet_235.card_le_indepNum

theorem counterexampleGraph6_firstPart_eq
    {P : SeqIndepPartition counterexampleGraph6} (hP : P.IsLargest) :
    P.firstPart = {2, 3, 5} := by
  have hpos : 0 < P.numParts := P.numParts_pos
  have hcard : 3 ≤ P.firstPart.card := by
    rw [P.firstPart_of_pos hpos]
    have h3 : ({2, 3, 5} : Finset (Fin 6)).card = 3 := by decide
    rw [← h3]
    exact P.isLargest_iff.mp hP ⟨0, hpos⟩ {2, 3, 5} counterexampleGraph6_indepSet_235
      fun _ _ ↦ Nat.zero_le _
  exact counterexampleGraph6_indepSet_unique_three P.firstPart P.isIndepSet_firstPart hcard

private lemma counterexampleGraph6_secondPart_cases
    {P : SeqIndepPartition counterexampleGraph6} (hP : P.IsLargest) :
    let h2 : 2 ≤ P.numParts := P.two_le_numParts counterexampleGraph6_edgeFinset_nonempty
    P.parts ⟨1, by omega⟩ = {0, 4} ∨ P.parts ⟨1, by omega⟩ = {1, 4} := by
  intro h2
  have h0 : 0 < P.numParts := by omega
  let s0 : Fin P.numParts := ⟨0, h0⟩
  let s1 : Fin P.numParts := ⟨1, by omega⟩
  have hfirst : P.parts s0 = {2, 3, 5} := by
    rw [← P.firstPart_of_pos h0]
    exact counterexampleGraph6_firstPart_eq hP
  have hdisj : Disjoint (P.parts s0) (P.parts s1) :=
    P.pairwise_disjoint (fun h ↦ by simp [s0, s1] at h)
  have hsub : P.parts s1 ⊆ {0, 1, 4} := fun v hv ↦ by
    have hnot : v ∉ ({2, 3, 5} : Finset (Fin 6)) := hfirst ▸ Finset.disjoint_right.mp hdisj hv
    have hdec : ∀ x : Fin 6, x ∉ ({2, 3, 5} : Finset (Fin 6)) → x ∈ ({0, 1, 4} : Finset (Fin 6)) :=
      by decide
    exact hdec v hnot
  have hge_s1 : ∀ v ∈ ({0, 4} : Finset (Fin 6)), s1 ≤ P.partIdx v := fun v hv ↦ by
    have hdec : ∀ x ∈ ({0, 4} : Finset (Fin 6)), x ∉ ({2, 3, 5} : Finset (Fin 6)) := by decide
    have hnot_first : v ∉ P.firstPart := by
      rw [counterexampleGraph6_firstPart_eq hP]
      exact hdec v hv
    have hne0 : (P.partIdx v).val ≠ 0 :=
      mt (P.mem_firstPart_iff_partIdx_val_eq_zero v).mpr hnot_first
    change 1 ≤ (P.partIdx v).val
    omega
  have hcard : 2 ≤ (P.parts s1).card := by
    have h2' : ({0, 4} : Finset (Fin 6)).card = 2 := by decide
    rw [← h2']
    exact P.isLargest_iff.mp hP s1 {0, 4} counterexampleGraph6_indepSet_04 hge_s1
  exact counterexampleGraph6_indepSet_sub_014 (P.parts s1) hsub (P.isIndepSet_parts s1) hcard

theorem counterexampleGraph6_numParts_eq_three
    {P : SeqIndepPartition counterexampleGraph6} (hP : P.IsLargest) :
    P.numParts = 3 := by
  have h2 : 2 ≤ P.numParts := P.two_le_numParts counterexampleGraph6_edgeFinset_nonempty
  have hsum : (∑ s : Fin P.numParts, (P.parts s).card) = 6 := by simpa using P.sum_card_parts
  have hcard0 : (P.parts ⟨0, by omega⟩).card = 3 := by
    rw [← P.firstPart_of_pos (by omega), counterexampleGraph6_firstPart_eq hP]; decide
  have hcard1 : (P.parts ⟨1, by omega⟩).card = 2 := by
    rcases counterexampleGraph6_secondPart_cases hP with h | h <;> rw [h] <;> decide
  by_contra hne3
  rcases lt_or_gt_of_ne hne3 with hlt | hgt
  · have h2eq : P.numParts = 2 := by omega
    have huniv : (Finset.univ : Finset (Fin P.numParts)) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext s
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
      omega
    have hne01 : (⟨0, by omega⟩ : Fin P.numParts) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    rw [huniv, Finset.sum_pair hne01] at hsum
    omega
  · have h4 : 4 ≤ P.numParts := by omega
    let S : Finset (Fin P.numParts) :=
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
    have hle : ∑ s ∈ S, (P.parts s).card ≤ ∑ s : Fin P.numParts, (P.parts s).card :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    have hS : ∑ s ∈ S, (P.parts s).card =
        (P.parts ⟨0, by omega⟩).card + (P.parts ⟨1, by omega⟩).card +
          (P.parts ⟨2, by omega⟩).card + (P.parts ⟨3, by omega⟩).card := by
      dsimp only [S]
      rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp [Fin.ext_iff]),
        Finset.sum_pair (by simp [Fin.ext_iff])]
      ring
    have hc2 : 1 ≤ (P.parts ⟨2, by omega⟩).card := Finset.card_pos.mpr (P.parts_nonempty _)
    have hc3 : 1 ≤ (P.parts ⟨3, by omega⟩).card := Finset.card_pos.mpr (P.parts_nonempty _)
    omega

theorem counterexampleGraph6_four_mem_secondPart
    {P : SeqIndepPartition counterexampleGraph6} (hP : P.IsLargest) :
    (4 : Fin 6) ∈ P.parts ⟨1, by rw [counterexampleGraph6_numParts_eq_three hP]; omega⟩ := by
  rcases counterexampleGraph6_secondPart_cases hP with h | h <;> rw [h] <;> decide

private lemma counterexampleGraph6_deg_characterization
    {P : SeqIndepPartition counterexampleGraph6} (hP : P.IsLargest) :
    ∃ v_mid v_last : Fin 6,
      ((v_mid = 0 ∧ v_last = 1) ∨ (v_mid = 1 ∧ v_last = 0)) ∧
      P.upstreamDeg v_mid = 2 ∧ P.downstreamDeg v_mid = 1 ∧
      P.upstreamDeg v_last = 3 ∧ P.downstreamDeg v_last = 0 ∧
      P.upstreamDeg 4 = 2 ∧ P.downstreamDeg 4 = 0 ∧
      v_last ∈ P.lastPart ∧ v_mid ∉ P.lastPart ∧ (4 : Fin 6) ∉ P.lastPart := by
  have h3 : P.numParts = 3 := counterexampleGraph6_numParts_eq_three hP
  let s0 : Fin P.numParts := ⟨0, by omega⟩
  let s1 : Fin P.numParts := ⟨1, by omega⟩
  let s2 : Fin P.numParts := ⟨2, by omega⟩
  have hparts0 : P.parts s0 = {2, 3, 5} := by
    rw [← P.firstPart_of_pos (by omega)]
    exact counterexampleGraph6_firstPart_eq hP
  have hidx2 : (P.partIdx 2).val = 0 := by
    rw [P.partIdx_eq_of_mem (by rw [hparts0]; decide)]
  have hidx3 : (P.partIdx 3).val = 0 := by
    rw [P.partIdx_eq_of_mem (by rw [hparts0]; decide)]
  have hidx5 : (P.partIdx 5).val = 0 := by
    rw [P.partIdx_eq_of_mem (by rw [hparts0]; decide)]
  have hdisj02 : Disjoint (P.parts s0) (P.parts s2) :=
    P.pairwise_disjoint (fun h ↦ by simp [s0, s2] at h)
  have hdisj12 : Disjoint (P.parts s1) (P.parts s2) :=
    P.pairwise_disjoint (fun h ↦ by simp [s1, s2] at h)
  have deg_eq_filter : ∀ (idx : Fin 6 → ℕ), (∀ v, (P.partIdx v).val = idx v) →
      (∀ v, P.upstreamDeg v = (Finset.univ.filter fun m ↦
        counterexampleGraph6.Adj v m ∧ idx m < idx v).card) ∧
      (∀ v, P.downstreamDeg v = (Finset.univ.filter fun m ↦
        counterexampleGraph6.Adj v m ∧ idx v < idx m).card) := fun idx hidx ↦ ⟨fun v ↦ by
    rw [P.upstreamDeg_def, P.upstreamNeighbors_def]; congr 1; ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    change counterexampleGraph6.Adj v m ∧ (P.partIdx m).val < (P.partIdx v).val ↔ _
    rw [hidx m, hidx v], fun v ↦ by
    rw [P.downstreamDeg_def, P.downstreamNeighbors_def]; congr 1; ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    change counterexampleGraph6.Adj v m ∧ (P.partIdx v).val < (P.partIdx m).val ↔ _
    rw [hidx m, hidx v]⟩
  rcases counterexampleGraph6_secondPart_cases hP with hs1 | hs1
  · have hs1' : P.parts s1 = {0, 4} := hs1
    have hidx0 : (P.partIdx 0).val = 1 := by rw [P.partIdx_eq_of_mem (by rw [hs1']; decide)]
    have hidx4 : (P.partIdx 4).val = 1 := by rw [P.partIdx_eq_of_mem (by rw [hs1']; decide)]
    obtain ⟨w, hw⟩ := P.parts_nonempty s2
    have hw_not0 : w ∉ ({2, 3, 5} : Finset (Fin 6)) := hparts0 ▸ Finset.disjoint_right.mp hdisj02 hw
    have hw_not1 : w ∉ ({0, 4} : Finset (Fin 6)) := hs1' ▸ Finset.disjoint_right.mp hdisj12 hw
    have hw1 : w = 1 := by
      have hdec : ∀ x : Fin 6, x ∉ ({2, 3, 5} : Finset (Fin 6)) →
          x ∉ ({0, 4} : Finset (Fin 6)) → x = 1 := by decide
      exact hdec w hw_not0 hw_not1
    have hidx1 : (P.partIdx 1).val = 2 := by rw [P.partIdx_eq_of_mem (hw1 ▸ hw)]
    let idx : Fin 6 → ℕ := fun v ↦ if v = 0 ∨ v = 4 then 1 else if v = 1 then 2 else 0
    have hidx : ∀ v : Fin 6, (P.partIdx v).val = idx v := fun v ↦ by
      fin_cases v <;> simp [idx, hidx0, hidx1, hidx2, hidx3, hidx4, hidx5]
    obtain ⟨hu, hd⟩ := deg_eq_filter idx hidx
    refine ⟨0, 1, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hu 0, show (Finset.univ.filter fun m ↦ counterexampleGraph6.Adj 0 m ∧ idx m < idx 0) =
        {2, 3} by ext m; fin_cases m <;> decide]; decide
    · rw [hd 0, show (Finset.univ.filter fun m ↦ counterexampleGraph6.Adj 0 m ∧ idx 0 < idx m) =
        {1} by ext m; fin_cases m <;> decide]; decide
    · rw [hu 1, show (Finset.univ.filter fun m ↦ counterexampleGraph6.Adj 1 m ∧ idx m < idx 1) =
        {0, 2, 3} by ext m; fin_cases m <;> decide]; decide
    · rw [hd 1, show (Finset.univ.filter fun m ↦ counterexampleGraph6.Adj 1 m ∧ idx 1 < idx m) =
        ∅ by ext m; fin_cases m <;> decide]; decide
    · rw [hu 4, show (Finset.univ.filter fun m ↦ counterexampleGraph6.Adj 4 m ∧ idx m < idx 4) =
        {2, 5} by ext m; fin_cases m <;> decide]; decide
    · rw [hd 4, show (Finset.univ.filter fun m ↦ counterexampleGraph6.Adj 4 m ∧ idx 4 < idx m) =
        ∅ by ext m; fin_cases m <;> decide]; decide
    · rw [P.mem_lastPart_iff_partIdx_val_eq_pred, hidx1, h3]
    · rw [P.mem_lastPart_iff_partIdx_val_eq_pred, hidx0, h3]; norm_num
    · rw [P.mem_lastPart_iff_partIdx_val_eq_pred, hidx4, h3]; norm_num
  · have hs1' : P.parts s1 = {1, 4} := hs1
    have hidx1 : (P.partIdx 1).val = 1 := by rw [P.partIdx_eq_of_mem (by rw [hs1']; decide)]
    have hidx4 : (P.partIdx 4).val = 1 := by rw [P.partIdx_eq_of_mem (by rw [hs1']; decide)]
    obtain ⟨w, hw⟩ := P.parts_nonempty s2
    have hw_not0 : w ∉ ({2, 3, 5} : Finset (Fin 6)) := hparts0 ▸ Finset.disjoint_right.mp hdisj02 hw
    have hw_not1 : w ∉ ({1, 4} : Finset (Fin 6)) := hs1' ▸ Finset.disjoint_right.mp hdisj12 hw
    have hw0 : w = 0 := by
      have hdec : ∀ x : Fin 6, x ∉ ({2, 3, 5} : Finset (Fin 6)) →
          x ∉ ({1, 4} : Finset (Fin 6)) → x = 0 := by decide
      exact hdec w hw_not0 hw_not1
    have hidx0 : (P.partIdx 0).val = 2 := by rw [P.partIdx_eq_of_mem (hw0 ▸ hw)]
    let idx : Fin 6 → ℕ := fun v ↦ if v = 1 ∨ v = 4 then 1 else if v = 0 then 2 else 0
    have hidx : ∀ v : Fin 6, (P.partIdx v).val = idx v := fun v ↦ by
      fin_cases v <;> simp [idx, hidx0, hidx1, hidx2, hidx3, hidx4, hidx5]
    obtain ⟨hu, hd⟩ := deg_eq_filter idx hidx
    refine ⟨1, 0, Or.inr ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hu 1, show (Finset.univ.filter fun m ↦ counterexampleGraph6.Adj 1 m ∧ idx m < idx 1) =
        {2, 3} by ext m; fin_cases m <;> decide]; decide
    · rw [hd 1, show (Finset.univ.filter fun m ↦ counterexampleGraph6.Adj 1 m ∧ idx 1 < idx m) =
        {0} by ext m; fin_cases m <;> decide]; decide
    · rw [hu 0, show (Finset.univ.filter fun m ↦ counterexampleGraph6.Adj 0 m ∧ idx m < idx 0) =
        {1, 2, 3} by ext m; fin_cases m <;> decide]; decide
    · rw [hd 0, show (Finset.univ.filter fun m ↦ counterexampleGraph6.Adj 0 m ∧ idx 0 < idx m) =
        ∅ by ext m; fin_cases m <;> decide]; decide
    · rw [hu 4, show (Finset.univ.filter fun m ↦ counterexampleGraph6.Adj 4 m ∧ idx m < idx 4) =
        {2, 5} by ext m; fin_cases m <;> decide]; decide
    · rw [hd 4, show (Finset.univ.filter fun m ↦ counterexampleGraph6.Adj 4 m ∧ idx 4 < idx m) =
        ∅ by ext m; fin_cases m <;> decide]; decide
    · rw [P.mem_lastPart_iff_partIdx_val_eq_pred, hidx0, h3]
    · rw [P.mem_lastPart_iff_partIdx_val_eq_pred, hidx1, h3]; norm_num
    · rw [P.mem_lastPart_iff_partIdx_val_eq_pred, hidx4, h3]; norm_num

theorem counterexampleGraph6_downstreamDeg_four_eq_zero
    {P : SeqIndepPartition counterexampleGraph6} (hP : P.IsLargest) :
    P.downstreamDeg 4 = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, hd4, _, _, _⟩ := counterexampleGraph6_deg_characterization hP
  exact hd4

private lemma upNullProb_half_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : SeqIndepPartition G) (hE : G.edgeFinset.Nonempty) {n : V}
    (hn : 1 ≤ P.upstreamDeg n) :
    upNullProb G P (1 / 2) n = (1 / 2 : ℝ) ^ P.upstreamDeg n := by
  have hK : (G.edgeFinset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE.card_pos.ne'
  rw [upNullProb_eq_pow_pred_mul P hn (1 / 2)]
  have hpow : (1 / 2 : ℝ) ^ P.upstreamDeg n =
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (P.upstreamDeg n - 1) := by
    have hs : P.upstreamDeg n = (P.upstreamDeg n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hs, pow_succ']
  rw [hpow]
  field_simp [hK]
  ring

theorem counterexampleGraph6_expectedDownload_half
    {P : SeqIndepPartition counterexampleGraph6} (hP : P.IsLargest) :
    expectedDownload P (1 / 2) = 4 := by
  have hp01 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hE := counterexampleGraph6_edgeFinset_nonempty
  have hfirst : P.firstPart = {2, 3, 5} := counterexampleGraph6_firstPart_eq hP
  have hdeg := counterexampleGraph6_degree_pos
  have hup_half : ∀ n : Fin 6, n ∉ P.firstPart →
      upNullProb counterexampleGraph6 P (1 / 2) n = (1 / 2 : ℝ) ^ P.upstreamDeg n :=
    fun n hn ↦ upNullProb_half_eq P hE (P.one_le_upstreamDeg_of_not_mem_firstPart hn)
  obtain ⟨vm, vl, hcases, hum, hdm, hul, hdl, hu4, hd4, _, _, _⟩ :=
    counterexampleGraph6_deg_characterization hP
  rw [expectedDownload_eq P hE hp01, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  have h1 : (∑ _x ∈ P.firstPart, if 0 < counterexampleGraph6.degree _x then (1 - (1 / 2 : ℝ))
      else 0) = 3 / 2 := by
    rw [hfirst]
    simp [hdeg 2, hdeg 3, hdeg 5]
    norm_num
  have h2m : (2 : Fin 6) ∈ P.firstPart := by rw [hfirst]; decide
  have h3m : (3 : Fin 6) ∈ P.firstPart := by rw [hfirst]; decide
  have h5m : (5 : Fin 6) ∈ P.firstPart := by rw [hfirst]; decide
  have h4n : (4 : Fin 6) ∉ P.firstPart := by rw [hfirst]; decide
  have h0n : (0 : Fin 6) ∉ P.firstPart := by rw [hfirst]; decide
  have h1n : (1 : Fin 6) ∉ P.firstPart := by rw [hfirst]; decide
  rw [h1, Fin.sum_univ_six, Fin.sum_univ_six]
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [h0n, h1n, h4n, h2m, h3m, h5m, not_true_eq_false, not_false_eq_true, false_and,
        true_and, ↓reduceIte, hup_half 0 h0n, hup_half 1 h1n, hup_half 4 h4n, hum, hdm, hul, hdl,
        hu4, hd4]
      norm_num

theorem counterexampleGraph6_paperDownloadFormula_half
    {P : SeqIndepPartition counterexampleGraph6} (hP : P.IsLargest) :
    paperDownloadFormula counterexampleGraph6 P (1 / 2) = 33 / 8 := by
  have hE := counterexampleGraph6_edgeFinset_nonempty
  have hfirst : P.firstPart = {2, 3, 5} := counterexampleGraph6_firstPart_eq hP
  have hup_half : ∀ n : Fin 6, n ∉ P.firstPart →
      upNullProb counterexampleGraph6 P (1 / 2) n = (1 / 2 : ℝ) ^ P.upstreamDeg n :=
    fun n hn ↦ upNullProb_half_eq P hE (P.one_le_upstreamDeg_of_not_mem_firstPart hn)
  obtain ⟨vm, vl, hcases, hum, _, hul, _, hu4, _, hvl_l, hvm_nl, h4_nl⟩ :=
    counterexampleGraph6_deg_characterization hP
  have h2m : (2 : Fin 6) ∈ P.firstPart := by rw [hfirst]; decide
  have h3m : (3 : Fin 6) ∈ P.firstPart := by rw [hfirst]; decide
  have h5m : (5 : Fin 6) ∈ P.firstPart := by rw [hfirst]; decide
  have h4n : (4 : Fin 6) ∉ P.firstPart := by rw [hfirst]; decide
  have h0n : (0 : Fin 6) ∉ P.firstPart := by rw [hfirst]; decide
  have h1n : (1 : Fin 6) ∉ P.firstPart := by rw [hfirst]; decide
  rw [paperDownloadFormula_eq_sum P hE (by norm_num), Fin.sum_univ_six]
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [h0n, h1n, h4n, h2m, h3m, h5m, hvl_l, hvm_nl, h4_nl, ↓reduceIte,
        hup_half 0 h0n, hup_half 1 h1n, hup_half 4 h4n, hum, hul, hu4]
      norm_num

/-- For every largest sequential independent-set partition of `counterexampleGraph6`, the true
expected download at $p = 1/2$ strictly differs from `paperDownloadFormula` (`eq:download_exact`),
even though `counterexampleGraph6` is connected and every vertex has positive degree. -/
theorem counterexampleGraph6_expectedDownload_ne_paperDownloadFormula
    {P : SeqIndepPartition counterexampleGraph6} (hP : P.IsLargest) :
    expectedDownload P (1 / 2) ≠ paperDownloadFormula counterexampleGraph6 P (1 / 2) := by
  rw [counterexampleGraph6_expectedDownload_half hP,
    counterexampleGraph6_paperDownloadFormula_half hP]
  norm_num

end Counterexample

end Papers.arxiv_2607_21014
