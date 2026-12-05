module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sk Ruhul Azgor, Diptarka Chakraborty, Le
   Van Cuong, Debarati Das, Tien Long Nguyen, "Hardness of Approximation of Rank Aggregation on
   Ulam Metric", arXiv:2608.29180, https://arxiv.org/abs/2608.29180. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29180.MedianGadgets

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subsections 3.4–3.6: Anchor Block Decoupling, Partition Optimization, and Affine Optimum

This module formalizes Subsections 3.4–3.6 of `arXiv:2608.29180` under standard Lean axioms:

* **Lemma 3.5** (`lem_anchor_block`, `inapproximability.tex:734–738`): the anchor block `Z` of
  size `M = 2N + 1` decouples the equation gadget `α₁, α₂` from the variable-consistency gadget
  `β₁, β₂`, reducing the 4-permutation LCS maximization to `4M + maxPartitionScore E`.
* **Lemma 3.7** (`lem_partition_score`, `inapproximability.tex:840–844`): majority polarity
  decoding and the Lipschitz replacement bound yield `maxPartitionScore E = 22q + optLin E`.
* **Lemma 3.8** (`lem_affine_opt`, `lem_affine_opt_rankings`, `inapproximability.tex:912–917`):
  exact affine relation `OPT_med(Π_E) = 26q - OPT_LIN(E)`.
-/

public section

namespace Papers.arxiv_2608_29180

open PaperLib Cslib.Algorithms.Lean.EditDistance Cslib.Logic.PL

/-! ### Subsection 3.4: The Anchor Block (Lemma 3.5) -/

private lemma lcsLength_reverse {α : Type*} [DecidableEq α] (x y : List α) :
    lcsLength x.reverse y.reverse = lcsLength x y := by
  have haux (a b : List α) : lcsLength a b ≤ lcsLength a.reverse b.reverse := by
    obtain ⟨h1, h2, hlen⟩ := lcs_spec a b
    have hrlen : (lcs a b).reverse.length = lcsLength a b := by simp [hlen]
    exact hrlen ▸ length_le_lcsLength (List.reverse_sublist.mpr h1) (List.reverse_sublist.mpr h2)
  exact le_antisymm (by simpa using haux x.reverse y.reverse) (haux x y)

private lemma nodup_append_cons_inj {α : Type*} {l₁ r₁ l₂ r₂ : List α} {w : α}
    (hnod : (l₁ ++ w :: r₁).Nodup) (heq : l₁ ++ w :: r₁ = l₂ ++ w :: r₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact ⟨rfl, (List.cons.inj heq).2⟩
    | cons b bs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, hr⟩ := heq
      exact False.elim ((List.nodup_cons.mp hnod).1 (hr ▸ by simp))
  | cons a as ih =>
    cases l₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, hr⟩ := heq
      have hnod2 : (a :: (as ++ a :: r₁)).Nodup := hnod
      exact False.elim ((List.nodup_cons.mp hnod2).1 (by simp))
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, htail⟩ := heq
      obtain ⟨rfl, rfl⟩ := ih (List.nodup_cons.mp hnod).2 htail
      exact ⟨rfl, rfl⟩

private lemma tail_sublist_of_sublist_cons {α : Type*} {u r : List α} {w : α}
    (h : List.Sublist u (w :: r)) : List.Sublist u.tail r := by
  cases h with
  | cons _ h' => exact (List.tail_sublist u).trans h'
  | cons_cons _ h' => exact h'

private lemma anchor_cut_left {N M : ℕ} (hM : 2 * N < M) {S₀ S_Z : Finset ℕ}
    {L R α Z : List ℕ} {w : ℕ}
    (hα_len : α.length = N) (hZ_len : Z.length = M)
    (hα_mem : ∀ x ∈ α, x ∈ S₀) (hZ_mem : ∀ z ∈ Z, z ∈ S_Z)
    (hR_Z : (R.filter (· ∈ S_Z)).length ≤ N) :
    lcsLength (L ++ w :: R) (α ++ Z) ≤
      M + lcsLength (L.filter (· ∈ S₀))
        (α.filter (· ∈ (L.filter (· ∈ S₀)).toFinset)) := by
  obtain ⟨hc1, hc2, _⟩ := lcs_spec (L ++ w :: R) (α ++ Z)
  obtain ⟨u₁, u₂, hcu, hu₁, hu₂⟩ := List.sublist_append_iff.mp hc1
  obtain ⟨c₁, c₂, hcc, hc₁, hc₂⟩ := List.sublist_append_iff.mp hc2
  have heq : u₁ ++ u₂ = c₁ ++ c₂ := hcu.symm.trans hcc
  by_cases hlen : c₁.length ≤ u₁.length
  · have hc₁_sub_L : List.Sublist c₁ L := by
      have ht₁ : (c₁ ++ c₂).take c₁.length = c₁ := by simp
      have ht₂ : (u₁ ++ u₂).take c₁.length = u₁.take c₁.length :=
        List.take_append_of_le_length hlen
      rw [← ht₁, ← heq, ht₂]
      exact (List.take_sublist _ _).trans hu₁
    have hc₁_L0 : List.Sublist c₁ (L.filter (· ∈ S₀)) := by
      have hc₁_filt : c₁.filter (· ∈ S₀) = c₁ :=
        List.filter_eq_self.mpr fun x hx => decide_eq_true (hα_mem x (hc₁.subset hx))
      exact hc₁_filt ▸ hc₁_sub_L.filter (· ∈ S₀)
    have hc₁_αS : List.Sublist c₁ (α.filter (· ∈ (L.filter (· ∈ S₀)).toFinset)) := by
      have hc₁_filt : c₁.filter (· ∈ (L.filter (· ∈ S₀)).toFinset) = c₁ :=
        List.filter_eq_self.mpr fun x hx =>
          decide_eq_true (List.mem_toFinset.mpr (hc₁_L0.subset hx))
      exact hc₁_filt ▸ hc₁.filter _
    have h1 := length_le_lcsLength hc₁_L0 hc₁_αS
    have h2 : c₂.length ≤ M := hZ_len ▸ hc₂.length_le
    have htot : (lcs (L ++ w :: R) (α ++ Z)).length = c₁.length + c₂.length := by
      simp [hcc]
    have hspec := (lcs_spec (L ++ w :: R) (α ++ Z)).2.2
    omega
  · have hlt : u₁.length + 1 ≤ c₁.length := by omega
    have hc₂_sub_R : List.Sublist c₂ R := by
      have hd₁ : (c₁ ++ c₂).drop c₁.length = c₂ := by simp
      have hd₂ : (u₁ ++ u₂).drop c₁.length = u₂.tail.drop (c₁.length - (u₁.length + 1)) := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
        cases u₂ with
        | nil => simp
        | cons x xs =>
          have hk : c₁.length - u₁.length = (c₁.length - (u₁.length + 1)) + 1 := by omega
          rw [hk, List.drop_succ_cons]
          rfl
      rw [← hd₁, ← heq, hd₂]
      exact (List.drop_sublist _ _).trans (tail_sublist_of_sublist_cons hu₂)
    have hc₂_RZ : List.Sublist c₂ (R.filter (· ∈ S_Z)) := by
      have hc₂_filt : c₂.filter (· ∈ S_Z) = c₂ :=
        List.filter_eq_self.mpr fun z hz => decide_eq_true (hZ_mem z (hc₂.subset hz))
      exact hc₂_filt ▸ hc₂_sub_R.filter (· ∈ S_Z)
    have h1 : c₁.length ≤ N := hα_len ▸ hc₁.length_le
    have h2 : c₂.length ≤ N := hc₂_RZ.length_le.trans hR_Z
    have htot : (lcs (L ++ w :: R) (α ++ Z)).length = c₁.length + c₂.length := by
      simp [hcc]
    have hspec := (lcs_spec (L ++ w :: R) (α ++ Z)).2.2
    omega

/-- Maximum of `u(S_L) + |S_R| + v(S_R)` over all partitions `Σ = S_L ⊔ S_R`
(`inapproximability.tex:736, 842`). -/
noncomputable def maxPartitionScore (E : CSP Bool ℕ) : ℕ :=
  (nonAnchorAlphabet E.length).powerset.sup' (nonAnchorAlphabet E.length).powerset_nonempty
    fun S_L =>
      eqScoreU E.length S_L + (nonAnchorAlphabet E.length \ S_L).card +
        consistencyScoreV E (nonAnchorAlphabet E.length \ S_L)

/-- Sum of LCS lengths of a candidate ranking `τ` against the four input rankings of `Π_E`. -/
def fourRankingLcsSum {E : CSP Bool ℕ} (hE : IsThreeLinSystem E)
    (τ : Ranking (fullAlphabet E.length)) : ℕ :=
  ((medianInstanceRankings E hE).map fun π => lcsLength τ.toList π.toList).sum

/-- **Lemma 3.5** (`lem:anchor_block`, `inapproximability.tex:734–738`):
`max_{τ ∈ P(Σ ⊔ Σ_Z)} ∑_{π ∈ Π_E} LCS(τ, π) = 4M + max_{Σ = S_L ⊔ S_R} (u(S_L) + |S_R| + v(S_R))`,
where `M = |Σ_Z| = 24q + 1`. -/
theorem lem_anchor_block {E : CSP Bool ℕ} (hE : IsThreeLinSystem E) :
    Finset.univ.sup' Finset.univ_nonempty (fourRankingLcsSum hE) =
      4 * (24 * E.length + 1) + maxPartitionScore E := by
  let q := E.length
  let N := 12 * q
  let M := 24 * q + 1
  have hdisj_all := disjoint_nonAnchor_anchor q
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun τ _ => ?_
    set A := τ.toList.filter (· ∈ anchorAlphabet q)
    have hA_len : A.length = M := by
      let hr : Ranking (anchorAlphabet q) :=
        { toList := A
          nodup := τ.nodup.filter _
          mem_iff := fun z => by
            simp only [A, List.mem_filter, decide_eq_true_eq, τ.mem_iff]
            exact ⟨fun h => h.2, fun hz =>
              ⟨nonAnchor_union_anchor q ▸ Finset.mem_union_right _ hz, hz⟩⟩ }
      exact hr.length_toList.trans (card_anchorAlphabet q)
    have hN_lt : N < A.length := by omega
    let w := A[N]'hN_lt
    have hw_mem_A : w ∈ A := List.getElem_mem hN_lt
    have hw_Z : w ∈ anchorAlphabet q := decide_eq_true_eq.mp (List.mem_filter.mp hw_mem_A).2
    have hw_not_non : w ∉ nonAnchorAlphabet q := Finset.disjoint_right.mp hdisj_all hw_Z
    have hw_τ : w ∈ τ.toList := (List.mem_filter.mp hw_mem_A).1
    obtain ⟨L, R, hτ_eq⟩ := List.append_of_mem hw_τ
    have hA_split1 : A =
      L.filter (· ∈ anchorAlphabet q) ++ w :: R.filter (· ∈ anchorAlphabet q) := by
      simp [A, hτ_eq, hw_Z]
    have hA_split2 : A = A.take N ++ w :: A.drop (N + 1) := by
      conv_lhs => rw [← List.take_append_drop N A, List.drop_eq_getElem_cons hN_lt]
    obtain ⟨hAL, hAR⟩ := nodup_append_cons_inj
      (hA_split1 ▸ (τ.nodup.filter _) : (L.filter _ ++ w :: R.filter _).Nodup)
      (hA_split1.symm.trans hA_split2)
    have hLZ_len : (L.filter (· ∈ anchorAlphabet q)).length ≤ N := by
      rw [hAL, List.length_take]; omega
    have hRZ_len : (R.filter (· ∈ anchorAlphabet q)).length ≤ N := by
      rw [hAR, List.length_drop, hA_len]; omega
    set L₀ := L.filter (· ∈ nonAnchorAlphabet q)
    set R₀ := R.filter (· ∈ nonAnchorAlphabet q)
    set S_L := L₀.toFinset
    have hS_L_sub : S_L ⊆ nonAnchorAlphabet q := by
      intro x hx
      exact decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
    have hLR_nodup : (L₀ ++ R₀).Nodup := by
      have hfilt : τ.toList.filter (· ∈ nonAnchorAlphabet q) = L₀ ++ R₀ := by
        simp [hτ_eq, hw_not_non, L₀, R₀]
      exact hfilt ▸ (τ.nodup.filter _)
    have hSR_eq : R₀.toFinset = nonAnchorAlphabet q \ S_L := by
      ext x
      simp only [List.mem_toFinset, Finset.mem_sdiff, S_L]
      constructor
      · intro hxR
        have hx_non : x ∈ nonAnchorAlphabet q :=
          decide_eq_true_eq.mp (List.mem_filter.mp hxR).2
        have hnotL : x ∉ L₀ := fun hxL =>
          (List.nodup_append.mp hLR_nodup).2.2 x hxL x hxR rfl
        exact ⟨hx_non, hnotL⟩
      · rintro ⟨hx_non, hnotL⟩
        have hx_τ : x ∈ τ.toList :=
          (τ.mem_iff x).mpr (nonAnchor_union_anchor q ▸ Finset.mem_union_left _ hx_non)
        have hx_filt : x ∈ τ.toList.filter (· ∈ nonAnchorAlphabet q) :=
          List.mem_filter.mpr ⟨hx_τ, decide_eq_true hx_non⟩
        have hfilt : τ.toList.filter (· ∈ nonAnchorAlphabet q) = L₀ ++ R₀ := by
          simp [hτ_eq, hw_not_non, L₀, R₀]
        rw [hfilt, List.mem_append] at hx_filt
        exact hx_filt.resolve_left hnotL
    let τ_L : Ranking S_L :=
      ⟨L₀, (List.nodup_append.mp hLR_nodup).1, fun x => List.mem_toFinset.symm⟩
    let τ_R : Ranking (nonAnchorAlphabet q \ S_L) :=
      ⟨R₀, (List.nodup_append.mp hLR_nodup).2.1, fun x => by rw [← hSR_eq, List.mem_toFinset]⟩
    have hpi_le (α : Ranking (nonAnchorAlphabet q)) :
        lcsLength τ.toList
          (Ranking.castSet (nonAnchor_union_anchor q)
            (Ranking.append hdisj_all α (anchorRanking q))).toList ≤
          M + lcsLength τ_L.toList (α.restrictSubset hS_L_sub).toList := by
      simp only [Ranking.castSet_toList, Ranking.append_toList, Ranking.restrictSubset_toList]
      rw [hτ_eq]
      exact anchor_cut_left (by omega)
        (by simp [N]) (by simp [M])
        (fun x hx => (α.mem_iff x).mp hx) (fun z hz => ((anchorRanking q).mem_iff z).mp hz) hRZ_len
    have hSR_sub : nonAnchorAlphabet q \ S_L ⊆ nonAnchorAlphabet q := Finset.sdiff_subset
    have hsigma_le (β : Ranking (nonAnchorAlphabet q)) :
        lcsLength τ.toList
          (Ranking.castSet (Finset.union_comm _ _ |>.trans (nonAnchor_union_anchor q))
            (Ranking.append hdisj_all.symm (anchorRanking q) β)).toList ≤
          M + lcsLength τ_R.toList (β.restrictSubset hSR_sub).toList := by
      simp only [Ranking.castSet_toList, Ranking.append_toList, Ranking.restrictSubset_toList]
      rw [hτ_eq, ← lcsLength_reverse]
      have hrev1 : (L ++ w :: R).reverse = R.reverse ++ w :: L.reverse := by simp
      have hrev2 : ((anchorRanking q).toList ++ β.toList).reverse =
          β.toList.reverse ++ (anchorRanking q).toList.reverse := by simp
      rw [hrev1, hrev2]
      have hcut := anchor_cut_left (N := N) (M := M)
        (S₀ := nonAnchorAlphabet q) (S_Z := anchorAlphabet q)
        (L := R.reverse) (R := L.reverse) (α := β.toList.reverse)
        (Z := (anchorRanking q).toList.reverse) (w := w) (by omega)
        (by simp [N])
        (by simp [M])
        (fun x hx => (β.mem_iff x).mp (List.mem_reverse.mp hx))
        (fun z hz => ((anchorRanking q).mem_iff z).mp (List.mem_reverse.mp hz))
        (by rw [List.filter_reverse, List.length_reverse]; exact hLZ_len)
      have hr0_set : (R.reverse.filter (· ∈ nonAnchorAlphabet q)).toFinset =
          nonAnchorAlphabet q \ S_L := by
        rw [List.filter_reverse, List.toFinset_reverse]; exact hSR_eq
      rw [hr0_set, List.filter_reverse, List.filter_reverse, lcsLength_reverse] at hcut
      exact hcut
    have h1 := hpi_le (alpha1Ranking q)
    have h2 := hpi_le (alpha2Ranking q)
    have h3 := hsigma_le (beta1Ranking E hE)
    have h4 := hsigma_le (beta2Ranking E hE)
    have hu_le :
        lcsLength τ_L.toList ((alpha1Ranking q).restrictSubset hS_L_sub).toList +
          lcsLength τ_L.toList ((alpha2Ranking q).restrictSubset hS_L_sub).toList ≤
          eqScoreU q S_L := by
      rw [← (lem_equation_score hE).1 hS_L_sub]
      exact Ranking.le_twoRankingScore _ _ τ_L
    have hv_le :
        lcsLength τ_R.toList ((beta1Ranking E hE).restrictSubset hSR_sub).toList +
          lcsLength τ_R.toList ((beta2Ranking E hE).restrictSubset hSR_sub).toList ≤
          (nonAnchorAlphabet q \ S_L).card + consistencyScoreV E (nonAnchorAlphabet q \ S_L) := by
      rw [← lem_beta_lcs hE hSR_sub]
      exact Ranking.le_twoRankingScore _ _ τ_R
    have hpart_le :
        eqScoreU q S_L + (nonAnchorAlphabet q \ S_L).card +
          consistencyScoreV E (nonAnchorAlphabet q \ S_L) ≤ maxPartitionScore E :=
      Finset.le_sup'
        (fun S => eqScoreU q S + (nonAnchorAlphabet q \ S).card +
          consistencyScoreV E (nonAnchorAlphabet q \ S))
        (Finset.mem_powerset.mpr hS_L_sub)
    simp only [Ranking.castSet_toList, Ranking.append_toList] at h1 h2 h3 h4
    rw [fourRankingLcsSum, sum_map_medianInstanceRankings]
    simp only [pi1Ranking_toList, pi2Ranking_toList, sigma1Ranking_toList, sigma2Ranking_toList]
    dsimp only [q, M] at h1 h2 h3 h4 hu_le hv_le hpart_le ⊢
    omega
  · have hforall : ∀ S_L ∈ (nonAnchorAlphabet q).powerset,
        4 * M + (eqScoreU q S_L + (nonAnchorAlphabet q \ S_L).card +
          consistencyScoreV E (nonAnchorAlphabet q \ S_L)) ≤
        Finset.univ.sup' Finset.univ_nonempty (fourRankingLcsSum hE) := by
      intro S_L hS_L_mem
      have hS_L : S_L ⊆ nonAnchorAlphabet q := Finset.mem_powerset.mp hS_L_mem
      set S_R := nonAnchorAlphabet q \ S_L
      have hS_R : S_R ⊆ nonAnchorAlphabet q := Finset.sdiff_subset
      obtain ⟨τ_L, hτ_L⟩ := Ranking.exists_eq_twoRankingScore
        ((alpha1Ranking q).restrictSubset hS_L) ((alpha2Ranking q).restrictSubset hS_L)
      obtain ⟨τ_R, hτ_R⟩ := Ranking.exists_eq_twoRankingScore
        ((beta1Ranking E hE).restrictSubset hS_R) ((beta2Ranking E hE).restrictSubset hS_R)
      have hdisj_LZ : Disjoint S_L (anchorAlphabet q) := hdisj_all.mono_left hS_L
      have hdisj_LZR : Disjoint (S_L ∪ anchorAlphabet q) S_R :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_left.mpr fun _ hxL hxR => (Finset.mem_sdiff.mp hxR).2 hxL,
            hdisj_all.symm.mono_right hS_R⟩
      have hunion_full : (S_L ∪ anchorAlphabet q) ∪ S_R = fullAlphabet q := by
        have hLR : S_L ∪ S_R = nonAnchorAlphabet q := Finset.union_sdiff_of_subset hS_L
        calc (S_L ∪ anchorAlphabet q) ∪ S_R
            = (S_L ∪ S_R) ∪ anchorAlphabet q := by ac_rfl
          _ = nonAnchorAlphabet q ∪ anchorAlphabet q := by rw [hLR]
          _ = fullAlphabet q := nonAnchor_union_anchor q
      let τStar : Ranking (fullAlphabet q) :=
        Ranking.castSet hunion_full
          (Ranking.append hdisj_LZR (Ranking.append hdisj_LZ τ_L (anchorRanking q)) τ_R)
      have hlcs_pi (α : Ranking (nonAnchorAlphabet q)) :
          lcsLength τ_L.toList (α.restrictSubset hS_L).toList + M ≤
            lcsLength τStar.toList (α.toList ++ (anchorRanking q).toList) := by
        obtain ⟨h1, h2, hlen⟩ := lcs_spec τ_L.toList (α.restrictSubset hS_L).toList
        have hsub_τ :
            List.Sublist
              (lcs τ_L.toList (α.restrictSubset hS_L).toList ++ (anchorRanking q).toList)
              τStar.toList := by
          simp only [τStar, Ranking.castSet_toList, Ranking.append_toList]
          exact (h1.append (List.Sublist.refl _)).trans (List.sublist_append_left _ _)
        have hsub_α : List.Sublist (α.restrictSubset hS_L).toList α.toList := by
          rw [Ranking.restrictSubset_toList]; exact List.filter_sublist
        have hsub_π :
            List.Sublist
              (lcs τ_L.toList (α.restrictSubset hS_L).toList ++ (anchorRanking q).toList)
              (α.toList ++ (anchorRanking q).toList) :=
          (h2.trans hsub_α).append (List.Sublist.refl _)
        have hle := length_le_lcsLength hsub_τ hsub_π
        have htot : (lcs τ_L.toList (α.restrictSubset hS_L).toList ++
            (anchorRanking q).toList).length =
            lcsLength τ_L.toList (α.restrictSubset hS_L).toList + M := by
          rw [List.length_append, hlen, (anchorRanking q).length_toList, card_anchorAlphabet]
        omega
      have hlcs_sigma (β : Ranking (nonAnchorAlphabet q)) :
          M + lcsLength τ_R.toList (β.restrictSubset hS_R).toList ≤
            lcsLength τStar.toList ((anchorRanking q).toList ++ β.toList) := by
        obtain ⟨h1, h2, hlen⟩ := lcs_spec τ_R.toList (β.restrictSubset hS_R).toList
        have hsub_τ :
            List.Sublist
              ((anchorRanking q).toList ++ lcs τ_R.toList (β.restrictSubset hS_R).toList)
              τStar.toList := by
          simp only [τStar, Ranking.castSet_toList, Ranking.append_toList, List.append_assoc]
          exact ((List.Sublist.refl (anchorRanking q).toList).append h1).trans
            (List.sublist_append_right τ_L.toList _)
        have hsub_β : List.Sublist (β.restrictSubset hS_R).toList β.toList := by
          rw [Ranking.restrictSubset_toList]; exact List.filter_sublist
        have hsub_σ :
            List.Sublist
              ((anchorRanking q).toList ++ lcs τ_R.toList (β.restrictSubset hS_R).toList)
              ((anchorRanking q).toList ++ β.toList) :=
          (List.Sublist.refl _).append (h2.trans hsub_β)
        have hle := length_le_lcsLength hsub_τ hsub_σ
        have htot : ((anchorRanking q).toList ++
            lcs τ_R.toList (β.restrictSubset hS_R).toList).length =
            M + lcsLength τ_R.toList (β.restrictSubset hS_R).toList := by
          rw [List.length_append, (anchorRanking q).length_toList, card_anchorAlphabet, hlen]
        omega
      have h1 := hlcs_pi (alpha1Ranking q)
      have h2 := hlcs_pi (alpha2Ranking q)
      have h3 := hlcs_sigma (beta1Ranking E hE)
      have h4 := hlcs_sigma (beta2Ranking E hE)
      have hu_eq : lcsLength τ_L.toList ((alpha1Ranking q).restrictSubset hS_L).toList +
          lcsLength τ_L.toList ((alpha2Ranking q).restrictSubset hS_L).toList =
          eqScoreU q S_L := hτ_L.trans ((lem_equation_score hE).1 hS_L)
      have hv_eq : lcsLength τ_R.toList ((beta1Ranking E hE).restrictSubset hS_R).toList +
          lcsLength τ_R.toList ((beta2Ranking E hE).restrictSubset hS_R).toList =
          S_R.card + consistencyScoreV E S_R := hτ_R.trans (lem_beta_lcs hE hS_R)
      have hle_sup := Finset.le_sup' (fourRankingLcsSum hE) (Finset.mem_univ τStar)
      rw [fourRankingLcsSum, sum_map_medianInstanceRankings] at hle_sup
      simp only [pi1Ranking_toList, pi2Ranking_toList, sigma1Ranking_toList,
        sigma2Ranking_toList] at hle_sup
      dsimp only [q, M] at h1 h2 h3 h4 hu_eq hv_eq hle_sup ⊢
      omega
    obtain ⟨S_L, hS_L_mem, hmax⟩ := Finset.exists_mem_eq_sup'
      (nonAnchorAlphabet q).powerset_nonempty
      fun S => eqScoreU q S + (nonAnchorAlphabet q \ S).card +
        consistencyScoreV E (nonAnchorAlphabet q \ S)
    have h := hforall S_L hS_L_mem
    unfold maxPartitionScore at *
    dsimp only [q, M] at h hmax ⊢
    omega

/-! ### Subsections 3.5–3.6: Partition Score (Lemma 3.7) and Affine Optimum (Lemma 3.8) -/

private lemma sum_map_eq_finset_sum {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (f : α → ℕ) : (l.map f).sum = l.toFinset.sum f :=
  (List.sum_toFinset f hl).symm

private lemma nonAnchor_eq_biUnion_copyBlock (q : ℕ) :
    nonAnchorAlphabet q =
      (Finset.univ : Finset (Fin q × Fin 4)).biUnion fun js => copyBlock js.1.1 js.2 := by
  ext ξ
  simp only [mem_nonAnchorAlphabet, Finset.mem_biUnion, Finset.mem_univ, true_and,
    mem_copyBlock, copyEmb_apply, Prod.exists, Fin.exists_iff]
  constructor
  · intro hξ
    exact ⟨ξ / 12, by omega, (ξ % 12) / 3, by omega, ξ % 3, by omega, by omega⟩
  · rintro ⟨j, hj, s, hs, t, ht, rfl⟩
    omega

private lemma pairwiseDisjoint_copyBlock_all (q : ℕ) :
    ((Finset.univ : Finset (Fin q × Fin 4)) : Set (Fin q × Fin 4)).PairwiseDisjoint
      fun js => copyBlock js.1.1 js.2 := by
  intro ⟨j₁, s₁⟩ _ ⟨j₂, s₂⟩ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro ξ h₁ h₂
  simp only [mem_copyBlock, copyEmb_apply] at h₁ h₂
  obtain ⟨t₁, rfl⟩ := h₁
  obtain ⟨t₂, ht₂⟩ := h₂
  have hj : j₁ = j₂ := Fin.ext (by omega)
  have hs : s₁ = s₂ := Fin.ext (by omega)
  exact hne (Prod.ext hj hs)

private lemma eqScoreU_sub_le (q : ℕ) {A B : Finset ℕ}
    (hA : A ⊆ nonAnchorAlphabet q) (hB : B ⊆ nonAnchorAlphabet q) :
    (eqScoreU q B : ℤ) - (eqScoreU q A : ℤ) ≤
      2 * ((B \ A).card : ℤ) - ((A \ B).card : ℤ) := by
  have hsum_fin (S : Finset ℕ) :
      (eqScoreU q S : ℤ) =
        ∑ js : Fin q × Fin 4, (localScore (pullbackCopy js.1.1 js.2 S) : ℤ) := by
    rw [eqScoreU_eq_sum_localScore]
    have h1 : ∀ n (f : Fin n → ℕ), ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
      intro n f
      rw [sum_map_eq_finset_sum (List.nodup_finRange n)]
      congr 1; ext i; simp
    simp_rw [h1]
    push_cast
    exact (Fintype.sum_prod_type
      (fun js : Fin q × Fin 4 => (localScore (pullbackCopy js.1.1 js.2 S) : ℤ))).symm
  have hcard_sdiff (X Y : Finset ℕ) (hX : X ⊆ nonAnchorAlphabet q) :
      (X \ Y).card =
        ∑ js : Fin q × Fin 4, (pullbackCopy js.1.1 js.2 X \ pullbackCopy js.1.1 js.2 Y).card := by
    have hbi : X \ Y =
        (Finset.univ : Finset (Fin q × Fin 4)).biUnion
          fun js => (X \ Y) ∩ copyBlock js.1.1 js.2 := by
      ext ξ
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      refine ⟨fun h => ?_, fun ⟨_, h, _⟩ => h⟩
      have hξ : ξ ∈ nonAnchorAlphabet q := hX (Finset.mem_sdiff.mp h).1
      rw [nonAnchor_eq_biUnion_copyBlock] at hξ
      obtain ⟨js, _, hjs⟩ := Finset.mem_biUnion.mp hξ
      exact ⟨js, h, hjs⟩
    have hdisj : ((Finset.univ : Finset (Fin q × Fin 4)) : Set (Fin q × Fin 4)).PairwiseDisjoint
        fun js => (X \ Y) ∩ copyBlock js.1.1 js.2 :=
      (pairwiseDisjoint_copyBlock_all q).mono fun _ => Finset.inter_subset_right
    rw [hbi, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun ⟨j, s⟩ _ => ?_
    have hmap : (X \ Y) ∩ copyBlock j.1 s =
        (pullbackCopy j.1 s X \ pullbackCopy j.1 s Y).map (copyEmb j.1 s) := by
      ext ξ
      simp only [Finset.mem_inter, Finset.mem_sdiff, mem_copyBlock, Finset.mem_map,
        mem_pullbackCopy]
      constructor
      · rintro ⟨⟨hXξ, hYξ⟩, t, rfl⟩
        exact ⟨t, ⟨hXξ, hYξ⟩, rfl⟩
      · rintro ⟨t, ⟨hXξ, hYξ⟩, rfl⟩
        exact ⟨⟨hXξ, hYξ⟩, t, rfl⟩
    rw [hmap, Finset.card_map]
  rw [hsum_fin B, hsum_fin A, ← Finset.sum_sub_distrib, hcard_sdiff B A hB, hcard_sdiff A B hA]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun ⟨j, s⟩ _ =>
    lem_replacement (pullbackCopy j.1 s A) (pullbackCopy j.1 s B)

/-- **Lemma 3.7** (`lem:partition-score`, `inapproximability.tex:840–844`):
`max_{Σ = S_L ⊔ S_R} (|S_R| + u(S_L) + v(S_R)) = 22q + OPT_LIN(E)`. -/
theorem lem_partition_score {E : CSP Bool ℕ} (hE : IsThreeLinSystem E) :
    maxPartitionScore E = 22 * E.length + optLin E := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le (nonAnchorAlphabet E.length).powerset_nonempty _ fun S_L hS_L_mem => ?_
    have hS_L : S_L ⊆ nonAnchorAlphabet E.length := Finset.mem_powerset.mp hS_L_mem
    set S_R := nonAnchorAlphabet E.length \ S_L
    let F : ℕ → Bool := fun x =>
      decide ((S_R ∩ varPolSet E x false).card ≤ (S_R ∩ varPolSet E x true).card)
    have hF_max (x : ℕ) :
        (S_R ∩ varPolSet E x (F x)).card =
          max (S_R ∩ varPolSet E x false).card (S_R ∩ varPolSet E x true).card := by
      by_cases hle : (S_R ∩ varPolSet E x false).card ≤ (S_R ∩ varPolSet E x true).card
      · rw [show F x = true by simp [F, hle], max_eq_right hle]
      · have hgt : (S_R ∩ varPolSet E x true).card ≤ (S_R ∩ varPolSet E x false).card := by omega
        rw [show F x = false by simp [F, hle], max_eq_left hgt]
    set C := trueSymbols E F
    set FalseSyms := nonAnchorAlphabet E.length \ C
    have hFalse_eq_biUnion :
        FalseSyms =
          (distinctVarsOf E).toFinset.biUnion fun x => varPolSet E x (F x) := by
      ext ξ
      simp only [FalseSyms, C, Finset.mem_sdiff, mem_trueSymbols,
        Finset.mem_biUnion, List.mem_toFinset, mem_varPolSet]
      constructor
      · rintro ⟨hξ, hnot⟩
        have hpol : symPol E ξ = F (symVar E ξ) := by
          cases h1 : F (symVar E ξ) <;> cases h2 : symPol E ξ <;> simp [h1, h2, hξ] at hnot ⊢
        exact ⟨symVar E ξ, symVar_mem_distinctVarsOf hE hξ, hξ, rfl, hpol⟩
      · rintro ⟨x, _, hξ, rfl, hpol⟩
        refine ⟨hξ, ?_⟩
        simp [hpol]
    have hFalse_disj :
        ((distinctVarsOf E).toFinset : Set ℕ).PairwiseDisjoint fun x => varPolSet E x (F x) := by
      intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro ξ hx hy
      rw [mem_varPolSet] at hx hy
      exact hxy (hx.2.1.symm.trans hy.2.1)
    have hFalse_card : FalseSyms.card = 6 * E.length := by
      rw [hFalse_eq_biUnion, Finset.card_biUnion hFalse_disj,
        ← sum_map_eq_finset_sum (nodup_distinctVarsOf E)]
      exact sum_card_varPolSet_eq_six_mul hE F
    have hFalse_SR_card : (S_R ∩ FalseSyms).card = consistencyScoreV E S_R := by
      have hbi : S_R ∩ FalseSyms =
          (distinctVarsOf E).toFinset.biUnion fun x => S_R ∩ varPolSet E x (F x) := by
        rw [hFalse_eq_biUnion, Finset.inter_biUnion]
      have hd : ((distinctVarsOf E).toFinset : Set ℕ).PairwiseDisjoint
          fun x => S_R ∩ varPolSet E x (F x) :=
        hFalse_disj.mono fun _ => Finset.inter_subset_right
      rw [hbi, Finset.card_biUnion hd, consistencyScoreV_eq_sum_toFinset]
      exact Finset.sum_congr rfl fun x _ => hF_max x
    have hD_eq : (S_L \ C).card = 6 * E.length - consistencyScoreV E S_R := by
      have hset : S_L \ C = FalseSyms \ (S_R ∩ FalseSyms) := by
        ext ξ
        simp only [FalseSyms, S_R, Finset.mem_sdiff, Finset.mem_inter]
        exact ⟨fun ⟨hL, hC⟩ => ⟨⟨hS_L hL, hC⟩, fun ⟨⟨_, hnL⟩, _⟩ => hnL hL⟩,
          fun ⟨⟨hξ, hC⟩, hn⟩ => ⟨by_contra fun hnL => hn ⟨⟨hξ, hnL⟩, hξ, hC⟩, hC⟩⟩
      rw [hset, Finset.card_sdiff_of_subset Finset.inter_subset_right, hFalse_card, hFalse_SR_card]
    have hU_eq : (C \ S_L).card = S_R.card - consistencyScoreV E S_R := by
      have hset : C \ S_L = S_R \ (S_R ∩ FalseSyms) := by
        have hC_sub := trueSymbols_subset E F
        ext ξ
        simp only [FalseSyms, S_R, Finset.mem_sdiff, Finset.mem_inter]
        exact ⟨fun ⟨hC, hnL⟩ => ⟨⟨hC_sub hC, hnL⟩, fun ⟨_, _, hnC⟩ => hnC hC⟩,
          fun ⟨⟨hξ, hnL⟩, hn⟩ => ⟨by_contra fun hnC => hn ⟨⟨hξ, hnL⟩, hξ, hnC⟩, hnL⟩⟩
      rw [hset, Finset.card_sdiff_of_subset Finset.inter_subset_left, hFalse_SR_card]
    have hv_le_6q : consistencyScoreV E S_R ≤ 6 * E.length := by
      rw [← hFalse_SR_card, ← hFalse_card]
      exact Finset.card_le_card Finset.inter_subset_right
    have hv_le_SR : consistencyScoreV E S_R ≤ S_R.card := by
      rw [← hFalse_SR_card]
      exact Finset.card_le_card Finset.inter_subset_left
    have hrep := eqScoreU_sub_le E.length (trueSymbols_subset E F) hS_L
    have huC : eqScoreU E.length C = 10 * E.length + valLin E F := (lem_equation_score hE).2 F
    have hval_le : valLin E F ≤ optLin E := valLin_le_optLin E F
    rw [huC, hD_eq, hU_eq, Nat.cast_sub hv_le_6q, Nat.cast_sub hv_le_SR] at hrep
    push_cast at hrep
    omega
  · obtain ⟨F, hF_opt⟩ := exists_valLin_eq_optLin E
    set S_L := trueSymbols E F
    set S_R := nonAnchorAlphabet E.length \ S_L
    have hS_L_mem : S_L ∈ (nonAnchorAlphabet E.length).powerset :=
      Finset.mem_powerset.mpr (trueSymbols_subset E F)
    have hSR_pol (x : ℕ) : S_R ∩ varPolSet E x (F x) = varPolSet E x (F x) := by
      rw [Finset.inter_eq_right]
      intro ξ hξ
      rw [mem_varPolSet] at hξ
      simp [S_R, S_L, mem_trueSymbols, hξ.1, hξ.2.1, hξ.2.2]
    have hSR_other (x : ℕ) : S_R ∩ varPolSet E x (!F x) = ∅ := by
      ext ξ
      simp only [S_R, S_L, Finset.mem_inter, Finset.mem_sdiff, mem_trueSymbols, mem_varPolSet,
        Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, hn⟩, hξ, rfl, hpol⟩
      apply hn
      refine ⟨hξ, ?_⟩
      cases F (symVar E ξ) <;> simp_all
    have hSR_eq_biUnion :
        S_R = (distinctVarsOf E).toFinset.biUnion fun x => varPolSet E x (F x) := by
      ext ξ
      simp only [S_R, S_L, Finset.mem_sdiff, mem_trueSymbols, Finset.mem_biUnion,
        List.mem_toFinset, mem_varPolSet]
      constructor
      · rintro ⟨hξ, hnot⟩
        have hpol : symPol E ξ = F (symVar E ξ) := by
          cases h1 : F (symVar E ξ) <;> cases h2 : symPol E ξ <;> simp [h1, h2, hξ] at hnot ⊢
        exact ⟨symVar E ξ, symVar_mem_distinctVarsOf hE hξ, hξ, rfl, hpol⟩
      · rintro ⟨x, _, hξ, rfl, hpol⟩
        exact ⟨hξ, by simp [hpol]⟩
    have hdisj :
        ((distinctVarsOf E).toFinset : Set ℕ).PairwiseDisjoint fun x => varPolSet E x (F x) := by
      intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro ξ hx hy
      rw [mem_varPolSet] at hx hy
      exact hxy (hx.2.1.symm.trans hy.2.1)
    have hSR_card : S_R.card = 6 * E.length := by
      rw [hSR_eq_biUnion, Finset.card_biUnion hdisj,
        ← sum_map_eq_finset_sum (nodup_distinctVarsOf E)]
      exact sum_card_varPolSet_eq_six_mul hE F
    have hv_eq : consistencyScoreV E S_R = 6 * E.length := by
      rw [consistencyScoreV_eq_sum_toFinset, ← sum_card_varPolSet_eq_six_mul hE F,
        sum_map_eq_finset_sum (nodup_distinctVarsOf E)]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases hFx : F x
      · have h0 := hFx ▸ hSR_pol x
        have h1 := hFx ▸ hSR_other x
        simp only [Bool.not_false] at h1
        rw [h0, h1, Finset.card_empty, max_eq_left (Nat.zero_le _)]
      · have h1 := hFx ▸ hSR_pol x
        have h0 := hFx ▸ hSR_other x
        simp only [Bool.not_true] at h0
        rw [h0, h1, Finset.card_empty, max_eq_right (Nat.zero_le _)]
    have hu_eq : eqScoreU E.length S_L = 10 * E.length + optLin E := by
      rw [(lem_equation_score hE).2 F, hF_opt]
    have hle := Finset.le_sup'
      (fun S => eqScoreU E.length S + (nonAnchorAlphabet E.length \ S).card +
        consistencyScoreV E (nonAnchorAlphabet E.length \ S)) hS_L_mem
    unfold maxPartitionScore
    dsimp only [S_R] at hSR_card hv_eq
    omega

/-- **Lemma 3.8** (`lem:affine_opt`, `inapproximability.tex:912–917`): for every 3-variable linear
system `E` with `q = E.length` equations, `OPT_med(Π_E) = 26q - OPT_LIN(E)`. -/
theorem lem_affine_opt_rankings {E : CSP Bool ℕ} (hE : IsThreeLinSystem E) :
    Ranking.optMedian (medianInstanceRankings E hE) = 26 * E.length - optLin E := by
  have hcost_add (τ : Ranking (fullAlphabet E.length)) :
      Ranking.medianCost (medianInstanceRankings E hE) τ + fourRankingLcsSum hE τ =
        4 * (36 * E.length + 1) := by
    rw [medianCost_medianInstanceRankings hE τ, fourRankingLcsSum,
      sum_map_medianInstanceRankings hE]
    have h1 := Ranking.ulamDist_add_lcsLength τ (pi1Ranking E.length)
    have h2 := Ranking.ulamDist_add_lcsLength τ (pi2Ranking E.length)
    have h3 := Ranking.ulamDist_add_lcsLength τ (sigma1Ranking E hE)
    have h4 := Ranking.ulamDist_add_lcsLength τ (sigma2Ranking E hE)
    rw [card_fullAlphabet] at h1 h2 h3 h4
    omega
  have hmax_lcs :
      Finset.univ.sup' Finset.univ_nonempty (fourRankingLcsSum hE) =
        4 * (24 * E.length + 1) + (22 * E.length + optLin E) := by
    rw [lem_anchor_block hE, lem_partition_score hE]
  have hopt_le_q : optLin E ≤ E.length := optLin_le_length E
  refine le_antisymm ?_ ?_
  · obtain ⟨τ, _, hτ_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fourRankingLcsSum hE)
    have hτ_eq : fourRankingLcsSum hE τ = 4 * (24 * E.length + 1) + (22 * E.length + optLin E) :=
      hτ_max.symm.trans hmax_lcs
    have hmed_τ :
        Ranking.medianCost (medianInstanceRankings E hE) τ = 26 * E.length - optLin E := by
      have := hcost_add τ
      omega
    exact (Ranking.optMedian_le _ τ).trans_eq hmed_τ
  · obtain ⟨τ, hτ_min⟩ := Ranking.exists_eq_optMedian (medianInstanceRankings E hE)
    have hle_max : fourRankingLcsSum hE τ ≤ 4 * (24 * E.length + 1) + (22 * E.length + optLin E) :=
      (Finset.le_sup' (fourRankingLcsSum hE) (Finset.mem_univ τ)).trans_eq hmax_lcs
    have := hcost_add τ
    omega

/-- **Lemma 3.8** on concrete Turing-machine output (`lem:affine_opt`,
`inapproximability.tex:912–917`): `listOptMedian (reduceMaxE3Lin E) = 26 * E.length - optLin E`. -/
theorem lem_affine_opt {E : CSP Bool ℕ} (hE : IsThreeLinSystem E) :
    listOptMedian (reduceMaxE3Lin E) = 26 * E.length - optLin E := by
  have hne : medianInstanceRankings E hE ≠ [] := medianInstanceRankings_ne_nil E hE
  rw [← map_toList_medianInstanceRankings hE, listOptMedian_map_toList hne,
    lem_affine_opt_rankings hE]

end Papers.arxiv_2608_29180
