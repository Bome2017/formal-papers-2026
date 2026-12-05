module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mehra, Sagnik Mukhopadhyay, Vihan
   Shah, "Bipartite Matching with Few Rounds of Demand Queries", arXiv:2610.18777,
   https://arxiv.org/abs/2610.18777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18777.RandLowerBoundHighProb

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomised `k`-Round Demand-Query Expected-Size & Corollary Lower Bounds

Formalizes Section 3.5 of "Bipartite Matching with Few Rounds of Demand Queries"
(`arXiv:2610.18777`, `k-round-lb-updated.tex:760-1025`):

- `lem_query_expectation` (`lem:query-expectation`).
- `thm_random_lb_expectation` (`thm:random-lb-expectation`, expected-size and `2/3`-prob bounds).
- `cor_random_lb_consequences` (`cor:random-lb-consequences`, `k = 1` and
  `Ω(log n / log log n)`-round constant-approximation lower bounds).
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Algorithms.Lean.MaxFlow Cslib.Probability.PMF

/-! ### Section 3.5: Expected-Size and Constant-Error Lower Bounds -/

/-- Number of previously uncertified pairs in `L × R_r` that query `q` certifies to be non-edges
on graph `G`. -/
def queryNewNoCount {n : ℕ} (H : List (DemandQuery n × Option (Fin n)))
    (Rr : Finset (Fin n)) (q : DemandQuery n) (G : BipartiteGraph n) : ℕ :=
  ((queryNoPairs q (dem G q)).filter fun e ↦ e.2 ∈ Rr ∧ e.1 ∉ histNoRows H e.2).card

/-- Tail-sum identity for bounded natural numbers: if `m ≤ n`, then
`(m : ℝ) = ∑ t ∈ Finset.Icc 1 n, if t ≤ m then 1 else 0`. -/
private lemma nat_cast_eq_sum_Icc_indicator {m n : ℕ} (hmn : m ≤ n) :
    (m : ℝ) = ∑ t ∈ Finset.Icc 1 n, if t ≤ m then (1 : ℝ) else 0 := by
  have hfilt : (Finset.Icc 1 n).filter (fun t ↦ t ≤ m) = Finset.Icc 1 m := by
    ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
  have : m + 1 - 1 = m := by omega
  rw [this]

/-- Geometric tail sum bound: for `0 < p ≤ 1` and any `n : ℕ`,
`∑ i ∈ Finset.range n, (1 - p) ^ i ≤ 1 / p`. -/
private lemma sum_one_sub_pow_le_inv {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 - p) ^ i ≤ 1 / p := by
  rw [geom_sum_eq (by linarith : 1 - p ≠ 1)]
  have hsub : (1 - p) - 1 = -p := by ring
  rw [hsub, div_neg, neg_div', neg_sub, div_le_div_iff_of_pos_right hp0]
  have hpow_nn : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) n
  linarith

/-- **Lemma `lem:query-expectation`** (`k-round-lb-updated.tex:766`):
Fix a positive-probability transcript `H` through round `r < k`, let `R_r = residualSet n k r H`,
and let `q` be any demand query. Under `layeredConfigDist` with parameter `0 < α` (`k * α ≤ 1`),
letting `p := (1 / 4) * layerEdgeProb n k ⟨r, _⟩ * α`:
1. `E[H_q | transcriptEvent H] ≤ 1 / p = 4 / (n^{-r/k} * α)`;
2. `Pr[dem G q ∈ R_r ∩ T_k | transcriptEvent H] ≤ 1 / (n * p) = 4 / (n * n^{-r/k} * α)`. -/
theorem lem_query_expectation {n k r : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (h2k : 2 ^ k ≤ n) (hrk : r < k)
    (α : ℝ) (hα0 : 0 < α) (hkα : (k : ℝ) * α ≤ 1)
    (H : List (DemandQuery n × Option (Fin n)))
    (hpos : 0 < pmfProb (layeredConfigDist (n := n) (k := k) (by omega) α hα0.le hkα)
      (transcriptEvent H))
    (q : DemandQuery n) :
    let Rr := residualSet n k r H
    let condD := condPMF (layeredConfigDist (n := n) (k := k) (by omega) α hα0.le hkα)
      (transcriptEvent H) hpos
    pmfExpect condD (fun ω ↦ (queryNewNoCount H Rr q ω.graph : ℝ)) ≤
      4 / (layerEdgeProb n k ⟨r, by omega⟩ * α) ∧
    pmfProb condD {ω | ∃ v ∈ Rr ∩ ω.sparseSet, dem ω.graph q = some v} ≤
      4 / ((n : ℝ) * layerEdgeProb n k ⟨r, by omega⟩ * α) := by
  classical
  have hn1 : 1 ≤ n := by omega
  set Rr := residualSet n k r H
  set μ := layeredConfigDist (n := n) (k := k) hn1 α hα0.le hkα
  set condD := condPMF μ (transcriptEvent H) hpos
  set p : ℝ := (1 / 4 : ℝ) * layerEdgeProb n k ⟨r, by omega⟩ * α
  have hRr : ∀ v ∈ Rr, histYesRows H v = ∅ ∧
      (histNoRows H v).card ≤ if r = 0 then 0 else ⌊(n : ℝ) ^ ((r : ℝ) / (k : ℝ))⌋₊ :=
    fun v hv ↦ mem_residualSet_iff.mp hv
  have hp_pos : 0 < p := by
    have hpe : 0 < layerEdgeProb n k ⟨r, by omega⟩ := by
      rw [layerEdgeProb_eq]; positivity
    dsimp only [p]; positivity
  have hp_le1 : p ≤ 1 := by
    have hle1 := (layerEdgeProb_mem_Icc hn1 (k := k) ⟨r, by omega⟩).2
    have hnn := (layerEdgeProb_mem_Icc hn1 (k := k) ⟨r, by omega⟩).1
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hα1 : α ≤ 1 := by nlinarith
    dsimp only [p]; nlinarith
  set L := queryUncertList H Rr q
  have hL_nodup : L.Nodup := by
    dsimp only [L]
    rw [queryUncertList_eq]
    exact ((List.nodup_finRange n).map q.perm.injective).filter _
  constructor
  · -- Part 1: tail-sum formula + `lem_query_prefix`.
    have hHq_le_n : ∀ ω : LayeredConfig n k, queryNewNoCount H Rr q ω.graph ≤ n := fun ω ↦ by
      dsimp only [queryNewNoCount]
      refine (Finset.card_le_card (t := Finset.univ.image fun v : Fin n ↦ (q.u, v)) ?_).trans ?_
      · intro e he
        have heno := (Finset.mem_filter.mp he).1
        rw [Finset.mem_image]
        refine ⟨e.2, Finset.mem_univ _, ?_⟩
        cases hans : dem ω.graph q with
        | none =>
          rw [hans, queryNoPairs_none] at heno
          rcases Finset.mem_image.mp heno with ⟨v, _, rfl⟩; rfl
        | some w =>
          rw [hans, queryNoPairs_some] at heno
          rcases Finset.mem_image.mp heno with ⟨v, _, rfl⟩; rfl
      · exact (Finset.card_image_le).trans (by simp)
    have hexp_tail : pmfExpect condD (fun ω ↦ (queryNewNoCount H Rr q ω.graph : ℝ)) =
        ∑ t ∈ Finset.Icc 1 n, pmfProb condD {ω | t ≤ queryNewNoCount H Rr q ω.graph} := by
      have hfn : (fun ω : LayeredConfig n k ↦ (queryNewNoCount H Rr q ω.graph : ℝ)) =
          fun ω ↦ ∑ t ∈ Finset.Icc 1 n,
            if t ≤ queryNewNoCount H Rr q ω.graph then (1 : ℝ) else 0 :=
        funext fun ω ↦ nat_cast_eq_sum_Icc_indicator (hHq_le_n ω)
      rw [hfn, pmfExpect_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [pmfProb_eq_expect]
      rfl
    rw [hexp_tail]
    have htail_le : ∀ t ∈ Finset.Icc 1 n,
        pmfProb condD {ω | t ≤ queryNewNoCount H Rr q ω.graph} ≤ (1 - p) ^ t := by
      intro t ht
      have hsub : {ω : LayeredConfig n k | t ≤ queryNewNoCount H Rr q ω.graph} ⊆
          {ω : LayeredConfig n k | t ≤ L.length ∧ ∀ v ∈ L.take t, ω.graph (q.u, v) = false} := by
        intro ω hge
        change t ≤ queryNewNoCount H Rr q ω.graph at hge
        by_contra hneg
        have hgood : L.length < t ∨ ∃ v ∈ L.take t, ω.graph (q.u, v) = true := by
          by_contra hneg2
          push Not at hneg2
          refine hneg ⟨hneg2.1, fun v hv ↦ ?_⟩
          cases hb : ω.graph (q.u, v)
          · rfl
          · exact absurd hb (hneg2.2 v hv)
        rcases hgood with hlt | ⟨v₀, hv₀_take, hv₀_edge⟩
        · -- Every counted pair lies in `L.toFinset.image (q.u, ·)`, of card `≤ L.length < t`.
          have hsubL : ((queryNoPairs q (dem ω.graph q)).filter
              fun e ↦ e.2 ∈ Rr ∧ e.1 ∉ histNoRows H e.2) ⊆
              L.toFinset.image (fun v ↦ (q.u, v)) := by
            intro e he
            rcases Finset.mem_filter.mp he with ⟨heno, hvR, hno⟩
            have he1 : e.1 = q.u := by
              cases hans : dem ω.graph q with
              | none =>
                rw [hans, queryNoPairs_none] at heno
                rcases Finset.mem_image.mp heno with ⟨v, _, rfl⟩; rfl
              | some w =>
                rw [hans, queryNoPairs_some] at heno
                rcases Finset.mem_image.mp heno with ⟨v, _, rfl⟩; rfl
            rw [Finset.mem_image]
            refine ⟨e.2, ?_, Prod.ext he1.symm rfl⟩
            rw [List.mem_toFinset]
            dsimp only [L]
            rw [queryUncertList_eq, List.mem_filter]
            refine ⟨List.mem_map.mpr ⟨q.perm.symm e.2, List.mem_finRange _, by simp⟩, ?_⟩
            rw [he1] at hno
            simp only [hvR, Finset.mem_filter, Finset.mem_univ, true_and, hno,
              not_false_eq_true, and_self, decide_true]
          have hcard := (Finset.card_le_card hsubL).trans
            (Finset.card_image_le.trans (List.toFinset_card_le L))
          have : queryNewNoCount H Rr q ω.graph < t := lt_of_le_of_lt hcard hlt
          omega
        · -- Every counted pair lies in `queryPrefixPairs H Rr t q \ {(q.u, v₀)}`, card < t.
          set S := (queryNoPairs q (dem ω.graph q)).filter
            fun e ↦ e.2 ∈ Rr ∧ e.1 ∉ histNoRows H e.2
          have hsubP : S ⊆ (queryPrefixPairs H Rr t q).erase (q.u, v₀) := by
            intro e he
            rcases Finset.mem_filter.mp he with ⟨heno, hvR, hno⟩
            have hinP := query_new_pairs_subset_prefix H Rr t q ω.graph
              (Or.inr ⟨v₀, hv₀_take, hv₀_edge⟩) (Finset.mem_union_right _ heno) hvR hno
            refine Finset.mem_erase.mpr ⟨?_, hinP⟩
            intro heq
            rw [heq] at heno
            have hfalse : ω.graph (q.u, v₀) = false := by
              cases hans : dem ω.graph q with
              | none =>
                have hnone := (dem_eq_none_iff (G := ω.graph) (q := q)).mp hans v₀
                exact hnone
              | some w =>
                rw [hans, queryNoPairs_some] at heno
                rcases Finset.mem_image.mp heno with ⟨v', hv', hp⟩
                have hvv : v' = v₀ := congrArg Prod.snd hp
                subst hvv
                have hlt := (Finset.mem_filter.mp hv').2
                exact ((dem_eq_some_iff (G := ω.graph) (q := q) (v := w)).mp hans).2 v' hlt
            rw [hv₀_edge] at hfalse
            exact Bool.noConfusion hfalse
          have hv₀_in : (q.u, v₀) ∈ queryPrefixPairs H Rr t q := by
            rw [queryPrefixPairs_eq]
            exact Finset.mem_image.mpr ⟨v₀, List.mem_toFinset.mpr hv₀_take, rfl⟩
          have hcard_lt : S.card < t := by
            have h1 := Finset.card_le_card hsubP
            rw [Finset.card_erase_of_mem hv₀_in] at h1
            have h2 := card_queryPrefixPairs_le H Rr t q
            have h3 : 1 ≤ (queryPrefixPairs H Rr t q).card :=
              Finset.card_pos.mpr ⟨(q.u, v₀), hv₀_in⟩
            omega
          have : queryNewNoCount H Rr q ω.graph < t := hcard_lt
          omega
      exact (pmfProb_mono condD hsub).trans
        (lem_query_prefix hn hk h2k hrk α hα0.le hkα H Rr hRr hpos t q)
    calc
      ∑ t ∈ Finset.Icc 1 n, pmfProb condD {ω | t ≤ queryNewNoCount H Rr q ω.graph}
          ≤ ∑ t ∈ Finset.Icc 1 n, (1 - p) ^ t := Finset.sum_le_sum htail_le
      _ ≤ ∑ t ∈ Finset.Icc 1 n, (1 - p) ^ (t - 1) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
          have hsplit : (1 - p) ^ t = (1 - p) ^ (t - 1) * (1 - p) := by
            rw [← pow_succ]; congr 1; omega
          rw [hsplit]
          exact mul_le_of_le_one_right (pow_nonneg (by linarith) _) (by linarith)
      _ = ∑ i ∈ Finset.range n, (1 - p) ^ i := by
          refine Finset.sum_nbij (fun t ↦ t - 1) ?_ ?_ ?_ ?_
          · intro t ht; simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; omega
          · intro a ha b hb h
            simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
            dsimp only at h
            omega
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_range] at hi
            refine ⟨i + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ?_⟩
            dsimp only; omega
          · intro t _; rfl
      _ ≤ 1 / p := sum_one_sub_pow_le_inv hp_pos hp_le1 n
      _ = 4 / (layerEdgeProb n k ⟨r, by omega⟩ * α) := by dsimp only [p]; ring
  · -- Part 2: union bound over positions `i : Fin L.length` + rectangle factorization.
    have hpos_pi : 0 < pmfProb (pi fun _ : Fin n ↦ columnDist (n := n) (k := k) hn1 α hα0.le hkα)
        {ω | ∀ v : Fin n, ω v ∈ colTranscriptEvent H v} := by
      have hEq : {ω : LayeredConfig n k | ∀ v : Fin n, ω v ∈ colTranscriptEvent H v} =
          transcriptEvent H := by
        ext ω; exact (transcriptEvent_eq_rectangle H ω).symm
      rw [hEq, ← layeredConfigDist_eq hn1 α hα0.le hkα]; exact hpos
    have hpos_v : ∀ v : Fin n,
        0 < pmfProb (columnDist (n := n) (k := k) hn1 α hα0.le hkα) (colTranscriptEvent H v) := by
      intro v
      have hprod := pmfProb_pi_rectangle
        (fun _ : Fin n ↦ columnDist (n := n) (k := k) hn1 α hα0.le hkα) (colTranscriptEvent H)
      rw [hprod] at hpos_pi
      by_contra hle
      have h0 : pmfProb (columnDist (n := n) (k := k) hn1 α hα0.le hkα)
          (colTranscriptEvent H v) = 0 := le_antisymm (not_lt.mp hle) (pmfProb_nonneg _ _)
      have hp0 : (∏ w : Fin n, pmfProb (columnDist (n := n) (k := k) hn1 α hα0.le hkα)
          (colTranscriptEvent H w)) = 0 := Finset.prod_eq_zero (Finset.mem_univ v) h0
      linarith
    have hcond_eq : condD =
        condPMF (pi fun _ : Fin n ↦ columnDist (n := n) (k := k) hn1 α hα0.le hkα)
          {ω | ∀ v : Fin n, ω v ∈ colTranscriptEvent H v} hpos_pi := by
      dsimp only [condD, μ]; congr 1
      · exact layeredConfigDist_eq hn1 α hα0.le hkα
      · ext ω; exact transcriptEvent_eq_rectangle H ω
    let E : Fin L.length → Set (LayeredConfig n k) := fun i ↦
      {ω | (∀ w ∈ L.take i.1, ω.graph (q.u, w) = false) ∧
        L[i.1]'i.isLt ∈ ω.sparseSet ∧ ω.graph (q.u, L[i.1]'i.isLt) = true}
    have hsub : {ω : LayeredConfig n k | ∃ v ∈ Rr ∩ ω.sparseSet, dem ω.graph q = some v} ∩
        transcriptEvent H ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin L.length)), E i := by
      rintro ω ⟨⟨v, hv_inter, hdem⟩, hmemH⟩
      rcases Finset.mem_inter.mp hv_inter with ⟨hvRr, hvSp⟩
      have hv_spec := (dem_eq_some_iff (G := ω.graph) (q := q) (v := v)).mp hdem
      have hnotNo : q.u ∉ histNoRows H v := by
        intro hno
        have hnoP : (q.u, v) ∈ histNoPairs H := (mem_histNoRows_iff H v q.u).mp hno
        have hf := ((mem_transcriptEvent_iff H ω).mp hmemH).2 _ hnoP
        rw [hv_spec.1] at hf; exact Bool.noConfusion hf
      have hvL : v ∈ L := by
        dsimp only [L]
        rw [queryUncertList_eq, List.mem_filter]
        exact ⟨List.mem_map.mpr ⟨q.perm.symm v, List.mem_finRange _, by simp⟩,
          by simp only [hvRr, Finset.mem_filter, Finset.mem_univ, true_and, hnotNo,
            not_false_eq_true, and_self, decide_true]⟩
      obtain ⟨idx, hidx, hv_eq⟩ := List.mem_iff_getElem.mp hvL
      refine Set.mem_biUnion (x := (⟨idx, hidx⟩ : Fin L.length)) (Finset.mem_univ _) ?_
      refine ⟨fun w hw ↦ ?_, by rwa [hv_eq], by rw [hv_eq]; exact hv_spec.1⟩
      -- `w ∈ L.take idx` strictly precedes `L[idx] = v` in `q.perm`!
      obtain ⟨j, hj, hw_eq⟩ := List.mem_iff_getElem.mp hw
      have hji : j < idx := by
        rw [List.length_take] at hj; dsimp only at hj; omega
      have hL_j : L[j]'(lt_trans hji hidx) = w := by
        rw [← hw_eq, List.getElem_take]
      -- Order preservation of `queryUncertList`: `q.perm.symm L[j] < q.perm.symm L[idx]`.
      have hord : (q.perm.symm (L[j]'(lt_trans hji hidx))).1 <
          (q.perm.symm (L[idx]'hidx)).1 := by
        have hpair : L.Pairwise (fun a b ↦ (q.perm.symm a).1 < (q.perm.symm b).1) := by
          dsimp only [L]
          rw [queryUncertList_eq]
          refine List.Pairwise.filter _ ?_
          rw [List.pairwise_map]
          have hfin : (List.finRange n).Pairwise (fun a b : Fin n ↦ a.1 < b.1) := by
            rw [List.pairwise_iff_getElem]
            intro a b ha hb hab
            simp [hab]
          exact hfin.imp fun {a b} hab ↦ by simpa using hab
        exact (List.pairwise_iff_getElem.mp hpair) j idx (lt_trans hji hidx) hidx hji
      rw [hL_j, hv_eq] at hord
      exact hv_spec.2 w hord
    have hprob_union : pmfProb condD
        {ω | ∃ v ∈ Rr ∩ ω.sparseSet, dem ω.graph q = some v} ≤
        ∑ i : Fin L.length, pmfProb condD (E i) := by
      have h1 : pmfProb condD {ω | ∃ v ∈ Rr ∩ ω.sparseSet, dem ω.graph q = some v} ≤
          pmfProb condD (⋃ i ∈ (Finset.univ : Finset (Fin L.length)), E i) := by
        dsimp only [condD]
        rw [pmfProb_condPMF, pmfProb_condPMF]
        exact div_le_div_of_nonneg_right (pmfProb_mono μ fun ω hω ↦ ⟨hsub hω, hω.2⟩) hpos.le
      exact h1.trans (pmfProb_biUnion_le condD _ _)
    have heach : ∀ i : Fin L.length, pmfProb condD (E i) ≤ (1 / (n : ℝ)) * (1 - p) ^ i.1 := by
      intro i
      set v₀ := L[i.1]'i.isLt
      set S : Finset (Fin n) := (L.take i.1).toFinset
      have hScard : S.card = i.1 := by
        have hnd : (L.take i.1).Nodup := hL_nodup.sublist (List.take_sublist _ _)
        rw [List.toFinset_card_of_nodup hnd, List.length_take, Nat.min_eq_left (le_of_lt i.isLt)]
      have hv₀_notS : v₀ ∉ S := by
        intro hmem
        rw [List.mem_toFinset] at hmem
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem
        have hji : j < i.1 := by rw [List.length_take] at hj; omega
        rw [List.getElem_take] at hjeq
        have heq_idx := (List.Nodup.getElem_inj_iff hL_nodup).mp hjeq
        omega
      -- Express `E i` as a coordinate-wise rectangle!
      let A : Fin n → Set (ColumnState n k) := fun v ↦
        if v = v₀ then {c | c.1 = Fin.last k ∧ c.2 q.u = true}
        else if v ∈ S then {c | c.2 q.u = false}
        else Set.univ
      have hE_rect : E i = {ω : LayeredConfig n k | ∀ v : Fin n, ω v ∈ A v} := by
        ext ω
        simp only [E, Set.mem_ofPred_eq, LayeredConfig.graph_apply, LayeredConfig.sparseSet_eq,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hall, hsp, hedge⟩ v
          dsimp only [A]
          by_cases hv : v = v₀
          · subst hv
            simp only [↓reduceIte, Set.mem_ofPred_eq]
            exact ⟨Fin.ext (by rw [hsp, Fin.val_last]), hedge⟩
          · simp only [hv, ↓reduceIte]
            by_cases hvS : v ∈ S
            · simp only [hvS, ↓reduceIte]
              exact hall v (List.mem_toFinset.mp hvS)
            · simp [hvS]
        · intro hall
          refine ⟨fun w hw ↦ ?_, ?_, ?_⟩
          · have hwS : w ∈ S := List.mem_toFinset.mpr hw
            have hne : w ≠ v₀ := fun h ↦ hv₀_notS (h ▸ hwS)
            have := hall w
            dsimp only [A] at this
            simp only [hne, hwS, ↓reduceIte] at this
            exact this
          · have := hall v₀
            dsimp only [A] at this
            simp only [↓reduceIte] at this
            exact (congrArg Fin.val this.1).trans (Fin.val_last k)
          · have := hall v₀
            dsimp only [A] at this
            simp only [↓reduceIte] at this
            exact this.2
      rw [hE_rect, hcond_eq, condPMF_pi_rectangle, pmfProb_pi_rectangle]
      have hother : ∀ v : Fin n, v ≠ v₀ → v ∉ S →
          pmfProb (condPMF (columnDist (n := n) (k := k) hn1 α hα0.le hkα)
            (colTranscriptEvent H v) (hpos_v v)) (A v) = 1 := by
        intro v hne hvS
        dsimp only [A]
        simp only [hne, hvS, ↓reduceIte]
        rw [pmfProb_eq_expect]
        simp [pmfExpect_const]
      have hprod_split : (∏ v : Fin n,
          pmfProb (condPMF (columnDist (n := n) (k := k) hn1 α hα0.le hkα)
            (colTranscriptEvent H v) (hpos_v v)) (A v)) =
          pmfProb (condPMF (columnDist (n := n) (k := k) hn1 α hα0.le hkα)
            (colTranscriptEvent H v₀) (hpos_v v₀)) {c | c.1 = Fin.last k ∧ c.2 q.u = true} *
          ∏ v ∈ S, pmfProb (condPMF (columnDist (n := n) (k := k) hn1 α hα0.le hkα)
            (colTranscriptEvent H v) (hpos_v v)) {c | c.2 q.u = false} := by
        rw [← Finset.prod_subset (Finset.subset_univ (insert v₀ S))
          (fun v _ hv ↦ by
            rw [Finset.mem_insert, not_or] at hv
            exact hother v hv.1 hv.2)]
        rw [Finset.prod_insert hv₀_notS]
        congr 1
        · dsimp only [A]; simp
        · refine Finset.prod_congr rfl fun v hv ↦ ?_
          have hne : v ≠ v₀ := fun h ↦ hv₀_notS (h ▸ hv)
          dsimp only [A]; simp [hne, hv]
      rw [hprod_split]
      -- Bound the `v₀` factor by `1 / n`.
      have hv₀_spec : v₀ ∈ Rr ∧ q.u ∉ histNoRows H v₀ := by
        have hv₀L : v₀ ∈ L := List.getElem_mem i.isLt
        dsimp only [L] at hv₀L
        rw [queryUncertList_eq, List.mem_filter] at hv₀L
        simpa using hv₀L.2
      have hv₀_noY : q.u ∉ histYesRows H v₀ := by
        rw [(hRr v₀ hv₀_spec.1).1]; exact Finset.notMem_empty _
      have hv₀_le : pmfProb (condPMF (columnDist (n := n) (k := k) hn1 α hα0.le hkα)
          (colTranscriptEvent H v₀) (hpos_v v₀)) {c | c.1 = Fin.last k ∧ c.2 q.u = true} ≤
          1 / (n : ℝ) := by
        rw [condPMF_col_layer_edge hn1 α hα0.le hkα H v₀ q.u hv₀_noY hv₀_spec.2 (hpos_v v₀)
          (Fin.last k), layerEdgeProb_last hk, one_div]
        exact mul_le_of_le_one_right (by positivity) (pmfProb_le_one _ _)
      -- Bound each `v ∈ S` factor by `1 - p`.
      have hS_le : ∏ v ∈ S, pmfProb (condPMF (columnDist (n := n) (k := k) hn1 α hα0.le hkα)
          (colTranscriptEvent H v) (hpos_v v)) {c | c.2 q.u = false} ≤ (1 - p) ^ i.1 := by
        calc
          ∏ v ∈ S, pmfProb (condPMF (columnDist (n := n) (k := k) hn1 α hα0.le hkα)
              (colTranscriptEvent H v) (hpos_v v)) {c | c.2 q.u = false}
              ≤ ∏ _v ∈ S, (1 - p) := by
                refine Finset.prod_le_prod₀ (fun v _ ↦ pmfProb_nonneg _ _) fun v hv ↦ ?_
                have hvL : v ∈ L := List.mem_of_mem_take (List.mem_toFinset.mp hv)
                dsimp only [L] at hvL
                rw [queryUncertList_eq, List.mem_filter] at hvL
                have hvspec : v ∈ Rr ∧ q.u ∉ histNoRows H v := by simpa using hvL.2
                have hedge := lem_edge_probability hn hk h2k hrk α hα0.le hkα H v q.u
                  (hRr v hvspec.1).1 (hRr v hvspec.1).2 hvspec.2 (hpos_v v)
                have hcomp := pmfProb_compl
                  (condPMF (columnDist (n := n) (k := k) hn1 α hα0.le hkα)
                    (colTranscriptEvent H v) (hpos_v v)) {c | c.2 q.u = true}
                have hset : ({c : ColumnState n k | c.2 q.u = true})ᶜ =
                    {c : ColumnState n k | c.2 q.u = false} := by ext c; simp
                rw [hset] at hcomp
                dsimp only [p]; linarith
          _ = (1 - p) ^ S.card := Finset.prod_const (1 - p)
          _ = (1 - p) ^ i.1 := by rw [hScard]
      exact mul_le_mul hv₀_le hS_le
        (Finset.prod_nonneg fun _ _ ↦ pmfProb_nonneg _ _) (by positivity)
    calc
      pmfProb condD {ω | ∃ v ∈ Rr ∩ ω.sparseSet, dem ω.graph q = some v}
          ≤ ∑ i : Fin L.length, pmfProb condD (E i) := hprob_union
      _ ≤ ∑ i : Fin L.length, (1 / (n : ℝ)) * (1 - p) ^ i.1 := Finset.sum_le_sum fun i _ ↦ heach i
      _ = (1 / (n : ℝ)) * ∑ i ∈ Finset.range L.length, (1 - p) ^ i := by
          rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
      _ ≤ (1 / (n : ℝ)) * (1 / p) :=
          mul_le_mul_of_nonneg_left (sum_one_sub_pow_le_inv hp_pos hp_le1 L.length) (by positivity)
      _ = 4 / ((n : ℝ) * layerEdgeProb n k ⟨r, by omega⟩ * α) := by dsimp only [p]; ring

/-- **Theorem `thm:random-lb-expectation`** (`k-round-lb-updated.tex:48` & `827`):
Let `n ≥ 100`, `1 ≤ k`, `2 ^ k ≤ n`, `-1 ≤ δ ≤ 1 / k`, `c₀ ≥ 1`, and `β := 1 / (2 k) - δ / 2`.
For any randomised `k`-round demand-query algorithm `alg` using `q ≤ c₀ n^{1+δ}` queries per round,
there exists an input graph `G` with `maxMatchingSize G ≥ n / 10` such that:
1. `alg.expectedMatchingSize G ≤ (68 * c₀ + 8) * (k * n^{1 - β})`;
2. consequently, for any `ρ > 0`, if `alg` achieves a valid `ρ`-approximation with probability
   at least `2 / 3` on `G`, then `max 1 (n^β / k) ≤ (1020 * c₀ + 120) * ρ`. -/
theorem thm_random_lb_expectation {n k q : ℕ} {Ω : Type*} [Fintype Ω]
    (hn : 100 ≤ n) (hk : 1 ≤ k) (h2k : 2 ^ k ≤ n)
    {δ c₀ : ℝ} (hδ_lo : -1 ≤ δ) (hδ_hi : δ ≤ 1 / (k : ℝ))
    (hc₀ : 1 ≤ c₀) (hq : (q : ℝ) ≤ c₀ * (n : ℝ) ^ (1 + δ))
    (alg : RandDemandAlg n k q Ω (Finset (Fin n × Fin n))) :
    let β : ℝ := 1 / (2 * (k : ℝ)) - δ / 2
    ∃ G : BipartiteGraph n,
      (n : ℝ) / 10 ≤ (maxMatchingSize G : ℝ) ∧
      alg.expectedMatchingSize G ≤ (68 * c₀ + 8) * ((k : ℝ) * (n : ℝ) ^ (1 - β)) ∧
      ∀ ρ : ℝ, 0 < ρ →
        (2 / 3 : ℝ) ≤ alg.probMatchingGe G ((maxMatchingSize G : ℝ) / ρ) →
        max 1 ((n : ℝ) ^ β / (k : ℝ)) ≤ (1020 * c₀ + 120) * ρ := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set β : ℝ := 1 / (2 * (k : ℝ)) - δ / 2
  set α : ℝ := (n : ℝ) ^ (-β)
  have hβ_nn : 0 ≤ β := by
    dsimp only [β]
    have : δ / 2 ≤ 1 / (2 * (k : ℝ)) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      calc
        δ / 2 ≤ (1 / (k : ℝ)) / 2 := div_le_div_of_nonneg_right hδ_hi (by norm_num)
        _ = 1 / (2 * (k : ℝ)) := by ring
    linarith
  have hβ_le1 : β ≤ 1 := by
    dsimp only [β]
    have h1k : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hkn1β_ge1 : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ (1 - β) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - β) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by linarith)
    nlinarith
  have hnkα : (n : ℝ) * (k : ℝ) * α = (k : ℝ) * (n : ℝ) ^ (1 - β) := by
    dsimp only [α]
    have : (n : ℝ) * (n : ℝ) ^ (-β) = (n : ℝ) ^ (1 - β) := by
      rw [mul_comm, ← Real.rpow_add_one hnpos.ne']; congr 1; ring
    calc
      (n : ℝ) * (k : ℝ) * (n : ℝ) ^ (-β) = (k : ℝ) * ((n : ℝ) * (n : ℝ) ^ (-β)) := by ring
      _ = (k : ℝ) * (n : ℝ) ^ (1 - β) := by rw [this]
  -- Helper proving the `2/3`-prob bound from `μ(G) ≥ n/10` and `E[W] ≤ (68 c₀ + 8) k n^{1-β}`.
  have hconseq : ∀ G : BipartiteGraph n,
      (n : ℝ) / 10 ≤ (maxMatchingSize G : ℝ) →
      alg.expectedMatchingSize G ≤ (68 * c₀ + 8) * ((k : ℝ) * (n : ℝ) ^ (1 - β)) →
      ∀ ρ : ℝ, 0 < ρ →
        (2 / 3 : ℝ) ≤ alg.probMatchingGe G ((maxMatchingSize G : ℝ) / ρ) →
        max 1 ((n : ℝ) ^ β / (k : ℝ)) ≤ (1020 * c₀ + 120) * ρ := by
    intro G hμG hexpG ρ hρ hprob
    -- Markov: `(2 / 3) * (μ / ρ) ≤ E[W]`.
    have hmarkov : (2 / 3 : ℝ) * ((maxMatchingSize G : ℝ) / ρ) ≤ alg.expectedMatchingSize G := by
      set t : ℝ := (maxMatchingSize G : ℝ) / ρ
      have ht_nn : 0 ≤ t := by positivity
      calc
        (2 / 3 : ℝ) * t ≤ alg.probMatchingGe G t * t :=
          mul_le_mul_of_nonneg_right hprob ht_nn
        _ = pmfExpect alg.dist (fun ω ↦
              if t ≤ (validMatchingSize G ((alg.alg ω).eval G) : ℝ) then t else 0) := by
          rw [RandDemandAlg.probMatchingGe_eq, pmfProb_eq_expect, mul_comm, ← pmfExpect_smul]
          congr 1; funext ω; simp only [Set.mem_ofPred_eq]; split_ifs <;> ring
        _ ≤ alg.expectedMatchingSize G := by
          rw [RandDemandAlg.expectedMatchingSize_eq]
          refine pmfExpect_mono alg.dist fun ω ↦ ?_
          split_ifs with h
          · exact h
          · exact Nat.cast_nonneg _
    -- Also `1 ≤ ρ` whenever `2/3 ≤ Pr[W ≥ μ / ρ]` and `μ > 0` (since `W ≤ μ`).
    have hρ1 : 1 ≤ ρ := by
      by_contra hlt
      push Not at hlt
      have hμpos : (0 : ℝ) < (maxMatchingSize G : ℝ) := by linarith
      have hgt : (maxMatchingSize G : ℝ) < (maxMatchingSize G : ℝ) / ρ :=
        (lt_div_iff₀ hρ).mpr (by nlinarith)
      have hemp : {ω : Ω | (maxMatchingSize G : ℝ) / ρ ≤
          (validMatchingSize G ((alg.alg ω).eval G) : ℝ)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have hWle : (validMatchingSize G ((alg.alg ω).eval G) : ℝ) ≤ (maxMatchingSize G : ℝ) := by
          by_cases hM : IsMatching G ((alg.alg ω).eval G)
          · rw [validMatchingSize_eq_card hM]
            exact_mod_cast card_le_maxMatchingSize_of_isMatching hM
          · rw [validMatchingSize_eq_zero hM, Nat.cast_zero]
            exact Nat.cast_nonneg _
        linarith
      rw [RandDemandAlg.probMatchingGe_eq, hemp, pmfProb_empty] at hprob
      linarith
    refine max_le (by nlinarith) ?_
    have h1 : (n : ℝ) / (15 * ρ) ≤ (68 * c₀ + 8) * ((k : ℝ) * (n : ℝ) ^ (1 - β)) := by
      have : (n : ℝ) / (15 * ρ) ≤ (2 / 3 : ℝ) * ((maxMatchingSize G : ℝ) / ρ) := by
        have hdiv := div_le_div_of_nonneg_right hμG hρ.le
        have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 2 / 3)
        have heq : (2 / 3 : ℝ) * ((n : ℝ) / 10 / ρ) = (n : ℝ) / (15 * ρ) := by ring
        linarith
      linarith
    have hpow_split : (n : ℝ) / ((k : ℝ) * (n : ℝ) ^ (1 - β)) = (n : ℝ) ^ β / (k : ℝ) := by
      have hpow : (n : ℝ) / (n : ℝ) ^ (1 - β) = (n : ℝ) ^ β := by
        rw [div_eq_iff (Real.rpow_pos_of_pos hnpos _).ne', ← Real.rpow_add hnpos]
        have : β + (1 - β) = 1 := by ring
        rw [this, Real.rpow_one]
      calc
        (n : ℝ) / ((k : ℝ) * (n : ℝ) ^ (1 - β)) = ((n : ℝ) / (n : ℝ) ^ (1 - β)) / (k : ℝ) := by ring
        _ = (n : ℝ) ^ β / (k : ℝ) := by rw [hpow]
    rw [← hpow_split, div_le_iff₀ (by positivity : 0 < (k : ℝ) * (n : ℝ) ^ (1 - β))]
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 15 * ρ by positivity)
    have hL : 15 * ρ * ((n : ℝ) / (15 * ρ)) = (n : ℝ) := by field_simp
    have hR : 15 * ρ * ((68 * c₀ + 8) * ((k : ℝ) * (n : ℝ) ^ (1 - β))) =
        (1020 * c₀ + 120) * ρ * ((k : ℝ) * (n : ℝ) ^ (1 - β)) := by ring
    linarith
  by_cases hregime : (k : ℝ) * α ≤ 1 / 2
  · have hα0 : 0 < α := by dsimp only [α]; positivity
    have hkα1 : (k : ℝ) * α ≤ 1 := by linarith
    set μ := layeredConfigDist (n := n) (k := k) hn1 α hα0.le hkα1
    have hbal : 1 + δ + β - 1 / (k : ℝ) = 1 - β := by dsimp only [β]; ring
    -- Bound `E_μ[validMatchingSize]` for any fixed deterministic algorithm `det`.
    have hdet_exp : ∀ det : DetDemandAlg n (Finset (Fin n × Fin n)) k q,
        pmfExpect μ (fun G ↦ (validMatchingSize G.graph (det.eval G.graph) : ℝ)) ≤
          (17 * c₀ + 2) * ((k : ℝ) * (n : ℝ) ^ (1 - β)) := by
      intro det
      have hcharge : ∀ G : LayeredConfig n k,
          (validMatchingSize G.graph (det.eval G.graph) : ℝ) ≤
            (G.denseSet.card : ℝ) +
            (∑ r : Fin k, ((noRemovedSet det r.1 r.isLt G.graph).card : ℝ)) +
            (∑ r : Fin k, (((yesRemovedSet det r.1 r.isLt G.graph) ∩ G.sparseSet).card : ℝ)) +
            (if IsMatching G.graph (det.eval G.graph) then
              (((uncertOutputEdges det G.graph).filter fun e ↦ e.2 ∈ G.sparseSet).card : ℝ)
            else 0) := fun G ↦ by
        by_cases hM : IsMatching G.graph (det.eval G.graph)
        · simp only [hM, ↓reduceIte]
          exact_mod_cast validMatchingSize_le_charge det G
        · rw [validMatchingSize_eq_zero hM, Nat.cast_zero]
          simp only [hM, ↓reduceIte, add_zero]
          have h1 : (0 : ℝ) ≤ (G.denseSet.card : ℝ) := Nat.cast_nonneg _
          have h2 : (0 : ℝ) ≤ ∑ r : Fin k, ((noRemovedSet det r.1 r.isLt G.graph).card : ℝ) :=
            Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
          have h3 : (0 : ℝ) ≤ ∑ r : Fin k,
              (((yesRemovedSet det r.1 r.isLt G.graph) ∩ G.sparseSet).card : ℝ) :=
            Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
          linarith
      -- 1. `E[|D|] = k * n^{1 - β}`.
      have hE_D : pmfExpect μ (fun G ↦ (G.denseSet.card : ℝ)) = (k : ℝ) * (n : ℝ) ^ (1 - β) := by
        rw [expect_denseSet_card hn1 α hα0.le hkα1, hnkα]
      -- 2. For each round `r < k`, `E[|NO_r|] ≤ 8 * c₀ * n^{1 - β}`.
      have hE_NO : ∀ r : Fin k,
          pmfExpect μ (fun G ↦ ((noRemovedSet det r.1 r.isLt G.graph).card : ℝ)) ≤
            8 * c₀ * (n : ℝ) ^ (1 - β) := by
        intro r
        refine pmfExpect_le_of_cond_le μ (fun G ↦ det.roundHist r.1 (le_of_lt r.isLt) G.graph) _
          fun τ hpos ↦ ?_
        have hne : {G : LayeredConfig n k |
            det.roundHist r.1 (le_of_lt r.isLt) G.graph = τ}.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, pmfProb_empty] at hpos; exact lt_irrefl 0 hpos
        obtain ⟨ω₀, hω₀⟩ := hne
        change det.roundHist r.1 (le_of_lt r.isLt) ω₀.graph = τ at hω₀
        set H := τ.flatten
        set Q := det.roundQueries r.1 r.isLt ω₀.graph
        have hfibre : {G : LayeredConfig n k |
            det.roundHist r.1 (le_of_lt r.isLt) G.graph = τ} = transcriptEvent H := by
          ext G; simp only [Set.mem_ofPred_eq, mem_transcriptEvent_iff, H, ← hω₀]
          exact (det.roundHist_eq_iff r.1 (le_of_lt r.isLt) ω₀.graph G.graph).1
        have hposH : 0 < pmfProb μ (transcriptEvent H) := hfibre ▸ hpos
        have hcond_eq : condPMF μ {G | det.roundHist r.1 (le_of_lt r.isLt) G.graph = τ} hpos =
            condPMF μ (transcriptEvent H) hposH := by congr 1
        rw [hcond_eq]
        set Rr := residualSet n k r.1 H
        -- Pointwise on `transcriptEvent H`: `|NO_r| ≤ (2 / n^{(r+1)/k}) * ∑_{q' ∈ Q} H_{q'}`.
        have hpw : ∀ G : LayeredConfig n k, G ∈ transcriptEvent H →
            ((noRemovedSet det r.1 r.isLt G.graph).card : ℝ) ≤
              (2 / (n : ℝ) ^ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ))) *
              ∑ i : Fin Q.length, (queryNewNoCount H Rr (Q[i.1]'i.isLt) G.graph : ℝ) := by
          intro G hmemH
          have hhist_eq : det.roundHist r.1 (le_of_lt r.isLt) G.graph = τ := by
            rwa [← hfibre] at hmemH
          have hQ_eq : det.roundQueries r.1 r.isLt G.graph = Q :=
            (det.roundHist_eq_iff r.1 (le_of_lt r.isLt) ω₀.graph G.graph).2.1
              (hhist_eq.trans hω₀.symm) r.isLt
          -- Every new NO pair `(u, v)` with `v ∈ NO_r` is counted by some `i : Fin Q.length`.
          have hnew_sub : (noRemovedSet det r.1 r.isLt G.graph).biUnion
              (fun v ↦ (histNoRows (det.roundHist (r.1 + 1) r.isLt G.graph).flatten v \
                histNoRows H v).image (·, v)) ⊆
              (Finset.univ : Finset (Fin Q.length)).biUnion fun i ↦
                (queryNoPairs (Q[i.1]'i.isLt) (dem G.graph (Q[i.1]'i.isLt))).filter
                  fun e ↦ e.2 ∈ Rr ∧ e.1 ∉ histNoRows H e.2 := by
            intro e he
            rcases Finset.mem_biUnion.mp he with ⟨v, hvNO, hev⟩
            rcases Finset.mem_image.mp hev with ⟨u, huDiff, rfl⟩
            rcases Finset.mem_sdiff.mp huDiff with ⟨hu1, hu0⟩
            have hvR : v ∈ Rr := by
              have := ((mem_noRemovedSet_iff det r.1 r.isLt G.graph v).mp hvNO).1
              rwa [hhist_eq] at this
            have hnot0 : (u, v) ∉ histNoPairs H := fun h ↦
              hu0 ((mem_histNoRows_iff H v u).mpr h)
            have hin1 : (u, v) ∈ histNoPairs (det.roundHist (r.1 + 1) r.isLt G.graph).flatten :=
              (mem_histNoRows_iff _ v u).mp hu1
            rw [roundHist_flatten_succ r.1 r.isLt det G.graph, hhist_eq, hQ_eq,
              (histPairs_append _ _).2, Finset.mem_union] at hin1
            rcases hin1 with h0 | hnew
            · exact absurd h0 hnot0
            · obtain ⟨qa, hqa_mem, hqa_no⟩ := (mem_histPairs_iff _ _).2.mp hnew
              rcases List.mem_map.mp hqa_mem with ⟨q', hq'Q, rfl⟩
              obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hq'Q
              refine Finset.mem_biUnion.mpr ⟨⟨idx, hidx⟩, Finset.mem_univ _, ?_⟩
              exact Finset.mem_filter.mpr ⟨hqa_no, hvR, hu0⟩
          have hcard_le : ∑ v ∈ noRemovedSet det r.1 r.isLt G.graph,
              (histNoRows (det.roundHist (r.1 + 1) r.isLt G.graph).flatten v \
                histNoRows H v).card ≤
              ∑ i : Fin Q.length, queryNewNoCount H Rr (Q[i.1]'i.isLt) G.graph := by
            have hbi : ((noRemovedSet det r.1 r.isLt G.graph).biUnion
                (fun v ↦ (histNoRows (det.roundHist (r.1 + 1) r.isLt G.graph).flatten v \
                  histNoRows H v).image (·, v))).card =
                ∑ v ∈ noRemovedSet det r.1 r.isLt G.graph,
                  ((histNoRows (det.roundHist (r.1 + 1) r.isLt G.graph).flatten v \
                    histNoRows H v).image (·, v)).card := by
              refine Finset.card_biUnion fun v₁ _ v₂ _ hne ↦ ?_
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro e he1 he2
              rcases Finset.mem_image.mp he1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp he2 with ⟨_, _, h2⟩
              exact hne (congrArg Prod.snd h2).symm
            calc
              ∑ v ∈ noRemovedSet det r.1 r.isLt G.graph,
                  (histNoRows (det.roundHist (r.1 + 1) r.isLt G.graph).flatten v \
                    histNoRows H v).card
                  = ∑ v ∈ noRemovedSet det r.1 r.isLt G.graph,
                      ((histNoRows (det.roundHist (r.1 + 1) r.isLt G.graph).flatten v \
                        histNoRows H v).image (·, v)).card :=
                    Finset.sum_congr rfl fun v _ ↦
                      (Finset.card_image_of_injective _ (fun a b h ↦ congrArg Prod.fst h)).symm
              _ = ((noRemovedSet det r.1 r.isLt G.graph).biUnion _).card := hbi.symm
              _ ≤ ((Finset.univ : Finset (Fin Q.length)).biUnion _).card :=
                    Finset.card_le_card hnew_sub
              _ ≤ ∑ i : Fin Q.length, queryNewNoCount H Rr (Q[i.1]'i.isLt) G.graph :=
                    Finset.card_biUnion_le
          have hsum_lb : ((noRemovedSet det r.1 r.isLt G.graph).card : ℝ) *
              ((1 / 2 : ℝ) * (n : ℝ) ^ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ))) ≤
              ∑ i : Fin Q.length, (queryNewNoCount H Rr (Q[i.1]'i.isLt) G.graph : ℝ) := by
            calc
              ((noRemovedSet det r.1 r.isLt G.graph).card : ℝ) *
                  ((1 / 2 : ℝ) * (n : ℝ) ^ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)))
                  = ∑ _v ∈ noRemovedSet det r.1 r.isLt G.graph,
                      ((1 / 2 : ℝ) * (n : ℝ) ^ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ))) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ v ∈ noRemovedSet det r.1 r.isLt G.graph,
                    (((histNoRows (det.roundHist (r.1 + 1) r.isLt G.graph).flatten v \
                      histNoRows H v).card : ℕ) : ℝ) := by
                    refine Finset.sum_le_sum fun v hv ↦ ?_
                    have := noRemoved_new_no_ge hn2 hk h2k r.isLt det G.graph hv
                    rwa [hhist_eq] at this
              _ ≤ ∑ i : Fin Q.length, (queryNewNoCount H Rr (Q[i.1]'i.isLt) G.graph : ℝ) := by
                    exact_mod_cast hcard_le
          have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) := by positivity
          rw [div_mul_eq_mul_div, le_div_iff₀ hpow_pos]
          nlinarith
        -- Take conditional expectation of `hpw`.
        have hE_le : pmfExpect (condPMF μ (transcriptEvent H) hposH)
            (fun G ↦ ((noRemovedSet det r.1 r.isLt G.graph).card : ℝ)) ≤
            (2 / (n : ℝ) ^ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ))) *
            ∑ i : Fin Q.length,
              pmfExpect (condPMF μ (transcriptEvent H) hposH)
                (fun G ↦ (queryNewNoCount H Rr (Q[i.1]'i.isLt) G.graph : ℝ)) := by
          rw [← pmfExpect_sum, ← pmfExpect_smul, pmfExpect_eq_sum, pmfExpect_eq_sum]
          refine Finset.sum_le_sum fun G _ ↦ ?_
          by_cases hG : G ∈ transcriptEvent H
          · exact mul_le_mul_of_nonneg_left (hpw G hG) ENNReal.toReal_nonneg
          · have h0 : (condPMF μ (transcriptEvent H) hposH G).toReal = 0 := by
              rw [condPMF_toReal]; simp [hG]
            rw [h0, zero_mul, zero_mul]
        have hsum_le : ∑ i : Fin Q.length,
            pmfExpect (condPMF μ (transcriptEvent H) hposH)
              (fun G ↦ (queryNewNoCount H Rr (Q[i.1]'i.isLt) G.graph : ℝ)) ≤
            (q : ℝ) * (4 / (layerEdgeProb n k ⟨r.1, by omega⟩ * α)) := by
          calc
            ∑ i : Fin Q.length, _
                ≤ ∑ _i : Fin Q.length, (4 / (layerEdgeProb n k ⟨r.1, by omega⟩ * α)) :=
                  Finset.sum_le_sum fun i _ ↦
                    (lem_query_expectation hn2 hk h2k r.isLt α hα0 hkα1 H hposH _).1
            _ = (Q.length : ℝ) * (4 / (layerEdgeProb n k ⟨r.1, by omega⟩ * α)) := by simp
            _ ≤ (q : ℝ) * (4 / (layerEdgeProb n k ⟨r.1, by omega⟩ * α)) := by
                  have hQle : (Q.length : ℝ) ≤ (q : ℝ) := by
                    exact_mod_cast det.roundQueries_length_le r.1 r.isLt ω₀.graph
                  have hpe : 0 < layerEdgeProb n k ⟨r.1, by omega⟩ := by
                    rw [layerEdgeProb_eq]; positivity
                  exact mul_le_mul_of_nonneg_right hQle (by positivity)
        have hpow_simp : (2 / (n : ℝ) ^ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ))) *
            (c₀ * (n : ℝ) ^ (1 + δ) * (4 / (layerEdgeProb n k ⟨r.1, by omega⟩ * α))) =
            8 * c₀ * (n : ℝ) ^ (1 - β) := by
          rw [layerEdgeProb_eq]
          dsimp only [α]
          have h1 : (n : ℝ) ^ (1 + δ) / ((n : ℝ) ^ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) *
              (((n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ)))⁻¹ * (n : ℝ) ^ (-β))) = (n : ℝ) ^ (1 - β) := by
            rw [← Real.rpow_neg hnpos.le, ← Real.rpow_add hnpos,
              ← Real.rpow_add hnpos, ← Real.rpow_sub hnpos]
            congr 1; push_cast
            have : (r.1 : ℝ) / (k : ℝ) + 1 / (k : ℝ) = ((r.1 : ℝ) + 1) / (k : ℝ) := by ring
            linarith [hbal]
          calc
            2 / (n : ℝ) ^ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) *
                (c₀ * (n : ℝ) ^ (1 + δ) *
                  (4 / (((n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ)))⁻¹ * (n : ℝ) ^ (-β))))
                = 8 * c₀ * ((n : ℝ) ^ (1 + δ) / ((n : ℝ) ^ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ)) *
                    (((n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ)))⁻¹ * (n : ℝ) ^ (-β)))) := by ring
            _ = 8 * c₀ * (n : ℝ) ^ (1 - β) := by rw [h1]
        have hpe : 0 < layerEdgeProb n k ⟨r.1, by omega⟩ := by rw [layerEdgeProb_eq]; positivity
        calc
          pmfExpect (condPMF μ (transcriptEvent H) hposH)
              (fun G ↦ ((noRemovedSet det r.1 r.isLt G.graph).card : ℝ))
              ≤ (2 / (n : ℝ) ^ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ))) *
                  ((q : ℝ) * (4 / (layerEdgeProb n k ⟨r.1, by omega⟩ * α))) :=
                hE_le.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
          _ ≤ (2 / (n : ℝ) ^ (((r.1 + 1 : ℕ) : ℝ) / (k : ℝ))) *
                  (c₀ * (n : ℝ) ^ (1 + δ) * (4 / (layerEdgeProb n k ⟨r.1, by omega⟩ * α))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hq (by positivity)) (by positivity)
          _ = 8 * c₀ * (n : ℝ) ^ (1 - β) := hpow_simp
      -- 3. For each round `r < k`, `E[|YES_r ∩ T_k|] ≤ 4 c₀ n^{δ + β} n^{r/k}`.
      have hE_YES : ∀ r : Fin k,
          pmfExpect μ (fun G ↦ (((yesRemovedSet det r.1 r.isLt G.graph) ∩ G.sparseSet).card : ℝ)) ≤
            4 * c₀ * (n : ℝ) ^ (δ + β) * (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ)) := by
        intro r
        refine pmfExpect_le_of_cond_le μ (fun G ↦ det.roundHist r.1 (le_of_lt r.isLt) G.graph) _
          fun τ hpos ↦ ?_
        have hne : {G : LayeredConfig n k |
            det.roundHist r.1 (le_of_lt r.isLt) G.graph = τ}.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, pmfProb_empty] at hpos; exact lt_irrefl 0 hpos
        obtain ⟨ω₀, hω₀⟩ := hne
        change det.roundHist r.1 (le_of_lt r.isLt) ω₀.graph = τ at hω₀
        set H := τ.flatten
        set Q := det.roundQueries r.1 r.isLt ω₀.graph
        have hfibre : {G : LayeredConfig n k |
            det.roundHist r.1 (le_of_lt r.isLt) G.graph = τ} = transcriptEvent H := by
          ext G; simp only [Set.mem_ofPred_eq, mem_transcriptEvent_iff, H, ← hω₀]
          exact (det.roundHist_eq_iff r.1 (le_of_lt r.isLt) ω₀.graph G.graph).1
        have hposH : 0 < pmfProb μ (transcriptEvent H) := hfibre ▸ hpos
        have hcond_eq : condPMF μ {G | det.roundHist r.1 (le_of_lt r.isLt) G.graph = τ} hpos =
            condPMF μ (transcriptEvent H) hposH := by congr 1
        rw [hcond_eq]
        set Rr := residualSet n k r.1 H
        -- Pointwise on `transcriptEvent H`: `|YES_r ∩ T_k| ≤ ∑_i 1[dem G Q[i] ∈ R_r ∩ T_k]`.
        have hpw : ∀ G : LayeredConfig n k, G ∈ transcriptEvent H →
            (((yesRemovedSet det r.1 r.isLt G.graph) ∩ G.sparseSet).card : ℝ) ≤
              ∑ i : Fin Q.length,
                if ∃ v ∈ Rr ∩ G.sparseSet, dem G.graph (Q[i.1]'i.isLt) = some v
                then (1 : ℝ) else 0 := by
          intro G hmemH
          have hhist_eq : det.roundHist r.1 (le_of_lt r.isLt) G.graph = τ := by
            rwa [← hfibre] at hmemH
          have hQ_eq : det.roundQueries r.1 r.isLt G.graph = Q :=
            (det.roundHist_eq_iff r.1 (le_of_lt r.isLt) ω₀.graph G.graph).2.1
              (hhist_eq.trans hω₀.symm) r.isLt
          have hex : ∀ v ∈ (yesRemovedSet det r.1 r.isLt G.graph) ∩ G.sparseSet,
              ∃ i : Fin Q.length, dem G.graph (Q[i.1]'i.isLt) = some v ∧ v ∈ Rr ∩ G.sparseSet := by
            intro v hv
            rcases Finset.mem_inter.mp hv with ⟨hvY, hvSp⟩
            rcases (mem_yesRemovedSet_iff det r.1 r.isLt G.graph v).mp hvY with ⟨hvRr, hvNe⟩
            rw [hhist_eq] at hvRr
            obtain ⟨u, huY1⟩ := hvNe
            have huY1' : (u, v) ∈ histYesPairs (det.roundHist (r.1 + 1) r.isLt G.graph).flatten :=
              (mem_histYesRows_iff _ v u).mp huY1
            have huNotY0 : (u, v) ∉ histYesPairs H := by
              intro h0
              have hY0 := (mem_residualSet_iff.mp hvRr).1
              have : u ∈ histYesRows H v := (mem_histYesRows_iff H v u).mpr h0
              rw [hY0] at this; exact Finset.notMem_empty _ this
            rw [roundHist_flatten_succ r.1 r.isLt det G.graph, hhist_eq, hQ_eq,
              (histPairs_append _ _).1, Finset.mem_union] at huY1'
            rcases huY1' with h0 | hnew
            · exact absurd h0 huNotY0
            · obtain ⟨qa, hqa_mem, hqa_yes⟩ := (mem_histPairs_iff _ _).1.mp hnew
              rcases List.mem_map.mp hqa_mem with ⟨q', hq'Q, rfl⟩
              obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hq'Q
              cases hans : dem G.graph (Q[idx]'hidx) with
              | none =>
                rw [hans, queryYesPairs_none] at hqa_yes
                exact absurd hqa_yes (Finset.notMem_empty _)
              | some w =>
                rw [hans, queryYesPairs_some, Finset.mem_singleton] at hqa_yes
                have hwv : w = v := (congrArg Prod.snd hqa_yes).symm
                exact ⟨⟨idx, hidx⟩, by rw [hans, hwv], Finset.mem_inter.mpr ⟨hvRr, hvSp⟩⟩
          set I : Finset (Fin Q.length) := Finset.univ.filter fun i ↦
            ∃ v ∈ Rr ∩ G.sparseSet, dem G.graph (Q[i.1]'i.isLt) = some v
          have hcard : ((yesRemovedSet det r.1 r.isLt G.graph) ∩ G.sparseSet).card ≤ I.card := by
            by_cases hneY : ((yesRemovedSet det r.1 r.isLt G.graph) ∩ G.sparseSet).Nonempty
            · obtain ⟨v₀, hv₀⟩ := hneY
              let i₀ : Fin Q.length := (hex v₀ hv₀).choose
              let f' : Fin n → Fin Q.length := fun v ↦
                if hv : v ∈ (yesRemovedSet det r.1 r.isLt G.graph) ∩ G.sparseSet then
                  (hex v hv).choose
                else i₀
              refine Finset.card_le_card_of_injOn f' ?_ ?_
              · intro v hv
                rw [Finset.mem_coe] at hv
                simp only [Finset.mem_coe, f', hv, ↓reduceDIte, I, Finset.mem_filter,
                  Finset.mem_univ, true_and]
                exact ⟨v, (hex v hv).choose_spec.2, (hex v hv).choose_spec.1⟩
              · intro v₁ hv₁ v₂ hv₂ heq
                rw [Finset.mem_coe] at hv₁ hv₂
                simp only [f', hv₁, hv₂, ↓reduceDIte] at heq
                have h1 := (hex v₁ hv₁).choose_spec.1
                have h2 := (hex v₂ hv₂).choose_spec.1
                rw [heq] at h1
                exact Option.some.inj (h1.symm.trans h2)
            · rw [Finset.not_nonempty_iff_eq_empty] at hneY
              rw [hneY, Finset.card_empty]; exact Nat.zero_le _
          have hsum_I : (I.card : ℝ) = ∑ i : Fin Q.length,
              if ∃ v ∈ Rr ∩ G.sparseSet, dem G.graph (Q[i.1]'i.isLt) = some v
              then (1 : ℝ) else 0 := by
            simp [I]
          rw [← hsum_I]; exact_mod_cast hcard
        have hE_le : pmfExpect (condPMF μ (transcriptEvent H) hposH)
            (fun G ↦ (((yesRemovedSet det r.1 r.isLt G.graph) ∩ G.sparseSet).card : ℝ)) ≤
            ∑ i : Fin Q.length, pmfProb (condPMF μ (transcriptEvent H) hposH)
              {G | ∃ v ∈ Rr ∩ G.sparseSet, dem G.graph (Q[i.1]'i.isLt) = some v} := by
          have hRHS : (∑ i : Fin Q.length, pmfProb (condPMF μ (transcriptEvent H) hposH)
              {G | ∃ v ∈ Rr ∩ G.sparseSet, dem G.graph (Q[i.1]'i.isLt) = some v}) =
              pmfExpect (condPMF μ (transcriptEvent H) hposH) (fun G ↦ ∑ i : Fin Q.length,
                if ∃ v ∈ Rr ∩ G.sparseSet, dem G.graph (Q[i.1]'i.isLt) = some v
                then (1 : ℝ) else 0) := by
            rw [pmfExpect_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [pmfProb_eq_expect]; rfl
          rw [hRHS, pmfExpect_eq_sum, pmfExpect_eq_sum]
          refine Finset.sum_le_sum fun G _ ↦ ?_
          by_cases hG : G ∈ transcriptEvent H
          · exact mul_le_mul_of_nonneg_left (hpw G hG) ENNReal.toReal_nonneg
          · have h0 : (condPMF μ (transcriptEvent H) hposH G).toReal = 0 := by
              rw [condPMF_toReal]; simp [hG]
            rw [h0, zero_mul, zero_mul]
        have hpe : 0 < layerEdgeProb n k ⟨r.1, by omega⟩ := by rw [layerEdgeProb_eq]; positivity
        have hQle : (Q.length : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast det.roundQueries_length_le r.1 r.isLt ω₀.graph
        have hpow_simp : c₀ * (n : ℝ) ^ (1 + δ) *
            (4 / ((n : ℝ) * layerEdgeProb n k ⟨r.1, by omega⟩ * α)) =
            4 * c₀ * (n : ℝ) ^ (δ + β) * (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ)) := by
          rw [layerEdgeProb_eq]; dsimp only [α]
          have h1 : (n : ℝ) ^ (1 + δ) / ((n : ℝ) * ((n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ)))⁻¹ *
              (n : ℝ) ^ (-β)) = (n : ℝ) ^ (δ + β) * (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ)) := by
            rw [← Real.rpow_neg hnpos.le]
            conv_lhs => arg 2; arg 1; arg 1; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos, ← Real.rpow_sub hnpos,
              ← Real.rpow_add hnpos]
            congr 1; ring
          calc
            c₀ * (n : ℝ) ^ (1 + δ) *
                (4 / ((n : ℝ) * ((n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ)))⁻¹ * (n : ℝ) ^ (-β)))
                = 4 * c₀ * ((n : ℝ) ^ (1 + δ) /
                    ((n : ℝ) * ((n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ)))⁻¹ * (n : ℝ) ^ (-β))) := by ring
            _ = 4 * c₀ * (n : ℝ) ^ (δ + β) * (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ)) := by rw [h1]; ring
        calc
          pmfExpect (condPMF μ (transcriptEvent H) hposH) _
              ≤ ∑ i : Fin Q.length, pmfProb (condPMF μ (transcriptEvent H) hposH) _ := hE_le
          _ ≤ ∑ _i : Fin Q.length, (4 / ((n : ℝ) * layerEdgeProb n k ⟨r.1, by omega⟩ * α)) :=
                Finset.sum_le_sum fun i _ ↦
                  (lem_query_expectation hn2 hk h2k r.isLt α hα0 hkα1 H hposH _).2
          _ = (Q.length : ℝ) * (4 / ((n : ℝ) * layerEdgeProb n k ⟨r.1, by omega⟩ * α)) := by simp
          _ ≤ (q : ℝ) * (4 / ((n : ℝ) * layerEdgeProb n k ⟨r.1, by omega⟩ * α)) :=
                mul_le_mul_of_nonneg_right hQle (by positivity)
          _ ≤ c₀ * (n : ℝ) ^ (1 + δ) * (4 / ((n : ℝ) * layerEdgeProb n k ⟨r.1, by omega⟩ * α)) :=
                mul_le_mul_of_nonneg_right hq (by positivity)
          _ = 4 * c₀ * (n : ℝ) ^ (δ + β) * (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ)) := hpow_simp
      -- 4. Expected uncertified sparse output edges ≤ 1.
      have hE_U : pmfExpect μ (fun G ↦
          if IsMatching G.graph (det.eval G.graph) then
            (((uncertOutputEdges det G.graph).filter fun e ↦ e.2 ∈ G.sparseSet).card : ℝ)
          else 0) ≤ 1 := by
        refine pmfExpect_le_of_cond_le μ (fun G ↦ det.roundHist k le_rfl G.graph) _ (B := 1)
          fun τ hpos ↦ ?_
        have hne : {G : LayeredConfig n k | det.roundHist k le_rfl G.graph = τ}.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, pmfProb_empty] at hpos; exact lt_irrefl 0 hpos
        obtain ⟨ω₀, hω₀⟩ := hne
        change det.roundHist k le_rfl ω₀.graph = τ at hω₀
        set H := τ.flatten
        set M₀ := det.eval ω₀.graph
        have hfibre : {G : LayeredConfig n k | det.roundHist k le_rfl G.graph = τ} =
            transcriptEvent H := by
          ext G; simp only [Set.mem_ofPred_eq, mem_transcriptEvent_iff, H, ← hω₀]
          exact (det.roundHist_eq_iff k le_rfl ω₀.graph G.graph).1
        have hposH : 0 < pmfProb μ (transcriptEvent H) := hfibre ▸ hpos
        have hcond_eq : condPMF μ {G | det.roundHist k le_rfl G.graph = τ} hpos =
            condPMF μ (transcriptEvent H) hposH := by congr 1
        rw [hcond_eq]
        by_cases hMcard : M₀.card ≤ n
        · set F : Finset (Fin n × Fin n) :=
            M₀.filter fun e ↦ e ∉ histYesPairs H ∧ e ∉ histNoPairs H
          have hpos_pi : 0 < pmfProb
              (pi fun _ : Fin n ↦ columnDist (n := n) (k := k) hn1 α hα0.le hkα1)
              {ω | ∀ v : Fin n, ω v ∈ colTranscriptEvent H v} := by
            have hEq : {ω : LayeredConfig n k | ∀ v : Fin n, ω v ∈ colTranscriptEvent H v} =
                transcriptEvent H := by ext ω; exact (transcriptEvent_eq_rectangle H ω).symm
            rw [hEq, ← layeredConfigDist_eq hn1 α hα0.le hkα1]; exact hposH
          have hpos_v : ∀ v : Fin n,
              0 < pmfProb (columnDist (n := n) (k := k) hn1 α hα0.le hkα1)
                (colTranscriptEvent H v) := by
            intro v
            have hprod := pmfProb_pi_rectangle
              (fun _ : Fin n ↦ columnDist (n := n) (k := k) hn1 α hα0.le hkα1)
              (colTranscriptEvent H)
            rw [hprod] at hpos_pi
            by_contra hle
            have h0 : pmfProb (columnDist (n := n) (k := k) hn1 α hα0.le hkα1)
                (colTranscriptEvent H v) = 0 := le_antisymm (not_lt.mp hle) (pmfProb_nonneg _ _)
            have hp0 : (∏ w : Fin n, pmfProb (columnDist (n := n) (k := k) hn1 α hα0.le hkα1)
                (colTranscriptEvent H w)) = 0 := Finset.prod_eq_zero (Finset.mem_univ v) h0
            linarith
          have hcond_pi : condPMF μ (transcriptEvent H) hposH =
              condPMF (pi fun _ : Fin n ↦ columnDist (n := n) (k := k) hn1 α hα0.le hkα1)
                {ω | ∀ v : Fin n, ω v ∈ colTranscriptEvent H v} hpos_pi := by
            dsimp only [μ]; congr 1
            · exact layeredConfigDist_eq hn1 α hα0.le hkα1
            · ext ω; exact transcriptEvent_eq_rectangle H ω
          have hle_F : pmfExpect (condPMF μ (transcriptEvent H) hposH)
              (fun G ↦ if IsMatching G.graph (det.eval G.graph) then
                (((uncertOutputEdges det G.graph).filter fun e ↦ e.2 ∈ G.sparseSet).card : ℝ)
              else 0) ≤
              ∑ e ∈ F, pmfProb (condPMF μ (transcriptEvent H) hposH)
                {G | e.2 ∈ G.sparseSet ∧ G.graph e = true} := by
            have hRHS : (∑ e ∈ F, pmfProb (condPMF μ (transcriptEvent H) hposH)
                {G | e.2 ∈ G.sparseSet ∧ G.graph e = true}) =
                pmfExpect (condPMF μ (transcriptEvent H) hposH)
                  (fun G ↦ ∑ e ∈ F,
                    if e.2 ∈ G.sparseSet ∧ G.graph e = true then (1 : ℝ) else 0) := by
              rw [pmfExpect_sum]
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              rw [pmfProb_eq_expect]; rfl
            rw [hRHS, pmfExpect_eq_sum, pmfExpect_eq_sum]
            refine Finset.sum_le_sum fun G _ ↦ ?_
            by_cases hG : G ∈ transcriptEvent H
            · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              by_cases hM : IsMatching G.graph (det.eval G.graph)
              · simp only [hM, ↓reduceIte]
                have hhist_eq : det.roundHist k le_rfl G.graph = τ := by rwa [← hfibre] at hG
                have hM_eq : det.eval G.graph = M₀ :=
                  (det.roundHist_eq_iff k le_rfl ω₀.graph G.graph).2.2 rfl (hhist_eq.trans hω₀.symm)
                have hset_eq : ((uncertOutputEdges det G.graph).filter fun e ↦ e.2 ∈ G.sparseSet) =
                    F.filter fun e ↦ e.2 ∈ G.sparseSet ∧ G.graph e = true := by
                  ext e
                  simp only [Finset.mem_filter, mem_uncertOutputEdges_iff, F, hhist_eq, hM_eq, H]
                  tauto
                rw [hset_eq, Finset.card_filter]; simp
              · simp only [hM, ↓reduceIte]
                exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
            · have h0 : (condPMF μ (transcriptEvent H) hposH G).toReal = 0 := by
                rw [condPMF_toReal]; simp [hG]
              rw [h0, zero_mul, zero_mul]
          have heach_e : ∀ e ∈ F, pmfProb (condPMF μ (transcriptEvent H) hposH)
              {G | e.2 ∈ G.sparseSet ∧ G.graph e = true} ≤ 1 / (n : ℝ) := by
            intro e he
            have hrect : {G : LayeredConfig n k | e.2 ∈ G.sparseSet ∧ G.graph e = true} =
                {G : LayeredConfig n k | ∀ v : Fin n, G v ∈
                  if v = e.2 then {c | c.1 = Fin.last k ∧ c.2 e.1 = true} else Set.univ} := by
              ext G
              simp only [Set.mem_ofPred_eq, LayeredConfig.graph_apply, LayeredConfig.sparseSet_eq,
                Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨h1, h2⟩ v
                by_cases hv : v = e.2
                · subst hv
                  simp only [↓reduceIte, Set.mem_ofPred_eq]
                  exact ⟨Fin.ext (by rw [h1, Fin.val_last]), h2⟩
                · simp [hv]
              · intro hall
                have := hall e.2
                simp only [↓reduceIte, Set.mem_ofPred_eq] at this
                exact ⟨(congrArg Fin.val this.1).trans (Fin.val_last k), this.2⟩
            rw [hrect, hcond_pi, condPMF_pi_rectangle, pmfProb_pi_rectangle]
            rw [Finset.prod_eq_single e.2]
            · simp only [↓reduceIte]
              have heYes : e.1 ∉ histYesRows H e.2 := fun h ↦
                (Finset.mem_filter.mp he).2.1 ((mem_histYesRows_iff H e.2 e.1).mp h)
              have heNo : e.1 ∉ histNoRows H e.2 := fun h ↦
                (Finset.mem_filter.mp he).2.2 ((mem_histNoRows_iff H e.2 e.1).mp h)
              rw [condPMF_col_layer_edge hn1 α hα0.le hkα1 H e.2 e.1 heYes heNo (hpos_v e.2)
                (Fin.last k), layerEdgeProb_last hk, one_div]
              exact mul_le_of_le_one_right (by positivity) (pmfProb_le_one _ _)
            · intro v _ hne
              simp only [hne, ↓reduceIte]
              rw [pmfProb_eq_expect]
              simp [pmfExpect_const]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hFle : (F.card : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (Finset.card_filter_le _ _).trans hMcard
          calc
            pmfExpect (condPMF μ (transcriptEvent H) hposH) _
                ≤ ∑ e ∈ F, pmfProb (condPMF μ (transcriptEvent H) hposH) _ := hle_F
            _ ≤ ∑ _e ∈ F, (1 / (n : ℝ)) := Finset.sum_le_sum heach_e
            _ = (F.card : ℝ) / (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ 1 := (div_le_one hnpos).mpr hFle
        · -- Every `G ∈ transcriptEvent H` has `¬ IsMatching G.graph (det.eval G.graph)`, so E = 0.
          have hzero : pmfExpect (condPMF μ (transcriptEvent H) hposH)
              (fun G ↦ if IsMatching G.graph (det.eval G.graph) then
                (((uncertOutputEdges det G.graph).filter fun e ↦ e.2 ∈ G.sparseSet).card : ℝ)
              else 0) = 0 := by
            rw [pmfExpect_eq_sum]
            refine Finset.sum_eq_zero fun G _ ↦ ?_
            by_cases hG : G ∈ transcriptEvent H
            · have hnotM : ¬ IsMatching G.graph (det.eval G.graph) := by
                intro hM
                have hhist_eq : det.roundHist k le_rfl G.graph = τ := by rwa [← hfibre] at hG
                have hM_eq : det.eval G.graph = M₀ :=
                  (det.roundHist_eq_iff k le_rfl ω₀.graph G.graph).2.2 rfl (hhist_eq.trans hω₀.symm)
                rw [hM_eq] at hM
                have hle : M₀.card ≤ n := by
                  have himg : (M₀.image Prod.fst).card = M₀.card :=
                    Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq ↦
                      Prod.ext heq (hM.2.1 e₁.1 e₁.2 e₂.2 h₁ (heq ▸ h₂))
                  rw [← himg]; exact (Finset.card_le_univ _).trans (by simp)
                exact hMcard hle
              simp [hnotM]
            · have h0 : (condPMF μ (transcriptEvent H) hposH G).toReal = 0 := by
                rw [condPMF_toReal]; simp [hG]
              rw [h0, zero_mul]
          rw [hzero]; norm_num
      -- Combine the 4 expected terms!
      have hNO_tot : ∑ r : Fin k,
          pmfExpect μ (fun G ↦ ((noRemovedSet det r.1 r.isLt G.graph).card : ℝ)) ≤
          8 * c₀ * ((k : ℝ) * (n : ℝ) ^ (1 - β)) := by
        calc
          ∑ r : Fin k, _ ≤ ∑ _r : Fin k, (8 * c₀ * (n : ℝ) ^ (1 - β)) :=
            Finset.sum_le_sum fun r _ ↦ hE_NO r
          _ = 8 * c₀ * ((k : ℝ) * (n : ℝ) ^ (1 - β)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hYES_tot : ∑ r : Fin k,
          pmfExpect μ (fun G ↦ (((yesRemovedSet det r.1 r.isLt G.graph) ∩ G.sparseSet).card : ℝ)) ≤
          8 * c₀ * ((k : ℝ) * (n : ℝ) ^ (1 - β)) := by
        have hpow_comb : (n : ℝ) ^ (δ + β) * (n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) =
            (n : ℝ) ^ (1 - β) := by
          rw [← Real.rpow_add hnpos]; congr 1; linarith [hbal]
        have h1 : ∑ r : Fin k,
            pmfExpect μ (fun G ↦
              (((yesRemovedSet det r.1 r.isLt G.graph) ∩ G.sparseSet).card : ℝ)) ≤
            8 * c₀ * (n : ℝ) ^ (1 - β) := by
          calc
            ∑ r : Fin k, _
                ≤ ∑ r : Fin k, (4 * c₀ * (n : ℝ) ^ (δ + β) * (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ))) :=
                  Finset.sum_le_sum fun r _ ↦ hE_YES r
            _ = 4 * c₀ * (n : ℝ) ^ (δ + β) * ∑ r : Fin k, (n : ℝ) ^ ((r.1 : ℝ) / (k : ℝ)) := by
                  rw [← Finset.mul_sum]
            _ ≤ 4 * c₀ * (n : ℝ) ^ (δ + β) * (2 * (n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))) :=
                  mul_le_mul_of_nonneg_left (sum_rpow_div_le hn2 hk h2k) (by positivity)
            _ = 8 * c₀ * ((n : ℝ) ^ (δ + β) * (n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))) := by ring
            _ = 8 * c₀ * (n : ℝ) ^ (1 - β) := by rw [hpow_comb]
        have hnn : 0 ≤ 8 * c₀ * (n : ℝ) ^ (1 - β) := by positivity
        nlinarith
      have htot := pmfExpect_mono μ hcharge
      rw [pmfExpect_add, pmfExpect_add, pmfExpect_add, pmfExpect_sum, pmfExpect_sum] at htot
      have hc0_nn : 0 ≤ c₀ * ((k : ℝ) * (n : ℝ) ^ (1 - β)) := by positivity
      linarith only [htot, hE_D, hNO_tot, hYES_tot, hE_U, hkn1β_ge1, hc0_nn]
    -- Average over `alg.dist` and select `G` with `μ(G) ≥ n / 10`.
    have hexp_le : pmfExpect μ (fun G ↦ alg.expectedMatchingSize G.graph) ≤
        (17 * c₀ + 2) * ((k : ℝ) * (n : ℝ) ^ (1 - β)) := by
      have hswap : pmfExpect μ (fun G ↦ alg.expectedMatchingSize G.graph) =
          pmfExpect alg.dist (fun ω ↦
            pmfExpect μ (fun G ↦ (validMatchingSize G.graph ((alg.alg ω).eval G.graph) : ℝ))) := by
        simp_rw [RandDemandAlg.expectedMatchingSize_eq, pmfExpect_eq_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun G _ ↦ by ring
      rw [hswap]
      exact (pmfExpect_mono alg.dist fun ω ↦ hdet_exp (alg.alg ω)).trans_eq
        (pmfExpect_const alg.dist _)
    have hH := large_matching_prob_ge_quarter hn hk α hα0.le hregime
    obtain ⟨G₀, hG₀_mem, hG₀_le⟩ := exists_mem_le_of_expect_le μ
      (fun G ↦ alg.expectedMatchingSize G.graph)
      {G | (n : ℝ) / 10 ≤ (maxMatchingSize G.graph : ℝ)}
      (fun G ↦ by rw [RandDemandAlg.expectedMatchingSize_eq]; exact pmfExpect_nonneg _ fun _ ↦
        Nat.cast_nonneg _)
      hexp_le (by norm_num : (0 : ℝ) < 1 / 4) hH
    have hdiv : ((17 * c₀ + 2) * ((k : ℝ) * (n : ℝ) ^ (1 - β))) / (1 / 4 : ℝ) =
        (68 * c₀ + 8) * ((k : ℝ) * (n : ℝ) ^ (1 - β)) := by ring
    have hG₀_exp : alg.expectedMatchingSize G₀.graph ≤
        (68 * c₀ + 8) * ((k : ℝ) * (n : ℝ) ^ (1 - β)) := by linarith
    exact ⟨G₀.graph, hG₀_mem, hG₀_exp, hconseq G₀.graph hG₀_mem hG₀_exp⟩
  · -- Trivial regime `k * α > 1 / 2`: take `K_{n,n}` (`μ = n`), where `k * n^{1 - β} > n / 2`.
    push Not at hregime
    have hK_mu : (n : ℝ) / 10 ≤ (maxMatchingSize (fun _ : Fin n × Fin n ↦ true) : ℝ) := by
      rw [maxMatchingSize_complete]; linarith
    have hK_exp : alg.expectedMatchingSize (fun _ : Fin n × Fin n ↦ true) ≤
        (68 * c₀ + 8) * ((k : ℝ) * (n : ℝ) ^ (1 - β)) := by
      have hWle : alg.expectedMatchingSize (fun _ : Fin n × Fin n ↦ true) ≤ (n : ℝ) := by
        rw [RandDemandAlg.expectedMatchingSize_eq]
        refine (pmfExpect_mono alg.dist fun ω ↦ ?_).trans_eq (pmfExpect_const alg.dist (n : ℝ))
        by_cases hM : IsMatching (fun _ ↦ true) ((alg.alg ω).eval (fun _ ↦ true))
        · rw [validMatchingSize_eq_card hM]
          exact_mod_cast (card_le_maxMatchingSize_of_isMatching hM).trans (maxMatchingSize_le_n _)
        · rw [validMatchingSize_eq_zero hM, Nat.cast_zero]
          exact Nat.cast_nonneg n
      have h1 : (n : ℝ) / 2 < (k : ℝ) * (n : ℝ) ^ (1 - β) := by rw [← hnkα]; nlinarith
      nlinarith
    exact ⟨fun _ ↦ true, hK_mu, hK_exp, hconseq _ hK_mu hK_exp⟩

/-- **Corollary `cor:random-lb-consequences`** (`k-round-lb-updated.tex:981`):
1. (One round) For `k = 1`, `n ≥ 100`, `-1 ≤ δ ≤ 1`, `c₀ ≥ 1`, and any randomised 1-round algorithm
   using `q ≤ c₀ n^{1 + δ}` queries, there exists a graph `G` with `μ(G) ≥ n / 10` on which
   `E[W] ≤ (68 c₀ + 8) * n^{(1 + δ) / 2}`, forcing any expected-size or `2/3`-prob `ρ`-approximation
   to satisfy `n^{(1 - δ) / 2} ≤ (1020 c₀ + 120) * ρ`.
2. (Constant approximation with probability `≥ n^{-d}`) For every fixed `d > 0`, `c₀ ≥ 1`, and
   constant approximation factor `ρ ≥ 1`, for all sufficiently large `n`, no randomised `k`-round
   algorithm with `1 ≤ k ≤ (1 / 4) * log n / log (log n)` and `q ≤ c₀ n` queries per round can
   return a valid `ρ`-approximation with probability at least `n^{-d}` on every graph: there exists
   `G` with `μ(G) ≥ n / 10` on which `Pr[W ≥ μ(G) / ρ] < n^{-d}`. -/
theorem cor_random_lb_consequences :
    (∀ {n q : ℕ} {Ω : Type*} [Fintype Ω] (_hn : 100 ≤ n) {δ c₀ : ℝ}
        (_hδ_lo : -1 ≤ δ) (_hδ_hi : δ ≤ 1) (_hc₀ : 1 ≤ c₀)
        (_hq : (q : ℝ) ≤ c₀ * (n : ℝ) ^ (1 + δ))
        (alg : RandDemandAlg n 1 q Ω (Finset (Fin n × Fin n))),
      ∃ G : BipartiteGraph n,
        (n : ℝ) / 10 ≤ (maxMatchingSize G : ℝ) ∧
        alg.expectedMatchingSize G ≤ (68 * c₀ + 8) * (n : ℝ) ^ ((1 + δ) / 2) ∧
        ∀ ρ : ℝ, 0 < ρ →
          (2 / 3 : ℝ) ≤ alg.probMatchingGe G ((maxMatchingSize G : ℝ) / ρ) →
          (n : ℝ) ^ ((1 - δ) / 2) ≤ (1020 * c₀ + 120) * ρ) ∧
    (∀ {d c₀ ρ : ℝ}, 0 < d → 1 ≤ c₀ → 1 ≤ ρ →
      ∃ N₀ : ℕ, ∀ (n k q : ℕ), N₀ ≤ n → 1 ≤ k →
        (k : ℝ) ≤ (1 / 4 : ℝ) * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) →
        (q : ℝ) ≤ c₀ * (n : ℝ) →
        ∀ {Ω : Type*} [Fintype Ω] (alg : RandDemandAlg n k q Ω (Finset (Fin n × Fin n))),
          ∃ G : BipartiteGraph n,
            (n : ℝ) / 10 ≤ (maxMatchingSize G : ℝ) ∧
            alg.probMatchingGe G ((maxMatchingSize G : ℝ) / ρ) < (n : ℝ) ^ (-d)) := by
  constructor
  · intro n q Ω _ hn δ c₀ hδ_lo hδ_hi hc₀ hq alg
    have h := thm_random_lb_expectation hn le_rfl (by omega : 2 ^ 1 ≤ n) hδ_lo
      (by simpa using hδ_hi) hc₀ hq alg
    obtain ⟨G, hμ, hexp, hprob⟩ := h
    refine ⟨G, hμ, ?_, ?_⟩
    · convert hexp using 1
      simp only [Nat.cast_one, one_mul]
      congr 2; ring
    · intro ρ hρ hp
      have h1 := hprob ρ hρ hp
      have h2 := (le_max_right 1 _).trans h1
      simp only [Nat.cast_one, div_one] at h2
      have hexp : (1 - δ) / 2 = 1 / (2 * (1 : ℝ)) - δ / 2 := by ring
      rw [hexp]; exact h2
  · intro d c₀ ρ hd hc₀ hρ
    set C : ℝ := 34 * ((d + 1) + 6) * c₀ + 12
    have hCpos : 0 < C := by positivity
    -- Threshold `N₀` ensuring `log n ≥ max (80 C ρ)^2 (exp 1)` and `n ≥ max 100 (⌈20 c₀⌉₊ + 1)`
    -- and `9 * n^{-1/3} ≤ 1 / (20 C ρ)`.
    set N₁ : ℕ := ⌈Real.exp ((80 * C * ρ) ^ 2)⌉₊
    set N₂ : ℕ := ⌈(180 * C * ρ) ^ 3⌉₊
    set N₃ : ℕ := ⌈20 * c₀⌉₊ + 1
    refine ⟨max (max 100 N₃) (max N₁ N₂), fun n k q hnN hk hk_ub hq Ω _ alg ↦ ?_⟩
    have hn100 : 100 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnN
    have hnN3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnN
    have hnN1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnN
    have hnN2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnN
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_ge : (80 * C * ρ) ^ 2 ≤ Real.log (n : ℝ) := by
      have h1 : Real.exp ((80 * C * ρ) ^ 2) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hnN1)
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have h80_ge1 : (80 : ℝ) ≤ 80 * C * ρ := by
      have hC1 : (1 : ℝ) ≤ C := by dsimp only [C]; nlinarith
      nlinarith
    have hlog_ge_e : Real.exp 1 ≤ Real.log (n : ℝ) := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      nlinarith
    have hloglog_ge1 : (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
      have := Real.log_le_log (Real.exp_pos 1) hlog_ge_e
      rwa [Real.log_exp] at this
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [Real.exp_pos 1]
    have hsqrt_ge : 80 * C * ρ ≤ Real.sqrt (Real.log (n : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 80 * C * ρ)]
      exact Real.sqrt_le_sqrt hlog_ge
    -- Show `2 ^ k ≤ n`.
    have h2k : 2 ^ k ≤ n := by
      have hk_le_log : (k : ℝ) ≤ (1 / 4 : ℝ) * Real.log (n : ℝ) := by
        refine hk_ub.trans ?_
        exact div_le_self (by positivity) hloglog_ge1
      have hpow : (2 : ℝ) ^ k ≤ (n : ℝ) := by
        rw [← Real.rpow_natCast (2 : ℝ) k, Real.rpow_def_of_pos (by norm_num)]
        conv_rhs => rw [← Real.exp_log hnpos]
        apply Real.exp_le_exp.mpr
        have hlog2 : Real.log 2 ≤ 1 := by
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have := Real.log_le_log (by norm_num) this
          rwa [Real.log_exp] at this
        nlinarith
      exact_mod_cast hpow
    -- Apply `thm_k_round_lb` with `δ = 0`, `c = d + 1`.
    have hlb := thm_k_round_lb hn100 hk h2k (δ := 0) (c := d + 1) (c₀ := c₀)
      (by norm_num) (by positivity) (by linarith) hc₀ (by simpa using hq) alg
    obtain ⟨G, hμG, hprob_B⟩ := hlb
    set β : ℝ := 1 / (2 * (k : ℝ)) - 0 / 2
    set B : ℝ := C * ((k : ℝ) * (n : ℝ) ^ (1 - β) * Real.sqrt (Real.log (n : ℝ)) +
      (k : ℝ) * Real.log (n : ℝ))
    have hβ_eq : β = 1 / (2 * (k : ℝ)) := by dsimp only [β]; ring
    -- Key lower bound: `(log n)^2 ≤ n^β`.
    have hlog2_le_nβ : (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ β := by
      rw [hβ_eq, Real.rpow_def_of_pos hnpos]
      have hlog_sq : (Real.log (n : ℝ)) ^ 2 = Real.exp (2 * Real.log (Real.log (n : ℝ))) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hlog_pos]
      rw [hlog_sq]
      apply Real.exp_le_exp.mpr
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hmul := (le_div_iff₀ (by linarith : 0 < Real.log (Real.log (n : ℝ)))).mp hk_ub
      have h1 : 2 * Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) / (2 * (k : ℝ)) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
        linarith only [hmul]
      rw [← div_eq_mul_one_div]
      exact h1
    -- Show `B < n / (10 * ρ) ≤ maxMatchingSize G / ρ`.
    have hB_lt : B < (maxMatchingSize G : ℝ) / ρ := by
      -- Term 1: `C * k * n^{1 - β} * √(log n) ≤ n / (20 ρ)`.
      have ht1 : C * ((k : ℝ) * (n : ℝ) ^ (1 - β) * Real.sqrt (Real.log (n : ℝ))) ≤
          (n : ℝ) / (20 * ρ) := by
        have hk_le_log : (k : ℝ) ≤ (1 / 4 : ℝ) * Real.log (n : ℝ) :=
          hk_ub.trans (div_le_self (by positivity) hloglog_ge1)
        have h1β : (n : ℝ) ^ (1 - β) = (n : ℝ) / (n : ℝ) ^ β := by
          rw [Real.rpow_sub hnpos, Real.rpow_one]
        have hsqrt_sq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) =
            Real.log (n : ℝ) := Real.mul_self_sqrt hlog_pos.le
        have hrat : (k : ℝ) * Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ β ≤
            1 / (4 * Real.sqrt (Real.log (n : ℝ))) := by
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hnpos _) (by positivity)]
          have hsq : Real.log (n : ℝ) * (Real.sqrt (Real.log (n : ℝ)) *
              Real.sqrt (Real.log (n : ℝ))) = (Real.log (n : ℝ)) ^ 2 := by
            rw [hsqrt_sq, sq]
          have hstep : (k : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
              (4 * Real.sqrt (Real.log (n : ℝ))) ≤ (Real.log (n : ℝ)) ^ 2 := by
            have : (k : ℝ) * Real.sqrt (Real.log (n : ℝ)) * (4 * Real.sqrt (Real.log (n : ℝ))) =
                (4 * (k : ℝ)) * (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) := by
              ring
            rw [this, hsqrt_sq, sq]
            nlinarith
          linarith
        have hCrat : C * (1 / (4 * Real.sqrt (Real.log (n : ℝ)))) ≤ 1 / (20 * ρ) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        calc
          C * ((k : ℝ) * (n : ℝ) ^ (1 - β) * Real.sqrt (Real.log (n : ℝ)))
              = (n : ℝ) * (C * ((k : ℝ) * Real.sqrt (Real.log (n : ℝ)) / (n : ℝ) ^ β)) := by
                rw [h1β]; ring
          _ ≤ (n : ℝ) * (C * (1 / (4 * Real.sqrt (Real.log (n : ℝ))))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrat hCpos.le) hnpos.le
          _ ≤ (n : ℝ) * (1 / (20 * ρ)) := mul_le_mul_of_nonneg_left hCrat hnpos.le
          _ = (n : ℝ) / (20 * ρ) := by ring
      -- Term 2: `C * k * log n < n / (20 ρ)`.
      have ht2 : C * ((k : ℝ) * Real.log (n : ℝ)) < (n : ℝ) / (20 * ρ) := by
        have hk_le_log : (k : ℝ) ≤ (1 / 4 : ℝ) * Real.log (n : ℝ) :=
          hk_ub.trans (div_le_self (by positivity) hloglog_ge1)
        -- `log n ≤ 3 n^{1/3}`, so `(log n)^2 ≤ 9 n^{2/3}` and `(9/4) C n^{2/3} < n / (20 ρ)`.
        have hlog_cube : Real.log (n : ℝ) ≤ 3 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
          have h1 : Real.log ((n : ℝ) ^ ((1 : ℝ) / 3)) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
            (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hnpos _)).trans (by linarith)
          rw [Real.log_rpow hnpos] at h1
          linarith
        have hcube_ge : 180 * C * ρ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
          have h1 : (180 * C * ρ) ^ 3 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnN2)
          have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / 3)
          rw [← Real.rpow_natCast (180 * C * ρ) 3, ← Real.rpow_mul (by positivity)] at h2
          norm_num at h2
          exact h2
        have hpow_mul : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
          rw [← pow_succ, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
          norm_num
        have h1 : C * ((k : ℝ) * Real.log (n : ℝ)) ≤
            (9 / 4 : ℝ) * C * ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
          have hsq : (Real.log (n : ℝ)) ^ 2 ≤ 9 * ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
            nlinarith only [hlog_cube, hlog_pos]
          have hkl : (k : ℝ) * Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
            rw [sq]; nlinarith only [hk_le_log, hlog_pos]
          have hkl2 : (k : ℝ) * Real.log (n : ℝ) ≤
              (9 / 4 : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by linarith only [hkl, hsq]
          have hmul := mul_le_mul_of_nonneg_left hkl2 hCpos.le
          linarith only [hmul]
        have h2 : (9 / 4 : ℝ) * C * ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 * (20 * ρ) < (n : ℝ) := by
          have hsq_pos : 0 < ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 :=
            pow_pos (Real.rpow_pos_of_pos hnpos _) 2
          have hrew : (9 / 4 : ℝ) * C * ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 * (20 * ρ) =
              (45 * C * ρ) * ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by ring
          have h45 : 45 * C * ρ < (n : ℝ) ^ ((1 : ℝ) / 3) := by
            have hCρ_pos : 0 < C * ρ := mul_pos hCpos (by linarith only [hρ])
            linarith only [hcube_ge, hCρ_pos]
          have hmul := mul_lt_mul_of_pos_right h45 hsq_pos
          rw [mul_comm ((n : ℝ) ^ ((1 : ℝ) / 3))] at hmul
          linarith only [hrew, hmul, hpow_mul]
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 20 * ρ)]
        have h1m := mul_le_mul_of_nonneg_right h1 (by linarith only [hρ] : (0 : ℝ) ≤ 20 * ρ)
        linarith only [h1m, h2]
      have hμ_div : (n : ℝ) / (10 * ρ) ≤ (maxMatchingSize G : ℝ) / ρ := by
        have hdiv := div_le_div_of_nonneg_right hμG (by linarith only [hρ] : (0 : ℝ) ≤ ρ)
        have hrew : (n : ℝ) / 10 / ρ = (n : ℝ) / (10 * ρ) := by ring
        linarith only [hdiv, hrew]
      have hB_eq : B = C * ((k : ℝ) * (n : ℝ) ^ (1 - β) * Real.sqrt (Real.log (n : ℝ))) +
          C * ((k : ℝ) * Real.log (n : ℝ)) := by dsimp only [B]; ring
      have hsum_half : (n : ℝ) / (20 * ρ) + (n : ℝ) / (20 * ρ) = (n : ℝ) / (10 * ρ) := by ring
      linarith only [hB_eq, ht1, ht2, hsum_half, hμ_div]
    -- Show `4 * (2 c₀ k + k + 2) * n^{-(d + 5)} < n^{-d}`.
    have hprob_lt : 4 * (2 * c₀ * (k : ℝ) + (k : ℝ) + 2) * (n : ℝ) ^ (-((d + 1) + 4)) <
        (n : ℝ) ^ (-d) := by
      have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by
        have h1 : k < 2 ^ k := Nat.lt_two_pow_self
        exact_mod_cast (le_of_lt h1).trans h2k
      have hcoeff_lt : 4 * (2 * c₀ * (k : ℝ) + (k : ℝ) + 2) < (n : ℝ) ^ (5 : ℝ) := by
        have h20 : 20 * c₀ < (n : ℝ) := by
          have : (⌈20 * c₀⌉₊ + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN3
          linarith [Nat.le_ceil (20 * c₀)]
        have hlin : 4 * (2 * c₀ * (k : ℝ) + (k : ℝ) + 2) ≤ 20 * c₀ * (n : ℝ) := by
          have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          nlinarith only [hc₀, hk_le_n, hn1r]
        have hpow5 : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ (5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
        have hsq : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) * (n : ℝ) := by norm_cast; ring
        have hmul := mul_lt_mul_of_pos_right h20 hnpos
        exact hlin.trans_lt (hmul.trans_le (hsq ▸ hpow5))
      have hsplit : (n : ℝ) ^ (-((d + 1) + 4)) = (n : ℝ) ^ (-d) / (n : ℝ) ^ (5 : ℝ) := by
        rw [← Real.rpow_sub hnpos]; congr 1; ring
      rw [hsplit, mul_div_assoc']
      exact (div_lt_iff₀ (Real.rpow_pos_of_pos hnpos _)).mpr
        (by nlinarith [Real.rpow_pos_of_pos hnpos (-d)])
    refine ⟨G, hμG, ?_⟩
    rw [RandDemandAlg.probMatchingGe_eq]
    have hsub : {ω : Ω | (maxMatchingSize G : ℝ) / ρ ≤
        (validMatchingSize G ((alg.alg ω).eval G) : ℝ)} ⊆
        {ω : Ω | B < (validMatchingSize G ((alg.alg ω).eval G) : ℝ)} := fun ω hω ↦
      lt_of_lt_of_le hB_lt hω
    exact ((pmfProb_mono alg.dist hsub).trans hprob_B).trans_lt hprob_lt

end Papers.arxiv_2610_18777
