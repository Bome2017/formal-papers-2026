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

public import Papers.arxiv_2610_18777.DeterministicLower

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Demand-OR Tradeoffs and the One-Round Threshold

Formalizes Section 6.4 of "Bipartite Matching with Few Rounds of Demand Queries"
(`arXiv:2610.18777`, `deterministic.tex`).
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Section 6.4: Deterministic Demand-OR tradeoffs and the one-round threshold -/

/-- Index bound `a * t + b < n * t` for `a < n` and `b < t` (tiny proof term for kernel speed). -/
private lemma prod_idx_lt {n t a b : ℕ} (ha : a < n) (hb : b < t) : a * t + b < n * t :=
  calc
    a * t + b < a * t + t := Nat.add_lt_add_left hb _
    _ = (a + 1) * t := (Nat.succ_mul a t).symm
    _ ≤ n * t := Nat.mul_le_mul_right t ha

/-- Two-round Demand-OR block fallback: for `n ≤ q ≤ n²`, uses 2 rounds and at most `q`
Demand-OR queries per round to achieve an `O(n² / q)`-approximation. -/
private theorem deterministic_or_blocks_two_round {n q : ℕ} (hn : 1 ≤ n) (hnq : n ≤ q)
    (hqn2 : q ≤ n ^ 2) :
    ∃ alg : DetDemandORAlg n (Finset (Fin n × Fin n)) 2 q,
      ∀ G : BipartiteGraph n,
        IsMatching G (alg.eval G) ∧
          (maxMatchingSize G : ℝ) ≤ 4 * (n : ℝ) ^ 2 / q * ((alg.eval G).card : ℝ) := by
  classical
  set t : ℕ := q / n
  have ht1 : 1 ≤ t := Nat.div_pos hnq hn
  have htn : t ≤ n := by
    have : t * n ≤ n * n := (Nat.div_mul_le_self q n).trans (by simpa [sq] using hqn2)
    exact Nat.le_of_mul_le_mul_right this hn
  have hnt_le : n * t ≤ q := by rw [mul_comm]; exact Nat.div_mul_le_self q n
  let blk : Fin t → Finset (Fin n) := fun j ↦
    Finset.univ.filter fun v : Fin n ↦ v.val % t = j.val
  set B : ℕ := (n - 1) / t + 1
  have hq1 : 1 ≤ q := hn.trans hnq
  have hB1 : 1 ≤ B := Nat.succ_le_succ (Nat.zero_le _)
  have hblk_card : ∀ j : Fin t, (blk j).card ≤ B := by
    intro j
    have hinj : Set.InjOn (fun v : Fin n ↦ v.val / t) (blk j : Set (Fin n)) := by
      intro v₁ hv₁ v₂ hv₂ heq
      simp only [Finset.mem_coe, blk, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      dsimp only at heq
      have h1 := Nat.div_add_mod v₁.val t
      have h2 := Nat.div_add_mod v₂.val t
      rw [heq, hv₁, ← hv₂] at h1
      exact Fin.ext (by linarith)
    have hmaps : Set.MapsTo (fun v : Fin n ↦ v.val / t) (blk j : Set (Fin n))
        (Finset.range B : Set ℕ) := by
      intro v _
      simp only [Finset.mem_coe, Finset.mem_range]
      have : v.val / t ≤ (n - 1) / t := Nat.div_le_div_right (by omega)
      dsimp only [B]
      omega
    exact (Finset.card_le_card_of_injOn (fun v : Fin n ↦ v.val / t) hmaps hinj).trans
      (by rw [Finset.card_range])
  have hB_bound : (B : ℝ) ≤ 4 * (n : ℝ) ^ 2 / q := by
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
    have ht_real : (q : ℝ) / (2 * n) ≤ (t : ℝ) := by
      have hqlt : q < (t + 1) * n := by
        have hdiv := Nat.div_add_mod q n
        have hmod := Nat.mod_lt q hn
        dsimp only [t]
        nlinarith
      have h2t : t + 1 ≤ 2 * t := by omega
      have hq2 : q ≤ 2 * t * n := le_trans hqlt.le (Nat.mul_le_mul_right n h2t)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n)]
      have h' : (q : ℝ) ≤ (2 * t * n : ℕ) := by exact_mod_cast hq2
      push_cast at h'
      linarith
    have hB_le : (B : ℝ) ≤ 2 * (n : ℝ) / t := by
      have h1 : (((n - 1) / t : ℕ) : ℝ) ≤ (n : ℝ) / t := by
        rw [le_div_iff₀ ht_pos]
        have : (n - 1) / t * t ≤ n := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
        exact_mod_cast this
      have h2 : (1 : ℝ) ≤ (n : ℝ) / t := by
        rw [one_le_div ht_pos]
        exact_mod_cast htn
      have hBcast : (B : ℝ) = (((n - 1) / t : ℕ) : ℝ) + 1 := by
        simp only [B, Nat.cast_add, Nat.cast_one]
      have h2n : 2 * (n : ℝ) / t = (n : ℝ) / t + (n : ℝ) / t := by ring
      linarith
    calc
      (B : ℝ) ≤ 2 * (n : ℝ) / t := hB_le
      _ ≤ 2 * (n : ℝ) / ((q : ℝ) / (2 * n)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) ht_real
      _ = 4 * (n : ℝ) ^ 2 / q := by
        have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
        have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        field_simp
        ring
  let pairsList : List (Fin n × Fin t) :=
    (List.finRange n).flatMap fun u ↦ (List.finRange t).map fun j ↦ (u, j)
  have hpairs_len : pairsList.length = n * t := by
    simp only [pairsList, List.length_flatMap, List.length_map, List.length_finRange,
      List.map_const', List.sum_replicate, smul_eq_mul]
  let qs1 : List (DemandORQuery n) := pairsList.map fun p ↦ ⟨p.1, blk p.2⟩
  have hqs1_len : qs1.length = n * t := by rw [List.length_map, hpairs_len]
  have hq1len : qs1.length ≤ q := hqs1_len.le.trans hnt_le
  -- Round 2 queries: for each `(u, j) ∈ J`, query every `(u, {v})` for `v ∈ blk j`.
  -- Since matched blocks `j` are distinct and pairwise disjoint, total round-2 queries ≤ `n ≤ q`.
  let alg : DetDemandORAlg n (Finset (Fin n × Fin n)) 2 q :=
    .step qs1 hq1len fun ans1 ↦
      let H : Fin n × Fin t → Bool := fun p ↦
        ans1 ⟨p.1.1 * t + p.2.1, hqs1_len ▸ prod_idx_lt p.1.isLt p.2.isLt⟩
      let hex := exists_maxMatching_eq_minVertexCover H
      let J := hex.choose
      -- For each `v : Fin n`, there is at most one `u` with `(u, block(v)) ∈ J`.
      let r2Pairs : List (Fin n × Fin n) :=
        (List.finRange n).filterMap fun v ↦
          let j : Fin t := ⟨v.val % t, Nat.mod_lt v.val ht1⟩
          match (List.finRange n).find? fun u ↦ decide ((u, j) ∈ J) with
          | some u => some (u, v)
          | none => none
      let qs2 : List (DemandORQuery n) := r2Pairs.map fun e ↦ ⟨e.1, {e.2}⟩
      have hq2len : qs2.length ≤ q := by
        have hlen1 : r2Pairs.length ≤ n := by
          have := List.length_filterMap_le (l := List.finRange n)
            (f := fun v : Fin n ↦
              let j : Fin t := ⟨v.val % t, Nat.mod_lt v.val ht1⟩
              match (List.finRange n).find? fun u ↦ decide ((u, j) ∈ J) with
              | some u => some (u, v)
              | none => none)
          simpa [r2Pairs] using this
        rw [List.length_map]
        exact hlen1.trans hnq
      .step qs2 hq2len fun ans2 ↦
        -- Keep one positive edge `(u, v)` per `(u, j) ∈ J`.
        let posEdges : Finset (Fin n × Fin n) :=
          ((List.finRange r2Pairs.length).filterMap fun i ↦
            if ans2 ⟨i.1, by simp [qs2]⟩ then some r2Pairs[i] else none).toFinset
        let M : Finset (Fin n × Fin n) :=
          J.biUnion fun p ↦
            match (List.finRange n).find? fun v ↦ decide (v ∈ blk p.2 ∧ (p.1, v) ∈ posEdges) with
            | some v => {(p.1, v)}
            | none => ∅
        .done M
  refine ⟨alg, fun G ↦ ?_⟩
  simp only [alg, DetDemandORAlg.eval_step, DetDemandORAlg.eval_done]
  have hpairs_get : ∀ (u : Fin n) (j : Fin t),
      pairsList[u.1 * t + j.1]'(hpairs_len ▸ prod_idx_lt u.isLt j.isLt) = (u, j) := by
    intro u j
    have hidx : ∀ (m a : ℕ) (ha : a < m) (b : ℕ) (hb : b < t),
        ((List.finRange m).flatMap fun x ↦ (List.finRange t).map fun y ↦ (x.1, y.1))[a * t + b]'(by
          simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
            List.sum_replicate, smul_eq_mul]
          exact prod_idx_lt ha hb) = (a, b) := by
      intro m
      induction m with
      | zero => intro a ha; omega
      | succ m ih =>
        intro a ha b hb
        have heqL : ((List.finRange (m + 1)).flatMap fun x ↦
              (List.finRange t).map fun y ↦ (x.1, y.1)) =
            ((List.finRange m).flatMap fun x ↦ (List.finRange t).map fun y ↦ (x.1, y.1)) ++
              (List.finRange t).map fun y ↦ (m, y.1) := by
          rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton,
            List.flatMap_map]
          rfl
        simp only [heqL]
        by_cases ham : a < m
        · have hlt : a * t + b <
              (((List.finRange m).flatMap fun x ↦
                (List.finRange t).map fun y ↦ (x.1, y.1))).length := by
            simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
              List.sum_replicate, smul_eq_mul]
            exact prod_idx_lt ham hb
          rw [List.getElem_append_left hlt]
          exact ih a ham b hb
        · have ha_eq : a = m := by omega
          subst ha_eq
          have hlen : (((List.finRange a).flatMap fun x ↦
              (List.finRange t).map fun y ↦ (x.1, y.1))).length = a * t := by
            simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
              List.sum_replicate, smul_eq_mul]
          rw [List.getElem_append_right (by rw [hlen]; omega)]
          simp [hlen]
    have h1 := hidx n u.1 u.isLt j.1 j.isLt
    have hmap2 : pairsList.map (fun p ↦ (p.1.1, p.2.1)) =
        (List.finRange n).flatMap fun x ↦ (List.finRange t).map fun y ↦ (x.1, y.1) := by
      simp only [pairsList, List.map_flatMap, List.map_map]; rfl
    have hgetm : (pairsList.map (fun p ↦ (p.1.1, p.2.1)))[u.1 * t + j.1]'(by
        rw [List.length_map, hpairs_len]
        exact prod_idx_lt u.isLt j.isLt) = (u.1, j.1) := by
      simpa [hmap2] using h1
    rw [List.getElem_map] at hgetm
    exact Prod.ext (Fin.ext (Prod.mk.inj hgetm).1) (Fin.ext (Prod.mk.inj hgetm).2)
  set H : Fin n × Fin t → Bool := fun p ↦
    demOR G (qs1[p.1.1 * t + p.2.1]'(hqs1_len ▸ prod_idx_lt p.1.isLt p.2.isLt))
  have hH_iff : ∀ u j, H (u, j) = true ↔ ∃ v ∈ blk j, G (u, v) = true := by
    intro u j
    simp only [H, qs1, List.getElem_map, hpairs_get, demOR_eq_true_iff]
  set hex := exists_maxMatching_eq_minVertexCover H
  set J := hex.choose
  set CH := hex.choose_spec.choose
  have hJ : IsMaxMatching H J := hex.choose_spec.choose_spec.1
  have hCH : IsMinVertexCover H CH := hex.choose_spec.choose_spec.2.1
  have hJeqCH : J.card = CH.size := hex.choose_spec.choose_spec.2.2
  set r2Pairs : List (Fin n × Fin n) :=
    (List.finRange n).filterMap fun v ↦
      let j : Fin t := ⟨v.val % t, Nat.mod_lt v.val ht1⟩
      match (List.finRange n).find? fun u ↦ decide ((u, j) ∈ J) with
      | some u => some (u, v)
      | none => none
  set qs2 : List (DemandORQuery n) := r2Pairs.map fun e ↦ ⟨e.1, {e.2}⟩
  set posEdges : Finset (Fin n × Fin n) :=
    ((List.finRange r2Pairs.length).filterMap fun i ↦
      if demOR G (qs2[i.1]'(by simp [qs2])) then some r2Pairs[i] else none).toFinset
  have hpos_iff : ∀ u v, (u, v) ∈ posEdges ↔
      (u, ⟨v.val % t, Nat.mod_lt v.val ht1⟩) ∈ J ∧ G (u, v) = true := by
    intro u v
    simp only [posEdges, List.mem_toFinset, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with hdem
      · simp only [Option.some.injEq] at hi
        rw [Fin.getElem_fin] at hi
        have hGuv : G (u, v) = true := by
          simp only [qs2, List.getElem_map, demOR_eq_true_iff, Finset.mem_singleton,
            exists_eq_left] at hdem
          rwa [hi] at hdem
        have hmem_r2 : (u, v) ∈ r2Pairs := hi ▸ List.getElem_mem i.isLt
        simp only [r2Pairs, List.mem_filterMap, List.mem_finRange, true_and] at hmem_r2
        rcases hmem_r2 with ⟨v', hv'⟩
        cases hfind : (List.finRange n).find?
            (fun x ↦ decide ((x, ⟨v'.val % t, Nat.mod_lt v'.val ht1⟩) ∈ J)) with
        | none => simp [hfind] at hv'
        | some u' =>
          simp only [hfind, Option.some.injEq, Prod.mk.injEq] at hv'
          rcases hv' with ⟨hu_eq, hv_eq⟩
          subst hu_eq; subst hv_eq
          have huJ : (u', ⟨v'.val % t, Nat.mod_lt v'.val ht1⟩) ∈ J := by
            simpa using List.find?_some hfind
          exact ⟨huJ, hGuv⟩
    · rintro ⟨huJ, hGuv⟩
      have hfind_some : (List.finRange n).find?
          (fun x ↦ decide ((x, ⟨v.val % t, Nat.mod_lt v.val ht1⟩) ∈ J)) = some u := by
        cases hf : (List.finRange n).find?
            (fun x ↦ decide ((x, ⟨v.val % t, Nat.mod_lt v.val ht1⟩) ∈ J)) with
        | none =>
          exfalso
          have := List.find?_eq_none.mp hf u (List.mem_finRange u)
          simp [huJ] at this
        | some u' =>
          have hu'J : (u', ⟨v.val % t, Nat.mod_lt v.val ht1⟩) ∈ J := by
            simpa using List.find?_some hf
          have heq : u' = u := hJ.1.2.2 u' u _ hu'J huJ
          rw [heq]
      have hmem_r2 : (u, v) ∈ r2Pairs := by
        simp only [r2Pairs, List.mem_filterMap, List.mem_finRange, true_and]
        exact ⟨v, by simp [hfind_some]⟩
      obtain ⟨idx, hidx_lt, hi⟩ := List.mem_iff_getElem.mp hmem_r2
      refine ⟨⟨idx, hidx_lt⟩, ?_⟩
      have hdem : demOR G (qs2[idx]'(by simp [qs2, hidx_lt])) = true := by
        simp only [qs2, List.getElem_map, demOR_eq_true_iff, Finset.mem_singleton, exists_eq_left]
        rw [hi]
        exact hGuv
      simp only [Fin.getElem_fin, hdem, ↓reduceIte, Option.some.injEq]
      exact hi
  set M : Finset (Fin n × Fin n) :=
    J.biUnion fun p ↦
      match (List.finRange n).find? fun v ↦ decide (v ∈ blk p.2 ∧ (p.1, v) ∈ posEdges) with
      | some v => {(p.1, v)}
      | none => ∅
  have hJ_pick : ∀ p ∈ J, ∃ v ∈ blk p.2,
      (List.finRange n).find? (fun w ↦ decide (w ∈ blk p.2 ∧ (p.1, w) ∈ posEdges)) = some v ∧
      G (p.1, v) = true := by
    intro p hp
    obtain ⟨v₀, hv₀blk, hGv₀⟩ := (hH_iff p.1 p.2).mp (hJ.1.1 p hp)
    have hmod : (⟨v₀.val % t, Nat.mod_lt v₀.val ht1⟩ : Fin t) = p.2 := by
      simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and] at hv₀blk
      exact Fin.ext hv₀blk
    have hv₀pos : (p.1, v₀) ∈ posEdges := (hpos_iff p.1 v₀).mpr ⟨hmod.symm ▸ hp, hGv₀⟩
    cases hf : (List.finRange n).find? (fun w ↦ decide (w ∈ blk p.2 ∧ (p.1, w) ∈ posEdges)) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hf v₀ (List.mem_finRange v₀)
      simp [hv₀blk, hv₀pos] at this
    | some v =>
      have hvspec : v ∈ blk p.2 ∧ (p.1, v) ∈ posEdges := by simpa using List.find?_some hf
      exact ⟨v, hvspec.1, rfl, ((hpos_iff p.1 v).mp hvspec.2).2⟩
  have hM : IsMatching G M := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_biUnion.mp he with ⟨p, hp, hmem⟩
      obtain ⟨v, _, hfind, hGv⟩ := hJ_pick p hp
      rw [hfind] at hmem
      simp only [Finset.mem_singleton] at hmem
      exact hmem ▸ hGv
    · intro u v₁ v₂ h₁ h₂
      rcases Finset.mem_biUnion.mp h₁ with ⟨p₁, hp₁, hm₁⟩
      rcases Finset.mem_biUnion.mp h₂ with ⟨p₂, hp₂, hm₂⟩
      obtain ⟨w₁, _, hf₁, _⟩ := hJ_pick p₁ hp₁
      obtain ⟨w₂, _, hf₂, _⟩ := hJ_pick p₂ hp₂
      rw [hf₁] at hm₁; rw [hf₂] at hm₂
      simp only [Finset.mem_singleton, Prod.mk.injEq] at hm₁ hm₂
      have hp_eq : p₁ = p₂ := Prod.ext (hm₁.1.symm.trans hm₂.1)
        (hJ.1.2.1 u p₁.2 p₂.2 (by rwa [hm₁.1]) (by rwa [hm₂.1]))
      subst hp_eq
      rw [hf₁] at hf₂
      have hw : w₁ = w₂ := Option.some.inj hf₂
      rw [hm₁.2, hm₂.2, hw]
    · intro u₁ u₂ v h₁ h₂
      rcases Finset.mem_biUnion.mp h₁ with ⟨p₁, hp₁, hm₁⟩
      rcases Finset.mem_biUnion.mp h₂ with ⟨p₂, hp₂, hm₂⟩
      obtain ⟨w₁, hw₁, hf₁, _⟩ := hJ_pick p₁ hp₁
      obtain ⟨w₂, hw₂, hf₂, _⟩ := hJ_pick p₂ hp₂
      rw [hf₁] at hm₁; rw [hf₂] at hm₂
      simp only [Finset.mem_singleton, Prod.mk.injEq] at hm₁ hm₂
      rw [← hm₁.2] at hw₁; rw [← hm₂.2] at hw₂
      simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      have hj : p₁.2 = p₂.2 := Fin.ext (hw₁.symm.trans hw₂)
      have hu := hJ.1.2.2 p₁.1 p₂.1 p₁.2 hp₁ (by rwa [hj])
      rw [hm₁.1, hm₂.1, hu]
  have hM_card : M.card = J.card := by
    let f : Fin n × Fin t → Fin n × Fin n := fun p ↦
      match (List.finRange n).find? fun v ↦ decide (v ∈ blk p.2 ∧ (p.1, v) ∈ posEdges) with
      | some v => (p.1, v)
      | none => (p.1, ⟨0, hn⟩)
    have hMeq : M = J.image f := by
      ext e
      simp only [M, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨p, hp, hm⟩
        obtain ⟨v, _, hf, _⟩ := hJ_pick p hp
        rw [hf] at hm
        simp only [Finset.mem_singleton] at hm
        refine ⟨p, hp, ?_⟩
        dsimp only [f]
        rw [hf, hm]
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨v, _, hf, _⟩ := hJ_pick p hp
        refine ⟨p, hp, ?_⟩
        dsimp only [f]
        rw [hf]
        exact Finset.mem_singleton_self _
    rw [hMeq]
    refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
    obtain ⟨v₁, hv₁, hf₁, _⟩ := hJ_pick p₁ hp₁
    obtain ⟨v₂, hv₂, hf₂, _⟩ := hJ_pick p₂ hp₂
    simp only [f, hf₁, hf₂, Prod.mk.injEq] at heq
    rcases heq with ⟨hu, hv⟩
    rw [hv] at hv₁
    simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact Prod.ext hu (Fin.ext (hv₁.symm.trans hv₂))
  -- Cover size bound: `μ(G) ≤ |C| ≤ B * |CH| = B * |J| = B * |M|`.
  let C : VertexCover (Fin n) (Fin n) := ⟨CH.left, CH.right.biUnion blk⟩
  have hC : IsVertexCover G C := by
    intro u v huv
    let j : Fin t := ⟨v.val % t, Nat.mod_lt v.val ht1⟩
    have hvblk : v ∈ blk j := by simp [blk, j]
    rcases hCH.1 u j ((hH_iff u j).mpr ⟨v, hvblk, huv⟩) with huL | hjR
    · exact Or.inl huL
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨j, hjR, hvblk⟩)
  have hmu_le : maxMatchingSize G ≤ B * M.card := by
    rw [maxMatchingSize_eq_minVertexCoverSize, hM_card, hJeqCH]
    refine (minVertexCoverSize_le_of_isVertexCover hC).trans ?_
    unfold VertexCover.size
    have hR : (CH.right.biUnion blk).card ≤ B * CH.right.card := by
      calc
        (CH.right.biUnion blk).card ≤ ∑ j ∈ CH.right, (blk j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ CH.right, B := Finset.sum_le_sum fun j _ ↦ hblk_card j
        _ = B * CH.right.card := by simp [mul_comm]
    have hL : CH.left.card ≤ B * CH.left.card := Nat.le_mul_of_pos_left _ hB1
    linarith
  refine ⟨hM, ?_⟩
  calc
    (maxMatchingSize G : ℝ) ≤ (B : ℝ) * (M.card : ℝ) := by exact_mod_cast hmu_le
    _ ≤ (4 * (n : ℝ) ^ 2 / q) * (M.card : ℝ) :=
      mul_le_mul_of_nonneg_right hB_bound (Nat.cast_nonneg _)

/-- **Theorem `thm:deterministic-or-tradeoff`, upper bound** (`deterministic.tex:676`):
For `n ≥ 2`, `n ≤ q ≤ n²`, and `k ≥ 2`, there is a deterministic `k`-round Demand-OR algorithm
using at most `q` queries per round with approximation factor `O(max(1, n² D² / (k² q)))`. -/
theorem deterministic_or_tradeoff_upper {n k q : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hnq : n ≤ q)
    (hqn2 : q ≤ n ^ 2) :
    ∃ alg : DetDemandORAlg n (Finset (Fin n × Fin n)) k q,
      ∀ G : BipartiteGraph n,
        IsMatching G (alg.eval G) ∧
          (maxMatchingSize G : ℝ) ≤
            16384 * max (1 : ℝ) ((n : ℝ) ^ 2 * (depthParam n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) *
              ((alg.eval G).card : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq0 : (q : ℝ) ≠ 0 := hq_pos.ne'
  set D := depthParam n
  have hD1 : 1 ≤ D := depthParam_pos n
  by_cases hlarge : 64 * D ≤ k
  · have h64n : 64 * D * n ≤ k * q :=
      (Nat.mul_le_mul_right n hlarge).trans (Nat.mul_le_mul_left k hnq)
    set frac : ℝ := 128 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)
    set g : ℕ := max 1 ⌈frac⌉₊
    have hg1 : 1 ≤ g := le_max_left _ _
    have hfrac_le_n : frac ≤ (n : ℝ) / 32 := by
      have hkn_r : (64 * (D : ℝ)) ≤ (k : ℝ) := by exact_mod_cast hlarge
      have hden : (0 : ℝ) < (k : ℝ) ^ 2 * q := by positivity
      rw [div_le_iff₀ hden]
      have h1 : (64 * (D : ℝ)) * (64 * (D : ℝ) * (n : ℝ)) ≤ (k : ℝ) * ((k : ℝ) * q) :=
        mul_le_mul hkn_r (by exact_mod_cast h64n) (by positivity) (by positivity)
      nlinarith
    have hgn : g ≤ n := max_le hn1 (Nat.ceil_le.mpr (hfrac_le_n.trans (by linarith)))
    have hgq : 2 * g ≤ q := by
      have hceil : ⌈frac⌉₊ ≤ q / 2 := by
        refine Nat.ceil_le.mpr ?_
        have hqdiv : (n : ℝ) / 32 ≤ ((q / 2 : ℕ) : ℝ) := by
          have : n ≤ 32 * (q / 2) := by omega
          have h' : (n : ℝ) ≤ 32 * ((q / 2 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        exact hfrac_le_n.trans hqdiv
      have : g ≤ q / 2 := max_le (by omega) hceil
      omega
    obtain ⟨kg, algG, hkg_bound, halgG⟩ := deterministic_groups hg1 hgn hgq
    have hkg_le_k : kg ≤ k := by
      have hfrac_le_g : frac ≤ (g : ℝ) :=
        (Nat.le_ceil frac).trans (by exact_mod_cast le_max_right 1 ⌈frac⌉₊)
      have hgq_lb : 128 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 / (k : ℝ) ^ 2 ≤ (g : ℝ) * q := by
        have hmul := mul_le_mul_of_nonneg_right hfrac_le_g (by positivity : (0 : ℝ) ≤ q)
        have heq : frac * q = 128 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
          dsimp only [frac]; field_simp
        linarith
      have hsqrt_lb : 8 * Real.sqrt 2 * (n : ℝ) * D / k ≤ Real.sqrt ((g : ℝ) * q) := by
        refine Real.le_sqrt_of_sq_le ?_
        have hsq : (8 * Real.sqrt 2 * (n : ℝ) * D / k) ^ 2 =
            128 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
          have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          field_simp; nlinarith [h2]
        rw [hsq]; exact hgq_lb
      have hterm1 : (D : ℝ) * (2 * Real.sqrt 2 * (n : ℝ) / Real.sqrt (g * q : ℝ)) ≤
          (k : ℝ) / 4 := by
        have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2 * n)
          (by positivity : 0 < 8 * Real.sqrt 2 * (n : ℝ) * D / k) hsqrt_lb
        have hsimp : (D : ℝ) * (2 * Real.sqrt 2 * (n : ℝ) /
            (8 * Real.sqrt 2 * (n : ℝ) * D / k)) = (k : ℝ) / 4 := by
          have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          have hD0 : (D : ℝ) ≠ 0 := by positivity
          have hk0 : (k : ℝ) ≠ 0 := by positivity
          field_simp; ring
        calc
          (D : ℝ) * (2 * Real.sqrt 2 * (n : ℝ) / Real.sqrt (g * q : ℝ))
              ≤ (D : ℝ) * (2 * Real.sqrt 2 * (n : ℝ) /
                  (8 * Real.sqrt 2 * (n : ℝ) * D / k)) :=
                mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg D)
          _ = (k : ℝ) / 4 := hsimp
      have h2D : 2 * (D : ℝ) ≤ (k : ℝ) / 2 := by
        have : (64 * D : ℝ) ≤ k := by exact_mod_cast hlarge
        linarith
      have hkg_r : (kg : ℝ) ≤ k := by
        calc
          (kg : ℝ) ≤ (D : ℝ) * (2 * Real.sqrt 2 * (n : ℝ) / Real.sqrt (g * q : ℝ) + 2) := hkg_bound
          _ = (D : ℝ) * (2 * Real.sqrt 2 * (n : ℝ) / Real.sqrt (g * q : ℝ)) + 2 * D := by ring
          _ ≤ (k : ℝ) / 4 + (k : ℝ) / 2 := add_le_add hterm1 h2D
          _ ≤ k := by linarith
      exact_mod_cast hkg_r
    have h2g_bound : (2 * g : ℝ) ≤
        16384 * max (1 : ℝ) ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) := by
      set M := max (1 : ℝ) ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q))
      have h1M : 1 ≤ M := le_max_left _ _
      have hfracM : frac ≤ 128 * M := by
        have hle : (n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q) ≤ M := le_max_right _ _
        have : frac = 128 * ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) := by
          dsimp only [frac]; ring
        linarith
      have hg_le : (g : ℝ) ≤ 129 * M := by
        dsimp only [g]
        by_cases h1 : ⌈frac⌉₊ ≤ 1
        · rw [max_eq_left h1]; norm_num; linarith
        · push Not at h1
          rw [max_eq_right h1.le]
          linarith [Nat.ceil_lt_add_one (by dsimp only [frac]; positivity : 0 ≤ frac)]
      linarith
    let algFinal : DetDemandORAlg n (Finset (Fin n × Fin n)) k q :=
      have hk_eq : kg + (k - kg) = k := by omega
      hk_eq ▸ (algG.map Prod.fst).padRounds (k - kg)
    refine ⟨algFinal, fun G ↦ ?_⟩
    have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
        (a : DetDemandORAlg n (Finset (Fin n × Fin n)) m₁ q), (hm ▸ a).eval G = a.eval G := by
      rintro m₁ _ rfl a; rfl
    simp only [algFinal]
    rw [hcast, DetDemandORAlg.eval_padRounds, DetDemandORAlg.eval_map]
    obtain ⟨hM, _, _, hmu, _⟩ := halgG G
    refine ⟨hM, ?_⟩
    calc
      (maxMatchingSize G : ℝ) ≤ (2 * g : ℝ) * ((algG.eval G).1.card : ℝ) := by exact_mod_cast hmu
      _ ≤ 16384 * max 1 ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) *
            ((algG.eval G).1.card : ℝ) :=
          mul_le_mul_of_nonneg_right h2g_bound (Nat.cast_nonneg _)
  · push Not at hlarge
    obtain ⟨alg2, halg2⟩ := deterministic_or_blocks_two_round hn1 hnq hqn2
    let algFinal : DetDemandORAlg n (Finset (Fin n × Fin n)) k q :=
      have hk_eq : 2 + (k - 2) = k := by omega
      hk_eq ▸ alg2.padRounds (k - 2)
    refine ⟨algFinal, fun G ↦ ?_⟩
    have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
        (a : DetDemandORAlg n (Finset (Fin n × Fin n)) m₁ q), (hm ▸ a).eval G = a.eval G := by
      rintro m₁ _ rfl a; rfl
    simp only [algFinal]
    rw [hcast, DetDemandORAlg.eval_padRounds]
    obtain ⟨hM, hmu⟩ := halg2 G
    refine ⟨hM, ?_⟩
    have hfac : 4 * (n : ℝ) ^ 2 / q ≤
        16384 * max (1 : ℝ) ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) := by
      have hk_r : (k : ℝ) ≤ 64 * D := by exact_mod_cast hlarge.le
      have h1 : 4 * (n : ℝ) ^ 2 / q ≤ 16384 * ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) := by
        rw [div_le_iff₀ hq_pos]
        have hmul : 16384 * ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) * q =
            16384 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 / (k : ℝ) ^ 2 := by field_simp
        rw [hmul, le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)]
        have hk2 : (k : ℝ) ^ 2 ≤ (64 * (D : ℝ)) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (n : ℝ), hk2]
      linarith [le_max_right (1 : ℝ) ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q))]
    exact hmu.trans (mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _))

/-- **Theorem `thm:deterministic-or-tradeoff`, lower bound** (`deterministic.tex:676`):
Follows immediately from `deterministic_tradeoff_lower` via `DetDemandORAlg.toDemandAlg`. -/
theorem deterministic_or_tradeoff_lower {n k q : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (hkq : n ≤ k * q) (alg : DetDemandORAlg n (Finset (Fin n × Fin n)) k q)
    (hvalid : ∀ G, IsMatching G (alg.eval G)) :
    ∃ G : BipartiteGraph n, 0 < maxMatchingSize G ∧
      (1 / 1536 : ℝ) * max (1 : ℝ) ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q)) *
        ((alg.eval G).card : ℝ) ≤ (maxMatchingSize G : ℝ) := by
  obtain ⟨G, hpos, hlb⟩ := deterministic_tradeoff_lower hn hk hq hkq alg.toDemandAlg
    (fun H ↦ by simpa [DetDemandORAlg.eval_toDemandAlg] using hvalid H)
  exact ⟨G, hpos, by simpa [DetDemandORAlg.eval_toDemandAlg] using hlb⟩

/-- **Theorem `thm:deterministic-or-one-round`, lower bound** (`deterministic.tex:721`):
Any deterministic 1-round Demand-OR algorithm using `q < n²` queries that always returns a valid
matching outputs the empty matching on some graph with `μ(G) = 1`, ruling out any finite
multiplicative approximation. -/
theorem deterministic_or_one_round_lower {n q : ℕ} (_hn : 1 ≤ n) (hq : q < n ^ 2)
    (alg : DetDemandORAlg n (Finset (Fin n × Fin n)) 1 q)
    (hvalid : ∀ G, IsMatching G (alg.eval G)) :
    ∃ G : BipartiteGraph n, maxMatchingSize G = 1 ∧ (alg.eval G).card = 0 := by
  cases alg with
  | step queries hcard next =>
    -- Pigeonhole: some left vertex `u` appears in fewer than `n` queries.
    have hex_u : ∃ u : Fin n, (queries.filter fun qr ↦ qr.u = u).length < n := by
      by_contra hall
      push Not at hall
      have hsum : n * n ≤ ∑ u : Fin n, (queries.filter fun qr ↦ qr.u = u).length := by
        calc
          n * n = ∑ _u : Fin n, n := by simp
          _ ≤ ∑ u : Fin n, (queries.filter fun qr ↦ qr.u = u).length :=
            Finset.sum_le_sum fun u _ ↦ hall u
      have hpart : (∑ u : Fin n, (queries.filter fun qr ↦ qr.u = u).length) = queries.length := by
        have hgen : ∀ qs : List (DemandORQuery n),
            (∑ u : Fin n, (qs.filter fun qr ↦ qr.u = u).length) = qs.length := by
          intro qs
          induction qs with
          | nil => simp
          | cons qr rest ih =>
            have h1 : ∀ u : Fin n,
                ((qr :: rest).filter fun x ↦ x.u = u).length =
                (if qr.u = u then 1 else 0) + (rest.filter fun x ↦ x.u = u).length := by
              intro u
              simp only [List.filter_cons, decide_eq_true_eq]
              split_ifs <;> simp [Nat.add_comm]
            rw [Finset.sum_congr rfl fun u _ ↦ h1 u, Finset.sum_add_distrib, ih, List.length_cons]
            have hunit : (∑ u : Fin n, if qr.u = u then 1 else 0) = 1 := by simp
            rw [hunit]; omega
        exact hgen queries
      have : n ^ 2 ≤ q := by
        rw [sq]
        exact (hsum.trans_eq hpart).trans hcard
      omega
    obtain ⟨u, hu_lt⟩ := hex_u
    let sets : List (Finset (Fin n)) := (queries.filter fun qr ↦ qr.u = u).map DemandORQuery.set
    have hsets_len : sets.length < n := by simpa [sets] using hu_lt
    -- Repeatedly peel off any vertex `v` that is the unique element of `S ∩ U` for some `S ∈ sets`.
    have hpeel : ∀ (m : ℕ) (U : Finset (Fin n)),
        (sets.filter fun S ↦ (S ∩ U).Nonempty).length < U.card →
        U.card ≤ m →
        ∃ U' : Finset (Fin n), U'.Nonempty ∧ U' ⊆ U ∧
          ∀ S ∈ sets, (S ∩ U').card ≠ 1 := by
      intro m
      induction m with
      | zero =>
        intro U hlt hle
        omega
      | succ m ih =>
        intro U hlt hle
        by_cases hdone : ∀ S ∈ sets, (S ∩ U).card ≠ 1
        · have hne : U.Nonempty := Finset.card_pos.mp (by omega)
          exact ⟨U, hne, Finset.Subset.rfl, hdone⟩
        · push Not at hdone
          rcases hdone with ⟨S₀, hS₀, hcard1⟩
          obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hcard1
          have hvU : v ∈ U := (Finset.mem_inter.mp (hv_eq ▸ Finset.mem_singleton_self v)).2
          let U1 := U.erase v
          have hU1_card : U1.card = U.card - 1 := Finset.card_erase_of_mem hvU
          have hS₀_pos : (S₀ ∩ U).Nonempty := ⟨v, hv_eq ▸ Finset.mem_singleton_self v⟩
          have hS₀_emp : ¬ (S₀ ∩ U1).Nonempty := by
            rintro ⟨w, hw⟩
            have hw1 := Finset.mem_inter.mp hw
            have hw2 : w ∈ S₀ ∩ U := Finset.mem_inter.mpr ⟨hw1.1, Finset.mem_of_mem_erase hw1.2⟩
            rw [hv_eq, Finset.mem_singleton] at hw2
            exact (Finset.mem_erase.mp hw1.2).1 hw2
          -- The count of nonempty intersections strictly drops by at least 1!
          have hdrop : (sets.filter fun S ↦ (S ∩ U1).Nonempty).length + 1 ≤
              (sets.filter fun S ↦ (S ∩ U).Nonempty).length := by
            have hgen : ∀ (l : List (Finset (Fin n))) (p₁ p₂ : Finset (Fin n) → Bool),
                (∀ x ∈ l, p₁ x = true → p₂ x = true) →
                (∃ x ∈ l, p₂ x = true ∧ p₁ x = false) →
                (l.filter p₁).length + 1 ≤ (l.filter p₂).length := by
              intro l p₁ p₂ hmono hex
              induction l with
              | nil => rcases hex with ⟨_, h, _⟩; simp at h
              | cons a as ih' =>
                simp only [List.filter_cons]
                by_cases h1 : p₁ a = true
                · have h2 : p₂ a = true := hmono a (by simp) h1
                  simp only [h1, h2, ↓reduceIte, List.length_cons]
                  rcases hex with ⟨x, hx, hx2, hx1⟩
                  rcases List.mem_cons.mp hx with rfl | hxas
                  · rw [h1] at hx1; exact Bool.noConfusion hx1
                  · have := ih' (fun y hy ↦ hmono y (by simp [hy])) ⟨x, hxas, hx2, hx1⟩
                    omega
                · have h1f : p₁ a = false := Bool.eq_false_iff.mpr h1
                  simp only [h1f, Bool.false_eq_true, ↓reduceIte]
                  by_cases h2 : p₂ a = true
                  · simp only [h2, ↓reduceIte, List.length_cons]
                    have hle' : (as.filter p₁).length ≤ (as.filter p₂).length := by
                      clear ih' hex h1 h1f h2
                      induction as with
                      | nil => simp
                      | cons b bs ih2 =>
                        simp only [List.filter_cons]
                        have hsub := ih2 (fun y hy ↦ hmono y (by
                          rcases List.mem_cons.mp hy with rfl | h'
                          · simp
                          · simp [h']))
                        by_cases hb1 : p₁ b = true
                        · have hb2 := hmono b (by simp) hb1
                          simp only [hb1, hb2, ↓reduceIte, List.length_cons]; omega
                        · have hb1f : p₁ b = false := Bool.eq_false_iff.mpr hb1
                          simp only [hb1f, Bool.false_eq_true, ↓reduceIte]
                          split_ifs
                          · simp only [List.length_cons]; omega
                          · omega
                    omega
                  · have h2f : p₂ a = false := Bool.eq_false_iff.mpr h2
                    simp only [h2f, Bool.false_eq_true, ↓reduceIte]
                    rcases hex with ⟨x, hx, hx2, hx1⟩
                    rcases List.mem_cons.mp hx with rfl | hxas
                    · rw [h2f] at hx2; exact Bool.noConfusion hx2
                    · exact ih' (fun y hy ↦ hmono y (by simp [hy])) ⟨x, hxas, hx2, hx1⟩
            exact hgen sets (fun S ↦ decide (S ∩ U1).Nonempty) (fun S ↦ decide (S ∩ U).Nonempty)
              (fun S _ h ↦ by
                simp only [decide_eq_true_eq] at h ⊢
                rcases h with ⟨w, hw⟩
                exact ⟨w, Finset.mem_inter.mpr
                  ⟨(Finset.mem_inter.mp hw).1, Finset.mem_of_mem_erase (Finset.mem_inter.mp hw).2⟩⟩)
              ⟨S₀, hS₀, by simp [hS₀_pos], by simp [hS₀_emp]⟩
          obtain ⟨U', hU'ne, hU'sub, hU'card⟩ := ih U1 (by omega) (by omega)
          exact ⟨U', hU'ne, hU'sub.trans (Finset.erase_subset v U), hU'card⟩
    obtain ⟨U, hUne, _, hUcard⟩ := hpeel n Finset.univ
      (lt_of_le_of_lt (List.length_filter_le _ _) (by simpa using hsets_len)) (by simp)
    -- Define `G_U` with `N(u) = U` and all other left vertices isolated.
    let GU : BipartiteGraph n := fun p ↦ decide (p.1 = u ∧ p.2 ∈ U)
    -- For every `v ∈ U`, `G_{U \ {v}}` produces the exact same answers on every query in `queries`.
    have hind : ∀ v ∈ U,
        let Gv : BipartiteGraph n := fun p ↦ decide (p.1 = u ∧ p.2 ∈ U.erase v)
        (DetDemandORAlg.step queries hcard next).eval GU =
        (DetDemandORAlg.step queries hcard next).eval Gv := by
      intro v hvU Gv
      apply DetDemandORAlg.eval_eq_of_agrees
      intro qr hqr
      have hqr_mem : qr ∈ queries := by
        cases hnext : next fun i ↦ demOR GU queries[i] with
        | done out =>
          rw [DetDemandORAlg.allQueries_step, hnext, DetDemandORAlg.allQueries_done,
            List.append_nil] at hqr
          exact hqr
      apply Bool.eq_iff_iff.mpr
      simp only [demOR_eq_true_iff, GU, Gv, decide_eq_true_eq]
      constructor
      · rintro ⟨w, hwS, rfl, hwU⟩
        have hS_in : qr.set ∈ sets :=
          List.mem_map.mpr ⟨qr, List.mem_filter.mpr ⟨hqr_mem, by simp⟩, rfl⟩
        have hne1 : (qr.set ∩ U).card ≠ 1 := hUcard qr.set hS_in
        have hpos : 0 < (qr.set ∩ U).card :=
          Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hwS, hwU⟩⟩
        have hge2 : 1 < (qr.set ∩ U).card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hge2
        by_cases hav : a = v
        · exact ⟨b, (Finset.mem_inter.mp hb).1, rfl,
            Finset.mem_erase.mpr ⟨fun hbv ↦ hab (hav.trans hbv.symm), (Finset.mem_inter.mp hb).2⟩⟩
        · exact ⟨a, (Finset.mem_inter.mp ha).1, rfl,
            Finset.mem_erase.mpr ⟨hav, (Finset.mem_inter.mp ha).2⟩⟩
      · rintro ⟨w, hwS, rfl, hwU⟩
        exact ⟨w, hwS, rfl, Finset.mem_of_mem_erase hwU⟩
    -- Any edge in `alg.eval GU` would be absent in `GU` or in `Gv` for its right endpoint `v ∈ U`.
    have hempty : (DetDemandORAlg.step queries hcard next).eval GU = ∅ := by
      ext ⟨a, b⟩
      simp only [Finset.notMem_empty, iff_false]
      intro hab
      have hGU : GU (a, b) = true := (hvalid GU).1 (a, b) hab
      simp only [GU, decide_eq_true_eq] at hGU
      rcases hGU with ⟨hau, hbU⟩
      rw [hau] at hab
      let Gv : BipartiteGraph n := fun p ↦ decide (p.1 = u ∧ p.2 ∈ U.erase b)
      have hab' : (u, b) ∈ (DetDemandORAlg.step queries hcard next).eval Gv :=
        hind b hbU ▸ hab
      have hGv := (hvalid Gv).1 (u, b) hab'
      simp [Gv] at hGv
    have hmu1 : maxMatchingSize GU = 1 := by
      apply le_antisymm
      · rw [maxMatchingSize_eq_minVertexCoverSize]
        have hC : IsVertexCover GU ⟨{u}, ∅⟩ := by
          intro a b hab
          simp only [GU, decide_eq_true_eq] at hab
          exact Or.inl (by simp [hab.1])
        simpa [VertexCover.size] using minVertexCoverSize_le_of_isVertexCover hC
      · rcases hUne with ⟨v, hvU⟩
        have hM : IsMatching GU {(u, v)} := by
          refine ⟨?_, ?_, ?_⟩
          · intro e he
            simp only [Finset.mem_singleton] at he
            simp [he, GU, hvU]
          · intro a b₁ b₂ h₁ h₂
            simp only [Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
            rw [h₁.2, h₂.2]
          · intro a₁ a₂ b h₁ h₂
            simp only [Finset.mem_singleton, Prod.mk.injEq] at h₁ h₂
            rw [h₁.1, h₂.1]
        simpa using card_le_maxMatchingSize_of_isMatching hM
    exact ⟨GU, hmu1, by simp [hempty]⟩

/-- **Theorem `thm:deterministic-or-one-round`, upper bound** (`deterministic.tex:721`):
`n²` one-round Demand-OR queries recover the entire graph and return a maximum matching. -/
theorem deterministic_or_one_round_upper (n : ℕ) :
    ∃ alg : DetDemandORAlg n (Finset (Fin n × Fin n)) 1 (n ^ 2),
      ∀ G : BipartiteGraph n, IsMaxMatching G (alg.eval G) := by
  classical
  let pairsList : List (Fin n × Fin n) :=
    (List.finRange n).flatMap fun u ↦ (List.finRange n).map fun v ↦ (u, v)
  have hpairs_len : pairsList.length = n ^ 2 := by
    simp only [pairsList, List.length_flatMap, List.length_map, List.length_finRange,
      List.map_const', List.sum_replicate, smul_eq_mul, sq]
  let qs : List (DemandORQuery n) := pairsList.map fun e ↦ ⟨e.1, {e.2}⟩
  have hqs_len : qs.length = n * n := by rw [List.length_map, hpairs_len, sq]
  let alg : DetDemandORAlg n (Finset (Fin n × Fin n)) 1 (n ^ 2) :=
    .step qs (by rw [List.length_map, hpairs_len]) fun ans ↦
      let H : BipartiteGraph n := fun e ↦
        ans ⟨e.1.1 * n + e.2.1, hqs_len ▸ prod_idx_lt e.1.isLt e.2.isLt⟩
      .done (exists_isMaxMatching H).choose
  refine ⟨alg, fun G ↦ ?_⟩
  simp only [alg, DetDemandORAlg.eval_step, DetDemandORAlg.eval_done, Fin.getElem_fin]
  have hpairs_get : ∀ u v : Fin n,
      pairsList[u.1 * n + v.1]'(by
        rw [hpairs_len, sq]
        exact prod_idx_lt u.isLt v.isLt) = (u, v) := by
    intro u v
    have hidx : ∀ (m a : ℕ) (ha : a < m) (b : ℕ) (hb : b < n),
        ((List.finRange m).flatMap fun x ↦ (List.finRange n).map fun y ↦ (x.1, y.1))[a * n + b]'(by
          simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
            List.sum_replicate, smul_eq_mul]
          exact prod_idx_lt ha hb) = (a, b) := by
      intro m
      induction m with
      | zero => intro a ha; omega
      | succ m ih =>
        intro a ha b hb
        have heqL : ((List.finRange (m + 1)).flatMap fun x ↦
              (List.finRange n).map fun y ↦ (x.1, y.1)) =
            ((List.finRange m).flatMap fun x ↦ (List.finRange n).map fun y ↦ (x.1, y.1)) ++
              (List.finRange n).map fun y ↦ (m, y.1) := by
          rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton,
            List.flatMap_map]
          rfl
        simp only [heqL]
        by_cases ham : a < m
        · have hlt : a * n + b <
              (((List.finRange m).flatMap fun x ↦
                (List.finRange n).map fun y ↦ (x.1, y.1))).length := by
            simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
              List.sum_replicate, smul_eq_mul]
            exact prod_idx_lt ham hb
          rw [List.getElem_append_left hlt]
          exact ih a ham b hb
        · have ha_eq : a = m := by omega
          subst ha_eq
          have hlen : (((List.finRange a).flatMap fun x ↦
              (List.finRange n).map fun y ↦ (x.1, y.1))).length = a * n := by
            simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
              List.sum_replicate, smul_eq_mul]
          rw [List.getElem_append_right (by rw [hlen]; omega)]
          simp [hlen]
    have h1 := hidx n u.1 u.isLt v.1 v.isLt
    have hmap2 : pairsList.map (fun p ↦ (p.1.1, p.2.1)) =
        (List.finRange n).flatMap fun x ↦ (List.finRange n).map fun y ↦ (x.1, y.1) := by
      simp only [pairsList, List.map_flatMap, List.map_map]; rfl
    have hgetm : (pairsList.map (fun p ↦ (p.1.1, p.2.1)))[u.1 * n + v.1]'(by
        rw [List.length_map, hpairs_len, sq]
        exact prod_idx_lt u.isLt v.isLt) = (u.1, v.1) := by
      simpa [hmap2] using h1
    rw [List.getElem_map] at hgetm
    exact Prod.ext (Fin.ext (Prod.mk.inj hgetm).1) (Fin.ext (Prod.mk.inj hgetm).2)
  let H : BipartiteGraph n := fun e ↦
    demOR G (qs[e.1.1 * n + e.2.1]'(hqs_len ▸ prod_idx_lt e.1.isLt e.2.isLt))
  have hH_eq : H = G := by
    funext ⟨u, v⟩
    simp only [H, qs, List.getElem_map, hpairs_get]
    apply Bool.eq_iff_iff.mpr
    simp only [demOR_eq_true_iff, Finset.mem_singleton, exists_eq_left]
  change IsMaxMatching G (exists_isMaxMatching H).choose
  rw [← hH_eq]
  exact (exists_isMaxMatching H).choose_spec.1

/-- **Theorem `thm:deterministic-or-tradeoff`, constant-approximation query complexity upper bound**
(`deterministic.tex:683`): for every `2 ≤ k ≤ n` (without the restriction `q ≥ n`), there is a
deterministic `k`-round Demand-OR algorithm using `q ≤ 64 * n² * D² / k² + 2` queries per round
that computes a 2-approximation (in fact a maximal matching when `k ≥ 8 D`, or a maximum matching
when `k < 8 D`). -/
theorem deterministic_or_const_approx_query_upper {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (_hkn : k ≤ n) :
    ∃ (q : ℕ) (alg : DetDemandORAlg n (Finset (Fin n × Fin n)) k q),
      (q : ℝ) ≤ 64 * (n : ℝ) ^ 2 * (depthParam n : ℝ) ^ 2 / (k : ℝ) ^ 2 + 2 ∧
      ∀ G : BipartiteGraph n,
        IsMatching G (alg.eval G) ∧ maxMatchingSize G ≤ 2 * (alg.eval G).card := by
  set D := depthParam n
  have hD1 : 1 ≤ D := depthParam_pos n
  by_cases hsmall : k < 8 * D
  · obtain ⟨alg1, halg1⟩ := deterministic_or_one_round_upper n
    let algFinal : DetDemandORAlg n (Finset (Fin n × Fin n)) k (n ^ 2) :=
      have hk_eq : 1 + (k - 1) = k := by omega
      hk_eq ▸ alg1.padRounds (k - 1)
    refine ⟨n ^ 2, algFinal, ?_, fun G ↦ ?_⟩
    · have hk_r : (k : ℝ) ≤ 8 * D := by exact_mod_cast hsmall.le
      have hk2 : (k : ℝ) ^ 2 ≤ 64 * (D : ℝ) ^ 2 := by nlinarith
      have h1 : (n : ℝ) ^ 2 ≤ 64 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)]
        nlinarith [sq_nonneg (n : ℝ)]
      have hcast_n2 : ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by push_cast; rfl
      linarith
    · have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
          (a : DetDemandORAlg n (Finset (Fin n × Fin n)) m₁ (n ^ 2)),
          (hm ▸ a).eval G = a.eval G := by rintro m₁ _ rfl a; rfl
      simp only [algFinal]
      rw [hcast, DetDemandORAlg.eval_padRounds]
      have hmax := halg1 G
      obtain ⟨Mstar, hMstar, hMcard⟩ := exists_isMaxMatching G
      have hge := hmax.2 Mstar hMstar.1
      exact ⟨hmax.1, by omega⟩
  · push Not at hsmall
    set frac : ℝ := 32 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 / (k : ℝ) ^ 2
    set q : ℕ := max 2 ⌈frac⌉₊
    have hq2 : 2 * 1 ≤ q := by dsimp only [q]; omega
    obtain ⟨kg, algG, hkg_bound, halgG⟩ :=
      deterministic_groups (n := n) (g := 1) (q := q) le_rfl (by omega) hq2
    have hfrac_le_q : frac ≤ (q : ℝ) :=
      (Nat.le_ceil frac).trans (by exact_mod_cast le_max_right 2 ⌈frac⌉₊)
    have hsqrt_lb : 4 * Real.sqrt 2 * (n : ℝ) * D / k ≤ Real.sqrt q := by
      refine Real.le_sqrt_of_sq_le ?_
      have hsq : (4 * Real.sqrt 2 * (n : ℝ) * D / k) ^ 2 = frac := by
        dsimp only [frac]
        have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp; nlinarith [h2]
      rw [hsq]; exact hfrac_le_q
    have hkg_le_k : kg ≤ k := by
      have hterm1 : (D : ℝ) * (2 * Real.sqrt 2 * (n : ℝ) / Real.sqrt (1 * q : ℝ)) ≤
          (k : ℝ) / 2 := by
        rw [one_mul]
        have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2 * n)
          (by positivity : 0 < 4 * Real.sqrt 2 * (n : ℝ) * D / k) hsqrt_lb
        have hsimp : (D : ℝ) * (2 * Real.sqrt 2 * (n : ℝ) /
            (4 * Real.sqrt 2 * (n : ℝ) * D / k)) = (k : ℝ) / 2 := by
          have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          have hD0 : (D : ℝ) ≠ 0 := by positivity
          have hk0 : (k : ℝ) ≠ 0 := by positivity
          field_simp; ring
        calc
          (D : ℝ) * (2 * Real.sqrt 2 * (n : ℝ) / Real.sqrt q)
              ≤ (D : ℝ) * (2 * Real.sqrt 2 * (n : ℝ) /
                  (4 * Real.sqrt 2 * (n : ℝ) * D / k)) :=
                mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg D)
          _ = (k : ℝ) / 2 := hsimp
      have h2D : 2 * (D : ℝ) ≤ (k : ℝ) / 2 := by
        have : (8 * D : ℝ) ≤ k := by exact_mod_cast hsmall
        linarith
      have hkg_r : (kg : ℝ) ≤ k := by
        have hb : (kg : ℝ) ≤ (D : ℝ) * (2 * Real.sqrt 2 * (n : ℝ) / Real.sqrt (1 * q : ℝ) + 2) := by
          simpa using hkg_bound
        calc
          (kg : ℝ) ≤ (D : ℝ) * (2 * Real.sqrt 2 * (n : ℝ) / Real.sqrt (1 * q : ℝ)) + 2 * D := by
            linarith
          _ ≤ (k : ℝ) / 2 + (k : ℝ) / 2 := add_le_add hterm1 h2D
          _ = k := by ring
      exact_mod_cast hkg_r
    let algFinal : DetDemandORAlg n (Finset (Fin n × Fin n)) k q :=
      have hk_eq : kg + (k - kg) = k := by omega
      hk_eq ▸ (algG.map Prod.fst).padRounds (k - kg)
    refine ⟨q, algFinal, ?_, fun G ↦ ?_⟩
    · have hq_le : (q : ℝ) ≤ frac + 2 := by
        dsimp only [q]
        by_cases h2 : ⌈frac⌉₊ ≤ 2
        · rw [max_eq_left h2]
          have : (0 : ℝ) ≤ frac := by dsimp only [frac]; positivity
          norm_num; linarith
        · push Not at h2
          rw [max_eq_right h2.le]
          linarith [Nat.ceil_lt_add_one (by dsimp only [frac]; positivity : 0 ≤ frac)]
      have hfrac_le : frac ≤ 64 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
        dsimp only [frac]
        have h64 : 64 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 / (k : ℝ) ^ 2 =
            2 * (32 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 / (k : ℝ) ^ 2) := by ring
        have h32 : 0 ≤ 32 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 / (k : ℝ) ^ 2 := by positivity
        linarith
      linarith
    · have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
          (a : DetDemandORAlg n (Finset (Fin n × Fin n)) m₁ q),
          (hm ▸ a).eval G = a.eval G := by rintro m₁ _ rfl a; rfl
      simp only [algFinal]
      rw [hcast, DetDemandORAlg.eval_padRounds, DetDemandORAlg.eval_map]
      obtain ⟨hM, _, _, hmu, _⟩ := halgG G
      exact ⟨hM, by simpa using hmu⟩

/-- **Theorem `thm:deterministic-or-tradeoff`, constant-approximation query complexity lower bound**
(`deterministic.tex:683`): for every `2 ≤ k ≤ n` (without the restriction `q ≥ n`), any
deterministic `k`-round `q`-query Demand-OR algorithm achieving an `α`-approximation (`α ≥ 1`)
requires `q ≥ n² / (1536 * α * k² * log(2 + n²))` queries per round. -/
theorem deterministic_or_const_approx_query_lower {n k q : ℕ} {α : ℝ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hkn : k ≤ n) (hα : 1 ≤ α)
    (alg : DetDemandORAlg n (Finset (Fin n × Fin n)) k q)
    (hvalid : ∀ G, IsMatching G (alg.eval G))
    (happrox : ∀ G, (maxMatchingSize G : ℝ) ≤ α * ((alg.eval G).card : ℝ)) :
    (n : ℝ) ^ 2 / (1536 * α * (k : ℝ) ^ 2 * Real.log (2 + (n : ℝ) ^ 2)) ≤ (q : ℝ) := by
  have hlog1 : (1 : ℝ) ≤ Real.log (2 + (n : ℝ) ^ 2) := by
    have h6 : (6 : ℝ) ≤ 2 + (n : ℝ) ^ 2 := by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have he6 : Real.exp 1 ≤ 6 := by linarith [Real.exp_one_lt_d9]
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 + (n : ℝ) ^ 2) := Real.log_le_log (Real.exp_pos 1) (he6.trans h6)
  by_cases hqn2 : n ^ 2 < q
  · have hden_ge : (1 : ℝ) ≤ 1536 * α * (k : ℝ) ^ 2 * Real.log (2 + (n : ℝ) ^ 2) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        nlinarith
      have h1 : (1 : ℝ) ≤ 1536 * α * (k : ℝ) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hlog1 (by positivity : (0 : ℝ) ≤ 1536 * α * (k : ℝ) ^ 2)]
    calc
      (n : ℝ) ^ 2 / (1536 * α * (k : ℝ) ^ 2 * Real.log (2 + (n : ℝ) ^ 2))
          ≤ (n : ℝ) ^ 2 / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
      _ = (n : ℝ) ^ 2 := div_one _
      _ ≤ (q : ℝ) := by exact_mod_cast hqn2.le
  · push Not at hqn2
    have hkq : n ≤ k * q := by
      by_contra hlt
      push Not at hlt
      obtain ⟨G, hmu1, h0⟩ := deterministic_tradeoff_infeasible (by omega) hlt alg.toDemandAlg
        (fun H ↦ by simpa [DetDemandORAlg.eval_toDemandAlg] using hvalid H)
      have happ := happrox G
      rw [DetDemandORAlg.eval_toDemandAlg] at h0
      rw [hmu1, h0] at happ
      norm_num at happ
    have hq1 : 1 ≤ q := by
      by_contra hq0
      push Not at hq0
      have : q = 0 := by omega
      subst this; omega
    obtain ⟨G, hmu_pos, hlb⟩ :=
      deterministic_or_tradeoff_lower hn (by omega) hq1 hkq alg hvalid
    have happ := happrox G
    have hlam_le : lambdaParam n k q ≤ Real.log (2 + (n : ℝ) ^ 2) := by
      rw [lambdaParam_eq]
      apply Real.log_le_log (by positivity)
      have h1 : (k : ℝ) * q / n ≤ (n : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
        have hkn_r : (k : ℝ) ≤ n := by exact_mod_cast hkn
        have hqn2_r : (q : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hqn2
        nlinarith [Nat.cast_nonneg (α := ℝ) q]
      linarith
    have hlam_pos : 0 < lambdaParam n k q := lambdaParam_pos (by omega)
    have hcard_pos : (0 : ℝ) < ((alg.eval G).card : ℝ) := by
      have hmu_r : (0 : ℝ) < maxMatchingSize G := by exact_mod_cast hmu_pos
      by_contra hle
      push Not at hle
      have h0 : ((alg.eval G).card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      rw [h0, mul_zero] at happ
      linarith
    have hbound : (n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q) ≤ 1536 * α := by
      have hmax : (n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q) ≤
          max (1 : ℝ) ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q)) := le_max_right _ _
      have h1 : (1 / 1536 : ℝ) * ((n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q * lambdaParam n k q)) *
          ((alg.eval G).card : ℝ) ≤ α * ((alg.eval G).card : ℝ) := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmax (by norm_num : (0 : ℝ) ≤ 1 / 1536)) hcard_pos.le
        linarith
      linarith [le_of_mul_le_mul_right h1 hcard_pos]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have h1 : (n : ℝ) ^ 2 ≤ 1536 * α * ((k : ℝ) ^ 2 * q * lambdaParam n k q) :=
      (div_le_iff₀ (by positivity)).mp hbound
    have h2 : (k : ℝ) ^ 2 * q * lambdaParam n k q ≤
        (k : ℝ) ^ 2 * q * Real.log (2 + (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hlam_le (by positivity)
    rw [div_le_iff₀ (by positivity)]
    nlinarith


end Papers.arxiv_2610_18777
