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

public import Papers.arxiv_2610_18777.DeterministicUpperBase

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Upper Bounds: Fallbacks, Tradeoff, and One-Round Vertex Cover

Continues Section 6.1 and proves `prop:deterministic-or-vertex-cover` of
"Bipartite Matching with Few Rounds of Demand Queries" (`arXiv:2610.18777`, `deterministic.tex`).
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Algorithms.Lean.MaxFlow

/-! ### Lemmas `lem:deterministic-blocks` and `lem:deterministic-one-pass` -/

section Fallbacks

private lemma flatMap_finRange_getElem {α : Type*} (m t : ℕ) (f : ℕ → ℕ → α)
    (a : ℕ) (ha : a < m) (b : ℕ) (hb : b < t) :
    ((List.finRange m).flatMap fun x ↦ (List.finRange t).map fun y ↦ f x.1 y.1)[a * t + b]'(by
      simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
        List.sum_replicate, smul_eq_mul]
      have : a * t + b < (a + 1) * t := by nlinarith
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right t ha)) = f a b := by
  induction m with
  | zero => omega
  | succ m ih =>
    have heqL : ((List.finRange (m + 1)).flatMap fun x ↦
          (List.finRange t).map fun y ↦ f x.1 y.1) =
        ((List.finRange m).flatMap fun x ↦ (List.finRange t).map fun y ↦ f x.1 y.1) ++
          (List.finRange t).map fun y ↦ f m y.1 := by
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
      rfl
    simp only [heqL]
    by_cases ham : a < m
    · have hlt : a * t + b <
          (((List.finRange m).flatMap fun x ↦
            (List.finRange t).map fun y ↦ f x.1 y.1)).length := by
        simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
          List.sum_replicate, smul_eq_mul]
        have : a * t + b < (a + 1) * t := by nlinarith
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right t ham)
      rw [List.getElem_append_left hlt]
      exact ih ham
    · have ha_eq : a = m := by omega
      subst ha_eq
      have hlen : (((List.finRange a).flatMap fun x ↦
          (List.finRange t).map fun y ↦ f x.1 y.1)).length = a * t := by
        simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
          List.sum_replicate, smul_eq_mul]
      rw [List.getElem_append_right (by rw [hlen]; omega)]
      simp [hlen]

/-- **Lemma `lem:deterministic-blocks`** (`deterministic.tex:162`):
For `n ≤ q ≤ n²`, there is a deterministic 1-round demand-query algorithm using at most `q`
queries that outputs a matching `M` and a vertex cover `C` with `|C| ≤ 4 (n² / q) |M|` (and in
particular `μ(G) ≤ 4 (n² / q) |M|`). -/
theorem deterministic_blocks {n q : ℕ} (hn : 1 ≤ n) (hnq : n ≤ q) (hqn2 : q ≤ n ^ 2) :
    ∃ alg : DetDemandAlg n (Finset (Fin n × Fin n) × VertexCover (Fin n) (Fin n)) 1 q,
      ∀ G : BipartiteGraph n,
        let res := alg.eval G
        IsMatching G res.1 ∧ IsVertexCover G res.2 ∧
          (res.2.size : ℝ) ≤ 4 * (n : ℝ) ^ 2 / q * (res.1.card : ℝ) ∧
          (maxMatchingSize G : ℝ) ≤ 4 * (n : ℝ) ^ 2 / q * (res.1.card : ℝ) := by
  classical
  have hq1 : 1 ≤ q := hn.trans hnq
  set t : ℕ := q / n
  have ht1 : 1 ≤ t := Nat.div_pos hnq hn
  have htn : t ≤ n := by
    have : t * n ≤ n * n := (Nat.div_mul_le_self q n).trans (by simpa [sq] using hqn2)
    exact Nat.le_of_mul_le_mul_right this hn
  have hnt_le : n * t ≤ q := by
    rw [mul_comm]; exact Nat.div_mul_le_self q n
  let blk : Fin t → Finset (Fin n) := fun j ↦
    Finset.univ.filter fun v : Fin n ↦ v.val % t = j.val
  set B : ℕ := (n - 1) / t + 1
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
  let queries : List (DemandQuery n) :=
    pairsList.map fun p ↦ ⟨p.1, permWithPrefix (blk p.2)⟩
  have hqlen : queries.length ≤ q := by
    rw [List.length_map, hpairs_len]
    exact hnt_le
  let alg : DetDemandAlg n (Finset (Fin n × Fin n) × VertexCover (Fin n) (Fin n)) 1 q :=
    .step queries hqlen fun ans ↦
      let ansOf : Fin n → Fin t → Option (Fin n) := fun u j ↦
        ans ⟨u.1 * t + j.1, by
          rw [List.length_map, hpairs_len]
          have : u.1 * t + j.1 < (u.1 + 1) * t := by nlinarith [j.isLt]
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right t u.isLt)⟩
      let H : Fin n × Fin t → Bool := fun p ↦
        match ansOf p.1 p.2 with
        | some v => decide (v ∈ blk p.2)
        | none => false
      let hex := exists_maxMatching_eq_minVertexCover H
      let J : Finset (Fin n × Fin t) := hex.choose
      let CH : VertexCover (Fin n) (Fin t) := hex.choose_spec.choose
      let M : Finset (Fin n × Fin n) :=
        J.biUnion fun p ↦
          match ansOf p.1 p.2 with
          | some v => {(p.1, v)}
          | none => ∅
      let C : VertexCover (Fin n) (Fin n) := ⟨CH.left, CH.right.biUnion blk⟩
      .done (M, C)
  refine ⟨alg, fun G ↦ ?_⟩
  simp only [alg, DetDemandAlg.eval_step, DetDemandAlg.eval_done]
  have hpairs_get : ∀ (u : Fin n) (j : Fin t),
      pairsList[u.1 * t + j.1]'(by
        rw [hpairs_len]
        have : u.1 * t + j.1 < (u.1 + 1) * t := by nlinarith [j.isLt]
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right t u.isLt)) = (u, j) := by
    intro u j
    have h1 := flatMap_finRange_getElem n t Prod.mk u.1 u.isLt j.1 j.isLt
    have hmap2 : pairsList.map (fun p ↦ (p.1.1, p.2.1)) =
        (List.finRange n).flatMap fun x ↦ (List.finRange t).map fun y ↦ (x.1, y.1) := by
      simp only [pairsList, List.map_flatMap, List.map_map]
      rfl
    have hgetm : (pairsList.map (fun p ↦ (p.1.1, p.2.1)))[u.1 * t + j.1]'(by
        rw [List.length_map, hpairs_len]
        have : u.1 * t + j.1 < (u.1 + 1) * t := by nlinarith [j.isLt]
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right t u.isLt)) = (u.1, j.1) := by
      simpa [hmap2] using h1
    rw [List.getElem_map] at hgetm
    exact Prod.ext (Fin.ext (Prod.mk.inj hgetm).1) (Fin.ext (Prod.mk.inj hgetm).2)
  set ansOf : Fin n → Fin t → Option (Fin n) := fun u j ↦
    dem G (queries[u.1 * t + j.1]'(by
      rw [List.length_map, hpairs_len]
      have : u.1 * t + j.1 < (u.1 + 1) * t := by nlinarith [j.isLt]
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right t u.isLt)))
  have hansOf_eq : ∀ u j, ansOf u j = dem G ⟨u, permWithPrefix (blk j)⟩ := by
    intro u j
    simp only [ansOf, queries, List.getElem_map, hpairs_get]
  set H : Fin n × Fin t → Bool := fun p ↦
    match ansOf p.1 p.2 with
    | some v => decide (v ∈ blk p.2)
    | none => false
  have hH_iff : ∀ u j, H (u, j) = true ↔ ∃ v ∈ blk j, G (u, v) = true := by
    intro u j
    simp only [H, hansOf_eq]
    rw [← dem_permWithPrefix_mem_iff]
    cases hdem : dem G ⟨u, permWithPrefix (blk j)⟩ with
    | none => simp
    | some v =>
      simp only [decide_eq_true_eq, Option.some.injEq]
      exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨w, hw, hvw⟩ ↦ hvw ▸ hw⟩
  set hex := exists_maxMatching_eq_minVertexCover H
  set J := hex.choose
  set CH := hex.choose_spec.choose
  have hJ : IsMaxMatching H J := hex.choose_spec.choose_spec.1
  have hCH : IsMinVertexCover H CH := hex.choose_spec.choose_spec.2.1
  have hJeqCH : J.card = CH.size := hex.choose_spec.choose_spec.2.2
  set M : Finset (Fin n × Fin n) :=
    J.biUnion fun p ↦
      match ansOf p.1 p.2 with
      | some v => {(p.1, v)}
      | none => ∅
  set C : VertexCover (Fin n) (Fin n) := ⟨CH.left, CH.right.biUnion blk⟩
  have hJ_wit : ∀ p ∈ J, ∃ v ∈ blk p.2, ansOf p.1 p.2 = some v ∧ G (p.1, v) = true := by
    intro p hp
    have hHp : H p = true := hJ.1.1 p hp
    cases hdem : ansOf p.1 p.2 with
    | none =>
      simp [H, hdem] at hHp
    | some v =>
      have hvblk : v ∈ blk p.2 := by simpa [H, hdem] using hHp
      have hGv : G (p.1, v) = true := by
        rw [hansOf_eq] at hdem
        exact (dem_eq_some_iff.mp hdem).1
      exact ⟨v, hvblk, rfl, hGv⟩
  have hM_mem : ∀ u v, (u, v) ∈ M ↔ ∃ j : Fin t, (u, j) ∈ J ∧ ansOf u j = some v := by
    intro u v
    simp only [M, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨u', j⟩, hpJ, hmem⟩
      cases hdem : ansOf u' j with
      | none => simp [hdem] at hmem
      | some w =>
        simp only [hdem, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        exact ⟨j, hpJ, hdem⟩
    · rintro ⟨j, hpJ, hdem⟩
      exact ⟨(u, j), hpJ, by simp [hdem]⟩
  have hM : IsMatching G M := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨u, v⟩ huv
      obtain ⟨j, hpJ, hdem⟩ := (hM_mem u v).mp huv
      obtain ⟨w, _, hw, hGw⟩ := hJ_wit (u, j) hpJ
      rw [hdem] at hw
      exact Option.some.inj hw ▸ hGw
    · intro u v₁ v₂ h₁ h₂
      obtain ⟨j₁, hj₁, hd₁⟩ := (hM_mem u v₁).mp h₁
      obtain ⟨j₂, hj₂, hd₂⟩ := (hM_mem u v₂).mp h₂
      have hj : j₁ = j₂ := hJ.1.2.1 u j₁ j₂ hj₁ hj₂
      subst hj
      rw [hd₁] at hd₂
      exact Option.some.inj hd₂
    · intro u₁ u₂ v h₁ h₂
      obtain ⟨j₁, hj₁, hd₁⟩ := (hM_mem u₁ v).mp h₁
      obtain ⟨j₂, hj₂, hd₂⟩ := (hM_mem u₂ v).mp h₂
      obtain ⟨w₁, hw₁, hd₁', _⟩ := hJ_wit (u₁, j₁) hj₁
      obtain ⟨w₂, hw₂, hd₂', _⟩ := hJ_wit (u₂, j₂) hj₂
      rw [hd₁] at hd₁'; rw [hd₂] at hd₂'
      have hv₁ : v ∈ blk j₁ := Option.some.inj hd₁' ▸ hw₁
      have hv₂ : v ∈ blk j₂ := Option.some.inj hd₂' ▸ hw₂
      simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      have hj : j₁ = j₂ := Fin.ext (hv₁.symm.trans hv₂)
      subst hj
      exact hJ.1.2.2 u₁ u₂ j₁ hj₁ hj₂
  have hM_card : M.card = J.card := by
    let f : Fin n × Fin t → Fin n × Fin n := fun p ↦
      match ansOf p.1 p.2 with
      | some v => (p.1, v)
      | none => (p.1, ⟨0, hn⟩)
    have hMeq : M = J.image f := by
      ext ⟨u, v⟩
      rw [hM_mem, Finset.mem_image]
      constructor
      · rintro ⟨j, hj, hdem⟩
        exact ⟨(u, j), hj, by simp [f, hdem]⟩
      · rintro ⟨⟨u', j⟩, hj, hf⟩
        obtain ⟨w, _, hdem, _⟩ := hJ_wit (u', j) hj
        simp only [f, hdem, Prod.mk.injEq] at hf
        rcases hf with ⟨rfl, rfl⟩
        exact ⟨j, hj, hdem⟩
    rw [hMeq]
    refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
    obtain ⟨v₁, hv₁, hd₁, _⟩ := hJ_wit p₁ hp₁
    obtain ⟨v₂, hv₂, hd₂, _⟩ := hJ_wit p₂ hp₂
    simp only [f, hd₁, hd₂, Prod.mk.injEq] at heq
    rcases heq with ⟨hu, hv⟩
    have hj : p₁.2 = p₂.2 := by
      rw [hv] at hv₁
      simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      exact Fin.ext (hv₁.symm.trans hv₂)
    exact Prod.ext hu hj
  have hC : IsVertexCover G C := by
    intro u v huv
    let j : Fin t := ⟨v.val % t, Nat.mod_lt v.val ht1⟩
    have hvblk : v ∈ blk j := by simp [blk, j]
    have hHuv : H (u, j) = true := (hH_iff u j).mpr ⟨v, hvblk, huv⟩
    rcases hCH.1 u j hHuv with huL | hjR
    · exact Or.inl huL
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨j, hjR, hvblk⟩)
  have hC_le : C.size ≤ B * M.card := by
    rw [hM_card, hJeqCH]
    unfold VertexCover.size
    have hR : (CH.right.biUnion blk).card ≤ B * CH.right.card := by
      calc
        (CH.right.biUnion blk).card ≤ ∑ j ∈ CH.right, (blk j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ CH.right, B := Finset.sum_le_sum fun j _ ↦ hblk_card j
        _ = CH.right.card * B := by simp
        _ = B * CH.right.card := mul_comm _ _
    have hL : CH.left.card ≤ B * CH.left.card := Nat.le_mul_of_pos_left _ hB1
    linarith
  have hC_real : (C.size : ℝ) ≤ 4 * (n : ℝ) ^ 2 / q * (M.card : ℝ) := by
    calc
      (C.size : ℝ) ≤ (B : ℝ) * (M.card : ℝ) := by exact_mod_cast hC_le
      _ ≤ (4 * (n : ℝ) ^ 2 / q) * (M.card : ℝ) :=
        mul_le_mul_of_nonneg_right hB_bound (Nat.cast_nonneg _)
  have hmu_real : (maxMatchingSize G : ℝ) ≤ 4 * (n : ℝ) ^ 2 / q * (M.card : ℝ) := by
    have hmu_le : maxMatchingSize G ≤ C.size := by
      rw [maxMatchingSize_eq_minVertexCoverSize]
      exact minVertexCoverSize_le_of_isVertexCover hC
    exact (Nat.cast_le.mpr hmu_le).trans hC_real
  exact ⟨hM, hC, hC_real, hmu_real⟩

/-- Greedy step for a single round of the one-pass algorithm. -/
private def onePassGreedy {n : ℕ} :
    List (Fin n × Option (Fin n)) → Finset (Fin n × Fin n) × Finset (Fin n) × Bool →
      Finset (Fin n × Fin n) × Finset (Fin n) × Bool
  | [], st => st
  | (u, some v) :: rest, (M, matchedR, prod) =>
      if v ∉ matchedR then
        onePassGreedy rest (insert (u, v) M, insert v matchedR, true)
      else
        onePassGreedy rest (M, matchedR, prod)
  | (_, none) :: rest, st => onePassGreedy rest st

private lemma onePassGreedy_spec {n : ℕ} (G : BipartiteGraph n)
    (items : List (Fin n × Option (Fin n))) (M₀ : Finset (Fin n × Fin n))
    (R₀ : Finset (Fin n)) (prod₀ : Bool)
    (hM₀ : IsMatching G M₀)
    (hR₀ : R₀ = M₀.image Prod.snd)
    (hLdisj : ∀ p ∈ items, ∀ e ∈ M₀, e.1 ≠ p.1)
    (hnd : (items.map Prod.fst).Nodup)
    (hvalid : ∀ p ∈ items, ∀ v, p.2 = some v → G (p.1, v) = true) :
    let res := onePassGreedy items (M₀, R₀, prod₀)
    IsMatching G res.1 ∧
      M₀ ⊆ res.1 ∧
      res.2.1 = res.1.image Prod.snd ∧
      (∀ e ∈ res.1 \ M₀, e.1 ∈ items.map Prod.fst) ∧
      (res.2.2 = true → prod₀ = true ∨ M₀.card < res.1.card) ∧
      (res.2.2 = false → ∀ p ∈ items, ∀ v, p.2 = some v → v ∈ R₀) := by
  induction items generalizing M₀ R₀ prod₀ with
  | nil =>
    simp only [onePassGreedy]
    refine ⟨hM₀, Finset.Subset.rfl, hR₀, by simp, fun h ↦ Or.inl h, by simp⟩
  | cons p rest ih =>
    rcases p with ⟨u, opt⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases opt with
    | none =>
      simp only [onePassGreedy]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih M₀ R₀ prod₀ hM₀ hR₀
        (fun q hq ↦ hLdisj q (by simp [hq])) hnd.2
        (fun q hq ↦ hvalid q (by simp [hq]))
      refine ⟨h1, h2, h3, fun e he ↦ by simp [h4 e he], h5, fun hf q hq v hv ↦ ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · simp at hv
      · exact h6 hf q hq' v hv
    | some v =>
      dsimp only
      simp only [onePassGreedy]
      by_cases hv : v ∉ R₀
      · simp only [hv, not_false_eq_true, ↓reduceIte]
        have hGuv : G (u, v) = true := hvalid (u, some v) (by simp) v rfl
        have hM' : IsMatching G (insert (u, v) M₀) := by
          refine ⟨?_, ?_, ?_⟩
          · intro e he
            rcases Finset.mem_insert.mp he with rfl | heM
            · exact hGuv
            · exact hM₀.1 e heM
          · intro a b₁ b₂ h₁ h₂
            rcases Finset.mem_insert.mp h₁ with h1 | h1 <;>
            rcases Finset.mem_insert.mp h₂ with h2 | h2
            · exact (Prod.mk.inj (h1.trans h2.symm)).2
            · exfalso; exact hLdisj (u, some v) (by simp) (a, b₂) h2 (Prod.mk.inj h1).1
            · exfalso; exact hLdisj (u, some v) (by simp) (a, b₁) h1 (Prod.mk.inj h2).1
            · exact hM₀.2.1 a b₁ b₂ h1 h2
          · intro a₁ a₂ b h₁ h₂
            rcases Finset.mem_insert.mp h₁ with h1 | h1 <;>
            rcases Finset.mem_insert.mp h₂ with h2 | h2
            · exact (Prod.mk.inj (h1.trans h2.symm)).1
            · exfalso
              have : v ∈ R₀ := hR₀.symm ▸ Finset.mem_image.mpr ⟨(a₂, b), h2, (Prod.mk.inj h1).2⟩
              exact hv this
            · exfalso
              have : v ∈ R₀ := hR₀.symm ▸ Finset.mem_image.mpr ⟨(a₁, b), h1, (Prod.mk.inj h2).2⟩
              exact hv this
            · exact hM₀.2.2 a₁ a₂ b h1 h2
        have hnotmem : (u, v) ∉ M₀ := fun h ↦ hLdisj (u, some v) (by simp) (u, v) h rfl
        have hR' : insert v R₀ = (insert (u, v) M₀).image Prod.snd := by
          rw [Finset.image_insert, hR₀]
        have hLdisj' : ∀ q ∈ rest, ∀ e ∈ insert (u, v) M₀, e.1 ≠ q.1 := by
          intro q hq e he
          rcases Finset.mem_insert.mp he with rfl | heM
          · intro heq; exact hnd.1 (List.mem_map.mpr ⟨q, hq, heq.symm⟩)
          · exact hLdisj q (by simp [hq]) e heM
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (insert (u, v) M₀) (insert v R₀) true hM' hR'
          hLdisj' hnd.2 (fun q hq ↦ hvalid q (by simp [hq]))
        have hlt : M₀.card < (onePassGreedy rest (insert (u, v) M₀, insert v R₀, true)).1.card := by
          have hcard1 : M₀.card < (insert (u, v) M₀).card := by
            rw [Finset.card_insert_of_notMem hnotmem]; omega
          exact lt_of_lt_of_le hcard1 (Finset.card_le_card h2)
        have hprod_true :
            (onePassGreedy rest (insert (u, v) M₀, insert v R₀, true)).2.2 = true := by
          have : ∀ (l : List (Fin n × Option (Fin n)))
              (st : Finset (Fin n × Fin n) × Finset (Fin n) × Bool),
              st.2.2 = true → (onePassGreedy l st).2.2 = true := by
            intro l
            induction l with
            | nil => intro st h; exact h
            | cons a as ih' =>
              rcases a with ⟨_, opt⟩
              cases opt <;> intro ⟨_, _, _⟩ h
              · exact ih' _ h
              · simp only [onePassGreedy]
                split_ifs
                · exact ih' _ h
                · exact ih' _ rfl
          exact this rest _ rfl
        refine ⟨h1, (Finset.subset_insert _ _).trans h2, h3, ?_, fun _ ↦ Or.inr hlt, ?_⟩
        · intro e he
          rw [Finset.mem_sdiff] at he
          by_cases huv : e = (u, v)
          · subst huv; simp
          · have := h4 e (Finset.mem_sdiff.mpr ⟨he.1, by simp [huv, he.2]⟩)
            simp [this]
        · intro hf
          rw [hprod_true] at hf
          exact Bool.noConfusion hf
      · simp only [hv, ↓reduceIte]
        push Not at hv
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih M₀ R₀ prod₀ hM₀ hR₀
          (fun q hq ↦ hLdisj q (by simp [hq])) hnd.2
          (fun q hq ↦ hvalid q (by simp [hq]))
        refine ⟨h1, h2, h3, fun e he ↦ by simp [h4 e he], h5, fun hf q hq w hw ↦ ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · have : w = v := Option.some.inj hw.symm
          exact this ▸ hv
        · exact h6 hf q hq' w hw

/-- Recursive `rem`-round single-pass batch algorithm. -/
private noncomputable def onePassRun {n q : ℕ} (batch : ℕ → List (Fin n))
    (hblen : ∀ r, (batch r).length ≤ q) :
    (rem r : ℕ) → Finset (Fin n × Fin n) × Finset (Fin n) × Finset (Fin n) →
      DetDemandAlg n (Finset (Fin n × Fin n) × Finset (Fin n) × Finset (Fin n)) rem q
  | 0, _, st => .done st
  | rem + 1, r, (M, matchedR, prodLeft) =>
      let B := batch r
      let queries : List (DemandQuery n) :=
        B.map fun u ↦ ⟨u, permWithPrefix (Finset.univ \ matchedR)⟩
      .step queries (by rw [List.length_map]; exact hblen r) fun ans ↦
        let items : List (Fin n × Option (Fin n)) :=
          (List.finRange B.length).map fun i ↦ (B[i], ans ⟨i.1, by simp [queries]⟩)
        let res := onePassGreedy items (M, matchedR, false)
        let prodLeft' := if res.2.2 then prodLeft ∪ B.toFinset else prodLeft
        onePassRun batch hblen rem (r + 1) (res.1, res.2.1, prodLeft')

/-- **Lemma `lem:deterministic-one-pass`** (`deterministic.tex:194`):
If `k q ≥ n` (with `n, k, q ≥ 1`), there is a deterministic `k`-round demand-query algorithm using
at most `q` queries per round that outputs a matching `M` and a vertex cover `C` with
`|C| ≤ (⌈n / k⌉ + 1) |M|`. -/
theorem deterministic_one_pass {n k q : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hkq : n ≤ k * q) :
    ∃ alg : DetDemandAlg n (Finset (Fin n × Fin n) × VertexCover (Fin n) (Fin n)) k q,
      ∀ G : BipartiteGraph n,
        let res := alg.eval G
        IsMatching G res.1 ∧ IsVertexCover G res.2 ∧
          res.2.size ≤ ((n + k - 1) / k + 1) * res.1.card ∧
          maxMatchingSize G ≤ ((n + k - 1) / k + 1) * res.1.card := by
  set B : ℕ := (n + k - 1) / k
  have hB1 : 1 ≤ B := by
    have : k ≤ n + k - 1 := by omega
    exact Nat.div_pos this hk
  have hBq : B ≤ q := by
    have hlt : n + k - 1 < k * (q + 1) := by
      have : n + k - 1 < k * q + k := by omega
      linarith
    have hdiv : (n + k - 1) / k < q + 1 := Nat.div_lt_of_lt_mul hlt
    dsimp only [B]
    omega
  let batch : ℕ → List (Fin n) := fun r ↦
    (List.finRange n).filter fun u ↦ u.val / B = r
  have hblen : ∀ r, (batch r).length ≤ B := by
    intro r
    have hnd : (batch r).Nodup := (List.nodup_finRange n).filter _
    have hinj : Set.InjOn (fun u : Fin n ↦ u.val % B) ((batch r).toFinset : Set (Fin n)) := by
      intro u₁ hu₁ u₂ hu₂ heq
      simp only [Finset.mem_coe, List.mem_toFinset, batch, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq] at hu₁ hu₂
      dsimp only at heq
      have h1 := Nat.div_add_mod u₁.val B
      have h2 := Nat.div_add_mod u₂.val B
      rw [heq, hu₁, ← hu₂] at h1
      exact Fin.ext (by linarith)
    have hmaps : Set.MapsTo (fun u : Fin n ↦ u.val % B) ((batch r).toFinset : Set (Fin n))
        (Finset.range B : Set ℕ) := by
      intro u _
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hB1))
    calc
      (batch r).length = (batch r).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (Finset.range B).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = B := Finset.card_range B
  have hblen_q : ∀ r, (batch r).length ≤ q := fun r ↦ (hblen r).trans hBq
  have hinv : ∀ (G : BipartiteGraph n) (rem r : ℕ)
      (M : Finset (Fin n × Fin n)) (R : Finset (Fin n)) (P : Finset (Fin n)),
      IsMatching G M →
      R = M.image Prod.snd →
      (∀ e ∈ M, e.1.val / B < r) →
      P.card ≤ B * M.card →
      (∀ u v, u.val / B < r → G (u, v) = true → u ∈ P ∨ v ∈ R) →
      let res := (onePassRun batch hblen_q rem r (M, R, P)).eval G
      IsMatching G res.1 ∧
        res.2.1 = res.1.image Prod.snd ∧
        res.2.2.card ≤ B * res.1.card ∧
        (∀ u v, u.val / B < r + rem → G (u, v) = true → u ∈ res.2.2 ∨ v ∈ res.2.1) := by
    intro G rem
    induction rem with
    | zero =>
      intro r M R P hM hR _ hP hcov
      simp only [onePassRun, DetDemandAlg.eval_done]
      exact ⟨hM, hR, hP, by simpa using hcov⟩
    | succ rem ih =>
      intro r M R P hM hR hLprev hP hcov
      simp only [onePassRun, DetDemandAlg.eval_step]
      set Br := batch r
      set queries : List (DemandQuery n) :=
        Br.map fun u ↦ ⟨u, permWithPrefix (Finset.univ \ R)⟩
      set items : List (Fin n × Option (Fin n)) :=
        (List.finRange Br.length).map fun i ↦
          (Br[i], dem G (queries[i.1]'(by simp [queries])))
      have hitems_fst : items.map Prod.fst = Br := by
        simp only [items, List.map_map]
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
        simp
      have hitems_nd : (items.map Prod.fst).Nodup := by
        rw [hitems_fst]
        exact (List.nodup_finRange n).filter _
      have hitems_disj : ∀ p ∈ items, ∀ e ∈ M, e.1 ≠ p.1 := by
        intro p hp e he heq
        have hpB : p.1 ∈ Br := hitems_fst ▸ List.mem_map.mpr ⟨p, hp, rfl⟩
        simp only [Br, batch, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hpB
        have := hLprev e he
        rw [heq, hpB] at this
        omega
      have hitems_valid : ∀ p ∈ items, ∀ v, p.2 = some v → G (p.1, v) = true := by
        intro p hp v hv
        simp only [items, List.mem_map, List.mem_finRange, true_and] at hp
        rcases hp with ⟨i, rfl⟩
        simp only [queries, List.getElem_map] at hv
        exact (dem_eq_some_iff.mp hv).1
      obtain ⟨hM', hMsub, hR', hNew, hProdTrue, hProdFalse⟩ :=
        onePassGreedy_spec G items M R false hM hR hitems_disj hitems_nd hitems_valid
      set res := onePassGreedy items (M, R, false)
      set P' := if res.2.2 then P ∪ Br.toFinset else P
      have hLprev' : ∀ e ∈ res.1, e.1.val / B < r + 1 := by
        intro e he
        by_cases he0 : e ∈ M
        · have := hLprev e he0; omega
        · have hmem := hNew e (Finset.mem_sdiff.mpr ⟨he, he0⟩)
          rw [hitems_fst] at hmem
          simp only [Br, batch, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq] at hmem
          omega
      have hP' : P'.card ≤ B * res.1.card := by
        dsimp only [P']
        split_ifs with hpr
        · have hlt : M.card < res.1.card := (hProdTrue hpr).resolve_left (by simp)
          have hBcard : Br.toFinset.card ≤ B := (List.toFinset_card_le Br).trans (hblen r)
          calc
            (P ∪ Br.toFinset).card ≤ P.card + Br.toFinset.card := Finset.card_union_le _ _
            _ ≤ B * M.card + B := add_le_add hP hBcard
            _ = B * (M.card + 1) := by ring
            _ ≤ B * res.1.card := Nat.mul_le_mul_left B hlt
        · exact hP.trans (Nat.mul_le_mul_left B (Finset.card_le_card hMsub))
      have hcov' : ∀ u v, u.val / B < r + 1 → G (u, v) = true → u ∈ P' ∨ v ∈ res.2.1 := by
        intro u v hu hGuv
        have hRsub : R ⊆ res.2.1 := by
          rw [hR, hR']
          exact Finset.image_subset_image hMsub
        by_cases hur : u.val / B < r
        · rcases hcov u v hur hGuv with huP | hvR
          · left
            dsimp only [P']
            split_ifs
            · exact Finset.mem_union_left _ huP
            · exact huP
          · exact Or.inr (hRsub hvR)
        · have heqr : u.val / B = r := by omega
          have huB : u ∈ Br := by simp [Br, batch, heqr]
          by_cases hpr : res.2.2 = true
          · left
            simp only [P', hpr, ↓reduceIte]
            exact Finset.mem_union_right _ (List.mem_toFinset.mpr huB)
          · have hprf : res.2.2 = false := Bool.eq_false_iff.mpr hpr
            right
            by_contra hvnot
            have hvnotR : v ∉ R := fun h ↦ hvnot (hRsub h)
            have hvS : v ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvnotR⟩
            obtain ⟨w, hwS, hdem⟩ :=
              (dem_permWithPrefix_mem_iff G u (Finset.univ \ R)).mpr ⟨v, hvS, hGuv⟩
            obtain ⟨i, hi⟩ := List.mem_iff_get.mp huB
            have hp_mem : (u, some w) ∈ items := by
              simp only [items, List.mem_map, List.mem_finRange, true_and]
              refine ⟨i, ?_⟩
              simp only [queries, List.getElem_map]
              have hBi : Br[i.1] = u := hi
              exact Prod.ext hBi (by simp only [hBi, hdem])
            have hwR : w ∈ R := hProdFalse hprf (u, some w) hp_mem w rfl
            exact (Finset.mem_sdiff.mp hwS).2 hwR
      have hrec := ih (r + 1) res.1 res.2.1 P' hM' hR' hLprev' hP' hcov'
      have hrr : r + 1 + rem = r + (rem + 1) := by omega
      rw [hrr] at hrec
      exact hrec
  let alg : DetDemandAlg n (Finset (Fin n × Fin n) × VertexCover (Fin n) (Fin n)) k q :=
    (onePassRun batch hblen_q k 0 (∅, ∅, ∅)).map fun st ↦ (st.1, ⟨st.2.2, st.2.1⟩)
  refine ⟨alg, fun G ↦ ?_⟩
  simp only [alg, DetDemandAlg.eval_map]
  obtain ⟨hM, hR, hP, hcov⟩ := hinv G k 0 ∅ ∅ ∅ ⟨by simp, by simp, by simp⟩
    (by simp) (by simp) (by simp) (by simp)
  set st := (onePassRun batch hblen_q k 0 (∅, ∅, ∅)).eval G
  have hC : IsVertexCover G ⟨st.2.2, st.2.1⟩ := by
    intro u v huv
    have hu_lt : u.val / B < 0 + k := by
      simp only [zero_add]
      have hBk : n ≤ B * k := by
        have := Nat.div_add_mod (n + k - 1) k
        have hmod := Nat.mod_lt (n + k - 1) hk
        have hnk : n + k - 1 + 1 = n + k := by omega
        dsimp only [B]
        nlinarith
      exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le u.isLt (by linarith))
    exact hcov u v hu_lt huv
  have hCsize : (⟨st.2.2, st.2.1⟩ : VertexCover (Fin n) (Fin n)).size ≤ (B + 1) * st.1.card := by
    unfold VertexCover.size
    have hRcard : st.2.1.card ≤ st.1.card := by
      rw [hR]
      exact Finset.card_image_le
    nlinarith
  have hmu : maxMatchingSize G ≤ (B + 1) * st.1.card := by
    rw [maxMatchingSize_eq_minVertexCoverSize]
    exact (minVertexCoverSize_le_of_isVertexCover hC).trans hCsize
  exact ⟨hM, hC, hCsize, hmu⟩

/-- **Upper-bound part of `thm:deterministic-tradeoff` & `cor:deterministic-certificates`**
(`deterministic.tex:35, 219, 615`):
For all `n ≥ 2`, `1 ≤ q ≤ n²`, `k ≥ 1` with `k q ≥ n`, there is a deterministic `k`-round
demand-query algorithm using at most `q` queries per round that returns a matching `M` and a
vertex cover `C` with
`|M| ≤ μ(G) ≤ |C| ≤ C₀ * max(1, n² D² / (k² q)) * |M|`
for an explicit absolute constant `C₀ = 16384`. -/
theorem deterministic_tradeoff_upper_with_cover {n k q : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hq1 : 1 ≤ q) (hqn2 : q ≤ n ^ 2) (hkq : n ≤ k * q) :
    ∃ alg : DetDemandAlg n (Finset (Fin n × Fin n) × VertexCover (Fin n) (Fin n)) k q,
      ∀ G : BipartiteGraph n,
        let res := alg.eval G
        IsMatching G res.1 ∧ IsVertexCover G res.2 ∧
          res.1.card ≤ maxMatchingSize G ∧
          maxMatchingSize G ≤ res.2.size ∧
          (res.2.size : ℝ) ≤
            16384 * max (1 : ℝ) ((n : ℝ) ^ 2 * (depthParam n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) *
              (res.1.card : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  by_cases hkn : n ≤ k
  · -- Case 1: `k ≥ n`, use `deterministic_one_pass` with `n` rounds (`B = 1`), giving factor `2`.
    obtain ⟨alg0, halg0⟩ := deterministic_one_pass (n := n) (k := n) (q := 1) hn1 hn1 (by omega)
    have hq_ge : 1 ≤ q := hq1
    let alg1 : DetDemandAlg n (Finset (Fin n × Fin n) × VertexCover (Fin n) (Fin n)) k q :=
      have hk_eq : n + (k - n) = k := by omega
      hk_eq ▸ (alg0.weakenBudget hq_ge).padRounds (k - n)
    refine ⟨alg1, fun G ↦ ?_⟩
    have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
        (a : DetDemandAlg n (Finset (Fin n × Fin n) × VertexCover (Fin n) (Fin n)) m₁ q),
        (hm ▸ a).eval G = a.eval G := by
      rintro m₁ _ rfl a; rfl
    simp only [alg1]
    rw [hcast, DetDemandAlg.eval_padRounds, DetDemandAlg.eval_weakenBudget]
    obtain ⟨hM, hC, hCsize, _⟩ := halg0 G
    have hB1 : (n + n - 1) / n = 1 := by
      have h1 : 1 * n ≤ n + n - 1 := by omega
      have h2 : n + n - 1 < 2 * n := by omega
      exact Nat.div_eq_of_lt_le h1 h2
    rw [hB1] at hCsize
    refine ⟨hM, hC, card_le_maxMatchingSize_of_isMatching hM, ?_, ?_⟩
    · rw [maxMatchingSize_eq_minVertexCoverSize]; exact minVertexCoverSize_le_of_isVertexCover hC
    have h1le : (1 : ℝ) ≤ max 1 ((n : ℝ) ^ 2 * (depthParam n : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) :=
      le_max_left _ _
    have hC2 : ((alg0.eval G).2.size : ℝ) ≤ 2 * ((alg0.eval G).1.card : ℝ) := by
      exact_mod_cast hCsize
    nlinarith [Nat.cast_nonneg (α := ℝ) (alg0.eval G).1.card]
  · -- Case 2: `k < n`. Feasibility `n ≤ k * q` implies `q ≥ 2`.
    push Not at hkn
    have hq2 : 2 ≤ q := by nlinarith
    set D := depthParam n
    have hD1 : 1 ≤ D := depthParam_pos n
    by_cases hlarge : 64 * D ≤ k ∧ 64 * D * n ≤ k * q
    · -- Subcase 2a: `k ≥ 64 D max(1, n / q)`, apply `deterministic_groups`.
      set frac : ℝ := 128 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)
      set g : ℕ := max 1 ⌈frac⌉₊
      have hg1 : 1 ≤ g := le_max_left _ _
      have hfrac_le_n : frac ≤ (n : ℝ) / 32 := by
        have hkn_r : (64 * (D : ℝ)) ≤ (k : ℝ) := by exact_mod_cast hlarge.1
        have hden : (0 : ℝ) < (k : ℝ) ^ 2 * q := by positivity
        rw [div_le_iff₀ hden]
        have h1 : (64 * (D : ℝ)) * (64 * (D : ℝ) * (n : ℝ)) ≤ (k : ℝ) * ((k : ℝ) * q) :=
          mul_le_mul hkn_r (by exact_mod_cast hlarge.2) (by positivity) (by positivity)
        nlinarith
      have hfrac_le_q : frac ≤ (q : ℝ) / 32 := by
        have hden : (0 : ℝ) < (k : ℝ) ^ 2 * q := by positivity
        rw [div_le_iff₀ hden]
        have h2 : (64 * (D : ℝ) * (n : ℝ)) ^ 2 ≤ ((k : ℝ) * q) ^ 2 := by
          have hle : 64 * (D : ℝ) * (n : ℝ) ≤ (k : ℝ) * (q : ℝ) := by exact_mod_cast hlarge.2
          have hnn : (0 : ℝ) ≤ 64 * (D : ℝ) * (n : ℝ) := by positivity
          nlinarith
        nlinarith
      have hgn : g ≤ n := by
        apply max_le hn1
        refine Nat.ceil_le.mpr ?_
        have : (n : ℝ) / 32 ≤ (n : ℝ) := by linarith
        exact hfrac_le_n.trans this
      have hgq : 2 * g ≤ q := by
        have hceil : ⌈frac⌉₊ ≤ q / 2 := by
          refine Nat.ceil_le.mpr ?_
          have hqdiv : (q : ℝ) / 32 ≤ ((q / 2 : ℕ) : ℝ) := by
            have : q ≤ 32 * (q / 2) := by omega
            have h' : (q : ℝ) ≤ 32 * ((q / 2 : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          exact hfrac_le_q.trans hqdiv
        have hgle : g ≤ q / 2 := max_le (by omega) hceil
        omega
      obtain ⟨kg, algG, hkg_bound, halgG⟩ := deterministic_groups hg1 hgn hgq
      have hkg_le_k : kg ≤ k := by
        have hfrac_le_g : frac ≤ (g : ℝ) := by
          have h1 : frac ≤ (⌈frac⌉₊ : ℝ) := Nat.le_ceil frac
          have h2 : (⌈frac⌉₊ : ℝ) ≤ (g : ℝ) := by exact_mod_cast le_max_right 1 ⌈frac⌉₊
          exact h1.trans h2
        have hgq_lb : 128 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 / (k : ℝ) ^ 2 ≤ (g : ℝ) * q := by
          have hqpos : (0 : ℝ) < q := by positivity
          have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
          have hmul := mul_le_mul_of_nonneg_right hfrac_le_g hqpos.le
          have heq : frac * q = 128 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
            unfold frac; field_simp
          linarith
        have hsqrt_lb : 8 * Real.sqrt 2 * (n : ℝ) * D / k ≤ Real.sqrt ((g : ℝ) * q) := by
          refine Real.le_sqrt_of_sq_le ?_
          have hsq : (8 * Real.sqrt 2 * (n : ℝ) * D / k) ^ 2 =
              128 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
            have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            field_simp
            nlinarith [h2]
          rw [hsq]
          exact hgq_lb
        have hterm1 : (D : ℝ) * (2 * Real.sqrt 2 * (n : ℝ) / Real.sqrt (g * q : ℝ)) ≤
            (k : ℝ) / 4 := by
          have hpos_lhs : 0 < 8 * Real.sqrt 2 * (n : ℝ) * D / k := by positivity
          have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2 * n)
            hpos_lhs hsqrt_lb
          have hsimp : (D : ℝ) * (2 * Real.sqrt 2 * (n : ℝ) /
              (8 * Real.sqrt 2 * (n : ℝ) * D / k)) = (k : ℝ) / 4 := by
            have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
            have hn0 : (n : ℝ) ≠ 0 := by positivity
            have hD0 : (D : ℝ) ≠ 0 := by positivity
            have hk0 : (k : ℝ) ≠ 0 := by positivity
            field_simp
            ring
          calc
            (D : ℝ) * (2 * Real.sqrt 2 * (n : ℝ) / Real.sqrt (g * q : ℝ))
                ≤ (D : ℝ) * (2 * Real.sqrt 2 * (n : ℝ) /
                    (8 * Real.sqrt 2 * (n : ℝ) * D / k)) :=
                  mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg D)
            _ = (k : ℝ) / 4 := hsimp
        have h2D : 2 * (D : ℝ) ≤ (k : ℝ) / 2 := by
          have : (64 * D : ℝ) ≤ k := by exact_mod_cast hlarge.1
          linarith
        have hkg_real : (kg : ℝ) ≤ (k : ℝ) := by
          calc
            (kg : ℝ) ≤ (D : ℝ) * (2 * Real.sqrt 2 * (n : ℝ) / Real.sqrt (g * q : ℝ) + 2) :=
              hkg_bound
            _ = (D : ℝ) * (2 * Real.sqrt 2 * (n : ℝ) / Real.sqrt (g * q : ℝ)) + 2 * D := by ring
            _ ≤ (k : ℝ) / 4 + (k : ℝ) / 2 := add_le_add hterm1 h2D
            _ ≤ k := by linarith
        exact_mod_cast hkg_real
      have h2g_bound : (2 * g : ℝ) ≤
          16384 * max (1 : ℝ) ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) := by
        set M := max (1 : ℝ) ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q))
        have h1M : 1 ≤ M := le_max_left _ _
        have hfracM : frac ≤ 128 * M := by
          have hle : (n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q) ≤ M := le_max_right _ _
          have : frac = 128 * ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) := by
            unfold frac; ring
          linarith
        have hg_le : (g : ℝ) ≤ 129 * M := by
          by_cases h1 : ⌈frac⌉₊ ≤ 1
          · have hg_eq : g = 1 := max_eq_left h1
            rw [hg_eq]; norm_num; linarith
          · push Not at h1
            have hg_eq : g = ⌈frac⌉₊ := max_eq_right h1.le
            rw [hg_eq]
            have hceil_lt : (⌈frac⌉₊ : ℝ) < frac + 1 :=
              Nat.ceil_lt_add_one (by unfold frac; positivity)
            linarith
        linarith
      let algD : DetDemandAlg n (Finset (Fin n × Fin n) × VertexCover (Fin n) (Fin n)) k q :=
        have hk_eq : kg + (k - kg) = k := by omega
        hk_eq ▸ (algG.toDemandAlg).padRounds (k - kg)
      refine ⟨algD, fun G ↦ ?_⟩
      have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
          (a : DetDemandAlg n (Finset (Fin n × Fin n) × VertexCover (Fin n) (Fin n)) m₁ q),
          (hm ▸ a).eval G = a.eval G := by
        rintro m₁ _ rfl a; rfl
      simp only [algD]
      rw [hcast, DetDemandAlg.eval_padRounds, DetDemandORAlg.eval_toDemandAlg]
      obtain ⟨hM, hC, hCsize, _, _⟩ := halgG G
      refine ⟨hM, hC, card_le_maxMatchingSize_of_isMatching hM, ?_, ?_⟩
      · rw [maxMatchingSize_eq_minVertexCoverSize]; exact minVertexCoverSize_le_of_isVertexCover hC
      calc
        ((algG.eval G).2.size : ℝ) ≤ (2 * g : ℝ) * ((algG.eval G).1.card : ℝ) := by
          exact_mod_cast hCsize
        _ ≤ 16384 * max 1 ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) *
            ((algG.eval G).1.card : ℝ) :=
          mul_le_mul_of_nonneg_right h2g_bound (Nat.cast_nonneg _)
    · -- Subcase 2b: `k < 64 D` or `k q < 64 D n`.
      by_cases hqn : n ≤ q
      · -- `q ≥ n` implies `k < 64 D`; apply `deterministic_blocks`.
        have hklt : k < 64 * D := by
          by_contra hge
          push Not at hge
          exact hlarge ⟨hge, (Nat.mul_le_mul_right n hge).trans (Nat.mul_le_mul_left k hqn)⟩
        obtain ⟨algB, halgB⟩ := deterministic_blocks hn1 hqn hqn2
        let algD : DetDemandAlg n (Finset (Fin n × Fin n) × VertexCover (Fin n) (Fin n)) k q :=
          have hk_eq : 1 + (k - 1) = k := by omega
          hk_eq ▸ algB.padRounds (k - 1)
        refine ⟨algD, fun G ↦ ?_⟩
        have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
            (a : DetDemandAlg n (Finset (Fin n × Fin n) × VertexCover (Fin n) (Fin n)) m₁ q),
            (hm ▸ a).eval G = a.eval G := by
          rintro m₁ _ rfl a; rfl
        simp only [algD]
        rw [hcast, DetDemandAlg.eval_padRounds]
        obtain ⟨hM, hC, hCsize, _⟩ := halgB G
        refine ⟨hM, hC, card_le_maxMatchingSize_of_isMatching hM, ?_, ?_⟩
        · rw [maxMatchingSize_eq_minVertexCoverSize]
          exact minVertexCoverSize_le_of_isVertexCover hC
        have hfac : 4 * (n : ℝ) ^ 2 / q ≤
            16384 * max (1 : ℝ) ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) := by
          have hk_real : (k : ℝ) ≤ 64 * D := by exact_mod_cast hklt.le
          have h1 : 4 * (n : ℝ) ^ 2 / q ≤
              16384 * ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) := by
            have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
            have hqpos : (0 : ℝ) < q := by positivity
            rw [div_le_iff₀ hqpos]
            have hmul : 16384 * ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) * q =
                16384 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
              field_simp
            rw [hmul, le_div_iff₀ hkpos]
            have hk2 : (k : ℝ) ^ 2 ≤ (64 * (D : ℝ)) ^ 2 := by nlinarith
            nlinarith [sq_nonneg (n : ℝ)]
          have h2 := le_max_right (1 : ℝ) ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q))
          linarith
        exact hCsize.trans (mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _))
      · -- `q < n` implies `k q < 64 D n`; apply `deterministic_one_pass`.
        push Not at hqn
        have hkqlt : k * q < 64 * D * n := by
          by_contra hge
          push Not at hge
          have hkge : 64 * D ≤ k := by nlinarith
          exact hlarge ⟨hkge, hge⟩
        obtain ⟨algP, halgP⟩ := deterministic_one_pass hn1 hk hkq
        refine ⟨algP, fun G ↦ ?_⟩
        obtain ⟨hM, hC, hCsize, _⟩ := halgP G
        refine ⟨hM, hC, card_le_maxMatchingSize_of_isMatching hM, ?_, ?_⟩
        · rw [maxMatchingSize_eq_minVertexCoverSize]
          exact minVertexCoverSize_le_of_isVertexCover hC
        have hB_le : (((n + k - 1) / k + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) / k := by
          have h1 : (n + k - 1) / k ≤ n / k + 1 := by
            have hlt : n + k - 1 < k * (n / k + 2) := by
              have hdiv := Nat.div_add_mod n k
              have hmod := Nat.mod_lt n hk
              have hsub : n + k - 1 < n + k := by omega
              linarith
            have hdiv_lt : (n + k - 1) / k < n / k + 2 := Nat.div_lt_of_lt_mul hlt
            omega
          have h2 : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k := by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < k)]
            exact_mod_cast Nat.div_mul_le_self n k
          have h3 : (1 : ℝ) ≤ (n : ℝ) / k := by
            rw [one_le_div (by positivity : (0 : ℝ) < k)]
            exact_mod_cast hkn.le
          have hcast1 : (((n + k - 1) / k + 1 : ℕ) : ℝ) ≤ ((n / k : ℕ) : ℝ) + 2 := by
            have hnat : (n + k - 1) / k + 1 ≤ n / k + 2 := by omega
            calc
              (((n + k - 1) / k + 1 : ℕ) : ℝ) ≤ ((n / k + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
              _ = ((n / k : ℕ) : ℝ) + 2 := by push_cast; rfl
          have h3n : 3 * (n : ℝ) / k = (n : ℝ) / k + 2 * ((n : ℝ) / k) := by ring
          linarith
        have hfac : 3 * (n : ℝ) / k ≤
            16384 * max (1 : ℝ) ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) := by
          have hkq_r : (k : ℝ) * q ≤ 64 * D * n := by exact_mod_cast hkqlt.le
          have hD_ge : (1 : ℝ) ≤ D := by exact_mod_cast hD1
          have h1 : 3 * (n : ℝ) / k ≤
              16384 * ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) := by
            have hkpos : (0 : ℝ) < k := by positivity
            have hden : (0 : ℝ) < (k : ℝ) ^ 2 * q := by positivity
            rw [div_le_iff₀ hkpos]
            have hsimp : 16384 * ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) * k =
                16384 * (n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) * q) := by
              field_simp
            rw [hsimp, le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) * q)]
            have hD2 : (D : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
            nlinarith
          have h2 := le_max_right (1 : ℝ) ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q))
          linarith
        calc
          ((algP.eval G).2.size : ℝ) ≤
              (((n + k - 1) / k + 1 : ℕ) : ℝ) * ((algP.eval G).1.card : ℝ) := by
            exact_mod_cast hCsize
          _ ≤ (3 * (n : ℝ) / k) * ((algP.eval G).1.card : ℝ) :=
            mul_le_mul_of_nonneg_right hB_le (Nat.cast_nonneg _)
          _ ≤ 16384 * max 1 ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 / ((k : ℝ) ^ 2 * q)) *
              ((algP.eval G).1.card : ℝ) :=
            mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg _)

/-- **Proposition `prop:deterministic-or-vertex-cover`** (`deterministic.tex:764`):
For every `n ≤ q ≤ n²` (with `n ≥ 1`), there is a deterministic one-round Demand-OR algorithm
using at most `q` queries that outputs a vertex cover `C` of size at most
`4 (n² / q) τ(G)`. -/
theorem deterministic_or_vertex_cover_one_round {n q : ℕ} (hn : 1 ≤ n) (hnq : n ≤ q)
    (hqn2 : q ≤ n ^ 2) :
    ∃ alg : DetDemandORAlg n (VertexCover (Fin n) (Fin n)) 1 q,
      ∀ G : BipartiteGraph n,
        let C := alg.eval G
        IsVertexCover G C ∧
          (C.size : ℝ) ≤ 4 * (n : ℝ) ^ 2 / q * (minVertexCoverSize G : ℝ) := by
  classical
  have hq1 : 1 ≤ q := hn.trans hnq
  set t : ℕ := q / n
  have ht1 : 1 ≤ t := Nat.div_pos hnq hn
  have htn : t ≤ n := by
    have : t * n ≤ n * n := (Nat.div_mul_le_self q n).trans (by simpa [sq] using hqn2)
    exact Nat.le_of_mul_le_mul_right this hn
  have hnt_le : n * t ≤ q := by rw [mul_comm]; exact Nat.div_mul_le_self q n
  let blk : Fin t → Finset (Fin n) := fun j ↦
    Finset.univ.filter fun v : Fin n ↦ v.val % t = j.val
  set B : ℕ := (n - 1) / t + 1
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
  let queries : List (DemandORQuery n) := pairsList.map fun p ↦ ⟨p.1, blk p.2⟩
  have hqlen : queries.length ≤ q := by rw [List.length_map, hpairs_len]; exact hnt_le
  let alg : DetDemandORAlg n (VertexCover (Fin n) (Fin n)) 1 q :=
    .step queries hqlen fun ans ↦
      let H : Fin n × Fin t → Bool := fun p ↦
        ans ⟨p.1.1 * t + p.2.1, by
          rw [List.length_map, hpairs_len]
          have : p.1.1 * t + p.2.1 < (p.1.1 + 1) * t := by nlinarith [p.2.isLt]
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right t p.1.isLt)⟩
      let hex := exists_maxMatching_eq_minVertexCover H
      let CH := hex.choose_spec.choose
      .done ⟨CH.left, CH.right.biUnion blk⟩
  refine ⟨alg, fun G ↦ ?_⟩
  simp only [alg, DetDemandORAlg.eval_step, DetDemandORAlg.eval_done]
  have hpairs_get : ∀ (u : Fin n) (j : Fin t),
      pairsList[u.1 * t + j.1]'(by
        rw [hpairs_len]
        have : u.1 * t + j.1 < (u.1 + 1) * t := by nlinarith [j.isLt]
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right t u.isLt)) = (u, j) := by
    intro u j
    have h1 := flatMap_finRange_getElem n t Prod.mk u.1 u.isLt j.1 j.isLt
    have hmap2 : pairsList.map (fun p ↦ (p.1.1, p.2.1)) =
        (List.finRange n).flatMap fun x ↦ (List.finRange t).map fun y ↦ (x.1, y.1) := by
      simp only [pairsList, List.map_flatMap, List.map_map]; rfl
    have hgetm : (pairsList.map (fun p ↦ (p.1.1, p.2.1)))[u.1 * t + j.1]'(by
        rw [List.length_map, hpairs_len]
        have : u.1 * t + j.1 < (u.1 + 1) * t := by nlinarith [j.isLt]
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right t u.isLt)) = (u.1, j.1) := by
      simpa [hmap2] using h1
    rw [List.getElem_map] at hgetm
    exact Prod.ext (Fin.ext (Prod.mk.inj hgetm).1) (Fin.ext (Prod.mk.inj hgetm).2)
  set H : Fin n × Fin t → Bool := fun p ↦
    demOR G (queries[p.1.1 * t + p.2.1]'(by
      rw [List.length_map, hpairs_len]
      have : p.1.1 * t + p.2.1 < (p.1.1 + 1) * t := by nlinarith [p.2.isLt]
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right t p.1.isLt)))
  have hH_iff : ∀ u j, H (u, j) = true ↔ ∃ v ∈ blk j, G (u, v) = true := by
    intro u j
    simp only [H, queries, List.getElem_map, hpairs_get, demOR_eq_true_iff]
  set hex := exists_maxMatching_eq_minVertexCover H
  set J := hex.choose
  set CH := hex.choose_spec.choose
  have hJ : IsMaxMatching H J := hex.choose_spec.choose_spec.1
  have hCH : IsMinVertexCover H CH := hex.choose_spec.choose_spec.2.1
  have hJeqCH : J.card = CH.size := hex.choose_spec.choose_spec.2.2
  set C : VertexCover (Fin n) (Fin n) := ⟨CH.left, CH.right.biUnion blk⟩
  have hC : IsVertexCover G C := by
    intro u v huv
    let j : Fin t := ⟨v.val % t, Nat.mod_lt v.val ht1⟩
    have hvblk : v ∈ blk j := by simp [blk, j]
    rcases hCH.1 u j ((hH_iff u j).mpr ⟨v, hvblk, huv⟩) with huL | hjR
    · exact Or.inl huL
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨j, hjR, hvblk⟩)
  -- Realize `J` as a matching of `G` of the same cardinality, so `CH.size = J.card ≤ μ(G) = τ(G)`.
  have hJ_le_mu : J.card ≤ maxMatchingSize G := by
    have hex_wit : ∀ p : Fin n × Fin t, p ∈ J → ∃ v ∈ blk p.2, G (p.1, v) = true :=
      fun p hp ↦ (hH_iff p.1 p.2).mp (hJ.1.1 p hp)
    let liftEdge : Fin n × Fin t → Fin n × Fin n := fun p ↦
      if h : p ∈ J then (p.1, (hex_wit p h).choose) else (p.1, ⟨0, hn⟩)
    let M : Finset (Fin n × Fin n) := J.image liftEdge
    have hM_card : M.card = J.card := by
      refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
      simp only [Finset.mem_coe] at hp₁ hp₂
      simp only [liftEdge, hp₁, hp₂, ↓reduceDIte, Prod.mk.injEq] at heq
      rcases heq with ⟨hu, hv⟩
      have hv₁ := (hex_wit p₁ hp₁).choose_spec.1
      have hv₂ := (hex_wit p₂ hp₂).choose_spec.1
      rw [hv] at hv₁
      simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      exact Prod.ext hu (Fin.ext (hv₁.symm.trans hv₂))
    have hM : IsMatching G M := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
        simp only [liftEdge, hp, ↓reduceDIte]
        exact (hex_wit p hp).choose_spec.2
      · intro u v₁ v₂ h₁ h₂
        rcases Finset.mem_image.mp h₁ with ⟨p₁, hp₁, he₁⟩
        rcases Finset.mem_image.mp h₂ with ⟨p₂, hp₂, he₂⟩
        simp only [liftEdge, hp₁, hp₂, ↓reduceDIte, Prod.mk.injEq] at he₁ he₂
        have hp_eq : p₁ = p₂ := Prod.ext (he₁.1.trans he₂.1.symm)
          (hJ.1.2.1 u p₁.2 p₂.2 (by rwa [← he₁.1]) (by rwa [← he₂.1]))
        subst hp_eq
        exact he₁.2.symm.trans he₂.2
      · intro u₁ u₂ v h₁ h₂
        rcases Finset.mem_image.mp h₁ with ⟨p₁, hp₁, he₁⟩
        rcases Finset.mem_image.mp h₂ with ⟨p₂, hp₂, he₂⟩
        simp only [liftEdge, hp₁, hp₂, ↓reduceDIte, Prod.mk.injEq] at he₁ he₂
        have hv₁ := (hex_wit p₁ hp₁).choose_spec.1
        have hv₂ := (hex_wit p₂ hp₂).choose_spec.1
        rw [he₁.2] at hv₁; rw [he₂.2] at hv₂
        simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        have hj : p₁.2 = p₂.2 := Fin.ext (hv₁.symm.trans hv₂)
        have hu := hJ.1.2.2 p₁.1 p₂.1 p₁.2 hp₁ (by rwa [hj])
        exact he₁.1.symm.trans (hu.trans he₂.1)
    rw [← hM_card]
    exact card_le_maxMatchingSize_of_isMatching hM
  have hC_le : C.size ≤ B * minVertexCoverSize G := by
    rw [← maxMatchingSize_eq_minVertexCoverSize]
    have hC_CH : C.size ≤ B * CH.size := by
      unfold VertexCover.size
      have hR : (CH.right.biUnion blk).card ≤ B * CH.right.card := by
        calc
          (CH.right.biUnion blk).card ≤ ∑ j ∈ CH.right, (blk j).card := Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ CH.right, B := Finset.sum_le_sum fun j _ ↦ hblk_card j
          _ = B * CH.right.card := by simp [mul_comm]
      have hL : CH.left.card ≤ B * CH.left.card := Nat.le_mul_of_pos_left _ hB1
      linarith
    exact hC_CH.trans (Nat.mul_le_mul_left B (hJeqCH ▸ hJ_le_mu))
  refine ⟨hC, ?_⟩
  calc
    (C.size : ℝ) ≤ (B : ℝ) * (minVertexCoverSize G : ℝ) := by exact_mod_cast hC_le
    _ ≤ (4 * (n : ℝ) ^ 2 / q) * (minVertexCoverSize G : ℝ) :=
      mul_le_mul_of_nonneg_right hB_bound (Nat.cast_nonneg _)

end Fallbacks

end Papers.arxiv_2610_18777
