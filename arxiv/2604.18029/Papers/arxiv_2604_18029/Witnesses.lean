module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Sadhukhan, Adri Bhattacharya,
   Anisur Rahaman Molla, "Toward Optimality: A Tighter Analysis of Message Complexity for Leader
   Election in Diameter-Two Networks", arXiv:2604.18029, https://arxiv.org/abs/2604.18029.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18029.MessageComplexity
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Diameter-Two Witnesses and Intermediate-Step Counterexample

This module provides unconditional non-degenerate intended-domain witnesses for every main theorem
in `Papers.arxiv_2604_18029`, together with a concrete counterexample on `K₅ - e` to the
intermediate proof inequality `∑_{i=2}^k i n_i ≤ n log₂ n` written at `main.tex:657` (documented
in `Papers/arxiv_2604_18029/README.md` under `## Formalization Notes`).

## Main definitions

* `Papers.arxiv_2604_18029.starGraph`: the star graph `K_{1, n - 1}` on `Fin n` (diameter `2`
  for every `n ≥ 3`).
* `Papers.arxiv_2604_18029.kFiveMinusEdge`: the diameter-two graph `K₅ - e` on `Fin 5`.

## Main results

* `Papers.arxiv_2604_18029.starGraph_diam_eq_two`: `(starGraph n).diam = 2` for every `n ≥ 3`.
* `Papers.arxiv_2604_18029.nonvacuity_diam_two_arbitrary_size`: joint non-vacuity of the main
  theorem hypotheses at every network size `n ≥ 3`, including `n = 2 ^ 38`.
* `Papers.arxiv_2604_18029.nonvacuity_main_theorem_85`: direct instantiation of `main_theorem_85`
  on the concrete diameter-two network `starGraph (2 ^ 38)`.
* `Papers.arxiv_2604_18029.kFiveMinusEdge_diam_eq_two`,
  `Papers.arxiv_2604_18029.kFiveMinusEdge_algorithm_execution`: concrete execution of Algorithm 1
  on `K₅ - e` solving leader election in `2` rounds with `16` messages.
* `Papers.arxiv_2604_18029.kFiveMinusEdge_intermediate_bound_counterexample`: concrete
  counterexample showing `5 log₂ 5 < 13 = ∑_{i=2}^k i n_i` on the diameter-two graph `K₅ - e`.
-/

public section

namespace Papers.arxiv_2604_18029

open SimpleGraph Finset

/-! ### Star Graph Family `K_{1, n - 1}` (Arbitrary Size `n ≥ 3`) -/

/-- The star graph `K_{1, n - 1}` on `Fin n` centered at vertex `0`. -/
@[expose] def starGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)
  symm := ⟨fun _ _ h =>
    h.elim (fun ⟨hu, hv⟩ => Or.inr ⟨hu, hv⟩) (fun ⟨hv, hu⟩ => Or.inl ⟨hv, hu⟩)⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

instance instDecidableRelStarGraph (n : ℕ) : DecidableRel (starGraph n).Adj :=
  fun u v => inferInstanceAs (Decidable ((u.val = 0 ∧ v.val ≠ 0) ∨ (v.val = 0 ∧ u.val ≠ 0)))

/-- Every star graph `K_{1, n - 1}` on `n ≥ 3` vertices has diameter `2`. -/
theorem starGraph_diam_eq_two {n : ℕ} (hn : 3 ≤ n) : (starGraph n).diam = 2 := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  have hadj_center : ∀ u : Fin n, u.val ≠ 0 → (starGraph n).Adj v0 u := fun u hu =>
    Or.inl ⟨rfl, hu⟩
  have hedist_le_two : ∀ u v : Fin n, (starGraph n).edist u v ≤ 2 := by
    intro u v
    by_cases huv : u = v
    · subst huv
      simp
    · by_cases hu0 : u.val = 0
      · have hv0 : v.val ≠ 0 := fun hv => huv (Fin.ext (hu0.trans hv.symm))
        have hadj : (starGraph n).Adj u v := Or.inl ⟨hu0, hv0⟩
        have h1 : (starGraph n).edist u v = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
        rw [h1]
        decide
      · by_cases hv0 : v.val = 0
        · have hadj : (starGraph n).Adj u v := Or.inr ⟨hv0, hu0⟩
          have h1 : (starGraph n).edist u v = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
          rw [h1]
          decide
        · let p : (starGraph n).Walk u v :=
            Walk.cons (hadj_center u hu0).symm (Walk.cons (hadj_center v hv0) Walk.nil)
          have hle : (starGraph n).edist u v ≤ p.length := SimpleGraph.edist_le p
          have hlen : (p.length : ENat) = 2 := by
            change ((Walk.cons (hadj_center u hu0).symm
              (Walk.cons (hadj_center v hv0) Walk.nil)).length : ENat) = 2
            simp
          exact hlen ▸ hle
  have hediam_le : (starGraph n).ediam ≤ 2 := by
    rw [SimpleGraph.ediam_def]
    exact iSup_le fun p => hedist_le_two p.1 p.2
  have hediam_ne_top : (starGraph n).ediam ≠ ⊤ := by
    intro htop
    rw [htop] at hediam_le
    exact absurd hediam_le (by decide)
  have h12_ne : v1 ≠ v2 := by
    intro h
    have hv : (1 : ℕ) = 2 := congrArg Fin.val h
    omega
  have h12_not_adj : ¬ (starGraph n).Adj v1 v2 := by
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> simp [v1, v2] at h
  have h12_ge_two : (2 : ENat) ≤ (starGraph n).edist v1 v2 := by
    have hnot0 : (starGraph n).edist v1 v2 ≠ 0 := by
      intro h0
      exact h12_ne (SimpleGraph.edist_eq_zero_iff.mp h0)
    have hnot1 : (starGraph n).edist v1 v2 ≠ 1 := by
      intro h1
      exact h12_not_adj (SimpleGraph.edist_eq_one_iff_adj.mp h1)
    have hle : (starGraph n).edist v1 v2 ≤ 2 := hedist_le_two v1 v2
    cases hval : (starGraph n).edist v1 v2 with
    | top => exact absurd (hval ▸ hle) (by decide)
    | coe k =>
      rw [hval] at hnot0 hnot1 hle
      have hk0 : k ≠ 0 := fun hk => hnot0 (congrArg Nat.cast hk)
      have hk1 : k ≠ 1 := fun hk => hnot1 (congrArg Nat.cast hk)
      have hkle : k ≤ 2 := Nat.cast_le.mp hle
      have hk2 : 2 ≤ k := by omega
      exact_mod_cast hk2
  have hediam_eq : (starGraph n).ediam = 2 :=
    le_antisymm hediam_le (h12_ge_two.trans SimpleGraph.edist_le_ediam)
  have hcast : ((starGraph n).diam : ENat) = (starGraph n).ediam :=
    SimpleGraph.natCast_diam_eq_ediam_iff.mpr hediam_ne_top
  rw [hediam_eq] at hcast
  exact Nat.cast_injective hcast

/-- Unconditional joint non-vacuity witness at every network size `n ≥ 3`: there exists a concrete
diameter-two graph on `Fin n` with injective node identifiers (`Fin.val`). -/
theorem nonvacuity_diam_two_arbitrary_size {n : ℕ} (hn : 3 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (id : Fin n → ℕ),
      G.diam = 2 ∧ Function.Injective id ∧ Fintype.card (Fin n) = n :=
  ⟨starGraph n, instDecidableRelStarGraph n, Fin.val, starGraph_diam_eq_two hn, Fin.val_injective,
    Fintype.card_fin n⟩

/-- Concrete non-vacuity instantiation of `main_theorem_85` at `n = 2 ^ 38` on the diameter-two
network `starGraph (2 ^ 38)` with node identifiers `Fin.val`. -/
theorem nonvacuity_main_theorem_85 :
    1 - 1 / ((2 ^ 38 : ℕ) : ℝ) ≤
      ((candidatePMF (starGraph (2 ^ 38))).toOuterMeasure
        {cand |
          SolvesLeaderElectionIn
              ((leaderElectionProtocol (Fin (2 ^ 38))).statusAt (starGraph (2 ^ 38))
                (fun v => (v.val, cand v))) 2 ∧
            ((leaderElectionProtocol (Fin (2 ^ 38))).totalMessagesUpTo (starGraph (2 ^ 38))
                (fun v => (v.val, cand v)) 2 : ℝ) ≤
              85 * ((2 ^ 38 : ℕ) : ℝ) * Real.logb 2 ((2 ^ 38 : ℕ) : ℝ)}).toReal := by
  have hcard : Fintype.card (Fin (2 ^ 38)) = 2 ^ 38 := Fintype.card_fin (2 ^ 38)
  have h := main_theorem_85 (starGraph (2 ^ 38)) Fin.val
    (starGraph_diam_eq_two (by norm_num)) (by omega) Fin.val_injective
  simpa only [hcard] using h

/-! ### Concrete Non-Star Graph `K₅ - e` and Intermediate-Step Counterexample (`main.tex:657`) -/

/-- The diameter-two graph `K₅ - e` on `Fin 5`, obtained by removing the single edge `{0, 1}` from
the complete graph `K₅`. -/
@[expose] def kFiveMinusEdge : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ¬((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0))
  symm := ⟨fun _ _ ⟨hne, hnot⟩ =>
    ⟨hne.symm, fun h =>
      hnot (h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelKFiveMinusEdge : DecidableRel kFiveMinusEdge.Adj :=
  fun u v => inferInstanceAs
    (Decidable (u ≠ v ∧ ¬((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0))))

/-- `K₅ - e` has diameter `2`. -/
theorem kFiveMinusEdge_diam_eq_two : kFiveMinusEdge.diam = 2 := by
  let v0 : Fin 5 := ⟨0, by decide⟩
  let v1 : Fin 5 := ⟨1, by decide⟩
  let v2 : Fin 5 := ⟨2, by decide⟩
  have hedist_le_two : ∀ u v : Fin 5, kFiveMinusEdge.edist u v ≤ 2 := by
    intro u v
    by_cases huv : u = v
    · subst huv
      simp
    · by_cases hadj : kFiveMinusEdge.Adj u v
      · have h1 : kFiveMinusEdge.edist u v = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
        rw [h1]
        decide
      · have hu2 : kFiveMinusEdge.Adj u v2 := by
          fin_cases u <;> fin_cases v <;> simp_all [kFiveMinusEdge, v2]
        have h2v : kFiveMinusEdge.Adj v2 v := by
          fin_cases u <;> fin_cases v <;> simp_all [kFiveMinusEdge, v2]
        let p : kFiveMinusEdge.Walk u v := Walk.cons hu2 (Walk.cons h2v Walk.nil)
        have hle : kFiveMinusEdge.edist u v ≤ p.length := SimpleGraph.edist_le p
        have hlen : (p.length : ENat) = 2 := by
          change ((Walk.cons hu2 (Walk.cons h2v Walk.nil)).length : ENat) = 2
          simp
        exact hlen ▸ hle
  have hediam_le : kFiveMinusEdge.ediam ≤ 2 := by
    rw [SimpleGraph.ediam_def]
    exact iSup_le fun p => hedist_le_two p.1 p.2
  have hediam_ne_top : kFiveMinusEdge.ediam ≠ ⊤ := by
    intro htop
    rw [htop] at hediam_le
    exact absurd hediam_le (by decide)
  have h01_ne : v0 ≠ v1 := by decide
  have h01_not_adj : ¬ kFiveMinusEdge.Adj v0 v1 := by
    rintro ⟨_, hnot⟩
    exact hnot (Or.inl ⟨rfl, rfl⟩)
  have h01_ge_two : (2 : ENat) ≤ kFiveMinusEdge.edist v0 v1 := by
    have hnot0 : kFiveMinusEdge.edist v0 v1 ≠ 0 := by
      intro h0
      exact h01_ne (SimpleGraph.edist_eq_zero_iff.mp h0)
    have hnot1 : kFiveMinusEdge.edist v0 v1 ≠ 1 := by
      intro h1
      exact h01_not_adj (SimpleGraph.edist_eq_one_iff_adj.mp h1)
    have hle : kFiveMinusEdge.edist v0 v1 ≤ 2 := hedist_le_two v0 v1
    cases hval : kFiveMinusEdge.edist v0 v1 with
    | top => exact absurd (hval ▸ hle) (by decide)
    | coe k =>
      rw [hval] at hnot0 hnot1 hle
      have hk0 : k ≠ 0 := fun hk => hnot0 (congrArg Nat.cast hk)
      have hk1 : k ≠ 1 := fun hk => hnot1 (congrArg Nat.cast hk)
      have hkle : k ≤ 2 := Nat.cast_le.mp hle
      have hk2 : 2 ≤ k := by omega
      exact_mod_cast hk2
  have hediam_eq : kFiveMinusEdge.ediam = 2 :=
    le_antisymm hediam_le (h01_ge_two.trans SimpleGraph.edist_le_ediam)
  have hcast : (kFiveMinusEdge.diam : ENat) = kFiveMinusEdge.ediam :=
    SimpleGraph.natCast_diam_eq_ediam_iff.mpr hediam_ne_top
  rw [hediam_eq] at hcast
  exact Nat.cast_injective hcast

private theorem kFiveMinusEdge_degree_eq (v : Fin 5) :
    kFiveMinusEdge.degree v = if v.val = 0 ∨ v.val = 1 then 3 else 4 := by
  rw [← kFiveMinusEdge.card_neighborFinset_eq_degree]
  fin_cases v
  · have h : kFiveMinusEdge.neighborFinset (0 : Fin 5) = {2, 3, 4} := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      fin_cases w <;> simp [kFiveMinusEdge]
    change (kFiveMinusEdge.neighborFinset (0 : Fin 5)).card = 3
    rw [h]
    decide
  · have h : kFiveMinusEdge.neighborFinset (1 : Fin 5) = {2, 3, 4} := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      fin_cases w <;> simp [kFiveMinusEdge]
    change (kFiveMinusEdge.neighborFinset (1 : Fin 5)).card = 3
    rw [h]
    decide
  · have h : kFiveMinusEdge.neighborFinset (2 : Fin 5) = {0, 1, 3, 4} := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      fin_cases w <;> simp [kFiveMinusEdge]
    change (kFiveMinusEdge.neighborFinset (2 : Fin 5)).card = 4
    rw [h]
    decide
  · have h : kFiveMinusEdge.neighborFinset (3 : Fin 5) = {0, 1, 2, 4} := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      fin_cases w <;> simp [kFiveMinusEdge]
    change (kFiveMinusEdge.neighborFinset (3 : Fin 5)).card = 4
    rw [h]
    decide
  · have h : kFiveMinusEdge.neighborFinset (4 : Fin 5) = {0, 1, 2, 3} := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      fin_cases w <;> simp [kFiveMinusEdge]
    change (kFiveMinusEdge.neighborFinset (4 : Fin 5)).card = 4
    rw [h]
    decide

/-- Concrete Algorithm 1 execution on `K₅ - e`: with candidate set `{2, 4}` and IDs `Fin.val`,
Algorithm 1 solves leader election in `2` rounds and transmits exactly `16` messages. -/
theorem kFiveMinusEdge_algorithm_execution :
    let cand : Fin 5 → Bool := fun v => decide (v.val = 2 ∨ v.val = 4)
    SolvesLeaderElectionIn
        ((leaderElectionProtocol (Fin 5)).statusAt kFiveMinusEdge (fun v => (v.val, cand v))) 2 ∧
      ((leaderElectionProtocol (Fin 5)).totalMessagesUpTo kFiveMinusEdge
          (fun v => (v.val, cand v)) 2 : ℝ) = 16 := by
  intro cand
  constructor
  · rw [leaderElectionProtocol_solves_iff kFiveMinusEdge Fin.val cand
      kFiveMinusEdge_diam_eq_two Fin.val_injective]
    exact ⟨⟨2, by decide⟩, by decide⟩
  · rw [leaderElectionProtocol_totalMessages kFiveMinusEdge Fin.val cand le_rfl,
      totalMessages_eq_sum, Fin.sum_univ_five]
    have hc0 : cand 0 = false := by decide
    have hc1 : cand 1 = false := by decide
    have hc2 : cand 2 = true := by decide
    have hc3 : cand 3 = false := by decide
    have hc4 : cand 4 = true := by decide
    have hd2 : kFiveMinusEdge.degree 2 = 4 := by simpa using kFiveMinusEdge_degree_eq 2
    have hd4 : kFiveMinusEdge.degree 4 = 4 := by simpa using kFiveMinusEdge_degree_eq 4
    rw [nodeMessages_false kFiveMinusEdge hc0, nodeMessages_false kFiveMinusEdge hc1,
      nodeMessages_true kFiveMinusEdge hc2, nodeMessages_false kFiveMinusEdge hc3,
      nodeMessages_true kFiveMinusEdge hc4, hd2, hd4]
    norm_num

/-- Counterexample to the intermediate step `∑_{i=2}^k i n_i ≤ n log₂ n` written at `main.tex:657`
(with `2^{k-1} ≤ n < 2^k` from `main.tex:487`): on the diameter-two graph `K₅ - e` (`n = 5`,
`k = 3`, degrees `3, 3, 4, 4, 4`, so `n₂ = 2`, `n₃ = 3`), the weighted sum is
`2 · 2 + 3 · 3 = 13 > 5 log₂ 5`. The slack `84 < 85` in the paper's headline bound still absorbs
the extra linear term `38 n` for `n ≥ 2 ^ 38` (see `totalMessages_tail_85`). -/
theorem kFiveMinusEdge_intermediate_bound_counterexample :
    (Fintype.card (Fin 5) : ℝ) * Real.logb 2 (Fintype.card (Fin 5) : ℝ) <
      ∑ i ∈ Finset.Icc 2 (bucketCount (Fintype.card (Fin 5))),
        (i : ℝ) * (bucketSize kFiveMinusEdge i : ℝ) := by
  have hcard : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
  have hk : bucketCount 5 = 3 := by
    obtain ⟨hlo, hhi⟩ := bucketCount_spec (by norm_num : 1 ≤ 5)
    have hnot_le2 : ¬ bucketCount 5 ≤ 2 := by
      intro hle
      have hpow : 2 ^ bucketCount 5 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hle
      omega
    have hnot_ge4 : ¬ 4 ≤ bucketCount 5 := by
      intro hge
      have hpow : 2 ^ 3 ≤ 2 ^ (bucketCount 5 - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    omega
  have hb2 : degreeBucket kFiveMinusEdge 2 = {0, 1} := by
    ext v
    rw [mem_degreeBucket_iff, kFiveMinusEdge_degree_eq v]
    fin_cases v <;> decide
  have hb3 : degreeBucket kFiveMinusEdge 3 = {2, 3, 4} := by
    ext v
    rw [mem_degreeBucket_iff, kFiveMinusEdge_degree_eq v]
    fin_cases v <;> decide
  have hsum :
      (∑ i ∈ Finset.Icc 2 (bucketCount (Fintype.card (Fin 5))),
        (i : ℝ) * (bucketSize kFiveMinusEdge i : ℝ)) = 13 := by
    rw [hcard, hk]
    have hicc : Finset.Icc 2 3 = {2, 3} := by decide
    have hn2 : bucketSize kFiveMinusEdge 2 = 2 := by
      rw [bucketSize_eq_card, hb2]
      decide
    have hn3 : bucketSize kFiveMinusEdge 3 = 3 := by
      rw [bucketSize_eq_card, hb3]
      decide
    rw [hicc, Finset.sum_pair (by decide), hn2, hn3]
    norm_num
  rw [hsum, hcard]
  have hlog : Real.logb 2 (5 : ℝ) < (13 : ℝ) / 5 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    have hpow : ((5 : ℝ) ^ (5 : ℕ)) < ((2 : ℝ) ^ ((13 : ℝ) / 5)) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((13 : ℝ) / 5)) 5,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    by_contra hnot
    push Not at hnot
    have hpow_ge : ((2 : ℝ) ^ ((13 : ℝ) / 5)) ^ (5 : ℕ) ≤ (5 : ℝ) ^ (5 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hnot 5
    linarith
  push_cast
  linarith

end Papers.arxiv_2604_18029
