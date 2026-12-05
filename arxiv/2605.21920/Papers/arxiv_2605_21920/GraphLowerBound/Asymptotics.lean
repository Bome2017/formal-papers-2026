module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyi Zhang, Yixin Cao, "Minimum Sum Set
   Cover: Structures and Algorithm", arXiv:2605.21920, https://arxiv.org/abs/2605.21920.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_21920.GraphLowerBound.DynamicProgramming

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 5): Asymptotic Bounds and Theorem 1.3

This module proves Lemmas 4.4–4.6 (`eq:msvc_cost_bound`, `eq:msvc_multiparts`, `lem:msvc-bound`)
and Theorem 1.3 (`thm:msvc`) of Zhongyi Zhang and Yixin Cao, *"Minimum Sum Set Cover: Structures
and Algorithm"* (`arXiv:2605.21920`), showing that the bipartite graphs `B_n` satisfy
`tauPlus(B_n) = Ω(τ(B_n) log τ(B_n) / log log τ(B_n))`.

## Main results

- `Papers.«arxiv-2605.21920».disjointCopies_minSumCost_bounds`
  (Lemma 4.4 / `eq:msvc_cost_bound`).
- `Papers.«arxiv-2605.21920».disjointCopies_tauPlus_step`
  (Lemma 4.5 / `eq:msvc_multiparts`).
- `Papers.«arxiv-2605.21920».BGraph_tauPlus_lower_bound` (Lemma 4.6 / `lem:msvc-bound`).
- `Papers.«arxiv-2605.21920».BGraph_tauPlus_ge_const_tau_log_div_log_log`: explicit `c = 1 / 40`
  bound on `B_n` for all `n ≥ 7`.
- `Papers.«arxiv-2605.21920».thm_msvc` (Theorem 1.3 / `thm:msvc`).
-/

public section

namespace Papers.arxiv_2605_21920

open Finset
open scoped Hypergraph

section LemmasAndTheorem13

private lemma two_mul_geomSum_le {n q : ℕ} (hn : 4 ≤ n) (hq : 1 ≤ q) :
    2 * geomSum n q ≤ 2 * n ^ q + 3 * n ^ (q - 1) := by
  have hmul := geomSum_mul_sub_one n q (by omega)
  have hpow : n ^ (q + 1) = n * n ^ q := by rw [pow_succ, mul_comm]
  have hpow2 : n ^ q = n * n ^ (q - 1) := by
    have : q = (q - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  have h1 : 2 * (n - 1) * geomSum n q < 2 * n ^ (q + 1) := by
    have hmul2 : 2 * ((n - 1) * geomSum n q + 1) = 2 * n ^ (q + 1) := congrArg (2 * ·) hmul
    have hassoc : 2 * (n - 1) * geomSum n q + 2 = 2 * n ^ (q + 1) := by linarith
    omega
  have h2 : 2 * n ^ (q + 1) ≤ (n - 1) * (2 * n ^ q + 3 * n ^ (q - 1)) := by
    rw [hpow, hpow2]
    zify [show 1 ≤ n by omega]
    have hr : (0 : ℤ) < (n : ℤ) ^ (q - 1) := by positivity
    nlinarith
  have h3 : (n - 1) * (2 * geomSum n q) < (n - 1) * (2 * n ^ q + 3 * n ^ (q - 1)) := by
    linarith
  exact le_of_lt (Nat.lt_of_mul_lt_mul_left h3)

/-- Lower bound of **Lemma 4.4 (`eq:msvc_cost_bound`)** for all `2 ≤ n`, `1 ≤ p`, `1 ≤ q`. -/
theorem disjointCopies_minSumCost_gt {n p q : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    p ^ 2 * n ^ (3 * q - 1) * (n + 2) < minSumCost (disjointCopies n p q).toHypergraph := by
  classical
  let G := disjointCopies n p q
  have hV := toHypergraph_finite_vertexSet G
  have hne := toHypergraph_hasNonemptyEdges G
  obtain ⟨σ, hσ⟩ := exists_isMinSumSetCover hV
  rw [← isMinSumSetCover_iff_eq_minSumCost.mp hσ]
  let t := p * geomSum n q
  have hord : G.toHypergraph.order = p * ((q + 4) * n ^ q) := by
    rw [toHypergraph_order, disjointCopies_card]
  have ht_le : t ≤ G.toHypergraph.order := by
    rw [hord]
    have hlt := geomSum_lt_two_mul_pow n q hn
    have h1 : geomSum n q ≤ (q + 4) * n ^ q := by nlinarith
    exact Nat.mul_le_mul_left p h1
  let s' : Fin G.toHypergraph.order → ℕ := fun i => if i.1 < t then 2 * n ^ q else 0
  have hs'_sum : ∑ i : Fin G.toHypergraph.order, s' i = G.toHypergraph.size := by
    rw [toHypergraph_size_eq, disjointCopies_edgeFinset_card]
    have h1 : ∑ i : Fin G.toHypergraph.order, s' i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin G.toHypergraph.order => i.1 < t), 2 * n ^ q := by
      rw [Finset.sum_filter]
    rw [h1, Finset.sum_const, smul_eq_mul]
    have hcard : (Finset.univ.filter (fun i : Fin G.toHypergraph.order => i.1 < t)).card = t := by
      have hbij : Finset.univ.filter (fun i : Fin G.toHypergraph.order => i.1 < t) =
          (Finset.range t).attach.image
            (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) ht_le⟩) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hi; exact ⟨i.1, hi, rfl⟩
        · rintro ⟨a, ha, hai⟩; have := congrArg Fin.val hai; dsimp at this; omega
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    rw [hcard]
    dsimp only [t]; ring
  have hge := (weighted_sum_ge_of_prefix_le_suffix_ge (effCov G.toHypergraph σ) s'
    (by rw [sum_effCov_eq_size hV hne σ, hs'_sum]) t
    (fun i hi => by
      dsimp only [s']; simp only [hi, ↓reduceIte]
      have hle := effCov_le_degree hV hne σ i
      rw [toHypergraph_degree_eq] at hle
      dsimp only [G] at hle; rw [disjointCopies_degree] at hle
      exact hle.trans (BGraph_degree_le_top n q hn _))
    (fun i hi => by
      have hnot : ¬ i.1 < t := not_lt.mpr hi
      dsimp only [s']; simp only [hnot, ↓reduceIte]
      exact Nat.zero_le _)).1
  rw [← sumCoverCost_eq_sum_effCov] at hge
  have hs'_wsum : ∑ i : Fin G.toHypergraph.order, (i.1 + 1) * s' i = t * (t + 1) * n ^ q := by
    have h1 : ∑ i : Fin G.toHypergraph.order, (i.1 + 1) * s' i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin G.toHypergraph.order => i.1 < t),
          (i.1 + 1) * (2 * n ^ q) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [s']; split_ifs <;> simp
    rw [h1, sum_fin_lt_const ht_le]
  rw [hs'_wsum] at hge
  have hge_gs := geomSum_ge_add_pow n q hq
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
  set r := n ^ q'
  have hr_pos : 1 ≤ r := Nat.one_le_pow q' n (by omega)
  have hpow1 : n ^ (q' + 1) = n * r := by rw [pow_succ, mul_comm]
  have hpow3 : n ^ (3 * (q' + 1) - 1) = n ^ 2 * r ^ 3 := by
    have hexp : 3 * (q' + 1) - 1 = 2 + 3 * q' := by omega
    rw [hexp, pow_add, pow_mul]
    ring
  have ht_ge : p * (n * r + r) ≤ t := by
    dsimp only [t]
    have h1 : n * r + r ≤ geomSum n (q' + 1) := by
      simpa [hpow1] using hge_gs
    exact Nat.mul_le_mul_left p h1
  have hstrict : p ^ 2 * (n ^ 2 * r ^ 3) * (n + 2) < t * (t + 1) * (n * r) := by
    have hsq : (p * (n * r + r)) ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left ht_ge 2
    have h1 : p ^ 2 * (n ^ 2 * r ^ 3) * (n + 2) < (p * (n * r + r)) ^ 2 * (n * r) := by
      have hexp : (p * (n * r + r)) ^ 2 * (n * r) =
          p ^ 2 * (n ^ 2 * r ^ 3) * (n + 2) + p ^ 2 * n * r ^ 3 := by ring
      have hpos : 0 < p ^ 2 * n * r ^ 3 := by positivity
      omega
    have h2 : (p * (n * r + r)) ^ 2 * (n * r) ≤ t ^ 2 * (n * r) :=
      Nat.mul_le_mul_right _ hsq
    have h3 : t ^ 2 * (n * r) ≤ t * (t + 1) * (n * r) := by
      nlinarith
    omega
  rw [hpow3]
  rw [hpow1] at hge
  exact lt_of_lt_of_le hstrict hge

/-- **Lemma 4.4 (`eq:msvc_cost_bound`, `main.tex:601-639`)**: for `n ≥ 7`, `p ≥ 1`, and `q ≥ 1`,
`p^2 n^{3 q - 1} (n + 2) < φ(G_{p, q}) < p^2 n^{3 q - 1} (n + 6)`. -/
theorem disjointCopies_minSumCost_bounds {n p q : ℕ} (hn : 7 ≤ n) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    p ^ 2 * n ^ (3 * q - 1) * (n + 2) < minSumCost (disjointCopies n p q).toHypergraph ∧
    minSumCost (disjointCopies n p q).toHypergraph < p ^ 2 * n ^ (3 * q - 1) * (n + 6) := by
  refine ⟨disjointCopies_minSumCost_gt (by omega) hp hq, ?_⟩
  induction q generalizing p with
  | zero => omega
  | succ q' ih =>
    cases q' with
    | zero =>
      have hle := (disjointCopies_succ_dp (n := n) (p := p) (q := 0) (by omega)).1 p le_rfl
      have hbase := (disjointCopies_zero_minSumCost_and_tauPlus n (p * n)).1
      rw [blockChoiceCost_eq_formula] at hle
      rw [hbase, geomSum_zero, Nat.sub_self] at hle
      simp only [zero_add, pow_one, zero_mul, add_zero, mul_one] at hle
      have hpow : 3 * 1 - 1 = 2 := rfl
      rw [hpow]
      have hcalc : p * n * (p * n + 1) * n +
          (2 * p - p) * n * (2 * p * n) + p * n * (2 * (p * n) + 1) <
          p ^ 2 * n ^ 2 * (n + 6) := by
        have h2p : 2 * p - p = p := by omega
        rw [h2p]
        have hpn1 : p * n ^ 2 ≤ p ^ 2 * n ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
        have hpn2 : p * n < p ^ 2 * n ^ 2 := by
          have hn2 : n < n ^ 2 := by nlinarith
          calc p * n < p * n ^ 2 := Nat.mul_lt_mul_of_pos_left hn2 (by omega)
            _ ≤ p ^ 2 * n ^ 2 := hpn1
        linarith
      exact lt_of_le_of_lt hle hcalc
    | succ q'' =>
      have hle := (disjointCopies_succ_dp (n := n) (p := p) (q := q'' + 1) (by omega)).1 p le_rfl
      have hih := ih (p := p * n) (by nlinarith) (Nat.succ_pos q'')
      set r := n ^ q''
      have hr : 1 ≤ r := Nat.one_le_pow q'' n (by omega)
      have hgs := two_mul_geomSum_le (n := n) (q := q'' + 1) (by omega) (Nat.succ_pos q'')
      have hpow1 : n ^ (q'' + 1) = n * r := by rw [pow_succ, mul_comm]
      have hpow2 : n ^ (q'' + 2) = n ^ 2 * r := by rw [pow_succ, hpow1]; ring
      have hpow_ih : n ^ (3 * (q'' + 1) - 1) = n ^ 2 * r ^ 3 := by
        have : 3 * (q'' + 1) - 1 = 2 + 3 * q'' := by omega
        rw [this, pow_add, pow_mul]; ring
      have hpow_cur : n ^ (3 * (q'' + 2) - 1) = n ^ 5 * r ^ 3 := by
        have : 3 * (q'' + 2) - 1 = 5 + 3 * q'' := by omega
        rw [this, pow_add, pow_mul]; ring
      rw [hpow_ih] at hih
      rw [hpow_cur]
      rw [blockChoiceCost_eq_formula] at hle
      rw [Nat.sub_self, show 2 * p - p = p by omega] at hle
      simp only [zero_mul, add_zero] at hle
      rw [hpow2] at hle
      have hgs' : 2 * geomSum n (q'' + 1) ≤ 2 * n * r + 3 * r := by
        simpa [hpow1, mul_assoc] using hgs
      have hterm2 : p * (n ^ 2 * r) * (2 * p * (n ^ 2 * r) * geomSum n (q'' + 1)) ≤
          2 * p ^ 2 * n ^ 5 * r ^ 3 + 3 * p ^ 2 * n ^ 4 * r ^ 3 := by
        calc p * (n ^ 2 * r) * (2 * p * (n ^ 2 * r) * geomSum n (q'' + 1))
            = p ^ 2 * n ^ 4 * r ^ 2 * (2 * geomSum n (q'' + 1)) := by ring
          _ ≤ p ^ 2 * n ^ 4 * r ^ 2 * (2 * n * r + 3 * r) := Nat.mul_le_mul_left _ hgs'
          _ = 2 * p ^ 2 * n ^ 5 * r ^ 3 + 3 * p ^ 2 * n ^ 4 * r ^ 3 := by ring
      have hterm1 : p * (n ^ 2 * r) * (p * (n ^ 2 * r) + 1) * (n ^ 2 * r) =
          p ^ 2 * n ^ 6 * r ^ 3 + p * n ^ 4 * r ^ 2 := by ring
      have hih_eq : (p * n) ^ 2 * (n ^ 2 * r ^ 3) * (n + 6) =
          p ^ 2 * n ^ 5 * r ^ 3 + 6 * p ^ 2 * n ^ 4 * r ^ 3 := by ring
      have hrp : p * n ^ 4 * r ^ 2 ≤ p ^ 2 * n ^ 4 * r ^ 3 := by
        have h1 : p ≤ p ^ 2 := by nlinarith
        have h2 : r ^ 2 ≤ r ^ 3 := by nlinarith
        calc p * n ^ 4 * r ^ 2 = p * r ^ 2 * n ^ 4 := by ring
          _ ≤ p ^ 2 * r ^ 3 * n ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
          _ = p ^ 2 * n ^ 4 * r ^ 3 := by ring
      have hfin : p ^ 2 * n ^ 6 * r ^ 3 + 3 * p ^ 2 * n ^ 5 * r ^ 3 +
            9 * p ^ 2 * n ^ 4 * r ^ 3 + p * n ^ 4 * r ^ 2 ≤
          p ^ 2 * n ^ 5 * r ^ 3 * (n + 6) := by
        have hgoal : p ^ 2 * n ^ 5 * r ^ 3 * (n + 6) =
            p ^ 2 * n ^ 6 * r ^ 3 + 3 * p ^ 2 * n ^ 5 * r ^ 3 + 3 * p ^ 2 * n ^ 5 * r ^ 3 := by
          ring
        have hcmp : 10 * (p ^ 2 * n ^ 4 * r ^ 3) ≤ 3 * p ^ 2 * n ^ 5 * r ^ 3 := by
          have : 3 * p ^ 2 * n ^ 5 * r ^ 3 = 3 * n * (p ^ 2 * n ^ 4 * r ^ 3) := by ring
          rw [this]
          exact Nat.mul_le_mul_right _ (by omega)
        linarith
      linarith

/-- Sharp upper bound on `blockChoiceCost n p (q' + 1) p` matching `main.tex:683`. -/
private lemma blockChoiceCost_top_lt {n p q' : ℕ} (hn : 7 ≤ n) (hp : 1 ≤ p) :
    blockChoiceCost n p (q' + 1) p <
      p ^ 2 * n ^ 6 * (n ^ q') ^ 3 + 3 * p ^ 2 * n ^ 5 * (n ^ q') ^ 3 +
      9 * p ^ 2 * n ^ 4 * (n ^ q') ^ 3 + p * n ^ 4 * (n ^ q') ^ 2 := by
  set r := n ^ q'
  have hih := (disjointCopies_minSumCost_bounds (n := n) (p := p * n) (q := q' + 1)
    hn (by nlinarith) (Nat.succ_pos q')).2
  have hgs := two_mul_geomSum_le (n := n) (q := q' + 1) (by omega) (Nat.succ_pos q')
  have hpow1 : n ^ (q' + 1) = n * r := by rw [pow_succ, mul_comm]
  have hpow2 : n ^ (q' + 2) = n ^ 2 * r := by rw [pow_succ, hpow1]; ring
  have hpow_ih : n ^ (3 * (q' + 1) - 1) = n ^ 2 * r ^ 3 := by
    have : 3 * (q' + 1) - 1 = 2 + 3 * q' := by omega
    rw [this, pow_add, pow_mul]; ring
  rw [hpow_ih] at hih
  rw [blockChoiceCost_eq_formula]
  rw [Nat.sub_self, show 2 * p - p = p by omega]
  simp only [zero_mul, add_zero]
  rw [hpow2]
  have hgs' : 2 * geomSum n (q' + 1) ≤ 2 * n * r + 3 * r := by simpa [hpow1, mul_assoc] using hgs
  have hterm2 : p * (n ^ 2 * r) * (2 * p * (n ^ 2 * r) * geomSum n (q' + 1)) ≤
      2 * p ^ 2 * n ^ 5 * r ^ 3 + 3 * p ^ 2 * n ^ 4 * r ^ 3 := by
    calc p * (n ^ 2 * r) * (2 * p * (n ^ 2 * r) * geomSum n (q' + 1))
        = p ^ 2 * n ^ 4 * r ^ 2 * (2 * geomSum n (q' + 1)) := by ring
      _ ≤ p ^ 2 * n ^ 4 * r ^ 2 * (2 * n * r + 3 * r) := Nat.mul_le_mul_left _ hgs'
      _ = 2 * p ^ 2 * n ^ 5 * r ^ 3 + 3 * p ^ 2 * n ^ 4 * r ^ 3 := by ring
  have hterm1 : p * (n ^ 2 * r) * (p * (n ^ 2 * r) + 1) * (n ^ 2 * r) =
      p ^ 2 * n ^ 6 * r ^ 3 + p * n ^ 4 * r ^ 2 := by ring
  have hih_eq : (p * n) ^ 2 * (n ^ 2 * r ^ 3) * (n + 6) =
      p ^ 2 * n ^ 5 * r ^ 3 + 6 * p ^ 2 * n ^ 4 * r ^ 3 := by ring
  linarith

/-- Pure arithmetic core of Lemma 4.5: the cost comparison inequality forces
`p * (n - 5) < a * n`. -/
private lemma bound_a_of_cost_ineq {n p a r : ℕ} (hn : 7 ≤ n) (hp : 1 ≤ p) (ha_le : a ≤ p)
    (hr : 1 ≤ r)
    (h1 : a ^ 2 * n ^ 6 * r ^ 3 +
      (p - a) * (n ^ 2 * r) * (2 * p * (n ^ 2 * r)) * (n ^ 2 * r + n * r) +
      (2 * p - a) * (n ^ 2 * r) * (2 * a * (n ^ 2 * r) * (n * r + r)) +
      (a * n) ^ 2 * (n ^ 2 * r ^ 3) * (n + 2) <
      p ^ 2 * n ^ 6 * r ^ 3 + 3 * p ^ 2 * n ^ 5 * r ^ 3 + 10 * p ^ 2 * n ^ 4 * r ^ 3) :
    p * (n - 5) < a * n := by
  by_contra hle_an; push Not at hle_an
  have hdiff_ge : 5 * p ≤ (p - a) * n := by
    zify [ha_le, show 5 ≤ n by omega] at hle_an ⊢
    linarith
  have hsq_ge : 25 * p ^ 2 ≤ (p - a) ^ 2 * n ^ 2 := by
    have : (5 * p) ^ 2 ≤ ((p - a) * n) ^ 2 := Nat.pow_le_pow_left hdiff_ge 2
    linarith
  have hsum_z :
      (a : ℤ) ^ 2 * (n : ℤ) ^ 6 * (r : ℤ) ^ 3 +
      ((p : ℤ) - a) * ((n : ℤ) ^ 2 * r) * (2 * (p : ℤ) * ((n : ℤ) ^ 2 * r)) *
        ((n : ℤ) ^ 2 * r + (n : ℤ) * r) +
      (2 * (p : ℤ) - a) * ((n : ℤ) ^ 2 * r) * (2 * (a : ℤ) * ((n : ℤ) ^ 2 * r) *
        ((n : ℤ) * r + r)) +
      ((a : ℤ) * n) ^ 2 * ((n : ℤ) ^ 2 * (r : ℤ) ^ 3) * ((n : ℤ) + 2) <
      (p : ℤ) ^ 2 * (n : ℤ) ^ 6 * (r : ℤ) ^ 3 + 3 * (p : ℤ) ^ 2 * (n : ℤ) ^ 5 * (r : ℤ) ^ 3 +
      10 * (p : ℤ) ^ 2 * (n : ℤ) ^ 4 * (r : ℤ) ^ 3 := by
    zify [ha_le, show a ≤ 2 * p by omega] at h1
    exact h1
  have hid :
      (a : ℤ) ^ 2 * (n : ℤ) ^ 6 * (r : ℤ) ^ 3 +
      ((p : ℤ) - a) * ((n : ℤ) ^ 2 * r) * (2 * (p : ℤ) * ((n : ℤ) ^ 2 * r)) *
        ((n : ℤ) ^ 2 * r + (n : ℤ) * r) +
      (2 * (p : ℤ) - a) * ((n : ℤ) ^ 2 * r) * (2 * (a : ℤ) * ((n : ℤ) ^ 2 * r) *
        ((n : ℤ) * r + r)) +
      ((a : ℤ) * n) ^ 2 * ((n : ℤ) ^ 2 * (r : ℤ) ^ 3) * ((n : ℤ) + 2) =
      (p : ℤ) ^ 2 * (n : ℤ) ^ 6 * (r : ℤ) ^ 3 +
      3 * (p : ℤ) ^ 2 * (n : ℤ) ^ 5 * (r : ℤ) ^ 3 +
      ((p : ℤ) - a) ^ 2 * ((n : ℤ) - 1) * (n : ℤ) ^ 5 * (r : ℤ) ^ 3 +
      4 * (a : ℤ) * (p : ℤ) * (n : ℤ) ^ 4 * (r : ℤ) ^ 3 := by ring
  have hnonneg : (0 : ℤ) ≤ 4 * (a : ℤ) * (p : ℤ) * (n : ℤ) ^ 4 * (r : ℤ) ^ 3 := by positivity
  have hlt_fac : ((p : ℤ) - a) ^ 2 * ((n : ℤ) - 1) * (n : ℤ) * ((n : ℤ) ^ 4 * (r : ℤ) ^ 3) <
      10 * (p : ℤ) ^ 2 * ((n : ℤ) ^ 4 * (r : ℤ) ^ 3) := by linarith
  have hpos_fac : (0 : ℤ) < (n : ℤ) ^ 4 * (r : ℤ) ^ 3 := by positivity
  have hlt_main : ((p : ℤ) - a) ^ 2 * ((n : ℤ) - 1) * (n : ℤ) < 10 * (p : ℤ) ^ 2 :=
    lt_of_mul_lt_mul_right hlt_fac (le_of_lt hpos_fac)
  have hsq_z : 25 * (p : ℤ) ^ 2 ≤ ((p : ℤ) - a) ^ 2 * (n : ℤ) ^ 2 := by
    zify [ha_le] at hsq_ge; exact hsq_ge
  have hmul_n : ((p : ℤ) - a) ^ 2 * ((n : ℤ) - 1) * (n : ℤ) ^ 2 < 10 * (p : ℤ) ^ 2 * (n : ℤ) := by
    have : ((p : ℤ) - a) ^ 2 * ((n : ℤ) - 1) * (n : ℤ) ^ 2 =
        (((p : ℤ) - a) ^ 2 * ((n : ℤ) - 1) * (n : ℤ)) * (n : ℤ) := by ring
    rw [this]
    exact mul_lt_mul_of_pos_right hlt_main (by omega)
  have hge_lhs : 25 * (p : ℤ) ^ 2 * ((n : ℤ) - 1) ≤
      ((p : ℤ) - a) ^ 2 * ((n : ℤ) - 1) * (n : ℤ) ^ 2 := by
    have : ((p : ℤ) - a) ^ 2 * ((n : ℤ) - 1) * (n : ℤ) ^ 2 =
        (((p : ℤ) - a) ^ 2 * (n : ℤ) ^ 2) * ((n : ℤ) - 1) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hsq_z (by omega)
  have hbig_p : 10 * (p : ℤ) ^ 2 * (n : ℤ) ≤ 25 * (p : ℤ) ^ 2 * ((n : ℤ) - 1) := by
    have h1' : 10 * (n : ℤ) ≤ 25 * ((n : ℤ) - 1) := by omega
    have h2' : (0 : ℤ) ≤ (p : ℤ) ^ 2 := by positivity
    nlinarith
  linarith

/-- **Lemma 4.5 (`eq:msvc_multiparts`, `main.tex:641-695`)**: for `n ≥ 7`, `p ≥ 1`, and `q ≥ 2`,
`p n^q + tauPlus(G_{p (n - 5), q - 1}) < tauPlus(G_{p, q})`. -/
theorem disjointCopies_tauPlus_step {n p q : ℕ} (hn : 7 ≤ n) (hp : 1 ≤ p) (hq : 2 ≤ q) :
    p * n ^ q + tauPlus (disjointCopies n (p * (n - 5)) (q - 1)).toHypergraph <
      tauPlus (disjointCopies n p q).toHypergraph := by
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
  change p * n ^ (q' + 2) + tauPlus (disjointCopies n (p * (n - 5)) (q' + 1)).toHypergraph <
    tauPlus (disjointCopies n p (q' + 2)).toHypergraph
  set r := n ^ q'
  have hr : 1 ≤ r := Nat.one_le_pow q' n (by omega)
  have hV := toHypergraph_finite_vertexSet (disjointCopies n p (q' + 2))
  obtain ⟨σ, hσ⟩ := exists_isMinSumSetCover hV
  have hdp := disjointCopies_succ_dp (n := n) (p := p) (q := q' + 1) (by omega)
  obtain ⟨a, ha_le, hmin_eq, -⟩ := hdp.2.1 σ hσ
  have hcost_le : blockChoiceCost n p (q' + 1) a ≤ blockChoiceCost n p (q' + 1) p := by
    rw [← hmin_eq]; exact hdp.1 p le_rfl
  have htop_lt := blockChoiceCost_top_lt (n := n) (p := p) (q' := q') hn hp
  have hcost_lt : blockChoiceCost n p (q' + 1) a <
      p ^ 2 * n ^ 6 * r ^ 3 + 3 * p ^ 2 * n ^ 5 * r ^ 3 +
      9 * p ^ 2 * n ^ 4 * r ^ 3 + p * n ^ 4 * r ^ 2 :=
    lt_of_le_of_lt hcost_le htop_lt
  have hpow1 : n ^ (q' + 1) = n * r := by rw [pow_succ, mul_comm]
  have hpow2 : n ^ (q' + 2) = n ^ 2 * r := by rw [pow_succ, hpow1]; ring
  have hgs2 : n ^ 2 * r + n * r ≤ geomSum n (q' + 2) := by
    simpa [hpow1, hpow2] using geomSum_ge_add_pow n (q' + 2) (by omega)
  have hgs1 : n * r + r ≤ geomSum n (q' + 1) := by
    simpa [hpow1] using geomSum_ge_add_pow n (q' + 1) (by omega)
  have hrp : p * n ^ 4 * r ^ 2 ≤ p ^ 2 * n ^ 4 * r ^ 3 := by
    have h1 : p ≤ p ^ 2 := by nlinarith
    have h2 : r ^ 2 ≤ r ^ 3 := by nlinarith
    calc p * n ^ 4 * r ^ 2 = p * r ^ 2 * n ^ 4 := by ring
      _ ≤ p ^ 2 * r ^ 3 * n ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
      _ = p ^ 2 * n ^ 4 * r ^ 3 := by ring
  have ha_pos : 1 ≤ a := by
    by_contra ha0; push Not at ha0
    have ha_zero : a = 0 := by omega
    subst ha_zero
    rw [blockChoiceCost_eq_formula] at hcost_lt
    simp only [Nat.sub_zero, zero_mul, zero_add] at hcost_lt
    rw [hpow2] at hcost_lt
    have hlow : 2 * p ^ 2 * n ^ 6 * r ^ 3 + 2 * p ^ 2 * n ^ 5 * r ^ 3 ≤
        p * (n ^ 2 * r) * (2 * p * (n ^ 2 * r) + 1) * geomSum n (q' + 2) := by
      calc 2 * p ^ 2 * n ^ 6 * r ^ 3 + 2 * p ^ 2 * n ^ 5 * r ^ 3
          = (p * (n ^ 2 * r) * (2 * p * (n ^ 2 * r))) * (n ^ 2 * r + n * r) := by ring
        _ ≤ (p * (n ^ 2 * r) * (2 * p * (n ^ 2 * r) + 1)) * geomSum n (q' + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _)) hgs2
    have hbig : p ^ 2 * n ^ 5 * r ^ 3 + 10 * (p ^ 2 * n ^ 4 * r ^ 3) < p ^ 2 * n ^ 6 * r ^ 3 := by
      have h1 : 10 * (p ^ 2 * n ^ 4 * r ^ 3) ≤ 2 * (p ^ 2 * n ^ 5 * r ^ 3) := by
        have : 2 * (p ^ 2 * n ^ 5 * r ^ 3) = 2 * n * (p ^ 2 * n ^ 4 * r ^ 3) := by ring
        rw [this]; exact Nat.mul_le_mul_right _ (by omega)
      have h2 : 3 * (p ^ 2 * n ^ 5 * r ^ 3) < p ^ 2 * n ^ 6 * r ^ 3 := by
        have : p ^ 2 * n ^ 6 * r ^ 3 = n * (p ^ 2 * n ^ 5 * r ^ 3) := by ring
        rw [this]
        have hpos : 0 < p ^ 2 * n ^ 5 * r ^ 3 := by positivity
        exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
      omega
    linarith
  have htail_gt := disjointCopies_minSumCost_gt (n := n) (p := a * n) (q := q' + 1)
    (by omega) (by nlinarith) (Nat.succ_pos q')
  have hpow_tail : n ^ (3 * (q' + 1) - 1) = n ^ 2 * r ^ 3 := by
    have : 3 * (q' + 1) - 1 = 2 + 3 * q' := by omega
    rw [this, pow_add, pow_mul]; ring
  rw [hpow_tail] at htail_gt
  have h1_ge : a ^ 2 * n ^ 6 * r ^ 3 ≤
      a * (n ^ 2 * r) * (a * (n ^ 2 * r) + 1) * (n ^ 2 * r) := by
    have : a * (n ^ 2 * r) * (a * (n ^ 2 * r) + 1) * (n ^ 2 * r) =
        a ^ 2 * n ^ 6 * r ^ 3 + a * n ^ 4 * r ^ 2 := by ring
    omega
  have h2_ge : (p - a) * (n ^ 2 * r) * (2 * p * (n ^ 2 * r)) * (n ^ 2 * r + n * r) ≤
      (p - a) * (n ^ 2 * r) * (2 * p * (n ^ 2 * r) + 1) * geomSum n (q' + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _)) hgs2
  have h3_ge : (2 * p - a) * (n ^ 2 * r) * (2 * a * (n ^ 2 * r) * (n * r + r)) ≤
      (2 * p - a) * (n ^ 2 * r) * (2 * a * (n ^ 2 * r) * geomSum n (q' + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hgs1)
  have hsum_lt :
      a ^ 2 * n ^ 6 * r ^ 3 +
      (p - a) * (n ^ 2 * r) * (2 * p * (n ^ 2 * r)) * (n ^ 2 * r + n * r) +
      (2 * p - a) * (n ^ 2 * r) * (2 * a * (n ^ 2 * r) * (n * r + r)) +
      (a * n) ^ 2 * (n ^ 2 * r ^ 3) * (n + 2) <
      p ^ 2 * n ^ 6 * r ^ 3 + 3 * p ^ 2 * n ^ 5 * r ^ 3 + 10 * p ^ 2 * n ^ 4 * r ^ 3 := by
    rw [blockChoiceCost_eq_formula] at hcost_lt
    rw [hpow2] at hcost_lt
    linarith
  have hbound_a : p * (n - 5) < a * n := bound_a_of_cost_ineq hn hp ha_le hr hsum_lt
  have htau_ge : (2 * p - a) * n ^ (q' + 2) +
      tauPlus (disjointCopies n (a * n) (q' + 1)).toHypergraph ≤
      tauPlus (disjointCopies n p (q' + 2)).toHypergraph := hdp.2.2 a ha_le hmin_eq.symm
  have hmono := disjointCopies_tauPlus_mono_p (n := n) (by omega) (q' + 1) (p * (n - 5)) (a * n)
    (le_of_lt hbound_a)
  have hdiff_pos : 0 < 2 * (a * n - p * (n - 5)) * n ^ (q' + 1) := by
    have h1 : 0 < a * n - p * (n - 5) := by omega
    have h2 : 0 < n ^ (q' + 1) := Nat.pow_pos (by omega)
    positivity
  have hp_le : p * n ^ (q' + 2) ≤ (2 * p - a) * n ^ (q' + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- For `n ≥ 7`, any optimal ordering of `B_n = G_{1, n}` chooses `a = 1` (the top layer `R_n`),
yielding `n ^ n + tauPlus(G_{n, n - 1}) ≤ tauPlus(B_n)`. -/
private lemma BGraph_tauPlus_first_step {n : ℕ} (hn : 7 ≤ n) :
    n ^ n + tauPlus (disjointCopies n n (n - 1)).toHypergraph ≤
      tauPlus (BGraph n n).toHypergraph := by
  have hiso := simpleGraphIsoToHypergraphIso (disjointCopiesOneIso n n)
  have htau_eq : tauPlus (BGraph n n).toHypergraph =
      tauPlus (disjointCopies n 1 n).toHypergraph := hiso.tauPlus_eq.symm
  rw [htau_eq]
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hV := toHypergraph_finite_vertexSet (disjointCopies n 1 (m + 1))
  obtain ⟨σ, hσ⟩ := exists_isMinSumSetCover hV
  have hdp := disjointCopies_succ_dp (n := n) (p := 1) (q := m) (by omega)
  obtain ⟨a, ha_le, hmin_eq, -⟩ := hdp.2.1 σ hσ
  have ha1 : a = 1 := by
    by_contra hne1
    have ha0 : a = 0 := by omega
    subst ha0
    have hub := (disjointCopies_minSumCost_bounds (n := n) (p := 1) (q := m + 1)
      hn le_rfl (Nat.succ_pos m)).2
    rw [hmin_eq] at hub
    rw [blockChoiceCost_eq_formula] at hub
    simp only [Nat.sub_zero, zero_mul, zero_add, one_mul, one_pow] at hub
    have hpow_gs : n ^ (m + 1) ≤ geomSum n (m + 1) := by
      have := geomSum_ge_add_pow n (m + 1) (Nat.succ_pos m); omega
    have hlow : 2 * n ^ (3 * (m + 1)) <
        n ^ (m + 1) * (2 * n ^ (m + 1) + 1) * geomSum n (m + 1) := by
      have h1 : 2 * n ^ (3 * (m + 1)) =
          n ^ (m + 1) * (2 * n ^ (m + 1)) * n ^ (m + 1) := by
        rw [show 3 * (m + 1) = (m + 1) + (m + 1) + (m + 1) by omega, pow_add, pow_add]
        ring
      rw [h1]
      have hpos : 0 < n ^ (m + 1) := Nat.pow_pos (by omega)
      have hlt1 : n ^ (m + 1) * (2 * n ^ (m + 1)) < n ^ (m + 1) * (2 * n ^ (m + 1) + 1) :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hpos
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt1 hpos)
        (Nat.mul_le_mul_left _ hpow_gs)
    have hup_lt : n ^ (3 * (m + 1) - 1) * (n + 6) < 2 * n ^ (3 * (m + 1)) := by
      have hpow : n ^ (3 * (m + 1)) = n * n ^ (3 * (m + 1) - 1) := by
        have : 3 * (m + 1) = (3 * (m + 1) - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ, mul_comm]
      rw [hpow]
      have hpos : 0 < n ^ (3 * (m + 1) - 1) := Nat.pow_pos (by omega)
      have hcmp : n + 6 < 2 * n := by omega
      calc n ^ (3 * (m + 1) - 1) * (n + 6)
          = (n + 6) * n ^ (3 * (m + 1) - 1) := mul_comm _ _
        _ < (2 * n) * n ^ (3 * (m + 1) - 1) := Nat.mul_lt_mul_of_pos_right hcmp hpos
        _ = 2 * (n * n ^ (3 * (m + 1) - 1)) := by ring
    have hcontra := lt_trans hup_lt hlow
    linarith
  subst ha1
  have hge := hdp.2.2 1 le_rfl hmin_eq.symm
  have hm_eq : m = n - 1 := by omega
  subst hm_eq
  have h1 : 2 * 1 - 1 = 1 := rfl
  rw [h1, one_mul, one_mul] at hge
  have hm' : n - 1 + 1 = n := by omega
  rw [hm'] at hge
  exact hge

/-- **Lemma 4.6 (`lem:msvc-bound`, `main.tex:698-727`)**: for every `n ≥ 7`,
`(1 / 10) * n ^ (n + 1) ≤ tauPlus(B_n)`. -/
theorem BGraph_tauPlus_lower_bound {n : ℕ} (hn : 7 ≤ n) :
    (1 / 10 : ℝ) * (n : ℝ) ^ (n + 1) ≤ (tauPlus (BGraph n n).toHypergraph : ℝ) := by
  have hfirst := BGraph_tauPlus_first_step hn
  have hunroll : ∀ k ≤ n - 2,
      (∑ j ∈ Finset.range k, n * (n - 5) ^ j * n ^ (n - 1 - j)) +
        tauPlus (disjointCopies n (n * (n - 5) ^ k) (n - 1 - k)).toHypergraph ≤
      tauPlus (disjointCopies n n (n - 1)).toHypergraph := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : n * (n - 5) ^ 0 = n := by simp
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero]
      rw [h0]
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      have hp_pos : 1 ≤ n * (n - 5) ^ k := by
        have h1 : 1 ≤ (n - 5) ^ k := Nat.one_le_pow k (n - 5) (by omega)
        nlinarith
      have hstep := disjointCopies_tauPlus_step (n := n) (p := n * (n - 5) ^ k)
        (q := n - 1 - k) hn hp_pos (by omega)
      have hpow_mul : n * (n - 5) ^ k * (n - 5) = n * (n - 5) ^ (k + 1) := by
        rw [pow_succ]; ring
      have hq_sub : n - 1 - k - 1 = n - 1 - (k + 1) := by omega
      rw [hpow_mul, hq_sub] at hstep
      rw [Finset.sum_range_succ]
      omega
  have hnat : ∑ j ∈ Finset.range (n - 2), n * (n - 5) ^ j * n ^ (n - 1 - j) ≤
      tauPlus (BGraph n n).toHypergraph := by
    have h := hunroll (n - 2) le_rfl
    omega
  have hreal_le : (∑ j ∈ Finset.range (n - 2), ((n * (n - 5) ^ j * n ^ (n - 1 - j) : ℕ) : ℝ)) ≤
      (tauPlus (BGraph n n).toHypergraph : ℝ) := by
    exact_mod_cast hnat
  set r : ℝ := 1 - 5 / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr_eq : r = ((n - 5 : ℕ) : ℝ) / (n : ℝ) := by
    dsimp only [r]
    rw [Nat.cast_sub (by omega : 5 ≤ n)]
    field_simp
    norm_num
  have hterm_eq : ∀ j ∈ Finset.range (n - 2),
      ((n * (n - 5) ^ j * n ^ (n - 1 - j) : ℕ) : ℝ) = (n : ℝ) ^ n * r ^ j := by
    intro j hj
    have hj_lt : j < n - 2 := Finset.mem_range.mp hj
    rw [hr_eq, div_pow]
    push_cast
    have hexp : 1 + (n - 1 - j) + j = n := by omega
    have hpow_mul : (n : ℝ) * (n : ℝ) ^ (n - 1 - j) * (n : ℝ) ^ j = (n : ℝ) ^ n := by
      calc (n : ℝ) * (n : ℝ) ^ (n - 1 - j) * (n : ℝ) ^ j
          = (n : ℝ) ^ 1 * (n : ℝ) ^ (n - 1 - j) * (n : ℝ) ^ j := by rw [pow_one]
        _ = (n : ℝ) ^ (1 + (n - 1 - j) + j) := by rw [← pow_add, ← pow_add]
        _ = (n : ℝ) ^ n := by rw [hexp]
    have hnj_ne : (n : ℝ) ^ j ≠ 0 := pow_ne_zero j (ne_of_gt hn_pos)
    field_simp [hnj_ne]
    calc (n : ℝ) * ((n - 5 : ℕ) : ℝ) ^ j * (n : ℝ) ^ (n - 1 - j) * (n : ℝ) ^ j
        = ((n : ℝ) * (n : ℝ) ^ (n - 1 - j) * (n : ℝ) ^ j) * ((n - 5 : ℕ) : ℝ) ^ j := by ring
      _ = (n : ℝ) ^ n * ((n - 5 : ℕ) : ℝ) ^ j := by rw [hpow_mul]
      _ = ((n - 5 : ℕ) : ℝ) ^ j * (n : ℝ) ^ n := mul_comm _ _
  have hsum_eq : ∑ j ∈ Finset.range (n - 2), ((n * (n - 5) ^ j * n ^ (n - 1 - j) : ℕ) : ℝ) =
      (n : ℝ) ^ n * ∑ j ∈ Finset.range (n - 2), r ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hterm_eq
  have hr_ne_one : r ≠ 1 := by
    intro h
    dsimp only [r] at h
    have : (0 : ℝ) < (5 : ℝ) / (n : ℝ) := by positivity
    linarith
  have hgeom_sum : ∑ j ∈ Finset.range (n - 2), r ^ j = (1 - r ^ (n - 2)) / (5 / (n : ℝ)) := by
    have h := geom_sum_eq hr_ne_one (n - 2)
    have h1 : r - 1 = -(5 / (n : ℝ)) := by dsimp only [r]; ring
    rw [h, h1]
    have h5n : (5 : ℝ) / (n : ℝ) ≠ 0 := div_ne_zero (by norm_num) (ne_of_gt hn_pos)
    field_simp [h5n]
    ring
  have hr_pos : 0 < r := by
    rw [hr_eq]
    have : (0 : ℝ) < ((n - 5 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 5 by omega)
    positivity
  have hr_pow_le : r ^ (n - 2) ≤ 1 / 2 := by
    let x : ℝ := 5 / ((n : ℝ) - 5)
    have hn5_pos : (0 : ℝ) < (n : ℝ) - 5 := by
      have : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hx_nonneg : 0 ≤ x := by positivity
    have hinv : r⁻¹ = 1 + x := by
      dsimp only [r, x]
      field_simp [ne_of_gt hn_pos, ne_of_gt hn5_pos]
      ring
    have hbern : 1 + ((n - 2 : ℕ) : ℝ) * x ≤ (1 + x) ^ (n - 2) :=
      one_add_mul_le_pow (by linarith) (n - 2)
    have hge2 : (2 : ℝ) ≤ 1 + ((n - 2 : ℕ) : ℝ) * x := by
      dsimp only [x]
      rw [Nat.cast_sub (by omega : 2 ≤ n)]
      have hn_r : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hmul : (1 : ℝ) * ((n : ℝ) - 5) ≤ ((n : ℝ) - 2) * 5 := by linarith
      have hdiv : (1 : ℝ) ≤ (((n : ℝ) - 2) * 5) / ((n : ℝ) - 5) :=
        (le_div_iff₀ hn5_pos).mpr hmul
      have hrew : ((n : ℝ) - 2) * (5 / ((n : ℝ) - 5)) = (((n : ℝ) - 2) * 5) / ((n : ℝ) - 5) := by
        ring
      linarith
    have hinv_pow : (2 : ℝ) ≤ (r ^ (n - 2))⁻¹ := by
      rw [← inv_pow, hinv]
      exact hge2.trans hbern
    have hrpow_pos : 0 < r ^ (n - 2) := pow_pos hr_pos (n - 2)
    have h1 : 2 * r ^ (n - 2) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hinv_pow (le_of_lt hrpow_pos)
      rw [inv_mul_cancel₀ (ne_of_gt hrpow_pos)] at this
      exact this
    linarith
  have hlower : (1 / 10 : ℝ) * (n : ℝ) ^ (n + 1) ≤
      (n : ℝ) ^ n * ∑ j ∈ Finset.range (n - 2), r ^ j := by
    rw [hgeom_sum, pow_succ]
    have h5n_pos : (0 : ℝ) < 5 / (n : ℝ) := by positivity
    have hfrac : (1 / 2 : ℝ) / (5 / (n : ℝ)) ≤ (1 - r ^ (n - 2)) / (5 / (n : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt h5n_pos)
    have hsimp : (1 / 2 : ℝ) / (5 / (n : ℝ)) = (1 / 10 : ℝ) * (n : ℝ) := by
      field_simp [ne_of_gt hn_pos]
      ring
    rw [hsimp] at hfrac
    have hnn_nonneg : (0 : ℝ) ≤ (n : ℝ) ^ n := by positivity
    calc (1 / 10 : ℝ) * ((n : ℝ) ^ n * (n : ℝ))
        = (n : ℝ) ^ n * ((1 / 10 : ℝ) * (n : ℝ)) := by ring
      _ ≤ (n : ℝ) ^ n * ((1 - r ^ (n - 2)) / (5 / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hfrac hnn_nonneg
  linarith

/-- Explicit constant `1 / 40` lower bound on `BGraph n n` for every `n ≥ 7`. -/
theorem BGraph_tauPlus_ge_const_tau_log_div_log_log {n : ℕ} (hn : 7 ≤ n) :
    (1 / 40 : ℝ) * ((tau (BGraph n n).toHypergraph : ℝ) *
      Real.log (tau (BGraph n n).toHypergraph : ℝ) /
      Real.log (Real.log (tau (BGraph n n).toHypergraph : ℝ))) ≤
      (tauPlus (BGraph n n).toHypergraph : ℝ) := by
  have htau_nat : tau (BGraph n n).toHypergraph = 2 * n ^ n := BGraph_tau n n
  have htau_r : (tau (BGraph n n).toHypergraph : ℝ) = 2 * (n : ℝ) ^ n := by
    rw [htau_nat]; push_cast; rfl
  have hn_r : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_n_gt_one : (1 : ℝ) < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hn_pos]
    have hexp := Real.exp_one_lt_d9
    linarith
  have hlog_n_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlogT : Real.log (2 * (n : ℝ) ^ n) = Real.log 2 + (n : ℝ) * Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero n (ne_of_gt hn_pos)), Real.log_pow]
  have hlogT_le : Real.log (2 * (n : ℝ) ^ n) ≤ 2 * (n : ℝ) * Real.log (n : ℝ) := by
    rw [hlogT]
    have : Real.log (n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
    linarith
  have hlogT_ge : (n : ℝ) ≤ Real.log (2 * (n : ℝ) ^ n) := by
    rw [hlogT]
    nlinarith
  have hloglog_ge : Real.log (n : ℝ) ≤ Real.log (Real.log (2 * (n : ℝ) ^ n)) :=
    Real.log_le_log hn_pos hlogT_ge
  have hloglog_pos : (0 : ℝ) < Real.log (Real.log (2 * (n : ℝ) ^ n)) :=
    lt_of_lt_of_le hlog_n_pos hloglog_ge
  have hnum_le : (2 * (n : ℝ) ^ n) * Real.log (2 * (n : ℝ) ^ n) ≤
      (2 * (n : ℝ) ^ n) * (2 * (n : ℝ) * Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hlogT_le (by positivity)
  have hdiv_le : (2 * (n : ℝ) ^ n) * Real.log (2 * (n : ℝ) ^ n) /
        Real.log (Real.log (2 * (n : ℝ) ^ n)) ≤
      4 * (n : ℝ) ^ (n + 1) := by
    calc (2 * (n : ℝ) ^ n) * Real.log (2 * (n : ℝ) ^ n) /
            Real.log (Real.log (2 * (n : ℝ) ^ n))
        ≤ (2 * (n : ℝ) ^ n) * (2 * (n : ℝ) * Real.log (n : ℝ)) /
            Real.log (Real.log (2 * (n : ℝ) ^ n)) :=
          div_le_div_of_nonneg_right hnum_le (le_of_lt hloglog_pos)
      _ ≤ (2 * (n : ℝ) ^ n) * (2 * (n : ℝ) * Real.log (n : ℝ)) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlog_n_pos hloglog_ge
      _ = 4 * (n : ℝ) ^ (n + 1) := by
          rw [pow_succ]
          field_simp [ne_of_gt hlog_n_pos]
          ring
  have hbound := BGraph_tauPlus_lower_bound hn
  rw [htau_r]
  linarith

/-- **Theorem 1.3 (`thm:msvc`, `main.tex:136-138`)**: there is a constant `c > 0` (namely
`c = 1 / 40`) such that for arbitrarily large minimum vertex cover number `τ(G)`, there exists a
finite bipartite graph `G` satisfying
`tauPlus(G) ≥ c * (τ(G) * log(τ(G)) / log(log(τ(G))))`. -/
theorem thm_msvc :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.IsBipartite ∧ N ≤ tau G.toHypergraph ∧
      c * ((tau G.toHypergraph : ℝ) * Real.log (tau G.toHypergraph : ℝ) /
        Real.log (Real.log (tau G.toHypergraph : ℝ))) ≤
        (tauPlus G.toHypergraph : ℝ) := by
  refine ⟨1 / 40, by norm_num, fun N => ?_⟩
  let n := max 7 N
  have hn7 : 7 ≤ n := le_max_left 7 N
  have hNn : N ≤ n := le_max_right 7 N
  refine ⟨BVertex n n, inferInstance, BGraph n n, BGraph_isBipartite n n, ?_,
    BGraph_tauPlus_ge_const_tau_log_div_log_log hn7⟩
  rw [BGraph_tau n n]
  have h1 : n ≤ n ^ n := Nat.le_self_pow (by omega) n
  omega

end LemmasAndTheorem13

end Papers.arxiv_2605_21920
