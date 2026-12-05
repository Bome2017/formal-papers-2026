module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indraveni Chebolu, Arnab Mallick, Ch A S
   Murty, Seema Pangal, B S Rajpurohit, Harmesh Rana, "Adaptive Black-Box Exactness Barriers for
   Nearest-Source Girth Estimation in CONGEST", arXiv:2608.17358,
   https://arxiv.org/abs/2608.17358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17358.Estimator
public import Papers.arxiv_2608_17358.RankBound
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import Mathlib.Order.Prod.Lex.Basic

/-!
# Contextual Exact-Girth Bound under a Girth Promise

This module formalizes Section 4.5 (`prop:promise`) of arXiv:2608.17358 unconditionally under
standard Lean axioms, including a self-contained constructive synchronous CONGEST implementation
of Lenzen–Peleg pipelined `k`-nearest source detection (`D + k` rounds), retained-table exchange
(`k` rounds), and global minimum aggregation (`D` rounds).

## Main definitions

- `CongestDetectionState`, `lenzenPelegInit`, `lenzenPelegBroadcast`, `lenzenPelegStep`,
  `lenzenPelegRun`: synchronous CONGEST pipelined source detection transmitting at most one
  `(source, distance)` record per edge per round.
- `minAggRun`: synchronous CONGEST global minimum aggregation transmitting one `ℕ∞` value per
  edge per round.
- `congestGirthEstimate`: end-to-end synchronous CONGEST exact-girth estimator running in
  `2 * G.diam + 2 * S.card` rounds.

## Main results

- `uniformSubsetPMF_disjoint_eq_hypergeometricWeight`, `choose_sub_div_choose_le_pow`, and
  `hypergeometric_miss_prob_le_exp`: exact hypergeometric miss probability (via
  `TauCeti.Probability.hypergeometricWeight`) and its exponential bound `≤ exp (-q * g / n)`.
- `lenzenPeleg_complete_after_diam_add_card` and `congestGirthEstimate_eq_estimate`: constructive
  correctness and exact `2 * G.diam + 2 * S.card` round complexity of the CONGEST realization.
- `girth_promise_constant_prob` and `girth_promise_high_prob` (**Proposition 2 (`prop:promise`)**):
  exact girth with probability `≥ 2/3` in `≤ 6 (n / h + D)` CONGEST rounds and with high
  probability `≥ 1 - n^{-c₀}` in `O(n log n / h + D)` CONGEST rounds under girth promise `g ≥ h`.
-/

public section

namespace Papers.arxiv_2608_17358

open SimpleGraph
open scoped BigOperators ENNReal

/-! ### Hypergeometric miss-probability bound -/

section HypergeometricMiss

/-- For a uniform `q`-subset `S` of `V`, the probability that `S` misses a fixed subset `C ⊆ V`
equals `TauCeti.Probability.hypergeometricWeight |V| |C| q 0`. -/
theorem uniformSubsetPMF_disjoint_eq_hypergeometricWeight {V : Type*} [Fintype V]
    (C : Finset V) {q : ℕ} (hq : q ≤ Fintype.card V) :
    (uniformSubsetPMF V q hq).toOuterMeasure {S : Finset V | Disjoint S C} =
      TauCeti.Probability.hypergeometricWeight (Fintype.card V) C.card q 0 := by
  classical
  rw [uniformSubsetPMF_toOuterMeasure hq,
    TauCeti.Probability.hypergeometricWeight_of_le (Nat.zero_le q)]
  have hfilt : ((Finset.univ : Finset V).powersetCard q).filter
      (· ∈ {S : Finset V | Disjoint S C}) = Cᶜ.powersetCard q := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Set.mem_ofPred_eq, Finset.subset_compl_iff_disjoint_right]
    exact and_comm
  rw [hfilt, Finset.card_powersetCard, Finset.card_compl, Nat.choose_zero_right, Nat.sub_zero]
  simp

/-- Elementary hypergeometric-to-binomial inequality:
`choose (n - g) q / choose n q ≤ (1 - g / n) ^ q` for all `1 ≤ n` and `g, q ≤ n`. -/
theorem choose_sub_div_choose_le_pow {n g q : ℕ} (hn : 1 ≤ n) (hg : g ≤ n) (hq : q ≤ n) :
    ((n - g).choose q : ℝ) / (n.choose q : ℝ) ≤ (1 - (g : ℝ) / (n : ℝ)) ^ q := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hbase_nn : 0 ≤ 1 - (g : ℝ) / (n : ℝ) := by
    have : (g : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hg)
    linarith
  induction q with
  | zero => simp
  | succ m ih =>
    have hm_le : m ≤ n := Nat.le_of_succ_le hq
    have hm_lt : m < n := hq
    by_cases hmg : m + 1 ≤ n - g
    · have hchoose_num : ((n - g).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
          ((n - g).choose m : ℝ) * ((n - g - m : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq (n - g) m
      have hchoose_den : (n.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
          (n.choose m : ℝ) * ((n - m : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq n m
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hchm_pos : (0 : ℝ) < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm_le
      have hchm1_pos : (0 : ℝ) < (n.choose (m + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hq
      have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by
        have : 0 < n - m := by omega
        exact_mod_cast this
      have hratio_eq : ((n - g).choose (m + 1) : ℝ) / (n.choose (m + 1) : ℝ) =
          (((n - g).choose m : ℝ) / (n.choose m : ℝ)) *
            (((n - g - m : ℕ) : ℝ) / ((n - m : ℕ) : ℝ)) := by
        have h1 : ((n - g).choose (m + 1) : ℝ) =
            ((n - g).choose m : ℝ) * ((n - g - m : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          rw [eq_div_iff hm1_pos.ne']; exact hchoose_num
        have h2 : (n.choose (m + 1) : ℝ) =
            (n.choose m : ℝ) * ((n - m : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          rw [eq_div_iff hm1_pos.ne']; exact hchoose_den
        rw [h1, h2]
        field_simp [hm1_pos.ne', hchm_pos.ne', hnm_pos.ne']
      have hstep : ((n - g - m : ℕ) : ℝ) / ((n - m : ℕ) : ℝ) ≤ 1 - (g : ℝ) / (n : ℝ) := by
        have hcast1 : ((n - g - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - (g : ℝ) := by
          have hle : g + m ≤ n := by omega
          have hsub : n - g - m = n - (g + m) := Nat.sub_sub n g m
          rw [hsub, Nat.cast_sub hle, Nat.cast_add]
          ring
        have hcast2 : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by
          rw [Nat.cast_sub hm_le]
        rw [hcast1, hcast2, sub_div, div_self (by linarith : (n : ℝ) - (m : ℝ) ≠ 0)]
        have hdiv_ge : (g : ℝ) / (n : ℝ) ≤ (g : ℝ) / ((n : ℝ) - (m : ℝ)) := by
          refine div_le_div_of_nonneg_left (Nat.cast_nonneg g) (by linarith) (by linarith)
        linarith
      rw [hratio_eq, pow_succ]
      exact mul_le_mul (ih hm_le) hstep (by positivity) (pow_nonneg hbase_nn m)
    · have hzero : (n - g).choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hzero, Nat.cast_zero, zero_div]
      exact pow_nonneg hbase_nn (m + 1)

/-- Hypergeometric miss probability bound used in Proposition 2 (`prop:promise`):
`Pr[S ∩ C = ∅] ≤ exp (-q |C| / |V|)`. -/
theorem hypergeometric_miss_prob_le_exp {V : Type*} [Fintype V] (hV : 1 ≤ Fintype.card V)
    (C : Finset V) {q : ℕ} (hq : q ≤ Fintype.card V) :
    ((uniformSubsetPMF V q hq).toOuterMeasure {S : Finset V | Disjoint S C}).toReal ≤
      Real.exp (-((q : ℝ) * (C.card : ℝ) / (Fintype.card V : ℝ))) := by
  classical
  rw [uniformSubsetPMF_disjoint_eq_hypergeometricWeight C hq,
    TauCeti.Probability.hypergeometricWeight_of_le (Nat.zero_le q),
    Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have h1 := choose_sub_div_choose_le_pow hV (Finset.card_le_univ C) hq
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hV
  have hbase_nn : 0 ≤ 1 - (C.card : ℝ) / (Fintype.card V : ℝ) := by
    have : (C.card : ℝ) / (Fintype.card V : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (by exact_mod_cast Finset.card_le_univ C)
    linarith
  have h2 : (1 - (C.card : ℝ) / (Fintype.card V : ℝ)) ^ q ≤
      Real.exp (-((q : ℝ) * (C.card : ℝ) / (Fintype.card V : ℝ))) := by
    have hexp : 1 - (C.card : ℝ) / (Fintype.card V : ℝ) ≤
        Real.exp (-((C.card : ℝ) / (Fintype.card V : ℝ))) := by
      have := Real.add_one_le_exp (-((C.card : ℝ) / (Fintype.card V : ℝ)))
      linarith
    calc (1 - (C.card : ℝ) / (Fintype.card V : ℝ)) ^ q
        ≤ (Real.exp (-((C.card : ℝ) / (Fintype.card V : ℝ)))) ^ q :=
          pow_le_pow_left₀ hbase_nn hexp q
      _ = Real.exp ((q : ℝ) * -((C.card : ℝ) / (Fintype.card V : ℝ))) :=
          (Real.exp_nat_mul _ q).symm
      _ = Real.exp (-((q : ℝ) * (C.card : ℝ) / (Fintype.card V : ℝ))) := by
          congr 1; ring
  exact le_trans h1 h2

end HypergeometricMiss

/-! ### Constructive Synchronous CONGEST Lenzen–Peleg Source Detection and Girth Estimation -/

section CongestDetection

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Local vertex state in synchronous CONGEST pipelined source detection:
`best v s = some (d, par)` stores `v`'s best known distance `d` from source `s` and shortest-path
parent `par` (`none` at the source itself, `some u` for a neighbor `u`), and `sent v` records the
sources that `v` has already broadcast to its neighbors. -/
structure CongestDetectionState (V : Type*) where
  /-- Best known `(distance, parent)` from source `s` at vertex `v`. -/
  best : V → V → Option (ℕ × Option V)
  /-- Set of sources already broadcast by vertex `v`. -/
  sent : V → Finset V

/-- Initial state before round `0`: every source `s ∈ S` knows `(0, none)` for itself, and no
messages have been sent. -/
def lenzenPelegInit (S : Finset V) : CongestDetectionState V where
  best v s := if v = s ∧ s ∈ S then some (0, none) else none
  sent _ := ∅

private noncomputable def readySources (st : CongestDetectionState V) (r : ℕ) (v : V) : Finset V :=
  by
    classical
    exact Finset.univ.filter fun s ↦
      s ∉ st.sent v ∧ ∃ d par, st.best v s = some (d, par) ∧ d + (st.sent v).card ≤ r

private def storedDist (st : CongestDetectionState V) (v s : V) : ℕ :=
  match st.best v s with
  | some (d, _) => d
  | none => 0

/-- Round-`r` synchronous CONGEST broadcast of vertex `v` (`Option (V × ℕ)`): at most ONE
`(source, distance)` pair sent across every incident edge of `v`. Vertex `v` picks the
lexicographically smallest `(d, s)` among unsent known sources satisfying `d + |sent v| ≤ r`. -/
noncomputable def lenzenPelegBroadcast (st : CongestDetectionState V) (r : ℕ) (v : V) :
    Option (V × ℕ) := by
  classical
  let R := readySources st r v
  exact if h : R.Nonempty then
    let keys := R.image fun s ↦ toLex (storedDist st v s, s)
    let m := keys.min' (h.image _)
    some ((ofLex m).2, (ofLex m).1)
  else
    none

private noncomputable def bestIncoming (G : SimpleGraph V) (st : CongestDetectionState V)
    (r : ℕ) (v s : V) : Option (ℕ × Option V) := by
  classical
  let inc := Finset.univ.filter fun u : V ↦
    G.Adj u v ∧ ∃ d, lenzenPelegBroadcast st r u = some (s, d)
  exact if h : inc.Nonempty then
    let distOf : V → ℕ := fun u ↦
      match lenzenPelegBroadcast st r u with
      | some (_, d) => d + 1
      | none => 0
    let keys := inc.image fun u ↦ toLex (distOf u, u)
    let m := keys.min' (h.image _)
    some ((ofLex m).1, some (ofLex m).2)
  else
    none

/-- One synchronous CONGEST round of Lenzen–Peleg pipelined source detection: every vertex
broadcasts `lenzenPelegBroadcast st r v` to all its neighbors and relaxes `best` from incoming
neighbor messages. -/
noncomputable def lenzenPelegStep (G : SimpleGraph V) (st : CongestDetectionState V) (r : ℕ) :
    CongestDetectionState V where
  sent v :=
    match lenzenPelegBroadcast st r v with
    | some (s, _) => insert s (st.sent v)
    | none => st.sent v
  best v s :=
    match st.best v s, bestIncoming G st r v s with
    | none, inc => inc
    | some (d₀, par₀), none => some (d₀, par₀)
    | some (d₀, par₀), some (d₁, par₁) =>
      if d₁ < d₀ then some (d₁, par₁) else some (d₀, par₀)

/-- `r`-round execution of synchronous CONGEST pipelined source detection from source set `S`. -/
noncomputable def lenzenPelegRun (G : SimpleGraph V) (S : Finset V) :
    ℕ → CongestDetectionState V
  | 0 => lenzenPelegInit S
  | r + 1 => lenzenPelegStep G (lenzenPelegRun G S r) r

omit [Fintype V] in
/-- Predecessor rank monotonicity (core of Lenzen–Peleg pipelining): if `u` is a shortest-path
predecessor of `v` from `s`, then `rank(u, s) ≤ rank(v, s)`. -/
lemma nearestSourceRank_le_of_pred {G : SimpleGraph V} (hconn : G.Connected)
    (S : Finset V) {u v s : V} (hadj : G.Adj u v) (hdist : G.dist s u + 1 = G.dist s v) :
    nearestSourceRank G S u s ≤ nearestSourceRank G S v s := by
  classical
  have hsub : (S.filter fun s' ↦ nearestSourceLt G u s' s) ⊆
      (S.filter fun s' ↦ nearestSourceLt G v s' s) := by
    intro s' hs'
    rcases Finset.mem_filter.mp hs' with ⟨hs'S, hlt⟩
    refine Finset.mem_filter.mpr ⟨hs'S, ?_⟩
    have htri : G.dist s' v ≤ G.dist s' u + 1 := by
      calc G.dist s' v ≤ G.dist s' u + G.dist u v :=
            hconn.dist_triangle (u := s') (v := u) (w := v)
        _ = G.dist s' u + 1 := by rw [dist_eq_one_iff_adj.mpr hadj]
    have hlt_dist : G.dist s' u < G.dist s u ∨ (G.dist s' u = G.dist s u ∧ s' < s) := by
      rcases (nearestSourceLt_iff G u s' s).mp hlt with h1 | ⟨h1, h2⟩
      · left
        rw [← (hconn s' u).coe_dist_eq_edist, ← (hconn s u).coe_dist_eq_edist] at h1
        exact_mod_cast h1
      · right
        rw [← (hconn s' u).coe_dist_eq_edist, ← (hconn s u).coe_dist_eq_edist] at h1
        exact ⟨Nat.cast_injective h1, h2⟩
    rcases hlt_dist with h1 | ⟨h1, h2⟩
    · refine nearestSourceLt_of_edist_lt ?_
      rw [← (hconn s' v).coe_dist_eq_edist, ← (hconn s v).coe_dist_eq_edist]
      exact_mod_cast (show G.dist s' v < G.dist s v by omega)
    · by_cases hlt' : G.dist s' v < G.dist s v
      · refine nearestSourceLt_of_edist_lt ?_
        rw [← (hconn s' v).coe_dist_eq_edist, ← (hconn s v).coe_dist_eq_edist]
        exact_mod_cast hlt'
      · have heq' : G.dist s' v = G.dist s v := by omega
        rw [nearestSourceLt_iff]
        right
        refine ⟨?_, h2⟩
        rw [← (hconn s' v).coe_dist_eq_edist, ← (hconn s v).coe_dist_eq_edist, heq']
  rw [nearestSourceRank_eq_card_filter, nearestSourceRank_eq_card_filter]
  exact Finset.card_le_card hsub

/-- Best known distances in `lenzenPelegRun` are monotone non-increasing across rounds. -/
private lemma lenzenPelegRun_best_mono (G : SimpleGraph V) (S : Finset V) (v s : V) :
    ∀ {r₁ r₂ d : ℕ} {par : Option V}, r₁ ≤ r₂ →
      (lenzenPelegRun G S r₁).best v s = some (d, par) →
      ∃ d' par', d' ≤ d ∧ (lenzenPelegRun G S r₂).best v s = some (d', par') := by
  intro r₁ r₂
  induction r₂ with
  | zero =>
    intro d par hle hbest
    have hr : r₁ = 0 := Nat.eq_zero_of_le_zero hle
    subst hr
    exact ⟨d, par, le_rfl, hbest⟩
  | succ m ih =>
    intro d par hle hbest
    by_cases hEq : r₁ = m + 1
    · subst hEq; exact ⟨d, par, le_rfl, hbest⟩
    · have hle' : r₁ ≤ m := by omega
      obtain ⟨d₁, par₁, hd₁, hbm⟩ := ih hle' hbest
      simp only [lenzenPelegRun, lenzenPelegStep, hbm]
      cases hinc : bestIncoming G (lenzenPelegRun G S m) m v s with
      | none => exact ⟨d₁, par₁, hd₁, rfl⟩
      | some p =>
        rcases p with ⟨d₂, par₂⟩
        by_cases hlt : d₂ < d₁
        · exact ⟨d₂, par₂, by omega, by simp [hlt]⟩
        · exact ⟨d₁, par₁, hd₁, by simp [hlt]⟩

private lemma bestIncoming_sound (G : SimpleGraph V) (st : CongestDetectionState V) (r : ℕ)
    (v s : V) {d : ℕ} {par : Option V}
    (h : bestIncoming G st r v s = some (d, par)) :
    ∃ u d₀, par = some u ∧ d = d₀ + 1 ∧ G.Adj u v ∧ lenzenPelegBroadcast st r u = some (s, d₀) := by
  classical
  unfold bestIncoming at h
  dsimp only at h
  split_ifs at h with hne
  · set inc := Finset.univ.filter fun u : V ↦
      G.Adj u v ∧ ∃ d, lenzenPelegBroadcast st r u = some (s, d)
    set distOf : V → ℕ := fun u ↦
      match lenzenPelegBroadcast st r u with
      | some (_, d) => d + 1
      | none => 0
    set keys := inc.image fun u ↦ toLex (distOf u, u)
    set m := keys.min' (hne.image _)
    have hm_mem : m ∈ keys := Finset.min'_mem keys (hne.image _)
    rcases Finset.mem_image.mp hm_mem with ⟨u, hu_inc, hu_eq⟩
    have hpair : ((ofLex m).1, some (ofLex m).2) = (d, par) := Option.some.inj h
    have hd_eq : (ofLex m).1 = d := congrArg Prod.fst hpair
    have hpar_eq : some (ofLex m).2 = par := congrArg Prod.snd hpair
    have hu_of : ofLex m = (distOf u, u) := by rw [← hu_eq]; rfl
    rcases (Finset.mem_filter.mp hu_inc).2 with ⟨hadj, d₀, hbc⟩
    have hdist_u : distOf u = d₀ + 1 := by simp [distOf, hbc]
    refine ⟨u, d₀, ?_, ?_, hadj, hbc⟩
    · rw [← hpar_eq, hu_of]
    · rw [← hd_eq, hu_of, hdist_u]

private lemma bestIncoming_le_of_broadcast (G : SimpleGraph V) (st : CongestDetectionState V)
    (r : ℕ) (v s u : V) {d₀ : ℕ} (hadj : G.Adj u v)
    (hbc : lenzenPelegBroadcast st r u = some (s, d₀)) :
    ∃ d par, bestIncoming G st r v s = some (d, par) ∧ d ≤ d₀ + 1 := by
  classical
  set inc := Finset.univ.filter fun w : V ↦
    G.Adj w v ∧ ∃ d, lenzenPelegBroadcast st r w = some (s, d)
  have hu_mem : u ∈ inc := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj, d₀, hbc⟩
  have hne : inc.Nonempty := ⟨u, hu_mem⟩
  unfold bestIncoming
  dsimp only
  rw [dite_eq_left hne]
  set distOf : V → ℕ := fun w ↦
    match lenzenPelegBroadcast st r w with
    | some (_, d) => d + 1
    | none => 0
  set keys := inc.image fun w ↦ toLex (distOf w, w)
  set m := keys.min' (hne.image _)
  refine ⟨(ofLex m).1, some (ofLex m).2, rfl, ?_⟩
  have hmem_k : toLex (distOf u, u) ∈ keys := Finset.mem_image.mpr ⟨u, hu_mem, rfl⟩
  have hle : m ≤ toLex (distOf u, u) := Finset.min'_le keys _ hmem_k
  have hdist_u : distOf u = d₀ + 1 := by simp [distOf, hbc]
  have hfst : (ofLex m).1 ≤ distOf u := by
    rcases (Prod.Lex.le_iff.mp hle) with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  rwa [hdist_u] at hfst

private lemma broadcast_of_invariant {G : SimpleGraph V} (hconn : G.Connected)
    (S : Finset V) (st : CongestDetectionState V) (r : ℕ) (v : V)
    (hA : ∀ s d par, st.best v s = some (d, par) → s ∈ S ∧ G.dist s v ≤ d)
    (hB : ∀ s, s ∈ st.sent v ↔ s ∈ S ∧ G.dist s v + nearestSourceRank G S v s < r)
    (hC : ∀ s ∈ S, G.dist s v + nearestSourceRank G S v s ≤ r →
      ∃ par, st.best v s = some (G.dist s v, par)) :
    ∀ s d, lenzenPelegBroadcast st r v = some (s, d) ↔
      s ∈ S ∧ d = G.dist s v ∧ G.dist s v + nearestSourceRank G S v s = r := by
  classical
  -- Key: the rank `m = (st.sent v).card` separates `< r` from `≥ r`.
  have hmono_tau : ∀ s₁ ∈ S, ∀ s₂ ∈ S,
      nearestSourceRank G S v s₁ < nearestSourceRank G S v s₂ →
      G.dist s₁ v + nearestSourceRank G S v s₁ < G.dist s₂ v + nearestSourceRank G S v s₂ := by
    intro s₁ hs₁ s₂ hs₂ hrk
    have hlt : nearestSourceLt G v s₁ s₂ := by
      rcases nearestSourceLt_trichotomous G v s₁ s₂ with h | rfl | h
      · exact h
      · exact absurd hrk (lt_irrefl _)
      · exact absurd (nearestSourceRank_lt_of_lt hs₂ h) (not_lt.mpr (le_of_lt hrk))
    have hle_edist := edist_le_of_nearestSourceLt hlt
    rw [← (hconn s₁ v).coe_dist_eq_edist, ← (hconn s₂ v).coe_dist_eq_edist] at hle_edist
    have hle_dist : G.dist s₁ v ≤ G.dist s₂ v := by exact_mod_cast hle_edist
    omega
  have hsent_card : ∀ s ∈ S, s ∉ st.sent v → (st.sent v).card ≤ nearestSourceRank G S v s := by
    intro s hs hnot
    have hge : r ≤ G.dist s v + nearestSourceRank G S v s := by
      by_contra hlt
      exact hnot ((hB s).mpr ⟨hs, by omega⟩)
    have hsub : st.sent v ⊆ S.filter (fun s' ↦ nearestSourceLt G v s' s) := by
      intro s' hs'
      obtain ⟨hs'S, htau'⟩ := (hB s').mp hs'
      refine Finset.mem_filter.mpr ⟨hs'S, ?_⟩
      rcases nearestSourceLt_trichotomous G v s' s with h | rfl | h
      · exact h
      · exact absurd hs' hnot
      · have hrk := nearestSourceRank_lt_of_lt hs h
        have := hmono_tau s hs s' hs'S hrk
        omega
    exact (nearestSourceRank_eq_card_filter G S v s).symm ▸ Finset.card_le_card hsub
  have hsent_eq_rank : ∀ s ∈ S, G.dist s v + nearestSourceRank G S v s = r →
      (st.sent v).card = nearestSourceRank G S v s := by
    intro s hs htau
    have hnot : s ∉ st.sent v := fun hmem ↦ by
      have := ((hB s).mp hmem).2; omega
    refine le_antisymm (hsent_card s hs hnot) ?_
    have hsub : S.filter (fun s' ↦ nearestSourceLt G v s' s) ⊆ st.sent v := by
      intro s' hs'
      rcases Finset.mem_filter.mp hs' with ⟨hs'S, hlt⟩
      have hrk := nearestSourceRank_lt_of_lt hs'S hlt
      have htau' := hmono_tau s' hs'S s hs hrk
      exact (hB s').mpr ⟨hs'S, by omega⟩
    exact (nearestSourceRank_eq_card_filter G S v s).symm ▸ Finset.card_le_card hsub
  -- Show any ready source `s'` has `G.dist s' v + rank(v, s') ≥ r`, with equality at the unique
  -- minimum rank `m` when one exists.
  intro s d
  unfold lenzenPelegBroadcast
  dsimp only
  set R := readySources st r v
  constructor
  · intro hbc
    split_ifs at hbc with hne
    · set keys := R.image fun s' ↦ toLex (storedDist st v s', s')
      set m := keys.min' (hne.image _)
      have hm_mem : m ∈ keys := Finset.min'_mem keys (hne.image _)
      rcases Finset.mem_image.mp hm_mem with ⟨s₀, hs₀R, hs₀_eq⟩
      have hpair : ((ofLex m).2, (ofLex m).1) = (s, d) := Option.some.inj hbc
      have hs_eq : (ofLex m).2 = s := congrArg Prod.fst hpair
      have hd_eq : (ofLex m).1 = d := congrArg Prod.snd hpair
      have hs₀_of : ofLex m = (storedDist st v s₀, s₀) := by rw [← hs₀_eq]; rfl
      have hs₀_eq_s : s₀ = s := by rw [← hs_eq, hs₀_of]
      rcases hs₀_eq_s with rfl
      have hd_stored : d = storedDist st v s₀ := by rw [← hd_eq, hs₀_of]
      rcases (Finset.mem_filter.mp hs₀R).2 with ⟨hnot, d₁, par₁, hbest₁, hready₁⟩
      have hd₁_eq : d = d₁ := by rw [hd_stored, storedDist, hbest₁]
      subst hd₁_eq
      obtain ⟨hsS, hdist_le⟩ := hA s₀ d par₁ hbest₁
      have hge_r : r ≤ G.dist s₀ v + nearestSourceRank G S v s₀ := by
        by_contra hlt
        exact hnot ((hB s₀).mpr ⟨hsS, by omega⟩)
      -- Could `s₀` have rank strictly larger than `card (st.sent v)`?
      have hcard_le : (st.sent v).card ≤ nearestSourceRank G S v s₀ := hsent_card s₀ hsS hnot
      by_cases hcard_eq : (st.sent v).card = nearestSourceRank G S v s₀
      · have hd_eq_dist : d = G.dist s₀ v := by omega
        exact ⟨hsS, hd_eq_dist, by omega⟩
      · -- Then there exists a source `s' ∈ S` of rank `(st.sent v).card`, strictly smaller under
        -- `nearestSourceLt G v`, also in `R` with strictly smaller key, contradicting `min'`.
        exfalso
        have hlt_card : (st.sent v).card < S.card :=
          lt_of_lt_of_le (by omega : (st.sent v).card < nearestSourceRank G S v s₀)
            (le_of_lt (nearestSourceRank_lt_card hsS))
        have hmem_range : (st.sent v).card ∈ S.image (nearestSourceRank G S v) := by
          rw [image_nearestSourceRank]
          exact Finset.mem_range.mpr hlt_card
        rcases Finset.mem_image.mp hmem_range with ⟨s', hs'S, hrk'⟩
        have hlt_s's : nearestSourceLt G v s' s₀ := by
          rcases nearestSourceLt_trichotomous G v s' s₀ with h | rfl | h
          · exact h
          · omega
          · have := nearestSourceRank_lt_of_lt hsS h; omega
        have hdist_le' : G.dist s' v ≤ G.dist s₀ v := by
          have h := edist_le_of_nearestSourceLt hlt_s's
          rw [← (hconn s' v).coe_dist_eq_edist, ← (hconn s₀ v).coe_dist_eq_edist] at h
          exact_mod_cast h
        have htau' : G.dist s' v + nearestSourceRank G S v s' ≤ r := by omega
        have hnot' : s' ∉ st.sent v := fun hmem ↦ by
          have hss : insert s' (S.filter fun w ↦ nearestSourceLt G v w s') ⊆ st.sent v := by
            intro w hw
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact hmem
            · rcases Finset.mem_filter.mp hw' with ⟨hwS, hltw⟩
              have htau_s' := ((hB s').mp hmem).2
              have := hmono_tau w hwS s' hs'S (nearestSourceRank_lt_of_lt hwS hltw)
              exact (hB w).mpr ⟨hwS, by omega⟩
          have hcard_ins := Finset.card_le_card hss
          have hnot_in : s' ∉ S.filter fun w ↦ nearestSourceLt G v w s' := by
            simp [nearestSourceLt_irrefl]
          rw [Finset.card_insert_of_notMem hnot_in,
            ← nearestSourceRank_eq_card_filter G S v s'] at hcard_ins
          omega
        obtain ⟨par', hbest'⟩ := hC s' hs'S htau'
        have hs'R : s' ∈ R := Finset.mem_filter.mpr
          ⟨Finset.mem_univ s', hnot', G.dist s' v, par', hbest', by omega⟩
        have hmem_k' : toLex (storedDist st v s', s') ∈ keys :=
          Finset.mem_image.mpr ⟨s', hs'R, rfl⟩
        have hle_min : m ≤ toLex (storedDist st v s', s') := Finset.min'_le keys _ hmem_k'
        rw [← hs₀_eq] at hle_min
        have hsd : storedDist st v s₀ = d := by simp [storedDist, hbest₁]
        have hsd' : storedDist st v s' = G.dist s' v := by simp [storedDist, hbest']
        rw [hsd, hsd'] at hle_min
        rcases Prod.Lex.toLex_le_toLex.mp hle_min with hlt_d | ⟨heq_d, hle_s⟩
        · omega
        · have heq_dist : G.dist s' v = G.dist s₀ v := by omega
          rcases (nearestSourceLt_iff G v s' s₀).mp hlt_s's with hed | ⟨_, hss'⟩
          · rw [← (hconn s' v).coe_dist_eq_edist, ← (hconn s₀ v).coe_dist_eq_edist] at hed
            have : G.dist s' v < G.dist s₀ v := by exact_mod_cast hed
            omega
          · exact not_lt_of_ge hle_s hss'
  · rintro ⟨hsS, rfl, htau⟩
    have hnot : s ∉ st.sent v := fun hmem ↦ by
      have := ((hB s).mp hmem).2; omega
    obtain ⟨par, hbest⟩ := hC s hsS (le_of_eq htau)
    have hcard_eq : (st.sent v).card = nearestSourceRank G S v s := hsent_eq_rank s hsS htau
    have hsR : s ∈ R := Finset.mem_filter.mpr
      ⟨Finset.mem_univ s, hnot, G.dist s v, par, hbest, by omega⟩
    have hne : R.Nonempty := ⟨s, hsR⟩
    rw [dite_eq_left hne]
    set keys := R.image fun s' ↦ toLex (storedDist st v s', s')
    set m := keys.min' (hne.image _)
    have hm_le : m ≤ toLex (storedDist st v s, s) :=
      Finset.min'_le keys _ (Finset.mem_image.mpr ⟨s, hsR, rfl⟩)
    have hle_m : toLex (storedDist st v s, s) ≤ m := by
      refine Finset.le_min' keys _ _ fun k hk ↦ ?_
      rcases Finset.mem_image.mp hk with ⟨s', hs'R, rfl⟩
      rcases (Finset.mem_filter.mp hs'R).2 with ⟨hnot', d', par', hbest', _⟩
      obtain ⟨hs'S, hdist'⟩ := hA s' d' par' hbest'
      have hsd : storedDist st v s = G.dist s v := by simp [storedDist, hbest]
      have hsd' : storedDist st v s' = d' := by simp [storedDist, hbest']
      rw [hsd, hsd']
      by_cases hEq : s = s'
      · subst hEq
        have hd'eq : d' = G.dist s v := by
          rw [hbest] at hbest'
          exact congrArg Prod.fst (Option.some.inj hbest'.symm)
        rw [hd'eq]
      · have hrk_le : nearestSourceRank G S v s < nearestSourceRank G S v s' := by
          have h1 := hsent_card s' hs'S hnot'
          have hne_rk : nearestSourceRank G S v s ≠ nearestSourceRank G S v s' := fun h ↦
            hEq (nearestSourceRank_injOn G S v hsS hs'S h)
          omega
        have hlt : nearestSourceLt G v s s' := by
          rcases nearestSourceLt_trichotomous G v s s' with h | h | h
          · exact h
          · exact absurd h hEq
          · exact absurd (nearestSourceRank_lt_of_lt hs'S h) (not_lt.mpr (le_of_lt hrk_le))
        rcases (nearestSourceLt_iff G v s s').mp hlt with hed | ⟨hed, hss'⟩
        · rw [← (hconn s v).coe_dist_eq_edist, ← (hconn s' v).coe_dist_eq_edist] at hed
          have hdlt : G.dist s v < G.dist s' v := by exact_mod_cast hed
          exact Prod.Lex.toLex_le_toLex.mpr (Or.inl (lt_of_lt_of_le hdlt hdist'))
        · rw [← (hconn s v).coe_dist_eq_edist, ← (hconn s' v).coe_dist_eq_edist] at hed
          have hdeq : G.dist s v = G.dist s' v := Nat.cast_injective hed
          by_cases hlt' : G.dist s v < d'
          · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hlt')
          · exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨by omega, le_of_lt hss'⟩)
    have hm_eq : m = toLex (storedDist st v s, s) := le_antisymm hm_le hle_m
    have hsd : storedDist st v s = G.dist s v := by simp [storedDist, hbest]
    rw [hm_eq, hsd]
    rfl

/-- Master inductive invariant of synchronous CONGEST Lenzen–Peleg pipelined source detection:
after `r` rounds, at every vertex `v`,
1. every stored entry `(d, par)` is a sound upper bound (`s ∈ S`, `G.dist s v ≤ d`, with valid
   predecessor edge when `d > 0`),
2. `sent v = {s ∈ S | G.dist s v + rank(v, s) < r}`,
3. every `s ∈ S` with `G.dist s v + rank(v, s) ≤ r` has exact stored distance `G.dist s v`. -/
theorem lenzenPelegRun_invariant {G : SimpleGraph V} (hconn : G.Connected) (S : Finset V) :
    ∀ r : ℕ,
      (∀ v s d par, (lenzenPelegRun G S r).best v s = some (d, par) →
        s ∈ S ∧ G.dist s v ≤ d ∧
        (d = 0 → v = s ∧ par = none) ∧
        (0 < d → ∃ u, par = some u ∧ G.Adj u v ∧ G.dist s u + 1 ≤ d)) ∧
      (∀ v s, s ∈ (lenzenPelegRun G S r).sent v ↔
        s ∈ S ∧ G.dist s v + nearestSourceRank G S v s < r) ∧
      (∀ v s, s ∈ S → G.dist s v + nearestSourceRank G S v s ≤ r →
        ∃ par, (lenzenPelegRun G S r).best v s = some (G.dist s v, par)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro v s d par hbest
        simp only [lenzenPelegRun, lenzenPelegInit] at hbest
        split_ifs at hbest with h
        · have hpair : (0, (none : Option V)) = (d, par) := Option.some.inj hbest
          have hd0 : d = 0 := (congrArg Prod.fst hpair).symm
          have hp0 : par = none := (congrArg Prod.snd hpair).symm
          subst hd0; subst hp0
          refine ⟨h.2, by rw [h.1, SimpleGraph.dist_self], fun _ ↦ ⟨h.1, rfl⟩,
            fun h0 ↦ absurd h0 (by omega)⟩
      · intro v s
        simp [lenzenPelegRun, lenzenPelegInit]
      · intro v s hs hle
        have hd0 : G.dist s v = 0 := by omega
        have hvs : v = s := ((hconn s v).dist_eq_zero_iff.mp hd0).symm
        refine ⟨none, ?_⟩
        simp [lenzenPelegRun, lenzenPelegInit, hvs, hs]
    | succ m =>
      obtain ⟨hA_m, hB_m, hC_m⟩ := ih m (Nat.lt_succ_self m)
      have hbc_at : ∀ r' ≤ m, ∀ v s d,
          lenzenPelegBroadcast (lenzenPelegRun G S r') r' v = some (s, d) ↔
            s ∈ S ∧ d = G.dist s v ∧ G.dist s v + nearestSourceRank G S v s = r' := by
        intro r' hr' v s d
        obtain ⟨hA', hB', hC'⟩ := ih r' (Nat.lt_succ_of_le hr')
        exact broadcast_of_invariant hconn S (lenzenPelegRun G S r') r' v
          (fun s' d' par' h ↦ ⟨(hA' v s' d' par' h).1, (hA' v s' d' par' h).2.1⟩)
          (hB' v) (hC' v) s d
      have hA_succ : ∀ v s d par, (lenzenPelegRun G S (m + 1)).best v s = some (d, par) →
          s ∈ S ∧ G.dist s v ≤ d ∧
          (d = 0 → v = s ∧ par = none) ∧
          (0 < d → ∃ u, par = some u ∧ G.Adj u v ∧ G.dist s u + 1 ≤ d) := by
        intro v s d par hbest
        simp only [lenzenPelegRun, lenzenPelegStep] at hbest
        have hinc_case : ∀ d₁ par₁, bestIncoming G (lenzenPelegRun G S m) m v s = some (d₁, par₁) →
            d₁ = d → par₁ = par →
            s ∈ S ∧ G.dist s v ≤ d ∧
            (d = 0 → v = s ∧ par = none) ∧
            (0 < d → ∃ u, par = some u ∧ G.Adj u v ∧ G.dist s u + 1 ≤ d) := by
          intro d₁ par₁ hinc hd_eq hp_eq
          subst hd_eq; subst hp_eq
          obtain ⟨u, d₀, hpar_u, hd_u, hadj, hbc⟩ := bestIncoming_sound G _ m v s hinc
          obtain ⟨hsS, hd₀_eq, _⟩ := (hbc_at m le_rfl u s d₀).mp hbc
          have htri : G.dist s v ≤ G.dist s u + 1 := by
            calc G.dist s v ≤ G.dist s u + G.dist u v :=
                  hconn.dist_triangle (u := s) (v := u) (w := v)
              _ = G.dist s u + 1 := by rw [dist_eq_one_iff_adj.mpr hadj]
          refine ⟨hsS, by omega, fun h0 ↦ by omega, fun _ ↦ ⟨u, hpar_u, hadj, by omega⟩⟩
        cases hb : (lenzenPelegRun G S m).best v s with
        | none =>
          rw [hb] at hbest
          exact hinc_case d par hbest rfl rfl
        | some p₀ =>
          rcases p₀ with ⟨d₀, par₀⟩
          rw [hb] at hbest
          cases hinc : bestIncoming G (lenzenPelegRun G S m) m v s with
          | none =>
            rw [hinc] at hbest
            have hp := Option.some.inj hbest
            have hd_eq : d₀ = d := congrArg Prod.fst hp
            have hp_eq : par₀ = par := congrArg Prod.snd hp
            subst hd_eq; subst hp_eq
            exact hA_m v s d₀ par₀ hb
          | some p₁ =>
            rcases p₁ with ⟨d₁, par₁⟩
            rw [hinc] at hbest
            dsimp only at hbest
            split_ifs at hbest with hlt
            · have hp := Option.some.inj hbest
              exact hinc_case d₁ par₁ hinc (congrArg Prod.fst hp) (congrArg Prod.snd hp)
            · have hp := Option.some.inj hbest
              have hd_eq : d₀ = d := congrArg Prod.fst hp
              have hp_eq : par₀ = par := congrArg Prod.snd hp
              subst hd_eq; subst hp_eq
              exact hA_m v s d₀ par₀ hb
      have hB_succ : ∀ v s, s ∈ (lenzenPelegRun G S (m + 1)).sent v ↔
          s ∈ S ∧ G.dist s v + nearestSourceRank G S v s < m + 1 := by
        intro v s
        simp only [lenzenPelegRun, lenzenPelegStep]
        cases hbc : lenzenPelegBroadcast (lenzenPelegRun G S m) m v with
        | none =>
          rw [hB_m v s]
          constructor
          · rintro ⟨hsS, hlt⟩; exact ⟨hsS, by omega⟩
          · rintro ⟨hsS, hlt⟩
            by_cases hEq : G.dist s v + nearestSourceRank G S v s = m
            · exfalso
              have hsome := (hbc_at m le_rfl v s (G.dist s v)).mpr ⟨hsS, rfl, hEq⟩
              rw [hbc] at hsome; cases hsome
            · exact ⟨hsS, by omega⟩
        | some sd =>
          rcases sd with ⟨s₀, d₀⟩
          obtain ⟨hs₀S, _, htau₀⟩ := (hbc_at m le_rfl v s₀ d₀).mp hbc
          simp only [Finset.mem_insert, hB_m v s]
          constructor
          · rintro (rfl | ⟨hsS, hlt⟩)
            · exact ⟨hs₀S, by omega⟩
            · exact ⟨hsS, by omega⟩
          · rintro ⟨hsS, hlt⟩
            by_cases hEq : G.dist s v + nearestSourceRank G S v s = m
            · left
              have hsome := (hbc_at m le_rfl v s (G.dist s v)).mpr ⟨hsS, rfl, hEq⟩
              rw [hbc] at hsome
              exact (congrArg Prod.fst (Option.some.inj hsome)).symm
            · right; exact ⟨hsS, by omega⟩
      have hC_succ : ∀ v s, s ∈ S → G.dist s v + nearestSourceRank G S v s ≤ m + 1 →
          ∃ par, (lenzenPelegRun G S (m + 1)).best v s = some (G.dist s v, par) := by
        intro v s hsS htau
        by_cases hle_m : G.dist s v + nearestSourceRank G S v s ≤ m
        · obtain ⟨par₀, hbest₀⟩ := hC_m v s hsS hle_m
          obtain ⟨d', par', hd'le, hbest'⟩ :=
            lenzenPelegRun_best_mono G S v s (Nat.le_succ m) hbest₀
          have hge := (hA_succ v s d' par' hbest').2.1
          have heq : d' = G.dist s v := le_antisymm hd'le hge
          subst heq
          exact ⟨par', hbest'⟩
        · have htau_eq : G.dist s v + nearestSourceRank G S v s = m + 1 := by omega
          by_cases hvs : v = s
          · exfalso
            subst hvs
            have hd0 : G.dist v v = 0 := SimpleGraph.dist_self
            have hr0 : nearestSourceRank G S v v = 0 := by
              classical
              rw [nearestSourceRank_eq_card_filter]
              have hemp : S.filter (fun u ↦ nearestSourceLt G v u v) = ∅ := by
                ext u
                simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                intro _ hlt
                rcases (nearestSourceLt_iff G v u v).mp hlt with hed | ⟨hed, hlt_uv⟩
                · rw [SimpleGraph.edist_self] at hed; exact not_lt_zero hed
                · rw [SimpleGraph.edist_self] at hed
                  have hu : u = v := edist_eq_zero_iff.mp hed
                  subst hu; exact lt_irrefl _ hlt_uv
              rw [hemp]; rfl
            omega
          · -- `v ≠ s`: pick a shortest-path predecessor `u` of `v` from `s`.
            let p₀ : BFSParents G := Classical.choice (BFSParents.exists_bfsParents G)
            obtain ⟨u, _, hadj, hpred⟩ := p₀.parent_of_reachable_ne s v (hconn s v) hvs
            have hdu : G.dist s u + 1 = G.dist s v := by
              rw [← (hconn s u).coe_dist_eq_edist, ← (hconn s v).coe_dist_eq_edist] at hpred
              exact_mod_cast hpred
            have hrk_le : nearestSourceRank G S u s ≤ nearestSourceRank G S v s :=
              nearestSourceRank_le_of_pred hconn S hadj hdu
            let r' := G.dist s u + nearestSourceRank G S u s
            have hr'_le : r' ≤ m := by omega
            have hbc_u : lenzenPelegBroadcast (lenzenPelegRun G S r') r' u =
                some (s, G.dist s u) :=
              (hbc_at r' hr'_le u s (G.dist s u)).mpr ⟨hsS, rfl, rfl⟩
            obtain ⟨d₁, par₁, hinc₁, hd₁_le⟩ :=
              bestIncoming_le_of_broadcast G (lenzenPelegRun G S r') r' v s u hadj hbc_u
            -- At round `r' + 1`, `(run (r' + 1)).best v s` has distance `≤ d₁ ≤ G.dist s v`.
            have hat_r'1 : ∃ d₂ par₂, d₂ ≤ G.dist s v ∧
                (lenzenPelegRun G S (r' + 1)).best v s = some (d₂, par₂) := by
              simp only [lenzenPelegRun, lenzenPelegStep, hinc₁]
              cases hb' : (lenzenPelegRun G S r').best v s with
              | none => exact ⟨d₁, par₁, by omega, rfl⟩
              | some p₀ =>
                rcases p₀ with ⟨d₀, par₀⟩
                by_cases hlt : d₁ < d₀
                · exact ⟨d₁, par₁, by omega, by simp [hlt]⟩
                · exact ⟨d₀, par₀, by omega, by simp [hlt]⟩
            obtain ⟨d₂, par₂, hd₂_le, hbest₂⟩ := hat_r'1
            obtain ⟨d₃, par₃, hd₃_le, hbest₃⟩ :=
              lenzenPelegRun_best_mono G S v s (show r' + 1 ≤ m + 1 by omega) hbest₂
            have hge := (hA_succ v s d₃ par₃ hbest₃).2.1
            have heq : d₃ = G.dist s v := le_antisymm (le_trans hd₃_le hd₂_le) hge
            subst heq
            exact ⟨par₃, hbest₃⟩
      exact ⟨hA_succ, hB_succ, hC_succ⟩

private lemma ediam_ne_top_of_connected {W : Type*} [Finite W] {G : SimpleGraph W}
    (hconn : G.Connected) : G.ediam ≠ ⊤ := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let M : ℕ := Finset.univ.sup fun pq : W × W ↦ G.dist pq.1 pq.2
  have hle : G.ediam ≤ (M : ℕ∞) := by
    refine iSup_le fun u ↦ iSup_le fun v ↦ ?_
    rw [← (hconn u v).coe_dist_eq_edist]
    exact_mod_cast Finset.le_sup (f := fun pq : W × W ↦ G.dist pq.1 pq.2) (Finset.mem_univ (u, v))
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top M) hle

/-- Complete source detection in `G.diam + S.card` synchronous CONGEST rounds: every vertex `v`
has received and broadcast every `s ∈ S` with its exact distance `G.dist s v` and a valid
shortest-path parent pointer. -/
theorem lenzenPeleg_complete_after_diam_add_card {G : SimpleGraph V} (hconn : G.Connected)
    (S : Finset V) (v : V) :
    (lenzenPelegRun G S (G.diam + S.card)).sent v = S ∧
    ∀ s ∈ S, ∃ par,
      (lenzenPelegRun G S (G.diam + S.card)).best v s = some (G.dist s v, par) ∧
      (v = s → par = none) ∧
      (v ≠ s → ∃ u, par = some u ∧ G.Adj u v ∧ G.dist s u + 1 = G.dist s v) := by
  obtain ⟨hA, hB, hC⟩ := lenzenPelegRun_invariant hconn S (G.diam + S.card)
  constructor
  · ext s
    rw [hB v s]
    constructor
    · exact fun h ↦ h.1
    · intro hsS
      have hdist_le : G.dist s v ≤ G.diam := by
        have h1 : G.edist s v ≤ G.ediam := edist_le_ediam
        have hne : G.ediam ≠ ⊤ := ediam_ne_top_of_connected hconn
        rw [← (hconn s v).coe_dist_eq_edist, ← ENat.natCast_toNat hne] at h1
        exact_mod_cast h1
      have hrk_lt : nearestSourceRank G S v s < S.card := nearestSourceRank_lt_card hsS
      exact ⟨hsS, by omega⟩
  · intro s hsS
    have hdist_le : G.dist s v ≤ G.diam := by
      have h1 : G.edist s v ≤ G.ediam := edist_le_ediam
      have hne : G.ediam ≠ ⊤ := ediam_ne_top_of_connected hconn
      rw [← (hconn s v).coe_dist_eq_edist, ← ENat.natCast_toNat hne] at h1
      exact_mod_cast h1
    have hrk_lt : nearestSourceRank G S v s < S.card := nearestSourceRank_lt_card hsS
    obtain ⟨par, hbest⟩ := hC v s hsS (by omega)
    obtain ⟨_, _, hzero, hpos⟩ := hA v s (G.dist s v) par hbest
    refine ⟨par, hbest, ?_, ?_⟩
    · intro hvs
      have hd0 : G.dist s v = 0 := by rw [hvs, SimpleGraph.dist_self]
      exact (hzero hd0).2
    · intro hne
      have hd_pos : 0 < G.dist s v :=
        Nat.pos_of_ne_zero fun h0 ↦ hne ((hconn s v).dist_eq_zero_iff.mp h0).symm
      obtain ⟨u, hpar_u, hadj, hle⟩ := hpos hd_pos
      have htri : G.dist s v ≤ G.dist s u + 1 := by
        calc G.dist s v ≤ G.dist s u + G.dist u v :=
              hconn.dist_triangle (u := s) (v := u) (w := v)
          _ = G.dist s u + 1 := by rw [dist_eq_one_iff_adj.mpr hadj]
      exact ⟨u, hpar_u, hadj, by omega⟩

/-- Extract a genuine `BFSParents G` agreeing with the CONGEST Lenzen–Peleg parent pointers on
every source `s ∈ S` (and arbitrary BFS parents on `s ∉ S`). -/
noncomputable def lenzenPelegParents {G : SimpleGraph V} (hconn : G.Connected) (S : Finset V) :
    BFSParents G := by
  classical
  let base : BFSParents G := Classical.choice (BFSParents.exists_bfsParents G)
  let st := lenzenPelegRun G S (G.diam + S.card)
  refine
    { parent := fun s v ↦
        if s ∈ S then
          match st.best v s with
          | some (_, par) => par
          | none => none
        else base.parent s v
      parent_self := fun s ↦ by
        by_cases hs : s ∈ S
        · obtain ⟨par, hbest, h0, _⟩ := (lenzenPeleg_complete_after_diam_add_card hconn S s).2 s hs
          simp [st, hs, hbest, h0 rfl]
        · simp [hs, base.parent_self]
      parent_eq_none_of_not_reachable := fun s v hnr ↦ absurd (hconn s v) hnr
      parent_of_reachable_ne := fun s v _ hne ↦ by
        by_cases hs : s ∈ S
        · obtain ⟨par, hbest, _, hpos⟩ :=
            (lenzenPeleg_complete_after_diam_add_card hconn S v).2 s hs
          obtain ⟨u, hpar_u, hadj, hdist⟩ := hpos hne
          refine ⟨u, ?_, hadj, ?_⟩
          · simp [st, hs, hbest, hpar_u]
          · rw [← (hconn s u).coe_dist_eq_edist, ← (hconn s v).coe_dist_eq_edist]
            exact_mod_cast hdist
        · obtain ⟨u, hpar, hadj, hdist⟩ := base.parent_of_reachable_ne s v (hconn s v) hne
          exact ⟨u, by simp [hs, hpar], hadj, hdist⟩ }

omit [Fintype V] [LinearOrder V] in
/-- Synchronous CONGEST global minimum aggregation: in each round every vertex broadcasts its
current `ℕ∞` value to all neighbors and updates to the minimum of its own and received values. -/
noncomputable def minAggRun (G : SimpleGraph V) (init : V → ℕ∞) : ℕ → V → ℕ∞
  | 0 => init
  | r + 1 => fun v ↦
      min (minAggRun G init r v) (⨅ (u : V) (_ : G.Adj u v), minAggRun G init r u)

omit [Fintype V] [LinearOrder V] in
lemma minAggRun_le_of_dist_le {G : SimpleGraph V} (init : V → ℕ∞) :
    ∀ r u v, G.Reachable u v → G.dist u v ≤ r → minAggRun G init r v ≤ init u := by
  intro r
  induction r with
  | zero =>
    intro u v hreach hd
    have hEq : u = v := hreach.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hd)
    subst hEq
    exact le_rfl
  | succ m ih =>
    intro u v hreach hd
    by_cases hle : G.dist u v ≤ m
    · exact le_trans (min_le_left _ _) (ih u v hreach hle)
    · have hne : v ≠ u := by
        rintro rfl
        rw [SimpleGraph.dist_self] at hle; omega
      let p₀ : BFSParents G := Classical.choice (BFSParents.exists_bfsParents G)
      obtain ⟨w, _, hadj, hpred⟩ := p₀.parent_of_reachable_ne u v hreach hne
      have hruw : G.Reachable u w := hreach.trans hadj.symm.reachable
      have hdw : G.dist u w + 1 = G.dist u v := by
        rw [← hruw.coe_dist_eq_edist, ← hreach.coe_dist_eq_edist] at hpred
        exact_mod_cast hpred
      have hstep : minAggRun G init (m + 1) v ≤ minAggRun G init m w :=
        le_trans (min_le_right _ _) (iInf_le_of_le w (iInf_le_of_le hadj le_rfl))
      exact le_trans hstep (ih u w hruw (by omega))

omit [Fintype V] [LinearOrder V] in
lemma le_minAggRun {G : SimpleGraph V} (init : V → ℕ∞) :
    ∀ r v, (⨅ u, init u) ≤ minAggRun G init r v := by
  intro r
  induction r with
  | zero => intro v; exact iInf_le init v
  | succ m ih =>
    intro v
    simp only [minAggRun]
    exact le_min (ih v) (le_iInf fun u ↦ le_iInf fun _ ↦ ih u)

omit [Fintype V] [LinearOrder V] in
/-- After `G.diam` rounds of synchronous CONGEST minimum aggregation, every vertex holds the exact
global minimum `⨅ u, init u`. -/
theorem minAggRun_diam [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (init : V → ℕ∞)
    (v : V) :
    minAggRun G init G.diam v = ⨅ u, init u := by
  refine le_antisymm ?_ (le_minAggRun init G.diam v)
  refine le_iInf fun u ↦ ?_
  have hdist_le : G.dist u v ≤ G.diam := by
    have h1 : G.edist u v ≤ G.ediam := edist_le_ediam
    have hne : G.ediam ≠ ⊤ := ediam_ne_top_of_connected hconn
    rw [← (hconn u v).coe_dist_eq_edist, ← ENat.natCast_toNat hne] at h1
    exact_mod_cast h1
  exact minAggRun_le_of_dist_le init G.diam u v (hconn u v) hdist_le

/-- Local edge-witness minimum computed at vertex `v` after `G.diam + S.card` rounds of Lenzen–Peleg
complete source detection followed by `S.card` rounds of neighbor table exchange (one `(s, d, par)`
record per edge per round). -/
noncomputable def congestLocalMin {G : SimpleGraph V} (hconn : G.Connected)
    (S : Finset V) (v : V) : ℕ∞ :=
  let p := lenzenPelegParents hconn S
  ⨅ (w : V) (_ : G.Adj v w) (s : V)
    (_ : s ∈ S) (_ : p.parent s v ≠ some w) (_ : p.parent s w ≠ some v),
    G.edist s v + G.edist s w + 1

/-- End-to-end synchronous CONGEST girth estimate at vertex `v` after `2 * G.diam + 2 * S.card`
rounds (`G.diam + S.card` detection + `S.card` table exchange + `G.diam` min-aggregation). -/
noncomputable def congestGirthEstimate {G : SimpleGraph V} (hconn : G.Connected)
    (S : Finset V) (v : V) : ℕ∞ :=
  minAggRun G (congestLocalMin hconn S) G.diam v

omit [Fintype V] [LinearOrder V] in
/-- Exact total round count of `congestGirthEstimate`: `2 * G.diam + 2 * S.card` CONGEST rounds. -/
noncomputable def congestGirthRounds (G : SimpleGraph V) (q : ℕ) : ℕ :=
  2 * G.diam + 2 * q

/-- Every vertex's CONGEST output `congestGirthEstimate hconn S v` equals the exact deterministic
estimator `estimate G (lenzenPelegParents hconn S) S S.card`. -/
theorem congestGirthEstimate_eq_estimate {G : SimpleGraph V} (hconn : G.Connected)
    (S : Finset V) (v : V) :
    congestGirthEstimate hconn S v = estimate G (lenzenPelegParents hconn S) S S.card := by
  unfold congestGirthEstimate
  rw [minAggRun_diam hconn]
  let p := lenzenPelegParents hconn S
  have hret_all : ∀ u s, s ∈ nearestSources G S S.card u ↔ s ∈ S := by
    intro u s
    rw [mem_nearestSources_iff]
    exact ⟨fun h ↦ h.1, fun hs ↦ ⟨hs, nearestSourceRank_lt_card hs⟩⟩
  refine le_antisymm ?_ ?_
  · by_cases htop : estimate G p S S.card = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨s, x, y, hw, hval⟩ := exists_isWitnessEdge_of_estimate_ne_top htop
      rw [hval]
      refine le_trans (iInf_le (f := congestLocalMin hconn S) x) ?_
      unfold congestLocalMin
      refine iInf_le_of_le y (iInf_le_of_le hw.adj ?_)
      refine iInf_le_of_le s (iInf_le_of_le ((hret_all x s).mp hw.retLeft) ?_)
      exact iInf_le_of_le hw.notParentLeft (iInf_le_of_le hw.notParentRight le_rfl)
  · refine le_iInf fun x ↦ ?_
    unfold congestLocalMin
    refine le_iInf fun y ↦ le_iInf fun hadj ↦ le_iInf fun s ↦ le_iInf fun hs ↦
      le_iInf fun hpx ↦ le_iInf fun hpy ↦ ?_
    have hw : IsWitnessEdge G p S S.card s x y :=
      ⟨hadj, (hret_all x s).mpr hs, (hret_all y s).mpr hs, hconn s x, hconn s y, hpx, hpy⟩
    exact estimate_le_of_isWitnessEdge hw

end CongestDetection

/-! ### Proposition 2 (`prop:promise`): Contextual exact-girth bound under a girth promise -/

section GirthPromise

private lemma egirth_eq_top_of_card_lt {V : Type*} [Fintype V] {G : SimpleGraph V} {h : ℕ}
    (hlt : Fintype.card V < h) (hprom : (h : ℕ∞) ≤ G.egirth) :
    G.egirth = ⊤ := by
  by_contra hne
  have hnot : ¬ G.IsAcyclic := fun hacyc ↦ hne (G.egirth_eq_top.mpr hacyc)
  obtain ⟨v, c, hc, hlen⟩ := G.exists_egirth_eq_length.mpr hnot
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hlen_le : c.length ≤ Fintype.card V := by
    have h1 := hnd.length_le_card
    rw [List.length_tail, Walk.length_support] at h1
    omega
  rw [hlen] at hprom
  have hle_nat : h ≤ c.length := by exact_mod_cast hprom
  omega

/-- Sample size `q` for constant-probability (`≥ 2/3`) exact girth under girth promise `g ≥ h`:
`0` when `n < h` (necessarily acyclic), otherwise `min n ⌈2 n / h⌉₊`. -/
noncomputable def promiseSampleSizeConst (n h : ℕ) : ℕ :=
  if n < h then 0 else min n ⌈(2 : ℝ) * (n : ℝ) / (h : ℝ)⌉₊

lemma promiseSampleSizeConst_le (n h : ℕ) : promiseSampleSizeConst n h ≤ n := by
  unfold promiseSampleSizeConst
  split_ifs
  · exact Nat.zero_le n
  · exact min_le_left _ _

/-- Sample size `q` for high-probability (`≥ 1 - n^{-c₀}`) exact girth under girth promise `g ≥ h`:
`0` when `n < h` (necessarily acyclic), otherwise `min n ⌈c₀ n log n / h⌉₊`. -/
noncomputable def promiseSampleSizeHigh (c₀ : ℝ) (n h : ℕ) : ℕ :=
  if n < h then 0 else min n ⌈c₀ * (n : ℝ) * Real.log (n : ℝ) / (h : ℝ)⌉₊

lemma promiseSampleSizeHigh_le (c₀ : ℝ) (n h : ℕ) : promiseSampleSizeHigh c₀ n h ≤ n := by
  unfold promiseSampleSizeHigh
  split_ifs
  · exact Nat.zero_le n
  · exact min_le_left _ _

private lemma exact_of_hits_shortest_cycle {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (hconn : G.Connected) {q : ℕ}
    (hprom : ∀ (S : Finset V) (C : Finset V), S.card = q → ¬ Disjoint S C →
      (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ (c.length : ℕ∞) = G.egirth ∧
        ∀ v, v ∈ C ↔ v ∈ c.support) →
      ∀ v, congestGirthEstimate hconn S v = G.egirth)
    (hcyc : G.egirth ≠ ⊤) :
    ∃ C : Finset V, (C.card : ℕ∞) = G.egirth ∧
      ∀ S ∈ (Finset.univ : Finset V).powersetCard q, ¬ Disjoint S C →
        ∀ v, congestGirthEstimate hconn S v = G.egirth := by
  classical
  have hnot : ¬ G.IsAcyclic := fun hacyc ↦ hcyc (G.egirth_eq_top.mpr hacyc)
  obtain ⟨u, c, hc, hlen⟩ := G.exists_egirth_eq_length.mpr hnot
  let C : Finset V := c.support.toFinset
  have hC_card : C.card = c.length := by
    have hnd : c.support.tail.Nodup := hc.support_nodup
    have hlen_tail : c.support.tail.length = c.length := by
      rw [List.length_tail, Walk.length_support]; omega
    have h3 : 3 ≤ c.length := hc.three_le_length
    have hmem_head : u ∈ c.support.tail := by
      have hlt : c.length - 1 < c.support.tail.length := by omega
      have hget : c.support.tail[c.length - 1]'hlt = u := by
        rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem _ (by omega)]
        have hsub : c.length - 1 + 1 = c.length := by omega
        rw [hsub, Walk.getVert_length]
      have hmem := List.getElem_mem hlt
      rwa [hget] at hmem
    have hEq : c.support.toFinset = c.support.tail.toFinset := by
      ext x
      simp only [List.mem_toFinset]
      have hcons : c.support = u :: c.support.tail := by
        simp
      rw [hcons, List.mem_cons]
      exact ⟨fun hx ↦ hx.elim (fun h ↦ h ▸ hmem_head) id, Or.inr⟩
    rw [show C = c.support.toFinset from rfl, hEq, List.toFinset_card_of_nodup hnd, hlen_tail]
  refine ⟨C, ?_, fun S hS hnd v ↦ ?_⟩
  · rw [hC_card, hlen]
  · exact hprom S C (Finset.mem_powersetCard.mp hS).2 hnd
      ⟨u, c, hc, hlen.symm, fun x ↦ by simp [C]⟩ v

/-- **Proposition 2 (`prop:promise`)**, constant-probability part: on any connected graph `G` with
girth promise `G.egirth ≥ h` (`h ≥ 1`), uniform sampling of `q = promiseSampleSizeConst |V| h`
sources followed by our synchronous CONGEST protocol `congestGirthEstimate` computes `G.egirth`
exactly at every vertex with probability at least `2 / 3` in at most `6 (|V| / h + D(G))`
CONGEST rounds. -/
theorem girth_promise_constant_prob {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    {G : SimpleGraph V} (hconn : G.Connected) {h : ℕ} (hh : 1 ≤ h)
    (hprom : (h : ℕ∞) ≤ G.egirth) :
    let q := promiseSampleSizeConst (Fintype.card V) h
    let hq := promiseSampleSizeConst_le (Fintype.card V) h
    ((congestGirthRounds G q : ℝ) ≤
      6 * ((Fintype.card V : ℝ) / (h : ℝ) + (G.diam : ℝ))) ∧
    (2 : ℝ) / 3 ≤
      ((uniformSubsetPMF V q hq).toOuterMeasure
        {S : Finset V | ∀ v, congestGirthEstimate hconn S v = G.egirth}).toReal := by
  classical
  intro q hq
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr inferInstance
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hV
  -- Part 1: Round bound `2 * D + 2 * q ≤ 6 * (n / h + D)`.
  have hrounds : (congestGirthRounds G q : ℝ) ≤
      6 * ((Fintype.card V : ℝ) / (h : ℝ) + (G.diam : ℝ)) := by
    unfold congestGirthRounds
    push_cast
    by_cases hlt : Fintype.card V < h
    · have hq0 : q = 0 := by simp [q, promiseSampleSizeConst, hlt]
      rw [hq0, Nat.cast_zero, mul_zero, add_zero]
      have hdiv_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) / (h : ℝ) := by positivity
      have hD_nn : (0 : ℝ) ≤ (G.diam : ℝ) := by positivity
      linarith
    · have hge : h ≤ Fintype.card V := Nat.le_of_not_lt hlt
      have hratio_ge1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) / (h : ℝ) :=
        (one_le_div hh_pos).mpr (by exact_mod_cast hge)
      have hq_le : (q : ℝ) ≤ ⌈(2 : ℝ) * (Fintype.card V : ℝ) / (h : ℝ)⌉₊ := by
        have h1 : q ≤ ⌈(2 : ℝ) * (Fintype.card V : ℝ) / (h : ℝ)⌉₊ := by
          simp only [q, promiseSampleSizeConst, hlt, ↓reduceIte]
          exact min_le_right _ _
        exact_mod_cast h1
      have hceil_lt : (⌈(2 : ℝ) * (Fintype.card V : ℝ) / (h : ℝ)⌉₊ : ℝ) <
          2 * (Fintype.card V : ℝ) / (h : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2mul : 2 * (Fintype.card V : ℝ) / (h : ℝ) = 2 * ((Fintype.card V : ℝ) / (h : ℝ)) := by
        ring
      have hD_nn : (0 : ℝ) ≤ (G.diam : ℝ) := by positivity
      linarith
  refine ⟨hrounds, ?_⟩
  -- Part 2: Exactness probability `≥ 2 / 3`.
  by_cases hacyc : G.egirth = ⊤
  · -- Acyclic graph: estimator always returns `≥ G.egirth = ⊤`, hence `= ⊤` with probability 1.
    have hall : {S : Finset V | ∀ v, congestGirthEstimate hconn S v = G.egirth} = Set.univ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro v
      rw [congestGirthEstimate_eq_estimate, hacyc]
      exact top_le_iff.mp (hacyc ▸ egirth_le_estimate G (lenzenPelegParents hconn S) S S.card)
    rw [hall, ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.univ,
      MeasureTheory.measure_univ]
    norm_num
  · -- Cyclic graph: `h ≤ g ≤ n`, so `¬ (n < h)`.
    have hnot_lt : ¬ Fintype.card V < h := fun hlt ↦ hacyc (egirth_eq_top_of_card_lt hlt hprom)
    have hhit_exact : ∀ (S : Finset V) (C : Finset V), S.card = q → ¬ Disjoint S C →
        (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ (c.length : ℕ∞) = G.egirth ∧
          ∀ v, v ∈ C ↔ v ∈ c.support) →
        ∀ v, congestGirthEstimate hconn S v = G.egirth := by
      rintro S C _ hnd ⟨u, c, hc, hlen, hCiff⟩ v
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨s, hsS, hsC⟩
      have hs_supp : s ∈ c.support := (hCiff s).mp hsC
      rw [congestGirthEstimate_eq_estimate]
      refine estimate_eq_egirth_of_mem_shortest_cycle (lenzenPelegParents hconn S)
        (hc.rotate hs_supp) (by rw [Walk.length_rotate]; exact hlen) ?_
      intro w _
      exact mem_nearestSources_iff.mpr ⟨hsS, nearestSourceRank_lt_card hsS⟩
    obtain ⟨C, hC_egirth, hC_exact⟩ := exact_of_hits_shortest_cycle hconn hhit_exact hacyc
    have hC_ge : h ≤ C.card := by
      rw [← hC_egirth] at hprom
      exact_mod_cast hprom
    -- Check if `q = |V|` (deterministic hit) or `q < |V|` (hypergeometric bound `≤ e^{-2} ≤ 1/3`).
    by_cases hq_full : q = Fintype.card V
    · have hC_ne : C.Nonempty := by
        rw [← Finset.card_pos]; omega
      have hall : ∀ S ∈ (Finset.univ : Finset V).powersetCard q,
          ∀ v, congestGirthEstimate hconn S v = G.egirth := by
        intro S hS v
        have hSu : S = Finset.univ := Finset.eq_univ_of_card S
          ((Finset.mem_powersetCard.mp hS).2.trans hq_full)
        refine hC_exact S hS ?_ v
        rw [hSu, Finset.not_disjoint_iff]
        rcases hC_ne with ⟨c₀, hc₀⟩
        exact ⟨c₀, Finset.mem_univ c₀, hc₀⟩
      rw [uniformSubsetPMF_toOuterMeasure_toReal hq]
      have hfilt : ((Finset.univ : Finset V).powersetCard q).filter
          (· ∈ {S : Finset V | ∀ v, congestGirthEstimate hconn S v = G.egirth}) =
          (Finset.univ : Finset V).powersetCard q := by
        ext S
        simp only [Finset.mem_filter, Set.mem_ofPred_eq, and_iff_left_iff_imp]
        exact hall S
      rw [hfilt, Finset.card_powersetCard, Finset.card_univ]
      have hch_pos : (0 : ℝ) < ((Fintype.card V).choose q : ℝ) := by
        exact_mod_cast Nat.choose_pos hq
      rw [div_self hch_pos.ne']
      norm_num
    · have hq_ge : (2 : ℝ) * (Fintype.card V : ℝ) / (h : ℝ) ≤ (q : ℝ) := by
        have hmin : q = ⌈(2 : ℝ) * (Fintype.card V : ℝ) / (h : ℝ)⌉₊ := by
          have hdef : q = min (Fintype.card V) ⌈(2 : ℝ) * (Fintype.card V : ℝ) / (h : ℝ)⌉₊ := by
            simp [q, promiseSampleSizeConst, hnot_lt]
          omega
        rw [hmin]
        exact Nat.le_ceil _
      have hmiss := hypergeometric_miss_prob_le_exp hV C hq
      have hexp_le : Real.exp (-((q : ℝ) * (C.card : ℝ) / (Fintype.card V : ℝ))) ≤ 1 / 3 := by
        have h2le : (2 : ℝ) ≤ (q : ℝ) * (C.card : ℝ) / (Fintype.card V : ℝ) := by
          have hCh : (h : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hC_ge
          have hmul : (2 : ℝ) * (Fintype.card V : ℝ) ≤ (q : ℝ) * (C.card : ℝ) := by
            have h1 := (div_le_iff₀ hh_pos).mp hq_ge
            have h2 := mul_le_mul_of_nonneg_left hCh (Nat.cast_nonneg q)
            linarith
          exact (le_div_iff₀ hn_pos).mpr hmul
        have h3 : (3 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (2 : ℝ)
          linarith
        calc Real.exp (-((q : ℝ) * (C.card : ℝ) / (Fintype.card V : ℝ)))
            ≤ Real.exp (-2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp 2)⁻¹ := Real.exp_neg 2
          _ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3
          _ = 1 / 3 := by norm_num
      -- Complement bound: `Pr[exact] ≥ 1 - Pr[Disjoint S C] ≥ 2 / 3`.
      have hcompl : 1 - ((uniformSubsetPMF V q hq).toOuterMeasure
            {S : Finset V | Disjoint S C}).toReal ≤
          ((uniformSubsetPMF V q hq).toOuterMeasure
            {S : Finset V | ∀ v, congestGirthEstimate hconn S v = G.egirth}).toReal := by
        rw [uniformSubsetPMF_toOuterMeasure_toReal hq, uniformSubsetPMF_toOuterMeasure_toReal hq]
        set P := (Finset.univ : Finset V).powersetCard q
        have hch_pos : (0 : ℝ) < ((Fintype.card V).choose q : ℝ) := by
          exact_mod_cast Nat.choose_pos hq
        have hPcard : P.card = (Fintype.card V).choose q := by
          rw [Finset.card_powersetCard, Finset.card_univ]
        have hsub : P.filter (fun S ↦ ¬ Disjoint S C) ⊆
            P.filter (· ∈ {S : Finset V | ∀ v, congestGirthEstimate hconn S v = G.egirth}) := by
          intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSP, hnd⟩
          exact Finset.mem_filter.mpr ⟨hSP, hC_exact S hSP hnd⟩
        have hpart := Finset.card_filter_add_card_filter_not (s := P) (p := fun S ↦ Disjoint S C)
        have hle_card : (P.filter (fun S ↦ ¬ Disjoint S C)).card ≤
            (P.filter (· ∈ {S : Finset V | ∀ v, congestGirthEstimate hconn S v = G.egirth})).card :=
          Finset.card_le_card hsub
        have hreal : ((Fintype.card V).choose q : ℝ) -
              ((P.filter (fun S ↦ Disjoint S C)).card : ℝ) ≤
            ((P.filter (· ∈ {S : Finset V |
              ∀ v, congestGirthEstimate hconn S v = G.egirth})).card : ℝ) := by
          have h1 : ((P.filter (fun S ↦ Disjoint S C)).card : ℝ) +
              ((P.filter (fun S ↦ ¬ Disjoint S C)).card : ℝ) = ((Fintype.card V).choose q : ℝ) := by
            rw [← hPcard]; exact_mod_cast hpart
          have h2 : ((P.filter (fun S ↦ ¬ Disjoint S C)).card : ℝ) ≤
              ((P.filter (· ∈ {S : Finset V |
                ∀ v, congestGirthEstimate hconn S v = G.egirth})).card : ℝ) := by
            exact_mod_cast hle_card
          linarith
        have hdiv := div_le_div_of_nonneg_right hreal hch_pos.le
        rw [sub_div, div_self hch_pos.ne'] at hdiv
        simpa [P] using hdiv
      linarith

/-- **Proposition 2 (`prop:promise`)**, high-probability part: for any `c₀ > 0` and connected graph
`G` on `n ≥ 2` vertices with girth promise `G.egirth ≥ h` (`h ≥ 1`), uniform sampling of
`q = promiseSampleSizeHigh c₀ n h` sources followed by our synchronous CONGEST protocol
`congestGirthEstimate` computes `G.egirth` exactly at every vertex with probability at least
`1 - n^{-c₀}` in at most `(2 c₀ + 2 / log 2) (n log n / h) + 2 D(G)` CONGEST rounds
(`\widetilde O(n / h + D)`). -/
theorem girth_promise_high_prob {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (hconn : G.Connected) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hV2 : 2 ≤ Fintype.card V) {h : ℕ} (hh : 1 ≤ h)
    (hprom : (h : ℕ∞) ≤ G.egirth) :
    let q := promiseSampleSizeHigh c₀ (Fintype.card V) h
    let hq := promiseSampleSizeHigh_le c₀ (Fintype.card V) h
    ((congestGirthRounds G q : ℝ) ≤
      (2 * c₀ + 2 / Real.log 2) *
        ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / (h : ℝ)) +
      2 * (G.diam : ℝ)) ∧
    1 - (Fintype.card V : ℝ) ^ (-c₀) ≤
      ((uniformSubsetPMF V q hq).toOuterMeasure
        {S : Finset V | ∀ v, congestGirthEstimate hconn S v = G.egirth}).toReal := by
  classical
  intro q hq
  have hV : 1 ≤ Fintype.card V := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hV
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_ge : Real.log 2 ≤ Real.log (Fintype.card V : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hV2)
  have hlogn_pos : (0 : ℝ) < Real.log (Fintype.card V : ℝ) := lt_of_lt_of_le hlog2 hlogn_ge
  -- Part 1: Round bound `2 * D + 2 * q ≤ (2 c₀ + 2 / log 2) (n log n / h) + 2 D`.
  have hrounds : (congestGirthRounds G q : ℝ) ≤
      (2 * c₀ + 2 / Real.log 2) *
        ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / (h : ℝ)) +
      2 * (G.diam : ℝ) := by
    unfold congestGirthRounds
    push_cast
    by_cases hlt : Fintype.card V < h
    · have hq0 : q = 0 := by simp [q, promiseSampleSizeHigh, hlt]
      rw [hq0, Nat.cast_zero, mul_zero, add_zero]
      have hterm_nn : (0 : ℝ) ≤ (2 * c₀ + 2 / Real.log 2) *
          ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / (h : ℝ)) := by positivity
      linarith
    · have hge : h ≤ Fintype.card V := Nat.le_of_not_lt hlt
      have hratio_ge1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) / (h : ℝ) :=
        (one_le_div hh_pos).mpr (by exact_mod_cast hge)
      have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) *
          ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / (h : ℝ)) := by
        have hlog_div : (1 : ℝ) ≤ Real.log (Fintype.card V : ℝ) / Real.log 2 :=
          (one_le_div hlog2).mpr hlogn_ge
        have hmul := mul_le_mul hratio_ge1 hlog_div (by positivity) (by positivity)
        have heq : (Fintype.card V : ℝ) / (h : ℝ) *
            (Real.log (Fintype.card V : ℝ) / Real.log 2) =
            (1 / Real.log 2) *
              ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / (h : ℝ)) := by ring
        linarith
      have hq_le : (q : ℝ) ≤
          ⌈c₀ * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / (h : ℝ)⌉₊ := by
        have h1 : q ≤ ⌈c₀ * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / (h : ℝ)⌉₊ := by
          simp only [q, promiseSampleSizeHigh, hlt, ↓reduceIte]
          exact min_le_right _ _
        exact_mod_cast h1
      have hceil_lt :
          (⌈c₀ * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / (h : ℝ)⌉₊ : ℝ) <
          c₀ * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / (h : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hrew : (2 * c₀ + 2 / Real.log 2) *
            ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / (h : ℝ)) =
          2 * (c₀ * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / (h : ℝ)) +
          2 * ((1 / Real.log 2) *
            ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / (h : ℝ))) := by ring
      linarith
  refine ⟨hrounds, ?_⟩
  -- Part 2: High-probability exactness `≥ 1 - n^{-c₀}`.
  by_cases hacyc : G.egirth = ⊤
  · have hall : {S : Finset V | ∀ v, congestGirthEstimate hconn S v = G.egirth} = Set.univ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro v
      rw [congestGirthEstimate_eq_estimate, hacyc]
      exact top_le_iff.mp (hacyc ▸ egirth_le_estimate G (lenzenPelegParents hconn S) S S.card)
    rw [hall, ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.univ,
      MeasureTheory.measure_univ]
    have hpow_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ (-c₀) := Real.rpow_nonneg hn_pos.le _
    simp only [ENNReal.toReal_one]
    linarith
  · have hnot_lt : ¬ Fintype.card V < h := fun hlt ↦ hacyc (egirth_eq_top_of_card_lt hlt hprom)
    have hhit_exact : ∀ (S : Finset V) (C : Finset V), S.card = q → ¬ Disjoint S C →
        (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ (c.length : ℕ∞) = G.egirth ∧
          ∀ v, v ∈ C ↔ v ∈ c.support) →
        ∀ v, congestGirthEstimate hconn S v = G.egirth := by
      rintro S C _ hnd ⟨u, c, hc, hlen, hCiff⟩ v
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨s, hsS, hsC⟩
      have hs_supp : s ∈ c.support := (hCiff s).mp hsC
      rw [congestGirthEstimate_eq_estimate]
      refine estimate_eq_egirth_of_mem_shortest_cycle (lenzenPelegParents hconn S)
        (hc.rotate hs_supp) (by rw [Walk.length_rotate]; exact hlen) ?_
      intro w _
      exact mem_nearestSources_iff.mpr ⟨hsS, nearestSourceRank_lt_card hsS⟩
    obtain ⟨C, hC_egirth, hC_exact⟩ := exact_of_hits_shortest_cycle hconn hhit_exact hacyc
    have hC_ge : h ≤ C.card := by
      rw [← hC_egirth] at hprom
      exact_mod_cast hprom
    by_cases hq_full : q = Fintype.card V
    · have hC_ne : C.Nonempty := by rw [← Finset.card_pos]; omega
      have hall : ∀ S ∈ (Finset.univ : Finset V).powersetCard q,
          ∀ v, congestGirthEstimate hconn S v = G.egirth := by
        intro S hS v
        have hSu : S = Finset.univ := Finset.eq_univ_of_card S
          ((Finset.mem_powersetCard.mp hS).2.trans hq_full)
        refine hC_exact S hS ?_ v
        rw [hSu, Finset.not_disjoint_iff]
        rcases hC_ne with ⟨c₀', hc₀'⟩
        exact ⟨c₀', Finset.mem_univ c₀', hc₀'⟩
      rw [uniformSubsetPMF_toOuterMeasure_toReal hq]
      have hfilt : ((Finset.univ : Finset V).powersetCard q).filter
          (· ∈ {S : Finset V | ∀ v, congestGirthEstimate hconn S v = G.egirth}) =
          (Finset.univ : Finset V).powersetCard q := by
        ext S
        simp only [Finset.mem_filter, Set.mem_ofPred_eq, and_iff_left_iff_imp]
        exact hall S
      rw [hfilt, Finset.card_powersetCard, Finset.card_univ]
      have hch_pos : (0 : ℝ) < ((Fintype.card V).choose q : ℝ) := by
        exact_mod_cast Nat.choose_pos hq
      rw [div_self hch_pos.ne']
      have hpow_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ (-c₀) := Real.rpow_nonneg hn_pos.le _
      linarith
    · have hq_ge : c₀ * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / (h : ℝ) ≤
          (q : ℝ) := by
        have hmin : q = ⌈c₀ * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / (h : ℝ)⌉₊ := by
          have hdef : q = min (Fintype.card V)
              ⌈c₀ * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / (h : ℝ)⌉₊ := by
            simp [q, promiseSampleSizeHigh, hnot_lt]
          omega
        rw [hmin]
        exact Nat.le_ceil _
      have hmiss := hypergeometric_miss_prob_le_exp hV C hq
      have hexp_le : Real.exp (-((q : ℝ) * (C.card : ℝ) / (Fintype.card V : ℝ))) ≤
          (Fintype.card V : ℝ) ^ (-c₀) := by
        have hge_log : c₀ * Real.log (Fintype.card V : ℝ) ≤
            (q : ℝ) * (C.card : ℝ) / (Fintype.card V : ℝ) := by
          have hCh : (h : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hC_ge
          have h1 := (div_le_iff₀ hh_pos).mp hq_ge
          have h2 := mul_le_mul_of_nonneg_left hCh (Nat.cast_nonneg q)
          have hmul : c₀ * Real.log (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ≤
              (q : ℝ) * (C.card : ℝ) := by linarith
          exact (le_div_iff₀ hn_pos).mpr hmul
        calc Real.exp (-((q : ℝ) * (C.card : ℝ) / (Fintype.card V : ℝ)))
            ≤ Real.exp (-(c₀ * Real.log (Fintype.card V : ℝ))) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (Real.log (Fintype.card V : ℝ) * (-c₀)) := by congr 1; ring
          _ = (Fintype.card V : ℝ) ^ (-c₀) := (Real.rpow_def_of_pos hn_pos (-c₀)).symm
      have hcompl : 1 - ((uniformSubsetPMF V q hq).toOuterMeasure
            {S : Finset V | Disjoint S C}).toReal ≤
          ((uniformSubsetPMF V q hq).toOuterMeasure
            {S : Finset V | ∀ v, congestGirthEstimate hconn S v = G.egirth}).toReal := by
        rw [uniformSubsetPMF_toOuterMeasure_toReal hq, uniformSubsetPMF_toOuterMeasure_toReal hq]
        set P := (Finset.univ : Finset V).powersetCard q
        have hch_pos : (0 : ℝ) < ((Fintype.card V).choose q : ℝ) := by
          exact_mod_cast Nat.choose_pos hq
        have hPcard : P.card = (Fintype.card V).choose q := by
          rw [Finset.card_powersetCard, Finset.card_univ]
        have hsub : P.filter (fun S ↦ ¬ Disjoint S C) ⊆
            P.filter (· ∈ {S : Finset V | ∀ v, congestGirthEstimate hconn S v = G.egirth}) := by
          intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSP, hnd⟩
          exact Finset.mem_filter.mpr ⟨hSP, hC_exact S hSP hnd⟩
        have hpart := Finset.card_filter_add_card_filter_not (s := P) (p := fun S ↦ Disjoint S C)
        have hle_card : (P.filter (fun S ↦ ¬ Disjoint S C)).card ≤
            (P.filter (· ∈ {S : Finset V | ∀ v, congestGirthEstimate hconn S v = G.egirth})).card :=
          Finset.card_le_card hsub
        have hreal : ((Fintype.card V).choose q : ℝ) -
              ((P.filter (fun S ↦ Disjoint S C)).card : ℝ) ≤
            ((P.filter (· ∈ {S : Finset V |
              ∀ v, congestGirthEstimate hconn S v = G.egirth})).card : ℝ) := by
          have h1 : ((P.filter (fun S ↦ Disjoint S C)).card : ℝ) +
              ((P.filter (fun S ↦ ¬ Disjoint S C)).card : ℝ) = ((Fintype.card V).choose q : ℝ) := by
            rw [← hPcard]; exact_mod_cast hpart
          have h2 : ((P.filter (fun S ↦ ¬ Disjoint S C)).card : ℝ) ≤
              ((P.filter (· ∈ {S : Finset V |
                ∀ v, congestGirthEstimate hconn S v = G.egirth})).card : ℝ) := by
            exact_mod_cast hle_card
          linarith
        have hdiv := div_le_div_of_nonneg_right hreal hch_pos.le
        rw [sub_div, div_self hch_pos.ne'] at hdiv
        simpa [P] using hdiv
      linarith

end GirthPromise

end Papers.arxiv_2608_17358

end
