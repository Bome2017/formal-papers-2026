module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Bienkowski, Julien Dallot, Dominik
   Danelski, Maciej Pacut, Stefan Schmid, "Competitive Transaction Admission in PCNs: Online
   Knapsack with Positive and Negative Items", arXiv:2604.08205,
   https://arxiv.org/abs/2604.08205. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2604_08205.ExpAlgorithm
public import Papers.arxiv_2604_08205.Greedy
public import Papers.arxiv_2604_08205.Model

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Randomized Lower Bound `Ω(log m)` via Yao's Principle (Section 6)

This module formalizes Section 6 (`\label{sub:lb_logB}`, `main.tex:660-778`) of
`arXiv:2604.08205`: the random phase input distribution `π_n`, Lemma 3,
Lemma 4, Lemma 5 (`\label{lem:lb_det_bound}` — both a concrete
counterexample at `B = 4, m = 4` showing the literal `B * 2^(-q+1)` bound is off by a factor of 2
and the sharp repaired bound `B * 2^(-q+2)` restoring the ratio `q / 8` announced in
`main.tex:668-670`), and Theorem 4 (`\label{thm:rand_lb}`: any randomized online algorithm has
competitive ratio at least `q / 8` and `log₂ m / 24 = Ω(log m)`).

## Main definitions

* `Papers.arxiv_2604_08205.lbQ`, `lbS`: parameters `q = ⌊log₂(m / 2)⌋` and `s = ⌈2B / 2^q⌉`.
* `Papers.arxiv_2604_08205.posPhase`, `negPhase`, `phase`, `phaseSeqAux`, `phaseSeq`:
  positive/negative phases of duration `z` and `2n`-phase sequences.
* `Papers.arxiv_2604_08205.phaseProb`, `piWeight`: per-phase geometric probabilities
  `2^(-i) / (1 - 2^(-q))` and product weights for the `2n`-phase distribution `π_n`.

## Main results

* `Papers.arxiv_2604_08205.lem_phase_gain`, `lem_phase_gain_neg`: Lemma 3.
* `Papers.arxiv_2604_08205.lem_lb_off_bound`: Lemma 4.
* `Papers.arxiv_2604_08205.lem_lb_det_bound_counterexample`: counterexample to the literal
  `B * 2^(-q+1)` bound in Lemma 5 (`main.tex:731`).
* `lem_lb_det_single_phase`, `lem_lb_det_total`: sharp repaired Lemma 5 with bound `B *
  2^(-q+2)` per phase (`B * 2^(-q+3) * n` total).
* `Papers.arxiv_2604_08205.thm_rand_lb_q` and `thm_rand_lb`: Theorem 4,
  proving `c ≥ q / 8` (for `4 ≤ m ≤ 2B`) and `c ≥ log₂ m / 24` (for all `1 ≤ B`, `1 ≤ m ≤ 2B`)
  for every randomized online algorithm and every valid initial state `s₀ ∈ [-B, B]`.
-/

public section

namespace Papers.arxiv_2604_08205

/-! ### Parameters `q` and `s` (`main.tex:663`) -/

/-- Parameter `q = ⌊log₂(m / 2)⌋` from Section 6 (`main.tex:663`). -/
@[expose] noncomputable def lbQ (m : ℝ) : ℕ :=
  Nat.floor (Real.logb 2 (m / 2))

/-- Parameter `s = ⌈2B / 2^q⌉` from Section 6 (`main.tex:663`). -/
@[expose] noncomputable def lbS (B m : ℝ) : ℕ :=
  Nat.ceil (2 * B / (2 : ℝ) ^ (lbQ m))

theorem lbQ_pos {m : ℝ} (hm : 4 ≤ m) : 1 ≤ lbQ m := by
  have h1 : (1 : ℝ) ≤ Real.logb 2 (m / 2) := by
    have h2 : (2 : ℝ) ≤ m / 2 := by linarith
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h2
    rwa [Real.logb_self_eq_one (by norm_num)] at hlog
  exact Nat.le_floor (by exact_mod_cast h1)

theorem two_pow_lbQ_le {m : ℝ} (hm : 4 ≤ m) : (2 : ℝ) ^ (lbQ m) ≤ m / 2 := by
  have hlog_nn : 0 ≤ Real.logb 2 (m / 2) := by
    have h2 : (2 : ℝ) ≤ m / 2 := by linarith
    exact Real.logb_nonneg (by norm_num) (by linarith)
  have hfl : (lbQ m : ℝ) ≤ Real.logb 2 (m / 2) := Nat.floor_le hlog_nn
  calc (2 : ℝ) ^ (lbQ m) = (2 : ℝ) ^ (lbQ m : ℝ) := (Real.rpow_natCast 2 _).symm
    _ ≤ (2 : ℝ) ^ (Real.logb 2 (m / 2)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
    _ = m / 2 := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)

theorem logb_le_three_mul_lbQ {m : ℝ} (hm : 4 ≤ m) :
    Real.logb 2 m ≤ 3 * (lbQ m : ℝ) := by
  have hq1 : (1 : ℝ) ≤ (lbQ m : ℝ) := by exact_mod_cast lbQ_pos hm
  have hlt : Real.logb 2 (m / 2) < (lbQ m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdiv : Real.logb 2 (m / 2) = Real.logb 2 m - 1 := by
    rw [Real.logb_div (by linarith) (by norm_num), Real.logb_self_eq_one (by norm_num)]
  linarith

theorem two_mul_B_le_lbS_mul (B m : ℝ) :
    2 * B ≤ (lbS B m : ℝ) * (2 : ℝ) ^ (lbQ m) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (lbQ m) := by positivity
  exact (div_le_iff₀ hpow).mp (Nat.le_ceil _)

/-! ### Phase constructions (`main.tex:674`) -/

/-- The `(j + 1)`-st batch of a positive phase: `2^(j + 1) * s` items of size `2^(q - (j + 1))`. -/
@[expose] def posBatch (q s j : ℕ) : List ℝ :=
  List.replicate (2 ^ (j + 1) * s) ((2 : ℝ) ^ (q - (j + 1)))

/-- A positive phase of duration `z` (`main.tex:674`): concatenates batches `1, ..., z`. -/
@[expose] def posPhase (q s : ℕ) : ℕ → List ℝ
  | 0 => []
  | z + 1 => posPhase q s z ++ posBatch q s z

/-- A negative phase of duration `z` (`main.tex:674`): negated item sizes of `posPhase`. -/
@[expose] def negPhase (q s z : ℕ) : List ℝ :=
  (posPhase q s z).map Neg.neg

/-- Phase `t` (0-indexed): positive for even `t` (odd 1-based phase), negative for odd `t`. -/
@[expose] def phase (q s t z : ℕ) : List ℝ :=
  if Even t then posPhase q s z else negPhase q s z

/-- Recursive concatenation of `k` alternating phases with durations `(durs t).val + 1`. -/
@[expose] def phaseSeqAux (q s : ℕ) : (k : ℕ) → (Fin k → Fin q) → List ℝ
  | 0, _ => []
  | k + 1, durs =>
      phaseSeqAux q s k (fun i => durs i.castSucc) ++ phase q s k ((durs (Fin.last k)).val + 1)

/-- The `2n`-phase random input sequence associated with duration vector `durs` (`main.tex:680`). -/
@[expose] def phaseSeq (q s n : ℕ) (durs : Fin (2 * n) → Fin q) : List ℝ :=
  phaseSeqAux q s (2 * n) durs

theorem validSeq_posBatch {q s j : ℕ} {m : ℝ} (hmq : (2 : ℝ) ^ q ≤ m) :
    ValidSeq m (posBatch q s j) := by
  refine validSeq_replicate _ ⟨?_, ?_⟩
  · rw [abs_of_pos (by positivity)]
    exact one_le_pow₀ (by norm_num)
  · rw [abs_of_pos (by positivity)]
    have hpow : (2 : ℝ) ^ (q - (j + 1)) ≤ (2 : ℝ) ^ q :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le q (j + 1))
    exact hpow.trans hmq

theorem validSeq_posPhase {q s z : ℕ} {m : ℝ} (hmq : (2 : ℝ) ^ q ≤ m) :
    ValidSeq m (posPhase q s z) := by
  induction z with
  | zero => exact validSeq_nil m
  | succ z ih => exact validSeq_append.mpr ⟨ih, validSeq_posBatch hmq⟩

theorem validSeq_negPhase {q s z : ℕ} {m : ℝ} (hmq : (2 : ℝ) ^ q ≤ m) :
    ValidSeq m (negPhase q s z) :=
  validSeq_map_neg (validSeq_posPhase hmq)

theorem validSeq_phase {q s t z : ℕ} {m : ℝ} (hmq : (2 : ℝ) ^ q ≤ m) :
    ValidSeq m (phase q s t z) := by
  unfold phase
  split_ifs
  · exact validSeq_posPhase hmq
  · exact validSeq_negPhase hmq

theorem validSeq_phaseSeqAux {q s k : ℕ} {m : ℝ} (hmq : (2 : ℝ) ^ q ≤ m)
    (durs : Fin k → Fin q) :
    ValidSeq m (phaseSeqAux q s k durs) := by
  induction k with
  | zero => exact validSeq_nil m
  | succ k ih =>
    exact validSeq_append.mpr ⟨ih (fun i => durs i.castSucc), validSeq_phase hmq⟩

theorem validSeq_phaseSeq {q s n : ℕ} {m : ℝ} (hmq : (2 : ℝ) ^ q ≤ m)
    (durs : Fin (2 * n) → Fin q) :
    ValidSeq m (phaseSeq q s n durs) :=
  validSeq_phaseSeqAux hmq durs

/-! ### Probability distribution `π_n` (`main.tex:676-680`) -/

/-- Probability `Pr[z_t = i + 1] = 2^(-(i + 1)) / (1 - 2^(-q))` for `i : Fin q` (`main.tex:678`). -/
@[expose] noncomputable def phaseProb (q : ℕ) (i : Fin q) : ℝ :=
  (2 : ℝ) ^ (-(i.val + 1 : ℤ)) / (1 - (2 : ℝ) ^ (-(q : ℤ)))

/-- Product weight of duration vector `durs : Fin k → Fin q` under independent draws. -/
@[expose] noncomputable def piWeight (q k : ℕ) (durs : Fin k → Fin q) : ℝ :=
  ∏ t : Fin k, phaseProb q (durs t)

theorem one_sub_two_zpow_neg_pos {q : ℕ} (hq : 0 < q) :
    0 < 1 - (2 : ℝ) ^ (-(q : ℤ)) := by
  have h1 : (2 : ℝ) ^ (-(q : ℤ)) < (2 : ℝ) ^ (0 : ℤ) :=
    zpow_lt_zpow_right₀ (by norm_num) (by omega)
  simp only [zpow_zero] at h1
  linarith

theorem phaseProb_nonneg {q : ℕ} (hq : 0 < q) (i : Fin q) : 0 ≤ phaseProb q i :=
  div_nonneg (by positivity) (one_sub_two_zpow_neg_pos hq).le

theorem piWeight_nonneg {q k : ℕ} (hq : 0 < q) (durs : Fin k → Fin q) :
    0 ≤ piWeight q k durs :=
  Finset.prod_nonneg fun _ _ => phaseProb_nonneg hq _

private theorem sum_two_zpow_neg (q : ℕ) :
    ∑ i : Fin q, (2 : ℝ) ^ (-(i.val + 1 : ℤ)) = 1 - (2 : ℝ) ^ (-(q : ℤ)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hstep : (2 : ℝ) ^ (-(q + 1 : ℤ)) = (2 : ℝ) ^ (-(q : ℤ)) / 2 := by
      have : -((q : ℤ) + 1) = -(q : ℤ) - 1 := by ring
      rw [this, zpow_sub₀ (by norm_num), zpow_one]
    have hcast : (-((q + 1 : ℕ) : ℤ)) = -((q : ℤ) + 1) := by push_cast; ring
    rw [hcast, hstep]
    ring

theorem sum_phaseProb {q : ℕ} (hq : 0 < q) : ∑ i : Fin q, phaseProb q i = 1 := by
  unfold phaseProb
  rw [← Finset.sum_div, sum_two_zpow_neg q]
  exact div_self (one_sub_two_zpow_neg_pos hq).ne'

theorem sum_piWeight {q k : ℕ} (hq : 0 < q) :
    ∑ durs : Fin k → Fin q, piWeight q k durs = 1 := by
  unfold piWeight
  rw [← Fintype.prod_sum]
  simp [sum_phaseProb hq]

theorem sum_phaseProb_mul_two_pow (q : ℕ) :
    ∑ i : Fin q, phaseProb q i * (2 : ℝ) ^ (i.val + 1) =
      (q : ℝ) / (1 - (2 : ℝ) ^ (-(q : ℤ))) := by
  have hterm : ∀ i : Fin q,
      phaseProb q i * (2 : ℝ) ^ (i.val + 1) = 1 / (1 - (2 : ℝ) ^ (-(q : ℤ))) := by
    intro i
    unfold phaseProb
    rw [div_mul_eq_mul_div, ← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num)]
    have hzero : -((i.val : ℤ) + 1) + ((i.val + 1 : ℕ) : ℤ) = 0 := by push_cast; ring
    rw [hzero, zpow_zero]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]

theorem sum_phaseProb_mul_two_pow_ge {q : ℕ} (hq : 0 < q) :
    (q : ℝ) ≤ ∑ i : Fin q, phaseProb q i * (2 : ℝ) ^ (i.val + 1) := by
  rw [sum_phaseProb_mul_two_pow q]
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-(q : ℤ)) := one_sub_two_zpow_neg_pos hq
  have hden_le1 : 1 - (2 : ℝ) ^ (-(q : ℤ)) ≤ 1 := by
    have : (0 : ℝ) < (2 : ℝ) ^ (-(q : ℤ)) := by positivity
    linarith
  rw [le_div_iff₀ hden_pos]
  have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  nlinarith

private theorem sum_tail_two_zpow_neg (q : ℕ) (j : Fin q) :
    ∑ i : Fin q, (if j.val ≤ i.val then (2 : ℝ) ^ (-(i.val + 1 : ℤ)) else 0) =
      (2 : ℝ) ^ (-(j.val : ℤ)) - (2 : ℝ) ^ (-(q : ℤ)) := by
  have hsplit : ∑ i : Fin q, (2 : ℝ) ^ (-(i.val + 1 : ℤ)) =
      (∑ i : Fin q, if i.val < j.val then (2 : ℝ) ^ (-(i.val + 1 : ℤ)) else 0) +
      (∑ i : Fin q, if j.val ≤ i.val then (2 : ℝ) ^ (-(i.val + 1 : ℤ)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.val < j.val
    · have hnot : ¬ j.val ≤ i.val := by omega
      simp [h, hnot]
    · have hle : j.val ≤ i.val := by omega
      simp [h, hle]
  have hhead' : (∑ i : Fin q, if i.val < j.val then (2 : ℝ) ^ (-(i.val + 1 : ℤ)) else 0) =
      1 - (2 : ℝ) ^ (-(j.val : ℤ)) := by
    rw [← Finset.sum_filter, ← sum_two_zpow_neg j.val]
    refine (Finset.sum_bij (fun (k : Fin j.val) _ => (⟨k.val, lt_trans k.isLt j.isLt⟩ : Fin q))
      ?_ ?_ ?_ ?_).symm
    · intro k _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact k.isLt
    · intro k₁ _ k₂ _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩
    · intro k _
      rfl
  rw [sum_two_zpow_neg q, hhead'] at hsplit
  linarith

/-- Corrected tail probability bound for Lemma 5: for every `j : Fin q`,
`∑_{i ≥ j} Pr[z_t = i + 1] = (2^(-j) - 2^(-q)) / (1 - 2^(-q)) ≤ 2^(-j)`. -/
theorem sum_tail_phaseProb_le {q : ℕ} (hq : 0 < q) (j : Fin q) :
    ∑ i : Fin q, (if j.val ≤ i.val then phaseProb q i else 0) ≤ (2 : ℝ) ^ (-(j.val : ℤ)) := by
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-(q : ℤ)) := one_sub_two_zpow_neg_pos hq
  have hrew : (∑ i : Fin q, if j.val ≤ i.val then phaseProb q i else 0) =
      ((2 : ℝ) ^ (-(j.val : ℤ)) - (2 : ℝ) ^ (-(q : ℤ))) / (1 - (2 : ℝ) ^ (-(q : ℤ))) := by
    rw [← sum_tail_two_zpow_neg q j, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rfl
    · simp
  rw [hrew, div_le_iff₀ hden_pos]
  have hj_le1 : (2 : ℝ) ^ (-(j.val : ℤ)) ≤ 1 := by
    have h1 : (2 : ℝ) ^ (-(j.val : ℤ)) ≤ (2 : ℝ) ^ (0 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa using h1
  have hq_pos : (0 : ℝ) < (2 : ℝ) ^ (-(q : ℤ)) := by positivity
  nlinarith

/-! ### Lemma 3 (`\label{lem:phase_gain}`, `main.tex:686-695`) -/

private theorem validSchedule_replicate_true_pos' {B s x : ℝ} (n : ℕ) (hx : 0 ≤ x)
    (hlo : -B ≤ s) (hhi : s + n * x ≤ B) :
    ValidSchedule B s (List.replicate n x) (List.replicate n true) ∧
      scheduleState s (List.replicate n x) (List.replicate n true) = s + n * x := by
  induction n generalizing s with
  | zero => exact ⟨abs_le.mpr ⟨hlo, by simpa using hhi⟩, by simp⟩
  | succ n ih =>
    have hs : ValidState B s := abs_le.mpr ⟨hlo, by push_cast at hhi; nlinarith⟩
    have hih := ih (s := s + x) (by linarith) (by push_cast at hhi ⊢; linarith)
    refine ⟨⟨hs, hih.1⟩, ?_⟩
    simp only [List.replicate_succ, scheduleState_cons, stepState_true, hih.2]
    push_cast; ring

/-- **Lemma 3 (`\label{lem:phase_gain}`, `main.tex:686-689`)**: starting from any valid state
`sStart ≤ 0` before a positive phase of duration `z ∈ [1, q]`, there exists a valid offline
schedule collecting at least `B * 2^(z - q - 1)` items and ending in a state `≥ B / 2`. -/
theorem lem_phase_gain {B sStart : ℝ} {q s z : ℕ}
    (hz1 : 1 ≤ z) (hzq : z ≤ q) (hqB : (2 : ℝ) ^ q ≤ B)
    (hs_ge : 2 * B ≤ (s : ℝ) * (2 : ℝ) ^ q)
    (hsStart : ValidState B sStart) (hsStart_le : sStart ≤ 0) :
    ∃ cs, ValidSchedule B sStart (posPhase q s z) cs ∧
      B * (2 : ℝ) ^ ((z : ℤ) - (q : ℤ) - 1) ≤ (scheduleGain cs : ℝ) ∧
      B / 2 ≤ scheduleState sStart (posPhase q s z) cs := by
  cases z with
  | zero => omega
  | succ z' =>
    have hbatch_eq : posPhase q s (z' + 1) = posPhase q s z' ++ posBatch q s z' := rfl
    set d : ℝ := (2 : ℝ) ^ (q - (z' + 1))
    have hd_pos : 0 < d := by positivity
    have hd_le_halfB : d ≤ B / 2 := by
      have h1 : d ≤ (2 : ℝ) ^ (q - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ (q - 1) * 2 = (2 : ℝ) ^ q := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      linarith
    -- Total size of the last batch is 2^(z'+1) * s * 2^(q - (z'+1)) = s * 2^q ≥ 2B
    have htotal : (2 ^ (z' + 1) * s : ℕ) * d = (s : ℝ) * (2 : ℝ) ^ q := by
      push_cast
      dsimp [d]
      rw [mul_comm ((2 : ℝ) ^ (z' + 1)) (s : ℝ), mul_assoc, ← pow_add,
        Nat.add_sub_of_le hzq]
    rw [validState_iff] at hsStart
    let k : ℕ := Nat.floor ((B - sStart) / d)
    have hk_le_real : (k : ℝ) ≤ (B - sStart) / d :=
      Nat.floor_le (div_nonneg (by linarith) hd_pos.le)
    have hk_lt_real : (B - sStart) / d < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hkd_le : (k : ℝ) * d ≤ B - sStart := (le_div_iff₀ hd_pos).mp hk_le_real
    have hkd_gt : B - sStart < ((k : ℝ) + 1) * d := (div_lt_iff₀ hd_pos).mp hk_lt_real
    have hk_le_cnt : k ≤ 2 ^ (z' + 1) * s := by
      have h1 : (k : ℝ) * d ≤ (2 ^ (z' + 1) * s : ℕ) * d := by linarith
      exact Nat.cast_le.mp (le_of_mul_le_mul_right h1 hd_pos)
    let prefLen := (posPhase q s z').length
    let rem := 2 ^ (z' + 1) * s - k
    let cs : List Bool :=
      List.replicate prefLen false ++ (List.replicate k true ++ List.replicate rem false)
    have hrep_split : posBatch q s z' = List.replicate k d ++ List.replicate rem d := by
      rw [posBatch, ← List.replicate_add, Nat.add_sub_of_le hk_le_cnt]
    have hsched_pref := validSchedule_replicate_false (abs_le.mpr hsStart) (posPhase q s z')
    have hstate_pref := scheduleState_replicate_false sStart (posPhase q s z')
    have hsched_acc := validSchedule_replicate_true_pos' (B := B) (s := sStart) (x := d) k
      hd_pos.le hsStart.1 (by linarith)
    have hmid_valid : ValidState B (sStart + (k : ℝ) * d) :=
      abs_le.mpr ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k], by linarith⟩
    have hsched_rem := validSchedule_replicate_false hmid_valid (List.replicate rem d)
    have hstate_rem := scheduleState_replicate_false (sStart + (k : ℝ) * d) (List.replicate rem d)
    have hsched_batch : ValidSchedule B sStart (posBatch q s z')
        (List.replicate k true ++ List.replicate rem false) := by
      rw [hrep_split]
      exact hsched_acc.1.append (by rw [hsched_acc.2]; simpa using hsched_rem)
    have hstate_batch : scheduleState sStart (posBatch q s z')
        (List.replicate k true ++ List.replicate rem false) = sStart + (k : ℝ) * d := by
      rw [hrep_split, scheduleState_append sStart (by simp), hsched_acc.2]
      simpa using hstate_rem
    have hvalid : ValidSchedule B sStart (posPhase q s (z' + 1)) cs := by
      rw [hbatch_eq]
      exact hsched_pref.append (by rw [hstate_pref]; exact hsched_batch)
    have hfinal : scheduleState sStart (posPhase q s (z' + 1)) cs = sStart + (k : ℝ) * d := by
      rw [hbatch_eq, scheduleState_append sStart (by simp [prefLen]), hstate_pref, hstate_batch]
    have hgain : scheduleGain cs = k := by
      dsimp [cs]
      rw [scheduleGain_append, scheduleGain_append, scheduleGain_replicate_false,
        scheduleGain_replicate_false]
      simp [scheduleGain]
    refine ⟨cs, hvalid, ?_, ?_⟩
    · rw [hgain]
      have hkd_ge : B / 2 ≤ (k : ℝ) * d := by linarith
      have hpow_eq : (2 : ℝ) ^ (((z' + 1 : ℕ) : ℤ) - (q : ℤ) - 1) = (1 / 2 : ℝ) * d⁻¹ := by
        have hexp : ((z' + 1 : ℕ) : ℤ) - (q : ℤ) - 1 = -1 + -((q - (z' + 1) : ℕ) : ℤ) := by
          omega
        rw [hexp, zpow_add₀ (by norm_num), zpow_neg, zpow_neg, zpow_natCast]
        norm_num [d]
      rw [hpow_eq]
      have h1 : (B / 2) / d ≤ (k : ℝ) := (div_le_iff₀ hd_pos).mpr hkd_ge
      calc B * ((1 / 2 : ℝ) * d⁻¹) = (B / 2) / d := by ring
        _ ≤ (k : ℝ) := h1
    · rw [hfinal]; linarith

/-- Symmetric counterpart of Lemma 3 for a negative phase starting from `sStart ≥ 0`. -/
theorem lem_phase_gain_neg {B sStart : ℝ} {q s z : ℕ}
    (hz1 : 1 ≤ z) (hzq : z ≤ q) (hqB : (2 : ℝ) ^ q ≤ B)
    (hs_ge : 2 * B ≤ (s : ℝ) * (2 : ℝ) ^ q)
    (hsStart : ValidState B sStart) (hsStart_ge : 0 ≤ sStart) :
    ∃ cs, ValidSchedule B sStart (negPhase q s z) cs ∧
      B * (2 : ℝ) ^ ((z : ℤ) - (q : ℤ) - 1) ≤ (scheduleGain cs : ℝ) ∧
      scheduleState sStart (negPhase q s z) cs ≤ -(B / 2) := by
  have hs' : ValidState B (-sStart) := validState_neg_iff.mpr hsStart
  obtain ⟨cs, hvalid, hgain, hfinal⟩ :=
    lem_phase_gain hz1 hzq hqB hs_ge hs' (by linarith)
  refine ⟨cs, ?_, hgain, ?_⟩
  · rw [negPhase]
    have := validSchedule_neg_iff (B := B) (s := -sStart) (σ := posPhase q s z) (cs := cs)
    rw [neg_neg] at this
    exact this.mpr hvalid
  · rw [negPhase]
    have := scheduleState_neg (-sStart) (posPhase q s z) cs
    rw [neg_neg] at this
    rw [this]
    linarith

/-! ### Lemma 4 (`\label{lem:lb_off_bound}`, `main.tex:698-722`) -/

private theorem optGain_phaseSeq_pointwise {B s₀ : ℝ} {q s : ℕ}
    (hB : 0 < B) (hqB : (2 : ℝ) ^ q ≤ B)
    (hs_ge : 2 * B ≤ (s : ℝ) * (2 : ℝ) ^ q)
    (hs₀ : ValidState B s₀) (hs₀_le : s₀ ≤ 0) (n : ℕ) (durs : Fin (2 * n) → Fin q) :
    B * (2 : ℝ) ^ (-(q : ℤ) - 1) * (∑ t : Fin (2 * n), (2 : ℝ) ^ ((durs t).val + 1)) ≤
      (optGain B s₀ (phaseSeq q s n durs) : ℝ) := by
  suffices h : ∀ k (d : Fin (2 * k) → Fin q), ∃ cs,
      ValidSchedule B s₀ (phaseSeqAux q s (2 * k) d) cs ∧
      scheduleState s₀ (phaseSeqAux q s (2 * k) d) cs ≤ 0 ∧
      B * (2 : ℝ) ^ (-(q : ℤ) - 1) * (∑ t : Fin (2 * k), (2 : ℝ) ^ ((d t).val + 1)) ≤
        (scheduleGain cs : ℝ) by
    obtain ⟨cs, hvalid, _, hgain⟩ := h n durs
    have hopt : (scheduleGain cs : ℝ) ≤ (optGain B s₀ (phaseSeq q s n durs) : ℝ) :=
      Nat.cast_le.mpr (scheduleGain_le_optGain hvalid)
    exact hgain.trans hopt
  intro k
  induction k with
  | zero =>
    intro d
    exact ⟨[], hs₀, hs₀_le, by simp⟩
  | succ k ih =>
    intro d
    -- Split 2*(k+1) = (2*k) + 1 + 1: positive phase at index 2*k, negative phase at index 2*k + 1
    let d1 : Fin (2 * k + 1) → Fin q := fun i => d i.castSucc
    let d0 : Fin (2 * k) → Fin q := fun i => d1 i.castSucc
    obtain ⟨cs0, hvalid0, hst0, hgain0⟩ := ih d0
    let s1 := scheduleState s₀ (phaseSeqAux q s (2 * k) d0) cs0
    have hs1_valid : ValidState B s1 := hvalid0.final_valid
    let i_pos : Fin q := d1 (Fin.last (2 * k))
    let i_neg : Fin q := d (Fin.last (2 * k + 1))
    obtain ⟨cs_pos, hvalid_pos, hgain_pos, hst_pos⟩ :=
      lem_phase_gain (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_of_lt i_pos.isLt)
        hqB hs_ge hs1_valid hst0
    let s2 := scheduleState s1 (posPhase q s (i_pos.val + 1)) cs_pos
    have hs2_valid : ValidState B s2 := hvalid_pos.final_valid
    obtain ⟨cs_neg, hvalid_neg, hgain_neg, hst_neg⟩ :=
      lem_phase_gain_neg (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_of_lt i_neg.isLt)
        hqB hs_ge hs2_valid (by linarith)
    have heven : Even (2 * k) := ⟨k, by omega⟩
    have hodd : ¬ Even (2 * k + 1) := by
      rintro ⟨r, hr⟩; omega
    have hseq_eq : phaseSeqAux q s (2 * (k + 1)) d =
        (phaseSeqAux q s (2 * k) d0 ++ posPhase q s (i_pos.val + 1)) ++
          negPhase q s (i_neg.val + 1) := by
      change phaseSeqAux q s (2 * k + 1 + 1) d = _
      simp only [phaseSeqAux, phase, heven, hodd, ↓reduceIte]
      rfl
    refine ⟨(cs0 ++ cs_pos) ++ cs_neg, ?_, ?_, ?_⟩
    · rw [hseq_eq]
      have h12 : ValidSchedule B s₀
          (phaseSeqAux q s (2 * k) d0 ++ posPhase q s (i_pos.val + 1)) (cs0 ++ cs_pos) :=
        hvalid0.append hvalid_pos
      have hs12 : scheduleState s₀
          (phaseSeqAux q s (2 * k) d0 ++ posPhase q s (i_pos.val + 1)) (cs0 ++ cs_pos) = s2 :=
        scheduleState_append s₀ hvalid0.length_eq
      exact h12.append (by rw [hs12]; exact hvalid_neg)
    · rw [hseq_eq]
      have h12_len : (cs0 ++ cs_pos).length =
          (phaseSeqAux q s (2 * k) d0 ++ posPhase q s (i_pos.val + 1)).length := by
        simp [hvalid0.length_eq, hvalid_pos.length_eq]
      rw [scheduleState_append s₀ h12_len, scheduleState_append s₀ hvalid0.length_eq]
      have : scheduleState s2 (negPhase q s (i_neg.val + 1)) cs_neg ≤ -(B / 2) := hst_neg
      linarith
    · have hsum_split : ∑ t : Fin (2 * (k + 1)), (2 : ℝ) ^ ((d t).val + 1) =
          (∑ t : Fin (2 * k), (2 : ℝ) ^ ((d0 t).val + 1)) +
            (2 : ℝ) ^ (i_pos.val + 1) + (2 : ℝ) ^ (i_neg.val + 1) := by
        change ∑ t : Fin (2 * k + 1 + 1), (2 : ℝ) ^ ((d t).val + 1) = _
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hpow_split : ∀ z : ℕ,
          B * (2 : ℝ) ^ (-(q : ℤ) - 1) * (2 : ℝ) ^ z =
            B * (2 : ℝ) ^ ((z : ℤ) - (q : ℤ) - 1) := by
        intro z
        rw [mul_assoc, ← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num)]
        congr 2; ring
      rw [hsum_split, mul_add, mul_add, hpow_split, hpow_split,
        scheduleGain_append, scheduleGain_append]
      push_cast at hgain_pos hgain_neg ⊢
      linarith

private theorem sum_piWeight_mul_coord {q k : ℕ} (hq : 0 < q) (t : Fin k) (g : Fin q → ℝ) :
    ∑ d : Fin k → Fin q, piWeight q k d * g (d t) = ∑ i : Fin q, phaseProb q i * g i := by
  induction k with
  | zero => exact Fin.elim0 t
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k + 1) => Fin q)
    have hbij := Fintype.sum_equiv e
      (fun p : Fin q × (Fin k → Fin q) => piWeight q (k + 1) (e p) * g (e p t))
      (fun d : Fin (k + 1) → Fin q => piWeight q (k + 1) d * g (d t))
      (fun _ => rfl)
    rw [← hbij, Fintype.sum_prod_type]
    have hpi : ∀ (a : Fin q) (rest : Fin k → Fin q),
        piWeight q (k + 1) (e (a, rest)) = phaseProb q a * piWeight q k rest := by
      intro a rest
      unfold piWeight
      rw [Fin.prod_univ_succ]
      simp [e]
    simp_rw [hpi]
    refine Fin.cases ?_ ?_ t
    · simp only [e, Fin.consEquiv_apply, Fin.cons_zero]
      have h1 : ∀ a : Fin q, ∑ rest : Fin k → Fin q,
          phaseProb q a * piWeight q k rest * g a = phaseProb q a * g a := by
        intro a
        have hrew : ∀ rest : Fin k → Fin q,
            phaseProb q a * piWeight q k rest * g a =
              (phaseProb q a * g a) * piWeight q k rest := fun _ => by ring
        simp_rw [hrew, ← Finset.mul_sum, sum_piWeight hq, mul_one]
      simp_rw [h1]
    · intro t'
      simp only [e, Fin.consEquiv_apply, Fin.cons_succ]
      have h1 : ∀ a : Fin q, ∑ rest : Fin k → Fin q,
          phaseProb q a * piWeight q k rest * g (rest t') =
            phaseProb q a * ∑ i : Fin q, phaseProb q i * g i := by
        intro a
        have hrew : ∀ rest : Fin k → Fin q,
            phaseProb q a * piWeight q k rest * g (rest t') =
              phaseProb q a * (piWeight q k rest * g (rest t')) := fun _ => by ring
        simp_rw [hrew, ← Finset.mul_sum, ih t']
      simp_rw [h1, ← Finset.sum_mul, sum_phaseProb hq, one_mul]

/-- **Lemma 4 (`\label{lem:lb_off_bound}`, `main.tex:698-704`)**: for every `n : ℕ` (with
`4 ≤ m ≤ 2B`, `s₀ ∈ [-B, 0]`), the expected offline optimum under `π_n` satisfies
`E_{σ ~ π_n}[OPT(σ)] ≥ B * 2^(-q) * q * n`. -/
theorem lem_lb_off_bound {B m s₀ : ℝ} (hm : 4 ≤ m) (hmB : m ≤ 2 * B)
    (hs₀ : ValidState B s₀) (hs₀_le : s₀ ≤ 0) (n : ℕ) :
    B * (2 : ℝ) ^ (-(lbQ m : ℤ)) * (lbQ m : ℝ) * (n : ℝ) ≤
      ∑ durs : Fin (2 * n) → Fin (lbQ m),
        piWeight (lbQ m) (2 * n) durs * (optGain B s₀ (phaseSeq (lbQ m) (lbS B m) n durs) : ℝ) := by
  have hB : 0 < B := by linarith
  have hq : 0 < lbQ m := lbQ_pos hm
  have hqB : (2 : ℝ) ^ (lbQ m) ≤ B := (two_pow_lbQ_le hm).trans (by linarith)
  have hs_ge : 2 * B ≤ (lbS B m : ℝ) * (2 : ℝ) ^ (lbQ m) := two_mul_B_le_lbS_mul B m
  have hpt : ∀ durs : Fin (2 * n) → Fin (lbQ m),
      piWeight (lbQ m) (2 * n) durs *
        (B * (2 : ℝ) ^ (-(lbQ m : ℤ) - 1) *
          (∑ t : Fin (2 * n), (2 : ℝ) ^ ((durs t).val + 1))) ≤
      piWeight (lbQ m) (2 * n) durs * (optGain B s₀ (phaseSeq (lbQ m) (lbS B m) n durs) : ℝ) :=
    fun durs => mul_le_mul_of_nonneg_left
      (optGain_phaseSeq_pointwise hB hqB hs_ge hs₀ hs₀_le n durs)
      (piWeight_nonneg hq durs)
  have hsum_le : ∑ durs : Fin (2 * n) → Fin (lbQ m),
      piWeight (lbQ m) (2 * n) durs *
        (B * (2 : ℝ) ^ (-(lbQ m : ℤ) - 1) *
          (∑ t : Fin (2 * n), (2 : ℝ) ^ ((durs t).val + 1))) ≤
      ∑ durs : Fin (2 * n) → Fin (lbQ m),
        piWeight (lbQ m) (2 * n) durs *
          (optGain B s₀ (phaseSeq (lbQ m) (lbS B m) n durs) : ℝ) :=
    Finset.sum_le_sum fun durs _ => hpt durs
  have hlhs : ∑ durs : Fin (2 * n) → Fin (lbQ m),
      piWeight (lbQ m) (2 * n) durs *
        (B * (2 : ℝ) ^ (-(lbQ m : ℤ) - 1) *
          (∑ t : Fin (2 * n), (2 : ℝ) ^ ((durs t).val + 1))) =
      B * (2 : ℝ) ^ (-(lbQ m : ℤ) - 1) *
        ∑ t : Fin (2 * n), ∑ i : Fin (lbQ m), phaseProb (lbQ m) i * (2 : ℝ) ^ (i.val + 1) := by
    have hrew : ∀ durs : Fin (2 * n) → Fin (lbQ m),
        piWeight (lbQ m) (2 * n) durs *
          (B * (2 : ℝ) ^ (-(lbQ m : ℤ) - 1) *
            (∑ t : Fin (2 * n), (2 : ℝ) ^ ((durs t).val + 1))) =
        B * (2 : ℝ) ^ (-(lbQ m : ℤ) - 1) *
          ∑ t : Fin (2 * n), piWeight (lbQ m) (2 * n) durs * (2 : ℝ) ^ ((durs t).val + 1) := by
      intro durs
      rw [← Finset.mul_sum]; ring
    simp_rw [hrew]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact sum_piWeight_mul_coord hq t (fun i => (2 : ℝ) ^ (i.val + 1))
  rw [hlhs] at hsum_le
  have hinner : (2 * n : ℝ) * (lbQ m : ℝ) ≤
      ∑ t : Fin (2 * n), ∑ i : Fin (lbQ m), phaseProb (lbQ m) i * (2 : ℝ) ^ (i.val + 1) := by
    have h1 : ∑ _t : Fin (2 * n), (lbQ m : ℝ) ≤
        ∑ t : Fin (2 * n), ∑ i : Fin (lbQ m), phaseProb (lbQ m) i * (2 : ℝ) ^ (i.val + 1) :=
      Finset.sum_le_sum fun _ _ => sum_phaseProb_mul_two_pow_ge hq
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    simpa [Nat.cast_mul] using h1
  have hpow : (2 : ℝ) ^ (-(lbQ m : ℤ) - 1) * 2 = (2 : ℝ) ^ (-(lbQ m : ℤ)) := by
    rw [zpow_sub₀ (by norm_num), zpow_one]; field_simp
  have hfinal : B * (2 : ℝ) ^ (-(lbQ m : ℤ)) * (lbQ m : ℝ) * (n : ℝ) ≤
      B * (2 : ℝ) ^ (-(lbQ m : ℤ) - 1) *
        ∑ t : Fin (2 * n), ∑ i : Fin (lbQ m), phaseProb (lbQ m) i * (2 : ℝ) ^ (i.val + 1) := by
    have hpos : 0 ≤ B * (2 : ℝ) ^ (-(lbQ m : ℤ) - 1) := by positivity
    calc B * (2 : ℝ) ^ (-(lbQ m : ℤ)) * (lbQ m : ℝ) * (n : ℝ)
        = B * (2 : ℝ) ^ (-(lbQ m : ℤ) - 1) * ((2 * (n : ℝ)) * (lbQ m : ℝ)) := by
          rw [← hpow]; ring
      _ ≤ B * (2 : ℝ) ^ (-(lbQ m : ℤ) - 1) *
            ∑ t : Fin (2 * n), ∑ i : Fin (lbQ m), phaseProb (lbQ m) i * (2 : ℝ) ^ (i.val + 1) :=
          mul_le_mul_of_nonneg_left hinner hpos
  exact hfinal.trans hsum_le

/-! ### Lemma 5: Counterexample & sharp repair (`main.tex:730-755`) -/

/-- **Counterexample to the literal bound `B * 2^(-q + 1)` of Lemma 5 (`main.tex:731`)**:
for `B = 4`, `m = 4` (`q = 1`, `s = 4`), starting from valid state `sStart = -4 ∈ [-4, 4]`,
the greedy deterministic algorithm achieves expected gain `8` on the first positive phase,
exceeding `B * 2^(-q + 1) = 4`. -/
theorem lem_lb_det_bound_counterexample :
    (4 : ℝ) ≤ 4 ∧ (4 : ℝ) ≤ 2 * 4 ∧ ValidState 4 (-4) ∧
      lbQ 4 = 1 ∧ lbS 4 4 = 4 ∧
      ∑ i : Fin (lbQ 4), phaseProb (lbQ 4) i *
        ((greedyAlg 4 4).gain (-4) (posPhase (lbQ 4) (lbS 4 4) (i.val + 1)) : ℝ) = 8 ∧
      (4 : ℝ) * (2 : ℝ) ^ (-(lbQ 4 : ℤ) + 1) <
        ∑ i : Fin (lbQ 4), phaseProb (lbQ 4) i *
          ((greedyAlg 4 4).gain (-4) (posPhase (lbQ 4) (lbS 4 4) (i.val + 1)) : ℝ) := by
  have hq : lbQ 4 = 1 := by
    rw [lbQ]
    have : Real.logb 2 ((4 : ℝ) / 2) = 1 := by norm_num
    rw [this]
    norm_num
  have hs : lbS 4 4 = 4 := by
    rw [lbS, hq]
    norm_num
  have hgain8 : (greedyAlg 4 4).gain (-4) (posPhase 1 4 1) = 8 := by
    rw [greedyAlg_gain]
    have hphase : posPhase 1 4 1 = List.replicate 8 (1 : ℝ) := by
      simp [posPhase, posBatch]
    rw [hphase]
    -- Show greedy accepts all 8 unit items from -4 to +4
    have hacc : ∀ (k : ℕ) (s : ℝ), -4 ≤ s → s + (k : ℝ) ≤ 4 →
        scheduleGain (DetAlg.memorylessChoices (greedyRule 4) s (List.replicate k 1)) = k := by
      intro k
      induction k with
      | zero => intro _ _ _; simp
      | succ k ih =>
        intro s h1 h2
        simp only [List.replicate_succ, DetAlg.memorylessChoices_cons, scheduleGain_cons]
        have hfit : |s + 1| ≤ 4 := abs_le.mpr ⟨by linarith, by push_cast at h2; linarith⟩
        rw [greedyRule_eq_true_iff.mpr hfit, stepState_true]
        simp only [↓reduceIte]
        rw [ih (s + 1) (by linarith) (by push_cast at h2 ⊢; linarith)]
        omega
    exact hacc 8 (-4) (by norm_num) (by norm_num)
  have hsum : ∑ i : Fin (lbQ 4), phaseProb (lbQ 4) i *
      ((greedyAlg 4 4).gain (-4) (posPhase (lbQ 4) (lbS 4 4) (i.val + 1)) : ℝ) = 8 := by
    rw [hq, hs]
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, hgain8]
    unfold phaseProb
    norm_num
  refine ⟨le_rfl, by norm_num, validState_iff.mpr ⟨le_rfl, by norm_num⟩, hq, hs, hsum, ?_⟩
  rw [hsum, hq]
  norm_num

private theorem scheduleState_replicate_const (s c : ℝ) (n : ℕ) (cs : List Bool)
    (hlen : cs.length = n) :
    scheduleState s (List.replicate n c) cs = s + (scheduleGain cs : ℝ) * c := by
  induction n generalizing s cs with
  | zero =>
    cases cs with
    | nil => simp
    | cons _ _ => simp at hlen
  | succ n ih =>
    cases cs with
    | nil => simp at hlen
    | cons b cs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.replicate_succ, scheduleState_cons, scheduleGain_cons, Nat.cast_add]
      rw [ih (stepState s c b) cs hlen]
      cases b
      · simp
      · simp; ring

private theorem scheduleState_posPhase_eq {B m : ℝ} (A : DetAlg B m) (s₀ : ℝ) (hist : List ℝ)
    (q s z : ℕ) :
    scheduleState (A.finalState s₀ hist) (posPhase q s z)
      (A.runChoicesFrom s₀ hist (posPhase q s z)) =
    A.finalState s₀ hist +
      ∑ j ∈ Finset.range z,
        (scheduleGain (A.runChoicesFrom s₀ (hist ++ posPhase q s j) (posBatch q s j)) : ℝ) *
          (2 : ℝ) ^ (q - (j + 1)) := by
  induction z with
  | zero => simp [posPhase]
  | succ z ih =>
    have hlen : (A.runChoicesFrom s₀ (hist ++ posPhase q s z) (posBatch q s z)).length =
        2 ^ (z + 1) * s := by
      rw [A.length_runChoicesFrom, posBatch, List.length_replicate]
    rw [posPhase, A.runChoicesFrom_append,
      scheduleState_append _ (A.length_runChoicesFrom _ _ _), ih]
    have hbatch := scheduleState_replicate_const
      (A.finalState s₀ hist +
        ∑ j ∈ Finset.range z,
          (scheduleGain (A.runChoicesFrom s₀ (hist ++ posPhase q s j) (posBatch q s j)) : ℝ) *
            (2 : ℝ) ^ (q - (j + 1)))
      ((2 : ℝ) ^ (q - (z + 1))) (2 ^ (z + 1) * s)
      (A.runChoicesFrom s₀ (hist ++ posPhase q s z) (posBatch q s z)) hlen
    change scheduleState _ (List.replicate (2 ^ (z + 1) * s) ((2 : ℝ) ^ (q - (z + 1)))) _ = _
    rw [hbatch, Finset.sum_range_succ]
    ring

private theorem gain_posPhase_eq_sum {B m : ℝ} (A : DetAlg B m) (s₀ : ℝ) (hist : List ℝ)
    (q s z : ℕ) :
    scheduleGain (A.runChoicesFrom s₀ hist (posPhase q s z)) =
      ∑ j ∈ Finset.range z,
        scheduleGain (A.runChoicesFrom s₀ (hist ++ posPhase q s j) (posBatch q s j)) := by
  induction z with
  | zero => simp [posPhase]
  | succ z ih =>
    rw [posPhase, A.runChoicesFrom_append, scheduleGain_append, ih, Finset.sum_range_succ]

private theorem scheduleState_negPhase_eq {B m : ℝ} (A : DetAlg B m) (s₀ : ℝ) (hist : List ℝ)
    (q s z : ℕ) :
    scheduleState (A.finalState s₀ hist) (negPhase q s z)
      (A.runChoicesFrom s₀ hist (negPhase q s z)) =
    A.finalState s₀ hist -
      ∑ j ∈ Finset.range z,
        (scheduleGain (A.runChoicesFrom s₀ (hist ++ negPhase q s j)
          ((posBatch q s j).map Neg.neg)) : ℝ) * (2 : ℝ) ^ (q - (j + 1)) := by
  induction z with
  | zero => simp [negPhase, posPhase]
  | succ z ih =>
    have hneg_succ : negPhase q s (z + 1) = negPhase q s z ++ (posBatch q s z).map Neg.neg := by
      simp [negPhase, posPhase]
    have hbatch_neg : (posBatch q s z).map Neg.neg =
        List.replicate (2 ^ (z + 1) * s) (-((2 : ℝ) ^ (q - (z + 1)))) := by
      simp [posBatch, List.map_replicate]
    have hlen : (A.runChoicesFrom s₀ (hist ++ negPhase q s z)
        ((posBatch q s z).map Neg.neg)).length = 2 ^ (z + 1) * s := by
      rw [A.length_runChoicesFrom, hbatch_neg, List.length_replicate]
    rw [hneg_succ, A.runChoicesFrom_append,
      scheduleState_append _ (A.length_runChoicesFrom _ _ _), ih]
    have hbatch := scheduleState_replicate_const
      (A.finalState s₀ hist -
        ∑ j ∈ Finset.range z,
          (scheduleGain (A.runChoicesFrom s₀ (hist ++ negPhase q s j)
            ((posBatch q s j).map Neg.neg)) : ℝ) * (2 : ℝ) ^ (q - (j + 1)))
      (-((2 : ℝ) ^ (q - (z + 1)))) (2 ^ (z + 1) * s)
      (A.runChoicesFrom s₀ (hist ++ negPhase q s z) ((posBatch q s z).map Neg.neg)) hlen
    have hstep : scheduleState
        (A.finalState s₀ hist -
          ∑ j ∈ Finset.range z,
            (scheduleGain (A.runChoicesFrom s₀ (hist ++ negPhase q s j)
              ((posBatch q s j).map Neg.neg)) : ℝ) * (2 : ℝ) ^ (q - (j + 1)))
        ((posBatch q s z).map Neg.neg)
        (A.runChoicesFrom s₀ (hist ++ negPhase q s z) ((posBatch q s z).map Neg.neg)) =
        (A.finalState s₀ hist -
          ∑ j ∈ Finset.range z,
            (scheduleGain (A.runChoicesFrom s₀ (hist ++ negPhase q s j)
              ((posBatch q s j).map Neg.neg)) : ℝ) * (2 : ℝ) ^ (q - (j + 1))) +
        (scheduleGain (A.runChoicesFrom s₀ (hist ++ negPhase q s z)
          ((posBatch q s z).map Neg.neg)) : ℝ) * (-((2 : ℝ) ^ (q - (z + 1)))) := by
      conv_lhs => arg 2; rw [hbatch_neg]
      exact hbatch
    rw [hstep, Finset.sum_range_succ]
    ring

private theorem gain_negPhase_eq_sum {B m : ℝ} (A : DetAlg B m) (s₀ : ℝ) (hist : List ℝ)
    (q s z : ℕ) :
    scheduleGain (A.runChoicesFrom s₀ hist (negPhase q s z)) =
      ∑ j ∈ Finset.range z,
        scheduleGain (A.runChoicesFrom s₀ (hist ++ negPhase q s j)
          ((posBatch q s j).map Neg.neg)) := by
  induction z with
  | zero => simp [negPhase, posPhase]
  | succ z ih =>
    have hneg_succ : negPhase q s (z + 1) = negPhase q s z ++ (posBatch q s z).map Neg.neg := by
      simp [negPhase, posPhase]
    rw [hneg_succ, A.runChoicesFrom_append, scheduleGain_append, ih, Finset.sum_range_succ]

/-- **Lemma 5 (`\label{lem:lb_det_bound}`, sharp repaired single-phase bound)**: for every
deterministic online algorithm `A`, valid initial state `s₀`, valid history prefix `hist`,
and phase parity `t`, the expected gain of `A` on the random phase of duration `z ~ phaseProb`
is at most `B * 2^(-q + 2)`. -/
theorem lem_lb_det_single_phase {B m s₀ : ℝ} (hm : 4 ≤ m)
    (hs₀ : ValidState B s₀) {hist : List ℝ} (hhist : ValidSeq m hist)
    (A : DetAlg B m) (t : ℕ) :
    ∑ i : Fin (lbQ m), phaseProb (lbQ m) i *
      (scheduleGain (A.runChoicesFrom s₀ hist (phase (lbQ m) (lbS B m) t (i.val + 1))) : ℝ) ≤
      B * (2 : ℝ) ^ (-(lbQ m : ℤ) + 2) := by
  set q := lbQ m
  set s := lbS B m
  have hq : 0 < q := lbQ_pos hm
  have hmq : (2 : ℝ) ^ q ≤ m := (two_pow_lbQ_le hm).trans (by linarith)
  -- Abstract the weighted sum once the capacity bound `∑ x_j * 2^(q - (j+1)) ≤ 2B` holds
  have hcore : ∀ (x : Fin q → ℕ),
      (∑ j : Fin q, (x j : ℝ) * (2 : ℝ) ^ (q - (j.val + 1))) ≤ 2 * B →
      ∑ i : Fin q, phaseProb q i *
        (∑ j : Fin q, if j.val ≤ i.val then (x j : ℝ) else 0) ≤
        B * (2 : ℝ) ^ (-(q : ℤ) + 2) := by
    intro x hcap
    have hswap : ∑ i : Fin q, phaseProb q i *
        (∑ j : Fin q, if j.val ≤ i.val then (x j : ℝ) else 0) =
        ∑ j : Fin q, (x j : ℝ) *
          (∑ i : Fin q, if j.val ≤ i.val then phaseProb q i else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hswap]
    have htail : ∑ j : Fin q, (x j : ℝ) *
          (∑ i : Fin q, if j.val ≤ i.val then phaseProb q i else 0) ≤
        ∑ j : Fin q, (x j : ℝ) * (2 : ℝ) ^ (-(j.val : ℤ)) :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (sum_tail_phaseProb_le hq j) (Nat.cast_nonneg _)
    have hfactor : ∑ j : Fin q, (x j : ℝ) * (2 : ℝ) ^ (-(j.val : ℤ)) =
        (2 : ℝ) ^ (-(q : ℤ) + 1) * ∑ j : Fin q, (x j : ℝ) * (2 : ℝ) ^ (q - (j.val + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjq : j.val + 1 ≤ q := Nat.succ_le_of_lt j.isLt
      rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (-(q : ℤ) + 1)) (x j : ℝ), mul_assoc]
      congr 1
      rw [← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num)]
      congr 1
      omega
    have hpow2 : (2 : ℝ) ^ (-(q : ℤ) + 1) * (2 * B) = B * (2 : ℝ) ^ (-(q : ℤ) + 2) := by
      have : (2 : ℝ) ^ (-(q : ℤ) + 1) * 2 = (2 : ℝ) ^ (-(q : ℤ) + 2) := by
        rw [← zpow_add_one₀ (by norm_num)]
        congr 1; ring
      calc (2 : ℝ) ^ (-(q : ℤ) + 1) * (2 * B) = B * ((2 : ℝ) ^ (-(q : ℤ) + 1) * 2) := by ring
        _ = B * (2 : ℝ) ^ (-(q : ℤ) + 2) := by rw [this]
    calc ∑ j : Fin q, (x j : ℝ) * (∑ i : Fin q, if j.val ≤ i.val then phaseProb q i else 0)
        ≤ ∑ j : Fin q, (x j : ℝ) * (2 : ℝ) ^ (-(j.val : ℤ)) := htail
      _ = (2 : ℝ) ^ (-(q : ℤ) + 1) * ∑ j : Fin q, (x j : ℝ) * (2 : ℝ) ^ (q - (j.val + 1)) :=
          hfactor
      _ ≤ (2 : ℝ) ^ (-(q : ℤ) + 1) * (2 * B) := mul_le_mul_of_nonneg_left hcap (by positivity)
      _ = B * (2 : ℝ) ^ (-(q : ℤ) + 2) := hpow2
  unfold phase
  split_ifs
  · -- Positive phase case
    let x : Fin q → ℕ := fun j =>
      scheduleGain (A.runChoicesFrom s₀ (hist ++ posPhase q s j.val) (posBatch q s j.val))
    have hvalid_full : ValidSeq m (hist ++ posPhase q s q) :=
      validSeq_append.mpr ⟨hhist, validSeq_posPhase hmq⟩
    have hstart : ValidState B (A.finalState s₀ hist) :=
      A.validState_finalState hs₀ hhist
    have hend : ValidState B (A.finalState s₀ (hist ++ posPhase q s q)) :=
      A.validState_finalState hs₀ hvalid_full
    rw [A.finalState_append, scheduleState_posPhase_eq] at hend
    rw [validState_iff] at hstart hend
    have hcap : ∑ j : Fin q, (x j : ℝ) * (2 : ℝ) ^ (q - (j.val + 1)) ≤ 2 * B := by
      have heq : ∑ j : Fin q, (x j : ℝ) * (2 : ℝ) ^ (q - (j.val + 1)) =
          ∑ j ∈ Finset.range q,
            (scheduleGain (A.runChoicesFrom s₀ (hist ++ posPhase q s j) (posBatch q s j)) : ℝ) *
              (2 : ℝ) ^ (q - (j + 1)) := by
        dsimp only [x]
        exact Fin.sum_univ_eq_sum_range (fun j =>
          (scheduleGain (A.runChoicesFrom s₀ (hist ++ posPhase q s j) (posBatch q s j)) : ℝ) *
            (2 : ℝ) ^ (q - (j + 1))) q
      rw [heq]; linarith
    have hrew : ∀ i : Fin q,
        (scheduleGain (A.runChoicesFrom s₀ hist (posPhase q s (i.val + 1))) : ℝ) =
        ∑ j : Fin q, if j.val ≤ i.val then (x j : ℝ) else 0 := by
      intro i
      rw [gain_posPhase_eq_sum, Nat.cast_sum]
      rw [← Fin.sum_univ_eq_sum_range (fun j =>
        (scheduleGain (A.runChoicesFrom s₀ (hist ++ posPhase q s j) (posBatch q s j)) : ℝ))
        (i.val + 1)]
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (j : Fin q) hj => ⟨j.val, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro j₁ _ j₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro k _
        refine ⟨⟨k.val, lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt i.isLt)⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Nat.lt_succ_iff.mp k.isLt
    simp_rw [hrew]
    exact hcore x hcap
  · -- Negative phase case (symmetric)
    let x : Fin q → ℕ := fun j =>
      scheduleGain (A.runChoicesFrom s₀ (hist ++ negPhase q s j.val)
        ((posBatch q s j.val).map Neg.neg))
    have hvalid_full : ValidSeq m (hist ++ negPhase q s q) :=
      validSeq_append.mpr ⟨hhist, validSeq_negPhase hmq⟩
    have hstart : ValidState B (A.finalState s₀ hist) :=
      A.validState_finalState hs₀ hhist
    have hend : ValidState B (A.finalState s₀ (hist ++ negPhase q s q)) :=
      A.validState_finalState hs₀ hvalid_full
    rw [A.finalState_append, scheduleState_negPhase_eq] at hend
    rw [validState_iff] at hstart hend
    have hcap : ∑ j : Fin q, (x j : ℝ) * (2 : ℝ) ^ (q - (j.val + 1)) ≤ 2 * B := by
      have heq : ∑ j : Fin q, (x j : ℝ) * (2 : ℝ) ^ (q - (j.val + 1)) =
          ∑ j ∈ Finset.range q,
            (scheduleGain (A.runChoicesFrom s₀ (hist ++ negPhase q s j)
              ((posBatch q s j).map Neg.neg)) : ℝ) * (2 : ℝ) ^ (q - (j + 1)) := by
        dsimp only [x]
        exact Fin.sum_univ_eq_sum_range (fun j =>
          (scheduleGain (A.runChoicesFrom s₀ (hist ++ negPhase q s j)
            ((posBatch q s j).map Neg.neg)) : ℝ) * (2 : ℝ) ^ (q - (j + 1))) q
      rw [heq]; linarith
    have hrew : ∀ i : Fin q,
        (scheduleGain (A.runChoicesFrom s₀ hist (negPhase q s (i.val + 1))) : ℝ) =
        ∑ j : Fin q, if j.val ≤ i.val then (x j : ℝ) else 0 := by
      intro i
      rw [gain_negPhase_eq_sum, Nat.cast_sum]
      rw [← Fin.sum_univ_eq_sum_range (fun j =>
        (scheduleGain (A.runChoicesFrom s₀ (hist ++ negPhase q s j)
          ((posBatch q s j).map Neg.neg)) : ℝ)) (i.val + 1)]
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (j : Fin q) hj => ⟨j.val, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro j₁ _ j₂ _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro k _
        refine ⟨⟨k.val, lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt i.isLt)⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Nat.lt_succ_iff.mp k.isLt
    simp_rw [hrew]
    exact hcore x hcap

private theorem lem_lb_det_aux {B m s₀ : ℝ} (hm : 4 ≤ m)
    (hs₀ : ValidState B s₀) (A : DetAlg B m) (k : ℕ) :
    ∑ durs : Fin k → Fin (lbQ m),
      piWeight (lbQ m) k durs * (A.gain s₀ (phaseSeqAux (lbQ m) (lbS B m) k durs) : ℝ) ≤
      (k : ℝ) * (B * (2 : ℝ) ^ (-(lbQ m : ℤ) + 2)) := by
  set q := lbQ m
  set s := lbS B m
  have hq : 0 < q := lbQ_pos hm
  have hmq : (2 : ℝ) ^ q ≤ m := (two_pow_lbQ_le hm).trans (by linarith)
  induction k with
  | zero =>
    simp [phaseSeqAux]
  | succ k ih =>
    -- Split Fin (k + 1) → Fin q into (Fin k → Fin q) × Fin q via Fin.snocEquiv
    let e : (Fin k → Fin q) × Fin q ≃ (Fin (k + 1) → Fin q) :=
      (Equiv.prodComm (Fin k → Fin q) (Fin q)).trans (Fin.snocEquiv (fun _ : Fin (k + 1) => Fin q))
    have he_apply : ∀ (d0 : Fin k → Fin q) (a : Fin q), e (d0, a) = Fin.snoc d0 a :=
      fun _ _ => rfl
    have hbij := Fintype.sum_equiv e
      (fun p : (Fin k → Fin q) × Fin q =>
        piWeight q (k + 1) (e p) * (A.gain s₀ (phaseSeqAux q s (k + 1) (e p)) : ℝ))
      (fun d : Fin (k + 1) → Fin q =>
        piWeight q (k + 1) d * (A.gain s₀ (phaseSeqAux q s (k + 1) d) : ℝ))
      (fun _ => rfl)
    rw [← hbij, Fintype.sum_prod_type]
    have hpi : ∀ (d0 : Fin k → Fin q) (a : Fin q),
        piWeight q (k + 1) (e (d0, a)) = piWeight q k d0 * phaseProb q a := by
      intro d0 a
      rw [he_apply]
      unfold piWeight
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    have hgain_split : ∀ (d0 : Fin k → Fin q) (a : Fin q),
        (A.gain s₀ (phaseSeqAux q s (k + 1) (e (d0, a))) : ℝ) =
        (A.gain s₀ (phaseSeqAux q s k d0) : ℝ) +
          (scheduleGain (A.runChoicesFrom s₀ (phaseSeqAux q s k d0)
            (phase q s k (a.val + 1))) : ℝ) := by
      intro d0 a
      rw [he_apply]
      have hseq : phaseSeqAux q s (k + 1) (Fin.snoc d0 a) =
          phaseSeqAux q s k d0 ++ phase q s k (a.val + 1) := by
        simp only [phaseSeqAux, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hseq, A.gain_append, Nat.cast_add]
    simp_rw [hpi, hgain_split, mul_add, Finset.sum_add_distrib]
    have hpart1 : (∑ d0 : Fin k → Fin q, ∑ a : Fin q,
        piWeight q k d0 * phaseProb q a * (A.gain s₀ (phaseSeqAux q s k d0) : ℝ)) ≤
        (k : ℝ) * (B * (2 : ℝ) ^ (-(q : ℤ) + 2)) := by
      have hrew : ∀ d0 : Fin k → Fin q, ∑ a : Fin q,
          piWeight q k d0 * phaseProb q a * (A.gain s₀ (phaseSeqAux q s k d0) : ℝ) =
          piWeight q k d0 * (A.gain s₀ (phaseSeqAux q s k d0) : ℝ) := by
        intro d0
        have h1 : ∀ a : Fin q, piWeight q k d0 * phaseProb q a *
            (A.gain s₀ (phaseSeqAux q s k d0) : ℝ) =
            (piWeight q k d0 * (A.gain s₀ (phaseSeqAux q s k d0) : ℝ)) * phaseProb q a :=
          fun _ => by ring
        simp_rw [h1, ← Finset.mul_sum, sum_phaseProb hq, mul_one]
      simp_rw [hrew]
      exact ih
    have hpart2 : (∑ d0 : Fin k → Fin q, ∑ a : Fin q,
        piWeight q k d0 * phaseProb q a *
          (scheduleGain (A.runChoicesFrom s₀ (phaseSeqAux q s k d0)
            (phase q s k (a.val + 1))) : ℝ)) ≤
        B * (2 : ℝ) ^ (-(q : ℤ) + 2) := by
      have hinner : ∀ d0 : Fin k → Fin q, ∑ a : Fin q,
          piWeight q k d0 * phaseProb q a *
            (scheduleGain (A.runChoicesFrom s₀ (phaseSeqAux q s k d0)
              (phase q s k (a.val + 1))) : ℝ) ≤
          piWeight q k d0 * (B * (2 : ℝ) ^ (-(q : ℤ) + 2)) := by
        intro d0
        have hrew : ∀ a : Fin q, piWeight q k d0 * phaseProb q a *
            (scheduleGain (A.runChoicesFrom s₀ (phaseSeqAux q s k d0)
              (phase q s k (a.val + 1))) : ℝ) =
            piWeight q k d0 * (phaseProb q a *
              (scheduleGain (A.runChoicesFrom s₀ (phaseSeqAux q s k d0)
                (phase q s k (a.val + 1))) : ℝ)) := fun _ => by ring
        simp_rw [hrew, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (lem_lb_det_single_phase hm hs₀ (validSeq_phaseSeqAux hmq d0) A k)
          (piWeight_nonneg hq d0)
      calc (∑ d0 : Fin k → Fin q, ∑ a : Fin q,
              piWeight q k d0 * phaseProb q a *
                (scheduleGain (A.runChoicesFrom s₀ (phaseSeqAux q s k d0)
                  (phase q s k (a.val + 1))) : ℝ))
          ≤ ∑ d0 : Fin k → Fin q, piWeight q k d0 * (B * (2 : ℝ) ^ (-(q : ℤ) + 2)) :=
            Finset.sum_le_sum fun d0 _ => hinner d0
        _ = (∑ d0 : Fin k → Fin q, piWeight q k d0) * (B * (2 : ℝ) ^ (-(q : ℤ) + 2)) :=
            (Finset.sum_mul _ _ _).symm
        _ = B * (2 : ℝ) ^ (-(q : ℤ) + 2) := by rw [sum_piWeight hq, one_mul]
    push_cast
    linarith

/-- **Total deterministic upper bound (sum of Lemma 5 over `2n` phases)**: for every
deterministic algorithm `A` and valid initial state `s₀ ∈ [-B, B]`,
`E_{σ ~ π_n}[A(σ)] ≤ B * 2^(-q + 3) * n`. -/
theorem lem_lb_det_total {B m s₀ : ℝ} (hm : 4 ≤ m)
    (hs₀ : ValidState B s₀) (A : DetAlg B m) (n : ℕ) :
    ∑ durs : Fin (2 * n) → Fin (lbQ m),
      piWeight (lbQ m) (2 * n) durs * (A.gain s₀ (phaseSeq (lbQ m) (lbS B m) n durs) : ℝ) ≤
      B * (2 : ℝ) ^ (-(lbQ m : ℤ) + 3) * (n : ℝ) := by
  have h := lem_lb_det_aux hm hs₀ A (2 * n)
  have hpow : (2 * n : ℕ) * (B * (2 : ℝ) ^ (-(lbQ m : ℤ) + 2)) =
      B * (2 : ℝ) ^ (-(lbQ m : ℤ) + 3) * (n : ℝ) := by
    have h2 : (2 : ℝ) ^ (-(lbQ m : ℤ) + 2) * 2 = (2 : ℝ) ^ (-(lbQ m : ℤ) + 3) := by
      rw [← zpow_add_one₀ (by norm_num)]
      congr 1; ring
    push_cast
    calc 2 * (n : ℝ) * (B * (2 : ℝ) ^ (-(lbQ m : ℤ) + 2))
        = B * ((2 : ℝ) ^ (-(lbQ m : ℤ) + 2) * 2) * (n : ℝ) := by ring
      _ = B * (2 : ℝ) ^ (-(lbQ m : ℤ) + 3) * (n : ℝ) := by rw [h2]
  exact h.trans_eq hpow

/-! ### Theorem 4 (`\label{thm:rand_lb}`, `main.tex:758-778`): Yao's principle & `Ω(log m)` -/

/-- Sign-flipped deterministic algorithm: negates initial state and all incoming items. -/
private def DetAlg.neg {B m : ℝ} (A : DetAlg B m) : DetAlg B m where
  decide s₀ hist x := A.decide (-s₀) (hist.map Neg.neg) (-x)
  valid_run s₀ hs₀ σ hσ := by
    have hs₀' : ValidState B (-s₀) := validState_neg_iff.mpr hs₀
    have hσ' : ValidSeq m (σ.map Neg.neg) := validSeq_map_neg hσ
    have hv := A.valid_run (-s₀) hs₀' (σ.map Neg.neg) hσ'
    rw [← validSchedule_neg_iff (B := B) (s := s₀)]
    have hmap : (List.range (σ.map Neg.neg).length).map (fun i =>
        A.decide (-s₀) ((σ.map Neg.neg).take i) ((σ.map Neg.neg).getD i 0)) =
        (List.range σ.length).map (fun i =>
          A.decide (-s₀) ((σ.take i).map Neg.neg) (-(σ.getD i 0))) := by
      rw [List.length_map]
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      rw [List.map_take]
      congr 1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
        Option.map_some, Option.getD_some]
    rwa [hmap] at hv

private theorem DetAlg.gain_neg {B m : ℝ} (A : DetAlg B m) (s₀ : ℝ) (σ : List ℝ) :
    A.neg.gain s₀ σ = A.gain (-s₀) (σ.map Neg.neg) := by
  apply DetAlg.gain_eq_of_runChoices_eq
  rw [A.neg.runChoices_eq_range_map, A.runChoices_eq_range_map]
  rw [List.length_map]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  dsimp [DetAlg.neg]
  rw [List.map_take]
  congr 1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some]

private theorem thm_rand_lb_q_of_nonpos {B m s₀ c : ℝ} (hm : 4 ≤ m) (hmB : m ≤ 2 * B)
    (hs₀ : ValidState B s₀) (hs₀_le : s₀ ≤ 0) (μ : RandAlg B m)
    (hcomp : μ.IsCompetitiveFrom s₀ c) :
    (lbQ m : ℝ) / 8 ≤ c := by
  have hB : 0 < B := by linarith
  have hq : 0 < lbQ m := lbQ_pos hm
  have hmq : (2 : ℝ) ^ (lbQ m) ≤ m := (two_pow_lbQ_le hm).trans (by linarith)
  have hc_ge1 : 1 ≤ c := competitive_ratio_ge_one (by linarith) (by linarith) hs₀ μ hcomp
  have hc0 : 0 ≤ c := by linarith
  rcases hcomp with ⟨β, hβ⟩
  -- For every n : ℕ, average the competitiveness inequality over σ ~ π_n (Yao's principle)
  have hforall_n : ∀ n : ℕ,
      B * (2 : ℝ) ^ (-(lbQ m : ℤ)) * (lbQ m : ℝ) * (n : ℝ) - β ≤
      c * (B * (2 : ℝ) ^ (-(lbQ m : ℤ) + 3) * (n : ℝ)) := by
    intro n
    set q := lbQ m
    set s := lbS B m
    -- 1. Average the competitiveness bound over π_n
    have havg : ∑ durs : Fin (2 * n) → Fin q,
          piWeight q (2 * n) durs * ((optGain B s₀ (phaseSeq q s n durs) : ℝ) - β) ≤
        ∑ durs : Fin (2 * n) → Fin q,
          piWeight q (2 * n) durs * (c * μ.expectedGain s₀ (phaseSeq q s n durs)) :=
      Finset.sum_le_sum fun durs _ =>
        mul_le_mul_of_nonneg_left (hβ (phaseSeq q s n durs) (validSeq_phaseSeq hmq durs))
          (piWeight_nonneg hq durs)
    -- 2. Simplify LHS using Lemma 4 and ∑ piWeight = 1
    have hlhs : B * (2 : ℝ) ^ (-(q : ℤ)) * (q : ℝ) * (n : ℝ) - β ≤
        ∑ durs : Fin (2 * n) → Fin q,
          piWeight q (2 * n) durs * ((optGain B s₀ (phaseSeq q s n durs) : ℝ) - β) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_piWeight hq, one_mul]
      linarith [lem_lb_off_bound hm hmB hs₀ hs₀_le n]
    -- 3. Interchange finite sum over durs and tsum over A ∈ DetAlg B m (Fubini / Tonelli)
    have hrhs_comm : ∑ durs : Fin (2 * n) → Fin q,
          piWeight q (2 * n) durs * μ.expectedGain s₀ (phaseSeq q s n durs) =
        ∑' A : DetAlg B m, (μ A).toReal *
          ∑ durs : Fin (2 * n) → Fin q,
            piWeight q (2 * n) durs * (A.gain s₀ (phaseSeq q s n durs) : ℝ) := by
      have hsumm : ∀ durs : Fin (2 * n) → Fin q,
          Summable (fun A : DetAlg B m =>
            piWeight q (2 * n) durs * ((μ A).toReal * (A.gain s₀ (phaseSeq q s n durs) : ℝ))) :=
        fun durs => (μ.summable_expectedGain s₀ (phaseSeq q s n durs)).mul_left _
      have hpull : ∀ durs : Fin (2 * n) → Fin q,
          piWeight q (2 * n) durs * μ.expectedGain s₀ (phaseSeq q s n durs) =
          ∑' A : DetAlg B m,
            piWeight q (2 * n) durs * ((μ A).toReal * (A.gain s₀ (phaseSeq q s n durs) : ℝ)) :=
        fun durs => μ.mul_expectedGain _ _ _
      simp_rw [hpull]
      rw [← Summable.tsum_finsetSum (fun durs _ => hsumm durs)]
      refine tsum_congr fun A => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun durs _ => by ring
    -- 4. Bound the tsum using Lemma 5 (lem_lb_det_total)
    have hrhs_bound : ∑ durs : Fin (2 * n) → Fin q,
          piWeight q (2 * n) durs * μ.expectedGain s₀ (phaseSeq q s n durs) ≤
        B * (2 : ℝ) ^ (-(q : ℤ) + 3) * (n : ℝ) := by
      rw [hrhs_comm]
      have hsumm_lhs : Summable (fun A : DetAlg B m => (μ A).toReal *
          ∑ durs : Fin (2 * n) → Fin q,
            piWeight q (2 * n) durs * (A.gain s₀ (phaseSeq q s n durs) : ℝ)) := by
        refine Summable.of_nonneg_of_le (fun A => ?_) (fun A => ?_)
          ((μ.summable_toReal).mul_right (B * (2 : ℝ) ^ (-(q : ℤ) + 3) * (n : ℝ)))
        · exact mul_nonneg ENNReal.toReal_nonneg
            (Finset.sum_nonneg fun durs _ =>
              mul_nonneg (piWeight_nonneg hq durs) (Nat.cast_nonneg _))
        · exact mul_le_mul_of_nonneg_left (lem_lb_det_total hm hs₀ A n) ENNReal.toReal_nonneg
      calc ∑' A : DetAlg B m, (μ A).toReal *
              ∑ durs : Fin (2 * n) → Fin q,
                piWeight q (2 * n) durs * (A.gain s₀ (phaseSeq q s n durs) : ℝ)
          ≤ ∑' A : DetAlg B m, (μ A).toReal * (B * (2 : ℝ) ^ (-(q : ℤ) + 3) * (n : ℝ)) :=
            hsumm_lhs.tsum_le_tsum
              (fun A => mul_le_mul_of_nonneg_left (lem_lb_det_total hm hs₀ A n)
                ENNReal.toReal_nonneg)
              ((μ.summable_toReal).mul_right _)
        _ = (∑' A : DetAlg B m, (μ A).toReal) * (B * (2 : ℝ) ^ (-(q : ℤ) + 3) * (n : ℝ)) :=
            tsum_mul_right
        _ = B * (2 : ℝ) ^ (-(q : ℤ) + 3) * (n : ℝ) := by rw [μ.tsum_toReal, one_mul]
    have hrhs_c : ∑ durs : Fin (2 * n) → Fin q,
          piWeight q (2 * n) durs * (c * μ.expectedGain s₀ (phaseSeq q s n durs)) =
        c * ∑ durs : Fin (2 * n) → Fin q,
          piWeight q (2 * n) durs * μ.expectedGain s₀ (phaseSeq q s n durs) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hrhs_c] at havg
    exact hlhs.trans (havg.trans (mul_le_mul_of_nonneg_left hrhs_bound hc0))
  -- Take n → ∞ using Archimedean property
  by_contra hlt
  push Not at hlt
  have hpow3 : (2 : ℝ) ^ (-(lbQ m : ℤ) + 3) = 8 * (2 : ℝ) ^ (-(lbQ m : ℤ)) := by
    rw [zpow_add₀ (by norm_num)]
    norm_num; ring
  have hcoef_pos : 0 < B * (2 : ℝ) ^ (-(lbQ m : ℤ)) * ((lbQ m : ℝ) - 8 * c) := by
    have hpos1 : 0 < B * (2 : ℝ) ^ (-(lbQ m : ℤ)) := by positivity
    have hpos2 : 0 < (lbQ m : ℝ) - 8 * c := by linarith
    exact mul_pos hpos1 hpos2
  obtain ⟨n, hn⟩ := exists_nat_gt (β / (B * (2 : ℝ) ^ (-(lbQ m : ℤ)) * ((lbQ m : ℝ) - 8 * c)))
  have hhn : β < (n : ℝ) * (B * (2 : ℝ) ^ (-(lbQ m : ℤ)) * ((lbQ m : ℝ) - 8 * c)) :=
    (div_lt_iff₀ hcoef_pos).mp hn
  have hn_ineq := hforall_n n
  rw [hpow3] at hn_ineq
  linarith [show (n : ℝ) * (B * (2 : ℝ) ^ (-(lbQ m : ℤ)) * ((lbQ m : ℝ) - 8 * c)) =
      B * (2 : ℝ) ^ (-(lbQ m : ℤ)) * (lbQ m : ℝ) * (n : ℝ) -
        c * (B * (8 * (2 : ℝ) ^ (-(lbQ m : ℤ))) * (n : ℝ)) by ring]

/-- **Theorem 4 (`\label{thm:rand_lb}`, explicit `q / 8` bound, `main.tex:668-670, 758-778`)**:
for any `4 ≤ m ≤ 2B`, any valid initial state `s₀ ∈ [-B, B]`, and any randomized online algorithm
`μ`, if `μ` is `c`-competitive from `s₀`, then `c ≥ q / 8` where `q = ⌊log₂(m / 2)⌋`. -/
theorem thm_rand_lb_q {B m s₀ c : ℝ} (hm : 4 ≤ m) (hmB : m ≤ 2 * B)
    (hs₀ : ValidState B s₀) (μ : RandAlg B m) (hcomp : μ.IsCompetitiveFrom s₀ c) :
    (lbQ m : ℝ) / 8 ≤ c := by
  by_cases hs₀_le : s₀ ≤ 0
  · exact thm_rand_lb_q_of_nonpos hm hmB hs₀ hs₀_le μ hcomp
  · push Not at hs₀_le
    -- Reduce s₀ > 0 to -s₀ ≤ 0 by negating every deterministic algorithm in the support of μ
    let μ' : RandAlg B m := PMF.map DetAlg.neg μ
    have hcomp' : μ'.IsCompetitiveFrom (-s₀) c := by
      rcases hcomp with ⟨β, hβ⟩
      refine ⟨β, fun σ hσ => ?_⟩
      have hσ_neg : ValidSeq m (σ.map Neg.neg) := validSeq_map_neg hσ
      have hbound := hβ (σ.map Neg.neg) hσ_neg
      have hopt : optGain B (-s₀) σ = optGain B s₀ (σ.map Neg.neg) := by
        have := optGain_neg B (-s₀) σ
        rw [neg_neg] at this
        exact this.symm
      have hexp : μ'.expectedGain (-s₀) σ = μ.expectedGain s₀ (σ.map Neg.neg) := by
        -- Use ENNReal.tsum_comm / PMF.map_apply via ofReal to avoid needing injectivity of neg
        have h_enn : ENNReal.ofReal (μ'.expectedGain (-s₀) σ) =
            ENNReal.ofReal (μ.expectedGain s₀ (σ.map Neg.neg)) := by
          rw [μ'.ofReal_expectedGain, μ.ofReal_expectedGain]
          dsimp [μ']
          simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
          rw [tsum_comm]
          refine tsum_congr fun A => ?_
          rw [tsum_eq_single A.neg]
          · simp [DetAlg.gain_neg]
          · intro A' hA'
            simp [hA']
        have h1 := congrArg ENNReal.toReal h_enn
        rwa [ENNReal.toReal_ofReal (μ'.expectedGain_nonneg _ _),
          ENNReal.toReal_ofReal (μ.expectedGain_nonneg _ _)] at h1
      rw [hopt, hexp]
      exact hbound
    exact thm_rand_lb_q_of_nonpos hm hmB (validState_neg_iff.mpr hs₀)
      (by linarith) μ' hcomp'

/-- **Theorem 4 (`\label{thm:rand_lb}`, explicit `Ω(log m)` bound, `main.tex:758-762`)**:
for all `1 ≤ B`, `1 ≤ m ≤ 2B`, any valid initial state `s₀ ∈ [-B, B]`, and any randomized
online algorithm `μ`, if `μ` is `c`-competitive from `s₀`, then `log₂ m / 24 ≤ c`
(equivalently `ln m / (24 * ln 2) ≤ c`). -/
theorem thm_rand_lb {B m s₀ c : ℝ} (hB : 1 ≤ B) (hm1 : 1 ≤ m) (hmB : m ≤ 2 * B)
    (hs₀ : ValidState B s₀) (μ : RandAlg B m) (hcomp : μ.IsCompetitiveFrom s₀ c) :
    Real.logb 2 m / 24 ≤ c := by
  by_cases hm4 : 4 ≤ m
  · have hq := thm_rand_lb_q hm4 hmB hs₀ μ hcomp
    have hlog := logb_le_three_mul_lbQ hm4
    linarith
  · push Not at hm4
    have hc1 : 1 ≤ c := competitive_ratio_ge_one hB hm1 hs₀ μ hcomp
    have hlog_le2 : Real.logb 2 m ≤ 2 := by
      have h1 : Real.logb 2 m ≤ Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) (by norm_num; linarith)
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1
      norm_num at h1
      exact h1
    linarith

/-- **Matching `Ω(log B)` lower bound (`main.tex:154, 280`)**: setting `m = B / ln B` for any
`B ≥ 4.1`, every randomized online algorithm has competitive ratio at least `log₂ B / 48`
(asymptotically matching the `16 * ln B` upper bound of `Exp` in Theorem 3). -/
theorem thm_rand_lb_logB {B s₀ c : ℝ} (hB : 4.1 ≤ B) (hs₀ : ValidState B s₀)
    (μ : RandAlg B (scaleParam B)) (hcomp : μ.IsCompetitiveFrom s₀ c) :
    Real.logb 2 B / 48 ≤ c := by
  have hBe : Real.exp 1 < B := by linarith [Real.exp_one_lt_d9]
  have hBpos : 0 < B := by linarith
  have hlog_gt1 : 1 < Real.log B := (Real.lt_log_iff_exp_lt hBpos).mpr hBe
  have hlog_pos : 0 < Real.log B := by linarith
  have hlog_leB : Real.log B ≤ B := by linarith [Real.log_le_sub_one_of_pos hBpos]
  have hm1 : 1 ≤ scaleParam B := (le_scaleParam_iff (by linarith)).mpr (by linarith)
  have hmB : scaleParam B ≤ 2 * B := by linarith [scaleParam_lt hBe]
  have hlb := thm_rand_lb (by linarith) hm1 hmB hs₀ μ hcomp
  -- Show log₂(B / ln B) ≥ (1 / 2) * log₂ B via ln(ln B) ≤ (1 / 2) * ln B
  have hloglog : Real.log (Real.log B) ≤ Real.log B / 2 := by
    have hsub := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.log B / 2)
    have hdiv : Real.log (Real.log B / 2) = Real.log (Real.log B) - Real.log 2 :=
      Real.log_div hlog_pos.ne' (by norm_num)
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    linarith
  have hlog_b : Real.log B / 2 ≤ Real.log (scaleParam B) := by
    rw [log_scaleParam (by linarith)]
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_b : Real.logb 2 B / 2 ≤ Real.logb 2 (scaleParam B) := by
    rw [Real.logb, Real.logb]
    have : Real.log B / Real.log 2 / 2 = (Real.log B / 2) / Real.log 2 := by ring
    rw [this]
    exact div_le_div_of_nonneg_right hlog_b hlog2_pos.le
  linarith

/-- Joint non-vacuity witness for Theorems 3 and 4: at `B = 100`, `m = 4`, `s₀ = 0`, the hypotheses
of both the upper bound (`4.1 ≤ B`, `m ≤ B / ln B`) and the randomized lower bound
(`4 ≤ m ≤ 2B`, `ValidState B s₀`, existence of a competitive randomized algorithm `μ`) hold
simultaneously, yielding `log₂ 4 / 24 ≤ 16 * ln 100` (and likewise at `m = B / ln B`). -/
theorem lowerBound_nonvacuous :
    ∃ (μ : RandAlg 100 4) (c : ℝ),
      ValidState 100 0 ∧ μ.IsCompetitiveFrom 0 c ∧
        (lbQ 4 : ℝ) / 8 ≤ c ∧ Real.logb 2 4 / 24 ≤ c := by
  have hB : (4.1 : ℝ) ≤ 100 := by norm_num
  have hlog100_le5 : Real.log 100 ≤ 5 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2.7 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he 5
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  have hm : (4 : ℝ) ≤ scaleParam 100 := by
    rw [le_scaleParam_iff (by norm_num)]
    linarith
  have hs₀ : ValidState 100 0 := validState_zero (by norm_num)
  let μ : RandAlg 100 4 := PMF.pure (expAlg hB hm)
  have hcomp : μ.IsCompetitiveFrom 0 (16 * Real.log 100) := by
    rcases thm_det_logB hB hm with ⟨β, hβ⟩
    exact ⟨β, fun σ hσ => by
      simpa [μ, RandAlg.expectedGain_pure] using hβ 0 hs₀ σ hσ⟩
  exact ⟨μ, 16 * Real.log 100, hs₀, hcomp,
    thm_rand_lb_q (by norm_num) (by norm_num) hs₀ μ hcomp,
    thm_rand_lb (by norm_num) (by norm_num) (by norm_num) hs₀ μ hcomp⟩

end Papers.arxiv_2604_08205
