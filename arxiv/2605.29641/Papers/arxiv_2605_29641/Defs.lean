module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nanshan Jia, Ramesh Johari, Nian Si, Zeyu
   Zheng, "Experimentation for Different Scheduling Policies on Queues: Mixed Differences-in-Q
   Estimators Based on Little's Law", arXiv:2605.29641 (v2), https://arxiv.org/abs/2605.29641.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Parallel-Server Queueing States, Instantaneous Costs, and GTE Functionals

Foundational state representations, discrete layer-cake tail-sum identities, instantaneous
queue-length and conditional response-time cost functionals, and global treatment effect (GTE)
definitions for `N`-server parallel queueing experimentation (`arXiv:2605.29641v2`).

## Main definitions

* `Papers.«arxiv-2605.29641».QueueConfig`, `Papers.«arxiv-2605.29641».serverTailProp`:
  server queue-length configurations `Fin N → ℕ` and empirical tail proportions `s_i(q)`.
* `Papers.«arxiv-2605.29641».IsSupermarketState`,
  `Papers.«arxiv-2605.29641».IsFiniteSupermarketState`,
  `Papers.«arxiv-2605.29641».queueOfTailState`: supermarket tail-state space and canonical sorted
  server-queue reconstruction.
* `Papers.«arxiv-2605.29641».avgQueueCost`, `Papers.«arxiv-2605.29641».tailStateQueueCost`,
  `Papers.«arxiv-2605.29641».serverResponseCost`, `Papers.«arxiv-2605.29641».policyResponseCost`:
  instantaneous queue-length and response-time cost functionals.
* `Papers.«arxiv-2605.29641».gteResponse`, `Papers.«arxiv-2605.29641».gteQueue`: response-time
  and queue-length global treatment effect functionals.

## Main results

* `Papers.«arxiv-2605.29641».isFiniteSupermarketState_iff_eventually_zero` and
  `Papers.«arxiv-2605.29641».serverTailProp_queueOfTailState`: eventual-vanishing equivalence and
  surjectivity of `serverTailProp` onto finite supermarket tail states.
* `Papers.«arxiv-2605.29641».tailStateQueueCost_serverTailProp`: discrete layer-cake identity
  equating tail-sum queue cost with server-average queue length.
* `Papers.«arxiv-2605.29641».gteResponse_eq_gteQueue_of_littlesLaw`: algebraic equivalence of
  response-time and queue-length GTEs under stationary Little's Law.

## Source correspondence

* `paper.tex` §3 (`\label{Problem Setting}`, `\label{def si}`,
  `\label{def GTE}`, `\label{def GTE queue}`, `\label{prob:little'slaw}`).
* Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_29641

/-! ### Server queue configurations and empirical tail proportions -/

/-- Configuration of queue lengths (including any task in service) across `N` parallel servers. -/
abbrev QueueConfig (N : ℕ) : Type := Fin N → ℕ

/-- Empirical tail proportion `s_i(q)` of servers hosting at least `i` tasks. -/
def serverTailProp {N : ℕ} (q : Fin N → ℕ) (i : ℕ) : ℝ :=
  ((Finset.univ.filter fun j : Fin N ↦ i ≤ q j).card : ℝ) / (N : ℝ)
/-- Unapplied equation for `serverTailProp`. -/
theorem serverTailProp_def {N : ℕ} (q : Fin N → ℕ) : serverTailProp q =
    fun i ↦ ((Finset.univ.filter fun j : Fin N ↦ i ≤ q j).card : ℝ) / (N : ℝ) := by rfl
/-- Pointwise evaluation formula for `serverTailProp`. -/
@[grind =] theorem serverTailProp_apply {N : ℕ} (q : Fin N → ℕ) (i : ℕ) : serverTailProp q i =
    ((Finset.univ.filter fun j : Fin N ↦ i ≤ q j).card : ℝ) / (N : ℝ) := by rfl

/-- Every server has at least `0` tasks, so `s_0(q) = 1` whenever `0 < N`. -/
@[simp, grind =] theorem serverTailProp_zero {N : ℕ} (hN : 0 < N) (q : Fin N → ℕ) :
    serverTailProp q 0 = 1 := by
  rw [serverTailProp_apply]
  have hfilter : (Finset.univ.filter fun j : Fin N ↦ 0 ≤ q j) = Finset.univ := by ext j; simp
  rw [hfilter, Finset.card_univ, Fintype.card_fin]
  exact div_self (Nat.cast_ne_zero.mpr hN.ne')

/-- Empirical tail proportions are nonnegative. -/
theorem serverTailProp_nonneg {N : ℕ} (q : Fin N → ℕ) (i : ℕ) : 0 ≤ serverTailProp q i := by
  rw [serverTailProp_apply]; positivity

/-- Empirical tail proportions are bounded above by `1`. -/
theorem serverTailProp_le_one {N : ℕ} (q : Fin N → ℕ) (i : ℕ) : serverTailProp q i ≤ 1 := by
  rw [serverTailProp_apply]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hcard : (Finset.univ.filter fun j : Fin N ↦ i ≤ q j).card ≤ N := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun j ↦ i ≤ q j)
    exact (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hcard)

/-- The empirical tail sequence `i ↦ s_i(q)` is antitone. -/
theorem antitone_serverTailProp {N : ℕ} (q : Fin N → ℕ) : Antitone (serverTailProp q) := by
  intro i₁ i₂ hi
  rw [serverTailProp_apply, serverTailProp_apply]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun j hj ↦ ?_))
    (Nat.cast_nonneg N)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact le_trans hi hj

/-- Above the maximum server queue length, the empirical tail proportion vanishes. -/
theorem serverTailProp_eq_zero_of_gt {N : ℕ} {q : Fin N → ℕ} {i : ℕ}
    (hi : ∀ j : Fin N, q j < i) : serverTailProp q i = 0 := by
  rw [serverTailProp_apply]
  have hfilter : (Finset.univ.filter fun j : Fin N ↦ i ≤ q j) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_le]
    exact hi j
  simp [hfilter]

/-- Every finite-system empirical tail sequence has finite support and is therefore summable. -/
theorem summable_serverTailProp {N : ℕ} (q : Fin N → ℕ) : Summable (serverTailProp q) := by
  refine summable_of_ne_finset_zero (s := Finset.range (Finset.univ.sup q + 1)) fun i hi ↦ ?_
  rw [Finset.mem_range, not_lt] at hi
  exact serverTailProp_eq_zero_of_gt fun j ↦
    lt_of_le_of_lt (Finset.le_sup (f := q) (Finset.mem_univ j))
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hi)

/-- Sequences in the `N`-server supermarket tail-state space `𝒮` with `s_0 = 1`,
`1 = s_0 ≥ s_1 ≥ s_2 ≥ ⋯ ≥ 0`, and `{0, …, N}/N` grid values. -/
def IsSupermarketState (N : ℕ) (s : ℕ → ℝ) : Prop :=
  s 0 = 1 ∧ Antitone s ∧ (∀ i, 0 ≤ s i) ∧ ∀ i, ∃ k : ℕ, k ≤ N ∧ s i = (k : ℝ) / (N : ℝ)
/-- Unapplied equation for `IsSupermarketState`. -/
theorem isSupermarketState_def : IsSupermarketState = fun N s ↦ s 0 = 1 ∧ Antitone s ∧
    (∀ i, 0 ≤ s i) ∧ ∀ i, ∃ k : ℕ, k ≤ N ∧ s i = (k : ℝ) / (N : ℝ) := by rfl
/-- Logical unfolding equivalence for `IsSupermarketState`. -/
@[simp, grind =] theorem isSupermarketState_iff {N : ℕ} {s : ℕ → ℝ} : IsSupermarketState N s ↔
    s 0 = 1 ∧ Antitone s ∧ (∀ i, 0 ≤ s i) ∧ ∀ i, ∃ k : ℕ, k ≤ N ∧ s i = (k : ℝ) / (N : ℝ) := by
  rfl

/-- Supermarket tail states representing finite total backlog (`s_i → 0` as `i → ∞`). -/
def IsFiniteSupermarketState (N : ℕ) (s : ℕ → ℝ) : Prop :=
  IsSupermarketState N s ∧ Filter.Tendsto s Filter.atTop (nhds 0)
/-- Unapplied equation for `IsFiniteSupermarketState`. -/
theorem isFiniteSupermarketState_def : IsFiniteSupermarketState =
    fun N s ↦ IsSupermarketState N s ∧ Filter.Tendsto s Filter.atTop (nhds 0) := by rfl
/-- Logical unfolding equivalence for `IsFiniteSupermarketState`. -/
@[simp, grind =] theorem isFiniteSupermarketState_iff {N : ℕ} {s : ℕ → ℝ} :
    IsFiniteSupermarketState N s ↔
      IsSupermarketState N s ∧ Filter.Tendsto s Filter.atTop (nhds 0) := by rfl

/-- Every server configuration on `N > 0` servers induces a finite supermarket tail state. -/
theorem isFiniteSupermarketState_serverTailProp {N : ℕ} (hN : 0 < N) (q : Fin N → ℕ) :
    IsFiniteSupermarketState N (serverTailProp q) := by
  rw [isFiniteSupermarketState_iff, isSupermarketState_iff]
  refine ⟨⟨serverTailProp_zero hN q, antitone_serverTailProp q, serverTailProp_nonneg q,
    fun i ↦ ⟨(Finset.univ.filter fun j : Fin N ↦ i ≤ q j).card, ?_, rfl⟩⟩,
    (summable_serverTailProp q).tendsto_atTop_zero⟩
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun j ↦ i ≤ q j)

/-- Because tail proportions take values in `{0, 1/N, …, 1}`, convergence to `0` is equivalent
to eventual vanishing. -/
theorem isFiniteSupermarketState_iff_eventually_zero {N : ℕ} (hN : 0 < N) (s : ℕ → ℝ) :
    IsFiniteSupermarketState N s ↔ IsSupermarketState N s ∧ ∃ M : ℕ, ∀ i ≥ M, s i = 0 := by
  rw [isFiniteSupermarketState_iff]
  refine and_congr_right fun hs ↦ ⟨fun hlim ↦ ?_, fun ⟨M, hM⟩ ↦
    tendsto_atTop_of_eventually_const (i₀ := M) hM⟩
  rcases (isSupermarketState_iff.mp hs).2.2 with ⟨_, hgrid⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  rcases Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hpos)) with ⟨M, hM⟩
  refine ⟨M, fun i hi ↦ ?_⟩
  rcases hgrid i with ⟨k, _, hsi⟩
  have hklt : (k : ℝ) < 1 := (div_lt_div_iff_of_pos_right hN').mp (hsi ▸ hM i hi)
  have hk0 : k = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hklt)
  simp [hsi, hk0]

/-- Every finite supermarket state on `N > 0` servers is summable. -/
theorem IsFiniteSupermarketState.summable {N : ℕ} (hN : 0 < N) {s : ℕ → ℝ}
    (hs : IsFiniteSupermarketState N s) : Summable s := by
  rcases ((isFiniteSupermarketState_iff_eventually_zero hN s).mp hs).2 with ⟨M, hM⟩
  exact summable_of_ne_finset_zero (s := Finset.range M) fun i hi ↦
    hM i (not_lt.mp (Finset.mem_range.not.mp hi))

/-- Canonical non-increasing server queue configuration reconstructed from a tail state `s`:
server `j` receives queue length `sup {m : ℕ | j < N * s_m}`. -/
def queueOfTailState (N : ℕ) (s : ℕ → ℝ) (j : Fin N) : ℕ :=
  sSup {m : ℕ | (j.1 : ℝ) < (N : ℝ) * s m}
/-- Unapplied equation for `queueOfTailState`. -/
theorem queueOfTailState_def (N : ℕ) (s : ℕ → ℝ) :
    queueOfTailState N s = fun j ↦ sSup {m : ℕ | (j.1 : ℝ) < (N : ℝ) * s m} := by rfl
/-- Pointwise evaluation formula for `queueOfTailState`. -/
@[grind =] theorem queueOfTailState_apply (N : ℕ) (s : ℕ → ℝ) (j : Fin N) :
    queueOfTailState N s j = sSup {m : ℕ | (j.1 : ℝ) < (N : ℝ) * s m} := by rfl

private theorem le_queueOfTailState_iff {N : ℕ} (hN : 0 < N) {s : ℕ → ℝ}
    (hs : IsFiniteSupermarketState N s) (j : Fin N) (i : ℕ) :
    i ≤ queueOfTailState N s j ↔ (j.1 : ℝ) < (N : ℝ) * s i := by
  rcases (isFiniteSupermarketState_iff_eventually_zero hN s).mp hs with ⟨hsup, M, hM⟩
  rcases isSupermarketState_iff.mp hsup with ⟨hs0, hanti, _, _⟩
  let A : Set ℕ := {m : ℕ | (j.1 : ℝ) < (N : ℝ) * s m}
  have h0 : 0 ∈ A := by
    change (j.1 : ℝ) < (N : ℝ) * s 0
    rw [hs0, mul_one]; exact Nat.cast_lt.mpr j.isLt
  have hbdd : BddAbove A := ⟨M, fun m hm ↦ by
    by_contra hlt
    have hm' : (j.1 : ℝ) < (N : ℝ) * s m := hm
    have hlt0 : (j.1 : ℝ) < 0 := by simpa [hM m (by omega)] using hm'
    exact (not_lt_of_ge (Nat.cast_nonneg j.1)) hlt0⟩
  rw [queueOfTailState_apply]
  refine ⟨fun hi ↦ ?_, fun hi ↦ le_csSup hbdd hi⟩
  exact lt_of_lt_of_le (Nat.sSup_mem ⟨0, h0⟩ hbdd)
    (mul_le_mul_of_nonneg_left (hanti hi) (Nat.cast_nonneg N))

private theorem card_fin_lt_eq {N k : ℕ} (hk : k ≤ N) :
    (Finset.univ.filter fun j : Fin N ↦ j.1 < k).card = k := by
  have hmap : (Finset.univ : Finset (Fin k)).map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ =
      Finset.univ.filter fun j : Fin N ↦ j.1 < k := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
      Finset.mem_filter]
    exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ m.isLt, fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩⟩
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Canonical queue reconstruction `queueOfTailState N s` is sorted in non-increasing order. -/
theorem antitone_queueOfTailState {N : ℕ} (hN : 0 < N) {s : ℕ → ℝ}
    (hs : IsFiniteSupermarketState N s) : Antitone (queueOfTailState N s) := by
  intro j₁ j₂ hj
  rw [le_queueOfTailState_iff hN hs]
  exact lt_of_le_of_lt (Nat.cast_le.mpr hj)
    ((le_queueOfTailState_iff hN hs j₂ (queueOfTailState N s j₂)).mp le_rfl)

/-- Surjectivity of `serverTailProp` onto finite supermarket states: every finite supermarket
state `s` is realized as the empirical tail sequence of `queueOfTailState N s`. -/
theorem serverTailProp_queueOfTailState {N : ℕ} (hN : 0 < N) {s : ℕ → ℝ}
    (hs : IsFiniteSupermarketState N s) : serverTailProp (queueOfTailState N s) = s := by
  have hgrid := ((isSupermarketState_iff.mp hs.1).2.2).2
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext i
  rcases hgrid i with ⟨k, hk, hsi⟩
  rw [serverTailProp_apply]
  have hfilter : (Finset.univ.filter fun j : Fin N ↦ i ≤ queueOfTailState N s j) =
      Finset.univ.filter fun j : Fin N ↦ j.1 < k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [le_queueOfTailState_iff hN hs, hsi, mul_div_cancel₀ _ hN', Nat.cast_lt]
  rw [hfilter, card_fin_lt_eq hk, hsi]

/-! ### Instantaneous queue-length and response-time costs -/

/-- Instantaneous server-averaged queue length `(1 / N) * ∑_{j=1}^N q_j`. -/
def avgQueueCost {N : ℕ} (q : Fin N → ℕ) : ℝ := (1 / (N : ℝ)) * ∑ j : Fin N, (q j : ℝ)
/-- Unapplied equation for `avgQueueCost`. -/
theorem avgQueueCost_def {N : ℕ} :
    @avgQueueCost N = fun q ↦ (1 / (N : ℝ)) * ∑ j : Fin N, (q j : ℝ) := by rfl
/-- Evaluation formula for `avgQueueCost`. -/
@[grind =] theorem avgQueueCost_apply {N : ℕ} (q : Fin N → ℕ) :
    avgQueueCost q = (1 / (N : ℝ)) * ∑ j : Fin N, (q j : ℝ) := by rfl

/-- The empty queue configuration has zero average queue cost. -/
@[simp, grind =] theorem avgQueueCost_zero {N : ℕ} : avgQueueCost (0 : Fin N → ℕ) = 0 := by
  simp [avgQueueCost_apply]

/-- Instantaneous average queue cost is nonnegative. -/
theorem avgQueueCost_nonneg {N : ℕ} (q : Fin N → ℕ) : 0 ≤ avgQueueCost q := by
  rw [avgQueueCost_apply]; positivity

/-- On the single-job state `Pi.single i₀ 1`, the system-average queue length is `1 / N`. -/
theorem avgQueueCost_single_one {N : ℕ} (i₀ : Fin N) :
    avgQueueCost (Pi.single i₀ 1 : Fin N → ℕ) = 1 / (N : ℝ) := by
  let q₀ : Fin N → ℕ := Pi.single i₀ 1
  change avgQueueCost q₀ = 1 / (N : ℝ); rw [avgQueueCost_apply]
  have hsum : (∑ j : Fin N, (q₀ j : ℝ)) = 1 := by
    rw [Finset.sum_eq_single i₀]
    · simp [q₀]
    · intro j _ hj; simp [q₀, Pi.single_eq_of_ne hj]
    · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
  rw [hsum, mul_one]

/-- Instantaneous queue-length cost `c_q(s) = ∑_{i=1}^∞ s_i` on tail-proportion states. -/
def tailStateQueueCost (s : ℕ → ℝ) : ℝ := ∑' i : ℕ, s (i + 1)
/-- Unapplied equation for `tailStateQueueCost`. -/
theorem tailStateQueueCost_def : tailStateQueueCost = fun s ↦ ∑' i : ℕ, s (i + 1) := by rfl
/-- Evaluation formula for `tailStateQueueCost`. -/
@[grind =] theorem tailStateQueueCost_apply (s : ℕ → ℝ) :
    tailStateQueueCost s = ∑' i : ℕ, s (i + 1) := by rfl

/-- The identically zero sequence has zero tail-state queue cost. -/
@[simp, grind =] theorem tailStateQueueCost_zero : tailStateQueueCost 0 = 0 := by
  simp [tailStateQueueCost_apply]

private theorem sum_range_ite_succ_le_eq {M n : ℕ} (hn : n ≤ M) :
    (∑ i ∈ Finset.range M, if i + 1 ≤ n then (1 : ℝ) else 0) = (n : ℝ) := by
  rw [Finset.sum_boole]
  have hfilter : (Finset.range M).filter (fun i ↦ i + 1 ≤ n) = Finset.range n := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilter, Finset.card_range]

/-- Exact discrete layer-cake identity `(1 / N) * ∑_{j=1}^N q_j = ∑_{i=1}^∞ s_i(q)`. -/
theorem tailStateQueueCost_serverTailProp {N : ℕ} (q : Fin N → ℕ) :
    tailStateQueueCost (serverTailProp q) = avgQueueCost q := by
  rw [tailStateQueueCost_apply, avgQueueCost_apply]
  let M : ℕ := Finset.univ.sup q
  have htsum : (∑' i : ℕ, serverTailProp q (i + 1)) =
      ∑ i ∈ Finset.range M, serverTailProp q (i + 1) :=
    tsum_eq_sum fun i hi ↦ serverTailProp_eq_zero_of_gt fun j ↦
      lt_of_le_of_lt (Finset.le_sup (f := q) (Finset.mem_univ j))
        (Nat.lt_succ_of_le (not_lt.mp (Finset.mem_range.not.mp hi)))
  have hterm : ∀ i : ℕ, serverTailProp q (i + 1) =
      (1 / (N : ℝ)) * ∑ j : Fin N, if i + 1 ≤ q j then (1 : ℝ) else 0 := fun i ↦ by
    rw [serverTailProp_apply, one_div_mul_eq_div, Finset.card_filter, Nat.cast_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp
  rw [htsum]; simp_rw [hterm, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦
    sum_range_ite_succ_le_eq (Finset.le_sup (f := q) (Finset.mem_univ j))

/-- On finite supermarket states, `tailStateQueueCost s` coincides with the server-averaged
queue cost of its canonical queue configuration `queueOfTailState N s`. -/
theorem tailStateQueueCost_eq_avgQueueCost_queueOfTailState {N : ℕ} (hN : 0 < N) {s : ℕ → ℝ}
    (hs : IsFiniteSupermarketState N s) :
    tailStateQueueCost s = avgQueueCost (queueOfTailState N s) := by
  rw [← tailStateQueueCost_serverTailProp, serverTailProp_queueOfTailState hN hs]

/-- Expected FIFO conditional response-time cost `μ_i⁻¹ * (q_i + 1)` at server `i`. -/
def serverResponseCost {N : ℕ} (μ : Fin N → ℝ) (q : Fin N → ℕ) (i : Fin N) : ℝ :=
  (μ i)⁻¹ * ((q i : ℝ) + 1)
/-- Unapplied equation for `serverResponseCost`. -/
theorem serverResponseCost_def {N : ℕ} (μ : Fin N → ℝ) :
    serverResponseCost μ = fun q i ↦ (μ i)⁻¹ * ((q i : ℝ) + 1) := by rfl
/-- Pointwise evaluation formula for `serverResponseCost`. -/
@[simp, grind =] theorem serverResponseCost_apply {N : ℕ} (μ : Fin N → ℝ) (q : Fin N → ℕ)
    (i : Fin N) : serverResponseCost μ q i = (μ i)⁻¹ * ((q i : ℝ) + 1) := by rfl

/-- Strictly positive service rate `μ i` gives strictly positive conditional response cost. -/
theorem serverResponseCost_pos {N : ℕ} {μ : Fin N → ℝ} (q : Fin N → ℕ) {i : Fin N}
    (hμ : 0 < μ i) : 0 < serverResponseCost μ q i := by
  rw [serverResponseCost_apply]; positivity

/-- Policy-averaged conditional response-time cost `∑_i ρ(q)_i * μ_i⁻¹ * (q_i + 1)`. -/
def policyResponseCost {N : ℕ} (μ : Fin N → ℝ) (ρ : (Fin N → ℕ) → Fin N → ℝ)
    (q : Fin N → ℕ) : ℝ := ∑ i : Fin N, ρ q i * serverResponseCost μ q i
/-- Unapplied equation for `policyResponseCost`. -/
theorem policyResponseCost_def {N : ℕ} (μ : Fin N → ℝ) (ρ : (Fin N → ℕ) → Fin N → ℝ) :
    policyResponseCost μ ρ = fun q ↦ ∑ i : Fin N, ρ q i * serverResponseCost μ q i := by rfl
/-- Evaluation formula for `policyResponseCost`. -/
@[simp, grind =] theorem policyResponseCost_apply {N : ℕ} (μ : Fin N → ℝ)
    (ρ : (Fin N → ℕ) → Fin N → ℝ) (q : Fin N → ℕ) :
    policyResponseCost μ ρ q = ∑ i : Fin N, ρ q i * serverResponseCost μ q i := by rfl

/-- Under unit homogeneous service rates `μ ≡ 1`, `policyResponseCost` simplifies to
`∑_i ρ(q)_i * (q_i + 1)`. -/
theorem policyResponseCost_unit {N : ℕ} (ρ : (Fin N → ℕ) → Fin N → ℝ) (q : Fin N → ℕ) :
    policyResponseCost (fun _ ↦ 1) ρ q = ∑ i : Fin N, ρ q i * ((q i : ℝ) + 1) := by simp

/-! ### Global treatment effect functionals -/

/-- Response-time global treatment effect `GTE_w = C_{1,w} - C_{0,w}`. -/
def gteResponse (C₀w C₁w : ℝ) : ℝ := C₁w - C₀w
/-- Unapplied equation for `gteResponse`. -/
theorem gteResponse_def : gteResponse = fun C₀w C₁w ↦ C₁w - C₀w := by rfl
/-- Evaluation formula for `gteResponse`. -/
@[grind =] theorem gteResponse_apply (C₀w C₁w : ℝ) : gteResponse C₀w C₁w = C₁w - C₀w := by rfl
/-- Comparing identical control and treatment response-time costs yields zero GTE. -/
@[simp, grind =] theorem gteResponse_self (C : ℝ) : gteResponse C C = 0 := sub_self C

/-- Queue-length global treatment effect `GTE_q = (C_{1,q} - C_{0,q}) / λ`. -/
def gteQueue (lam C₀q C₁q : ℝ) : ℝ := (C₁q - C₀q) / lam
/-- Unapplied equation for `gteQueue`. -/
theorem gteQueue_def : gteQueue = fun lam C₀q C₁q ↦ (C₁q - C₀q) / lam := by rfl
/-- Evaluation formula for `gteQueue`. -/
@[grind =] theorem gteQueue_apply (lam C₀q C₁q : ℝ) :
    gteQueue lam C₀q C₁q = (C₁q - C₀q) / lam := by rfl
/-- Comparing identical control and treatment queue-length costs yields zero GTE. -/
@[simp, grind =] theorem gteQueue_self (lam C : ℝ) : gteQueue lam C C = 0 := by
  simp [gteQueue_apply]

/-- Equivalence of response-time GTE and arrival-rate-rescaled queue-length GTE whenever both
global regimes satisfy stationary Little's Law `C_{a,q} = λ * C_{a,w}` with `λ ≠ 0`. -/
theorem gteResponse_eq_gteQueue_of_littlesLaw {lam C₀w C₁w C₀q C₁q : ℝ} (hlam : lam ≠ 0)
    (h₀ : C₀q = lam * C₀w) (h₁ : C₁q = lam * C₁w) :
    gteResponse C₀w C₁w = gteQueue lam C₀q C₁q := by
  rw [gteResponse_apply, gteQueue_apply, h₀, h₁, ← mul_sub, mul_div_cancel_left₀ _ hlam]

/-- Partially observed arrival record `(t, a, l, ι)` for an incoming task under a Bernoulli
power-of-`d₁/d₂` experiment: arrival time `arrivalTime`, treatment indicator `action`
(`false` for control, `true` for treatment), observed queue-length tuple `observedQueues` of
dimension `d₁` or `d₂`, and assigned server index `assignedServer : Fin N`. -/
@[ext]
structure ArrivalObs (N d₁ d₂ : ℕ) where
  /-- Task arrival timestamp `t_j`. -/
  arrivalTime : ℝ
  /-- Realized policy assignment `a(t_j)` (`false` = control `0`, `true` = treatment `1`). -/
  action : Bool
  /-- Observed queue lengths `l(t_j^-, a(t_j))` on the sampled servers. -/
  observedQueues : Fin (if action then d₂ else d₁) → ℕ
  /-- Assigned server `ι(t_j) ∈ Fin N`. -/
  assignedServer : Fin N

end Papers.arxiv_2605_29641
