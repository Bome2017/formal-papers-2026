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

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2605_29641.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Server Scheduling Policies and Order-Statistic Dominance

State-dependent routing kernels for `N` parallel servers — power-of-`d` shortest-sampled-queue
routing, Join-the-Shortest-Queue (JSQ), Bernoulli randomized policy mixing, Modified
Join-the-Shortest-Queue (`MJSQ-r`), and Join-the-Idle-Queue-`d` (`JIQ-d`) — together with
probability-simplex validity, strict positivity, order-statistic dominance over system-average
queue length, and strict dominance on imbalanced configurations.

## Main definitions

* `Papers.«arxiv-2605.29641».IsRoutingPolicy`: probability-simplex validity on `Fin N → ℕ`.
* `Papers.«arxiv-2605.29641».shortestSampleIdx`: canonical tie-breaking minimum-queue selector
  on `d` sampled servers.
* `Papers.«arxiv-2605.29641».powerOfDRouting`, `Papers.«arxiv-2605.29641».jsqRouting`,
  `Papers.«arxiv-2605.29641».bernoulliMixRouting`, `Papers.«arxiv-2605.29641».mjsqRouting`,
  `Papers.«arxiv-2605.29641».jiqDRouting`: scheduling policy routing distributions.

## Main results

* `Papers.«arxiv-2605.29641».isRoutingPolicy_powerOfDRouting`,
  `Papers.«arxiv-2605.29641».powerOfDRouting_pos`,
  `Papers.«arxiv-2605.29641».sum_powerOfDRouting_mul_queue_le`,
  `Papers.«arxiv-2605.29641».sum_powerOfDRouting_mul_queue_sq_le`, and
  `Papers.«arxiv-2605.29641».sum_powerOfDRouting_mul_single_one_lt_avgQueueCost`.
* `Papers.«arxiv-2605.29641».isRoutingPolicy_jsqRouting`,
  `Papers.«arxiv-2605.29641».isRoutingPolicy_bernoulliMixRouting`,
  `Papers.«arxiv-2605.29641».isRoutingPolicy_mjsqRouting`,
  `Papers.«arxiv-2605.29641».isRoutingPolicy_jiqDRouting`, and their order-statistic queue bounds.

## Source correspondence

* `paper.tex` §3 (`\label{Problem Setting}`), §4.1
  (`\label{naive est.}`), and Appendix D.3
  (`\label{Experiments for Other Load Balancing Policies}`).
* Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_29641

/-- A state-dependent routing policy assigns a probability distribution across the `N` servers
in every queue configuration `q`. -/
def IsRoutingPolicy {N : ℕ} (ρ : (Fin N → ℕ) → Fin N → ℝ) : Prop :=
  (∀ q i, 0 ≤ ρ q i) ∧ ∀ q, ∑ i : Fin N, ρ q i = 1
/-- Unapplied equation for `IsRoutingPolicy`. -/
theorem isRoutingPolicy_def {N : ℕ} :
    @IsRoutingPolicy N = fun ρ ↦ (∀ q i, 0 ≤ ρ q i) ∧ ∀ q, ∑ i : Fin N, ρ q i = 1 := by rfl
/-- Logical unfolding equivalence for `IsRoutingPolicy`. -/
@[simp, grind =] theorem isRoutingPolicy_iff {N : ℕ} {ρ : (Fin N → ℕ) → Fin N → ℝ} :
    IsRoutingPolicy ρ ↔ (∀ q i, 0 ≤ ρ q i) ∧ ∀ q, ∑ i : Fin N, ρ q i = 1 := by rfl

/-- Under unit service rates, any valid routing policy satisfies
`policyResponseCost 1 ρ q = (∑_i ρ(q)_i * q_i) + 1`. -/
theorem policyResponseCost_unit_eq_sum_add_one {N : ℕ} {ρ : (Fin N → ℕ) → Fin N → ℝ}
    (hρ : IsRoutingPolicy ρ) (q : Fin N → ℕ) :
    policyResponseCost (fun _ ↦ 1) ρ q = (∑ i : Fin N, ρ q i * (q i : ℝ)) + 1 := by
  rw [policyResponseCost_unit]; simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hρ.2 q]

/-- The subset of sampled coordinates attaining the minimum queue length is nonempty. -/
theorem shortestSampleMinimizers_nonempty {d : ℕ} [NeZero d] (l : Fin d → ℕ) :
    (Finset.univ.filter fun k : Fin d ↦ ∀ m : Fin d, l k ≤ l m).Nonempty := by
  rcases Finset.exists_min_image Finset.univ l Finset.univ_nonempty with ⟨k, _, hk⟩
  exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun m ↦ hk m (Finset.mem_univ m)⟩⟩

/-- Canonical tie-breaking selector returning the smallest coordinate `k : Fin d` attaining the
minimum queue length among `d` sampled servers. -/
def shortestSampleIdx {d : ℕ} [NeZero d] (l : Fin d → ℕ) : Fin d :=
  (Finset.univ.filter fun k : Fin d ↦ ∀ m : Fin d, l k ≤ l m).min'
    (shortestSampleMinimizers_nonempty l)
/-- Unapplied equation for `shortestSampleIdx`. -/
theorem shortestSampleIdx_def {d : ℕ} [NeZero d] : @shortestSampleIdx d _ = fun l ↦
    (Finset.univ.filter fun k : Fin d ↦ ∀ m : Fin d, l k ≤ l m).min'
      (shortestSampleMinimizers_nonempty l) := by rfl
/-- Evaluation formula for `shortestSampleIdx`. -/
@[grind =] theorem shortestSampleIdx_apply {d : ℕ} [NeZero d] (l : Fin d → ℕ) :
    shortestSampleIdx l = (Finset.univ.filter fun k : Fin d ↦ ∀ m : Fin d, l k ≤ l m).min'
      (shortestSampleMinimizers_nonempty l) := by rfl

/-- The selected index `shortestSampleIdx l` achieves a value at most `l m` for all `m`. -/
theorem shortestSampleIdx_le {d : ℕ} [NeZero d] (l : Fin d → ℕ) (m : Fin d) :
    l (shortestSampleIdx l) ≤ l m :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (shortestSampleMinimizers_nonempty l))).2 m

/-- Witness characterization of `shortestSampleIdx l` as a minimizer of `l`. -/
theorem exists_eq_shortestSampleIdx {d : ℕ} [NeZero d] (l : Fin d → ℕ) :
    ∃ k : Fin d, shortestSampleIdx l = k ∧ ∀ m : Fin d, l k ≤ l m :=
  ⟨shortestSampleIdx l, rfl, shortestSampleIdx_le l⟩

/-- On a constant tuple, `shortestSampleIdx` selects index `0`. -/
@[simp] theorem shortestSampleIdx_const {d : ℕ} [NeZero d] (c : ℕ) :
    shortestSampleIdx (fun _ : Fin d ↦ c) = 0 := by
  refine le_antisymm ?_ (Fin.zero_le _)
  rw [shortestSampleIdx_apply]; exact Finset.min'_le _ 0 (by simp)

/-- The queue length at `shortestSampleIdx l` equals the `Finset.inf'` minimum of `l`. -/
theorem shortestSampleIdx_val_eq_inf' {d : ℕ} [NeZero d] (l : Fin d → ℕ) :
    l (shortestSampleIdx l) = Finset.univ.inf' Finset.univ_nonempty l :=
  le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun m _ ↦ shortestSampleIdx_le l m)
    (Finset.inf'_le l (Finset.mem_univ (shortestSampleIdx l)))

/-- Power-of-`d` routing policy on `N` servers: draws `d` servers uniformly at random with
replacement and routes to the sampled server attaining the minimum queue length. -/
def powerOfDRouting (N d : ℕ) [NeZero d] (q : Fin N → ℕ) (i : Fin N) : ℝ :=
  ((Finset.univ.filter fun σ : Fin d → Fin N ↦ σ (shortestSampleIdx (q ∘ σ)) = i).card : ℝ) /
    ((N : ℝ) ^ d)
/-- Unapplied equation for `powerOfDRouting`. -/
theorem powerOfDRouting_def (N d : ℕ) [NeZero d] : powerOfDRouting N d = fun q i ↦
    ((Finset.univ.filter fun σ : Fin d → Fin N ↦ σ (shortestSampleIdx (q ∘ σ)) = i).card : ℝ) /
      ((N : ℝ) ^ d) := by rfl
/-- Pointwise evaluation formula for `powerOfDRouting`. -/
@[grind =] theorem powerOfDRouting_apply (N d : ℕ) [NeZero d] (q : Fin N → ℕ) (i : Fin N) :
    powerOfDRouting N d q i =
      ((Finset.univ.filter fun σ : Fin d → Fin N ↦
        σ (shortestSampleIdx (q ∘ σ)) = i).card : ℝ) / ((N : ℝ) ^ d) := by rfl

/-- Fiberwise expectation identity expanding any `powerOfDRouting`-weighted server sum as a
uniform average over all `N^d` sampled `d`-tuples `σ : Fin d → Fin N`. -/
theorem sum_powerOfDRouting_mul {N d : ℕ} [NeZero d] (q : Fin N → ℕ) (g : Fin N → ℝ) :
    (∑ i : Fin N, powerOfDRouting N d q i * g i) =
      (1 / (N : ℝ) ^ d) * ∑ σ : Fin d → Fin N, g (σ (shortestSampleIdx (q ∘ σ))) := by
  have hterm : ∀ i : Fin N, powerOfDRouting N d q i * g i = (1 / (N : ℝ) ^ d) *
      ∑ σ : Fin d → Fin N, if σ (shortestSampleIdx (q ∘ σ)) = i then g i else 0 := fun i ↦ by
    rw [powerOfDRouting_apply, div_mul_eq_mul_div, one_div_mul_eq_div, Finset.card_filter,
      Nat.cast_sum, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_; split_ifs <;> simp
  simp_rw [hterm, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp

/-- Power-of-`d` routing is a valid routing probability distribution in every queue state. -/
theorem isRoutingPolicy_powerOfDRouting (N d : ℕ) [NeZero N] [NeZero d] :
    IsRoutingPolicy (powerOfDRouting N d) := by
  rw [isRoutingPolicy_iff]
  refine ⟨fun q i ↦ by rw [powerOfDRouting_apply]; positivity, fun q ↦ ?_⟩
  have hsum := sum_powerOfDRouting_mul (N := N) (d := d) q (fun _ ↦ 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow] at hsum
  rw [hsum, one_div_mul_cancel (pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne N)))]

/-- Every server `i` has routing probability at least `1 / N^d` under power-of-`d` routing. -/
theorem one_div_pow_le_powerOfDRouting (N d : ℕ) [NeZero d] (q : Fin N → ℕ) (i : Fin N) :
    1 / (N : ℝ) ^ d ≤ powerOfDRouting N d q i := by
  rw [powerOfDRouting_apply]
  apply div_le_div_of_nonneg_right _ (pow_pos (Nat.cast_pos.mpr i.pos) d).le
  have hmem : (fun _ : Fin d ↦ i) ∈
      Finset.univ.filter (fun σ : Fin d → Fin N ↦ σ (shortestSampleIdx (q ∘ σ)) = i) := by simp
  exact_mod_cast Finset.card_pos.mpr ⟨fun _ ↦ i, hmem⟩

/-- Power-of-`d` routing assigns strictly positive probability to every server in every state. -/
theorem powerOfDRouting_pos (N d : ℕ) [NeZero d] (q : Fin N → ℕ) (i : Fin N) :
    0 < powerOfDRouting N d q i := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr i.pos
  exact lt_of_lt_of_le (by positivity) (one_div_pow_le_powerOfDRouting N d q i)

/-- Power-of-`1` routing reduces to uniform random assignment `1 / N` across servers. -/
@[simp, grind =] theorem powerOfDRouting_one (N : ℕ) (q : Fin N → ℕ) (i : Fin N) :
    powerOfDRouting N 1 q i = 1 / (N : ℝ) := by
  rw [powerOfDRouting_apply, pow_one]
  have hfilter :
      (Finset.univ.filter fun σ : Fin 1 → Fin N ↦ σ (shortestSampleIdx (q ∘ σ)) = i) =
        {fun _ : Fin 1 ↦ i} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [Subsingleton.elim (shortestSampleIdx (q ∘ σ)) 0]
    exact ⟨fun hσ ↦ funext fun x ↦ by rw [Subsingleton.elim x 0, hσ], fun hσ ↦ by rw [hσ]⟩
  rw [hfilter, Finset.card_singleton, Nat.cast_one]

private theorem sum_eval_zero_eq {N d : ℕ} [NeZero d] (f : Fin N → ℝ) :
    (∑ σ : Fin d → Fin N, f (σ 0)) = ((N : ℝ) ^ (d - 1)) * ∑ j : Fin N, f j := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  have hd : d = m + 1 := hm; subst hd; rw [Nat.add_sub_cancel]
  let e : (Fin N × (Fin m → Fin N)) ≃ (Fin (m + 1) → Fin N) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun σ ↦ (σ 0, Fin.tail σ)
      left_inv := fun p ↦ by simp
      right_inv := fun σ ↦ Fin.cons_self_tail σ }
  rw [← Fintype.sum_equiv e (fun p ↦ f p.1) (fun σ ↦ f (σ 0)) (fun p ↦ by simp [e]),
    Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]

private theorem sum_powerOfDRouting_mul_comp_le {N d : ℕ} [NeZero d] (q : Fin N → ℕ)
    {g : ℕ → ℝ} (hg : Monotone g) :
    (∑ i : Fin N, powerOfDRouting N d q i * g (q i)) ≤ (1 / (N : ℝ)) * ∑ i : Fin N, g (q i) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [sum_powerOfDRouting_mul (g := fun i ↦ g (q i))]
    have hle : (∑ σ : Fin d → Fin N, g (q (σ (shortestSampleIdx (q ∘ σ))))) ≤
        ∑ σ : Fin d → Fin N, g (q (σ 0)) :=
      Finset.sum_le_sum fun σ _ ↦ hg (shortestSampleIdx_le (q ∘ σ) 0)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    calc
      (1 / (N : ℝ) ^ d) * ∑ σ : Fin d → Fin N, g (q (σ (shortestSampleIdx (q ∘ σ))))
        ≤ (1 / (N : ℝ) ^ d) * ∑ σ : Fin d → Fin N, g (q (σ 0)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (1 / (N : ℝ) ^ d) * (((N : ℝ) ^ (d - 1)) * ∑ i : Fin N, g (q i)) := by
          rw [sum_eval_zero_eq (f := fun i ↦ g (q i))]
      _ = (1 / (N : ℝ)) * ∑ i : Fin N, g (q i) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
          have hd : d = m + 1 := hm; subst hd
          rw [Nat.add_sub_cancel, pow_succ', ← mul_assoc]; congr 1
          have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'; field_simp

/-- Order-statistic first-moment dominance: the expected queue length seen by a power-of-`d`
arrival never exceeds `avgQueueCost q`. -/
theorem sum_powerOfDRouting_mul_queue_le {N d : ℕ} [NeZero d] (q : Fin N → ℕ) :
    (∑ i : Fin N, powerOfDRouting N d q i * (q i : ℝ)) ≤ avgQueueCost q := by
  rw [avgQueueCost_apply]; exact sum_powerOfDRouting_mul_comp_le q Nat.mono_cast

/-- Order-statistic second-moment dominance: the expected squared queue length seen by a
power-of-`d` arrival never exceeds `(1 / N) * ∑_i q_i^2`. -/
theorem sum_powerOfDRouting_mul_queue_sq_le {N d : ℕ} [NeZero d] (q : Fin N → ℕ) :
    (∑ i : Fin N, powerOfDRouting N d q i * (q i : ℝ) ^ 2) ≤
      (1 / (N : ℝ)) * ∑ i : Fin N, (q i : ℝ) ^ 2 :=
  sum_powerOfDRouting_mul_comp_le q fun a _ hab ↦
    pow_le_pow_left₀ (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) 2

/-- On `Pi.single i₀ 1`, a power-of-`d` arrival encounters busy server `i₀` iff all `d` sampled
servers equal `i₀`, yielding expected encountered queue length `1 / N^d`. -/
theorem sum_powerOfDRouting_mul_single_one (N d : ℕ) [NeZero d] (i₀ : Fin N) :
    (∑ i : Fin N,
        powerOfDRouting N d (Pi.single i₀ 1) i * (((Pi.single i₀ 1 : Fin N → ℕ) i : ℕ) : ℝ)) =
      1 / (N : ℝ) ^ d := by
  let q₀ : Fin N → ℕ := Pi.single i₀ 1
  change (∑ i : Fin N, powerOfDRouting N d q₀ i * (q₀ i : ℝ)) = 1 / (N : ℝ) ^ d
  rw [Finset.sum_eq_single i₀]
  · simp only [q₀, Pi.single_eq_same, Nat.cast_one, mul_one, powerOfDRouting_apply]
    have hfilter :
        (Finset.univ.filter fun σ : Fin d → Fin N ↦ σ (shortestSampleIdx (q₀ ∘ σ)) = i₀) =
          {fun _ : Fin d ↦ i₀} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hσ ↦ funext fun m ↦ ?_, fun hσ ↦ by simp [hσ]⟩
      by_contra hm
      have hmin := shortestSampleIdx_le (q₀ ∘ σ) m
      simp only [q₀, Function.comp_apply, hσ, Pi.single_eq_same, Pi.single_eq_of_ne hm] at hmin
      omega
    rw [hfilter, Finset.card_singleton, Nat.cast_one]
  · intro j _ hj; simp [q₀, Pi.single_eq_of_ne hj]
  · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))

/-- Strict dominance on imbalanced states: when `2 ≤ N` and `2 ≤ d`, the expected queue length
encountered by a power-of-`d` arrival at `Pi.single i₀ 1` is strictly less than
`avgQueueCost (Pi.single i₀ 1)`. -/
theorem sum_powerOfDRouting_mul_single_one_lt_avgQueueCost {N d : ℕ} [NeZero d]
    (hN : 2 ≤ N) (hd : 2 ≤ d) (i₀ : Fin N) :
    (∑ i : Fin N,
        powerOfDRouting N d (Pi.single i₀ 1) i * (((Pi.single i₀ 1 : Fin N → ℕ) i : ℕ) : ℝ)) <
      avgQueueCost (Pi.single i₀ 1 : Fin N → ℕ) := by
  rw [sum_powerOfDRouting_mul_single_one, avgQueueCost_single_one]
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two hN)
  have hpow : (N : ℝ) < (N : ℝ) ^ d := by
    simpa using pow_lt_pow_right₀ hN1 (lt_of_lt_of_le Nat.one_lt_two hd)
  exact one_div_lt_one_div_of_lt (by linarith) hpow

/-- Join-the-Shortest-Queue (JSQ) routing policy, assigning tasks uniformly across the set of
servers attaining the global minimum queue length. -/
def jsqRouting (N : ℕ) (q : Fin N → ℕ) (i : Fin N) : ℝ :=
  let S := Finset.univ.filter fun j : Fin N ↦ ∀ m : Fin N, q j ≤ q m
  if i ∈ S then (1 : ℝ) / (S.card : ℝ) else 0
/-- Unapplied equation for `jsqRouting`. -/
theorem jsqRouting_def (N : ℕ) : jsqRouting N = fun q i ↦
    let S := Finset.univ.filter fun j : Fin N ↦ ∀ m : Fin N, q j ≤ q m
    if i ∈ S then (1 : ℝ) / (S.card : ℝ) else 0 := by rfl
/-- Pointwise evaluation formula for `jsqRouting`. -/
@[grind =] theorem jsqRouting_apply (N : ℕ) (q : Fin N → ℕ) (i : Fin N) :
    jsqRouting N q i =
      if i ∈ Finset.univ.filter (fun j : Fin N ↦ ∀ m : Fin N, q j ≤ q m) then
        (1 : ℝ) / ((Finset.univ.filter fun j : Fin N ↦ ∀ m : Fin N, q j ≤ q m).card : ℝ)
      else 0 := by rfl

/-- Join-the-Shortest-Queue is a valid routing probability distribution. -/
theorem isRoutingPolicy_jsqRouting (N : ℕ) [NeZero N] : IsRoutingPolicy (jsqRouting N) := by
  rw [isRoutingPolicy_iff]
  refine ⟨fun q i ↦ ?_, fun q ↦ ?_⟩
  · rw [jsqRouting_apply]; split_ifs <;> positivity
  · simp_rw [jsqRouting_apply]
    set S := Finset.univ.filter fun j : Fin N ↦ ∀ m : Fin N, q j ≤ q m
    have hcard : (S.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (shortestSampleMinimizers_nonempty q).card_pos.ne'
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_one_div_cancel hcard]

/-- Under JSQ routing, the expected queue length encountered by an arrival never exceeds
`avgQueueCost q`. -/
theorem sum_jsqRouting_mul_queue_le {N : ℕ} (q : Fin N → ℕ) :
    (∑ i : Fin N, jsqRouting N q i * (q i : ℝ)) ≤ avgQueueCost q := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [avgQueueCost_apply]
  · let _ : NeZero N := ⟨hN.ne'⟩
    have hpol := isRoutingPolicy_jsqRouting N
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hterm : ∀ i : Fin N,
        jsqRouting N q i * (q i : ℝ) ≤ jsqRouting N q i * avgQueueCost q := fun i ↦ by
      by_cases hi : i ∈ Finset.univ.filter fun j : Fin N ↦ ∀ m : Fin N, q j ≤ q m
      · have hsum : (N : ℝ) * (q i : ℝ) ≤ ∑ m : Fin N, (q m : ℝ) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using
            Finset.sum_le_sum (s := Finset.univ) fun m _ ↦
              (Nat.cast_le (α := ℝ)).mpr ((Finset.mem_filter.mp hi).2 m)
        have hle : (q i : ℝ) ≤ avgQueueCost q := by
          rw [avgQueueCost_apply, one_div_mul_eq_div, le_div_iff₀ hN', mul_comm]; exact hsum
        exact mul_le_mul_of_nonneg_left hle (hpol.1 q i)
      · rw [jsqRouting_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hi h), zero_mul, zero_mul]
    calc
      (∑ i : Fin N, jsqRouting N q i * (q i : ℝ))
        ≤ ∑ i : Fin N, jsqRouting N q i * avgQueueCost q := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin N, jsqRouting N q i) * avgQueueCost q := (Finset.sum_mul _ _ _).symm
      _ = avgQueueCost q := by rw [hpol.2 q, one_mul]

/-- Bernoulli randomized mixing `(1 - p) * ρ₀ + p * ρ₁` of a control policy `ρ₀` and a
treatment policy `ρ₁` with treatment assignment probability `p`. -/
def bernoulliMixRouting {N : ℕ} (p : ℝ) (ρ₀ ρ₁ : (Fin N → ℕ) → Fin N → ℝ)
    (q : Fin N → ℕ) (i : Fin N) : ℝ := (1 - p) * ρ₀ q i + p * ρ₁ q i
/-- Unapplied equation for `bernoulliMixRouting`. -/
theorem bernoulliMixRouting_def {N : ℕ} (p : ℝ) (ρ₀ ρ₁ : (Fin N → ℕ) → Fin N → ℝ) :
    bernoulliMixRouting p ρ₀ ρ₁ = fun q i ↦ (1 - p) * ρ₀ q i + p * ρ₁ q i := by rfl
/-- Pointwise evaluation formula for `bernoulliMixRouting`. -/
@[simp, grind =] theorem bernoulliMixRouting_apply {N : ℕ} (p : ℝ)
    (ρ₀ ρ₁ : (Fin N → ℕ) → Fin N → ℝ) (q : Fin N → ℕ) (i : Fin N) :
    bernoulliMixRouting p ρ₀ ρ₁ q i = (1 - p) * ρ₀ q i + p * ρ₁ q i := by rfl

/-- Convex combination of two routing policies with `p ∈ [0, 1]` is a routing policy. -/
theorem isRoutingPolicy_bernoulliMixRouting {N : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {ρ₀ ρ₁ : (Fin N → ℕ) → Fin N → ℝ} (h₀ : IsRoutingPolicy ρ₀)
    (h₁ : IsRoutingPolicy ρ₁) : IsRoutingPolicy (bernoulliMixRouting p ρ₀ ρ₁) := by
  rcases hp with ⟨hp0, hp1⟩
  rw [isRoutingPolicy_iff]
  refine ⟨fun q i ↦ ?_, fun q ↦ ?_⟩
  · rw [bernoulliMixRouting_apply]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) (h₀.1 q i)) (mul_nonneg hp0 (h₁.1 q i))
  · simp_rw [bernoulliMixRouting_apply, Finset.sum_add_distrib, ← Finset.mul_sum, h₀.2 q, h₁.2 q]
    ring

/-- Positivity of `bernoulliMixRouting` inherited from the control policy when `p < 1`. -/
theorem bernoulliMixRouting_pos_of_left {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {ρ₀ ρ₁ : (Fin N → ℕ) → Fin N → ℝ} {q : Fin N → ℕ} {i : Fin N}
    (h₀ : 0 < ρ₀ q i) (h₁ : 0 ≤ ρ₁ q i) : 0 < bernoulliMixRouting p ρ₀ ρ₁ q i := by
  rw [bernoulliMixRouting_apply]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hp1) h₀) (mul_nonneg hp0 h₁)

/-- Positivity of `bernoulliMixRouting` inherited from the treatment policy when `0 < p`. -/
theorem bernoulliMixRouting_pos_of_right {N : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {ρ₀ ρ₁ : (Fin N → ℕ) → Fin N → ℝ} {q : Fin N → ℕ} {i : Fin N}
    (h₀ : 0 ≤ ρ₀ q i) (h₁ : 0 < ρ₁ q i) : 0 < bernoulliMixRouting p ρ₀ ρ₁ q i := by
  rw [bernoulliMixRouting_apply]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hp1) h₀) (mul_pos hp0 h₁)

/-- Linearity of `policyResponseCost` with respect to Bernoulli policy mixing. -/
theorem policyResponseCost_bernoulliMixRouting {N : ℕ} (μ : Fin N → ℝ) (p : ℝ)
    (ρ₀ ρ₁ : (Fin N → ℕ) → Fin N → ℝ) (q : Fin N → ℕ) :
    policyResponseCost μ (bernoulliMixRouting p ρ₀ ρ₁) q =
      (1 - p) * policyResponseCost μ ρ₀ q + p * policyResponseCost μ ρ₁ q := by
  simp only [policyResponseCost_apply, bernoulliMixRouting_apply]
  simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Convex preservation of order-statistic first-moment dominance under Bernoulli mixing. -/
theorem sum_bernoulliMixRouting_mul_queue_le {N : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {ρ₀ ρ₁ : (Fin N → ℕ) → Fin N → ℝ} (q : Fin N → ℕ)
    (h₀ : (∑ i : Fin N, ρ₀ q i * (q i : ℝ)) ≤ avgQueueCost q)
    (h₁ : (∑ i : Fin N, ρ₁ q i * (q i : ℝ)) ≤ avgQueueCost q) :
    (∑ i : Fin N, bernoulliMixRouting p ρ₀ ρ₁ q i * (q i : ℝ)) ≤ avgQueueCost q := by
  simp_rw [bernoulliMixRouting_apply, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  calc
    (1 - p) * (∑ i : Fin N, ρ₀ q i * (q i : ℝ)) + p * (∑ i : Fin N, ρ₁ q i * (q i : ℝ))
      ≤ (1 - p) * avgQueueCost q + p * avgQueueCost q :=
        add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hp.2))
          (mul_le_mul_of_nonneg_left h₁ hp.1)
    _ = avgQueueCost q := by ring

/-- Modified Join-the-Shortest-Queue policy `MJSQ-r`, routing incoming tasks uniformly at
random (`powerOfDRouting N 1`) with probability `r` and by `jsqRouting N` with probability
`1 - r`. -/
def mjsqRouting (N : ℕ) (r : ℝ) : (Fin N → ℕ) → Fin N → ℝ :=
  bernoulliMixRouting (1 - r) (powerOfDRouting N 1) (jsqRouting N)
/-- Unapplied equation for `mjsqRouting`. -/
theorem mjsqRouting_def (N : ℕ) (r : ℝ) :
    mjsqRouting N r = bernoulliMixRouting (1 - r) (powerOfDRouting N 1) (jsqRouting N) := by rfl
/-- Pointwise evaluation formula for `mjsqRouting`. -/
@[simp, grind =] theorem mjsqRouting_apply (N : ℕ) (r : ℝ) (q : Fin N → ℕ) (i : Fin N) :
    mjsqRouting N r q i = r * powerOfDRouting N 1 q i + (1 - r) * jsqRouting N q i := by
  rw [mjsqRouting_def, bernoulliMixRouting_apply]; ring

/-- `mjsqRouting N r` is a valid routing policy for every `r ∈ [0, 1]`. -/
theorem isRoutingPolicy_mjsqRouting (N : ℕ) [NeZero N] {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    IsRoutingPolicy (mjsqRouting N r) := by
  rw [mjsqRouting_def]
  exact isRoutingPolicy_bernoulliMixRouting ⟨sub_nonneg.mpr hr.2, by linarith [hr.1]⟩
    (isRoutingPolicy_powerOfDRouting N 1) (isRoutingPolicy_jsqRouting N)

/-- Whenever `r ∈ (0, 1]`, the uniform-exploration component gives `mjsqRouting N r` strictly
positive probability on every server in every state. -/
theorem mjsqRouting_pos (N : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (q : Fin N → ℕ) (i : Fin N) :
    0 < mjsqRouting N r q i := by
  let _ : NeZero N := ⟨i.pos.ne'⟩
  rw [mjsqRouting_def]
  exact bernoulliMixRouting_pos_of_left (sub_nonneg.mpr hr1) (by linarith)
    (powerOfDRouting_pos N 1 q i) ((isRoutingPolicy_jsqRouting N).1 q i)

/-- Expected queue length encountered under `mjsqRouting N r` (`r ∈ [0, 1]`) never exceeds
`avgQueueCost q`. -/
theorem sum_mjsqRouting_mul_queue_le {N : ℕ} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (q : Fin N → ℕ) : (∑ i : Fin N, mjsqRouting N r q i * (q i : ℝ)) ≤ avgQueueCost q := by
  rw [mjsqRouting_def]
  exact sum_bernoulliMixRouting_mul_queue_le ⟨sub_nonneg.mpr hr.2, by linarith [hr.1]⟩ q
    (sum_powerOfDRouting_mul_queue_le q) (sum_jsqRouting_mul_queue_le q)

/-- Join-the-Idle-Queue-`d` (`JIQ-d`) routing policy: assigns arriving tasks uniformly across
idle servers (`q_j = 0`) whenever at least one server is idle, and falls back to
`powerOfDRouting N d` when all servers are busy. -/
def jiqDRouting (N d : ℕ) [NeZero d] (q : Fin N → ℕ) (i : Fin N) : ℝ :=
  let idle := Finset.univ.filter fun j : Fin N ↦ q j = 0
  if idle.Nonempty then if i ∈ idle then (1 : ℝ) / (idle.card : ℝ) else 0
  else powerOfDRouting N d q i
/-- Unapplied equation for `jiqDRouting`. -/
theorem jiqDRouting_def (N d : ℕ) [NeZero d] : jiqDRouting N d = fun q i ↦
    let idle := Finset.univ.filter fun j : Fin N ↦ q j = 0
    if idle.Nonempty then if i ∈ idle then (1 : ℝ) / (idle.card : ℝ) else 0
    else powerOfDRouting N d q i := by rfl
/-- Pointwise evaluation formula for `jiqDRouting`. -/
@[grind =] theorem jiqDRouting_apply (N d : ℕ) [NeZero d] (q : Fin N → ℕ) (i : Fin N) :
    jiqDRouting N d q i =
      if (Finset.univ.filter fun j : Fin N ↦ q j = 0).Nonempty then
        if i ∈ Finset.univ.filter (fun j : Fin N ↦ q j = 0) then
          (1 : ℝ) / ((Finset.univ.filter fun j : Fin N ↦ q j = 0).card : ℝ)
        else 0
      else powerOfDRouting N d q i := by rfl

/-- `jiqDRouting N d` is a valid routing probability distribution in every queue state. -/
theorem isRoutingPolicy_jiqDRouting (N d : ℕ) [NeZero N] [NeZero d] :
    IsRoutingPolicy (jiqDRouting N d) := by
  rw [isRoutingPolicy_iff]
  refine ⟨fun q i ↦ ?_, fun q ↦ ?_⟩
  · rw [jiqDRouting_apply]
    split_ifs
    · positivity
    · exact le_rfl
    · exact (isRoutingPolicy_powerOfDRouting N d).1 q i
  · simp_rw [jiqDRouting_apply]
    by_cases hidle : (Finset.univ.filter fun j : Fin N ↦ q j = 0).Nonempty
    · simp only [ite_eq_left_iff.mpr fun h ↦ False.elim (h hidle)]
      have hcard : ((Finset.univ.filter fun j : Fin N ↦ q j = 0).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr hidle.card_pos.ne'
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_one_div_cancel hcard]
    · simp only [ite_eq_right_iff.mpr fun h ↦ False.elim (hidle h)]
      exact (isRoutingPolicy_powerOfDRouting N d).2 q

/-- Expected queue length encountered under `jiqDRouting N d` never exceeds `avgQueueCost q`
(vanishing identically whenever an idle server exists). -/
theorem sum_jiqDRouting_mul_queue_le {N d : ℕ} [NeZero d] (q : Fin N → ℕ) :
    (∑ i : Fin N, jiqDRouting N d q i * (q i : ℝ)) ≤ avgQueueCost q := by
  by_cases hidle : (Finset.univ.filter fun j : Fin N ↦ q j = 0).Nonempty
  · have hzero : (∑ i : Fin N, jiqDRouting N d q i * (q i : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [jiqDRouting_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hidle)]
      by_cases hi : i ∈ Finset.univ.filter fun j : Fin N ↦ q j = 0
      · rw [(Finset.mem_filter.mp hi).2, Nat.cast_zero, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hi h), zero_mul]
    rw [hzero]; exact avgQueueCost_nonneg q
  · have heq : (∑ i : Fin N, jiqDRouting N d q i * (q i : ℝ)) =
        ∑ i : Fin N, powerOfDRouting N d q i * (q i : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [jiqDRouting_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hidle h)]
    rw [heq]; exact sum_powerOfDRouting_mul_queue_le q

end Papers.arxiv_2605_29641
