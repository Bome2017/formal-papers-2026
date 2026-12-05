module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnd Hartmanns, Robert Modderman, "Path
   Abstraction for Markov Reward Models", arXiv:2608.25139, https://arxiv.org/abs/2608.25139.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2608_25139.Languages

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith

/-!
# Discrete-Time Markov Chains, Markov Reward Models, and Probability Masses

Formalization of Sections 2.2 ("Discrete-Time Markov Chains and Markov Reward Models") and 2.3
("Probabilistic Model Checking") of Hartmanns and Modderman, "Path Abstraction for Markov Reward
Models" (`arXiv:2608.25139`).

## Main definitions

* `DTMC`: classical stochastic discrete-time Markov chain, bridged to
  `Matrix.rowStochastic`.
* `ClassicalMarkovChain`: classical substochastic Markov chain,
  together with `IsTransition`, `IsPath`, and `pathProb`.
* `MarkovChain`: free-monoid substochastic Markov chain.
* `MarkovChain.probMass`: probability mass `P(L) = ∑_{x ∈ L_⊥} P(x)`.
* `MRM`: free-monoid Markov reward model.
* `ClassicalMRM`: classical transition-reward representation.
* `MarkovChain.absorbingStates`, `MarkovChain.reachProb`, `MRM.expectedReward`: PMC queries.

## Main results

* `MarkovChain.equivClassical` and `MRM.equivClassical`: bijections between the free-monoid and
  classical formulations.
* `MarkovChain.summable_prob_prefixMin` and `MarkovChain.probMass_le_one_of_startsWith`:
  unconditional summability and unit upper bound for prefix-free language probability masses.
* `MRM.reward_eq_sum_factorOcc`: additive decomposition of path rewards via 2-state factor
  occurrences `|y|_{ij}`.
-/

public section

open scoped Computability

namespace Papers.arxiv_2608_25139

section Definitions

variable (S : Type*) [Fintype S]

/-- A discrete-time Markov chain (DTMC) on finite state space `S`. -/
@[ext]
structure DTMC where
  /-- Initial state `s₀ ∈ S`. -/
  init : S
  /-- Transition probability matrix `P : S × S → [0, 1]`. -/
  trans : Matrix S S ℝ
  /-- All transition probabilities are nonnegative. -/
  trans_nonneg : ∀ s t, 0 ≤ trans s t
  /-- Row sums equal `1`. -/
  sum_trans_eq_one : ∀ s, ∑ t : S, trans s t = 1

/-- A classical substochastic Markov chain on finite state space `S`. -/
@[ext]
structure ClassicalMarkovChain where
  /-- Initial state `s₀ ∈ S`. -/
  init : S
  /-- Substochastic transition probability matrix `P : S × S → [0, 1]`. -/
  trans : Matrix S S ℝ
  /-- All transition probabilities are nonnegative. -/
  trans_nonneg : ∀ s t, 0 ≤ trans s t
  /-- Row sums are at most `1`. -/
  sum_trans_le_one : ∀ s, ∑ t : S, trans s t ≤ 1

/-- A Markov chain in the free monoid setting on finite nonempty state space `S`, extended to
`List S` by `prob [] = 0`. -/
@[ext]
structure MarkovChain where
  /-- Initial state `s₀ ∈ S`. -/
  init : S
  /-- Path probability function `P : S⁺ → [0, 1]` (with `prob [] = 0`). -/
  prob : List S → ℝ
  /-- Empty word has probability `0`. -/
  prob_nil : prob [] = 0
  /-- All path probabilities are nonnegative. -/
  prob_nonneg : ∀ x, 0 ≤ prob x
  /-- All path probabilities are at most `1`. -/
  prob_le_one : ∀ x, prob x ≤ 1
  /-- Singleton words have probability `1`. -/
  prob_singleton : ∀ s, prob [s] = 1
  /-- Outgoing transition probabilities from each state sum to at most `1`. -/
  sum_prob_pair_le_one : ∀ s, ∑ t : S, prob [s, t] ≤ 1
  /-- Multiplicativity along path concatenation: `P(xsy) = P(xs) P(sy)`. -/
  prob_mul : ∀ (x y : List S) (s : S), prob (x ++ s :: y) = prob (x ++ [s]) * prob (s :: y)

/-- A Markov reward model (MRM) in the free monoid setting. -/
@[ext]
structure MRM extends MarkovChain S where
  /-- Path reward function `R : S⁺ → ℝ` (with `reward [] = 0`). -/
  reward : List S → ℝ
  /-- Singleton words carry reward `0`. -/
  reward_singleton : ∀ s, reward [s] = 0
  /-- Zero-probability words carry reward `0`. -/
  reward_of_prob_eq_zero : ∀ x, prob x = 0 → reward x = 0
  /-- Additivity on positive-probability paths: `R(xsy) = R(xs) + R(sy)`. -/
  reward_add : ∀ (x y : List S) (s : S),
    0 < prob (x ++ s :: y) → reward (x ++ s :: y) = reward (x ++ [s]) + reward (s :: y)

/-- A classical MRM with transition probability matrix and transition reward matrix
(normalized to `0` on zero-probability transitions). -/
@[ext]
structure ClassicalMRM extends ClassicalMarkovChain S where
  /-- Transition reward matrix `R : S × S → ℝ`. -/
  rewardMat : Matrix S S ℝ
  /-- Zero-probability transitions carry reward `0`. -/
  rewardMat_of_trans_eq_zero : ∀ s t, trans s t = 0 → rewardMat s t = 0

end Definitions

section DTMCAndClassical

variable {S : Type*} [Fintype S]

/-- The transition matrix of a `DTMC` belongs to Mathlib's `Matrix.rowStochastic`. -/
theorem DTMC.trans_mem_rowStochastic [DecidableEq S] (M : DTMC S) :
    M.trans ∈ Matrix.rowStochastic ℝ S :=
  Matrix.mem_rowStochastic_iff_sum.mpr ⟨M.trans_nonneg, M.sum_trans_eq_one⟩

/-- Every stochastic DTMC is a classical substochastic Markov chain. -/
def DTMC.toClassicalMarkovChain (M : DTMC S) : ClassicalMarkovChain S where
  init := M.init
  trans := M.trans
  trans_nonneg := M.trans_nonneg
  sum_trans_le_one s := (M.sum_trans_eq_one s).le

theorem ClassicalMarkovChain.trans_le_one (M : ClassicalMarkovChain S) (s t : S) :
    M.trans s t ≤ 1 :=
  (Finset.single_le_sum (fun u _ ↦ M.trans_nonneg s u) (Finset.mem_univ t)).trans
    (M.sum_trans_le_one s)

/-- A pair `(s, t)` is a transition in a classical Markov chain if `P(s, t) > 0`. -/
def ClassicalMarkovChain.IsTransition (M : ClassicalMarkovChain S) (s t : S) : Prop :=
  0 < M.trans s t

/-- A finite sequence `w` is a path of length `l ≥ 1` transitions if `2 ≤ |w|` and every
consecutive pair is a transition. -/
def ClassicalMarkovChain.IsPath (M : ClassicalMarkovChain S) (w : List S) : Prop :=
  2 ≤ w.length ∧ ∀ (k : ℕ) (hk : k + 1 < w.length), M.IsTransition w[k] w[k + 1]

/-- Product of transition probabilities along a state sequence. -/
def ClassicalMarkovChain.pathProb (M : ClassicalMarkovChain S) : List S → ℝ
  | [] => 0
  | [_] => 1
  | s :: t :: w => M.trans s t * M.pathProb (t :: w)

@[simp]
theorem ClassicalMarkovChain.pathProb_nil (M : ClassicalMarkovChain S) :
    M.pathProb [] = 0 := by
  rw [pathProb]

@[simp]
theorem ClassicalMarkovChain.pathProb_singleton (M : ClassicalMarkovChain S) (s : S) :
    M.pathProb [s] = 1 := by
  rw [pathProb]

@[simp]
theorem ClassicalMarkovChain.pathProb_cons_cons (M : ClassicalMarkovChain S)
    (s t : S) (w : List S) :
    M.pathProb (s :: t :: w) = M.trans s t * M.pathProb (t :: w) := by
  rw [pathProb]

theorem ClassicalMarkovChain.pathProb_nonneg (M : ClassicalMarkovChain S) :
    ∀ x, 0 ≤ M.pathProb x
  | [] => by simp
  | [_] => by simp
  | s :: t :: w => by
    rw [pathProb_cons_cons]
    exact mul_nonneg (M.trans_nonneg s t) (M.pathProb_nonneg (t :: w))

theorem ClassicalMarkovChain.pathProb_le_one (M : ClassicalMarkovChain S) :
    ∀ x, M.pathProb x ≤ 1
  | [] => by simp
  | [_] => by simp
  | s :: t :: w => by
    rw [pathProb_cons_cons]
    calc M.trans s t * M.pathProb (t :: w)
        ≤ 1 * 1 := mul_le_mul (M.trans_le_one s t) (M.pathProb_le_one (t :: w))
          (M.pathProb_nonneg (t :: w)) zero_le_one
      _ = 1 := one_mul 1

theorem ClassicalMarkovChain.pathProb_mul (M : ClassicalMarkovChain S)
    (x y : List S) (s : S) :
    M.pathProb (x ++ s :: y) = M.pathProb (x ++ [s]) * M.pathProb (s :: y) := by
  induction x with
  | nil => simp
  | cons a x' ih =>
    cases x' with
    | nil => simp
    | cons b x'' =>
      simp only [List.cons_append, pathProb_cons_cons]
      rw [mul_assoc]
      exact congrArg (M.trans a b * ·) ih

/-- The path probability of a sequence `s :: t :: w` equals the product of its consecutive
transition probabilities. -/
theorem ClassicalMarkovChain.pathProb_eq_prod (M : ClassicalMarkovChain S)
    (s t : S) (w : List S) :
    M.pathProb (s :: t :: w) =
      ∏ i : Fin (w.length + 1),
        M.trans ((s :: t :: w)[i.1]'(Nat.lt_succ_of_lt i.2))
          ((s :: t :: w)[i.1 + 1]'(Nat.succ_lt_succ i.2)) := by
  induction w generalizing s t with
  | nil => simp
  | cons u w' ih =>
    conv_rhs => rw [Fin.prod_univ_succ]
    rw [pathProb_cons_cons, ih t u]
    rfl

/-- Convert a classical substochastic Markov chain into a free-monoid Markov chain. -/
def ClassicalMarkovChain.toMarkovChain (M : ClassicalMarkovChain S) : MarkovChain S where
  init := M.init
  prob := M.pathProb
  prob_nil := M.pathProb_nil
  prob_nonneg := M.pathProb_nonneg
  prob_le_one := M.pathProb_le_one
  prob_singleton := M.pathProb_singleton
  sum_prob_pair_le_one s := by
    simpa [pathProb_cons_cons, pathProb_singleton, mul_one] using M.sum_trans_le_one s
  prob_mul := M.pathProb_mul

end DTMCAndClassical

section MarkovChainAPI

variable {S : Type*} [Fintype S]

/-- The transition matrix `T(s, t) = P(st)` of a free-monoid Markov chain. -/
def MarkovChain.transMatrix (M : MarkovChain S) : Matrix S S ℝ :=
  fun s t ↦ M.prob [s, t]

@[simp]
theorem MarkovChain.transMatrix_apply (M : MarkovChain S) (s t : S) :
    M.transMatrix s t = M.prob [s, t] := by
  rw [transMatrix]

theorem MarkovChain.prob_cons_cons (M : MarkovChain S) (s t : S) (w : List S) :
    M.prob (s :: t :: w) = M.prob [s, t] * M.prob (t :: w) :=
  M.prob_mul [s] w t

theorem MarkovChain.prob_append_singleton (M : MarkovChain S) (x : List S) (s t : S) :
    M.prob (x ++ [s, t]) = M.prob (x ++ [s]) * M.prob [s, t] :=
  M.prob_mul x [t] s

/-- Convert a free-monoid Markov chain to a classical substochastic Markov chain. -/
def MarkovChain.toClassical (M : MarkovChain S) : ClassicalMarkovChain S where
  init := M.init
  trans := M.transMatrix
  trans_nonneg s t := M.prob_nonneg [s, t]
  sum_trans_le_one := M.sum_prob_pair_le_one

theorem MarkovChain.prob_eq_pathProb (M : MarkovChain S) (w : List S) :
    M.prob w = M.toClassical.pathProb w := by
  induction w with
  | nil => exact M.prob_nil
  | cons a t ih =>
    cases t with
    | nil => exact M.prob_singleton a
    | cons b u =>
      rw [M.prob_cons_cons, ClassicalMarkovChain.pathProb_cons_cons, ih]
      rfl

/-- Canonical bijection between free-monoid Markov chains and classical substochastic Markov
chains. -/
def MarkovChain.equivClassical : MarkovChain S ≃ ClassicalMarkovChain S where
  toFun := MarkovChain.toClassical
  invFun := ClassicalMarkovChain.toMarkovChain
  left_inv M := by
    ext w
    · rfl
    · exact (M.prob_eq_pathProb w).symm
  right_inv M := by
    ext s t
    · rfl
    · simp [toClassical, ClassicalMarkovChain.toMarkovChain, transMatrix]

theorem MarkovChain.prob_pos_of_infix (M : MarkovChain S) {w u : List S}
    (hw : 0 < M.prob w) (hu : u <:+: w) (hne : u ≠ []) : 0 < M.prob u := by
  rcases hu with ⟨p, q, rfl⟩
  cases u with
  | nil => exact absurd rfl hne
  | cons a u' =>
    have h1 : M.prob (p ++ a :: (u' ++ q)) = M.prob (p ++ [a]) * M.prob (a :: (u' ++ q)) :=
      M.prob_mul p (u' ++ q) a
    rw [List.append_assoc] at hw
    change 0 < M.prob (p ++ a :: (u' ++ q)) at hw
    rw [h1] at hw
    have haq : 0 < M.prob (a :: (u' ++ q)) :=
      pos_of_mul_pos_right hw (M.prob_nonneg (p ++ [a]))
    cases hrev : a :: u' using List.reverseRecOn with
    | nil => simp at hrev
    | append_singleton v b =>
      have h2 : M.prob ((v ++ [b]) ++ q) = M.prob (v ++ [b]) * M.prob (b :: q) := by
        simpa [List.append_assoc] using M.prob_mul v q b
      rw [show a :: (u' ++ q) = (a :: u') ++ q from rfl, hrev, h2] at haq
      exact pos_of_mul_pos_left haq (M.prob_nonneg (b :: q))

theorem MarkovChain.prob_eq_zero_of_infix_eq_zero (M : MarkovChain S) {w u : List S}
    (hu : u <:+: w) (hne : u ≠ []) (h0 : M.prob u = 0) : M.prob w = 0 := by
  by_contra hne0
  have hpos : 0 < M.prob w := lt_of_le_of_ne (M.prob_nonneg w) (Ne.symm hne0)
  exact (M.prob_pos_of_infix hpos hu hne).ne' h0

/-! ### Probability Mass of Languages -/

/-- Kraft-type bound: the sum of `M.prob` over any finite prefix-free set of words all starting
with `s` is at most `1`. -/
theorem MarkovChain.sum_prob_le_one_of_isPrefixFree_startsWith (M : MarkovChain S)
    (F : Finset (List S)) (hpf : InformationTheory.IsPrefixFree (F : Set (List S))) (s : S)
    (hstart : ∀ x ∈ F, x.head? = some s) :
    ∑ x ∈ F, M.prob x ≤ 1 := by
  classical
  induction hN : F.sup List.length using Nat.strong_induction_on generalizing F s with
  | ind N ih =>
    by_cases hs : [s] ∈ F
    · have hF : F = {[s]} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          have hhd := hstart x hx
          cases x with
          | nil => simp at hhd
          | cons a t =>
            simp only [List.head?_cons, Option.some.injEq] at hhd
            have has : a = s := hhd
            subst has
            exact (hpf [a] hs (a :: t) hx ⟨t, rfl⟩).symm
        · rintro rfl; exact hs
      rw [hF, Finset.sum_singleton, M.prob_singleton]
    · have hlen2 : ∀ x ∈ F, ∃ t u, x = s :: t :: u := by
        intro x hx
        have hhd := hstart x hx
        cases x with
        | nil => simp at hhd
        | cons a r =>
          simp only [List.head?_cons, Option.some.injEq] at hhd
          have has : a = s := hhd
          subst has
          cases r with
          | nil => exact absurd hx hs
          | cons t u => exact ⟨t, u, rfl⟩
      let Ft : S → Finset (List S) := fun t ↦
        (F.filter (fun x ↦ x.tail.head? = some t)).image List.tail
      have hFt_pf :
          ∀ t, InformationTheory.IsPrefixFree ((Ft t : Finset (List S)) : Set (List S)) := by
        intro t y₁ hy₁ y₂ hy₂ hpre
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Ft] at hy₁ hy₂
        rcases hy₁ with ⟨x₁, ⟨hx₁F, _⟩, rfl⟩
        rcases hy₂ with ⟨x₂, ⟨hx₂F, _⟩, rfl⟩
        obtain ⟨t₁, u₁, rfl⟩ := hlen2 x₁ hx₁F
        obtain ⟨t₂, u₂, rfl⟩ := hlen2 x₂ hx₂F
        have hpre' : s :: t₁ :: u₁ <+: s :: t₂ :: u₂ := List.cons_prefix_cons.mpr ⟨rfl, hpre⟩
        have heq := hpf _ hx₁F _ hx₂F hpre'
        simpa using congrArg List.tail heq
      have hFt_start : ∀ t, ∀ y ∈ Ft t, y.head? = some t := by
        intro t y hy
        simp only [Finset.mem_image, Finset.mem_filter, Ft] at hy
        rcases hy with ⟨x, ⟨_, hxt⟩, rfl⟩
        exact hxt
      have hFt_sum : ∀ t, ∑ y ∈ Ft t, M.prob y ≤ 1 := by
        intro t
        by_cases hemp : Ft t = ∅
        · simp [hemp]
        · have hsup_lt : (Ft t).sup List.length < N := by
            have hne : (Ft t).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
            obtain ⟨y, hy, hyeq⟩ := Finset.exists_mem_eq_sup (Ft t) hne List.length
            rw [hyeq]
            simp only [Finset.mem_image, Finset.mem_filter, Ft] at hy
            rcases hy with ⟨x, ⟨hxF, _⟩, rfl⟩
            obtain ⟨t', u', rfl⟩ := hlen2 x hxF
            have hle : (s :: t' :: u').length ≤ N := hN ▸ Finset.le_sup (f := List.length) hxF
            simp only [List.tail_cons, List.length_cons] at hle ⊢
            omega
          exact ih ((Ft t).sup List.length) hsup_lt (Ft t) (hFt_pf t) t (hFt_start t) rfl
      have hpart :
          ∑ x ∈ F, M.prob x = ∑ t : S, M.prob [s, t] * ∑ y ∈ Ft t, M.prob y := by
        have hF_eq : F = Finset.univ.biUnion (fun t : S ↦
            F.filter (fun x ↦ x.tail.head? = some t)) := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          constructor
          · intro hx
            obtain ⟨t, u, rfl⟩ := hlen2 x hx
            exact ⟨t, hx, rfl⟩
          · rintro ⟨_, hx, _⟩; exact hx
        conv_lhs => rw [hF_eq]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_image]
          · refine Finset.sum_congr rfl fun x hx ↦ ?_
            simp only [Finset.mem_filter] at hx
            obtain ⟨t', u', rfl⟩ := hlen2 x hx.1
            have htt' : t' = t := by simpa using hx.2
            subst htt'
            exact M.prob_cons_cons s t' u'
          · intro x₁ hx₁ x₂ hx₂ htail
            simp only [Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
            obtain ⟨t₁, u₁, rfl⟩ := hlen2 x₁ hx₁.1
            obtain ⟨t₂, u₂, rfl⟩ := hlen2 x₂ hx₂.1
            simp only [List.tail_cons] at htail
            rw [htail]
        · intro t₁ _ t₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          simp only [Finset.mem_filter] at hx₁ hx₂
          exact hne (Option.some.inj (hx₁.2.symm.trans hx₂.2))
      rw [hpart]
      calc ∑ t : S, M.prob [s, t] * ∑ y ∈ Ft t, M.prob y
          ≤ ∑ t : S, M.prob [s, t] * 1 :=
            Finset.sum_le_sum fun t _ ↦
              mul_le_mul_of_nonneg_left (hFt_sum t) (M.prob_nonneg [s, t])
        _ = ∑ t : S, M.prob [s, t] := by simp
        _ ≤ 1 := M.sum_prob_pair_le_one s

/-- Summability of `M.prob` over any prefix-free language. -/
theorem MarkovChain.summable_prob_of_isPrefixFree (M : MarkovChain S) {L : Language S}
    (hL : InformationTheory.IsPrefixFree L) :
    Summable (fun x : {w : List S // w ∈ L} ↦ M.prob x.1) := by
  classical
  refine summable_of_sum_le (c := (Fintype.card S : ℝ)) (fun x ↦ M.prob_nonneg x.1) fun F ↦ ?_
  let G : Finset (List S) := F.image Subtype.val
  have hG_pf : InformationTheory.IsPrefixFree (G : Set (List S)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_image, G] at hx hy
    rcases hx with ⟨a, _, rfl⟩
    rcases hy with ⟨b, _, rfl⟩
    exact hL a.1 a.2 b.1 b.2 hxy
  have hsum_eq : ∑ x ∈ F, M.prob x.1 = ∑ w ∈ G, M.prob w :=
    (Finset.sum_image fun a _ b _ h ↦ Subtype.ext h).symm
  rw [hsum_eq]
  have hsplit : ∑ w ∈ G, M.prob w =
      ∑ s : S, ∑ w ∈ G.filter (fun w ↦ w.head? = some s), M.prob w := by
    rw [← Finset.sum_biUnion]
    · have hsub : G.filter (fun w ↦ w ≠ []) =
          Finset.univ.biUnion (fun s : S ↦ G.filter (fun w ↦ w.head? = some s)) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hwG, hne⟩
          cases w with
          | nil => exact absurd rfl hne
          | cons s t => exact ⟨s, hwG, rfl⟩
        · rintro ⟨s, hwG, hhd⟩
          exact ⟨hwG, fun h ↦ by simp [h] at hhd⟩
      rw [← hsub, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs with h
      · rfl
      · push Not at h; rw [h, M.prob_nil]
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_filter] at hw₁ hw₂
      exact hne (Option.some.inj (hw₁.2.symm.trans hw₂.2))
  rw [hsplit]
  calc ∑ s : S, ∑ w ∈ G.filter (fun w ↦ w.head? = some s), M.prob w
      ≤ ∑ _s : S, (1 : ℝ) := by
        refine Finset.sum_le_sum fun s _ ↦
          M.sum_prob_le_one_of_isPrefixFree_startsWith _ (hG_pf.anti ?_) s ?_
        · intro w hw; exact (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).1
        · intro w hw; exact (Finset.mem_filter.mp hw).2
    _ = (Fintype.card S : ℝ) := by simp

/-- Summability of `M.prob` over the prefix-minimal part `L_⊥` of any language `L`. -/
theorem MarkovChain.summable_prob_prefixMin (M : MarkovChain S) (L : Language S) :
    Summable (fun x : {w : List S // w ∈ prefixMin L} ↦ M.prob x.1) :=
  M.summable_prob_of_isPrefixFree (isPrefixFree_prefixMin L)

/-- The probability mass `P(L) = ∑_{x ∈ L_⊥} P(x)` of a language `L`. -/
noncomputable def MarkovChain.probMass (M : MarkovChain S) (L : Language S) : ℝ :=
  ∑' x : {w : List S // w ∈ prefixMin L}, M.prob x.1

theorem MarkovChain.probMass_eq_tsum (M : MarkovChain S) (L : Language S) :
    M.probMass L = ∑' x : {w : List S // w ∈ prefixMin L}, M.prob x.1 := by
  rw [probMass]

theorem MarkovChain.probMass_nonneg (M : MarkovChain S) (L : Language S) :
    0 ≤ M.probMass L :=
  tsum_nonneg fun x ↦ M.prob_nonneg x.1

theorem MarkovChain.probMass_le_one_of_startsWith (M : MarkovChain S) {L : Language S} (s : S)
    (hstart : ∀ w ∈ prefixMin L, w.head? = some s) :
    M.probMass L ≤ 1 := by
  classical
  refine (M.summable_prob_prefixMin L).tsum_le_of_sum_le fun F ↦ ?_
  let G : Finset (List S) := F.image Subtype.val
  have hsum : ∑ x ∈ F, M.prob x.1 = ∑ w ∈ G, M.prob w :=
    (Finset.sum_image fun a _ b _ h ↦ Subtype.ext h).symm
  rw [hsum]
  refine M.sum_prob_le_one_of_isPrefixFree_startsWith G ?_ s ?_
  · exact (isPrefixFree_prefixMin L).anti (by
      intro w hw
      simp only [Finset.mem_coe, Finset.mem_image, G] at hw
      rcases hw with ⟨a, _, rfl⟩
      exact a.2)
  · intro w hw
    simp only [Finset.mem_image, G] at hw
    rcases hw with ⟨a, _, rfl⟩
    exact hstart a.1 a.2

theorem MarkovChain.probMass_eq_tsum_of_isPrefixFree (M : MarkovChain S) {L : Language S}
    (hL : InformationTheory.IsPrefixFree L) :
    M.probMass L = ∑' x : {w : List S // w ∈ L}, M.prob x.1 := by
  rw [MarkovChain.probMass, prefixMin_eq_self_of_isPrefixFree hL]

theorem MarkovChain.probMass_eq_zero_iff (M : MarkovChain S) (L : Language S) :
    M.probMass L = 0 ↔ ∀ w ∈ prefixMin L, M.prob w = 0 := by
  constructor
  · intro h w hw
    have hle : M.prob w ≤ M.probMass L :=
      (M.summable_prob_prefixMin L).le_tsum ⟨w, hw⟩ (fun x _ ↦ M.prob_nonneg x.1)
    linarith [M.prob_nonneg w]
  · intro h
    rw [MarkovChain.probMass]
    have h0 : ∀ x : {w : List S // w ∈ prefixMin L}, M.prob x.1 = 0 := fun x ↦ h x.1 x.2
    simp_rw [h0]
    exact tsum_zero

theorem MarkovChain.probMass_pos_iff (M : MarkovChain S) (L : Language S) :
    0 < M.probMass L ↔ ∃ w ∈ prefixMin L, 0 < M.prob w := by
  constructor
  · intro h
    by_contra hall
    push Not at hall
    have h0 : M.probMass L = 0 := (M.probMass_eq_zero_iff L).mpr fun w hw ↦
      le_antisymm (hall w hw) (M.prob_nonneg w)
    exact h.ne' h0
  · rintro ⟨w, hw, hpos⟩
    exact lt_of_lt_of_le hpos ((M.summable_prob_prefixMin L).le_tsum ⟨w, hw⟩
      (fun x _ ↦ M.prob_nonneg x.1))

@[simp]
theorem MarkovChain.probMass_zero (M : MarkovChain S) : M.probMass 0 = 0 := by
  rw [probMass_eq_zero_iff]
  intro w hw
  exact (prefixMin_le 0 hw).elim

@[simp]
theorem MarkovChain.probMass_singleton (M : MarkovChain S) (w : List S) :
    M.probMass {w} = M.prob w := by
  rw [M.probMass_eq_tsum_of_isPrefixFree (L := {w})
    (by rw [← prefixMin_eq_self_iff_isPrefixFree]; simp)]
  let _ : Unique {x : List S // x ∈ ({w} : Language S)} :=
    ⟨⟨⟨w, rfl⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (show x = w from hx)⟩
  rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  rfl

theorem MarkovChain.probMass_pair_left (M : MarkovChain S) (A : Set S) (t : S) :
    M.probMass (letterLang A * {[t]}) =
      ∑ s : S, A.indicator (fun s ↦ M.prob [s, t]) s := by
  classical
  have hpf : InformationTheory.IsPrefixFree (letterLang A * {[t]}) := by
    intro x hx y hy hxy
    rcases Language.mem_mul.mp hx with ⟨_, ha, _, h1, rfl⟩
    rcases Language.mem_mul.mp hy with ⟨_, hb, _, h2, rfl⟩
    rcases mem_letterLang.mp ha with ⟨a, _, rfl⟩
    rcases mem_letterLang.mp hb with ⟨b, _, rfl⟩
    have h1' : _ = [t] := h1
    have h2' : _ = [t] := h2
    subst h1' h2'
    rcases hxy with ⟨r, hr⟩
    have hrlen : r.length = 0 := by
      have hlen := congrArg List.length hr
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
    have hr0 : r = [] := List.eq_nil_of_length_eq_zero hrlen
    simpa [hr0] using hr
  rw [M.probMass_eq_tsum_of_isPrefixFree (L := letterLang A * {[t]}) hpf]
  let e : {s : S // s ∈ A} ≃ {w : List S // w ∈ letterLang A * {[t]}} :=
    Equiv.ofBijective
      (fun s ↦ ⟨[s.1, t], ⟨[s.1], mem_letterLang.mpr ⟨s.1, s.2, rfl⟩, [t], rfl, rfl⟩⟩)
      (by
        constructor
        · rintro ⟨s₁, _⟩ ⟨s₂, _⟩ h
          cases h
          rfl
        · rintro ⟨w, hw⟩
          rcases Language.mem_mul.mp hw with ⟨_, hs, _, h1, rfl⟩
          rcases mem_letterLang.mp hs with ⟨s, hsA, rfl⟩
          have h1' : _ = [t] := h1
          subst h1'
          exact ⟨⟨s, hsA⟩, rfl⟩)
  rw [← e.tsum_eq, tsum_fintype]
  have he : ∀ s : {s : S // s ∈ A}, (e s).1 = [s.1, t] := fun s ↦ by
    simp [e]; rfl
  simp_rw [he]
  symm
  calc ∑ s : S, A.indicator (fun s ↦ M.prob [s, t]) s
      = ∑ s ∈ Finset.univ.filter (· ∈ A), M.prob [s, t] := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hs : s ∈ A <;> simp [hs]
    _ = ∑ s : {s : S // s ∈ A}, M.prob [s.1, t] :=
        Finset.sum_subtype (Finset.univ.filter (· ∈ A)) (by simp) (fun s ↦ M.prob [s, t])

theorem MarkovChain.probMass_pair_right (M : MarkovChain S) (s : S) (B : Set S) :
    M.probMass ({[s]} * letterLang B) =
      ∑ t : S, B.indicator (fun t ↦ M.prob [s, t]) t := by
  classical
  have hpf : InformationTheory.IsPrefixFree ({[s]} * letterLang B) := by
    intro x hx y hy hxy
    rcases Language.mem_mul.mp hx with ⟨_, h1, _, ha, rfl⟩
    rcases Language.mem_mul.mp hy with ⟨_, h2, _, hb, rfl⟩
    rcases mem_letterLang.mp ha with ⟨a, _, rfl⟩
    rcases mem_letterLang.mp hb with ⟨b, _, rfl⟩
    have h1' : _ = [s] := h1
    have h2' : _ = [s] := h2
    subst h1' h2'
    rcases hxy with ⟨r, hr⟩
    have hrlen : r.length = 0 := by
      have hlen := congrArg List.length hr
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
    have hr0 : r = [] := List.eq_nil_of_length_eq_zero hrlen
    simpa [hr0] using hr
  rw [M.probMass_eq_tsum_of_isPrefixFree (L := {[s]} * letterLang B) hpf]
  let e : {t : S // t ∈ B} ≃ {w : List S // w ∈ ({[s]} : Language S) * letterLang B} :=
    Equiv.ofBijective
      (fun t ↦ ⟨[s, t.1], ⟨[s], rfl, [t.1], mem_letterLang.mpr ⟨t.1, t.2, rfl⟩, rfl⟩⟩)
      (by
        constructor
        · rintro ⟨t₁, _⟩ ⟨t₂, _⟩ h
          cases h
          rfl
        · rintro ⟨w, hw⟩
          rcases Language.mem_mul.mp hw with ⟨_, h1, _, ht, rfl⟩
          rcases mem_letterLang.mp ht with ⟨t, htB, rfl⟩
          have h1' : _ = [s] := h1
          subst h1'
          exact ⟨⟨t, htB⟩, rfl⟩)
  rw [← e.tsum_eq, tsum_fintype]
  have he : ∀ t : {t : S // t ∈ B}, (e t).1 = [s, t.1] := fun t ↦ by
    simp [e]; rfl
  simp_rw [he]
  symm
  calc ∑ t : S, B.indicator (fun t ↦ M.prob [s, t]) t
      = ∑ t ∈ Finset.univ.filter (· ∈ B), M.prob [s, t] := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases ht : t ∈ B <;> simp [ht]
    _ = ∑ t : {t : S // t ∈ B}, M.prob [s, t.1] :=
        Finset.sum_subtype (Finset.univ.filter (· ∈ B)) (by simp) (fun t ↦ M.prob [s, t])

end MarkovChainAPI

section MRMAPI

variable {S : Type*} [Fintype S]

@[simp]
theorem MRM.reward_nil (ℳ : MRM S) : ℳ.reward [] = 0 :=
  ℳ.reward_of_prob_eq_zero [] ℳ.prob_nil

theorem MRM.reward_cons_cons (ℳ : MRM S) {s t : S} {w : List S}
    (h : 0 < ℳ.prob (s :: t :: w)) :
    ℳ.reward (s :: t :: w) = ℳ.reward [s, t] + ℳ.reward (t :: w) :=
  ℳ.reward_add [s] w t h

/-- Maximum absolute single-transition reward in an MRM. -/
noncomputable def MRM.maxAbsReward (ℳ : MRM S) : ℝ :=
  Finset.univ.sup' ⟨(ℳ.init, ℳ.init), Finset.mem_univ _⟩ fun p ↦ |ℳ.reward [p.1, p.2]|

theorem MRM.abs_reward_pair_le_maxAbsReward (ℳ : MRM S) (s t : S) :
    |ℳ.reward [s, t]| ≤ ℳ.maxAbsReward :=
  Finset.le_sup' (f := fun p : S × S ↦ |ℳ.reward [p.1, p.2]|) (Finset.mem_univ (s, t))

theorem MRM.maxAbsReward_nonneg (ℳ : MRM S) : 0 ≤ ℳ.maxAbsReward :=
  (abs_nonneg _).trans (ℳ.abs_reward_pair_le_maxAbsReward ℳ.init ℳ.init)

/-- Linear growth bound `|R(y)| ≤ |y| · R_max` for every word `y`. -/
theorem MRM.abs_reward_le_length_mul_maxAbsReward (ℳ : MRM S) (y : List S) :
    |ℳ.reward y| ≤ (y.length : ℝ) * ℳ.maxAbsReward := by
  induction y with
  | nil => simp
  | cons s t ih =>
    cases t with
    | nil =>
      rw [ℳ.reward_singleton, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) ℳ.maxAbsReward_nonneg
    | cons u v =>
      by_cases hp : 0 < ℳ.prob (s :: u :: v)
      · rw [ℳ.reward_cons_cons hp]
        calc |ℳ.reward [s, u] + ℳ.reward (u :: v)|
            ≤ |ℳ.reward [s, u]| + |ℳ.reward (u :: v)| := abs_add_le _ _
          _ ≤ ℳ.maxAbsReward + ((u :: v).length : ℝ) * ℳ.maxAbsReward :=
              add_le_add (ℳ.abs_reward_pair_le_maxAbsReward s u) ih
          _ = ((s :: u :: v).length : ℝ) * ℳ.maxAbsReward := by
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
              ring
      · have h0 : ℳ.prob (s :: u :: v) = 0 :=
          le_antisymm (not_lt.mp hp) (ℳ.prob_nonneg _)
        rw [ℳ.reward_of_prob_eq_zero _ h0, abs_zero]
        exact mul_nonneg (Nat.cast_nonneg _) ℳ.maxAbsReward_nonneg

/-- Additive decomposition of path rewards into 2-state factor occurrences:
for every word `y` with `P(y) > 0`, `R(y) = ∑_{i, j ∈ S} |y|_{ij} · R(ij)`. -/
theorem MRM.reward_eq_sum_factorOcc (ℳ : MRM S) {y : List S} (hy : 0 < ℳ.prob y) :
    ℳ.reward y = ∑ i : S, ∑ j : S, (factorOcc y [i, j] : ℝ) * ℳ.reward [i, j] := by
  classical
  induction y with
  | nil => simp [ℳ.prob_nil] at hy
  | cons a t ih =>
    cases t with
    | nil =>
      rw [ℳ.reward_singleton]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [factorOcc_eq_zero_of_length_lt (by simp)]
      simp
    | cons b u =>
      have hbu : 0 < ℳ.prob (b :: u) := by
        rw [ℳ.prob_cons_cons] at hy
        exact pos_of_mul_pos_right hy (ℳ.prob_nonneg [a, b])
      rw [ℳ.reward_cons_cons hy, ih hbu]
      have hterm :
          ∑ i : S, ∑ j : S, (factorOcc (a :: b :: u) [i, j] : ℝ) * ℳ.reward [i, j] =
            (∑ i : S, ∑ j : S, (if a = i ∧ b = j then (1 : ℝ) else 0) * ℳ.reward [i, j]) +
            (∑ i : S, ∑ j : S, (factorOcc (b :: u) [i, j] : ℝ) * ℳ.reward [i, j]) := by
        simp_rw [factorOcc_cons_cons_pair, Nat.cast_add, add_mul, Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : a = i ∧ b = j <;> simp [h]
      rw [hterm]
      congr 1
      have hsingle :
          ∑ i : S, ∑ j : S, (if a = i ∧ b = j then (1 : ℝ) else 0) * ℳ.reward [i, j] =
            ℳ.reward [a, b] := by
        have h1 : ∀ i : S,
            (∑ j : S, (if a = i ∧ b = j then (1 : ℝ) else 0) * ℳ.reward [i, j]) =
              if a = i then ℳ.reward [i, b] else 0 := by
          intro i
          by_cases hai : a = i <;> simp [hai]
        simp_rw [h1]
        simp
      exact hsingle.symm

/-- Recursive cumulative reward of a state sequence from a classical MRM. -/
noncomputable def ClassicalMRM.pathReward (ℳ : ClassicalMRM S) : List S → ℝ
  | [] => 0
  | [_] => 0
  | s :: t :: w =>
    by classical exact
      if 0 < ℳ.pathProb (s :: t :: w) then ℳ.rewardMat s t + ℳ.pathReward (t :: w) else 0

private theorem ClassicalMRM.pathReward_cons_cons_of_pos (ℳ : ClassicalMRM S)
    {s t : S} {w : List S} (h : 0 < ℳ.pathProb (s :: t :: w)) :
    ℳ.pathReward (s :: t :: w) = ℳ.rewardMat s t + ℳ.pathReward (t :: w) := by
  rw [pathReward]
  simp only [h, ↓reduceIte]

private theorem ClassicalMRM.pathReward_cons_cons_of_not_pos (ℳ : ClassicalMRM S)
    {s t : S} {w : List S} (h : ¬(0 < ℳ.pathProb (s :: t :: w))) :
    ℳ.pathReward (s :: t :: w) = 0 := by
  rw [pathReward]
  simp only [h, ↓reduceIte]

/-- Convert a classical MRM into a free-monoid MRM. -/
noncomputable def ClassicalMRM.toMRM (ℳ : ClassicalMRM S) : MRM S where
  toMarkovChain := ℳ.toClassicalMarkovChain.toMarkovChain
  reward := ℳ.pathReward
  reward_singleton _ := rfl
  reward_of_prob_eq_zero x hx := by
    cases x with
    | nil => rfl
    | cons s t =>
      cases t with
      | nil => rfl
      | cons u v =>
        have h0 : ℳ.pathProb (s :: u :: v) = 0 := hx
        exact ℳ.pathReward_cons_cons_of_not_pos (by linarith)
  reward_add x y s hpos := by
    induction x with
    | nil => simp [pathReward]
    | cons a x' ih =>
      cases x' with
      | nil =>
        have h1 : 0 < ℳ.pathProb (a :: s :: y) := hpos
        have h2 : 0 < ℳ.pathProb [a, s] := by
          have hm := ℳ.pathProb_mul [a] y s
          rw [show [a] ++ s :: y = a :: s :: y from rfl] at hm
          rw [hm] at h1
          exact pos_of_mul_pos_left h1 (ℳ.pathProb_nonneg (s :: y))
        change ℳ.pathReward (a :: s :: y) = ℳ.pathReward [a, s] + ℳ.pathReward (s :: y)
        rw [ℳ.pathReward_cons_cons_of_pos h1, ℳ.pathReward_cons_cons_of_pos h2, pathReward,
          add_zero]
      | cons b x'' =>
        have hpos_all : 0 < ℳ.pathProb (a :: b :: (x'' ++ s :: y)) := hpos
        have hpos_tail : 0 < ℳ.pathProb (b :: (x'' ++ s :: y)) := by
          rw [ClassicalMarkovChain.pathProb_cons_cons] at hpos_all
          exact pos_of_mul_pos_right hpos_all (ℳ.trans_nonneg a b)
        have hpos_left : 0 < ℳ.pathProb (a :: b :: (x'' ++ [s])) := by
          have hm := ℳ.pathProb_mul (a :: b :: x'') y s
          simp only [List.cons_append] at hm
          rw [hm] at hpos_all
          exact pos_of_mul_pos_left hpos_all (ℳ.pathProb_nonneg (s :: y))
        have hih := ih hpos_tail
        change ℳ.pathReward (a :: b :: (x'' ++ s :: y)) =
          ℳ.pathReward (a :: b :: (x'' ++ [s])) + ℳ.pathReward (s :: y)
        rw [ℳ.pathReward_cons_cons_of_pos hpos_all, ℳ.pathReward_cons_cons_of_pos hpos_left]
        rw [show b :: (x'' ++ s :: y) = (b :: x'') ++ s :: y from rfl, hih, add_assoc]
        rfl

/-- Convert a free-monoid MRM into a classical MRM. -/
def MRM.toClassical (ℳ : MRM S) : ClassicalMRM S where
  toClassicalMarkovChain := ℳ.toMarkovChain.toClassical
  rewardMat s t := ℳ.reward [s, t]
  rewardMat_of_trans_eq_zero s t h := ℳ.reward_of_prob_eq_zero [s, t] h

@[simp]
theorem ClassicalMRM.toMRM_init (ℳ : ClassicalMRM S) : ℳ.toMRM.init = ℳ.init := by
  rw [toMRM]; rfl

@[simp]
theorem ClassicalMRM.toMRM_prob_pair (ℳ : ClassicalMRM S) (s t : S) :
    ℳ.toMRM.prob [s, t] = ℳ.trans s t := by
  rw [toMRM]
  change ℳ.pathProb [s, t] = ℳ.trans s t
  simp [ClassicalMarkovChain.pathProb]

@[simp]
theorem ClassicalMRM.toMRM_reward_pair (ℳ : ClassicalMRM S) (s t : S) :
    ℳ.toMRM.reward [s, t] = ℳ.rewardMat s t := by
  rw [toMRM]
  change ℳ.pathReward [s, t] = ℳ.rewardMat s t
  have hp : ℳ.pathProb [s, t] = ℳ.trans s t := by simp [ClassicalMarkovChain.pathProb]
  by_cases hpos : 0 < ℳ.trans s t
  · have hpos' : 0 < ℳ.pathProb [s, t] := hp.symm ▸ hpos
    rw [ℳ.pathReward_cons_cons_of_pos hpos', ClassicalMRM.pathReward, add_zero]
  · have hnot : ¬(0 < ℳ.pathProb [s, t]) := hp.symm ▸ hpos
    have h0 : ℳ.trans s t = 0 := le_antisymm (not_lt.mp hpos) (ℳ.trans_nonneg s t)
    rw [ℳ.pathReward_cons_cons_of_not_pos hnot, ℳ.rewardMat_of_trans_eq_zero s t h0]

/-- Canonical bijection between free-monoid MRMs and classical MRMs. -/
noncomputable def MRM.equivClassical : MRM S ≃ ClassicalMRM S where
  toFun := MRM.toClassical
  invFun := ClassicalMRM.toMRM
  left_inv ℳ := by
    have hmc : ℳ.toClassical.toMRM.toMarkovChain = ℳ.toMarkovChain :=
      MarkovChain.equivClassical.left_inv ℳ.toMarkovChain
    refine MRM.ext (congrArg MarkovChain.init hmc) (congrArg MarkovChain.prob hmc)
      (funext fun x ↦ ?_)
    induction x with
    | nil => simp [ClassicalMRM.toMRM]
    | cons a t ih =>
      cases t with
      | nil => simp [ClassicalMRM.toMRM, ClassicalMRM.pathReward, ℳ.reward_singleton]
      | cons b u =>
        change ℳ.toClassical.pathReward (a :: b :: u) = ℳ.reward (a :: b :: u)
        change ℳ.toClassical.pathReward (b :: u) = ℳ.reward (b :: u) at ih
        have hp_eq : ℳ.toClassical.pathProb (a :: b :: u) = ℳ.prob (a :: b :: u) :=
          (ℳ.toMarkovChain.prob_eq_pathProb (a :: b :: u)).symm
        by_cases hpos : 0 < ℳ.prob (a :: b :: u)
        · have hpos' : 0 < ℳ.toClassical.pathProb (a :: b :: u) := hp_eq.symm ▸ hpos
          rw [ℳ.toClassical.pathReward_cons_cons_of_pos hpos', ih, ℳ.reward_cons_cons hpos]
          rfl
        · have hnot : ¬(0 < ℳ.toClassical.pathProb (a :: b :: u)) := hp_eq.symm ▸ hpos
          rw [ℳ.toClassical.pathReward_cons_cons_of_not_pos hnot]
          have h0 : ℳ.prob (a :: b :: u) = 0 :=
            le_antisymm (not_lt.mp hpos) (ℳ.prob_nonneg _)
          exact (ℳ.reward_of_prob_eq_zero _ h0).symm
  right_inv ℳ := by
    have hmc : ℳ.toMRM.toClassical.toClassicalMarkovChain = ℳ.toClassicalMarkovChain :=
      MarkovChain.equivClassical.right_inv ℳ.toClassicalMarkovChain
    refine ClassicalMRM.ext (congrArg ClassicalMarkovChain.init hmc)
      (congrArg ClassicalMarkovChain.trans hmc) ?_
    ext s t
    change ℳ.pathReward [s, t] = ℳ.rewardMat s t
    have hp : ℳ.pathProb [s, t] = ℳ.trans s t := by simp
    by_cases hpos : 0 < ℳ.trans s t
    · have hpos' : 0 < ℳ.pathProb [s, t] := hp.symm ▸ hpos
      rw [ℳ.pathReward_cons_cons_of_pos hpos', ClassicalMRM.pathReward, add_zero]
    · have hnot : ¬(0 < ℳ.pathProb [s, t]) := hp.symm ▸ hpos
      have h0 : ℳ.trans s t = 0 :=
        le_antisymm (not_lt.mp hpos) (ℳ.trans_nonneg s t)
      rw [ℳ.pathReward_cons_cons_of_not_pos hnot, ℳ.rewardMat_of_trans_eq_zero s t h0]

/-! ### Probabilistic Model Checking Queries -/

/-- The absorbing states `{ s ∈ S | P(ss) = 1 }` of a Markov chain. -/
def MarkovChain.absorbingStates (M : MarkovChain S) : Set S :=
  {s | M.prob [s, s] = 1}

/-- Reachability probability `P^{s₀}(◇ t) = P(s₀ A* t)`. -/
noncomputable def MarkovChain.reachProb (M : MarkovChain S) (A : Set S) (t : S) : ℝ :=
  M.probMass ({[M.init]} * (letterLang A)∗ * {[t]})

theorem MarkovChain.reachProb_eq (M : MarkovChain S) (A : Set S) (t : S) :
    M.reachProb A t = M.probMass ({[M.init]} * (letterLang A)∗ * {[t]}) := by
  rw [reachProb]

/-- Expected accumulated reward `E^{s₀}(◇ t) = ∑_{x ∈ s₀ A* t} P(x) R(x)`. -/
noncomputable def MRM.expectedReward (ℳ : MRM S) (A : Set S) (t : S) : ℝ :=
  ∑' x : {w : List S // w ∈ ({[ℳ.init]} * (letterLang A)∗ * {[t]} : Language S)},
    ℳ.prob x.1 * ℳ.reward x.1

theorem MRM.expectedReward_eq (ℳ : MRM S) (A : Set S) (t : S) :
    ℳ.expectedReward A t =
      ∑' x : {w : List S // w ∈ ({[ℳ.init]} * (letterLang A)∗ * {[t]} : Language S)},
        ℳ.prob x.1 * ℳ.reward x.1 := by
  rw [expectedReward]

end MRMAPI

end Papers.arxiv_2608_25139
