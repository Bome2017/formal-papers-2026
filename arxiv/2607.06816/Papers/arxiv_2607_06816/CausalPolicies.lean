module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pedro Cesar Lopes Gerum, Jiong Liu, Ellen Bernal Cavalheiro, Luiz Felipe Martins, and Matteo
Giaretti, "Dynamic Driver Allocation Under Latent Demand Regimes: Indexability of a Partially
Observed Markov Decision Process", arXiv:2607.06816 (arXiv:2607.06816v1),
https://arxiv.org/abs/2607.06816. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_06816.Bellman

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Causal Single-Store and Coupled Multi-Store POMDP Policies

Formalization of non-anticipative finite-horizon POMDP policy trees, product predictive belief
weights across conditionally independent stores, cumulative expected reward and driver-hour
functionals, and Lagrangian wage-shift identities from Pedro Cesar Lopes Gerum, Jiong Liu, Ellen
Bernal Cavalheiro, Luiz
Felipe Martins, and Matteo Giaretti, *Dynamic Driver Allocation Under Latent Demand Regimes:
Indexability of a Partially Observed Markov Decision Process*
(`main.tex`, `arXiv:2607.06816v1`, Sections 3.3 and 6.1).

All declarations reside in `namespace Papers.arxiv_2607_06816`.

## Main declarations

- **Causal single-store policies (`CausalSinglePolicy`)**:
  - `Papers.arxiv_2607_06816.CausalSinglePolicy`,
    `Papers.arxiv_2607_06816.CausalSinglePolicy.headAct`,
    `Papers.arxiv_2607_06816.CausalSinglePolicy.headAct_mem`,
    `Papers.arxiv_2607_06816.CausalSinglePolicy.tailNext`.
  - `Papers.arxiv_2607_06816.singlePolicyEvalAtRem`,
    `Papers.arxiv_2607_06816.singlePolicyRewardAtRem`,
    `Papers.arxiv_2607_06816.singlePolicyDriversAtRem`,
    `Papers.arxiv_2607_06816.singlePolicyEvalAtRem_eq_sub`,
    `Papers.arxiv_2607_06816.singlePolicyEvalAtRem_le_valueAtRem`,
    `Papers.arxiv_2607_06816.optimalCausalSinglePolicy`,
    `Papers.arxiv_2607_06816.singlePolicyEvalAtRem_optimalCausalSinglePolicy`,
    `Papers.arxiv_2607_06816.singlePolicyDriversAtRem_optimalCausalSinglePolicy`,
    `Papers.arxiv_2607_06816.valueFunPrice_eq_sSup_causalSinglePolicy`.
- **Causal multi-store network policies and joint predictive weights**:
  - `Papers.arxiv_2607_06816.CausalNetworkPolicy`,
    `Papers.arxiv_2607_06816.CausalNetworkPolicy.ofIndependent`,
    `Papers.arxiv_2607_06816.jointBeliefWeight`,
    `Papers.arxiv_2607_06816.jointBeliefWeight_nonneg`,
    `Papers.arxiv_2607_06816.sum_jointBeliefWeight_eq_one`,
    `Papers.arxiv_2607_06816.sum_jointBeliefWeight_mul_single`.
  - `Papers.arxiv_2607_06816.networkPolicyEvalAtRem`,
    `Papers.arxiv_2607_06816.networkPolicyRewardAtRem`,
    `Papers.arxiv_2607_06816.networkPolicyDriversAtRem`,
    `Papers.arxiv_2607_06816.networkPolicyEvalAtRem_eq_sub`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2607.06816v1`, Section 6.1,
lines 755–780):

- `\label{eq:network_problem}` (lines 757–762): `CausalNetworkPolicy`, `jointBeliefWeight`,
  `networkPolicyRewardAtRem`, `networkPolicyDriversAtRem`.
- `\label{eq:lagrangian}` and `\label{eq:reward_lambda}` (lines 767–778):
  `singlePolicyEvalAtRem_eq_sub`, `valueFunPrice_eq_sSup_causalSinglePolicy`,
  `networkPolicyEvalAtRem_eq_sub`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06816

/-! ### Expectation and predictive-density helpers -/

section Helpers

private lemma sum_weights_mul_sum_emission_const_cp {K : ℕ} (m : StaffingModel K) {t : ℕ}
    (ht : t < m.T) (b : Convexity.StdSimplex ℝ (Fin K)) (c : ℝ) :
    (∑ k : Fin K, b.weights k * ∑ x ∈ Finset.Iic m.xMax, c * m.emission t k x) = c := by
  have hinner : ∀ k : Fin K,
      (∑ x ∈ Finset.Iic m.xMax, c * m.emission t k x) = c := fun k ↦ by
    rw [← Finset.mul_sum, m.hemission_sum t ht k, mul_one]
  simp_rw [hinner, ← Finset.sum_mul, b.total_of_fintype, one_mul]

/-- The predictive demand weights `beliefDenom m t b x` sum to `1` over `x ≤ m.xMax`. -/
theorem sum_beliefDenom_eq_one {K : ℕ} (m : StaffingModel K) {t : ℕ} (ht : t < m.T)
    (b : Convexity.StdSimplex ℝ (Fin K)) :
    (∑ x : ↥(Finset.Iic m.xMax), beliefDenom m t b x.1) = 1 := by
  simp only [beliefDenom_def, Finset.univ_eq_attach]
  rw [Finset.sum_comm]
  have hinner : ∀ k : Fin K,
      (∑ x ∈ (Finset.Iic m.xMax).attach, b.weights k * m.emission t k x.1) = b.weights k := by
    intro k
    rw [← Finset.mul_sum, Finset.sum_attach (Finset.Iic m.xMax), m.hemission_sum t ht k, mul_one]
  simp_rw [hinner, b.total_of_fintype]

/-- Rewriting an expectation against `beliefDenom m t b` as an iterated sum over latent regimes
and demand realizations. -/
theorem sum_beliefDenom_mul_eq {K : ℕ} (m : StaffingModel K) (t : ℕ)
    (b : Convexity.StdSimplex ℝ (Fin K)) (F : ℕ → ℝ) :
    (∑ x : ↥(Finset.Iic m.xMax), beliefDenom m t b x.1 * F x.1) =
      ∑ k : Fin K, b.weights k *
        ∑ x ∈ Finset.Iic m.xMax,
          (if _hx : x ≤ m.xMax then F x else 0) * m.emission t k x := by
  simp only [beliefDenom_def, Finset.univ_eq_attach, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_attach (Finset.Iic m.xMax)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [dite_eq_left (Finset.mem_Iic.mp x.2)]
  ring

/-- Congruence of `bayesUpdate` with respect to definitional equalities of the period index `t`. -/
theorem bayesUpdate_congr_t {K : ℕ} (m : StaffingModel K) {t₁ t₂ : ℕ} (ht_eq : t₁ = t₂)
    (ht₁ : t₁ < m.T) (ht₂ : t₂ < m.T) (b : Convexity.StdSimplex ℝ (Fin K)) {x : ℕ}
    (hx : x ≤ m.xMax) :
    bayesUpdate m t₁ ht₁ b x hx = bayesUpdate m t₂ ht₂ b x hx := by
  subst ht_eq
  rfl

end Helpers

/-! ### Causal single-store POMDP policies -/

section CausalSingleStore

/-- Non-anticipative finite-horizon single-store POMDP policy tree of depth `rem`, choosing a
feasible action in `m.actionSet` before observing demand `x ≤ m.xMax`. -/
inductive CausalSinglePolicy {K : ℕ} (m : StaffingModel K) : ℕ → Type
  | terminal : CausalSinglePolicy m 0
  | step (rem : ℕ) (act : ℕ) (hact : act ∈ m.actionSet)
      (next : ∀ x : ℕ, x ≤ m.xMax → CausalSinglePolicy m rem) :
      CausalSinglePolicy m (rem + 1)

/-- Head action of a nonempty-horizon `CausalSinglePolicy`. -/
def CausalSinglePolicy.headAct {K : ℕ} {m : StaffingModel K} {rem : ℕ} :
    CausalSinglePolicy m (rem + 1) → ℕ
  | .step _ a _ _ => a

/-- Feasibility proof of `CausalSinglePolicy.headAct`. -/
theorem CausalSinglePolicy.headAct_mem {K : ℕ} {m : StaffingModel K} {rem : ℕ} :
    ∀ π : CausalSinglePolicy m (rem + 1), π.headAct ∈ m.actionSet
  | .step _ _ ha _ => ha

/-- Continuation subtree of a nonempty-horizon `CausalSinglePolicy` after observing
`x ≤ m.xMax`. -/
def CausalSinglePolicy.tailNext {K : ℕ} {m : StaffingModel K} {rem : ℕ} :
    CausalSinglePolicy m (rem + 1) → ∀ x : ℕ, x ≤ m.xMax → CausalSinglePolicy m rem
  | .step _ _ _ next => next

/-- Expected Lagrangian-augmented reward of a `CausalSinglePolicy` over `rem` remaining periods,
under driver wage `m.cₐ + lam` and terminal lost-sale value `-m.cLost * s`. -/
noncomputable def singlePolicyEvalAtRem {K : ℕ} (m : StaffingModel K) (lam : ℝ) :
    ∀ (rem : ℕ), CausalSinglePolicy m rem → ℕ → Convexity.StdSimplex ℝ (Fin K) → ℝ
  | 0, .terminal, s, _ => -m.cLost * (s : ℝ)
  | rem + 1, .step _ a _ next, s, b =>
    let t := m.T - (rem + 1)
    have ht : t < m.T := Nat.sub_lt m.hT (Nat.succ_pos rem)
    ∑ k : Fin K, b.weights k *
      ∑ x ∈ Finset.Iic m.xMax,
        (if hx : x ≤ m.xMax then
          periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x +
            singlePolicyEvalAtRem m lam rem (next x hx) (nextBacklog m.v s x a)
              (bayesUpdate m t ht b x hx)
        else 0) * m.emission t k x

/-- Base case `rem = 0` of `singlePolicyEvalAtRem`. -/
@[simp]
theorem singlePolicyEvalAtRem_zero {K : ℕ} (m : StaffingModel K) (lam : ℝ)
    (π : CausalSinglePolicy m 0) (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    singlePolicyEvalAtRem m lam 0 π s b = -m.cLost * (s : ℝ) := by
  cases π
  rfl

/-- Step equation of `singlePolicyEvalAtRem`. -/
theorem singlePolicyEvalAtRem_step {K : ℕ} (m : StaffingModel K) (lam : ℝ) (rem : ℕ) (a : ℕ)
    (ha : a ∈ m.actionSet) (next : ∀ x : ℕ, x ≤ m.xMax → CausalSinglePolicy m rem)
    (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    singlePolicyEvalAtRem m lam (rem + 1) (.step rem a ha next) s b =
      let t := m.T - (rem + 1)
      have ht : t < m.T := Nat.sub_lt m.hT (Nat.succ_pos rem)
      ∑ k : Fin K, b.weights k *
        ∑ x ∈ Finset.Iic m.xMax,
          (if hx : x ≤ m.xMax then
            periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x +
              singlePolicyEvalAtRem m lam rem (next x hx) (nextBacklog m.v s x a)
                (bayesUpdate m t ht b x hx)
          else 0) * m.emission t k x := rfl

/-- Unpriced expected cumulative reward of a `CausalSinglePolicy` over `rem` remaining periods. -/
noncomputable def singlePolicyRewardAtRem {K : ℕ} (m : StaffingModel K) :
    ∀ (rem : ℕ), CausalSinglePolicy m rem → ℕ → Convexity.StdSimplex ℝ (Fin K) → ℝ :=
  singlePolicyEvalAtRem m 0

/-- Definitional equality for `singlePolicyRewardAtRem`. -/
theorem singlePolicyRewardAtRem_def {K : ℕ} (m : StaffingModel K) (rem : ℕ)
    (π : CausalSinglePolicy m rem) (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)) :
    singlePolicyRewardAtRem m rem π s b = singlePolicyEvalAtRem m 0 rem π s b := rfl

/-- Expected cumulative driver-hours consumed by a `CausalSinglePolicy` over `rem` remaining
periods. -/
noncomputable def singlePolicyDriversAtRem {K : ℕ} (m : StaffingModel K) :
    ∀ (rem : ℕ), CausalSinglePolicy m rem → Convexity.StdSimplex ℝ (Fin K) → ℝ
  | 0, .terminal, _ => 0
  | rem + 1, .step _ a _ next, b =>
    let t := m.T - (rem + 1)
    have ht : t < m.T := Nat.sub_lt m.hT (Nat.succ_pos rem)
    (a : ℝ) + ∑ k : Fin K, b.weights k *
      ∑ x ∈ Finset.Iic m.xMax,
        (if hx : x ≤ m.xMax then
          singlePolicyDriversAtRem m rem (next x hx) (bayesUpdate m t ht b x hx)
        else 0) * m.emission t k x

/-- Base case `rem = 0` of `singlePolicyDriversAtRem`. -/
@[simp]
theorem singlePolicyDriversAtRem_zero {K : ℕ} (m : StaffingModel K)
    (π : CausalSinglePolicy m 0) (b : Convexity.StdSimplex ℝ (Fin K)) :
    singlePolicyDriversAtRem m 0 π b = 0 := by
  cases π
  rfl

/-- Lagrangian wage-shift identity for a single-store policy. -/
theorem singlePolicyEvalAtRem_eq_sub {K : ℕ} (m : StaffingModel K) (lam : ℝ) :
    ∀ (rem : ℕ) (π : CausalSinglePolicy m rem) (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)),
      singlePolicyEvalAtRem m lam rem π s b =
        singlePolicyRewardAtRem m rem π s b - lam * singlePolicyDriversAtRem m rem π b
  | 0, .terminal, s, b => by simp [singlePolicyRewardAtRem_def]
  | rem + 1, .step _ a hact next, s, b => by
    let t := m.T - (rem + 1)
    have ht : t < m.T := Nat.sub_lt m.hT (Nat.succ_pos rem)
    simp only [singlePolicyRewardAtRem_def, singlePolicyEvalAtRem, singlePolicyDriversAtRem]
    have hconst := sum_weights_mul_sum_emission_const_cp m ht b (lam * (a : ℝ))
    have hlam_pull :
        lam * ∑ k : Fin K, b.weights k * ∑ x ∈ Finset.Iic m.xMax,
          (if hx : x ≤ m.xMax then
            singlePolicyDriversAtRem m rem (next x hx) (bayesUpdate m t ht b x hx)
          else 0) * m.emission t k x =
        ∑ k : Fin K, b.weights k * ∑ x ∈ Finset.Iic m.xMax,
          lam * ((if hx : x ≤ m.xMax then
            singlePolicyDriversAtRem m rem (next x hx) (bayesUpdate m t ht b x hx)
          else 0) * m.emission t k x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_left_comm, Finset.mul_sum]
    have hterm :
        (∑ k : Fin K, b.weights k * ∑ x ∈ Finset.Iic m.xMax,
          (if hx : x ≤ m.xMax then
            periodRewardRaw m.p (m.cₐ + lam) m.cₚ m.cb m.v s a x +
              singlePolicyEvalAtRem m lam rem (next x hx) (nextBacklog m.v s x a)
                (bayesUpdate m t ht b x hx)
          else 0) * m.emission t k x) =
        (∑ k : Fin K, b.weights k * ∑ x ∈ Finset.Iic m.xMax,
          (if hx : x ≤ m.xMax then
            periodRewardRaw m.p (m.cₐ + 0) m.cₚ m.cb m.v s a x +
              singlePolicyEvalAtRem m 0 rem (next x hx) (nextBacklog m.v s x a)
                (bayesUpdate m t ht b x hx)
          else 0) * m.emission t k x) -
        (∑ k : Fin K, b.weights k * ∑ x ∈ Finset.Iic m.xMax,
          lam * (a : ℝ) * m.emission t k x) -
        lam * ∑ k : Fin K, b.weights k * ∑ x ∈ Finset.Iic m.xMax,
          (if hx : x ≤ m.xMax then
            singlePolicyDriversAtRem m rem (next x hx) (bayesUpdate m t ht b x hx)
          else 0) * m.emission t k x := by
      rw [hlam_pull, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_sub, ← mul_sub]
      refine congrArg (b.weights k * ·) ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x hx_mem ↦ ?_
      have hx : x ≤ m.xMax := Finset.mem_Iic.mp hx_mem
      have hih := singlePolicyEvalAtRem_eq_sub m lam rem (next x hx) (nextBacklog m.v s x a)
        (bayesUpdate m t ht b x hx)
      rw [singlePolicyRewardAtRem_def] at hih
      simp only [dite_eq_left hx, hih, periodRewardRaw_def]
      ring
    rw [hterm, hconst]
    ring

/-- Bellman optimality upper bound: no causal single-store policy outperforms `valueAtRem`. -/
theorem singlePolicyEvalAtRem_le_valueAtRem {K : ℕ} (m : StaffingModel K) (lam : ℝ) :
    ∀ (rem : ℕ) (π : CausalSinglePolicy m rem) (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)),
      singlePolicyEvalAtRem m lam rem π s b ≤ valueAtRem m lam rem s b
  | 0, .terminal, s, b => by simp
  | rem + 1, .step _ a hact next, s, b => by
    let t := m.T - (rem + 1)
    have ht : t < m.T := Nat.sub_lt m.hT (Nat.succ_pos rem)
    rw [singlePolicyEvalAtRem, valueAtRem_succ]
    refine le_trans ?_ (Finset.le_sup' _ hact)
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x hx_mem ↦ ?_) (b.weights_nonneg k)
    have hx : x ≤ m.xMax := Finset.mem_Iic.mp hx_mem
    refine mul_le_mul_of_nonneg_right ?_ (m.hemission_nonneg t ht k x hx)
    simp only [dite_eq_left hx]
    exact add_le_add le_rfl
      (singlePolicyEvalAtRem_le_valueAtRem m lam rem (next x hx) (nextBacklog m.v s x a)
        (bayesUpdate m t ht b x hx))

/-- Bellman-optimal `CausalSinglePolicy` for shadow price `lam`. -/
noncomputable def optimalCausalSinglePolicy {K : ℕ} (m : StaffingModel K) (lam : ℝ) :
    ∀ (rem : ℕ), ℕ → Convexity.StdSimplex ℝ (Fin K) → CausalSinglePolicy m rem
  | 0, _, _ => .terminal
  | rem + 1, s, b =>
    let t := m.T - (rem + 1)
    have ht : t < m.T := Nat.sub_lt m.hT (Nat.succ_pos rem)
    let aStar := optimalActionPrice m lam t s b
    .step rem aStar (optimalActionPrice_mem m lam t s b) fun x hx ↦
      optimalCausalSinglePolicy m lam rem (nextBacklog m.v s x aStar)
        (bayesUpdate m t ht b x hx)

/-- `optimalCausalSinglePolicy m lam` attains `valueAtRem m lam` for every horizon
`rem ≤ m.T`. -/
theorem singlePolicyEvalAtRem_optimalCausalSinglePolicy {K : ℕ} (m : StaffingModel K)
    (lam : ℝ) :
    ∀ (rem : ℕ), rem ≤ m.T → ∀ (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)),
      singlePolicyEvalAtRem m lam rem (optimalCausalSinglePolicy m lam rem s b) s b =
        valueAtRem m lam rem s b
  | 0, _, s, b => by simp
  | rem + 1, hrem, s, b => by
    let t := m.T - (rem + 1)
    have ht : t < m.T := Nat.sub_lt m.hT (Nat.succ_pos rem)
    have hsub : m.T - t = rem + 1 := by dsimp only [t]; omega
    have hsub1 : m.T - (t + 1) = rem := by dsimp only [t]; omega
    rw [optimalCausalSinglePolicy, singlePolicyEvalAtRem]
    trans qFunPrice m lam t s b (optimalActionPrice m lam t s b)
    · rw [qFunPrice_eq_of_lt m lam ht s b _]
      refine Finset.sum_congr rfl fun k _ ↦ congrArg (b.weights k * ·) ?_
      refine Finset.sum_congr rfl fun x hx_mem ↦ ?_
      have hx : x ≤ m.xMax := Finset.mem_Iic.mp hx_mem
      have hih := singlePolicyEvalAtRem_optimalCausalSinglePolicy m lam rem (by omega)
        (nextBacklog m.v s x (optimalActionPrice m lam t s b)) (bayesUpdate m t ht b x hx)
      rw [dite_eq_left hx, dite_eq_left hx, hih, valueFunPrice_def, hsub1]
    · rw [qFunPrice_optimalActionPrice m lam ht s b, valueFunPrice_def, hsub]

/-- `optimalCausalSinglePolicy m lam` achieves `expectedDriversAtRem m lam` for `rem ≤ m.T`. -/
theorem singlePolicyDriversAtRem_optimalCausalSinglePolicy {K : ℕ} (m : StaffingModel K)
    (lam : ℝ) :
    ∀ (rem : ℕ), rem ≤ m.T → ∀ (s : ℕ) (b : Convexity.StdSimplex ℝ (Fin K)),
      singlePolicyDriversAtRem m rem (optimalCausalSinglePolicy m lam rem s b) b =
        expectedDriversAtRem m lam rem s b
  | 0, _, _, _ => by simp
  | rem + 1, hrem, s, b => by
    let t := m.T - (rem + 1)
    have ht : t < m.T := Nat.sub_lt m.hT (Nat.succ_pos rem)
    rw [optimalCausalSinglePolicy, singlePolicyDriversAtRem, expectedDriversAtRem_succ]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (b.weights k * ·) ?_
    refine Finset.sum_congr rfl fun x hx_mem ↦ ?_
    have hx : x ≤ m.xMax := Finset.mem_Iic.mp hx_mem
    have hih := singlePolicyDriversAtRem_optimalCausalSinglePolicy m lam rem (by omega)
      (nextBacklog m.v s x (optimalActionPrice m lam t s b)) (bayesUpdate m t ht b x hx)
    rw [dite_eq_left hx, dite_eq_left hx, hih]

/-- Per-store Lagrangian subproblem supremum (`L_ℓ(λ)` in `\label{eq:lagrangian}`) over all
non-anticipative single-store policies equals `valueFunPrice m lam 0 s₀ b₀`. -/
theorem valueFunPrice_eq_sSup_causalSinglePolicy {K : ℕ} (m : StaffingModel K) (lam : ℝ)
    (s₀ : ℕ) (b₀ : Convexity.StdSimplex ℝ (Fin K)) :
    valueFunPrice m lam 0 s₀ b₀ =
      sSup (Set.range fun π : CausalSinglePolicy m m.T ↦
        singlePolicyRewardAtRem m m.T π s₀ b₀ - lam * singlePolicyDriversAtRem m m.T π b₀) := by
  have hval : valueFunPrice m lam 0 s₀ b₀ = valueAtRem m lam m.T s₀ b₀ := by
    rw [valueFunPrice_def, Nat.sub_zero]
  rw [hval]
  refine le_antisymm ?_ ?_
  · have hbdd : BddAbove (Set.range fun π : CausalSinglePolicy m m.T ↦
        singlePolicyRewardAtRem m m.T π s₀ b₀ - lam * singlePolicyDriversAtRem m m.T π b₀) := by
      refine ⟨valueAtRem m lam m.T s₀ b₀, ?_⟩
      rintro _ ⟨π, rfl⟩
      dsimp only
      rw [← singlePolicyEvalAtRem_eq_sub]
      exact singlePolicyEvalAtRem_le_valueAtRem m lam m.T π s₀ b₀
    have hopt := singlePolicyEvalAtRem_optimalCausalSinglePolicy m lam m.T le_rfl s₀ b₀
    rw [singlePolicyEvalAtRem_eq_sub] at hopt
    rw [← hopt]
    exact le_csSup hbdd ⟨optimalCausalSinglePolicy m lam m.T s₀ b₀, rfl⟩
  · refine csSup_le ⟨_, ⟨optimalCausalSinglePolicy m lam m.T s₀ b₀, rfl⟩⟩ ?_
    rintro _ ⟨π, rfl⟩
    dsimp only
    rw [← singlePolicyEvalAtRem_eq_sub]
    exact singlePolicyEvalAtRem_le_valueAtRem m lam m.T π s₀ b₀

end CausalSingleStore

/-! ### Coupled multi-store POMDP policies and joint belief weights -/

section CausalNetwork

/-- Non-anticipative finite-horizon coupled network policy tree of depth `rem` over `L` stores:
at each step, the platform chooses a joint action profile `act : Fin L → ℕ` in
`∏ ℓ, (m ℓ).actionSet` before observing the demand profile `x : Fin L → ℕ`. -/
inductive CausalNetworkPolicy {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) : ℕ → Type
  | terminal : CausalNetworkPolicy m 0
  | step (rem : ℕ) (act : Fin L → ℕ) (hact : ∀ ℓ, act ℓ ∈ (m ℓ).actionSet)
      (next : ∀ x : Fin L → ℕ, (∀ ℓ, x ℓ ≤ (m ℓ).xMax) → CausalNetworkPolicy m rem) :
      CausalNetworkPolicy m (rem + 1)

/-- Assemble a `CausalNetworkPolicy` from independent per-store `CausalSinglePolicy` trees. -/
def CausalNetworkPolicy.ofIndependent {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) :
    ∀ (rem : ℕ), (∀ ℓ : Fin L, CausalSinglePolicy (m ℓ) rem) → CausalNetworkPolicy m rem
  | 0, _ => .terminal
  | rem + 1, πs =>
    .step rem (fun ℓ ↦ (πs ℓ).headAct) (fun ℓ ↦ (πs ℓ).headAct_mem) fun x hx ↦
      ofIndependent m rem fun ℓ ↦ (πs ℓ).tailNext (x ℓ) (hx ℓ)

/-- Step equation for `CausalNetworkPolicy.ofIndependent`. -/
theorem CausalNetworkPolicy.ofIndependent_succ {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (rem : ℕ)
    (πs : ∀ ℓ : Fin L, CausalSinglePolicy (m ℓ) (rem + 1)) :
    CausalNetworkPolicy.ofIndependent m (rem + 1) πs =
      .step rem (fun ℓ ↦ (πs ℓ).headAct) (fun ℓ ↦ (πs ℓ).headAct_mem) fun x hx ↦
        CausalNetworkPolicy.ofIndependent m rem fun ℓ ↦ (πs ℓ).tailNext (x ℓ) (hx ℓ) := rfl

/-- Product predictive probability weight `∏ ℓ, beliefDenom (m ℓ) t (b ℓ) (x ℓ)` across `L`
conditionally independent stores at active period `t`. -/
noncomputable def jointBeliefWeight {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (t : ℕ)
    (b : ∀ ℓ : Fin L, Convexity.StdSimplex ℝ (Fin (K ℓ)))
    (x : ∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)) : ℝ :=
  ∏ ℓ : Fin L, beliefDenom (m ℓ) t (b ℓ) (x ℓ).1

/-- Definitional equality for `jointBeliefWeight`. -/
theorem jointBeliefWeight_def {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (t : ℕ)
    (b : ∀ ℓ : Fin L, Convexity.StdSimplex ℝ (Fin (K ℓ)))
    (x : ∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)) :
    jointBeliefWeight m t b x = ∏ ℓ : Fin L, beliefDenom (m ℓ) t (b ℓ) (x ℓ).1 := rfl

/-- Nonnegativity of the product predictive weight `jointBeliefWeight`. -/
theorem jointBeliefWeight_nonneg {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) {t : ℕ} (ht : ∀ ℓ, t < (m ℓ).T)
    (b : ∀ ℓ : Fin L, Convexity.StdSimplex ℝ (Fin (K ℓ)))
    (x : ∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)) :
    0 ≤ jointBeliefWeight m t b x := by
  exact Finset.prod_nonneg fun ℓ _ ↦
    beliefDenom_nonneg (m ℓ) (ht ℓ) (b ℓ) (Finset.mem_Iic.mp (x ℓ).2)

/-- Normalization of the product predictive weight `jointBeliefWeight` over all store demand
profiles. -/
theorem sum_jointBeliefWeight_eq_one {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) {t : ℕ} (ht : ∀ ℓ, t < (m ℓ).T)
    (b : ∀ ℓ : Fin L, Convexity.StdSimplex ℝ (Fin (K ℓ))) :
    (∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)), jointBeliefWeight m t b x) = 1 := by
  calc
    (∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)), jointBeliefWeight m t b x)
      = ∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
          ∏ ℓ : Fin L, beliefDenom (m ℓ) t (b ℓ) (x ℓ).1 := rfl
    _ = ∏ ℓ : Fin L, ∑ y : ↥(Finset.Iic (m ℓ).xMax), beliefDenom (m ℓ) t (b ℓ) y.1 :=
        (Fintype.prod_sum fun ℓ (y : ↥(Finset.Iic (m ℓ).xMax)) ↦
          beliefDenom (m ℓ) t (b ℓ) y.1).symm
    _ = 1 := Finset.prod_eq_one fun ℓ _ ↦ sum_beliefDenom_eq_one (m ℓ) (ht ℓ) (b ℓ)

/-- Marginalization identity: integrating a single-store function `F (x ℓ₀)` against
`jointBeliefWeight` reduces to the single-store marginal expectation against `beliefDenom`. -/
theorem sum_jointBeliefWeight_mul_single {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) {t : ℕ} (ht : ∀ ℓ, t < (m ℓ).T)
    (b : ∀ ℓ : Fin L, Convexity.StdSimplex ℝ (Fin (K ℓ)))
    (ℓ₀ : Fin L) (F : ℕ → ℝ) :
    (∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
      jointBeliefWeight m t b x * F (x ℓ₀).1) =
      ∑ y : ↥(Finset.Iic (m ℓ₀).xMax), beliefDenom (m ℓ₀) t (b ℓ₀) y.1 * F y.1 := by
  classical
  let g : ∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax) → ℝ := fun ℓ y ↦
    if ℓ = ℓ₀ then beliefDenom (m ℓ) t (b ℓ) y.1 * F y.1 else beliefDenom (m ℓ) t (b ℓ) y.1
  have hterm :
      (∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
        jointBeliefWeight m t b x * F (x ℓ₀).1) =
        ∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)), ∏ ℓ : Fin L, g ℓ (x ℓ) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [jointBeliefWeight_def, ← Finset.mul_prod_erase Finset.univ
      (fun ℓ ↦ beliefDenom (m ℓ) t (b ℓ) (x ℓ).1) (Finset.mem_univ ℓ₀)]
    rw [← Finset.mul_prod_erase Finset.univ (fun ℓ ↦ g ℓ (x ℓ)) (Finset.mem_univ ℓ₀)]
    have hg0 : g ℓ₀ (x ℓ₀) = beliefDenom (m ℓ₀) t (b ℓ₀) (x ℓ₀).1 * F (x ℓ₀).1 := by
      dsimp only [g]
      exact ite_eq_left rfl
    have hprod_eq :
        (∏ ℓ ∈ Finset.univ.erase ℓ₀, beliefDenom (m ℓ) t (b ℓ) (x ℓ).1) =
          ∏ ℓ ∈ Finset.univ.erase ℓ₀, g ℓ (x ℓ) := by
      refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      dsimp only [g]
      rw [ite_eq_right (Finset.ne_of_mem_erase hℓ)]
    rw [hg0, ← hprod_eq]
    ring
  calc
    (∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
        jointBeliefWeight m t b x * F (x ℓ₀).1)
      = ∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)), ∏ ℓ : Fin L, g ℓ (x ℓ) := hterm
    _ = ∏ ℓ : Fin L, ∑ y : ↥(Finset.Iic (m ℓ).xMax), g ℓ y := (Fintype.prod_sum g).symm
    _ = ∑ y : ↥(Finset.Iic (m ℓ₀).xMax), g ℓ₀ y := by
        refine Finset.prod_eq_single ℓ₀
          (fun ℓ _ hne ↦ ?_) (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)
        simp only [g, ite_eq_right hne]
        exact sum_beliefDenom_eq_one (m ℓ) (ht ℓ) (b ℓ)
    _ = ∑ y : ↥(Finset.Iic (m ℓ₀).xMax), beliefDenom (m ℓ₀) t (b ℓ₀) y.1 * F y.1 := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [g, ite_eq_left rfl]

/-- Expected Lagrangian-augmented network reward of a `CausalNetworkPolicy` over `rem` remaining
periods under shadow price `lam`. -/
noncomputable def networkPolicyEvalAtRem {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (lam : ℝ) :
    ∀ (rem : ℕ), CausalNetworkPolicy m rem → (Fin L → ℕ) →
      (∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) → ℝ
  | 0, .terminal, s, _ => ∑ ℓ : Fin L, -(m ℓ).cLost * (s ℓ : ℝ)
  | rem + 1, .step _ act _ next, s, b =>
    let t := T - (rem + 1)
    have ht : ∀ ℓ, t < (m ℓ).T := fun ℓ ↦ by rw [hT ℓ]; exact Nat.sub_lt hT_pos (Nat.succ_pos rem)
    ∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
      jointBeliefWeight m t b x *
        ((∑ ℓ : Fin L,
            periodRewardRaw (m ℓ).p ((m ℓ).cₐ + lam) (m ℓ).cₚ (m ℓ).cb (m ℓ).v
              (s ℓ) (act ℓ) (x ℓ).1) +
          networkPolicyEvalAtRem m T hT_pos hT lam rem
            (next (fun ℓ ↦ (x ℓ).1) (fun ℓ ↦ Finset.mem_Iic.mp (x ℓ).2))
            (fun ℓ ↦ nextBacklog (m ℓ).v (s ℓ) (x ℓ).1 (act ℓ))
            (fun ℓ ↦ bayesUpdate (m ℓ) t (ht ℓ) (b ℓ) (x ℓ).1 (Finset.mem_Iic.mp (x ℓ).2)))

/-- Base case `rem = 0` of `networkPolicyEvalAtRem`. -/
@[simp]
theorem networkPolicyEvalAtRem_zero {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (lam : ℝ) (π : CausalNetworkPolicy m 0)
    (s : Fin L → ℕ) (b : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) :
    networkPolicyEvalAtRem m T hT_pos hT lam 0 π s b =
      ∑ ℓ : Fin L, -(m ℓ).cLost * (s ℓ : ℝ) := by
  cases π
  rfl

/-- Step equation of `networkPolicyEvalAtRem`. -/
theorem networkPolicyEvalAtRem_step {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (lam : ℝ) (rem : ℕ) (act : Fin L → ℕ)
    (hact : ∀ ℓ, act ℓ ∈ (m ℓ).actionSet)
    (next : ∀ x : Fin L → ℕ, (∀ ℓ, x ℓ ≤ (m ℓ).xMax) → CausalNetworkPolicy m rem)
    (s : Fin L → ℕ) (b : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) :
    networkPolicyEvalAtRem m T hT_pos hT lam (rem + 1) (.step rem act hact next) s b =
      let t := T - (rem + 1)
      have ht : ∀ ℓ, t < (m ℓ).T := fun ℓ ↦ by
        rw [hT ℓ]
        exact Nat.sub_lt hT_pos (Nat.succ_pos rem)
      ∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
        jointBeliefWeight m t b x *
          ((∑ ℓ : Fin L,
              periodRewardRaw (m ℓ).p ((m ℓ).cₐ + lam) (m ℓ).cₚ (m ℓ).cb (m ℓ).v
                (s ℓ) (act ℓ) (x ℓ).1) +
            networkPolicyEvalAtRem m T hT_pos hT lam rem
              (next (fun ℓ ↦ (x ℓ).1) (fun ℓ ↦ Finset.mem_Iic.mp (x ℓ).2))
              (fun ℓ ↦ nextBacklog (m ℓ).v (s ℓ) (x ℓ).1 (act ℓ))
              (fun ℓ ↦ bayesUpdate (m ℓ) t (ht ℓ) (b ℓ) (x ℓ).1
                (Finset.mem_Iic.mp (x ℓ).2))) := rfl

/-- Unpriced expected cumulative network reward of a `CausalNetworkPolicy` over `rem` remaining
periods. -/
noncomputable def networkPolicyRewardAtRem {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) :
    ∀ (rem : ℕ), CausalNetworkPolicy m rem → (Fin L → ℕ) →
      (∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) → ℝ :=
  networkPolicyEvalAtRem m T hT_pos hT 0

/-- Definitional equality for `networkPolicyRewardAtRem`. -/
theorem networkPolicyRewardAtRem_def {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (rem : ℕ) (π : CausalNetworkPolicy m rem)
    (s : Fin L → ℕ) (b : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) :
    networkPolicyRewardAtRem m T hT_pos hT rem π s b =
      networkPolicyEvalAtRem m T hT_pos hT 0 rem π s b := rfl

/-- Expected total driver-hours consumed across all `L` stores by a `CausalNetworkPolicy`. -/
noncomputable def networkPolicyDriversAtRem {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) :
    ∀ (rem : ℕ), CausalNetworkPolicy m rem →
      (∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) → ℝ
  | 0, .terminal, _ => 0
  | rem + 1, .step _ act _ next, b =>
    let t := T - (rem + 1)
    have ht : ∀ ℓ, t < (m ℓ).T := fun ℓ ↦ by rw [hT ℓ]; exact Nat.sub_lt hT_pos (Nat.succ_pos rem)
    (∑ ℓ : Fin L, (act ℓ : ℝ)) +
      ∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
        jointBeliefWeight m t b x *
          networkPolicyDriversAtRem m T hT_pos hT rem
            (next (fun ℓ ↦ (x ℓ).1) (fun ℓ ↦ Finset.mem_Iic.mp (x ℓ).2))
            (fun ℓ ↦ bayesUpdate (m ℓ) t (ht ℓ) (b ℓ) (x ℓ).1 (Finset.mem_Iic.mp (x ℓ).2))

/-- Base case `rem = 0` of `networkPolicyDriversAtRem`. -/
@[simp]
theorem networkPolicyDriversAtRem_zero {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (π : CausalNetworkPolicy m 0)
    (b : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) :
    networkPolicyDriversAtRem m T hT_pos hT 0 π b = 0 := by
  cases π
  rfl

/-- Step equation of `networkPolicyDriversAtRem`. -/
theorem networkPolicyDriversAtRem_step {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (rem : ℕ) (act : Fin L → ℕ)
    (hact : ∀ ℓ, act ℓ ∈ (m ℓ).actionSet)
    (next : ∀ x : Fin L → ℕ, (∀ ℓ, x ℓ ≤ (m ℓ).xMax) → CausalNetworkPolicy m rem)
    (b : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))) :
    networkPolicyDriversAtRem m T hT_pos hT (rem + 1) (.step rem act hact next) b =
      let t := T - (rem + 1)
      have ht : ∀ ℓ, t < (m ℓ).T := fun ℓ ↦ by
        rw [hT ℓ]
        exact Nat.sub_lt hT_pos (Nat.succ_pos rem)
      (∑ ℓ : Fin L, (act ℓ : ℝ)) +
        ∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
          jointBeliefWeight m t b x *
            networkPolicyDriversAtRem m T hT_pos hT rem
              (next (fun ℓ ↦ (x ℓ).1) (fun ℓ ↦ Finset.mem_Iic.mp (x ℓ).2))
              (fun ℓ ↦ bayesUpdate (m ℓ) t (ht ℓ) (b ℓ) (x ℓ).1
                (Finset.mem_Iic.mp (x ℓ).2)) := rfl

/-- Lagrangian wage-shift identity for any coupled `CausalNetworkPolicy`. -/
theorem networkPolicyEvalAtRem_eq_sub {L : ℕ} {K : Fin L → ℕ}
    (m : ∀ ℓ : Fin L, StaffingModel (K ℓ)) (T : ℕ) (hT_pos : 0 < T)
    (hT : ∀ ℓ, (m ℓ).T = T) (lam : ℝ) :
    ∀ (rem : ℕ) (π : CausalNetworkPolicy m rem) (s : Fin L → ℕ)
      (b : ∀ ℓ, Convexity.StdSimplex ℝ (Fin (K ℓ))),
      networkPolicyEvalAtRem m T hT_pos hT lam rem π s b =
        networkPolicyRewardAtRem m T hT_pos hT rem π s b -
          lam * networkPolicyDriversAtRem m T hT_pos hT rem π b
  | 0, .terminal, s, b => by simp [networkPolicyRewardAtRem_def]
  | rem + 1, .step _ act hact next, s, b => by
    let t := T - (rem + 1)
    have ht : ∀ ℓ, t < (m ℓ).T := fun ℓ ↦ by rw [hT ℓ]; exact Nat.sub_lt hT_pos (Nat.succ_pos rem)
    simp only [networkPolicyRewardAtRem_def, networkPolicyEvalAtRem, networkPolicyDriversAtRem]
    have hsum_w := sum_jointBeliefWeight_eq_one m ht b
    have hexpand :
        (∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
          jointBeliefWeight m t b x *
            ((∑ ℓ : Fin L,
                periodRewardRaw (m ℓ).p ((m ℓ).cₐ + lam) (m ℓ).cₚ (m ℓ).cb (m ℓ).v
                  (s ℓ) (act ℓ) (x ℓ).1) +
              networkPolicyEvalAtRem m T hT_pos hT lam rem
                (next (fun ℓ ↦ (x ℓ).1) (fun ℓ ↦ Finset.mem_Iic.mp (x ℓ).2))
                (fun ℓ ↦ nextBacklog (m ℓ).v (s ℓ) (x ℓ).1 (act ℓ))
                (fun ℓ ↦ bayesUpdate (m ℓ) t (ht ℓ) (b ℓ) (x ℓ).1
                  (Finset.mem_Iic.mp (x ℓ).2)))) =
        (∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
          jointBeliefWeight m t b x *
            ((∑ ℓ : Fin L,
                periodRewardRaw (m ℓ).p ((m ℓ).cₐ + 0) (m ℓ).cₚ (m ℓ).cb (m ℓ).v
                  (s ℓ) (act ℓ) (x ℓ).1) +
              networkPolicyEvalAtRem m T hT_pos hT 0 rem
                (next (fun ℓ ↦ (x ℓ).1) (fun ℓ ↦ Finset.mem_Iic.mp (x ℓ).2))
                (fun ℓ ↦ nextBacklog (m ℓ).v (s ℓ) (x ℓ).1 (act ℓ))
                (fun ℓ ↦ bayesUpdate (m ℓ) t (ht ℓ) (b ℓ) (x ℓ).1
                  (Finset.mem_Iic.mp (x ℓ).2)))) -
        (∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
          jointBeliefWeight m t b x * (lam * ∑ ℓ : Fin L, (act ℓ : ℝ))) -
        lam * ∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
          jointBeliefWeight m t b x *
            networkPolicyDriversAtRem m T hT_pos hT rem
              (next (fun ℓ ↦ (x ℓ).1) (fun ℓ ↦ Finset.mem_Iic.mp (x ℓ).2))
              (fun ℓ ↦ bayesUpdate (m ℓ) t (ht ℓ) (b ℓ) (x ℓ).1
                (Finset.mem_Iic.mp (x ℓ).2)) := by
      have hlam_sum :
          (lam * ∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
            jointBeliefWeight m t b x *
              networkPolicyDriversAtRem m T hT_pos hT rem
                (next (fun ℓ ↦ (x ℓ).1) (fun ℓ ↦ Finset.mem_Iic.mp (x ℓ).2))
                (fun ℓ ↦ bayesUpdate (m ℓ) t (ht ℓ) (b ℓ) (x ℓ).1
                  (Finset.mem_Iic.mp (x ℓ).2))) =
          ∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
            jointBeliefWeight m t b x *
              (lam * networkPolicyDriversAtRem m T hT_pos hT rem
                (next (fun ℓ ↦ (x ℓ).1) (fun ℓ ↦ Finset.mem_Iic.mp (x ℓ).2))
                (fun ℓ ↦ bayesUpdate (m ℓ) t (ht ℓ) (b ℓ) (x ℓ).1
                  (Finset.mem_Iic.mp (x ℓ).2))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hlam_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hih := networkPolicyEvalAtRem_eq_sub m T hT_pos hT lam rem
        (next (fun ℓ ↦ (x ℓ).1) (fun ℓ ↦ Finset.mem_Iic.mp (x ℓ).2))
        (fun ℓ ↦ nextBacklog (m ℓ).v (s ℓ) (x ℓ).1 (act ℓ))
        (fun ℓ ↦ bayesUpdate (m ℓ) t (ht ℓ) (b ℓ) (x ℓ).1 (Finset.mem_Iic.mp (x ℓ).2))
      rw [networkPolicyRewardAtRem_def] at hih
      have hr :
          (∑ ℓ : Fin L,
              periodRewardRaw (m ℓ).p ((m ℓ).cₐ + lam) (m ℓ).cₚ (m ℓ).cb (m ℓ).v
                (s ℓ) (act ℓ) (x ℓ).1) =
            (∑ ℓ : Fin L,
              periodRewardRaw (m ℓ).p ((m ℓ).cₐ + 0) (m ℓ).cₚ (m ℓ).cb (m ℓ).v
                (s ℓ) (act ℓ) (x ℓ).1) -
              lam * ∑ ℓ : Fin L, (act ℓ : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        simp only [periodRewardRaw_def]
        ring
      rw [hih, hr]
      ring
    have hconst :
        (∑ x : (∀ ℓ : Fin L, ↥(Finset.Iic (m ℓ).xMax)),
          jointBeliefWeight m t b x * (lam * ∑ ℓ : Fin L, (act ℓ : ℝ))) =
          lam * ∑ ℓ : Fin L, (act ℓ : ℝ) := by
      rw [← Finset.sum_mul, hsum_w, one_mul]
    rw [hexpand, hconst]
    ring

end CausalNetwork

end Papers.arxiv_2607_06816
