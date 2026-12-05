module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Krishnendu Chatterjee, Ehsan
   Goharshady, Mehrdad Karrabi, Alipasha Montaseri, Carlo Pagano, "Strongly Polynomial Time
   Complexity of Policy Iteration for $L_\infty$ Robust MDPs", arXiv:2601.23229,
   https://arxiv.org/abs/2601.23229. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2601_23229.Homotopy
public import Papers.arxiv_2601_23229.MarkovChain
public import Papers.arxiv_2601_23229.RMC

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Markov Decision Processes and Strongly Polynomial Policy Iteration (`RMDP-PI`)

This module formalizes Section 5 (`rmdp.tex`), Algorithm 3 (`algo-PIRMDP.tex`), the RMDP main
theorem in Section 3 (`algorithm.tex`), and Appendices H–L (`appendix.tex`) of `arXiv:2601.23229`.

## Main definitions

* `Papers.arxiv_2601_23229.LInfRMDP`: finite-state $(s, a)$-rectangular $L_\infty$ Robust MDP.
* `Papers.arxiv_2601_23229.AgentPolicy`: positional deterministic agent policy `σ : S → A`.
* `Papers.arxiv_2601_23229.rmdpBellman`: robust Bellman optimality operator
  `(T v)_s = c_s + γ min_{a ∈ A} max_{p ∈ P(s, a)} pᵀ v`.
* `Papers.arxiv_2601_23229.rmdpPISeq` / `rmdpPIVal`: policy and value sequences of `RMDP-PI`.
* `Papers.arxiv_2601_23229.rmdpPotential`: potential function
  `f(s, a) = max_{p ∈ P(s, a)} pᵀ v* - max_{p ∈ P(s, σ*(s))} pᵀ v*` (Definition 2).

## Main results

* `Papers.arxiv_2601_23229.rmdpBellman_contractive` / `rmdpBellman_le_value` /
  `rmdpBellman_existsUnique_fixedPoint` (Lemma 8, `lemma:contractive_value_iteration_rmdp`).
* `Papers.arxiv_2601_23229.rmdpPI_value_antitone` / `rmdpPI_value_exp_conv`
  (Lemma 9, `lemma:consecutive_policy_iteration_bound_rmdp`).
* `Papers.arxiv_2601_23229.rmdp_lowerbound_potential` / `rmdp_upperbound_potential`
  (Lemma 10, `lemma:lowerbound_potential_rmdp`).
* `Papers.arxiv_2601_23229.rmdp_lower_upper_combination` (Lemma 11).
* `Papers.arxiv_2601_23229.rmdp_action_elimination` (Lemma 12).
* `Papers.arxiv_2601_23229.rmdpPI_iterations_bound` / `rmdpPI_iterations_asymp`
  (Theorem 2, `thm:rmdp:iterations`).
* `Papers.arxiv_2601_23229.rmdpPI_strongly_polynomial` (Corollary 2 & Section 3 Theorem).
-/

public section

namespace Papers.arxiv_2601_23229

open scoped BigOperators Matrix

/-- A finite-state $(s, a)$-rectangular $L_\infty$ Robust Markov Decision Process
`R = (S, c, A, Succ, P)` (`prelims.tex`, Assumptions 1 & 2). -/
structure LInfRMDP (S A : Type*) [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] where
  /-- Cost vector `c : S → ℝ`. -/
  cost : S → ℝ
  /-- Active successor set `Succ(s, a)` for each state-action pair. -/
  succ : S → A → Finset S
  /-- Nominal transition probability `P̂_{s,a} ∈ Δ(Succ(s, a))`. -/
  nominal : S → A → S → ℝ
  /-- Uncertainty radius `δ_{s,a} ≥ 0`. -/
  radius : S → A → ℝ
  /-- Nonnegativity of nominal transition probabilities. -/
  nominal_nonneg : ∀ s a t, 0 ≤ nominal s a t
  /-- Nominal transitions sum to `1` for every `(s, a)`. -/
  nominal_sum : ∀ s a, ∑ t : S, nominal s a t = 1
  /-- Nominal transitions are supported on `succ s a`. -/
  nominal_supp : ∀ s a t, t ∉ succ s a → nominal s a t = 0
  /-- Nonnegativity of uncertainty radii. -/
  radius_nonneg : ∀ s a, 0 ≤ radius s a

/-- Positional deterministic agent policy `σ : S → A`. -/
abbrev AgentPolicy (S A : Type*) := S → A

variable {S A : Type*} [Fintype S] [DecidableEq S] [LinearOrder S]
  [Fintype A] [DecidableEq A] [LinearOrder A]

/-- Induced $L_\infty$ RMC `R^σ` obtained by fixing agent policy `σ` (`prelims.tex`). -/
@[expose, simps] def LInfRMDP.induceRMC (R : LInfRMDP S A) (σ : AgentPolicy S A) : LInfRMC S where
  cost := R.cost
  succ s := R.succ s (σ s)
  nominal s := R.nominal s (σ s)
  radius s := R.radius s (σ s)
  nominal_nonneg s := R.nominal_nonneg s (σ s)
  nominal_sum s := R.nominal_sum s (σ s)
  nominal_supp s := R.nominal_supp s (σ s)
  radius_nonneg s := R.radius_nonneg s (σ s)

/-- Worst-case discounted value `v^σ = v*_{R^σ}` of an agent policy `σ`. -/
noncomputable def rmdpPolicyValue (R : LInfRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : AgentPolicy S A) : S → ℝ :=
  rmcOptimalValue (R.induceRMC σ) hγ0 hγ1

/-- Worst-case inner expectation `max_{p ∈ P(s, a)} pᵀ v` computed via `homotopy`. -/
noncomputable def rmdpActionVal (R : LInfRMDP S A) (v : S → ℝ) (s : S) (a : A) : ℝ :=
  homotopy (R.succ s a) (R.nominal s a) (R.radius s a) v ⬝ᵥ v

omit [LinearOrder A] in
/-- `rmdpActionVal` maximizes `p ⬝ᵥ v` over `lInfUncertaintySet (R.succ s a) ...`. -/
theorem rmdpActionVal_ge_of_mem (R : LInfRMDP S A) (v : S → ℝ) (s : S) (a : A)
    {p : S → ℝ} (hp : p ∈ lInfUncertaintySet (R.succ s a) (R.nominal s a) (R.radius s a)) :
    p ⬝ᵥ v ≤ rmdpActionVal R v s a :=
  homotopy_maximizes v (R.radius_nonneg s a) (R.nominal_nonneg s a) (R.nominal_sum s a)
    (R.nominal_supp s a) hp

omit [LinearOrder A] in
/-- `rmdpActionVal` is monotone in `v`. -/
theorem rmdpActionVal_mono (R : LInfRMDP S A) {u v : S → ℝ} (huv : ∀ t, u t ≤ v t)
    (s : S) (a : A) :
    rmdpActionVal R u s a ≤ rmdpActionVal R v s a := by
  have hp := homotopy_mem u (R.radius_nonneg s a) (R.nominal_nonneg s a) (R.nominal_sum s a)
    (R.nominal_supp s a)
  have hdot :
      homotopy (R.succ s a) (R.nominal s a) (R.radius s a) u ⬝ᵥ u ≤
        homotopy (R.succ s a) (R.nominal s a) (R.radius s a) u ⬝ᵥ v := by
    simp only [dotProduct]
    exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (huv t) (hp.1 t)
  exact le_trans hdot (rmdpActionVal_ge_of_mem R v s a hp)

/-- Greedy agent policy improvement with deterministic tie-breaking (Algorithm 3):
selects the least action `a : A` minimizing `rmdpActionVal R v s a`. -/
noncomputable def rmdpImprove [Nonempty A] (R : LInfRMDP S A) (v : S → ℝ) : AgentPolicy S A :=
  fun s ↦
    let minVal := Finset.univ.inf' Finset.univ_nonempty (rmdpActionVal R v s)
    (Finset.univ.filter fun a : A ↦ rmdpActionVal R v s a = minVal).min' (by
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (rmdpActionVal R v s)
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha.symm⟩⟩)

/-- `rmdpImprove` achieves the minimum of `rmdpActionVal` over all actions `a : A`. -/
theorem rmdpActionVal_improve_le [Nonempty A] (R : LInfRMDP S A) (v : S → ℝ) (s : S) (a : A) :
    rmdpActionVal R v s (rmdpImprove R v s) ≤ rmdpActionVal R v s a := by
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun b : A ↦ rmdpActionVal R v s b =
      Finset.univ.inf' Finset.univ_nonempty (rmdpActionVal R v s))
    (by
      obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (rmdpActionVal R v s)
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb.symm⟩⟩)
  have heq : rmdpActionVal R v s (rmdpImprove R v s) =
      Finset.univ.inf' Finset.univ_nonempty (rmdpActionVal R v s) :=
    (Finset.mem_filter.mp hmem).2
  rw [heq]
  exact Finset.inf'_le (rmdpActionVal R v s) (Finset.mem_univ a)

/-- The robust Bellman optimality operator for an $L_\infty$ RMDP (`rmdp.tex:8`):
`(T v)_s = c_s + γ min_{a ∈ A} max_{p ∈ P(s, a)} pᵀ v`. -/
noncomputable def rmdpBellman [Nonempty A] (R : LInfRMDP S A) (γ : ℝ) (v : S → ℝ) : S → ℝ :=
  fun s ↦ R.cost s + γ * rmdpActionVal R v s (rmdpImprove R v s)

/-- `rmdpBellman` equals `c_s + γ * min_a rmdpActionVal R v s a`. -/
theorem rmdpBellman_le_action [Nonempty A] (R : LInfRMDP S A) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (v : S → ℝ) (s : S) (a : A) :
    rmdpBellman R γ v s ≤ R.cost s + γ * rmdpActionVal R v s a := by
  dsimp [rmdpBellman]
  linarith [mul_le_mul_of_nonneg_left (rmdpActionVal_improve_le R v s a) hγ0]

/-- `rmdpBellman` is monotone in `v`. -/
theorem rmdpBellman_mono [Nonempty A] (R : LInfRMDP S A) {γ : ℝ} (hγ0 : 0 ≤ γ)
    {u v : S → ℝ} (huv : ∀ s, u s ≤ v s) (s : S) :
    rmdpBellman R γ u s ≤ rmdpBellman R γ v s := by
  have h1 := rmdpBellman_le_action R hγ0 u s (rmdpImprove R v s)
  have h2 := rmdpActionVal_mono R huv s (rmdpImprove R v s)
  dsimp [rmdpBellman] at h1 ⊢
  linarith [mul_le_mul_of_nonneg_left h2 hγ0]

/-- Lemma 8 (part 1, `lemma:contractive_value_iteration_rmdp`):
`‖T u - T v‖_∞ ≤ γ ‖u - v‖_∞`. -/
theorem rmdpBellman_contractive [Nonempty A] (R : LInfRMDP S A) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (u v : S → ℝ) :
    ‖rmdpBellman R γ u - rmdpBellman R γ v‖ ≤ γ * ‖u - v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hγ0 (norm_nonneg _))]
  intro s
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have hside : ∀ a b : S → ℝ, rmdpBellman R γ a s - rmdpBellman R γ b s ≤ γ * ‖a - b‖ := by
    intro a b
    set aStar := rmdpImprove R b s
    have h1 := rmdpBellman_le_action R hγ0 a s aStar
    have h2 : rmdpBellman R γ b s = R.cost s + γ * rmdpActionVal R b s aStar := rfl
    have hpa := homotopy_mem a (R.radius_nonneg s aStar) (R.nominal_nonneg s aStar)
      (R.nominal_sum s aStar) (R.nominal_supp s aStar)
    have hge := rmdpActionVal_ge_of_mem R b s aStar hpa
    have hdiff : rmdpActionVal R a s aStar - rmdpActionVal R b s aStar ≤
        homotopy (R.succ s aStar) (R.nominal s aStar) (R.radius s aStar) a ⬝ᵥ (a - b) := by
      dsimp [rmdpActionVal] at hge ⊢
      have hdot :
          homotopy (R.succ s aStar) (R.nominal s aStar) (R.radius s aStar) a ⬝ᵥ a -
            homotopy (R.succ s aStar) (R.nominal s aStar) (R.radius s aStar) a ⬝ᵥ b =
          homotopy (R.succ s aStar) (R.nominal s aStar) (R.radius s aStar) a ⬝ᵥ (a - b) := by
        simp [dotProduct, mul_sub, Finset.sum_sub_distrib]
      linarith
    have hdot_le :
        homotopy (R.succ s aStar) (R.nominal s aStar) (R.radius s aStar) a ⬝ᵥ (a - b) ≤
          ‖a - b‖ := by
      calc
        _ ≤ |homotopy (R.succ s aStar) (R.nominal s aStar) (R.radius s aStar) a ⬝ᵥ (a - b)| :=
              le_abs_self _
        _ ≤ ∑ t : S, |homotopy (R.succ s aStar) (R.nominal s aStar) (R.radius s aStar) a t *
              (a - b) t| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ t : S, homotopy (R.succ s aStar) (R.nominal s aStar) (R.radius s aStar) a t *
              |(a - b) t| := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hpa.1 t)]
        _ ≤ ∑ t : S, homotopy (R.succ s aStar) (R.nominal s aStar) (R.radius s aStar) a t *
              ‖a - b‖ :=
              Finset.sum_le_sum fun t _ ↦
                mul_le_mul_of_nonneg_left (norm_le_pi_norm (a - b) t) (hpa.1 t)
        _ = (∑ t : S, homotopy (R.succ s aStar) (R.nominal s aStar) (R.radius s aStar) a t) *
              ‖a - b‖ := (Finset.sum_mul _ _ _).symm
        _ = ‖a - b‖ := by rw [hpa.2.1, one_mul]
    have hstep := mul_le_mul_of_nonneg_left (le_trans hdiff hdot_le) hγ0
    linarith
  constructor
  · have h := hside v u
    rw [norm_sub_rev] at h
    linarith
  · exact hside u v

/-- `rmdpBellman` is a `ContractingWith` map on `(S → ℝ)` in the $\ell_\infty$ norm. -/
theorem contractingWith_rmdpBellman [Nonempty A] (R : LInfRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ContractingWith ⟨γ, hγ0⟩ (rmdpBellman R γ) := by
  refine ⟨by exact_mod_cast hγ1, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact rmdpBellman_contractive R hγ0 u v

/-- Lemma 8 (part 2, `lemma:value_iteration_decreasing_rmdp`): `T v^σ ≼ v^σ`. -/
theorem rmdpBellman_le_value [Nonempty A] (R : LInfRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : AgentPolicy S A) (s : S) :
    rmdpBellman R γ (rmdpPolicyValue R hγ0 hγ1 σ) s ≤ rmdpPolicyValue R hγ0 hγ1 σ s := by
  have hfp := congr_fun (rmcBellman_optimalValue (R.induceRMC σ) hγ0 hγ1) s
  have hle := rmdpBellman_le_action R hγ0 (rmdpPolicyValue R hγ0 hγ1 σ) s (σ s)
  rw [rmcBellman_apply, rmcImprove_toFun] at hfp
  dsimp [rmdpPolicyValue, LInfRMDP.induceRMC, rmdpActionVal] at hfp hle ⊢
  linarith

/-- Lemma 8 (part 3): unique fixed point `v*` of the RMDP Bellman operator. -/
theorem rmdpBellman_existsUnique_fixedPoint [Nonempty A] (R : LInfRMDP S A)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃! vStar : S → ℝ, rmdpBellman R γ vStar = vStar := by
  have hc := contractingWith_rmdpBellman R hγ0 hγ1
  exact ⟨hc.fixedPoint (rmdpBellman R γ), hc.fixedPoint_isFixedPt,
    fun v hv ↦ hc.fixedPoint_unique hv⟩

/-- The unique fixed point `v*` of `rmdpBellman`. -/
noncomputable def rmdpOptimalValue [Nonempty A] (R : LInfRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : S → ℝ :=
  (contractingWith_rmdpBellman R hγ0 hγ1).fixedPoint (rmdpBellman R γ)

/-- Fixed-point equation `T v* = v*`. -/
theorem rmdpBellman_optimalValue [Nonempty A] (R : LInfRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    rmdpBellman R γ (rmdpOptimalValue R hγ0 hγ1) = rmdpOptimalValue R hγ0 hγ1 :=
  (contractingWith_rmdpBellman R hγ0 hγ1).fixedPoint_isFixedPt

/-- Optimal deterministic agent policy `σ* = rmdpImprove R v*`. -/
noncomputable def rmdpOptimalPolicy [Nonempty A] (R : LInfRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : AgentPolicy S A :=
  rmdpImprove R (rmdpOptimalValue R hγ0 hγ1)

/-- The optimal agent policy achieves `v*`. -/
theorem rmdpPolicyValue_optimal [Nonempty A] (R : LInfRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    rmdpPolicyValue R hγ0 hγ1 (rmdpOptimalPolicy R hγ0 hγ1) = rmdpOptimalValue R hγ0 hγ1 := by
  symm
  dsimp [rmdpPolicyValue]
  have hc := contractingWith_rmcBellman (R.induceRMC (rmdpOptimalPolicy R hγ0 hγ1)) hγ0 hγ1
  refine hc.fixedPoint_unique ?_
  ext s
  have hfp := congr_fun (rmdpBellman_optimalValue R hγ0 hγ1) s
  rw [rmcBellman_apply, rmcImprove_toFun]
  simpa [rmdpBellman, rmdpOptimalPolicy, rmdpActionVal, LInfRMDP.induceRMC] using hfp

/-- Every agent policy `σ` satisfies `v* ≼ v^σ`. -/
theorem rmdpOptimalValue_le_policyValue [Nonempty A] (R : LInfRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : AgentPolicy S A) (s : S) :
    rmdpOptimalValue R hγ0 hγ1 s ≤ rmdpPolicyValue R hγ0 hγ1 σ s := by
  -- Use best response ρ* of R.induceRMC σ? Better: `rmdpBellman_le_value` gives
  -- `T^{σ*}`? Wait: `v* = T v* ≤ T^σ v*`! By monotonicity of `T^σ`, `(T^σ)^k v* ≥ v*`,
  -- and `(T^σ)^k v* → v^σ` by Banach contraction!
  set Tσ := rmcBellman (R.induceRMC σ) γ
  set vStar := rmdpOptimalValue R hγ0 hγ1
  have hstep : ∀ u : S → ℝ, (∀ t, vStar t ≤ u t) → ∀ t, vStar t ≤ Tσ u t := by
    intro u hu t
    have hfp := congr_fun (rmdpBellman_optimalValue R hγ0 hγ1) t
    have h1 := rmdpBellman_le_action R hγ0 vStar t (σ t)
    have h2 : Tσ vStar t ≤ Tσ u t := rmcBellman_mono (R.induceRMC σ) hγ0 hu t
    have h3 : R.cost t + γ * rmdpActionVal R vStar t (σ t) = Tσ vStar t := rfl
    linarith
  have hiter : ∀ k : ℕ, ∀ t, vStar t ≤ (Tσ^[k] vStar) t := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [Function.iterate_succ_apply']
      exact hstep _ ih t
  have htend : Filter.Tendsto (fun k ↦ Tσ^[k] vStar) Filter.atTop
      (nhds (rmdpPolicyValue R hγ0 hγ1 σ)) :=
    (contractingWith_rmcBellman (R.induceRMC σ) hγ0 hγ1).tendsto_iterate_fixedPoint vStar
  have htend_s : Filter.Tendsto (fun k ↦ (Tσ^[k] vStar) s) Filter.atTop
      (nhds (rmdpPolicyValue R hγ0 hγ1 σ s)) :=
    (continuous_apply s).continuousAt.tendsto.comp htend
  exact ge_of_tendsto htend_s (Filter.Eventually.of_forall fun k ↦ hiter k s)

/-! ### `RMDP-PI` Sequence (Algorithm 3) and Lemma 9 -/

/-- Sequence of agent policies `σ⁰, σ¹, …` generated by `RMDP-PI` (Algorithm 3). -/
noncomputable def rmdpPISeq [Nonempty A] (R : LInfRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ₀ : AgentPolicy S A) : ℕ → AgentPolicy S A
  | 0 => σ₀
  | t + 1 => rmdpImprove R (rmdpPolicyValue R hγ0 hγ1 (rmdpPISeq R hγ0 hγ1 σ₀ t))

/-- Value vector `v^t = v^{σ^t}` at iteration `t` of `RMDP-PI`. -/
noncomputable def rmdpPIVal [Nonempty A] (R : LInfRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ₀ : AgentPolicy S A) (t : ℕ) : S → ℝ :=
  rmdpPolicyValue R hγ0 hγ1 (rmdpPISeq R hγ0 hγ1 σ₀ t)

/-- Helper: `v^{t+1} ≼ T v^t ≼ v^t` (Lemma 9, part 1 & Appendix I). -/
theorem rmdpPI_value_le_bellman [Nonempty A] (R : LInfRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ₀ : AgentPolicy S A) (t : ℕ) (s : S) :
    rmdpPIVal R hγ0 hγ1 σ₀ (t + 1) s ≤ rmdpBellman R γ (rmdpPIVal R hγ0 hγ1 σ₀ t) s := by
  set vt := rmdpPIVal R hγ0 hγ1 σ₀ t
  set Tnext := rmcBellman (R.induceRMC (rmdpPISeq R hγ0 hγ1 σ₀ (t + 1))) γ
  have hfirst : Tnext vt = rmdpBellman R γ vt := rfl
  have hdec : ∀ u, rmdpBellman R γ vt u ≤ vt u := rmdpBellman_le_value R hγ0 hγ1 _
  have hstep : ∀ w : S → ℝ, (∀ u, w u ≤ vt u) → ∀ u, Tnext w u ≤ rmdpBellman R γ vt u := by
    intro w hw u
    rw [← hfirst]
    exact rmcBellman_mono _ hγ0 hw u
  have hiter : ∀ k : ℕ, 1 ≤ k → ∀ u, (Tnext^[k] vt) u ≤ rmdpBellman R γ vt u := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero =>
      intro u; simp [hfirst]
    | succ m ih =>
      intro u
      rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Function.iterate_succ_apply']
      exact hstep _ (fun w ↦ le_trans (ih (by omega) w) (hdec w)) u
  have htend : Filter.Tendsto (fun k ↦ Tnext^[k] vt) Filter.atTop
      (nhds (rmdpPIVal R hγ0 hγ1 σ₀ (t + 1))) :=
    (contractingWith_rmcBellman _ hγ0 hγ1).tendsto_iterate_fixedPoint vt
  have htend_s : Filter.Tendsto (fun k ↦ (Tnext^[k] vt) s) Filter.atTop
      (nhds (rmdpPIVal R hγ0 hγ1 σ₀ (t + 1) s)) :=
    (continuous_apply s).continuousAt.tendsto.comp htend
  exact le_of_tendsto htend_s (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ hiter k hk s⟩)

/-- Lemma 9 (part 1, `lemma:consecutive_policy_iteration_bound_rmdp`): `v^{t+1} ≼ v^t`. -/
theorem rmdpPI_value_antitone [Nonempty A] (R : LInfRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ₀ : AgentPolicy S A) (t : ℕ) (s : S) :
    rmdpPIVal R hγ0 hγ1 σ₀ (t + 1) s ≤ rmdpPIVal R hγ0 hγ1 σ₀ t s :=
  le_trans (rmdpPI_value_le_bellman R hγ0 hγ1 σ₀ t s) (rmdpBellman_le_value R hγ0 hγ1 _ s)

/-- One-step exponential contraction of `RMDP-PI`. -/
theorem rmdpPI_value_step_contraction [Nonempty A] (R : LInfRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ₀ : AgentPolicy S A) (t : ℕ) :
    ‖rmdpPIVal R hγ0 hγ1 σ₀ (t + 1) - rmdpOptimalValue R hγ0 hγ1‖ ≤
      γ * ‖rmdpPIVal R hγ0 hγ1 σ₀ t - rmdpOptimalValue R hγ0 hγ1‖ := by
  set vStar := rmdpOptimalValue R hγ0 hγ1
  have hle_step :
      ‖rmdpPIVal R hγ0 hγ1 σ₀ (t + 1) - vStar‖ ≤
        ‖rmdpBellman R γ (rmdpPIVal R hγ0 hγ1 σ₀ t) - vStar‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro s
    have h1 : vStar s ≤ rmdpPIVal R hγ0 hγ1 σ₀ (t + 1) s :=
      rmdpOptimalValue_le_policyValue R hγ0 hγ1 _ s
    have h2 : rmdpPIVal R hγ0 hγ1 σ₀ (t + 1) s ≤ rmdpBellman R γ (rmdpPIVal R hγ0 hγ1 σ₀ t) s :=
      rmdpPI_value_le_bellman R hγ0 hγ1 σ₀ t s
    have h3 : |(rmdpPIVal R hγ0 hγ1 σ₀ (t + 1) - vStar) s| ≤
        |(rmdpBellman R γ (rmdpPIVal R hγ0 hγ1 σ₀ t) - vStar) s| := by
      simp only [Pi.sub_apply]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    exact le_trans (by simpa [Real.norm_eq_abs] using h3)
      (norm_le_pi_norm (rmdpBellman R γ (rmdpPIVal R hγ0 hγ1 σ₀ t) - vStar) s)
  calc
    ‖rmdpPIVal R hγ0 hγ1 σ₀ (t + 1) - vStar‖
        ≤ ‖rmdpBellman R γ (rmdpPIVal R hγ0 hγ1 σ₀ t) - vStar‖ := hle_step
    _ = ‖rmdpBellman R γ (rmdpPIVal R hγ0 hγ1 σ₀ t) - rmdpBellman R γ vStar‖ := by
          rw [rmdpBellman_optimalValue R hγ0 hγ1]
    _ ≤ γ * ‖rmdpPIVal R hγ0 hγ1 σ₀ t - vStar‖ := rmdpBellman_contractive R hγ0 _ _

/-- Lemma 9 (part 2, `lemma:consecutive_policy_iteration_bound_rmdp`):
`‖v^t - v*‖_∞ ≤ γ^t ‖v^0 - v*‖_∞`. -/
theorem rmdpPI_value_exp_conv [Nonempty A] (R : LInfRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ₀ : AgentPolicy S A) (t : ℕ) :
    ‖rmdpPIVal R hγ0 hγ1 σ₀ t - rmdpOptimalValue R hγ0 hγ1‖ ≤
      γ ^ t * ‖rmdpPIVal R hγ0 hγ1 σ₀ 0 - rmdpOptimalValue R hγ0 hγ1‖ := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      ‖rmdpPIVal R hγ0 hγ1 σ₀ (t + 1) - rmdpOptimalValue R hγ0 hγ1‖
          ≤ γ * ‖rmdpPIVal R hγ0 hγ1 σ₀ t - rmdpOptimalValue R hγ0 hγ1‖ :=
            rmdpPI_value_step_contraction R hγ0 hγ1 σ₀ t
      _ ≤ γ * (γ ^ t * ‖rmdpPIVal R hγ0 hγ1 σ₀ 0 - rmdpOptimalValue R hγ0 hγ1‖) :=
            mul_le_mul_of_nonneg_left ih hγ0
      _ = γ ^ (t + 1) * ‖rmdpPIVal R hγ0 hγ1 σ₀ 0 - rmdpOptimalValue R hγ0 hγ1‖ := by
            rw [pow_succ']; ring

/-- Shifted exponential convergence for `RMDP-PI`. -/
theorem rmdpPI_value_exp_conv_shift [Nonempty A] (R : LInfRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ₀ : AgentPolicy S A) (t k : ℕ) :
    ‖rmdpPIVal R hγ0 hγ1 σ₀ (t + k) - rmdpOptimalValue R hγ0 hγ1‖ ≤
      γ ^ k * ‖rmdpPIVal R hγ0 hγ1 σ₀ t - rmdpOptimalValue R hγ0 hγ1‖ := by
  have hshift : ∀ j, rmdpPISeq R hγ0 hγ1 σ₀ (t + j) =
      rmdpPISeq R hγ0 hγ1 (rmdpPISeq R hγ0 hγ1 σ₀ t) j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.add_succ]; dsimp [rmdpPISeq]; rw [ih]
  have hval : ∀ j, rmdpPIVal R hγ0 hγ1 σ₀ (t + j) =
      rmdpPIVal R hγ0 hγ1 (rmdpPISeq R hγ0 hγ1 σ₀ t) j := by
    intro j; simp [rmdpPIVal, hshift j]
  rw [hval k, show rmdpPIVal R hγ0 hγ1 σ₀ t =
    rmdpPIVal R hγ0 hγ1 (rmdpPISeq R hγ0 hγ1 σ₀ t) 0 from by simp [rmdpPIVal, rmdpPISeq]]
  exact rmdpPI_value_exp_conv R hγ0 hγ1 (rmdpPISeq R hγ0 hγ1 σ₀ t) k

/-! ### RMDP Potential Function (Definition 2), Lemmas 10–12, Theorem 2 & Corollary 2 -/

/-- Definition 2 (`def:potential_function_rmdp`, `rmdp.tex:35-40`):
`f(s, a) = max_{p ∈ P(s, a)} pᵀ v* - max_{p ∈ P(s, σ*(s))} pᵀ v*`. -/
noncomputable def rmdpPotential [Nonempty A] (R : LInfRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) (a : A) : ℝ :=
  rmdpActionVal R (rmdpOptimalValue R hγ0 hγ1) s a -
    rmdpActionVal R (rmdpOptimalValue R hγ0 hγ1) s (rmdpOptimalPolicy R hγ0 hγ1 s)

/-- Nonnegativity of `rmdpPotential`. -/
theorem rmdpPotential_nonneg [Nonempty A] (R : LInfRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) (a : A) :
    0 ≤ rmdpPotential R hγ0 hγ1 s a :=
  sub_nonneg.mpr (rmdpActionVal_improve_le R (rmdpOptimalValue R hγ0 hγ1) s a)

/-- Lemma 10 (part 1, `lemma:lowerbound_potential_rmdp`):
if `σ s = a`, then `v^σ_s - v*_s ≥ γ f(s, a)`. -/
theorem rmdp_lowerbound_potential [Nonempty A] (R : LInfRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : AgentPolicy S A) {s : S} {a : A} (hsa : σ s = a) :
    γ * rmdpPotential R hγ0 hγ1 s a ≤
      rmdpPolicyValue R hγ0 hγ1 σ s - rmdpOptimalValue R hγ0 hγ1 s := by
  have h1 := congr_fun (rmcBellman_optimalValue (R.induceRMC σ) hγ0 hγ1) s
  have h2 := congr_fun (rmdpBellman_optimalValue R hγ0 hγ1) s
  have hmono :
      rmdpActionVal R (rmdpOptimalValue R hγ0 hγ1) s a ≤
        rmdpActionVal R (rmdpPolicyValue R hγ0 hγ1 σ) s a :=
    rmdpActionVal_mono R (rmdpOptimalValue_le_policyValue R hγ0 hγ1 σ) s a
  rw [rmcBellman_apply, rmcImprove_toFun] at h1
  dsimp [rmdpPolicyValue, rmdpBellman, rmdpOptimalPolicy,
    rmdpActionVal, LInfRMDP.induceRMC] at h1 h2 hmono ⊢
  rw [hsa] at h1
  dsimp [rmdpPotential, rmdpActionVal, rmdpOptimalPolicy]
  linarith [mul_le_mul_of_nonneg_left hmono hγ0]

/-- Lemma 10 (part 2, `lemma:upperbound_potential_rmdp`):
if `sHat` maximizes `f(s, σ s)`, then `‖v^σ - v*‖_∞ ≤ (γ / (1 - γ)) * f(sHat, σ sHat)`. -/
theorem rmdp_upperbound_potential [Nonempty A] (R : LInfRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : AgentPolicy S A) {sHat : S}
    (hmax : ∀ s, rmdpPotential R hγ0 hγ1 s (σ s) ≤ rmdpPotential R hγ0 hγ1 sHat (σ sHat)) :
    ‖rmdpPolicyValue R hγ0 hγ1 σ - rmdpOptimalValue R hγ0 hγ1‖ ≤
      (γ / (1 - γ)) * rmdpPotential R hγ0 hγ1 sHat (σ sHat) := by
  set ρ := rmcOptimalPolicy (R.induceRMC σ) hγ0 hγ1
  set ρStar := rmcOptimalPolicy (R.induceRMC (rmdpOptimalPolicy R hγ0 hγ1)) hγ0 hγ1
  set vσ := rmdpPolicyValue R hγ0 hγ1 σ
  set vStar := rmdpOptimalValue R hγ0 hγ1
  have hvσ_eq : vσ = mcValue ρ.toMatrix R.cost γ :=
    (mcValue_rmcOptimalPolicy (R.induceRMC σ) hγ0 hγ1).symm
  have hvStar_eq : vStar = mcValue ρStar.toMatrix R.cost γ := by
    have h1 := mcValue_rmcOptimalPolicy (R.induceRMC (rmdpOptimalPolicy R hγ0 hγ1)) hγ0 hγ1
    have h2 := rmdpPolicyValue_optimal R hγ0 hγ1
    dsimp [rmdpPolicyValue] at h2
    exact (h1.trans h2).symm
  have hres : vσ - vStar =
    (1 - γ • ρ.toMatrix)⁻¹ *ᵥ (γ • ((ρ.toMatrix - ρStar.toMatrix) *ᵥ vStar)) := by
    have h := mcValue_sub_mcValue ρStar.toMatrix_mem_rowStochastic ρ.toMatrix_mem_rowStochastic
      R.cost hγ0 hγ1
    have hneg : vσ - vStar = -(vStar - vσ) := by abel
    rw [hneg, hvStar_eq, hvσ_eq, h, ← Matrix.mulVec_neg, ← smul_neg, ← Matrix.neg_mulVec, neg_sub]
  -- Entrywise upper bound on w = γ • ((ρ - ρ*) *ᵥ vStar) by γ * f(sHat, σ sHat)
  have hw_le : ∀ s, (γ • ((ρ.toMatrix - ρStar.toMatrix) *ᵥ vStar)) s ≤
      γ * rmdpPotential R hγ0 hγ1 sHat (σ sHat) := by
    intro s
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec, Pi.sub_apply]
    rw [EnvPolicy.toMatrix_mulVec, EnvPolicy.toMatrix_mulVec]
    have hρ_le : ρ.toFun s ⬝ᵥ vStar ≤ rmdpActionVal R vStar s (σ s) :=
      rmdpActionVal_ge_of_mem R vStar s (σ s) (ρ.mem s)
    have hρStar_eq : ρStar.toFun s ⬝ᵥ vStar =
        rmdpActionVal R vStar s (rmdpOptimalPolicy R hγ0 hγ1 s) := by
      have hopt : rmcOptimalValue (R.induceRMC (rmdpOptimalPolicy R hγ0 hγ1)) hγ0 hγ1 = vStar :=
        rmdpPolicyValue_optimal R hγ0 hγ1
      dsimp [ρStar]
      rw [rmcOptimalPolicy_toFun, rmcImprove_toFun, hopt]
      rfl
    have hdiff : ρ.toFun s ⬝ᵥ vStar - ρStar.toFun s ⬝ᵥ vStar ≤ rmdpPotential R hγ0 hγ1 s (σ s) := by
      dsimp [rmdpPotential]; linarith
    exact mul_le_mul_of_nonneg_left (le_trans hdiff (hmax s)) hγ0
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (div_nonneg hγ0 (le_of_lt h1γ))
    (rmdpPotential_nonneg R hγ0 hγ1 sHat (σ sHat)))]
  intro s
  have hnn : 0 ≤ (vσ - vStar) s := sub_nonneg.mpr (rmdpOptimalValue_le_policyValue R hγ0 hγ1 σ s)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, hres]
  have hle := inv_one_sub_smul_mulVec_le_of_le ρ.toMatrix_mem_rowStochastic hγ0 hγ1 hw_le s
  have heq : (1 - γ)⁻¹ * (γ * rmdpPotential R hγ0 hγ1 sHat (σ sHat)) =
      (γ / (1 - γ)) * rmdpPotential R hγ0 hγ1 sHat (σ sHat) := by ring
  linarith

/-- Lemma 11 (`lemma:lower_upper_combination_rmdp`):
if `sHat` maximizes `f(s, σ s)` and `σ' sHat = σ sHat`, then
`‖v^{σ'} - v*‖_∞ ≥ (1 - γ) ‖v^σ - v*‖_∞`. -/
theorem rmdp_lower_upper_combination [Nonempty A] (R : LInfRMDP S A) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ σ' : AgentPolicy S A) {sHat : S}
    (_hval : ∀ s, rmdpPolicyValue R hγ0 hγ1 σ' s ≤ rmdpPolicyValue R hγ0 hγ1 σ s)
    (hmax : ∀ s, rmdpPotential R hγ0 hγ1 s (σ s) ≤ rmdpPotential R hγ0 hγ1 sHat (σ sHat))
    (hact : σ' sHat = σ sHat) :
    (1 - γ) * ‖rmdpPolicyValue R hγ0 hγ1 σ - rmdpOptimalValue R hγ0 hγ1‖ ≤
      ‖rmdpPolicyValue R hγ0 hγ1 σ' - rmdpOptimalValue R hγ0 hγ1‖ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hup := rmdp_upperbound_potential R hγ0 hγ1 σ hmax
  have hlow := rmdp_lowerbound_potential R hγ0 hγ1 σ' hact
  have hnorm_s :
      rmdpPolicyValue R hγ0 hγ1 σ' sHat - rmdpOptimalValue R hγ0 hγ1 sHat ≤
        ‖rmdpPolicyValue R hγ0 hγ1 σ' - rmdpOptimalValue R hγ0 hγ1‖ := by
    calc
      rmdpPolicyValue R hγ0 hγ1 σ' sHat - rmdpOptimalValue R hγ0 hγ1 sHat
          ≤ |rmdpPolicyValue R hγ0 hγ1 σ' sHat - rmdpOptimalValue R hγ0 hγ1 sHat| := le_abs_self _
      _ ≤ ‖rmdpPolicyValue R hγ0 hγ1 σ' - rmdpOptimalValue R hγ0 hγ1‖ := by
            simpa only [Real.norm_eq_abs, Pi.sub_apply] using
              norm_le_pi_norm (rmdpPolicyValue R hγ0 hγ1 σ' - rmdpOptimalValue R hγ0 hγ1) sHat
  have hmul := mul_le_mul_of_nonneg_left hup (le_of_lt h1γ)
  rw [show (1 - γ) * ((γ / (1 - γ)) * rmdpPotential R hγ0 hγ1 sHat (σ sHat)) =
      γ * rmdpPotential R hγ0 hγ1 sHat (σ sHat) from by field_simp [ne_of_gt h1γ]] at hmul
  linarith

/-- Step threshold $L := \log_\gamma(1 - \gamma)$ (`rmdp.tex:90`). -/
noncomputable def rmdpStepThreshold (γ : ℝ) : ℝ :=
  Real.log (1 - γ) / Real.log γ

/-- Positivity of `rmdpStepThreshold γ` for `0 < γ < 1`. -/
theorem rmdpStepThreshold_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < rmdpStepThreshold γ :=
  div_pos_of_neg_of_neg (Real.log_neg (by linarith) (by linarith)) (Real.log_neg hγ0 hγ1)

/-- Lemma 12 (`lemma:action_elimination`): if `σ^l` is not yet optimal and `sHat` maximizes
`f(s, σ^l s)`, then for all `k > l + log_γ(1 - γ)`, `σ^k sHat ≠ σ^l sHat`. -/
theorem rmdp_action_elimination [Nonempty A] (R : LInfRMDP S A) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (σ₀ : AgentPolicy S A) (l k : ℕ)
    (hsub : rmdpPIVal R (le_of_lt hγ0) hγ1 σ₀ l ≠ rmdpOptimalValue R (le_of_lt hγ0) hγ1)
    {sHat : S}
    (hmax : ∀ s, rmdpPotential R (le_of_lt hγ0) hγ1 s (rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ l s) ≤
      rmdpPotential R (le_of_lt hγ0) hγ1 sHat (rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ l sHat))
    (hk : (l : ℝ) + rmdpStepThreshold γ < (k : ℝ)) :
    rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ k sHat ≠ rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ l sHat := by
  intro heq
  have hL_pos := rmdpStepThreshold_pos hγ0 hγ1
  have hlk : l ≤ k := by
    have : (l : ℝ) < (k : ℝ) := by linarith
    exact le_of_lt (Nat.cast_lt.mp this)
  have hanti : ∀ s, rmdpPIVal R (le_of_lt hγ0) hγ1 σ₀ k s ≤
      rmdpPIVal R (le_of_lt hγ0) hγ1 σ₀ l s := by
    have hrec : ∀ d s, rmdpPIVal R (le_of_lt hγ0) hγ1 σ₀ (l + d) s ≤
        rmdpPIVal R (le_of_lt hγ0) hγ1 σ₀ l s := by
      intro d
      induction d with
      | zero => intro s; simp
      | succ d ih =>
        intro s
        exact le_trans (rmdpPI_value_antitone R (le_of_lt hγ0) hγ1 σ₀ (l + d) s) (ih s)
    intro s
    have := hrec (k - l) s
    rwa [Nat.add_sub_of_le hlk] at this
  have hcomb := rmdp_lower_upper_combination R (le_of_lt hγ0) hγ1
    (rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ l) (rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ k)
    hanti hmax heq
  have hexp := rmdpPI_value_exp_conv_shift R (le_of_lt hγ0) hγ1 σ₀ l (k - l)
  rw [Nat.add_sub_of_le hlk] at hexp
  have hnorm_pos : 0 < ‖rmdpPIVal R (le_of_lt hγ0) hγ1 σ₀ l -
      rmdpOptimalValue R (le_of_lt hγ0) hγ1‖ := by
    rw [norm_pos_iff]
    exact sub_ne_zero.mpr hsub
  have hpow : 1 - γ ≤ γ ^ (k - l) := le_of_mul_le_mul_right (le_trans hcomb hexp) hnorm_pos
  have hlogγ : Real.log γ < 0 := Real.log_neg hγ0 hγ1
  have hlog_le : Real.log (1 - γ) ≤ ((k - l : ℕ) : ℝ) * Real.log γ := by
    have := Real.log_le_log (by linarith) hpow
    rwa [Real.log_pow] at this
  have hle_L : ((k - l : ℕ) : ℝ) ≤ rmdpStepThreshold γ := by
    dsimp [rmdpStepThreshold]
    rw [le_div_iff_of_neg hlogγ]
    exact hlog_le
  rw [Nat.cast_sub hlk] at hle_L
  linarith

/-- Theorem 2 (`thm:rmdp:iterations`, explicit bound):
`RMDP-PI` reaches an optimal policy and terminates (`σ^{T+1} = σ^T`, `v^T = v*`) within
`T ≤ n * m * (⌊log_γ(1 - γ)⌋₊ + 1) + 1` iterations, where `n = |S|` and `m = |A|`. -/
theorem rmdpPI_iterations_bound [Nonempty S] [Nonempty A] (R : LInfRMDP S A) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (σ₀ : AgentPolicy S A) :
    let n := Fintype.card S
    let m := Fintype.card A
    let L := rmdpStepThreshold γ
    ∃ T : ℕ,
      T ≤ n * m * (⌊L⌋₊ + 1) + 1 ∧
      rmdpPIVal R (le_of_lt hγ0) hγ1 σ₀ T = rmdpOptimalValue R (le_of_lt hγ0) hγ1 ∧
      rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ (T + 1) = rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ T := by
  classical
  intro n m L
  set vStar := rmdpOptimalValue R (le_of_lt hγ0) hγ1
  set Nmax : ℕ := n * m * (⌊L⌋₊ + 1)
  have hopt_exists : ∃ t ≤ Nmax, rmdpPIVal R (le_of_lt hγ0) hγ1 σ₀ t = vStar := by
    by_contra hnone
    push Not at hnone
    -- For each t ∈ Icc 0 Nmax (size Nmax + 1), pick maximizing state s_t and action a_t = σ^t s_t
    have hmax_ex : ∀ t : ℕ, ∃ sHat : S,
        ∀ s, rmdpPotential R (le_of_lt hγ0) hγ1 s (rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ t s) ≤
          rmdpPotential R (le_of_lt hγ0) hγ1 sHat (rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ t sHat) := by
      intro t
      obtain ⟨sHat, _, hsHat⟩ := Finset.exists_max_image (Finset.univ : Finset S)
        (fun s ↦ rmdpPotential R (le_of_lt hγ0) hγ1 s (rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ t s))
        Finset.univ_nonempty
      exact ⟨sHat, fun s ↦ hsHat s (Finset.mem_univ s)⟩
    choose sHat hsHat_max using hmax_ex
    let I : Finset ℕ := Finset.Icc 0 Nmax
    let Φ : ℕ → S × A := fun t ↦ (sHat t, rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ t (sHat t))
    have hfiber : ∀ p : S × A, (I.filter fun t ↦ Φ t = p).card ≤ ⌊L⌋₊ + 1 := by
      intro p
      by_cases hne : (I.filter fun t ↦ Φ t = p).Nonempty
      · let t₀ := (I.filter fun t ↦ Φ t = p).min' hne
        have ht₀_mem := Finset.min'_mem _ hne
        have ht₀_N : t₀ ≤ Nmax := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht₀_mem).1).2
        have hΦ₀ : Φ t₀ = p := (Finset.mem_filter.mp ht₀_mem).2
        have hsub_Icc : (I.filter fun t ↦ Φ t = p) ⊆ Finset.Icc t₀ (t₀ + ⌊L⌋₊) := by
          intro t ht
          have ht_ge : t₀ ≤ t := Finset.min'_le _ t ht
          have hΦt : Φ t = Φ t₀ := ((Finset.mem_filter.mp ht).2).trans hΦ₀.symm
          have hs_eq : sHat t = sHat t₀ := congr_arg Prod.fst hΦt
          have ha_eq : rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ t (sHat t₀) =
              rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ t₀ (sHat t₀) := by
            have := congr_arg Prod.snd hΦt
            dsimp only [Φ] at this
            rwa [hs_eq] at this
          have hnot_gt : ¬((t₀ : ℝ) + L < (t : ℝ)) := by
            intro hgt
            exact rmdp_action_elimination R hγ0 hγ1 σ₀ t₀ t (hnone t₀ ht₀_N)
              (hsHat_max t₀) hgt ha_eq
          have hle_real : (t : ℝ) ≤ (t₀ : ℝ) + L := not_lt.mp hnot_gt
          have hdiff : ((t - t₀ : ℕ) : ℝ) ≤ L := by rw [Nat.cast_sub ht_ge]; linarith
          exact Finset.mem_Icc.mpr ⟨ht_ge, by have := Nat.le_floor hdiff; omega⟩
        calc
          (I.filter fun t ↦ Φ t = p).card ≤ (Finset.Icc t₀ (t₀ + ⌊L⌋₊)).card :=
            Finset.card_le_card hsub_Icc
          _ = ⌊L⌋₊ + 1 := by rw [Nat.card_Icc]; omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    have hI_le : I.card ≤ n * m * (⌊L⌋₊ + 1) := by
      calc
        I.card = ∑ p : S × A, (I.filter fun t ↦ Φ t = p).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext t
            simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
            exact ⟨fun ht ↦ ⟨Φ t, ht, rfl⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
          · intro p₁ _ p₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_filter]
            intro t _ h1 h2; exact hne (h1.symm.trans h2)
        _ ≤ ∑ _p : S × A, (⌊L⌋₊ + 1) := Finset.sum_le_sum fun p _ ↦ hfiber p
        _ = n * m * (⌊L⌋₊ + 1) := by simp [Finset.sum_const, n, m]
    have hI_card : I.card = Nmax + 1 := by simp [I, Nat.card_Icc]
    omega
  obtain ⟨t, ht_le, ht_opt⟩ := hopt_exists
  have hstep1 : rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ (t + 1) =
      rmdpOptimalPolicy R (le_of_lt hγ0) hγ1 := by
    simp only [rmdpPISeq, rmdpOptimalPolicy]
    exact congr_arg (rmdpImprove R) ht_opt
  have hval1 : rmdpPIVal R (le_of_lt hγ0) hγ1 σ₀ (t + 1) = vStar := by
    dsimp [rmdpPIVal]; rw [hstep1]; exact rmdpPolicyValue_optimal R (le_of_lt hγ0) hγ1
  have hstep2 : rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ (t + 2) =
      rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ (t + 1) := by
    rw [hstep1]
    simp only [rmdpPISeq, rmdpOptimalPolicy]
    exact congr_arg (rmdpImprove R) hval1
  exact ⟨t + 1, by omega, hval1, hstep2⟩

/-- Asymptotic form of Theorem 2 (`thm:rmdp:iterations`, `rmdp.tex:96-98`):
for fixed `γ ∈ (0, 1)`, `RMDP-PI` terminates in `O(n * m * log(1 - γ) / log γ)` iterations. -/
theorem rmdpPI_iterations_asymp {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n m : ℕ) [NeZero m], 1 ≤ n →
      ∀ (R : LInfRMDP (Fin n) (Fin m)) (σ₀ : AgentPolicy (Fin n) (Fin m)),
        ∃ T : ℕ,
          (T : ℝ) ≤ K * (n : ℝ) * (m : ℝ) * (Real.log (1 - γ) / Real.log γ) ∧
          rmdpPIVal R (le_of_lt hγ0) hγ1 σ₀ T = rmdpOptimalValue R (le_of_lt hγ0) hγ1 ∧
          rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ (T + 1) = rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ T := by
  have hL_pos := rmdpStepThreshold_pos hγ0 hγ1
  let L : ℝ := rmdpStepThreshold γ
  let K : ℝ := 2 / L + 1
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun n m _ hn R σ₀ ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨T, hT_le, hT_val, hT_stop⟩ := rmdpPI_iterations_bound R hγ0 hγ1 σ₀
  refine ⟨T, ?_, hT_val, hT_stop⟩
  simp only [Fintype.card_fin] at hT_le
  have hT_cast : (T : ℝ) ≤ (n : ℝ) * (m : ℝ) * ((⌊L⌋₊ : ℝ) + 1) + 1 := by
    have := (Nat.cast_le (α := ℝ)).mpr hT_le
    push_cast at this; exact this
  have hfl : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le (le_of_lt hL_pos)
  have hnm_ge : (1 : ℝ) ≤ (n : ℝ) * (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hKL : K * L = 2 + L := by
    dsimp [K]; rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hL_pos), one_mul]
  calc
    (T : ℝ) ≤ (n : ℝ) * (m : ℝ) * (L + 1) + 1 := by nlinarith
    _ ≤ (n : ℝ) * (m : ℝ) * (L + 1) + (n : ℝ) * (m : ℝ) := by linarith
    _ = (n : ℝ) * (m : ℝ) * (2 + L) := by ring
    _ = K * (n : ℝ) * (m : ℝ) * L := by rw [← hKL]; ring

/-- Total arithmetic operation count of one iteration of `RMDP-PI` (Algorithm 3):
calling `RMC-PI` on the induced `n`-state RMC plus `n * m` calls to `homotopy` and `n * m`
comparisons for greedy agent improvement. -/
def rmdpPIIterOpCount (rmcTotalOps : ℕ) (n m : ℕ) : ℕ :=
  rmcTotalOps + n * m * (homotopyOpCount n + 1)

/-- Corollary 2 & Section 3 Main Theorem (`rmdp.tex:102-104`, `algorithm.tex:53-56`):
for any fixed discount factor `γ ∈ (0, 1)`, `RMDP-PI` is strongly polynomial — the total number
of arithmetic operations across all outer `RMDP-PI` and inner `RMC-PI` iterations (from any
initial environment policy `ρ₀` per inner call) is bounded by a polynomial in `(n, m)` independent
of the costs, nominal probabilities, and uncertainty radii. -/
theorem rmdpPI_strongly_polynomial {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ (C : ℝ) (d₁ d₂ : ℕ), 0 < C ∧ ∀ (n m : ℕ) [NeZero m], 2 ≤ n →
      ∀ (R : LInfRMDP (Fin n) (Fin m)) (σ₀ : AgentPolicy (Fin n) (Fin m)),
        ∃ T : ℕ,
          (∀ t ≤ T, ∀ ρ₀ : EnvPolicy (R.induceRMC (rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ t)),
            ∃ T_in : ℕ,
              (((T_in + 1) * rmcPIIterOpCount n : ℕ) : ℝ) ≤ C * (n : ℝ) ^ d₁ ∧
              rmcPIVal (R.induceRMC (rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ t)) γ ρ₀ T_in =
                rmdpPIVal R (le_of_lt hγ0) hγ1 σ₀ t) ∧
          (((T + 1) * (n * m * (homotopyOpCount n + 1)) : ℕ) : ℝ) ≤
            C * (n : ℝ) ^ d₁ * (m : ℝ) ^ d₂ ∧
          (T : ℝ) ≤ C * (n : ℝ) * (m : ℝ) ∧
          rmdpPIVal R (le_of_lt hγ0) hγ1 σ₀ T = rmdpOptimalValue R (le_of_lt hγ0) hγ1 ∧
          rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ (T + 1) = rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ T := by
  obtain ⟨C_rmc, d_rmc, hC_rmc, hrmc⟩ := rmcPI_strongly_polynomial hγ0 hγ1
  obtain ⟨K_rmdp, hK_rmdp, hrmdp⟩ := rmdpPI_iterations_asymp hγ0 hγ1
  have hL_pos := rmdpStepThreshold_pos hγ0 hγ1
  let L : ℝ := rmdpStepThreshold γ
  let C : ℝ := max C_rmc (20 * (K_rmdp * L + 1))
  have hC_pos : 0 < C := lt_of_lt_of_le hC_rmc (le_max_left _ _)
  refine ⟨C, max d_rmc 4, 2, hC_pos, fun n m _ hn R σ₀ ↦ ?_⟩
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨T, hT_le, hT_val, hT_stop⟩ := hrmdp n m (by omega) R σ₀
  refine ⟨T, ?_, ?_, ?_, hT_val, hT_stop⟩
  · intro t _ ρ₀
    obtain ⟨T_in, hTin_le, hTin_val, _⟩ := hrmc n hn
      (R.induceRMC (rmdpPISeq R (le_of_lt hγ0) hγ1 σ₀ t)) ρ₀
    refine ⟨T_in, ?_, hTin_val⟩
    have hpow : (n : ℝ) ^ d_rmc ≤ (n : ℝ) ^ (max d_rmc 4) :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (le_max_left _ _)
    calc
      (((T_in + 1) * rmcPIIterOpCount n : ℕ) : ℝ) ≤ C_rmc * (n : ℝ) ^ d_rmc := hTin_le
      _ ≤ C * (n : ℝ) ^ (max d_rmc 4) :=
            mul_le_mul (le_max_left _ _) hpow (by positivity) (le_of_lt hC_pos)
  · have hT1 : ((T + 1 : ℕ) : ℝ) ≤ (K_rmdp * L + 1) * (n : ℝ) * (m : ℝ) := by
      push_cast
      have hnm : (1 : ℝ) ≤ (n : ℝ) * (m : ℝ) := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have h2 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      have : (T : ℝ) ≤ (K_rmdp * L) * (n : ℝ) * (m : ℝ) := by
        change (T : ℝ) ≤ K_rmdp * (n : ℝ) * (m : ℝ) * L at hT_le; linarith
      nlinarith
    have hhom : ((n * m * (homotopyOpCount n + 1) : ℕ) : ℝ) ≤ 20 * (n : ℝ) ^ 3 * (m : ℝ) := by
      have h1 : homotopyOpCount n + 1 ≤ 9 * n ^ 2 := homotopyOpCount_add_one_le (by omega)
      have hnat : n * m * (homotopyOpCount n + 1) ≤ 20 * n ^ 3 * m := by
        calc
          n * m * (homotopyOpCount n + 1) ≤ n * m * (9 * n ^ 2) := Nat.mul_le_mul_left (n * m) h1
          _ ≤ n * m * (20 * n ^ 2) := Nat.mul_le_mul_left (n * m) (by nlinarith)
          _ = 20 * n ^ 3 * m := by ring
      exact_mod_cast hnat
    have hpow4 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ (max d_rmc 4) :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) (le_max_right _ _)
    have hC2 : 20 * (K_rmdp * L + 1) ≤ C := le_max_right _ _
    push_cast
    calc
      ((T : ℝ) + 1) * ((n : ℝ) * (m : ℝ) * ((homotopyOpCount n : ℝ) + 1))
          ≤ ((K_rmdp * L + 1) * (n : ℝ) * (m : ℝ)) * (20 * (n : ℝ) ^ 3 * (m : ℝ)) := by
            have hT1' : (T : ℝ) + 1 ≤ (K_rmdp * L + 1) * (n : ℝ) * (m : ℝ) := by
              simpa using hT1
            have hhom' : (n : ℝ) * (m : ℝ) * ((homotopyOpCount n : ℝ) + 1) ≤
                20 * (n : ℝ) ^ 3 * (m : ℝ) := by simpa [mul_assoc] using hhom
            exact mul_le_mul hT1' hhom' (by positivity) (by positivity)
      _ = 20 * (K_rmdp * L + 1) * (n : ℝ) ^ 4 * (m : ℝ) ^ 2 := by ring
      _ ≤ C * (n : ℝ) ^ (max d_rmc 4) * (m : ℝ) ^ 2 := by
            have h1 : 20 * (K_rmdp * L + 1) * (n : ℝ) ^ 4 ≤ C * (n : ℝ) ^ (max d_rmc 4) :=
              mul_le_mul hC2 hpow4 (by positivity) (le_of_lt hC_pos)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · have hC_ge : K_rmdp * L ≤ C := by
      have : K_rmdp * L ≤ 20 * (K_rmdp * L + 1) := by nlinarith
      exact le_trans this (le_max_right _ _)
    calc
      (T : ℝ) ≤ K_rmdp * (n : ℝ) * (m : ℝ) * L := hT_le
      _ = (K_rmdp * L) * (n : ℝ) * (m : ℝ) := by ring
      _ ≤ C * (n : ℝ) * (m : ℝ) := by
            have : 0 ≤ (n : ℝ) * (m : ℝ) := by positivity
            nlinarith

/-- Concrete non-degenerate 2-state, 2-action $L_\infty$ RMDP for joint non-vacuity. -/
noncomputable def exampleRMDP : LInfRMDP (Fin 2) (Fin 2) where
  cost := ![1, 5]
  succ _ _ := Finset.univ
  nominal s a :=
    match s, a with
    | 0, 0 => ![3 / 4, 1 / 4]
    | 0, 1 => ![1 / 4, 3 / 4]
    | 1, 0 => ![1 / 2, 1 / 2]
    | 1, 1 => ![0, 1]
  radius _ _ := 1 / 8
  nominal_nonneg s a t := by fin_cases s <;> fin_cases a <;> fin_cases t <;> norm_num
  nominal_sum s a := by fin_cases s <;> fin_cases a <;> norm_num [Fin.sum_univ_two]
  nominal_supp _ _ _ h := (h (Finset.mem_univ _)).elim
  radius_nonneg _ _ := by norm_num

/-- Joint non-vacuity witness for `RMDP-PI` on `exampleRMDP` (2 states, 2 actions, `γ = 1/2`). -/
theorem rmdpPI_nonvacuity_witness :
    ∃ (R : LInfRMDP (Fin 2) (Fin 2)) (σ₀ : AgentPolicy (Fin 2) (Fin 2)) (T : ℕ),
      rmdpPIVal R (γ := 1 / 2) (by norm_num) (by norm_num) σ₀ T =
        rmdpOptimalValue R (γ := 1 / 2) (by norm_num) (by norm_num) ∧
      rmdpPISeq R (γ := 1 / 2) (by norm_num) (by norm_num) σ₀ (T + 1) =
        rmdpPISeq R (γ := 1 / 2) (by norm_num) (by norm_num) σ₀ T := by
  obtain ⟨T, _, hval, hstop⟩ := rmdpPI_iterations_bound exampleRMDP (γ := 1 / 2)
    (by norm_num) (by norm_num) (fun _ ↦ 1)
  exact ⟨exampleRMDP, fun _ ↦ 1, T, hval, hstop⟩

end Papers.arxiv_2601_23229
