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
public import PaperLib.NumberTheory.DiophantineApproximation.DyadicCombinations
public import Papers.arxiv_2601_23229.Homotopy
public import Papers.arxiv_2601_23229.MarkovChain

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Markov Chains and Strongly Polynomial Policy Iteration (`RMC-PI`)

This module formalizes Section 4 (`rmc.tex`), Algorithm 1 (`algo-PIRMC.tex`), the RMC
main theorem in Section 3 (`algorithm.tex`), and Appendices B–G (`appendix.tex`) of
`arXiv:2601.23229`.

## Main definitions

* `Papers.arxiv_2601_23229.rmcBellman`: the robust Bellman operator $\mathcal{T}$ for an
  $L_\infty$ RMC.
* `Papers.arxiv_2601_23229.rmcOptimalValue` / `rmcOptimalPolicy`: unique fixed point
  $\boldsymbol{v}^*$ and homotopic optimal environment policy $\rho^*$.
* `Papers.arxiv_2601_23229.rmcPISeq` / `rmcPIVal`: policy and value sequences of `RMC-PI`
  (Algorithm 1).
* `Papers.arxiv_2601_23229.rmcPotentialRaw` / `rmcPotential`: literal Definition 1
  potential $f_\rho(s, s', s'')$ and its feasible-transfer (nonnegative-slack) version.
* `Papers.arxiv_2601_23229.rmcStepThreshold`: $L = \log_\gamma((1 - \gamma) / (2 n^2))$.

## Main results

* `Papers.arxiv_2601_23229.rmcBellman_contractive` / `rmcBellman_ge_value` /
  `rmcBellman_existsUnique_fixedPoint` (Lemma 1, `lemma:contractive_value_iteration`).
* `Papers.arxiv_2601_23229.rmcPI_value_mono` / `rmcPI_value_exp_conv`
  (Lemma 2, `lemma:consecutive_policy_iteration_bound`).
* `Papers.arxiv_2601_23229.rmc_lowerbound_potential_raw_counterexample` /
  `rmc_lower_upper_combination_raw_counterexample`: compiling counterexamples on a 3-state
  $L_\infty$ RMC demonstrating why the feasible-transfer condition $\min(\dots) \ge 0$ is
  required in Lemma 3 and Lemma 5.
* `Papers.arxiv_2601_23229.rmc_lowerbound_potential` (Lemma 3, repaired),
  `rmc_upperbound_potential` (Lemma 4), `rmc_lower_upper_combination` (Lemma 5).
* `Papers.arxiv_2601_23229.rmc_subaction_not_repeat` (Lemma 6).
* `Papers.arxiv_2601_23229.rmcPI_iterations_bound` (Theorem 1, `thm:rmc:iterations`).
* `Papers.arxiv_2601_23229.rmcPI_strongly_polynomial` (Corollary 1 & Section 3 Theorem).
-/

public section

namespace Papers.arxiv_2601_23229

open scoped BigOperators Matrix
open PaperLib.NumberTheory.DiophantineApproximation

variable {S : Type*} [Fintype S] [DecidableEq S] [LinearOrder S]

/-- Policy improvement step of `RMC-PI` (Algorithm 1): computes the homotopic greedy policy
maximizing `p ⬝ᵥ v` at every state `s`. -/
@[expose] noncomputable def rmcImprove (M : LInfRMC S) (v : S → ℝ) : EnvPolicy M where
  toFun s := homotopy (M.succ s) (M.nominal s) (M.radius s) v
  mem s := homotopy_mem v (M.radius_nonneg s) (M.nominal_nonneg s) (M.nominal_sum s)
    (M.nominal_supp s)

/-- Row evaluation of `rmcImprove`. -/
theorem rmcImprove_toFun (M : LInfRMC S) (v : S → ℝ) (s : S) :
    (rmcImprove M v).toFun s = homotopy (M.succ s) (M.nominal s) (M.radius s) v := rfl

/-- The robust Bellman operator `(T v)_s = c_s + γ * max_{p ∈ P(s)} pᵀ v`
(Equation (3), `rmc.tex`). -/
@[expose] noncomputable def rmcBellman (M : LInfRMC S) (γ : ℝ) (v : S → ℝ) : S → ℝ :=
  fun s ↦ M.cost s + γ * ((rmcImprove M v).toFun s ⬝ᵥ v)

/-- Pointwise evaluation of `rmcBellman`. -/
theorem rmcBellman_apply (M : LInfRMC S) (γ : ℝ) (v : S → ℝ) (s : S) :
    rmcBellman M γ v s = M.cost s + γ * ((rmcImprove M v).toFun s ⬝ᵥ v) := rfl

/-- `rmcBellman` attains the maximum over `lInfUncertaintySet` at every state. -/
theorem rmcBellman_ge_of_mem (M : LInfRMC S) {γ : ℝ} (hγ0 : 0 ≤ γ) (v : S → ℝ) (s : S)
    {p : S → ℝ} (hp : p ∈ lInfUncertaintySet (M.succ s) (M.nominal s) (M.radius s)) :
    M.cost s + γ * (p ⬝ᵥ v) ≤ rmcBellman M γ v s := by
  dsimp [rmcBellman, rmcImprove]
  have hmax := homotopy_maximizes v (M.radius_nonneg s) (M.nominal_nonneg s) (M.nominal_sum s)
    (M.nominal_supp s) hp
  linarith [mul_le_mul_of_nonneg_left hmax hγ0]

/-- `rmcBellman` is monotone in `v` for `γ ≥ 0`. -/
theorem rmcBellman_mono (M : LInfRMC S) {γ : ℝ} (hγ0 : 0 ≤ γ) {u v : S → ℝ}
    (huv : ∀ s, u s ≤ v s) (s : S) :
    rmcBellman M γ u s ≤ rmcBellman M γ v s := by
  have hp := (rmcImprove M u).mem s
  have hdot : (rmcImprove M u).toFun s ⬝ᵥ u ≤ (rmcImprove M u).toFun s ⬝ᵥ v := by
    simp only [dotProduct]
    exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (huv t) (hp.1 t)
  calc
    rmcBellman M γ u s = M.cost s + γ * ((rmcImprove M u).toFun s ⬝ᵥ u) := rfl
    _ ≤ M.cost s + γ * ((rmcImprove M u).toFun s ⬝ᵥ v) := by
          linarith [mul_le_mul_of_nonneg_left hdot hγ0]
    _ ≤ rmcBellman M γ v s := rmcBellman_ge_of_mem M hγ0 v s hp

/-- Lemma 1 (part 1, `lemma:contractive_value_iteration`): `‖T u - T v‖_∞ ≤ γ ‖u - v‖_∞`. -/
theorem rmcBellman_contractive (M : LInfRMC S) {γ : ℝ} (hγ0 : 0 ≤ γ) (u v : S → ℝ) :
    ‖rmcBellman M γ u - rmcBellman M γ v‖ ≤ γ * ‖u - v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hγ0 (norm_nonneg _))]
  intro s
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  have hside : ∀ a b : S → ℝ, rmcBellman M γ a s - rmcBellman M γ b s ≤ γ * ‖a - b‖ := by
    intro a b
    have hpa := (rmcImprove M a).mem s
    have hge := rmcBellman_ge_of_mem M hγ0 b s hpa
    have hdiff : rmcBellman M γ a s - rmcBellman M γ b s ≤
        γ * ((rmcImprove M a).toFun s ⬝ᵥ (a - b)) := by
      dsimp [rmcBellman] at hge ⊢
      have hdot : (rmcImprove M a).toFun s ⬝ᵥ a - (rmcImprove M a).toFun s ⬝ᵥ b =
          (rmcImprove M a).toFun s ⬝ᵥ (a - b) := by
        simp [dotProduct, mul_sub, Finset.sum_sub_distrib]
      rw [← hdot]; linarith
    have hdot_le : (rmcImprove M a).toFun s ⬝ᵥ (a - b) ≤ ‖a - b‖ := by
      calc
        (rmcImprove M a).toFun s ⬝ᵥ (a - b)
            ≤ |(rmcImprove M a).toFun s ⬝ᵥ (a - b)| := le_abs_self _
        _ ≤ ∑ t : S, |(rmcImprove M a).toFun s t * (a - b) t| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ t : S, (rmcImprove M a).toFun s t * |(a - b) t| := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hpa.1 t)]
        _ ≤ ∑ t : S, (rmcImprove M a).toFun s t * ‖a - b‖ :=
              Finset.sum_le_sum fun t _ ↦
                mul_le_mul_of_nonneg_left (norm_le_pi_norm (a - b) t) (hpa.1 t)
        _ = (∑ t : S, (rmcImprove M a).toFun s t) * ‖a - b‖ := (Finset.sum_mul _ _ _).symm
        _ = ‖a - b‖ := by rw [hpa.2.1, one_mul]
    exact le_trans hdiff (mul_le_mul_of_nonneg_left hdot_le hγ0)
  constructor
  · have h := hside v u
    rw [norm_sub_rev] at h
    linarith
  · exact hside u v

/-- `rmcBellman` is a `ContractingWith` map on `(S → ℝ)` in the $\ell_\infty$ norm. -/
theorem contractingWith_rmcBellman (M : LInfRMC S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ContractingWith ⟨γ, hγ0⟩ (rmcBellman M γ) := by
  refine ⟨by exact_mod_cast hγ1, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact rmcBellman_contractive M hγ0 u v

/-- Lemma 1 (part 2, `lemma:value_iteration_increasing`): `T v^ρ ≽ v^ρ` for every policy `ρ`. -/
theorem rmcBellman_ge_value (M : LInfRMC S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : EnvPolicy M) (s : S) :
    mcValue ρ.toMatrix M.cost γ s ≤ rmcBellman M γ (mcValue ρ.toMatrix M.cost γ) s := by
  have hval := congr_fun (mcValue_eq_mcBellman ρ.toMatrix_mem_rowStochastic M.cost hγ0 hγ1) s
  change mcValue ρ.toMatrix M.cost γ s =
      M.cost s + γ * (ρ.toFun s ⬝ᵥ mcValue ρ.toMatrix M.cost γ) at hval
  rw [hval]
  exact rmcBellman_ge_of_mem M hγ0 _ s (ρ.mem s)

/-- Lemma 1 (part 3, `corollary:unique_optimal`): unique fixed point `v*` of `T`. -/
theorem rmcBellman_existsUnique_fixedPoint (M : LInfRMC S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃! vStar : S → ℝ, rmcBellman M γ vStar = vStar := by
  have hc := contractingWith_rmcBellman M hγ0 hγ1
  refine ⟨hc.fixedPoint (rmcBellman M γ), hc.fixedPoint_isFixedPt, fun v hv ↦ ?_⟩
  exact hc.fixedPoint_unique hv

/-- The unique fixed point `v*` of the RMC Bellman operator. -/
@[expose] noncomputable def rmcOptimalValue (M : LInfRMC S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : S → ℝ :=
  (contractingWith_rmcBellman M hγ0 hγ1).fixedPoint (rmcBellman M γ)

/-- Fixed-point equation `T v* = v*`. -/
theorem rmcBellman_optimalValue (M : LInfRMC S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    rmcBellman M γ (rmcOptimalValue M hγ0 hγ1) = rmcOptimalValue M hγ0 hγ1 :=
  (contractingWith_rmcBellman M hγ0 hγ1).fixedPoint_isFixedPt

/-- Optimal homotopic environment policy `ρ* = rmcImprove M v*`. -/
@[expose] noncomputable def rmcOptimalPolicy (M : LInfRMC S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : EnvPolicy M :=
  rmcImprove M (rmcOptimalValue M hγ0 hγ1)

/-- Row evaluation of `rmcOptimalPolicy`. -/
theorem rmcOptimalPolicy_toFun (M : LInfRMC S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) :
    (rmcOptimalPolicy M hγ0 hγ1).toFun s =
      (rmcImprove M (rmcOptimalValue M hγ0 hγ1)).toFun s := rfl

/-- The optimal homotopic policy achieves `v*`. -/
theorem mcValue_rmcOptimalPolicy (M : LInfRMC S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    mcValue (rmcOptimalPolicy M hγ0 hγ1).toMatrix M.cost γ = rmcOptimalValue M hγ0 hγ1 := by
  symm
  refine eq_mcValue_of_eq_mcBellman (rmcOptimalPolicy M hγ0 hγ1).toMatrix_mem_rowStochastic
    M.cost hγ0 hγ1 ?_
  ext s
  have hfp := congr_fun (rmcBellman_optimalValue M hγ0 hγ1) s
  rw [mcBellman_apply, EnvPolicy.toMatrix_mulVec]
  dsimp [rmcBellman, rmcOptimalPolicy] at hfp
  exact hfp.symm

/-- Every environment policy has value at most `v*`. -/
theorem mcValue_le_rmcOptimalValue (M : LInfRMC S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ρ : EnvPolicy M) (s : S) :
    mcValue ρ.toMatrix M.cost γ s ≤ rmcOptimalValue M hγ0 hγ1 s := by
  refine mcValue_le_of_mcBellman_le ρ.toMatrix_mem_rowStochastic M.cost hγ0 hγ1 (fun t ↦ ?_) s
  have hfp := congr_fun (rmcBellman_optimalValue M hγ0 hγ1) t
  have hge := rmcBellman_ge_of_mem M hγ0 (rmcOptimalValue M hγ0 hγ1) t (ρ.mem t)
  rw [mcBellman_apply, EnvPolicy.toMatrix_mulVec]
  exact le_trans hge (le_of_eq hfp)

/-! ### `RMC-PI` Sequence (Algorithm 1) and Lemma 2 -/

/-- Sequence of environment policies `ρ⁰, ρ¹, …` generated by `RMC-PI` (Algorithm 1). -/
@[expose] noncomputable def rmcPISeq (M : LInfRMC S) (γ : ℝ) (ρ₀ : EnvPolicy M) : ℕ → EnvPolicy M
  | 0 => ρ₀
  | t + 1 => rmcImprove M (mcValue (rmcPISeq M γ ρ₀ t).toMatrix M.cost γ)

/-- Initial policy of `rmcPISeq`. -/
theorem rmcPISeq_zero (M : LInfRMC S) (γ : ℝ) (ρ₀ : EnvPolicy M) :
    rmcPISeq M γ ρ₀ 0 = ρ₀ := rfl

/-- Value vector `v^t = v^{ρ^t}` at iteration `t` of `RMC-PI`. -/
@[expose] noncomputable def rmcPIVal (M : LInfRMC S) (γ : ℝ) (ρ₀ : EnvPolicy M) (t : ℕ) : S → ℝ :=
  mcValue (rmcPISeq M γ ρ₀ t).toMatrix M.cost γ

/-- Unfolding characterization of `rmcPIVal`. -/
theorem rmcPIVal_eq (M : LInfRMC S) (γ : ℝ) (ρ₀ : EnvPolicy M) (t : ℕ) :
    rmcPIVal M γ ρ₀ t = mcValue (rmcPISeq M γ ρ₀ t).toMatrix M.cost γ := rfl

/-- Helper: `v^{t+1} ≽ v^t` (Lemma 2, part 1, `lemma:consecutive_policy_iteration_bound`). -/
theorem rmcPI_value_mono (M : LInfRMC S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ₀ : EnvPolicy M) (t : ℕ) (s : S) :
    rmcPIVal M γ ρ₀ t s ≤ rmcPIVal M γ ρ₀ (t + 1) s := by
  dsimp [rmcPIVal]
  refine le_mcValue_of_le_mcBellman (rmcPISeq M γ ρ₀ (t + 1)).toMatrix_mem_rowStochastic
    M.cost hγ0 hγ1 (fun u ↦ ?_) s
  have hge := rmcBellman_ge_value M hγ0 hγ1 (rmcPISeq M γ ρ₀ t) u
  rw [mcBellman_apply, EnvPolicy.toMatrix_mulVec]
  dsimp [rmcBellman, rmcPISeq] at hge ⊢
  exact hge

/-- Helper: `v^{t+1} ≽ T v^t` (Appendix C, `appendix.tex`). -/
theorem rmcPI_value_ge_bellman (M : LInfRMC S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ₀ : EnvPolicy M) (t : ℕ) (s : S) :
    rmcBellman M γ (rmcPIVal M γ ρ₀ t) s ≤ rmcPIVal M γ ρ₀ (t + 1) s := by
  have h1 := congr_fun
    (mcValue_eq_mcBellman (rmcPISeq M γ ρ₀ (t + 1)).toMatrix_mem_rowStochastic M.cost hγ0 hγ1) s
  change rmcPIVal M γ ρ₀ (t + 1) s =
      M.cost s + γ * ((rmcImprove M (rmcPIVal M γ ρ₀ t)).toFun s ⬝ᵥ rmcPIVal M γ ρ₀ (t + 1)) at h1
  have hmono : ∀ u, rmcPIVal M γ ρ₀ t u ≤ rmcPIVal M γ ρ₀ (t + 1) u :=
    rmcPI_value_mono M hγ0 hγ1 ρ₀ t
  have hdot :
      (rmcImprove M (rmcPIVal M γ ρ₀ t)).toFun s ⬝ᵥ rmcPIVal M γ ρ₀ t ≤
        (rmcImprove M (rmcPIVal M γ ρ₀ t)).toFun s ⬝ᵥ rmcPIVal M γ ρ₀ (t + 1) := by
    simp only [dotProduct]
    exact Finset.sum_le_sum fun u _ ↦
      mul_le_mul_of_nonneg_left (hmono u) (((rmcImprove M _).mem s).1 u)
  change M.cost s + γ * ((rmcImprove M (rmcPIVal M γ ρ₀ t)).toFun s ⬝ᵥ rmcPIVal M γ ρ₀ t) ≤
    rmcPIVal M γ ρ₀ (t + 1) s
  linarith [mul_le_mul_of_nonneg_left hdot hγ0]

/-- One-step exponential contraction of `RMC-PI`:
`‖v^{t+1} - v*‖_∞ ≤ γ ‖v^t - v*‖_∞`. -/
theorem rmcPI_value_step_contraction (M : LInfRMC S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ρ₀ : EnvPolicy M) (t : ℕ) :
    ‖rmcPIVal M γ ρ₀ (t + 1) - rmcOptimalValue M hγ0 hγ1‖ ≤
      γ * ‖rmcPIVal M γ ρ₀ t - rmcOptimalValue M hγ0 hγ1‖ := by
  set vStar := rmcOptimalValue M hγ0 hγ1
  have hle_step :
      ‖rmcPIVal M γ ρ₀ (t + 1) - vStar‖ ≤ ‖rmcBellman M γ (rmcPIVal M γ ρ₀ t) - vStar‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro s
    have h1 : rmcPIVal M γ ρ₀ (t + 1) s ≤ vStar s :=
      mcValue_le_rmcOptimalValue M hγ0 hγ1 (rmcPISeq M γ ρ₀ (t + 1)) s
    have h2 : rmcBellman M γ (rmcPIVal M γ ρ₀ t) s ≤ rmcPIVal M γ ρ₀ (t + 1) s :=
      rmcPI_value_ge_bellman M hγ0 hγ1 ρ₀ t s
    have h3 : |(rmcPIVal M γ ρ₀ (t + 1) - vStar) s| ≤
        |(rmcBellman M γ (rmcPIVal M γ ρ₀ t) - vStar) s| := by
      simp only [Pi.sub_apply]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    exact le_trans (by simpa [Real.norm_eq_abs] using h3)
      (norm_le_pi_norm (rmcBellman M γ (rmcPIVal M γ ρ₀ t) - vStar) s)
  calc
    ‖rmcPIVal M γ ρ₀ (t + 1) - vStar‖
        ≤ ‖rmcBellman M γ (rmcPIVal M γ ρ₀ t) - vStar‖ := hle_step
    _ = ‖rmcBellman M γ (rmcPIVal M γ ρ₀ t) - rmcBellman M γ vStar‖ := by
          rw [rmcBellman_optimalValue M hγ0 hγ1]
    _ ≤ γ * ‖rmcPIVal M γ ρ₀ t - vStar‖ := rmcBellman_contractive M hγ0 _ _

/-- Lemma 2 (part 2, `lemma:policy_iteration_exponential_upperbound`):
`‖v^t - v*‖_∞ ≤ γ^t ‖v^0 - v*‖_∞`. -/
theorem rmcPI_value_exp_conv (M : LInfRMC S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ρ₀ : EnvPolicy M) (t : ℕ) :
    ‖rmcPIVal M γ ρ₀ t - rmcOptimalValue M hγ0 hγ1‖ ≤
      γ ^ t * ‖rmcPIVal M γ ρ₀ 0 - rmcOptimalValue M hγ0 hγ1‖ := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      ‖rmcPIVal M γ ρ₀ (t + 1) - rmcOptimalValue M hγ0 hγ1‖
          ≤ γ * ‖rmcPIVal M γ ρ₀ t - rmcOptimalValue M hγ0 hγ1‖ :=
            rmcPI_value_step_contraction M hγ0 hγ1 ρ₀ t
      _ ≤ γ * (γ ^ t * ‖rmcPIVal M γ ρ₀ 0 - rmcOptimalValue M hγ0 hγ1‖) :=
            mul_le_mul_of_nonneg_left ih hγ0
      _ = γ ^ (t + 1) * ‖rmcPIVal M γ ρ₀ 0 - rmcOptimalValue M hγ0 hγ1‖ := by
            rw [pow_succ']; ring

/-- Shifted exponential convergence: `‖v^{t + k} - v*‖_∞ ≤ γ^k ‖v^t - v*‖_∞`. -/
theorem rmcPI_value_exp_conv_shift (M : LInfRMC S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ρ₀ : EnvPolicy M) (t k : ℕ) :
    ‖rmcPIVal M γ ρ₀ (t + k) - rmcOptimalValue M hγ0 hγ1‖ ≤
      γ ^ k * ‖rmcPIVal M γ ρ₀ t - rmcOptimalValue M hγ0 hγ1‖ := by
  have hshift : ∀ j, rmcPISeq M γ ρ₀ (t + j) = rmcPISeq M γ (rmcPISeq M γ ρ₀ t) j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.add_succ]
      dsimp [rmcPISeq]
      rw [ih]
  have hval : ∀ j, rmcPIVal M γ ρ₀ (t + j) = rmcPIVal M γ (rmcPISeq M γ ρ₀ t) j := by
    intro j; simp [rmcPIVal, hshift j]
  rw [hval k, show rmcPIVal M γ ρ₀ t = rmcPIVal M γ (rmcPISeq M γ ρ₀ t) 0 from by
    simp [rmcPIVal, rmcPISeq]]
  exact rmcPI_value_exp_conv M hγ0 hγ1 (rmcPISeq M γ ρ₀ t) k

/-! ### Potential Function (Definition 1), Counterexamples & Sharp Repairs -/

/-- Literal Definition 1 (`def:potential_function`, `rmc.tex`):
`f_ρ(s, s', s'') = min(P*_{s,s'} - P^ρ_{s,s'}, P^ρ_{s,s''} - P*_{s,s''}) (v*_{s'} - v*_{s''})`. -/
@[expose] noncomputable def rmcPotentialRaw (M : LInfRMC S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ρ : EnvPolicy M) (s s' s'' : S) : ℝ :=
  let Pstar := (rmcOptimalPolicy M hγ0 hγ1).toFun
  let vStar := rmcOptimalValue M hγ0 hγ1
  min (Pstar s s' - ρ.toFun s s') (ρ.toFun s s'' - Pstar s s'') * (vStar s' - vStar s'')

/-- Explicit formula for `rmcPotentialRaw`. -/
theorem rmcPotentialRaw_apply (M : LInfRMC S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ρ : EnvPolicy M) (s s' s'' : S) :
    rmcPotentialRaw M hγ0 hγ1 ρ s s' s'' =
      min ((rmcOptimalPolicy M hγ0 hγ1).toFun s s' - ρ.toFun s s')
        (ρ.toFun s s'' - (rmcOptimalPolicy M hγ0 hγ1).toFun s s'') *
      (rmcOptimalValue M hγ0 hγ1 s' - rmcOptimalValue M hγ0 hγ1 s'') := rfl

/-- Feasible mass-transfer potential function: clips the transfer mass to be nonnegative,
corresponding to feasible donors (`P^ρ_{s,s''} ≥ P*_{s,s''}`) and receivers
(`P*_{s,s'} ≥ P^ρ_{s,s'}`). -/
noncomputable def rmcPotential (M : LInfRMC S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ρ : EnvPolicy M) (s s' s'' : S) : ℝ :=
  let Pstar := (rmcOptimalPolicy M hγ0 hγ1).toFun
  let vStar := rmcOptimalValue M hγ0 hγ1
  max (min (Pstar s s' - ρ.toFun s s') (ρ.toFun s s'' - Pstar s s'')) 0 * (vStar s' - vStar s'')

/-- Lemma 3 (repaired, `lemma:lowerbound_potential`): for every policy `ρ` and all states
`s, s', s''`, `v*_s - v^ρ_s ≥ γ * rmcPotential M hγ0 hγ1 ρ s s' s''`. -/
theorem rmc_lowerbound_potential (M : LInfRMC S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ρ : EnvPolicy M) (s s' s'' : S) :
    γ * rmcPotential M hγ0 hγ1 ρ s s' s'' ≤
      rmcOptimalValue M hγ0 hγ1 s - mcValue ρ.toMatrix M.cost γ s := by
  set Pstar := (rmcOptimalPolicy M hγ0 hγ1).toFun
  set vStar := rmcOptimalValue M hγ0 hγ1
  set vρ := mcValue ρ.toMatrix M.cost γ
  set ε := max (min (Pstar s s' - ρ.toFun s s') (ρ.toFun s s'' - Pstar s s'')) 0
  have hε0 : 0 ≤ ε := le_max_right _ _
  -- Step 1: v*_s - v^ρ_s ≥ γ (P*_s - P^ρ_s) v*
  have hstep1 : γ * ((Pstar s - ρ.toFun s) ⬝ᵥ vStar) ≤ vStar s - vρ s := by
    have hopt := congr_fun (mcValue_eq_mcBellman
      (rmcOptimalPolicy M hγ0 hγ1).toMatrix_mem_rowStochastic M.cost hγ0 hγ1) s
    rw [mcValue_rmcOptimalPolicy] at hopt
    have hpol := congr_fun (mcValue_eq_mcBellman ρ.toMatrix_mem_rowStochastic M.cost hγ0 hγ1) s
    change vStar s = M.cost s + γ * (Pstar s ⬝ᵥ vStar) at hopt
    change vρ s = M.cost s + γ * (ρ.toFun s ⬝ᵥ vρ) at hpol
    have hmono : ρ.toFun s ⬝ᵥ vρ ≤ ρ.toFun s ⬝ᵥ vStar := by
      simp only [dotProduct]
      exact Finset.sum_le_sum fun t _ ↦
        mul_le_mul_of_nonneg_left (mcValue_le_rmcOptimalValue M hγ0 hγ1 ρ t) ((ρ.mem s).1 t)
    have hdot_sub : (Pstar s - ρ.toFun s) ⬝ᵥ vStar = Pstar s ⬝ᵥ vStar - ρ.toFun s ⬝ᵥ vStar := by
      simp [dotProduct, sub_mul, Finset.sum_sub_distrib]
    rw [hdot_sub]
    linarith [mul_le_mul_of_nonneg_left hmono hγ0]
  -- Step 2: perturb P^ρ_s by +ε on s' and -ε on s'' (feasible since 0 ≤ ε ≤ min(...))
  by_cases hε_pos : ε = 0
  · have hzero : rmcPotential M hγ0 hγ1 ρ s s' s'' = 0 := by
      change ε * (vStar s' - vStar s'') = 0; rw [hε_pos, zero_mul]
    rw [hzero, mul_zero]
    exact sub_nonneg.mpr (mcValue_le_rmcOptimalValue M hγ0 hγ1 ρ s)
  · have hε_eq : ε = min (Pstar s s' - ρ.toFun s s') (ρ.toFun s s'' - Pstar s s'') := by
      dsimp [ε]
      rcases max_cases (min (Pstar s s' - ρ.toFun s s') (ρ.toFun s s'' - Pstar s s'')) (0 : ℝ) with
        ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact (hε_pos h).elim
    have hε1 : ε ≤ Pstar s s' - ρ.toFun s s' := hε_eq ▸ min_le_left _ _
    have hε2 : ε ≤ ρ.toFun s s'' - Pstar s s'' := hε_eq ▸ min_le_right _ _
    let q : S → ℝ := fun t ↦ ρ.toFun s t + (if t = s' then ε else 0) - (if t = s'' then ε else 0)
    have hq_mem : q ∈ lInfUncertaintySet (M.succ s) (M.nominal s) (M.radius s) :=
      mass_transfer_mem_lInfUncertaintySet (ρ.mem s)
        ((rmcOptimalPolicy M hγ0 hγ1).mem s) hε0 hε1 hε2
    have hmax := homotopy_maximizes vStar (M.radius_nonneg s) (M.nominal_nonneg s)
      (M.nominal_sum s) (M.nominal_supp s) hq_mem
    have hPstar_eq : Pstar s = homotopy (M.succ s) (M.nominal s) (M.radius s) vStar := rfl
    rw [← hPstar_eq] at hmax
    have hq_dot : q ⬝ᵥ vStar - ρ.toFun s ⬝ᵥ vStar = ε * (vStar s' - vStar s'') := by
      simp only [q, dotProduct, add_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hstep2 : ε * (vStar s' - vStar s'') ≤ (Pstar s - ρ.toFun s) ⬝ᵥ vStar := by
      have hdot_sub : (Pstar s - ρ.toFun s) ⬝ᵥ vStar = Pstar s ⬝ᵥ vStar - ρ.toFun s ⬝ᵥ vStar := by
        simp [dotProduct, sub_mul, Finset.sum_sub_distrib]
      linarith
    have hpot_eq : rmcPotential M hγ0 hγ1 ρ s s' s'' = ε * (vStar s' - vStar s'') := rfl
    rw [hpot_eq]
    exact le_trans (mul_le_mul_of_nonneg_left hstep2 hγ0) hstep1

/-- Lemma 3 (sharp feasible-triple form on literal `rmcPotentialRaw`):
if `P*_{s,s'} ≥ P^ρ_{s,s'}` and `P^ρ_{s,s''} ≥ P*_{s,s''}`, then
`v*_s - v^ρ_s ≥ γ * rmcPotentialRaw M hγ0 hγ1 ρ s s' s''`. -/
theorem rmc_lowerbound_potential_raw_of_feasible (M : LInfRMC S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ρ : EnvPolicy M) {s s' s'' : S}
    (h1 : ρ.toFun s s' ≤ (rmcOptimalPolicy M hγ0 hγ1).toFun s s')
    (h2 : (rmcOptimalPolicy M hγ0 hγ1).toFun s s'' ≤ ρ.toFun s s'') :
    γ * rmcPotentialRaw M hγ0 hγ1 ρ s s' s'' ≤
      rmcOptimalValue M hγ0 hγ1 s - mcValue ρ.toMatrix M.cost γ s := by
  have heq : rmcPotentialRaw M hγ0 hγ1 ρ s s' s'' = rmcPotential M hγ0 hγ1 ρ s s' s'' := by
    dsimp [rmcPotentialRaw, rmcPotential]
    rw [max_eq_left (le_min (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))]
  rw [heq]
  exact rmc_lowerbound_potential M hγ0 hγ1 ρ s s' s''

/-- Lemma 4 (`lemma:upperbound_potential`): if `(s, s', s'')` maximizes `rmcPotential M hγ0 hγ1 ρ`,
then `‖v* - v^ρ‖_∞ ≤ (n² γ / (1 - γ)) * rmcPotential M hγ0 hγ1 ρ s s' s''`. -/
theorem rmc_upperbound_potential (M : LInfRMC S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ρ : EnvPolicy M) {s s' s'' : S}
    (hmax : ∀ a b c : S, rmcPotential M hγ0 hγ1 ρ a b c ≤ rmcPotential M hγ0 hγ1 ρ s s' s'') :
    ‖rmcOptimalValue M hγ0 hγ1 - mcValue ρ.toMatrix M.cost γ‖ ≤
      ((Fintype.card S : ℝ) ^ 2 * γ / (1 - γ)) * rmcPotential M hγ0 hγ1 ρ s s' s'' := by
  set Pstar := (rmcOptimalPolicy M hγ0 hγ1).toMatrix
  set vStar := rmcOptimalValue M hγ0 hγ1
  set vρ := mcValue ρ.toMatrix M.cost γ
  have hres : vStar - vρ = (1 - γ • ρ.toMatrix)⁻¹ *ᵥ (γ • ((Pstar - ρ.toMatrix) *ᵥ vStar)) := by
    dsimp [vStar, vρ, Pstar]
    rw [← mcValue_rmcOptimalPolicy M hγ0 hγ1]
    exact mcValue_sub_mcValue (rmcOptimalPolicy M hγ0 hγ1).toMatrix_mem_rowStochastic
      ρ.toMatrix_mem_rowStochastic M.cost hγ0 hγ1
  have hnorm1 : ‖vStar - vρ‖ ≤ (1 - γ)⁻¹ * (γ * ‖(Pstar - ρ.toMatrix) *ᵥ vStar‖) := by
    rw [hres]
    calc
      ‖(1 - γ • ρ.toMatrix)⁻¹ *ᵥ (γ • ((Pstar - ρ.toMatrix) *ᵥ vStar))‖
          ≤ (1 - γ)⁻¹ * ‖γ • ((Pstar - ρ.toMatrix) *ᵥ vStar)‖ :=
            norm_inv_one_sub_smul_mulVec_le ρ.toMatrix_mem_rowStochastic hγ0 hγ1 _
      _ = (1 - γ)⁻¹ * (γ * ‖(Pstar - ρ.toMatrix) *ᵥ vStar‖) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ0]
  -- Bound ‖(P* - P^ρ) v*‖_∞ ≤ n² * rmcPotential M hγ0 hγ1 ρ s s' s'' via closed-form product flow
  have hpot_nonneg : 0 ≤ rmcPotential M hγ0 hγ1 ρ s s' s'' := by
    have h0 := hmax s s s
    dsimp [rmcPotential] at h0 ⊢
    simpa using h0
  have hnorm2 : ‖(Pstar - ρ.toMatrix) *ᵥ vStar‖ ≤
      (Fintype.card S : ℝ) ^ 2 * rmcPotential M hγ0 hγ1 ρ s s' s'' := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (sq_nonneg _) hpot_nonneg)]
    intro i
    -- Note ((P* - P^ρ) *ᵥ v*) i ≥ 0 by optimality of P*
    have hrow_nn : 0 ≤ ((Pstar - ρ.toMatrix) *ᵥ vStar) i := by
      have hge : ρ.toFun i ⬝ᵥ vStar ≤ (rmcOptimalPolicy M hγ0 hγ1).toFun i ⬝ᵥ vStar :=
        homotopy_maximizes vStar (M.radius_nonneg i) (M.nominal_nonneg i)
          (M.nominal_sum i) (M.nominal_supp i) (ρ.mem i)
      rw [Matrix.sub_mulVec, Pi.sub_apply]
      change 0 ≤ (rmcOptimalPolicy M hγ0 hγ1).toFun i ⬝ᵥ vStar - ρ.toFun i ⬝ᵥ vStar
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hrow_nn]
    let d : S → ℝ := fun j ↦ (rmcOptimalPolicy M hγ0 hγ1).toFun i j - ρ.toFun i j
    have hd_sum : ∑ j : S, d j = 0 := by
      simp only [d, Finset.sum_sub_distrib, ((rmcOptimalPolicy M hγ0 hγ1).mem i).2.1,
        (ρ.mem i).2.1, sub_self]
    let A : Finset S := Finset.univ.filter fun j ↦ 0 < d j
    let B : Finset S := Finset.univ.filter fun k ↦ d k < 0
    let tot : ℝ := ∑ j ∈ A, d j
    have htot_eq : tot = ∑ k ∈ B, (-d k) := by
      have hsplit : ∑ j : S, d j = (∑ j ∈ A, d j) + (∑ k ∈ B, d k) := by
        have hpart : ∀ j : S, j ∉ A → j ∉ B → d j = 0 := by
          intro j hjA hjB
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjA hjB
          linarith
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_filter]
          intro j _ h1 h2; linarith
        rw [← Finset.sum_union hdisj]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        rw [Finset.mem_union, not_or] at hj
        exact hpart j hj.1 hj.2
      rw [Finset.sum_neg_distrib]
      dsimp [tot]; linarith
    by_cases htot0 : tot = 0
    · have hd0 : ∀ j : S, d j = 0 := by
        intro j
        by_cases hj : 0 < d j
        · exfalso
          have hle := Finset.single_le_sum (fun u hu ↦ le_of_lt (Finset.mem_filter.mp hu).2)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
          linarith
        · by_cases hj' : d j < 0
          · exfalso
            have hle := Finset.single_le_sum
              (fun u hu ↦ neg_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hu).2))
              (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj'⟩)
            linarith
          · linarith
      have hval0 : ((Pstar - ρ.toMatrix) *ᵥ vStar) i = 0 := by
        rw [Matrix.sub_mulVec, Pi.sub_apply, EnvPolicy.toMatrix_mulVec, EnvPolicy.toMatrix_mulVec]
        simp only [dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [show (rmcOptimalPolicy M hγ0 hγ1).toFun i j - ρ.toFun i j = d j from rfl,
            hd0 j, zero_mul]
      rw [hval0]; positivity
    · have htot_pos : 0 < tot :=
        lt_of_le_of_ne (Finset.sum_nonneg fun j hj ↦ le_of_lt (Finset.mem_filter.mp hj).2)
          (Ne.symm htot0)
      -- Product flow m(j, k) = d j * (-d k) / tot for j ∈ A, k ∈ B
      have hflow_eq :
          ((Pstar - ρ.toMatrix) *ᵥ vStar) i =
            ∑ j ∈ A, ∑ k ∈ B, (d j * (-d k) / tot) * (vStar j - vStar k) := by
        have hlhs : ((Pstar - ρ.toMatrix) *ᵥ vStar) i = ∑ j : S, d j * vStar j := by
          rw [Matrix.sub_mulVec, Pi.sub_apply, EnvPolicy.toMatrix_mulVec, EnvPolicy.toMatrix_mulVec]
          simp [dotProduct, d, sub_mul, Finset.sum_sub_distrib]
        rw [hlhs]
        have hAB : ∑ j : S, d j * vStar j =
          (∑ j ∈ A, d j * vStar j) + (∑ k ∈ B, d k * vStar k) := by
          have hdisj : Disjoint A B := by
            rw [Finset.disjoint_filter]; intro j _ h1 h2; linarith
          rw [← Finset.sum_union hdisj]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          rw [Finset.mem_union, not_or] at hj
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
          have : d j = 0 := by linarith
          rw [this, zero_mul]
        rw [hAB]
        have hrhs :
            ∑ j ∈ A, ∑ k ∈ B, (d j * (-d k) / tot) * (vStar j - vStar k) =
              (∑ j ∈ A, ∑ k ∈ B, (d j * (-d k) / tot) * vStar j) -
                (∑ j ∈ A, ∑ k ∈ B, (d j * (-d k) / tot) * vStar k) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [hrhs]
        have hterm1 :
            ∑ j ∈ A, ∑ k ∈ B, (d j * (-d k) / tot) * vStar j = ∑ j ∈ A, d j * vStar j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hrew : ∀ k ∈ B, (d j * (-d k) / tot) * vStar j = (d j * vStar j / tot) * (-d k) :=
            fun k _ ↦ by ring
          rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, ← htot_eq]
          field_simp [ne_of_gt htot_pos]
        have hterm2 :
            ∑ j ∈ A, ∑ k ∈ B, (d j * (-d k) / tot) * vStar k = ∑ k ∈ B, (-d k) * vStar k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hrew : ∀ j ∈ A, (d j * (-d k) / tot) * vStar k = ((-d k) * vStar k / tot) * d j :=
            fun j _ ↦ by ring
          rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
          change ((-d k) * vStar k / tot) * tot = (-d k) * vStar k
          field_simp [ne_of_gt htot_pos]
        rw [hterm1, hterm2]
        simp [Finset.sum_neg_distrib]
      rw [hflow_eq]
      calc
        ∑ j ∈ A, ∑ k ∈ B, (d j * (-d k) / tot) * (vStar j - vStar k)
            ≤ ∑ j ∈ A, ∑ k ∈ B, rmcPotential M hγ0 hγ1 ρ s s' s'' := by
              refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ ?_
              have hdj : 0 < d j := (Finset.mem_filter.mp hj).2
              have hdk : 0 < -d k := neg_pos.mpr (Finset.mem_filter.mp hk).2
              have hm_nn : 0 ≤ d j * (-d k) / tot := by positivity
              have hm_le_dj : d j * (-d k) / tot ≤ d j := by
                rw [div_le_iff₀ htot_pos]
                have hle : -d k ≤ tot := by
                  rw [htot_eq]; exact Finset.single_le_sum
                    (fun u hu ↦ neg_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hu).2)) hk
                nlinarith
              have hm_le_dk : d j * (-d k) / tot ≤ -d k := by
                rw [div_le_iff₀ htot_pos]
                have hle : d j ≤ tot := Finset.single_le_sum
                  (fun u hu ↦ le_of_lt (Finset.mem_filter.mp hu).2) hj
                nlinarith
              have hm_le_min : d j * (-d k) / tot ≤ min (d j) (-d k) :=
                le_min hm_le_dj hm_le_dk
              by_cases hv : 0 ≤ vStar j - vStar k
              · calc
                  (d j * (-d k) / tot) * (vStar j - vStar k)
                      ≤ min (d j) (-d k) * (vStar j - vStar k) :=
                        mul_le_mul_of_nonneg_right hm_le_min hv
                  _ = rmcPotential M hγ0 hγ1 ρ i j k := by
                        have hneg : -d k =
                          ρ.toFun i k - (rmcOptimalPolicy M hγ0 hγ1).toFun i k := by
                          dsimp [d]; ring
                        dsimp [rmcPotential]
                        rw [← hneg, max_eq_left (le_min (le_of_lt hdj) (le_of_lt hdk))]
                  _ ≤ rmcPotential M hγ0 hγ1 ρ s s' s'' := hmax i j k
              · push Not at hv
                exact le_trans (mul_nonpos_of_nonneg_of_nonpos hm_nn (le_of_lt hv)) hpot_nonneg
        _ = (A.card : ℝ) * (B.card : ℝ) * rmcPotential M hγ0 hγ1 ρ s s' s'' := by
              simp [Finset.sum_const, mul_assoc]
        _ ≤ (Fintype.card S : ℝ) ^ 2 * rmcPotential M hγ0 hγ1 ρ s s' s'' := by
              have hA : (A.card : ℝ) ≤ (Fintype.card S : ℝ) := by
                exact_mod_cast Finset.card_le_univ A
              have hB : (B.card : ℝ) ≤ (Fintype.card S : ℝ) := by
                exact_mod_cast Finset.card_le_univ B
              have hAB_le : (A.card : ℝ) * (B.card : ℝ) ≤ (Fintype.card S : ℝ) ^ 2 := by
                rw [sq]; exact mul_le_mul hA hB (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              exact mul_le_mul_of_nonneg_right hAB_le hpot_nonneg
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  calc
    ‖vStar - vρ‖ ≤ (1 - γ)⁻¹ * (γ * ‖(Pstar - ρ.toMatrix) *ᵥ vStar‖) := hnorm1
    _ ≤ (1 - γ)⁻¹ * (γ * ((Fintype.card S : ℝ) ^ 2 * rmcPotential M hγ0 hγ1 ρ s s' s'')) := by
          gcongr
    _ = ((Fintype.card S : ℝ) ^ 2 * γ / (1 - γ)) * rmcPotential M hγ0 hγ1 ρ s s' s'' := by
          field_simp [ne_of_gt h1γ]

/-- Lemma 5 (repaired, `lemma:lower_upper_combination`): combining Lemma 3 and Lemma 4 for a
maximizer `(s, s', s'')` of `rmcPotential M hγ0 hγ1 ρ`. -/
theorem rmc_lower_upper_combination [Nonempty S] (M : LInfRMC S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ρ ρ' : EnvPolicy M) {s s' s'' : S}
    (hmax : ∀ a b c : S, rmcPotential M hγ0 hγ1 ρ a b c ≤ rmcPotential M hγ0 hγ1 ρ s s' s'')
    (hslack :
      (1 / 2 : ℝ) *
          min ((rmcOptimalPolicy M hγ0 hγ1).toFun s s' - ρ.toFun s s')
              (ρ.toFun s s'' - (rmcOptimalPolicy M hγ0 hγ1).toFun s s'') ≤
        min ((rmcOptimalPolicy M hγ0 hγ1).toFun s s' - ρ'.toFun s s')
            (ρ'.toFun s s'' - (rmcOptimalPolicy M hγ0 hγ1).toFun s s'')) :
    ((1 - γ) / (2 * (Fintype.card S : ℝ) ^ 2)) *
        ‖rmcOptimalValue M hγ0 hγ1 - mcValue ρ.toMatrix M.cost γ‖ ≤
      ‖rmcOptimalValue M hγ0 hγ1 - mcValue ρ'.toMatrix M.cost γ‖ := by
  set n : ℝ := (Fintype.card S : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hup := rmc_upperbound_potential M hγ0 hγ1 ρ hmax
  by_cases hpot0 : rmcPotential M hγ0 hγ1 ρ s s' s'' = 0
  · rw [hpot0, mul_zero] at hup
    have h0 : ‖rmcOptimalValue M hγ0 hγ1 - mcValue ρ.toMatrix M.cost γ‖ = 0 :=
      le_antisymm hup (norm_nonneg _)
    rw [h0, mul_zero]
    exact norm_nonneg _
  · have hpot_nn : 0 ≤ rmcPotential M hγ0 hγ1 ρ s s' s'' := by
      have := hmax s s s; dsimp [rmcPotential] at this ⊢; simpa using this
    have hpot_pos : 0 < rmcPotential M hγ0 hγ1 ρ s s' s'' :=
      lt_of_le_of_ne hpot_nn (Ne.symm hpot0)
    -- Since rmcPotential M hγ0 hγ1 ρ s s' s'' > 0, both factors are > 0!
    have hfactors :
        0 < min ((rmcOptimalPolicy M hγ0 hγ1).toFun s s' - ρ.toFun s s')
                (ρ.toFun s s'' - (rmcOptimalPolicy M hγ0 hγ1).toFun s s'') ∧
        0 < rmcOptimalValue M hγ0 hγ1 s' - rmcOptimalValue M hγ0 hγ1 s'' := by
      dsimp [rmcPotential] at hpot_pos
      rcases lt_or_ge (min ((rmcOptimalPolicy M hγ0 hγ1).toFun s s' - ρ.toFun s s')
          (ρ.toFun s s'' - (rmcOptimalPolicy M hγ0 hγ1).toFun s s'')) 0 with hneg | hnn
      · rw [max_eq_right (le_of_lt hneg), zero_mul] at hpot_pos
        exact (lt_irrefl 0 hpot_pos).elim
      · rw [max_eq_left hnn] at hpot_pos
        have hpos_m : 0 < min ((rmcOptimalPolicy M hγ0 hγ1).toFun s s' - ρ.toFun s s')
            (ρ.toFun s s'' - (rmcOptimalPolicy M hγ0 hγ1).toFun s s'') := by
          rcases eq_or_lt_of_le hnn with heq | hlt
          · rw [← heq, zero_mul] at hpot_pos; exact (lt_irrefl 0 hpot_pos).elim
          · exact hlt
        exact ⟨hpos_m, pos_of_mul_pos_right hpot_pos (le_of_lt hpos_m)⟩
    have hpot_le :
        rmcPotential M hγ0 hγ1 ρ s s' s'' ≤ 2 * rmcPotential M hγ0 hγ1 ρ' s s' s'' := by
      dsimp [rmcPotential]
      rw [max_eq_left (le_of_lt hfactors.1), max_eq_left (by linarith [hfactors.1, hslack])]
      have := mul_le_mul_of_nonneg_right hslack (le_of_lt hfactors.2)
      linarith
    have hlow := rmc_lowerbound_potential M hγ0 hγ1 ρ' s s' s''
    have hnorm_s :
        rmcOptimalValue M hγ0 hγ1 s - mcValue ρ'.toMatrix M.cost γ s ≤
          ‖rmcOptimalValue M hγ0 hγ1 - mcValue ρ'.toMatrix M.cost γ‖ := by
      calc
        rmcOptimalValue M hγ0 hγ1 s - mcValue ρ'.toMatrix M.cost γ s
            ≤ |rmcOptimalValue M hγ0 hγ1 s - mcValue ρ'.toMatrix M.cost γ s| := le_abs_self _
        _ = ‖(rmcOptimalValue M hγ0 hγ1 - mcValue ρ'.toMatrix M.cost γ) s‖ := rfl
        _ ≤ ‖rmcOptimalValue M hγ0 hγ1 - mcValue ρ'.toMatrix M.cost γ‖ := norm_le_pi_norm _ s
    have hcomb :
        ‖rmcOptimalValue M hγ0 hγ1 - mcValue ρ.toMatrix M.cost γ‖ ≤
          (2 * n ^ 2 / (1 - γ)) * ‖rmcOptimalValue M hγ0 hγ1 - mcValue ρ'.toMatrix M.cost γ‖ := by
      calc
        ‖rmcOptimalValue M hγ0 hγ1 - mcValue ρ.toMatrix M.cost γ‖
            ≤ (n ^ 2 * γ / (1 - γ)) * rmcPotential M hγ0 hγ1 ρ s s' s'' := hup
        _ ≤ (n ^ 2 * γ / (1 - γ)) * (2 * rmcPotential M hγ0 hγ1 ρ' s s' s'') := by gcongr
        _ = (2 * n ^ 2 / (1 - γ)) * (γ * rmcPotential M hγ0 hγ1 ρ' s s' s'') := by ring
        _ ≤ (2 * n ^ 2 / (1 - γ)) *
              (rmcOptimalValue M hγ0 hγ1 s - mcValue ρ'.toMatrix M.cost γ s) := by gcongr
        _ ≤ (2 * n ^ 2 / (1 - γ)) *
              ‖rmcOptimalValue M hγ0 hγ1 - mcValue ρ'.toMatrix M.cost γ‖ := by gcongr
    have hden : 0 < 2 * n ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    have h1 := mul_le_mul_of_nonneg_left hcomb (le_of_lt h1γ)
    rw [show (1 - γ) * ((2 * n ^ 2 / (1 - γ)) *
        ‖rmcOptimalValue M hγ0 hγ1 - mcValue ρ'.toMatrix M.cost γ‖) =
        2 * n ^ 2 * ‖rmcOptimalValue M hγ0 hγ1 - mcValue ρ'.toMatrix M.cost γ‖ from by
      field_simp [ne_of_gt h1γ]] at h1
    linarith

/-! ### Geometric Contraction (Lemma 6) and Strongly Polynomial Bound (Theorem 1) -/

/-- Step threshold $L := \log_\gamma\bigl((1 - \gamma) / (2 n^2)\bigr)$ (`rmc.tex:161`). -/
noncomputable def rmcStepThreshold (n : ℕ) (γ : ℝ) : ℝ :=
  Real.log ((1 - γ) / (2 * (n : ℝ) ^ 2)) / Real.log γ

/-- Positivity of `rmcStepThreshold n γ` for `n ≥ 1` and `0 < γ < 1`. -/
theorem rmcStepThreshold_pos {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < rmcStepThreshold n γ := by
  dsimp [rmcStepThreshold]
  have hlogγ : Real.log γ < 0 := Real.log_neg hγ0 hγ1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfrac_pos : 0 < (1 - γ) / (2 * (n : ℝ) ^ 2) := by positivity
  have hfrac_lt1 : (1 - γ) / (2 * (n : ℝ) ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have hlogf : Real.log ((1 - γ) / (2 * (n : ℝ) ^ 2)) < 0 := Real.log_neg hfrac_pos hfrac_lt1
  exact div_pos_of_neg_of_neg hlogf hlogγ

/-- Lemma 6 (`lemma:subaction_not_repeat`): after more than `L` iterations from a suboptimal
policy `ρ^t`, the slack on the maximizing triple `(s, s', s'')` has decreased by strictly more
than a factor of `2` (in particular `≤ 1/2`). -/
theorem rmc_subaction_not_repeat [Nonempty S] (M : LInfRMC S) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ρ₀ : EnvPolicy M) (t l : ℕ)
    (hsub : rmcPIVal M γ ρ₀ t ≠ rmcOptimalValue M (le_of_lt hγ0) hγ1)
    {s s' s'' : S}
    (hmax : ∀ a b c : S,
      rmcPotential M (le_of_lt hγ0) hγ1 (rmcPISeq M γ ρ₀ t) a b c ≤
        rmcPotential M (le_of_lt hγ0) hγ1 (rmcPISeq M γ ρ₀ t) s s' s'')
    (hl : (t : ℝ) + rmcStepThreshold (Fintype.card S) γ < (l : ℝ)) :
    min ((rmcOptimalPolicy M (le_of_lt hγ0) hγ1).toFun s s' - (rmcPISeq M γ ρ₀ l).toFun s s')
        ((rmcPISeq M γ ρ₀ l).toFun s s'' - (rmcOptimalPolicy M (le_of_lt hγ0) hγ1).toFun s s'') <
      (1 / 2 : ℝ) *
        min ((rmcOptimalPolicy M (le_of_lt hγ0) hγ1).toFun s s' - (rmcPISeq M γ ρ₀ t).toFun s s')
            ((rmcPISeq M γ ρ₀ t).toFun s s'' -
              (rmcOptimalPolicy M (le_of_lt hγ0) hγ1).toFun s s'') := by
  by_contra hge
  push Not at hge
  have hL_pos : 0 < rmcStepThreshold (Fintype.card S) γ :=
    rmcStepThreshold_pos Fintype.card_pos hγ0 hγ1
  have htl : t ≤ l := by
    have : (t : ℝ) < (l : ℝ) := by linarith
    exact le_of_lt (Nat.cast_lt.mp this)
  have hcomb := rmc_lower_upper_combination M (le_of_lt hγ0) hγ1
    (rmcPISeq M γ ρ₀ t) (rmcPISeq M γ ρ₀ l) hmax hge
  have hexp := rmcPI_value_exp_conv_shift M (le_of_lt hγ0) hγ1 ρ₀ t (l - t)
  rw [Nat.add_sub_of_le htl] at hexp
  have hnorm_pos : 0 < ‖rmcOptimalValue M (le_of_lt hγ0) hγ1 - rmcPIVal M γ ρ₀ t‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hsub))
  rw [norm_sub_rev (rmcPIVal M γ ρ₀ l), norm_sub_rev (rmcPIVal M γ ρ₀ t)] at hexp
  change _ ≤ ‖rmcOptimalValue M (le_of_lt hγ0) hγ1 - rmcPIVal M γ ρ₀ l‖ at hcomb
  change ((1 - γ) / (2 * (Fintype.card S : ℝ) ^ 2)) *
      ‖rmcOptimalValue M (le_of_lt hγ0) hγ1 - rmcPIVal M γ ρ₀ t‖ ≤ _ at hcomb
  have hpow : (1 - γ) / (2 * (Fintype.card S : ℝ) ^ 2) ≤ γ ^ (l - t) :=
    le_of_mul_le_mul_right (le_trans hcomb hexp) hnorm_pos
  have hlogγ : Real.log γ < 0 := Real.log_neg hγ0 hγ1
  have hlog_le : Real.log ((1 - γ) / (2 * (Fintype.card S : ℝ) ^ 2)) ≤
      ((l - t : ℕ) : ℝ) * Real.log γ := by
    have : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
  have hlt_eq : ((l - t : ℕ) : ℝ) ≤ rmcStepThreshold (Fintype.card S) γ := by
    dsimp [rmcStepThreshold]; rw [le_div_iff_of_neg hlogγ]; exact hlog_le
  rw [Nat.cast_sub htl] at hlt_eq; linarith

/-- 1:1 recall of the Combinatorial Lemma (`lemma:combinatorial_lemma`, `rmc.tex:175-183`). -/
theorem rmc_combinatorial_lemma :
    ∃ K : ℝ, 0 < K ∧ ∀ X : Finset ℝ, 2 ≤ X.card →
      ((dyadicDegreeSet (boundedIntComb X 1)).ncard : ℝ) ≤
        K * (X.card : ℝ) * Real.log (X.card : ℝ) :=
  card_dyadicDegreeSet_unitaryComb_asymp

/-- 1:1 recall of repaired `prop: Siegel` (valid for all `n ≥ 9`). -/
theorem rmc_prop_siegel_repaired :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n N : ℕ) (C : ℝ),
      9 ≤ n → 1 ≤ C →
      (n : ℝ) * Real.log (n : ℝ) - 1 ≤ (N : ℝ) →
      (N : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) →
      ∀ (A : Matrix (Fin N) (Fin n) ℤ), (∀ i j, |(A i j : ℝ)| ≤ C) →
      ∃ x : Fin N → ℤ, x ≠ 0 ∧ Aᵀ.mulVec x = 0 ∧ ∀ i, |(x i : ℝ)| ≤ C₀ * C :=
  exists_leftKernel_bound_of_log_rows

/-- Theorem 1 (`thm:rmc:iterations`, explicit non-asymptotic bound):
`RMC-PI` reaches an optimal policy and terminates (`ρ^{T+1} = ρ^T`, `v^T = v*`) within
`T ≤ 1 + n³ * (2 * (n + 2) - 1) * (⌊log₂(4 n (n + 2) + 1)⌋₊ + 2) * (⌊L⌋₊ + 1) + 1`
iterations, where `n = |S|` and `L = log_γ((1 - γ) / (2 n²))`. -/
theorem rmcPI_iterations_bound [Nonempty S] (M : LInfRMC S) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ρ₀ : EnvPolicy M) :
    let n := Fintype.card S
    let L := rmcStepThreshold n γ
    let B := (2 * (n + 2) - 1) * (⌊Real.logb 2 (4 * (n : ℝ) * ((n + 2 : ℕ) : ℝ) + 1)⌋₊ + 2)
    ∃ T : ℕ,
      T ≤ 1 + n ^ 3 * B * (⌊L⌋₊ + 1) + 1 ∧
      rmcPIVal M γ ρ₀ T = rmcOptimalValue M (le_of_lt hγ0) hγ1 ∧
      rmcPISeq M γ ρ₀ (T + 1) = rmcPISeq M γ ρ₀ T := by
  classical
  intro n L B
  set vStar := rmcOptimalValue M (le_of_lt hγ0) hγ1
  set Pstar := (rmcOptimalPolicy M (le_of_lt hγ0) hγ1).toFun
  set Nmax : ℕ := 1 + n ^ 3 * B * (⌊L⌋₊ + 1)
  -- First show there exists t ≤ Nmax with rmcPIVal M γ ρ₀ t = vStar
  have hopt_exists : ∃ t ≤ Nmax, rmcPIVal M γ ρ₀ t = vStar := by
    by_contra hnone
    push Not at hnone
    have hsub : ∀ t ≤ Nmax, rmcPIVal M γ ρ₀ t ≠ vStar := hnone
    -- Pick a maximizing triple for every t
    have htriple_ex : ∀ t : ℕ, ∃ tr : S × S × S,
        ∀ a b c, rmcPotential M (le_of_lt hγ0) hγ1 (rmcPISeq M γ ρ₀ t) a b c ≤
          rmcPotential M (le_of_lt hγ0) hγ1 (rmcPISeq M γ ρ₀ t) tr.1 tr.2.1 tr.2.2 := by
      intro t
      have hne : (Finset.univ : Finset (S × S × S)).Nonempty := by
        obtain ⟨s₀⟩ := ‹Nonempty S›
        exact ⟨(s₀, s₀, s₀), Finset.mem_univ _⟩
      obtain ⟨tr, _, htr⟩ := Finset.exists_max_image Finset.univ
        (fun tr : S × S × S ↦
          rmcPotential M (le_of_lt hγ0) hγ1 (rmcPISeq M γ ρ₀ t) tr.1 tr.2.1 tr.2.2) hne
      exact ⟨tr, fun a b c ↦ htr (a, b, c) (Finset.mem_univ _)⟩
    choose tr htr_max using htriple_ex
    -- Define the slack ε t and dyadic degree deg t
    let ε (t : ℕ) : ℝ :=
      min (Pstar (tr t).1 (tr t).2.1 - (rmcPISeq M γ ρ₀ t).toFun (tr t).1 (tr t).2.1)
          ((rmcPISeq M γ ρ₀ t).toFun (tr t).1 (tr t).2.2 - Pstar (tr t).1 (tr t).2.2)
    have hε_pos : ∀ t ≤ Nmax, 0 < ε t := by
      intro t ht
      have hup := rmc_upperbound_potential M (le_of_lt hγ0) hγ1 (rmcPISeq M γ ρ₀ t) (htr_max t)
      have hnorm_pos : 0 < ‖vStar - rmcPIVal M γ ρ₀ t‖ := by
        rw [norm_pos_iff]
        exact sub_ne_zero.mpr (Ne.symm (hsub t ht))
      have hpot_pos :
          0 < rmcPotential M (le_of_lt hγ0) hγ1 (rmcPISeq M γ ρ₀ t)
            (tr t).1 (tr t).2.1 (tr t).2.2 := by
        by_contra hle
        push Not at hle
        have hcoef_nn : 0 ≤ (Fintype.card S : ℝ) ^ 2 * γ / (1 - γ) := by
          have : 0 < 1 - γ := sub_pos.mpr hγ1
          positivity
        have := mul_nonpos_of_nonneg_of_nonpos hcoef_nn hle
        change 0 < ‖rmcOptimalValue M (le_of_lt hγ0) hγ1 -
          mcValue (rmcPISeq M γ ρ₀ t).toMatrix M.cost γ‖ at hnorm_pos
        linarith
      change 0 < max (ε t) 0 * (vStar (tr t).2.1 - vStar (tr t).2.2) at hpot_pos
      rcases lt_or_ge (ε t) 0 with hneg | hnn
      · rw [max_eq_right (le_of_lt hneg), zero_mul] at hpot_pos
        exact (lt_irrefl 0 hpot_pos).elim
      · rcases eq_or_lt_of_le hnn with heq | hpos
        · rw [← heq, max_self, zero_mul] at hpot_pos
          exact (lt_irrefl 0 hpot_pos).elim
        · exact hpos
    -- Finite set of dyadic degrees for each state s
    let Xs (s : S) : Finset ℝ := (Finset.univ.image (M.nominal s)) ∪ {M.radius s, 1}
    have hXs_card_lo : ∀ s : S, 1 ≤ (Xs s).card := fun s ↦
      Finset.one_le_card.mpr ⟨1, Finset.mem_union_right _ (by simp)⟩
    have hXs_card_hi : ∀ s : S, (Xs s).card ≤ n + 2 := fun s ↦ by
      calc
        (Xs s).card ≤ (Finset.univ.image (M.nominal s)).card + ({M.radius s, 1} : Finset ℝ).card :=
          Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset S).card + 2 :=
          Nat.add_le_add Finset.card_image_le Finset.card_le_two
        _ = n + 2 := by simp [n]
    have hdeg_fin : ∀ s : S,
        (dyadicDegreeSet (boundedIntComb (Xs s) (2 * (n : ℝ)))).Finite := fun s ↦
      finite_dyadicDegreeSet (finite_boundedIntComb (Xs s) (2 * (n : ℝ)))
    let Ds (s : S) : Finset ℤ := (hdeg_fin s).toFinset
    have hDs_card : ∀ s : S, (Ds s).card ≤ B := fun s ↦ by
      have hn1 : 1 ≤ n := Fintype.card_pos
      have h2n : (1 : ℝ) ≤ 2 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith
      have hbound := card_dyadicDegreeSet_boundedIntComb_le (hXs_card_lo s) h2n
      rw [← (hdeg_fin s).coe_toFinset, Set.ncard_coe_finset] at hbound
      refine le_trans hbound ?_
      have h1 : 2 * (Xs s).card - 1 ≤ 2 * (n + 2) - 1 := by
        have := hXs_card_hi s; omega
      have h2 : ⌊Real.logb 2 (2 * ((Xs s).card : ℝ) * (2 * (n : ℝ)) + 1)⌋₊ + 2 ≤
          ⌊Real.logb 2 (4 * (n : ℝ) * ((n + 2 : ℕ) : ℝ) + 1)⌋₊ + 2 := by
        have hle_arg :
            2 * ((Xs s).card : ℝ) * (2 * (n : ℝ)) + 1 ≤
              4 * (n : ℝ) * ((n + 2 : ℕ) : ℝ) + 1 := by
          have hxs : ((Xs s).card : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hXs_card_hi s
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith
        have hlog :
            Real.logb 2 (2 * ((Xs s).card : ℝ) * (2 * (n : ℝ)) + 1) ≤
              Real.logb 2 (4 * (n : ℝ) * ((n + 2 : ℕ) : ℝ) + 1) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hle_arg
        have hfl := Nat.floor_mono hlog
        omega
      exact Nat.mul_le_mul h1 h2
    -- Every t ∈ Icc 1 Nmax maps into Ω = Σ s, (S × S) × Ds s
    let I : Finset ℕ := Finset.Icc 1 Nmax
    let Φ : ℕ → (Σ _s : S, (S × S) × ℤ) := fun t ↦
      ⟨(tr t).1, ((tr t).2.1, (tr t).2.2), dyadicDegree (ε t)⟩
    let Ω : Finset (Σ _s : S, (S × S) × ℤ) :=
      Finset.univ.sigma fun s : S ↦ (Finset.univ ×ˢ Finset.univ) ×ˢ Ds s
    have hΦ_mem : ∀ t ∈ I, Φ t ∈ Ω := by
      intro t ht
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have htN : t ≤ Nmax := (Finset.mem_Icc.mp ht).2
      simp only [Ω, Φ, Finset.mem_sigma, Finset.mem_univ, Finset.mem_product, true_and]
      rw [← Finset.mem_coe, (hdeg_fin (tr t).1).coe_toFinset, mem_dyadicDegreeSet_iff]
      refine ⟨ε t, ?_, hε_pos t htN, rfl⟩
      -- Both Pstar (tr t).1 and (rmcPISeq ... t).toFun (tr t).1 are homotopic outputs!
      have hseq : (rmcPISeq M γ ρ₀ t).toFun (tr t).1 =
          homotopy (M.succ (tr t).1) (M.nominal (tr t).1) (M.radius (tr t).1)
            (rmcPIVal M γ ρ₀ (t - 1)) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht1
        rfl
      have hstar : Pstar (tr t).1 =
          homotopy (M.succ (tr t).1) (M.nominal (tr t).1) (M.radius (tr t).1) vStar := rfl
      dsimp [ε]
      rcases min_cases (Pstar (tr t).1 (tr t).2.1 - (rmcPISeq M γ ρ₀ t).toFun (tr t).1 (tr t).2.1)
          ((rmcPISeq M γ ρ₀ t).toFun (tr t).1 (tr t).2.2 - Pstar (tr t).1 (tr t).2.2) with
        ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm, hstar, hseq]
        exact homotopy_sub_mem_boundedIntComb vStar (rmcPIVal M γ ρ₀ (t - 1))
          (M.radius_nonneg _) (M.nominal_nonneg _) (M.nominal_sum _) (M.nominal_supp _) _
      · rw [hm, hstar, hseq]
        exact homotopy_sub_mem_boundedIntComb (rmcPIVal M γ ρ₀ (t - 1)) vStar
          (M.radius_nonneg _) (M.nominal_nonneg _) (M.nominal_sum _) (M.nominal_supp _) _
    -- Each fiber of Φ on I has cardinality ≤ ⌊L⌋₊ + 1
    have hfiber_card : ∀ ω ∈ Ω, (I.filter fun t ↦ Φ t = ω).card ≤ ⌊L⌋₊ + 1 := by
      intro ω _
      by_cases hne : (I.filter fun t ↦ Φ t = ω).Nonempty
      · let t₀ := (I.filter fun t ↦ Φ t = ω).min' hne
        have ht₀_mem : t₀ ∈ I.filter fun t ↦ Φ t = ω := Finset.min'_mem _ hne
        have ht₀_N : t₀ ≤ Nmax := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht₀_mem).1).2
        have hΦ₀ : Φ t₀ = ω := (Finset.mem_filter.mp ht₀_mem).2
        have hsub_Icc : (I.filter fun t ↦ Φ t = ω) ⊆ Finset.Icc t₀ (t₀ + ⌊L⌋₊) := by
          intro t ht
          have ht_le0 : t₀ ≤ t := Finset.min'_le _ t ht
          have hΦt : Φ t = Φ t₀ := ((Finset.mem_filter.mp ht).2).trans hΦ₀.symm
          have htr_eq : tr t = tr t₀ := by
            have hs : (tr t).1 = (tr t₀).1 := congr_arg Sigma.fst hΦt
            have h2' : (((tr t).2.1, (tr t).2.2), dyadicDegree (ε t)) =
                (((tr t₀).2.1, (tr t₀).2.2), dyadicDegree (ε t₀)) :=
              eq_of_heq (Sigma.ext_iff.mp hΦt).2
            exact Prod.ext hs (Prod.ext (congr_arg (fun x ↦ x.1.1) h2')
              (congr_arg (fun x ↦ x.1.2) h2'))
          have hdeg_eq : dyadicDegree (ε t) = dyadicDegree (ε t₀) :=
            congr_arg Prod.snd (eq_of_heq (Sigma.ext_iff.mp hΦt).2)
          have hε_gt : (1 / 2 : ℝ) * ε t₀ < ε t := by
            have h1 := two_zpow_dyadicDegree_le_abs (ne_of_gt (hε_pos t (Finset.mem_Icc.mp
              (Finset.mem_filter.mp ht).1).2))
            have h2 := abs_lt_two_zpow_dyadicDegree_add_one (ne_of_gt (hε_pos t₀ ht₀_N))
            rw [abs_of_pos (hε_pos t (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2)] at h1
            rw [abs_of_pos (hε_pos t₀ ht₀_N)] at h2
            rw [hdeg_eq] at h1
            rw [zpow_add_one₀ (by norm_num)] at h2
            linarith
          have hnot_gt : ¬((t₀ : ℝ) + L < (t : ℝ)) := by
            intro hgt
            have hlt := rmc_subaction_not_repeat M hγ0 hγ1 ρ₀ t₀ t (hsub t₀ ht₀_N)
              (htr_max t₀) hgt
            have hε_eq : ε t =
                min (Pstar (tr t₀).1 (tr t₀).2.1 - (rmcPISeq M γ ρ₀ t).toFun (tr t₀).1 (tr t₀).2.1)
                    ((rmcPISeq M γ ρ₀ t).toFun (tr t₀).1 (tr t₀).2.2 -
                      Pstar (tr t₀).1 (tr t₀).2.2) := by
              dsimp [ε]; rw [htr_eq]
            linarith
          have hL_nn : 0 ≤ L := le_of_lt (rmcStepThreshold_pos Fintype.card_pos hγ0 hγ1)
          have hle_real : (t : ℝ) ≤ (t₀ : ℝ) + L := not_lt.mp hnot_gt
          have hdiff_le : ((t - t₀ : ℕ) : ℝ) ≤ L := by
            rw [Nat.cast_sub ht_le0]; linarith
          have hdiff_nat : t - t₀ ≤ ⌊L⌋₊ := Nat.le_floor hdiff_le
          exact Finset.mem_Icc.mpr ⟨ht_le0, by omega⟩
        calc
          (I.filter fun t ↦ Φ t = ω).card ≤ (Finset.Icc t₀ (t₀ + ⌊L⌋₊)).card :=
            Finset.card_le_card hsub_Icc
          _ = ⌊L⌋₊ + 1 := by rw [Nat.card_Icc]; omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    -- Sum fiber cardinalities over Ω to reach contradiction
    have hΩ_card : Ω.card ≤ n ^ 3 * B := by
      calc
        Ω.card = ∑ s : S, ((Finset.univ ×ˢ Finset.univ : Finset (S × S)) ×ˢ Ds s).card :=
          Finset.card_sigma _ _
        _ = ∑ s : S, (n * n) * (Ds s).card := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp [Finset.card_product, n]
        _ ≤ ∑ _s : S, (n * n) * B :=
          Finset.sum_le_sum fun s _ ↦ Nat.mul_le_mul_left _ (hDs_card s)
        _ = n ^ 3 * B := by
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, n]
          ring
    have hI_le : I.card ≤ Ω.card * (⌊L⌋₊ + 1) := by
      calc
        I.card = ∑ ω ∈ Ω, (I.filter fun t ↦ Φ t = ω).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext t
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            exact ⟨fun ht ↦ ⟨Φ t, hΦ_mem t ht, ht, rfl⟩, fun ⟨_, _, ht, _⟩ ↦ ht⟩
          · intro ω₁ _ ω₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_filter]
            intro t _ h1 h2; exact hne (h1.symm.trans h2)
        _ ≤ ∑ _ω ∈ Ω, (⌊L⌋₊ + 1) := Finset.sum_le_sum hfiber_card
        _ = Ω.card * (⌊L⌋₊ + 1) := by simp [Finset.sum_const]
    have hI_card : I.card = Nmax := by simp [I, Nat.card_Icc]
    have htot_le : Nmax ≤ n ^ 3 * B * (⌊L⌋₊ + 1) := by
      rw [← hI_card]
      exact le_trans hI_le (Nat.mul_le_mul_right _ hΩ_card)
    omega
  obtain ⟨t, ht_le, ht_opt⟩ := hopt_exists
  -- From rmcPIVal M γ ρ₀ t = vStar, at t + 1 we get ρ^{t+1} = ρ* and ρ^{t+2} = ρ^{t+1}!
  have hstep1 : rmcPISeq M γ ρ₀ (t + 1) = rmcOptimalPolicy M (le_of_lt hγ0) hγ1 := by
    simp only [rmcPISeq, rmcOptimalPolicy]
    exact congr_arg (rmcImprove M) ht_opt
  have hval1 : rmcPIVal M γ ρ₀ (t + 1) = vStar := by
    dsimp [rmcPIVal]
    rw [hstep1]
    exact mcValue_rmcOptimalPolicy M (le_of_lt hγ0) hγ1
  have hstep2 : rmcPISeq M γ ρ₀ (t + 2) = rmcPISeq M γ ρ₀ (t + 1) := by
    rw [hstep1]
    simp only [rmcPISeq, rmcOptimalPolicy]
    exact congr_arg (rmcImprove M) hval1
  exact ⟨t + 1, by omega, hval1, hstep2⟩

/-- Asymptotic form of Theorem 1 (`thm:rmc:iterations`, `rmc.tex:193-199`):
for any fixed discount factor `γ ∈ (0, 1)`, there exists a constant `K > 0` such that on every
$L_\infty$ RMC with `n ≥ 2` states, `RMC-PI` terminates with an optimal policy in at most
`K * n⁴ * log n * (log((1 - γ) / n²) / log γ)` iterations. -/
theorem rmcPI_iterations_asymp {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (M : LInfRMC (Fin n)) (ρ₀ : EnvPolicy M),
        ∃ T : ℕ,
          (T : ℝ) ≤ K * (n : ℝ) ^ 4 * Real.log (n : ℝ) *
            (Real.log ((1 - γ) / (n : ℝ) ^ 2) / Real.log γ) ∧
          rmcPIVal M γ ρ₀ T = rmcOptimalValue M (le_of_lt hγ0) hγ1 ∧
          rmcPISeq M γ ρ₀ (T + 1) = rmcPISeq M γ ρ₀ T := by
  have hlogγ_neg : Real.log γ < 0 := Real.log_neg hγ0 hγ1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L₀ : ℝ := Real.log (1 - γ) / Real.log γ
  have hL₀_pos : 0 < L₀ :=
    div_pos_of_neg_of_neg (Real.log_neg (by linarith) (by linarith)) hlogγ_neg
  -- Choose K large enough to absorb all lower-order constants for n ≥ 2
  let K : ℝ := 1000 * (1 / Real.log 2 + 1) * (1 / L₀ + 2)
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun n hn M ρ₀ ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨T, hT_le, hT_val, hT_stop⟩ := rmcPI_iterations_bound M hγ0 hγ1 ρ₀
  refine ⟨T, ?_, hT_val, hT_stop⟩
  simp only [Fintype.card_fin] at hT_le
  set L : ℝ := rmcStepThreshold n γ
  set L1 : ℝ := Real.log ((1 - γ) / (n : ℝ) ^ 2) / Real.log γ
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2_ge4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn4_ge16 : (16 : ℝ) ≤ (n : ℝ) ^ 4 := by
    have : (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 := by ring
    rw [this]; nlinarith
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_ge2
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hlogn_ge
  -- Show L₀ ≤ L1 and L ≤ 2 * L1
  have hL1_ge_L₀ : L₀ ≤ L1 := by
    dsimp [L₀, L1]
    rw [le_div_iff_of_neg hlogγ_neg, div_mul_cancel₀ _ (ne_of_lt hlogγ_neg)]
    exact Real.log_le_log (by positivity) (div_le_self (by linarith) (by linarith))
  have hL1_pos : 0 < L1 := lt_of_lt_of_le hL₀_pos hL1_ge_L₀
  have hL_le : L ≤ 2 * L1 := by
    dsimp [L, rmcStepThreshold, L1]
    rw [show 2 * (Real.log ((1 - γ) / (n : ℝ) ^ 2) / Real.log γ) =
        (2 * Real.log ((1 - γ) / (n : ℝ) ^ 2)) / Real.log γ from by ring,
      le_div_iff_of_neg hlogγ_neg, div_mul_cancel₀ _ (ne_of_lt hlogγ_neg)]
    have hsq : ((1 - γ) / (n : ℝ) ^ 2) ^ 2 ≤ (1 - γ) / (2 * (n : ℝ) ^ 2) := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
      have hmul : (1 - γ) * (2 * (n : ℝ) ^ 2) ≤ (n : ℝ) ^ 4 := by nlinarith
      have := mul_le_mul_of_nonneg_left hmul (le_of_lt h1γ_pos)
      linarith
    have hlog_sq := Real.log_le_log (by positivity) hsq
    rw [Real.log_pow] at hlog_sq
    simpa using hlog_sq
  -- Bound B ≤ 20 * (1 / log 2 + 1) * n * log n
  set B : ℕ :=
    (2 * (n + 2) - 1) * (⌊Real.logb 2 (4 * (n : ℝ) * ((n + 2 : ℕ) : ℝ) + 1)⌋₊ + 2)
  have hB_le : (B : ℝ) ≤ 20 * (1 / Real.log 2 + 1) * (n : ℝ) * Real.log (n : ℝ) := by
    have h1 : ((2 * (n + 2) - 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by
      have : 2 * (n + 2) - 1 ≤ 4 * n := by omega
      exact_mod_cast this
    have harg : 4 * (n : ℝ) * ((n + 2 : ℕ) : ℝ) + 1 ≤ (4 * (n : ℝ)) ^ 2 := by
      push_cast; nlinarith
    have hlog_arg :
        Real.logb 2 (4 * (n : ℝ) * ((n + 2 : ℕ) : ℝ) + 1) ≤
          6 * (Real.log (n : ℝ) / Real.log 2) := by
      have hratio : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogn_ge
      calc
        Real.logb 2 (4 * (n : ℝ) * ((n + 2 : ℕ) : ℝ) + 1)
            ≤ Real.logb 2 ((4 * (n : ℝ)) ^ 2) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) harg
        _ = 2 * (Real.logb 2 4 + Real.logb 2 (n : ℝ)) := by
              rw [Real.logb_pow, Real.logb_mul (by norm_num) (by positivity)]; norm_num
        _ = 4 + 2 * (Real.log (n : ℝ) / Real.log 2) := by
              have h4 : Real.logb 2 (4 : ℝ) = 2 := by
                rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) from by norm_num, Real.logb_pow,
                  Real.logb_self_eq_one (by norm_num)]; norm_num
              rw [h4, Real.logb]; ring
        _ ≤ 6 * (Real.log (n : ℝ) / Real.log 2) := by linarith
    have hfl : (⌊Real.logb 2 (4 * (n : ℝ) * ((n + 2 : ℕ) : ℝ) + 1)⌋₊ : ℝ) ≤
        Real.logb 2 (4 * (n : ℝ) * ((n + 2 : ℕ) : ℝ) + 1) :=
      Nat.floor_le (Real.logb_nonneg (by norm_num)
        (by linarith [show (0 : ℝ) ≤ 4 * (n : ℝ) * ((n + 2 : ℕ) : ℝ) by positivity]))
    have h2 : (⌊Real.logb 2 (4 * (n : ℝ) * ((n + 2 : ℕ) : ℝ) + 1)⌋₊ : ℝ) + 2 ≤
          5 * (1 / Real.log 2 + 1) * Real.log (n : ℝ) := by
      have hratio : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogn_ge
      have h2le : (2 : ℝ) ≤ 2 * (1 / Real.log 2) * Real.log (n : ℝ) := by
        have : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (n : ℝ) := by
          simpa [div_eq_mul_inv, mul_comm] using hratio
        linarith
      have h6le : 6 * (Real.log (n : ℝ) / Real.log 2) =
          6 * (1 / Real.log 2) * Real.log (n : ℝ) := by ring
      have hinv_lt : 1 / Real.log 2 < 5 / 3 := by
        rw [div_lt_iff₀ hlog2_pos]; linarith [Real.log_two_gt_d9]
      nlinarith [le_of_lt hlogn_pos]
    have hB_cast : (B : ℝ) = ((2 * (n + 2) - 1 : ℕ) : ℝ) *
        ((⌊Real.logb 2 (4 * (n : ℝ) * ((n + 2 : ℕ) : ℝ) + 1)⌋₊ : ℝ) + 2) := by
      dsimp [B]; push_cast; rfl
    rw [hB_cast]
    calc ((2 * (n + 2) - 1 : ℕ) : ℝ) *
          ((⌊Real.logb 2 (4 * (n : ℝ) * ((n + 2 : ℕ) : ℝ) + 1)⌋₊ : ℝ) + 2)
        ≤ (4 * (n : ℝ)) * (5 * (1 / Real.log 2 + 1) * Real.log (n : ℝ)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 20 * (1 / Real.log 2 + 1) * (n : ℝ) * Real.log (n : ℝ) := by ring
  -- Bound (⌊L⌋₊ + 1) ≤ (1 / L₀ + 2) * L1
  have hL_floor : (⌊L⌋₊ : ℝ) + 1 ≤ (1 / L₀ + 2) * L1 := by
    have hfl : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le (le_of_lt (rmcStepThreshold_pos (by omega) hγ0 hγ1))
    have h1le : (1 : ℝ) ≤ (1 / L₀) * L1 := by
      rw [one_div_mul_eq_div, one_le_div hL₀_pos]; exact hL1_ge_L₀
    linarith
  have hT_cast : (T : ℝ) ≤ 1 + (n : ℝ) ^ 3 * (B : ℝ) * ((⌊L⌋₊ : ℝ) + 1) + 1 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hT_le
    push_cast at h; exact h
  calc
    (T : ℝ) ≤ 1 + (n : ℝ) ^ 3 * (B : ℝ) * ((⌊L⌋₊ : ℝ) + 1) + 1 := hT_cast
    _ ≤ 2 + (n : ℝ) ^ 3 * (20 * (1 / Real.log 2 + 1) * (n : ℝ) * Real.log (n : ℝ)) *
          ((1 / L₀ + 2) * L1) := by
          have hmul : (n : ℝ) ^ 3 * (B : ℝ) * ((⌊L⌋₊ : ℝ) + 1) ≤
              (n : ℝ) ^ 3 * (20 * (1 / Real.log 2 + 1) * (n : ℝ) * Real.log (n : ℝ)) *
                ((1 / L₀ + 2) * L1) := by
            have h1 : (n : ℝ) ^ 3 * (B : ℝ) ≤
                (n : ℝ) ^ 3 * (20 * (1 / Real.log 2 + 1) * (n : ℝ) * Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hB_le (by positivity)
            exact mul_le_mul h1 hL_floor (by positivity) (by positivity)
          linarith
    _ = 2 + 20 * (1 / Real.log 2 + 1) * (1 / L₀ + 2) * (n : ℝ) ^ 4 * Real.log (n : ℝ) * L1 := by
          ring
    _ ≤ K * (n : ℝ) ^ 4 * Real.log (n : ℝ) * L1 := by
          have ha : 1 ≤ 1 / Real.log 2 + 1 := by
            linarith [show (0 : ℝ) ≤ 1 / Real.log 2 by positivity]
          have hb : 1 ≤ (1 / L₀ + 2) * L1 := by
            have : (1 : ℝ) ≤ (1 / L₀) * L1 := by
              rw [one_div_mul_eq_div, one_le_div hL₀_pos]; exact hL1_ge_L₀
            linarith
          have hc : 1 ≤ (n : ℝ) ^ 4 * Real.log (n : ℝ) := by
            have hlogn_gt : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
              lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) hlogn_ge
            nlinarith
          have hmul1 : 1 ≤ (1 / Real.log 2 + 1) * ((1 / L₀ + 2) * L1) := by nlinarith
          have hterm_ge : (1 : ℝ) ≤ (1 / Real.log 2 + 1) * (1 / L₀ + 2) *
              (n : ℝ) ^ 4 * Real.log (n : ℝ) * L1 := by nlinarith
          dsimp [K]; nlinarith

/-- Total arithmetic operation count per iteration of `RMC-PI`: solving the `n × n` linear
system `(I - γ P^t) v^t = c` (`n³` ops via Gaussian elimination) plus `n` calls to the
Homotopy Algorithm (`n * homotopyOpCount n` ops). -/
def rmcPIIterOpCount (n : ℕ) : ℕ :=
  n ^ 3 + n * homotopyOpCount n

/-- Corollary 1 & Section 3 Main Theorem (`corollary:rmc-strong-poly`, `algorithm.tex:39-42`):
for a fixed discount factor `γ ∈ (0, 1)`, `RMC-PI` is strongly polynomial — the total number of
arithmetic operations (policy evaluations and homotopy policy improvements) is bounded by a
polynomial in `n` independent of the costs, nominal probabilities, and uncertainty radii, and
intermediate policy values are rational quotients of `n × n` determinants (`mcValue_eq_cramer`). -/
theorem rmcPI_strongly_polynomial {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (M : LInfRMC (Fin n)) (ρ₀ : EnvPolicy M),
        ∃ T : ℕ,
          (((T + 1) * rmcPIIterOpCount n : ℕ) : ℝ) ≤ C * (n : ℝ) ^ d ∧
          rmcPIVal M γ ρ₀ T = rmcOptimalValue M (le_of_lt hγ0) hγ1 ∧
          rmcPISeq M γ ρ₀ (T + 1) = rmcPISeq M γ ρ₀ T := by
  obtain ⟨K, hK_pos, hK⟩ := rmcPI_iterations_asymp hγ0 hγ1
  have hlogγ_neg : Real.log γ < 0 := Real.log_neg hγ0 hγ1
  let c₀ : ℝ := Real.log (1 - γ) / Real.log γ
  let C : ℝ := 20 * (K * (c₀ + 2 / (-Real.log γ)) + 1)
  have hc₀_pos : 0 < c₀ :=
    div_pos_of_neg_of_neg (Real.log_neg (by linarith) (by linarith)) hlogγ_neg
  have hC_pos : 0 < C := by have : 0 < -Real.log γ := neg_pos.mpr hlogγ_neg; positivity
  refine ⟨C, 9, hC_pos, fun n hn M ρ₀ ↦ ?_⟩
  obtain ⟨T, hT_le, hT_val, hT_stop⟩ := hK n hn M ρ₀
  refine ⟨T, ?_, hT_val, hT_stop⟩
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) by linarith); linarith
  have hL1_le : Real.log ((1 - γ) / (n : ℝ) ^ 2) / Real.log γ ≤
      (c₀ + 2 / (-Real.log γ)) * (n : ℝ) := by
    rw [Real.log_div (by linarith) (by positivity), Real.log_pow, sub_div]
    push_cast
    have h2 : -(2 * Real.log (n : ℝ) / Real.log γ) = 2 / (-Real.log γ) * Real.log (n : ℝ) := by
      field_simp [ne_of_lt hlogγ_neg]
    have h3 : Real.log (1 - γ) / Real.log γ - 2 * Real.log (n : ℝ) / Real.log γ =
        c₀ + 2 / (-Real.log γ) * Real.log (n : ℝ) := by dsimp [c₀]; linarith
    rw [h3]
    have : 0 < 2 / (-Real.log γ) := by have : 0 < -Real.log γ := neg_pos.mpr hlogγ_neg; positivity
    nlinarith
  have hT1_le : ((T + 1 : ℕ) : ℝ) ≤ (K * (c₀ + 2 / (-Real.log γ)) + 1) * (n : ℝ) ^ 6 := by
    push_cast
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have hL1_nn : 0 ≤ Real.log ((1 - γ) / (n : ℝ) ^ 2) / Real.log γ := by
      have hfrac : (1 - γ) / (n : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
      exact le_of_lt (div_pos_of_neg_of_neg (Real.log_neg (by positivity) hfrac) hlogγ_neg)
    have hT_poly : (T : ℝ) ≤ K * (c₀ + 2 / (-Real.log γ)) * (n : ℝ) ^ 6 := by
      calc (T : ℝ)
          ≤ K * (n : ℝ) ^ 4 * Real.log (n : ℝ) *
              (Real.log ((1 - γ) / (n : ℝ) ^ 2) / Real.log γ) := hT_le
        _ ≤ K * (n : ℝ) ^ 4 * (n : ℝ) * ((c₀ + 2 / (-Real.log γ)) * (n : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hlogn_le (by positivity))
                hL1_le hL1_nn (by positivity)
        _ = K * (c₀ + 2 / (-Real.log γ)) * (n : ℝ) ^ 6 := by ring
    have h1_le_n6 : (1 : ℝ) ≤ (n : ℝ) ^ 6 := by
      have : (n : ℝ) ^ 6 = ((n : ℝ) ^ 2) ^ 3 := by ring
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      rw [this]; exact one_le_pow₀ (by linarith)
    linarith
  have hiter_le : (rmcPIIterOpCount n : ℝ) ≤ 20 * (n : ℝ) ^ 3 := by
    dsimp [rmcPIIterOpCount]
    have hhom : homotopyOpCount n + 1 ≤ 9 * n ^ 2 := homotopyOpCount_add_one_le (by omega)
    have hnat : n ^ 3 + n * homotopyOpCount n ≤ 20 * n ^ 3 := by nlinarith
    exact_mod_cast hnat
  push_cast at hT1_le ⊢
  have hT1_nn : 0 ≤ (K * (c₀ + 2 / (-Real.log γ)) + 1) * (n : ℝ) ^ 6 := by
    have : 0 < -Real.log γ := neg_pos.mpr hlogγ_neg; positivity
  calc ((T : ℝ) + 1) * (rmcPIIterOpCount n : ℝ)
      ≤ ((K * (c₀ + 2 / (-Real.log γ)) + 1) * (n : ℝ) ^ 6) * (20 * (n : ℝ) ^ 3) :=
        mul_le_mul hT1_le hiter_le (Nat.cast_nonneg _) hT1_nn
    _ = C * (n : ℝ) ^ 9 := by dsimp [C]; ring

end Papers.arxiv_2601_23229
