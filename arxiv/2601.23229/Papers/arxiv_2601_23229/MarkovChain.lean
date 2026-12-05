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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Discounted Markov Chains and Neumann Series Inverse

This module formalizes finite-state discounted Markov chains and the resolvent / Neumann series
properties of $(I - \gamma P)^{-1}$ for row-stochastic matrices $P$ and discount factor
$\gamma \in [0, 1)$, following Section 2 (Equation (1)) of `arXiv:2601.23229`.

## Main definitions

* `Papers.arxiv_2601_23229.MarkovChain`: finite-state Markov chain `(S, c, P)`.
* `Papers.arxiv_2601_23229.mcBellman`: the linear Bellman evaluation operator
  `v ↦ c + γ • (P *ᵥ v)`.
* `Papers.arxiv_2601_23229.mcValue`: the discounted value vector
  `v_M = (1 - γ • P)⁻¹ *ᵥ c`.

## Main results

* `Papers.arxiv_2601_23229.isUnit_one_sub_smul_of_mem_rowStochastic`: invertibility of
  `1 - γ • P` for row-stochastic `P` and `0 ≤ γ < 1`.
* `Papers.arxiv_2601_23229.inv_one_sub_smul_mulVec_eq_tsum`: Neumann series expansion
  `(1 - γ • P)⁻¹ *ᵥ w = ∑' k, γ^k • (P^k *ᵥ w)`.
* `Papers.arxiv_2601_23229.inv_one_sub_smul_nonneg`: entrywise nonnegativity of
  `(1 - γ • P)⁻¹`.
* `Papers.arxiv_2601_23229.norm_inv_one_sub_smul_mulVec_le`: $\ell_\infty$ operator-norm bound
  `‖(1 - γ • P)⁻¹ *ᵥ w‖ ≤ (1 - γ)⁻¹ * ‖w‖`.
* `Papers.arxiv_2601_23229.mcValue_sub_mcValue`: resolvent difference identity
  `v₁ - v₂ = (1 - γ • P₂)⁻¹ *ᵥ (γ • ((P₁ - P₂) *ᵥ v₁))`.
* `Papers.arxiv_2601_23229.mcValue_eq_cramer`: Cramer's rule representation of `mcValue`
  (supporting polynomial bit-size bounds in strongly polynomial runtime analysis).
-/

public section

namespace Papers.arxiv_2601_23229

open scoped BigOperators Matrix

/-- A finite-state Markov chain `M = (S, c, P)` with state space `S`, cost vector `c`, and
row-stochastic transition matrix `P` (`prelims.tex`, Section 2). -/
structure MarkovChain (S : Type*) [Fintype S] [DecidableEq S] where
  /-- Cost of visiting each state. -/
  cost : S → ℝ
  /-- Transition probability matrix. -/
  trans : Matrix S S ℝ
  /-- Row-stochasticity of the transition matrix. -/
  trans_mem : trans ∈ Matrix.rowStochastic ℝ S

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The linear Bellman operator `v ↦ c + γ • (P *ᵥ v)` of a Markov chain. -/
@[expose] def mcBellman (P : Matrix S S ℝ) (c : S → ℝ) (γ : ℝ) (v : S → ℝ) : S → ℝ :=
  c + γ • (P *ᵥ v)

omit [DecidableEq S] in
/-- Pointwise evaluation of the Markov chain Bellman operator. -/
theorem mcBellman_apply (P : Matrix S S ℝ) (c : S → ℝ) (γ : ℝ) (v : S → ℝ) (s : S) :
    mcBellman P c γ v s = c s + γ * (P *ᵥ v) s := rfl

/-- The discounted value vector `v_M = (I - γ P)⁻¹ c` (Equation (1), `prelims.tex`). -/
noncomputable def mcValue (P : Matrix S S ℝ) (c : S → ℝ) (γ : ℝ) : S → ℝ :=
  (1 - γ • P)⁻¹ *ᵥ c

/-- Entrywise $\ell_\infty$ bound for multiplication by a row-stochastic matrix:
`‖P *ᵥ v‖ ≤ ‖v‖`. -/
theorem norm_mulVec_le_of_mem_rowStochastic {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) (v : S → ℝ) :
    ‖P *ᵥ v‖ ≤ ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro s
  simp only [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
  calc
    |∑ t : S, P s t * v t|
        ≤ ∑ t : S, |P s t * v t| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t : S, P s t * |v t| := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hP)]
    _ ≤ ∑ t : S, P s t * ‖v‖ := by
          refine Finset.sum_le_sum fun t _ ↦
            mul_le_mul_of_nonneg_left (norm_le_pi_norm v t)
              (Matrix.nonneg_of_mem_rowStochastic hP)
    _ = (∑ t : S, P s t) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖v‖ := by rw [Matrix.sum_row_of_mem_rowStochastic hP s, one_mul]

/-- The linear Bellman operator is a contraction with factor `γ` in the $\ell_\infty$ norm. -/
theorem contractingWith_mcBellman {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (c : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ContractingWith ⟨γ, hγ0⟩ (mcBellman P c γ) := by
  refine ⟨by exact_mod_cast hγ1, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  simp only [dist_eq_norm, mcBellman, add_sub_add_left_eq_sub, ← smul_sub,
    ← Matrix.mulVec_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ0]
  exact mul_le_mul_of_nonneg_left (norm_mulVec_le_of_mem_rowStochastic hP (u - v)) hγ0

/-- Invertibility of `I - γ P` for any row-stochastic matrix `P` and `0 ≤ γ < 1`. -/
theorem isUnit_one_sub_smul_of_mem_rowStochastic {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    IsUnit (1 - γ • P) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  apply sub_eq_zero.mp
  set w := u - v
  have hw : (1 - γ • P) *ᵥ w = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have heq : w = γ • (P *ᵥ w) := by
    have hsub : w - γ • (P *ᵥ w) = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] using hw
    exact sub_eq_zero.mp hsub
  have hnorm : ‖w‖ ≤ γ * ‖w‖ := by
    calc
      ‖w‖ = ‖γ • (P *ᵥ w)‖ := by rw [← heq]
      _ = γ * ‖P *ᵥ w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ0]
      _ ≤ γ * ‖w‖ := mul_le_mul_of_nonneg_left (norm_mulVec_le_of_mem_rowStochastic hP w) hγ0
  have h0 : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
  exact norm_eq_zero.mp h0

private lemma mul_inv_one_sub_smul {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (1 - γ • P) * (1 - γ • P)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    (Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_one_sub_smul_of_mem_rowStochastic hP hγ0 hγ1))

private lemma inv_mul_one_sub_smul {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (1 - γ • P)⁻¹ * (1 - γ • P) = 1 :=
  Matrix.nonsing_inv_mul _
    (Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_one_sub_smul_of_mem_rowStochastic hP hγ0 hγ1))

/-- Summability of the Neumann series `∑' k, γ^k • (P^k *ᵥ w)` in the $\ell_\infty$ norm. -/
theorem summable_neumann_mulVec {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (w : S → ℝ) :
    Summable (fun k : ℕ ↦ (γ ^ k) • (P ^ k *ᵥ w)) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ γ ^ k * ‖w‖) ?_ ?_
  · exact (summable_geometric_of_lt_one hγ0 hγ1).mul_right ‖w‖
  · intro k
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hγ0 k)]
    exact mul_le_mul_of_nonneg_left
      (norm_mulVec_le_of_mem_rowStochastic (pow_mem hP k) w) (pow_nonneg hγ0 k)

/-- Neumann series expansion: `(1 - γ • P)⁻¹ *ᵥ w = ∑' k, γ^k • (P^k *ᵥ w)`. -/
theorem inv_one_sub_smul_mulVec_eq_tsum {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (w : S → ℝ) :
    (1 - γ • P)⁻¹ *ᵥ w = ∑' k : ℕ, (γ ^ k) • (P ^ k *ᵥ w) := by
  set u : S → ℝ := ∑' k : ℕ, (γ ^ k) • (P ^ k *ᵥ w) with hu_def
  have hsum : Summable (fun k : ℕ ↦ (γ ^ k) • (P ^ k *ᵥ w)) :=
    summable_neumann_mulVec hP hγ0 hγ1 w
  -- Verify (1 - γ • P) *ᵥ u = w
  have hlin : (1 - γ • P) *ᵥ u = w := by
    have hmul : γ • (P *ᵥ u) = ∑' k : ℕ, (γ ^ (k + 1)) • (P ^ (k + 1) *ᵥ w) := by
      have hcomm :
          P *ᵥ u = ∑' k : ℕ, P *ᵥ ((γ ^ k) • (P ^ k *ᵥ w)) := by
        let L : (S → ℝ) →L[ℝ] (S → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin P)
        exact L.map_tsum hsum
      have hsmul :
          γ • (∑' k : ℕ, P *ᵥ ((γ ^ k) • (P ^ k *ᵥ w))) =
            ∑' k : ℕ, γ • (P *ᵥ ((γ ^ k) • (P ^ k *ᵥ w))) := by
        let S_map : (S → ℝ) →L[ℝ] (S → ℝ) :=
          LinearMap.toContinuousLinearMap (γ • LinearMap.id)
        have hsumP : Summable (fun k : ℕ ↦ P *ᵥ ((γ ^ k) • (P ^ k *ᵥ w))) := by
          let L : (S → ℝ) →L[ℝ] (S → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin P)
          exact L.summable hsum
        exact S_map.map_tsum hsumP
      rw [hcomm, hsmul]
      refine tsum_congr fun k ↦ ?_
      rw [Matrix.mulVec_smul, smul_smul, pow_succ', Matrix.mulVec_mulVec, pow_succ']
    have hsplit : u = (γ ^ 0) • (P ^ 0 *ᵥ w) + ∑' k : ℕ, (γ ^ (k + 1)) • (P ^ (k + 1) *ᵥ w) :=
      hsum.tsum_eq_zero_add
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hmul]
    rw [hsplit]
    simp only [pow_zero, one_smul, Matrix.one_mulVec, add_sub_cancel_right]
  calc
    (1 - γ • P)⁻¹ *ᵥ w = (1 - γ • P)⁻¹ *ᵥ ((1 - γ • P) *ᵥ u) := by rw [hlin]
    _ = ((1 - γ • P)⁻¹ * (1 - γ • P)) *ᵥ u := Matrix.mulVec_mulVec _ _ _
    _ = (1 : Matrix S S ℝ) *ᵥ u := by rw [inv_mul_one_sub_smul hP hγ0 hγ1]
    _ = u := Matrix.one_mulVec u

/-- If `w` is entrywise nonnegative, then `(1 - γ • P)⁻¹ *ᵥ w` is entrywise nonnegative. -/
theorem inv_one_sub_smul_mulVec_nonneg {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (s : S) :
    0 ≤ ((1 - γ • P)⁻¹ *ᵥ w) s := by
  rw [inv_one_sub_smul_mulVec_eq_tsum hP hγ0 hγ1 w]
  have hsum := summable_neumann_mulVec hP hγ0 hγ1 w
  have heval : (∑' k : ℕ, (γ ^ k) • (P ^ k *ᵥ w)) s =
      ∑' k : ℕ, ((γ ^ k) • (P ^ k *ᵥ w)) s := by
    let ev : (S → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj s
    exact ev.map_tsum hsum
  rw [heval]
  refine tsum_nonneg fun k ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (pow_nonneg hγ0 k)
    (Matrix.nonneg_mulVec_of_mem_rowStochastic (pow_mem hP k) hw s)

/-- Entrywise nonnegativity of `(1 - γ • P)⁻¹`. -/
theorem inv_one_sub_smul_nonneg {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s t : S) :
    0 ≤ (1 - γ • P)⁻¹ s t := by
  have h := inv_one_sub_smul_mulVec_nonneg hP hγ0 hγ1
    (w := Pi.single t (1 : ℝ)) (fun u ↦ by
      by_cases hu : u = t
      · subst hu; simp
      · simp [Pi.single_eq_of_ne hu]) s
  simpa [Matrix.mulVec_single, Matrix.col_apply] using h

/-- Row-sum identity: `(1 - γ • P)⁻¹ *ᵥ 1 = (1 - γ)⁻¹ • 1`. -/
theorem inv_one_sub_smul_mulVec_one {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (1 - γ • P)⁻¹ *ᵥ (1 : S → ℝ) = (1 - γ)⁻¹ • (1 : S → ℝ) := by
  have h1 : (1 - γ • P) *ᵥ ((1 - γ)⁻¹ • (1 : S → ℝ)) = (1 : S → ℝ) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
      Matrix.one_vecMul_of_mem_rowStochastic hP, smul_smul, ← sub_smul]
    have hne : (1 - γ : ℝ) ≠ 0 := by linarith
    have : (1 - γ)⁻¹ - γ * (1 - γ)⁻¹ = 1 := by field_simp
    rw [this, one_smul]
  calc
    (1 - γ • P)⁻¹ *ᵥ (1 : S → ℝ)
        = (1 - γ • P)⁻¹ *ᵥ ((1 - γ • P) *ᵥ ((1 - γ)⁻¹ • (1 : S → ℝ))) := by rw [h1]
    _ = ((1 - γ • P)⁻¹ * (1 - γ • P)) *ᵥ ((1 - γ)⁻¹ • (1 : S → ℝ)) :=
          Matrix.mulVec_mulVec _ _ _
    _ = (1 - γ)⁻¹ • (1 : S → ℝ) := by
          rw [inv_mul_one_sub_smul hP hγ0 hγ1, Matrix.one_mulVec]

/-- $\ell_\infty$ operator norm bound: `‖(1 - γ • P)⁻¹ *ᵥ w‖ ≤ (1 - γ)⁻¹ * ‖w‖`. -/
theorem norm_inv_one_sub_smul_mulVec_le {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (w : S → ℝ) :
    ‖(1 - γ • P)⁻¹ *ᵥ w‖ ≤ (1 - γ)⁻¹ * ‖w‖ := by
  rw [inv_one_sub_smul_mulVec_eq_tsum hP hγ0 hγ1 w]
  have hsum := summable_neumann_mulVec hP hγ0 hγ1 w
  have hgeom : Summable (fun k : ℕ ↦ γ ^ k * ‖w‖) :=
    (summable_geometric_of_lt_one hγ0 hγ1).mul_right ‖w‖
  calc
    ‖∑' k : ℕ, (γ ^ k) • (P ^ k *ᵥ w)‖
        ≤ ∑' k : ℕ, ‖(γ ^ k) • (P ^ k *ᵥ w)‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' k : ℕ, γ ^ k * ‖w‖ := by
          refine Summable.tsum_le_tsum (fun k ↦ ?_) hsum.norm hgeom
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hγ0 k)]
          exact mul_le_mul_of_nonneg_left
            (norm_mulVec_le_of_mem_rowStochastic (pow_mem hP k) w) (pow_nonneg hγ0 k)
    _ = (∑' k : ℕ, γ ^ k) * ‖w‖ := tsum_mul_right
    _ = (1 - γ)⁻¹ * ‖w‖ := by rw [tsum_geometric_of_lt_one hγ0 hγ1]

/-- Entrywise upper bound when `w ≤ C` (without requiring a lower bound on `w`). -/
theorem inv_one_sub_smul_mulVec_le_of_le {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {w : S → ℝ} {C : ℝ} (hw : ∀ s, w s ≤ C) (s : S) :
    ((1 - γ • P)⁻¹ *ᵥ w) s ≤ (1 - γ)⁻¹ * C := by
  have hdiff : ∀ t, 0 ≤ C - w t := fun t ↦ sub_nonneg.mpr (hw t)
  have hnn := inv_one_sub_smul_mulVec_nonneg hP hγ0 hγ1 hdiff s
  have hconst : ((1 - γ • P)⁻¹ *ᵥ (fun _ ↦ C)) s = (1 - γ)⁻¹ * C := by
    have hfun : (fun _ : S ↦ C) = C • (1 : S → ℝ) := by ext; simp
    rw [hfun, Matrix.mulVec_smul, inv_one_sub_smul_mulVec_one hP hγ0 hγ1]
    simp [smul_eq_mul, mul_comm]
  have hsub : ((1 - γ • P)⁻¹ *ᵥ (fun t ↦ C - w t)) s =
      ((1 - γ • P)⁻¹ *ᵥ (fun _ ↦ C)) s - ((1 - γ • P)⁻¹ *ᵥ w) s := by
    have : (fun t ↦ C - w t) = (fun _ ↦ C) - w := rfl
    rw [this, Matrix.mulVec_sub, Pi.sub_apply]
  linarith

/-- Bellman fixed-point equation for `mcValue`: `v = c + γ • (P *ᵥ v)`. -/
theorem mcValue_eq_mcBellman {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (c : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    mcValue P c γ = mcBellman P c γ (mcValue P c γ) := by
  have hmul : (1 - γ • P) *ᵥ mcValue P c γ = c := by
    dsimp [mcValue]
    rw [Matrix.mulVec_mulVec, mul_inv_one_sub_smul hP hγ0 hγ1, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hmul
  dsimp [mcBellman]
  ext s
  have hs := congr_fun hmul s
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs ⊢
  linarith

/-- Uniqueness of the linear Bellman fixed point. -/
theorem eq_mcValue_of_eq_mcBellman {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (c : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {v : S → ℝ}
    (hv : v = mcBellman P c γ v) :
    v = mcValue P c γ := by
  have h1 : (1 - γ • P) *ᵥ v = c := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    dsimp [mcBellman] at hv
    ext s
    have hs := congr_fun hv s
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs ⊢
    linarith
  calc
    v = (1 : Matrix S S ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
    _ = ((1 - γ • P)⁻¹ * (1 - γ • P)) *ᵥ v := by rw [inv_mul_one_sub_smul hP hγ0 hγ1]
    _ = (1 - γ • P)⁻¹ *ᵥ ((1 - γ • P) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = mcValue P c γ := by rw [h1]; rfl

/-- Monotonicity of the linear Bellman inequality: `u ≤ c + γ P u` implies `u ≤ v_M`. -/
theorem le_mcValue_of_le_mcBellman {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (c : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {u : S → ℝ}
    (hu : ∀ s, u s ≤ mcBellman P c γ u s) (s : S) :
    u s ≤ mcValue P c γ s := by
  have hdiff : ∀ t, 0 ≤ ((1 - γ • P) *ᵥ (mcValue P c γ - u)) t := by
    intro t
    rw [Matrix.mulVec_sub, Pi.sub_apply]
    have hval : ((1 - γ • P) *ᵥ mcValue P c γ) t = c t := by
      dsimp [mcValue]
      rw [Matrix.mulVec_mulVec, mul_inv_one_sub_smul hP hγ0 hγ1, Matrix.one_mulVec]
    rw [hval, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply]
    have ht := hu t
    dsimp [mcBellman] at ht
    simp only [Pi.smul_apply, smul_eq_mul] at ht ⊢
    linarith
  have hnn := inv_one_sub_smul_mulVec_nonneg hP hγ0 hγ1 hdiff s
  rw [Matrix.mulVec_mulVec, inv_mul_one_sub_smul hP hγ0 hγ1, Matrix.one_mulVec,
    Pi.sub_apply] at hnn
  linarith

/-- Dual monotonicity: `c + γ P u ≤ u` implies `v_M ≤ u`. -/
theorem mcValue_le_of_mcBellman_le {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (c : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {u : S → ℝ}
    (hu : ∀ s, mcBellman P c γ u s ≤ u s) (s : S) :
    mcValue P c γ s ≤ u s := by
  have hdiff : ∀ t, 0 ≤ ((1 - γ • P) *ᵥ (u - mcValue P c γ)) t := by
    intro t
    rw [Matrix.mulVec_sub, Pi.sub_apply]
    have hval : ((1 - γ • P) *ᵥ mcValue P c γ) t = c t := by
      dsimp [mcValue]
      rw [Matrix.mulVec_mulVec, mul_inv_one_sub_smul hP hγ0 hγ1, Matrix.one_mulVec]
    rw [hval, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply]
    have ht := hu t
    dsimp [mcBellman] at ht
    simp only [Pi.smul_apply, smul_eq_mul] at ht ⊢
    linarith
  have hnn := inv_one_sub_smul_mulVec_nonneg hP hγ0 hγ1 hdiff s
  rw [Matrix.mulVec_mulVec, inv_mul_one_sub_smul hP hγ0 hγ1, Matrix.one_mulVec,
    Pi.sub_apply] at hnn
  linarith

/-- Resolvent difference identity for two Markov chains with the same cost vector `c`:
`v₁ - v₂ = (I - γ P₂)⁻¹ (γ (P₁ - P₂) v₁)`. -/
theorem mcValue_sub_mcValue {P₁ P₂ : Matrix S S ℝ}
    (hP₁ : P₁ ∈ Matrix.rowStochastic ℝ S) (hP₂ : P₂ ∈ Matrix.rowStochastic ℝ S)
    (c : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    mcValue P₁ c γ - mcValue P₂ c γ =
      (1 - γ • P₂)⁻¹ *ᵥ (γ • ((P₁ - P₂) *ᵥ mcValue P₁ c γ)) := by
  set v₁ := mcValue P₁ c γ with hv₁_def
  set v₂ := mcValue P₂ c γ with hv₂_def
  have h1 : (1 - γ • P₁) *ᵥ v₁ = c := by
    dsimp [v₁, mcValue]
    rw [Matrix.mulVec_mulVec, mul_inv_one_sub_smul hP₁ hγ0 hγ1, Matrix.one_mulVec]
  have h2 : (1 - γ • P₂) *ᵥ v₂ = c := by
    dsimp [v₂, mcValue]
    rw [Matrix.mulVec_mulVec, mul_inv_one_sub_smul hP₂ hγ0 hγ1, Matrix.one_mulVec]
  have hdiff : (1 - γ • P₂) *ᵥ (v₁ - v₂) = γ • ((P₁ - P₂) *ᵥ v₁) := by
    rw [Matrix.mulVec_sub, h2, ← h1]
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, smul_sub]
    ext s
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  calc
    v₁ - v₂ = (1 : Matrix S S ℝ) *ᵥ (v₁ - v₂) := (Matrix.one_mulVec _).symm
    _ = ((1 - γ • P₂)⁻¹ * (1 - γ • P₂)) *ᵥ (v₁ - v₂) := by rw [inv_mul_one_sub_smul hP₂ hγ0 hγ1]
    _ = (1 - γ • P₂)⁻¹ *ᵥ ((1 - γ • P₂) *ᵥ (v₁ - v₂)) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (1 - γ • P₂)⁻¹ *ᵥ (γ • ((P₁ - P₂) *ᵥ v₁)) := by rw [hdiff]

/-- Cramer's rule representation of `mcValue`: `mcValue P c γ s` equals
`det((1 - γ • P).updateCol s c) / det(1 - γ • P)` (yielding polynomial bit-size bounds for
rational inputs). -/
theorem mcValue_eq_cramer {P : Matrix S S ℝ} (hP : P ∈ Matrix.rowStochastic ℝ S)
    (c : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) :
    mcValue P c γ s = ((1 - γ • P).updateCol s c).det / (1 - γ • P).det := by
  have hdet : (1 - γ • P).det ≠ 0 := by
    have hu := Matrix.isUnit_iff_isUnit_det _ |>.mp
      (isUnit_one_sub_smul_of_mem_rowStochastic hP hγ0 hγ1)
    exact IsUnit.ne_zero hu
  have hcramer := Matrix.cramer_apply (1 - γ • P) c s
  have hmul : (1 - γ • P).det • mcValue P c γ = (1 - γ • P).cramer c := by
    have hmc := Matrix.mulVec_cramer (1 - γ • P) c
    calc
      (1 - γ • P).det • mcValue P c γ
          = (1 - γ • P)⁻¹ *ᵥ ((1 - γ • P).det • c) := by
            rw [Matrix.mulVec_smul]; rfl
      _ = (1 - γ • P)⁻¹ *ᵥ ((1 - γ • P) *ᵥ (1 - γ • P).cramer c) := by rw [hmc]
      _ = ((1 - γ • P)⁻¹ * (1 - γ • P)) *ᵥ (1 - γ • P).cramer c := Matrix.mulVec_mulVec _ _ _
      _ = (1 - γ • P).cramer c := by
            rw [inv_mul_one_sub_smul hP hγ0 hγ1, Matrix.one_mulVec]
  have hs := congr_fun hmul s
  simp only [Pi.smul_apply, smul_eq_mul] at hs
  rw [eq_div_iff hdet, mul_comm, hs, hcramer]

end Papers.arxiv_2601_23229
