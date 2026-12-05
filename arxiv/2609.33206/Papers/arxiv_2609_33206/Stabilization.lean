module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Michael W. Mahoney, Sen Na, "An
   Adaptive, Parallel, and Inexact Newton Method for Large-scale Nonlinear Optimal Control",
   arXiv:2609.33206, https://arxiv.org/abs/2609.33206. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33206.DescentCondition
public import Papers.arxiv_2609_33206.DirectionErrorAndAccuracyLoop

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Achievability and Stabilization of Adaptive Parameters (Corollary 1 and Lemma 4)

Formalizes Corollary 1 (`corr:achievability`, finite achievability of both global accuracy and
global descent conditions) and Lemma 4 (`lem:stability`, finite-iteration stabilization of all
global and local adaptive parameters) of Luke Bhan, Michael W. Mahoney, and Sen Na, *An Adaptive,
Parallel, and Inexact Newton Method for Large-scale Nonlinear Optimal Control* (`arXiv:2609.33206`),
proved under standard Lean axioms.

## Main declarations

- `descentLoopMaxFails`, `descentLoopMaxFails_def`, `descentLoopTrace_numDescentFails_le`
- `corollary_achievability_with_solver`, `corollary_achievability`
- `AOTDExecution.η₁In_pos`, `AOTDExecution.η₁_pos`, `AOTDExecution.η₂In_pos`,
  `AOTDExecution.η₂_pos`, `AOTDExecution.εIn_nonneg`, `AOTDExecution.ε_nonneg`,
  `AOTDExecution.εIn_pos`, `AOTDExecution.ε_pos`, `AOTDExecution.εLocIn_pos`,
  `AOTDExecution.εLoc_pos`, `AOTDExecution.η₁_le_succ`, `AOTDExecution.η₁_mono`,
  `AOTDExecution.η₂_succ_le`, `AOTDExecution.η₂_antitone`, `AOTDExecution.η₂_le_init`,
  `AOTDExecution.η₂_ge_stabilized`, `AOTDExecution.ε_succ_le`, `AOTDExecution.ε_antitone`,
  `AOTDExecution.εLoc_succ_le`, `AOTDExecution.εLoc_antitone`, `AOTDExecution.bLoc_le_succ`,
  `AOTDExecution.bLoc_mono`, `AOTDExecution.ε_le_epsMax`, `AOTDExecution.ε_lt_one`
- `lemma_parameter_stabilization`
-/

public section

open scoped InnerProductSpace Matrix.Norms.L2Operator BigOperators

namespace Papers.arxiv_2609_33206

/-! ### 1. Private Scalar and Trace Helpers -/

section PrivateHelpers

variable {N M n_x n_u : ℕ} [NeZero n_x]
variable {ocp : NonlinearOCP N n_x n_u} {P : HorizonPartition N M} {hM : 0 < M}
variable {T : AOTDTuning} {γ_RH : ℝ} {B : StageHessianBlocks N n_x n_u}
variable {w : EuclideanSpace ℝ (KKTIdx N n_x n_u)}

private lemma div_pow_le_of_ceil_log_le {a b ν : ℝ} {k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hν : 1 < ν)
    (hk : Nat.ceil (Real.log (a / b) / Real.log ν) ≤ k) :
    a / ν ^ k ≤ b := by
  have hνpos : 0 < ν := lt_trans zero_lt_one hν
  have h1 : Real.log (a / b) ≤ (k : ℝ) * Real.log ν :=
    (div_le_iff₀ (Real.log_pos hν)).mp (le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hk))
  have h2 : Real.exp (Real.log (a / b)) ≤ Real.exp ((k : ℝ) * Real.log ν) :=
    Real.exp_le_exp.mpr h1
  rw [Real.exp_log (div_pos ha hb), Real.exp_nat_mul, Real.exp_log hνpos] at h2
  have h3 : a ≤ ν ^ k * b := (div_le_iff₀ hb).mp h2
  exact (div_le_iff₀ (pow_pos hνpos k)).mpr (by linarith)

private lemma eventually_zero_of_sum_bdd (f : ℕ → ℕ) (B : ℕ)
    (hB : ∀ n, ∑ t ∈ Finset.range n, f t ≤ B) :
    ∃ n₀ : ℕ, ∀ t ≥ n₀, f t = 0 := by
  classical
  have hEx : ∃ m : ℕ, ∀ n, ∑ t ∈ Finset.range n, f t ≤ m := ⟨B, hB⟩
  set M := Nat.find hEx
  have hM_ub : ∀ n, ∑ t ∈ Finset.range n, f t ≤ M := Nat.find_spec hEx
  by_cases hM0 : M = 0
  · refine ⟨0, fun t _ ↦ ?_⟩
    have hle : f t ≤ ∑ k ∈ Finset.range (t + 1), f k := by rw [Finset.sum_range_succ]; omega
    have h0 := hM_ub (t + 1); omega
  · have hnot : ¬ ∀ n, ∑ t ∈ Finset.range n, f t ≤ M - 1 :=
      Nat.find_min hEx (Nat.sub_lt (Nat.pos_of_ne_zero hM0) zero_lt_one)
    push Not at hnot
    obtain ⟨n₀, hn₀⟩ := hnot
    have heq : ∑ t ∈ Finset.range n₀, f t = M := le_antisymm (hM_ub n₀) (by omega)
    refine ⟨n₀, fun t ht ↦ ?_⟩
    have hmono : ∑ k ∈ Finset.range n₀, f k ≤ ∑ k ∈ Finset.range t, f k :=
      Finset.sum_le_sum_of_subset (Finset.range_mono ht)
    have hsucc : ∑ k ∈ Finset.range (t + 1), f k = (∑ k ∈ Finset.range t, f k) + f t :=
      Finset.sum_range_succ f t
    have hub := hM_ub (t + 1); omega

private lemma epsMax_nonneg
    (Hhat : Matrix (PrimalIdx N n_x n_u) (PrimalIdx N n_x n_u) ℝ)
    (G : Matrix (DualIdx N n_x) (PrimalIdx N n_x n_u) ℝ)
    {γ β η₁ η₂ : ℝ} (hβ : β < 1 / 2) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    0 ≤ epsMax Hhat G γ β η₁ η₂ := by
  rw [epsMax_def]
  exact div_nonneg (mul_nonneg (by linarith) hη₂.le) (mul_nonneg (by linarith) (sq_nonneg _))

private lemma capGlobalTol_nonneg {ε ε_max ν : ℝ} (hε : 0 ≤ ε) (hε_max : 0 ≤ ε_max)
    (hν : 1 < ν) : 0 ≤ capGlobalTol ε ε_max ν := by
  rw [capGlobalTol_def]
  split_ifs
  · exact div_nonneg hε_max (lt_trans zero_lt_one hν).le
  · exact hε

private lemma accuracyLoopTrace_invariants {ε : ℝ} {εLocIn : Fin M → ℝ} {bLocIn : Fin M → ℕ}
    (tr : AccuracyLoopTrace ocp P hM T γ_RH B w ε εLocIn bLocIn)
    (hε₀ : ∀ i, 0 < εLocIn i) :
    ∀ (k : Fin (tr.numFails + 1)) (i : Fin M),
      0 < tr.εLoc k i ∧
      tr.εLoc k i ≤ Real.exp (-T.ϱ_ε / Real.sqrt M) ^ k.val * εLocIn i ∧
      tr.εLoc k i ≤ εLocIn i ∧
      bLocIn i + k.val ≤ tr.bLoc k i := by
  suffices h : ∀ (j : ℕ) (hj : j ≤ tr.numFails) (i : Fin M),
      0 < tr.εLoc ⟨j, Nat.lt_succ_of_le hj⟩ i ∧
      tr.εLoc ⟨j, Nat.lt_succ_of_le hj⟩ i ≤ Real.exp (-T.ϱ_ε / Real.sqrt M) ^ j * εLocIn i ∧
      tr.εLoc ⟨j, Nat.lt_succ_of_le hj⟩ i ≤ εLocIn i ∧
      bLocIn i + j ≤ tr.bLoc ⟨j, Nat.lt_succ_of_le hj⟩ i by
    intro k i; exact h k.val (Nat.le_of_lt_succ k.isLt) i
  intro j; induction j with
  | zero =>
    intro _ i
    have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩ : Fin (tr.numFails + 1)) = 0 := rfl
    rw [h0, tr.εLoc_zero, tr.bLoc_zero, pow_zero, one_mul, add_zero]
    exact ⟨hε₀ i, le_rfl, le_rfl, le_rfl⟩
  | succ j ih =>
    intro hj i
    obtain ⟨hpos, hε_le, hε_self, hb_ge⟩ := ih (Nat.le_of_succ_le hj) i
    let jf : Fin tr.numFails := ⟨j, hj⟩
    have hsucc : (⟨j + 1, Nat.lt_succ_of_le hj⟩ : Fin (tr.numFails + 1)) = jf.succ := rfl
    have hcast : (⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ : Fin (tr.numFails + 1)) =
        jf.castSucc := rfl
    rw [hcast] at hpos hε_le hε_self hb_ge
    rw [hsucc, tr.εLoc_step jf i, tr.bLoc_step jf i]
    refine ⟨updateLocalTol_pos P T.ϱ_ε hpos i _, ?_,
      (updateLocalTol_le_self P T.ϱ_ε_pos hpos.le i _).trans hε_self, ?_⟩
    · exact ((updateLocalTol_le P T.ϱ_ε_pos hpos.le i _).trans
        (mul_le_mul_of_nonneg_left hε_le (Real.exp_pos _).le)).trans_eq
        (by rw [pow_succ', mul_assoc])
    · have := updateLocalOverlap_ge_succ P T.ϱ_b i
        (globalResidual (blockDiagHessian B) (ocp.constraintJac (kktPrimal w)) (ocp.gradL w)
          (composeDirections P hM (tr.bLoc jf.castSucc) (tr.dLoc jf.castSucc)))
        (tr.bLoc jf.castSucc i)
      omega

private lemma descentLoopTrace_param_invariants {η₁In η₂In εIn : ℝ}
    {εLocIn : Fin M → ℝ} {bLocIn : Fin M → ℕ}
    (tr : DescentLoopTrace ocp P hM T γ_RH B w η₁In η₂In εIn εLocIn bLocIn)
    (hη₁ : 0 < η₁In) (hη₂ : 0 < η₂In) (hε : 0 ≤ εIn) :
    ∀ j : Fin (tr.numDescentFails + 1),
      tr.η₁ j = η₁In * (T.ν ^ 2) ^ j.val ∧
      tr.η₂ j = η₂In / T.ν ^ j.val ∧
      0 < tr.η₁ j ∧ 0 < tr.η₂ j ∧ 0 ≤ tr.ε j ∧ tr.ε j ≤ εIn ∧
      tr.η₁ j * tr.η₂ j = T.ν ^ j.val * (η₁In * η₂In) ∧
      tr.ε j * tr.η₁ j / tr.η₂ j ≤ (εIn * η₁In / η₂In) / T.ν ^ j.val := by
  have hνpos : 0 < T.ν := lt_trans zero_lt_one T.one_lt_ν
  suffices h : ∀ (k : ℕ) (hk : k ≤ tr.numDescentFails),
      tr.η₁ ⟨k, Nat.lt_succ_of_le hk⟩ = η₁In * (T.ν ^ 2) ^ k ∧
      tr.η₂ ⟨k, Nat.lt_succ_of_le hk⟩ = η₂In / T.ν ^ k ∧
      0 < tr.η₁ ⟨k, Nat.lt_succ_of_le hk⟩ ∧ 0 < tr.η₂ ⟨k, Nat.lt_succ_of_le hk⟩ ∧
      0 ≤ tr.ε ⟨k, Nat.lt_succ_of_le hk⟩ ∧ tr.ε ⟨k, Nat.lt_succ_of_le hk⟩ ≤ εIn ∧
      tr.η₁ ⟨k, Nat.lt_succ_of_le hk⟩ * tr.η₂ ⟨k, Nat.lt_succ_of_le hk⟩ =
        T.ν ^ k * (η₁In * η₂In) ∧
      tr.ε ⟨k, Nat.lt_succ_of_le hk⟩ * tr.η₁ ⟨k, Nat.lt_succ_of_le hk⟩ /
        tr.η₂ ⟨k, Nat.lt_succ_of_le hk⟩ ≤ (εIn * η₁In / η₂In) / T.ν ^ k by
    intro j; exact h j.val (Nat.le_of_lt_succ j.isLt)
  intro k; induction k with
  | zero =>
    intro _
    have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩ : Fin (tr.numDescentFails + 1)) = 0 := rfl
    rw [h0, tr.η₁_zero, tr.η₂_zero, tr.ε_zero, pow_zero, pow_zero, mul_one, div_one, one_mul,
      div_one]
    exact ⟨rfl, rfl, hη₁, hη₂, hε, le_rfl, rfl, le_rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h1p, h2p, hεnn, hεle, hprod, hrat⟩ := ih (Nat.le_of_succ_le hk)
    let kf : Fin tr.numDescentFails := ⟨k, hk⟩
    have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (tr.numDescentFails + 1)) = kf.succ := rfl
    have hcast : (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ : Fin (tr.numDescentFails + 1)) =
        kf.castSucc := rfl
    rw [hcast] at h1 h2 h1p h2p hεnn hεle hprod hrat
    have hη₁' : tr.η₁ kf.succ = η₁In * (T.ν ^ 2) ^ (k + 1) := by
      rw [tr.η₁_step kf, h1, mul_assoc, ← pow_succ]
    have hη₂' : tr.η₂ kf.succ = η₂In / T.ν ^ (k + 1) := by
      rw [tr.η₂_step kf, h2, div_div, ← pow_succ]
    have h1p' : 0 < tr.η₁ kf.succ := by rw [hη₁']; positivity
    have h2p' : 0 < tr.η₂ kf.succ := by rw [hη₂']; positivity
    have hεnn' : 0 ≤ tr.ε kf.succ := by
      rw [tr.ε_step kf]
      exact le_min (epsMax_nonneg _ _ T.β_lt_half h1p' h2p') (div_nonneg hεnn (by positivity))
    have hε_div : tr.ε kf.succ ≤ tr.ε kf.castSucc / T.ν ^ 4 := by
      rw [tr.ε_step kf]; exact min_le_right _ _
    have hεle' : tr.ε kf.succ ≤ εIn :=
      hε_div.trans ((div_le_self hεnn (one_le_pow₀ T.one_lt_ν.le)).trans hεle)
    have hprod' : tr.η₁ kf.succ * tr.η₂ kf.succ = T.ν ^ (k + 1) * (η₁In * η₂In) := by
      rw [tr.η₁_step kf, tr.η₂_step kf]
      have halg : tr.η₁ kf.castSucc * T.ν ^ 2 * (tr.η₂ kf.castSucc / T.ν) =
          T.ν * (tr.η₁ kf.castSucc * tr.η₂ kf.castSucc) := by field_simp
      rw [halg, hprod, ← mul_assoc, ← pow_succ']
    have hrat' : tr.ε kf.succ * tr.η₁ kf.succ / tr.η₂ kf.succ ≤
        (εIn * η₁In / η₂In) / T.ν ^ (k + 1) := by
      have hstep : tr.ε kf.succ * tr.η₁ kf.succ / tr.η₂ kf.succ ≤
          (tr.ε kf.castSucc / T.ν ^ 4) * tr.η₁ kf.succ / tr.η₂ kf.succ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hε_div h1p'.le) h2p'.le
      have halg : (tr.ε kf.castSucc / T.ν ^ 4) * tr.η₁ kf.succ / tr.η₂ kf.succ =
          (tr.ε kf.castSucc * tr.η₁ kf.castSucc / tr.η₂ kf.castSucc) / T.ν := by
        rw [tr.η₁_step kf, tr.η₂_step kf]; field_simp
      exact (hstep.trans_eq halg).trans ((div_le_div_of_nonneg_right hrat hνpos.le).trans_eq
        (by rw [div_div, ← pow_succ]))
    simpa only [hsucc] using ⟨hη₁', hη₂', h1p', h2p', hεnn', hεle', hprod', hrat'⟩

private lemma descentLoopTrace_ε_pos {η₁In η₂In εIn : ℝ}
    {εLocIn : Fin M → ℝ} {bLocIn : Fin M → ℕ}
    (tr : DescentLoopTrace ocp P hM T γ_RH B w η₁In η₂In εIn εLocIn bLocIn)
    (hγRH : 0 < γ_RH) (hσ : 0 < (ocp.constraintJac (kktPrimal w)).minRowSingularValue)
    (hη₁ : 0 < η₁In) (hη₂ : 0 < η₂In) (hε : 0 < εIn) :
    ∀ j : Fin (tr.numDescentFails + 1), 0 < tr.ε j := by
  have hνpos : 0 < T.ν := lt_trans zero_lt_one T.one_lt_ν
  have hinv := descentLoopTrace_param_invariants tr hη₁ hη₂ hε.le
  suffices h : ∀ (k : ℕ) (hk : k ≤ tr.numDescentFails),
      0 < tr.ε ⟨k, Nat.lt_succ_of_le hk⟩ by
    intro j; exact h j.val (Nat.le_of_lt_succ j.isLt)
  intro k; induction k with
  | zero =>
    intro _
    have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩ : Fin (tr.numDescentFails + 1)) = 0 := rfl
    rw [h0, tr.ε_zero]; exact hε
  | succ k ih =>
    intro hk
    let kf : Fin tr.numDescentFails := ⟨k, hk⟩
    have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (tr.numDescentFails + 1)) = kf.succ := rfl
    have hcast : (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ : Fin (tr.numDescentFails + 1)) =
        kf.castSucc := rfl
    have hprev : 0 < tr.ε kf.castSucc := by rw [← hcast]; exact ih (Nat.le_of_succ_le hk)
    rw [hsucc, tr.ε_step kf]
    exact lt_min (epsMax_pos _ _ hγRH hσ T.β_lt_half (hinv kf.succ).2.2.1 (hinv kf.succ).2.2.2.1)
      (div_pos hprev (by positivity))

private lemma descentLoopTrace_ε_le_epsMax {η₁In η₂In εIn : ℝ}
    {εLocIn : Fin M → ℝ} {bLocIn : Fin M → ℕ}
    (tr : DescentLoopTrace ocp P hM T γ_RH B w η₁In η₂In εIn εLocIn bLocIn)
    (hcap : εIn ≤ epsMax (blockDiagHessian B) (ocp.constraintJac (kktPrimal w))
      γ_RH T.β η₁In η₂In) :
    ∀ j : Fin (tr.numDescentFails + 1),
      tr.ε j ≤ epsMax (blockDiagHessian B) (ocp.constraintJac (kktPrimal w))
        γ_RH T.β (tr.η₁ j) (tr.η₂ j) := by
  intro j
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · rw [tr.ε_zero, tr.η₁_zero, tr.η₂_zero]; exact hcap
  · rw [tr.ε_step k]; exact min_le_left _ _

private lemma descentLoopTrace_local_invariants {η₁In η₂In εIn : ℝ}
    {εLocIn : Fin M → ℝ} {bLocIn : Fin M → ℕ}
    (tr : DescentLoopTrace ocp P hM T γ_RH B w η₁In η₂In εIn εLocIn bLocIn)
    (hε₀ : ∀ i, 0 < εLocIn i) :
    ∀ (j : Fin (tr.numDescentFails + 1)) (i : Fin M),
      0 < (tr.inner j).εLoc (Fin.last (tr.inner j).numFails) i ∧
      (tr.inner j).εLoc (Fin.last (tr.inner j).numFails) i ≤ εLocIn i ∧
      bLocIn i ≤ (tr.inner j).bLoc (Fin.last (tr.inner j).numFails) i := by
  suffices h : ∀ (k : ℕ) (hk : k ≤ tr.numDescentFails) (i : Fin M),
      let kf : Fin (tr.numDescentFails + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
      0 < (tr.inner kf).εLoc (Fin.last (tr.inner kf).numFails) i ∧
      (tr.inner kf).εLoc (Fin.last (tr.inner kf).numFails) i ≤ εLocIn i ∧
      bLocIn i ≤ (tr.inner kf).bLoc (Fin.last (tr.inner kf).numFails) i by
    intro j i; exact h j.val (Nat.le_of_lt_succ j.isLt) i
  intro k; induction k with
  | zero =>
    intro _ i
    change 0 < (tr.inner 0).εLoc (Fin.last (tr.inner 0).numFails) i ∧
      (tr.inner 0).εLoc (Fin.last (tr.inner 0).numFails) i ≤ εLocIn i ∧
      bLocIn i ≤ (tr.inner 0).bLoc (Fin.last (tr.inner 0).numFails) i
    have hεS : ∀ i', 0 < tr.εLocStart 0 i' := by rw [tr.εLocStart_zero]; exact hε₀
    have hacc := accuracyLoopTrace_invariants (tr.inner 0) hεS (Fin.last (tr.inner 0).numFails) i
    refine ⟨hacc.1, hacc.2.2.1.trans_eq (congrFun tr.εLocStart_zero i), ?_⟩
    have hb := hacc.2.2.2; rw [congrFun tr.bLocStart_zero i] at hb; omega
  | succ k ih =>
    intro hk i
    let kf : Fin tr.numDescentFails := ⟨k, hk⟩
    change 0 < (tr.inner kf.succ).εLoc (Fin.last (tr.inner kf.succ).numFails) i ∧
      (tr.inner kf.succ).εLoc (Fin.last (tr.inner kf.succ).numFails) i ≤ εLocIn i ∧
      bLocIn i ≤ (tr.inner kf.succ).bLoc (Fin.last (tr.inner kf.succ).numFails) i
    have hεS : ∀ i', 0 < tr.εLocStart kf.succ i' := fun i' ↦ by
      rw [tr.εLocStart_step kf]; exact (ih (Nat.le_of_succ_le hk) i').1
    have hi := ih (Nat.le_of_succ_le hk) i
    have hacc := accuracyLoopTrace_invariants (tr.inner kf.succ) hεS
      (Fin.last (tr.inner kf.succ).numFails) i
    have hS_le : tr.εLocStart kf.succ i ≤ εLocIn i := by
      rw [congrFun (tr.εLocStart_step kf) i]; exact hi.2.1
    have hbS_ge : bLocIn i ≤ tr.bLocStart kf.succ i := by
      rw [congrFun (tr.bLocStart_step kf) i]; exact hi.2.2
    exact ⟨hacc.1, hacc.2.2.1.trans hS_le, by have := hacc.2.2.2; omega⟩

private lemma thresholds_at_accuracyLoopMaxFails {M : ℕ} (hM : 0 < M)
    {γ_RH γ_C Υ_U μ ϱ_ε ε : ℝ} {t_C : ℕ}
    (hγRH : 0 < γ_RH) (hγC : 0 < γ_C) (ht : 1 ≤ t_C) (hΥ : 2 ≤ Υ_U) (hμ : 0 ≤ μ)
    (hϱ : 0 < ϱ_ε) (hε : 0 < ε) (εLoc₀ : Fin M → ℝ) (hε₀ : ∀ i, 0 < εLoc₀ i)
    {K : ℕ} (hK : accuracyLoopMaxFails γ_RH γ_C t_C Υ_U μ ϱ_ε ε εLoc₀ ≤ K) :
    (∀ _i : Fin M, dirErrConst1 γ_RH γ_C t_C Υ_U μ *
        (dirErrRate γ_RH γ_C t_C Υ_U μ) ^ K ≤
        accuracyThreshold γ_RH γ_C t_C Υ_U ε / (2 * Real.sqrt M)) ∧
    (∀ i : Fin M, dirErrConst2 γ_RH γ_C t_C Υ_U μ *
        (Real.exp (-ϱ_ε / Real.sqrt M) ^ K * εLoc₀ i) ≤
        accuracyThreshold γ_RH γ_C t_C Υ_U ε / (2 * Real.sqrt M)) := by
  set target := accuracyThreshold γ_RH γ_C t_C Υ_U ε / (2 * Real.sqrt M)
  have hsqrtM : 0 < Real.sqrt M := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)
  have ht_pos : 0 < target := div_pos (accuracyThreshold_pos hγRH hγC ht hΥ hε) (by positivity)
  have hC1 := dirErrConst1_pos hγRH hγC ht hΥ hμ
  have hC2 := dirErrConst2_pos hγRH hγC ht hΥ hμ
  have hρ0 := dirErrRate_pos hγRH hγC ht hΥ hμ
  have hρ1 := dirErrRate_lt_one hγRH hγC ht hΥ hμ
  rw [accuracyLoopMaxFails_def] at hK
  constructor
  · intro _
    have hk1 : Nat.ceil (Real.log (dirErrConst1 γ_RH γ_C t_C Υ_U μ / target) /
        Real.log (1 / dirErrRate γ_RH γ_C t_C Υ_U μ)) ≤ K := by
      rw [one_div, Real.log_inv]
      exact le_trans (le_max_right _ _) hK
    have h := div_pow_le_of_ceil_log_le hC1 ht_pos ((one_lt_div hρ0).mpr hρ1) hk1
    simpa only [one_div, inv_pow, div_inv_eq_mul] using h
  · intro i
    have hbase : 1 < Real.exp (ϱ_ε / Real.sqrt M) := Real.one_lt_exp_iff.mpr (div_pos hϱ hsqrtM)
    have hk2 : Nat.ceil (Real.log (dirErrConst2 γ_RH γ_C t_C Υ_U μ * εLoc₀ i / target) /
        Real.log (Real.exp (ϱ_ε / Real.sqrt M))) ≤ K := by
      rw [Real.log_exp, div_div_eq_mul_div, mul_comm]
      have hsup : Nat.ceil ((Real.sqrt M / ϱ_ε) *
          Real.log (dirErrConst2 γ_RH γ_C t_C Υ_U μ * εLoc₀ i / target)) ≤ K :=
        le_trans (Finset.le_sup (f := fun j : Fin M ↦ Nat.ceil ((Real.sqrt M / ϱ_ε) *
          Real.log (dirErrConst2 γ_RH γ_C t_C Υ_U μ * εLoc₀ j / target))) (Finset.mem_univ i))
          (le_trans (le_max_left _ _) hK)
      simpa only [div_mul_eq_mul_div] using hsup
    have h := div_pow_le_of_ceil_log_le (mul_pos hC2 (hε₀ i)) ht_pos hbase hk2
    have heq : dirErrConst2 γ_RH γ_C t_C Υ_U μ * εLoc₀ i / Real.exp (ϱ_ε / Real.sqrt M) ^ K =
        dirErrConst2 γ_RH γ_C t_C Υ_U μ * (Real.exp (-ϱ_ε / Real.sqrt M) ^ K * εLoc₀ i) := by
      rw [neg_div, Real.exp_neg, inv_pow, div_eq_mul_inv]; ring
    rwa [heq] at h

end PrivateHelpers

/-! ### 2. Corollary 1: Finite Achievability of Accuracy and Descent Conditions -/

section Corollary1

variable {N M n_x n_u : ℕ} [NeZero n_x]
variable {ocp : NonlinearOCP N n_x n_u}
variable {w dSeq : ℕ → EuclideanSpace ℝ (KKTIdx N n_x n_u)}
variable {B : ℕ → StageHessianBlocks N n_x n_u} {D : CompactDomain N n_x n_u}
variable {γ_RH γ_C Υ_U : ℝ} {t_C : ℕ}

/-- Explicit iterate-independent upper bound on the number of descent-failure updates required to
reach the sufficient descent parameter regime of Lemma 3 (`lem:wellposed-global-descent`). -/
noncomputable def descentLoopMaxFails (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U ν η₁₀ η₂₀ ε₀ : ℝ) : ℕ :=
  let ϖ := descentThreshold γ_RH γ_C t_C Υ_U
  max (Nat.ceil (Real.log (ϖ / (η₁₀ * η₂₀)) / Real.log ν))
    (max (Nat.ceil (Real.log (ϖ * η₂₀) / Real.log ν))
      (Nat.ceil (Real.log (ϖ * (ε₀ * η₁₀ / η₂₀)) / Real.log ν)))

theorem descentLoopMaxFails_def (γ_RH γ_C : ℝ) (t_C : ℕ) (Υ_U ν η₁₀ η₂₀ ε₀ : ℝ) :
    descentLoopMaxFails γ_RH γ_C t_C Υ_U ν η₁₀ η₂₀ ε₀ =
      let ϖ := descentThreshold γ_RH γ_C t_C Υ_U
      max (Nat.ceil (Real.log (ϖ / (η₁₀ * η₂₀)) / Real.log ν))
        (max (Nat.ceil (Real.log (ϖ * η₂₀) / Real.log ν))
          (Nat.ceil (Real.log (ϖ * (ε₀ * η₁₀ / η₂₀)) / Real.log ν))) := by
  rfl

private lemma descentThreshold_bounds_of_ge_maxFails {ν η₁₀ η₂₀ ε₀ : ℝ}
    {k : ℕ} (hν : 1 < ν) (hη₁ : 0 < η₁₀) (hη₂ : 0 < η₂₀) (hε : 0 < ε₀)
    (hk : descentLoopMaxFails γ_RH γ_C t_C Υ_U ν η₁₀ η₂₀ ε₀ ≤ k) :
    descentThreshold γ_RH γ_C t_C Υ_U ≤ ν ^ k * (η₁₀ * η₂₀) ∧
    η₂₀ / ν ^ k ≤ 1 / descentThreshold γ_RH γ_C t_C Υ_U ∧
    (ε₀ * η₁₀ / η₂₀) / ν ^ k ≤ 1 / descentThreshold γ_RH γ_C t_C Υ_U := by
  set ϖ := descentThreshold γ_RH γ_C t_C Υ_U
  have hϖ : 0 < ϖ := lt_of_lt_of_le zero_lt_one (one_le_descentThreshold γ_RH γ_C t_C Υ_U)
  have hνpos : 0 < ν := lt_trans zero_lt_one hν
  rw [descentLoopMaxFails_def] at hk
  have hk1 : Nat.ceil (Real.log (ϖ / (η₁₀ * η₂₀)) / Real.log ν) ≤ k :=
    le_trans (le_max_left _ _) hk
  have hk2 : Nat.ceil (Real.log (η₂₀ / (1 / ϖ)) / Real.log ν) ≤ k := by
    rw [show η₂₀ / (1 / ϖ) = ϖ * η₂₀ by field_simp]
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk3 : Nat.ceil (Real.log ((ε₀ * η₁₀ / η₂₀) / (1 / ϖ)) / Real.log ν) ≤ k := by
    rw [show (ε₀ * η₁₀ / η₂₀) / (1 / ϖ) = ϖ * (ε₀ * η₁₀ / η₂₀) by field_simp]
    exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  refine ⟨?_, div_pow_le_of_ceil_log_le hη₂ (one_div_pos.mpr hϖ) hν hk2,
    div_pow_le_of_ceil_log_le (div_pos (mul_pos hε hη₁) hη₂) (one_div_pos.mpr hϖ) hν hk3⟩
  have h := div_pow_le_of_ceil_log_le hϖ (mul_pos hη₁ hη₂) hν hk1
  exact ((div_le_iff₀ (pow_pos hνpos k)).mp h).trans_eq (mul_comm _ _)

/-- Every valid `DescentLoopTrace` terminates in at most `descentLoopMaxFails` descent-failure
updates. -/
theorem descentLoopTrace_numDescentFails_le {P : HorizonPartition N M} {hM : 0 < M}
    {T : AOTDTuning} {η₁₀ η₂₀ ε₀ : ℝ}
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U) (hComp : CompactnessRegularity ocp w dSeq D Υ_U)
    (τ : ℕ) (hη₁ : 0 < η₁₀) (hη₂ : 0 < η₂₀) (hε : 0 < ε₀)
    {εLoc₀ : Fin M → ℝ} {bLoc₀ : Fin M → ℕ}
    (tr : DescentLoopTrace ocp P hM T γ_RH (B τ) (w τ) η₁₀ η₂₀ ε₀ εLoc₀ bLoc₀) :
    tr.numDescentFails ≤ descentLoopMaxFails γ_RH γ_C t_C Υ_U T.ν η₁₀ η₂₀ ε₀ := by
  set K := descentLoopMaxFails γ_RH γ_C t_C Υ_U T.ν η₁₀ η₂₀ ε₀
  by_contra hgt; push Not at hgt
  let jK : Fin tr.numDescentFails := ⟨K, hgt⟩
  have hinv := descentLoopTrace_param_invariants tr hη₁ hη₂ hε.le jK.castSucc
  obtain ⟨hProd, hη₂Le, hRat⟩ :=
    descentThreshold_bounds_of_ge_maxFails T.one_lt_ν hη₁ hη₂ hε (le_rfl : K ≤ K)
  have hAcc : globalAccuracyCond (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
      γ_RH (tr.ε jK.castSucc) (ocp.gradL (w τ)) (tr.inner jK.castSucc).outDir := by
    rw [AccuracyLoopTrace.outDir_def]; exact (tr.inner jK.castSucc).pass_last
  exact tr.descent_fail jK (globalDescentCond_of_descentThreshold hRH hCtrl hBdd hComp τ
    hinv.2.2.1 hinv.2.2.2.1 hinv.2.2.2.2.1 hAcc
    (hProd.trans_eq hinv.2.2.2.2.2.2.1.symm)
    (hinv.2.1.trans_le hη₂Le) (hinv.2.2.2.2.2.2.2.trans hRat))

/-- **Corollary 1** (`corr:achievability`, general inexact-solver form): under Assumptions 1--4
with $\mu \ge \bar{\mu}$, for any outer iteration $\tau$, any positive initial parameters, and ANY
inexact local solver satisfying \eqref{eq:local-residual-cond}, the nested accuracy--descent loop
of Algorithm 1 terminates in at most `descentLoopMaxFails` descent-failure updates, producing a
direction satisfying both \eqref{eq:globalResidualBound} and \eqref{eq:descent-direction-condition}
simultaneously. -/
theorem corollary_achievability_with_solver (P : HorizonPartition N M) (hM : 0 < M)
    (T : AOTDTuning)
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U) (hComp : CompactnessRegularity ocp w dSeq D Υ_U)
    (hμ : muBar γ_C t_C Υ_U ≤ T.μ) (τ : ℕ)
    (η₁₀ η₂₀ ε₀ : ℝ) (hη₁ : 0 < η₁₀) (hη₂ : 0 < η₂₀) (hε : 0 < ε₀)
    (εLoc₀ : Fin M → ℝ) (hε₀ : ∀ i, 0 < εLoc₀ i) (bLoc₀ : Fin M → ℕ)
    (solveLoc : ∀ (i : Fin M) (b : ℕ) (ε_i : ℝ), 0 < ε_i →
      { d : EuclideanSpace ℝ (KKTIdx (P.windowLen i b) n_x n_u) //
        localResidualCond ocp P i b T.μ (B τ) (w τ) d ε_i }) :
    ∃ tr : DescentLoopTrace ocp P hM T γ_RH (B τ) (w τ) η₁₀ η₂₀ ε₀ εLoc₀ bLoc₀,
      tr.numDescentFails ≤ descentLoopMaxFails γ_RH γ_C t_C Υ_U T.ν η₁₀ η₂₀ ε₀ ∧
      ∀ (j : Fin (tr.numDescentFails + 1)) (k : Fin ((tr.inner j).numFails + 1)) (i : Fin M),
        ∃ hpos : 0 < (tr.inner j).εLoc k i,
          (tr.inner j).dLoc k i =
            (solveLoc i ((tr.inner j).bLoc k i) ((tr.inner j).εLoc k i) hpos).val := by
  obtain ⟨hγRH, _⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, _⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  have hDyn := ((compactnessRegularity_iff _ _ _ _ _).mp hComp).2.2.2.1
  have hσ : 0 < (ocp.constraintJac (kktPrimal (w τ))).minRowSingularValue :=
    lt_of_lt_of_le (sigmaMinLower_pos hγC ht1 hΥ) (sigmaMinLower_le_constraintJac hCtrl hBdd hDyn τ)
  have hνpos : 0 < T.ν := lt_trans zero_lt_one T.one_lt_ν
  let OuterState :=
    { s : ℝ × ℝ × ℝ × (Fin M → ℝ) × (Fin M → ℕ) //
      0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2.1 ∧ ∀ i, 0 < s.2.2.2.1 i }
  let innerEx (st : OuterState) :=
    (lemma_accuracy_loop_finite_termination P hM T hRH hCtrl hBdd hDyn hμ
      st.2.2.2.1 τ st.1.2.2.2.1 st.2.2.2.2 st.1.2.2.2.2 solveLoc).1
  let innerOf (st : OuterState) :
      AccuracyLoopTrace ocp P hM T γ_RH (B τ) (w τ) st.1.2.2.1 st.1.2.2.2.1 st.1.2.2.2.2 :=
    Classical.choose (innerEx st)
  let step (st : OuterState) : OuterState :=
    let η₁' := st.1.1 * T.ν ^ 2
    let η₂' := st.1.2.1 / T.ν
    let hη₁' : 0 < η₁' := mul_pos st.2.1 (by positivity)
    let hη₂' : 0 < η₂' := div_pos st.2.2.1 hνpos
    let ε' := min (epsMax (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
      γ_RH T.β η₁' η₂') (st.1.2.2.1 / T.ν ^ 4)
    let tr := innerOf st
    ⟨(η₁', η₂', ε', tr.εLoc (Fin.last tr.numFails), tr.bLoc (Fin.last tr.numFails)),
      hη₁', hη₂',
      lt_min (epsMax_pos _ _ hγRH hσ T.β_lt_half hη₁' hη₂') (div_pos st.2.2.2.1 (by positivity)),
      fun i ↦ (accuracyLoopTrace_invariants tr st.2.2.2.2 (Fin.last tr.numFails) i).1⟩
  let seq : ℕ → OuterState :=
    Nat.rec ⟨(η₁₀, η₂₀, ε₀, εLoc₀, bLoc₀), hη₁, hη₂, hε, hε₀⟩ (fun _ st ↦ step st)
  have hseq : ∀ j : ℕ,
      (seq j).1.1 * (seq j).1.2.1 = T.ν ^ j * (η₁₀ * η₂₀) ∧
      (seq j).1.2.1 = η₂₀ / T.ν ^ j ∧
      (seq j).1.2.2.1 * (seq j).1.1 / (seq j).1.2.1 ≤ (ε₀ * η₁₀ / η₂₀) / T.ν ^ j := by
    intro j; induction j with
    | zero => simp [seq]
    | succ j ih =>
      obtain ⟨hprod, hη₂j, hrat⟩ := ih
      have h1p := (seq j).2.1; have h2p := (seq j).2.2.1
      refine ⟨?_, ?_, ?_⟩
      · change ((seq j).1.1 * T.ν ^ 2) * ((seq j).1.2.1 / T.ν) = _
        have halg : (seq j).1.1 * T.ν ^ 2 * ((seq j).1.2.1 / T.ν) =
            T.ν * ((seq j).1.1 * (seq j).1.2.1) := by field_simp
        rw [halg, hprod, ← mul_assoc, ← pow_succ']
      · change (seq j).1.2.1 / T.ν = _; rw [hη₂j, div_div, ← pow_succ]
      · change min _ ((seq j).1.2.2.1 / T.ν ^ 4) * ((seq j).1.1 * T.ν ^ 2) /
            ((seq j).1.2.1 / T.ν) ≤ _
        have hstep : min (epsMax (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
            γ_RH T.β ((seq j).1.1 * T.ν ^ 2) ((seq j).1.2.1 / T.ν)) ((seq j).1.2.2.1 / T.ν ^ 4) *
            ((seq j).1.1 * T.ν ^ 2) / ((seq j).1.2.1 / T.ν) ≤
            ((seq j).1.2.2.1 / T.ν ^ 4) * ((seq j).1.1 * T.ν ^ 2) / ((seq j).1.2.1 / T.ν) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
            (div_pos h2p hνpos).le
        have halg : ((seq j).1.2.2.1 / T.ν ^ 4) * ((seq j).1.1 * T.ν ^ 2) /
            ((seq j).1.2.1 / T.ν) =
            ((seq j).1.2.2.1 * (seq j).1.1 / (seq j).1.2.1) / T.ν := by field_simp
        rw [halg] at hstep
        exact hstep.trans ((div_le_div_of_nonneg_right hrat hνpos.le).trans_eq
          (by rw [div_div, ← pow_succ]))
  set K := descentLoopMaxFails γ_RH γ_C t_C Υ_U T.ν η₁₀ η₂₀ ε₀
  have hpass_K :
      globalDescentCond ocp (seq K).1.1 (seq K).1.2.1 (w τ) (innerOf (seq K)).outDir := by
    obtain ⟨hProd, hη₂Le, hRat⟩ :=
      descentThreshold_bounds_of_ge_maxFails T.one_lt_ν hη₁ hη₂ hε (le_rfl : K ≤ K)
    obtain ⟨h1, h2, h3⟩ := hseq K
    have hAcc : globalAccuracyCond (blockDiagHessian (B τ)) (ocp.constraintJac (kktPrimal (w τ)))
        γ_RH (seq K).1.2.2.1 (ocp.gradL (w τ)) (innerOf (seq K)).outDir := by
      rw [AccuracyLoopTrace.outDir_def]; exact (innerOf (seq K)).pass_last
    exact globalDescentCond_of_descentThreshold hRH hCtrl hBdd hComp τ
      (seq K).2.1 (seq K).2.2.1 (seq K).2.2.2.1.le hAcc
      (hProd.trans_eq h1.symm) (h2.trans_le hη₂Le) (h3.trans hRat)
  classical
  have hex : ∃ j : ℕ, globalDescentCond ocp (seq j).1.1 (seq j).1.2.1 (w τ)
      (innerOf (seq j)).outDir := ⟨K, hpass_K⟩
  let tr : DescentLoopTrace ocp P hM T γ_RH (B τ) (w τ) η₁₀ η₂₀ ε₀ εLoc₀ bLoc₀ :=
    { numDescentFails := Nat.find hex
      η₁ := fun j ↦ (seq j.val).1.1, η₂ := fun j ↦ (seq j.val).1.2.1
      ε := fun j ↦ (seq j.val).1.2.2.1, εLocStart := fun j ↦ (seq j.val).1.2.2.2.1
      bLocStart := fun j ↦ (seq j.val).1.2.2.2.2, inner := fun j ↦ innerOf (seq j.val)
      η₁_zero := rfl, η₂_zero := rfl, ε_zero := rfl
      εLocStart_zero := rfl, bLocStart_zero := rfl
      εLocStart_step := fun _ ↦ rfl, bLocStart_step := fun _ ↦ rfl
      descent_fail := fun j ↦ Nat.find_min hex j.isLt
      η₁_step := fun _ ↦ rfl, η₂_step := fun _ ↦ rfl, ε_step := fun _ ↦ rfl
      descent_pass := Nat.find_spec hex }
  exact ⟨tr, Nat.find_min' hex hpass_K, fun j k i ↦
    (Classical.choose_spec (innerEx (seq j.val))).2 k i⟩

/-- **Corollary 1** (`corr:achievability`, quantifier-free form): under Assumptions 1--4 with
$\mu \ge \bar{\mu}$, for every outer iteration $\tau$ and any positive initial parameters, the
nested adaptive loop of Algorithm 1 admits a finite terminating `DescentLoopTrace` achieving both
the global accuracy condition \eqref{eq:globalResidualBound} and the global descent condition
\eqref{eq:descent-direction-condition} simultaneously. -/
theorem corollary_achievability (P : HorizonPartition N M) (hM : 0 < M) (T : AOTDTuning)
    (hRH : UniformReducedHessian ocp w B γ_RH) (hCtrl : UniformControllability ocp w γ_C t_C)
    (hBdd : UniformBoundedness ocp w B Υ_U) (hComp : CompactnessRegularity ocp w dSeq D Υ_U)
    (hμ : muBar γ_C t_C Υ_U ≤ T.μ) (τ : ℕ)
    (η₁₀ η₂₀ ε₀ : ℝ) (hη₁ : 0 < η₁₀) (hη₂ : 0 < η₂₀) (hε : 0 < ε₀)
    (εLoc₀ : Fin M → ℝ) (hε₀ : ∀ i, 0 < εLoc₀ i) (bLoc₀ : Fin M → ℕ) :
    ∃ tr : DescentLoopTrace ocp P hM T γ_RH (B τ) (w τ) η₁₀ η₂₀ ε₀ εLoc₀ bLoc₀,
      tr.numDescentFails ≤ descentLoopMaxFails γ_RH γ_C t_C Υ_U T.ν η₁₀ η₂₀ ε₀ := by
  have hDyn := ((compactnessRegularity_iff _ _ _ _ _).mp hComp).2.2.2.1
  let solveExact : ∀ (i : Fin M) (b : ℕ) (ε_i : ℝ), 0 < ε_i →
      { d : EuclideanSpace ℝ (KKTIdx (P.windowLen i b) n_x n_u) //
        localResidualCond ocp P i b T.μ (B τ) (w τ) d ε_i } := fun i b _ hεi ↦
    ⟨exactLocalDir ocp P i b T.μ (B τ) (w τ),
      localResidualCond_exactLocalDir (isUnit_localKKT P hRH hCtrl hBdd hDyn hμ τ i b) hεi.le⟩
  obtain ⟨tr, htr, _⟩ := corollary_achievability_with_solver P hM T hRH hCtrl hBdd hComp hμ τ
    η₁₀ η₂₀ ε₀ hη₁ hη₂ hε εLoc₀ hε₀ bLoc₀ solveExact
  exact ⟨tr, htr⟩

end Corollary1

/-! ### 3. Parameter Positivity, Monotonicity, and Cap Invariants on `AOTDExecution` -/

namespace AOTDExecution

variable {N M n_x n_u : ℕ} [NeZero n_x]
variable {ocp : NonlinearOCP N n_x n_u} {P : HorizonPartition N M} {hM : 0 < M}
variable {T : AOTDTuning} {γ_RH : ℝ} (E : AOTDExecution ocp P hM T γ_RH)

private lemma globalIn_pos_nonneg (τ : ℕ) :
    0 < E.η₁In τ ∧ 0 < E.η₂In τ ∧ 0 ≤ E.εIn τ := by
  induction τ with
  | zero => exact ⟨E.η₁_zero_pos, E.η₂_zero_pos, E.ε_zero_pos.le⟩
  | succ τ ih =>
    obtain ⟨h1, h2, hε⟩ := ih
    have hcap0 : 0 ≤ capGlobalTol (E.εIn τ)
        (epsMax (blockDiagHessian (E.B τ)) (ocp.constraintJac (kktPrimal (E.w τ)))
          γ_RH T.β (E.η₁In τ) (E.η₂In τ)) T.ν :=
      capGlobalTol_nonneg hε (epsMax_nonneg _ _ T.β_lt_half h1 h2) T.one_lt_ν
    have hinv := descentLoopTrace_param_invariants (E.loop τ) h1 h2 hcap0
      (Fin.last (E.loop τ).numDescentFails)
    rw [E.η₁_carry τ, E.η₂_carry τ, E.ε_carry τ]
    exact ⟨hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1⟩

/-- Entry penalty $\eta_1^\tau$ is strictly positive at every iteration. -/
theorem η₁In_pos (τ : ℕ) : 0 < E.η₁In τ := (E.globalIn_pos_nonneg τ).1

/-- Entry penalty $\eta_2^\tau$ is strictly positive at every iteration. -/
theorem η₂In_pos (τ : ℕ) : 0 < E.η₂In τ := (E.globalIn_pos_nonneg τ).2.1

/-- Entry global tolerance $\epsilon^\tau$ is nonnegative at every iteration. -/
theorem εIn_nonneg (τ : ℕ) : 0 ≤ E.εIn τ := (E.globalIn_pos_nonneg τ).2.2

/-- Accepted penalty $\eta_1^\tau$ is strictly positive at every iteration. -/
theorem η₁_pos (τ : ℕ) : 0 < E.η₁ τ := by rw [η₁_def, ← E.η₁_carry τ]; exact E.η₁In_pos (τ + 1)

/-- Accepted penalty $\eta_2^\tau$ is strictly positive at every iteration. -/
theorem η₂_pos (τ : ℕ) : 0 < E.η₂ τ := by rw [η₂_def, ← E.η₂_carry τ]; exact E.η₂In_pos (τ + 1)

/-- Accepted global tolerance $\epsilon^\tau$ is nonnegative at every iteration. -/
theorem ε_nonneg (τ : ℕ) : 0 ≤ E.ε τ := by rw [ε_def, ← E.ε_carry τ]; exact E.εIn_nonneg (τ + 1)

private lemma cap_nonneg (τ : ℕ) :
    0 ≤ capGlobalTol (E.εIn τ) (epsMax (blockDiagHessian (E.B τ))
      (ocp.constraintJac (kktPrimal (E.w τ))) γ_RH T.β (E.η₁In τ) (E.η₂In τ)) T.ν :=
  capGlobalTol_nonneg (E.εIn_nonneg τ)
    (epsMax_nonneg _ _ T.β_lt_half (E.η₁In_pos τ) (E.η₂In_pos τ)) T.one_lt_ν

private lemma cap_le_self (τ : ℕ) :
    capGlobalTol (E.εIn τ) (epsMax (blockDiagHessian (E.B τ))
      (ocp.constraintJac (kktPrimal (E.w τ))) γ_RH T.β (E.η₁In τ) (E.η₂In τ)) T.ν ≤ E.εIn τ :=
  capGlobalTol_le_self _ _ _
    (epsMax_nonneg _ _ T.β_lt_half (E.η₁In_pos τ) (E.η₂In_pos τ)) T.one_lt_ν

/-- Entry global tolerance $\epsilon^\tau$ is strictly positive when $\gamma_{\mathrm{RH}} > 0$
and the constraint Jacobian has positive minimum singular value up to iteration $\tau$. -/
theorem εIn_pos (τ : ℕ) (hγRH : 0 < γ_RH)
    (hσ : ∀ t < τ, 0 < (ocp.constraintJac (kktPrimal (E.w t))).minRowSingularValue) :
    0 < E.εIn τ := by
  induction τ with
  | zero => exact E.ε_zero_pos
  | succ τ ih =>
    have hστ := hσ τ (Nat.lt_succ_self τ)
    have hcap := capGlobalTol_pos (ih fun t ht ↦ hσ t (Nat.lt_succ_of_lt ht))
      (epsMax_pos (blockDiagHessian (E.B τ)) (ocp.constraintJac (kktPrimal (E.w τ)))
        hγRH hστ T.β_lt_half (E.η₁In_pos τ) (E.η₂In_pos τ)) T.one_lt_ν
    rw [E.ε_carry τ]
    exact descentLoopTrace_ε_pos (E.loop τ) hγRH hστ (E.η₁In_pos τ) (E.η₂In_pos τ) hcap
      (Fin.last (E.loop τ).numDescentFails)

/-- Accepted global tolerance $\epsilon^\tau$ is strictly positive when $\gamma_{\mathrm{RH}} > 0$
and the constraint Jacobian has positive minimum singular value through iteration $\tau$. -/
theorem ε_pos (τ : ℕ) (hγRH : 0 < γ_RH)
    (hσ : ∀ t ≤ τ, 0 < (ocp.constraintJac (kktPrimal (E.w t))).minRowSingularValue) :
    0 < E.ε τ := by
  rw [ε_def, ← E.ε_carry τ]; exact E.εIn_pos (τ + 1) hγRH fun t ht ↦ hσ t (Nat.le_of_lt_succ ht)

/-- Entry local tolerances $\epsilon_i^\tau$ are strictly positive at every iteration. -/
theorem εLocIn_pos (τ : ℕ) (i : Fin M) : 0 < E.εLocIn τ i := by
  induction τ generalizing i with
  | zero => exact E.εLoc_zero_pos i
  | succ τ ih =>
    rw [E.εLoc_carry τ]
    exact (descentLoopTrace_local_invariants (E.loop τ) ih
      (Fin.last (E.loop τ).numDescentFails) i).1

/-- Accepted local tolerances $\epsilon_i^\tau$ are strictly positive at every iteration. -/
theorem εLoc_pos (τ : ℕ) (i : Fin M) : 0 < E.εLoc τ i := by
  rw [εLoc_def, ← E.εLoc_carry τ]; exact E.εLocIn_pos (τ + 1) i

/-- Accepted global tolerance $\epsilon^\tau$ always satisfies the adaptive upper cap
$\epsilon^\tau \le \epsilon_{\max}^\tau$. -/
theorem ε_le_epsMax (τ : ℕ) :
    E.ε τ ≤ epsMax (blockDiagHessian (E.B τ)) (ocp.constraintJac (kktPrimal (E.w τ)))
      γ_RH T.β (E.η₁ τ) (E.η₂ τ) := by
  rw [ε_def, η₁_def, η₂_def]
  exact descentLoopTrace_ε_le_epsMax (E.loop τ)
    (capGlobalTol_le _ _ _
      (epsMax_nonneg _ _ T.β_lt_half (E.η₁In_pos τ) (E.η₂In_pos τ)) T.one_lt_ν)
    (Fin.last (E.loop τ).numDescentFails)

/-- Accepted global tolerance satisfies $\epsilon^\tau < 1$. -/
theorem ε_lt_one (τ : ℕ) (hγRH : 0 < γ_RH)
    (hσ : 0 < (ocp.constraintJac (kktPrimal (E.w τ))).minRowSingularValue) :
    E.ε τ < 1 :=
  lt_of_le_of_lt (E.ε_le_epsMax τ)
    (epsMax_lt_one _ _ hγRH hσ T.β_pos T.β_lt_half (E.η₁_pos τ) (E.η₂_pos τ))

/-- Penalty $\eta_1$ is non-decreasing across consecutive iterations. -/
theorem η₁_le_succ (τ : ℕ) : E.η₁ τ ≤ E.η₁ (τ + 1) := by
  have hinv := descentLoopTrace_param_invariants (E.loop (τ + 1))
    (E.η₁In_pos (τ + 1)) (E.η₂In_pos (τ + 1)) (E.cap_nonneg (τ + 1))
    (Fin.last (E.loop (τ + 1)).numDescentFails)
  set m := (E.loop (τ + 1)).numDescentFails
  have h1 : E.η₁ (τ + 1) = E.η₁ τ * (T.ν ^ 2) ^ m := by
    rw [E.η₁_def (τ + 1), hinv.1, Fin.val_last]
    exact congrArg (· * (T.ν ^ 2) ^ m) ((E.η₁_carry τ).trans (E.η₁_def τ).symm)
  rw [h1]
  exact le_mul_of_one_le_right (E.η₁_pos τ).le (one_le_pow₀ (one_le_pow₀ T.one_lt_ν.le))

/-- Penalty $\eta_1$ is monotone across iterations. -/
theorem η₁_mono : Monotone E.η₁ := monotone_nat_of_le_succ E.η₁_le_succ

/-- Penalty $\eta_2$ is non-increasing across consecutive iterations. -/
theorem η₂_succ_le (τ : ℕ) : E.η₂ (τ + 1) ≤ E.η₂ τ := by
  have hinv := descentLoopTrace_param_invariants (E.loop (τ + 1))
    (E.η₁In_pos (τ + 1)) (E.η₂In_pos (τ + 1)) (E.cap_nonneg (τ + 1))
    (Fin.last (E.loop (τ + 1)).numDescentFails)
  set m := (E.loop (τ + 1)).numDescentFails
  have h2 : E.η₂ (τ + 1) = E.η₂ τ / T.ν ^ m := by
    rw [E.η₂_def (τ + 1), hinv.2.1, Fin.val_last]
    exact congrArg (· / T.ν ^ m) ((E.η₂_carry τ).trans (E.η₂_def τ).symm)
  rw [h2]
  exact div_le_self (E.η₂_pos τ).le (one_le_pow₀ T.one_lt_ν.le)

/-- Penalty $\eta_2$ is antitone across iterations. -/
theorem η₂_antitone : Antitone E.η₂ := antitone_nat_of_succ_le E.η₂_succ_le

/-- Penalty $\eta_2^\tau \le \eta_2^0$ for every iteration $\tau$. -/
theorem η₂_le_init (τ : ℕ) : E.η₂ τ ≤ E.η₂ 0 := E.η₂_antitone (Nat.zero_le τ)

/-- Once $\eta_2$ freezes at $\bar{\tau}$, every iteration $\tau \ge 0$ satisfies
$\eta_2^{\bar{\tau}} \le \eta_2^\tau$. -/
theorem η₂_ge_stabilized {τBar : ℕ} (hstab : ∀ τ ≥ τBar, E.η₂ τ = E.η₂ τBar) (τ : ℕ) :
    E.η₂ τBar ≤ E.η₂ τ := by
  rcases le_total τ τBar with hle | hge
  · exact E.η₂_antitone hle
  · rw [hstab τ hge]

/-- Global tolerance $\epsilon$ is non-increasing across consecutive iterations. -/
theorem ε_succ_le (τ : ℕ) : E.ε (τ + 1) ≤ E.ε τ := by
  have hinv := descentLoopTrace_param_invariants (E.loop (τ + 1))
    (E.η₁In_pos (τ + 1)) (E.η₂In_pos (τ + 1)) (E.cap_nonneg (τ + 1))
    (Fin.last (E.loop (τ + 1)).numDescentFails)
  rw [ε_def]
  exact hinv.2.2.2.2.2.1.trans ((E.cap_le_self (τ + 1)).trans_eq (by rw [E.ε_carry τ, ← ε_def]))

/-- Global tolerance $\epsilon$ is antitone across iterations. -/
theorem ε_antitone : Antitone E.ε := antitone_nat_of_succ_le E.ε_succ_le

/-- Local tolerances $\epsilon_i$ are non-increasing across consecutive iterations. -/
theorem εLoc_succ_le (τ : ℕ) (i : Fin M) : E.εLoc (τ + 1) i ≤ E.εLoc τ i := by
  have hinv := descentLoopTrace_local_invariants (E.loop (τ + 1)) (E.εLocIn_pos (τ + 1))
    (Fin.last (E.loop (τ + 1)).numDescentFails) i
  have hle : E.εLoc (τ + 1) i ≤ E.εLocIn (τ + 1) i := by rw [εLoc_def]; exact hinv.2.1
  rwa [E.εLoc_carry τ, ← εLoc_def] at hle

/-- Local tolerances $\epsilon_i$ are antitone across iterations. -/
theorem εLoc_antitone (i : Fin M) : Antitone (fun τ ↦ E.εLoc τ i) :=
  antitone_nat_of_succ_le fun τ ↦ E.εLoc_succ_le τ i

/-- Local nominal overlaps $b_i$ are non-decreasing across consecutive iterations. -/
theorem bLoc_le_succ (τ : ℕ) (i : Fin M) : E.bLoc τ i ≤ E.bLoc (τ + 1) i := by
  have hinv := descentLoopTrace_local_invariants (E.loop (τ + 1)) (E.εLocIn_pos (τ + 1))
    (Fin.last (E.loop (τ + 1)).numDescentFails) i
  have hle : E.bLocIn (τ + 1) i ≤ E.bLoc (τ + 1) i := by rw [bLoc_def]; exact hinv.2.2
  rwa [E.bLoc_carry τ, ← bLoc_def] at hle

/-- Local nominal overlaps $b_i$ are monotone across iterations. -/
theorem bLoc_mono (i : Fin M) : Monotone (fun τ ↦ E.bLoc τ i) :=
  monotone_nat_of_le_succ fun τ ↦ E.bLoc_le_succ τ i

end AOTDExecution

/-! ### 4. Lemma 4: Stabilization of Adaptive Parameters (`lem:stability`) -/

section Lemma4

variable {N M n_x n_u : ℕ} [NeZero n_x]
variable {ocp : NonlinearOCP N n_x n_u} {P : HorizonPartition N M} {hM : 0 < M}
variable {T : AOTDTuning} {γ_RH γ_C Υ_U : ℝ} {t_C : ℕ}

private lemma descentLoopTrace_zero_fails_eq {B : StageHessianBlocks N n_x n_u}
    {w : EuclideanSpace ℝ (KKTIdx N n_x n_u)} {η₁In η₂In εIn : ℝ}
    {εLocIn : Fin M → ℝ} {bLocIn : Fin M → ℕ}
    (tr : DescentLoopTrace ocp P hM T γ_RH B w η₁In η₂In εIn εLocIn bLocIn)
    (h0 : tr.numDescentFails = 0) :
    tr.η₁ (Fin.last tr.numDescentFails) = η₁In ∧
    tr.η₂ (Fin.last tr.numDescentFails) = η₂In ∧
    tr.ε (Fin.last tr.numDescentFails) = εIn ∧
    (tr.inner (Fin.last tr.numDescentFails)).εLoc
      (Fin.last (tr.inner (Fin.last tr.numDescentFails)).numFails) =
      (tr.inner 0).εLoc (Fin.last (tr.inner 0).numFails) ∧
    (tr.inner (Fin.last tr.numDescentFails)).bLoc
      (Fin.last (tr.inner (Fin.last tr.numDescentFails)).numFails) =
      (tr.inner 0).bLoc (Fin.last (tr.inner 0).numFails) := by
  have hlast : Fin.last tr.numDescentFails = 0 := Fin.ext (by simp [h0])
  exact ⟨by rw [hlast, tr.η₁_zero], by rw [hlast, tr.η₂_zero], by rw [hlast, tr.ε_zero],
    congrArg (fun j ↦ (tr.inner j).εLoc (Fin.last (tr.inner j).numFails)) hlast,
    congrArg (fun j ↦ (tr.inner j).bLoc (Fin.last (tr.inner j).numFails)) hlast⟩

private lemma outer_descent_stabilization
    (E : AOTDExecution ocp P hM T γ_RH) {D : CompactDomain N n_x n_u}
    (hRH : UniformReducedHessian ocp E.w E.B γ_RH)
    (hCtrl : UniformControllability ocp E.w γ_C t_C)
    (hBdd : UniformBoundedness ocp E.w E.B Υ_U)
    (hComp : CompactnessRegularity ocp E.w E.dir D Υ_U) :
    ∃ τ₁ : ℕ, ∀ τ ≥ τ₁,
      (E.loop τ).numDescentFails = 0 ∧
      E.η₁In τ = E.η₁ τ₁ ∧ E.η₁ τ = E.η₁ τ₁ ∧
      E.η₂In τ = E.η₂ τ₁ ∧ E.η₂ τ = E.η₂ τ₁ := by
  have hνpos : 0 < T.ν := lt_trans zero_lt_one T.one_lt_ν
  let S : ℕ → ℕ := fun n ↦ ∑ t ∈ Finset.range n, (E.loop t).numDescentFails
  have hstepInv : ∀ (τ : ℕ) (j : Fin ((E.loop τ).numDescentFails + 1)),
      let m := j.val
      0 < (E.loop τ).η₁ j ∧ 0 < (E.loop τ).η₂ j ∧ 0 ≤ (E.loop τ).ε j ∧
      (E.loop τ).η₁ j * (E.loop τ).η₂ j = T.ν ^ m * (E.η₁In τ * E.η₂In τ) ∧
      (E.loop τ).η₂ j = E.η₂In τ / T.ν ^ m ∧
      (E.loop τ).ε j * (E.loop τ).η₁ j / (E.loop τ).η₂ j ≤
        (E.εIn τ * E.η₁In τ / E.η₂In τ) / T.ν ^ m := fun τ j ↦ by
    have hinv := descentLoopTrace_param_invariants (E.loop τ)
      (E.η₁In_pos τ) (E.η₂In_pos τ) (E.cap_nonneg τ) j
    refine ⟨hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2.2.1, hinv.2.1, ?_⟩
    exact hinv.2.2.2.2.2.2.2.trans (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (E.cap_le_self τ)
        (E.η₁In_pos τ).le) (E.η₂In_pos τ).le) (pow_nonneg hνpos.le j.val))
  have hcum : ∀ τ : ℕ,
      E.η₁In τ * E.η₂In τ = T.ν ^ (S τ) * (E.η₁In 0 * E.η₂In 0) ∧
      E.η₂In τ = E.η₂In 0 / T.ν ^ (S τ) ∧
      E.εIn τ * E.η₁In τ / E.η₂In τ ≤ (E.εIn 0 * E.η₁In 0 / E.η₂In 0) / T.ν ^ (S τ) := by
    intro τ; induction τ with
    | zero => simp [S]
    | succ τ ih =>
      obtain ⟨hprod, hη₂, hrat⟩ := ih
      have hi := hstepInv τ (Fin.last (E.loop τ).numDescentFails)
      set m := (E.loop τ).numDescentFails
      have h1m : (E.loop τ).η₁ (Fin.last m) * (E.loop τ).η₂ (Fin.last m) =
          T.ν ^ m * (E.η₁In τ * E.η₂In τ) := by simpa [Fin.val_last] using hi.2.2.2.1
      have h2m : (E.loop τ).η₂ (Fin.last m) = E.η₂In τ / T.ν ^ m := by
        simpa [Fin.val_last] using hi.2.2.2.2.1
      have h3m : (E.loop τ).ε (Fin.last m) * (E.loop τ).η₁ (Fin.last m) /
          (E.loop τ).η₂ (Fin.last m) ≤ (E.εIn τ * E.η₁In τ / E.η₂In τ) / T.ν ^ m := by
        simpa [Fin.val_last] using hi.2.2.2.2.2
      rw [E.η₁_carry τ, E.η₂_carry τ, E.ε_carry τ,
        show S (τ + 1) = S τ + m from Finset.sum_range_succ _ τ]
      exact ⟨by rw [h1m, hprod, ← mul_assoc, ← pow_add, add_comm],
        by rw [h2m, hη₂, div_div, ← pow_add],
        h3m.trans ((div_le_div_of_nonneg_right hrat (pow_nonneg hνpos.le m)).trans_eq
          (by rw [div_div, ← pow_add]))⟩
  set K := descentLoopMaxFails γ_RH γ_C t_C Υ_U T.ν (E.η₁In 0) (E.η₂In 0) (E.εIn 0)
  have hSbdd : ∀ τ : ℕ, S τ ≤ K := by
    intro τ; induction τ with
    | zero => simp [S]
    | succ τ ih =>
      by_contra hgt; push Not at hgt
      rw [show S (τ + 1) = S τ + (E.loop τ).numDescentFails from Finset.sum_range_succ _ τ] at hgt
      let j : Fin (E.loop τ).numDescentFails := ⟨K - S τ, by omega⟩
      set jv : ℕ := j.val
      have hKeq : S τ + jv = K := by simp [jv, j]; omega
      have hi := hstepInv τ j.castSucc
      obtain ⟨hprod, hη₂, hrat⟩ := hcum τ
      obtain ⟨hProdK, hη₂K, hRatK⟩ := descentThreshold_bounds_of_ge_maxFails T.one_lt_ν
        E.η₁_zero_pos E.η₂_zero_pos E.ε_zero_pos (le_rfl : K ≤ K)
      have h1j : (E.loop τ).η₁ j.castSucc * (E.loop τ).η₂ j.castSucc =
          T.ν ^ jv * (E.η₁In τ * E.η₂In τ) := by simpa [jv, Fin.val_castSucc] using hi.2.2.2.1
      have h2j : (E.loop τ).η₂ j.castSucc = E.η₂In τ / T.ν ^ jv := by
        simpa [jv, Fin.val_castSucc] using hi.2.2.2.2.1
      have h3j : (E.loop τ).ε j.castSucc * (E.loop τ).η₁ j.castSucc / (E.loop τ).η₂ j.castSucc ≤
          (E.εIn τ * E.η₁In τ / E.η₂In τ) / T.ν ^ jv := by
        simpa [jv, Fin.val_castSucc] using hi.2.2.2.2.2
      have h1 : descentThreshold γ_RH γ_C t_C Υ_U ≤
          (E.loop τ).η₁ j.castSucc * (E.loop τ).η₂ j.castSucc := by
        rw [h1j, hprod, ← mul_assoc, ← pow_add, add_comm jv, hKeq]; exact hProdK
      have h2 : (E.loop τ).η₂ j.castSucc ≤ 1 / descentThreshold γ_RH γ_C t_C Υ_U := by
        rw [h2j, hη₂, div_div, ← pow_add, hKeq]; exact hη₂K
      have h3 : (E.loop τ).ε j.castSucc * (E.loop τ).η₁ j.castSucc / (E.loop τ).η₂ j.castSucc ≤
          1 / descentThreshold γ_RH γ_C t_C Υ_U := by
        refine h3j.trans ((div_le_div_of_nonneg_right hrat (pow_nonneg hνpos.le jv)).trans ?_)
        rw [div_div, ← pow_add, hKeq]; exact hRatK
      have hAcc : globalAccuracyCond (blockDiagHessian (E.B τ))
          (ocp.constraintJac (kktPrimal (E.w τ))) γ_RH ((E.loop τ).ε j.castSucc)
          (ocp.gradL (E.w τ)) ((E.loop τ).inner j.castSucc).outDir := by
        rw [AccuracyLoopTrace.outDir_def]; exact ((E.loop τ).inner j.castSucc).pass_last
      exact (E.loop τ).descent_fail j (globalDescentCond_of_descentThreshold hRH hCtrl hBdd hComp τ
        hi.1 hi.2.1 hi.2.2.1 hAcc h1 h2 h3)
  obtain ⟨τ₁, hτ₁⟩ := eventually_zero_of_sum_bdd (fun t ↦ (E.loop t).numDescentFails) K hSbdd
  have hstep : ∀ τ ≥ τ₁, E.η₁ τ = E.η₁In τ ∧ E.η₂ τ = E.η₂In τ ∧
      E.η₁In (τ + 1) = E.η₁In τ ∧ E.η₂In (τ + 1) = E.η₂In τ := fun τ hτ ↦ by
    have hz := descentLoopTrace_zero_fails_eq (E.loop τ) (hτ₁ τ hτ)
    exact ⟨by rw [AOTDExecution.η₁_def]; exact hz.1, by rw [AOTDExecution.η₂_def]; exact hz.2.1,
      by rw [E.η₁_carry τ]; exact hz.1, by rw [E.η₂_carry τ]; exact hz.2.1⟩
  have hconst : ∀ n : ℕ, E.η₁In (τ₁ + n) = E.η₁In τ₁ ∧ E.η₂In (τ₁ + n) = E.η₂In τ₁ := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hs := hstep (τ₁ + n) (Nat.le_add_right τ₁ n)
      exact ⟨by rw [← add_assoc, hs.2.2.1, ih.1], by rw [← add_assoc, hs.2.2.2, ih.2]⟩
  have hbase := hstep τ₁ le_rfl
  refine ⟨τ₁, fun τ hτ ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hτ
  have hc := hconst n; have hs := hstep (τ₁ + n) (Nat.le_add_right τ₁ n)
  exact ⟨hτ₁ (τ₁ + n) (Nat.le_add_right τ₁ n),
    hc.1.trans hbase.1.symm, hs.1.trans (hc.1.trans hbase.1.symm),
    hc.2.trans hbase.2.1.symm, hs.2.1.trans (hc.2.trans hbase.2.1.symm)⟩

private lemma outer_cap_stabilization
    (E : AOTDExecution ocp P hM T γ_RH) {D : CompactDomain N n_x n_u}
    (hRH : UniformReducedHessian ocp E.w E.B γ_RH)
    (hCtrl : UniformControllability ocp E.w γ_C t_C)
    (hBdd : UniformBoundedness ocp E.w E.B Υ_U)
    (hComp : CompactnessRegularity ocp E.w E.dir D Υ_U) :
    ∃ τ₂ : ℕ, ∀ τ ≥ τ₂,
      (E.loop τ).numDescentFails = 0 ∧
      E.η₁ τ = E.η₁ τ₂ ∧ E.η₂ τ = E.η₂ τ₂ ∧ E.ε τ = E.ε τ₂ := by
  obtain ⟨hγRH, _⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, _⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  have hDyn := ((compactnessRegularity_iff _ _ _ _ _).mp hComp).2.2.2.1
  have hσAll : ∀ t : ℕ, 0 < (ocp.constraintJac (kktPrimal (E.w t))).minRowSingularValue := fun t ↦
    lt_of_lt_of_le (sigmaMinLower_pos hγC ht1 hΥ) (sigmaMinLower_le_constraintJac hCtrl hBdd hDyn t)
  obtain ⟨τ₁, hτ₁⟩ := outer_descent_stabilization E hRH hCtrl hBdd hComp
  set η₁Star := E.η₁ τ₁; set η₂Star := E.η₂ τ₁
  set εCap := epsCapFloor γ_RH γ_C t_C Υ_U T.β η₁Star η₂Star
  have hεCapPos : 0 < εCap :=
    epsCapFloor_pos hγRH hγC ht1 hΥ T.β_lt_half (E.η₁_pos τ₁) (E.η₂_pos τ₁)
  have hνpos : 0 < T.ν := lt_trans zero_lt_one T.one_lt_ν
  let eMax : ℕ → ℝ := fun τ ↦
    epsMax (blockDiagHessian (E.B τ)) (ocp.constraintJac (kktPrimal (E.w τ)))
      γ_RH T.β η₁Star η₂Star
  have heMax_ge : ∀ τ : ℕ, εCap ≤ eMax τ := fun τ ↦
    epsMax_ge_capFloor hγRH hCtrl hBdd hDyn T.β_lt_half (E.η₁_pos τ₁) (E.η₂_pos τ₁) τ
  have hε_step : ∀ τ ≥ τ₁, E.ε τ = capGlobalTol (E.εIn τ) (eMax τ) T.ν ∧
      E.εIn (τ + 1) = capGlobalTol (E.εIn τ) (eMax τ) T.ν := fun τ hτ ↦ by
    obtain ⟨h0, h1In, _, h2In, _⟩ := hτ₁ τ hτ
    have hz := descentLoopTrace_zero_fails_eq (E.loop τ) h0
    have heq : capGlobalTol (E.εIn τ)
        (epsMax (blockDiagHessian (E.B τ)) (ocp.constraintJac (kktPrimal (E.w τ)))
          γ_RH T.β (E.η₁In τ) (E.η₂In τ)) T.ν =
        capGlobalTol (E.εIn τ) (eMax τ) T.ν := by rw [h1In, h2In]
    exact ⟨by rw [AOTDExecution.ε_def, hz.2.2.1, heq], by rw [E.ε_carry τ, hz.2.2.1, heq]⟩
  classical
  let capHit : ℕ → ℕ := fun t ↦ if eMax (τ₁ + t) < E.εIn (τ₁ + t) then 1 else 0
  let C : ℕ → ℕ := fun n ↦ ∑ t ∈ Finset.range n, capHit t
  have hdecay : ∀ n : ℕ, E.εIn (τ₁ + n) ≤ E.εIn τ₁ / T.ν ^ (C n) := by
    intro n; induction n with
    | zero => simp [C]
    | succ n ih =>
      have hst := (hε_step (τ₁ + n) (Nat.le_add_right τ₁ n)).2
      rw [← add_assoc, hst, capGlobalTol_def,
        show C (n + 1) = C n + capHit n from Finset.sum_range_succ _ n]
      by_cases hhit : eMax (τ₁ + n) < E.εIn (τ₁ + n)
      · have hc1 : capHit n = 1 := ite_eq_left_iff.mpr fun h ↦ (h hhit).elim
        rw [ite_eq_left_iff.mpr fun h ↦ (h hhit).elim, hc1, pow_succ, ← div_div]
        exact div_le_div_of_nonneg_right (hhit.le.trans ih) hνpos.le
      · have hc0 : capHit n = 0 := ite_eq_right_iff.mpr fun h ↦ (hhit h).elim
        rw [ite_eq_right_iff.mpr fun h ↦ (hhit h).elim, hc0, add_zero]; exact ih
  set Kcap := Nat.ceil (Real.log (E.εIn τ₁ / εCap) / Real.log T.ν)
  have hεInPos : 0 < E.εIn τ₁ := E.εIn_pos τ₁ hγRH fun t _ ↦ hσAll t
  have hCbdd : ∀ n : ℕ, C n ≤ Kcap := by
    intro n; induction n with
    | zero => simp [C]
    | succ n ih =>
      rw [show C (n + 1) = C n + capHit n from Finset.sum_range_succ _ n]
      rcases lt_or_eq_of_le ih with hlt | heq
      · have hle1 : capHit n ≤ 1 := by dsimp [capHit]; split_ifs <;> omega
        omega
      · have hleCap : E.εIn (τ₁ + n) ≤ εCap :=
          (hdecay n).trans (by
            rw [heq]
            exact div_pow_le_of_ceil_log_le hεInPos hεCapPos T.one_lt_ν le_rfl)
        have hnot : ¬ eMax (τ₁ + n) < E.εIn (τ₁ + n) := not_lt.mpr (hleCap.trans (heMax_ge _))
        have hc0 : capHit n = 0 := ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
        omega
  obtain ⟨n₂, hn₂⟩ := eventually_zero_of_sum_bdd capHit Kcap hCbdd
  set τ₂ := τ₁ + n₂
  have hnoCap : ∀ τ ≥ τ₂, E.ε τ = E.εIn τ ∧ E.εIn (τ + 1) = E.εIn τ := fun τ hτ ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hτ
    have hc0 : capHit (n₂ + m) = 0 := hn₂ (n₂ + m) (Nat.le_add_right n₂ m)
    have hnot : ¬ eMax (τ₁ + (n₂ + m)) < E.εIn (τ₁ + (n₂ + m)) := fun hhit ↦ by
      have : capHit (n₂ + m) = 1 := ite_eq_left_iff.mpr fun h ↦ (h hhit).elim; omega
    have hst := hε_step (τ₁ + n₂ + m) (by omega)
    rw [add_assoc, capGlobalTol_def, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim] at hst
    simpa [τ₂, add_assoc] using hst
  have hεConst : ∀ n : ℕ, E.εIn (τ₂ + n) = E.εIn τ₂ := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [← add_assoc, (hnoCap (τ₂ + n) (Nat.le_add_right τ₂ n)).2, ih]
  refine ⟨τ₂, fun τ hτ ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hτ
  have h1 := hτ₁ (τ₂ + n) (by omega); have h1' := hτ₁ τ₂ (Nat.le_add_right τ₁ n₂)
  have hnc := hnoCap (τ₂ + n) (Nat.le_add_right τ₂ n); have hnc0 := hnoCap τ₂ le_rfl
  exact ⟨h1.1, h1.2.2.1.trans h1'.2.2.1.symm, h1.2.2.2.2.trans h1'.2.2.2.2.symm,
    hnc.1.trans ((hεConst n).trans hnc0.1.symm)⟩

/-- **Lemma 4** (`lem:stability`, Stabilization of the adaptive parameters): under Assumptions 1--4
with $\mu \ge \bar{\mu}$, there exists a finite threshold $\bar{\tau} \ge 0$ such that for all
$\tau \ge \bar{\tau}$, all global and local adaptive parameters $(\eta_1^\tau, \eta_2^\tau,
\epsilon^\tau, \epsilon_i^\tau, b_i^\tau)$ freeze, the global descent condition holds,
$\epsilon^{\bar{\tau}} \in (0, 1)$, and $\epsilon_i^{\bar{\tau}} > 0$ for every subproblem $i$. -/
theorem lemma_parameter_stabilization
    (E : AOTDExecution ocp P hM T γ_RH) {D : CompactDomain N n_x n_u}
    (hRH : UniformReducedHessian ocp E.w E.B γ_RH)
    (hCtrl : UniformControllability ocp E.w γ_C t_C)
    (hBdd : UniformBoundedness ocp E.w E.B Υ_U)
    (hComp : CompactnessRegularity ocp E.w E.dir D Υ_U)
    (hμ : muBar γ_C t_C Υ_U ≤ T.μ) :
    ∃ τBar : ℕ,
      (∀ τ ≥ τBar,
        E.η₁ τ = E.η₁ τBar ∧
        E.η₂ τ = E.η₂ τBar ∧
        E.ε τ = E.ε τBar ∧
        (∀ i : Fin M, E.εLoc τ i = E.εLoc τBar i ∧ E.bLoc τ i = E.bLoc τBar i) ∧
        globalDescentCond ocp (E.η₁ τ) (E.η₂ τ) (E.w τ) (E.dir τ)) ∧
      E.ε τBar ∈ Set.Ioo 0 1 ∧
      ∀ i : Fin M, 0 < E.εLoc τBar i := by
  obtain ⟨hγRH, _⟩ := (uniformReducedHessian_iff _ _ _ _).mp hRH
  obtain ⟨hγC, _, ht1, _, _⟩ := (uniformControllability_iff _ _ _ _).mp hCtrl
  obtain ⟨hΥ, _⟩ := (uniformBoundedness_iff _ _ _ _).mp hBdd
  have hDyn := ((compactnessRegularity_iff _ _ _ _ _).mp hComp).2.2.2.1
  have hμ0 : 0 ≤ T.μ := le_trans (muBar_pos hγC (by linarith) t_C).le hμ
  have hσAll : ∀ t : ℕ, 0 < (ocp.constraintJac (kktPrimal (E.w t))).minRowSingularValue := fun t ↦
    lt_of_lt_of_le (sigmaMinLower_pos hγC ht1 hΥ) (sigmaMinLower_le_constraintJac hCtrl hBdd hDyn t)
  obtain ⟨τ₂, hτ₂⟩ := outer_cap_stabilization E hRH hCtrl hBdd hComp
  set εStar := E.ε τ₂
  have hεStarPos : 0 < εStar := E.ε_pos τ₂ hγRH fun t _ ↦ hσAll t
  let accFails : ℕ → ℕ := fun t ↦ ((E.loop (τ₂ + t)).inner 0).numFails
  let Sacc : ℕ → ℕ := fun n ↦ ∑ t ∈ Finset.range n, accFails t
  have hcumLoc : ∀ (n : ℕ) (i : Fin M),
      E.εLocIn (τ₂ + n) i ≤ Real.exp (-T.ϱ_ε / Real.sqrt M) ^ (Sacc n) * E.εLocIn τ₂ i ∧
      E.bLocIn τ₂ i + Sacc n ≤ E.bLocIn (τ₂ + n) i := by
    intro n; induction n with
    | zero => intro i; simp [Sacc]
    | succ n ih =>
      intro i
      obtain ⟨hεn, hbn⟩ := ih i
      have hz := descentLoopTrace_zero_fails_eq (E.loop (τ₂ + n))
        (hτ₂ (τ₂ + n) (Nat.le_add_right τ₂ n)).1
      let tr := (E.loop (τ₂ + n)).inner 0
      have hεStart : ∀ j, 0 < (E.loop (τ₂ + n)).εLocStart 0 j := by
        rw [(E.loop (τ₂ + n)).εLocStart_zero]; exact E.εLocIn_pos (τ₂ + n)
      have hacc := accuracyLoopTrace_invariants tr hεStart (Fin.last tr.numFails) i
      have hεStep : tr.εLoc (Fin.last tr.numFails) i ≤
          Real.exp (-T.ϱ_ε / Real.sqrt M) ^ tr.numFails * E.εLocIn (τ₂ + n) i :=
        hacc.2.1.trans_eq (by rw [Fin.val_last, congrFun (E.loop (τ₂ + n)).εLocStart_zero i])
      have hbStep : E.bLocIn (τ₂ + n) i + tr.numFails ≤ tr.bLoc (Fin.last tr.numFails) i := by
        have hb := hacc.2.2.2
        rwa [Fin.val_last, congrFun (E.loop (τ₂ + n)).bLocStart_zero i] at hb
      have hSsucc : Sacc (n + 1) = Sacc n + tr.numFails := Finset.sum_range_succ _ n
      rw [← add_assoc, E.εLoc_carry (τ₂ + n), E.bLoc_carry (τ₂ + n), hz.2.2.2.1, hz.2.2.2.2,
        hSsucc]
      refine ⟨(hεStep.trans (mul_le_mul_of_nonneg_left hεn (by positivity))).trans_eq
        (by rw [← mul_assoc, ← pow_add, add_comm tr.numFails]), ?_⟩
      dsimp only [tr] at hbStep ⊢; omega
  set Kacc := accuracyLoopMaxFails γ_RH γ_C t_C Υ_U T.μ T.ϱ_ε εStar (E.εLocIn τ₂)
  have hSaccBdd : ∀ n : ℕ, Sacc n ≤ Kacc := by
    intro n; induction n with
    | zero => simp [Sacc]
    | succ n ih =>
      by_contra hgt; push Not at hgt
      let tr := (E.loop (τ₂ + n)).inner 0
      rw [show Sacc (n + 1) = Sacc n + tr.numFails from Finset.sum_range_succ _ n] at hgt
      let k : Fin tr.numFails := ⟨Kacc - Sacc n, by omega⟩
      have hKeq : Sacc n + k.val = Kacc := by simp [k]; omega
      have h0 : (E.loop (τ₂ + n)).numDescentFails = 0 := (hτ₂ (τ₂ + n) (Nat.le_add_right τ₂ n)).1
      have hεEq : (E.loop (τ₂ + n)).ε 0 = εStar := by
        have hlast : Fin.last (E.loop (τ₂ + n)).numDescentFails = 0 := Fin.ext (by simp [h0])
        rw [← hlast, ← AOTDExecution.ε_def]; exact (hτ₂ (τ₂ + n) (Nat.le_add_right τ₂ n)).2.2.2
      have hεStart : ∀ j, 0 < (E.loop (τ₂ + n)).εLocStart 0 j := by
        rw [(E.loop (τ₂ + n)).εLocStart_zero]; exact E.εLocIn_pos (τ₂ + n)
      obtain ⟨hbK, hεK⟩ := thresholds_at_accuracyLoopMaxFails hM hγRH hγC ht1 hΥ hμ0 T.ϱ_ε_pos
        hεStarPos (E.εLocIn τ₂) (E.εLocIn_pos τ₂) (le_rfl : Kacc ≤ Kacc)
      have hpass : globalAccuracyCond (blockDiagHessian (E.B (τ₂ + n)))
          (ocp.constraintJac (kktPrimal (E.w (τ₂ + n)))) γ_RH εStar (ocp.gradL (E.w (τ₂ + n)))
          (composeDirections P hM (tr.bLoc k.castSucc) (tr.dLoc k.castSucc)) := by
        refine globalAccuracyCond_of_local_thresholds P hM hRH hCtrl hBdd hDyn hμ hεStarPos
          (τ₂ + n) (tr.bLoc k.castSucc) (tr.εLoc k.castSucc)
          (fun i ↦ (accuracyLoopTrace_invariants tr hεStart k.castSucc i).1.le)
          (tr.dLoc k.castSucc) (tr.local_res k.castSucc) (fun i ↦ ?_) (fun i ↦ ?_)
        · have hb := (accuracyLoopTrace_invariants tr hεStart k.castSucc i).2.2.2
          rw [congrFun (E.loop (τ₂ + n)).bLocStart_zero i] at hb
          have hbn := (hcumLoc n i).2
          have hb_ge : Kacc ≤ tr.bLoc k.castSucc i := by simp only [Fin.val_castSucc] at hb; omega
          exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
            (dirErrRate_pos hγRH hγC ht1 hΥ hμ0).le (dirErrRate_lt_one hγRH hγC ht1 hΥ hμ0).le
            hb_ge) (dirErrConst1_pos hγRH hγC ht1 hΥ hμ0).le).trans (hbK i)
        · have hεk := (accuracyLoopTrace_invariants tr hεStart k.castSucc i).2.1
          have hεk' : tr.εLoc k.castSucc i ≤
              Real.exp (-T.ϱ_ε / Real.sqrt M) ^ k.val * E.εLocIn (τ₂ + n) i :=
            hεk.trans_eq (by rw [Fin.val_castSucc, congrFun (E.loop (τ₂ + n)).εLocStart_zero i])
          have hε_le : tr.εLoc k.castSucc i ≤
              Real.exp (-T.ϱ_ε / Real.sqrt M) ^ Kacc * E.εLocIn τ₂ i :=
            (hεk'.trans (mul_le_mul_of_nonneg_left (hcumLoc n i).1 (by positivity))).trans_eq
              (by rw [← mul_assoc, ← pow_add, add_comm k.val, hKeq])
          exact (mul_le_mul_of_nonneg_left hε_le
            (dirErrConst2_pos hγRH hγC ht1 hΥ hμ0).le).trans (hεK i)
      rw [← hεEq] at hpass
      exact tr.fail_before k hpass
  obtain ⟨n₃, hn₃⟩ := eventually_zero_of_sum_bdd accFails Kacc hSaccBdd
  set τBar := τ₂ + n₃
  have hlocStep : ∀ τ ≥ τBar, E.εLoc τ = E.εLocIn τ ∧ E.bLoc τ = E.bLocIn τ ∧
      E.εLocIn (τ + 1) = E.εLocIn τ ∧ E.bLocIn (τ + 1) = E.bLocIn τ := fun τ hτ ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hτ
    have hz := descentLoopTrace_zero_fails_eq (E.loop (τBar + m)) (hτ₂ (τBar + m) (by omega)).1
    have hacc0 : ((E.loop (τBar + m)).inner 0).numFails = 0 := by
      have h : ((E.loop (τ₂ + (n₃ + m))).inner 0).numFails = 0 :=
        hn₃ (n₃ + m) (Nat.le_add_right n₃ m)
      have heq : τ₂ + (n₃ + m) = τBar + m := by simp [τBar, add_assoc]
      rwa [heq] at h
    have hlastAcc : Fin.last ((E.loop (τBar + m)).inner 0).numFails = 0 := Fin.ext (by simp [hacc0])
    have hεEq : ((E.loop (τBar + m)).inner 0).εLoc
        (Fin.last ((E.loop (τBar + m)).inner 0).numFails) = E.εLocIn (τBar + m) := by
      rw [hlastAcc, ((E.loop (τBar + m)).inner 0).εLoc_zero, (E.loop (τBar + m)).εLocStart_zero]
    have hbEq : ((E.loop (τBar + m)).inner 0).bLoc
        (Fin.last ((E.loop (τBar + m)).inner 0).numFails) = E.bLocIn (τBar + m) := by
      rw [hlastAcc, ((E.loop (τBar + m)).inner 0).bLoc_zero, (E.loop (τBar + m)).bLocStart_zero]
    exact ⟨by rw [AOTDExecution.εLoc_def, hz.2.2.2.1, hεEq],
      by rw [AOTDExecution.bLoc_def, hz.2.2.2.2, hbEq],
      by rw [E.εLoc_carry (τBar + m), hz.2.2.2.1, hεEq],
      by rw [E.bLoc_carry (τBar + m), hz.2.2.2.2, hbEq]⟩
  have hlocConst : ∀ n : ℕ,
      E.εLocIn (τBar + n) = E.εLocIn τBar ∧ E.bLocIn (τBar + n) = E.bLocIn τBar := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hs := hlocStep (τBar + n) (Nat.le_add_right τBar n)
      exact ⟨by rw [← add_assoc, hs.2.2.1, ih.1], by rw [← add_assoc, hs.2.2.2, ih.2]⟩
  have hbase := hlocStep τBar le_rfl
  refine ⟨τBar, fun τ hτ ↦ ?_, ⟨E.ε_pos τBar hγRH fun t _ ↦ hσAll t, E.ε_lt_one τBar hγRH
    (hσAll τBar)⟩, E.εLoc_pos τBar⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hτ
  have h2 := hτ₂ (τBar + n) (by omega); have h2' := hτ₂ τBar (Nat.le_add_right τ₂ n₃)
  have hls := hlocStep (τBar + n) (Nat.le_add_right τBar n); have hlc := hlocConst n
  refine ⟨h2.2.1.trans h2'.2.1.symm, h2.2.2.1.trans h2'.2.2.1.symm,
    h2.2.2.2.trans h2'.2.2.2.symm, fun i ↦ ?_, E.descent_holds (τBar + n)⟩
  exact ⟨congrFun (hls.1.trans (hlc.1.trans hbase.1.symm)) i,
    congrFun (hls.2.1.trans (hlc.2.trans hbase.2.1.symm)) i⟩

end Lemma4

end Papers.arxiv_2609_33206
