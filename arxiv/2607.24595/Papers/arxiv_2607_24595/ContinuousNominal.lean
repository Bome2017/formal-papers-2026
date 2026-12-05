module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kang-Kang Zhang, Emilia Fridman, Pengfei
   Wang, "Fixed-time stabilization of systems with nilpotent matrices in the presence of large
   unknown delays", arXiv:2607.24595 (v3), https://arxiv.org/abs/2607.24595. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2607_24595.ContinuousDefs

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time Nominal Fixed-Time Stabilization (Section 2.1, Theorem 1)

Formalization of Section 2.1 (*Unknown Constant Delay: Nominal Case*) of `arXiv:2607.24595v3`
(`paper.tex:156-376`, *Fixed-time stabilization of systems with nilpotent matrices in the presence
of large unknown delays*), building on Definitions 1–2 (`IsAdmissibleWeight`, `IsCtFixedTimeISS`
in `ContinuousDefs`) and proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* **Assumption 1 (`\label{ass0}`, `paper.tex:197-210`)**:
  `Papers.arxiv_2607_24595.CtNominalAssump` (`q ≤ n`, `A ^ q = 0`, `A ^ (q - 1) ≠ 0`, and
  Kalman controllability of `(A, B₀)`), `Papers.arxiv_2607_24595.ctKalmanMatrix`,
  `Papers.arxiv_2607_24595.isControllable_iff_rank_ctKalmanMatrix_of_pow_eq_zero`,
  `Papers.arxiv_2607_24595.CtNominalAssump.kalman_rank_eq`, and
  `Papers.arxiv_2607_24595.isControllable_iff_rank_eq_of_nilpotent`.
* **Nominal period steps (`paper.tex:251-292`)**:
  `Papers.arxiv_2607_24595.ctNominal_eq_of_mem_wait_Icc`,
  `Papers.arxiv_2607_24595.ctNominal_eq_of_mem_act_Icc`,
  `Papers.arxiv_2607_24595.ctNominal_step_three_mul`, and
  `Papers.arxiv_2607_24595.ctNominal_three_mul` for arbitrary admissible weights `S`.
* **Theorem 1 (`\label{vv}`, `paper.tex:234-299`) & Remark 2
  (`paper.tex:303-313`)**:
  `Papers.arxiv_2607_24595.ctNominal_fixedTime_stabilization` (`x t = 0` and `u t = 0` for
  all `t ≥ 3 * q * h`), `Papers.arxiv_2607_24595.nominalClosedLoopTraj`,
  `Papers.arxiv_2607_24595.isCtSol_nominalClosedLoopTraj`,
  `Papers.arxiv_2607_24595.ctNominal_sol_unique`,
  `Papers.arxiv_2607_24595.ctNominal_fixedTime_iss_zeroDist`, and
  `Papers.arxiv_2607_24595.ctNominal_remark2_uniform_settlingTime`.
* **Remark 1 (`paper.tex:300-302`)**:
  `Papers.arxiv_2607_24595.rank_ctKalmanMatrix_conj`,
  `Papers.arxiv_2607_24595.ctNominalAssump_conj_iff`,
  `Papers.arxiv_2607_24595.IsCtSol.conj`, `Papers.arxiv_2607_24595.integratorChainA`,
  `Papers.arxiv_2607_24595.integratorChainB`,
  `Papers.arxiv_2607_24595.ctNominalAssump_integratorChain`,
  `Papers.arxiv_2607_24595.CtNominalAssump.eq_dim_of_singleInput`,
  `Papers.arxiv_2607_24595.exists_integratorChain_conj_singleInput`,
  `Papers.arxiv_2607_24595.isCtSol_exists_integratorChain_conj`,
  `Papers.arxiv_2607_24595.exists_integratorChain_conj_of_cyclicInput`,
  `Papers.arxiv_2607_24595.isCtSol_exists_integratorChain_conj_of_cyclicInput`, and
  `Papers.arxiv_2607_24595.not_exists_single_integratorChain_conj_twoByTwo_zero`.
-/

public section

namespace Papers.arxiv_2607_24595

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

section NominalAssumption

/-- **Assumption 1 (`\label{ass0}`, `paper.tex:197-200`)**: `(A, B₀)` is controllable and `A` is
nilpotent with nilpotency index `q ≤ n`, namely, `A ^ q = 0` and `A ^ (q - 1) ≠ 0`. -/
def CtNominalAssump {n m : ℕ} (q : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  Matrix.IsControllable A B₀ ∧ q ≤ n ∧ A ^ q = 0 ∧ A ^ (q - 1) ≠ 0

/-- Defining proposition for `CtNominalAssump`. -/
theorem ctNominalAssump_def {n m : ℕ} (q : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) :
    CtNominalAssump q A B₀ =
      (Matrix.IsControllable A B₀ ∧ q ≤ n ∧ A ^ q = 0 ∧ A ^ (q - 1) ≠ 0) := by rfl

/-- Characterization of `CtNominalAssump`. -/
@[simp]
theorem ctNominalAssump_iff {n m : ℕ} (q : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) :
    CtNominalAssump q A B₀ ↔
      Matrix.IsControllable A B₀ ∧ q ≤ n ∧ A ^ q = 0 ∧ A ^ (q - 1) ≠ 0 := Iff.rfl

/-- Controllability of `(A, B₀)` extracted from `CtNominalAssump q A B₀`. -/
theorem CtNominalAssump.isControllable {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} (h : CtNominalAssump q A B₀) :
    Matrix.IsControllable A B₀ := h.1

/-- Nilpotency index bound `q ≤ n` extracted from `CtNominalAssump q A B₀`. -/
theorem CtNominalAssump.index_le {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} (h : CtNominalAssump q A B₀) : q ≤ n := h.2.1

/-- Nilpotency `A ^ q = 0` extracted from `CtNominalAssump q A B₀`. -/
theorem CtNominalAssump.pow_q_eq_zero {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} (h : CtNominalAssump q A B₀) : A ^ q = 0 := h.2.2.1

/-- Minimality witness `A ^ (q - 1) ≠ 0` extracted from `CtNominalAssump q A B₀`. -/
theorem CtNominalAssump.pow_pred_ne_zero {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} (h : CtNominalAssump q A B₀) : A ^ (q - 1) ≠ 0 := h.2.2.2

/-- Positivity of `q` and `n` from `CtNominalAssump q A B₀`. -/
theorem CtNominalAssump.pos_index {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} (h : CtNominalAssump q A B₀) : 1 ≤ q ∧ 1 ≤ n := by
  have hq : 1 ≤ q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    have h1 := h.2.2.1; have h2 := h.2.2.2
    rw [hq0] at h1 h2; rw [Nat.zero_sub] at h2
    exact h2 h1
  exact ⟨hq, hq.trans h.2.1⟩

/-- Every matrix satisfying `CtNominalAssump q A B₀` satisfies `A ^ n = 0`. -/
theorem CtNominalAssump.pow_n_eq_zero {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} (h : CtNominalAssump q A B₀) : A ^ n = 0 := by
  have hpow : A ^ n = A ^ (q + (n - q)) := congrArg (A ^ ·) (Nat.add_sub_of_le h.2.1).symm
  rw [hpow, pow_add, h.2.2.1, zero_mul]

/-- Minimality of the nilpotency index `q`: `A ^ k ≠ 0` for all `k < q`. -/
theorem CtNominalAssump.pow_ne_zero_of_lt {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} (h : CtNominalAssump q A B₀) {k : ℕ} (hk : k < q) :
    A ^ k ≠ 0 := by
  intro hk0
  have hle : k ≤ q - 1 := by omega
  exact h.pow_pred_ne_zero (by rw [← Nat.add_sub_of_le hle, pow_add, hk0, zero_mul])

/-- Truncated `k`-step Kalman controllability matrix
$[B_0, A B_0, \ldots, A^{k-1} B_0] \in \mathbb{R}^{n \times km}$ (`paper.tex:204-209`). -/
def ctKalmanMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) : Matrix (Fin n) (Fin k × Fin m) ℝ :=
  Matrix.of fun i p ↦ (A ^ (p.1 : ℕ) * B₀) i p.2

/-- Defining expression for `ctKalmanMatrix`. -/
theorem ctKalmanMatrix_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    ctKalmanMatrix A B₀ k = Matrix.of fun i p ↦ (A ^ (p.1 : ℕ) * B₀) i p.2 := by rfl

/-- Entrywise evaluation of `ctKalmanMatrix`. -/
@[simp]
theorem ctKalmanMatrix_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) (i : Fin n) (p : Fin k × Fin m) :
    ctKalmanMatrix A B₀ k i p = (A ^ (p.1 : ℕ) * B₀) i p.2 := by rfl

/-- Column space of the truncated Kalman matrix `ctKalmanMatrix A B₀ k` equals
`Matrix.reachableSubmoduleUpTo A B₀ k`. -/
theorem range_ctKalmanMatrix_eq_reachableSubmoduleUpTo {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    LinearMap.range (ctKalmanMatrix A B₀ k).mulVecLin = Matrix.reachableSubmoduleUpTo A B₀ k := by
  refine le_antisymm ?_ ?_
  · rintro y ⟨u, rfl⟩
    have hsum : ctKalmanMatrix A B₀ k *ᵥ u =
        ∑ t : Fin k, (A ^ (t : ℕ) * B₀) *ᵥ fun c ↦ u (t, c) := by
      ext i; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]
    rw [Matrix.mulVecLin_apply, hsum]
    exact Submodule.sum_mem _ fun t _ ↦
      Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo t.isLt (fun c ↦ u (t, c))
  · rw [Matrix.reachableSubmoduleUpTo_def]
    refine iSup₂_le fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rintro y ⟨v, rfl⟩
    refine ⟨fun p ↦ if p.1 = ⟨j, hjk⟩ then v p.2 else 0, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      ctKalmanMatrix_apply]
    rw [Finset.sum_eq_single ⟨j, hjk⟩
      (fun t _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp

/-- When `A ^ q = 0`, the `q`-step reachable submodule already equals the full reachable
submodule `Matrix.reachableSubmodule A B₀`. -/
theorem reachableSubmoduleUpTo_eq_of_pow_eq_zero {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (hA : A ^ q = 0) :
    Matrix.reachableSubmoduleUpTo A B₀ q = Matrix.reachableSubmodule A B₀ := by
  refine le_antisymm (Matrix.reachableSubmoduleUpTo_le_reachableSubmodule A B₀ q)
    (iSup_le fun k ↦ ?_)
  by_cases hk : k < q
  · exact Matrix.range_pow_mul_le_reachableSubmoduleUpTo hk
  · have hpow : A ^ k = 0 := by
      rw [← Nat.add_sub_of_le (Nat.le_of_not_lt hk), pow_add, hA, zero_mul]
    rintro y ⟨v, rfl⟩; simp [hpow]

/-- When `A ^ q = 0` and `q ≤ k`, `Matrix.reachableSubmoduleUpTo A B₀ k` stabilizes at `q`. -/
theorem reachableSubmoduleUpTo_eq_of_pow_eq_zero_le {n m q k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (B₀ : Matrix (Fin n) (Fin m) ℝ) (hA : A ^ q = 0)
    (hq : q ≤ k) :
    Matrix.reachableSubmoduleUpTo A B₀ k = Matrix.reachableSubmoduleUpTo A B₀ q :=
  le_antisymm
    ((Matrix.reachableSubmoduleUpTo_le_reachableSubmodule A B₀ k).trans
      (reachableSubmoduleUpTo_eq_of_pow_eq_zero B₀ hA).ge)
    (Matrix.reachableSubmoduleUpTo_mono A B₀ hq)

private lemma range_mulVecLin_eq_top_iff_rank {n : ℕ} {κ : Type*} [Fintype κ]
    (M : Matrix (Fin n) κ ℝ) :
    LinearMap.range M.mulVecLin = ⊤ ↔ M.rank = n := by
  rw [Matrix.rank]
  refine ⟨fun h ↦ by rw [h, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin],
    fun h ↦ Submodule.eq_top_of_finrank_eq
      (by rw [h, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])⟩

/-- `(A, B₀)` is controllable iff the `n`-step Kalman controllability matrix
`[B₀, A B₀, ..., A^{n-1} B₀]` has rank `n`. -/
theorem isControllable_iff_rank_ctKalmanMatrix_dim {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) :
    Matrix.IsControllable A B₀ ↔ (ctKalmanMatrix A B₀ n).rank = n := by
  rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Fintype.card_fin,
    ← range_ctKalmanMatrix_eq_reachableSubmoduleUpTo, range_mulVecLin_eq_top_iff_rank]

/-- When `A ^ q = 0`, `(A, B₀)` is controllable iff the truncated Kalman controllability matrix
`[B₀, A B₀, ..., A^{q-1} B₀]` has rank `n`. -/
theorem isControllable_iff_rank_ctKalmanMatrix_of_pow_eq_zero {n m q : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (B₀ : Matrix (Fin n) (Fin m) ℝ) (hA : A ^ q = 0) :
    Matrix.IsControllable A B₀ ↔ (ctKalmanMatrix A B₀ q).rank = n := by
  rw [Matrix.isControllable_iff, ← reachableSubmoduleUpTo_eq_of_pow_eq_zero B₀ hA,
    ← range_ctKalmanMatrix_eq_reachableSubmoduleUpTo, range_mulVecLin_eq_top_iff_rank]

/-- When `A ^ q = 0` and `q ≤ k`, the `k`-step and `q`-step truncated Kalman controllability
matrices have the same rank. -/
theorem rank_ctKalmanMatrix_eq_of_pow_eq_zero {n m q k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (hA : A ^ q = 0) (hq : q ≤ k) :
    (ctKalmanMatrix A B₀ k).rank = (ctKalmanMatrix A B₀ q).rank := by
  rw [Matrix.rank, Matrix.rank, range_ctKalmanMatrix_eq_reachableSubmoduleUpTo,
    range_ctKalmanMatrix_eq_reachableSubmoduleUpTo,
    reachableSubmoduleUpTo_eq_of_pow_eq_zero_le B₀ hA hq]

/-- **Kalman rank condition equivalence (`paper.tex:201-210`)**: whenever `A ^ q = 0`, `(A, B₀)`
is controllable iff `rank [B₀, A B₀, ..., A^{n-1} B₀] = n` and
`rank [B₀, A B₀, ..., A^{q-1} B₀] = n`. -/
theorem isControllable_iff_rank_eq_of_nilpotent {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (hA : A ^ q = 0) :
    Matrix.IsControllable A B₀ ↔
      (ctKalmanMatrix A B₀ n).rank = n ∧ (ctKalmanMatrix A B₀ q).rank = n := by
  have hfull := isControllable_iff_rank_ctKalmanMatrix_dim A B₀
  have htrunc := isControllable_iff_rank_ctKalmanMatrix_of_pow_eq_zero B₀ hA
  exact ⟨fun h ↦ ⟨hfull.mp h, htrunc.mp h⟩, fun h ↦ htrunc.mpr h.2⟩

/-- **Kalman rank equality under Assumption 1 (`paper.tex:204-209`)**:
`rank [B₀, A B₀, ..., A^{n-1} B₀] = rank [B₀, A B₀, ..., A^{q-1} B₀] = n`. -/
theorem CtNominalAssump.kalman_rank_eq {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} (h : CtNominalAssump q A B₀) :
    (ctKalmanMatrix A B₀ n).rank = n ∧ (ctKalmanMatrix A B₀ q).rank = n :=
  (isControllable_iff_rank_eq_of_nilpotent B₀ h.pow_q_eq_zero).mp h.isControllable

/-- Chained Kalman rank equality under Assumption 1 (`paper.tex:204-209`):
`rank [B₀, A B₀, ..., A^{n-1} B₀] = rank [B₀, A B₀, ..., A^{q-1} B₀]` and both equal `n`. -/
theorem CtNominalAssump.kalman_rank_equality {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} (h : CtNominalAssump q A B₀) :
    (ctKalmanMatrix A B₀ n).rank = (ctKalmanMatrix A B₀ q).rank ∧
      (ctKalmanMatrix A B₀ q).rank = n := by
  obtain ⟨hn, hq⟩ := h.kalman_rank_eq
  exact ⟨hn.trans hq.symm, hq⟩

/-- Rank characterization of Assumption 1 (`\label{ass0}`, `paper.tex:197-210`). -/
theorem ctNominalAssump_iff_rank_eq {n m : ℕ} (q : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) :
    CtNominalAssump q A B₀ ↔
      ((ctKalmanMatrix A B₀ n).rank = n ∧ (ctKalmanMatrix A B₀ q).rank = n) ∧
        q ≤ n ∧ A ^ q = 0 ∧ A ^ (q - 1) ≠ 0 :=
  ⟨fun h ↦ ⟨h.kalman_rank_eq, h.index_le, h.pow_q_eq_zero, h.pow_pred_ne_zero⟩,
    fun ⟨hrank, hqn, hAq, hApred⟩ ↦
      ⟨(isControllable_iff_rank_eq_of_nilpotent B₀ hAq).mpr hrank, hqn, hAq, hApred⟩⟩

end NominalAssumption

section NominalTrajectorySteps

private lemma three_mul_nat_cast (l : ℕ) (h : ℝ) : ((3 * l : ℕ) : ℝ) * h = 3 * (l : ℝ) * h := by
  push_cast; ring

private lemma three_mul_add_two_sub_three_mul (l : ℕ) (h : ℝ) :
    ((3 * l + 2 : ℕ) : ℝ) * h - 3 * (l : ℝ) * h = 2 * h := by
  push_cast; ring

private lemma three_mul_add_three_sub_three_mul (l : ℕ) (h : ℝ) :
    ((3 * l + 3 : ℕ) : ℝ) * h - 3 * (l : ℝ) * h = 3 * h := by
  push_cast; ring

private lemma floor_div_three_mul_bounds {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    ((3 * Nat.floor (t / (3 * h)) : ℕ) : ℝ) * h ≤ t ∧
      t < ((3 * Nat.floor (t / (3 * h)) + 3 : ℕ) : ℝ) * h := by
  have h3h : 0 < 3 * h := by positivity
  have h1 := (le_div_iff₀ h3h).mp (Nat.floor_le (div_nonneg ht h3h.le))
  have h2 := (div_lt_iff₀ h3h).mp (Nat.lt_floor_add_one (t / (3 * h)))
  exact ⟨by push_cast; linarith, by push_cast; linarith⟩

private lemma lt_three_mul_floor_succ {h t : ℝ} (hh : 0 < h) :
    t < ((3 * (Nat.floor (t / (3 * h)) + 1) : ℕ) : ℝ) * h := by
  have h3h : 0 < 3 * h := by positivity
  have h2 := (div_lt_iff₀ h3h).mp (Nat.lt_floor_add_one (t / (3 * h)))
  push_cast; linarith

private lemma delayed_mem_wait_Icc {h τ₀ s : ℝ} {l : ℕ} (hτ₀_nonneg : 0 ≤ τ₀) (hτ₀_le : τ₀ ≤ h)
    (hs : s ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    s - h - τ₀ ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h) := by
  refine ⟨?_, ?_⟩ <;> [have := hs.1; have := hs.2] <;> push_cast at * <;> linarith

private lemma integral_exp_ctControl_wait_eq_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) {h t : ℝ} (y : ℝ → EuclideanSpace ℝ (Fin n))
    (hh : 0 < h) {l : ℕ}
    (ht : t ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h)) :
    (∫ s in (((3 * l : ℕ) : ℝ) * h)..t,
      matMulVec (NormedSpace.exp ((t - s) • A)) (matMulVec B₀ (ctControl A B₀ S h y s))) = 0 := by
  have h0 : ∀ s ∈ Set.uIcc (((3 * l : ℕ) : ℝ) * h) t,
      matMulVec (NormedSpace.exp ((t - s) • A)) (matMulVec B₀ (ctControl A B₀ S h y s)) = 0 := by
    intro s hs; rw [Set.uIcc_of_le ht.1] at hs
    rw [ctControl_eq_zero_of_mem_Icc A B₀ S _ hh ⟨hs.1, hs.2.trans ht.2⟩,
      matMulVec_zero, matMulVec_zero]
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : EuclideanSpace ℝ (Fin n))) h0,
    intervalIntegral.integral_zero]

private lemma intervalIntegrable_ctControl_measConst_act {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ}
    {h τ₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)} (hS : IsAdmissibleWeight h S)
    (hτ₀_nonneg : 0 ≤ τ₀) (hτ₀_le : τ₀ ≤ h) (hx : ContinuousOn x (Set.Ici 0)) (l : ℕ) :
    IntervalIntegrable (fun s ↦ matMulVec B₀ (ctControl A B₀ S h (ctMeasConst τ₀ x 0) s))
      volume (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h) := by
  have hh := hS.pos_h
  let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h; let b : ℝ := ((3 * l + 3 : ℕ) : ℝ) * h
  have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
  have ha_nonneg : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hy_cont : ContinuousOn (fun s ↦ ctMeasConst τ₀ x 0 (s - h)) (Set.Icc a b) := by
    have hshift : ContinuousOn (fun s ↦ x (s - h - τ₀)) (Set.Icc a b) :=
      hx.comp ((continuous_id'.sub continuous_const).sub continuous_const).continuousOn
        fun s hs ↦ (mul_nonneg (Nat.cast_nonneg (3 * l)) hh.le).trans
          (delayed_mem_wait_Icc hτ₀_nonneg hτ₀_le hs).1
    refine hshift.congr fun s hs ↦ ?_
    have hpos : 0 < s - h := by
      have h0 : (0 : ℝ) < ((3 * l + 1 : ℕ) : ℝ) * h := mul_pos (Nat.cast_pos.mpr (by omega)) hh
      have := hs.1; dsimp only [a] at this; push_cast at this h0; linarith
    rw [ctMeasConst_of_pos hpos, Pi.zero_apply, add_zero]
  have hy_int : IntervalIntegrable (fun s ↦ ctMeasConst τ₀ x 0 (s - h)) volume a b :=
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hab])
  exact intervalIntegrable_continuousOn_matMulVec continuousOn_const
    (intervalIntegrable_ctControl A B₀ _ hS ha_nonneg hab hy_int)

private lemma act_forcing_integrand_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τ₀ t s : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hS : IsAdmissibleWeight h S)
    (hτ₀_nonneg : 0 ≤ τ₀) (hτ₀_le : τ₀ ≤ h) {l : ℕ}
    (hwait : ∀ r ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h),
      x r = matMulVec (NormedSpace.exp ((r - 3 * (l : ℝ) * h) • A))
        (x (((3 * l : ℕ) : ℝ) * h)))
    (hs : s ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    matMulVec (NormedSpace.exp ((t - s) • A))
        (matMulVec B₀ (ctControl A B₀ S h (ctMeasConst τ₀ x 0) s)) =
      matMulVec (-NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A) *
        (S (s - 3 * (l : ℝ) * h) •
          (NormedSpace.exp ((-(s - 3 * (l : ℝ) * h)) • A) * B₀ * B₀ᵀ *
            NormedSpace.exp ((-(s - 3 * (l : ℝ) * h)) • Aᵀ)) *
          (ctGramian A B₀ S h)⁻¹ * NormedSpace.exp ((-τ₀) • A)))
        (x (((3 * l : ℕ) : ℝ) * h)) := by
  have hh := hS.pos_h
  let x_l := x (((3 * l : ℕ) : ℝ) * h); let r := s - 3 * (l : ℝ) * h
  have hx_del : x (s - h - τ₀) = matMulVec (NormedSpace.exp ((r - h - τ₀) • A)) x_l := by
    rw [hwait (s - h - τ₀) (delayed_mem_wait_Icc hτ₀_nonneg hτ₀_le hs),
      show s - h - τ₀ - 3 * (l : ℝ) * h = r - h - τ₀ by dsimp only [r]; ring]
  have hr_nonneg : 0 ≤ r := by
    have := hs.1; dsimp only [r]; push_cast at this; linarith
  have hw_per : S s = S r := by
    rw [show s = r + 3 * (l : ℝ) * h by dsimp only [r]; ring, hS.add_three_mul l hr_nonneg]
  have hu_s : ctControl A B₀ S h (ctMeasConst τ₀ x 0) s =
      -(S r) • matMulVec (ctGainBlock A B₀ S h r)
        (matMulVec (NormedSpace.exp ((r - h - τ₀) • A)) x_l) := by
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · rw [ctControl_eq_zero_of_mem_Icc A B₀ S _ hh ⟨by push_cast; linarith, le_rfl⟩,
        ← hw_per, hS.eq_zero_of_two_mul_add l, neg_zero, zero_smul]
    · rw [ctControl_eq_block_measConst A B₀ x 0 hS ⟨hlt, hs.2⟩, Pi.zero_apply, add_zero, hx_del,
        hw_per]
  rw [hu_s, matMulVec_smul, matMulVec_smul]
  simp only [matMulVec_matMulVec, Matrix.mul_assoc, ctGainBlock_mul_exp]
  rw [← smul_matMulVec]
  congr 1
  have hsplit : NormedSpace.exp ((t - s) • A) =
      NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A) * NormedSpace.exp ((-r) • A) := by
    rw [← exp_smul_add, show (t - 3 * (l : ℝ) * h) + -r = t - s by dsimp only [r]; ring]
  rw [hsplit, Matrix.smul_mul, Matrix.mul_smul, neg_smul, neg_mul, smul_neg]
  dsimp only [r]; simp only [Matrix.mul_assoc]

private lemma continuousOn_weightedGramianCore {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h : ℝ} (hS : IsAdmissibleWeight h S) :
    ContinuousOn (fun r : ℝ ↦
      S r • (NormedSpace.exp ((-r) • A) * B₀ * B₀ᵀ * NormedSpace.exp ((-r) • Aᵀ)))
      (Set.Icc (2 * h) (3 * h)) := by
  have hmul : Continuous fun r : ℝ ↦
      NormedSpace.exp ((-r) • A) * (B₀ * B₀ᵀ) * NormedSpace.exp ((-r) • Aᵀ) :=
    (((continuous_exp_smul A).comp continuous_neg).mul continuous_const).mul
      ((continuous_exp_smul Aᵀ).comp continuous_neg)
  rw [show (fun r : ℝ ↦ S r • (NormedSpace.exp ((-r) • A) * B₀ * B₀ᵀ * NormedSpace.exp ((-r) • Aᵀ)))
      = fun r : ℝ ↦ S r • (NormedSpace.exp ((-r) • A) * (B₀ * B₀ᵀ) * NormedSpace.exp ((-r) • Aᵀ))
      from funext fun r ↦ by rw [Matrix.mul_assoc (NormedSpace.exp ((-r) • A)) B₀ B₀ᵀ]]
  exact hS.continuousOn_act.smul hmul.continuousOn

private lemma act_interval_formula_of_wait {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) {S : ℝ → ℝ} {h τ₀ t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hS : IsAdmissibleWeight h S)
    (hτ₀_nonneg : 0 ≤ τ₀) (hτ₀_le : τ₀ ≤ h) {l : ℕ}
    (hwait : ∀ r ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h),
      x r = matMulVec (NormedSpace.exp ((r - 3 * (l : ℝ) * h) • A))
        (x (((3 * l : ℕ) : ℝ) * h)))
    (ht : t ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    matMulVec (NormedSpace.exp ((t - ((3 * l + 2 : ℕ) : ℝ) * h) • A))
        (x (((3 * l + 2 : ℕ) : ℝ) * h)) +
      (∫ s in (((3 * l + 2 : ℕ) : ℝ) * h)..t,
        matMulVec (NormedSpace.exp ((t - s) • A))
          (matMulVec B₀ (ctControl A B₀ S h (ctMeasConst τ₀ x 0) s))) =
    matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A) * ctDelta A B₀ S h τ₀ l t)
      (x (((3 * l : ℕ) : ℝ) * h)) := by
  have hh := hS.pos_h
  let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h; let x_l := x (((3 * l : ℕ) : ℝ) * h)
  have hhom : matMulVec (NormedSpace.exp ((t - a) • A)) (x a) =
      matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A)) x_l := by
    rw [hwait a ⟨by dsimp only [a]; push_cast; linarith, le_rfl⟩, matMulVec_matMulVec,
      ← exp_smul_add, show (t - a) + (a - 3 * (l : ℝ) * h) = t - 3 * (l : ℝ) * h by ring]
  let p : ℝ → Matrix (Fin n) (Fin n) ℝ := fun r ↦
    S r • (NormedSpace.exp ((-r) • A) * B₀ * B₀ᵀ * NormedSpace.exp ((-r) • Aᵀ))
  let M₀ : Matrix (Fin n) (Fin n) ℝ := -NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A)
  let R : Matrix (Fin n) (Fin n) ℝ := (ctGramian A B₀ S h)⁻¹ * NormedSpace.exp ((-τ₀) • A)
  let q : ℝ → Matrix (Fin n) (Fin n) ℝ := fun r ↦ M₀ * p r * R
  have hp_cont := continuousOn_weightedGramianCore A B₀ hS
  have hq_cont : ContinuousOn q (Set.Icc (2 * h) (3 * h)) :=
    (continuousOn_const.mul hp_cont).mul continuousOn_const
  have ht_sub_mem : t - 3 * (l : ℝ) * h ∈ Set.Icc (2 * h) (3 * h) :=
    ⟨by have := ht.1; push_cast at this; linarith, by have := ht.2; push_cast at this; linarith⟩
  have hp_int : IntervalIntegrable p volume (2 * h) (t - 3 * (l : ℝ) * h) :=
    (hp_cont.mono (Set.Icc_subset_Icc_right ht_sub_mem.2)).intervalIntegrable_of_Icc ht_sub_mem.1
  have hq_int : IntervalIntegrable q volume (2 * h) (t - 3 * (l : ℝ) * h) :=
    (hq_cont.mono (Set.Icc_subset_Icc_right ht_sub_mem.2)).intervalIntegrable_of_Icc ht_sub_mem.1
  have hint_eq : (∫ s in a..t, matMulVec (NormedSpace.exp ((t - s) • A))
        (matMulVec B₀ (ctControl A B₀ S h (ctMeasConst τ₀ x 0) s))) =
      ∫ s in a..t, matMulVec (q (s - 3 * (l : ℝ) * h)) x_l := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    rw [act_forcing_integrand_eq A B₀ (t := t) hS hτ₀_nonneg hτ₀_le hwait ⟨hs.1, hs.2.trans ht.2⟩]
    dsimp only [q, M₀, p, R, x_l]; simp only [Matrix.mul_assoc]
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearMap.mk₂ ℝ (fun (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) ↦
        matMulVec M v)
      (fun _ _ _ ↦ add_matMulVec _ _ _) (fun _ _ _ ↦ smul_matMulVec _ _ _)
      (fun _ _ _ ↦ matMulVec_add _ _ _) (fun _ _ _ ↦ matMulVec_smul _ _ _)).flip x_l
      |>.toContinuousLinearMap
  have hshift : (∫ s in a..t, q (s - 3 * (l : ℝ) * h)) =
      ∫ r in (2 * h)..(t - 3 * (l : ℝ) * h), q r := by
    have hc := intervalIntegral.integral_comp_sub_right q (3 * (l : ℝ) * h) (a := a) (b := t)
    rwa [three_mul_add_two_sub_three_mul l h] at hc
  have hcomm : (∫ s in a..t, matMulVec (q (s - 3 * (l : ℝ) * h)) x_l) =
      matMulVec (∫ r in (2 * h)..(t - 3 * (l : ℝ) * h), q r) x_l := by
    change ∫ s in a..t, L (q (s - 3 * (l : ℝ) * h)) = L _
    have hq_shift_int : IntervalIntegrable (fun s ↦ q (s - 3 * (l : ℝ) * h)) volume a t := by
      have h1 := hq_int.comp_sub_right (3 * (l : ℝ) * h)
      rwa [show 2 * h + 3 * (l : ℝ) * h = a by dsimp only [a]; push_cast; ring,
        sub_add_cancel] at h1
    rw [← hshift, ← L.intervalIntegral_comp_comm hq_shift_int]
  have hq_factor : (∫ r in (2 * h)..(t - 3 * (l : ℝ) * h), q r) =
      M₀ * (∫ r in (2 * h)..(t - 3 * (l : ℝ) * h), p r) * R := by
    let LM := (LinearMap.mulLeft ℝ M₀).toContinuousLinearMap
    let LR := (LinearMap.mulRight ℝ R).toContinuousLinearMap
    have hLR_int : IntervalIntegrable (fun r ↦ LR (p r)) volume (2 * h) (t - 3 * (l : ℝ) * h) :=
      ⟨LR.integrable_comp hp_int.1, LR.integrable_comp hp_int.2⟩
    have h1 : (∫ r in (2 * h)..(t - 3 * (l : ℝ) * h), q r) =
        LM (LR (∫ r in (2 * h)..(t - 3 * (l : ℝ) * h), p r)) := by
      rw [← LR.intervalIntegral_comp_comm hp_int, ← LM.intervalIntegral_comp_comm hLR_int]
      exact intervalIntegral.integral_congr fun r _ ↦ by
        change q r = M₀ * (p r * R); dsimp only [q, p, M₀, R]; rw [Matrix.mul_assoc]
    simpa only [LM, LR, LinearMap.coe_toContinuousLinearMap', LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, Matrix.mul_assoc] using h1
  change matMulVec (NormedSpace.exp ((t - a) • A)) (x a) + _ = _
  rw [hhom, hint_eq, hcomm, hq_factor, ← add_matMulVec]
  congr 1
  rw [ctDelta_def, ctDeltaBlock_def, Matrix.mul_sub, Matrix.mul_one]
  dsimp only [M₀, p, R]
  rw [neg_mul, neg_mul, ← sub_eq_add_neg]
  congr 1; simp only [Matrix.mul_assoc]

/-- Waiting-interval trajectory formula (`\label{11}`, `paper.tex:261`): for
$t \in [3lh, (3l+2)h]$, $x(t) = e^{A(t - 3lh)} x(3lh)$. -/
theorem ctNominal_eq_of_mem_wait_Icc {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hh : 0 < h)
    (hx : IsCtSol A B₀ (ctControl A B₀ S h (ctMeasConst τ₀ x 0)) 0 0 x)
    {l : ℕ}
    (ht : t ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h)) :
    x t = matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A))
      (x (((3 * l : ℕ) : ℝ) * h)) := by
  let a : ℝ := ((3 * l : ℕ) : ℝ) * h; let b : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
  have hu_int : IntervalIntegrable
      (fun s ↦ matMulVec B₀ (ctControl A B₀ S h (ctMeasConst τ₀ x 0) s)) volume a b :=
    (intervalIntegrable_const (c := (0 : EuclideanSpace ℝ (Fin n)))).congr fun s hs ↦ by
      rw [Set.uIoc_of_le hab] at hs
      rw [ctControl_eq_zero_of_mem_Icc A B₀ S _ hh (Set.Ioc_subset_Icc_self hs), matMulVec_zero]
  rw [hx.eq_variationOfConstants_forced ha hab hu_int t ht,
    integral_exp_ctControl_wait_eq_zero A B₀ S _ hh ht]
  simp only [Pi.zero_apply, add_zero, matMulVec_zero, intervalIntegral.integral_zero]
  congr 2; dsimp only [a]; rw [three_mul_nat_cast]

/-- Excitation-interval trajectory formula (`\label{6}`, `paper.tex:278`): for
$t \in [(3l+2)h, (3l+3)h]$, $x(t) = e^{A(t - 3lh)} \Delta(t) x(3lh)$. -/
theorem ctNominal_eq_of_mem_act_Icc {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hS : IsAdmissibleWeight h S)
    (hτ₀_nonneg : 0 ≤ τ₀) (hτ₀_le : τ₀ ≤ h)
    (hx : IsCtSol A B₀ (ctControl A B₀ S h (ctMeasConst τ₀ x 0)) 0 0 x)
    {l : ℕ}
    (ht : t ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    x t = matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A) * ctDelta A B₀ S h τ₀ l t)
      (x (((3 * l : ℕ) : ℝ) * h)) := by
  have hh := hS.pos_h
  let a : ℝ := ((3 * l + 2 : ℕ) : ℝ) * h; let b : ℝ := ((3 * l + 3 : ℕ) : ℝ) * h
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
  have hu_int := intervalIntegrable_ctControl_measConst_act A B₀ hS hτ₀_nonneg hτ₀_le
    hx.continuousOn l
  rw [hx.eq_variationOfConstants_forced ha hab hu_int t ht]
  simp only [Pi.zero_apply, add_zero, matMulVec_zero, intervalIntegral.integral_zero]
  exact act_interval_formula_of_wait A B₀ hS hτ₀_nonneg hτ₀_le
    (fun r hr ↦ ctNominal_eq_of_mem_wait_Icc hh hx hr) ht

/-- One-period transition map (`paper.tex:285-287`): under Kalman controllability and
`IsAdmissibleWeight`, $x(3(l+1)h) = e^{3hA}(I_n - e^{-\tau_0 A}) x(3lh)$. -/
theorem ctNominal_step_three_mul {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hctrl : Matrix.IsControllable A B₀)
    (hS : IsAdmissibleWeight h S) (hτ₀_nonneg : 0 ≤ τ₀) (hτ₀_le : τ₀ ≤ h)
    (hx : IsCtSol A B₀ (ctControl A B₀ S h (ctMeasConst τ₀ x 0)) 0 0 x) (l : ℕ) :
    x (((3 * (l + 1) : ℕ) : ℝ) * h) =
      matMulVec (NormedSpace.exp ((3 * h) • A) * (1 - NormedSpace.exp ((-τ₀) • A)))
        (x (((3 * l : ℕ) : ℝ) * h)) := by
  have hh := hS.pos_h
  have heq_t : ((3 * (l + 1) : ℕ) : ℝ) * h = ((3 * l + 3 : ℕ) : ℝ) * h := by push_cast; ring
  have hmem : ((3 * (l + 1) : ℕ) : ℝ) * h ∈
      Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h) :=
    ⟨by push_cast; linarith, heq_t.le⟩
  rw [ctNominal_eq_of_mem_act_Icc hS hτ₀_nonneg hτ₀_le hx hmem, ctDelta_def,
    show ((3 * (l + 1) : ℕ) : ℝ) * h - 3 * (l : ℝ) * h = 3 * h by push_cast; ring,
    ctDeltaBlock_three_mul τ₀ hctrl hS]

/-- Iterated period-transition formula (`\label{x_3lh00}`, `paper.tex:290-291`):
$x(3lh) = \bigl(e^{3hA}(I_n - e^{-\tau_0 A})\bigr)^l x(0)$. -/
theorem ctNominal_three_mul {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hctrl : Matrix.IsControllable A B₀)
    (hS : IsAdmissibleWeight h S) (hτ₀_nonneg : 0 ≤ τ₀) (hτ₀_le : τ₀ ≤ h)
    (hx : IsCtSol A B₀ (ctControl A B₀ S h (ctMeasConst τ₀ x 0)) 0 0 x) (l : ℕ) :
    x (((3 * l : ℕ) : ℝ) * h) =
      matMulVec ((NormedSpace.exp ((3 * h) • A) * (1 - NormedSpace.exp ((-τ₀) • A))) ^ l)
        (x 0) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [ctNominal_step_three_mul hctrl hS hτ₀_nonneg hτ₀_le hx l, ih, matMulVec_matMulVec,
      ← pow_succ']

end NominalTrajectorySteps

section MainTheoremOne

/-- **Theorem 1** (`\label{vv}`, `paper.tex:234-299`): under Assumption 1
(`CtNominalAssump q A B₀`), admissible weighting function `S` (`IsAdmissibleWeight h S`),
$\tau_M > 0$, and $0 \le \tau_0 \le \tau_M \le h$, every continuous-time closed-loop solution $x$
satisfies $x(t) = 0$ and $u(t) = 0$ for all $t \ge 3qh$. -/
theorem ctNominal_fixedTime_stabilization {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {τM τ₀ h : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hass : CtNominalAssump q A B₀)
    (hS : IsAdmissibleWeight h S) (hτM : 0 < τM) (hτ₀_nonneg : 0 ≤ τ₀)
    (hτ₀_le : τ₀ ≤ τM) (hh : τM ≤ h)
    (hx : IsCtSol A B₀ (ctControl A B₀ S h (ctMeasConst τ₀ x 0)) 0 0 x) :
    ∀ t : ℝ, 3 * (q : ℝ) * h ≤ t →
      x t = 0 ∧ ctControl A B₀ S h (ctMeasConst τ₀ x 0) t = 0 := by
  have hh_pos : 0 < h := hτM.trans_le hh
  have hτ₀_h : τ₀ ≤ h := le_trans hτ₀_le hh
  have h3h_pos : 0 < 3 * h := by positivity
  have hepoch_zero : ∀ l : ℕ, q ≤ l → x (((3 * l : ℕ) : ℝ) * h) = 0 := by
    intro l hl
    rw [ctNominal_three_mul hass.isControllable hS hτ₀_nonneg hτ₀_h hx l,
      ← Nat.sub_add_cancel hl, pow_add,
      Matrix.exp_smul_mul_one_sub_exp_smul_pow_eq_zero_of_pow_eq_zero hass.pow_q_eq_zero
        (3 * h) (-τ₀),
      mul_zero, zero_matMulVec]
  intro t ht
  let l : ℕ := Nat.floor (t / (3 * h))
  have ht_nonneg : 0 ≤ t :=
    le_trans (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg q)) hh_pos.le) ht
  have hl_ge_q : q ≤ l := Nat.le_floor ((le_div_iff₀ h3h_pos).mpr (by linarith))
  obtain ⟨hl_le, hl_lt⟩ := floor_div_three_mul_bounds hh_pos ht_nonneg
  have hxl : x (((3 * l : ℕ) : ℝ) * h) = 0 := hepoch_zero l hl_ge_q
  by_cases hmid : t ≤ ((3 * l + 2 : ℕ) : ℝ) * h
  · exact ⟨by rw [ctNominal_eq_of_mem_wait_Icc hh_pos hx ⟨hl_le, hmid⟩, hxl, matMulVec_zero],
      ctControl_eq_zero_of_mem_Icc A B₀ S _ hh_pos ⟨hl_le, hmid⟩⟩
  · have hmid_lt : ((3 * l + 2 : ℕ) : ℝ) * h < t := not_le.mp hmid
    have hmem_act : t ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h) :=
      ⟨hmid_lt.le, hl_lt.le⟩
    have hx_del : x (t - h - τ₀) = 0 := by
      rw [ctNominal_eq_of_mem_wait_Icc hh_pos hx (delayed_mem_wait_Icc hτ₀_nonneg hτ₀_h hmem_act),
        hxl, matMulVec_zero]
    exact ⟨by rw [ctNominal_eq_of_mem_act_Icc hS hτ₀_nonneg hτ₀_h hx hmem_act, hxl, matMulVec_zero],
      by rw [ctControl_eq_block_measConst A B₀ x 0 hS ⟨hmid_lt, hl_lt.le⟩, hx_del,
        Pi.zero_apply, add_zero, matMulVec_zero, smul_zero]⟩

end MainTheoremOne

section ClosedLoopExistence

/-- Explicit piecewise closed-loop nominal trajectory starting at `x₀` with weight `S`. -/
noncomputable def nominalClosedLoopTraj {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  let l : ℕ := Nat.floor (t / (3 * h))
  let x_l : EuclideanSpace ℝ (Fin n) := matMulVec (ctF A B₀ 0 S h τ₀ ^ l) x₀
  if t ≤ ((3 * l + 2 : ℕ) : ℝ) * h then
    matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A)) x_l
  else
    matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A) * ctDelta A B₀ S h τ₀ l t) x_l

/-- Defining equation for `nominalClosedLoopTraj`. -/
theorem nominalClosedLoopTraj_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) (h τ₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    nominalClosedLoopTraj A B₀ S h τ₀ x₀ t =
      let l : ℕ := Nat.floor (t / (3 * h))
      let x_l : EuclideanSpace ℝ (Fin n) := matMulVec (ctF A B₀ 0 S h τ₀ ^ l) x₀
      if t ≤ ((3 * l + 2 : ℕ) : ℝ) * h then
        matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A)) x_l
      else
        matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A) * ctDelta A B₀ S h τ₀ l t)
          x_l := by rfl

/-- Initial value `nominalClosedLoopTraj A B₀ S h τ₀ x₀ 0 = x₀` when `0 < h`. -/
@[simp]
theorem nominalClosedLoopTraj_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) {h : ℝ} (τ₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hh : 0 < h) :
    nominalClosedLoopTraj A B₀ S h τ₀ x₀ 0 = x₀ := by
  rw [nominalClosedLoopTraj_def]
  have hle : (0 : ℝ) ≤ ((3 * 0 + 2 : ℕ) : ℝ) * h := by push_cast; linarith
  dsimp only; rw [zero_div, Nat.floor_zero, ite_eq_left_iff.mpr (fun hnot ↦ absurd hle hnot)]
  simp

private lemma nat_floor_div_three_mul' {h t : ℝ} {l : ℕ} (hh : 0 < h)
    (hl : ((3 * l : ℕ) : ℝ) * h ≤ t) (hr : t < ((3 * l + 3 : ℕ) : ℝ) * h) :
    Nat.floor (t / (3 * h)) = l := by
  have h3h : 0 < 3 * h := by positivity
  refine (Nat.floor_eq_iff (div_nonneg ((mul_nonneg (Nat.cast_nonneg _) hh.le).trans hl)
    h3h.le)).mpr ⟨(le_div_iff₀ h3h).mpr (by push_cast at hl ⊢; linarith),
    (div_lt_iff₀ h3h).mpr (by push_cast at hr ⊢; linarith)⟩

private lemma nominalClosedLoopTraj_three_mul {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) {h : ℝ} (τ₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hh : 0 < h) (l : ℕ) :
    nominalClosedLoopTraj A B₀ S h τ₀ x₀ (((3 * l : ℕ) : ℝ) * h) =
      matMulVec (ctF A B₀ 0 S h τ₀ ^ l) x₀ := by
  rw [nominalClosedLoopTraj_def]
  have hfl : Nat.floor ((((3 * l : ℕ) : ℝ) * h) / (3 * h)) = l :=
    nat_floor_div_three_mul' hh le_rfl (by push_cast; linarith)
  dsimp only; rw [hfl, ite_eq_left_iff.mpr (fun hnot ↦ absurd (by push_cast; linarith) hnot),
    sub_eq_zero.mpr (three_mul_nat_cast l h), zero_smul, NormedSpace.exp_zero, one_matMulVec]

private lemma nominalClosedLoopTraj_eq_wait {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (S : ℝ → ℝ) {h τ₀ t : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (hh : 0 < h) {l : ℕ}
    (ht : t ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h)) :
    nominalClosedLoopTraj A B₀ S h τ₀ x₀ t =
      matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A))
        (nominalClosedLoopTraj A B₀ S h τ₀ x₀ (((3 * l : ℕ) : ℝ) * h)) := by
  rw [nominalClosedLoopTraj_def, nominalClosedLoopTraj_three_mul A B₀ S τ₀ x₀ hh l]
  have hfl : Nat.floor (t / (3 * h)) = l :=
    nat_floor_div_three_mul' hh ht.1 (ht.2.trans_lt (by push_cast; linarith))
  dsimp only; rw [hfl, ite_eq_left_iff.mpr (fun hnot ↦ absurd ht.2 hnot)]

private lemma nominalClosedLoopTraj_eq_act {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ t : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (hctrl : Matrix.IsControllable A B₀)
    (hS : IsAdmissibleWeight h S) {l : ℕ}
    (ht : t ∈ Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    nominalClosedLoopTraj A B₀ S h τ₀ x₀ t =
      matMulVec (NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A) * ctDelta A B₀ S h τ₀ l t)
        (nominalClosedLoopTraj A B₀ S h τ₀ x₀ (((3 * l : ℕ) : ℝ) * h)) := by
  have hh := hS.pos_h
  rw [nominalClosedLoopTraj_three_mul A B₀ S τ₀ x₀ hh l]
  rcases eq_or_lt_of_le ht.1 with rfl | hlt1
  · rw [nominalClosedLoopTraj_def]
    have hfl := nat_floor_div_three_mul' hh
      (show ((3 * l : ℕ) : ℝ) * h ≤ ((3 * l + 2 : ℕ) : ℝ) * h by push_cast; linarith)
      (by push_cast; linarith)
    dsimp only; rw [hfl, ite_eq_left_iff.mpr (fun hnot ↦ absurd le_rfl hnot), ctDelta_def,
      three_mul_add_two_sub_three_mul, ctDeltaBlock_two_mul, Matrix.mul_one]
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt2
    · have heq : ((3 * l + 3 : ℕ) : ℝ) * h = ((3 * (l + 1) : ℕ) : ℝ) * h := by push_cast; ring
      rw [heq, nominalClosedLoopTraj_three_mul A B₀ S τ₀ x₀ hh (l + 1), pow_succ',
        ← matMulVec_matMulVec]
      congr 1
      rw [← heq, ctDelta_def, three_mul_add_three_sub_three_mul,
        ctDeltaBlock_three_mul τ₀ hctrl hS, ctF_zero_dB]
    · rw [nominalClosedLoopTraj_def]
      have hfl := nat_floor_div_three_mul' hh
        ((show ((3 * l : ℕ) : ℝ) * h ≤ ((3 * l + 2 : ℕ) : ℝ) * h by push_cast; linarith).trans
          hlt1.le) hlt2
      dsimp only; rw [hfl, ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hlt1))]

private lemma continuousOn_nominalClosedLoopTraj {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (hctrl : Matrix.IsControllable A B₀)
    (hS : IsAdmissibleWeight h S) :
    ContinuousOn (nominalClosedLoopTraj A B₀ S h τ₀ x₀) (Set.Ici 0) := by
  have hh := hS.pos_h
  have hblock : ∀ l : ℕ, ContinuousOn (nominalClosedLoopTraj A B₀ S h τ₀ x₀)
      (Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) := by
    intro l
    let x_l := nominalClosedLoopTraj A B₀ S h τ₀ x₀ (((3 * l : ℕ) : ℝ) * h)
    have h1 : ContinuousOn (nominalClosedLoopTraj A B₀ S h τ₀ x₀)
        (Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 2 : ℕ) : ℝ) * h)) :=
      (continuous_matMulVec_uncurry.comp (((continuous_exp_smul A).comp
        (continuous_id.sub continuous_const)).prodMk continuous_const)).continuousOn.congr
        fun t ht ↦ nominalClosedLoopTraj_eq_wait A B₀ S x₀ hh ht
    have h2 : ContinuousOn (nominalClosedLoopTraj A B₀ S h τ₀ x₀)
        (Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) := by
      let sAct := Set.Icc (((3 * l + 2 : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)
      have hmaps : Set.MapsTo (fun t : ℝ ↦ t - 3 * (l : ℝ) * h) sAct (Set.Icc (2 * h) (3 * h)) := by
        intro t ht; dsimp only [sAct] at ht; push_cast at ht
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hM : ContinuousOn (fun t : ℝ ↦ NormedSpace.exp ((t - 3 * (l : ℝ) * h) • A) *
          ctDeltaBlock A B₀ S h τ₀ (t - 3 * (l : ℝ) * h)) sAct :=
        ((continuous_exp_smul A).comp (continuous_id.sub continuous_const)).continuousOn.mul
          ((continuousOn_ctDeltaBlock A B₀ hS τ₀).comp
            (continuous_id.sub continuous_const).continuousOn hmaps)
      refine (continuous_matMulVec_uncurry.comp_continuousOn
        (hM.prodMk (continuousOn_const (c := x_l)))).congr fun t ht ↦ ?_
      rw [nominalClosedLoopTraj_eq_act x₀ hctrl hS ht, ctDelta_def]; rfl
    rw [← Set.Icc_union_Icc_eq_Icc
      (show ((3 * l : ℕ) : ℝ) * h ≤ ((3 * l + 2 : ℕ) : ℝ) * h by push_cast; linarith)
      (show ((3 * l + 2 : ℕ) : ℝ) * h ≤ ((3 * l + 3 : ℕ) : ℝ) * h by push_cast; linarith)]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have hprefix : ∀ L : ℕ, ContinuousOn (nominalClosedLoopTraj A B₀ S h τ₀ x₀)
      (Set.Icc 0 (((3 * L : ℕ) : ℝ) * h)) := by
    intro L
    induction L with
    | zero => simp only [mul_zero, Nat.cast_zero, zero_mul,
      Set.Icc_self]; exact continuousOn_singleton _ 0
    | succ L ih =>
      have hunion : Set.Icc 0 (((3 * L : ℕ) : ℝ) * h) ∪
          Set.Icc (((3 * L : ℕ) : ℝ) * h) (((3 * L + 3 : ℕ) : ℝ) * h) =
          Set.Icc 0 (((3 * (L + 1) : ℕ) : ℝ) * h) := by
        simpa [Nat.mul_add] using Set.Icc_union_Icc_eq_Icc
          (mul_nonneg (Nat.cast_nonneg (3 * L)) hh.le)
          (show ((3 * L : ℕ) : ℝ) * h ≤ ((3 * L + 3 : ℕ) : ℝ) * h by push_cast; linarith)
      rw [← hunion]; exact ih.union_of_isClosed (hblock L) isClosed_Icc isClosed_Icc
  intro t₀ ht₀
  let L : ℕ := Nat.floor (t₀ / (3 * h)) + 1
  have ht₀_lt : t₀ < ((3 * L : ℕ) : ℝ) * h := lt_three_mul_floor_succ hh
  exact ((hprefix L) t₀ ⟨ht₀, ht₀_lt.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
    ⟨Set.Iio (((3 * L : ℕ) : ℝ) * h), isOpen_Iio, ht₀_lt, fun _ hu ↦ ⟨hu.2, hu.1.le⟩⟩)

private lemma integralEq_of_variationOfConstants {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {φ y : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a ≤ b)
    (hφ : IntervalIntegrable φ volume a b)
    (hvoc : ∀ t ∈ Set.Icc a b,
      y t = matMulVec (NormedSpace.exp ((t - a) • A)) (y a) +
        ∫ s in a..t, matMulVec (NormedSpace.exp ((t - s) • A)) (φ s)) :
    ∀ t ∈ Set.Icc a b, y t = y a + ∫ s in a..t, (matMulVec A (y s) + φ s) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hφ_lp : IntervalIntegrable (fun s ↦ (φ s).ofLp) volume a b :=
    ⟨e.toContinuousLinearMap.integrable_comp hφ.1, e.toContinuousLinearMap.integrable_comp hφ.2⟩
  have hφ_sub : ∀ t ∈ Set.Icc a b, IntervalIntegrable φ volume a t := fun t ht ↦
    hφ.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le hab]))
  have hy_lp : ∀ t ∈ Set.Icc a b,
      (y t).ofLp = Matrix.linearVariationOfConstants A (fun s ↦ (φ s).ofLp) a (y a).ofLp t := by
    intro t ht
    have hexp_int : IntervalIntegrable
        (fun s ↦ matMulVec (NormedSpace.exp ((t - s) • A)) (φ s)) volume a t :=
      intervalIntegrable_continuousOn_matMulVec
        (((continuous_exp_smul A).comp (continuous_const.sub continuous_id)).continuousOn)
        (hφ_sub t ht)
    have heq : (y t).ofLp = (matMulVec (NormedSpace.exp ((t - a) • A)) (y a)).ofLp +
        (∫ s in a..t, matMulVec (NormedSpace.exp ((t - s) • A)) (φ s)).ofLp :=
      congr_arg e (hvoc t ht)
    rw [ofLp_matMulVec] at heq
    refine heq.trans ?_
    rw [Matrix.linearVariationOfConstants_def]
    congr 1
    change e.toContinuousLinearMap
      (∫ s in a..t, matMulVec (NormedSpace.exp ((t - s) • A)) (φ s)) = _
    rw [← e.toContinuousLinearMap.intervalIntegral_comp_comm hexp_int]
    exact intervalIntegral.integral_congr fun s _ ↦ ofLp_matMulVec (NormedSpace.exp ((t -
      s) • A)) (φ s)
  have hint_lp := Matrix.integralEq_linearVariationOfConstants A (y a).ofLp hab hφ_lp
  intro t ht
  have hint_t := hint_lp t ht
  rw [← hy_lp t ht] at hint_t
  have hAy : IntervalIntegrable (fun s ↦ matMulVec A (y s)) volume a t := by
    have hy_cont : ContinuousOn (fun s ↦ (y s).ofLp) (Set.Icc a b) :=
      (Matrix.continuousOn_linearVariationOfConstants A (y a).ofLp hab hφ_lp).congr
        fun s hs ↦ hy_lp s hs
    have hAx_lp : IntervalIntegrable (fun s ↦ A *ᵥ (y s).ofLp) volume a t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ht.1]
      exact A.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn
        (hy_cont.mono (Set.Icc_subset_Icc_right ht.2))
    rw [show (fun s ↦ matMulVec A (y s)) = fun s ↦ e.symm (A *ᵥ (y s).ofLp) from
      funext fun s ↦ matMulVec_def A (y s)]
    exact ⟨e.symm.toContinuousLinearMap.integrable_comp hAx_lp.1,
      e.symm.toContinuousLinearMap.integrable_comp hAx_lp.2⟩
  have hcomm := e.symm.toContinuousLinearMap.intervalIntegral_comp_comm
    (⟨e.toContinuousLinearMap.integrable_comp (hAy.add (hφ_sub t ht)).1,
      e.toContinuousLinearMap.integrable_comp (hAy.add (hφ_sub t ht)).2⟩ :
        IntervalIntegrable (fun s ↦ e (matMulVec A (y s) + φ s)) volume a t)
  have hres := congr_arg e.symm hint_t
  rw [map_add] at hres
  refine hres.trans ?_
  congr 1
  have hcongr : (∫ s in a..t, e (matMulVec A (y s) + φ s)) =
      ∫ s in a..t, (A *ᵥ Matrix.linearVariationOfConstants A (fun r ↦ (φ r).ofLp) a (y a).ofLp s +
        (φ s).ofLp) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs; rw [← hy_lp s ⟨hs.1, hs.2.trans ht.2⟩]
    change (matMulVec A (y s) + φ s).ofLp = A *ᵥ (y s).ofLp + (φ s).ofLp
    rw [WithLp.ofLp_add, ofLp_matMulVec]
  rw [← hcongr]
  change e.symm.toContinuousLinearMap (∫ s in a..t, e (matMulVec A (y s) + φ s)) = _
  rw [← hcomm]
  exact intervalIntegral.integral_congr fun s _ ↦ e.symm_apply_apply _

private lemma nominalClosedLoopTraj_rhs_intervalIntegrable_block {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ}
    {h τ₀ : ℝ} (x₀ : EuclideanSpace ℝ (Fin n)) (hctrl : Matrix.IsControllable A B₀)
    (hS : IsAdmissibleWeight h S) (hτ₀_nonneg : 0 ≤ τ₀) (hτ₀_le : τ₀ ≤ h) (l : ℕ) :
    IntervalIntegrable
      (fun s ↦ matMulVec A (nominalClosedLoopTraj A B₀ S h τ₀ x₀ s) +
        matMulVec B₀
          (ctControl A B₀ S h (ctMeasConst τ₀ (nominalClosedLoopTraj A B₀ S h τ₀ x₀) 0) s))
      volume (((3 * l : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h) := by
  have hh := hS.pos_h
  let a := ((3 * l : ℕ) : ℝ) * h; let b := ((3 * l + 2 : ℕ) : ℝ) * h
  let c := ((3 * l + 3 : ℕ) : ℝ) * h
  have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
  have hbc : b ≤ c := by dsimp only [b, c]; push_cast; linarith
  have hx_cont := continuousOn_nominalClosedLoopTraj (τ₀ := τ₀) x₀ hctrl hS
  have hAx : IntervalIntegrable
      (fun s ↦ matMulVec A (nominalClosedLoopTraj A B₀ S h τ₀ x₀ s)) volume a c := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (hab.trans hbc)]
    exact (continuous_matMulVec A).comp_continuousOn
      (hx_cont.mono fun s hs ↦ (mul_nonneg (Nat.cast_nonneg _) hh.le).trans hs.1)
  have hBu1 : IntervalIntegrable
      (fun s ↦ matMulVec B₀
        (ctControl A B₀ S h (ctMeasConst τ₀ (nominalClosedLoopTraj A B₀ S h τ₀ x₀) 0) s))
      volume a b :=
    (intervalIntegrable_const (c := (0 : EuclideanSpace ℝ (Fin n)))).congr fun s hs ↦ by
      rw [Set.uIoc_of_le hab] at hs
      rw [ctControl_eq_zero_of_mem_Icc A B₀ S _ hh (Set.Ioc_subset_Icc_self hs), matMulVec_zero]
  exact hAx.add (hBu1.trans (intervalIntegrable_ctControl_measConst_act A B₀ hS hτ₀_nonneg hτ₀_le
    hx_cont l))

private lemma nominalClosedLoopTraj_block_integralEq {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ}
    {h τ₀ t : ℝ} (x₀ : EuclideanSpace ℝ (Fin n)) (hctrl : Matrix.IsControllable A B₀)
    (hS : IsAdmissibleWeight h S) (hτ₀_nonneg : 0 ≤ τ₀) (hτ₀_le : τ₀ ≤ h) {l : ℕ}
    (ht : t ∈ Set.Icc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h)) :
    nominalClosedLoopTraj A B₀ S h τ₀ x₀ t =
      nominalClosedLoopTraj A B₀ S h τ₀ x₀ (((3 * l : ℕ) : ℝ) * h) +
        ∫ s in (((3 * l : ℕ) : ℝ) * h)..t,
          (matMulVec A (nominalClosedLoopTraj A B₀ S h τ₀ x₀ s) +
            matMulVec B₀
              (ctControl A B₀ S h
                (ctMeasConst τ₀ (nominalClosedLoopTraj A B₀ S h τ₀ x₀) 0) s)) := by
  have hh := hS.pos_h
  let a := ((3 * l : ℕ) : ℝ) * h; let b := ((3 * l + 2 : ℕ) : ℝ) * h
  let c := ((3 * l + 3 : ℕ) : ℝ) * h
  have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
  have hbc : b ≤ c := by dsimp only [b, c]; push_cast; linarith
  have hx_cont := continuousOn_nominalClosedLoopTraj (τ₀ := τ₀) x₀ hctrl hS
  have hblock_int := nominalClosedLoopTraj_rhs_intervalIntegrable_block x₀ hctrl hS hτ₀_nonneg
    hτ₀_le l
  have hwait_eq : ∀ r ∈ Set.Icc a b,
      nominalClosedLoopTraj A B₀ S h τ₀ x₀ r =
        nominalClosedLoopTraj A B₀ S h τ₀ x₀ a +
          ∫ s in a..r,
            (matMulVec A (nominalClosedLoopTraj A B₀ S h τ₀ x₀ s) +
              matMulVec B₀
                (ctControl A B₀ S h
                  (ctMeasConst τ₀ (nominalClosedLoopTraj A B₀ S h τ₀ x₀) 0) s)) := by
    have hBu_zero : IntervalIntegrable
        (fun s ↦ matMulVec B₀
          (ctControl A B₀ S h (ctMeasConst τ₀ (nominalClosedLoopTraj A B₀ S h τ₀ x₀) 0) s))
        volume a b :=
      (intervalIntegrable_const (c := (0 : EuclideanSpace ℝ (Fin n)))).congr fun s hs ↦ by
        rw [Set.uIoc_of_le hab] at hs
        rw [ctControl_eq_zero_of_mem_Icc A B₀ S _ hh (Set.Ioc_subset_Icc_self hs), matMulVec_zero]
    refine integralEq_of_variationOfConstants A hab hBu_zero (fun s hs ↦ ?_)
    rw [integral_exp_ctControl_wait_eq_zero A B₀ S _ hh hs, add_zero,
      nominalClosedLoopTraj_eq_wait (τ₀ := τ₀) A B₀ S x₀ hh hs]
    congr 2; dsimp only [a]; rw [three_mul_nat_cast]
  by_cases htb : t ≤ b
  · exact hwait_eq t ⟨ht.1, htb⟩
  · have htb_lt : b < t := not_le.mp htb
    have hact_eq := integralEq_of_variationOfConstants A hbc
      (intervalIntegrable_ctControl_measConst_act A B₀ hS hτ₀_nonneg hτ₀_le hx_cont l)
      (fun r hr ↦ by
        rw [act_interval_formula_of_wait A B₀ hS hτ₀_nonneg hτ₀_le
          (fun s hs ↦ nominalClosedLoopTraj_eq_wait A B₀ S x₀ hh hs) hr,
          nominalClosedLoopTraj_eq_act x₀ hctrl hS hr])
      t ⟨htb_lt.le, ht.2⟩
    have hb_mem : b ∈ Set.uIcc a c := by rw [Set.uIcc_of_le (hab.trans hbc)]; exact ⟨hab, hbc⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hblock_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hb_mem))
      (hblock_int.mono_set (Set.uIcc_subset_uIcc hb_mem
        (by rw [Set.uIcc_of_le (hab.trans hbc)]; exact ht)))
    rw [hact_eq, hwait_eq b ⟨hab, le_rfl⟩, add_assoc, hadd]

/-- Existence of a nominal closed-loop `IsCtSol` trajectory for any initial condition `x₀` and
admissible weight `S`. -/
theorem isCtSol_nominalClosedLoopTraj {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ : ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) (hctrl : Matrix.IsControllable A B₀)
    (hS : IsAdmissibleWeight h S) (hτ₀_nonneg : 0 ≤ τ₀) (hτ₀_le : τ₀ ≤ h) :
    IsCtSol A B₀
      (ctControl A B₀ S h (ctMeasConst τ₀ (nominalClosedLoopTraj A B₀ S h τ₀ x₀) 0)) 0 0
      (nominalClosedLoopTraj A B₀ S h τ₀ x₀) := by
  have hh := hS.pos_h
  have hrhs_int_prefix : ∀ L : ℕ,
      IntervalIntegrable
        (fun s ↦ matMulVec A (nominalClosedLoopTraj A B₀ S h τ₀ x₀ s) +
          matMulVec B₀
            (ctControl A B₀ S h (ctMeasConst τ₀ (nominalClosedLoopTraj A B₀ S h τ₀ x₀) 0) s))
        volume 0 (((3 * L : ℕ) : ℝ) * h) := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [show ((3 * (L + 1) : ℕ) : ℝ) * h = ((3 * L + 3 : ℕ) : ℝ) * h by push_cast; ring]
      exact ih.trans
        (nominalClosedLoopTraj_rhs_intervalIntegrable_block x₀ hctrl hS hτ₀_nonneg hτ₀_le L)
  have hepoch_eq : ∀ L : ℕ,
      nominalClosedLoopTraj A B₀ S h τ₀ x₀ (((3 * L : ℕ) : ℝ) * h) =
        nominalClosedLoopTraj A B₀ S h τ₀ x₀ 0 +
          ∫ s in (0 : ℝ)..(((3 * L : ℕ) : ℝ) * h),
            (matMulVec A (nominalClosedLoopTraj A B₀ S h τ₀ x₀ s) +
              matMulVec B₀
                (ctControl A B₀ S h
                  (ctMeasConst τ₀ (nominalClosedLoopTraj A B₀ S h τ₀ x₀) 0) s)) := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [show ((3 * (L + 1) : ℕ) : ℝ) * h = ((3 * L + 3 : ℕ) : ℝ) * h by push_cast; ring]
      have hstep := nominalClosedLoopTraj_block_integralEq x₀ hctrl hS hτ₀_nonneg hτ₀_le
        (l := L) (t := ((3 * L + 3 : ℕ) : ℝ) * h) ⟨by push_cast; linarith, le_rfl⟩
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hrhs_int_prefix L)
        (nominalClosedLoopTraj_rhs_intervalIntegrable_block x₀ hctrl hS hτ₀_nonneg hτ₀_le L)
      rw [hstep, ih, add_assoc, hadd]
  rw [isCtSol_iff]
  refine ⟨continuousOn_nominalClosedLoopTraj (τ₀ := τ₀) x₀ hctrl hS, ?_, ?_⟩
  · intro t ht
    let L : ℕ := Nat.floor (t / (3 * h)) + 1
    have ht_lt : t < ((3 * L : ℕ) : ℝ) * h := lt_three_mul_floor_succ hh
    have hint := (hrhs_int_prefix L).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (by rw [Set.uIcc_of_le (by positivity)]; exact ⟨ht, ht_lt.le⟩))
    simpa only [Pi.zero_apply, add_zero] using hint
  · intro t ht
    let l : ℕ := Nat.floor (t / (3 * h))
    obtain ⟨hl_le, hl_lt⟩ := floor_div_three_mul_bounds hh ht
    have hsub : Set.uIcc (((3 * l : ℕ) : ℝ) * h) t ⊆
        Set.uIcc (((3 * l : ℕ) : ℝ) * h) (((3 * l + 3 : ℕ) : ℝ) * h) :=
      Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le (by push_cast; linarith)]; exact ⟨hl_le, hl_lt.le⟩)
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hrhs_int_prefix l)
      ((nominalClosedLoopTraj_rhs_intervalIntegrable_block x₀ hctrl hS hτ₀_nonneg hτ₀_le l).mono_set
        hsub)
    have hfull := nominalClosedLoopTraj_block_integralEq x₀ hctrl hS hτ₀_nonneg hτ₀_le
      ⟨hl_le, hl_lt.le⟩
    rw [hepoch_eq l, add_assoc, hadd] at hfull
    simpa only [Pi.zero_apply, add_zero] using hfull

/-- Every nominal closed-loop `IsCtSol` trajectory agrees with `nominalClosedLoopTraj` on
`[0, ∞)`. -/
theorem ctNominal_eq_nominalClosedLoopTraj {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hctrl : Matrix.IsControllable A B₀)
    (hS : IsAdmissibleWeight h S) (hτ₀_nonneg : 0 ≤ τ₀) (hτ₀_le : τ₀ ≤ h)
    (hx : IsCtSol A B₀ (ctControl A B₀ S h (ctMeasConst τ₀ x 0)) 0 0 x) :
    Set.EqOn x (nominalClosedLoopTraj A B₀ S h τ₀ (x 0)) (Set.Ici 0) := by
  have hh := hS.pos_h
  have hepoch : ∀ l : ℕ, x (((3 * l : ℕ) : ℝ) * h) =
      nominalClosedLoopTraj A B₀ S h τ₀ (x 0) (((3 * l : ℕ) : ℝ) * h) := fun l ↦ by
    rw [ctNominal_three_mul hctrl hS hτ₀_nonneg hτ₀_le hx l,
      nominalClosedLoopTraj_three_mul A B₀ S τ₀ (x 0) hh l, ctF_zero_dB]
  intro t ht
  let l : ℕ := Nat.floor (t / (3 * h))
  obtain ⟨hl_le, hl_lt⟩ := floor_div_three_mul_bounds hh ht
  by_cases hmid : t ≤ ((3 * l + 2 : ℕ) : ℝ) * h
  · rw [ctNominal_eq_of_mem_wait_Icc hh hx ⟨hl_le, hmid⟩,
      nominalClosedLoopTraj_eq_wait A B₀ S (x 0) hh ⟨hl_le, hmid⟩, hepoch l]
  · have hmid_lt : ((3 * l + 2 : ℕ) : ℝ) * h < t := not_le.mp hmid
    rw [ctNominal_eq_of_mem_act_Icc hS hτ₀_nonneg hτ₀_le hx ⟨hmid_lt.le, hl_lt.le⟩,
      nominalClosedLoopTraj_eq_act (x 0) hctrl hS ⟨hmid_lt.le, hl_lt.le⟩, hepoch l]

/-- Uniqueness of nominal closed-loop `IsCtSol` trajectories on `[0, ∞)`. -/
theorem ctNominal_sol_unique {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {h τ₀ : ℝ}
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)} (hctrl : Matrix.IsControllable A B₀)
    (hS : IsAdmissibleWeight h S) (hτ₀_nonneg : 0 ≤ τ₀) (hτ₀_le : τ₀ ≤ h)
    (hx0 : x₁ 0 = x₂ 0)
    (hx₁ : IsCtSol A B₀ (ctControl A B₀ S h (ctMeasConst τ₀ x₁ 0)) 0 0 x₁)
    (hx₂ : IsCtSol A B₀ (ctControl A B₀ S h (ctMeasConst τ₀ x₂ 0)) 0 0 x₂) :
    Set.EqOn x₁ x₂ (Set.Ici 0) := fun t ht ↦ by
  rw [ctNominal_eq_nominalClosedLoopTraj hctrl hS hτ₀_nonneg hτ₀_le hx₁ ht,
    ctNominal_eq_nominalClosedLoopTraj hctrl hS hτ₀_nonneg hτ₀_le hx₂ ht, hx0]

/-- **Theorem 1 / Definition 2 (`paper.tex:166-179, 249`)**: in the disturbance-free nominal case,
the closed-loop system satisfies `IsCtFixedTimeISS` with zero admissible disturbance and settling
time `3 * q * h`. -/
theorem ctNominal_fixedTime_iss_zeroDist {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {τM τ₀ h : ℝ}
    (hass : CtNominalAssump q A B₀) (hS : IsAdmissibleWeight h S)
    (hτM : 0 < τM) (hτ₀_nonneg : 0 ≤ τ₀) (hτ₀_le : τ₀ ≤ τM) (hh : τM ≤ h) :
    IsCtFixedTimeISS (D := EuclideanSpace ℝ (Fin n)) (E := EuclideanSpace ℝ (Fin n))
      (fun _ ↦ True) (fun δ ↦ δ = 0)
      (fun _ _ x ↦ IsCtSol A B₀ (ctControl A B₀ S h (ctMeasConst τ₀ x 0)) 0 0 x) := by
  have h3qh_nonneg : 0 ≤ 3 * (q : ℝ) * h :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg q)) hS.pos_h.le
  rw [isCtFixedTimeISS_iff]
  refine ⟨id, 3 * (q : ℝ) * h, 0, ODE.isClassK_id, le_rfl, h3qh_nonneg, ?_⟩
  intro x₀ _ δ hδ
  subst hδ
  refine ⟨⟨nominalClosedLoopTraj A B₀ S h τ₀ x₀,
      nominalClosedLoopTraj_zero A B₀ S τ₀ x₀ hS.pos_h,
      isCtSol_nominalClosedLoopTraj x₀ hass.isControllable hS hτ₀_nonneg (hτ₀_le.trans hh)⟩,
    fun x₁ x₂ h10 h20 hx₁ hx₂ ↦
      ctNominal_sol_unique hass.isControllable hS hτ₀_nonneg (hτ₀_le.trans hh)
        (h10.trans h20.symm) hx₁ hx₂,
    fun x _ hx t ht ↦ ?_⟩
  have hxt := (ctNominal_fixedTime_stabilization hass hS hτM hτ₀_nonneg hτ₀_le hh hx t ht).1
  have hsup_eq : intervalSupNorm (0 : ℝ → EuclideanSpace ℝ (Fin n)) (t - 0) t = 0 :=
    le_antisymm (intervalSupNorm_le (by linarith) fun s _ ↦ by simp) (intervalSupNorm_nonneg _ _ _)
  rw [hxt, norm_zero, hsup_eq, id]

/-- **Remark 2 (`paper.tex:303-313`)**: for every initial set `X₀` (no boundedness or compactness
required, and invariant under arbitrary enlargement of `X₀`), the a priori settling time
`3 * q * h` depends solely on `q` and `h` and stabilizes every trajectory starting in `X₀`. -/
theorem ctNominal_remark2_uniform_settlingTime {n m q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {S : ℝ → ℝ} {τM τ₀ h : ℝ}
    (hass : CtNominalAssump q A B₀) (hS : IsAdmissibleWeight h S)
    (hτM : 0 < τM) (hτ₀_nonneg : 0 ≤ τ₀) (hτ₀_le : τ₀ ≤ τM) (hh : τM ≤ h)
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) :
    ∀ x₀ ∈ X₀, ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
      x 0 = x₀ ∧
      IsCtSol A B₀ (ctControl A B₀ S h (ctMeasConst τ₀ x 0)) 0 0 x ∧
      (∀ x' : ℝ → EuclideanSpace ℝ (Fin n), x' 0 = x₀ →
        IsCtSol A B₀ (ctControl A B₀ S h (ctMeasConst τ₀ x' 0)) 0 0 x' →
        Set.EqOn x' x (Set.Ici 0)) ∧
      ∀ t : ℝ, 3 * (q : ℝ) * h ≤ t →
        x t = 0 ∧ ctControl A B₀ S h (ctMeasConst τ₀ x 0) t = 0 := by
  intro x₀ _
  let x := nominalClosedLoopTraj A B₀ S h τ₀ x₀
  have hsol := isCtSol_nominalClosedLoopTraj x₀ hass.isControllable hS hτ₀_nonneg (hτ₀_le.trans hh)
  exact ⟨x, nominalClosedLoopTraj_zero A B₀ S τ₀ x₀ hS.pos_h, hsol,
    fun x' hx'0 hx' ↦ ctNominal_sol_unique hass.isControllable hS hτ₀_nonneg (hτ₀_le.trans hh)
      (hx'0.trans (nominalClosedLoopTraj_zero A B₀ S τ₀ x₀ hS.pos_h).symm) hx' hsol,
    ctNominal_fixedTime_stabilization hass hS hτM hτ₀_nonneg hτ₀_le hh hsol⟩

end ClosedLoopExistence

section SimilarityRemarkOne

private lemma conj_pow {n : ℕ} {P A : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P) (k : ℕ) :
    (P * A * P⁻¹) ^ k = P * A ^ k * P⁻¹ := by
  have hPdet := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPdet
  induction k with
  | zero => simp [Matrix.mul_nonsing_inv P hPdet]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      (P * A ^ k * P⁻¹) * (P * A * P⁻¹)
        = P * A ^ k * (P⁻¹ * P) * A * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P * (A ^ k * A) * P⁻¹ := by rw [hPinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- **Remark 1 (nilpotency invariance)**: conjugating $A$ by an invertible matrix $P$ preserves
nilpotency $A^k = 0$ (and hence the nilpotency index `q`). -/
theorem conj_pow_eq_zero_iff {n : ℕ} {P A : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P) (k : ℕ) :
    (P * A * P⁻¹) ^ k = 0 ↔ A ^ k = 0 := by
  have hPinvL : P⁻¹ * P = 1 :=
    Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
  rw [conj_pow hP k]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mul_zero, Matrix.zero_mul]⟩
  calc
    A ^ k = (P⁻¹ * P) * A ^ k * (P⁻¹ * P) := by rw [hPinvL, Matrix.one_mul, Matrix.mul_one]
    _ = P⁻¹ * (P * A ^ k * P⁻¹) * P := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- **Remark 1 (Kalman rank invariance)**: conjugating $(A, B_0)$ by an invertible matrix $P$
preserves the rank of `ctKalmanMatrix A B₀ k` for every horizon `k`. -/
theorem rank_ctKalmanMatrix_conj {n m : ℕ} {P A : Matrix (Fin n) (Fin n) ℝ}
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (hP : IsUnit P) (k : ℕ) :
    (ctKalmanMatrix (P * A * P⁻¹) (P * B₀) k).rank = (ctKalmanMatrix A B₀ k).rank := by
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPdet
  have hmat : ctKalmanMatrix (P * A * P⁻¹) (P * B₀) k = P * ctKalmanMatrix A B₀ k := by
    ext i p
    have hmul : P * A ^ (p.1 : ℕ) * P⁻¹ * (P * B₀) = P * (A ^ (p.1 : ℕ) * B₀) := by
      calc
        P * A ^ (p.1 : ℕ) * P⁻¹ * (P * B₀)
          = P * A ^ (p.1 : ℕ) * (P⁻¹ * P) * B₀ := by simp only [Matrix.mul_assoc]
        _ = P * (A ^ (p.1 : ℕ) * B₀) := by rw [hPinv, Matrix.mul_one, Matrix.mul_assoc]
    simp only [ctKalmanMatrix_apply, conj_pow hP]
    rw [hmul, Matrix.mul_apply, Matrix.mul_apply]
    simp only [ctKalmanMatrix_apply]
  rw [hmat]
  exact Matrix.rank_mul_eq_right_of_isUnit_det P (ctKalmanMatrix A B₀ k) hPdet

/-- **Remark 1 (controllability invariance)**: conjugating $(A, B_0)$ to
$(P A P^{-1}, P B_0)$ by an invertible matrix $P$ preserves Kalman controllability. -/
theorem isControllable_conj_iff {n m : ℕ} {P A : Matrix (Fin n) (Fin n) ℝ}
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (hP : IsUnit P) :
    Matrix.IsControllable (P * A * P⁻¹) (P * B₀) ↔ Matrix.IsControllable A B₀ := by
  rw [isControllable_iff_rank_ctKalmanMatrix_dim, isControllable_iff_rank_ctKalmanMatrix_dim,
    rank_ctKalmanMatrix_conj B₀ hP n]

/-- **Remark 1 (Assumption 1 invariance)**: conjugating $(A, B_0)$ by an invertible matrix $P$
preserves `CtNominalAssump q` (including controllability and exact nilpotency index `q`). -/
theorem ctNominalAssump_conj_iff {n m : ℕ} (q : ℕ) {P A : Matrix (Fin n) (Fin n) ℝ}
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (hP : IsUnit P) :
    CtNominalAssump q (P * A * P⁻¹) (P * B₀) ↔ CtNominalAssump q A B₀ := by
  simp only [ctNominalAssump_iff, ne_eq, isControllable_conj_iff B₀ hP,
    conj_pow_eq_zero_iff hP q, conj_pow_eq_zero_iff hP (q - 1)]

/-- **Remark 1 (trajectory transformation)**: if $x$ is a continuous-time solution for $(A, B)$
with control $u$, nonlinearity $f$, and disturbance $w_1$, then $z(t) = P x(t)$ is a
continuous-time solution for $(P A P^{-1}, P B)$ with control $u$, transformed nonlinearity
$z \mapsto P f(t, P^{-1} z)$, and transformed disturbance $P w_1(t)$. -/
theorem IsCtSol.conj {n m : ℕ} {P A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ x : ℝ → EuclideanSpace ℝ (Fin n)} (hP : IsUnit P)
    (hx : IsCtSol A B u f w₁ x) :
    IsCtSol (P * A * P⁻¹) (P * B) u
      (fun t z ↦ matMulVec P (f t (matMulVec P⁻¹ z)))
      (fun t ↦ matMulVec P (w₁ t)) (fun t ↦ matMulVec P (x t)) := by
  have hPinv : P⁻¹ * P = 1 :=
    Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
  have hstep : ∀ s : ℝ,
      matMulVec (P * A * P⁻¹) (matMulVec P (x s)) + matMulVec (P * B) (u s) +
          matMulVec P (f s (matMulVec P⁻¹ (matMulVec P (x s)))) + matMulVec P (w₁ s) =
        matMulVec P (matMulVec A (x s) + matMulVec B (u s) + f s (x s) + w₁ s) := by
    intro s
    rw [matMulVec_matMulVec, Matrix.mul_assoc (P * A) P⁻¹ P, hPinv, Matrix.mul_one,
      ← matMulVec_matMulVec P A (x s), ← matMulVec_matMulVec P B (u s),
      matMulVec_matMulVec P⁻¹ P (x s), hPinv, one_matMulVec,
      ← matMulVec_add, ← matMulVec_add, ← matMulVec_add]
  rw [isCtSol_iff]
  refine ⟨(continuous_matMulVec P).comp_continuousOn hx.continuousOn, ?_, ?_⟩
  · intro t ht
    have hint := hx.intervalIntegrable ht
    have hL : IntervalIntegrable
        (fun s ↦ (matMulVecCLM P) (matMulVec A (x s) + matMulVec B (u s) +
          f s (x s) + w₁ s)) volume 0 t :=
      ⟨(matMulVecCLM P).integrable_comp hint.1, (matMulVecCLM P).integrable_comp hint.2⟩
    exact hL.congr fun s _ ↦ by rw [matMulVecCLM_apply]; exact (hstep s).symm
  · intro t ht
    have hcongr := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := t)
      fun s _ ↦ hstep s
    rw [hcongr, ← matMulVec_intervalIntegral P (hx.intervalIntegrable ht), ← matMulVec_add,
      ← hx.integral_eq ht]

/-- Canonical `n × n` integrator-chain state matrix with ones on the superdiagonal. -/
def integratorChainA (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0

/-- Defining expression for `integratorChainA`. -/
theorem integratorChainA_def (n : ℕ) :
    integratorChainA n = Matrix.of fun (i j : Fin n) ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `integratorChainA`. -/
@[simp]
theorem integratorChainA_apply (n : ℕ) (i j : Fin n) :
    integratorChainA n i j = if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 := by rfl

/-- Canonical `n × 1` integrator-chain input matrix with `1` in the last row. -/
def integratorChainB (n : ℕ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun (i : Fin n) (_ : Fin 1) ↦ if (i : ℕ) + 1 = n then 1 else 0

/-- Defining expression for `integratorChainB`. -/
theorem integratorChainB_def (n : ℕ) :
    integratorChainB n =
      Matrix.of fun (i : Fin n) (_ : Fin 1) ↦ if (i : ℕ) + 1 = n then 1 else 0 := by rfl

/-- Entrywise evaluation of `integratorChainB`. -/
@[simp]
theorem integratorChainB_apply (n : ℕ) (i : Fin n) (j : Fin 1) :
    integratorChainB n i j = if (i : ℕ) + 1 = n then 1 else 0 := by rfl

/-- Entrywise formula for powers of `integratorChainA`. -/
theorem integratorChainA_pow_apply (n k : ℕ) (i j : Fin n) :
    (integratorChainA n ^ k) i j = if (i : ℕ) + k = (j : ℕ) then 1 else 0 := by
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, integratorChainA_apply]
    by_cases hij : (i : ℕ) + (k + 1) = (j : ℕ)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h]
      let l₀ : Fin n := ⟨(i : ℕ) + k, by omega⟩
      rw [Finset.sum_eq_single l₀]
      · simp [l₀, show (l₀ : ℕ) + 1 = (j : ℕ) by omega]
      · intro l _ hne; simp [show (i : ℕ) + k ≠ (l : ℕ) from fun heq ↦ hne (Fin.ext heq.symm)]
      · intro hnot; exact absurd (Finset.mem_univ l₀) hnot
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hil : (i : ℕ) + k = (l : ℕ)
      · simp [hil, show (l : ℕ) + 1 ≠ (j : ℕ) by omega]
      · simp [hil]

/-- **Remark 1 (integrator-chain nilpotency)**: `integratorChainA n` satisfies `A ^ n = 0`. -/
theorem integratorChainA_pow_self (n : ℕ) : integratorChainA n ^ n = 0 := by
  ext i j; rw [integratorChainA_pow_apply, Matrix.zero_apply]
  exact ite_eq_right_iff.mpr fun h ↦ by omega

/-- **Remark 1 (integrator-chain nilpotency index)**: for `1 ≤ n`, `integratorChainA n` has
`A ^ (n - 1) ≠ 0`. -/
theorem integratorChainA_pow_pred_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    integratorChainA n ^ (n - 1) ≠ 0 := by
  intro hzero
  have hentry := congr_fun (congr_fun hzero ⟨0, hn⟩) ⟨n - 1, by omega⟩
  rw [integratorChainA_pow_apply, Matrix.zero_apply] at hentry
  simp at hentry

/-- **Remark 1 (integrator-chain controllability)**: `(integratorChainA n, integratorChainB n)`
is Kalman controllable for every `n : ℕ`. -/
theorem isControllable_integratorChain (n : ℕ) :
    Matrix.IsControllable (integratorChainA n) (integratorChainB n) := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro x
  have hbasis : ∀ i : Fin n,
      Pi.single i (1 : ℝ) ∈
        Matrix.reachableSubmodule (integratorChainA n) (integratorChainB n) := by
    intro i
    have hi := i.isLt
    let k : ℕ := n - 1 - (i : ℕ)
    have hpow : (integratorChainA n ^ k * integratorChainB n) *ᵥ (fun _ : Fin 1 ↦ 1) =
        Pi.single i (1 : ℝ) := by
      ext r
      have hr := r.isLt
      rw [Matrix.mulVec, dotProduct]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        mul_one, Matrix.mul_apply, integratorChainA_pow_apply, integratorChainB_apply]
      let l₀ : Fin n := ⟨n - 1, by omega⟩
      rw [Finset.sum_eq_single l₀]
      · have heq : (r : ℕ) + k = (l₀ : ℕ) ↔ r = i := by
          rw [Fin.ext_iff]; dsimp only [k, l₀]; omega
        simp [l₀, show (l₀ : ℕ) + 1 = n by dsimp only [l₀]; omega, heq, Pi.single_apply, eq_comm]
      · intro l _ hne; simp [show (l : ℕ) + 1 ≠
        n from fun hln ↦ hne (Fin.ext (by dsimp only [l₀]; omega))]
      · intro hnot; exact absurd (Finset.mem_univ l₀) hnot
    rw [← hpow]
    exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ k (fun _ : Fin 1 ↦ 1)
  have hx_sum : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx_sum]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (x i) (hbasis i)

/-- **Remark 1 (canonical pair satisfies Assumption 1)**: for `1 ≤ n`,
`(integratorChainA n, integratorChainB n)` satisfies `CtNominalAssump n`. -/
theorem ctNominalAssump_integratorChain {n : ℕ} (hn : 1 ≤ n) :
    CtNominalAssump n (integratorChainA n) (integratorChainB n) :=
  ⟨isControllable_integratorChain n, le_rfl, integratorChainA_pow_self n,
    integratorChainA_pow_pred_ne_zero hn⟩

/-- **Remark 1 (single-input nilpotency index)**: for any single-input system (`m = 1`)
satisfying Assumption 1 (`CtNominalAssump q A B₀`), the Kalman rank condition forces `q = n`. -/
theorem CtNominalAssump.eq_dim_of_singleInput {n q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin 1) ℝ} (hAssump : CtNominalAssump q A B₀) : q = n := by
  have hrank : (ctKalmanMatrix A B₀ q).rank = n := hAssump.kalman_rank_eq.2
  have hle : (ctKalmanMatrix A B₀ q).rank ≤ q := by
    simpa [Fintype.card_prod, Fintype.card_fin] using (ctKalmanMatrix A B₀ q).rank_le_card_width
  exact le_antisymm hAssump.index_le (hrank ▸ hle)

/-- **Remark 1 (single-input integrator-chain canonical form)**: every single-input system
$(A, B_0)$ satisfying Assumption 1 (`CtNominalAssump q A B₀`, $m = 1$) can be transformed into
the canonical integrator chain `(integratorChainA n, integratorChainB n)` via an invertible state
transformation `P` (with `q = n`). -/
theorem exists_integratorChain_conj_singleInput {n q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin 1) ℝ} (hAssump : CtNominalAssump q A B₀) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ,
      IsUnit P ∧ P * A * P⁻¹ = integratorChainA n ∧ P * B₀ = integratorChainB n := by
  let b : Fin n → ℝ := fun r ↦ B₀ r 0
  let Q : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i (j : Fin n) ↦ ((A ^ (n - 1 - (j : ℕ))) *ᵥ b) i
  have hAQ : A * Q = Q * integratorChainA n := by
    ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL : (∑ k : Fin n, A i k * Q k j) = ((A ^ (n - 1 - (j : ℕ) + 1)) *ᵥ b) i := by
      have heq : (∑ k : Fin n, A i k * Q k j) = (A *ᵥ ((A ^ (n - 1 - (j : ℕ))) *ᵥ b)) i := by
        simp [Q, Matrix.mulVec, dotProduct]
      rw [heq, Matrix.mulVec_mulVec, ← pow_succ']
    rw [hL]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
    · have hAn : A ^ (n - 1 - (j : ℕ) + 1) = 0 := by
        rw [hj0, Nat.sub_zero, show n - 1 + 1 = n by omega]; exact hAssump.pow_n_eq_zero
      rw [hAn, Matrix.zero_mulVec, Pi.zero_apply]
      exact (Finset.sum_eq_zero fun k _ ↦ by simp [integratorChainA_apply, hj0]).symm
    · let k₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      symm
      rw [Finset.sum_eq_single k₀]
      · simp [Q, integratorChainA_apply, show (k₀ : ℕ) + 1 = (j : ℕ) by dsimp only [k₀]; omega,
          show n - 1 - (k₀ : ℕ) = n - 1 - (j : ℕ) + 1 by dsimp only [k₀]; omega]
      · intro k _ hne; simp [integratorChainA_apply, show (k : ℕ) + 1 ≠ (j : ℕ) from
          fun hkj ↦ hne (Fin.ext (by dsimp only [k₀]; omega))]
      · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
  have hQB : Q * integratorChainB n = B₀ := by
    ext i c; have hi := i.isLt; rw [Matrix.mul_apply, Subsingleton.elim c (0 : Fin 1)]
    let k₀ : Fin n := ⟨n - 1, by omega⟩
    rw [Finset.sum_eq_single k₀]
    · simp [Q, integratorChainB_apply, show (k₀ : ℕ) + 1 = n by dsimp only [k₀]; omega,
        show n - 1 - (k₀ : ℕ) = 0 by dsimp only [k₀]; omega, b]
    · intro k _ hne; simp [integratorChainB_apply, show (k : ℕ) + 1 ≠ n from
        fun hkn ↦ hne (Fin.ext (by dsimp only [k₀]; omega))]
    · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
  have hreach := Matrix.isControllable_iff_reachableSubmoduleUpTo_card.mp hAssump.isControllable
  rw [Fintype.card_fin, Matrix.reachableSubmoduleUpTo_def] at hreach
  have hrange_le : ⊤ ≤ LinearMap.range Q.mulVecLin := by
    rw [← hreach]
    refine iSup₂_le fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    rintro y ⟨w, rfl⟩
    let j₀ : Fin n := ⟨n - 1 - k, by omega⟩
    refine ⟨Pi.single j₀ (w 0), ?_⟩
    rw [Matrix.mulVecLin_apply]
    ext i; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j₀]
    · have hj0 : n - 1 - (j₀ : ℕ) = k := by dsimp only [j₀]; omega
      have hB0w : B₀ *ᵥ w = w 0 • b := by ext r; simp [Matrix.mulVec, dotProduct, b, mul_comm]
      simp only [Q, Matrix.of_apply, hj0, Pi.single_eq_same]
      rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, hB0w, Matrix.mulVec_smul, Pi.smul_apply,
        smul_eq_mul, mul_comm]
    · intro j _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
  have hQ : IsUnit Q := Matrix.mulVec_surjective_iff_isUnit.mp
    (LinearMap.range_eq_top.mp (top_unique hrange_le))
  have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  refine ⟨Q⁻¹, Matrix.isUnit_nonsing_inv_iff.mpr hQ, ?_, ?_⟩
  · rw [Matrix.nonsing_inv_nonsing_inv Q hQ_det, Matrix.mul_assoc Q⁻¹ A Q, hAQ,
      ← Matrix.mul_assoc Q⁻¹ Q (integratorChainA n), Matrix.nonsing_inv_mul Q hQ_det,
      Matrix.one_mul]
  · rw [← hQB, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hQ_det, Matrix.one_mul]

/-- **Remark 1 (integrator-chain solution reduction)**: any continuous-time solution $x$ of
the perturbed single-input system $(A, B_0 + \Delta B, u, f, w_1)$ under Assumption 1
(`CtNominalAssump q A B₀`) transforms via an invertible state transformation $z(t) = P x(t)$
into a solution of the perturbed integrator-chain system with nominal pair
`(integratorChainA n, integratorChainB n)`, transformed actuator uncertainty `P * dB`,
transformed nonlinearity `fun t z ↦ matMulVec P (f t (matMulVec P⁻¹ z))`, and transformed
disturbance `fun t ↦ matMulVec P (w₁ t)`. -/
theorem isCtSol_exists_integratorChain_conj {n q : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ dB : Matrix (Fin n) (Fin 1) ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hAssump : CtNominalAssump q A B₀) (hx : IsCtSol A (B₀ + dB) u f w₁ x) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ,
      IsUnit P ∧
      P * A * P⁻¹ = integratorChainA n ∧
      P * B₀ = integratorChainB n ∧
      IsCtSol (integratorChainA n) (integratorChainB n + P * dB) u
        (fun t z ↦ matMulVec P (f t (matMulVec P⁻¹ z)))
        (fun t ↦ matMulVec P (w₁ t)) (fun t ↦ matMulVec P (x t)) := by
  obtain ⟨P, hP, hPA, hPB₀⟩ := exists_integratorChain_conj_singleInput hAssump
  have hsol := IsCtSol.conj hP hx
  rw [hPA, Matrix.mul_add, hPB₀] at hsol
  exact ⟨P, hP, hPA, hPB₀, hsol⟩

/-- **Remark 1 (multi-input cyclic-direction integrator-chain form)**: if `1 ≤ n`, `A ^ n = 0`,
and some input direction `v : Fin m → ℝ` produces a controllable single-input slice
`(A, B₀ *ᵥ v)`, then `CtNominalAssump n A B₀` holds and an invertible state transformation `P`
reduces `A` to `integratorChainA n` and maps the column vector `B₀ *ᵥ v` to the canonical
integrator-chain input column `integratorChainB n`. -/
theorem exists_integratorChain_conj_of_cyclicInput {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ} {v : Fin m → ℝ} (hn : 1 ≤ n)
    (hctrl : Matrix.IsControllable A (Matrix.of fun i (_ : Fin 1) ↦ (B₀ *ᵥ v) i))
    (hAn : A ^ n = 0) :
    CtNominalAssump n A B₀ ∧
      ∃ P : Matrix (Fin n) (Fin n) ℝ,
        IsUnit P ∧
        P * A * P⁻¹ = integratorChainA n ∧
        (Matrix.of fun i (_ : Fin 1) ↦ ((P * B₀) *ᵥ v) i) = integratorChainB n := by
  let bCol : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ (B₀ *ᵥ v) i
  have hpred_ne : A ^ (n - 1) ≠ 0 := by
    intro hpred
    have hrank := (isControllable_iff_rank_ctKalmanMatrix_of_pow_eq_zero bCol hpred).mp hctrl
    have hle : (ctKalmanMatrix A bCol (n - 1)).rank ≤ n - 1 := by
      simpa [Fintype.card_prod, Fintype.card_fin] using
        (ctKalmanMatrix A bCol (n - 1)).rank_le_card_width
    omega
  have hAssump : CtNominalAssump n A B₀ := by
    refine ⟨?_, le_rfl, hAn, hpred_ne⟩
    rw [Matrix.isControllable_iff, ← top_le_iff,
      ← Matrix.isControllable_iff.mp hctrl]
    refine iSup_le fun k ↦ ?_
    rintro y ⟨w, rfl⟩
    have hb : bCol *ᵥ w = B₀ *ᵥ (w 0 • v) := by
      ext r; simp [bCol, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
    have heq : (A ^ k * bCol) *ᵥ w = (A ^ k * B₀) *ᵥ (w 0 • v) := by
      rw [← Matrix.mulVec_mulVec, hb, Matrix.mulVec_mulVec]
    rw [Matrix.mulVecLin_apply]
    change (A ^ k * bCol) *ᵥ w ∈ Matrix.reachableSubmodule A B₀
    rw [heq]
    exact Matrix.pow_mul_mulVec_mem_reachableSubmodule A B₀ k (w 0 • v)
  obtain ⟨P, hP, hPA, hPb⟩ :=
    exists_integratorChain_conj_singleInput (⟨hctrl, le_rfl, hAn,
      hpred_ne⟩ : CtNominalAssump n A bCol)
  refine ⟨hAssump, P, hP, hPA, ?_⟩
  have hmul : P * bCol = Matrix.of fun i (_ : Fin 1) ↦ ((P * B₀) *ᵥ v) i := by
    ext i c; rw [Subsingleton.elim c (0 : Fin 1)]
    change (P * bCol) i 0 = ((P * B₀) *ᵥ v) i
    rw [← Matrix.mulVec_mulVec]
    simp [bCol, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rwa [← hmul]

/-- **Remark 1 (multi-input cyclic-direction solution reduction)**: if `1 ≤ n`, `A ^ n = 0`, and
`(A, B₀)` admits a controllable input direction `v : Fin m → ℝ`, then any continuous-time
solution $x$ of `(A, B₀ + dB, u, f, w₁)` transforms via `z(t) = P x(t)` into a solution on
the canonical integrator-chain state matrix `integratorChainA n` whose nominal input matrix maps
`v` to the canonical last-coordinate input vector. -/
theorem isCtSol_exists_integratorChain_conj_of_cyclicInput {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B₀ dB : Matrix (Fin n) (Fin m) ℝ} {v : Fin m → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w₁ x : ℝ → EuclideanSpace ℝ (Fin n)} (hn : 1 ≤ n)
    (hctrl : Matrix.IsControllable A (Matrix.of fun i (_ : Fin 1) ↦ (B₀ *ᵥ v) i))
    (hAn : A ^ n = 0) (hx : IsCtSol A (B₀ + dB) u f w₁ x) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ,
      IsUnit P ∧
      P * A * P⁻¹ = integratorChainA n ∧
      (Matrix.of fun i (_ : Fin 1) ↦ ((P * B₀) *ᵥ v) i) = integratorChainB n ∧
      IsCtSol (integratorChainA n) (P * B₀ + P * dB) u
        (fun t z ↦ matMulVec P (f t (matMulVec P⁻¹ z)))
        (fun t ↦ matMulVec P (w₁ t)) (fun t ↦ matMulVec P (x t)) := by
  obtain ⟨_, P, hP, hPA, hPBv⟩ := exists_integratorChain_conj_of_cyclicInput hn hctrl hAn
  have hsol := IsCtSol.conj hP hx
  rw [hPA, Matrix.mul_add] at hsol
  exact ⟨P, hP, hPA, hPBv, hsol⟩

/-- **Remark 1 (multi-input boundary & `q < n` witness)**: for general multi-input systems
($m \ge 2$) satisfying Assumption 1 (`CtNominalAssump q A B₀`), the nilpotency index `q` may be
strictly smaller than `n` and a pure invertible state transformation $z = P x$ does not
necessarily conjugate $A$ to a *single* `n × n` integrator chain `integratorChainA n` (in
general $P A P^{-1}$ decomposes into multiple Jordan integrator blocks): for $n = m = 2$,
$(A, B_0) = (0, I_2)$ satisfies `CtNominalAssump 1` (with `q = 1 < 2`) yet is not similar to
`integratorChainA 2`. -/
theorem not_exists_single_integratorChain_conj_twoByTwo_zero :
    CtNominalAssump 1 (0 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ,
        IsUnit P ∧ P * (0 : Matrix (Fin 2) (Fin 2) ℝ) * P⁻¹ = integratorChainA 2 := by
  refine ⟨⟨?_, by norm_num, by simp, ?_⟩, ?_⟩
  · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro x
    rw [← (show ((0 : Matrix (Fin 2) (Fin 2) ℝ) ^ 0 * 1) *ᵥ x = x by simp)]
    exact Matrix.pow_mul_mulVec_mem_reachableSubmodule _ _ 0 x
  · intro hzero; have h00 := congr_fun (congr_fun hzero 0) 0; simp at h00
  · rintro ⟨P, -, hPA⟩
    simp only [Matrix.mul_zero, Matrix.zero_mul] at hPA
    have h01 := congr_fun (congr_fun hPA 0) 1; simp [integratorChainA_apply] at h01

end SimilarityRemarkOne

end Papers.arxiv_2607_24595
