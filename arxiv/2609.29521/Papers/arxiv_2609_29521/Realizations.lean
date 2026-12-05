/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto De Marchi and Dominique Orban, "Envelopt: Constrained Convex Composite Optimization",
arXiv:2609.29521 (2026), https://arxiv.org/abs/2609.29521. Original paper Copyright (c) 2026
Alberto De Marchi and Dominique Orban, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/, provided without
warranties (see Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_29521.Complexity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Concrete Realizations of Envelopt and Intended-Domain Instantiation

Concrete realizations of `Problem.AlgEnvelopt` for *Envelopt: Constrained Convex Composite
Optimization* (`arXiv:2609.29521`): unconditional parameter limits and penalty counting for
`AlgEnveloptBCL`, a direct Lyapunov proof of Conn–Gould–Toint (1991, Lemma 4.1) in asymptotic
(`ε = 0`) and stopping (`0 < ε`) modes, non-terminating safeguards and AKKT convergence,
stopping-mode BCL complexity bounds, the Birgin–Martínez safeguarded projection realization, and
non-degenerate 2D witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations
* `Problem.AlgEnveloptBCL`, `Problem.AlgEnveloptBCL.tendsto_eps_zero`,
  `Problem.AlgEnveloptBCL.tendsto_η_zero`, `Problem.AlgEnveloptBCL.omega`,
  `Problem.AlgEnveloptBCL.μ_eq_pow_omega`, `Problem.AlgEnveloptBCL.toComplexityRuleOfEpsZero`.
* `Problem.AlgEnveloptBCL.lyapunovPotential_le_pow_omega_of_eps_zero`,
  `Problem.AlgEnveloptBCL.mu_mul_norm_yhat_le_of_eps_zero`,
  `Problem.AlgEnveloptBCL.bclStoppingBound`, `Problem.AlgEnveloptBCL.safeguard`,
  `Problem.AlgEnveloptBCL.exists_isEpsKKT_le_of_mu_bounded`,
  `Problem.AlgEnveloptBCL.exists_isEpsKKT_or_isProxyInfeasible_le`.
* `Problem.AlgEnveloptSafeguarded`, `Problem.AlgEnveloptSafeguarded.safeguard`, `witnessProblem2D`,
  `witnessBCL2D`, `exists_nondegenerate_2d_bcl_witness`, `witnessBCL2DStopping`,
  `exists_nondegenerate_2d_bcl_stopping_witness`.

## Source correspondence & errata
* `envelopt.tex`: §6.1 (`sec:concrete_implementations_envelopt`,
  Proposition 6.1, `alg:envelopt-bcl`, lines 1056–1100; see also lines 759 and 788). Errata: none.
-/

open Filter Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

@[expose] public section
noncomputable section
namespace Papers.arxiv_2609_29521
section RealizationStructures
variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Concrete bound-constrained Lagrangian (BCL) realization of `Problem.AlgEnvelopt`, modeled
after Conn, Gould & Toint (1991). Allowing `0 ≤ ε` covers both finite-tolerance stopping mode
(`0 < ε`) and asymptotic mode (`ε = 0`). -/
structure Problem.AlgEnveloptBCL (P : Problem X Y Z) extends P.AlgEnvelopt where
  /-- Primal feasibility threshold sequence `η_k`. -/
  η : ℕ → ℝ
  /-- Stopping tolerance `ε ≥ 0` (`0 < ε` in stopping mode, `ε = 0` in asymptotic mode). -/
  ε : ℝ
  /-- Penalty contraction factor `κ_μ ∈ (0, 1)`. -/
  κμ : ℝ
  /-- Step-size cap `γ ∈ (0, 1)` in `α_{k+1} = min(γ, μ_{k+1})`. -/
  γ : ℝ
  /-- Penalty-reset exponent `α_ε > 0` for `ε_{k+1}`. -/
  αε : ℝ
  /-- Penalty-reset exponent `α_η > 0` for `η_{k+1}`. -/
  αη : ℝ
  /-- Successful-step exponent `β_ε > 0` for `ε_{k+1}`. -/
  βε : ℝ
  /-- Successful-step exponent `β_η > 0` for `η_{k+1}`. -/
  βη : ℝ
  /-- Reference subproblem stationarity scale `ε_1 > 0` (`ε ≤ ε_1`). -/
  ε1 : ℝ
  /-- Reference feasibility threshold scale `η_1 > 0` (`ε ≤ η_1`). -/
  η1 : ℝ
  η_pos : ∀ k, 0 < η k
  ε_nonneg : 0 ≤ ε
  κμ_pos : 0 < κμ
  κμ_lt_one : κμ < 1
  γ_pos : 0 < γ
  γ_lt_one : γ < 1
  αε_pos : 0 < αε
  αη_pos : 0 < αη
  βε_pos : 0 < βε
  βη_pos : 0 < βη
  ε1_pos : 0 < ε1
  ε_le_ε1 : ε ≤ ε1
  η1_pos : 0 < η1
  ε_le_η1 : ε ≤ η1
  eps_zero_le : toAlgEnvelopt.eps 0 ≤ ε1
  η_zero_le : η 0 ≤ η1
  update_of_le : ∀ k, ‖P.F (toAlgEnvelopt.x k) - toAlgEnvelopt.u k‖ ≤ max ε (η k) →
    toAlgEnvelopt.μ (k + 1) = toAlgEnvelopt.μ k ∧ toAlgEnvelopt.yhat (k + 1) = toAlgEnvelopt.y k ∧
      toAlgEnvelopt.eps (k + 1) = toAlgEnvelopt.eps k * (min γ (toAlgEnvelopt.μ (k + 1) : ℝ)) ^ βε ∧
      η (k + 1) = η k * (min γ (toAlgEnvelopt.μ (k + 1) : ℝ)) ^ βη
  update_of_gt : ∀ k, max ε (η k) < ‖P.F (toAlgEnvelopt.x k) - toAlgEnvelopt.u k‖ →
    (toAlgEnvelopt.μ (k + 1) : ℝ) = κμ * (toAlgEnvelopt.μ k : ℝ) ∧
      toAlgEnvelopt.yhat (k + 1) = toAlgEnvelopt.yhat k ∧
      toAlgEnvelopt.eps (k + 1) = ε1 * (min γ (toAlgEnvelopt.μ (k + 1) : ℝ)) ^ αε ∧
      η (k + 1) = η1 * (min γ (toAlgEnvelopt.μ (k + 1) : ℝ)) ^ αη

/-- Safeguarded multiplier-projection realization of `Problem.AlgEnvelopt`, modeled after
Birgin & Martínez (2014): `ŷ_{k+1} = Proj_{Yset}(y_k)` onto a nonempty compact convex set
`Yset`, while `μ_k` stays constant when feasibility contracts by `τ ∈ (0, 1)` and shrinks by
`κ_μ ∈ (0, 1)` otherwise. -/
structure Problem.AlgEnveloptSafeguarded (P : Problem X Y Z) extends P.AlgEnvelopt where
  /-- Compact convex safeguarding set onto which multiplier estimates are projected. -/
  Yset : Set Y
  /-- Sufficient feasibility decrease factor `τ ∈ (0, 1)`. -/
  τ : ℝ
  /-- Penalty contraction factor `κ_μ ∈ (0, 1)`. -/
  κμ : ℝ
  nonempty_Yset : Yset.Nonempty
  isCompact_Yset : IsCompact Yset
  convex_Yset : Convex ℝ Yset
  τ_pos : 0 < τ
  τ_lt_one : τ < 1
  κμ_pos : 0 < κμ
  κμ_lt_one : κμ < 1
  yhat_zero_mem : toAlgEnvelopt.yhat 0 ∈ Yset
  yhat_succ : ∀ k, toAlgEnvelopt.yhat (k + 1) = Metric.nearestPointProj Yset (toAlgEnvelopt.y k)
  μ_update_zero : toAlgEnvelopt.μ 1 = toAlgEnvelopt.μ 0 ∨
    (toAlgEnvelopt.μ 1 : ℝ) ≤ κμ * (toAlgEnvelopt.μ 0 : ℝ)
  μ_update_succ_of_le : ∀ k, ‖P.F (toAlgEnvelopt.x (k + 1)) - toAlgEnvelopt.u (k + 1)‖ ≤
    τ * ‖P.F (toAlgEnvelopt.x k) - toAlgEnvelopt.u k‖ →
    toAlgEnvelopt.μ (k + 2) = toAlgEnvelopt.μ (k + 1)
  μ_update_succ_of_gt : ∀ k, τ * ‖P.F (toAlgEnvelopt.x k) - toAlgEnvelopt.u k‖ <
    ‖P.F (toAlgEnvelopt.x (k + 1)) - toAlgEnvelopt.u (k + 1)‖ →
    (toAlgEnvelopt.μ (k + 2) : ℝ) ≤ κμ * (toAlgEnvelopt.μ (k + 1) : ℝ)
end RealizationStructures
end Papers.arxiv_2609_29521
end
end
public section
noncomputable section
namespace Papers.arxiv_2609_29521
/-! ### BCL Realization, Lyapunov Bounds, Safeguards, and Complexity -/

private lemma tendsto_zero_of_eventually_le_mul {a : ℕ → ℝ} {q : ℝ} {K : ℕ}
    (ha : ∀ k, 0 ≤ a k) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ k, K ≤ k → a (k + 1) ≤ q * a k) : Tendsto a atTop (𝓝 0) := by
  have hrun : ∀ d : ℕ, a (K + d) ≤ q ^ d * a K := Nat.rec (by simp) fun d ih ↦ by
    rw [Nat.succ_eq_add_one, ← Nat.add_assoc, pow_succ', mul_assoc]
    exact (hstep (K + d) (Nat.le_add_right K d)).trans (mul_le_mul_of_nonneg_left ih hq0)
  rw [← tendsto_add_atTop_iff_nat K]; simpa only [Nat.add_comm] using squeeze_zero
    (fun d ↦ ha (K + d)) hrun
    (by simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (a K))
private lemma pow_mul_le_of_log_div_le {κ init target : ℝ} {m : ℕ} (hκ_pos : 0 < κ) (hκ_lt : κ < 1)
    (hinit : 0 < init) (htarget : 0 < target) (hm : Real.log (target / init) / Real.log κ ≤ m) :
    κ ^ m * init ≤ target := by
  have hlogκ : Real.log κ < 0 := Real.log_neg hκ_pos hκ_lt
  have hmul : Real.log (κ ^ m) ≤ Real.log (target / init) := by
    rw [Real.log_pow]; have h := mul_le_mul_of_nonpos_right hm hlogκ.le
    rwa [div_mul_cancel₀ _ hlogκ.ne] at h
  have hpow := (Real.log_le_log_iff (pow_pos hκ_pos m) (div_pos htarget hinit)).1 hmul
  have hres := mul_le_mul_of_nonneg_right hpow hinit.le; rwa [div_mul_cancel₀ _ hinit.ne'] at hres
private lemma pow_rpow_comm_nat {x α : ℝ} (hx : 0 ≤ x) (m : ℕ) : (x ^ m) ^ α = (x ^ α) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm, Real.rpow_mul hx, Real.rpow_natCast]
namespace Problem.AlgEnveloptBCL
section BCLAnalysis
variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] {P : Problem X Y Z}
/-- Step-size contraction base `α_{k+1} = min(γ, μ_{k+1})` at outer iteration `k`. -/
def αNext (B : P.AlgEnveloptBCL) (k : ℕ) : ℝ := min B.γ (B.μ (k + 1) : ℝ)
/-- Definitional formula for `AlgEnveloptBCL.αNext`. -/
theorem αNext_def (B : P.AlgEnveloptBCL) (k : ℕ) : B.αNext k = min B.γ (B.μ (k + 1) : ℝ) := (rfl)
private lemma αNext_pos (B : P.AlgEnveloptBCL) (k : ℕ) : 0 < B.αNext k :=
  lt_min B.γ_pos (NNReal.coe_pos.2 (B.μ_pos (k + 1)))
private lemma αNext_le_γ (B : P.AlgEnveloptBCL) (k : ℕ) : B.αNext k ≤ B.γ := min_le_left _ _
private lemma αNext_le_μ (B : P.AlgEnveloptBCL) (k : ℕ) : B.αNext k ≤ (B.μ (k + 1) : ℝ) :=
  min_le_right _ _
private lemma αNext_lt_one (B : P.AlgEnveloptBCL) (k : ℕ) : B.αNext k < 1 :=
  (B.αNext_le_γ k).trans_lt B.γ_lt_one
private lemma qη_lt_one (B : P.AlgEnveloptBCL) : B.γ ^ B.βη < 1 :=
  Real.rpow_lt_one B.γ_pos.le B.γ_lt_one B.βη_pos
private lemma one_sub_qη_pos (B : P.AlgEnveloptBCL) : 0 < 1 - B.γ ^ B.βη := sub_pos.2 B.qη_lt_one
private lemma max_κμ_lt_one (B : P.AlgEnveloptBCL) : max B.κμ (B.κμ ^ B.αη) < 1 :=
  max_lt B.κμ_lt_one (Real.rpow_lt_one B.κμ_pos.le B.κμ_lt_one B.αη_pos)

/-- The penalty sequence `B.μ` of `AlgEnveloptBCL` is antitone (`μ_{k+1} ≤ μ_k`). -/
theorem antitone_μ (B : P.AlgEnveloptBCL) : Antitone B.μ := antitone_nat_of_succ_le fun k ↦ by
  by_cases hk : ‖P.F (B.x k) - B.u k‖ ≤ max B.ε (B.η k)
  · exact (B.update_of_le k hk).1.le
  · rw [← NNReal.coe_le_coe, (B.update_of_gt k (lt_of_not_ge hk)).1]
    exact (mul_le_mul_of_nonneg_right B.κμ_lt_one.le (B.μ k).coe_nonneg).trans_eq (one_mul _)

/-- Number of penalty-parameter updates performed prior to iteration `k`:
`ω(k) = |{i ∈ {0, ..., k - 1} | max(ε, η_i) < ‖F(x_i) - u_i‖}|`. -/
def omega (B : P.AlgEnveloptBCL) (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i ↦ max B.ε (B.η i) < ‖P.F (B.x i) - B.u i‖)).card
/-- Definitional formula for `AlgEnveloptBCL.omega`. -/
theorem omega_def (B : P.AlgEnveloptBCL) (k : ℕ) : B.omega k =
    ((Finset.range k).filter (fun i ↦ max B.ε (B.η i) < ‖P.F (B.x i) - B.u i‖)).card := (rfl)
@[simp] theorem omega_zero (B : P.AlgEnveloptBCL) : B.omega 0 = 0 := by simp [omega_def]
/-- `ω(k + 1) = ω(k) + 1` on a penalty-update step `max(ε, η_k) < ‖F(x_k) - u_k‖`. -/
theorem omega_succ_of_gt (B : P.AlgEnveloptBCL) {k : ℕ}
    (hk : max B.ε (B.η k) < ‖P.F (B.x k) - B.u k‖) : B.omega (k + 1) = B.omega k + 1 := by
  rw [omega_def, omega_def, Finset.range_add_one, Finset.filter_insert, ite_eq_left hk,
    Finset.card_insert_of_notMem]; simp
/-- `ω(k + 1) = ω(k)` on a non-penalty step `‖F(x_k) - u_k‖ ≤ max(ε, η_k)`. -/
theorem omega_succ_of_le (B : P.AlgEnveloptBCL) {k : ℕ}
    (hk : ‖P.F (B.x k) - B.u k‖ ≤ max B.ε (B.η k)) : B.omega (k + 1) = B.omega k := by
  rw [omega_def, omega_def, Finset.range_add_one, Finset.filter_insert, ite_eq_right (not_lt.2 hk)]
/-- The penalty-update counter `B.omega` is monotone nondecreasing. -/
theorem monotone_omega (B : P.AlgEnveloptBCL) : Monotone B.omega := monotone_nat_of_le_succ fun k ↦
  if hk : max B.ε (B.η k) < ‖P.F (B.x k) - B.u k‖ then B.omega_succ_of_gt hk ▸ Nat.le_succ _
  else (B.omega_succ_of_le (le_of_not_gt hk)).ge
private lemma omega_le_self (B : P.AlgEnveloptBCL) (k : ℕ) : B.omega k ≤ k :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range k)
/-- Unconditional exact geometric formula `μ_k = κ_μ ^ ω(k) * μ_0` in `AlgEnveloptBCL`. -/
theorem μ_eq_pow_omega (B : P.AlgEnveloptBCL) (k : ℕ) :
    (B.μ k : ℝ) = B.κμ ^ B.omega k * (B.μ 0 : ℝ) :=
  Nat.rec (by simp) (fun k ih ↦ by
    by_cases hk : max B.ε (B.η k) < ‖P.F (B.x k) - B.u k‖
    · rw [B.omega_succ_of_gt hk, (B.update_of_gt k hk).1, ih, pow_succ', mul_assoc]
    · rw [B.omega_succ_of_le (le_of_not_gt hk), (B.update_of_le k (le_of_not_gt hk)).1, ih]) k
/-- Unconditional ceiling bound on `B.omega k` whenever `μ_k ≥ μbar > 0` for all `k`. -/
theorem omega_le_ceil_of_μ_lower_bound (B : P.AlgEnveloptBCL) {μbar : ℝ≥0} (hμbar_pos : 0 < μbar)
    (hμbar : ∀ k, μbar ≤ B.μ k) (k : ℕ) :
    B.omega k ≤ Nat.ceil (Real.log ((μbar : ℝ) / (B.μ 0 : ℝ)) / Real.log B.κμ) := by
  have hμ0 : (0 : ℝ) < B.μ 0 := NNReal.coe_pos.2 (B.μ_pos 0)
  have hlogκ : Real.log B.κμ < 0 := Real.log_neg B.κμ_pos B.κμ_lt_one
  have hdiv : (μbar : ℝ) / (B.μ 0 : ℝ) ≤ B.κμ ^ B.omega k := by
    rw [div_le_iff₀ hμ0, ← B.μ_eq_pow_omega k]; exact NNReal.coe_le_coe.2 (hμbar k)
  have hlog := (Real.log_le_log (div_pos (NNReal.coe_pos.2 hμbar_pos) hμ0) hdiv).trans_eq
    (Real.log_pow B.κμ (B.omega k))
  have hmul := mul_le_mul_of_nonpos_right hlog (inv_lt_zero.2 hlogκ).le
  rw [mul_inv_cancel_right₀ hlogκ.ne, ← div_eq_mul_inv] at hmul
  exact Nat.cast_le.1 (hmul.trans (Nat.le_ceil _))
private lemma eventually_le_max_of_μ_bdd (B : P.AlgEnveloptBCL) {μbar : ℝ≥0}
    (hμbar_pos : 0 < μbar) (hμbar : ∀ k, μbar ≤ B.μ k) :
    ∃ K, ∀ k, K ≤ k → ‖P.F (B.x k) - B.u k‖ ≤ max B.ε (B.η k) := by
  by_contra! hinf
  have hgrow : ∀ n : ℕ, ∃ K, n ≤ B.omega K := Nat.rec ⟨0, Nat.zero_le _⟩ fun _ ⟨K, hK⟩ ↦
    let ⟨k, hkK, hgt⟩ := hinf K
    ⟨k + 1, B.omega_succ_of_gt hgt ▸ Nat.succ_le_succ (hK.trans (B.monotone_omega hkK))⟩
  obtain ⟨K, hK⟩ := hgrow (Nat.ceil (Real.log ((μbar : ℝ) / (B.μ 0 : ℝ)) / Real.log B.κμ) + 1)
  exact not_lt_of_ge (B.omega_le_ceil_of_μ_lower_bound hμbar_pos hμbar K) (Nat.lt_of_succ_le hK)
private lemma bcl_seq_bdd_and_tendsto_zero (B : P.AlgEnveloptBCL) {s : ℕ → ℝ} {s1 αs βs : ℝ}
    (hs_pos : ∀ k, 0 < s k) (hs1_pos : 0 < s1) (hs0 : s 0 ≤ s1) (hαs_pos : 0 < αs)
    (hβs_pos : 0 < βs)
    (hle : ∀ k, ‖P.F (B.x k) - B.u k‖ ≤ max B.ε (B.η k) → s (k + 1) = s k * B.αNext k ^ βs)
    (hgt : ∀ k, max B.ε (B.η k) < ‖P.F (B.x k) - B.u k‖ → s (k + 1) = s1 * B.αNext k ^ αs) :
    (∀ k, s k ≤ s1) ∧ Tendsto s atTop (𝓝 0) := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · induction k with
    | zero => exact hs0
    | succ k ih =>
      by_cases hk : ‖P.F (B.x k) - B.u k‖ ≤ max B.ε (B.η k)
      · rw [hle k hk]; exact ((mul_le_mul_of_nonneg_left (Real.rpow_le_one (B.αNext_pos k).le
          (B.αNext_lt_one k).le hβs_pos.le) (hs_pos k).le).trans_eq (mul_one _)).trans ih
      · rw [hgt k (lt_of_not_ge hk)]; exact (mul_le_mul_of_nonneg_left (Real.rpow_le_one
          (B.αNext_pos k).le (B.αNext_lt_one k).le hαs_pos.le) hs1_pos.le).trans_eq (mul_one _)
  · set qs : ℝ := B.γ ^ βs
    have hqs_pos : 0 < qs := Real.rpow_pos_of_pos B.γ_pos βs
    have hqs_lt : qs < 1 := Real.rpow_lt_one B.γ_pos.le B.γ_lt_one hβs_pos
    have hstep_le k (hk : ‖P.F (B.x k) - B.u k‖ ≤ max B.ε (B.η k)) : s (k + 1) ≤ qs * s k := by
      rw [hle k hk, mul_comm]; exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (B.αNext_pos k).le (B.αNext_le_γ k) hβs_pos.le) (hs_pos k).le
    by_cases hbdd : ∃ μbar : ℝ≥0, 0 < μbar ∧ ∀ k, μbar ≤ B.μ k
    · rcases hbdd with ⟨μbar, hμbar_pos, hμbar⟩
      obtain ⟨K, hK⟩ := eventually_le_max_of_μ_bdd B hμbar_pos hμbar
      exact tendsto_zero_of_eventually_le_mul (fun k ↦ (hs_pos k).le) hqs_pos.le hqs_lt
        fun k hk ↦ hstep_le k (hK k hk)
    · push Not at hbdd
      have hμ_zero : Tendsto (fun k ↦ (B.μ k : ℝ)) atTop (𝓝 0) :=
        tendsto_order.2 ⟨fun _ hb ↦ Eventually.of_forall fun k ↦ hb.trans_le (B.μ k).coe_nonneg,
          fun δ hδ ↦ let ⟨N, hN⟩ := hbdd ⟨δ, hδ.le⟩ hδ; eventually_atTop.2 ⟨N, fun _ hk ↦
            (NNReal.coe_le_coe.2 (B.antitone_μ hk)).trans_lt (NNReal.coe_lt_coe.2 hN)⟩⟩
      have hα_zero : Tendsto B.αNext atTop (𝓝 0) := squeeze_zero (fun k ↦ (B.αNext_pos k).le)
        B.αNext_le_μ ((tendsto_add_atTop_iff_nat 1).2 hμ_zero)
      have hrst_zero : Tendsto (fun k ↦ s1 * B.αNext k ^ αs) atTop (𝓝 0) := by
        have hcont := (Real.continuousAt_rpow_const 0 αs (.inr hαs_pos.le)).tendsto
        rw [Real.zero_rpow hαs_pos.ne'] at hcont
        simpa only [Function.comp_def, mul_zero] using (hcont.comp hα_zero).const_mul s1
      refine tendsto_order.2 ⟨fun _ hb ↦ Eventually.of_forall fun k ↦ hb.trans (hs_pos k),
        fun δ hδ ↦ ?_⟩
      obtain ⟨N, hN⟩ := ((tendsto_order.1 hrst_zero).2 (δ / 2) (half_pos hδ)).exists_forall_of_atTop
      have hrec : ∀ d : ℕ, s (N + d) ≤ qs ^ d * s N + δ / 2 := Nat.rec (by simp; linarith)
        fun d ih ↦ by
          rw [Nat.succ_eq_add_one, ← Nat.add_assoc]
          by_cases hk : ‖P.F (B.x (N + d)) - B.u (N + d)‖ ≤ max B.ε (B.η (N + d))
          · have h1 := (hstep_le (N + d) hk).trans (mul_le_mul_of_nonneg_left ih hqs_pos.le)
            rw [mul_add, ← mul_assoc, ← pow_succ'] at h1; nlinarith
          · linarith [hgt (N + d) (lt_of_not_ge hk), hN (N + d) (Nat.le_add_right N d),
              mul_nonneg (pow_nonneg hqs_pos.le (d + 1)) (hs_pos N).le]
      have hpow_zero : Tendsto (fun d : ℕ ↦ qs ^ d * s N) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hqs_pos.le hqs_lt).mul_const (s N)
      obtain ⟨D, hD⟩ := ((tendsto_order.1 hpow_zero).2 (δ / 2) (half_pos hδ)).exists_forall_of_atTop
      refine eventually_atTop.2 ⟨N + D, fun k hk ↦ ?_⟩
      have hbd := hrec (k - N); rw [Nat.add_sub_cancel' (by omega)] at hbd
      linarith [hD (k - N) (by omega)]
/-- Every feasibility threshold satisfies `B.η k ≤ B.η1`. -/
theorem η_le_η1 (B : P.AlgEnveloptBCL) (k : ℕ) : B.η k ≤ B.η1 :=
  (bcl_seq_bdd_and_tendsto_zero B B.η_pos B.η1_pos B.η_zero_le B.αη_pos B.βη_pos
    (fun j hj ↦ (B.update_of_le j hj).2.2.2) (fun j hj ↦ (B.update_of_gt j hj).2.2.2)).1 k
/-- Every subproblem tolerance satisfies `B.eps k ≤ B.ε1`. -/
theorem eps_le_ε1 (B : P.AlgEnveloptBCL) (k : ℕ) : B.eps k ≤ B.ε1 :=
  (bcl_seq_bdd_and_tendsto_zero B B.eps_pos B.ε1_pos B.eps_zero_le B.αε_pos B.βε_pos
    (fun j hj ↦ (B.update_of_le j hj).2.2.1) (fun j hj ↦ (B.update_of_gt j hj).2.2.1)).1 k
/-- Subproblem stationarity tolerances `B.eps` vanish asymptotically (`ε_k → 0`). -/
theorem tendsto_eps_zero (B : P.AlgEnveloptBCL) : Tendsto B.eps atTop (𝓝 0) :=
  (bcl_seq_bdd_and_tendsto_zero B B.eps_pos B.ε1_pos B.eps_zero_le B.αε_pos B.βε_pos
    (fun j hj ↦ (B.update_of_le j hj).2.2.1) (fun j hj ↦ (B.update_of_gt j hj).2.2.1)).2
/-- Primal feasibility thresholds `B.η` vanish asymptotically (`η_k → 0`). -/
theorem tendsto_η_zero (B : P.AlgEnveloptBCL) : Tendsto B.η atTop (𝓝 0) :=
  (bcl_seq_bdd_and_tendsto_zero B B.η_pos B.η1_pos B.η_zero_le B.αη_pos B.βη_pos
    (fun j hj ↦ (B.update_of_le j hj).2.2.2) (fun j hj ↦ (B.update_of_gt j hj).2.2.2)).2
/-- Geometric `ComplexityRule` induced directly by `AlgEnveloptBCL` in asymptotic mode `B.ε = 0`. -/
def toComplexityRuleOfEpsZero (B : P.AlgEnveloptBCL) (hε : B.ε = 0) :
    B.toAlgEnvelopt.ComplexityRule where
  η := B.η; η_pos := B.η_pos; κμ := B.κμ; κη := B.γ ^ B.βη; κε := B.γ ^ B.βε
  κμ_pos := B.κμ_pos; κμ_lt_one := B.κμ_lt_one
  κη_pos := Real.rpow_pos_of_pos B.γ_pos B.βη; κη_lt_one := B.qη_lt_one
  κε_pos := Real.rpow_pos_of_pos B.γ_pos B.βε
  κε_lt_one := Real.rpow_lt_one B.γ_pos.le B.γ_lt_one B.βε_pos
  penalty_step k hk := by
    rw [← max_eq_right (hε ▸ (B.η_pos k).le : B.ε ≤ B.η k)] at hk; exact (B.update_of_gt k hk).1.le
  subproblem_step k hk := by
    obtain ⟨hμ, -, heps, hη⟩ := B.update_of_le k (hk.trans (le_max_right _ _))
    refine ⟨hμ, ?_, ?_⟩
    · rw [hη, ← B.αNext_def, mul_comm]; exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (B.αNext_pos k).le (B.αNext_le_γ k) B.βη_pos.le) (B.η_pos k).le
    · rw [heps, ← B.αNext_def, mul_comm]; exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (B.αNext_pos k).le (B.αNext_le_γ k) B.βε_pos.le) (B.eps_pos k).le
@[simp] theorem toComplexityRuleOfEpsZero_η (B : P.AlgEnveloptBCL) (hε : B.ε = 0) :
    (B.toComplexityRuleOfEpsZero hε).η = B.η := (rfl)
@[simp] theorem toComplexityRuleOfEpsZero_κμ (B : P.AlgEnveloptBCL) (hε : B.ε = 0) :
    (B.toComplexityRuleOfEpsZero hε).κμ = B.κμ := (rfl)
@[simp] theorem toComplexityRuleOfEpsZero_κη (B : P.AlgEnveloptBCL) (hε : B.ε = 0) :
    (B.toComplexityRuleOfEpsZero hε).κη = B.γ ^ B.βη := (rfl)
@[simp] theorem toComplexityRuleOfEpsZero_κε (B : P.AlgEnveloptBCL) (hε : B.ε = 0) :
    (B.toComplexityRuleOfEpsZero hε).κε = B.γ ^ B.βε := (rfl)
@[simp] theorem omega_toComplexityRuleOfEpsZero (B : P.AlgEnveloptBCL) (hε : B.ε = 0) (k : ℕ) :
    (B.toComplexityRuleOfEpsZero hε).omega k = B.omega k := by
  rw [Problem.AlgEnvelopt.ComplexityRule.omega_def, B.omega_def]; congr 1
  exact Finset.filter_congr fun i _ ↦ by
    rw [B.toComplexityRuleOfEpsZero_η, hε, max_eq_right (B.η_pos i).le]

/-- Lyapunov potential `Φ_k = μ_k ‖ŷ_k‖ + η_k / (1 - γ ^ β_η)` for Conn, Gould & Toint (1991). -/
def lyapunovPotential (B : P.AlgEnveloptBCL) (k : ℕ) : ℝ :=
  (B.μ k : ℝ) * ‖B.yhat k‖ + B.η k / (1 - B.γ ^ B.βη)
/-- Definitional formula for `AlgEnveloptBCL.lyapunovPotential`. -/
theorem lyapunovPotential_def (B : P.AlgEnveloptBCL) (k : ℕ) :
    B.lyapunovPotential k = (B.μ k : ℝ) * ‖B.yhat k‖ + B.η k / (1 - B.γ ^ B.βη) := (rfl)
/-- Geometric contraction rate `κ_ρ = (1 + max(κ_μ, κ_μ ^ α_η)) / 2 ∈ (0, 1)` for `μ_k ‖ŷ_k‖`. -/
def bclRate (B : P.AlgEnveloptBCL) : ℝ := (1 + max B.κμ (B.κμ ^ B.αη)) / 2
/-- Definitional formula for `AlgEnveloptBCL.bclRate`. -/
theorem bclRate_def (B : P.AlgEnveloptBCL) : B.bclRate = (1 + max B.κμ (B.κμ ^ B.αη)) / 2 := (rfl)
/-- Explicit prefactor `ρ_0 > 0` in the Conn, Gould & Toint (1991) bound `μ_k ‖ŷ_k‖ ≤ ρ_0 κ_ρ^ω`. -/
def bclBound (B : P.AlgEnveloptBCL) : ℝ := max (B.lyapunovPotential 0)
  (((B.η1 / (1 - B.γ ^ B.βη)) * (B.μ 0 : ℝ) ^ B.αη) / (B.bclRate - B.κμ))
/-- Definitional formula for `AlgEnveloptBCL.bclBound`. -/
theorem bclBound_def (B : P.AlgEnveloptBCL) : B.bclBound = max (B.lyapunovPotential 0)
    (((B.η1 / (1 - B.γ ^ B.βη)) * (B.μ 0 : ℝ) ^ B.αη) / (B.bclRate - B.κμ)) := (rfl)
/-- Stopping-mode multiplier-product prefactor accounting for at most `Neps` pre-threshold steps. -/
def bclStoppingBound (B : P.AlgEnveloptBCL) (Neps : ℕ) : ℝ :=
  B.bclBound + ((Neps : ℝ) * B.ε) / ((B.bclRate - B.κμ) * B.bclRate ^ Neps)
/-- Definitional formula for `AlgEnveloptBCL.bclStoppingBound`. -/
theorem bclStoppingBound_def (B : P.AlgEnveloptBCL) (Neps : ℕ) : B.bclStoppingBound Neps =
    B.bclBound + ((Neps : ℝ) * B.ε) / ((B.bclRate - B.κμ) * B.bclRate ^ Neps) := (rfl)
/-- Strict positivity `0 < B.bclRate`. -/
theorem bclRate_pos (B : P.AlgEnveloptBCL) : 0 < B.bclRate := by
  rw [bclRate_def]; linarith [B.κμ_pos.trans_le (le_max_left B.κμ (B.κμ ^ B.αη))]
/-- Strict contraction `B.bclRate < 1`. -/
theorem bclRate_lt_one (B : P.AlgEnveloptBCL) : B.bclRate < 1 := by
  rw [bclRate_def]; linarith [B.max_κμ_lt_one]
/-- Strict gap `B.κμ < B.bclRate`. -/
theorem κμ_lt_bclRate (B : P.AlgEnveloptBCL) : B.κμ < B.bclRate := by
  rw [bclRate_def]; linarith [le_max_left B.κμ (B.κμ ^ B.αη), B.max_κμ_lt_one]
/-- Strict positivity `0 < B.lyapunovPotential k` for every `k`. -/
theorem lyapunovPotential_pos (B : P.AlgEnveloptBCL) (k : ℕ) : 0 < B.lyapunovPotential k := by
  rw [lyapunovPotential_def]; linarith [mul_nonneg (B.μ k).coe_nonneg (norm_nonneg (B.yhat k)),
    div_pos (B.η_pos k) B.one_sub_qη_pos]
/-- Strict positivity `0 < B.bclBound`. -/
theorem bclBound_pos (B : P.AlgEnveloptBCL) : 0 < B.bclBound :=
  (B.lyapunovPotential_pos 0).trans_le (le_max_left _ _)
/-- Strict positivity `0 < B.bclStoppingBound Neps`. -/
theorem bclStoppingBound_pos (B : P.AlgEnveloptBCL) (Neps : ℕ) : 0 < B.bclStoppingBound Neps := by
  rw [bclStoppingBound_def]; exact B.bclBound_pos.trans_le (le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (Nat.cast_nonneg Neps) B.ε_nonneg)
    (mul_nonneg (sub_pos.2 B.κμ_lt_bclRate).le (pow_nonneg B.bclRate_pos.le Neps))))
@[simp] theorem bclStoppingBound_zero (B : P.AlgEnveloptBCL) : B.bclStoppingBound 0 = B.bclBound :=
  by simp [bclStoppingBound_def]
/-- In asymptotic mode `B.ε = 0`, `B.bclStoppingBound Neps` reduces to `B.bclBound`. -/
theorem bclStoppingBound_of_eps_zero (B : P.AlgEnveloptBCL) (hε : B.ε = 0) (Neps : ℕ) :
    B.bclStoppingBound Neps = B.bclBound := by simp [bclStoppingBound_def, hε]

private lemma mu_mul_norm_yhat_le_lyapunov (B : P.AlgEnveloptBCL) (k : ℕ) :
    (B.μ k : ℝ) * ‖B.yhat k‖ ≤ B.lyapunovPotential k := by
  rw [lyapunovPotential_def]; linarith [div_nonneg (B.η_pos k).le B.one_sub_qη_pos.le]
private lemma lyapunovPotential_succ_le_add_sub (B : P.AlgEnveloptBCL) {k : ℕ}
    (hk : ‖P.F (B.x k) - B.u k‖ ≤ max B.ε (B.η k)) :
    B.lyapunovPotential (k + 1) ≤ B.lyapunovPotential k + (‖P.F (B.x k) - B.u k‖ - B.η k) := by
  obtain ⟨hμ, hyhat, -, hη⟩ := B.update_of_le k hk
  have hsmul : (B.μ (k + 1) : ℝ) • B.yhat (k + 1) =
      (B.μ k : ℝ) • B.yhat k + (P.F (B.x k) - B.u k) := by
    rw [hμ, hyhat, Problem.AlgEnvelopt.y_def, Problem.dualUpdate_def, ← Problem.AlgEnvelopt.u_def,
      smul_add, smul_inv_smul₀ (NNReal.coe_pos.2 (B.μ_pos k)).ne']
  have hnorm_le : (B.μ (k + 1) : ℝ) * ‖B.yhat (k + 1)‖ ≤
      (B.μ k : ℝ) * ‖B.yhat k‖ + ‖P.F (B.x k) - B.u k‖ := by
    have htri := norm_add_le ((B.μ k : ℝ) • B.yhat k) (P.F (B.x k) - B.u k)
    rwa [← hsmul, norm_smul, norm_smul, Real.norm_of_nonneg (B.μ (k + 1)).coe_nonneg,
      Real.norm_of_nonneg (B.μ k).coe_nonneg] at htri
  have hη_le : B.η (k + 1) ≤ B.γ ^ B.βη * B.η k := by
    rw [hη, ← B.αNext_def, mul_comm]; exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (B.αNext_pos k).le (B.αNext_le_γ k) B.βη_pos.le) (B.η_pos k).le
  have halg : B.η k + (B.γ ^ B.βη * B.η k) / (1 - B.γ ^ B.βη) = B.η k / (1 - B.γ ^ B.βη) := by
    field_simp [B.one_sub_qη_pos.ne']; ring
  rw [lyapunovPotential_def, lyapunovPotential_def]
  linarith [div_le_div_of_nonneg_right hη_le B.one_sub_qη_pos.le]

/-- On every successful BCL step with `‖F(x_k) - u_k‖ ≤ η_k`, `Φ_{k+1} ≤ Φ_k`. -/
theorem lyapunovPotential_le_of_le (B : P.AlgEnveloptBCL) {k : ℕ}
    (hk : ‖P.F (B.x k) - B.u k‖ ≤ B.η k) :
    B.lyapunovPotential (k + 1) ≤ B.lyapunovPotential k := by
  linarith [lyapunovPotential_succ_le_add_sub B (hk.trans (le_max_right _ _))]

private lemma feas_le_η_of_le_max (B : P.AlgEnveloptBCL) {j : ℕ}
    (hle : ‖P.F (B.x j) - B.u j‖ ≤ max B.ε (B.η j))
    (hpost : B.ε = 0 ∨ (B.eps j ≤ B.ε ∧ ¬ P.IsEpsKKT B.ε (B.x j))) :
    ‖P.F (B.x j) - B.u j‖ ≤ B.η j := by
  rcases hpost with hε | ⟨heps, hno⟩
  · rwa [hε, max_eq_right (B.η_pos j).le] at hle
  · rcases max_choice B.ε (B.η j) with hm | hm
    · rw [hm] at hle; exact (hno (B.toAlgEnvelopt.isEpsKKT_of_le heps hle)).elim
    · rwa [hm] at hle
private lemma lyapunovPotential_add_le_aux (B : P.AlgEnveloptBCL) {Neps k : ℕ}
    (hpost : B.ε = 0 ∨ ((∀ j, Neps ≤ j → B.eps j ≤ B.ε) ∧ ∀ j < k, ¬ P.IsEpsKKT B.ε (B.x j)))
    {j : ℕ} (hjk : j ≤ k) : B.lyapunovPotential j + ((Neps - min j Neps : ℕ) : ℝ) * B.ε ≤
      B.bclStoppingBound Neps * B.bclRate ^ B.omega j := by
  set Cη : ℝ := (B.η1 / (1 - B.γ ^ B.βη)) * (B.μ 0 : ℝ) ^ B.αη
  have hgap : 0 < B.bclRate - B.κμ := sub_pos.2 B.κμ_lt_bclRate
  have hCη_le : Cη ≤ (B.bclRate - B.κμ) * B.bclBound := by
    have hm := mul_le_mul_of_nonneg_left (bclBound_def B ▸ le_max_right _ _) hgap.le
    rwa [mul_div_cancel₀ _ hgap.ne'] at hm
  set D : ℝ := ((Neps : ℝ) * B.ε) / ((B.bclRate - B.κμ) * B.bclRate ^ Neps)
  have hden_pos : 0 < (B.bclRate - B.κμ) * B.bclRate ^ Neps :=
    mul_pos hgap (pow_pos B.bclRate_pos Neps)
  have hD_nonneg : 0 ≤ D := div_nonneg (mul_nonneg (Nat.cast_nonneg _) B.ε_nonneg) hden_pos.le
  have hD_cancel : ((B.bclRate - B.κμ) * B.bclRate ^ Neps) * D = (Neps : ℝ) * B.ε :=
    mul_div_cancel₀ _ hden_pos.ne'
  induction j with
  | zero =>
    have hden_le : (B.bclRate - B.κμ) * B.bclRate ^ Neps ≤ 1 := by
      nlinarith [B.bclRate_lt_one, B.κμ_pos,
        pow_le_one₀ B.bclRate_pos.le B.bclRate_lt_one.le (n := Neps), pow_pos B.bclRate_pos Neps]
    rw [show Neps - min 0 Neps = Neps by omega, B.omega_zero, pow_zero, mul_one,
      bclStoppingBound_def]
    exact add_le_add (bclBound_def B ▸ le_max_left _ _)
      (by linarith [hD_cancel, mul_le_mul_of_nonneg_right hden_le hD_nonneg])
  | succ j ih =>
    have ih' := ih (Nat.le_of_succ_le hjk)
    by_cases hk : max B.ε (B.η j) < ‖P.F (B.x j) - B.u j‖
    · obtain ⟨hμ, hyhat, -, hη⟩ := B.update_of_gt j hk
      have hω_succ : B.omega (j + 1) = B.omega j + 1 := B.omega_succ_of_gt hk
      have hΦ_le : B.lyapunovPotential j ≤ (B.bclBound + D) * B.bclRate ^ B.omega j := by
        rw [← bclStoppingBound_def]
        linarith [mul_nonneg (Nat.cast_nonneg (Neps - min j Neps)) B.ε_nonneg]
      have hμyhat_le : (B.μ (j + 1) : ℝ) * ‖B.yhat (j + 1)‖ ≤ B.κμ * B.lyapunovPotential j := by
        rw [hμ, hyhat, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mu_mul_norm_yhat_le_lyapunov B j) B.κμ_pos.le
      have hα_rpow : B.αNext j ^ B.αη ≤ B.bclRate ^ B.omega j * (B.μ 0 : ℝ) ^ B.αη := by
        have hr1 := Real.rpow_le_rpow (B.αNext_pos j).le
          ((B.αNext_le_μ j).trans_eq (B.μ_eq_pow_omega (j + 1))) B.αη_pos.le
        rw [Real.mul_rpow (pow_nonneg B.κμ_pos.le _) (B.μ 0).coe_nonneg,
          pow_rpow_comm_nat B.κμ_pos.le] at hr1
        have hbase_le : B.κμ ^ B.αη ≤ B.bclRate := by
          rw [bclRate_def]; linarith [le_max_right B.κμ (B.κμ ^ B.αη), B.max_κμ_lt_one]
        have hpow_le : (B.κμ ^ B.αη) ^ B.omega (j + 1) ≤ B.bclRate ^ B.omega j :=
          hω_succ ▸ (pow_le_pow_of_le_one (Real.rpow_nonneg B.κμ_pos.le _)
            (Real.rpow_le_one B.κμ_pos.le B.κμ_lt_one.le B.αη_pos.le) (Nat.le_succ _)).trans
            (pow_le_pow_left₀ (Real.rpow_nonneg B.κμ_pos.le _) hbase_le (B.omega j))
        exact hr1.trans (mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg (B.μ 0).coe_nonneg _))
      have hη_term : B.η (j + 1) / (1 - B.γ ^ B.βη) ≤ Cη * B.bclRate ^ B.omega j := by
        rw [hη, ← B.αNext_def, mul_div_right_comm]
        exact (mul_le_mul_of_nonneg_left hα_rpow
          (div_nonneg B.η1_pos.le B.one_sub_qη_pos.le)).trans_eq (by dsimp only [Cη]; ring)
      have hgt_step : B.lyapunovPotential (j + 1) ≤
          B.κμ * ((B.bclBound + D) * B.bclRate ^ B.omega j) + Cη * B.bclRate ^ B.omega j :=
        lyapunovPotential_def B (j + 1) ▸ add_le_add
          (hμyhat_le.trans (mul_le_mul_of_nonneg_left hΦ_le B.κμ_pos.le)) hη_term
      have hbud : ((Neps - min (j + 1) Neps : ℕ) : ℝ) * B.ε ≤
          (B.bclRate - B.κμ) * D * B.bclRate ^ B.omega j := by
        by_cases hjN : j < Neps
        · have hsub_le : ((Neps - min (j + 1) Neps : ℕ) : ℝ) ≤ (Neps : ℝ) := by
            exact_mod_cast Nat.sub_le Neps (min (j + 1) Neps)
          have hpow_ge : B.bclRate ^ Neps ≤ B.bclRate ^ B.omega j := pow_le_pow_of_le_one
            B.bclRate_pos.le B.bclRate_lt_one.le ((omega_le_self B j).trans hjN.le)
          exact (mul_le_mul_of_nonneg_right hsub_le B.ε_nonneg).trans ((by
            linear_combination -hD_cancel :
              (Neps : ℝ) * B.ε = (B.bclRate - B.κμ) * D * B.bclRate ^ Neps).trans_le
            (mul_le_mul_of_nonneg_left hpow_ge (mul_nonneg hgap.le hD_nonneg)))
        · rw [show Neps - min (j + 1) Neps = 0 by omega, Nat.cast_zero, zero_mul]
          exact mul_nonneg (mul_nonneg hgap.le hD_nonneg) (pow_nonneg B.bclRate_pos.le _)
      calc B.lyapunovPotential (j + 1) + ((Neps - min (j + 1) Neps : ℕ) : ℝ) * B.ε
          ≤ (B.κμ * B.bclBound + Cη + B.bclRate * D) * B.bclRate ^ B.omega j :=
            (add_le_add hgt_step hbud).trans_eq (by ring)
        _ ≤ (B.bclRate * B.bclBound + B.bclRate * D) * B.bclRate ^ B.omega j :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg B.bclRate_pos.le _)
        _ = B.bclStoppingBound Neps * B.bclRate ^ B.omega (j + 1) := by
            rw [bclStoppingBound_def, hω_succ, pow_succ]; ring
    · have hle := le_of_not_gt hk; rw [B.omega_succ_of_le hle]
      by_cases hjN : j < Neps
      · have hmax_le : max B.ε (B.η j) ≤ B.ε + B.η j :=
          max_le (by linarith [B.η_pos j]) (by linarith [B.ε_nonneg])
        have hcast : ((Neps - min j Neps : ℕ) : ℝ) = ((Neps - min (j + 1) Neps : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show Neps - min j Neps = (Neps - min (j + 1) Neps) + 1 by omega)
        nlinarith [lyapunovPotential_succ_le_add_sub B hle, B.ε_nonneg]
      · have hfeas_η := feas_le_η_of_le_max B hle
          (hpost.imp_right fun ⟨heps, hno⟩ ↦ ⟨heps j (le_of_not_gt hjN), hno j hjk⟩)
        rw [show Neps - min (j + 1) Neps = 0 by omega, Nat.cast_zero, zero_mul, add_zero]
        rw [show Neps - min j Neps = 0 by omega, Nat.cast_zero, zero_mul, add_zero] at ih'
        exact (B.lyapunovPotential_le_of_le hfeas_η).trans ih'

/-- Geometric decay of the Lyapunov potential in asymptotic mode `B.ε = 0`. -/
theorem lyapunovPotential_le_pow_omega_of_eps_zero (B : P.AlgEnveloptBCL) (hε : B.ε = 0)
    (k : ℕ) : B.lyapunovPotential k ≤ B.bclBound * B.bclRate ^ B.omega k := by
  simpa [hε] using lyapunovPotential_add_le_aux (Neps := 0) B (.inl hε) (le_rfl : k ≤ k)
/-- **Conn–Gould–Toint multiplier-product bound in asymptotic mode `B.ε = 0`**
(Conn, Gould & Toint 1991): `(B.μ k : ℝ) * ‖B.yhat k‖ ≤ B.bclBound * B.bclRate ^ B.omega k`. -/
theorem mu_mul_norm_yhat_le_of_eps_zero (B : P.AlgEnveloptBCL) (hε : B.ε = 0) (k : ℕ) :
    (B.μ k : ℝ) * ‖B.yhat k‖ ≤ B.bclBound * B.bclRate ^ B.omega k :=
  (mu_mul_norm_yhat_le_lyapunov B k).trans (B.lyapunovPotential_le_pow_omega_of_eps_zero hε k)
/-- **Stopping-mode Lyapunov bound prior to `B.ε`-KKT termination** (Conn, Gould & Toint 1991):
if `B.eps j ≤ B.ε` for `j ≥ Neps` and no `j < k` is `B.ε`-stationary, then for all `j ≤ k`,
`Φ_j + (Neps - min(j, Neps)) * B.ε ≤ B.bclStoppingBound Neps * B.bclRate ^ B.omega j`. -/
theorem lyapunovPotential_add_le_bclStoppingBound (B : P.AlgEnveloptBCL) {Neps k : ℕ}
    (heps : ∀ j, Neps ≤ j → B.eps j ≤ B.ε) (hno : ∀ j < k, ¬ P.IsEpsKKT B.ε (B.x j)) {j : ℕ}
    (hjk : j ≤ k) : B.lyapunovPotential j + ((Neps - min j Neps : ℕ) : ℝ) * B.ε ≤
      B.bclStoppingBound Neps * B.bclRate ^ B.omega j :=
  lyapunovPotential_add_le_aux B (.inr ⟨heps, hno⟩) hjk
/-- Every non-terminating run of `AlgEnveloptBCL` satisfies `AlgEnvelopt.Safeguard`. -/
theorem safeguard (B : P.AlgEnveloptBCL) (hrun : B.ε = 0 ∨ ∀ k, ¬ P.IsEpsKKT B.ε (B.x k)) :
    B.toAlgEnvelopt.Safeguard := by
  obtain ⟨Neps, hpost⟩ : ∃ Neps : ℕ, ∀ k : ℕ, B.ε = 0 ∨
      ((∀ j, Neps ≤ j → B.eps j ≤ B.ε) ∧ ∀ j < k, ¬ P.IsEpsKKT B.ε (B.x j)) :=
    if hε : B.ε = 0 then ⟨0, fun _ ↦ .inl hε⟩ else by
      obtain ⟨Neps, hNeps⟩ := (((tendsto_order.1 B.tendsto_eps_zero).2 B.ε
        (lt_of_le_of_ne B.ε_nonneg (Ne.symm hε)))).exists_forall_of_atTop
      exact ⟨Neps, fun _ ↦ .inr ⟨fun j hj ↦ (hNeps j hj).le, fun j _ ↦ hrun.resolve_left hε j⟩⟩
  rw [Problem.AlgEnvelopt.safeguard_def]
  refine ⟨fun ⟨μbar, hμbar_pos, hμbar⟩ ↦ ?_, fun φ _ hμ_lim ↦ ?_⟩
  · obtain ⟨K₁, hK₁⟩ := eventually_le_max_of_μ_bdd B hμbar_pos hμbar; set K := max K₁ Neps
    have hK' : ∀ k, K ≤ k → ‖P.F (B.x k) - B.u k‖ ≤ B.η k := fun k hk ↦
      feas_le_η_of_le_max B (hK₁ k ((le_max_left _ _).trans hk)) ((hpost (k + 1)).imp_right
        fun ⟨heps, hno⟩ ↦ ⟨heps k ((le_max_right _ _).trans hk), hno k (Nat.lt_succ_self k)⟩)
    rw [tendsto_zero_iff_norm_tendsto_zero, ← tendsto_add_atTop_iff_nat K]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hK' (k + K) (Nat.le_add_left K k))
      ((tendsto_add_atTop_iff_nat K).2 B.tendsto_η_zero)
  · have hω_top : Tendsto (fun j ↦ B.omega (φ j)) atTop atTop := Filter.tendsto_atTop.2 fun N ↦ by
      have hμ0_pos : (0 : ℝ) < B.μ 0 := NNReal.coe_pos.2 (B.μ_pos 0)
      filter_upwards [(tendsto_order.1 hμ_lim).2 _ (mul_pos (pow_pos B.κμ_pos N) hμ0_pos)] with j hj
      by_contra! hlt; linarith [hj, B.μ_eq_pow_omega (φ j) ▸ mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one B.κμ_pos.le B.κμ_lt_one.le hlt.le) hμ0_pos.le]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun j ↦ B.bclStoppingBound Neps * B.bclRate ^ B.omega (φ j)) (fun j ↦ ?_) ?_
    · rw [norm_smul, Real.norm_of_nonneg (B.μ (φ j)).coe_nonneg]
      linarith [mu_mul_norm_yhat_le_lyapunov B (φ j),
        lyapunovPotential_add_le_aux B (hpost (φ j)) (le_rfl : φ j ≤ φ j),
        mul_nonneg (Nat.cast_nonneg (Neps - min (φ j) Neps)) B.ε_nonneg]
    · simpa only [Function.comp_def, mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
        B.bclRate_pos.le B.bclRate_lt_one).comp hω_top).const_mul (B.bclStoppingBound Neps)
/-- In asymptotic mode `B.ε = 0`, `AlgEnveloptBCL` satisfies `AlgEnvelopt.Safeguard`. -/
theorem safeguard_of_eps_zero (B : P.AlgEnveloptBCL) (hε : B.ε = 0) : B.toAlgEnvelopt.Safeguard :=
  B.safeguard (.inl hε)
/-- End-to-end global AKKT convergence for non-terminating runs (`B.ε = 0` via `.inl hε`, or
`∀ k, ¬ P.IsEpsKKT B.ε (B.x k)` via `.inr hno`) of `AlgEnveloptBCL`. -/
theorem isAsymptoticKKT_of_tendsto (B : P.AlgEnveloptBCL)
    (hrun : B.ε = 0 ∨ ∀ k, ¬ P.IsEpsKKT B.ε (B.x k)) {xbar : X} (hfeas : P.IsFeasible xbar)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hx : Tendsto (fun j ↦ B.x (φ j)) atTop (𝓝 xbar)) :
    P.IsAsymptoticKKT xbar :=
  B.toAlgEnvelopt.isAsymptoticKKT_of_tendsto (B.safeguard hrun) B.tendsto_eps_zero B.antitone_μ
    hfeas hφ hx

private lemma η_and_eps_le_pow_of_le_run (B : P.AlgEnveloptBCL) (a m : ℕ)
    (hrun : ∀ j < m, ‖P.F (B.x (a + j)) - B.u (a + j)‖ ≤ max B.ε (B.η (a + j))) :
    B.η (a + m) ≤ (B.γ ^ B.βη) ^ m * B.η a ∧ B.eps (a + m) ≤ (B.γ ^ B.βε) ^ m * B.eps a := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hη_m, heps_m⟩ := ih fun j hj ↦ hrun j (Nat.lt_succ_of_lt hj)
    obtain ⟨-, -, heps_s, hη_s⟩ := B.update_of_le (a + m) (hrun m (Nat.lt_succ_self m))
    exact ⟨by rw [← Nat.add_assoc, pow_succ', mul_assoc, hη_s, ← B.αNext_def, mul_comm (B.η _)]
              exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (B.αNext_pos _).le
                (B.αNext_le_γ _) B.βη_pos.le) (B.η_pos _).le).trans
                (mul_le_mul_of_nonneg_left hη_m (Real.rpow_nonneg B.γ_pos.le _)),
      by rw [← Nat.add_assoc, pow_succ', mul_assoc, heps_s, ← B.αNext_def, mul_comm (B.eps _)]
         exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (B.αNext_pos _).le
           (B.αNext_le_γ _) B.βε_pos.le) (B.eps_pos _).le).trans
           (mul_le_mul_of_nonneg_left heps_m (Real.rpow_nonneg B.γ_pos.le _))⟩
private lemma omega_step_window (B : P.AlgEnveloptBCL) (a M n : ℕ)
    (hqη : (B.γ ^ B.βη) ^ M * B.η1 ≤ B.ε)
    (heps_end : ∀ m < n, B.eps (a + m * (M + 1) + M) ≤ (B.γ ^ B.βε) ^ M * B.eps (a + m * (M + 1)) →
      B.eps (a + m * (M + 1) + M) ≤ B.ε)
    (hno : ∀ m < n, ¬ P.IsEpsKKT B.ε (B.x (a + m * (M + 1) + M))) :
    B.omega a + n ≤ B.omega (a + n * (M + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun m hm ↦ heps_end m (Nat.lt_succ_of_lt hm))
      fun m hm ↦ hno m (Nat.lt_succ_of_lt hm)
    obtain ⟨j, hjW, hgt⟩ : ∃ j < M + 1, max B.ε (B.η (a + n * (M + 1) + j)) <
        ‖P.F (B.x (a + n * (M + 1) + j)) - B.u (a + n * (M + 1) + j)‖ := by
      by_contra! hall; set b := a + n * (M + 1)
      obtain ⟨hη_bM, heps_bM⟩ := η_and_eps_le_pow_of_le_run B b M fun j hj ↦
        hall j (Nat.lt_succ_of_lt hj)
      exact hno n (Nat.lt_succ_self n) (B.toAlgEnvelopt.isEpsKKT_of_le
        (heps_end n (Nat.lt_succ_self n) heps_bM) ((hall M (Nat.lt_succ_self M)).trans_eq
          (max_eq_left <| (hη_bM.trans (mul_le_mul_of_nonneg_left (B.η_le_η1 b)
            (pow_nonneg (Real.rpow_nonneg B.γ_pos.le _) M))).trans hqη)))
    calc B.omega a + (n + 1) ≤ B.omega (a + n * (M + 1) + j) + 1 :=
          Nat.add_le_add_right (hprev.trans (B.monotone_omega (Nat.le_add_right _ _))) 1
      _ = B.omega (a + n * (M + 1) + j + 1) := (B.omega_succ_of_gt hgt).symm
      _ ≤ B.omega (a + (n + 1) * (M + 1)) := B.monotone_omega (by nlinarith)

/-- **Stopping-mode outer-iteration complexity of `AlgEnveloptBCL` when `μ_k ≥ μbar > 0`.**
For any `0 < B.ε`, at least one iterate `k ≤ U + (U + 1) * M` satisfies `P.IsEpsKKT B.ε (B.x k)`. -/
theorem exists_isEpsKKT_le_of_mu_bounded (B : P.AlgEnveloptBCL) (hε : 0 < B.ε) {μbar : ℝ≥0}
    (hμbar_pos : 0 < μbar) (hμbar : ∀ k, μbar ≤ B.μ k) :
    let U := Nat.ceil (Real.log ((μbar : ℝ) / (B.μ 0 : ℝ)) / Real.log B.κμ)
    let M := max (Nat.ceil (Real.log (B.ε / B.ε1) / Real.log (B.γ ^ B.βε)))
      (Nat.ceil (Real.log (B.ε / B.η1) / Real.log (B.γ ^ B.βη)))
    ∃ k ≤ U + (U + 1) * M, P.IsEpsKKT B.ε (B.x k) := by
  intro U M; by_contra! hno
  have hqε_M : (B.γ ^ B.βε) ^ M * B.ε1 ≤ B.ε := pow_mul_le_of_log_div_le
    (Real.rpow_pos_of_pos B.γ_pos _) (Real.rpow_lt_one B.γ_pos.le B.γ_lt_one B.βε_pos) B.ε1_pos hε
    ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_left _ _)))
  have hqη_M : (B.γ ^ B.βη) ^ M * B.η1 ≤ B.ε := pow_mul_le_of_log_div_le
    (Real.rpow_pos_of_pos B.γ_pos _) B.qη_lt_one B.η1_pos hε
    ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _)))
  have hω_lb : U + 1 ≤ B.omega ((U + 1) * (M + 1)) := by
    simpa using omega_step_window B 0 M (U + 1) hqη_M
      (fun m _ heps_bM ↦ (heps_bM.trans (mul_le_mul_of_nonneg_left (B.eps_le_ε1 _)
        (pow_nonneg (Real.rpow_nonneg B.γ_pos.le _) M))).trans hqε_M)
      fun m hm ↦ hno _ (by nlinarith)
  have hω_ub := B.omega_le_ceil_of_μ_lower_bound hμbar_pos hμbar ((U + 1) * (M + 1)); omega

/-- **Stopping-mode general iteration complexity of `AlgEnveloptBCL` with proxy infeasibility.**
For any `0 < B.ε`, within `Neps + (Peps + 1) * Uinf` iterations `AlgEnveloptBCL` reaches either a
`B.ε`-KKT iterate or a `(B.ε, εinf)`-proxy-infeasible iterate `(B.x k, B.u k)`. -/
theorem exists_isEpsKKT_or_isProxyInfeasible_le (B : P.AlgEnveloptBCL) (hε : 0 < B.ε)
    {εinf cf cF : ℝ} {Neps : ℕ} (hεinf : 0 < εinf) (hcf_pos : 0 < cf) (hcF_pos : 0 < cF)
    (hgradF : ∀ k, ‖P.gradF (B.x k)‖ ≤ cf) (hadjF : ∀ k, ‖P.adjF (B.x k)‖ ≤ cF)
    (heps : ∀ k, Neps ≤ k → B.eps k ≤ min B.ε (εinf / 4)) :
    let Peps := Nat.ceil (Real.log (B.ε / B.η1) / Real.log (B.γ ^ B.βη))
    let Uinf := Nat.ceil (max 1 (max (Real.log (εinf / (4 * cF * B.bclStoppingBound Neps)) /
        Real.log B.bclRate)
      (Real.log (min 1 (εinf / (4 * cf)) / (B.μ 0 : ℝ)) / Real.log B.κμ)))
    ∃ k ≤ Neps + (Peps + 1) * Uinf,
      P.IsEpsKKT B.ε (B.x k) ∨ P.IsProxyInfeasible B.ε εinf (B.u k) (B.x k) := by
  intro Peps Uinf; set K := Neps + (Peps + 1) * Uinf
  by_cases hex : ∃ k ≤ K, P.IsEpsKKT B.ε (B.x k)
  · obtain ⟨k, hk, hkkt⟩ := hex; exact ⟨k, hk, .inl hkkt⟩
  · push Not at hex
    have hqη_P : (B.γ ^ B.βη) ^ Peps * B.η1 ≤ B.ε := pow_mul_le_of_log_div_le
      (Real.rpow_pos_of_pos B.γ_pos _) B.qη_lt_one B.η1_pos hε (Nat.le_ceil _)
    have hω_K : Uinf ≤ B.omega K := by
      have hadd := omega_step_window B Neps Peps Uinf hqη_P
        (fun m _ _ ↦ (heps _ (by omega)).trans (min_le_left _ _))
        fun m hm ↦ hex _ (by dsimp only [K]; nlinarith)
      rw [show Neps + Uinf * (Peps + 1) = K by dsimp only [K]; rw [Nat.mul_comm]] at hadd; omega
    have hmax_le := (Nat.le_ceil _).trans (Nat.cast_le.2 hω_K)
    have hρ_bd : B.bclStoppingBound Neps * B.bclRate ^ B.omega K ≤ εinf / (4 * cF) := by
      rw [mul_comm]; refine pow_mul_le_of_log_div_le B.bclRate_pos B.bclRate_lt_one
        (B.bclStoppingBound_pos Neps) (by positivity) ?_
      rw [div_div]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans hmax_le
    have hμ_bd : (B.μ K : ℝ) ≤ min 1 (εinf / (4 * cf)) :=
      B.μ_eq_pow_omega K ▸ pow_mul_le_of_log_div_le B.κμ_pos B.κμ_lt_one
        (NNReal.coe_pos.2 (B.μ_pos 0)) (lt_min one_pos (by positivity))
        (((le_max_right _ _).trans (le_max_right _ _)).trans hmax_le)
    have hμyhat_K : (B.μ K : ℝ) * ‖B.yhat K‖ ≤ εinf / (4 * cF) := by
      linarith [mu_mul_norm_yhat_le_lyapunov B K, hρ_bd, B.lyapunovPotential_add_le_bclStoppingBound
        (fun j hj ↦ (heps j hj).trans (min_le_left _ _)) (fun j hj ↦ hex j hj.le) (le_rfl : K ≤ K),
        mul_nonneg (Nat.cast_nonneg (Neps - min K Neps)) B.ε_nonneg]
    have hNeps_K : Neps ≤ K := Nat.le_add_right _ _
    have heps_K4 : B.eps K ≤ εinf / 4 := (heps K hNeps_K).trans (min_le_right _ _)
    obtain ⟨w, z, hw, hz, hres, hc⟩ := B.toAlgEnvelopt.proxyFeasibility_residual_bound K
    refine ⟨K, le_rfl, .inr (P.isProxyInfeasible_iff.2
      ⟨P.isProxyFeasibilityEpsKKT_iff.2 ⟨w, z, hw, hz, ?_, by linarith⟩, ?_⟩)⟩
    · set v0 := (B.μ K : ℝ) • P.gradF (B.x K) +
        P.adjF (B.x K) ((B.μ K : ℝ) • B.yhat K + (P.F (B.x K) - B.u K)) + P.adjC (B.x K) z
      have hsplit : P.adjF (B.x K) (P.F (B.x K) - B.u K) + P.adjC (B.x K) z =
          v0 - (B.μ K : ℝ) • P.gradF (B.x K) - P.adjF (B.x K) ((B.μ K : ℝ) • B.yhat K) := by
        dsimp only [v0]; rw [map_add]; abel
      have ht1 : (B.μ K : ℝ) * B.eps K ≤ εinf / 4 := by
        nlinarith [hμ_bd.trans (min_le_left _ _), (B.μ K).coe_nonneg, B.eps_pos K]
      have ht2 : ‖(B.μ K : ℝ) • P.gradF (B.x K)‖ ≤ (εinf / (4 * cf)) * cf := by
        rw [norm_smul, Real.norm_of_nonneg (B.μ K).coe_nonneg]
        exact mul_le_mul (hμ_bd.trans (min_le_right _ _)) (hgradF K) (norm_nonneg _) (by positivity)
      have ht3 : ‖P.adjF (B.x K) ((B.μ K : ℝ) • B.yhat K)‖ ≤ cF * (εinf / (4 * cF)) := by
        refine ((P.adjF (B.x K)).le_opNorm _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (B.μ K).coe_nonneg]
        exact mul_le_mul (hadjF K) hμyhat_K (by positivity) hcF_pos.le
      have hcf_eq : (εinf / (4 * cf)) * cf = εinf / 4 := by field_simp
      have hcF_eq : cF * (εinf / (4 * cF)) = εinf / 4 := by field_simp
      rw [hsplit]; linarith [norm_sub_le (v0 - (B.μ K : ℝ) • P.gradF (B.x K))
        (P.adjF (B.x K) ((B.μ K : ℝ) • B.yhat K)), norm_sub_le v0 ((B.μ K : ℝ) • P.gradF (B.x K))]
    · by_contra! hle; exact hex K le_rfl
        (B.toAlgEnvelopt.isEpsKKT_of_le ((heps K hNeps_K).trans (min_le_left _ _)) hle)
end BCLAnalysis
end Problem.AlgEnveloptBCL

/-! ### Safeguarded Multiplier Projection Realization (Birgin & Martínez 2014) -/

section SafeguardedAnalysis
variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] {P : Problem X Y Z}

/-- General multiplier-safeguarding criterion: if `‖A.yhat k‖ ≤ Ymax` and primal feasibility
vanishes whenever `μ_k` stays bounded away from zero, `A.Safeguard` holds. -/
theorem Problem.AlgEnvelopt.safeguard_of_norm_yhat_le (A : P.AlgEnvelopt) {Ymax : ℝ}
    (hyhat_bdd : ∀ k, ‖A.yhat k‖ ≤ Ymax)
    (hfeas_lim : (∃ μbar : ℝ≥0, 0 < μbar ∧ ∀ k, μbar ≤ A.μ k) →
      Tendsto (fun k ↦ P.F (A.x k) - A.u k) atTop (𝓝 0)) : A.Safeguard := by
  rw [Problem.AlgEnvelopt.safeguard_def]; refine ⟨hfeas_lim, fun φ _ hμ_lim ↦ ?_⟩
  set M : ℝ := max Ymax 0; rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (g := fun j ↦ (A.μ (φ j) : ℝ) * M) (fun j ↦ ?_) ?_
  · rw [norm_smul, Real.norm_of_nonneg (A.μ (φ j)).coe_nonneg]
    exact mul_le_mul_of_nonneg_left ((hyhat_bdd (φ j)).trans (le_max_left _ _))
      (A.μ (φ j)).coe_nonneg
  · simpa only [zero_mul] using hμ_lim.mul_const M
/-- Every multiplier estimate of `AlgEnveloptSafeguarded` belongs to `S.Yset`. -/
theorem Problem.AlgEnveloptSafeguarded.yhat_mem (S : P.AlgEnveloptSafeguarded) (k : ℕ) :
    S.yhat k ∈ S.Yset := by
  cases k with
  | zero => exact S.yhat_zero_mem
  | succ k =>
    rw [S.yhat_succ k]; refine Metric.nearestPointProj_mem_of_mem_unpSet ?_
    rw [Metric.unpSet_eq_univ_of_isClosed_convex S.nonempty_Yset S.isCompact_Yset.isClosed
      S.convex_Yset]; trivial
/-- Uniform norm bound on the safeguarded multiplier estimates `S.yhat`. -/
theorem Problem.AlgEnveloptSafeguarded.exists_norm_yhat_le (S : P.AlgEnveloptSafeguarded) :
    ∃ Ymax : ℝ, 0 ≤ Ymax ∧ ∀ k, ‖S.yhat k‖ ≤ Ymax := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 S.isCompact_Yset.isBounded
  exact ⟨max R 0, le_max_right _ _, fun k ↦ (hR _ (S.yhat_mem k)).trans (le_max_left _ _)⟩
/-- The penalty sequence `S.μ` of `AlgEnveloptSafeguarded` is antitone. -/
theorem Problem.AlgEnveloptSafeguarded.antitone_μ (S : P.AlgEnveloptSafeguarded) : Antitone S.μ :=
  antitone_nat_of_succ_le fun k ↦ by
    cases k with
    | zero =>
      rcases S.μ_update_zero with h0 | h0
      · exact h0.le
      · rw [← NNReal.coe_le_coe]; exact h0.trans ((mul_le_mul_of_nonneg_right S.κμ_lt_one.le
          (S.μ 0).coe_nonneg).trans_eq (one_mul _))
    | succ k =>
      by_cases hk : ‖P.F (S.x (k + 1)) - S.u (k + 1)‖ ≤ S.τ * ‖P.F (S.x k) - S.u k‖
      · exact (S.μ_update_succ_of_le k hk).le
      · rw [← NNReal.coe_le_coe]; exact (S.μ_update_succ_of_gt k (lt_of_not_ge hk)).trans
          ((mul_le_mul_of_nonneg_right S.κμ_lt_one.le
            (S.μ (k + 1)).coe_nonneg).trans_eq (one_mul _))
/-- `AlgEnveloptSafeguarded` satisfies `AlgEnvelopt.Safeguard` unconditionally. -/
theorem Problem.AlgEnveloptSafeguarded.safeguard (S : P.AlgEnveloptSafeguarded) :
    S.toAlgEnvelopt.Safeguard := by
  obtain ⟨Ymax, -, hyhat_bdd⟩ := S.exists_norm_yhat_le
  refine S.toAlgEnvelopt.safeguard_of_norm_yhat_le hyhat_bdd fun ⟨μbar, hμbar_pos, hμbar⟩ ↦ ?_
  have hfin : ∃ K, ∀ k, K ≤ k → ‖P.F (S.x (k + 1)) - S.u (k + 1)‖ ≤
      S.τ * ‖P.F (S.x k) - S.u k‖ := by
    by_contra! hinf
    have hdecay : ∀ m : ℕ, ∃ K, (S.μ (K + 1) : ℝ) ≤ S.κμ ^ m * (S.μ 1 : ℝ) :=
      Nat.rec ⟨0, by simp⟩ fun m ⟨K, hK⟩ ↦ by
        obtain ⟨k, hkK, hQk⟩ := hinf K; refine ⟨k + 1, ?_⟩; rw [pow_succ', mul_assoc]
        exact (S.μ_update_succ_of_gt k hQk).trans (mul_le_mul_of_nonneg_left
          ((NNReal.coe_le_coe.2 (S.antitone_μ (Nat.succ_le_succ hkK))).trans hK) S.κμ_pos.le)
    obtain ⟨K, hK⟩ := hdecay (Nat.ceil (Real.log (((μbar : ℝ) / 2) / (S.μ 1 : ℝ)) / Real.log S.κμ))
    have hpow := pow_mul_le_of_log_div_le S.κμ_pos S.κμ_lt_one (NNReal.coe_pos.2 (S.μ_pos 1))
      (half_pos (NNReal.coe_pos.2 hμbar_pos)) (Nat.le_ceil _)
    linarith [hK.trans hpow, NNReal.coe_le_coe.2 (hμbar (K + 1)), NNReal.coe_pos.2 hμbar_pos]
  obtain ⟨K, hK⟩ := hfin; rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_zero_of_eventually_le_mul (fun _ ↦ norm_nonneg _) S.τ_pos.le S.τ_lt_one hK
/-- Global AKKT convergence for `AlgEnveloptSafeguarded` whenever `S.eps → 0`. -/
theorem Problem.AlgEnveloptSafeguarded.isAsymptoticKKT_of_tendsto (S : P.AlgEnveloptSafeguarded)
    (heps : Tendsto S.eps atTop (𝓝 0)) {xbar : X} (hfeas : P.IsFeasible xbar) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hx : Tendsto (fun j ↦ S.x (φ j)) atTop (𝓝 xbar)) :
    P.IsAsymptoticKKT xbar :=
  S.toAlgEnvelopt.isAsymptoticKKT_of_tendsto S.safeguard heps S.antitone_μ hfeas hφ hx
end SafeguardedAnalysis

/-! ### Non-Degenerate 2D Intended-Domain Instantiation (`EuclideanSpace ℝ (Fin 2)`) -/

section IntendedDomainWitness2D

/-- Target point `(1 / 2, 1 / 4)` in `EuclideanSpace ℝ (Fin 2)` with both coordinates nonzero. -/
def witnessTarget2D : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (1 / 2 : ℝ) + EuclideanSpace.single 1 (1 / 4 : ℝ)
/-- Definitional formula for `witnessTarget2D`. -/
theorem witnessTarget2D_def : witnessTarget2D =
    EuclideanSpace.single 0 (1 / 2 : ℝ) + EuclideanSpace.single 1 (1 / 4 : ℝ) := (rfl)
private def witnessConstraintVec2D : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
private lemma half_norm_sub_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : E) : (fun z : E ↦ (1 / 2 : ℝ) * ‖z - p‖ ^ 2) = fun z : E ↦ (1 / 2 : ℝ) * ⟪z - p, z - p⟫ :=
  funext fun _ ↦ by rw [real_inner_self_eq_norm_sq]
private lemma hasGradientAt_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (p x : E) :
    HasGradientAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z - p‖ ^ 2) (x - p) x := by
  rw [hasGradientAt_iff_hasFDerivAt, half_norm_sub_sq_eq p]
  have hid : HasFDerivAt (fun z ↦ z - p) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const p
  refine ((hid.inner ℝ hid).const_mul (1 / 2 : ℝ)).congr_fderiv ?_; ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul, real_inner_comm]; ring
private lemma contDiff_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : E) : ContDiff ℝ 1 (fun z : E ↦ (1 / 2 : ℝ) * ‖z - p‖ ^ 2) := by
  rw [half_norm_sub_sq_eq p]; exact contDiff_const.mul ((contDiff_id.sub contDiff_const).inner ℝ
    (contDiff_id.sub contDiff_const))

/-- Genuine non-degenerate 2D constrained convex composite optimization problem on
`EuclideanSpace ℝ (Fin 2)`:
`minimize (1 / 2) * ‖x - (1/2, 1/4)‖² + ι_{closedBall(0, 1)}(x) subject to x_0 + x_1 ≤ 1`. -/
def witnessProblem2D : Problem (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ where
  f x := (1 / 2 : ℝ) * ‖x - witnessTarget2D‖ ^ 2; F x := x; c x := ⟪witnessConstraintVec2D, x⟫
  h := TauCeti.erealIndicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1); C := Set.Iic 1
  contDiff_f := contDiff_half_norm_sub_sq witnessTarget2D; contDiff_F := contDiff_id
  contDiff_c := (innerSL ℝ witnessConstraintVec2D).contDiff
  isProper_h := TauCeti.isProper_erealIndicator_iff.2 ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  lsc_h := TauCeti.lowerSemicontinuous_erealIndicator_iff.2 Metric.isClosed_closedBall
  convex_h := TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_closedBall 0 1)
  nonempty_C := ⟨0, zero_le_one⟩; isClosed_C := isClosed_Iic; convex_C := convex_Iic (1 : ℝ)
/-- Definitional characterization of the data fields of `witnessProblem2D`. -/
theorem witnessProblem2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    witnessProblem2D.f x = (1 / 2 : ℝ) * ‖x - witnessTarget2D‖ ^ 2 ∧
      witnessProblem2D.F x = x ∧ witnessProblem2D.c x = x 0 + x 1 ∧
      witnessProblem2D.h =
        TauCeti.erealIndicator (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      witnessProblem2D.C = Set.Iic (1 : ℝ) := by
  refine ⟨rfl, rfl, ?_, rfl, rfl⟩
  change ⟪EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ), x⟫ = x 0 + x 1
  rw [inner_add_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]; simp

private def witnessIter2D (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  witnessTarget2D + ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) • EuclideanSpace.single 0 (1 : ℝ)
private lemma norm_witnessTarget2D_le : ‖witnessTarget2D‖ ≤ 3 / 4 := by
  rw [witnessTarget2D_def]; refine (norm_add_le _ _).trans ?_
  rw [PiLp.norm_single, PiLp.norm_single]; norm_num
private lemma witnessIter2D_mem_closedBall (k : ℕ) :
    witnessIter2D k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, PiLp.norm_single, Real.norm_of_nonneg (by positivity), norm_one, mul_one]
  linarith [norm_witnessTarget2D_le,
    pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := k)]
private lemma zero_mem_subdiff_indicator_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} {v : E} (hv : v ∈ S) :
    (0 : E) ∈ TauCeti.subdifferential (innerₗ E) (TauCeti.erealIndicator S) v := by
  rw [TauCeti.mem_subdifferential_iff]; refine ⟨TauCeti.erealIndicator_ne_bot S v,
    by simp [TauCeti.erealIndicator_of_mem hv], fun _ ↦ ?_⟩
  simp [TauCeti.erealIndicator_of_mem hv, TauCeti.erealIndicator_nonneg]
private lemma witnessProblem2D_gradF (x : EuclideanSpace ℝ (Fin 2)) :
    witnessProblem2D.gradF x = x - witnessTarget2D := by
  rw [Problem.gradF_def]; exact (hasGradientAt_half_norm_sub_sq witnessTarget2D x).gradient
private lemma witnessProblem2D_norm_adjF_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖witnessProblem2D.adjF x‖ ≤ 1 := by
  rw [Problem.adjF_def, show witnessProblem2D.F = id from rfl, fderiv_id,
    LinearIsometryEquiv.norm_map]; exact ContinuousLinearMap.norm_id_le
private lemma witnessProblem2D_proxSlack_zero (k : ℕ) :
    witnessProblem2D.proxSlack 0 1 (witnessIter2D k) = witnessIter2D k := by
  rw [Problem.proxSlack_def, NNReal.coe_one, one_smul, add_zero]
  have hsub : ((1 : ℝ≥0) : ℝ)⁻¹ • (witnessIter2D k - witnessIter2D k) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) witnessProblem2D.h
        (witnessIter2D k) := by
    rw [sub_self, smul_zero]
    exact zero_mem_subdiff_indicator_of_mem (witnessIter2D_mem_closedBall k)
  exact ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent witnessProblem2D.isProper_h
    witnessProblem2D.convex_h witnessProblem2D.lsc_h zero_lt_one).2
    ((TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential witnessProblem2D.isProper_h
      witnessProblem2D.convex_h zero_lt_one).2 hsub)).symm
private lemma witnessProblem2D_dualUpdate_zero (k : ℕ) :
    witnessProblem2D.dualUpdate 0 1 (witnessIter2D k) = 0 := by
  rw [Problem.dualUpdate_def, witnessProblem2D_proxSlack_zero k]
  change (0 : EuclideanSpace ℝ (Fin 2)) + (1 : ℝ≥0)⁻¹ • (witnessIter2D k - witnessIter2D k) = 0
  simp
private lemma witnessIter2D_feas_zero (k : ℕ) :
    ‖witnessProblem2D.F (witnessIter2D k) - witnessProblem2D.proxSlack 0 1 (witnessIter2D k)‖ = 0 :=
  by rw [witnessProblem2D_proxSlack_zero k]; change ‖witnessIter2D k - witnessIter2D k‖ = 0; simp
private lemma witnessIter2D_coords (k : ℕ) :
    witnessIter2D k 0 = 1 / 2 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k ∧ witnessIter2D k 1 = 1 / 4 := by
  refine ⟨?_, ?_⟩ <;> simp [witnessIter2D, witnessTarget2D_def]
private lemma witnessIter2D_c_mem (k : ℕ) :
    witnessProblem2D.c (witnessIter2D k) ∈ witnessProblem2D.C := by
  rw [(witnessProblem2D_def (witnessIter2D k)).2.2.1,
    (witnessProblem2D_def (witnessIter2D k)).2.2.2.2,
    (witnessIter2D_coords k).1, (witnessIter2D_coords k).2, mem_Iic]
  linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := k)]
private lemma witnessIter2D_norm_gradF (k : ℕ) :
    ‖witnessProblem2D.gradF (witnessIter2D k)‖ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
  rw [witnessProblem2D_gradF]; simp only [witnessIter2D, add_sub_cancel_left, norm_smul,
    PiLp.norm_single, Real.norm_of_nonneg (by positivity : 0 ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k),
    norm_one, mul_one]
private lemma witnessIter2D_subproblem_epsKKT (k : ℕ) :
    witnessProblem2D.IsSubproblemEpsKKT 0 1 ((1 / 2 : ℝ) ^ k) (witnessIter2D k) := by
  rw [Problem.isSubproblemEpsKKT_iff]; refine ⟨witnessProblem2D.c (witnessIter2D k), 0,
    witnessIter2D_c_mem k, VariationalAnalysis.zero_mem_convexNormalCone (witnessIter2D_c_mem k),
    ?_, ?_⟩
  · rw [witnessProblem2D_dualUpdate_zero, map_zero, map_zero, add_zero, add_zero,
      witnessIter2D_norm_gradF]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
  · rw [sub_self, norm_zero]; exact pow_nonneg (by norm_num) k
private lemma witnessIter2D_half_pow_succ (k : ℕ) :
    (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (min (1 / 2) ((1 : ℝ≥0) : ℝ)) ^ (1 : ℝ) := by
  rw [NNReal.coe_one, min_eq_left (by norm_num), Real.rpow_one, pow_succ]
private def mkWitnessBCL2D (ε0 : ℝ) (h0 : 0 ≤ ε0) (h1 : ε0 ≤ 1) :
    witnessProblem2D.AlgEnveloptBCL where
  x := witnessIter2D; μ _ := 1; yhat _ := 0; eps k := (1 / 2 : ℝ) ^ k; η k := (1 / 2 : ℝ) ^ k
  μ_pos _ := zero_lt_one; eps_pos k := pow_pos (by norm_num) k; η_pos k := pow_pos (by norm_num) k
  subproblem_epsKKT := witnessIter2D_subproblem_epsKKT
  ε := ε0; κμ := 1 / 2; γ := 1 / 2; αε := 1; αη := 1; βε := 1; βη := 1; ε1 := 1; η1 := 1
  ε_nonneg := h0; κμ_pos := (by norm_num); κμ_lt_one := (by norm_num)
  γ_pos := (by norm_num); γ_lt_one := (by norm_num)
  αε_pos := zero_lt_one; αη_pos := zero_lt_one; βε_pos := zero_lt_one; βη_pos := zero_lt_one
  ε1_pos := zero_lt_one; ε_le_ε1 := h1; η1_pos := zero_lt_one; ε_le_η1 := h1
  eps_zero_le := (by norm_num); η_zero_le := (by norm_num)
  update_of_le k _ := ⟨rfl, by rw [Problem.AlgEnvelopt.y_def, witnessProblem2D_dualUpdate_zero k],
    witnessIter2D_half_pow_succ k, witnessIter2D_half_pow_succ k⟩
  update_of_gt k hk := by
    exfalso; rw [Problem.AlgEnvelopt.u_def, witnessIter2D_feas_zero k] at hk
    linarith [le_max_left ε0 ((1 / 2 : ℝ) ^ k)]

/-- Non-constant concrete `AlgEnveloptBCL` run on `witnessProblem2D` (`ε = 0`). -/
def witnessBCL2D : witnessProblem2D.AlgEnveloptBCL := mkWitnessBCL2D 0 le_rfl zero_le_one
@[simp] theorem witnessBCL2D_ε : witnessBCL2D.ε = 0 := (rfl)
@[simp] theorem witnessBCL2D_μ (k : ℕ) : witnessBCL2D.μ k = 1 := (rfl)

/-- **Joint non-degenerate 2D intended-domain witness theorem (`ε = 0`).**
`witnessProblem2D` and `witnessBCL2D` on `EuclideanSpace ℝ (Fin 2)` jointly inhabit `Problem`,
`AlgEnveloptBCL` (`ε = 0`), `Safeguard`, and `ComplexityRule`, generating a non-constant sequence
(`x 0 ≠ x 1`, `F(x 0) ≠ 0`, `c(x 0) ≠ 0`) converging to `witnessTarget2D ≠ 0` (`IsFeasible`,
`IsAsymptoticKKT`, and `IsKKT`). -/
theorem exists_nondegenerate_2d_bcl_witness :
    let R := witnessBCL2D.toComplexityRuleOfEpsZero witnessBCL2D_ε
    witnessBCL2D.ε = 0 ∧ witnessBCL2D.toAlgEnvelopt.Safeguard ∧
      R.η 0 ≤ witnessBCL2D.η1 ∧ witnessBCL2D.eps 0 ≤ witnessBCL2D.ε1 ∧
      (∀ k, R.η k < ‖witnessProblem2D.F (witnessBCL2D.x k) - witnessBCL2D.u k‖ →
        R.η (k + 1) ≤ witnessBCL2D.η1 ∧ witnessBCL2D.eps (k + 1) ≤ witnessBCL2D.ε1) ∧
      (∀ ε' : ℝ, 0 < ε' → ∃ k, witnessProblem2D.IsEpsKKT ε' (witnessBCL2D.x k)) ∧
      witnessBCL2D.x 0 ≠ witnessBCL2D.x 1 ∧ witnessProblem2D.F (witnessBCL2D.x 0) ≠ 0 ∧
      witnessProblem2D.c (witnessBCL2D.x 0) ≠ 0 ∧ witnessTarget2D ≠ 0 ∧
      witnessTarget2D 0 ≠ 0 ∧ witnessTarget2D 1 ≠ 0 ∧
      Tendsto witnessBCL2D.x atTop (𝓝 witnessTarget2D) ∧
      witnessProblem2D.IsFeasible witnessTarget2D ∧
      witnessProblem2D.IsAsymptoticKKT witnessTarget2D ∧
      witnessProblem2D.IsKKT witnessTarget2D := by
  intro R; have hsafeguard := witnessBCL2D.safeguard_of_eps_zero witnessBCL2D_ε
  have hreset : ∀ k, R.η k < ‖witnessProblem2D.F (witnessBCL2D.x k) - witnessBCL2D.u k‖ →
      R.η (k + 1) ≤ witnessBCL2D.η1 ∧ witnessBCL2D.eps (k + 1) ≤ witnessBCL2D.ε1 :=
    fun k _ ↦ ⟨witnessBCL2D.η_le_η1 (k + 1), witnessBCL2D.eps_le_ε1 (k + 1)⟩
  have hcomp : ∀ ε' : ℝ, 0 < ε' → ∃ k, witnessProblem2D.IsEpsKKT ε' (witnessBCL2D.x k) :=
    fun ε' hε' ↦ by
      obtain ⟨k, -, hkkt⟩ := R.exists_isEpsKKT_le_of_mu_bounded hε' witnessBCL2D.eps_zero_le
        witnessBCL2D.η_zero_le hreset zero_lt_one fun k ↦ by rw [witnessBCL2D_μ]
      exact ⟨k, hkkt⟩
  have hx0 : witnessIter2D 0 0 = 3 / 4 := by rw [(witnessIter2D_coords 0).1]; norm_num
  have hx1 : witnessIter2D 1 0 = 5 / 8 := by rw [(witnessIter2D_coords 1).1]; norm_num
  have hx_ne : witnessBCL2D.x 0 ≠ witnessBCL2D.x 1 := fun heq ↦ by
    linarith [show witnessIter2D 0 0 = witnessIter2D 1 0 from
      congr_fun (congr_arg WithLp.ofLp heq) 0]
  have hFx0 : witnessProblem2D.F (witnessBCL2D.x 0) ≠ 0 := fun h0 ↦ by
    have hc : (witnessProblem2D.F (witnessBCL2D.x 0)) 0 = 0 := by rw [h0]; simp
    change witnessIter2D 0 0 = 0 at hc; linarith
  have hcx0 : witnessProblem2D.c (witnessBCL2D.x 0) ≠ 0 := by
    rw [(witnessProblem2D_def (witnessBCL2D.x 0)).2.2.1]
    change witnessIter2D 0 0 + witnessIter2D 0 1 ≠ 0; rw [hx0, (witnessIter2D_coords 0).2]; norm_num
  have ht0 : witnessTarget2D 0 = 1 / 2 := by simp [witnessTarget2D_def]
  have ht1 : witnessTarget2D 1 = 1 / 4 := by simp [witnessTarget2D_def]
  have ht_ne : witnessTarget2D ≠ 0 := fun h0 ↦ by
    linarith [show witnessTarget2D 0 = 0 by rw [h0]; simp]
  have htend : Tendsto witnessBCL2D.x atTop (𝓝 witnessTarget2D) := by
    change Tendsto (fun k : ℕ ↦ witnessTarget2D +
      ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      atTop (𝓝 witnessTarget2D)
    have hcoeff : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (1 / 4 : ℝ)
    simpa only [add_zero, zero_smul] using (tendsto_const_nhds (x := witnessTarget2D)).add
      (hcoeff.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
  have hball : witnessTarget2D ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [norm_witnessTarget2D_le]
  have htC : witnessProblem2D.c witnessTarget2D ∈ witnessProblem2D.C := by
    rw [(witnessProblem2D_def witnessTarget2D).2.2.1,
      (witnessProblem2D_def witnessTarget2D).2.2.2.2, ht0, ht1, mem_Iic]; norm_num
  have hfeas : witnessProblem2D.IsFeasible witnessTarget2D := by
    rw [Problem.isFeasible_iff]; refine ⟨?_, htC⟩
    change TauCeti.erealIndicator (Metric.closedBall 0 1) witnessTarget2D ≠ ⊤
    rw [TauCeti.erealIndicator_of_mem hball]; exact EReal.zero_ne_top
  have hakkt := witnessBCL2D.isAsymptoticKKT_of_tendsto (.inl witnessBCL2D_ε) hfeas strictMono_id
    htend
  have hkkt : witnessProblem2D.IsKKT witnessTarget2D := witnessProblem2D.isKKT_iff.2
    ⟨hfeas, 0, 0, zero_mem_subdiff_indicator_of_mem hball,
      VariationalAnalysis.zero_mem_convexNormalCone htC, by
        rw [witnessProblem2D_gradF, sub_self, map_zero, map_zero, add_zero, add_zero]⟩
  exact ⟨witnessBCL2D_ε, hsafeguard, witnessBCL2D.η_zero_le, witnessBCL2D.eps_zero_le, hreset,
    hcomp, hx_ne, hFx0, hcx0, ht_ne, by linarith, by linarith, htend, hfeas, hakkt, hkkt⟩
/-- Stopping-mode (`ε = 1 / 8 > 0`) concrete `AlgEnveloptBCL` run on `witnessProblem2D`. -/
def witnessBCL2DStopping : witnessProblem2D.AlgEnveloptBCL :=
  mkWitnessBCL2D (1 / 8) (by norm_num) (by norm_num)
@[simp] theorem witnessBCL2DStopping_ε : witnessBCL2DStopping.ε = 1 / 8 := (rfl)
@[simp] theorem witnessBCL2DStopping_μ (k : ℕ) : witnessBCL2DStopping.μ k = 1 := (rfl)
/-- **Non-degenerate 2D stopping-mode (`0 < ε`) BCL witness theorem.**
`witnessBCL2DStopping` has `ε = 1 / 8 > 0`, `x 0 ≠ x 1`, and concretely inhabits both
`exists_isEpsKKT_le_of_mu_bounded` and `exists_isEpsKKT_or_isProxyInfeasible_le`. -/
theorem exists_nondegenerate_2d_bcl_stopping_witness :
    let B := witnessBCL2DStopping
    let U := Nat.ceil (Real.log (((1 : ℝ≥0) : ℝ) / (B.μ 0 : ℝ)) / Real.log B.κμ)
    let M := max (Nat.ceil (Real.log (B.ε / B.ε1) / Real.log (B.γ ^ B.βε)))
      (Nat.ceil (Real.log (B.ε / B.η1) / Real.log (B.γ ^ B.βη)))
    let Peps := Nat.ceil (Real.log (B.ε / B.η1) / Real.log (B.γ ^ B.βη))
    let Uinf := Nat.ceil (max 1 (max
        (Real.log ((1 / 8 : ℝ) / (4 * 1 * B.bclStoppingBound 5)) / Real.log B.bclRate)
      (Real.log (min 1 ((1 / 8 : ℝ) / (4 * 1)) / (B.μ 0 : ℝ)) / Real.log B.κμ)))
    0 < B.ε ∧ B.x 0 ≠ B.x 1 ∧ (∃ k ≤ U + (U + 1) * M, witnessProblem2D.IsEpsKKT B.ε (B.x k)) ∧
      (∃ k ≤ 5 + (Peps + 1) * Uinf, witnessProblem2D.IsEpsKKT B.ε (B.x k) ∨
        witnessProblem2D.IsProxyInfeasible B.ε (1 / 8) (B.u k) (B.x k)) := by
  intro B U M Peps Uinf
  have hε_pos : 0 < B.ε := by rw [witnessBCL2DStopping_ε]; norm_num
  have hgradF : ∀ k, ‖witnessProblem2D.gradF (B.x k)‖ ≤ 1 := fun k ↦ by
    change ‖witnessProblem2D.gradF (witnessIter2D k)‖ ≤ 1; rw [witnessIter2D_norm_gradF]
    linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := k)]
  have heps5 : ∀ k, 5 ≤ k → B.eps k ≤ min B.ε ((1 / 8 : ℝ) / 4) := fun k hk ↦ by
    change (1 / 2 : ℝ) ^ k ≤ min (1 / 8) ((1 / 8 : ℝ) / 4)
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans (by norm_num)
  exact ⟨hε_pos, exists_nondegenerate_2d_bcl_witness.2.2.2.2.2.2.1,
    B.exists_isEpsKKT_le_of_mu_bounded hε_pos zero_lt_one (fun k ↦ by rw [witnessBCL2DStopping_μ]),
    B.exists_isEpsKKT_or_isProxyInfeasible_le hε_pos (by norm_num) zero_lt_one zero_lt_one
      hgradF (fun k ↦ witnessProblem2D_norm_adjF_le (B.x k)) heps5⟩
end IntendedDomainWitness2D
end Papers.arxiv_2609_29521
end
end
