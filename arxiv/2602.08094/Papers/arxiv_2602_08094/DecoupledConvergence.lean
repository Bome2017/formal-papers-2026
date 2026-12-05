module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin You, Juntian Zheng, Minchen Li,
   "Energy-Controllable Time Integration for Elastodynamic Contact", arXiv:2602.08094 (v1),
   https://arxiv.org/abs/2602.08094v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08094.DecoupledOrder

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Analytic Convergence of Fixed-α and Adaptive Bounded-α Decoupled Methods

Foundational convergence infrastructure for Section 4.1 (`main.tex:680–681`) and Section 4.4
(`main.tex:822–824`) of *Energy-Controllable Time Integration for Elastodynamic Contact*
(`arXiv:2602.08094v1`) against exact Banach-space ODE flows `TauCeti.flowOfLipschitz`:

1. Abstract `decoupledStep` increment identity (`oneStepIncrement_decoupledStep`),
   Lipschitz-increment stability (`hasLipschitzIncrement_decoupledStep`,
   `hasLipschitzIncrement_decoupledStep_of_mem_Icc`), local truncation bounds
   (`localTruncationDefect_decoupledStep_le`, `localTruncationDefect_decoupledStep_le_of_mem_Icc`),
   and fixed-`α` Ladyzhenskaya–discrete Grönwall convergence
   (`decoupled_iterate_sub_flowOfLipschitz_le_gronwallEnvelope`).
2. Adaptive state- and step-dependent iteration sequence `decoupledSeq` for arbitrary
   unregularized `αSeq : ℕ → P × Q → ℝ` bounded in `[α_min, α_max]`, proving Ladyzhenskaya–
   discrete Grönwall convergence (`decoupledSeq_sub_le_geom_sum`,
   `decoupledSeq_sub_le_gronwallEnvelope`,
   `decoupledSeq_sub_flowOfLipschitz_le_gronwallEnvelope`).
3. Contraction-guarded Runge–Kutta flow `rkFlow` (`hasLipschitzIncrement_rkFlow`,
   specializations to Forward Euler, Backward Euler, and Implicit Midpoint) and universal
   order-1 local truncation bound (`norm_rkFlow_local_error_le_of_isOrderOne`,
   `symmAdjoint_weightNorm`, `symmAdjoint_rowSumNorm_le`).

## Source correspondence

- `main.tex` (`arXiv:2602.08094v1`):
  - Section 4.1 (L680–681) & Section 4.4 (L822–824): `oneStepIncrement_decoupledStep`,
    `hasLipschitzIncrement_decoupledStep`, `hasLipschitzIncrement_decoupledStep_of_mem_Icc`,
    `localTruncationDefect_decoupledStep_le`, `localTruncationDefect_decoupledStep_le_of_mem_Icc`,
    `decoupled_iterate_sub_flowOfLipschitz_le_gronwallEnvelope`, `decoupledSeq`,
    `decoupledSeq_const`, `decoupledSeq_sub_le_geom_sum`, `decoupledSeq_sub_le_gronwallEnvelope`,
    `decoupledSeq_sub_flowOfLipschitz_le_gronwallEnvelope`, `rkFlow`,
    `hasLipschitzIncrement_rkFlow`, `rkFlow_forwardEuler`, `rkFlow_backwardEuler_eq`,
    `rkFlow_implicitMidpoint_stage`, `norm_rkFlow_local_error_le_of_isOrderOne`,
    `symmAdjoint_weightNorm`, `symmAdjoint_rowSumNorm_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_08094

open ButcherTableau NumericalAnalysis Filter
open scoped NNReal Topology

/-! ### 1. Abstract Decoupled One-Step Increment, Stability, and Bounded-α Convergence -/

section AbstractDecoupledConvergence

/-- Exact algebraic increment identity for `decoupledStep α`: the `(1 - α) + α = 1` affine
weight sum cancels the base state so `oneStepIncrement` commutes with `decoupledStep α` for all
`h : ℝ` and `α : ℝ`. -/
theorem oneStepIncrement_decoupledStep {P Q : Type*} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup Q] [Module ℝ Q] (α : ℝ) (Φ ΦStar : ℝ → P × Q → P × Q) (h : ℝ)
    (z : P × Q) :
    oneStepIncrement (fun τ w ↦ decoupledStep α (Φ τ w) (ΦStar τ w)) h z =
      decoupledStep α (oneStepIncrement Φ h z) (oneStepIncrement ΦStar h z) := by
  by_cases hh : h = 0
  · subst hh
    ext <;> simp [oneStepIncrement_zero, decoupledStep_def]
  · ext
    · simp only [oneStepIncrement_of_ne_zero _ hh, decoupledStep_fst, Prod.smul_fst,
        Prod.fst_sub]
    · simp only [oneStepIncrement_of_ne_zero _ hh, decoupledStep_snd, Prod.smul_snd,
        Prod.snd_sub, smul_add, smul_sub, smul_smul]
      have hbal : (1 : ℝ) • z.2 = (α • z.2 + (1 - α) • z.2) := by
        rw [← add_smul, add_sub_cancel, one_smul]
      rw [← smul_sub, show (h⁻¹ • z.2) = h⁻¹ • (α • z.2 + (1 - α) • z.2) by
        rw [← add_smul, add_sub_cancel, one_smul]]
      simp only [smul_add, smul_sub, smul_smul, mul_comm h⁻¹ α, mul_comm h⁻¹ (1 - α)]
      module

private lemma norm_decoupledStep_sub_le {P Q : Type*} [NormedAddCommGroup P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (α : ℝ) (a a' b b' : P × Q) :
    ‖decoupledStep α a b - decoupledStep α a' b'‖ ≤
      max ‖a - a'‖ (|α| * ‖b - b'‖ + |1 - α| * ‖a - a'‖) := by
  rw [Prod.norm_def, decoupledStep_def, decoupledStep_def, Prod.fst_sub, Prod.snd_sub]
  refine max_le (le_max_of_le_left (norm_fst_le (a - a'))) (le_max_of_le_right ?_)
  have hsplit : (α • b.2 + (1 - α) • a.2) - (α • b'.2 + (1 - α) • a'.2) =
      α • (b.2 - b'.2) + (1 - α) • (a.2 - a'.2) := by
    rw [smul_sub, smul_sub]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_snd_le (b - b')) (abs_nonneg α))
    (mul_le_mul_of_nonneg_left (norm_snd_le (a - a')) (abs_nonneg (1 - α)))

private lemma abs_le_of_mem_Icc {α α_min α_max : ℝ} (hα : α ∈ Set.Icc α_min α_max) :
    |α| ≤ max |α_min| |α_max| ∧ |1 - α| ≤ 1 + max |α_min| |α_max| := by
  have hmin : -(max |α_min| |α_max|) ≤ α_min := by
    linarith [(abs_le.mp (le_max_left |α_min| |α_max|)).1]
  have hmax : α_max ≤ max |α_min| |α_max| :=
    (le_abs_self α_max).trans (le_max_right |α_min| |α_max|)
  have habs : |α| ≤ max |α_min| |α_max| :=
    abs_le.mpr ⟨hmin.trans hα.1, hα.2.trans hmax⟩
  exact ⟨habs, (abs_sub (1 : ℝ) α).trans (by rw [abs_one]; linarith)⟩

/-- If `Φ` and `ΦStar` have Lipschitz increments `Λ` and `ΛStar` on `(0, h₀]`, then for every
`α : ℝ`, `z ↦ decoupledStep α (Φ h z) (ΦStar h z)` has Lipschitz increment constant
`max Λ (|α| * ΛStar + |1 - α| * Λ)` on `(0, h₀]`. -/
theorem hasLipschitzIncrement_decoupledStep {P Q : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {Φ ΦStar : ℝ → P × Q → P × Q} {h₀ Λ ΛStar : ℝ}
    (hΦ : HasLipschitzIncrement Φ h₀ Λ) (hΦStar : HasLipschitzIncrement ΦStar h₀ ΛStar)
    (α : ℝ) :
    HasLipschitzIncrement (fun τ w ↦ decoupledStep α (Φ τ w) (ΦStar τ w)) h₀
      (max Λ (|α| * ΛStar + |1 - α| * Λ)) := by
  intro h hh u v
  rw [oneStepIncrement_decoupledStep, oneStepIncrement_decoupledStep]
  refine (norm_decoupledStep_sub_le α _ _ _ _).trans (max_le ?_ ?_)
  · exact (hΦ h hh u v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · refine le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (hΦStar h hh u v) (abs_nonneg α))
      (mul_le_mul_of_nonneg_left (hΦ h hh u v) (abs_nonneg (1 - α)))) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    linarith [mul_comm |α| (ΛStar * ‖u - v‖), mul_comm |1 - α| (Λ * ‖u - v‖)]

/-- Uniform Lipschitz increment constant `max Λ (Mα * ΛStar + (1 + Mα) * Λ)` (`Mα = max |α_min|
|α_max|`) for `decoupledStep α` across all `α ∈ [α_min, α_max]`. -/
theorem hasLipschitzIncrement_decoupledStep_of_mem_Icc {P Q : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {Φ ΦStar : ℝ → P × Q → P × Q} {h₀ Λ ΛStar α_min α_max α : ℝ}
    (hΦ : HasLipschitzIncrement Φ h₀ Λ) (hΦStar : HasLipschitzIncrement ΦStar h₀ ΛStar)
    (hΛ : 0 ≤ Λ) (hΛStar : 0 ≤ ΛStar) (hα : α ∈ Set.Icc α_min α_max) :
    let Mα := max |α_min| |α_max|
    HasLipschitzIncrement (fun τ w ↦ decoupledStep α (Φ τ w) (ΦStar τ w)) h₀
      (max Λ (Mα * ΛStar + (1 + Mα) * Λ)) := by
  intro Mα h hh u v
  obtain ⟨h1, h2⟩ := abs_le_of_mem_Icc hα
  have hbase := hasLipschitzIncrement_decoupledStep hΦ hΦStar α h hh u v
  refine hbase.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact max_le (le_max_left _ _) (le_max_of_le_right
    (add_le_add (mul_le_mul_of_nonneg_right h1 hΛStar) (mul_le_mul_of_nonneg_right h2 hΛ)))

/-- Local truncation defect bound for `decoupledStep α`: since `(1 - α) + α = 1`, the defect
splits as `(Φ - φ, α • (ΦStar - φ)₂ + (1 - α) • (Φ - φ)₂)`. -/
theorem localTruncationDefect_decoupledStep_le {P Q : Type*} [NormedAddCommGroup P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (α : ℝ) (Φ ΦStar φ : ℝ → P × Q → P × Q) (h : ℝ) (z : P × Q) :
    ‖localTruncationDefect (fun τ w ↦ decoupledStep α (Φ τ w) (ΦStar τ w)) φ h z‖ ≤
      max ‖localTruncationDefect Φ φ h z‖
        (|α| * ‖localTruncationDefect ΦStar φ h z‖ +
          |1 - α| * ‖localTruncationDefect Φ φ h z‖) := by
  have heq : localTruncationDefect (fun τ w ↦ decoupledStep α (Φ τ w) (ΦStar τ w)) φ h z =
      decoupledStep α (Φ h z) (ΦStar h z) - decoupledStep α (φ h z) (φ h z) := by
    rw [localTruncationDefect_apply]
    congr 1
    ext <;> simp [decoupledStep_def, ← add_smul]
  rw [heq]
  simpa [localTruncationDefect_apply] using
    norm_decoupledStep_sub_le α (Φ h z) (φ h z) (ΦStar h z) (φ h z)

/-- Uniform local truncation defect bound for `decoupledStep α` over `α ∈ [α_min, α_max]`. -/
theorem localTruncationDefect_decoupledStep_le_of_mem_Icc {P Q : Type*} [NormedAddCommGroup P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {α_min α_max α : ℝ} (Φ ΦStar φ : ℝ → P × Q → P × Q) (h : ℝ) (z : P × Q) {E₁ E₂ : ℝ}
    (hα : α ∈ Set.Icc α_min α_max)
    (hE₁ : ‖localTruncationDefect Φ φ h z‖ ≤ E₁)
    (hE₂ : ‖localTruncationDefect ΦStar φ h z‖ ≤ E₂) :
    let Mα := max |α_min| |α_max|
    ‖localTruncationDefect (fun τ w ↦ decoupledStep α (Φ τ w) (ΦStar τ w)) φ h z‖ ≤
      max E₁ (Mα * E₂ + (1 + Mα) * E₁) := by
  intro Mα
  obtain ⟨h1, h2⟩ := abs_le_of_mem_Icc hα
  have hMα : 0 ≤ Mα := le_trans (abs_nonneg _) (le_max_left _ _)
  refine (localTruncationDefect_decoupledStep_le α Φ ΦStar φ h z).trans (max_le ?_ ?_)
  · exact hE₁.trans (le_max_left _ _)
  · refine le_max_of_le_right (add_le_add ?_ ?_)
    · exact mul_le_mul h1 hE₂ (norm_nonneg _) hMα
    · exact mul_le_mul h2 hE₁ (norm_nonneg _) (by positivity)

/-- Fixed-`α` Ladyzhenskaya–discrete Grönwall convergence for `decoupledStep α (Φ h ·) (ΦStar h ·)`
against `TauCeti.flowOfLipschitz`. -/
theorem decoupled_iterate_sub_flowOfLipschitz_le_gronwallEnvelope
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    {f : P × Q → P × Q} {K : NNReal} (hv : LipschitzWith K f)
    {Φ ΦStar : ℝ → P × Q → P × Q} {h₀ Λ ΛStar C CStar T h : ℝ} {p n : ℕ}
    (α : ℝ) (u₀ x₀ : P × Q)
    (hΦ : HasLipschitzIncrement Φ h₀ Λ) (hΦStar : HasLipschitzIncrement ΦStar h₀ ΛStar)
    (hΛ : 0 ≤ Λ) (hC : 0 ≤ C)
    (hloc : ∀ τ ∈ Set.Ioc 0 h₀, ∀ t ∈ Set.Icc 0 (T - τ),
      ‖localTruncationDefect Φ (TauCeti.flowOfLipschitz f hv) τ
        (TauCeti.flowOfLipschitz f hv t x₀)‖ ≤ C * τ ^ (p + 1))
    (hlocStar : ∀ τ ∈ Set.Ioc 0 h₀, ∀ t ∈ Set.Icc 0 (T - τ),
      ‖localTruncationDefect ΦStar (TauCeti.flowOfLipschitz f hv) τ
        (TauCeti.flowOfLipschitz f hv t x₀)‖ ≤ CStar * τ ^ (p + 1))
    (hh : h ∈ Set.Ioc 0 h₀) (hnT : (n : ℝ) * h ≤ T) :
    let Λd := max Λ (|α| * ΛStar + |1 - α| * Λ)
    let Cd := max C (|α| * CStar + |1 - α| * C)
    ‖(fun w ↦ decoupledStep α (Φ h w) (ΦStar h w))^[n] u₀ -
        TauCeti.flowOfLipschitz f hv (n * h) x₀‖ ≤
      Real.exp (Λd * (n * h)) * ‖u₀ - x₀‖ + Cd * h ^ p * gronwallEnvelope Λd (n * h) := by
  intro Λd Cd
  have hΛd : 0 ≤ Λd := le_trans hΛ (le_max_left _ _)
  have hCd : 0 ≤ Cd := le_trans hC (le_max_left _ _)
  refine norm_iterate_sub_flowOfLipschitz_le_gronwallEnvelope (hv := hv) (p := p) (n := n)
    u₀ x₀ (hasLipschitzIncrement_decoupledStep hΦ hΦStar α) hΛd hCd (fun τ hτ t ht ↦ ?_) hh hnT
  have hτ0 : 0 ≤ τ ^ (p + 1) := pow_nonneg hτ.1.le (p + 1)
  refine (localTruncationDefect_decoupledStep_le α Φ ΦStar _ τ _).trans (max_le ?_ ?_)
  · exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ0).trans' (hloc τ hτ t ht)
  · refine le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (hlocStar τ hτ t ht) (abs_nonneg α))
      (mul_le_mul_of_nonneg_left (hloc τ hτ t ht) (abs_nonneg (1 - α)))) ?_
    have hmul : |α| * (CStar * τ ^ (p + 1)) + |1 - α| * (C * τ ^ (p + 1)) =
        (|α| * CStar + |1 - α| * C) * τ ^ (p + 1) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hτ0

/-- Adaptive state- and step-dependent decoupled trajectory: at step `n`, advances
`u_{n+1} = decoupledStep (αSeq n u_n) (Φ h u_n) (ΦStar h u_n)`. -/
def decoupledSeq {P Q : Type*} [AddCommGroup Q] [Module ℝ Q]
    (Φ ΦStar : ℝ → P × Q → P × Q) (αSeq : ℕ → P × Q → ℝ) (h : ℝ) (u₀ : P × Q) :
    ℕ → P × Q
  | 0 => u₀
  | n + 1 =>
    let u := decoupledSeq Φ ΦStar αSeq h u₀ n
    decoupledStep (αSeq n u) (Φ h u) (ΦStar h u)

@[simp] lemma decoupledSeq_zero {P Q : Type*} [AddCommGroup Q] [Module ℝ Q]
    (Φ ΦStar : ℝ → P × Q → P × Q) (αSeq : ℕ → P × Q → ℝ) (h : ℝ) (u₀ : P × Q) :
    decoupledSeq Φ ΦStar αSeq h u₀ 0 = u₀ := by
  rw [decoupledSeq]

@[simp] lemma decoupledSeq_succ {P Q : Type*} [AddCommGroup Q] [Module ℝ Q]
    (Φ ΦStar : ℝ → P × Q → P × Q) (αSeq : ℕ → P × Q → ℝ) (h : ℝ) (u₀ : P × Q) (n : ℕ) :
    decoupledSeq Φ ΦStar αSeq h u₀ (n + 1) =
      let u := decoupledSeq Φ ΦStar αSeq h u₀ n
      decoupledStep (αSeq n u) (Φ h u) (ΦStar h u) := by
  rw [decoupledSeq]

/-- When `αSeq` is constant (`α`), `decoupledSeq` reduces identically to `^[n]` iteration. -/
theorem decoupledSeq_const {P Q : Type*} [AddCommGroup Q] [Module ℝ Q]
    (Φ ΦStar : ℝ → P × Q → P × Q) (α h : ℝ) (u₀ : P × Q) (n : ℕ) :
    decoupledSeq Φ ΦStar (fun _ _ ↦ α) h u₀ n =
      (fun w ↦ decoupledStep α (Φ h w) (ΦStar h w))^[n] u₀ := by
  induction n with
  | zero => simp
  | succ m ih => rw [decoupledSeq_succ, Function.iterate_succ_apply', ih]

/-- Adaptive bounded-`α` Ladyzhenskaya–discrete Grönwall error bound (finite geometric sum form):
requires **zero** Lipschitz regularity of `αSeq` on the state, only `αSeq m u_m ∈ [α_min, α_max]`,
by holding `α_m := αSeq m u_m` fixed when splitting `u_{m+1} - z_{m+1}`. -/
theorem decoupledSeq_sub_le_geom_sum {P Q : Type*} [NormedAddCommGroup P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {Φ ΦStar φ : ℝ → P × Q → P × Q} {αSeq : ℕ → P × Q → ℝ} {y : ℝ → P × Q}
    {h α_min α_max Λd Cd : ℝ} {p n : ℕ} (u₀ : P × Q) (hh : 0 ≤ h) (hΛ : 0 ≤ Λd)
    (hα_mem : ∀ m < n, αSeq m (decoupledSeq Φ ΦStar αSeq h u₀ m) ∈ Set.Icc α_min α_max)
    (hstab : ∀ α ∈ Set.Icc α_min α_max, ∀ u v : P × Q,
      ‖decoupledStep α (Φ h u) (ΦStar h u) - decoupledStep α (Φ h v) (ΦStar h v)‖ ≤
        (1 + h * Λd) * ‖u - v‖)
    (href : ∀ m < n, y (((m : ℝ) + 1) * h) = φ h (y (m * h)))
    (hloc : ∀ m < n, ∀ α ∈ Set.Icc α_min α_max,
      ‖localTruncationDefect (fun τ w ↦ decoupledStep α (Φ τ w) (ΦStar τ w)) φ h
        (y (m * h))‖ ≤ Cd * h ^ (p + 1)) :
    ‖decoupledSeq Φ ΦStar αSeq h u₀ n - y (n * h)‖ ≤
      (1 + h * Λd) ^ n * ‖u₀ - y 0‖ +
        Cd * h ^ (p + 1) * ∑ j ∈ Finset.range n, (1 + h * Λd) ^ j := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm_ih := ih (fun k hk ↦ hα_mem k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ href k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hloc k (Nat.lt_succ_of_lt hk))
    rw [decoupledSeq_succ, Nat.cast_add, Nat.cast_one, href m (Nat.lt_succ_self m)]
    set u := decoupledSeq Φ ΦStar αSeq h u₀ m
    set α := αSeq m u
    have hαm : α ∈ Set.Icc α_min α_max := hα_mem m (Nat.lt_succ_self m)
    have hsplit : decoupledStep α (Φ h u) (ΦStar h u) - φ h (y (m * h)) =
        (decoupledStep α (Φ h u) (ΦStar h u) -
          decoupledStep α (Φ h (y (m * h))) (ΦStar h (y (m * h)))) +
          localTruncationDefect (fun τ w ↦ decoupledStep α (Φ τ w) (ΦStar τ w)) φ h
            (y (m * h)) := by
      simp [localTruncationDefect_apply]
    calc
      ‖decoupledStep α (Φ h u) (ΦStar h u) - φ h (y (m * h))‖
          ≤ ‖decoupledStep α (Φ h u) (ΦStar h u) -
              decoupledStep α (Φ h (y (m * h))) (ΦStar h (y (m * h)))‖ +
            ‖localTruncationDefect (fun τ w ↦ decoupledStep α (Φ τ w) (ΦStar τ w)) φ h
              (y (m * h))‖ := hsplit ▸ norm_add_le _ _
      _ ≤ (1 + h * Λd) * ‖u - y (m * h)‖ + Cd * h ^ (p + 1) :=
        add_le_add (hstab α hαm u (y (m * h))) (hloc m (Nat.lt_succ_self m) α hαm)
      _ ≤ (1 + h * Λd) * ((1 + h * Λd) ^ m * ‖u₀ - y 0‖ +
            Cd * h ^ (p + 1) * ∑ j ∈ Finset.range m, (1 + h * Λd) ^ j) + Cd * h ^ (p + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hm_ih (by positivity)) le_rfl
      _ = (1 + h * Λd) ^ (m + 1) * ‖u₀ - y 0‖ +
            Cd * h ^ (p + 1) * ∑ j ∈ Finset.range (m + 1), (1 + h * Λd) ^ j := by
        rw [Finset.sum_range_succ']
        simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]
        ring

private lemma mul_geom_sum_le_gronwallEnvelope_local {h Λ : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ)
    (n : ℕ) : h * (∑ j ∈ Finset.range n, (1 + h * Λ) ^ j) ≤ gronwallEnvelope Λ (n * h) := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · simp [mul_comm]
  · rcases hh.eq_or_lt with rfl | hh_pos
    · simp
    · rw [geom_sum_eq (by linarith [mul_pos hh_pos hΛ_pos]),
        gronwallEnvelope_of_ne_zero hΛ_pos.ne']
      have hpow : (1 + h * Λ) ^ n ≤ Real.exp (Λ * (n * h)) := calc
        (1 + h * Λ) ^ n ≤ (Real.exp (h * Λ)) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * Λ)]) n
        _ = Real.exp (Λ * (n * h)) := by rw [← Real.exp_nat_mul]; ring_nf
      have hident : h * (((1 + h * Λ) ^ n - 1) / (1 + h * Λ - 1)) =
          ((1 + h * Λ) ^ n - 1) / Λ := by
        have := hh_pos.ne'; have := hΛ_pos.ne'; field_simp; ring
      rw [hident]
      exact div_le_div_of_nonneg_right (by linarith) hΛ_pos.le

/-- Adaptive bounded-`α` Ladyzhenskaya–discrete Grönwall global error bound (`gronwallEnvelope`
form). -/
theorem decoupledSeq_sub_le_gronwallEnvelope {P Q : Type*} [NormedAddCommGroup P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {Φ ΦStar φ : ℝ → P × Q → P × Q} {αSeq : ℕ → P × Q → ℝ} {y : ℝ → P × Q}
    {h α_min α_max Λd Cd : ℝ} {p n : ℕ} (u₀ : P × Q)
    (hh : 0 ≤ h) (hΛ : 0 ≤ Λd) (hC : 0 ≤ Cd)
    (hα_mem : ∀ m < n, αSeq m (decoupledSeq Φ ΦStar αSeq h u₀ m) ∈ Set.Icc α_min α_max)
    (hstab : ∀ α ∈ Set.Icc α_min α_max, ∀ u v : P × Q,
      ‖decoupledStep α (Φ h u) (ΦStar h u) - decoupledStep α (Φ h v) (ΦStar h v)‖ ≤
        (1 + h * Λd) * ‖u - v‖)
    (href : ∀ m < n, y (((m : ℝ) + 1) * h) = φ h (y (m * h)))
    (hloc : ∀ m < n, ∀ α ∈ Set.Icc α_min α_max,
      ‖localTruncationDefect (fun τ w ↦ decoupledStep α (Φ τ w) (ΦStar τ w)) φ h
        (y (m * h))‖ ≤ Cd * h ^ (p + 1)) :
    ‖decoupledSeq Φ ΦStar αSeq h u₀ n - y (n * h)‖ ≤
      Real.exp (Λd * (n * h)) * ‖u₀ - y 0‖ + Cd * h ^ p * gronwallEnvelope Λd (n * h) := by
  have hgeom := decoupledSeq_sub_le_geom_sum u₀ hh hΛ hα_mem hstab href hloc
  have hpow : (1 + h * Λd) ^ n ≤ Real.exp (Λd * (n * h)) := calc
    (1 + h * Λd) ^ n ≤ (Real.exp (h * Λd)) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * Λd)]) n
    _ = Real.exp (Λd * (n * h)) := by rw [← Real.exp_nat_mul]; ring_nf
  calc
    ‖decoupledSeq Φ ΦStar αSeq h u₀ n - y (n * h)‖
        ≤ (1 + h * Λd) ^ n * ‖u₀ - y 0‖ +
            Cd * h ^ p * (h * ∑ j ∈ Finset.range n, (1 + h * Λd) ^ j) :=
          hgeom.trans_eq (by rw [pow_succ]; ring)
    _ ≤ Real.exp (Λd * (n * h)) * ‖u₀ - y 0‖ + Cd * h ^ p * gronwallEnvelope Λd (n * h) :=
      add_le_add (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (mul_geom_sum_le_gronwallEnvelope_local hh hΛ n)
          (mul_nonneg hC (pow_nonneg hh p)))

/-- Adaptive bounded-`α` global convergence specialization to `TauCeti.flowOfLipschitz` (covering
A-search and any adaptive `α_n ∈ [α_min, α_max]`). -/
theorem decoupledSeq_sub_flowOfLipschitz_le_gronwallEnvelope
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q]
    {f : P × Q → P × Q} {K : NNReal} (hv : LipschitzWith K f)
    {Φ ΦStar : ℝ → P × Q → P × Q} (αSeq : ℕ → P × Q → ℝ)
    {h₀ Λ ΛStar C CStar T h α_min α_max : ℝ} {p n : ℕ} (u₀ x₀ : P × Q)
    (hΦ : HasLipschitzIncrement Φ h₀ Λ) (hΦStar : HasLipschitzIncrement ΦStar h₀ ΛStar)
    (hΛ : 0 ≤ Λ) (hΛStar : 0 ≤ ΛStar) (hC : 0 ≤ C)
    (hα_mem : ∀ m < n, αSeq m (decoupledSeq Φ ΦStar αSeq h u₀ m) ∈ Set.Icc α_min α_max)
    (hloc : ∀ τ ∈ Set.Ioc 0 h₀, ∀ t ∈ Set.Icc 0 (T - τ),
      ‖localTruncationDefect Φ (TauCeti.flowOfLipschitz f hv) τ
        (TauCeti.flowOfLipschitz f hv t x₀)‖ ≤ C * τ ^ (p + 1))
    (hlocStar : ∀ τ ∈ Set.Ioc 0 h₀, ∀ t ∈ Set.Icc 0 (T - τ),
      ‖localTruncationDefect ΦStar (TauCeti.flowOfLipschitz f hv) τ
        (TauCeti.flowOfLipschitz f hv t x₀)‖ ≤ CStar * τ ^ (p + 1))
    (hh : h ∈ Set.Ioc 0 h₀) (hnT : (n : ℝ) * h ≤ T) :
    let Mα := max |α_min| |α_max|
    let Λd := max Λ (Mα * ΛStar + (1 + Mα) * Λ)
    let Cd := max C (Mα * CStar + (1 + Mα) * C)
    ‖decoupledSeq Φ ΦStar αSeq h u₀ n - TauCeti.flowOfLipschitz f hv (n * h) x₀‖ ≤
      Real.exp (Λd * (n * h)) * ‖u₀ - x₀‖ + Cd * h ^ p * gronwallEnvelope Λd (n * h) := by
  intro Mα Λd Cd
  let φ : ℝ → P × Q → P × Q := fun τ z ↦ TauCeti.flowOfLipschitz f hv τ z
  let y : ℝ → P × Q := fun t ↦ TauCeti.flowOfLipschitz f hv t x₀
  have hy0 : y 0 = x₀ := Flow.map_zero_apply (TauCeti.flowOfLipschitz f hv) x₀
  have hΛd : 0 ≤ Λd := le_trans hΛ (le_max_left _ _)
  have hCd : 0 ≤ Cd := le_trans hC (le_max_left _ _)
  change ‖decoupledSeq Φ ΦStar αSeq h u₀ n - y (n * h)‖ ≤ _
  rw [← hy0]
  refine decoupledSeq_sub_le_gronwallEnvelope (φ := φ) (y := y) (p := p) (n := n)
    u₀ hh.1.le hΛd hCd hα_mem (fun α hα u v ↦ ?_) (fun m _ ↦ ?_) (fun m hm α hα ↦ ?_)
  · exact (hasLipschitzIncrement_decoupledStep_of_mem_Icc hΦ hΦStar hΛ hΛStar hα).norm_sub_le hh
      u v
  · dsimp only [y, φ]
    rw [show ((m : ℝ) + 1) * h = h + m * h by ring, Flow.map_add]
  · have hmT : (m : ℝ) * h ∈ Set.Icc 0 (T - h) := by
      refine ⟨mul_nonneg (Nat.cast_nonneg m) hh.1.le, ?_⟩
      have hm1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hm
      linarith [mul_le_mul_of_nonneg_right hm1 hh.1.le]
    have hpow : 0 ≤ h ^ (p + 1) := pow_nonneg hh.1.le (p + 1)
    refine (localTruncationDefect_decoupledStep_le_of_mem_Icc Φ ΦStar φ h (y (m * h)) hα
      (hloc h hh (m * h) hmT) (hlocStar h hh (m * h) hmT)).trans (max_le ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hpow
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow)
      dsimp only [Mα]
      ring_nf
      exact le_rfl

end AbstractDecoupledConvergence

/-! ### 2. Contraction-Guarded Runge–Kutta Flow and Universal Order-1 Local Error -/

section RKFlowAndOrderOne

/-- Contraction-guarded Runge–Kutta step family `ℝ → E → E`: executes `T.rkStep hf hL hθ hh`
on the contraction regime `|h| * T.rowSumNorm * L ≤ θ` and defaults to identity outside. -/
def rkFlow {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : ButcherTableau s) {f : E → E} {L θ : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (h : ℝ) (y₀ : E) : E :=
  if hh : |h| * T.rowSumNorm * L ≤ θ then T.rkStep hf hL hθ hh y₀ else y₀

lemma rkFlow_def {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : ButcherTableau s) {f : E → E} {L θ : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (h : ℝ) (y₀ : E) :
    rkFlow T hf hL hθ h y₀ =
      if hh : |h| * T.rowSumNorm * L ≤ θ then T.rkStep hf hL hθ hh y₀ else y₀ := by
  rw [rkFlow]

@[simp] lemma rkFlow_of_le {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : ButcherTableau s) {f : E → E} {L θ h : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * T.rowSumNorm * L ≤ θ) (y₀ : E) :
    rkFlow T hf hL hθ h y₀ = T.rkStep hf hL hθ hh y₀ := by
  rw [rkFlow_def]
  split_ifs
  rfl

@[simp] lemma rkFlow_zero {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : ButcherTableau s) {f : E → E} {L θ : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (y₀ : E) : rkFlow T hf hL hθ 0 y₀ = y₀ := by
  have hh0 : |0| * T.rowSumNorm * L ≤ θ := by simpa using hθ.1
  rw [rkFlow_of_le T hf hL hθ hh0 y₀, rkStep_apply, zero_smul, add_zero]

/-- On any step interval `(0, h₀]` with `h₀ * T.rowSumNorm * L ≤ θ`, `rkFlow T` has Lipschitz
increment constant `T.weightNorm * L / (1 - θ)`. -/
theorem hasLipschitzIncrement_rkFlow {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : ButcherTableau s) {f : E → E} {L θ h₀ : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hh₀ : h₀ * T.rowSumNorm * L ≤ θ) :
    HasLipschitzIncrement (rkFlow T hf hL hθ) h₀ (T.weightNorm * L / (1 - θ)) := by
  intro h hh u v
  have hh_contr : |h| * T.rowSumNorm * L ≤ θ := by
    rw [abs_of_pos hh.1]
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh.2 T.rowSumNorm_nonneg) hL) hh₀
  rw [oneStepIncrement_of_ne_zero _ hh.1.ne', oneStepIncrement_of_ne_zero _ hh.1.ne',
    rkFlow_of_le T hf hL hθ hh_contr u, rkFlow_of_le T hf hL hθ hh_contr v,
    rkStep_eq_add_smul_rkIncrement, rkStep_eq_add_smul_rkIncrement]
  simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hh.1.ne', one_smul]
  exact T.norm_rkIncrement_sub_le hf hL hθ hh_contr u v

@[simp] theorem rkFlow_forwardEuler {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {L θ : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (h : ℝ) (y₀ : E) :
    rkFlow forwardEulerTableau hf hL hθ h y₀ = y₀ + h • f y₀ := by
  have hh : |h| * forwardEulerTableau.rowSumNorm * L ≤ θ := by
    simpa [forwardEulerTableau_rowSumNorm] using hθ.1
  have hst : forwardEulerTableau.stages hf hL hθ hh y₀ 0 = y₀ := by
    simpa [forwardEulerTableau_matrix_apply] using
      forwardEulerTableau.stages_apply_eq hf hL hθ hh y₀ 0
  rw [rkFlow_of_le forwardEulerTableau hf hL hθ hh, rkStep_apply, Fin.sum_univ_one,
    forwardEulerTableau_weights_apply, one_smul, hst]

theorem rkFlow_backwardEuler_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {L θ h : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * L ≤ θ) (y₀ : E) :
    let y₁ := rkFlow backwardEulerTableau hf hL hθ h y₀
    y₁ = y₀ + h • f y₁ := by
  have hcontr : |h| * backwardEulerTableau.rowSumNorm * L ≤ θ := by
    simpa [backwardEulerTableau_rowSumNorm] using hh
  have hst : backwardEulerTableau.stages hf hL hθ hcontr y₀ 0 =
      y₀ + h • f (backwardEulerTableau.stages hf hL hθ hcontr y₀ 0) := by
    simpa [backwardEulerTableau_matrix_apply] using
      backwardEulerTableau.stages_apply_eq hf hL hθ hcontr y₀ 0
  have hout : rkFlow backwardEulerTableau hf hL hθ h y₀ =
      backwardEulerTableau.stages hf hL hθ hcontr y₀ 0 := by
    rw [rkFlow_of_le backwardEulerTableau hf hL hθ hcontr, rkStep_apply, Fin.sum_univ_one,
      backwardEulerTableau_weights_apply, one_smul, ← hst]
  simpa [hout] using hst

theorem rkFlow_implicitMidpoint_stage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {L θ h : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| / 2 * L ≤ θ) (y₀ : E) :
    have hcontr : |h| * implicitMidpointTableau.rowSumNorm * L ≤ θ := by
      simpa [implicitMidpointTableau_rowSumNorm, div_eq_mul_inv, mul_comm, mul_left_comm,
        mul_assoc] using hh
    let Y₁ := implicitMidpointTableau.stages hf hL hθ hcontr y₀ 0
    Y₁ = y₀ + (h / 2) • f Y₁ ∧ rkFlow implicitMidpointTableau hf hL hθ h y₀ = y₀ + h • f Y₁ := by
  intro hcontr Y₁
  refine ⟨implicitMidpointTableau_stages_zero_eq hf hL hθ hcontr y₀, ?_⟩
  rw [rkFlow_of_le implicitMidpointTableau hf hL hθ hcontr, rkStep_apply, Fin.sum_univ_one,
    implicitMidpointTableau_weights_apply, one_smul]

/-- Universal order-1 local truncation defect bound for any `IsOrderOne` tableau `T` against
`TauCeti.flowOfLipschitz f hv` on `[0, τ]`. -/
theorem norm_rkFlow_local_error_le_of_isOrderOne {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (T : ButcherTableau s) {f : E → E} {K : NNReal}
    (hv : LipschitzWith K f) {θ τ M₁ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hτ_nonneg : 0 ≤ τ) (hτ_contr : τ * T.rowSumNorm * K ≤ θ) (h1 : T.IsOrderOne) (z₀ : E)
    (hM₁ : ∀ u ∈ Set.Icc (0 : ℝ) τ, ‖f (TauCeti.flowOfLipschitz f hv u z₀)‖ ≤ M₁) :
    ‖localTruncationDefect (rkFlow T (fun u v ↦ hv.norm_sub_le u v) K.coe_nonneg hθ)
      (TauCeti.flowOfLipschitz f hv) τ z₀‖ ≤
      (T.weightNorm * T.rowSumNorm / (1 - θ) + 1) * K * M₁ * τ ^ 2 := by
  have hcontr : |τ| * T.rowSumNorm * K ≤ θ := by rwa [abs_of_nonneg hτ_nonneg]
  have hf_lip : ∀ u v : E, ‖f u - f v‖ ≤ (K : ℝ) * ‖u - v‖ := fun u v ↦ hv.norm_sub_le u v
  let Y := T.stages hf_lip K.coe_nonneg hθ hcontr z₀
  let y : ℝ → E := fun t ↦ TauCeti.flowOfLipschitz f hv t z₀
  have hM₁_z₀ : ‖f z₀‖ ≤ M₁ := by
    simpa [y, Flow.map_zero_apply] using hM₁ 0 ⟨le_rfl, hτ_nonneg⟩
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans hM₁_z₀
  have hcont_fy : Continuous fun u : ℝ ↦ f (y u) :=
    hv.continuous.comp ((TauCeti.flowOfLipschitz f hv).continuous continuous_id continuous_const)
  have hflow_sub : ∀ u ∈ Set.Icc (0 : ℝ) τ, ‖y u - z₀‖ ≤ M₁ * τ := fun u hu ↦ by
    have heq : y u - z₀ = ∫ s in (0 : ℝ)..u, f (y s) := by
      dsimp only [y]
      rw [TauCeti.flowOfLipschitz_eq_add_integral hv z₀ u, add_sub_cancel_left]
    rw [heq]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
      (C := M₁) (f := fun s ↦ f (y s)) fun s hs ↦ by
        rw [Set.uIoc_of_le hu.1] at hs
        exact hM₁ s ⟨hs.1.le, hs.2.trans hu.2⟩
    rw [sub_zero, abs_of_nonneg hu.1] at hint
    exact hint.trans (mul_le_mul_of_nonneg_left hu.2 hM₁_nn)
  have hstage_sub : ∀ i : Fin s, ‖Y i - z₀‖ ≤ T.rowSumNorm / (1 - θ) * M₁ * τ := fun i ↦ by
    have hcomp : ∀ k : Fin s, ‖Y k - z₀‖ ≤ θ * ‖Y - fun _ ↦ z₀‖ + τ * T.rowSumNorm * M₁ :=
      fun k ↦ by
        have hYk : Y k - z₀ = τ • ∑ j : Fin s, T.matrix k j • f (Y j) := by
          dsimp only [Y]
          rw [T.stages_apply_eq hf_lip K.coe_nonneg hθ hcontr z₀ k, add_sub_cancel_left]
        rw [hYk, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ_nonneg]
        have hsum_f : (∑ j : Fin s, |T.matrix k j| * ‖f (Y j)‖) ≤
            T.rowSumNorm * ((K : ℝ) * ‖Y - fun _ ↦ z₀‖ + M₁) := by
          have hitem : ∀ j : Fin s, |T.matrix k j| * ‖f (Y j)‖ ≤
              |T.matrix k j| * ((K : ℝ) * ‖Y - fun _ ↦ z₀‖ + M₁) := fun j ↦ by
            have hfj : ‖f (Y j)‖ ≤ (K : ℝ) * ‖Y - fun _ ↦ z₀‖ + M₁ := by
              calc
                ‖f (Y j)‖ = ‖(f (Y j) - f z₀) + f z₀‖ := by rw [sub_add_cancel]
                _ ≤ ‖f (Y j) - f z₀‖ + ‖f z₀‖ := norm_add_le _ _
                _ ≤ (K : ℝ) * ‖Y j - z₀‖ + M₁ := add_le_add (hf_lip (Y j) z₀) hM₁_z₀
                _ ≤ (K : ℝ) * ‖Y - fun _ ↦ z₀‖ + M₁ := add_le_add
                  (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y - fun _ ↦ z₀) j) K.coe_nonneg)
                  le_rfl
            exact mul_le_mul_of_nonneg_left hfj (abs_nonneg _)
          have hnn : 0 ≤ (K : ℝ) * ‖Y - fun _ ↦ z₀‖ + M₁ :=
            add_nonneg (mul_nonneg K.coe_nonneg (norm_nonneg _)) hM₁_nn
          calc
            ∑ j : Fin s, |T.matrix k j| * ‖f (Y j)‖
                ≤ ∑ j : Fin s, |T.matrix k j| * ((K : ℝ) * ‖Y - fun _ ↦ z₀‖ + M₁) :=
                  Finset.sum_le_sum fun j _ ↦ hitem j
            _ = (∑ j : Fin s, |T.matrix k j|) * ((K : ℝ) * ‖Y - fun _ ↦ z₀‖ + M₁) :=
              (Finset.sum_mul _ _ _).symm
            _ ≤ T.rowSumNorm * ((K : ℝ) * ‖Y - fun _ ↦ z₀‖ + M₁) :=
              mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm k) hnn
        calc
          τ * ‖∑ j : Fin s, T.matrix k j • f (Y j)‖
              ≤ τ * ∑ j : Fin s, |T.matrix k j| * ‖f (Y j)‖ :=
                mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq (by simp [norm_smul]))
                  hτ_nonneg
          _ ≤ τ * (T.rowSumNorm * ((K : ℝ) * ‖Y - fun _ ↦ z₀‖ + M₁)) :=
            mul_le_mul_of_nonneg_left hsum_f hτ_nonneg
          _ = (τ * T.rowSumNorm * (K : ℝ)) * ‖Y - fun _ ↦ z₀‖ + τ * T.rowSumNorm * M₁ := by ring
          _ ≤ θ * ‖Y - fun _ ↦ z₀‖ + τ * T.rowSumNorm * M₁ :=
            add_le_add (mul_le_mul_of_nonneg_right hτ_contr (norm_nonneg _)) le_rfl
    have hsup_nn : 0 ≤ θ * ‖Y - fun _ ↦ z₀‖ + τ * T.rowSumNorm * M₁ :=
      add_nonneg (mul_nonneg hθ.1 (norm_nonneg _))
        (mul_nonneg (mul_nonneg hτ_nonneg T.rowSumNorm_nonneg) hM₁_nn)
    have hsup : ‖Y - fun _ ↦ z₀‖ ≤ θ * ‖Y - fun _ ↦ z₀‖ + τ * T.rowSumNorm * M₁ :=
      (pi_norm_le_iff_of_nonneg hsup_nn).2 hcomp
    have hpi : ‖Y - fun _ ↦ z₀‖ ≤ T.rowSumNorm / (1 - θ) * M₁ * τ := by
      rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hθ.2)]
      linarith
    exact (norm_le_pi_norm (Y - fun _ ↦ z₀) i).trans hpi
  have hdef_eq : localTruncationDefect (rkFlow T hf_lip K.coe_nonneg hθ)
      (TauCeti.flowOfLipschitz f hv) τ z₀ =
      τ • ∑ i : Fin s, T.weights i • (f (Y i) - f z₀) -
        ∫ u in (0 : ℝ)..τ, (f (y u) - f z₀) := by
    rw [localTruncationDefect_apply, rkFlow_of_le T hf_lip K.coe_nonneg hθ hcontr, rkStep_apply]
    change z₀ + τ • ∑ i : Fin s, T.weights i • f (Y i) - y τ = _
    dsimp only [y]
    rw [TauCeti.flowOfLipschitz_eq_add_integral hv z₀ τ]
    have hconst : ∫ _ in (0 : ℝ)..τ, f z₀ = τ • f z₀ := by
      rw [intervalIntegral.integral_const, sub_zero]
    have hwsum : ∑ i : Fin s, T.weights i • (f (Y i) - f z₀) =
        (∑ i : Fin s, T.weights i • f (Y i)) - f z₀ := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, isOrderOne_iff.mp h1,
        one_smul]
    have hint_sub : ∫ u in (0 : ℝ)..τ, (f (y u) - f z₀) =
        (∫ u in (0 : ℝ)..τ, f (y u)) - τ • f z₀ := by
      rw [intervalIntegral.integral_sub (hcont_fy.intervalIntegrable 0 τ)
        (continuous_const.intervalIntegrable 0 τ), hconst]
    rw [hint_sub, hwsum, smul_sub]
    abel
  rw [hdef_eq]
  have hterm1 : ‖τ • ∑ i : Fin s, T.weights i • (f (Y i) - f z₀)‖ ≤
      T.weightNorm * T.rowSumNorm / (1 - θ) * K * M₁ * τ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ_nonneg]
    calc
      τ * ‖∑ i : Fin s, T.weights i • (f (Y i) - f z₀)‖
          ≤ τ * ∑ i : Fin s, |T.weights i| * ‖f (Y i) - f z₀‖ :=
            mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq (by simp [norm_smul]))
              hτ_nonneg
      _ ≤ τ * ∑ i : Fin s, |T.weights i| * ((K : ℝ) * (T.rowSumNorm / (1 - θ) * M₁ * τ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          ((hf_lip (Y i) z₀).trans (mul_le_mul_of_nonneg_left (hstage_sub i) K.coe_nonneg))
          (abs_nonneg _)) hτ_nonneg
      _ = T.weightNorm * T.rowSumNorm / (1 - θ) * K * M₁ * τ ^ 2 := by
        rw [← Finset.sum_mul, weightNorm_def]
        ring
  have hterm2 : ‖∫ u in (0 : ℝ)..τ, (f (y u) - f z₀)‖ ≤ (K : ℝ) * M₁ * τ ^ 2 := by
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ)
      (C := (K : ℝ) * M₁ * τ) (f := fun u ↦ f (y u) - f z₀) fun u hu ↦ by
        rw [Set.uIoc_of_le hτ_nonneg] at hu
        exact (hf_lip (y u) z₀).trans ((mul_le_mul_of_nonneg_left
          (hflow_sub u ⟨hu.1.le, hu.2⟩) K.coe_nonneg).trans_eq (by ring))
    rw [sub_zero, abs_of_nonneg hτ_nonneg] at hint
    exact hint.trans_eq (by ring)
  refine (norm_sub_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq ?_)
  ring

lemma symmAdjoint_weightNorm {s : ℕ} (T : ButcherTableau s) :
    T.symmAdjoint.weightNorm = T.weightNorm := by
  simp [weightNorm_def]

lemma symmAdjoint_rowSumNorm_le {s : ℕ} (T : ButcherTableau s) :
    T.symmAdjoint.rowSumNorm ≤ T.weightNorm + T.rowSumNorm := by
  rw [ButcherTableau.rowSumNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin s ↦ ∑ j : Fin s, ‖T.symmAdjoint.matrix i j‖₊) ≤
      (∑ j : Fin s, ‖T.weights j‖₊) +
        Finset.univ.sup fun i : Fin s ↦ ∑ j : Fin s, ‖T.matrix i j‖₊ := by
    refine Finset.sup_le fun i _ ↦ ?_
    have hrow : (∑ j : Fin s, ‖T.weights j - T.matrix i j‖₊) ≤
        (∑ j : Fin s, ‖T.weights j‖₊) + ∑ j : Fin s, ‖T.matrix i j‖₊ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ nnNorm_sub_le _ _
    have hrow' : (∑ j : Fin s, ‖T.symmAdjoint.matrix i j‖₊) ≤
        (∑ j : Fin s, ‖T.weights j‖₊) + ∑ j : Fin s, ‖T.matrix i j‖₊ := by
      simpa [symmAdjoint_matrix_apply] using hrow
    exact hrow'.trans (add_le_add le_rfl (Finset.le_sup
      (f := fun k : Fin s ↦ ∑ j : Fin s, ‖T.matrix k j‖₊) (Finset.mem_univ i)))
  have hcast : ((Finset.univ.sup fun i : Fin s ↦
      ∑ j : Fin s, ‖T.symmAdjoint.matrix i j‖₊ : NNReal) : ℝ) ≤
      ((∑ j : Fin s, ‖T.weights j‖₊ : NNReal) : ℝ) +
        ((Finset.univ.sup fun i : Fin s ↦ ∑ j : Fin s, ‖T.matrix i j‖₊ : NNReal) : ℝ) := by
    exact_mod_cast hsup
  simpa [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs, weightNorm_def, rowSumNorm_def] using hcast

end RKFlowAndOrderOne

end Papers.arxiv_2602_08094
