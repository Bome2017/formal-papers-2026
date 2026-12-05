module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sucheol Lee, Donghwan Kim, "Accelerated
   Algorithms for Stochastic Monotone Inclusions with Fixed Queries", arXiv:2609.35631,
   https://arxiv.org/abs/2609.35631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.WaldIdentity
public import Papers.arxiv_2609_35631.ProblemSetting
public import Papers.arxiv_2609_35631.VRAFSchedule

import PaperLib.Optimization.MonotoneOperator.ThreeOperatorSplitting

/-!
# VRAF Algorithm Recursion, Adaptedness, $L^2$ Stability, and Residual Measurability

This module develops the algorithmic recursion, deterministic specialization, constructive
resolvent certificate, stochastic stream measurability, $L^2$ integrability, ambient-free residual
measurability, and $L^2$/orthogonality calculus for the Variance-Reduced Anchored
Forward-Backward (VRAF) method of Lee and Kim (`arXiv:2609.35631`, Section 4 and
Appendix B.1–B.2):

1. **VRAF state recursion and certificates**: pathwise state `vrafState` (`vrafZ`, `vrafV`),
   query accounting `vrafQueryCount` and locality congruence `vrafState_congr_queries`,
   deterministic equation specialization `vrafZ_ofFun_zero_const`, constructive resolvent
   certificate `vrafH` (without `Classical.choose`), scaled quantities `vrafU`, `vrafP`, and
   Lyapunov potential `vrafPotential`.
2. **Stochastic stream and measurability**: `IsVRAFSampleSeq`, `prefixFiltration`-adaptedness
   (`stronglyMeasurable_vrafZ`, `stronglyMeasurable_vrafZ_succ`, `stronglyMeasurable_vrafV`),
   $L^2(P)$ integrability (`memLp_vrafZ`, `memLp_vrafV`), residual measurability without ambient
   `[MeasurableSpace H]` (`measurable_edistResidual_comp`, `measurable_residual_comp`,
   `integrable_residual_sq_vrafZ`), centering of `vrafU` (`integral_vrafU_eq_zero`,
   `integral_inner_vrafU_eq_zero`), and shared conditional-orthogonality / noise-step helpers.

## Main declarations

- `Papers.«arxiv-2609.35631».vrafState`, `Papers.«arxiv-2609.35631».vrafZ`,
  `Papers.«arxiv-2609.35631».vrafV`, `Papers.«arxiv-2609.35631».vrafQueryCount`,
  `Papers.«arxiv-2609.35631».vrafState_congr_queries`,
  `Papers.«arxiv-2609.35631».vrafZ_ofFun_zero_const`, `Papers.«arxiv-2609.35631».vrafH`,
  `Papers.«arxiv-2609.35631».vrafH_succ_mem`, `Papers.«arxiv-2609.35631».vrafU`,
  `Papers.«arxiv-2609.35631».vrafP`, `Papers.«arxiv-2609.35631».vrafPotential`
- `Papers.«arxiv-2609.35631».IsVRAFSampleSeq`,
  `Papers.«arxiv-2609.35631».stronglyMeasurable_vrafZ`,
  `Papers.«arxiv-2609.35631».stronglyMeasurable_vrafZ_succ`,
  `Papers.«arxiv-2609.35631».stronglyMeasurable_vrafV`,
  `Papers.«arxiv-2609.35631».memLp_vrafZ`, `Papers.«arxiv-2609.35631».memLp_vrafV`,
  `Papers.«arxiv-2609.35631».measurable_edistResidual_comp`,
  `Papers.«arxiv-2609.35631».measurable_residual_comp`,
  `Papers.«arxiv-2609.35631».stronglyMeasurable_residual_comp`,
  `Papers.«arxiv-2609.35631».integrable_residual_sq_vrafZ`,
  `Papers.«arxiv-2609.35631».integral_vrafU_eq_zero`,
  `Papers.«arxiv-2609.35631».integral_inner_vrafU_eq_zero`

## Source correspondence

- `main.tex` (Section 4):
  - `\label{eq:vraf}`: `vrafState`, `vrafZ`, `vrafV`, `vrafZ_zero`, `vrafV_zero`, `vrafZ_succ`,
    `vrafV_succ`, `vrafQueryCount`, `vrafState_congr_queries`.
  - Deterministic equation case (`A = 0`): `vrafV_ofFun_zero_const`, `vrafZ_ofFun_zero_const`.
- `appendices/vraf_full_proof.tex` (Appendix B.1–B.2):
  - Resolvent certificate & scaled quantities: `vrafH`, `vrafH_succ_mem`, `vrafU`, `vrafP`,
    `vrafPotential`.
  - `\label{vh:eq:u-centered}`: `integral_vrafU_eq_zero`, `integral_inner_vrafU_eq_zero`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2609_35631

/-! ### 1. VRAF Recursion, Query Accounting, Resolvent Certificate, and Scaled State -/

section AlgorithmDefs

variable {Ξ H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Pathwise VRAF state `(z_k, v_k)` initialized at `(z₀, Fξ (ξ 0) z₀)` and updated via
$z_{k+1} = J_{\alpha_k A}((1 - \beta_k) z_k + \beta_k z_0 - \alpha_k v_k)$ and
$v_{k+1} = F_{\xi_{k+1}}(z_{k+1}) + (1 - \gamma_{k+1})(v_k - F_{\xi_{k+1}}(z_k))$. -/
noncomputable def vrafState (A : H → Set H) (Fξ : Ξ → H → H) (α β γ : ℕ → ℝ) (z₀ : H)
    (ξ : ℕ → Ξ) : ℕ → H × H
  | 0 => (z₀, Fξ (ξ 0) z₀)
  | k + 1 =>
    let (zk, vk) := vrafState A Fξ α β γ z₀ ξ k
    let zk1 := MonotoneOperator.resolvent A (α k) ((1 - β k) • zk + β k • z₀ - α k • vk)
    let vk1 := Fξ (ξ (k + 1)) zk1 + (1 - γ (k + 1)) • (vk - Fξ (ξ (k + 1)) zk)
    (zk1, vk1)

/-- Stepwise definitional equation for `vrafState`. -/
theorem vrafState_def (A : H → Set H) (Fξ : Ξ → H → H) (α β γ : ℕ → ℝ) (z₀ : H)
    (ξ : ℕ → Ξ) : ∀ k : ℕ,
      vrafState A Fξ α β γ z₀ ξ k =
        match k with
        | 0 => (z₀, Fξ (ξ 0) z₀)
        | m + 1 =>
          let (zm, vm) := vrafState A Fξ α β γ z₀ ξ m
          let zm1 := MonotoneOperator.resolvent A (α m) ((1 - β m) • zm + β m • z₀ - α m • vm)
          let vm1 := Fξ (ξ (m + 1)) zm1 + (1 - γ (m + 1)) • (vm - Fξ (ξ (m + 1)) zm)
          (zm1, vm1)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial state `vrafState ... 0 = (z₀, Fξ (ξ 0) z₀)`. -/
@[simp, grind =]
theorem vrafState_zero (A : H → Set H) (Fξ : Ξ → H → H) (α β γ : ℕ → ℝ) (z₀ : H) (ξ : ℕ → Ξ) :
    vrafState A Fξ α β γ z₀ ξ 0 = (z₀, Fξ (ξ 0) z₀) := rfl

/-- One-step recurrence for `vrafState`. -/
theorem vrafState_succ (A : H → Set H) (Fξ : Ξ → H → H) (α β γ : ℕ → ℝ) (z₀ : H) (ξ : ℕ → Ξ)
    (k : ℕ) :
    vrafState A Fξ α β γ z₀ ξ (k + 1) =
      let (zk, vk) := vrafState A Fξ α β γ z₀ ξ k
      let zk1 := MonotoneOperator.resolvent A (α k) ((1 - β k) • zk + β k • z₀ - α k • vk)
      let vk1 := Fξ (ξ (k + 1)) zk1 + (1 - γ (k + 1)) • (vk - Fξ (ξ (k + 1)) zk)
      (zk1, vk1) := rfl

/-- Primal VRAF iterate $z_k$. -/
noncomputable def vrafZ (A : H → Set H) (Fξ : Ξ → H → H) (α β γ : ℕ → ℝ) (z₀ : H)
    (ξ : ℕ → Ξ) (k : ℕ) : H :=
  (vrafState A Fξ α β γ z₀ ξ k).1

/-- Definitional unfolding of `vrafZ`. -/
theorem vrafZ_def (A : H → Set H) (Fξ : Ξ → H → H) (α β γ : ℕ → ℝ) (z₀ : H)
    (ξ : ℕ → Ξ) (k : ℕ) :
    vrafZ A Fξ α β γ z₀ ξ k = (vrafState A Fξ α β γ z₀ ξ k).1 := rfl

/-- Momentum operator estimator $v_k$ in VRAF. -/
noncomputable def vrafV (A : H → Set H) (Fξ : Ξ → H → H) (α β γ : ℕ → ℝ) (z₀ : H)
    (ξ : ℕ → Ξ) (k : ℕ) : H :=
  (vrafState A Fξ α β γ z₀ ξ k).2

/-- Definitional unfolding of `vrafV`. -/
theorem vrafV_def (A : H → Set H) (Fξ : Ξ → H → H) (α β γ : ℕ → ℝ) (z₀ : H)
    (ξ : ℕ → Ξ) (k : ℕ) :
    vrafV A Fξ α β γ z₀ ξ k = (vrafState A Fξ α β γ z₀ ξ k).2 := rfl

/-- Initial primal iterate `vrafZ ... 0 = z₀`. -/
@[simp, grind =]
theorem vrafZ_zero (A : H → Set H) (Fξ : Ξ → H → H) (α β γ : ℕ → ℝ) (z₀ : H) (ξ : ℕ → Ξ) :
    vrafZ A Fξ α β γ z₀ ξ 0 = z₀ := rfl

/-- Initial estimator `vrafV ... 0 = Fξ (ξ 0) z₀`. -/
@[simp, grind =]
theorem vrafV_zero (A : H → Set H) (Fξ : Ξ → H → H) (α β γ : ℕ → ℝ) (z₀ : H) (ξ : ℕ → Ξ) :
    vrafV A Fξ α β γ z₀ ξ 0 = Fξ (ξ 0) z₀ := rfl

/-- Primal VRAF update $z_{k+1} = J_{\alpha_k A}((1 - \beta_k) z_k + \beta_k z_0 - \alpha_k v_k)$.
-/
@[simp, grind =]
theorem vrafZ_succ (A : H → Set H) (Fξ : Ξ → H → H) (α β γ : ℕ → ℝ) (z₀ : H) (ξ : ℕ → Ξ)
    (k : ℕ) :
    vrafZ A Fξ α β γ z₀ ξ (k + 1) =
      MonotoneOperator.resolvent A (α k)
        ((1 - β k) • vrafZ A Fξ α β γ z₀ ξ k + β k • z₀ -
          α k • vrafV A Fξ α β γ z₀ ξ k) := rfl

/-- Estimator VRAF update
$v_{k+1} = F_{\xi_{k+1}}(z_{k+1}) + (1 - \gamma_{k+1})(v_k - F_{\xi_{k+1}}(z_k))$. -/
@[simp, grind =]
theorem vrafV_succ (A : H → Set H) (Fξ : Ξ → H → H) (α β γ : ℕ → ℝ) (z₀ : H) (ξ : ℕ → Ξ)
    (k : ℕ) :
    vrafV A Fξ α β γ z₀ ξ (k + 1) =
      Fξ (ξ (k + 1)) (vrafZ A Fξ α β γ z₀ ξ (k + 1)) +
        (1 - γ (k + 1)) • (vrafV A Fξ α β γ z₀ ξ k -
          Fξ (ξ (k + 1)) (vrafZ A Fξ α β γ z₀ ξ k)) := rfl

/-- Cumulative stochastic oracle query count for `N` iterations of VRAF (`1` initial query at `0`,
plus `2` queries per iteration `0, ..., N - 1`). -/
def vrafQueryCount : ℕ → ℕ
  | 0 => 1
  | k + 1 => vrafQueryCount k + 2

/-- Stepwise definitional equation for `vrafQueryCount`. -/
theorem vrafQueryCount_def : ∀ k : ℕ,
    vrafQueryCount k =
      match k with
      | 0 => 1
      | m + 1 => vrafQueryCount m + 2
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial query count `vrafQueryCount 0 = 1`. -/
@[simp, grind =]
theorem vrafQueryCount_zero : vrafQueryCount 0 = 1 := rfl

/-- One-step increment `vrafQueryCount (k + 1) = vrafQueryCount k + 2`. -/
@[simp, grind =]
theorem vrafQueryCount_succ (k : ℕ) : vrafQueryCount (k + 1) = vrafQueryCount k + 2 := rfl

/-- Closed-form query count `vrafQueryCount N = 2 * N + 1`. -/
theorem vrafQueryCount_eq (N : ℕ) : vrafQueryCount N = 2 * N + 1 := by
  induction N with
  | zero => rfl
  | succ k ih => rw [vrafQueryCount_succ, ih]; omega

/-- Oracle-query locality: `vrafState ... N` depends on the stochastic oracle `Fξ` only through
`2 * N + 1` evaluations (`(ξ 0, z₀)` plus `(ξ (j + 1), z_j)` and `(ξ (j + 1), z_{j+1})` for
`j < N`). -/
theorem vrafState_congr_queries (A : H → Set H) {Fξ Fξ' : Ξ → H → H} (α β γ : ℕ → ℝ) (z₀ : H)
    (ξ : ℕ → Ξ) {N : ℕ}
    (h0 : Fξ (ξ 0) z₀ = Fξ' (ξ 0) z₀)
    (hstep : ∀ j < N,
      Fξ (ξ (j + 1)) (vrafZ A Fξ α β γ z₀ ξ j) = Fξ' (ξ (j + 1)) (vrafZ A Fξ α β γ z₀ ξ j) ∧
      Fξ (ξ (j + 1)) (vrafZ A Fξ α β γ z₀ ξ (j + 1)) =
        Fξ' (ξ (j + 1)) (vrafZ A Fξ α β γ z₀ ξ (j + 1))) :
    vrafState A Fξ α β γ z₀ ξ N = vrafState A Fξ' α β γ z₀ ξ N := by
  induction N with
  | zero => simp [h0]
  | succ k ih =>
    have hprev := ih fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)
    have hzk : vrafZ A Fξ α β γ z₀ ξ k = vrafZ A Fξ' α β γ z₀ ξ k := congrArg Prod.fst hprev
    have hvk : vrafV A Fξ α β γ z₀ ξ k = vrafV A Fξ' α β γ z₀ ξ k := congrArg Prod.snd hprev
    have hzk1 : vrafZ A Fξ α β γ z₀ ξ (k + 1) = vrafZ A Fξ' α β γ z₀ ξ (k + 1) := by
      simp only [vrafZ_succ, hzk, hvk]
    obtain ⟨hqk, hqk1⟩ := hstep k (Nat.lt_succ_self k)
    refine Prod.ext hzk1 ?_
    change vrafV A Fξ α β γ z₀ ξ (k + 1) = vrafV A Fξ' α β γ z₀ ξ (k + 1)
    rw [vrafV_succ, vrafV_succ, hqk1, hqk, hzk1, hzk, hvk]

/-- Deterministic equation specialization: when $A = 0$ and the oracle is exact ($F_\xi = F$),
`vrafState` coincides with `(anchoredForwardIter F α β z₀ k, F (anchoredForwardIter F α β z₀ k))`.
-/
theorem vrafState_ofFun_zero_const (F : H → H) (α β γ : ℕ → ℝ) (z₀ : H) (ξ : ℕ → Ξ) (k : ℕ) :
    vrafState (MonotoneOperator.ofFun (0 : H → H)) (fun _ ↦ F) α β γ z₀ ξ k =
      (anchoredForwardIter F α β z₀ k, F (anchoredForwardIter F α β z₀ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hzk : vrafZ (MonotoneOperator.ofFun (0 : H → H)) (fun _ ↦ F) α β γ z₀ ξ k =
        anchoredForwardIter F α β z₀ k := congrArg Prod.fst ih
    have hvk : vrafV (MonotoneOperator.ofFun (0 : H → H)) (fun _ ↦ F) α β γ z₀ ξ k =
        F (anchoredForwardIter F α β z₀ k) := congrArg Prod.snd ih
    have hzk1 : vrafZ (MonotoneOperator.ofFun (0 : H → H)) (fun _ ↦ F) α β γ z₀ ξ (k + 1) =
        anchoredForwardIter F α β z₀ (k + 1) := by
      rw [vrafZ_succ, hzk, hvk, MonotoneOperator.resolvent_ofFun_zero, anchoredForwardIter_succ]
      module
    refine Prod.ext hzk1 ?_
    change vrafV (MonotoneOperator.ofFun (0 : H → H)) (fun _ ↦ F) α β γ z₀ ξ (k + 1) =
      F (anchoredForwardIter F α β z₀ (k + 1))
    rw [vrafV_succ, hzk1, hzk, hvk, sub_self, smul_zero, add_zero]

/-- In the deterministic equation case ($A = 0$, $F_\xi = F$), `vrafZ` coincides with
`anchoredForwardIter F α β z₀`. -/
theorem vrafZ_ofFun_zero_const (F : H → H) (α β γ : ℕ → ℝ) (z₀ : H) (ξ : ℕ → Ξ) (k : ℕ) :
    vrafZ (MonotoneOperator.ofFun (0 : H → H)) (fun _ ↦ F) α β γ z₀ ξ k =
      anchoredForwardIter F α β z₀ k :=
  congrArg Prod.fst (vrafState_ofFun_zero_const F α β γ z₀ ξ k)

/-- In the deterministic equation case ($A = 0$, $F_\xi = F$), `vrafV` satisfies
$v_k = F(z_k)$ identically. -/
theorem vrafV_ofFun_zero_const (F : H → H) (α β γ : ℕ → ℝ) (z₀ : H) (ξ : ℕ → Ξ) (k : ℕ) :
    vrafV (MonotoneOperator.ofFun (0 : H → H)) (fun _ ↦ F) α β γ z₀ ξ k =
      F (vrafZ (MonotoneOperator.ofFun (0 : H → H)) (fun _ ↦ F) α β γ z₀ ξ k) := by
  rw [vrafZ_ofFun_zero_const]
  exact congrArg Prod.snd (vrafState_ofFun_zero_const F α β γ z₀ ξ k)

/-- Explicit resolvent certificate $h_k \in A(z_k)$ for $k \ge 1$ (defaulting to `0` at $k = 0$),
computed algebraically without choice from $z_k + \alpha_{k-1} h_k = (1 - \beta_{k-1}) z_{k-1} +
\beta_{k-1} z_0 - \alpha_{k-1} v_{k-1}$. -/
noncomputable def vrafH (A : H → Set H) (Fξ : Ξ → H → H) (α β γ : ℕ → ℝ) (z₀ : H)
    (ξ : ℕ → Ξ) : ℕ → H
  | 0 => 0
  | k + 1 =>
    let zk := vrafZ A Fξ α β γ z₀ ξ k
    let vk := vrafV A Fξ α β γ z₀ ξ k
    let zk1 := vrafZ A Fξ α β γ z₀ ξ (k + 1)
    (α k)⁻¹ • (((1 - β k) • zk + β k • z₀ - α k • vk) - zk1)

/-- Stepwise definitional equation for `vrafH`. -/
theorem vrafH_def (A : H → Set H) (Fξ : Ξ → H → H) (α β γ : ℕ → ℝ) (z₀ : H) (ξ : ℕ → Ξ) :
    ∀ k : ℕ,
      vrafH A Fξ α β γ z₀ ξ k =
        match k with
        | 0 => 0
        | m + 1 =>
          let zm := vrafZ A Fξ α β γ z₀ ξ m
          let vm := vrafV A Fξ α β γ z₀ ξ m
          let zm1 := vrafZ A Fξ α β γ z₀ ξ (m + 1)
          (α m)⁻¹ • (((1 - β m) • zm + β m • z₀ - α m • vm) - zm1)
  | 0 => rfl
  | _ + 1 => rfl

/-- Totalized-value guard: `vrafH ... 0 = 0`. -/
@[simp, grind =]
theorem vrafH_zero (A : H → Set H) (Fξ : Ξ → H → H) (α β γ : ℕ → ℝ) (z₀ : H) (ξ : ℕ → Ξ) :
    vrafH A Fξ α β γ z₀ ξ 0 = 0 := rfl

/-- Successor formula for `vrafH`. -/
@[simp, grind =]
theorem vrafH_succ (A : H → Set H) (Fξ : Ξ → H → H) (α β γ : ℕ → ℝ) (z₀ : H) (ξ : ℕ → Ξ)
    (k : ℕ) :
    vrafH A Fξ α β γ z₀ ξ (k + 1) =
      (α k)⁻¹ • (((1 - β k) • vrafZ A Fξ α β γ z₀ ξ k + β k • z₀ -
        α k • vrafV A Fξ α β γ z₀ ξ k) - vrafZ A Fξ α β γ z₀ ξ (k + 1)) := rfl

/-- Algebraic resolvent relation $z_{k+1} + \alpha_k h_{k+1} = (1 - \beta_k) z_k + \beta_k z_0 -
\alpha_k v_k$ whenever $\alpha_k \neq 0$. -/
theorem vrafZ_add_smul_vrafH_eq (A : H → Set H) (Fξ : Ξ → H → H) (α β γ : ℕ → ℝ) (z₀ : H)
    (ξ : ℕ → Ξ) {k : ℕ} (hα : α k ≠ 0) :
    vrafZ A Fξ α β γ z₀ ξ (k + 1) + α k • vrafH A Fξ α β γ z₀ ξ (k + 1) =
      (1 - β k) • vrafZ A Fξ α β γ z₀ ξ k + β k • z₀ - α k • vrafV A Fξ α β γ z₀ ξ k := by
  rw [vrafH_succ, smul_inv_smul₀ hα, add_sub_cancel]

/-- Auxiliary scaled estimator error $u_k = T_k (v_k - F(z_k))$ for the VRAF schedule. -/
noncomputable def vrafU (F : H → H) (A : H → Set H) (Fξ : Ξ → H → H) (barL : ℝ) (z₀ : H)
    (ξ : ℕ → Ξ) (k : ℕ) : H :=
  vrafScale barL k •
    (vrafV A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ ξ k -
      F (vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ ξ k))

/-- Definitional unfolding of `vrafU`. -/
theorem vrafU_def (F : H → H) (A : H → Set H) (Fξ : Ξ → H → H) (barL : ℝ) (z₀ : H)
    (ξ : ℕ → Ξ) (k : ℕ) :
    vrafU F A Fξ barL z₀ ξ k =
      vrafScale barL k •
        (vrafV A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ ξ k -
          F (vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ ξ k)) := rfl

/-- Pointwise evaluation formula for `vrafU`. -/
@[simp, grind =]
theorem vrafU_apply (F : H → H) (A : H → Set H) (Fξ : Ξ → H → H) (barL : ℝ) (z₀ : H)
    (ξ : ℕ → Ξ) (k : ℕ) :
    vrafU F A Fξ barL z₀ ξ k =
      vrafScale barL k •
        (vrafV A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ ξ k -
          F (vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ ξ k)) := rfl

/-- Auxiliary scaled inclusion element $p_k = T_{k-1} (F(z_k) + h_k)$ for $k \ge 1$ (defaulting
to `0` at $k = 0$) under the VRAF schedule. -/
noncomputable def vrafP (F : H → H) (A : H → Set H) (Fξ : Ξ → H → H) (barL : ℝ) (z₀ : H)
    (ξ : ℕ → Ξ) : ℕ → H
  | 0 => 0
  | k + 1 =>
    vrafScale barL k •
      (F (vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ ξ (k + 1)) +
        vrafH A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ ξ (k + 1))

/-- Stepwise definitional equation for `vrafP`. -/
theorem vrafP_def (F : H → H) (A : H → Set H) (Fξ : Ξ → H → H) (barL : ℝ) (z₀ : H)
    (ξ : ℕ → Ξ) : ∀ k : ℕ,
      vrafP F A Fξ barL z₀ ξ k =
        match k with
        | 0 => 0
        | m + 1 =>
          vrafScale barL m •
            (F (vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ ξ (m + 1)) +
              vrafH A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ ξ (m + 1))
  | 0 => rfl
  | _ + 1 => rfl

/-- Totalized-value guard: `vrafP ... 0 = 0`. -/
@[simp, grind =]
theorem vrafP_zero (F : H → H) (A : H → Set H) (Fξ : Ξ → H → H) (barL : ℝ) (z₀ : H)
    (ξ : ℕ → Ξ) : vrafP F A Fξ barL z₀ ξ 0 = 0 := rfl

/-- Successor formula for `vrafP`. -/
@[simp, grind =]
theorem vrafP_succ (F : H → H) (A : H → Set H) (Fξ : Ξ → H → H) (barL : ℝ) (z₀ : H)
    (ξ : ℕ → Ξ) (k : ℕ) :
    vrafP F A Fξ barL z₀ ξ (k + 1) =
      vrafScale barL k •
        (F (vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ ξ (k + 1)) +
          vrafH A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ ξ (k + 1)) := rfl

end AlgorithmDefs

section CertificateHilbert

variable {Ξ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Inclusion membership $h_{k+1} \in A(z_{k+1})$ when $A$ is maximally monotone and
$\alpha_k > 0$. -/
theorem vrafH_succ_mem {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (Fξ : Ξ → H → H) (α β γ : ℕ → ℝ) (z₀ : H) (ξ : ℕ → Ξ) {k : ℕ} (hα : 0 < α k) :
    vrafH A Fξ α β γ z₀ ξ (k + 1) ∈ A (vrafZ A Fξ α β γ z₀ ξ (k + 1)) := by
  rw [vrafH_succ, vrafZ_succ]
  exact hA.sub_resolvent_mem hα _

/-- Inclusion membership $h_k \in A(z_k)$ for $k \ge 1$ when $A$ is maximally monotone and
$\alpha_{k-1} > 0$. -/
theorem vrafH_mem_of_pos {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (Fξ : Ξ → H → H) (α β γ : ℕ → ℝ) (z₀ : H) (ξ : ℕ → Ξ) {k : ℕ} (hk : 1 ≤ k)
    (hα : 0 < α (k - 1)) :
    vrafH A Fξ α β γ z₀ ξ k ∈ A (vrafZ A Fξ α β γ z₀ ξ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa only [Nat.add_sub_cancel] using vrafH_succ_mem hA Fξ α β γ z₀ ξ hα

end CertificateHilbert

section PotentialDef

/-- VRAF Lyapunov potential
$V_k = \frac{1}{2}\mathbb{E}\|z_k - z_0 + u_k + p_k\|^2 + \frac{1}{2}\mathbb{E}\|u_k -
(z_0 - z_\star)\|^2$. -/
noncomputable def vrafPotential {Ω Ξ H : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [NormedAddCommGroup H] [Module ℝ H] (F : H → H) (A : H → Set H) (Fξ : Ξ → H → H)
    (barL : ℝ) (z₀ zStar : H) (ξ : ℕ → Ω → Ξ) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∫ ω, ‖vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) k -
      z₀ + vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) k +
      vrafP F A Fξ barL z₀ (fun j ↦ ξ j ω) k‖ ^ 2 ∂P +
    (1 / 2 : ℝ) * ∫ ω, ‖vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) k - (z₀ - zStar)‖ ^ 2 ∂P

/-- Definitional unfolding of `vrafPotential`. -/
theorem vrafPotential_def {Ω Ξ H : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [NormedAddCommGroup H] [Module ℝ H] (F : H → H) (A : H → Set H) (Fξ : Ξ → H → H)
    (barL : ℝ) (z₀ zStar : H) (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    vrafPotential P F A Fξ barL z₀ zStar ξ k =
      (1 / 2 : ℝ) * ∫ ω, ‖vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀
          (fun j ↦ ξ j ω) k - z₀ + vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) k +
          vrafP F A Fξ barL z₀ (fun j ↦ ξ j ω) k‖ ^ 2 ∂P +
        (1 / 2 : ℝ) * ∫ ω, ‖vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) k - (z₀ - zStar)‖ ^ 2 ∂P :=
  rfl

/-- Nonnegativity of `vrafPotential`. -/
theorem vrafPotential_nonneg {Ω Ξ H : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [NormedAddCommGroup H] [Module ℝ H] (F : H → H) (A : H → Set H) (Fξ : Ξ → H → H)
    (barL : ℝ) (z₀ zStar : H) (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    0 ≤ vrafPotential P F A Fξ barL z₀ zStar ξ k := by
  rw [vrafPotential_def]
  exact add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))

end PotentialDef

/-! ### 2. Stochastic Sample Sequences, Measurability, $L^2$, and Centering -/

section MeasurabilityAndL2

/-- An i.i.d. stochastic sample sequence $\xi : \mathbb{N} \to \Omega \to \Xi$ with common
marginal law $P_\xi$. -/
def IsVRAFSampleSeq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (Pξ : Measure Ξ) (ξ : ℕ → Ω → Ξ) : Prop :=
  (∀ k, Measurable (ξ k)) ∧ (∀ k, P.map (ξ k) = Pξ) ∧ iIndepFun ξ P

/-- Definitional unfolding of `IsVRAFSampleSeq`. -/
theorem isVRAFSampleSeq_def {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (Pξ : Measure Ξ) (ξ : ℕ → Ω → Ξ) :
    IsVRAFSampleSeq P Pξ ξ ↔
      (∀ k, Measurable (ξ k)) ∧ (∀ k, P.map (ξ k) = Pξ) ∧ iIndepFun ξ P := Iff.rfl

/-- Unfolding characterization of `IsVRAFSampleSeq`. -/
@[simp, grind =]
theorem isVRAFSampleSeq_iff {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Pξ : Measure Ξ} {ξ : ℕ → Ω → Ξ} :
    IsVRAFSampleSeq P Pξ ξ ↔
      (∀ k, Measurable (ξ k)) ∧ (∀ k, P.map (ξ k) = Pξ) ∧ iIndepFun ξ P := Iff.rfl

private lemma stronglyMeasurable_vrafState_pair {Ω Ξ H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {Fξ : Ξ → H → H} (hFξ : IsSeparablyJointlyStronglyMeasurable Fξ)
    (α β γ : ℕ → ℝ) (hα : ∀ k, 0 < α k) (z₀ : H)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k)) (k : ℕ) :
    StronglyMeasurable[prefixFiltration ξ hξ (k + 1)]
        (fun ω ↦ vrafZ A Fξ α β γ z₀ (fun j ↦ ξ j ω) k) ∧
      StronglyMeasurable[prefixFiltration ξ hξ (k + 1)]
        (fun ω ↦ vrafV A Fξ α β γ z₀ (fun j ↦ ξ j ω) k) := by
  let ℱ := prefixFiltration ξ hξ
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [vrafZ_zero]; exact stronglyMeasurable_const
    · simp only [vrafV_zero]
      exact stronglyMeasurable_eval_oracle hFξ (measurable_prefixFiltration_succ ξ hξ 0)
        stronglyMeasurable_const
  | succ k ih =>
    have hres_cont : Continuous (MonotoneOperator.resolvent A (α k)) :=
      (hA.isFirmlyNonexpansive_resolvent (hα k)).lipschitzWith_one.continuous
    have hzk1_k1 : StronglyMeasurable[ℱ (k + 1)]
        (fun ω ↦ vrafZ A Fξ α β γ z₀ (fun j ↦ ξ j ω) (k + 1)) := by
      simp only [vrafZ_succ]
      exact hres_cont.comp_stronglyMeasurable
        (((ih.1.const_smul (1 - β k)).add stronglyMeasurable_const).sub
          (ih.2.const_smul (α k)))
    have hle : ℱ (k + 1) ≤ ℱ (k + 2) := ℱ.mono (Nat.le_succ (k + 1))
    have hzk_k2 := ih.1.mono hle
    have hvk_k2 := ih.2.mono hle
    have hzk1_k2 := hzk1_k1.mono hle
    refine ⟨hzk1_k2, ?_⟩
    simp only [vrafV_succ]
    have hξk1 : Measurable[ℱ (k + 2)] (ξ (k + 1)) :=
      measurable_prefixFiltration_succ ξ hξ (k + 1)
    have h1 := stronglyMeasurable_eval_oracle hFξ hξk1 hzk1_k2
    have h0 := stronglyMeasurable_eval_oracle hFξ hξk1 hzk_k2
    exact h1.add ((hvk_k2.sub h0).const_smul (1 - γ (k + 1)))

/-- The iterate $z_k$ is strongly measurable with respect to `prefixFiltration ξ hξ (k + 1)`. -/
theorem stronglyMeasurable_vrafZ {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {Fξ : Ξ → H → H} (hFξ : IsSeparablyJointlyStronglyMeasurable Fξ)
    (α β γ : ℕ → ℝ) (hα : ∀ k, 0 < α k) (z₀ : H)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k)) (k : ℕ) :
    StronglyMeasurable[prefixFiltration ξ hξ (k + 1)]
      (fun ω ↦ vrafZ A Fξ α β γ z₀ (fun j ↦ ξ j ω) k) :=
  (stronglyMeasurable_vrafState_pair hA hFξ α β γ hα z₀ hξ k).1

/-- One-step-ahead adaptedness: $z_{k+1}$ is already strongly measurable with respect to
`prefixFiltration ξ hξ (k + 1)` (depending only on $\xi_0, \ldots, \xi_k$). -/
theorem stronglyMeasurable_vrafZ_succ {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {Fξ : Ξ → H → H} (hFξ : IsSeparablyJointlyStronglyMeasurable Fξ)
    (α β γ : ℕ → ℝ) (hα : ∀ k, 0 < α k) (z₀ : H)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k)) (k : ℕ) :
    StronglyMeasurable[prefixFiltration ξ hξ (k + 1)]
      (fun ω ↦ vrafZ A Fξ α β γ z₀ (fun j ↦ ξ j ω) (k + 1)) := by
  have hres_cont : Continuous (MonotoneOperator.resolvent A (α k)) :=
    (hA.isFirmlyNonexpansive_resolvent (hα k)).lipschitzWith_one.continuous
  simp only [vrafZ_succ]
  have hp := stronglyMeasurable_vrafState_pair hA hFξ α β γ hα z₀ hξ k
  exact hres_cont.comp_stronglyMeasurable
    (((hp.1.const_smul (1 - β k)).add stronglyMeasurable_const).sub (hp.2.const_smul (α k)))

/-- The estimator $v_k$ is strongly measurable with respect to `prefixFiltration ξ hξ (k + 1)`. -/
theorem stronglyMeasurable_vrafV {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {Fξ : Ξ → H → H} (hFξ : IsSeparablyJointlyStronglyMeasurable Fξ)
    (α β γ : ℕ → ℝ) (hα : ∀ k, 0 < α k) (z₀ : H)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k)) (k : ℕ) :
    StronglyMeasurable[prefixFiltration ξ hξ (k + 1)]
      (fun ω ↦ vrafV A Fξ α β γ z₀ (fun j ↦ ξ j ω) k) :=
  (stronglyMeasurable_vrafState_pair hA hFξ α β γ hα z₀ hξ k).2

/-- Composition of an $L^2$ process with an $L$-Lipschitz continuous map remains in $L^2$. -/
theorem memLp_comp_lipschitz {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup H] {F : H → H} {L : ℝ}
    (hF_cont : Continuous F) (hF_lip : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    {Z : Ω → H} (hZ_sm : StronglyMeasurable Z) (hZ_lp : MemLp Z 2 P) :
    MemLp (fun ω ↦ F (Z ω)) 2 P := by
  have hsub_sm : StronglyMeasurable (fun ω ↦ F (Z ω) - F 0) :=
    (hF_cont.comp_stronglyMeasurable hZ_sm).sub stronglyMeasurable_const
  have hsub_lp : MemLp (fun ω ↦ F (Z ω) - F 0) 2 P := by
    refine hZ_lp.of_le_mul (c := L) hsub_sm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have h1 := hF_lip (Z ω) 0
    rwa [sub_zero] at h1
  have heq : (fun ω ↦ F (Z ω)) = fun ω ↦ F 0 + (F (Z ω) - F 0) := by ext ω; abel
  rw [heq]
  exact (memLp_const (F 0)).add hsub_lp

private lemma memLp_vrafState_pair {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    (α β γ : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    {ξ : ℕ → Ω → Ξ} (hsamp : IsVRAFSampleSeq P Pξ ξ) (k : ℕ) :
    MemLp (fun ω ↦ vrafZ A Fξ α β γ z₀ (fun j ↦ ξ j ω) k) 2 P ∧
      MemLp (fun ω ↦ vrafV A Fξ α β γ z₀ (fun j ↦ ξ j ω) k) 2 P := by
  obtain ⟨hξ_meas, hξ_law, hξ_indep⟩ := isVRAFSampleSeq_iff.mp hsamp
  have hF_cont : Continuous F := hprob.continuous_F
  have hA : MonotoneOperator.IsMaximalMonotone A := hprob.2.2.2.2.1
  let ℱ := prefixFiltration ξ hξ_meas
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [vrafZ_zero]; exact memLp_const z₀
    · have heq : (fun ω ↦ vrafV A Fξ α β γ z₀ (fun j ↦ ξ j ω) 0) =
          fun ω ↦ F z₀ + oracleNoise F Fξ (ξ 0 ω) z₀ := by
        ext ω; rw [vrafV_zero, oracle_eq_add_oracleNoise F Fξ]
      rw [heq]
      refine (memLp_const (F z₀)).add ?_
      have hind0 : Indep ⊥ (MeasurableSpace.comap (ξ 0) inferInstance) P := by
        simpa only [prefixFiltration_zero] using hξ_indep.indep_prefixFiltration hξ_meas 0
      exact memLp_oracleNoise_comp bot_le hF_cont hor (hξ_meas 0) (hξ_law 0) hind0
        stronglyMeasurable_const
  | succ k ih =>
    have hzk_sm := stronglyMeasurable_vrafZ hA hor.2.1 α β γ hα z₀ hξ_meas k
    have hzk1_sm := stronglyMeasurable_vrafZ_succ hA hor.2.1 α β γ hα z₀ hξ_meas k
    let y : Ω → H := fun ω ↦ (1 - β k) • vrafZ A Fξ α β γ z₀ (fun j ↦ ξ j ω) k +
      β k • z₀ - α k • vrafV A Fξ α β γ z₀ (fun j ↦ ξ j ω) k
    have hy_lp : MemLp y 2 P :=
      ((ih.1.const_smul (1 - β k)).add (memLp_const (β k • z₀))).sub (ih.2.const_smul (α k))
    have hres_lip : LipschitzWith 1 (MonotoneOperator.resolvent A (α k)) :=
      (hA.isFirmlyNonexpansive_resolvent (hα k)).lipschitzWith_one
    have hzk1_lp : MemLp (fun ω ↦ vrafZ A Fξ α β γ z₀ (fun j ↦ ξ j ω) (k + 1)) 2 P := by
      let c₀ : H := MonotoneOperator.resolvent A (α k) 0
      have hsub_sm : StronglyMeasurable
          (fun ω ↦ vrafZ A Fξ α β γ z₀ (fun j ↦ ξ j ω) (k + 1) - c₀) :=
        (hzk1_sm.mono (ℱ.le (k + 1))).sub stronglyMeasurable_const
      have hsub_lp : MemLp (fun ω ↦ vrafZ A Fξ α β γ z₀ (fun j ↦ ξ j ω) (k + 1) - c₀) 2 P := by
        refine hy_lp.of_le_mul (c := 1) hsub_sm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
        have hdist := hres_lip.dist_le_mul (y ω) 0
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, sub_zero] at hdist
        rw [vrafZ_succ]
        simpa only [one_mul] using hdist
      have heq : (fun ω ↦ vrafZ A Fξ α β γ z₀ (fun j ↦ ξ j ω) (k + 1)) =
          fun ω ↦ c₀ + (vrafZ A Fξ α β γ z₀ (fun j ↦ ξ j ω) (k + 1) - c₀) := by ext ω; abel
      rw [heq]
      exact (memLp_const c₀).add hsub_lp
    refine ⟨hzk1_lp, ?_⟩
    have hm_le := ℱ.le (k + 1)
    have hind := hξ_indep.indep_prefixFiltration hξ_meas (k + 1)
    have hFzk_lp := memLp_comp_lipschitz hF_cont hprob.norm_sub_le (hzk_sm.mono hm_le) ih.1
    have hFzk1_lp := memLp_comp_lipschitz hF_cont hprob.norm_sub_le (hzk1_sm.mono hm_le) hzk1_lp
    have hδ0_lp := memLp_oracleNoise_comp hm_le hF_cont hor (hξ_meas (k + 1))
      (hξ_law (k + 1)) hind hzk_sm
    have hδ1_lp := memLp_oracleNoise_comp hm_le hF_cont hor (hξ_meas (k + 1))
      (hξ_law (k + 1)) hind hzk1_sm
    have hFξ0_lp : MemLp (fun ω ↦ Fξ (ξ (k + 1) ω)
        (vrafZ A Fξ α β γ z₀ (fun j ↦ ξ j ω) k)) 2 P := by
      have heq : (fun ω ↦ Fξ (ξ (k + 1) ω) (vrafZ A Fξ α β γ z₀ (fun j ↦ ξ j ω) k)) =
          fun ω ↦ F (vrafZ A Fξ α β γ z₀ (fun j ↦ ξ j ω) k) +
            oracleNoise F Fξ (ξ (k + 1) ω) (vrafZ A Fξ α β γ z₀ (fun j ↦ ξ j ω) k) := by
        ext ω; exact oracle_eq_add_oracleNoise F Fξ _ _
      rw [heq]; exact hFzk_lp.add hδ0_lp
    have hFξ1_lp : MemLp (fun ω ↦ Fξ (ξ (k + 1) ω)
        (vrafZ A Fξ α β γ z₀ (fun j ↦ ξ j ω) (k + 1))) 2 P := by
      have heq : (fun ω ↦ Fξ (ξ (k + 1) ω) (vrafZ A Fξ α β γ z₀ (fun j ↦ ξ j ω) (k + 1))) =
          fun ω ↦ F (vrafZ A Fξ α β γ z₀ (fun j ↦ ξ j ω) (k + 1)) +
            oracleNoise F Fξ (ξ (k + 1) ω) (vrafZ A Fξ α β γ z₀ (fun j ↦ ξ j ω) (k + 1)) := by
        ext ω; exact oracle_eq_add_oracleNoise F Fξ _ _
      rw [heq]; exact hFzk1_lp.add hδ1_lp
    simp only [vrafV_succ]
    exact hFξ1_lp.add ((ih.2.sub hFξ0_lp).const_smul (1 - γ (k + 1)))

/-- $L^2(P)$ integrability of $z_k$. -/
theorem memLp_vrafZ {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    (α β γ : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    {ξ : ℕ → Ω → Ξ} (hsamp : IsVRAFSampleSeq P Pξ ξ) (k : ℕ) :
    MemLp (fun ω ↦ vrafZ A Fξ α β γ z₀ (fun j ↦ ξ j ω) k) 2 P :=
  (memLp_vrafState_pair hprob hor α β γ hα hsamp k).1

/-- $L^2(P)$ integrability of $v_k$. -/
theorem memLp_vrafV {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    (α β γ : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    {ξ : ℕ → Ω → Ξ} (hsamp : IsVRAFSampleSeq P Pξ ξ) (k : ℕ) :
    MemLp (fun ω ↦ vrafV A Fξ α β γ z₀ (fun j ↦ ξ j ω) k) 2 P :=
  (memLp_vrafState_pair hprob hor α β γ hα hsamp k).2

/-- Adaptedness of `vrafH ... (k + 1)` to `prefixFiltration ξ hξ (k + 1)`. -/
theorem stronglyMeasurable_vrafH_succ {Ω Ξ H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {Fξ : Ξ → H → H} (hFξ : IsSeparablyJointlyStronglyMeasurable Fξ)
    (α β γ : ℕ → ℝ) (hα : ∀ k, 0 < α k) (z₀ : H)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k)) (k : ℕ) :
    StronglyMeasurable[prefixFiltration ξ hξ (k + 1)]
      (fun ω ↦ vrafH A Fξ α β γ z₀ (fun j ↦ ξ j ω) (k + 1)) := by
  simp only [vrafH_succ]
  have hzk := stronglyMeasurable_vrafZ hA hFξ α β γ hα z₀ hξ k
  have hvk := stronglyMeasurable_vrafV hA hFξ α β γ hα z₀ hξ k
  have hzk1 := stronglyMeasurable_vrafZ_succ hA hFξ α β γ hα z₀ hξ k
  exact ((((hzk.const_smul (1 - β k)).add stronglyMeasurable_const).sub
    (hvk.const_smul (α k))).sub hzk1).const_smul (α k)⁻¹

/-- $L^2(P)$ integrability of `vrafH`. -/
theorem memLp_vrafH {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    (α β γ : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    {ξ : ℕ → Ω → Ξ} (hsamp : IsVRAFSampleSeq P Pξ ξ) (k : ℕ) :
    MemLp (fun ω ↦ vrafH A Fξ α β γ z₀ (fun j ↦ ξ j ω) k) 2 P := by
  cases k with
  | zero => simp only [vrafH_zero]; exact MemLp.zero
  | succ m =>
    simp only [vrafH_succ]
    have hzm := memLp_vrafZ hprob hor α β γ hα hsamp m
    have hvm := memLp_vrafV hprob hor α β γ hα hsamp m
    have hzm1 := memLp_vrafZ hprob hor α β γ hα hsamp (m + 1)
    exact ((((hzm.const_smul (1 - β m)).add (memLp_const (β m • z₀))).sub
      (hvm.const_smul (α m))).sub hzm1).const_smul (α m)⁻¹

/-- Adaptedness of `vrafU ... k` to `prefixFiltration ξ hξ (k + 1)`. -/
theorem stronglyMeasurable_vrafU {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} (hF : Continuous F) {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {Fξ : Ξ → H → H} (hFξ : IsSeparablyJointlyStronglyMeasurable Fξ)
    {barL : ℝ} (hbarL : 0 < barL) (z₀ : H)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k)) (k : ℕ) :
    StronglyMeasurable[prefixFiltration ξ hξ (k + 1)]
      (fun ω ↦ vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) k) := by
  simp only [vrafU_apply]
  have hzk := stronglyMeasurable_vrafZ hA hFξ (vrafAlpha barL) vrafBeta vrafGamma
    (vrafAlpha_pos hbarL) z₀ hξ k
  have hvk := stronglyMeasurable_vrafV hA hFξ (vrafAlpha barL) vrafBeta vrafGamma
    (vrafAlpha_pos hbarL) z₀ hξ k
  exact (hvk.sub (hF.comp_stronglyMeasurable hzk)).const_smul (vrafScale barL k)

/-- $L^2(P)$ integrability of `vrafU`. -/
theorem memLp_vrafU {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {barL : ℝ} (hbarL : 0 < barL)
    {ξ : ℕ → Ω → Ξ} (hsamp : IsVRAFSampleSeq P Pξ ξ) (k : ℕ) :
    MemLp (fun ω ↦ vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) k) 2 P := by
  obtain ⟨hξ_meas, -, -⟩ := isVRAFSampleSeq_iff.mp hsamp
  have hzk_sm := (stronglyMeasurable_vrafZ hprob.2.2.2.2.1 hor.2.1 (vrafAlpha barL) vrafBeta
    vrafGamma (vrafAlpha_pos hbarL) z₀ hξ_meas k).mono ((prefixFiltration ξ hξ_meas).le (k + 1))
  have hzk_lp := memLp_vrafZ hprob hor (vrafAlpha barL) vrafBeta vrafGamma
    (vrafAlpha_pos hbarL) hsamp k
  have hvk_lp := memLp_vrafV hprob hor (vrafAlpha barL) vrafBeta vrafGamma
    (vrafAlpha_pos hbarL) hsamp k
  have hFzk_lp := memLp_comp_lipschitz hprob.continuous_F hprob.norm_sub_le hzk_sm hzk_lp
  simp only [vrafU_apply]
  exact (hvk_lp.sub hFzk_lp).const_smul (vrafScale barL k)

/-- Adaptedness of `vrafP ... (k + 1)` to `prefixFiltration ξ hξ (k + 1)`. -/
theorem stronglyMeasurable_vrafP_succ {Ω Ξ H : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} (hF : Continuous F) {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {Fξ : Ξ → H → H} (hFξ : IsSeparablyJointlyStronglyMeasurable Fξ)
    {barL : ℝ} (hbarL : 0 < barL) (z₀ : H)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ k, Measurable (ξ k)) (k : ℕ) :
    StronglyMeasurable[prefixFiltration ξ hξ (k + 1)]
      (fun ω ↦ vrafP F A Fξ barL z₀ (fun j ↦ ξ j ω) (k + 1)) := by
  simp only [vrafP_succ]
  have hzk1 := stronglyMeasurable_vrafZ_succ hA hFξ (vrafAlpha barL) vrafBeta vrafGamma
    (vrafAlpha_pos hbarL) z₀ hξ k
  have hhk1 := stronglyMeasurable_vrafH_succ hA hFξ (vrafAlpha barL) vrafBeta vrafGamma
    (vrafAlpha_pos hbarL) z₀ hξ k
  exact ((hF.comp_stronglyMeasurable hzk1).add hhk1).const_smul (vrafScale barL k)

/-- $L^2(P)$ integrability of `vrafP`. -/
theorem memLp_vrafP {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {barL : ℝ} (hbarL : 0 < barL)
    {ξ : ℕ → Ω → Ξ} (hsamp : IsVRAFSampleSeq P Pξ ξ) (k : ℕ) :
    MemLp (fun ω ↦ vrafP F A Fξ barL z₀ (fun j ↦ ξ j ω) k) 2 P := by
  cases k with
  | zero => simp only [vrafP_zero]; exact MemLp.zero
  | succ m =>
    obtain ⟨hξ_meas, -, -⟩ := isVRAFSampleSeq_iff.mp hsamp
    have hzm1_sm := (stronglyMeasurable_vrafZ hprob.2.2.2.2.1 hor.2.1 (vrafAlpha barL) vrafBeta
      vrafGamma (vrafAlpha_pos hbarL) z₀ hξ_meas (m + 1)).mono
      ((prefixFiltration ξ hξ_meas).le (m + 2))
    have hzm1_lp := memLp_vrafZ hprob hor (vrafAlpha barL) vrafBeta vrafGamma
      (vrafAlpha_pos hbarL) hsamp (m + 1)
    have hhm1_lp := memLp_vrafH hprob hor (vrafAlpha barL) vrafBeta vrafGamma
      (vrafAlpha_pos hbarL) hsamp (m + 1)
    have hFzm1_lp := memLp_comp_lipschitz hprob.continuous_F hprob.norm_sub_le
      hzm1_sm hzm1_lp
    simp only [vrafP_succ]
    exact (hFzm1_lp.add hhm1_lp).const_smul (vrafScale barL m)

/-- Measurability of `ω ↦ edistResidual F A (Z ω)` for any strongly measurable `Z : Ω → H` on an
arbitrary real Hilbert space (requiring neither `[MeasurableSpace H]` nor separability of `H`). -/
theorem measurable_edistResidual_comp {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} (hF : Continuous F)
    (hA : MonotoneOperator.IsMaximalMonotone A) {Z : Ω → H} (hZ : StronglyMeasurable Z) :
    Measurable (fun ω ↦ edistResidual F A (Z ω)) := by
  have heq : (fun ω ↦ edistResidual F A (Z ω)) = fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal
      ‖(n + 1 : ℝ) • (Z ω - MonotoneOperator.resolvent A (n + 1 : ℝ)⁻¹
        (Z ω - (n + 1 : ℝ)⁻¹ • F (Z ω)))‖ :=
    funext fun ω ↦ edistResidual_eq_iSup_yosidaApprox hA (Z ω)
  rw [heq]
  refine Measurable.iSup fun n ↦ ?_
  have hγ : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have hres_cont : Continuous (MonotoneOperator.resolvent A (n + 1 : ℝ)⁻¹) :=
    (hA.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one.continuous
  have hterm_cont : Continuous (fun z : H ↦ ENNReal.ofReal
      ‖(n + 1 : ℝ) • (z - MonotoneOperator.resolvent A (n + 1 : ℝ)⁻¹
        (z - (n + 1 : ℝ)⁻¹ • F z))‖) :=
    ENNReal.continuous_ofReal.comp
      (((continuous_const_smul (n + 1 : ℝ)).comp
        (continuous_id.sub (hres_cont.comp
          (continuous_id.sub ((continuous_const_smul _).comp hF))))).norm)
  exact (hterm_cont.comp_stronglyMeasurable hZ).measurable

/-- Measurability of `ω ↦ residual F A (Z ω)` without `[MeasurableSpace H]`. -/
theorem measurable_residual_comp {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} (hF : Continuous F)
    (hA : MonotoneOperator.IsMaximalMonotone A) {Z : Ω → H} (hZ : StronglyMeasurable Z) :
    Measurable (fun ω ↦ residual F A (Z ω)) :=
  (measurable_edistResidual_comp hF hA hZ).ennreal_toReal

/-- Strong measurability of `ω ↦ residual F A (Z ω)` without `[MeasurableSpace H]`. -/
theorem stronglyMeasurable_residual_comp {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} (hF : Continuous F)
    (hA : MonotoneOperator.IsMaximalMonotone A) {Z : Ω → H} (hZ : StronglyMeasurable Z) :
    StronglyMeasurable (fun ω ↦ residual F A (Z ω)) :=
  (measurable_residual_comp hF hA hZ).stronglyMeasurable

/-- Integrability of `‖f ·‖ ^ 2` for `f ∈ L^2(P)`. -/
theorem integrable_norm_sq_of_memLp {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup H] {f : Ω → H} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

/-- Integrability of `⟪f ·, g ·⟫_ℝ` for `f, g ∈ L^2(P)`. -/
theorem integrable_inner_of_memLp {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g : Ω → H}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P := by
  refine (L2.integrable_inner (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hω₁ hω₂
  simp only [hω₁, hω₂]

/-- Integrability of $\mathcal{R}(z_k)^2$ for $k \ge 1$ under the VRAF schedule. -/
theorem integrable_residual_sq_vrafZ {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {barL : ℝ} (hbarL : 0 < barL)
    {ξ : ℕ → Ω → Ξ} (hsamp : IsVRAFSampleSeq P Pξ ξ) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ residual F A
      (vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) k) ^ 2) P := by
  obtain ⟨hξ_meas, -, -⟩ := isVRAFSampleSeq_iff.mp hsamp
  have hA := hprob.2.2.2.2.1
  have hzk_sm := (stronglyMeasurable_vrafZ hA hor.2.1 (vrafAlpha barL) vrafBeta vrafGamma
    (vrafAlpha_pos hbarL) z₀ hξ_meas k).mono ((prefixFiltration ξ hξ_meas).le (k + 1))
  have hres_sm : StronglyMeasurable (fun ω ↦ residual F A
      (vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) k)) :=
    stronglyMeasurable_residual_comp hprob.continuous_F hA hzk_sm
  have hzk_lp := memLp_vrafZ hprob hor (vrafAlpha barL) vrafBeta vrafGamma
    (vrafAlpha_pos hbarL) hsamp k
  have hhk_lp := memLp_vrafH hprob hor (vrafAlpha barL) vrafBeta vrafGamma
    (vrafAlpha_pos hbarL) hsamp k
  have hFzk_lp := memLp_comp_lipschitz hprob.continuous_F hprob.norm_sub_le hzk_sm hzk_lp
  have hsum_int : Integrable (fun ω ↦ ‖F (vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀
      (fun j ↦ ξ j ω) k) +
      vrafH A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) k‖ ^ 2) P :=
    integrable_norm_sq_of_memLp (hFzk_lp.add hhk_lp)
  refine hsum_int.mono' (hres_sm.pow 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have hmem := vrafH_mem_of_pos hA Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) hk
    (vrafAlpha_pos hbarL (k - 1))
  have hres_le := residual_sq_le_norm_add_sq_of_mem (F := F) hmem
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hres_le

/-- Conditional unbiasedness of the two-point variance-reduced noise increment. -/
theorem condExp_noiseStep_ae_eq_zero {Ω Ξ H : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [mΞ : MeasurableSpace Ξ]
    {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (hm : m ≤ mΩ)
    {F : H → H} {Fξ : Ξ → H → H} {σ : ℝ} (hF : Continuous F)
    (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ) {ξ' : Ω → Ξ} (hξ' : Measurable ξ')
    (hlaw : P.map ξ' = Pξ) (hindep : Indep m (MeasurableSpace.comap ξ' mΞ) P)
    {Z Z' : Ω → H} (hZ : StronglyMeasurable[m] Z) (hZ' : StronglyMeasurable[m] Z')
    (c₁ c₂ : ℝ) :
    P[fun ω ↦ c₁ • (oracleNoise F Fξ (ξ' ω) (Z' ω) - oracleNoise F Fξ (ξ' ω) (Z ω)) +
      c₂ • oracleNoise F Fξ (ξ' ω) (Z' ω) | m] =ᵐ[P] 0 := by
  let δ₀ : Ω → H := fun ω ↦ oracleNoise F Fξ (ξ' ω) (Z ω)
  let δ₁ : Ω → H := fun ω ↦ oracleNoise F Fξ (ξ' ω) (Z' ω)
  have h0_int := (memLp_oracleNoise_comp hm hF hor hξ' hlaw hindep hZ).integrable one_le_two
  have h1_int := (memLp_oracleNoise_comp hm hF hor hξ' hlaw hindep hZ').integrable one_le_two
  have hce0 := condExp_oracleNoise_comp_ae_eq_zero hm hF hor hξ' hlaw hindep hZ
  have hce1 := condExp_oracleNoise_comp_ae_eq_zero hm hF hor hξ' hlaw hindep hZ'
  have hadd := condExp_add ((h1_int.sub h0_int).smul c₁) (h1_int.smul c₂) m
  have hsmul1 : P[c₁ • (δ₁ - δ₀) | m] =ᵐ[P] c₁ • P[δ₁ - δ₀ | m] := condExp_smul c₁ _ m
  have hsmul2 : P[c₂ • δ₁ | m] =ᵐ[P] c₂ • P[δ₁ | m] := condExp_smul c₂ _ m
  have hsub := condExp_sub h1_int h0_int m
  filter_upwards [hadd, hsmul1, hsmul2, hsub, hce0, hce1] with ω ha hs1 hs2 hsb h0 h1
  change P[c₁ • (δ₁ - δ₀) + c₂ • δ₁ | m] ω = 0
  rw [ha, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, hsb, Pi.sub_apply]
  simp only [Pi.zero_apply] at h0 h1
  rw [h0, h1, sub_zero, smul_zero, smul_zero, add_zero]

/-- One-step recursion $u_{k+1} = q_k u_k + \omega_{k+1}$ for the scaled estimator error. -/
theorem vrafU_succ_eq {Ω Ξ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : H → H) (A : H → Set H) (Fξ : Ξ → H → H) (barL : ℝ) (z₀ : H) (ξ : ℕ → Ω → Ξ)
    (k : ℕ) (ω : Ω) :
    let q := (2 * ((k : ℝ) + 3) - 1) / (2 * ((k : ℝ) + 3))
    let Tk := vrafScale barL k
    let Tk1 := vrafScale barL (k + 1)
    let zk := vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) k
    let zk1 := vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) (k + 1)
    vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) (k + 1) =
      q • vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) k +
        ((q * Tk) • (oracleNoise F Fξ (ξ (k + 1) ω) zk1 - oracleNoise F Fξ (ξ (k + 1) ω) zk) +
          (Tk1 - q * Tk) • oracleNoise F Fξ (ξ (k + 1) ω) zk1) := by
  dsimp only
  have hsched := one_sub_vrafGamma_mul_vrafScale_succ barL k
  have hsched' : vrafScale barL (k + 1) * (1 - vrafGamma (k + 1)) =
      ((2 * ((k : ℝ) + 3) - 1) / (2 * ((k : ℝ) + 3))) * vrafScale barL k := by
    rw [mul_comm, hsched]
  rw [vrafU_apply, vrafU_apply, vrafV_succ, oracleNoise_apply, oracleNoise_apply]
  set q : ℝ := (2 * ((k : ℝ) + 3) - 1) / (2 * ((k : ℝ) + 3))
  set Tk : ℝ := vrafScale barL k
  set Tk1 : ℝ := vrafScale barL (k + 1)
  set zk := vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) k
  set vk := vrafV A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) k
  set zk1 := vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) (k + 1)
  rw [show Tk1 = q * Tk + (Tk1 - q * Tk) by ring]
  simp only [smul_add, smul_sub, smul_smul]
  rw [show (q * Tk + (Tk1 - q * Tk)) * (1 - vrafGamma (k + 1)) =
      Tk1 * (1 - vrafGamma (k + 1)) by ring, hsched']
  module

/-- Unconditional centering $\mathbb{E}[u_k] = 0$ for all $k \ge 0$. -/
theorem integral_vrafU_eq_zero {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {barL : ℝ} (hbarL : 0 < barL)
    {ξ : ℕ → Ω → Ξ} (hsamp : IsVRAFSampleSeq P Pξ ξ) (k : ℕ) :
    ∫ ω, vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) k ∂P = 0 := by
  obtain ⟨hξ_meas, hξ_law, hξ_indep⟩ := isVRAFSampleSeq_iff.mp hsamp
  have hF := hprob.continuous_F
  have hA := hprob.2.2.2.2.1
  induction k with
  | zero =>
    have heq : (fun ω ↦ vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) 0) =
        fun ω ↦ vrafScale barL 0 • oracleNoise F Fξ (ξ 0 ω) z₀ := by
      ext ω; simp [vrafU_apply, oracleNoise_apply]
    rw [heq, integral_smul]
    have hind0 : Indep ⊥ (MeasurableSpace.comap (ξ 0) inferInstance) P := by
      simpa only [prefixFiltration_zero] using hξ_indep.indep_prefixFiltration hξ_meas 0
    rw [integral_oracleNoise_comp_eq_zero bot_le hF hor (hξ_meas 0) (hξ_law 0) hind0
      stronglyMeasurable_const, smul_zero]
  | succ k ih =>
    let ℱ := prefixFiltration ξ hξ_meas
    let q : ℝ := (2 * ((k : ℝ) + 3) - 1) / (2 * ((k : ℝ) + 3))
    let Tk : ℝ := vrafScale barL k
    let Tk1 : ℝ := vrafScale barL (k + 1)
    let ωk1 : Ω → H := fun ω ↦
      (q * Tk) • (oracleNoise F Fξ (ξ (k + 1) ω)
          (vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) (k + 1)) -
        oracleNoise F Fξ (ξ (k + 1) ω)
          (vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) k)) +
      (Tk1 - q * Tk) • oracleNoise F Fξ (ξ (k + 1) ω)
        (vrafZ A Fξ (vrafAlpha barL) vrafBeta vrafGamma z₀ (fun j ↦ ξ j ω) (k + 1))
    have heq : (fun ω ↦ vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) (k + 1)) =
        fun ω ↦ q • vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) k + ωk1 ω :=
      funext fun ω ↦ vrafU_succ_eq F A Fξ barL z₀ ξ k ω
    have hzk_sm := stronglyMeasurable_vrafZ hA hor.2.1 (vrafAlpha barL) vrafBeta vrafGamma
      (vrafAlpha_pos hbarL) z₀ hξ_meas k
    have hzk1_sm := stronglyMeasurable_vrafZ_succ hA hor.2.1 (vrafAlpha barL) vrafBeta vrafGamma
      (vrafAlpha_pos hbarL) z₀ hξ_meas k
    have hind := hξ_indep.indep_prefixFiltration hξ_meas (k + 1)
    have hhm := ℱ.le (k + 1)
    have h0_lp := memLp_oracleNoise_comp hhm hF hor (hξ_meas (k + 1)) (hξ_law (k + 1)) hind hzk_sm
    have h1_lp := memLp_oracleNoise_comp hhm hF hor (hξ_meas (k + 1)) (hξ_law (k + 1)) hind hzk1_sm
    have hω_int : Integrable ωk1 P :=
      (((h1_lp.sub h0_lp).const_smul (q * Tk)).add (h1_lp.const_smul (Tk1 - q * Tk))).integrable
        one_le_two
    have hu_int : Integrable (fun ω ↦ q • vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) k) P :=
      ((memLp_vrafU hprob hor hbarL hsamp k).const_smul q).integrable one_le_two
    have hω_ce := condExp_noiseStep_ae_eq_zero hhm hF hor (hξ_meas (k + 1)) (hξ_law (k + 1)) hind
      hzk_sm hzk1_sm (q * Tk) (Tk1 - q * Tk)
    have hω_mean : ∫ ω, ωk1 ω ∂P = 0 := by
      rw [← integral_condExp hhm, integral_congr_ae hω_ce, Pi.zero_def, integral_zero]
    rw [heq, integral_add hu_int hω_int, integral_smul, ih, smul_zero, hω_mean, add_zero]

/-- Orthogonality of $u_k$ against any deterministic vector: $\mathbb{E}\langle u_k, v\rangle = 0$
for all $k \ge 0$. -/
theorem integral_inner_vrafU_eq_zero {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} {z₀ zStar : H} {L D : ℝ}
    (hprob : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    {Fξ : Ξ → H → H} {σ : ℝ} (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ)
    {barL : ℝ} (hbarL : 0 < barL)
    {ξ : ℕ → Ω → Ξ} (hsamp : IsVRAFSampleSeq P Pξ ξ) (k : ℕ) (v : H) :
    ∫ ω, ⟪vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) k, v⟫_ℝ ∂P = 0 := by
  have hu_int : Integrable (fun ω ↦ vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) k) P :=
    (memLp_vrafU hprob hor hbarL hsamp k).integrable one_le_two
  have hcomm : (fun ω ↦ ⟪vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) k, v⟫_ℝ) =
      fun ω ↦ ⟪v, vrafU F A Fξ barL z₀ (fun j ↦ ξ j ω) k⟫_ℝ :=
    funext fun ω ↦ real_inner_comm _ _
  rw [hcomm, integral_inner hu_int v, integral_vrafU_eq_zero hprob hor hbarL hsamp k,
    inner_zero_right]

end MeasurabilityAndL2

/-! ### 3. Shared Conditional Orthogonality and Variance Helpers -/

section OrthogonalityHelpers

/-- Pointwise monotonicity against a solution $z_\star \in \mathrm{zer}(F + A)$. -/
theorem inner_add_sub_zeroSet_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {F : H → H} {A : H → Set H} {zStar : H}
    (hF : IsMonotoneOperator F) (hA : MonotoneOperator.IsSetMonotone A)
    (hzStar : zStar ∈ MonotoneOperator.zeroSet (inclusionOp F A))
    {z h : H} (hh : h ∈ A z) :
    0 ≤ ⟪F z + h, z - zStar⟫_ℝ := by
  rw [mem_zeroSet_inclusionOp_iff] at hzStar
  obtain ⟨hStar, hhStar, hzero⟩ := hzStar
  have h1 : 0 ≤ ⟪F z - F zStar, z - zStar⟫_ℝ := hF z zStar
  have h2 : 0 ≤ ⟪z - zStar, h - hStar⟫_ℝ := hA hh hhStar
  rw [real_inner_comm] at h2
  have heq : F z + h = (F z - F zStar) + (h - hStar) := by
    calc F z + h = (F z - F zStar) + (h - hStar) + (F zStar + hStar) := by abel
      _ = (F z - F zStar) + (h - hStar) := by rw [hzero, add_zero]
  rw [heq, inner_add_left]
  exact add_nonneg h1 h2

/-- Zero cross-expectation $\mathbb{E}\langle A, Y\rangle = 0$ when $A \in L^2$ is
$m$-measurable and $\mathbb{E}[Y \mid m] = 0$. -/
theorem integral_inner_eq_zero_of_condExp_eq_zero {Ω H : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hm : m ≤ mΩ) {A Y : Ω → H} (hA : StronglyMeasurable[m] A)
    (hA_lp : MemLp A 2 P) (hY_lp : MemLp Y 2 P) (hce : P[Y | m] =ᵐ[P] 0) :
    ∫ ω, ⟪A ω, Y ω⟫_ℝ ∂P = 0 := by
  have hL2_eq : ∫ ω, ⟪A ω, Y ω⟫_ℝ ∂P = ⟪hY_lp.toLp Y, hA_lp.toLp A⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hA_lp.coeFn_toLp, hY_lp.coeFn_toLp] with ω hωA hωY
    rw [hωA, hωY, real_inner_comm]
  have hproj : ⟪hY_lp.toLp Y, hA_lp.toLp A⟫_ℝ =
      ⟪(condExpL2 H ℝ hm (hY_lp.toLp Y) : Ω →₂[P] H), hA_lp.toLp A⟫_ℝ := by
    have hAm : AEStronglyMeasurable[m] (hA_lp.toLp A) P :=
      hA.aestronglyMeasurable.congr hA_lp.coeFn_toLp.symm
    exact (inner_condExpL2_eq_inner_fun hm (hY_lp.toLp Y) (hA_lp.toLp A) hAm).symm
  rw [hL2_eq, hproj, L2.inner_def]
  have hzero_ae : (fun ω ↦ ⟪(condExpL2 H ℝ hm (hY_lp.toLp Y) : Ω → H) ω,
      (hA_lp.toLp A : Ω → H) ω⟫_ℝ) =ᵐ[P] 0 := by
    filter_upwards [hY_lp.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm, hce, hA_lp.coeFn_toLp] with
      ω h1 h2 h3
    simp only [Pi.zero_apply] at h2 ⊢
    rw [h1, h2, h3, inner_zero_left]
  simp only [integral_congr_ae hzero_ae, Pi.zero_apply, integral_zero]

/-- Conditional Pythagorean identity $\mathbb{E}\|A + Y\|^2 = \mathbb{E}\|A\|^2 +
\mathbb{E}\|Y\|^2$ when $A \in L^2$ is $m$-measurable and $\mathbb{E}[Y \mid m] = 0$. -/
theorem integral_norm_add_sq_of_condExp_eq_zero {Ω H : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hm : m ≤ mΩ) {A Y : Ω → H} (hA : StronglyMeasurable[m] A)
    (hA_lp : MemLp A 2 P) (hY_lp : MemLp Y 2 P) (hce : P[Y | m] =ᵐ[P] 0) :
    ∫ ω, ‖A ω + Y ω‖ ^ 2 ∂P = ∫ ω, ‖A ω‖ ^ 2 ∂P + ∫ ω, ‖Y ω‖ ^ 2 ∂P := by
  have hcross : ∫ ω, 2 * ⟪A ω, Y ω⟫_ℝ ∂P = 0 := by
    rw [integral_const_mul, integral_inner_eq_zero_of_condExp_eq_zero hm hA hA_lp hY_lp hce,
      mul_zero]
  have hexp : (fun ω ↦ ‖A ω + Y ω‖ ^ 2) = fun ω ↦ (‖A ω‖ ^ 2 + 2 * ⟪A ω, Y ω⟫_ℝ) + ‖Y ω‖ ^ 2 :=
    funext fun ω ↦ norm_add_sq_real (A ω) (Y ω)
  have hA_sq := integrable_norm_sq_of_memLp hA_lp
  have hY_sq := integrable_norm_sq_of_memLp hY_lp
  have hAY : Integrable (fun ω ↦ 2 * ⟪A ω, Y ω⟫_ℝ) P :=
    (integrable_inner_of_memLp hA_lp hY_lp).const_mul 2
  have hA_AY : Integrable (fun ω ↦ ‖A ω‖ ^ 2 + 2 * ⟪A ω, Y ω⟫_ℝ) P := hA_sq.add hAY
  rw [hexp, integral_add hA_AY hY_sq, integral_add hA_sq hAY, hcross, add_zero]

/-- Second-moment bound for the two-point variance-reduced noise increment. -/
theorem integral_noiseStep_norm_sq_le {Ω Ξ H : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [mΞ : MeasurableSpace Ξ]
    {Pξ : Measure Ξ} [IsProbabilityMeasure Pξ] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hm : m ≤ mΩ)
    {F : H → H} {Fξ : Ξ → H → H} {σ LΔ : ℝ} (hF : Continuous F)
    (hor : IsUnbiasedBoundedOracle Pξ F Fξ σ) (hlip : IsMeanSquareLipschitzNoise Pξ F Fξ LΔ)
    {ξ' : Ω → Ξ} (hξ' : Measurable ξ') (hlaw : P.map ξ' = Pξ)
    (hindep : Indep m (MeasurableSpace.comap ξ' mΞ) P)
    {Z Z' : Ω → H} (hZ : StronglyMeasurable[m] Z) (hZ' : StronglyMeasurable[m] Z')
    (hZZ'_lp : MemLp (fun ω ↦ Z' ω - Z ω) 2 P)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hnorm : ∀ a b : H, ‖a + b‖ ^ 2 ≤ K₁ * ‖a‖ ^ 2 + K₂ * ‖b‖ ^ 2) (c₁ c₂ : ℝ) :
    ∫ ω, ‖c₁ • (oracleNoise F Fξ (ξ' ω) (Z' ω) - oracleNoise F Fξ (ξ' ω) (Z ω)) +
        c₂ • oracleNoise F Fξ (ξ' ω) (Z' ω)‖ ^ 2 ∂P ≤
      K₁ * c₁ ^ 2 * LΔ ^ 2 * ∫ ω, ‖Z' ω - Z ω‖ ^ 2 ∂P + K₂ * c₂ ^ 2 * σ ^ 2 := by
  have h0_lp := memLp_oracleNoise_comp hm hF hor hξ' hlaw hindep hZ
  have h1_lp := memLp_oracleNoise_comp hm hF hor hξ' hlaw hindep hZ'
  have hdiff_sq_int := integrable_norm_sq_of_memLp (h1_lp.sub h0_lp)
  have h1_sq_int := integrable_norm_sq_of_memLp h1_lp
  have hω_sq_int := integrable_norm_sq_of_memLp
    (((h1_lp.sub h0_lp).const_smul c₁).add (h1_lp.const_smul c₂))
  have hterm1 : Integrable (fun ω ↦ K₁ * c₁ ^ 2 *
      ‖oracleNoise F Fξ (ξ' ω) (Z' ω) - oracleNoise F Fξ (ξ' ω) (Z ω)‖ ^ 2) P :=
    hdiff_sq_int.const_mul (K₁ * c₁ ^ 2)
  have hterm2 : Integrable (fun ω ↦ K₂ * c₂ ^ 2 * ‖oracleNoise F Fξ (ξ' ω) (Z' ω)‖ ^ 2) P :=
    h1_sq_int.const_mul (K₂ * c₂ ^ 2)
  have hrhs_int : Integrable (fun ω ↦ K₁ * c₁ ^ 2 *
      ‖oracleNoise F Fξ (ξ' ω) (Z' ω) - oracleNoise F Fξ (ξ' ω) (Z ω)‖ ^ 2 +
      K₂ * c₂ ^ 2 * ‖oracleNoise F Fξ (ξ' ω) (Z' ω)‖ ^ 2) P := hterm1.add hterm2
  have hpw : ∀ ω, ‖c₁ • (oracleNoise F Fξ (ξ' ω) (Z' ω) - oracleNoise F Fξ (ξ' ω) (Z ω)) +
      c₂ • oracleNoise F Fξ (ξ' ω) (Z' ω)‖ ^ 2 ≤
      K₁ * c₁ ^ 2 * ‖oracleNoise F Fξ (ξ' ω) (Z' ω) - oracleNoise F Fξ (ξ' ω) (Z ω)‖ ^ 2 +
      K₂ * c₂ ^ 2 * ‖oracleNoise F Fξ (ξ' ω) (Z' ω)‖ ^ 2 := fun ω ↦ by
    refine (hnorm _ _).trans_eq ?_
    rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  refine (integral_mono hω_sq_int hrhs_int hpw).trans ?_
  rw [integral_add hterm1 hterm2, integral_const_mul, integral_const_mul]
  have hsub_le := integral_norm_oracleNoise_sub_sq_le hm hF hor hlip hξ' hlaw hindep hZ hZ' hZZ'_lp
  have hcomp_le := integral_norm_oracleNoise_comp_sq_le hm hF hor hξ' hlaw hindep hZ'
  have h1 := mul_le_mul_of_nonneg_left hsub_le (mul_nonneg hK₁ (sq_nonneg c₁))
  have h2 := mul_le_mul_of_nonneg_left hcomp_le (mul_nonneg hK₂ (sq_nonneg c₂))
  linarith

/-- Completing-the-square inequality $-c \|x\|^2 + \langle x, y\rangle \le \frac{1}{4c}\|y\|^2$
for $c > 0$. -/
theorem neg_mul_norm_sq_add_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {c : ℝ} (hc : 0 < c) (x y : H) :
    -c * ‖x‖ ^ 2 + ⟪x, y⟫_ℝ ≤ (1 / (4 * c)) * ‖y‖ ^ 2 := by
  have hsq : 0 ≤ c * ‖x - (1 / (2 * c)) • y‖ ^ 2 := by positivity
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow,
    sq_abs] at hsq
  have halg : c * (‖x‖ ^ 2 - 2 * ((1 / (2 * c)) * ⟪x, y⟫_ℝ) +
      (1 / (2 * c)) ^ 2 * ‖y‖ ^ 2) =
      c * ‖x‖ ^ 2 - ⟪x, y⟫_ℝ + (1 / (4 * c)) * ‖y‖ ^ 2 := by
    field_simp [hc.ne']; ring
  linarith

end OrthogonalityHelpers

end Papers.arxiv_2609_35631
