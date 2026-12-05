module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augustine Okolie, Johannes Müller, Eno
   Akarawakc, Isaac Ajiboye, "Multi-type branching inference on contact trees with application
   to COVID-19", arXiv:2606.19405 (v1), https://arxiv.org/abs/2606.19405v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stochastic SIR Contact-Tree Model Parameters and Degree Distributions

This module formalizes Section 2 (`sec:model`) and Section 2.4 (`subsec:r0`) of `arXiv:2606.19405v1`
under standard Lean axioms:
- `BranchingParams`: rate parameters `(β, μ, σ)` with `γ = μ + σ > 0` and sampling probability
  `p_obs = σ / γ`.
- `DegreeDist`: finite-support downstream contact degree PMF `w_k = P(K = k)` and deterministic
  special case `DegreeDist.deterministic`.
- `ContactType`: augmented state `(i, k)` with `i ≤ k`.
- Basic and equilibrium-weighted residual reproduction numbers (`eq:basic_r0_random`,
  `eq:type_r0_random`, `eq:Rbar0-k-random`, `eq:Rbar0-random`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_19405

/-- Epidemiological rate parameters `(β, μ, σ)` of the stochastic SIR branching process on a
contact tree (Section 2 of `arXiv:2606.19405v1`): per-edge transmission rate `β`, unobserved
recovery rate `μ`, and observed removal (sampling) rate `σ`, with positive total removal rate
`γ = μ + σ > 0`. -/
structure BranchingParams where
  /-- Per-susceptible-edge transmission rate `β`. -/
  β : ℝ
  /-- Unobserved recovery rate `μ`. -/
  μ : ℝ
  /-- Observed removal (sampling) rate `σ`. -/
  σ : ℝ
  /-- Transmission rate is non-negative. -/
  β_nonneg : 0 ≤ β
  /-- Unobserved recovery rate is non-negative. -/
  μ_nonneg : 0 ≤ μ
  /-- Observed sampling rate is non-negative. -/
  σ_nonneg : 0 ≤ σ
  /-- Total removal rate `γ = μ + σ` is strictly positive. -/
  gamma_pos : 0 < μ + σ

namespace BranchingParams

/-- Total removal rate `γ = μ + σ`. -/
def γ (θ : BranchingParams) : ℝ := θ.μ + θ.σ

theorem γ_def (θ : BranchingParams) : θ.γ = θ.μ + θ.σ := by unfold γ; rfl

theorem γ_pos (θ : BranchingParams) : 0 < θ.γ := by rw [γ_def]; exact θ.gamma_pos

theorem γ_ne_zero (θ : BranchingParams) : θ.γ ≠ 0 := ne_of_gt θ.γ_pos

/-- Sampling probability `p_obs = σ / γ`. -/
def pObs (θ : BranchingParams) : ℝ := θ.σ / θ.γ

theorem pObs_def (θ : BranchingParams) : θ.pObs = θ.σ / θ.γ := by unfold pObs; rfl

theorem pObs_nonneg (θ : BranchingParams) : 0 ≤ θ.pObs := by
  rw [pObs_def]; exact div_nonneg θ.σ_nonneg (le_of_lt θ.γ_pos)

theorem pObs_le_one (θ : BranchingParams) : θ.pObs ≤ 1 := by
  rw [pObs_def, div_le_one θ.γ_pos, γ_def]
  linarith [θ.μ_nonneg]

theorem one_sub_pObs (θ : BranchingParams) : 1 - θ.pObs = θ.μ / θ.γ := by
  rw [pObs_def, γ_def]
  have h : θ.μ + θ.σ ≠ 0 := θ.γ_ne_zero
  field_simp [h]
  ring

theorem σ_eq_pObs_mul_γ (θ : BranchingParams) : θ.σ = θ.pObs * θ.γ := by
  rw [pObs_def, div_mul_cancel₀ _ θ.γ_ne_zero]

theorem μ_eq_one_sub_pObs_mul_γ (θ : BranchingParams) : θ.μ = (1 - θ.pObs) * θ.γ := by
  rw [one_sub_pObs, div_mul_cancel₀ _ θ.γ_ne_zero]

/-- Effective transmission rate `(k - i) * β` of an individual of type `(i, k)`. -/
def infRate (θ : BranchingParams) (k i : ℕ) : ℝ := ((k - i : ℕ) : ℝ) * θ.β

theorem infRate_def (θ : BranchingParams) (k i : ℕ) :
    θ.infRate k i = ((k - i : ℕ) : ℝ) * θ.β := by unfold infRate; rfl

@[simp]
theorem infRate_self (θ : BranchingParams) (k : ℕ) : θ.infRate k k = 0 := by
  simp [infRate_def]

@[simp]
theorem infRate_zero (θ : BranchingParams) (k : ℕ) : θ.infRate k 0 = (k : ℝ) * θ.β := by
  simp [infRate_def]

theorem infRate_nonneg (θ : BranchingParams) (k i : ℕ) : 0 ≤ θ.infRate k i := by
  rw [infRate_def]; exact mul_nonneg (Nat.cast_nonneg _) θ.β_nonneg

/-- Total event exit rate `γ + (k - i) * β` of an individual of type `(i, k)`. -/
def exitRate (θ : BranchingParams) (k i : ℕ) : ℝ := θ.γ + θ.infRate k i

theorem exitRate_def (θ : BranchingParams) (k i : ℕ) :
    θ.exitRate k i = θ.γ + θ.infRate k i := by unfold exitRate; rfl

@[simp]
theorem exitRate_self (θ : BranchingParams) (k : ℕ) : θ.exitRate k k = θ.γ := by
  simp [exitRate_def]

theorem exitRate_pos (θ : BranchingParams) (k i : ℕ) : 0 < θ.exitRate k i := by
  rw [exitRate_def]; exact add_pos_of_pos_of_nonneg θ.γ_pos (θ.infRate_nonneg k i)

theorem exitRate_ne_zero (θ : BranchingParams) (k i : ℕ) : θ.exitRate k i ≠ 0 :=
  ne_of_gt (θ.exitRate_pos k i)

/-- Per-degree basic reproduction number `R_0(k) = k * β / γ` (`eq:basic_r0_random`). -/
def perDegreeR0 (θ : BranchingParams) (k : ℕ) : ℝ := (k : ℝ) * θ.β / θ.γ

theorem perDegreeR0_def (θ : BranchingParams) (k : ℕ) :
    θ.perDegreeR0 k = (k : ℝ) * θ.β / θ.γ := by unfold perDegreeR0; rfl

/-- Type-dependent residual reproduction number `R_0(i, k) = (k - i) * β / γ`
(`eq:type_r0_random`). -/
def typeR0 (θ : BranchingParams) (k i : ℕ) : ℝ := θ.infRate k i / θ.γ

theorem typeR0_def (θ : BranchingParams) (k i : ℕ) :
    θ.typeR0 k i = θ.infRate k i / θ.γ := by unfold typeR0; rfl

@[simp]
theorem typeR0_zero (θ : BranchingParams) (k : ℕ) : θ.typeR0 k 0 = θ.perDegreeR0 k := by
  simp [typeR0_def, perDegreeR0_def]

@[simp]
theorem typeR0_self (θ : BranchingParams) (k : ℕ) : θ.typeR0 k k = 0 := by
  simp [typeR0_def]

theorem β_eq_perDegreeR0_mul_γ_div (θ : BranchingParams) {k : ℕ} (hk : k ≠ 0) :
    θ.β = θ.perDegreeR0 k * θ.γ / (k : ℝ) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [perDegreeR0_def, div_mul_cancel₀ _ θ.γ_ne_zero, mul_comm, mul_div_cancel_right₀ _ hk']

end BranchingParams

/-- Finite-support contact degree probability mass function `w_k = P(K = k)` supported on
`{0, ..., maxDeg}` with `w_k ≥ 0` and `∑_{k=0}^{maxDeg} w_k = 1` (Section 2 of
`arXiv:2606.19405v1`). -/
structure DegreeDist where
  /-- Maximum downstream contact degree in the support. -/
  maxDeg : ℕ
  /-- Probability mass function `w k = P(K = k)`. -/
  w : ℕ → ℝ
  /-- Degree weights are non-negative. -/
  w_nonneg : ∀ k, 0 ≤ w k
  /-- Weights vanish above `maxDeg`. -/
  w_support : ∀ k, maxDeg < k → w k = 0
  /-- Total probability mass equals `1`. -/
  w_sum_one : ∑ k ∈ Finset.range (maxDeg + 1), w k = 1

namespace DegreeDist

/-- Degenerate (deterministic) degree distribution `w_k = 1[k = k_0]` (Section 2, line 159). -/
def deterministic (k₀ : ℕ) : DegreeDist where
  maxDeg := k₀
  w := fun k => if k = k₀ then 1 else 0
  w_nonneg := fun k => by split_ifs <;> norm_num
  w_support := fun k hk => by simp [ne_of_gt hk]
  w_sum_one := by
    rw [Finset.sum_ite_eq' (Finset.range (k₀ + 1)) k₀]
    simp

theorem deterministic_maxDeg (k₀ : ℕ) : (deterministic k₀).maxDeg = k₀ := by
  unfold deterministic; rfl

@[simp]
theorem deterministic_w_self (k₀ : ℕ) : (deterministic k₀).w k₀ = 1 := by
  simp [deterministic]

@[simp]
theorem deterministic_w_of_ne (k₀ k : ℕ) (h : k ≠ k₀) : (deterministic k₀).w k = 0 := by
  simp [deterministic, h]

/-- Expected contact degree `μ_K = E[K] = ∑_{k=0}^{maxDeg} k * w_k`. -/
def meanDeg (W : DegreeDist) : ℝ :=
  ∑ k ∈ Finset.range (W.maxDeg + 1), (k : ℝ) * W.w k

theorem meanDeg_def (W : DegreeDist) :
    W.meanDeg = ∑ k ∈ Finset.range (W.maxDeg + 1), (k : ℝ) * W.w k := by
  unfold meanDeg; rfl

@[simp]
theorem deterministic_meanDeg (k₀ : ℕ) : (deterministic k₀).meanDeg = (k₀ : ℝ) := by
  rw [meanDeg_def, deterministic]
  simp

theorem meanDeg_nonneg (W : DegreeDist) : 0 ≤ W.meanDeg := by
  rw [meanDeg_def]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg k) (W.w_nonneg k)

/-- Tail probability `P(K ≥ i) = ∑_{ℓ=i}^{maxDeg} w_ℓ`. -/
def tailProb (W : DegreeDist) (i : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc i W.maxDeg, W.w ℓ

theorem tailProb_def (W : DegreeDist) (i : ℕ) :
    W.tailProb i = ∑ ℓ ∈ Finset.Icc i W.maxDeg, W.w ℓ := by unfold tailProb; rfl

@[simp]
theorem tailProb_zero (W : DegreeDist) : W.tailProb 0 = 1 := by
  rw [tailProb_def, ← Nat.range_succ_eq_Icc_zero, W.w_sum_one]

theorem tailProb_nonneg (W : DegreeDist) (i : ℕ) : 0 ≤ W.tailProb i := by
  rw [tailProb_def]; exact Finset.sum_nonneg fun ℓ _ => W.w_nonneg ℓ

/-- Conditional probability `P(K = ℓ | K ≥ i) = w_ℓ / P(K ≥ i)` for `ℓ ≥ i`. -/
def condWeight (W : DegreeDist) (i ℓ : ℕ) : ℝ :=
  if i ≤ ℓ then W.w ℓ / W.tailProb i else 0

theorem condWeight_def (W : DegreeDist) (i ℓ : ℕ) :
    W.condWeight i ℓ = if i ≤ ℓ then W.w ℓ / W.tailProb i else 0 := by
  unfold condWeight; rfl

theorem condWeight_zero (W : DegreeDist) (ℓ : ℕ) : W.condWeight 0 ℓ = W.w ℓ := by
  simp [condWeight_def]

/-- Unconditional basic reproduction number `R_0 = E[R_0(K)] = E[K] * β / γ`
(`eq:basic_r0_random`). -/
def basicR0 (W : DegreeDist) (θ : BranchingParams) : ℝ :=
  W.meanDeg * θ.β / θ.γ

theorem basicR0_def (W : DegreeDist) (θ : BranchingParams) :
    W.basicR0 θ = W.meanDeg * θ.β / θ.γ := by unfold basicR0; rfl

theorem basicR0_eq_sum (W : DegreeDist) (θ : BranchingParams) :
    W.basicR0 θ = ∑ k ∈ Finset.range (W.maxDeg + 1), W.w k * θ.perDegreeR0 k := by
  rw [basicR0_def, meanDeg_def, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [BranchingParams.perDegreeR0_def]
  ring

@[simp]
theorem deterministic_basicR0 (k₀ : ℕ) (θ : BranchingParams) :
    (deterministic k₀).basicR0 θ = θ.perDegreeR0 k₀ := by
  rw [basicR0_def, deterministic_meanDeg, BranchingParams.perDegreeR0_def]

/-- Equilibrium-weighted residual reproduction number conditional on degree `k`,
`R̄_0(k) = ∑_{i=0}^k π_{i|k} R_0(i, k)` (`eq:Rbar0-k-random`). -/
def eqResidualR0Cond (θ : BranchingParams) (πCond : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), πCond i * θ.typeR0 k i

theorem eqResidualR0Cond_def (θ : BranchingParams) (πCond : ℕ → ℝ) (k : ℕ) :
    eqResidualR0Cond θ πCond k = ∑ i ∈ Finset.range (k + 1), πCond i * θ.typeR0 k i := by
  unfold eqResidualR0Cond; rfl

/-- Equilibrium-expected number of remaining susceptible downstream neighbours conditional on
degree `k`, `S_π(k) = ∑_{i=0}^k (k - i) π_{i|k}` (`cor:Spi-random`). -/
def eqSusceptibleCond (πCond : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), ((k - i : ℕ) : ℝ) * πCond i

theorem eqSusceptibleCond_def (πCond : ℕ → ℝ) (k : ℕ) :
    eqSusceptibleCond πCond k = ∑ i ∈ Finset.range (k + 1), ((k - i : ℕ) : ℝ) * πCond i := by
  unfold eqSusceptibleCond; rfl

/-- Identity `R̄_0(k) = (β / γ) S_π(k)` (`eq:Rbar0-k-random`). -/
theorem eqResidualR0Cond_eq_mul_eqSusceptibleCond
    (θ : BranchingParams) (πCond : ℕ → ℝ) (k : ℕ) :
    eqResidualR0Cond θ πCond k = (θ.β / θ.γ) * eqSusceptibleCond πCond k := by
  rw [eqResidualR0Cond_def, eqSusceptibleCond_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [BranchingParams.typeR0_def, BranchingParams.infRate_def]
  ring

/-- Identity `k * R̄_0(k) = R_0(k) * S_π(k)` (`eq:Rbar0-k-random`). -/
theorem natCast_mul_eqResidualR0Cond
    (θ : BranchingParams) (πCond : ℕ → ℝ) (k : ℕ) :
    (k : ℝ) * eqResidualR0Cond θ πCond k = θ.perDegreeR0 k * eqSusceptibleCond πCond k := by
  rw [eqResidualR0Cond_eq_mul_eqSusceptibleCond, BranchingParams.perDegreeR0_def]
  ring

/-- Population-level equilibrium-weighted residual reproduction number
`R̄_0 = ∑_{k=0}^{maxDeg} w_k R̄_0(k)` (`eq:Rbar0-random`). -/
def eqResidualR0 (W : DegreeDist) (θ : BranchingParams) (πCond : ℕ → ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (W.maxDeg + 1), W.w k * eqResidualR0Cond θ (πCond k) k

theorem eqResidualR0_def (W : DegreeDist) (θ : BranchingParams) (πCond : ℕ → ℕ → ℝ) :
    W.eqResidualR0 θ πCond =
      ∑ k ∈ Finset.range (W.maxDeg + 1), W.w k * eqResidualR0Cond θ (πCond k) k := by
  unfold eqResidualR0; rfl

/-- Population-level equilibrium-expected susceptible contacts
`E[S_π] = ∑_{k=0}^{maxDeg} w_k S_π(k)` (`cor:Spi-random`). -/
def meanEqSusceptible (W : DegreeDist) (πCond : ℕ → ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (W.maxDeg + 1), W.w k * eqSusceptibleCond (πCond k) k

theorem meanEqSusceptible_def (W : DegreeDist) (πCond : ℕ → ℕ → ℝ) :
    W.meanEqSusceptible πCond =
      ∑ k ∈ Finset.range (W.maxDeg + 1), W.w k * eqSusceptibleCond (πCond k) k := by
  unfold meanEqSusceptible; rfl

/-- Identity `R̄_0 = (β / γ) * E[S_π]` (`eq:Rbar0-random`). -/
theorem eqResidualR0_eq_mul_meanEqSusceptible
    (W : DegreeDist) (θ : BranchingParams) (πCond : ℕ → ℕ → ℝ) :
    W.eqResidualR0 θ πCond = (θ.β / θ.γ) * W.meanEqSusceptible πCond := by
  rw [eqResidualR0_def, meanEqSusceptible_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eqResidualR0Cond_eq_mul_eqSusceptibleCond]
  ring

end DegreeDist

/-- Augmented character type `(i, k)` with `0 ≤ i ≤ k`, recording `i` already-infected
downstream contacts out of `k` total downstream contacts (Section 2, line 143). -/
structure ContactType where
  /-- Number of already-infected downstream contacts. -/
  i : ℕ
  /-- Total downstream contact degree. -/
  k : ℕ
  /-- Invariant `i ≤ k`. -/
  hi : i ≤ k
deriving DecidableEq, Repr

namespace ContactType

/-- Remaining susceptible downstream contacts `k - i`. -/
def rem (c : ContactType) : ℕ := c.k - c.i

theorem rem_def (c : ContactType) : c.rem = c.k - c.i := by unfold rem; rfl

/-- Initial type `(0, k)` upon infection. -/
def initial (k : ℕ) : ContactType := ⟨0, k, Nat.zero_le k⟩

@[simp]
theorem initial_i (k : ℕ) : (initial k).i = 0 := by unfold initial; rfl

@[simp]
theorem initial_k (k : ℕ) : (initial k).k = k := by unfold initial; rfl

/-- Saturated type `(k, k)` when all downstream contacts have been infected. -/
def saturated (k : ℕ) : ContactType := ⟨k, k, le_rfl⟩

@[simp]
theorem saturated_i (k : ℕ) : (saturated k).i = k := by unfold saturated; rfl

@[simp]
theorem saturated_k (k : ℕ) : (saturated k).k = k := by unfold saturated; rfl

/-- Advance type `(i, k)` to `(i + 1, k)` upon infecting one susceptible contact (`i < k`). -/
def advance (c : ContactType) (h : c.i < c.k) : ContactType :=
  ⟨c.i + 1, c.k, Nat.succ_le_of_lt h⟩

@[simp]
theorem advance_i (c : ContactType) (h : c.i < c.k) : (c.advance h).i = c.i + 1 := by
  unfold advance; rfl

@[simp]
theorem advance_k (c : ContactType) (h : c.i < c.k) : (c.advance h).k = c.k := by
  unfold advance; rfl

end ContactType

end Papers.arxiv_2606_19405
