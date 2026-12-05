module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenning Cai, Quanhui Zhu, "A General
   First- and Second-Order Numerical Solver for Non-Markovian Quantum State Diffusion",
   arXiv:2607.25427 (v1), https://arxiv.org/abs/2607.25427. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25427.AnalyticalKernel

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Auxiliary-State Hierarchy Definitions, Regularity Assumptions, and Grönwall Estimates

Shared foundational definitions for Section 3 of Zhenning Cai and
Quanhui Zhu, *A General First- and Second-Order Numerical Solver for Non-Markovian Quantum State
Diffusion* (`arXiv:2607.25427v1`), including the stochastic propagation operator
`A(s) = z_s^* L(s)`, the continuous auxiliary states `\psi_t^\sigma` (`\eqref{eq:auxiliary_state}`),
the finite-time regularity hypotheses (`\label{assumption}`, Assumption 3.1) and derived uniform
memory-kernel integrability, and reusable Arithmetico-Geometric / discrete Grönwall estimates for
the first- and second-order consistency proofs in Appendices B and D.

## Main declarations

* `Papers.arxiv_2607_25427.stochPropOp`, `Papers.arxiv_2607_25427.stochPropOp_def`,
  `Papers.arxiv_2607_25427.stochPropOp_apply`, `Papers.arxiv_2607_25427.norm_stochPropOp`.
* `Papers.arxiv_2607_25427.continuousAuxState`,
  `Papers.arxiv_2607_25427.continuousAuxState_def`,
  `Papers.arxiv_2607_25427.continuousAuxState_empty`.
* `Papers.arxiv_2607_25427.NmqsdRegularity`, `Papers.arxiv_2607_25427.nmqsdRegularity_iff`,
  `Papers.arxiv_2607_25427.NmqsdRegularity.pos_horizon`,
  `Papers.arxiv_2607_25427.NmqsdRegularity.exists_drift_bound`,
  `Papers.arxiv_2607_25427.NmqsdRegularity.exists_coupling_bound`,
  `Papers.arxiv_2607_25427.NmqsdRegularity.exists_kernel_bound`,
  `Papers.arxiv_2607_25427.NmqsdRegularity.exists_aux_bound`,
  `Papers.arxiv_2607_25427.NmqsdRegularity.setIntegral_norm_alpha_le`.
* `Papers.arxiv_2607_25427.tsum_nat_mul_geometric_eq`,
  `Papers.arxiv_2607_25427.le_tsum_nat_mul_geometric`,
  `Papers.arxiv_2607_25427.discrete_gronwall_const_sum`,
  `Papers.arxiv_2607_25427.discrete_gronwall_const_exp`,
  `Papers.arxiv_2607_25427.discrete_gronwall_first_order`.

## Source correspondence

* Section 3: `stochPropOp` (`A(s) = z_s^* L(s)`).
* Section 3.1 (`\eqref{eq:auxiliary_state}` & Assumption `\ref{assumption}`):
  `continuousAuxState`, `NmqsdRegularity`, `NmqsdRegularity.setIntegral_norm_alpha_le`.
* Appendices B & D:
  `tsum_nat_mul_geometric_eq`, `discrete_gronwall_const_exp`, `discrete_gronwall_first_order`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal

namespace Papers.arxiv_2607_25427

section AuxiliaryHierarchy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Stochastic propagation operator `A(s) = z_s^* L(s)` from Section 3 (`doc_arxiv.tex:637`). -/
def stochPropOp (L : ℝ → H →L[ℂ] H) (z : ℝ → ℂ) (s : ℝ) : H →L[ℂ] H :=
  (starRingEnd ℂ (z s)) • L s

/-- Unfolding equation for `stochPropOp`. -/
theorem stochPropOp_def (L : ℝ → H →L[ℂ] H) (z : ℝ → ℂ) (s : ℝ) :
    stochPropOp L z s = (starRingEnd ℂ (z s)) • L s := by
  unfold stochPropOp; rfl

@[simp]
theorem stochPropOp_apply (L : ℝ → H →L[ℂ] H) (z : ℝ → ℂ) (s : ℝ) (ψ : H) :
    stochPropOp L z s ψ = (starRingEnd ℂ (z s)) • L s ψ := by
  unfold stochPropOp; rfl

@[simp]
theorem norm_stochPropOp (L : ℝ → H →L[ℂ] H) (z : ℝ → ℂ) (s : ℝ) :
    ‖stochPropOp L z s‖ = ‖z s‖ * ‖L s‖ := by
  rw [stochPropOp_def, norm_smul, Complex.norm_conj]

/-- Continuous auxiliary state `\psi_t^\sigma` indexed by `k` insertion times `\sigma : Fin k → ℝ`
(`\eqref{eq:auxiliary_state}`). -/
def continuousAuxState [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (σ : Fin k → ℝ) (t : ℝ) : H :=
  dysonInsertedSolution L α z ψ₀ k σ t

/-- Unfolding equation for `continuousAuxState`. -/
theorem continuousAuxState_def [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (σ : Fin k → ℝ) (t : ℝ) :
    continuousAuxState L α z ψ₀ k σ t = dysonInsertedSolution L α z ψ₀ k σ t := by
  unfold continuousAuxState; rfl

/-- The empty-index auxiliary state `\psi_t^\emptyset` coincides with the physical state
`\psi_t`. -/
@[simp]
theorem continuousAuxState_empty [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (t : ℝ) :
    continuousAuxState L α z ψ₀ 0 Fin.elim0 t = nmqsdSolution L α z ψ₀ t := by
  rw [continuousAuxState_def, nmqsdSolution_eq_inserted]

/-- Finite-time pathwise boundedness and level-wise auxiliary-hierarchy regularity corresponding
verbatim to Assumption `\ref{assumption}` (`doc_arxiv.tex:703-741`):
1. Pathwise bounded stochastic drift `A(t) = z_t^* L(t)` and coupling `L(t)` on `[0, T]`.
2. Uniformly bounded memory kernel `|α(t, s)| ≤ C_α` on `[0, T]^2`.
3. Level-wise geometric bound `‖ψ_t^σ‖ ≤ C_ψ M^k` on ordered auxiliary states. -/
def NmqsdRegularity [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (T : ℝ) : Prop :=
  0 < T ∧
  (∃ C_A > 0, ∀ t ∈ Set.Icc 0 T, ‖stochPropOp L z t‖ ≤ C_A) ∧
  (∃ C_L > 0, ∀ t ∈ Set.Icc 0 T, ‖L t‖ ≤ C_L) ∧
  (∃ C_α > 0, ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ‖α t s‖ ≤ C_α) ∧
  (∃ C_ψ > 0, ∃ M > 0, ∀ (k : ℕ) (σ : Fin k → ℝ) (t : ℝ),
    t ∈ Set.Icc 0 T → (∀ i, 0 ≤ σ i ∧ σ i ≤ t) → Monotone σ →
      ‖continuousAuxState L α z ψ₀ k σ t‖ ≤ C_ψ * M ^ k)

@[simp]
theorem nmqsdRegularity_iff [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (T : ℝ) :
    NmqsdRegularity L α z ψ₀ T ↔
      0 < T ∧
      (∃ C_A > 0, ∀ t ∈ Set.Icc 0 T, ‖stochPropOp L z t‖ ≤ C_A) ∧
      (∃ C_L > 0, ∀ t ∈ Set.Icc 0 T, ‖L t‖ ≤ C_L) ∧
      (∃ C_α > 0, ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ‖α t s‖ ≤ C_α) ∧
      (∃ C_ψ > 0, ∃ M > 0, ∀ (k : ℕ) (σ : Fin k → ℝ) (t : ℝ),
        t ∈ Set.Icc 0 T → (∀ i, 0 ≤ σ i ∧ σ i ≤ t) → Monotone σ →
          ‖continuousAuxState L α z ψ₀ k σ t‖ ≤ C_ψ * M ^ k) := by
  unfold NmqsdRegularity; rfl

/-- Positive finite-time horizon `0 < T` extracted from `NmqsdRegularity`. -/
theorem NmqsdRegularity.pos_horizon [CompleteSpace H]
    {L : ℝ → H →L[ℂ] H} {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} {ψ₀ : H} {T : ℝ}
    (hreg : NmqsdRegularity L α z ψ₀ T) : 0 < T :=
  hreg.1

/-- Pathwise stochastic-drift bound `∃ C_A > 0, ∀ t ∈ [0, T], ‖A(t)‖ ≤ C_A` extracted from
`NmqsdRegularity` (`doc_arxiv.tex:710-715`). -/
theorem NmqsdRegularity.exists_drift_bound [CompleteSpace H]
    {L : ℝ → H →L[ℂ] H} {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} {ψ₀ : H} {T : ℝ}
    (hreg : NmqsdRegularity L α z ψ₀ T) :
    ∃ C_A > 0, ∀ t ∈ Set.Icc 0 T, ‖stochPropOp L z t‖ ≤ C_A :=
  hreg.2.1

/-- Pathwise coupling-operator bound `∃ C_L > 0, ∀ t ∈ [0, T], ‖L(t)‖ ≤ C_L` extracted from
`NmqsdRegularity` (`doc_arxiv.tex:710-715`). -/
theorem NmqsdRegularity.exists_coupling_bound [CompleteSpace H]
    {L : ℝ → H →L[ℂ] H} {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} {ψ₀ : H} {T : ℝ}
    (hreg : NmqsdRegularity L α z ψ₀ T) :
    ∃ C_L > 0, ∀ t ∈ Set.Icc 0 T, ‖L t‖ ≤ C_L :=
  hreg.2.2.1

/-- Uniform memory-kernel bound `∃ C_α > 0, ∀ t s ∈ [0, T], |α(t, s)| ≤ C_α` extracted from
`NmqsdRegularity` (`doc_arxiv.tex:717-721`). -/
theorem NmqsdRegularity.exists_kernel_bound [CompleteSpace H]
    {L : ℝ → H →L[ℂ] H} {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} {ψ₀ : H} {T : ℝ}
    (hreg : NmqsdRegularity L α z ψ₀ T) :
    ∃ C_α > 0, ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ‖α t s‖ ≤ C_α :=
  hreg.2.2.2.1

/-- Level-wise geometric bound `∃ C_ψ > 0, ∃ M > 0, ...` on continuous auxiliary states extracted
from `NmqsdRegularity` (`doc_arxiv.tex:730-740`). -/
theorem NmqsdRegularity.exists_aux_bound [CompleteSpace H]
    {L : ℝ → H →L[ℂ] H} {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} {ψ₀ : H} {T : ℝ}
    (hreg : NmqsdRegularity L α z ψ₀ T) :
    ∃ C_ψ > 0, ∃ M > 0, ∀ (k : ℕ) (σ : Fin k → ℝ) (t : ℝ),
      t ∈ Set.Icc 0 T → (∀ i, 0 ≤ σ i ∧ σ i ≤ t) → Monotone σ →
        ‖continuousAuxState L α z ψ₀ k σ t‖ ≤ C_ψ * M ^ k :=
  hreg.2.2.2.2

/-- Uniform finite-horizon memory-kernel integrability bound `\int_0^t |\alpha(t, s)| ds ≤ T C_α`
derived in Assumption `\ref{assumption}`(2) (`doc_arxiv.tex:725-728`). -/
theorem NmqsdRegularity.setIntegral_norm_alpha_le [CompleteSpace H]
    {L : ℝ → H →L[ℂ] H} {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} {ψ₀ : H} {T : ℝ}
    (hreg : NmqsdRegularity L α z ψ₀ T) :
    ∃ C_αT > 0, ∀ t ∈ Set.Icc 0 T, ∫ s in Set.Icc 0 t, ‖α t s‖ ≤ C_αT := by
  rcases hreg with ⟨hT, _, _, ⟨C_α, hCα_pos, hCα⟩, _⟩
  refine ⟨T * C_α, mul_pos hT hCα_pos, fun t ht ↦ ?_⟩
  by_cases hint : IntegrableOn (fun s ↦ ‖α t s‖) (Set.Icc 0 t) volume
  · have hvol : volume (Set.Icc 0 t) ≠ ∞ := isCompact_Icc.measure_lt_top.ne
    refine (setIntegral_mono_on hint (integrableOn_const (C := C_α) (hs := hvol))
      measurableSet_Icc fun s hs ↦ hCα t ht s ⟨hs.1, hs.2.trans ht.2⟩).trans ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.2 ht.1), sub_zero]
    exact mul_le_mul_of_nonneg_right ht.2 hCα_pos.le
  · rw [integral_undef hint]
    exact (mul_pos hT hCα_pos).le

end AuxiliaryHierarchy

section GronwallHelpers

/-- Arithmetico-geometric series identity `\sum_{k=0}^\infty k q^k = \frac{q}{(1 - q)^2}` for
`0 ≤ q < 1` (`doc_arxiv.tex:2765-2769, 3260-3266`). -/
theorem tsum_nat_mul_geometric_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ ↦ (k : ℝ) * q ^ k) ∧
      (∑' k : ℕ, (k : ℝ) * q ^ k) = q / (1 - q) ^ 2 := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hhas := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  exact ⟨hhas.summable, hhas.tsum_eq⟩

/-- Pointwise bound `k q^k ≤ \frac{q}{(1 - q)^2}` for all `k : ℕ` and `0 ≤ q < 1`. -/
theorem le_tsum_nat_mul_geometric {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    (k : ℝ) * q ^ k ≤ q / (1 - q) ^ 2 := by
  obtain ⟨hsum, heq⟩ := tsum_nat_mul_geometric_eq hq0 hq1
  rw [← heq]
  exact hsum.le_tsum k fun m _ ↦ mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hq0 m)

/-- Discrete Grönwall geometric-sum bound for `u_{n+1} ≤ (1 + a) u_n + b` with `u_0 ≤ 0`. -/
theorem discrete_gronwall_const_sum {u : ℕ → ℝ} {a b : ℝ} {N : ℕ}
    (ha : 0 ≤ a) (hu0 : u 0 ≤ 0)
    (hstep : ∀ n < N, u (n + 1) ≤ (1 + a) * u n + b) :
    ∀ n ≤ N, u n ≤ b * ∑ l ∈ Finset.range n, (1 + a) ^ l := by
  intro n hn
  induction n with
  | zero => simpa using hu0
  | succ n ih =>
    have hn_lt : n < N := Nat.lt_of_succ_le hn
    have h1a : 0 ≤ 1 + a := by linarith
    calc
      u (n + 1) ≤ (1 + a) * u n + b := hstep n hn_lt
      _ ≤ (1 + a) * (b * ∑ l ∈ Finset.range n, (1 + a) ^ l) + b :=
          add_le_add_left (mul_le_mul_of_nonneg_left (ih hn_lt.le) h1a) b
      _ = b * ((1 + a) * ∑ l ∈ Finset.range n, (1 + a) ^ l + 1) := by ring
      _ = b * ∑ l ∈ Finset.range (n + 1), (1 + a) ^ l := by
          congr 1
          rw [Finset.mul_sum, Finset.sum_range_succ']
          simp [pow_succ']

/-- Discrete Grönwall exponential bound `u_n ≤ n b e^{n a}` (`doc_arxiv.tex:3355, 3555`). -/
theorem discrete_gronwall_const_exp {u : ℕ → ℝ} {a b : ℝ} {N : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu0 : u 0 ≤ 0)
    (hstep : ∀ n < N, u (n + 1) ≤ (1 + a) * u n + b) :
    ∀ n ≤ N, u n ≤ (n : ℝ) * b * Real.exp ((n : ℝ) * a) := by
  intro n hn
  refine (discrete_gronwall_const_sum ha hu0 hstep n hn).trans ?_
  have hterm : ∀ l ∈ Finset.range n, (1 + a) ^ l ≤ Real.exp ((n : ℝ) * a) := by
    intro l hl
    have hl_le : (l : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (Finset.mem_range.1 hl).le
    calc
      (1 + a) ^ l ≤ (Real.exp a) ^ l :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp a]) l
      _ = Real.exp ((l : ℝ) * a) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp ((n : ℝ) * a) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hl_le ha)
  calc
    b * ∑ l ∈ Finset.range n, (1 + a) ^ l
      ≤ b * ∑ _l ∈ Finset.range n, Real.exp ((n : ℝ) * a) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hb
    _ = (n : ℝ) * b * Real.exp ((n : ℝ) * a) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- First-order discrete Grönwall bound `u_n ≤ \tau D \frac{e^{\Lambda T} - 1}{\Lambda}` for
`u_{n+1} ≤ (1 + \tau \Lambda) u_n + \tau^2 D` (`doc_arxiv.tex:2858-2869`). -/
theorem discrete_gronwall_first_order {u : ℕ → ℝ} {τ Λ D T : ℝ} {N : ℕ}
    (hτ : 0 ≤ τ) (hΛ : 0 < Λ) (hD : 0 ≤ D) (hNT : (N : ℝ) * τ ≤ T)
    (hu0 : u 0 ≤ 0)
    (hstep : ∀ n < N, u (n + 1) ≤ (1 + τ * Λ) * u n + τ ^ 2 * D) :
    ∀ n ≤ N, u n ≤ τ * D * ((Real.exp (Λ * T) - 1) / Λ) := by
  intro n hn
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · have hzero : ∀ m ≤ N, u m ≤ 0 := by
      intro m hm
      induction m with
      | zero => exact hu0
      | succ m ihm =>
        have hm_lt : m < N := Nat.lt_of_succ_le hm
        have h0 : u (m + 1) ≤ u m := by simpa using hstep m hm_lt
        exact h0.trans (ihm hm_lt.le)
    simpa using hzero n hn
  · have hsum := discrete_gronwall_const_sum (mul_nonneg hτ hΛ.le) hu0 hstep n hn
    have hgeom : (τ * Λ) * ∑ l ∈ Finset.range n, (1 + τ * Λ) ^ l = (1 + τ * Λ) ^ n - 1 := by
      have h := geom_sum_mul (1 + τ * Λ) n
      linarith
    have hτΛ_pos : 0 < τ * Λ := mul_pos hτ_pos hΛ
    have hpow_exp : (1 + τ * Λ) ^ n ≤ Real.exp (Λ * T) := by
      have hnT : (n : ℝ) * τ ≤ T :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hτ).trans hNT
      calc
        (1 + τ * Λ) ^ n ≤ (Real.exp (τ * Λ)) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (τ * Λ)]) n
        _ = Real.exp (Λ * ((n : ℝ) * τ)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (Λ * T) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hnT hΛ.le)
    refine hsum.trans ?_
    have hdiv : ∑ l ∈ Finset.range n, (1 + τ * Λ) ^ l = ((1 + τ * Λ) ^ n - 1) / (τ * Λ) :=
      (eq_div_iff hτΛ_pos.ne').2 (by linarith)
    rw [hdiv]
    calc
      τ ^ 2 * D * (((1 + τ * Λ) ^ n - 1) / (τ * Λ))
        = τ * D * (((1 + τ * Λ) ^ n - 1) / Λ) := by field_simp [hτ_pos.ne', hΛ.ne']
      _ ≤ τ * D * ((Real.exp (Λ * T) - 1) / Λ) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hτ hD)
          exact div_le_div_of_nonneg_right (sub_le_sub_right hpow_exp 1) hΛ.le

end GronwallHelpers

end Papers.arxiv_2607_25427
