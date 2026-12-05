module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Pantazis, Michelle Chong,
   "Certificate-based Synthesis of Coordinated Droop Control for Heterogeneous Radial
   Distribution Networks", arXiv:2608.11141, https://arxiv.org/abs/2608.11141. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.HMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial Distribution Network Model and Sensitivity Structure

This module formalizes the radial distribution network model, local inverter droop control laws,
exogenous disturbance envelopes, first-order scalar differential inequalities, affine vertex
envelope characterizations, and sensitivity matrix definiteness from Pantazis and Chong,
*Certificate-based Synthesis of Coordinated Droop Control for Heterogeneous Radial Distribution
Networks* (`arXiv:2608.11141`), under standard Lean axioms.

Customers $\mathcal{N} = \{1, \dots, N\}$ are indexed 0-based by `Fin N`, so `i : Fin N` represents
prosumer $i + 1$, feeder segment $i \in \mathcal{N}_- = \{0, \dots, N - 1\}$ carries impedance
$R_i + \mathrm{j} X_i$, and lateral connection line $i$ carries impedance $R'_i + \mathrm{j} X'_i$.
Feeder junction quantities $(\hat v_0^2, \dots, \hat v_N^2)$ and branch power flows
$(P_0, \dots, P_N)$, $(Q_0, \dots, Q_N)$ are indexed by `Fin (N + 1)`.

## Main declarations

* `Papers.arxiv_2608_11141.branchDrop`, `Papers.arxiv_2608_11141.lateralDrop`,
  `Papers.arxiv_2608_11141.netPower`, `Papers.arxiv_2608_11141.IsRadialDistFlow`:
  lossless Baran–Wu radial feeder power-flow equations, constructive existence and uniqueness
  (`existsUnique_isRadialDistFlow`), and closed-form branch flow formulas.
* `Papers.arxiv_2608_11141.sensitivityMatrix`, `Papers.arxiv_2608_11141.absSensitivityMatrix`,
  `Papers.arxiv_2608_11141.exogenousPhi`, `Papers.arxiv_2608_11141.voltageOutput`,
  `Papers.arxiv_2608_11141.IsRadialDistFlow.voltageDiff_eq_voltageOutput`:
  compact squared-voltage output representation $y = H q_g + \phi(\rho, q_c) + y_0 \mathbf{1}$
  derived from the recursive Baran–Wu equations.
* `Papers.arxiv_2608_11141.IsSectorBoundedDroop`,
  `Papers.arxiv_2608_11141.piecewiseAffineDroop`,
  `Papers.arxiv_2608_11141.isSectorBoundedDroop_piecewiseAffineDroop_iff`,
  `Papers.arxiv_2608_11141.reactiveHeadroom`:
  sector-bounded saturated droop functions, exact slope characterization of dead-zone
  piecewise-affine droop curves, and inverter apparent-power headroom bounds.
* `Papers.arxiv_2608_11141.IsDroopTrajectory`,
  `Papers.arxiv_2608_11141.abs_le_exp_comb_of_hasDerivAt`,
  `Papers.arxiv_2608_11141.abs_le_max_of_hasDerivAt`,
  `Papers.arxiv_2608_11141.eq_exp_add_integral_of_hasDerivAt`:
  first-order inverter reactive-power dynamics, matrix diagonal-inverse equivalence, scalar
  exponential comparison bounds, and variation-of-constants integral representation.
* `Papers.arxiv_2608_11141.IsExogenousBounded`, `Papers.arxiv_2608_11141.exogenousPhiBound`,
  `Papers.arxiv_2608_11141.abs_exogenousPhi_le`,
  `Papers.arxiv_2608_11141.IsFeederHeadBounded`,
  `Papers.arxiv_2608_11141.feederHeadUniformBound`,
  `Papers.arxiv_2608_11141.abs_affine_le_of_endpoints`,
  `Papers.arxiv_2608_11141.abs_biaffine_le_of_vertices`:
  per-customer exogenous disturbance bounds, feeder-head voltage envelopes, and affine interval
  and rectangle vertex characterizations.
* `Papers.arxiv_2608_11141.negDef_sensitivityMatrix`,
  `Papers.arxiv_2608_11141.isUnit_sensitivityMatrix`,
  `Papers.arxiv_2608_11141.det_sensitivityMatrix_ne_zero`:
  negative definiteness and nonsingularity of the reactive-power sensitivity matrix $H$.

## Source correspondence

Corresponds to `arXiv:2608.11141` (`autosam.tex`):
* Section 2.2: `branchDrop`, `lateralDrop`, `netPower`,
  `IsRadialDistFlow`, `sensitivityMatrix`, `absSensitivityMatrix`, `exogenousPhi`, `voltageOutput`,
  `IsRadialDistFlow.voltageDiff_eq_voltageOutput`, `IsDroopTrajectory`.
* Section 2.2: `IsSectorBoundedDroop`, `piecewiseAffineDroop`,
  `isSectorBoundedDroop_piecewiseAffineDroop_iff`, `reactiveHeadroom`.
* Section 3 and Appendix: `IsExogenousBounded`, `exogenousPhiBound`,
  `abs_exogenousPhi_le`, `IsFeederHeadBounded`, `feederHeadUniformBound`,
  `abs_le_exp_comb_of_hasDerivAt`, `eq_exp_add_integral_of_hasDerivAt`.
* Section 4 and Appendix: `dotProduct_neg_sensitivityMatrix_mulVec`,
  `negDef_sensitivityMatrix`, `dotProduct_sensitivityMatrix_mulVec_neg`,
  `isUnit_sensitivityMatrix`, `det_sensitivityMatrix_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2608_11141

/-! ### 1. Radial feeder power-flow equations and compact voltage output representation -/

section DistFlow

private theorem sum_Iic_eq_ite {N : ℕ} (a : Fin N) (g : Fin N → ℝ) :
    ∑ k ∈ Finset.Iic a, g k = ∑ k : Fin N, if k ≤ a then g k else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext k; simp

private theorem sum_Ici_eq_ite {N : ℕ} (a : Fin N) (g : Fin N → ℝ) :
    ∑ j ∈ Finset.Ici a, g j = ∑ j : Fin N, if a ≤ j then g j else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext j; simp

private theorem fin_backward_sum {N : ℕ} (F : Fin (N + 1) → ℝ) (g : Fin N → ℝ)
    (hstep : ∀ k : Fin N, F k.succ = F k.castSucc + g k) (hlast : F (Fin.last N) = 0) :
    ∀ k : Fin N, F k.castSucc = -∑ j ∈ Finset.Ici k, g j := by
  have haux : ∀ (d : ℕ) (m : Fin (N + 1)), m.val + d = N →
      F m = -∑ j : Fin N with m ≤ j.castSucc, g j := by
    intro d
    induction d with
    | zero =>
      intro m hm
      have hmlast : m = Fin.last N := Fin.ext (by simp [Fin.val_last]; omega)
      subst hmlast
      simp [hlast]
    | succ d ih =>
      intro m hm
      let k : Fin N := ⟨m.val, by omega⟩
      have hkm : k.castSucc = m := Fin.ext rfl
      have hksucc : k.succ.val + d = N := by simp [k]; omega
      have hset : ({j : Fin N | m ≤ j.castSucc} : Finset (Fin N)) =
          insert k ({j : Fin N | k.succ ≤ j.castSucc} : Finset (Fin N)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_iff_val_le_val, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, k]
        omega
      have hnotmem : k ∉ ({j : Fin N | k.succ ≤ j.castSucc} : Finset (Fin N)) := by
        simp [Fin.le_iff_val_le_val]
      have hF : F m = F k.succ - g k := by rw [← hkm, hstep k]; ring
      rw [hF, ih k.succ hksucc, hset, Finset.sum_insert hnotmem]; ring
  intro k
  have hk := haux (N - k.val) k.castSucc (Nat.add_sub_of_le k.isLt.le)
  have hfilter : ({j : Fin N | k.castSucc ≤ j.castSucc} : Finset (Fin N)) = Finset.Ici k := by
    ext j; simp
  rwa [hfilter] at hk

private theorem fin_forward_sum {N : ℕ} (V : Fin (N + 1) → ℝ) (w : Fin N → ℝ)
    (hstep : ∀ k : Fin N, V k.succ = V k.castSucc - w k) (i : Fin N) :
    V i.succ = V 0 - ∑ k ∈ Finset.Iic i, w k := by
  have haux : ∀ (n : ℕ) (hn : n < N),
      V (⟨n, hn⟩ : Fin N).succ = V 0 - ∑ k ∈ Finset.Iic (⟨n, hn⟩ : Fin N), w k := by
    intro n
    induction n with
    | zero =>
      intro hn
      let i₀ : Fin N := ⟨0, hn⟩
      have hcast : i₀.castSucc = 0 := Fin.ext rfl
      have hIic : Finset.Iic i₀ = {i₀} := by
        ext k
        simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_iff_val_le_val, Fin.ext_iff, i₀]
        omega
      rw [hstep i₀, hcast, hIic, Finset.sum_singleton]
    | succ n ih =>
      intro hn
      let i₁ : Fin N := ⟨n + 1, hn⟩
      let i₀ : Fin N := ⟨n, by omega⟩
      have hcast : i₁.castSucc = i₀.succ := Fin.ext rfl
      have hIic : Finset.Iic i₁ = insert i₁ (Finset.Iic i₀) := by
        ext k
        simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff, i₁, i₀]
        omega
      have hnotmem : i₁ ∉ Finset.Iic i₀ := by simp [Fin.le_iff_val_le_val, i₁, i₀]
      rw [hstep i₁, hcast, ih (by omega), hIic, Finset.sum_insert hnotmem]; ring
  exact haux i.val i.isLt

/-- Linearized squared-voltage drop term $\beta_i(r, s) = R_i r + X_i s$ across feeder segment $i$.
-/
noncomputable def branchDrop {N : ℕ} (R X : Fin N → ℝ) (i : Fin N) (r s : ℝ) : ℝ :=
  R i * r + X i * s

/-- Definitional unfolding of `branchDrop` as a two-argument scalar function. -/
theorem branchDrop_def {N : ℕ} (R X : Fin N → ℝ) (i : Fin N) :
    branchDrop R X i = fun r s ↦ R i * r + X i * s := rfl
@[simp, grind =] theorem branchDrop_apply {N : ℕ} (R X : Fin N → ℝ) (i : Fin N) (r s : ℝ) :
    branchDrop R X i r s = R i * r + X i * s := rfl

/-- Linearized squared-voltage drop term $\beta'_i(r, s) = R'_i r + X'_i s$ across customer lateral
segment $i$. -/
noncomputable def lateralDrop {N : ℕ} (R' X' : Fin N → ℝ) (i : Fin N) (r s : ℝ) : ℝ :=
  R' i * r + X' i * s
theorem lateralDrop_def {N : ℕ} (R' X' : Fin N → ℝ) (i : Fin N) :
    lateralDrop R' X' i = fun r s ↦ R' i * r + X' i * s := rfl
@[simp, grind =] theorem lateralDrop_apply {N : ℕ} (R' X' : Fin N → ℝ) (i : Fin N) (r s : ℝ) :
    lateralDrop R' X' i r s = R' i * r + X' i * s := rfl

/-- Net power injection profile $\mathrm{gen}_i - \mathrm{cons}_i$ of each prosumer $i$. -/
noncomputable def netPower {N : ℕ} (gen cons : Fin N → ℝ) (i : Fin N) : ℝ := gen i - cons i
theorem netPower_def {N : ℕ} (gen cons : Fin N → ℝ) :
    netPower gen cons = fun i ↦ gen i - cons i := rfl
@[simp, grind =] theorem netPower_apply {N : ℕ} (gen cons : Fin N → ℝ) (i : Fin N) :
    netPower gen cons i = gen i - cons i := rfl

/-- Lossless Baran–Wu radial feeder power-flow equations with terminal zero-flow boundary condition
$P_N = Q_N = 0$ on a line of $N$ prosumers. -/
def IsRadialDistFlow {N : ℕ} (R X R' X' ρ q : Fin N → ℝ)
    (P Q vHatSq : Fin (N + 1) → ℝ) (vSq : Fin N → ℝ) : Prop :=
  (∀ k : Fin N, P k.succ = P k.castSucc + ρ k) ∧
    (∀ k : Fin N, Q k.succ = Q k.castSucc + q k) ∧
    (P (Fin.last N) = 0 ∧ Q (Fin.last N) = 0) ∧
    (∀ k : Fin N,
      vHatSq k.succ = vHatSq k.castSucc - 2 * branchDrop R X k (P k.castSucc) (Q k.castSucc)) ∧
    (∀ k : Fin N, vHatSq k.succ = vSq k - 2 * lateralDrop R' X' k (ρ k) (q k))
theorem isRadialDistFlow_def {N : ℕ} (R X R' X' ρ q : Fin N → ℝ)
    (P Q vHatSq : Fin (N + 1) → ℝ) (vSq : Fin N → ℝ) :
    IsRadialDistFlow R X R' X' ρ q P Q vHatSq vSq =
      ((∀ k : Fin N, P k.succ = P k.castSucc + ρ k) ∧
        (∀ k : Fin N, Q k.succ = Q k.castSucc + q k) ∧
        (P (Fin.last N) = 0 ∧ Q (Fin.last N) = 0) ∧
        (∀ k : Fin N,
          vHatSq k.succ = vHatSq k.castSucc - 2 * branchDrop R X k (P k.castSucc) (Q k.castSucc)) ∧
        (∀ k : Fin N, vHatSq k.succ = vSq k - 2 * lateralDrop R' X' k (ρ k) (q k))) := rfl
@[simp, grind =] theorem isRadialDistFlow_iff {N : ℕ} {R X R' X' ρ q : Fin N → ℝ}
    {P Q vHatSq : Fin (N + 1) → ℝ} {vSq : Fin N → ℝ} :
    IsRadialDistFlow R X R' X' ρ q P Q vHatSq vSq ↔
      (∀ k : Fin N, P k.succ = P k.castSucc + ρ k) ∧
        (∀ k : Fin N, Q k.succ = Q k.castSucc + q k) ∧
        (P (Fin.last N) = 0 ∧ Q (Fin.last N) = 0) ∧
        (∀ k : Fin N,
          vHatSq k.succ = vHatSq k.castSucc - 2 * branchDrop R X k (P k.castSucc) (Q k.castSucc)) ∧
        (∀ k : Fin N, vHatSq k.succ = vSq k - 2 * lateralDrop R' X' k (ρ k) (q k)) := Iff.rfl

/-- Active branch power balance along feeder segment `k`. -/
theorem IsRadialDistFlow.active_step {N : ℕ} {R X R' X' ρ q : Fin N → ℝ}
    {P Q vHatSq : Fin (N + 1) → ℝ} {vSq : Fin N → ℝ}
    (h : IsRadialDistFlow R X R' X' ρ q P Q vHatSq vSq) (k : Fin N) :
    P k.succ = P k.castSucc + ρ k := h.1 k

/-- Reactive branch power balance along feeder segment `k`. -/
theorem IsRadialDistFlow.reactive_step {N : ℕ} {R X R' X' ρ q : Fin N → ℝ}
    {P Q vHatSq : Fin (N + 1) → ℝ} {vSq : Fin N → ℝ}
    (h : IsRadialDistFlow R X R' X' ρ q P Q vHatSq vSq) (k : Fin N) :
    Q k.succ = Q k.castSucc + q k := h.2.1 k

/-- Terminal active power boundary condition $P_N = 0$. -/
theorem IsRadialDistFlow.active_last {N : ℕ} {R X R' X' ρ q : Fin N → ℝ}
    {P Q vHatSq : Fin (N + 1) → ℝ} {vSq : Fin N → ℝ}
    (h : IsRadialDistFlow R X R' X' ρ q P Q vHatSq vSq) :
    P (Fin.last N) = 0 := h.2.2.1.1

/-- Terminal reactive power boundary condition $Q_N = 0$. -/
theorem IsRadialDistFlow.reactive_last {N : ℕ} {R X R' X' ρ q : Fin N → ℝ}
    {P Q vHatSq : Fin (N + 1) → ℝ} {vSq : Fin N → ℝ}
    (h : IsRadialDistFlow R X R' X' ρ q P Q vHatSq vSq) :
    Q (Fin.last N) = 0 := h.2.2.1.2

/-- Squared-voltage drop across feeder segment `k`. -/
theorem IsRadialDistFlow.feeder_voltage_step {N : ℕ} {R X R' X' ρ q : Fin N → ℝ}
    {P Q vHatSq : Fin (N + 1) → ℝ} {vSq : Fin N → ℝ}
    (h : IsRadialDistFlow R X R' X' ρ q P Q vHatSq vSq) (k : Fin N) :
    vHatSq k.succ = vHatSq k.castSucc - 2 * branchDrop R X k (P k.castSucc) (Q k.castSucc) :=
  h.2.2.2.1 k

/-- Squared-voltage relation across lateral connection line `k`. -/
theorem IsRadialDistFlow.lateral_voltage_step {N : ℕ} {R X R' X' ρ q : Fin N → ℝ}
    {P Q vHatSq : Fin (N + 1) → ℝ} {vSq : Fin N → ℝ}
    (h : IsRadialDistFlow R X R' X' ρ q P Q vHatSq vSq) (k : Fin N) :
    vHatSq k.succ = vSq k - 2 * lateralDrop R' X' k (ρ k) (q k) := h.2.2.2.2 k

/-- Closed-form active branch flow $P_k = -\sum_{j \ge k} \rho_j$ under `IsRadialDistFlow`. -/
theorem IsRadialDistFlow.activeFlow_eq {N : ℕ} {R X R' X' ρ q : Fin N → ℝ}
    {P Q vHatSq : Fin (N + 1) → ℝ} {vSq : Fin N → ℝ}
    (h : IsRadialDistFlow R X R' X' ρ q P Q vHatSq vSq) (k : Fin N) :
    P k.castSucc = -∑ j ∈ Finset.Ici k, ρ j :=
  fin_backward_sum P ρ h.active_step h.active_last k

/-- Closed-form reactive branch flow $Q_k = -\sum_{j \ge k} q_j$ under `IsRadialDistFlow`. -/
theorem IsRadialDistFlow.reactiveFlow_eq {N : ℕ} {R X R' X' ρ q : Fin N → ℝ}
    {P Q vHatSq : Fin (N + 1) → ℝ} {vSq : Fin N → ℝ}
    (h : IsRadialDistFlow R X R' X' ρ q P Q vHatSq vSq) (k : Fin N) :
    Q k.castSucc = -∑ j ∈ Finset.Ici k, q j :=
  fin_backward_sum Q q h.reactive_step h.reactive_last k

/-- Closed-form reactive branch flow $Q_k = \sum_{j \ge k} (q_{c,j} - q_{g,j})$ when net reactive
injection is `netPower q_g q_c`. -/
theorem IsRadialDistFlow.reactiveFlow_netPower_eq {N : ℕ} {R X R' X' ρ q_g q_c : Fin N → ℝ}
    {P Q vHatSq : Fin (N + 1) → ℝ} {vSq : Fin N → ℝ}
    (h : IsRadialDistFlow R X R' X' ρ (netPower q_g q_c) P Q vHatSq vSq) (k : Fin N) :
    Q k.castSucc = ∑ j ∈ Finset.Ici k, (q_c j - q_g j) := by
  rw [h.reactiveFlow_eq k, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [netPower_apply, neg_sub]

/-- Closed-form connection-point squared voltage $\hat v_{i+1}^2$ obtained by summing feeder drops
from the substation head $\hat v_0^2$. -/
theorem IsRadialDistFlow.feederVoltageSq_succ_eq {N : ℕ} {R X R' X' ρ q : Fin N → ℝ}
    {P Q vHatSq : Fin (N + 1) → ℝ} {vSq : Fin N → ℝ}
    (h : IsRadialDistFlow R X R' X' ρ q P Q vHatSq vSq) (i : Fin N) :
    vHatSq i.succ =
      vHatSq 0 - ∑ k ∈ Finset.Iic i, 2 * branchDrop R X k (P k.castSucc) (Q k.castSucc) :=
  fin_forward_sum vHatSq (fun k ↦ 2 * branchDrop R X k (P k.castSucc) (Q k.castSucc))
    h.feeder_voltage_step i

/-- Customer squared voltage $v_{i+1}^2$ expressed from its connection-point squared voltage and
lateral voltage drop. -/
theorem IsRadialDistFlow.customerVoltageSq_eq {N : ℕ} {R X R' X' ρ q : Fin N → ℝ}
    {P Q vHatSq : Fin (N + 1) → ℝ} {vSq : Fin N → ℝ}
    (h : IsRadialDistFlow R X R' X' ρ q P Q vHatSq vSq) (i : Fin N) :
    vSq i = vHatSq i.succ + 2 * lateralDrop R' X' i (ρ i) (q i) := by
  linarith [h.lateral_voltage_step i]

/-- Uniqueness of the radial DistFlow solution `(P, Q, vHatSq, vSq)` for a prescribed feeder-head
squared voltage `vHatSq 0`. -/
theorem IsRadialDistFlow.unique_of_head_eq {N : ℕ} {R X R' X' ρ q : Fin N → ℝ}
    {P₁ Q₁ vHatSq₁ P₂ Q₂ vHatSq₂ : Fin (N + 1) → ℝ} {vSq₁ vSq₂ : Fin N → ℝ}
    (h₁ : IsRadialDistFlow R X R' X' ρ q P₁ Q₁ vHatSq₁ vSq₁)
    (h₂ : IsRadialDistFlow R X R' X' ρ q P₂ Q₂ vHatSq₂ vSq₂)
    (hHead : vHatSq₁ 0 = vHatSq₂ 0) :
    P₁ = P₂ ∧ Q₁ = Q₂ ∧ vHatSq₁ = vHatSq₂ ∧ vSq₁ = vSq₂ := by
  have hP : P₁ = P₂ := by
    ext m; refine Fin.lastCases ?_ (fun k ↦ ?_) m
    · rw [h₁.active_last, h₂.active_last]
    · rw [h₁.activeFlow_eq k, h₂.activeFlow_eq k]
  have hQ : Q₁ = Q₂ := by
    ext m; refine Fin.lastCases ?_ (fun k ↦ ?_) m
    · rw [h₁.reactive_last, h₂.reactive_last]
    · rw [h₁.reactiveFlow_eq k, h₂.reactiveFlow_eq k]
  have hvHat : vHatSq₁ = vHatSq₂ := by
    ext m; refine Fin.cases hHead (fun i ↦ ?_) m
    rw [h₁.feederVoltageSq_succ_eq i, h₂.feederVoltageSq_succ_eq i, hHead, hP, hQ]
  have hvSq : vSq₁ = vSq₂ := by
    ext i; rw [h₁.customerVoltageSq_eq i, h₂.customerVoltageSq_eq i, hvHat]
  exact ⟨hP, hQ, hvHat, hvSq⟩

/-- Constructive existence and uniqueness of `(P, Q, vHatSq, vSq)` satisfying `IsRadialDistFlow`
for any line parameters `(R, X, R', X')`, net power injections `(ρ, q)`, and feeder-head squared
voltage `vHatSq₀`. -/
theorem existsUnique_isRadialDistFlow {N : ℕ} (R X R' X' ρ q : Fin N → ℝ) (vHatSq₀ : ℝ) :
    ∃! sol : (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) × (Fin N → ℝ),
      sol.2.2.1 0 = vHatSq₀ ∧
        IsRadialDistFlow R X R' X' ρ q sol.1 sol.2.1 sol.2.2.1 sol.2.2.2 := by
  let P : Fin (N + 1) → ℝ := fun m ↦ -∑ j : Fin N with m ≤ j.castSucc, ρ j
  let Q : Fin (N + 1) → ℝ := fun m ↦ -∑ j : Fin N with m ≤ j.castSucc, q j
  let vHatSq : Fin (N + 1) → ℝ := fun m ↦
    vHatSq₀ - ∑ k : Fin N with k.succ ≤ m, 2 * branchDrop R X k (P k.castSucc) (Q k.castSucc)
  let vSq : Fin N → ℝ := fun k ↦ vHatSq k.succ + 2 * lateralDrop R' X' k (ρ k) (q k)
  have hHead : vHatSq 0 = vHatSq₀ := by simp [vHatSq]
  have hTailSet : ∀ k : Fin N, ({j : Fin N | k.castSucc ≤ j.castSucc} : Finset (Fin N)) =
      insert k ({j : Fin N | k.succ ≤ j.castSucc} : Finset (Fin N)) := by
    intro k; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_iff_val_le_val, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
  have hTailNotMem : ∀ k : Fin N, k ∉ ({j : Fin N | k.succ ≤ j.castSucc} : Finset (Fin N)) :=
    fun k ↦ by simp [Fin.le_iff_val_le_val]
  have hFlow : IsRadialDistFlow R X R' X' ρ q P Q vHatSq vSq := by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, ⟨by simp [P], by simp [Q]⟩, fun k ↦ ?_, fun k ↦ by simp [vSq]⟩
    · simp only [P]; rw [hTailSet k, Finset.sum_insert (hTailNotMem k)]; ring
    · simp only [Q]; rw [hTailSet k, Finset.sum_insert (hTailNotMem k)]; ring
    · have hset : ({j : Fin N | j.succ ≤ k.succ} : Finset (Fin N)) =
          insert k ({j : Fin N | j.succ ≤ k.castSucc} : Finset (Fin N)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_iff_val_le_val, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
      have hnotmem : k ∉ ({j : Fin N | j.succ ≤ k.castSucc} : Finset (Fin N)) := by
        simp [Fin.le_iff_val_le_val]
      simp only [vHatSq]; rw [hset, Finset.sum_insert hnotmem]; ring
  refine ⟨(P, Q, vHatSq, vSq), ⟨hHead, hFlow⟩, ?_⟩
  rintro ⟨P', Q', vHatSq', vSq'⟩ ⟨hHead', hFlow'⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hFlow'.unique_of_head_eq hFlow (hHead'.trans hHead.symm)
  rfl

/-- Reactive-power voltage sensitivity matrix $H \in \mathbb{R}^{N \times N}$ with entries
$H_{ij} = -2 \sum_{k \le \min(i, j)} X_k - 2 X'_i \mathbf{1}_{\{i = j\}}$. -/
noncomputable def sensitivityMatrix {N : ℕ} (X X' : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ -2 * (∑ k ∈ Finset.Iic (min i j), X k) - if i = j then 2 * X' i else 0
theorem sensitivityMatrix_def {N : ℕ} (X X' : Fin N → ℝ) :
    sensitivityMatrix X X' =
      fun i j ↦ -2 * (∑ k ∈ Finset.Iic (min i j), X k) - if i = j then 2 * X' i else 0 := rfl
@[simp, grind =] theorem sensitivityMatrix_apply {N : ℕ} (X X' : Fin N → ℝ) (i j : Fin N) :
    sensitivityMatrix X X' i j =
      -2 * (∑ k ∈ Finset.Iic (min i j), X k) - if i = j then 2 * X' i else 0 := rfl

/-- Symmetry of the reactive-power sensitivity matrix $H$. -/
theorem sensitivityMatrix_isSymm {N : ℕ} (X X' : Fin N → ℝ) :
    (sensitivityMatrix X X').IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij, min_comm]

/-- Transpose invariance of `sensitivityMatrix`. -/
@[simp] theorem sensitivityMatrix_transpose {N : ℕ} (X X' : Fin N → ℝ) :
    (sensitivityMatrix X X')ᵀ = sensitivityMatrix X X' :=
  sensitivityMatrix_isSymm X X'

/-- Hermitian symmetry of `sensitivityMatrix` over $\mathbb{R}$. -/
theorem sensitivityMatrix_isHermitian {N : ℕ} (X X' : Fin N → ℝ) :
    (sensitivityMatrix X X').IsHermitian := by
  simpa [Matrix.isHermitian_iff_isSymm] using sensitivityMatrix_isSymm X X'

/-- Entrywise absolute sensitivity matrix $\widetilde{H} = |H|$ obtained via
`Matrix.entrywiseAbs`. -/
noncomputable def absSensitivityMatrix {N : ℕ} (X X' : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (sensitivityMatrix X X').entrywiseAbs
theorem absSensitivityMatrix_def {N : ℕ} (X X' : Fin N → ℝ) :
    absSensitivityMatrix X X' = (sensitivityMatrix X X').entrywiseAbs := rfl
@[simp, grind =] theorem absSensitivityMatrix_apply {N : ℕ} (X X' : Fin N → ℝ) (i j : Fin N) :
    absSensitivityMatrix X X' i j = |sensitivityMatrix X X' i j| := by simp [absSensitivityMatrix]

/-- Nonnegativity of every entry of `absSensitivityMatrix`. -/
theorem absSensitivityMatrix_nonneg {N : ℕ} (X X' : Fin N → ℝ) (i j : Fin N) :
    0 ≤ absSensitivityMatrix X X' i j := by
  rw [absSensitivityMatrix_def]; exact norm_nonneg _

/-- Entrywise nonnegativity predicate for `absSensitivityMatrix`. -/
theorem absSensitivityMatrix_isEntrywiseNonneg {N : ℕ} (X X' : Fin N → ℝ) :
    (absSensitivityMatrix X X').IsEntrywiseNonneg :=
  fun i j ↦ absSensitivityMatrix_nonneg X X' i j

/-- Symmetry of `absSensitivityMatrix`. -/
theorem absSensitivityMatrix_isSymm {N : ℕ} (X X' : Fin N → ℝ) :
    (absSensitivityMatrix X X').IsSymm := by
  ext i j
  have h : sensitivityMatrix X X' j i = sensitivityMatrix X X' i j :=
    congr_fun (congr_fun (sensitivityMatrix_transpose X X') i) j
  rw [Matrix.transpose_apply, absSensitivityMatrix_def, Matrix.entrywiseAbs_apply,
    Matrix.entrywiseAbs_apply, h]

/-- Transpose invariance of `absSensitivityMatrix`. -/
@[simp] theorem absSensitivityMatrix_transpose {N : ℕ} (X X' : Fin N → ℝ) :
    (absSensitivityMatrix X X')ᵀ = absSensitivityMatrix X X' :=
  absSensitivityMatrix_isSymm X X'

/-- Componentwise triangle-inequality bound $|(H q_g)_i| \le (\widetilde{H} |q_g|)_i$. -/
theorem abs_sensitivityMatrix_mulVec_le {N : ℕ} (X X' q_g : Fin N → ℝ) (i : Fin N) :
    |(sensitivityMatrix X X' *ᵥ q_g) i| ≤ (absSensitivityMatrix X X' *ᵥ fun j ↦ |q_g j|) i := by
  simpa [absSensitivityMatrix_def, Real.norm_eq_abs] using
    Matrix.entrywiseAbs_mulVec_le (sensitivityMatrix X X') q_g i

/-- Explicit positive-reactance formula
$\widetilde{H}_{ij} = 2 \sum_{k \le \min(i, j)} X_k + 2 X'_i \mathbf{1}_{\{i = j\}}$ when feeder
and lateral reactances are nonnegative. -/
theorem absSensitivityMatrix_apply_of_nonneg {N : ℕ} {X X' : Fin N → ℝ}
    (hX : ∀ k, 0 ≤ X k) (hX' : ∀ k, 0 ≤ X' k) (i j : Fin N) :
    absSensitivityMatrix X X' i j =
      2 * (∑ k ∈ Finset.Iic (min i j), X k) + if i = j then 2 * X' i else 0 := by
  have hsum : 0 ≤ ∑ k ∈ Finset.Iic (min i j), X k := Finset.sum_nonneg fun k _ ↦ hX k
  have hdiag : 0 ≤ (if i = j then 2 * X' i else 0) := by
    split_ifs <;> [linarith [hX' i]; exact le_rfl]
  have hneg : sensitivityMatrix X X' i j ≤ 0 := by rw [sensitivityMatrix_apply]; linarith
  rw [absSensitivityMatrix_apply, abs_of_nonpos hneg, sensitivityMatrix_apply]; ring

/-- For nonnegative reactances, the sensitivity matrix satisfies $H = -\widetilde{H}$. -/
theorem sensitivityMatrix_eq_neg_absSensitivityMatrix {N : ℕ} {X X' : Fin N → ℝ}
    (hX : ∀ k, 0 ≤ X k) (hX' : ∀ k, 0 ≤ X' k) :
    sensitivityMatrix X X' = -absSensitivityMatrix X X' := by
  ext i j
  rw [Matrix.neg_apply, absSensitivityMatrix_apply_of_nonneg hX hX' i j, sensitivityMatrix_apply]
  ring

/-- Exogenous disturbance vector $\phi(\rho, q_c) \in \mathbb{R}^N$ collecting active power
injections $\rho$ and reactive power consumptions $q_c$. -/
noncomputable def exogenousPhi {N : ℕ} (R X R' X' ρ q_c : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦
    (∑ k ∈ Finset.Iic i,
        (2 * X k * (∑ j ∈ Finset.Ici k, q_c j) - 2 * R k * (∑ j ∈ Finset.Ici k, ρ j))) -
      2 * R' i * ρ i + 2 * X' i * q_c i
theorem exogenousPhi_def {N : ℕ} (R X R' X' ρ q_c : Fin N → ℝ) :
    exogenousPhi R X R' X' ρ q_c =
      fun i ↦
        (∑ k ∈ Finset.Iic i,
            (2 * X k * (∑ j ∈ Finset.Ici k, q_c j) - 2 * R k * (∑ j ∈ Finset.Ici k, ρ j))) -
          2 * R' i * ρ i + 2 * X' i * q_c i := rfl
@[simp, grind =] theorem exogenousPhi_apply {N : ℕ} (R X R' X' ρ q_c : Fin N → ℝ) (i : Fin N) :
    exogenousPhi R X R' X' ρ q_c i =
      (∑ k ∈ Finset.Iic i,
          (2 * X k * (∑ j ∈ Finset.Ici k, q_c j) - 2 * R k * (∑ j ∈ Finset.Ici k, ρ j))) -
        2 * R' i * ρ i + 2 * X' i * q_c i := rfl

/-- Compact squared-voltage output map $y = H q_g + \phi + y_0 \mathbf{1}$. -/
noncomputable def voltageOutput {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (q_g φ : Fin N → ℝ)
    (y₀ : ℝ) : Fin N → ℝ :=
  H *ᵥ q_g + φ + fun _ ↦ y₀
theorem voltageOutput_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (q_g φ : Fin N → ℝ) (y₀ : ℝ) :
    voltageOutput H q_g φ y₀ = H *ᵥ q_g + φ + fun _ ↦ y₀ := rfl
@[simp, grind =] theorem voltageOutput_apply {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (q_g φ : Fin N → ℝ) (y₀ : ℝ) (i : Fin N) :
    voltageOutput H q_g φ y₀ i = (H *ᵥ q_g) i + φ i + y₀ := rfl

/-- Componentwise triangle-inequality bound on `voltageOutput` in terms of `absSensitivityMatrix`.
-/
theorem abs_voltageOutput_le {N : ℕ} (X X' q_g φ : Fin N → ℝ) (y₀ : ℝ) (i : Fin N) :
    |voltageOutput (sensitivityMatrix X X') q_g φ y₀ i| ≤
      (absSensitivityMatrix X X' *ᵥ fun j ↦ |q_g j|) i + |φ i| + |y₀| := by
  rw [voltageOutput_apply]
  linarith [abs_add_le ((sensitivityMatrix X X' *ᵥ q_g) i + φ i) y₀,
    abs_add_le ((sensitivityMatrix X X' *ᵥ q_g) i) (φ i),
    abs_sensitivityMatrix_mulVec_le X X' q_g i]

/-- Exact derivation of the compact output equation
$y = H q_g + \phi(\rho, q_c) + y_0 \mathbf{1}$ from the lossless Baran–Wu recursive DistFlow
equations, where $y_0 = \bar v^2 - \hat v_0^2$ and $y_i = \bar v^2 - v_i^2$. -/
theorem IsRadialDistFlow.voltageDiff_eq_voltageOutput {N : ℕ}
    {R X R' X' ρ q_g q_c : Fin N → ℝ} {P Q vHatSq : Fin (N + 1) → ℝ} {vSq : Fin N → ℝ}
    (hFlow : IsRadialDistFlow R X R' X' ρ (netPower q_g q_c) P Q vHatSq vSq) (vBar : ℝ) :
    (fun i ↦ vBar ^ 2 - vSq i) =
      voltageOutput (sensitivityMatrix X X') q_g (exogenousPhi R X R' X' ρ q_c)
        (vBar ^ 2 - vHatSq 0) := by
  ext i
  rw [voltageOutput_apply, exogenousPhi_apply, hFlow.customerVoltageSq_eq i,
    hFlow.feederVoltageSq_succ_eq i]
  have hBranch :
      ∑ k ∈ Finset.Iic i, 2 * branchDrop R X k (P k.castSucc) (Q k.castSucc) =
        (∑ k ∈ Finset.Iic i,
            (2 * X k * (∑ j ∈ Finset.Ici k, q_c j) - 2 * R k * (∑ j ∈ Finset.Ici k, ρ j))) -
          2 * ∑ k ∈ Finset.Iic i, X k * (∑ j ∈ Finset.Ici k, q_g j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [branchDrop_apply, hFlow.activeFlow_eq k, hFlow.reactiveFlow_netPower_eq k,
      Finset.sum_sub_distrib]
    ring
  have hSwap :
      -2 * (∑ k ∈ Finset.Iic i, X k * (∑ j ∈ Finset.Ici k, q_g j)) - 2 * X' i * q_g i =
        (sensitivityMatrix X X' *ᵥ q_g) i := by
    have hDouble :
        ∑ k ∈ Finset.Iic i, X k * (∑ j ∈ Finset.Ici k, q_g j) =
          ∑ j : Fin N, (∑ k ∈ Finset.Iic (min i j), X k) * q_g j := by
      rw [sum_Iic_eq_ite]; simp_rw [sum_Ici_eq_ite, Finset.mul_sum]
      have hite : ∀ k : Fin N,
          (if k ≤ i then ∑ j : Fin N, X k * (if k ≤ j then q_g j else 0) else 0) =
            ∑ j : Fin N, if k ≤ i ∧ k ≤ j then X k * q_g j else 0 := by
        intro k; by_cases hki : k ≤ i
        · simp only [hki, ↓reduceIte, true_and]
          exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
        · simp [hki]
      simp_rw [hite]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sum_Iic_eq_ite, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [le_min_iff]; split_ifs <;> ring
    have hDiag :
        ∑ j : Fin N, (if i = j then 2 * X' i else 0) * q_g j = 2 * X' i * q_g i := by
      refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_ |>.trans (by simp)
      intro j _ hji
      simp [hji.symm]
    rw [hDouble, Matrix.mulVec, dotProduct]
    have hSum :
        ∑ x : Fin N, sensitivityMatrix X X' i x * q_g x =
          (-2 * ∑ x : Fin N, (∑ k ∈ Finset.Iic (min i x), X k) * q_g x) -
            ∑ x : Fin N, (if i = x then 2 * X' i else 0) * q_g x := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sensitivityMatrix_apply]
      ring
    rw [hSum, hDiag]
  rw [hBranch, lateralDrop_apply, netPower_apply]; linarith

end DistFlow

/-! ### 2. Sector-bounded droop control, piecewise-affine droop, and apparent-power headroom -/

section Droop

private theorem clamp_sub_bounds {a b : ℝ} (hab : a ≤ b) (lo hi : ℝ) :
    (0 ≤ max lo (min hi b) - max lo (min hi a) ∧
      max lo (min hi b) - max lo (min hi a) ≤ b - a) ∧
    (0 ≤ min hi (max lo b) - min hi (max lo a) ∧
      min hi (max lo b) - min hi (max lo a) ≤ b - a) := by
  simp only [min_def, max_def]
  split_ifs <;> refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Sector-boundedness and saturation assumption on heterogeneous local droop nonlinearities
$K = (K_1, \dots, K_N)^\top$: difference quotients lie in $[0, d_i]$, $K_i(0) = 0$, and
$|K_i(v)| \le \bar K_i$. -/
def IsSectorBoundedDroop {N : ℕ} (K : Fin N → ℝ → ℝ) (d KBar : Fin N → ℝ) : Prop :=
  (∀ i w v, w ≠ v → (K i w - K i v) / (w - v) ∈ Set.Icc 0 (d i)) ∧
    (∀ i, K i 0 = 0) ∧
    (∀ i v, |K i v| ≤ KBar i)
theorem isSectorBoundedDroop_def {N : ℕ} (K : Fin N → ℝ → ℝ) (d KBar : Fin N → ℝ) :
    IsSectorBoundedDroop K d KBar =
      ((∀ i w v, w ≠ v → (K i w - K i v) / (w - v) ∈ Set.Icc 0 (d i)) ∧
        (∀ i, K i 0 = 0) ∧
        (∀ i v, |K i v| ≤ KBar i)) := rfl
@[simp, grind =] theorem isSectorBoundedDroop_iff {N : ℕ} {K : Fin N → ℝ → ℝ}
    {d KBar : Fin N → ℝ} :
    IsSectorBoundedDroop K d KBar ↔
      (∀ i w v, w ≠ v → (K i w - K i v) / (w - v) ∈ Set.Icc 0 (d i)) ∧
        (∀ i, K i 0 = 0) ∧
        (∀ i v, |K i v| ≤ KBar i) := Iff.rfl

/-- Difference-quotient inclusion in $[0, d_i]$ for distinct inputs. -/
theorem IsSectorBoundedDroop.slope_mem_Icc {N : ℕ} {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ}
    (hK : IsSectorBoundedDroop K d KBar) (i : Fin N) {w v : ℝ} (hwv : w ≠ v) :
    (K i w - K i v) / (w - v) ∈ Set.Icc 0 (d i) := hK.1 i w v hwv

/-- Zero equilibrium property $K_i(0) = 0$ of a sector-bounded droop law. -/
theorem IsSectorBoundedDroop.map_zero {N : ℕ} {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ}
    (hK : IsSectorBoundedDroop K d KBar) (i : Fin N) :
    K i 0 = 0 := hK.2.1 i

/-- Uniform saturation bound $|K_i(v)| \le \bar K_i$ of a sector-bounded droop law. -/
theorem IsSectorBoundedDroop.abs_le_KBar {N : ℕ} {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ}
    (hK : IsSectorBoundedDroop K d KBar) (i : Fin N) (v : ℝ) :
    |K i v| ≤ KBar i := hK.2.2 i v

/-- Nonnegativity of the maximum droop slope $d_i \ge 0$. -/
theorem IsSectorBoundedDroop.d_nonneg {N : ℕ} {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ}
    (hK : IsSectorBoundedDroop K d KBar) (i : Fin N) :
    0 ≤ d i :=
  let hmem := hK.slope_mem_Icc i (one_ne_zero : (1 : ℝ) ≠ 0)
  hmem.1.trans hmem.2

/-- Nonnegativity of the saturation bound $\bar K_i \ge 0$. -/
theorem IsSectorBoundedDroop.KBar_nonneg {N : ℕ} {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ}
    (hK : IsSectorBoundedDroop K d KBar) (i : Fin N) :
    0 ≤ KBar i :=
  (abs_nonneg (K i 0)).trans (hK.abs_le_KBar i 0)

/-- Ordered increment bounds $0 \le K_i(w) - K_i(v) \le d_i (w - v)$ for $v \le w$. -/
theorem IsSectorBoundedDroop.sub_mem_Icc_of_le {N : ℕ} {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ}
    (hK : IsSectorBoundedDroop K d KBar) (i : Fin N) {v w : ℝ} (hvw : v ≤ w) :
    0 ≤ K i w - K i v ∧ K i w - K i v ≤ d i * (w - v) := by
  rcases hvw.eq_or_lt with rfl | hlt
  · simp
  · have hpos : 0 < w - v := sub_pos.mpr hlt
    obtain ⟨hlo, hhi⟩ := hK.slope_mem_Icc i hlt.ne'
    exact ⟨by simpa using (le_div_iff₀ hpos).mp hlo, (div_le_iff₀ hpos).mp hhi⟩

/-- Monotonicity of each local droop nonlinearity $K_i$. -/
theorem IsSectorBoundedDroop.monotone {N : ℕ} {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ}
    (hK : IsSectorBoundedDroop K d KBar) (i : Fin N) :
    Monotone (K i) :=
  fun _ _ hvw ↦ by linarith [(hK.sub_mem_Icc_of_le i hvw).1]

/-- Global Lipschitz bound $|K_i(w) - K_i(v)| \le d_i |w - v|$ for all $w, v \in \mathbb{R}$. -/
theorem IsSectorBoundedDroop.abs_sub_le {N : ℕ} {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ}
    (hK : IsSectorBoundedDroop K d KBar) (i : Fin N) (w v : ℝ) :
    |K i w - K i v| ≤ d i * |w - v| := by
  rcases le_total v w with hvw | hwv
  · obtain ⟨hlo, hhi⟩ := hK.sub_mem_Icc_of_le i hvw
    rwa [abs_of_nonneg hlo, abs_of_nonneg (sub_nonneg.mpr hvw)]
  · obtain ⟨hlo, hhi⟩ := hK.sub_mem_Icc_of_le i hwv
    rwa [← abs_neg (K i w - K i v), neg_sub, abs_of_nonneg hlo,
      ← abs_neg (w - v), neg_sub, abs_of_nonneg (sub_nonneg.mpr hwv)]

/-- Linear sector bound $|K_i(v)| \le d_i |v|$ around the origin. -/
theorem IsSectorBoundedDroop.abs_apply_le {N : ℕ} {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ}
    (hK : IsSectorBoundedDroop K d KBar) (i : Fin N) (v : ℝ) :
    |K i v| ≤ d i * |v| := by
  simpa [hK.map_zero i] using hK.abs_sub_le i v 0

/-- Combined sector-and-saturation bound $|K_i(v)| \le \min(\bar K_i, d_i |v|)$. -/
theorem IsSectorBoundedDroop.abs_apply_le_min {N : ℕ} {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ}
    (hK : IsSectorBoundedDroop K d KBar) (i : Fin N) (v : ℝ) :
    |K i v| ≤ min (KBar i) (d i * |v|) :=
  le_min (hK.abs_le_KBar i v) (hK.abs_apply_le i v)

/-- Continuity of each local droop nonlinearity $K_i$. -/
theorem IsSectorBoundedDroop.continuous {N : ℕ} {K : Fin N → ℝ → ℝ} {d KBar : Fin N → ℝ}
    (hK : IsSectorBoundedDroop K d KBar) (i : Fin N) :
    Continuous (K i) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (d i)) fun w v ↦ ?_).continuous
  simpa [Real.dist_eq, Real.coe_toNNReal (d i) (hK.d_nonneg i)] using hK.abs_sub_le i w v

/-- Standard five-region piecewise-affine droop curve with dead zone $(y_m, y_n]$ and saturation
levels $\pm \bar K$. -/
noncomputable def piecewiseAffineDroop (yMin yM yN yMax KBar y : ℝ) : ℝ :=
  if y ≤ yMin then -KBar
  else if y ≤ yM then -(1 - (y - yMin) / (yM - yMin)) * KBar
  else if y ≤ yN then 0
  else if y ≤ yMax then ((y - yN) / (yMax - yN)) * KBar
  else KBar
theorem piecewiseAffineDroop_def (yMin yM yN yMax KBar : ℝ) :
    piecewiseAffineDroop yMin yM yN yMax KBar = fun y ↦
      if y ≤ yMin then -KBar
      else if y ≤ yM then -(1 - (y - yMin) / (yM - yMin)) * KBar
      else if y ≤ yN then 0
      else if y ≤ yMax then ((y - yN) / (yMax - yN)) * KBar
      else KBar := rfl
@[simp, grind =] theorem piecewiseAffineDroop_apply (yMin yM yN yMax KBar y : ℝ) :
    piecewiseAffineDroop yMin yM yN yMax KBar y =
      if y ≤ yMin then -KBar
      else if y ≤ yM then -(1 - (y - yMin) / (yM - yMin)) * KBar
      else if y ≤ yN then 0
      else if y ≤ yMax then ((y - yN) / (yMax - yN)) * KBar
      else KBar := rfl

private theorem piecewiseAffineDroop_eq_clamped_sum {yMin yM yN yMax KBar : ℝ}
    (hyMin : yMin < yM) (hyMN : yM ≤ yN) (hyMax : yN < yMax) (hKBar : 0 ≤ KBar) (y : ℝ) :
    piecewiseAffineDroop yMin yM yN yMax KBar y =
      max (-KBar) (min 0 (((y - yM) / (yM - yMin)) * KBar)) +
        min KBar (max 0 (((y - yN) / (yMax - yN)) * KBar)) := by
  have hdenL : 0 < yM - yMin := sub_pos.mpr hyMin
  have hdenR : 0 < yMax - yN := sub_pos.mpr hyMax
  rw [piecewiseAffineDroop_apply]
  split_ifs with h₁ h₂ h₃ h₄
  · have hL : ((y - yM) / (yM - yMin)) * KBar ≤ -KBar := by
      nlinarith [(div_le_iff₀ hdenL).mpr (by linarith : y - yM ≤ (-1) * (yM - yMin))]
    have hR : ((y - yN) / (yMax - yN)) * KBar ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hdenR.le) hKBar
    rw [min_eq_right (hL.trans (by linarith)), max_eq_left hL, max_eq_left hR, min_eq_right hKBar,
      add_zero]
  · push Not at h₁
    have hEq : -(1 - (y - yMin) / (yM - yMin)) * KBar = ((y - yM) / (yM - yMin)) * KBar := by
      field_simp [hdenL.ne']; ring
    have hLlo : -KBar ≤ ((y - yM) / (yM - yMin)) * KBar := by
      nlinarith [(le_div_iff₀ hdenL).mpr (by linarith : (-1) * (yM - yMin) ≤ y - yM)]
    have hLhi : ((y - yM) / (yM - yMin)) * KBar ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hdenL.le) hKBar
    have hR : ((y - yN) / (yMax - yN)) * KBar ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hdenR.le) hKBar
    rw [hEq, min_eq_right hLhi, max_eq_right hLlo, max_eq_left hR, min_eq_right hKBar, add_zero]
  · push Not at h₁ h₂
    have hL : 0 ≤ ((y - yM) / (yM - yMin)) * KBar :=
      mul_nonneg (div_nonneg (by linarith) hdenL.le) hKBar
    have hR : ((y - yN) / (yMax - yN)) * KBar ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hdenR.le) hKBar
    rw [min_eq_left hL, max_eq_right (by linarith), max_eq_left hR, min_eq_right hKBar, add_zero]
  · push Not at h₁ h₂ h₃
    have hL : 0 ≤ ((y - yM) / (yM - yMin)) * KBar :=
      mul_nonneg (div_nonneg (by linarith) hdenL.le) hKBar
    have hRlo : 0 ≤ ((y - yN) / (yMax - yN)) * KBar :=
      mul_nonneg (div_nonneg (by linarith) hdenR.le) hKBar
    have hRhi : ((y - yN) / (yMax - yN)) * KBar ≤ KBar := by
      nlinarith [(div_le_iff₀ hdenR).mpr (by linarith : y - yN ≤ 1 * (yMax - yN))]
    rw [min_eq_left hL, max_eq_right (by linarith), max_eq_right hRlo, min_eq_right hRhi, zero_add]
  · push Not at h₁ h₂ h₃ h₄
    have hL : 0 ≤ ((y - yM) / (yM - yMin)) * KBar :=
      mul_nonneg (div_nonneg (by linarith) hdenL.le) hKBar
    have hRhi : KBar ≤ ((y - yN) / (yMax - yN)) * KBar := by
      nlinarith [(le_div_iff₀ hdenR).mpr (by linarith : 1 * (yMax - yN) ≤ y - yN)]
    rw [min_eq_left hL, max_eq_right (by linarith), max_eq_right (hKBar.trans hRhi),
      min_eq_left hRhi, zero_add]

/-- Zero-at-zero property of `piecewiseAffineDroop` whenever $y_{\min} < y_m \le 0 \le y_n$. -/
theorem piecewiseAffineDroop_zero {yMin yM yN yMax : ℝ} (hyMin : yMin < yM) (hyM : yM ≤ 0)
    (hyN : 0 ≤ yN) (KBar : ℝ) :
    piecewiseAffineDroop yMin yM yN yMax KBar 0 = 0 := by
  have h1 : ¬((0 : ℝ) ≤ yMin) := by linarith
  rw [piecewiseAffineDroop_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
  by_cases h2 : (0 : ℝ) ≤ yM
  · have hyM0 : yM = 0 := le_antisymm hyM h2
    have hne : -yMin ≠ 0 := by linarith
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]; simp [hyM0, div_self hne]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_left_iff.mpr fun h ↦ absurd hyN h]

/-- Exact parameter characterization for a heterogeneous family of dead-zone `piecewiseAffineDroop`
curves to satisfy `IsSectorBoundedDroop`. -/
theorem isSectorBoundedDroop_piecewiseAffineDroop_iff {N : ℕ}
    {yMin yM yN yMax KBar d : Fin N → ℝ}
    (hyMin : ∀ i, yMin i < yM i) (hyM : ∀ i, yM i ≤ 0)
    (hyN : ∀ i, 0 ≤ yN i) (hyMax : ∀ i, yN i < yMax i) :
    IsSectorBoundedDroop
        (fun i ↦ piecewiseAffineDroop (yMin i) (yM i) (yN i) (yMax i) (KBar i)) d KBar ↔
      ∀ i, 0 ≤ KBar i ∧ KBar i ≤ d i * (yM i - yMin i) ∧ KBar i ≤ d i * (yMax i - yN i) := by
  let K : Fin N → ℝ → ℝ :=
    fun i ↦ piecewiseAffineDroop (yMin i) (yM i) (yN i) (yMax i) (KBar i)
  constructor
  · intro hK i
    have hKBar : 0 ≤ KBar i := hK.KBar_nonneg i
    have hL : KBar i ≤ d i * (yM i - yMin i) := by
      have hsub := (hK.sub_mem_Icc_of_le i (hyMin i).le).2
      have hvalMin : K i (yMin i) = -KBar i := by simp [K]
      have hvalM : K i (yM i) = 0 := by
        have hnot : ¬(yM i ≤ yMin i) := not_le.mpr (hyMin i)
        have hden : yM i - yMin i ≠ 0 := sub_ne_zero.mpr (hyMin i).ne'
        simp [K, hnot, div_self hden]
      linarith
    have hR : KBar i ≤ d i * (yMax i - yN i) := by
      have hsub := (hK.sub_mem_Icc_of_le i (hyMax i).le).2
      have hvalN : K i (yN i) = 0 := by
        have hnotMin : ¬(yN i ≤ yMin i) := by linarith [hyMin i, hyM i, hyN i]
        by_cases hNM : yN i ≤ yM i
        · have heq : yN i = yM i := le_antisymm hNM ((hyM i).trans (hyN i))
          have hnotM : ¬(yM i ≤ yMin i) := not_le.mpr (hyMin i)
          have hden : yM i - yMin i ≠ 0 := sub_ne_zero.mpr (hyMin i).ne'
          simp [K, heq, hnotM, div_self hden]
        · simp [K, hnotMin, hNM]
      have hvalMax : K i (yMax i) = KBar i := by
        have h1 : ¬(yMax i ≤ yMin i) := by linarith [hyMin i, hyM i, hyN i, hyMax i]
        have h2 : ¬(yMax i ≤ yM i) := by linarith [hyM i, hyN i, hyMax i]
        have h3 : ¬(yMax i ≤ yN i) := not_le.mpr (hyMax i)
        have hden : yMax i - yN i ≠ 0 := sub_ne_zero.mpr (hyMax i).ne'
        simp [K, h1, h2, h3, div_self hden]
      linarith
    exact ⟨hKBar, hL, hR⟩
  · intro hCond
    have hSlopeMul : ∀ {Δ a b c dVal : ℝ}, 0 < Δ → a ≤ b → c ≤ dVal * Δ →
        ((b - a) / Δ) * c ≤ dVal * (b - a) := by
      intro Δ a b c dVal hΔ hab hc
      rw [div_mul_eq_mul_div, div_le_iff₀ hΔ]
      have hmul := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hab)
      linarith
    have hStep : ∀ (i : Fin N) {v w : ℝ}, v ≤ w →
        0 ≤ K i w - K i v ∧ K i w - K i v ≤ d i * (w - v) := by
      intro i v w hvw
      obtain ⟨hKBar, hLslope, hRslope⟩ := hCond i
      have hyMN : yM i ≤ yN i := (hyM i).trans (hyN i)
      have hdenL : 0 < yM i - yMin i := sub_pos.mpr (hyMin i)
      have hdenR : 0 < yMax i - yN i := sub_pos.mpr (hyMax i)
      have hLeftSeg : ∀ {a b : ℝ}, a ≤ b → b ≤ yM i →
          0 ≤ K i b - K i a ∧ K i b - K i a ≤ d i * (b - a) := by
        intro a b hab hbM
        have haR : ((a - yN i) / (yMax i - yN i)) * KBar i ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hdenR.le) hKBar
        have hbR : ((b - yN i) / (yMax i - yN i)) * KBar i ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hdenR.le) hKBar
        have hKa := piecewiseAffineDroop_eq_clamped_sum (hyMin i) hyMN (hyMax i) hKBar a
        have hKb := piecewiseAffineDroop_eq_clamped_sum (hyMin i) hyMN (hyMax i) hKBar b
        rw [max_eq_left haR, min_eq_right hKBar, add_zero] at hKa
        rw [max_eq_left hbR, min_eq_right hKBar, add_zero] at hKb
        have haff : ((a - yM i) / (yM i - yMin i)) * KBar i ≤
            ((b - yM i) / (yM i - yMin i)) * KBar i :=
          mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hdenL).mpr (by linarith)) hKBar
        obtain ⟨hlo, hhi⟩ := (clamp_sub_bounds haff (-KBar i) 0).1
        dsimp only [K]; rw [hKa, hKb]
        refine ⟨hlo, hhi.trans ?_⟩
        convert hSlopeMul hdenL hab hLslope using 1; ring
      have hRightSeg : ∀ {a b : ℝ}, yM i ≤ a → a ≤ b →
          0 ≤ K i b - K i a ∧ K i b - K i a ≤ d i * (b - a) := by
        intro a b haM hab
        have haL : 0 ≤ ((a - yM i) / (yM i - yMin i)) * KBar i :=
          mul_nonneg (div_nonneg (by linarith) hdenL.le) hKBar
        have hbL : 0 ≤ ((b - yM i) / (yM i - yMin i)) * KBar i :=
          mul_nonneg (div_nonneg (by linarith) hdenL.le) hKBar
        have hKa := piecewiseAffineDroop_eq_clamped_sum (hyMin i) hyMN (hyMax i) hKBar a
        have hKb := piecewiseAffineDroop_eq_clamped_sum (hyMin i) hyMN (hyMax i) hKBar b
        rw [min_eq_left haL, max_eq_right (by linarith), zero_add] at hKa
        rw [min_eq_left hbL, max_eq_right (by linarith), zero_add] at hKb
        have haff : ((a - yN i) / (yMax i - yN i)) * KBar i ≤
            ((b - yN i) / (yMax i - yN i)) * KBar i :=
          mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hdenR).mpr (by linarith)) hKBar
        obtain ⟨hlo, hhi⟩ := (clamp_sub_bounds haff 0 (KBar i)).2
        dsimp only [K]; rw [hKa, hKb]
        refine ⟨hlo, hhi.trans ?_⟩
        convert hSlopeMul hdenR hab hRslope using 1; ring
      by_cases hwM : w ≤ yM i
      · exact hLeftSeg hvw hwM
      · by_cases hvM : yM i ≤ v
        · exact hRightSeg hvM hvw
        · push Not at hwM hvM
          obtain ⟨hlo₁, hhi₁⟩ := hLeftSeg hvM.le le_rfl
          obtain ⟨hlo₂, hhi₂⟩ := hRightSeg le_rfl hwM.le
          constructor <;> linarith
    refine ⟨?_, fun i ↦ piecewiseAffineDroop_zero (hyMin i) (hyM i) (hyN i) (KBar i), ?_⟩
    · intro i w v hwv
      rcases lt_or_gt_of_ne hwv with hlt | hgt
      · obtain ⟨hlo, hhi⟩ := hStep i hlt.le
        have hq : (K i w - K i v) / (w - v) = (K i v - K i w) / (v - w) := by
          rw [← neg_div_neg_eq, neg_sub, neg_sub]
        have hpos : 0 < v - w := sub_pos.mpr hlt
        rw [hq]; exact ⟨div_nonneg hlo hpos.le, (div_le_iff₀ hpos).mpr hhi⟩
      · obtain ⟨hlo, hhi⟩ := hStep i hgt.le
        have hpos : 0 < w - v := sub_pos.mpr hgt
        exact ⟨div_nonneg hlo hpos.le, (div_le_iff₀ hpos).mpr hhi⟩
    · intro i v
      obtain ⟨hKBar, _, _⟩ := hCond i
      have hyMN : yM i ≤ yN i := (hyM i).trans (hyN i)
      have hdenL : 0 < yM i - yMin i := sub_pos.mpr (hyMin i)
      have hdenR : 0 < yMax i - yN i := sub_pos.mpr (hyMax i)
      dsimp only [K]
      rw [piecewiseAffineDroop_eq_clamped_sum (hyMin i) hyMN (hyMax i) hKBar v]
      rcases le_total v (yM i) with hvM | hvM
      · have hvR : ((v - yN i) / (yMax i - yN i)) * KBar i ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hdenR.le) hKBar
        rw [max_eq_left hvR, min_eq_right hKBar, add_zero, abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) ((min_le_left _ _).trans hKBar)⟩
      · have hvL : 0 ≤ ((v - yM i) / (yM i - yMin i)) * KBar i :=
          mul_nonneg (div_nonneg (by linarith) hdenL.le) hKBar
        rw [min_eq_left hvL, max_eq_right (by linarith), zero_add, abs_le]
        exact ⟨le_min (by linarith) ((by linarith : -KBar i ≤ 0).trans (le_max_left 0 _)),
          min_le_left _ _⟩

/-- Inverter reactive-power capability headroom $\sqrt{\bar s^2 - (\rho_g^{\max})^2}$ given
apparent-power rating $\bar s$ and peak active power $\rho_g^{\max}$. -/
noncomputable def reactiveHeadroom (sBar ρMax : ℝ) : ℝ := Real.sqrt (sBar ^ 2 - ρMax ^ 2)
theorem reactiveHeadroom_def :
    reactiveHeadroom = fun sBar ρMax ↦ Real.sqrt (sBar ^ 2 - ρMax ^ 2) := rfl
@[simp, grind =] theorem reactiveHeadroom_apply (sBar ρMax : ℝ) :
    reactiveHeadroom sBar ρMax = Real.sqrt (sBar ^ 2 - ρMax ^ 2) := rfl

/-- Nonnegativity of `reactiveHeadroom`. -/
theorem reactiveHeadroom_nonneg (sBar ρMax : ℝ) :
    0 ≤ reactiveHeadroom sBar ρMax := Real.sqrt_nonneg _

/-- Apparent-power rating feasibility $\rho_g^2 + q_g^2 \le \bar s^2$ whenever
$|\rho_g| \le \rho_{\max} \le \bar s$ and $|q_g|$ is bounded by `reactiveHeadroom sBar ρMax`. -/
theorem sq_add_sq_le_of_abs_le_reactiveHeadroom {sBar ρMax ρ_g q_g : ℝ}
    (hρ : |ρ_g| ≤ ρMax) (hle : ρMax ≤ sBar) (hq : |q_g| ≤ reactiveHeadroom sBar ρMax) :
    ρ_g ^ 2 + q_g ^ 2 ≤ sBar ^ 2 := by
  have hρMax : 0 ≤ ρMax := (abs_nonneg ρ_g).trans hρ
  have hρSq : ρ_g ^ 2 ≤ ρMax ^ 2 := by nlinarith [sq_abs ρ_g, abs_nonneg ρ_g]
  have hdiff : 0 ≤ sBar ^ 2 - ρMax ^ 2 := by nlinarith
  have hqSq : q_g ^ 2 ≤ sBar ^ 2 - ρMax ^ 2 := by
    rw [reactiveHeadroom_apply] at hq
    have hsq := pow_le_pow_left₀ (abs_nonneg q_g) hq 2
    rwa [sq_abs, Real.sq_sqrt hdiff] at hsq
  linarith

/-- Converse apparent-power capability bound: $\rho_g^2 + q_g^2 \le \bar s^2$ implies
$|q_g| \le \sqrt{\bar s^2 - \rho_g^2}$ (`reactiveHeadroom`). -/
theorem abs_le_reactiveHeadroom_of_sq_add_sq_le {sBar ρ_g q_g : ℝ}
    (hCap : ρ_g ^ 2 + q_g ^ 2 ≤ sBar ^ 2) :
    |q_g| ≤ reactiveHeadroom sBar ρ_g := by
  rw [reactiveHeadroom_apply, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)

end Droop

/-! ### 3. Inverter state dynamics and first-order scalar differential inequalities -/

section Dynamics

/-- First-order inverter reactive-power droop trajectory
$\dot q_{g,i}(t) = -(1/\tau_i) q_{g,i}(t) + (1/\tau_i) K_i(y_i(t))$ for all $t \ge 0$ and
$i \in \mathcal{N}$. -/
def IsDroopTrajectory {N : ℕ} (τ : Fin N → ℝ) (K : Fin N → ℝ → ℝ)
    (y q_g : ℝ → Fin N → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ i : Fin N,
    HasDerivAt (fun s ↦ q_g s i) (-(1 / τ i) * q_g t i + (1 / τ i) * K i (y t i)) t
theorem isDroopTrajectory_def {N : ℕ} (τ : Fin N → ℝ) (K : Fin N → ℝ → ℝ)
    (y q_g : ℝ → Fin N → ℝ) :
    IsDroopTrajectory τ K y q_g =
      (∀ t ≥ 0, ∀ i : Fin N,
        HasDerivAt (fun s ↦ q_g s i) (-(1 / τ i) * q_g t i + (1 / τ i) * K i (y t i)) t) := rfl
@[simp, grind =] theorem isDroopTrajectory_iff {N : ℕ} {τ : Fin N → ℝ} {K : Fin N → ℝ → ℝ}
    {y q_g : ℝ → Fin N → ℝ} :
    IsDroopTrajectory τ K y q_g ↔
      ∀ t ≥ 0, ∀ i : Fin N,
        HasDerivAt (fun s ↦ q_g s i) (-(1 / τ i) * q_g t i + (1 / τ i) * K i (y t i)) t := Iff.rfl

/-- Nonsingularity of the diagonal time-constant matrix $T = \mathrm{diag}(\tau)$ when all
$\tau_i \ne 0$. -/
theorem isUnit_diagonal_timeConstant {N : ℕ} {τ : Fin N → ℝ} (hτ : ∀ i, τ i ≠ 0) :
    IsUnit (Matrix.diagonal τ) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
  exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hτ i)

/-- Equivalence of `IsDroopTrajectory` with the componentwise matrix equation
$\dot q_g(t) = -T^{-1} q_g(t) + T^{-1} K(y(t))$ where $T = \mathrm{diag}(\tau)$ has nonzero
diagonal entries. -/
theorem isDroopTrajectory_iff_diagonal_inv {N : ℕ} {τ : Fin N → ℝ} (hτ : ∀ i, τ i ≠ 0)
    (K : Fin N → ℝ → ℝ) (y q_g : ℝ → Fin N → ℝ) :
    IsDroopTrajectory τ K y q_g ↔
      ∀ t ≥ 0, ∀ i : Fin N,
        HasDerivAt (fun s ↦ q_g s i)
          ((-((Matrix.diagonal τ)⁻¹ *ᵥ q_g t) +
              (Matrix.diagonal τ)⁻¹ *ᵥ fun j ↦ K j (y t j)) i) t := by
  let u : (Fin N → ℝ)ˣ :=
    ⟨τ, fun j ↦ (τ j)⁻¹, funext fun j ↦ mul_inv_cancel₀ (hτ j),
      funext fun j ↦ inv_mul_cancel₀ (hτ j)⟩
  have hinv : Ring.inverse τ = fun j ↦ (τ j)⁻¹ := Ring.inverse_unit u
  have hrhs : ∀ t (i : Fin N),
      (-((Matrix.diagonal τ)⁻¹ *ᵥ q_g t) +
          (Matrix.diagonal τ)⁻¹ *ᵥ fun j ↦ K j (y t j)) i =
        -(1 / τ i) * q_g t i + (1 / τ i) * K i (y t i) := by
    intro t i
    rw [Matrix.inv_diagonal, hinv]
    simp [Matrix.mulVec_diagonal, one_div]
  simp_rw [isDroopTrajectory_iff, hrhs]

/-- Vector-valued `HasDerivAt` equivalence for `IsDroopTrajectory` in compact form
$\dot q_g(t) = -T^{-1} q_g(t) + T^{-1} K(y(t))$ when $\tau_i \ne 0$. -/
theorem isDroopTrajectory_iff_hasDerivAt_pi {N : ℕ} {τ : Fin N → ℝ} (hτ : ∀ i, τ i ≠ 0)
    (K : Fin N → ℝ → ℝ) (y q_g : ℝ → Fin N → ℝ) :
    IsDroopTrajectory τ K y q_g ↔
      ∀ t ≥ 0,
        HasDerivAt q_g
          (-((Matrix.diagonal τ)⁻¹ *ᵥ q_g t) +
              (Matrix.diagonal τ)⁻¹ *ᵥ fun j ↦ K j (y t j)) t := by
  rw [isDroopTrajectory_iff_diagonal_inv hτ]
  exact forall₂_congr fun t _ ↦ hasDerivAt_pi.symm

private theorem le_exp_comb_of_hasDerivAt_upper {τ M t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t)
    {f u : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Icc 0 t, HasDerivAt f (-(1 / τ) * f s + (1 / τ) * u s) s)
    (hu : ∀ s ∈ Set.Icc 0 t, u s ≤ M) :
    f t ≤ Real.exp (-t / τ) * f 0 + (1 - Real.exp (-t / τ)) * M := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (s / τ) * (f s - M)
  let g' : ℝ → ℝ := fun s ↦ (1 / τ) * Real.exp (s / τ) * (u s - M)
  have hgDeriv : ∀ s ∈ Set.Icc 0 t, HasDerivAt g (g' s) s := by
    intro s hs
    have hexp : HasDerivAt (fun r ↦ Real.exp (r / τ)) (Real.exp (s / τ) * (1 / τ)) s :=
      ((hasDerivAt_id' s).div_const τ).exp
    have hsub : HasDerivAt (fun r ↦ f r - M) (-(1 / τ) * f s + (1 / τ) * u s) s := by
      simpa using (hf s hs).sub_const M
    exact (hexp.mul hsub).congr_deriv (by simp only [g']; ring)
  have hgCont : ContinuousOn g (Set.Icc 0 t) :=
    fun s hs ↦ (hgDeriv s hs).continuousAt.continuousWithinAt
  have hgLe : g t ≤ g 0 := by
    refine image_le_of_deriv_right_le_deriv_boundary (B := fun _ ↦ g 0) (B' := fun _ ↦ 0) hgCont
      (fun s hs ↦ (hgDeriv s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt) le_rfl
      continuousOn_const (fun s _ ↦ hasDerivWithinAt_const s (Set.Ici s) (g 0))
      (fun s hs ↦ ?_) ⟨ht, le_rfl⟩
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (Real.exp_pos _).le)
      (sub_nonpos.mpr (hu s (Set.Ico_subset_Icc_self hs)))
  have hmul := mul_le_mul_of_nonneg_left hgLe (Real.exp_pos (-t / τ)).le
  have hexpCancel : Real.exp (-t / τ) * Real.exp (t / τ) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have htEq : Real.exp (-t / τ) * g t = f t - M := by
    calc
      Real.exp (-t / τ) * (Real.exp (t / τ) * (f t - M)) =
          (Real.exp (-t / τ) * Real.exp (t / τ)) * (f t - M) := by ring
      _ = f t - M := by rw [hexpCancel, one_mul]
  have h0Eq : Real.exp (-t / τ) * g 0 = Real.exp (-t / τ) * (f 0 - M) := by simp [g]
  linarith

/-- Scalar first-order linearly damped differential inequality bound: if
$\dot f(s) = -(1/\tau) f(s) + (1/\tau) u(s)$ and $|u(s)| \le M$ on $[0, t]$ with $\tau > 0$, then
$|f(t)| \le \exp(-t/\tau) |f(0)| + (1 - \exp(-t/\tau)) M$. -/
theorem abs_le_exp_comb_of_hasDerivAt {τ M t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) {f u : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Icc 0 t, HasDerivAt f (-(1 / τ) * f s + (1 / τ) * u s) s)
    (hu : ∀ s ∈ Set.Icc 0 t, |u s| ≤ M) :
    |f t| ≤ Real.exp (-t / τ) * |f 0| + (1 - Real.exp (-t / τ)) * M := by
  have hexpNonneg : 0 ≤ Real.exp (-t / τ) := (Real.exp_pos _).le
  have hPos : f t ≤ Real.exp (-t / τ) * |f 0| + (1 - Real.exp (-t / τ)) * M := by
    have h₁ := le_exp_comb_of_hasDerivAt_upper hτ ht hf fun s hs ↦ (le_abs_self _).trans (hu s hs)
    have h₂ := mul_le_mul_of_nonneg_left (le_abs_self (f 0)) hexpNonneg
    linarith
  have hNeg : -f t ≤ Real.exp (-t / τ) * |f 0| + (1 - Real.exp (-t / τ)) * M := by
    have hfNeg : ∀ s ∈ Set.Icc 0 t,
        HasDerivAt (fun r ↦ -f r) (-(1 / τ) * (-f s) + (1 / τ) * (-u s)) s :=
      fun s hs ↦ (hf s hs).neg.congr_deriv (by ring)
    have h₁ := le_exp_comb_of_hasDerivAt_upper hτ ht hfNeg
      fun s hs ↦ (neg_le_abs _).trans (hu s hs)
    have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs (f 0)) hexpNonneg
    linarith
  exact abs_le.mpr ⟨by linarith, hPos⟩

/-- Uniform envelope consequence $|f(t)| \le \max(|f(0)|, M)$ for a linearly damped scalar
differential equation with input bounded by $M$ on $[0, t]$. -/
theorem abs_le_max_of_hasDerivAt {τ M t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) {f u : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Icc 0 t, HasDerivAt f (-(1 / τ) * f s + (1 / τ) * u s) s)
    (hu : ∀ s ∈ Set.Icc 0 t, |u s| ≤ M) :
    |f t| ≤ max |f 0| M := by
  have hcomb := abs_le_exp_comb_of_hasDerivAt hτ ht hf hu
  have hexpNonneg : 0 ≤ Real.exp (-t / τ) := (Real.exp_pos _).le
  have hexpLeOne : Real.exp (-t / τ) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le)
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left |f 0| M) hexpNonneg
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right |f 0| M)
    (by linarith : 0 ≤ 1 - Real.exp (-t / τ))
  linarith

/-- Componentwise exponential comparison bound along an `IsDroopTrajectory` whenever $|K_i(y_i(s))|
\le M$ on $[0, t]$. -/
theorem IsDroopTrajectory.abs_le_exp_comb {N : ℕ} {τ : Fin N → ℝ} {K : Fin N → ℝ → ℝ}
    {y q_g : ℝ → Fin N → ℝ} (hTraj : IsDroopTrajectory τ K y q_g) {i : Fin N} (hτ : 0 < τ i)
    {t M : ℝ} (ht : 0 ≤ t) (hK : ∀ s ∈ Set.Icc 0 t, |K i (y s i)| ≤ M) :
    |q_g t i| ≤ Real.exp (-t / τ i) * |q_g 0 i| + (1 - Real.exp (-t / τ i)) * M :=
  abs_le_exp_comb_of_hasDerivAt hτ ht (fun s hs ↦ hTraj s hs.1 i) hK

/-- Variation-of-constants integral representation
$f(t) = \exp(-t/\tau) f(0) + (1/\tau) \int_0^t \exp(-(t-s)/\tau) u(s)\,ds$ for a continuous input
$u$ on $[0, t]$. -/
theorem eq_exp_add_integral_of_hasDerivAt {τ t : ℝ} (ht : 0 ≤ t) {f u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 t))
    (hf : ∀ s ∈ Set.Icc 0 t, HasDerivAt f (-(1 / τ) * f s + (1 / τ) * u s) s) :
    f t = Real.exp (-t / τ) * f 0 +
      (1 / τ) * ∫ s in (0 : ℝ)..t, Real.exp (-(t - s) / τ) * u s := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (s / τ) * f s
  let F' : ℝ → ℝ := fun s ↦ (1 / τ) * Real.exp (s / τ) * u s
  have huIcc : Set.uIcc 0 t = Set.Icc 0 t := Set.uIcc_of_le ht
  have hDeriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt F (F' s) s := by
    rw [huIcc]; intro s hs
    have hexp : HasDerivAt (fun r ↦ Real.exp (r / τ)) (Real.exp (s / τ) * (1 / τ)) s :=
      ((hasDerivAt_id' s).div_const τ).exp
    exact (hexp.mul (hf s hs)).congr_deriv (by simp only [F']; ring)
  have hContF' : ContinuousOn F' (Set.uIcc 0 t) := by
    rw [huIcc]
    have hexpCont : ContinuousOn (fun s ↦ (1 / τ) * Real.exp (s / τ)) (Set.Icc 0 t) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const τ))).continuousOn
    exact hexpCont.mul hu
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hContF'.intervalIntegrable
  have hF0 : F 0 = f 0 := by simp [F]
  have hexpCancel : Real.exp (-t / τ) * Real.exp (t / τ) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hft : f t = Real.exp (-t / τ) * F 0 + Real.exp (-t / τ) * ∫ s in (0 : ℝ)..t, F' s := by
    have hmul := congrArg (Real.exp (-t / τ) * ·) hFTC.symm
    have hFt : Real.exp (-t / τ) * F t = f t := by
      calc
        Real.exp (-t / τ) * (Real.exp (t / τ) * f t) =
            (Real.exp (-t / τ) * Real.exp (t / τ)) * f t := by ring
        _ = f t := by rw [hexpCancel, one_mul]
    linarith
  rw [hft, hF0]; congr 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [F']
  have hexpDiff : Real.exp (-t / τ) * Real.exp (s / τ) = Real.exp (-(t - s) / τ) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    Real.exp (-t / τ) * (1 / τ * Real.exp (s / τ) * u s) =
        1 / τ * ((Real.exp (-t / τ) * Real.exp (s / τ)) * u s) := by ring
    _ = 1 / τ * (Real.exp (-(t - s) / τ) * u s) := by rw [hexpDiff]

end Dynamics

/-! ### 4. Exogenous and feeder-head bounds and affine vertex envelope characterizations -/

section ExogenousAndEnvelopes

/-- Uniform componentwise boundedness of net active power injections $\rho(t)$ and reactive load
consumptions $q_c(t)$ for all $t \ge 0$. -/
def IsExogenousBounded {N : ℕ} (ρ q_c : ℝ → Fin N → ℝ) (ρBar qcBar : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ ρBar i) ∧ (∀ i, 0 ≤ qcBar i) ∧
    ∀ t ≥ 0, ∀ i, |ρ t i| ≤ ρBar i ∧ |q_c t i| ≤ qcBar i

/-- Definitional unfolding of `IsExogenousBounded`. -/
theorem isExogenousBounded_def {N : ℕ} (ρ q_c : ℝ → Fin N → ℝ) (ρBar qcBar : Fin N → ℝ) :
    IsExogenousBounded ρ q_c ρBar qcBar =
      ((∀ i, 0 ≤ ρBar i) ∧ (∀ i, 0 ≤ qcBar i) ∧
        ∀ t ≥ 0, ∀ i, |ρ t i| ≤ ρBar i ∧ |q_c t i| ≤ qcBar i) := rfl

/-- Characterization of `IsExogenousBounded`. -/
@[simp, grind =]
theorem isExogenousBounded_iff {N : ℕ} {ρ q_c : ℝ → Fin N → ℝ} {ρBar qcBar : Fin N → ℝ} :
    IsExogenousBounded ρ q_c ρBar qcBar ↔
      (∀ i, 0 ≤ ρBar i) ∧ (∀ i, 0 ≤ qcBar i) ∧
        ∀ t ≥ 0, ∀ i, |ρ t i| ≤ ρBar i ∧ |q_c t i| ≤ qcBar i := Iff.rfl

/-- Nonnegativity of $\bar\rho_i$ under `IsExogenousBounded`. -/
theorem IsExogenousBounded.ρBar_nonneg {N : ℕ} {ρ q_c : ℝ → Fin N → ℝ} {ρBar qcBar : Fin N → ℝ}
    (h : IsExogenousBounded ρ q_c ρBar qcBar) (i : Fin N) :
    0 ≤ ρBar i := h.1 i

/-- Nonnegativity of $\bar q_{c,i}$ under `IsExogenousBounded`. -/
theorem IsExogenousBounded.qcBar_nonneg {N : ℕ} {ρ q_c : ℝ → Fin N → ℝ} {ρBar qcBar : Fin N → ℝ}
    (h : IsExogenousBounded ρ q_c ρBar qcBar) (i : Fin N) :
    0 ≤ qcBar i := h.2.1 i

/-- Pointwise bound $|\rho_i(t)| \le \bar\rho_i$ for $t \ge 0$. -/
theorem IsExogenousBounded.abs_ρ_le {N : ℕ} {ρ q_c : ℝ → Fin N → ℝ} {ρBar qcBar : Fin N → ℝ}
    (h : IsExogenousBounded ρ q_c ρBar qcBar) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    |ρ t i| ≤ ρBar i := (h.2.2 t ht i).1

/-- Pointwise bound $|q_{c,i}(t)| \le \bar q_{c,i}$ for $t \ge 0$. -/
theorem IsExogenousBounded.abs_qc_le {N : ℕ} {ρ q_c : ℝ → Fin N → ℝ} {ρBar qcBar : Fin N → ℝ}
    (h : IsExogenousBounded ρ q_c ρBar qcBar) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    |q_c t i| ≤ qcBar i := (h.2.2 t ht i).2

/-- Per-customer analytical upper bound vector $\bar\phi \in \mathbb{R}^N$ on the exogenous
voltage disturbance $\phi(\rho, q_c)$. -/
noncomputable def exogenousPhiBound {N : ℕ} (R X R' X' ρBar qcBar : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦
    2 * (∑ k ∈ Finset.Iic i,
        (R k * (∑ j ∈ Finset.Ici k, ρBar j) + X k * (∑ j ∈ Finset.Ici k, qcBar j))) +
      2 * R' i * ρBar i + 2 * X' i * qcBar i

/-- Definitional unfolding of `exogenousPhiBound`. -/
theorem exogenousPhiBound_def {N : ℕ} (R X R' X' ρBar qcBar : Fin N → ℝ) :
    exogenousPhiBound R X R' X' ρBar qcBar =
      fun i ↦
        2 * (∑ k ∈ Finset.Iic i,
            (R k * (∑ j ∈ Finset.Ici k, ρBar j) + X k * (∑ j ∈ Finset.Ici k, qcBar j))) +
          2 * R' i * ρBar i + 2 * X' i * qcBar i := rfl

/-- Componentwise evaluation of `exogenousPhiBound`. -/
@[simp, grind =]
theorem exogenousPhiBound_apply {N : ℕ} (R X R' X' ρBar qcBar : Fin N → ℝ) (i : Fin N) :
    exogenousPhiBound R X R' X' ρBar qcBar i =
      2 * (∑ k ∈ Finset.Iic i,
          (R k * (∑ j ∈ Finset.Ici k, ρBar j) + X k * (∑ j ∈ Finset.Ici k, qcBar j))) +
        2 * R' i * ρBar i + 2 * X' i * qcBar i := rfl

/-- Nonnegativity of `exogenousPhiBound` for nonnegative line parameters and power bounds. -/
theorem exogenousPhiBound_nonneg {N : ℕ} {R X R' X' ρBar qcBar : Fin N → ℝ}
    (hR : ∀ k, 0 ≤ R k) (hX : ∀ k, 0 ≤ X k) (hR' : ∀ k, 0 ≤ R' k) (hX' : ∀ k, 0 ≤ X' k)
    (hρBar : ∀ j, 0 ≤ ρBar j) (hqcBar : ∀ j, 0 ≤ qcBar j) (i : Fin N) :
    0 ≤ exogenousPhiBound R X R' X' ρBar qcBar i := by
  rw [exogenousPhiBound_apply]
  refine add_nonneg (add_nonneg (mul_nonneg zero_le_two ?_) ?_) ?_
  · exact Finset.sum_nonneg fun k _ ↦ add_nonneg
      (mul_nonneg (hR k) (Finset.sum_nonneg fun j _ ↦ hρBar j))
      (mul_nonneg (hX k) (Finset.sum_nonneg fun j _ ↦ hqcBar j))
  · exact mul_nonneg (mul_nonneg zero_le_two (hR' i)) (hρBar i)
  · exact mul_nonneg (mul_nonneg zero_le_two (hX' i)) (hqcBar i)

/-- Pointwise bound $|\phi_i(\rho, q_c)| \le \bar\phi_i$ whenever $|\rho_j| \le \bar\rho_j$ and
$|q_{c,j}| \le \bar q_{c,j}$ with nonnegative resistances and reactances. -/
theorem abs_exogenousPhi_le_of_abs_le {N : ℕ} {R X R' X' ρ q_c ρBar qcBar : Fin N → ℝ}
    (hR : ∀ k, 0 ≤ R k) (hX : ∀ k, 0 ≤ X k) (hR' : ∀ k, 0 ≤ R' k) (hX' : ∀ k, 0 ≤ X' k)
    (hρ : ∀ j, |ρ j| ≤ ρBar j) (hqc : ∀ j, |q_c j| ≤ qcBar j) (i : Fin N) :
    |exogenousPhi R X R' X' ρ q_c i| ≤ exogenousPhiBound R X R' X' ρBar qcBar i := by
  rw [exogenousPhi_apply, exogenousPhiBound_apply]
  let S := ∑ k ∈ Finset.Iic i,
    (2 * X k * (∑ j ∈ Finset.Ici k, q_c j) - 2 * R k * (∑ j ∈ Finset.Ici k, ρ j))
  have hSplit : |S - 2 * R' i * ρ i + 2 * X' i * q_c i| ≤
      |S| + |2 * R' i * ρ i| + |2 * X' i * q_c i| := by
    linarith [abs_add_le (S - 2 * R' i * ρ i) (2 * X' i * q_c i), abs_sub S (2 * R' i * ρ i)]
  have hS : |S| ≤ 2 * ∑ k ∈ Finset.Iic i,
      (R k * (∑ j ∈ Finset.Ici k, ρBar j) + X k * (∑ j ∈ Finset.Ici k, qcBar j)) := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hk₁ : |2 * X k * ∑ j ∈ Finset.Ici k, q_c j| ≤
        2 * X k * ∑ j ∈ Finset.Ici k, qcBar j := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two (hX k))]
      exact mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hqc j))
        (mul_nonneg zero_le_two (hX k))
    have hk₂ : |2 * R k * ∑ j ∈ Finset.Ici k, ρ j| ≤
        2 * R k * ∑ j ∈ Finset.Ici k, ρBar j := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two (hR k))]
      exact mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hρ j))
        (mul_nonneg zero_le_two (hR k))
    linarith [abs_sub (2 * X k * ∑ j ∈ Finset.Ici k, q_c j) (2 * R k * ∑ j ∈ Finset.Ici k, ρ j)]
  have hLat₁ : |2 * R' i * ρ i| ≤ 2 * R' i * ρBar i := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two (hR' i))]
    exact mul_le_mul_of_nonneg_left (hρ i) (mul_nonneg zero_le_two (hR' i))
  have hLat₂ : |2 * X' i * q_c i| ≤ 2 * X' i * qcBar i := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two (hX' i))]
    exact mul_le_mul_of_nonneg_left (hqc i) (mul_nonneg zero_le_two (hX' i))
  linarith

/-- Per-customer exogenous voltage disturbance bound $|\phi_i(\rho(t), q_c(t))| \le \bar\phi_i$
for all $t \ge 0$ under `IsExogenousBounded` and nonnegative line parameters. -/
theorem abs_exogenousPhi_le {N : ℕ} {R X R' X' : Fin N → ℝ} {ρ q_c : ℝ → Fin N → ℝ}
    {ρBar qcBar : Fin N → ℝ}
    (hR : ∀ k, 0 ≤ R k) (hX : ∀ k, 0 ≤ X k) (hR' : ∀ k, 0 ≤ R' k) (hX' : ∀ k, 0 ≤ X' k)
    (hExo : IsExogenousBounded ρ q_c ρBar qcBar) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    |exogenousPhi R X R' X' (ρ t) (q_c t) i| ≤ exogenousPhiBound R X R' X' ρBar qcBar i :=
  abs_exogenousPhi_le_of_abs_le hR hX hR' hX' (hExo.abs_ρ_le ht) (hExo.abs_qc_le ht) i

/-- Interval boundedness assumption $y_0(t) \in [\underline y_0, \overline y_0]$ for all $t \ge 0$
on the feeder-head squared-voltage deviation. -/
def IsFeederHeadBounded (y₀ : ℝ → ℝ) (y₀Lo y₀Hi : ℝ) : Prop :=
  y₀Lo ≤ y₀Hi ∧ ∀ t ≥ 0, y₀ t ∈ Set.Icc y₀Lo y₀Hi

/-- Definitional unfolding of `IsFeederHeadBounded`. -/
theorem isFeederHeadBounded_def (y₀ : ℝ → ℝ) (y₀Lo y₀Hi : ℝ) :
    IsFeederHeadBounded y₀ y₀Lo y₀Hi = (y₀Lo ≤ y₀Hi ∧ ∀ t ≥ 0, y₀ t ∈ Set.Icc y₀Lo y₀Hi) := rfl

/-- Characterization of `IsFeederHeadBounded`. -/
@[simp, grind =]
theorem isFeederHeadBounded_iff {y₀ : ℝ → ℝ} {y₀Lo y₀Hi : ℝ} :
    IsFeederHeadBounded y₀ y₀Lo y₀Hi ↔ y₀Lo ≤ y₀Hi ∧ ∀ t ≥ 0, y₀ t ∈ Set.Icc y₀Lo y₀Hi := Iff.rfl

/-- Interval nonemptiness $\underline y_0 \le \overline y_0$ under `IsFeederHeadBounded`. -/
theorem IsFeederHeadBounded.le {y₀ : ℝ → ℝ} {y₀Lo y₀Hi : ℝ}
    (h : IsFeederHeadBounded y₀ y₀Lo y₀Hi) : y₀Lo ≤ y₀Hi := h.1

/-- Interval membership $y_0(t) \in [\underline y_0, \overline y_0]$ for $t \ge 0$. -/
theorem IsFeederHeadBounded.mem_Icc {y₀ : ℝ → ℝ} {y₀Lo y₀Hi : ℝ}
    (h : IsFeederHeadBounded y₀ y₀Lo y₀Hi) {t : ℝ} (ht : 0 ≤ t) :
    y₀ t ∈ Set.Icc y₀Lo y₀Hi := h.2 t ht

/-- Uniform feeder-head deviation magnitude bound
$\bar\varepsilon = \max(|\underline y_0|, |\overline y_0|)$. -/
noncomputable def feederHeadUniformBound (y₀Lo y₀Hi : ℝ) : ℝ :=
  max |y₀Lo| |y₀Hi|

/-- Definitional unfolding of `feederHeadUniformBound`. -/
theorem feederHeadUniformBound_def :
    feederHeadUniformBound = fun y₀Lo y₀Hi ↦ max |y₀Lo| |y₀Hi| := rfl

/-- Evaluation of `feederHeadUniformBound`. -/
@[simp, grind =]
theorem feederHeadUniformBound_apply (y₀Lo y₀Hi : ℝ) :
    feederHeadUniformBound y₀Lo y₀Hi = max |y₀Lo| |y₀Hi| := rfl

/-- Nonnegativity of `feederHeadUniformBound`. -/
theorem feederHeadUniformBound_nonneg (y₀Lo y₀Hi : ℝ) :
    0 ≤ feederHeadUniformBound y₀Lo y₀Hi :=
  (abs_nonneg y₀Lo).trans (le_max_left _ _)

/-- Uniform magnitude bound $|y_0(t)| \le \bar\varepsilon$ for all $t \ge 0$ under
`IsFeederHeadBounded`. -/
theorem IsFeederHeadBounded.abs_le {y₀ : ℝ → ℝ} {y₀Lo y₀Hi : ℝ}
    (h : IsFeederHeadBounded y₀ y₀Lo y₀Hi) {t : ℝ} (ht : 0 ≤ t) :
    |y₀ t| ≤ feederHeadUniformBound y₀Lo y₀Hi := by
  obtain ⟨hlo, hhi⟩ := h.mem_Icc ht
  rw [feederHeadUniformBound_apply, _root_.abs_le]
  exact ⟨(by linarith [neg_le_abs y₀Lo, le_max_left |y₀Lo| |y₀Hi|] :
    -max |y₀Lo| |y₀Hi| ≤ y₀Lo).trans hlo,
    hhi.trans ((le_abs_self y₀Hi).trans (le_max_right _ _))⟩

/-- Affine interval envelope principle: if $|a + y_0^{\mathrm{lo}} b| \le M$ and
$|a + y_0^{\mathrm{hi}} b| \le M$, then $|a + y_0 b| \le M$ for every
$y_0 \in [y_0^{\mathrm{lo}}, y_0^{\mathrm{hi}}]$. -/
theorem abs_affine_le_of_endpoints {y₀ y₀Lo y₀Hi a b M : ℝ}
    (hy₀ : y₀ ∈ Set.Icc y₀Lo y₀Hi)
    (hLo : |a + y₀Lo * b| ≤ M) (hHi : |a + y₀Hi * b| ≤ M) :
    |a + y₀ * b| ≤ M := by
  obtain ⟨hlo, hhi⟩ := hy₀
  rw [abs_le] at hLo hHi ⊢
  rcases le_total 0 b with hb | hb
  · have hm₁ := mul_le_mul_of_nonneg_right hlo hb
    have hm₂ := mul_le_mul_of_nonneg_right hhi hb
    constructor <;> linarith
  · have hm₁ := mul_le_mul_of_nonpos_right hlo hb
    have hm₂ := mul_le_mul_of_nonpos_right hhi hb
    constructor <;> linarith

/-- Equivalence between an affine magnitude bound over a nonempty compact interval
$[y_0^{\mathrm{lo}}, y_0^{\mathrm{hi}}]$ and the same bound at its two endpoints. -/
theorem forall_mem_Icc_abs_affine_le_iff {y₀Lo y₀Hi a b M : ℝ} (hLoHi : y₀Lo ≤ y₀Hi) :
    (∀ y₀ ∈ Set.Icc y₀Lo y₀Hi, |a + y₀ * b| ≤ M) ↔
      |a + y₀Lo * b| ≤ M ∧ |a + y₀Hi * b| ≤ M :=
  ⟨fun h ↦ ⟨h y₀Lo ⟨le_rfl, hLoHi⟩, h y₀Hi ⟨hLoHi, le_rfl⟩⟩,
    fun ⟨hLo, hHi⟩ _ hy₀ ↦ abs_affine_le_of_endpoints hy₀ hLo hHi⟩

/-- Biaffine rectangle vertex envelope principle: if $|\phi' + c_0 + y_0' c_1| \le M$ at all four
vertices $(\phi', y_0') \in \{-\bar\phi, \bar\phi\} \times
\{y_0^{\mathrm{lo}}, y_0^{\mathrm{hi}}\}$, then $|\phi + c_0 + y_0 c_1| \le M$ for all
$(\phi, y_0) \in [-\bar\phi, \bar\phi] \times [y_0^{\mathrm{lo}}, y_0^{\mathrm{hi}}]$. -/
theorem abs_biaffine_le_of_vertices {φ φBar y₀ y₀Lo y₀Hi c₀ c₁ M : ℝ}
    (hφ : φ ∈ Set.Icc (-φBar) φBar) (hy₀ : y₀ ∈ Set.Icc y₀Lo y₀Hi)
    (hVert : ∀ φ' ∈ ({-φBar, φBar} : Set ℝ), ∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ),
      |φ' + c₀ + y₀' * c₁| ≤ M) :
    |φ + c₀ + y₀ * c₁| ≤ M := by
  have hNeg : |(c₀ + y₀ * c₁) + (-φBar) * 1| ≤ M := by
    have h := abs_affine_le_of_endpoints hy₀
      (hVert (-φBar) (by simp) y₀Lo (by simp)) (hVert (-φBar) (by simp) y₀Hi (by simp))
    simpa [add_comm, add_left_comm, add_assoc] using h
  have hPos : |(c₀ + y₀ * c₁) + φBar * 1| ≤ M := by
    have h := abs_affine_le_of_endpoints hy₀
      (hVert φBar (by simp) y₀Lo (by simp)) (hVert φBar (by simp) y₀Hi (by simp))
    simpa [add_comm, add_left_comm, add_assoc] using h
  simpa [add_comm, add_left_comm, add_assoc] using abs_affine_le_of_endpoints hφ hNeg hPos

/-- Equivalence between a biaffine magnitude bound over the nonempty rectangle
$[-\bar\phi, \bar\phi] \times [y_0^{\mathrm{lo}}, y_0^{\mathrm{hi}}]$ and the bound at its four
vertices. -/
theorem forall_mem_Icc_abs_biaffine_le_iff {φBar y₀Lo y₀Hi c₀ c₁ M : ℝ}
    (hφBar : 0 ≤ φBar) (hLoHi : y₀Lo ≤ y₀Hi) :
    (∀ φ ∈ Set.Icc (-φBar) φBar, ∀ y₀ ∈ Set.Icc y₀Lo y₀Hi, |φ + c₀ + y₀ * c₁| ≤ M) ↔
      ∀ φ' ∈ ({-φBar, φBar} : Set ℝ), ∀ y₀' ∈ ({y₀Lo, y₀Hi} : Set ℝ),
        |φ' + c₀ + y₀' * c₁| ≤ M := by
  refine ⟨fun h φ' hφ' y₀' hy₀' ↦ h φ' ?_ y₀' ?_,
    fun hVert _ hφ _ hy₀ ↦ abs_biaffine_le_of_vertices hφ hy₀ hVert⟩
  · rcases Set.mem_insert_iff.mp hφ' with rfl | hs
    · exact ⟨le_rfl, by linarith⟩
    · rw [Set.mem_singleton_iff.mp hs]; exact ⟨by linarith, le_rfl⟩
  · rcases Set.mem_insert_iff.mp hy₀' with rfl | hs
    · exact ⟨le_rfl, hLoHi⟩
    · rw [Set.mem_singleton_iff.mp hs]; exact ⟨hLoHi, le_rfl⟩

/-- Elimination of symmetric disturbance vertices $\phi' \in \{-\bar\phi, \bar\phi\}$: when
$\bar\phi \ge 0$, $|\phi' + c| \le \mu$ for both $\phi' \in \{-\bar\phi, \bar\phi\}$ is equivalent
to $-\mu + \bar\phi \le c \le \mu - \bar\phi$. -/
theorem forall_pair_neg_self_abs_add_le_iff {φBar c μ : ℝ} (hφBar : 0 ≤ φBar) :
    (∀ φ' ∈ ({-φBar, φBar} : Set ℝ), |φ' + c| ≤ μ) ↔ -μ + φBar ≤ c ∧ c ≤ μ - φBar := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, abs_le]
  exact ⟨fun ⟨⟨h₁, _⟩, ⟨_, h₄⟩⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

end ExogenousAndEnvelopes

/-! ### 5. Negative definiteness and nonsingularity of the sensitivity matrix -/

section Definiteness

/-- Exact quadratic-form identity
$v^\top (-H) v = 2 \sum_{k=0}^{N-1} X_k \bigl(\sum_{i \ge k} v_i\bigr)^2 + 2 \sum_{i=0}^{N-1} X'_i
v_i^2$ for the negated sensitivity matrix. -/
theorem dotProduct_neg_sensitivityMatrix_mulVec {N : ℕ} (X X' v : Fin N → ℝ) :
    v ⬝ᵥ ((-sensitivityMatrix X X') *ᵥ v) =
      2 * (∑ k : Fin N, X k * (∑ i ∈ Finset.Ici k, v i) ^ 2) +
        2 * (∑ i : Fin N, X' i * v i ^ 2) := by
  have hExpand : v ⬝ᵥ ((-sensitivityMatrix X X') *ᵥ v) =
      (∑ i : Fin N, ∑ j : Fin N, v i * (2 * ∑ k ∈ Finset.Iic (min i j), X k) * v j) +
        ∑ i : Fin N, ∑ j : Fin N, v i * (if i = j then 2 * X' i else 0) * v j := by
    simp only [dotProduct, Matrix.mulVec, Matrix.neg_apply, sensitivityMatrix_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hDiag :
      (∑ i : Fin N, ∑ j : Fin N, v i * (if i = j then 2 * X' i else 0) * v j) =
        2 * ∑ i : Fin N, X' i * v i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hite : (∑ j : Fin N, v i * (if i = j then 2 * X' i else 0) * v j) =
        ∑ j : Fin N, if i = j then 2 * (X' i * v i ^ 2) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; ring
      · simp [hij]
    rw [hite]; simp
  have hTree :
      (∑ i : Fin N, ∑ j : Fin N, v i * (2 * ∑ k ∈ Finset.Iic (min i j), X k) * v j) =
        2 * ∑ k : Fin N, X k * (∑ i ∈ Finset.Ici k, v i) ^ 2 := by
    have h1 : ∀ i j : Fin N,
        v i * (2 * ∑ k ∈ Finset.Iic (min i j), X k) * v j =
          ∑ k : Fin N, if k ≤ i ∧ k ≤ j then 2 * X k * v i * v j else 0 := by
      intro i j
      rw [sum_Iic_eq_ite, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [le_min_iff]; split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hFactor :
        (∑ i : Fin N, ∑ j : Fin N, if k ≤ i ∧ k ≤ j then 2 * X k * v i * v j else 0) =
          2 * (X k * ((∑ i : Fin N, if k ≤ i then v i else 0) *
            (∑ j : Fin N, if k ≤ j then v j else 0))) := by
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hki : k ≤ i <;> by_cases hkj : k ≤ j <;> simp [hki, hkj]; ring
    rw [hFactor, ← sum_Ici_eq_ite]; ring
  rw [hExpand, hTree, hDiag]

/-- Positive semidefiniteness of $-H$ when all feeder and lateral reactances are nonnegative. -/
theorem posSemidef_neg_sensitivityMatrix {N : ℕ} {X X' : Fin N → ℝ}
    (hX : ∀ k, 0 ≤ X k) (hX' : ∀ k, 0 ≤ X' k) :
    (-sensitivityMatrix X X').PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (sensitivityMatrix_isHermitian X X').neg fun v ↦ ?_
  simpa only [star_trivial, dotProduct_neg_sensitivityMatrix_mulVec] using
    add_nonneg
      (mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hX k) (sq_nonneg _)))
      (mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hX' i) (sq_nonneg _)))

private theorem exists_sum_Ici_ne_zero {N : ℕ} {v : Fin N → ℝ} (hv : v ≠ 0) :
    ∃ k : Fin N, ∑ i ∈ Finset.Ici k, v i ≠ 0 := by
  by_contra hAll; push Not at hAll; apply hv; ext k
  by_cases hk : k.val + 1 < N
  · let k' : Fin N := ⟨k.val + 1, hk⟩
    have hIci : Finset.Ici k = insert k (Finset.Ici k') := by
      ext i
      simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff, k']
      omega
    have hnotmem : k ∉ Finset.Ici k' := by simp [Fin.le_iff_val_le_val, k']
    have hsum := hAll k
    rwa [hIci, Finset.sum_insert hnotmem, hAll k', add_zero] at hsum
  · have hIci : Finset.Ici k = {k} := by
      ext i
      simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_iff_val_le_val, Fin.ext_iff]
      have hi : i.val < N := i.isLt
      omega
    have hsum := hAll k
    rwa [hIci, Finset.sum_singleton] at hsum

/-- Negative definiteness of the sensitivity matrix $H$ (equivalently, positive definiteness of
$-H$) whenever every feeder segment reactance satisfies $X_k > 0$ and every lateral reactance
satisfies $X'_k \ge 0$. -/
theorem negDef_sensitivityMatrix {N : ℕ} {X X' : Fin N → ℝ}
    (hX : ∀ k, 0 < X k) (hX' : ∀ k, 0 ≤ X' k) :
    (-sensitivityMatrix X X').PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (sensitivityMatrix_isHermitian X X').neg fun v hv ↦ ?_
  change 0 < v ⬝ᵥ ((-sensitivityMatrix X X') *ᵥ v)
  rw [dotProduct_neg_sensitivityMatrix_mulVec]
  obtain ⟨k₀, hk₀⟩ := exists_sum_Ici_ne_zero hv
  have hTreePos : 0 < ∑ k : Fin N, X k * (∑ i ∈ Finset.Ici k, v i) ^ 2 :=
    Finset.sum_pos' (fun k _ ↦ mul_nonneg (hX k).le (sq_nonneg _))
      ⟨k₀, Finset.mem_univ k₀, mul_pos (hX k₀) (sq_pos_of_ne_zero hk₀)⟩
  have hLatNonneg : 0 ≤ ∑ i : Fin N, X' i * v i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hX' i) (sq_nonneg _)
  linarith

/-- Strict negativity $v^\top H v < 0$ for every nonzero $v \in \mathbb{R}^N$ when $X_k > 0$ and
$X'_k \ge 0$. -/
theorem dotProduct_sensitivityMatrix_mulVec_neg {N : ℕ} {X X' : Fin N → ℝ}
    (hX : ∀ k, 0 < X k) (hX' : ∀ k, 0 ≤ X' k) {v : Fin N → ℝ} (hv : v ≠ 0) :
    v ⬝ᵥ (sensitivityMatrix X X' *ᵥ v) < 0 := by
  have hpos := (negDef_sensitivityMatrix hX hX').dotProduct_mulVec_pos hv
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at hpos
  linarith

/-- Invertibility (`IsUnit`) of `sensitivityMatrix X X'` when $X_k > 0$ and $X'_k \ge 0$. -/
theorem isUnit_sensitivityMatrix {N : ℕ} {X X' : Fin N → ℝ}
    (hX : ∀ k, 0 < X k) (hX' : ∀ k, 0 ≤ X' k) :
    IsUnit (sensitivityMatrix X X') := by
  simpa using (negDef_sensitivityMatrix hX hX').isUnit.neg

/-- Nonzero determinant $\det H \ne 0$ of `sensitivityMatrix X X'` when $X_k > 0$ and
$X'_k \ge 0$. -/
theorem det_sensitivityMatrix_ne_zero {N : ℕ} {X X' : Fin N → ℝ}
    (hX : ∀ k, 0 < X k) (hX' : ∀ k, 0 ≤ X' k) :
    (sensitivityMatrix X X').det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sensitivityMatrix hX hX')).ne_zero

end Definiteness

end Papers.arxiv_2608_11141
