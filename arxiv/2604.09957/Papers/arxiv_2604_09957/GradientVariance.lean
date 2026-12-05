module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prasad Nimantha Madusanka Ukwatta Hewage,
   Midhun Chakkravarthy, Ruvan Kumara Abeysekara, "Mitigating Barren Plateaus in Variational
   Quantum Circuits through PDE-Constrained Loss Functions", arXiv:2604.09957,
   https://arxiv.org/abs/2604.09957. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2604_09957.Ansatz
public import Papers.arxiv_2604_09957.Locality
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_09957.AnsatzEvaluation

/-!
# Gradient Variance Analysis: Refutation of the Corollary (`eq:pde_bound`) and Combined Bound

This module analyzes the gradient variance claims of Section 3.1 (Corollary, `eq:pde_bound`,
`main.tex:177–182`) and Section 3.3 (`eq:combined_bound`, `main.tex:207–212`) of
arXiv:2604.09957 under the uniform parameter distribution `Uniform([0, 2π)^{2nL})` on the
paper's own physics-structured ansatz `U_phys` (Eq. `eq:phys_ansatz`) and discrete PDE loss
(Eq. `eq:discrete_physics`).

## Main definitions

* `Papers.arxiv_2604_09957.paramSpace`: unconstrained parameter box `P = [0, 2π)^{2nL}`.
* `Papers.arxiv_2604_09957.uniformAngleMeasure`, `uniformParamMeasure`: uniform
  probability measure on `[0, 2π)` and product uniform measure on `[0, 2π)^{2nL}`.
* `Papers.arxiv_2604_09957.partialDeriv`: coordinate partial derivative `∂L/∂φ_j`.
* `Papers.arxiv_2604_09957.discretePhysicsLossParam`, `localDataCostParam`: the discrete
  PDE loss (Eq. `eq:discrete_physics`) and local data cost `f_0` (Section 5.1) as functions
  of the circuit parameters `φ : Fin (2 * n * L) → ℝ`.

## Main results

* `Papers.arxiv_2604_09957.corollary_standing_hyps_nonvacuous`: non-degenerate witness
  confirming all standing hypotheses on `n = 4, L = 1, Δx = 1/4`.
* `Papers.arxiv_2604_09957.corollary_pde_bound_refuted_rz_matrixOrder`,
  `corollary_pde_bound_refuted_rz_allToAll`,
  `corollary_pde_bound_refuted_rz_circuitOrder`: exact zero gradient variance for dead `R_Z`
  parameters across all `n ≥ 1`, `L ≥ 1` under both gate-ordering conventions.
* `Papers.arxiv_2604_09957.variance_deriv_discretePhysicsLoss_last_ry_le`: exponential
  upper bound `Var[∂L_phys/∂θ_{n-1}] ≤ (((n - 2) Δx^2)⁻¹)^2 (3/8)^{n-2}` at depth `L = 1`.
* `Papers.arxiv_2604_09957.corollary_pde_bound_refuted_active_ry`,
  `corollary_pde_bound_refuted_active_ry_refining_grid`: refutation of Eq. `eq:pde_bound`
  even for active `R_Y` parameters (both for fixed `Δx > 0` and for `Δx = 1/n`).
* `Papers.arxiv_2604_09957.variance_combined_loss_identity`,
  `combined_bound_refuted_rz`, `combined_bound_refuted_active_ry`: exact variance-covariance
  decomposition and refutations of the Section 3.3 combined bound `eq:combined_bound`.
-/

public section

namespace Papers.arxiv_2604_09957

open Cslib.Quantum MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

/-! ### Parameter space, uniform measure, and coordinate partial derivatives -/

/-- Unconstrained parameter space `P = [0, 2π)^{2nL}` (`main.tex:187`, `246`). -/
noncomputable def paramSpace (n L : ℕ) : Set (Fin (2 * n * L) → ℝ) :=
  Set.univ.pi fun _ : Fin (2 * n * L) ↦ Set.Ico (0 : ℝ) (2 * Real.pi)

/-- Coordinate characterization of membership in `paramSpace n L`. -/
theorem mem_paramSpace_iff {n L : ℕ} {φ : Fin (2 * n * L) → ℝ} :
    φ ∈ paramSpace n L ↔ ∀ i : Fin (2 * n * L), 0 ≤ φ i ∧ φ i < 2 * Real.pi := by
  simp [paramSpace]

/-- Lebesgue measure of `paramSpace n L` is finite. -/
theorem volume_paramSpace_ne_top (n L : ℕ) : volume (paramSpace n L) ≠ ⊤ := by
  rw [paramSpace, Real.volume_pi_Ico]
  exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top

/-- Exact real Lebesgue volume `(2π)^{2nL}` of `paramSpace n L`. -/
theorem volume_paramSpace_toReal (n L : ℕ) :
    (volume (paramSpace n L)).toReal = (2 * Real.pi) ^ (2 * n * L) := by
  have hle : (fun _ : Fin (2 * n * L) ↦ (0 : ℝ)) ≤ fun _ ↦ 2 * Real.pi := fun _ ↦ by positivity
  rw [paramSpace, Real.volume_pi_Ico_toReal hle]
  simp only [sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Uniform probability measure on the angle interval `[0, 2π)`. -/
noncomputable def uniformAngleMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi)))

/-- `uniformAngleMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_uniformAngleMeasure :
    IsProbabilityMeasure uniformAngleMeasure := by
  constructor
  simp only [uniformAngleMeasure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hne0 : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  exact ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top

/-- Uniform product probability measure `Uniform([0, 2π)^{2nL})` on circuit parameters
(`main.tex:246`). -/
noncomputable def uniformParamMeasure (n L : ℕ) : Measure (Fin (2 * n * L) → ℝ) :=
  Measure.pi fun _ : Fin (2 * n * L) ↦ uniformAngleMeasure

/-- `uniformParamMeasure n L` is a probability measure. -/
theorem isProbabilityMeasure_uniformParamMeasure (n L : ℕ) :
    IsProbabilityMeasure (uniformParamMeasure n L) := by
  have : IsProbabilityMeasure uniformAngleMeasure := isProbabilityMeasure_uniformAngleMeasure
  unfold uniformParamMeasure
  infer_instance

/-- Coordinate partial derivative `∂L/∂φ_j` of a function `L : (Fin d → ℝ) → ℝ`. -/
noncomputable def partialDeriv {d : ℕ} (j : Fin d) (L : (Fin d → ℝ) → ℝ)
    (φ : Fin d → ℝ) : ℝ :=
  deriv (fun t ↦ L (Function.update φ j t)) (φ j)

/-- If `L` does not depend on coordinate `j`, its `j`-th partial derivative vanishes
identically. -/
theorem partialDeriv_eq_zero_of_indep {d : ℕ} (j : Fin d) {L : (Fin d → ℝ) → ℝ}
    (hindep : ∀ φ t, L (Function.update φ j t) = L φ) (φ : Fin d → ℝ) :
    partialDeriv j L φ = 0 := by
  simp only [partialDeriv]
  have hconst : (fun t ↦ L (Function.update φ j t)) = fun _ ↦ L φ :=
    funext fun t ↦ hindep φ t
  rw [hconst, deriv_const]

/-- Discrete physics loss (Eq. `eq:discrete_physics`) evaluated on the depth-1
physics-structured ansatz `physAnsatzCircuit n 1 φ`. -/
noncomputable def discretePhysicsLossParam (n : ℕ) (Δx : ℝ) (φ : Fin (2 * n * 1) → ℝ) : ℝ :=
  discretePhysicsLoss n Δx (pqcState (physAnsatzCircuit n 1 φ))

/-- Explicit sum formula for `discretePhysicsLossParam` in terms of Pauli-`Z` expectations. -/
theorem discretePhysicsLossParam_eq_sum (n : ℕ) (Δx : ℝ) (φ : Fin (2 * n * 1) → ℝ) :
    discretePhysicsLossParam n Δx φ =
      ((n - 2 : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin (n - 2),
          ((pauliZExpect ⟨j.1 + 2, by omega⟩ (pqcState (physAnsatzCircuit n 1 φ)) -
            pauliZExpect ⟨j.1, by omega⟩ (pqcState (physAnsatzCircuit n 1 φ))) /
            (2 * Δx)) ^ 2 :=
  discretePhysicsLoss_eq_sum n Δx _

/-- Local data cost `L_local(φ) = ⟨ψ(φ)|σ_Z^{(0)}|ψ(φ)⟩` (Section 5.1, `main.tex:255`)
evaluated on the depth-1 physics-structured ansatz. -/
noncomputable def localDataCostParam {n : ℕ} (hn : 0 < n) (φ : Fin (2 * n * 1) → ℝ) : ℝ :=
  pauliZExpect ⟨0, hn⟩ (pqcState (physAnsatzCircuit n 1 φ))

/-! ### Exact trigonometric moment `E[cos⁴ θ] = 3 / 8` under `uniformAngleMeasure` -/

/-- Exact fourth cosine moment `∫ cos(t)^4 dμ = 3/8` under `Uniform[0, 2π)`. -/
theorem integral_cos_pow_four_uniformAngle :
    ∫ t, Real.cos t ^ 4 ∂uniformAngleMeasure = (3 / 8 : ℝ) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := ne_of_gt h2pi_pos
  have hsmul : ∫ t, Real.cos t ^ 4 ∂uniformAngleMeasure =
      (2 * Real.pi)⁻¹ * ∫ t in Set.Ico (0 : ℝ) (2 * Real.pi), Real.cos t ^ 4 := by
    simp only [uniformAngleMeasure, MeasureTheory.integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal h2pi_pos.le]
  rw [hsmul, MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h2pi_pos.le]
  have h4 := integral_cos_pow (a := (0 : ℝ)) (b := 2 * Real.pi) (n := 2)
  have h2 := integral_cos_sq (a := (0 : ℝ)) (b := 2 * Real.pi)
  have hsin2pi : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
  have hsin0 : Real.sin 0 = 0 := Real.sin_zero
  have hint2 : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x ^ 2 = Real.pi := by
    rw [h2, hsin2pi, hsin0]; ring
  have hint4 : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x ^ 4 = (3 / 4 : ℝ) * Real.pi := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, h4, hsin2pi, hsin0, hint2]
    norm_num
  rw [hint4]
  field_simp [h2pi_ne]
  ring

/-! ### Disproof 1 of Corollary (`eq:pde_bound`): Dead `R_Z` parameters -/

/-- Shared helper: if a loss function is independent of coordinate `j`, its partial derivative
has variance `0`, which is strictly smaller than `c_p / n^{a_p}` for all `n > 0` and `c_p > 0`. -/
private lemma variance_partialDeriv_eq_zero_and_lt {n L : ℕ} (hn : 0 < n)
    (j : Fin (2 * n * L)) {loss : (Fin (2 * n * L) → ℝ) → ℝ}
    (hindep : ∀ φ t, loss (Function.update φ j t) = loss φ)
    {c_p : ℝ} (hc : 0 < c_p) (a_p : ℝ) :
    ProbabilityTheory.variance (partialDeriv j loss) (uniformParamMeasure n L) = 0 ∧
      ProbabilityTheory.variance (partialDeriv j loss) (uniformParamMeasure n L) <
        c_p / (n : ℝ) ^ a_p := by
  have hzero : partialDeriv j loss = 0 :=
    funext fun φ ↦ partialDeriv_eq_zero_of_indep j hindep φ
  have hvar : ProbabilityTheory.variance (partialDeriv j loss) (uniformParamMeasure n L) = 0 := by
    rw [hzero, ProbabilityTheory.variance_zero]
  refine ⟨hvar, ?_⟩
  rw [hvar]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact div_pos hc (Real.rpow_pos_of_pos hn_pos a_p)

/-- **Refutation of Corollary (`eq:pde_bound`, `main.tex:177–182`) via dead first-layer `R_Z`
parameters (matrix-multiplication order)**: for every `n ≥ 1`, every depth `L ≥ 1`, every
PDE residual family `R`, and every first-layer `R_Z` parameter `j = rzIdx n L 0 k`, the
gradient variance of `pdeLoss R` vanishes identically (`= 0`), refuting any positive
polynomial lower bound `c_p / n^{a_p}` with `c_p > 0`. -/
theorem corollary_pde_bound_refuted_rz_matrixOrder {n L N_c : ℕ} (hn : 0 < n) (hL : 0 < L)
    (R : Fin N_c → (Fin n → ℝ) → ℝ) (k : Fin n) {c_p : ℝ} (hc : 0 < c_p) (a_p : ℝ) :
    ProbabilityTheory.variance
        (partialDeriv (rzIdx n L ⟨0, hL⟩ k)
          (fun φ ↦ pdeLoss R (pqcState (physAnsatzCircuit n L φ))))
        (uniformParamMeasure n L) = 0 ∧
      ProbabilityTheory.variance
        (partialDeriv (rzIdx n L ⟨0, hL⟩ k)
          (fun φ ↦ pdeLoss R (pqcState (physAnsatzCircuit n L φ))))
        (uniformParamMeasure n L) < c_p / (n : ℝ) ^ a_p := by
  refine variance_partialDeriv_eq_zero_and_lt hn (rzIdx n L ⟨0, hL⟩ k) (fun φ t ↦ ?_) hc a_p
  refine pdeLoss_congr_pauliZVector R ?_
  funext m
  rw [pauliZVector_apply, pauliZVector_apply]
  exact pauliZExpect_physAnsatz_indep_first_rz hL φ k m t

/-- **Refutation of Corollary (`eq:pde_bound`) via dead first-layer `R_Z` parameters on the
all-to-all ansatz**: identical vanishing gradient variance for all `n ≥ 1`, `L ≥ 1`. -/
theorem corollary_pde_bound_refuted_rz_allToAll {n L N_c : ℕ} (hn : 0 < n) (hL : 0 < L)
    (R : Fin N_c → (Fin n → ℝ) → ℝ) (k : Fin n) {c_p : ℝ} (hc : 0 < c_p) (a_p : ℝ) :
    ProbabilityTheory.variance
        (partialDeriv (rzIdx n L ⟨0, hL⟩ k)
          (fun φ ↦ pdeLoss R (pqcState (allToAllAnsatzCircuit n L φ))))
        (uniformParamMeasure n L) = 0 ∧
      ProbabilityTheory.variance
        (partialDeriv (rzIdx n L ⟨0, hL⟩ k)
          (fun φ ↦ pdeLoss R (pqcState (allToAllAnsatzCircuit n L φ))))
        (uniformParamMeasure n L) < c_p / (n : ℝ) ^ a_p := by
  refine variance_partialDeriv_eq_zero_and_lt hn (rzIdx n L ⟨0, hL⟩ k) (fun φ t ↦ ?_) hc a_p
  refine pdeLoss_congr_pauliZVector R ?_
  funext m
  rw [pauliZVector_apply, pauliZVector_apply]
  exact pauliZExpect_allToAllAnsatz_indep_first_rz hL φ k m t

/-- **Refutation of Corollary (`eq:pde_bound`) via dead final-layer `R_Z` parameters
(circuit-order convention `R_Y` then `R_Z` then `W_nn`)**: for every `n ≥ 1`, `L ≥ 1`,
every PDE residual family `R`, and every final-layer `R_Z` parameter `rzIdx n L (L - 1) k`,
the gradient variance vanishes identically. -/
theorem corollary_pde_bound_refuted_rz_circuitOrder {n L N_c : ℕ} (hn : 0 < n) (hL : 0 < L)
    (R : Fin N_c → (Fin n → ℝ) → ℝ) (k : Fin n) {c_p : ℝ} (hc : 0 < c_p) (a_p : ℝ) :
    let lastL : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
    ProbabilityTheory.variance
        (partialDeriv (rzIdx n L lastL k)
          (fun φ ↦ pdeLoss R (pqcState (physAnsatzCircuitOrder n L φ))))
        (uniformParamMeasure n L) = 0 ∧
      ProbabilityTheory.variance
        (partialDeriv (rzIdx n L lastL k)
          (fun φ ↦ pdeLoss R (pqcState (physAnsatzCircuitOrder n L φ))))
        (uniformParamMeasure n L) < c_p / (n : ℝ) ^ a_p := by
  intro lastL
  refine variance_partialDeriv_eq_zero_and_lt hn (rzIdx n L lastL k) (fun φ t ↦ ?_) hc a_p
  refine pdeLoss_congr_pauliZVector R ?_
  funext m
  rw [pauliZVector_apply, pauliZVector_apply]
  exact pauliZExpect_physAnsatzCircuitOrder_indep_last_rz hL φ k m t

/-! ### Disproof 2 of Corollary (`eq:pde_bound`): Active `R_Y` parameter exponential decay -/

/-- Prefix cosine product `P_m(φ) = ∏_{i ≤ m} cos(θ_i)` appearing in the depth-1 ansatz output. -/
noncomputable def prefixCosProd {n : ℕ} (m : ℕ) (φ : Fin (2 * n * 1) → ℝ) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ m), Real.cos (φ (ryIdx n 1 0 i))

private lemma prefixCosProd_update_of_gt {n : ℕ} {m : ℕ} {k : Fin n} (hmk : m < k.1)
    (φ : Fin (2 * n * 1) → ℝ) (t : ℝ) :
    prefixCosProd m (Function.update φ (ryIdx n 1 0 k) t) = prefixCosProd m φ := by
  simp only [prefixCosProd]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hle : i.1 ≤ m := (Finset.mem_filter.mp hi).2
  have hne : ryIdx n 1 0 i ≠ ryIdx n 1 0 k := fun h ↦ by
    have := congrArg Fin.val (ryIdx_eq_iff.mp h).2; omega
  rw [Function.update_of_ne hne]

private lemma pauliZExpect_depthOne_eq_prefixCosProd (n : ℕ) (φ : Fin (2 * n * 1) → ℝ)
    (k : Fin n) :
    pauliZExpect k (pqcState (physAnsatzCircuit n 1 φ)) = prefixCosProd k.1 φ := by
  rw [pauliZExpect_physAnsatz_depthOne]
  rfl

private lemma prefixCosProd_succ {n : ℕ} {m : ℕ} (hm : m + 1 < n) (φ : Fin (2 * n * 1) → ℝ) :
    prefixCosProd (m + 1) φ =
      prefixCosProd m φ * Real.cos (φ (ryIdx n 1 0 ⟨m + 1, hm⟩)) := by
  simp only [prefixCosProd]
  have hsplit : Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ m + 1) =
      insert (⟨m + 1, hm⟩ : Fin n) (Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ m)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨m + 1, hm⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ m) := by
    simp
  rw [hsplit, Finset.prod_insert hnotmem, mul_comm]

/-- Exact closed-form partial derivative of `discretePhysicsLossParam n Δx` with respect to
the last active `R_Y` angle `θ_{n-1}` at depth `L = 1` (for `n ≥ 3`). -/
theorem partialDeriv_discretePhysicsLoss_last_ry {n : ℕ} (hn : 3 ≤ n) (Δx : ℝ)
    (φ : Fin (2 * n * 1) → ℝ) :
    let jLast : Fin (2 * n * 1) := ryIdx n 1 0 ⟨n - 1, by omega⟩
    let P : ℝ := prefixCosProd (n - 3) φ
    let c1 : ℝ := Real.cos (φ (ryIdx n 1 0 ⟨n - 2, by omega⟩))
    let c2 : ℝ := Real.cos (φ jLast)
    let s2 : ℝ := Real.sin (φ jLast)
    partialDeriv jLast (discretePhysicsLossParam n Δx) φ =
      -((n - 2 : ℕ) : ℝ)⁻¹ *
        (P ^ 2 * c1 * (c1 * c2 - 1) * s2 / (2 * Δx ^ 2)) := by
  intro jLast P c1 c2 s2
  let mLast : Fin (n - 2) := ⟨n - 3, by omega⟩
  have hterm_deriv : ∀ j : Fin (n - 2),
      HasDerivAt
        (fun t ↦
          ((pauliZExpect ⟨j.1 + 2, by omega⟩
              (pqcState (physAnsatzCircuit n 1 (Function.update φ jLast t))) -
            pauliZExpect ⟨j.1, by omega⟩
              (pqcState (physAnsatzCircuit n 1 (Function.update φ jLast t)))) /
            (2 * Δx)) ^ 2)
        (if j = mLast then -(P ^ 2 * c1 * (c1 * c2 - 1) * s2 / (2 * Δx ^ 2)) else 0)
        (φ jLast) := by
    intro j
    by_cases hj : j = mLast
    · subst hj
      simp only [↓reduceIte]
      have hfn :
          (fun t ↦
            ((pauliZExpect ⟨mLast.1 + 2, by omega⟩
                (pqcState (physAnsatzCircuit n 1 (Function.update φ jLast t))) -
              pauliZExpect ⟨mLast.1, by omega⟩
                (pqcState (physAnsatzCircuit n 1 (Function.update φ jLast t)))) /
              (2 * Δx)) ^ 2) =
          fun t ↦ ((P * c1 * Real.cos t - P) / (2 * Δx)) ^ 2 := by
        funext t
        simp only [pauliZExpect_depthOne_eq_prefixCosProd, mLast]
        have h1 : prefixCosProd (n - 3 + 2) (Function.update φ jLast t) = P * c1 * Real.cos t := by
          have hstep1 : prefixCosProd (n - 3 + 2) (Function.update φ jLast t) =
              prefixCosProd (n - 2) (Function.update φ jLast t) *
                Real.cos (Function.update φ jLast t (ryIdx n 1 0 ⟨n - 1, by omega⟩)) := by
            have heq1 : n - 3 + 2 = (n - 2) + 1 := by omega
            have heq2 : (⟨(n - 2) + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq1, prefixCosProd_succ (by omega), heq2]
          have hstep2 : prefixCosProd (n - 2) (Function.update φ jLast t) = P * c1 := by
            have heq1 : n - 2 = (n - 3) + 1 := by omega
            have heq2 : (⟨(n - 3) + 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq1, prefixCosProd_succ (by omega), heq2,
              prefixCosProd_update_of_gt (by dsimp; omega)]
            have hne : ryIdx n 1 0 ⟨n - 2, by omega⟩ ≠ jLast := fun h ↦ by
              have := congrArg Fin.val (ryIdx_eq_iff.mp h).2; dsimp at this; omega
            rw [Function.update_of_ne hne]
          rw [hstep1, hstep2]
          simp only [jLast, Function.update_self]
        have h0 : prefixCosProd (n - 3) (Function.update φ jLast t) = P :=
          prefixCosProd_update_of_gt (by dsimp; omega) φ t
        rw [h1, h0]
      rw [hfn]
      have hd1 : HasDerivAt (fun t ↦ (P * c1 * Real.cos t - P) / (2 * Δx))
          ((P * c1 * (-Real.sin (φ jLast))) / (2 * Δx)) (φ jLast) := by
        exact ((((Real.hasDerivAt_cos (φ jLast)).const_mul (P * c1)).sub_const P).div_const
          (2 * Δx))
      have hd2 := hd1.pow 2
      convert hd2 using 1
      change -(P ^ 2 * c1 * (c1 * c2 - 1) * s2 / (2 * Δx ^ 2)) =
        2 * ((P * c1 * c2 - P) / (2 * Δx)) ^ 1 * (P * c1 * -s2 / (2 * Δx))
      by_cases hΔ : Δx = 0
      · subst hΔ; simp
      · field_simp [hΔ]
    · simp only [hj, ↓reduceIte]
      have hconst :
          (fun t ↦
            ((pauliZExpect ⟨j.1 + 2, by omega⟩
                (pqcState (physAnsatzCircuit n 1 (Function.update φ jLast t))) -
              pauliZExpect ⟨j.1, by omega⟩
                (pqcState (physAnsatzCircuit n 1 (Function.update φ jLast t)))) /
              (2 * Δx)) ^ 2) =
          fun _ ↦
            ((pauliZExpect ⟨j.1 + 2, by omega⟩ (pqcState (physAnsatzCircuit n 1 φ)) -
              pauliZExpect ⟨j.1, by omega⟩ (pqcState (physAnsatzCircuit n 1 φ))) /
              (2 * Δx)) ^ 2 := by
        funext t
        simp only [pauliZExpect_depthOne_eq_prefixCosProd]
        have hlt : j.1 < n - 3 := by
          have hne : j.1 ≠ n - 3 := fun h ↦ hj (Fin.ext h)
          omega
        rw [prefixCosProd_update_of_gt (by dsimp; omega),
          prefixCosProd_update_of_gt (by dsimp; omega)]
      rw [hconst]
      exact hasDerivAt_const (φ jLast) _
  have hsum_deriv : HasDerivAt
      (fun t ↦ discretePhysicsLossParam n Δx (Function.update φ jLast t))
      (((n - 2 : ℕ) : ℝ)⁻¹ *
        ∑ j : Fin (n - 2),
          if j = mLast then -(P ^ 2 * c1 * (c1 * c2 - 1) * s2 / (2 * Δx ^ 2)) else 0)
      (φ jLast) := by
    have hfun : (fun t ↦ discretePhysicsLossParam n Δx (Function.update φ jLast t)) =
        fun t ↦ ((n - 2 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (n - 2),
          ((pauliZExpect ⟨j.1 + 2, by omega⟩
              (pqcState (physAnsatzCircuit n 1 (Function.update φ jLast t))) -
            pauliZExpect ⟨j.1, by omega⟩
              (pqcState (physAnsatzCircuit n 1 (Function.update φ jLast t)))) /
            (2 * Δx)) ^ 2 := by
      funext t
      exact discretePhysicsLoss_eq_sum n Δx _
    rw [hfun]
    exact (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (n - 2))))
      (fun j _ ↦ hterm_deriv j)).const_mul (((n - 2 : ℕ) : ℝ)⁻¹)
  rw [partialDeriv, hsum_deriv.deriv]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Pointwise square upper bound for the partial derivative w.r.t. `θ_{n-1}`. -/
private lemma partialDeriv_discretePhysicsLoss_last_ry_sq_le {n : ℕ} (hn : 3 ≤ n)
    {Δx : ℝ} (hΔ : 0 < Δx) (φ : Fin (2 * n * 1) → ℝ) :
    let jLast : Fin (2 * n * 1) := ryIdx n 1 0 ⟨n - 1, by omega⟩
    (partialDeriv jLast (discretePhysicsLossParam n Δx) φ) ^ 2 ≤
      (((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ^ 2 * (prefixCosProd (n - 3) φ) ^ 4 := by
  intro jLast
  rw [partialDeriv_discretePhysicsLoss_last_ry hn Δx φ]
  set P := prefixCosProd (n - 3) φ
  set c1 := Real.cos (φ (ryIdx n 1 0 ⟨n - 2, by omega⟩))
  set c2 := Real.cos (φ jLast)
  set s2 := Real.sin (φ jLast)
  have hc1 : |c1| ≤ 1 := Real.abs_cos_le_one _
  have hc2 : |c2| ≤ 1 := Real.abs_cos_le_one _
  have hs2 : |s2| ≤ 1 := Real.abs_sin_le_one _
  have hc1c2 : |c1 * c2 - 1| ≤ 2 := by
    calc
      |c1 * c2 - 1| ≤ |c1 * c2| + |1| := abs_sub _ _
      _ = |c1| * |c2| + 1 := by rw [abs_mul, abs_one]
      _ ≤ 1 * 1 + 1 := by gcongr
      _ = 2 := by norm_num
  have hnum : |c1 * (c1 * c2 - 1) * s2| ≤ 2 := by
    calc
      |c1 * (c1 * c2 - 1) * s2| = |c1| * |c1 * c2 - 1| * |s2| := by simp [abs_mul]
      _ ≤ 1 * 2 * 1 := by gcongr
      _ = 2 := by norm_num
  have hsq_num : (c1 * (c1 * c2 - 1) * s2) ^ 2 ≤ 4 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (c1 * (c1 * c2 - 1) * s2)]
  have hcoeff_nonneg : 0 ≤ (((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ^ 2 * P ^ 4 := by positivity
  have heq :
      (-((n - 2 : ℕ) : ℝ)⁻¹ * (P ^ 2 * c1 * (c1 * c2 - 1) * s2 / (2 * Δx ^ 2))) ^ 2 =
        ((((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ^ 2 * P ^ 4) * ((c1 * (c1 * c2 - 1) * s2) ^ 2 / 4) := by
    have hn2 : ((n - 2 : ℕ) : ℝ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (by omega)
    have hΔ2 : Δx ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hΔ)
    field_simp [hn2, hΔ2]
    ring
  rw [heq]
  have hfrac : (c1 * (c1 * c2 - 1) * s2) ^ 2 / 4 ≤ 1 := by linarith
  calc
    (((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ^ 2 * P ^ 4 * ((c1 * (c1 * c2 - 1) * s2) ^ 2 / 4)
        ≤ (((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ^ 2 * P ^ 4 * 1 :=
          mul_le_mul_of_nonneg_left hfrac hcoeff_nonneg
    _ = (((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ^ 2 * P ^ 4 := mul_one _

/-- **Exponential gradient-variance upper bound for the active `R_Y` parameter `θ_{n-1}` at
depth `L = 1`**: for every `n ≥ 3` and `Δx > 0`,
`Var[∂L_phys / ∂θ_{n-1}] ≤ (((n - 2) Δx^2)⁻¹)^2 * (3 / 8)^{n - 2}`. -/
theorem variance_deriv_discretePhysicsLoss_last_ry_le {n : ℕ} (hn : 3 ≤ n)
    {Δx : ℝ} (hΔ : 0 < Δx) :
    let jLast : Fin (2 * n * 1) := ryIdx n 1 0 ⟨n - 1, by omega⟩
    ProbabilityTheory.variance
        (partialDeriv jLast (discretePhysicsLossParam n Δx))
        (uniformParamMeasure n 1) ≤
      (((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ^ 2 * (3 / 8 : ℝ) ^ (n - 2) := by
  intro jLast
  have : IsProbabilityMeasure uniformAngleMeasure := isProbabilityMeasure_uniformAngleMeasure
  have : IsProbabilityMeasure (uniformParamMeasure n 1) :=
    isProbabilityMeasure_uniformParamMeasure n 1
  set g : (Fin (2 * n * 1) → ℝ) → ℝ := partialDeriv jLast (discretePhysicsLossParam n Δx)
  -- `g` is continuous, hence `AEStronglyMeasurable` and bounded (`Integrable`)
  have hg_cont : Continuous g := by
    have hformula : g = fun φ ↦
        -((n - 2 : ℕ) : ℝ)⁻¹ *
          ((prefixCosProd (n - 3) φ) ^ 2 *
            Real.cos (φ (ryIdx n 1 0 ⟨n - 2, by omega⟩)) *
            (Real.cos (φ (ryIdx n 1 0 ⟨n - 2, by omega⟩)) * Real.cos (φ jLast) - 1) *
            Real.sin (φ jLast) / (2 * Δx ^ 2)) :=
      funext fun φ ↦ partialDeriv_discretePhysicsLoss_last_ry hn Δx φ
    rw [hformula]
    have hP_cont : Continuous (fun φ : Fin (2 * n * 1) → ℝ ↦ prefixCosProd (n - 3) φ) := by
      unfold prefixCosProd
      exact continuous_finsetProd _ fun i _ ↦ Real.continuous_cos.comp (continuous_apply _)
    exact continuous_const.mul
      ((((((hP_cont.pow 2).mul (Real.continuous_cos.comp (continuous_apply _))).mul
        (((Real.continuous_cos.comp (continuous_apply _)).mul
          (Real.continuous_cos.comp (continuous_apply _))).sub continuous_const)).mul
        (Real.continuous_sin.comp (continuous_apply _))).div_const _))
  have hbound_const : ∀ φ, ‖(g φ) ^ 2‖ ≤ (((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ^ 2 := fun φ ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hP_le : |prefixCosProd (n - 3) φ| ≤ 1 := by
      unfold prefixCosProd
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ Real.abs_cos_le_one _)
    have hP4 : (prefixCosProd (n - 3) φ) ^ 4 ≤ 1 := by
      have h2 : (prefixCosProd (n - 3) φ) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (prefixCosProd (n - 3) φ)]
      nlinarith [sq_nonneg (prefixCosProd (n - 3) φ)]
    calc
      (g φ) ^ 2 ≤ (((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ^ 2 * (prefixCosProd (n - 3) φ) ^ 4 :=
        partialDeriv_discretePhysicsLoss_last_ry_sq_le hn hΔ φ
      _ ≤ (((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hP4 (sq_nonneg _)
      _ = (((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ^ 2 := mul_one _
  have hg_sq_int : Integrable (fun φ ↦ (g φ) ^ 2) (uniformParamMeasure n 1) :=
    Integrable.of_bound (hg_cont.pow 2).aestronglyMeasurable _
      (Filter.Eventually.of_forall hbound_const)
  -- Express `P^4` as a product over all coordinates `Fin (2 * n * 1)`
  let S : Finset (Fin (2 * n * 1)) :=
    (Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ n - 3)).image (fun i ↦ ryIdx n 1 0 i)
  have hS_card : S.card = n - 2 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ (ryIdx_eq_iff.mp h).2)]
    have hfilt : (Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ n - 3)).card = n - 2 := by
      let emb : Fin (n - 2) → Fin n := fun m ↦ ⟨m.1, by omega⟩
      have hbij : Finset.univ.filter (fun i : Fin n ↦ i.1 ≤ n - 3) =
          (Finset.univ : Finset (Fin (n - 2))).image emb := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
        constructor
        · intro hi; exact ⟨⟨i.1, by omega⟩, Fin.ext rfl⟩
        · rintro ⟨m, rfl⟩; dsimp; omega
      have hemb_inj : Function.Injective emb := fun a b h ↦
        Fin.ext (congrArg (Fin.val (n := n)) h)
      rw [hbij, Finset.card_image_of_injective _ hemb_inj, Finset.card_fin]
    exact hfilt
  let h : Fin (2 * n * 1) → ℝ → ℝ := fun idx t ↦ if idx ∈ S then Real.cos t ^ 4 else 1
  have hP4_prod : ∀ φ : Fin (2 * n * 1) → ℝ,
      (prefixCosProd (n - 3) φ) ^ 4 = ∏ idx : Fin (2 * n * 1), h idx (φ idx) := fun φ ↦ by
    have h1 : (prefixCosProd (n - 3) φ) ^ 4 = ∏ idx ∈ S, Real.cos (φ idx) ^ 4 := by
      unfold prefixCosProd
      rw [← Finset.prod_pow, Finset.prod_image (fun a _ b _ hab ↦ (ryIdx_eq_iff.mp hab).2)]
    rw [h1]
    simp only [h, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  have hprod_cont : Continuous (fun φ : Fin (2 * n * 1) → ℝ ↦
      (((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ^ 2 * ∏ idx : Fin (2 * n * 1), h idx (φ idx)) := by
    refine continuous_const.mul (continuous_finsetProd _ fun idx _ ↦ ?_)
    by_cases hmem : idx ∈ S
    · simp only [h, hmem, ↓reduceIte]
      exact (Real.continuous_cos.comp (continuous_apply idx)).pow 4
    · simp only [h, hmem, ↓reduceIte]
      exact continuous_const
  have hprod_int : Integrable (fun φ : Fin (2 * n * 1) → ℝ ↦
      (((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ^ 2 * ∏ idx : Fin (2 * n * 1), h idx (φ idx))
      (uniformParamMeasure n 1) := by
    refine Integrable.of_bound hprod_cont.aestronglyMeasurable
      ((((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ^ 2) (Filter.Eventually.of_forall fun φ ↦ ?_)
    have hnonneg : 0 ≤ ∏ idx : Fin (2 * n * 1), h idx (φ idx) :=
      Finset.prod_nonneg fun idx _ ↦ by
        by_cases hmem : idx ∈ S
        · simp only [h, hmem, ↓reduceIte]; positivity
        · simp only [h, hmem, ↓reduceIte]; norm_num
    have hle1 : ∏ idx : Fin (2 * n * 1), h idx (φ idx) ≤ 1 :=
      Finset.prod_le_one₀ (fun idx _ ↦ by
        by_cases hmem : idx ∈ S
        · simp only [h, hmem, ↓reduceIte]; positivity
        · simp only [h, hmem, ↓reduceIte]; norm_num)
        (fun idx _ ↦ by
        by_cases hmem : idx ∈ S
        · simp only [h, hmem, ↓reduceIte]
          have h2 : Real.cos (φ idx) ^ 2 ≤ 1 := by
            rw [← sq_abs]; nlinarith [Real.abs_cos_le_one (φ idx), abs_nonneg (Real.cos (φ idx))]
          nlinarith [sq_nonneg (Real.cos (φ idx))]
        · simp only [h, hmem, ↓reduceIte]; exact le_rfl)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnonneg)]
    calc
      (((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ^ 2 * ∏ idx, h idx (φ idx)
          ≤ (((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ^ 2 * 1 := mul_le_mul_of_nonneg_left hle1 (sq_nonneg _)
      _ = (((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ^ 2 := mul_one _
  have hint_prod : ∫ φ, (∏ idx : Fin (2 * n * 1), h idx (φ idx)) ∂uniformParamMeasure n 1 =
      (3 / 8 : ℝ) ^ (n - 2) := by
    rw [uniformParamMeasure, MeasureTheory.integral_fintype_prod_eq_prod]
    have hfactor : ∀ idx : Fin (2 * n * 1),
        ∫ t, h idx t ∂uniformAngleMeasure = if idx ∈ S then (3 / 8 : ℝ) else 1 := fun idx ↦ by
      by_cases hmem : idx ∈ S
      · simp only [h, hmem, ↓reduceIte, integral_cos_pow_four_uniformAngle]
      · simp only [h, hmem, ↓reduceIte, MeasureTheory.integral_const, probReal_univ, one_smul]
    simp_rw [hfactor]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.prod_const, hS_card]
  calc
    ProbabilityTheory.variance g (uniformParamMeasure n 1)
        ≤ ∫ φ, (g φ) ^ 2 ∂uniformParamMeasure n 1 :=
          ProbabilityTheory.variance_le_expectation_sq hg_cont.aestronglyMeasurable
    _ ≤ ∫ φ, (((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ^ 2 *
          (∏ idx : Fin (2 * n * 1), h idx (φ idx)) ∂uniformParamMeasure n 1 := by
          refine MeasureTheory.integral_mono hg_sq_int hprod_int fun φ ↦ ?_
          rw [← hP4_prod φ]
          exact partialDeriv_discretePhysicsLoss_last_ry_sq_le hn hΔ φ
    _ = (((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ^ 2 * (3 / 8 : ℝ) ^ (n - 2) := by
          rw [MeasureTheory.integral_const_mul, hint_prod]

/-- Helper asymptotic lemma: for any `B > 0` and integer power `k : ℕ`, there exists `n ≥ 4`
such that `(n : ℝ) ^ k * (3 / 8 : ℝ) ^ (n - 2) < B`. -/
private lemma exists_nat_ge_four_pow_mul_three_eighths_lt (k : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ n : ℕ, 4 ≤ n ∧ (n : ℝ) ^ k * (3 / 8 : ℝ) ^ (n - 2) < B := by
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * (3 / 8 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one k (by norm_num) (by norm_num)
  have hB' : 0 < B * (3 / 8 : ℝ) ^ 2 := by positivity
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ k * (3 / 8 : ℝ) ^ n < B * (3 / 8 : ℝ) ^ 2 :=
    (tendsto_order.mp htend).2 (B * (3 / 8 : ℝ) ^ 2) hB'
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  refine ⟨max N 4, le_max_right N 4, ?_⟩
  have hge4 : 4 ≤ max N 4 := le_max_right N 4
  have hlt := hN (max N 4) (le_max_left N 4)
  have hpow : (3 / 8 : ℝ) ^ (max N 4) = (3 / 8 : ℝ) ^ (max N 4 - 2) * (3 / 8 : ℝ) ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow, ← mul_assoc] at hlt
  exact lt_of_mul_lt_mul_right hlt (by positivity)

/-- **Refutation of Corollary (`eq:pde_bound`, `main.tex:177–182`) even for active `R_Y`
parameters (fixed grid spacing `Δx > 0`)**: for every `Δx > 0`, every `c_p > 0`, and every
polynomial exponent `a_p : ℝ`, there exists a system size `n ≥ 4` at shallow depth `L = 1`
such that the gradient variance of `discretePhysicsLossParam n Δx` with respect to the
active `R_Y` angle `θ_{n-1}` is strictly smaller than `c_p / n^{a_p}`. -/
theorem corollary_pde_bound_refuted_active_ry {Δx c_p : ℝ} (hΔ : 0 < Δx) (hc : 0 < c_p)
    (a_p : ℝ) :
    ∃ n : ℕ, ∃ hn : 4 ≤ n,
      ProbabilityTheory.variance
          (partialDeriv (ryIdx n 1 0 ⟨n - 1, by omega⟩) (discretePhysicsLossParam n Δx))
          (uniformParamMeasure n 1) < c_p / (n : ℝ) ^ a_p := by
  let k : ℕ := Int.toNat (max 0 ⌈a_p⌉)
  have hak : a_p ≤ (k : ℝ) := by
    have h1 : a_p ≤ (⌈a_p⌉ : ℝ) := Int.le_ceil a_p
    have h2 : (⌈a_p⌉ : ℝ) ≤ (max 0 ⌈a_p⌉ : ℤ) := by exact_mod_cast le_max_right 0 ⌈a_p⌉
    have h3 : ((max 0 ⌈a_p⌉).toNat : ℤ) = max 0 ⌈a_p⌉ := Int.toNat_of_nonneg (le_max_left 0 _)
    have h4 : (k : ℝ) = ((max 0 ⌈a_p⌉ : ℤ) : ℝ) := by exact_mod_cast h3
    linarith
  obtain ⟨n, hn4, hlt⟩ :=
    exists_nat_ge_four_pow_mul_three_eighths_lt k (B := c_p * Δx ^ 4) (by positivity)
  refine ⟨n, hn4, ?_⟩
  have hvar := variance_deriv_discretePhysicsLoss_last_ry_le (n := n) (by omega) hΔ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hrpow : (n : ℝ) ^ a_p ≤ (n : ℝ) ^ k := by
    rw [← Real.rpow_natCast (n : ℝ) k]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hak
  have hn2_ge1 : (1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ n - 2 by omega)
  have hinv_le : (((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ^ 2 ≤ (Δx ^ 4)⁻¹ := by
    have hmul : Δx ^ 2 ≤ ((n - 2 : ℕ) : ℝ) * Δx ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right hn2_ge1 (sq_nonneg Δx)
    have hinv : (((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ≤ (Δx ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hmul
    calc
      (((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ^ 2 ≤ ((Δx ^ 2)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinv 2
      _ = (Δx ^ 4)⁻¹ := by rw [inv_pow]; ring
  calc
    ProbabilityTheory.variance
        (partialDeriv (ryIdx n 1 0 ⟨n - 1, by omega⟩) (discretePhysicsLossParam n Δx))
        (uniformParamMeasure n 1)
        ≤ (((n - 2 : ℕ) : ℝ) * Δx ^ 2)⁻¹ ^ 2 * (3 / 8 : ℝ) ^ (n - 2) := hvar
    _ ≤ (Δx ^ 4)⁻¹ * (3 / 8 : ℝ) ^ (n - 2) :=
        mul_le_mul_of_nonneg_right hinv_le (by positivity)
    _ < c_p / (n : ℝ) ^ k := by
        rw [lt_div_iff₀ (by positivity)]
        have hmul_pos : 0 < Δx ^ 4 := by positivity
        rw [inv_mul_eq_div, div_mul_eq_mul_div, div_lt_iff₀ hmul_pos, mul_comm ((3 / 8 : ℝ) ^ _)]
        exact hlt
    _ ≤ c_p / (n : ℝ) ^ a_p :=
        div_le_div_of_nonneg_left hc.le (Real.rpow_pos_of_pos hn_pos a_p) hrpow

/-- **Refutation of Corollary (`eq:pde_bound`) even under a refining grid `Δx = 1 / n`**:
even when `Δx = 1 / n` amplifies the finite-difference prefactor by `n^4`, the exponential
factor `(3/8)^{n-2}` still dominates every inverse polynomial `c_p / n^{a_p}`. -/
theorem corollary_pde_bound_refuted_active_ry_refining_grid {c_p : ℝ} (hc : 0 < c_p) (a_p : ℝ) :
    ∃ n : ℕ, ∃ hn : 4 ≤ n,
      ProbabilityTheory.variance
          (partialDeriv (ryIdx n 1 0 ⟨n - 1, by omega⟩)
            (discretePhysicsLossParam n (1 / (n : ℝ))))
          (uniformParamMeasure n 1) < c_p / (n : ℝ) ^ a_p := by
  let k : ℕ := Int.toNat (max 0 ⌈a_p⌉)
  have hak : a_p ≤ (k : ℝ) := by
    have h1 : a_p ≤ (⌈a_p⌉ : ℝ) := Int.le_ceil a_p
    have h2 : (⌈a_p⌉ : ℝ) ≤ (max 0 ⌈a_p⌉ : ℤ) := by exact_mod_cast le_max_right 0 ⌈a_p⌉
    have h3 : ((max 0 ⌈a_p⌉).toNat : ℤ) = max 0 ⌈a_p⌉ := Int.toNat_of_nonneg (le_max_left 0 _)
    have h4 : (k : ℝ) = ((max 0 ⌈a_p⌉ : ℤ) : ℝ) := by exact_mod_cast h3
    linarith
  obtain ⟨n, hn4, hlt⟩ :=
    exists_nat_ge_four_pow_mul_three_eighths_lt (k + 4) hc
  refine ⟨n, hn4, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hΔ : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have hvar := variance_deriv_discretePhysicsLoss_last_ry_le (n := n) (by omega) hΔ
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hrpow : (n : ℝ) ^ a_p ≤ (n : ℝ) ^ k := by
    rw [← Real.rpow_natCast (n : ℝ) k]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hak
  have hn2_ge1 : (1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ n - 2 by omega)
  have hinv_le : (((n - 2 : ℕ) : ℝ) * (1 / (n : ℝ)) ^ 2)⁻¹ ^ 2 ≤ (n : ℝ) ^ 4 := by
    have hmul : (1 / (n : ℝ)) ^ 2 ≤ ((n - 2 : ℕ) : ℝ) * (1 / (n : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg (1 / (n : ℝ))]
    have hinv : (((n - 2 : ℕ) : ℝ) * (1 / (n : ℝ)) ^ 2)⁻¹ ≤ ((1 / (n : ℝ)) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hmul
    calc
      (((n - 2 : ℕ) : ℝ) * (1 / (n : ℝ)) ^ 2)⁻¹ ^ 2 ≤ (((1 / (n : ℝ)) ^ 2)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinv 2
      _ = (n : ℝ) ^ 4 := by field_simp [ne_of_gt hn_pos]
  calc
    ProbabilityTheory.variance
        (partialDeriv (ryIdx n 1 0 ⟨n - 1, by omega⟩)
          (discretePhysicsLossParam n (1 / (n : ℝ))))
        (uniformParamMeasure n 1)
        ≤ (((n - 2 : ℕ) : ℝ) * (1 / (n : ℝ)) ^ 2)⁻¹ ^ 2 * (3 / 8 : ℝ) ^ (n - 2) := hvar
    _ ≤ (n : ℝ) ^ 4 * (3 / 8 : ℝ) ^ (n - 2) :=
        mul_le_mul_of_nonneg_right hinv_le (by positivity)
    _ < c_p / (n : ℝ) ^ k := by
        rw [lt_div_iff₀ (by positivity)]
        calc
          (n : ℝ) ^ 4 * (3 / 8 : ℝ) ^ (n - 2) * (n : ℝ) ^ k
              = (n : ℝ) ^ (k + 4) * (3 / 8 : ℝ) ^ (n - 2) := by rw [pow_add]; ring
          _ < c_p := hlt
    _ ≤ c_p / (n : ℝ) ^ a_p :=
        div_le_div_of_nonneg_left hc.le (Real.rpow_pos_of_pos hn_pos a_p) hrpow

/-! ### Section 3.3 Combined Bound (`eq:combined_bound`, `main.tex:207–212`) -/

/-- Exact variance-covariance identity for a combined loss gradient `X + λ Y`:
`Var[X + λ Y] = Var[X] + 2 λ Cov[X, Y] + λ^2 Var[Y]`, showing the covariance cross-term
omitted from Eq. `eq:combined_bound`. -/
theorem variance_combined_loss_identity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (lam : ℝ) :
    ProbabilityTheory.variance (fun ω ↦ X ω + lam * Y ω) μ =
      ProbabilityTheory.variance X μ +
        2 * lam * ProbabilityTheory.covariance X Y μ +
        lam ^ 2 * ProbabilityTheory.variance Y μ := by
  have hlamY : MemLp (fun ω ↦ lam * Y ω) 2 μ := by
    simpa [Pi.smul_def, smul_eq_mul] using hY.const_smul lam
  have hadd := ProbabilityTheory.variance_add hX hlamY
  have hcov : ProbabilityTheory.covariance X (fun ω ↦ lam * Y ω) μ =
      lam * ProbabilityTheory.covariance X Y μ :=
    ProbabilityTheory.covariance_const_mul_right lam
  have hvarY : ProbabilityTheory.variance (fun ω ↦ lam * Y ω) μ =
      lam ^ 2 * ProbabilityTheory.variance Y μ :=
    ProbabilityTheory.variance_const_mul lam Y μ
  change ProbabilityTheory.variance (X + fun ω ↦ lam * Y ω) μ = _
  rw [hadd, hcov, hvarY]
  ring

/-- **Anti-correlated gradient cancellation**: whenever `λ ≠ 0`, setting `Y = -λ⁻¹ X` yields
`Var[X + λ Y] = 0` while `Var[X] + λ^2 Var[Y] = 2 Var[X]`, showing that omitting the
covariance cross-term `2 λ Cov[X, Y]` from Eq. `eq:combined_bound` is invalid even when both
individual loss variances are strictly positive. -/
theorem combined_bound_covariance_cancellation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : Ω → ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    ProbabilityTheory.variance (fun ω ↦ X ω + lam * (-(lam⁻¹) * X ω)) μ = 0 ∧
      ProbabilityTheory.variance X μ +
          lam ^ 2 * ProbabilityTheory.variance (fun ω ↦ -(lam⁻¹) * X ω) μ =
        2 * ProbabilityTheory.variance X μ := by
  have hzero : (fun ω ↦ X ω + lam * (-(lam⁻¹) * X ω)) = 0 := by
    funext ω
    simp only [Pi.zero_apply]
    field_simp [hlam]
    ring
  refine ⟨by rw [hzero, ProbabilityTheory.variance_zero], ?_⟩
  rw [ProbabilityTheory.variance_const_mul]
  field_simp [hlam]
  ring

/-- **Refutation of Section 3.3 Combined Bound (`eq:combined_bound`, `main.tex:207–212`)
for dead `R_Z` parameters**: for any data loss `L_data(φ) = expectationVal O (pqcState ...)`,
any PDE loss `pdeLoss R`, any weight `λ : ℝ`, and any `n ≥ 1, L ≥ 1`, the combined gradient
variance vanishes identically on every first-layer `R_Z` parameter. -/
theorem combined_bound_refuted_rz {n L N_c : ℕ} (hn : 0 < n) (hL : 0 < L)
    (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (R : Fin N_c → (Fin n → ℝ) → ℝ) (lam : ℝ) (k : Fin n)
    {c_p c_narrow : ℝ} (hc_p : 0 < c_p) (hc_n : 0 < c_narrow) (a_p a_narrow : ℝ) :
    let comb : (Fin (2 * n * L) → ℝ) → ℝ := fun φ ↦
      expectationVal O (pqcState (physAnsatzCircuit n L φ)) +
        lam * pdeLoss R (pqcState (physAnsatzCircuit n L φ))
    ProbabilityTheory.variance
        (partialDeriv (rzIdx n L ⟨0, hL⟩ k) comb) (uniformParamMeasure n L) = 0 ∧
      ProbabilityTheory.variance
        (partialDeriv (rzIdx n L ⟨0, hL⟩ k) comb) (uniformParamMeasure n L) <
        c_p / (n : ℝ) ^ a_p + lam ^ 2 * (c_narrow / (n : ℝ) ^ a_narrow) := by
  intro comb
  have hindep : ∀ φ t, comb (Function.update φ (rzIdx n L ⟨0, hL⟩ k) t) = comb φ := by
    intro φ t
    have hO := expectationVal_physAnsatz_indep_first_rz hL O φ k t
    have hpde :
        pdeLoss R (pqcState (physAnsatzCircuit n L (Function.update φ (rzIdx n L ⟨0, hL⟩ k) t))) =
          pdeLoss R (pqcState (physAnsatzCircuit n L φ)) := by
      refine pdeLoss_congr_pauliZVector R ?_
      funext m
      rw [pauliZVector_apply, pauliZVector_apply]
      exact pauliZExpect_physAnsatz_indep_first_rz hL φ k m t
    simp only [comb, hO, hpde]
  have hzero : partialDeriv (rzIdx n L ⟨0, hL⟩ k) comb = 0 :=
    funext fun φ ↦ partialDeriv_eq_zero_of_indep _ hindep φ
  have hvar : ProbabilityTheory.variance
      (partialDeriv (rzIdx n L ⟨0, hL⟩ k) comb) (uniformParamMeasure n L) = 0 := by
    rw [hzero, ProbabilityTheory.variance_zero]
  refine ⟨hvar, ?_⟩
  rw [hvar]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : 0 < c_p / (n : ℝ) ^ a_p := div_pos hc_p (Real.rpow_pos_of_pos hn_pos a_p)
  have h2 : 0 ≤ lam ^ 2 * (c_narrow / (n : ℝ) ^ a_narrow) :=
    mul_nonneg (sq_nonneg lam) (div_nonneg hc_n.le (Real.rpow_pos_of_pos hn_pos a_narrow).le)
  linarith

/-- **Refutation of Section 3.3 Combined Bound (`eq:combined_bound`) even for active `R_Y`
parameters**: taking the paper's local data cost `L_data = f_0` (`main.tex:255`) plus
`λ * L_phys` (`eq:discrete_physics`), for every `Δx > 0`, `λ : ℝ`, `c_p > 0`, `c_narrow > 0`,
and exponents `a_p, a_narrow : ℝ`, there exists `n ≥ 4` at depth `L = 1` where the gradient
variance with respect to `θ_{n-1}` is strictly below
`c_p / n^{a_p} + λ^2 c_narrow / n^{a_narrow}`. -/
theorem combined_bound_refuted_active_ry {Δx lam c_p c_narrow : ℝ} (hΔ : 0 < Δx)
    (hc_p : 0 < c_p) (hc_n : 0 < c_narrow) (a_p a_narrow : ℝ) :
    ∃ n : ℕ, ∃ hn : 4 ≤ n,
      ProbabilityTheory.variance
          (partialDeriv (ryIdx n 1 0 ⟨n - 1, by omega⟩)
            (fun φ ↦ localDataCostParam (by omega) φ + lam * discretePhysicsLossParam n Δx φ))
          (uniformParamMeasure n 1) <
        c_p / (n : ℝ) ^ a_p + lam ^ 2 * (c_narrow / (n : ℝ) ^ a_narrow) := by
  have hc' : 0 < c_p / (lam ^ 2 + 1) := by positivity
  obtain ⟨n, hn4, hlt⟩ := corollary_pde_bound_refuted_active_ry hΔ hc' a_p
  refine ⟨n, hn4, ?_⟩
  let jLast : Fin (2 * n * 1) := ryIdx n 1 0 ⟨n - 1, by omega⟩
  have hderiv_eq :
      partialDeriv jLast
          (fun φ ↦ localDataCostParam (by omega) φ + lam * discretePhysicsLossParam n Δx φ) =
        fun φ ↦ lam * partialDeriv jLast (discretePhysicsLossParam n Δx) φ := by
    funext φ
    have hlocal_const : ∀ t : ℝ,
        localDataCostParam (by omega) (Function.update φ jLast t) =
          localDataCostParam (by omega) φ := fun t ↦ by
      simp only [localDataCostParam, pauliZExpect_depthOne_eq_prefixCosProd]
      exact prefixCosProd_update_of_gt (by dsimp; omega) φ t
    have hfn :
        (fun t ↦ localDataCostParam (by omega) (Function.update φ jLast t) +
          lam * discretePhysicsLossParam n Δx (Function.update φ jLast t)) =
        fun t ↦ localDataCostParam (by omega) φ +
          lam * discretePhysicsLossParam n Δx (Function.update φ jLast t) :=
      funext fun t ↦ by rw [hlocal_const t]
    simp only [partialDeriv, hfn]
    rw [deriv_const_add, deriv_const_mul_field]
  rw [hderiv_eq, ProbabilityTheory.variance_const_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnonneg : 0 ≤ lam ^ 2 * (c_narrow / (n : ℝ) ^ a_narrow) :=
    mul_nonneg (sq_nonneg lam) (div_nonneg hc_n.le (Real.rpow_pos_of_pos hn_pos a_narrow).le)
  have hvar_nonneg : 0 ≤ ProbabilityTheory.variance
      (partialDeriv jLast (discretePhysicsLossParam n Δx)) (uniformParamMeasure n 1) :=
    ProbabilityTheory.variance_nonneg _ _
  have hstep1 :
      lam ^ 2 * ProbabilityTheory.variance
          (partialDeriv jLast (discretePhysicsLossParam n Δx)) (uniformParamMeasure n 1) <
        c_p / (n : ℝ) ^ a_p := by
    have hlam_lt : lam ^ 2 < lam ^ 2 + 1 := by linarith
    have h1 : lam ^ 2 * ProbabilityTheory.variance
          (partialDeriv jLast (discretePhysicsLossParam n Δx)) (uniformParamMeasure n 1) ≤
        (lam ^ 2 + 1) * ProbabilityTheory.variance
          (partialDeriv jLast (discretePhysicsLossParam n Δx)) (uniformParamMeasure n 1) :=
      mul_le_mul_of_nonneg_right hlam_lt.le hvar_nonneg
    have h2 : (lam ^ 2 + 1) * ProbabilityTheory.variance
          (partialDeriv jLast (discretePhysicsLossParam n Δx)) (uniformParamMeasure n 1) <
        (lam ^ 2 + 1) * (c_p / (lam ^ 2 + 1) / (n : ℝ) ^ a_p) :=
      mul_lt_mul_of_pos_left hlt (by positivity)
    have h3 : (lam ^ 2 + 1) * (c_p / (lam ^ 2 + 1) / (n : ℝ) ^ a_p) = c_p / (n : ℝ) ^ a_p := by
      have hne : lam ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hne]
    linarith
  linarith

/-! ### Standing-hypothesis non-vacuity witness -/

/-- Concrete non-degenerate witness verifying that all standing hypotheses of the Corollary
and Section 3.3 combined bound hold simultaneously on `n = 4` qubits, `L = 1` layer,
`Δx = 1/4`: `uniformParamMeasure 4 1` is a probability measure, `discretePhysicsLossParam`
is `3`-local, takes value `0` and strictly positive values, and has a strictly nonzero
gradient with respect to the active `R_Y` parameter `θ_3` at an explicit point. -/
theorem corollary_standing_hyps_nonvacuous :
    IsProbabilityMeasure (uniformParamMeasure 4 1) ∧
    (∀ j : Fin (4 - 2),
      IsKLocalCost 3 (fun ψ ↦ (discretePhysicsResidual 4 (1 / 4) j (pauliZVector ψ)) ^ 2)) ∧
    (∃ φ : Fin (2 * 4 * 1) → ℝ,
      partialDeriv (ryIdx 4 1 0 ⟨3, by omega⟩) (discretePhysicsLossParam 4 (1 / 4)) φ ≠ 0) := by
  refine ⟨isProbabilityMeasure_uniformParamMeasure 4 1, discretePhysicsLoss_isLocal 4 (1 / 4), ?_⟩
  let jLast : Fin (2 * 4 * 1) := ryIdx 4 1 0 ⟨3, by omega⟩
  let φ₀ : Fin (2 * 4 * 1) → ℝ := Function.update (fun _ ↦ 0) jLast (Real.pi / 2)
  refine ⟨φ₀, ?_⟩
  rw [partialDeriv_discretePhysicsLoss_last_ry (by omega) (1 / 4) φ₀]
  have hP : prefixCosProd (4 - 3) φ₀ = 1 := by
    unfold prefixCosProd
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hle : i.1 ≤ 4 - 3 := (Finset.mem_filter.mp hi).2
    have hne : ryIdx 4 1 0 i ≠ jLast := fun h ↦ by
      have := congrArg Fin.val (ryIdx_eq_iff.mp h).2; dsimp at this; omega
    dsimp only [φ₀]
    rw [Function.update_of_ne hne, Real.cos_zero]
  have hc1 : Real.cos (φ₀ (ryIdx 4 1 0 ⟨4 - 2, by omega⟩)) = 1 := by
    have hne : ryIdx 4 1 0 ⟨4 - 2, by omega⟩ ≠ jLast := fun h ↦ by
      have := congrArg Fin.val (ryIdx_eq_iff.mp h).2; dsimp at this; omega
    dsimp only [φ₀]
    rw [Function.update_of_ne hne, Real.cos_zero]
  have hc2 : Real.cos (φ₀ jLast) = 0 := by
    dsimp only [φ₀]
    rw [Function.update_self, Real.cos_pi_div_two]
  have hs2 : Real.sin (φ₀ jLast) = 1 := by
    dsimp only [φ₀]
    rw [Function.update_self, Real.sin_pi_div_two]
  change -((4 - 2 : ℕ) : ℝ)⁻¹ *
      (prefixCosProd (4 - 3) φ₀ ^ 2 * Real.cos (φ₀ (ryIdx 4 1 0 ⟨4 - 2, by omega⟩)) *
        (Real.cos (φ₀ (ryIdx 4 1 0 ⟨4 - 2, by omega⟩)) * Real.cos (φ₀ jLast) - 1) *
        Real.sin (φ₀ jLast) / (2 * (1 / 4 : ℝ) ^ 2)) ≠ 0
  rw [hP, hc1, hc2, hs2]
  norm_num

end Papers.arxiv_2604_09957
