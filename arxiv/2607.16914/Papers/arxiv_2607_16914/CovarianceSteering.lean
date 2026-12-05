module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor N. Wolf, Jay W. McMahon,
   "Approximate Relative Entropy Constraints for Nonlinear Covariance Steering Under
   Distribution Ambiguity", arXiv:2607.16914 (v1), https://arxiv.org/abs/2607.16914v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.SchurComplement
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.Metrizable.Basic

/-!
# Standard Covariance Steering via First-Order Hold Discretization

This module formalizes Section 3.3.1 (*Standard Covariance Steering*) of Trevor N. Wolf and
Jay W. McMahon, *Approximate Relative Entropy Constraints for Nonlinear Covariance Steering Under
Distribution Ambiguity* (`arXiv:2607.16914v1`).

## Main declarations

* `fohWeightMinus`, `fohWeightPlus`, `fohStateMat`, `fohInputMatMinus`, `fohInputMatPlus`,
  `fohNoiseCov`, `fohNoiseVec`: First-Order Hold (FOH) interpolation weights and discrete-time
  linearized system matrices over `[t0, t1]`.
* `foh_variation_of_constants`, `foh_feedback_relation`, `foh_feedback_discrete_dynamics`: exact
  variation-of-constants integration of the continuous-time FOH linearized deviation dynamics and
  specialization to linear state feedback `u0 = K0 *ᵥ x t0`, `u1 = K1 *ᵥ x t1`.
* `fohNoiseCov_posSemidef`: positive semidefiniteness of the integrated FOH process noise
  covariance matrix when `t0 ≤ t1` and `Q.PosSemidef`.
* `fohCovStep`, `foh_covariance_evolution_algebraic`, `foh_covariance_evolution_probabilistic`:
  the discrete-time covariance propagation identity (`eqn:const_1`), proved both algebraically and
  probabilistically for `L²` random vectors under independent additive process noise.
* `schurLMI`, `posSemidef_schurLMI_iff`, `posSemidef_schurLMI_of_feedback`: the block-matrix
  Schur complement LMI (`eqn:const_2`) and its exact equivalence with `Y - U * P⁻¹ * Uᵀ ⪰ 0`.
* `covarianceSteeringCost`, `StandardCovarianceSteeringProblem`, `IsFeasibleStandardCS`,
  `convex_isFeasibleStandardCS`, `exists_feasible_standardCS_witness`: the standard covariance
  steering semidefinite program, convexity of its feasible trajectory set, and a concrete
  `n = 2, m = 1, N = 2` double-integrator witness.

## Source correspondence

* Continuous-time FOH deviation dynamics and variation-of-constants discretization:
  `methods.tex`, Section 3.3.1, Eqs. (38)–(39) and (42)–(47).
* Discrete covariance evolution equation: `methods.tex`, Eq. (40).
* Schur complement LMI constraint: `methods.tex`, Eq. (41).
* Standard covariance steering SDP and quadratic control cost: `methods.tex`, Eqs. (48a)–(49).

## Formalization Notes

* In `methods.tex`, Eq. (38) (`arXiv:2607.16914v1`), the inverse factor on the left-hand side is
  printed as `(I - B_k^{-} K_{k+1})^{-1}` instead of `(I - B_k^{+} K_{k+1})^{-1}`. Both the FOH
  variation-of-constants integration and the subsequent discrete covariance evolution Eq. (40)
  (`B_k^{+} U_{k+1}` and `- B_k^{+} Y_{k+1} B_k^{+\top}`) use `B_k^{+}` multiplying `K_{k+1}`;
  `foh_feedback_relation` and `foh_feedback_discrete_dynamics` formalize the repaired `B_k^{+}`
  form.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace Matrix.Norms.Operator

namespace Papers.arxiv_2607_16914

/-- Scoped `ENormedAddMonoid` instance on real matrices induced by the Frobenius operator norm. -/
noncomputable scoped instance matrixENormedAddMonoid (n m : ℕ) :
    ENormedAddMonoid (Matrix (Fin n) (Fin m) ℝ) :=
  NormedAddGroup.toENormedAddMonoid

/-- Scoped `PseudoMetrizableSpace` instance on real matrices. -/
scoped instance matrixPseudoMetrizableSpace (n m : ℕ) :
    TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin n) (Fin m) ℝ) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin n → Fin m → ℝ))

/-! ### First-Order Hold (FOH) Interpolation Weights and Discretization Matrices -/

/-- Backward-endpoint First-Order Hold (FOH) interpolation weight `(t1 - tau) / (t1 - t0)`. -/
noncomputable def fohWeightMinus (t0 t1 tau : ℝ) : ℝ :=
  (t1 - tau) / (t1 - t0)

/-- Forward-endpoint First-Order Hold (FOH) interpolation weight `(tau - t0) / (t1 - t0)`. -/
noncomputable def fohWeightPlus (t0 t1 tau : ℝ) : ℝ :=
  (tau - t0) / (t1 - t0)

theorem fohWeightMinus_def (t0 t1 tau : ℝ) :
    fohWeightMinus t0 t1 tau = (t1 - tau) / (t1 - t0) := rfl

theorem fohWeightPlus_def (t0 t1 tau : ℝ) :
    fohWeightPlus t0 t1 tau = (tau - t0) / (t1 - t0) := rfl

/-- The two FOH interpolation weights form a partition of unity whenever `t0 ≠ t1`. -/
theorem fohWeightMinus_add_fohWeightPlus {t0 t1 : ℝ} (ht : t0 ≠ t1) (tau : ℝ) :
    fohWeightMinus t0 t1 tau + fohWeightPlus t0 t1 tau = 1 := by
  have hne : t1 - t0 ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [fohWeightMinus_def, fohWeightPlus_def, ← add_div]
  have hnum : (t1 - tau) + (tau - t0) = t1 - t0 := by ring
  rw [hnum, div_self hne]

theorem fohWeightMinus_nonneg {t0 t1 tau : ℝ} (ht : t0 < t1) (hτ : tau ≤ t1) :
    0 ≤ fohWeightMinus t0 t1 tau :=
  div_nonneg (sub_nonneg.mpr hτ) (sub_pos.mpr ht).le

theorem fohWeightPlus_nonneg {t0 t1 tau : ℝ} (ht : t0 < t1) (hτ : t0 ≤ tau) :
    0 ≤ fohWeightPlus t0 t1 tau :=
  div_nonneg (sub_nonneg.mpr hτ) (sub_pos.mpr ht).le

@[simp]
theorem fohWeightMinus_left {t0 t1 : ℝ} (ht : t0 ≠ t1) :
    fohWeightMinus t0 t1 t0 = 1 :=
  div_self (sub_ne_zero.mpr ht.symm)

@[simp]
theorem fohWeightMinus_right (t0 t1 : ℝ) :
    fohWeightMinus t0 t1 t1 = 0 := by
  simp [fohWeightMinus_def]

@[simp]
theorem fohWeightPlus_left (t0 t1 : ℝ) :
    fohWeightPlus t0 t1 t0 = 0 := by
  simp [fohWeightPlus_def]

@[simp]
theorem fohWeightPlus_right {t0 t1 : ℝ} (ht : t0 ≠ t1) :
    fohWeightPlus t0 t1 t1 = 1 :=
  div_self (sub_ne_zero.mpr ht.symm)

/-- Discrete-time state transition matrix `Φ t1 t0` over `[t0, t1]`. -/
def fohStateMat {n : ℕ} (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ) (t0 t1 : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Φ t1 t0

@[simp]
theorem fohStateMat_def {n : ℕ} (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ) (t0 t1 : ℝ) :
    fohStateMat Φ t0 t1 = Φ t1 t0 := rfl

/-- Discrete-time FOH input matrix associated with the initial node control `u(t0)`. -/
noncomputable def fohInputMatMinus {n m : ℕ}
    (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (t0 t1 : ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Φ t1 t0 * ∫ tau in t0..t1, fohWeightMinus t0 t1 tau • (Φ t0 tau * B tau)

theorem fohInputMatMinus_def {n m : ℕ}
    (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (t0 t1 : ℝ) :
    fohInputMatMinus Φ B t0 t1 =
      Φ t1 t0 * ∫ tau in t0..t1, fohWeightMinus t0 t1 tau • (Φ t0 tau * B tau) := rfl

/-- Discrete-time FOH input matrix associated with the terminal node control `u(t1)`. -/
noncomputable def fohInputMatPlus {n m : ℕ}
    (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (t0 t1 : ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Φ t1 t0 * ∫ tau in t0..t1, fohWeightPlus t0 t1 tau • (Φ t0 tau * B tau)

theorem fohInputMatPlus_def {n m : ℕ}
    (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (t0 t1 : ℝ) :
    fohInputMatPlus Φ B t0 t1 =
      Φ t1 t0 * ∫ tau in t0..t1, fohWeightPlus t0 t1 tau • (Φ t0 tau * B tau) := rfl

/-- Discrete-time process noise covariance matrix over `[t0, t1]` with noise covariance `Q`. -/
noncomputable def fohNoiseCov {n p : ℕ}
    (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (G : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ)
    (t0 t1 : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∫ tau in t0..t1, Φ t1 tau * G tau * Q * (G tau)ᵀ * (Φ t1 tau)ᵀ

theorem fohNoiseCov_def {n p : ℕ}
    (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (G : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ)
    (t0 t1 : ℝ) :
    fohNoiseCov Φ G Q t0 t1 =
      ∫ tau in t0..t1, Φ t1 tau * G tau * Q * (G tau)ᵀ * (Φ t1 tau)ᵀ := rfl

/-- For identity noise covariance `Q = 1`, `fohNoiseCov` reduces to the Gramian integral. -/
theorem fohNoiseCov_unit {n p : ℕ}
    (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (G : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (t0 t1 : ℝ) :
    fohNoiseCov Φ G (1 : Matrix (Fin p) (Fin p) ℝ) t0 t1 =
      ∫ tau in t0..t1, Φ t1 tau * G tau * (G tau)ᵀ * (Φ t1 tau)ᵀ := by
  simp [fohNoiseCov_def]

/-- Integrated discrete-time disturbance vector over `[t0, t1]`. -/
noncomputable def fohNoiseVec {n p : ℕ}
    (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (G : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (w : ℝ → Fin p → ℝ)
    (t0 t1 : ℝ) : Fin n → ℝ :=
  Φ t1 t0 *ᵥ ∫ tau in t0..t1, Φ t0 tau *ᵥ (G tau *ᵥ w tau)

theorem fohNoiseVec_def {n p : ℕ}
    (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (G : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (w : ℝ → Fin p → ℝ)
    (t0 t1 : ℝ) :
    fohNoiseVec Φ G w t0 t1 =
      Φ t1 t0 *ᵥ ∫ tau in t0..t1, Φ t0 tau *ᵥ (G tau *ᵥ w tau) := rfl

/-! ### Variation-of-Constants Integration and Noise Covariance Positivity -/

private noncomputable def clmOfLinear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗ[ℝ] F) :
    E →L[ℝ] F :=
  ⟨L, L.continuous_of_finiteDimensional⟩

private noncomputable def mulVecCLM (n : ℕ) :=
  clmOfLinear (E := Matrix (Fin n) (Fin n) ℝ) (F := (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    { toFun := fun M ↦ clmOfLinear (Matrix.mulVecLin M)
      map_add' := fun M N ↦ by ext v i; simp [clmOfLinear]
      map_smul' := fun c M ↦ by ext v i; simp [clmOfLinear] }

private lemma mulVecCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    mulVecCLM n M v = M *ᵥ v := rfl

private noncomputable def rightMulVecCLM (n m : ℕ) (u : Fin m → ℝ) :=
  clmOfLinear (E := Matrix (Fin n) (Fin m) ℝ) (F := Fin n → ℝ)
    { toFun := fun M ↦ M *ᵥ u
      map_add' := fun M N ↦ add_mulVec M N u
      map_smul' := fun c M ↦ smul_mulVec c M u }

private lemma hasDerivAt_stateTransition_right {n : ℕ}
    (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t0 : ℝ)
    (hΦ_deriv : ∀ s tau, HasDerivAt (fun t ↦ Φ t s) (A tau * Φ tau s) tau)
    (hΦ_one : ∀ s, Φ s s = 1)
    (hΦ_cocycle : ∀ t r s, Φ t r * Φ r s = Φ t s)
    (tau : ℝ) :
    HasDerivAt (fun t ↦ Φ t0 t) (-(Φ t0 tau * A tau)) tau := by
  let u : ℝ → (Matrix (Fin n) (Fin n) ℝ)ˣ := fun t ↦
    { val := Φ t t0
      inv := Φ t0 t
      val_inv := by rw [hΦ_cocycle, hΦ_one]
      inv_val := by rw [hΦ_cocycle, hΦ_one] }
  have hinv_eq : (fun t ↦ Ring.inverse (Φ t t0)) = fun t ↦ Φ t0 t := by
    ext t i j
    change Ring.inverse (u t : Matrix (Fin n) (Fin n) ℝ) i j = (u t).inv i j
    rw [Ring.inverse_unit (u t)]
    rfl
  have hD := (hasFDerivAt_ringInverse (u tau)).comp_hasDerivAt tau (hΦ_deriv t0 tau)
  have hsimp :
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ)
        (↑(u tau)⁻¹ : Matrix (Fin n) (Fin n) ℝ) ↑(u tau)⁻¹) (A tau * Φ tau t0) =
        -(Φ t0 tau * A tau) := by
    change -(Φ t0 tau * (A tau * Φ tau t0) * Φ t0 tau) = -(Φ t0 tau * A tau)
    simp only [Matrix.mul_assoc, hΦ_cocycle tau t0 tau, hΦ_one tau, Matrix.mul_one]
  change HasDerivAt (fun t ↦ Ring.inverse (Φ t t0)) _ tau at hD
  rw [hinv_eq, hsimp] at hD
  exact hD

private lemma intervalIntegrable_continuous_matrix_mul {n m : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {N : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {t0 t1 : ℝ} (hM : Continuous M) (hN : IntervalIntegrable N volume t0 t1) :
    IntervalIntegrable (fun tau ↦ M tau * N tau) volume t0 t1 := by
  let e := clmOfLinear (E := Matrix (Fin n) (Fin m) ℝ) (F := Fin n → Fin m → ℝ)
    { toFun := fun X i j ↦ X i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eInv := clmOfLinear (E := Fin n → Fin m → ℝ) (F := Matrix (Fin n) (Fin m) ℝ)
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hN_pi : Integrable (fun tau ↦ e (N tau)) (volume.restrict (Set.uIoc t0 t1)) :=
    e.integrable_comp hN.def'
  have hN_entry : ∀ k b, IntervalIntegrable (fun tau ↦ N tau k b) volume t0 t1 := fun k b ↦
    intervalIntegrable_iff.mpr ((integrable_pi_iff.mp ((integrable_pi_iff.mp hN_pi) k)) b)
  have hMN_entry : ∀ a b,
      IntervalIntegrable (fun tau ↦ (M tau * N tau) a b) volume t0 t1 := by
    intro a b
    have heq : (fun tau ↦ (M tau * N tau) a b) =
        ∑ k : Fin n, fun tau ↦ M tau a k * N tau k b := by
      ext tau
      simp [Matrix.mul_apply]
    rw [heq]
    exact IntervalIntegrable.sum Finset.univ fun k _ ↦
      (hN_entry k b).continuousOn_mul
        (((continuous_apply k).comp ((continuous_apply a).comp hM)).continuousOn)
  have hMN_pi : Integrable (fun tau ↦ e (M tau * N tau)) (volume.restrict (Set.uIoc t0 t1)) :=
    integrable_pi_iff.mpr fun a ↦ integrable_pi_iff.mpr fun b ↦ (hMN_entry a b).def'
  have hpi : (fun tau ↦ eInv (e (M tau * N tau))) = fun tau ↦ M tau * N tau := rfl
  rw [← hpi]
  exact intervalIntegrable_iff.mpr (eInv.integrable_comp hMN_pi)

private lemma intervalIntegrable_continuous_matrix_mulVec {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {v : ℝ → Fin n → ℝ}
    {t0 t1 : ℝ} (hM : Continuous M) (hv : IntervalIntegrable v volume t0 t1) :
    IntervalIntegrable (fun tau ↦ M tau *ᵥ v tau) volume t0 t1 := by
  have hv_entry : ∀ k, IntervalIntegrable (fun tau ↦ v tau k) volume t0 t1 := fun k ↦
    intervalIntegrable_iff.mpr ((integrable_pi_iff.mp hv.def') k)
  have hMv_entry : ∀ a,
      IntervalIntegrable (fun tau ↦ (M tau *ᵥ v tau) a) volume t0 t1 := by
    intro a
    have heq : (fun tau ↦ (M tau *ᵥ v tau) a) =
        ∑ k : Fin n, fun tau ↦ M tau a k * v tau k := by
      ext tau
      simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact IntervalIntegrable.sum Finset.univ fun k _ ↦
      (hv_entry k).continuousOn_mul
        (((continuous_apply k).comp ((continuous_apply a).comp hM)).continuousOn)
  exact intervalIntegrable_iff.mpr (integrable_pi_iff.mpr fun a ↦ (hMv_entry a).def')

/-- Variation-of-constants formula for the continuous-time First-Order Hold (FOH) linearized
deviation dynamics on `[t0, t1]`. -/
theorem foh_variation_of_constants {n m p : ℕ}
    (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (G : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (w : ℝ → Fin p → ℝ)
    (x : ℝ → Fin n → ℝ)
    (u0 u1 : Fin m → ℝ)
    {t0 t1 : ℝ} (ht : t0 < t1)
    (hΦ_deriv : ∀ s tau, HasDerivAt (fun t ↦ Φ t s) (A tau * Φ tau s) tau)
    (hΦ_one : ∀ s, Φ s s = 1)
    (hΦ_cocycle : ∀ t r s, Φ t r * Φ r s = Φ t s)
    (hB : IntervalIntegrable B volume t0 t1)
    (hGw : IntervalIntegrable (fun tau ↦ G tau *ᵥ w tau) volume t0 t1)
    (hx : ∀ tau ∈ Set.Icc t0 t1, HasDerivAt x
      (A tau *ᵥ x tau +
        B tau *ᵥ (fohWeightMinus t0 t1 tau • u0 + fohWeightPlus t0 t1 tau • u1) +
        G tau *ᵥ w tau) tau) :
    x t1 = fohStateMat Φ t0 t1 *ᵥ x t0 + fohInputMatMinus Φ B t0 t1 *ᵥ u0 +
      fohInputMatPlus Φ B t0 t1 *ᵥ u1 +
      Φ t1 t0 *ᵥ ∫ tau in t0..t1, Φ t0 tau *ᵥ (G tau *ᵥ w tau) := by
  have hΦ_right : ∀ tau, HasDerivAt (fun t ↦ Φ t0 t) (-(Φ t0 tau * A tau)) tau :=
    hasDerivAt_stateTransition_right Φ A t0 hΦ_deriv hΦ_one hΦ_cocycle
  have hΦ_cont : Continuous (fun tau ↦ Φ t0 tau) :=
    continuous_iff_continuousAt.mpr fun tau ↦ (hΦ_right tau).continuousAt
  let f1 : ℝ → Fin n → ℝ :=
    fun tau ↦ (fohWeightMinus t0 t1 tau • (Φ t0 tau * B tau)) *ᵥ u0
  let f2 : ℝ → Fin n → ℝ :=
    fun tau ↦ (fohWeightPlus t0 t1 tau • (Φ t0 tau * B tau)) *ᵥ u1
  let f3 : ℝ → Fin n → ℝ :=
    fun tau ↦ Φ t0 tau *ᵥ (G tau *ᵥ w tau)
  have hderiv_prod : ∀ tau ∈ Set.uIcc t0 t1,
      HasDerivAt (fun t ↦ Φ t0 t *ᵥ x t) (f1 tau + f2 tau + f3 tau) tau := by
    intro tau htau
    rw [Set.uIcc_of_le ht.le] at htau
    have hc : HasDerivAt (fun t ↦ mulVecCLM n (Φ t0 t))
        (mulVecCLM n (-(Φ t0 tau * A tau))) tau :=
      (mulVecCLM n).hasFDerivAt.comp_hasDerivAt tau (hΦ_right tau)
    have hclm := (hc.hasFDerivAt.clm_apply (hx tau htau).hasFDerivAt).hasDerivAt
    refine hclm.congr_deriv ?_
    simp only [f1, f2, f3, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, mulVecCLM_apply,
      neg_mulVec, mulVec_add, mulVec_smul, smul_mulVec, mulVec_mulVec]
    abel
  have hint_ΦB : IntervalIntegrable (fun tau ↦ Φ t0 tau * B tau) volume t0 t1 :=
    intervalIntegrable_continuous_matrix_mul hΦ_cont hB
  have hcont_wMinus : ContinuousOn (fohWeightMinus t0 t1) (Set.uIcc t0 t1) :=
    ((continuous_const.sub continuous_id).div_const _).continuousOn
  have hcont_wPlus : ContinuousOn (fohWeightPlus t0 t1) (Set.uIcc t0 t1) :=
    ((continuous_id.sub continuous_const).div_const _).continuousOn
  have hint_wMinus : IntervalIntegrable
      (fun tau ↦ fohWeightMinus t0 t1 tau • (Φ t0 tau * B tau)) volume t0 t1 :=
    hint_ΦB.continuousOn_smul hcont_wMinus
  have hint_wPlus : IntervalIntegrable
      (fun tau ↦ fohWeightPlus t0 t1 tau • (Φ t0 tau * B tau)) volume t0 t1 :=
    hint_ΦB.continuousOn_smul hcont_wPlus
  have hint_f1 : IntervalIntegrable f1 volume t0 t1 :=
    intervalIntegrable_iff.mpr ((rightMulVecCLM n m u0).integrable_comp hint_wMinus.def')
  have hint_f2 : IntervalIntegrable f2 volume t0 t1 :=
    intervalIntegrable_iff.mpr ((rightMulVecCLM n m u1).integrable_comp hint_wPlus.def')
  have hint_f3 : IntervalIntegrable f3 volume t0 t1 :=
    intervalIntegrable_continuous_matrix_mulVec hΦ_cont hGw
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod
    ((hint_f1.add hint_f2).add hint_f3)
  rw [intervalIntegral.integral_add (hint_f1.add hint_f2) hint_f3,
    intervalIntegral.integral_add hint_f1 hint_f2, hΦ_one t0, one_mulVec] at hftc
  have hf1_eq : (∫ tau in t0..t1, f1 tau) =
      (∫ tau in t0..t1, fohWeightMinus t0 t1 tau • (Φ t0 tau * B tau)) *ᵥ u0 :=
    (rightMulVecCLM n m u0).intervalIntegral_comp_comm hint_wMinus
  have hf2_eq : (∫ tau in t0..t1, f2 tau) =
      (∫ tau in t0..t1, fohWeightPlus t0 t1 tau • (Φ t0 tau * B tau)) *ᵥ u1 :=
    (rightMulVecCLM n m u1).intervalIntegral_comp_comm hint_wPlus
  rw [hf1_eq, hf2_eq] at hftc
  have hmul := congrArg (Φ t1 t0 *ᵥ ·) hftc
  rw [mulVec_sub, mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec,
    mulVec_mulVec, hΦ_cocycle t1 t0 t1, hΦ_one t1, one_mulVec, eq_sub_iff_add_eq] at hmul
  rw [← hmul, fohStateMat_def, fohInputMatMinus_def, fohInputMatPlus_def]
  abel

/-- Implicit discrete-time FOH closed-loop relation under linear state feedback
`u0 = K0 *ᵥ x t0`, `u1 = K1 *ᵥ x t1` (repaired form with `B_k⁺` multiplying `K_{k+1}`). -/
theorem foh_feedback_relation {n m p : ℕ}
    (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (G : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (w : ℝ → Fin p → ℝ)
    (x : ℝ → Fin n → ℝ)
    (K0 K1 : Matrix (Fin m) (Fin n) ℝ)
    {t0 t1 : ℝ} (ht : t0 < t1)
    (hΦ_deriv : ∀ s tau, HasDerivAt (fun t ↦ Φ t s) (A tau * Φ tau s) tau)
    (hΦ_one : ∀ s, Φ s s = 1)
    (hΦ_cocycle : ∀ t r s, Φ t r * Φ r s = Φ t s)
    (hB : IntervalIntegrable B volume t0 t1)
    (hGw : IntervalIntegrable (fun tau ↦ G tau *ᵥ w tau) volume t0 t1)
    (hx : ∀ tau ∈ Set.Icc t0 t1, HasDerivAt x
      (A tau *ᵥ x tau +
        B tau *ᵥ (fohWeightMinus t0 t1 tau • (K0 *ᵥ x t0) +
          fohWeightPlus t0 t1 tau • (K1 *ᵥ x t1)) +
        G tau *ᵥ w tau) tau) :
    (1 - fohInputMatPlus Φ B t0 t1 * K1) *ᵥ x t1 =
      (fohStateMat Φ t0 t1 + fohInputMatMinus Φ B t0 t1 * K0) *ᵥ x t0 +
        fohNoiseVec Φ G w t0 t1 := by
  have hvoc := foh_variation_of_constants Φ A B G w x (K0 *ᵥ x t0) (K1 *ᵥ x t1)
    ht hΦ_deriv hΦ_one hΦ_cocycle hB hGw hx
  rw [← fohNoiseVec_def Φ G w t0 t1, mulVec_mulVec, mulVec_mulVec] at hvoc
  rw [sub_mulVec, one_mulVec, add_mulVec]
  conv_lhs =>
    lhs
    rw [hvoc]
  abel

/-- Explicit discrete-time FOH closed-loop update when `1 - fohInputMatPlus Φ B t0 t1 * K1` is
invertible. -/
theorem foh_feedback_discrete_dynamics {n m p : ℕ}
    (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (G : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (w : ℝ → Fin p → ℝ)
    (x : ℝ → Fin n → ℝ)
    (K0 K1 : Matrix (Fin m) (Fin n) ℝ)
    {t0 t1 : ℝ} (ht : t0 < t1)
    (hΦ_deriv : ∀ s tau, HasDerivAt (fun t ↦ Φ t s) (A tau * Φ tau s) tau)
    (hΦ_one : ∀ s, Φ s s = 1)
    (hΦ_cocycle : ∀ t r s, Φ t r * Φ r s = Φ t s)
    (hB : IntervalIntegrable B volume t0 t1)
    (hGw : IntervalIntegrable (fun tau ↦ G tau *ᵥ w tau) volume t0 t1)
    (hx : ∀ tau ∈ Set.Icc t0 t1, HasDerivAt x
      (A tau *ᵥ x tau +
        B tau *ᵥ (fohWeightMinus t0 t1 tau • (K0 *ᵥ x t0) +
          fohWeightPlus t0 t1 tau • (K1 *ᵥ x t1)) +
        G tau *ᵥ w tau) tau)
    (hInv : IsUnit (1 - fohInputMatPlus Φ B t0 t1 * K1)) :
    x t1 = (1 - fohInputMatPlus Φ B t0 t1 * K1)⁻¹ *ᵥ
      ((fohStateMat Φ t0 t1 + fohInputMatMinus Φ B t0 t1 * K0) *ᵥ x t0 +
        fohNoiseVec Φ G w t0 t1) := by
  have hrel := foh_feedback_relation Φ A B G w x K0 K1 ht
    hΦ_deriv hΦ_one hΦ_cocycle hB hGw hx
  have hmul := congrArg ((1 - fohInputMatPlus Φ B t0 t1 * K1)⁻¹ *ᵥ ·) hrel
  let _ := hInv.invertible
  rw [mulVec_mulVec, Matrix.inv_mul_of_invertible, one_mulVec] at hmul
  exact hmul

/-- The integrated discrete-time FOH process noise covariance matrix is positive semidefinite
whenever `t0 ≤ t1` and `Q.PosSemidef`. -/
theorem fohNoiseCov_posSemidef {n p : ℕ}
    (Φ : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (G : ℝ → Matrix (Fin n) (Fin p) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ)
    {t0 t1 : ℝ} (ht : t0 ≤ t1) (hQ : Q.PosSemidef) :
    (fohNoiseCov Φ G Q t0 t1).PosSemidef := by
  rw [fohNoiseCov_def]
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun tau ↦ Φ t1 tau * G tau * Q * (G tau)ᵀ * (Φ t1 tau)ᵀ
  have hM_psd : ∀ tau, (M tau).PosSemidef := by
    intro tau
    have heq : M tau = (Φ t1 tau * G tau) * Q * (Φ t1 tau * G tau)ᴴ := by
      simp [M, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.mul_assoc]
    rw [heq]
    exact hQ.mul_mul_conjTranspose_same (Φ t1 tau * G tau)
  by_cases hint : IntervalIntegrable M volume t0 t1
  · refine ⟨?_, fun x ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      let trCLM := clmOfLinear (E := Matrix (Fin n) (Fin n) ℝ) (F := Matrix (Fin n) (Fin n) ℝ)
        { toFun := Matrix.transpose
          map_add' := Matrix.transpose_add
          map_smul' := Matrix.transpose_smul }
      have htr : (∫ tau in t0..t1, trCLM (M tau)) = ∫ tau in t0..t1, M tau := by
        refine intervalIntegral.integral_congr fun tau _ ↦ ?_
        have hsymm := (hM_psd tau).isHermitian
        rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hsymm
      rw [trCLM.intervalIntegral_comp_comm hint] at htr
      exact htr
    · let qCLM := clmOfLinear (E := Matrix (Fin n) (Fin n) ℝ) (F := ℝ)
        { toFun := fun A ↦ ∑ i, ∑ j, star (x i) * A i j * x j
          map_add' := fun A B ↦ by
            simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c A ↦ by
            simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring }
      have hq_eq : ∀ A : Matrix (Fin n) (Fin n) ℝ,
          (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj) = qCLM A := by
        intro A
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      have hnonneg : 0 ≤ ∫ tau in t0..t1, qCLM (M tau) := by
        refine intervalIntegral.integral_nonneg ht fun tau _ ↦ ?_
        rw [← hq_eq]
        exact (hM_psd tau).2 x
      rw [qCLM.intervalIntegral_comp_comm hint] at hnonneg
      rw [hq_eq]
      exact hnonneg
  · rw [intervalIntegral.integral_undef hint]
    exact Matrix.PosSemidef.zero

/-! ### Discrete-Time Covariance Evolution Equation -/

/-- Discrete-time FOH covariance propagation operator mapping `(P_k, U_k, Y_k, U_{k+1}, Y_{k+1})`
to `P_{k+1}`. -/
def fohCovStep {n m : ℕ}
    (A_k : Matrix (Fin n) (Fin n) ℝ)
    (B_minus B_plus : Matrix (Fin n) (Fin m) ℝ)
    (D_k P_k : Matrix (Fin n) (Fin n) ℝ)
    (U_k : Matrix (Fin m) (Fin n) ℝ)
    (Y_k : Matrix (Fin m) (Fin m) ℝ)
    (U_next : Matrix (Fin m) (Fin n) ℝ)
    (Y_next : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A_k * P_k * A_kᵀ + A_k * U_kᵀ * B_minusᵀ + B_minus * U_k * A_kᵀ +
    B_minus * Y_k * B_minusᵀ + U_nextᵀ * B_plusᵀ + B_plus * U_next -
    B_plus * Y_next * B_plusᵀ + D_k

theorem fohCovStep_def {n m : ℕ}
    (A_k : Matrix (Fin n) (Fin n) ℝ)
    (B_minus B_plus : Matrix (Fin n) (Fin m) ℝ)
    (D_k P_k : Matrix (Fin n) (Fin n) ℝ)
    (U_k : Matrix (Fin m) (Fin n) ℝ)
    (Y_k : Matrix (Fin m) (Fin m) ℝ)
    (U_next : Matrix (Fin m) (Fin n) ℝ)
    (Y_next : Matrix (Fin m) (Fin m) ℝ) :
    fohCovStep A_k B_minus B_plus D_k P_k U_k Y_k U_next Y_next =
      A_k * P_k * A_kᵀ + A_k * U_kᵀ * B_minusᵀ + B_minus * U_k * A_kᵀ +
        B_minus * Y_k * B_minusᵀ + U_nextᵀ * B_plusᵀ + B_plus * U_next -
        B_plus * Y_next * B_plusᵀ + D_k := rfl

/-- `fohCovStep` preserves affine combinations `(a • · + b • ·)` with `a + b = 1` in the decision
variables `(P_k, U_k, Y_k, U_{k+1}, Y_{k+1})`, for arbitrary `B_plus`. -/
theorem fohCovStep_affine {n m : ℕ}
    (A_k : Matrix (Fin n) (Fin n) ℝ)
    (B_minus B_plus : Matrix (Fin n) (Fin m) ℝ)
    (D_k P₁ P₂ : Matrix (Fin n) (Fin n) ℝ)
    (U₁ U₂ : Matrix (Fin m) (Fin n) ℝ)
    (Y₁ Y₂ : Matrix (Fin m) (Fin m) ℝ)
    (Un₁ Un₂ : Matrix (Fin m) (Fin n) ℝ)
    (Yn₁ Yn₂ : Matrix (Fin m) (Fin m) ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    fohCovStep A_k B_minus B_plus D_k
      (a • P₁ + b • P₂) (a • U₁ + b • U₂) (a • Y₁ + b • Y₂)
      (a • Un₁ + b • Un₂) (a • Yn₁ + b • Yn₂) =
      a • fohCovStep A_k B_minus B_plus D_k P₁ U₁ Y₁ Un₁ Yn₁ +
        b • fohCovStep A_k B_minus B_plus D_k P₂ U₂ Y₂ Un₂ Yn₂ := by
  have hD : D_k = a • D_k + b • D_k := by
    calc D_k = (a + b) • D_k := by rw [hab, one_smul]
      _ = a • D_k + b • D_k := add_smul a b D_k
  simp only [fohCovStep_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_add, smul_sub]
  conv_lhs =>
    enter [2]
    rw [hD]
  abel

/-- Algebraic equivalence between the closed-loop Lyapunov covariance relation and `fohCovStep`. -/
theorem foh_covariance_evolution_algebraic {n m : ℕ}
    (A_k : Matrix (Fin n) (Fin n) ℝ)
    (B_minus B_plus : Matrix (Fin n) (Fin m) ℝ)
    (D_k P_k P_next : Matrix (Fin n) (Fin n) ℝ)
    (K_k K_next : Matrix (Fin m) (Fin n) ℝ)
    (U_k : Matrix (Fin m) (Fin n) ℝ) (Y_k : Matrix (Fin m) (Fin m) ℝ)
    (U_next : Matrix (Fin m) (Fin n) ℝ) (Y_next : Matrix (Fin m) (Fin m) ℝ)
    (hPk_symm : P_k = P_kᵀ) (hPnext_symm : P_next = P_nextᵀ)
    (hUk : U_k = K_k * P_k) (hYk : Y_k = K_k * P_k * K_kᵀ)
    (hUnext : U_next = K_next * P_next) (hYnext : Y_next = K_next * P_next * K_nextᵀ)
    (hLyap : (1 - B_plus * K_next) * P_next * (1 - B_plus * K_next)ᵀ =
      (A_k + B_minus * K_k) * P_k * (A_k + B_minus * K_k)ᵀ + D_k) :
    P_next = fohCovStep A_k B_minus B_plus D_k P_k U_k Y_k U_next Y_next := by
  have hUkT : U_kᵀ = P_k * K_kᵀ := by
    rw [hUk, Matrix.transpose_mul, ← hPk_symm]
  have hUnextT : U_nextᵀ = P_next * K_nextᵀ := by
    rw [hUnext, Matrix.transpose_mul, ← hPnext_symm]
  have hL : (1 - B_plus * K_next) * P_next * (1 - B_plus * K_next)ᵀ =
      P_next - U_nextᵀ * B_plusᵀ - B_plus * U_next + B_plus * Y_next * B_plusᵀ := by
    rw [hUnextT, hUnext, hYnext]
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have hR : (A_k + B_minus * K_k) * P_k * (A_k + B_minus * K_k)ᵀ + D_k =
      A_k * P_k * A_kᵀ + A_k * U_kᵀ * B_minusᵀ + B_minus * U_k * A_kᵀ +
        B_minus * Y_k * B_minusᵀ + D_k := by
    rw [hUkT, hUk, hYk]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc]
    abel
  rw [hL, hR] at hLyap
  rw [fohCovStep_def]
  calc P_next = (P_next - U_nextᵀ * B_plusᵀ - B_plus * U_next + B_plus * Y_next * B_plusᵀ) +
          U_nextᵀ * B_plusᵀ + B_plus * U_next - B_plus * Y_next * B_plusᵀ := by abel
    _ = (A_k * P_k * A_kᵀ + A_k * U_kᵀ * B_minusᵀ + B_minus * U_k * A_kᵀ +
          B_minus * Y_k * B_minusᵀ + D_k) +
          U_nextᵀ * B_plusᵀ + B_plus * U_next - B_plus * Y_next * B_plusᵀ := by rw [hLyap]
    _ = A_k * P_k * A_kᵀ + A_k * U_kᵀ * B_minusᵀ + B_minus * U_k * A_kᵀ +
          B_minus * Y_k * B_minusᵀ + U_nextᵀ * B_plusᵀ + B_plus * U_next -
          B_plus * Y_next * B_plusᵀ + D_k := by abel

/-- For a zero-mean square-integrable random vector `X`, the covariance matrix of its law equals
the uncentered second-moment matrix `∫ ω, X ω i * X ω j ∂μ`. -/
theorem covMatrix_eq_integral_mul_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.ProbabilityMeasure Ω) {n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 (μ : Measure Ω))
    (hMean : ∫ ω, X ω ∂(μ : Measure Ω) = 0) (i j : Fin n) :
    TauCeti.covMatrix ((μ : Measure Ω).map X) i j =
      ∫ ω, X ω i * X ω j ∂(μ : Measure Ω) := by
  have hXm : AEMeasurable X (μ : Measure Ω) := hX.aestronglyMeasurable.aemeasurable
  have hXi : ∀ k : Fin n, MemLp (fun ω ↦ X ω k) 2 (μ : Measure Ω) := fun k ↦ by
    simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hX
  have hcoord : ∀ k : Fin n, MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z k) 2
      ((μ : Measure Ω).map X) := fun k ↦
    (memLp_map_measure_iff (EuclideanSpace.proj k).continuous.aestronglyMeasurable hXm).2 (hXi k)
  have hint_coord : ∀ k : Fin n, Integrable (fun ω ↦ X ω k) (μ : Measure Ω) := fun k ↦
    (hXi k).integrable one_le_two
  have hmean_k : ∀ k : Fin n, ∫ ω, X ω k ∂(μ : Measure Ω) = 0 := fun k ↦ by
    have hev := eval_integral_piLp (q := 2) hint_coord k
    rw [hMean, PiLp.zero_apply] at hev
    exact hev.symm
  rw [TauCeti.covMatrix_apply,
    covariance_map (hcoord i).aestronglyMeasurable (hcoord j).aestronglyMeasurable hXm,
    covariance]
  simp only [Function.comp_apply, hmean_k, sub_zero]

/-- Pushing a square-integrable Euclidean random vector forward by `M.toEuclideanLin` transforms
its covariance matrix by `M * · * Mᵀ`. -/
theorem covMatrix_map_toEuclideanLin {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.ProbabilityMeasure Ω) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 (μ : Measure Ω)) :
    TauCeti.covMatrix ((μ : Measure Ω).map (fun ω ↦ M.toEuclideanLin (X ω))) =
      M * TauCeti.covMatrix ((μ : Measure Ω).map X) * Mᵀ := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hXm : AEMeasurable X (μ : Measure Ω) := hX.aestronglyMeasurable.aemeasurable
  have hmap : (μ : Measure Ω).map (fun ω ↦ M.toEuclideanLin (X ω)) =
      ((μ : Measure Ω).map X).map L := by
    have h1 : (μ : Measure Ω).map (fun ω ↦ M.toEuclideanLin (X ω)) =
        (μ : Measure Ω).map (L ∘ hXm.mk X) :=
      Measure.map_congr (hXm.ae_eq_mk.mono fun ω hω ↦ by simp [L, hω])
    have h2 : (μ : Measure Ω).map X = (μ : Measure Ω).map (hXm.mk X) :=
      Measure.map_congr hXm.ae_eq_mk
    rw [h1, h2, Measure.map_map L.continuous.measurable hXm.measurable_mk]
  have hν : MemLp id 2 ((μ : Measure Ω).map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hXm).2 hX
  have hνL : MemLp id 2 (((μ : Measure Ω).map X).map L) :=
    (memLp_map_measure_iff aestronglyMeasurable_id L.continuous.measurable.aemeasurable).2
      (L.comp_memLp' hν)
  rw [hmap]
  refine EquivLike.injective (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) ?_
  refine ContinuousLinearMap.ext fun y ↦ ?_
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [Matrix.toEuclideanCLM_apply,
    ← TauCeti.covarianceBilin_eq_covMatrix (((μ : Measure Ω).map X).map L) hνL x y,
    covarianceBilin_map hν L x y,
    Matrix.adjoint_toEuclideanCLM,
    TauCeti.covarianceBilin_eq_covMatrix ((μ : Measure Ω).map X) hν _ _,
    ← Matrix.toEuclideanCLM_apply,
    ← Matrix.inner_toEuclideanCLM_mul_mul_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- The covariance matrix of the sum of two independent square-integrable Euclidean random
vectors is the sum of their covariance matrices. -/
theorem covMatrix_map_add_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.ProbabilityMeasure Ω) {n : ℕ}
    {X W : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : MemLp X 2 (μ : Measure Ω)) (hW : MemLp W 2 (μ : Measure Ω))
    (hXW : ProbabilityTheory.IndepFun X W (μ : Measure Ω)) :
    TauCeti.covMatrix ((μ : Measure Ω).map (fun ω ↦ X ω + W ω)) =
      TauCeti.covMatrix ((μ : Measure Ω).map X) +
        TauCeti.covMatrix ((μ : Measure Ω).map W) := by
  have hXm : AEMeasurable X (μ : Measure Ω) := hX.aestronglyMeasurable.aemeasurable
  have hWm : AEMeasurable W (μ : Measure Ω) := hW.aestronglyMeasurable.aemeasurable
  have hXWm : AEMeasurable (fun ω ↦ X ω + W ω) (μ : Measure Ω) := hXm.add hWm
  have hXi : ∀ i : Fin n, MemLp (fun ω ↦ X ω i) 2 (μ : Measure Ω) := fun i ↦ by
    simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hX
  have hWi : ∀ i : Fin n, MemLp (fun ω ↦ W ω i) 2 (μ : Measure Ω) := fun i ↦ by
    simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hW
  have hcoord_map : ∀ (Z : Ω → EuclideanSpace ℝ (Fin n)) (i : Fin n),
      AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin n) ↦ z i)
        ((μ : Measure Ω).map Z) := fun Z i ↦
    (EuclideanSpace.proj i).continuous.aestronglyMeasurable
  ext i j
  rw [Matrix.add_apply, TauCeti.covMatrix_apply, TauCeti.covMatrix_apply, TauCeti.covMatrix_apply,
    covariance_map (hcoord_map _ i) (hcoord_map _ j) hXWm,
    covariance_map (hcoord_map X i) (hcoord_map X j) hXm,
    covariance_map (hcoord_map W i) (hcoord_map W j) hWm]
  change cov[(fun ω ↦ X ω i) + (fun ω ↦ W ω i),
      (fun ω ↦ X ω j) + (fun ω ↦ W ω j); (μ : Measure Ω)] =
    cov[fun ω ↦ X ω i, fun ω ↦ X ω j; (μ : Measure Ω)] +
      cov[fun ω ↦ W ω i, fun ω ↦ W ω j; (μ : Measure Ω)]
  rw [covariance_add_left (hXi i) (hWi i) ((hXi j).add (hWi j)),
    covariance_add_right (hXi i) (hXi j) (hWi j),
    covariance_add_right (hWi i) (hXi j) (hWi j)]
  have hcross1 : cov[fun ω ↦ X ω i, fun ω ↦ W ω j; (μ : Measure Ω)] = 0 :=
    (hXW.comp (EuclideanSpace.proj i).continuous.measurable
      (EuclideanSpace.proj j).continuous.measurable).covariance_eq_zero (hXi i) (hWi j)
  have hcross2 : cov[fun ω ↦ W ω i, fun ω ↦ X ω j; (μ : Measure Ω)] = 0 :=
    (hXW.symm.comp (EuclideanSpace.proj i).continuous.measurable
      (EuclideanSpace.proj j).continuous.measurable).covariance_eq_zero (hWi i) (hXi j)
  rw [hcross1, hcross2, add_zero, zero_add]

/-- Discrete-time covariance evolution equation (`eqn:const_1`) for `L²` random state deviations
under independent additive process noise. -/
theorem foh_covariance_evolution_probabilistic {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.ProbabilityMeasure Ω) {n m : ℕ}
    (A_k : Matrix (Fin n) (Fin n) ℝ)
    (B_minus B_plus : Matrix (Fin n) (Fin m) ℝ)
    (K_k K_next : Matrix (Fin m) (Fin n) ℝ)
    (X_k X_next W_k : Ω → EuclideanSpace ℝ (Fin n))
    (hXk : MemLp X_k 2 (μ : Measure Ω))
    (hXnext : MemLp X_next 2 (μ : Measure Ω))
    (hWk : MemLp W_k 2 (μ : Measure Ω))
    (hIndep : ProbabilityTheory.IndepFun X_k W_k (μ : Measure Ω))
    (hDyn : ∀ ω, (1 - B_plus * K_next).toEuclideanLin (X_next ω) =
      (A_k + B_minus * K_k).toEuclideanLin (X_k ω) + W_k ω)
    (P_k P_next D_k : Matrix (Fin n) (Fin n) ℝ)
    (hPk_eq : P_k = TauCeti.covMatrix ((μ : Measure Ω).map X_k))
    (hPnext_eq : P_next = TauCeti.covMatrix ((μ : Measure Ω).map X_next))
    (hDk_eq : D_k = TauCeti.covMatrix ((μ : Measure Ω).map W_k))
    (hPk_pd : P_k.PosDef) (hPnext_pd : P_next.PosDef)
    (U_k : Matrix (Fin m) (Fin n) ℝ) (Y_k : Matrix (Fin m) (Fin m) ℝ)
    (U_next : Matrix (Fin m) (Fin n) ℝ) (Y_next : Matrix (Fin m) (Fin m) ℝ)
    (hUk : U_k = K_k * P_k) (hYk : Y_k = U_k * P_k⁻¹ * U_kᵀ)
    (hUnext : U_next = K_next * P_next)
    (hYnext : Y_next = U_next * P_next⁻¹ * U_nextᵀ) :
    P_next = fohCovStep A_k B_minus B_plus D_k P_k U_k Y_k U_next Y_next := by
  have hPk_symm : P_k = P_kᵀ := by
    have hH := hPk_pd.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, eq_comm] at hH
  have hPnext_symm : P_next = P_nextᵀ := by
    have hH := hPnext_pd.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, eq_comm] at hH
  have hYk' : Y_k = K_k * P_k * K_kᵀ := by
    let _ := hPk_pd.isUnit.invertible
    calc Y_k = (K_k * P_k) * P_k⁻¹ * (K_k * P_k)ᵀ := by rw [hYk, hUk]
      _ = K_k * (P_k * P_k⁻¹) * P_kᵀ * K_kᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = K_k * P_k * K_kᵀ := by
          rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, ← hPk_symm]
  have hYnext' : Y_next = K_next * P_next * K_nextᵀ := by
    let _ := hPnext_pd.isUnit.invertible
    calc Y_next = (K_next * P_next) * P_next⁻¹ * (K_next * P_next)ᵀ := by rw [hYnext, hUnext]
      _ = K_next * (P_next * P_next⁻¹) * P_nextᵀ * K_nextᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = K_next * P_next * K_nextᵀ := by
          rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, ← hPnext_symm]
  have hLin_memLp : MemLp (fun ω ↦ (A_k + B_minus * K_k).toEuclideanLin (X_k ω)) 2
      (μ : Measure Ω) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (A_k + B_minus * K_k)).comp_memLp' hXk
  have hIndep_lin : ProbabilityTheory.IndepFun
      (fun ω ↦ (A_k + B_minus * K_k).toEuclideanLin (X_k ω)) W_k (μ : Measure Ω) :=
    hIndep.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) (A_k + B_minus * K_k)).continuous.measurable
      measurable_id
  have hLHS : TauCeti.covMatrix
      ((μ : Measure Ω).map (fun ω ↦ (1 - B_plus * K_next).toEuclideanLin (X_next ω))) =
      (1 - B_plus * K_next) * P_next * (1 - B_plus * K_next)ᵀ := by
    rw [covMatrix_map_toEuclideanLin μ (1 - B_plus * K_next) hXnext, hPnext_eq]
  have hRHS : TauCeti.covMatrix
      ((μ : Measure Ω).map (fun ω ↦ (A_k + B_minus * K_k).toEuclideanLin (X_k ω) + W_k ω)) =
      (A_k + B_minus * K_k) * P_k * (A_k + B_minus * K_k)ᵀ + D_k := by
    rw [covMatrix_map_add_of_indepFun μ hLin_memLp hWk hIndep_lin,
      covMatrix_map_toEuclideanLin μ (A_k + B_minus * K_k) hXk, hPk_eq, hDk_eq]
  have hmap_eq : (fun ω ↦ (1 - B_plus * K_next).toEuclideanLin (X_next ω)) =
      fun ω ↦ (A_k + B_minus * K_k).toEuclideanLin (X_k ω) + W_k ω := funext hDyn
  have hLyap : (1 - B_plus * K_next) * P_next * (1 - B_plus * K_next)ᵀ =
      (A_k + B_minus * K_k) * P_k * (A_k + B_minus * K_k)ᵀ + D_k := by
    rw [← hLHS, ← hRHS, hmap_eq]
  exact foh_covariance_evolution_algebraic A_k B_minus B_plus D_k P_k P_next K_k K_next
    U_k Y_k U_next Y_next hPk_symm hPnext_symm hUk hYk' hUnext hYnext' hLyap

/-! ### Schur Complement LMI Relaxation -/

/-- Block-matrix Schur complement LMI `[P, Uᵀ; U, Y]` enforcing `Y ⪰ U * P⁻¹ * Uᵀ`. -/
def schurLMI {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks P Uᵀ U Y

theorem schurLMI_def {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ) :
    schurLMI P U Y = Matrix.fromBlocks P Uᵀ U Y := rfl

@[simp, grind =]
theorem schurLMI_apply_inl_inl {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ) (i j : Fin n) :
    schurLMI P U Y (Sum.inl i) (Sum.inl j) = P i j := rfl

@[simp, grind =]
theorem schurLMI_apply_inl_inr {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    schurLMI P U Y (Sum.inl i) (Sum.inr j) = U j i := rfl

@[simp, grind =]
theorem schurLMI_apply_inr_inl {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) (j : Fin n) :
    schurLMI P U Y (Sum.inr i) (Sum.inl j) = U i j := rfl

@[simp, grind =]
theorem schurLMI_apply_inr_inr {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    schurLMI P U Y (Sum.inr i) (Sum.inr j) = Y i j := rfl

theorem schurLMI_add {n m : ℕ} (P₁ P₂ : Matrix (Fin n) (Fin n) ℝ)
    (U₁ U₂ : Matrix (Fin m) (Fin n) ℝ) (Y₁ Y₂ : Matrix (Fin m) (Fin m) ℝ) :
    schurLMI (P₁ + P₂) (U₁ + U₂) (Y₁ + Y₂) = schurLMI P₁ U₁ Y₁ + schurLMI P₂ U₂ Y₂ := by
  ext (i | i) (j | j) <;> simp

theorem schurLMI_smul {n m : ℕ} (c : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ) :
    schurLMI (c • P) (c • U) (c • Y) = c • schurLMI P U Y := by
  ext (i | i) (j | j) <;> simp

/-- For positive-definite `P`, the block LMI `schurLMI P U Y ⪰ 0` is equivalent to the Schur
complement inequality `Y - U * P⁻¹ * Uᵀ ⪰ 0`. -/
theorem posSemidef_schurLMI_iff {n m : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ}
    (U : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ)
    (hP : P.PosDef) :
    (schurLMI P U Y).PosSemidef ↔ (Y - U * P⁻¹ * Uᵀ).PosSemidef := by
  let _ := hP.isUnit.invertible
  have h := Matrix.PosDef.fromBlocks₁₁ Uᵀ Y hP
  simpa [schurLMI_def, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- The block LMI `schurLMI P U Y ⪰ 0` holds with equality `Y = U * P⁻¹ * Uᵀ` whenever `P` is
positive definite. -/
theorem posSemidef_schurLMI_of_exact {n m : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ}
    (U : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ)
    (hP : P.PosDef) (hY : Y = U * P⁻¹ * Uᵀ) :
    (schurLMI P U Y).PosSemidef := by
  rw [posSemidef_schurLMI_iff U Y hP, hY, sub_self]
  exact Matrix.PosSemidef.zero

/-- For a feedback policy `U = K * P` and `Y = K * P * Kᵀ` with `P` positive definite, the block
Schur complement LMI `schurLMI P U Y ⪰ 0` is satisfied. -/
theorem posSemidef_schurLMI_of_feedback {n m : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ}
    (K U : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ)
    (hP : P.PosDef) (hU : U = K * P) (hY : Y = K * P * Kᵀ) :
    (schurLMI P U Y).PosSemidef := by
  let _ := hP.isUnit.invertible
  have hPsymm : Pᵀ = P := by
    have hH := hP.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH
  refine posSemidef_schurLMI_of_exact U Y hP ?_
  calc Y = K * P * Kᵀ := hY
    _ = K * (P * P⁻¹) * Pᵀ * Kᵀ := by
        rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, hPsymm]
    _ = (K * P) * P⁻¹ * (K * P)ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = U * P⁻¹ * Uᵀ := by rw [← hU]

/-! ### Standard Covariance Steering SDP and Convexity -/

/-- Cumulative feedback control variance cost `∑ k, (dt k / 2) * (tr(Y_k) + tr(Y_{k+1}))`. -/
noncomputable def covarianceSteeringCost {m : ℕ} (N : ℕ) (dt : Fin (N - 1) → ℝ)
    (Y : Fin N → Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ∑ k : Fin (N - 1),
    (dt k / 2) * ((Y ⟨k.val, by omega⟩).trace + (Y ⟨k.val + 1, by omega⟩).trace)

theorem covarianceSteeringCost_def {m : ℕ} (N : ℕ) (dt : Fin (N - 1) → ℝ)
    (Y : Fin N → Matrix (Fin m) (Fin m) ℝ) :
    covarianceSteeringCost N dt Y =
      ∑ k : Fin (N - 1),
        (dt k / 2) * ((Y ⟨k.val, by omega⟩).trace + (Y ⟨k.val + 1, by omega⟩).trace) := rfl

theorem covarianceSteeringCost_add {m : ℕ} (N : ℕ) (dt : Fin (N - 1) → ℝ)
    (Y₁ Y₂ : Fin N → Matrix (Fin m) (Fin m) ℝ) :
    covarianceSteeringCost N dt (Y₁ + Y₂) =
      covarianceSteeringCost N dt Y₁ + covarianceSteeringCost N dt Y₂ := by
  simp only [covarianceSteeringCost_def, Pi.add_apply, Matrix.trace_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem covarianceSteeringCost_smul {m : ℕ} (N : ℕ) (dt : Fin (N - 1) → ℝ)
    (c : ℝ) (Y : Fin N → Matrix (Fin m) (Fin m) ℝ) :
    covarianceSteeringCost N dt (c • Y) = c * covarianceSteeringCost N dt Y := by
  simp only [covarianceSteeringCost_def, Pi.smul_apply, Matrix.trace_smul, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Problem parameters for the discrete-time standard covariance steering semidefinite program
with `N` time nodes, `n`-dimensional state, and `m`-dimensional control input. -/
@[ext]
structure StandardCovarianceSteeringProblem (n m N : ℕ) where
  /-- Discrete-time state transition matrices `A_k`. -/
  A : Fin (N - 1) → Matrix (Fin n) (Fin n) ℝ
  /-- Backward FOH input matrices `B_k^-`. -/
  B_minus : Fin (N - 1) → Matrix (Fin n) (Fin m) ℝ
  /-- Forward FOH input matrices `B_k^+`. -/
  B_plus : Fin (N - 1) → Matrix (Fin n) (Fin m) ℝ
  /-- Discrete-time process noise covariances `D_k`. -/
  D : Fin (N - 1) → Matrix (Fin n) (Fin n) ℝ
  /-- Time step durations `Δt_k`. -/
  dt : Fin (N - 1) → ℝ
  /-- Initial state covariance `P_init`. -/
  P_init : Matrix (Fin n) (Fin n) ℝ
  /-- Terminal state covariance upper bound `P_term`. -/
  P_term : Matrix (Fin n) (Fin n) ℝ

/-- Feasibility predicate for a trajectory `(P, Y, U)` in the standard covariance steering SDP,
enforcing discrete covariance dynamics, Schur complement LMIs, initial equality `P 0 = P_init`,
terminal covariance bound `P_{N-1} ⪯ P_term`, and node positive semidefiniteness. -/
def IsFeasibleStandardCS {n m N : ℕ} [NeZero N]
    (prob : StandardCovarianceSteeringProblem n m N)
    (P : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Y : Fin N → Matrix (Fin m) (Fin m) ℝ)
    (U : Fin N → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ k : Fin (N - 1),
    P ⟨k.val + 1, by omega⟩ =
      fohCovStep (prob.A k) (prob.B_minus k) (prob.B_plus k) (prob.D k)
        (P ⟨k.val, by omega⟩) (U ⟨k.val, by omega⟩) (Y ⟨k.val, by omega⟩)
        (U ⟨k.val + 1, by omega⟩) (Y ⟨k.val + 1, by omega⟩)) ∧
  (∀ k : Fin N, (schurLMI (P k) (U k) (Y k)).PosSemidef) ∧
  P 0 = prob.P_init ∧
  (prob.P_term - P ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩).PosSemidef ∧
  (∀ k : Fin N, (P k).PosSemidef)

theorem isFeasibleStandardCS_def {n m N : ℕ} [NeZero N]
    (prob : StandardCovarianceSteeringProblem n m N)
    (P : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (Y : Fin N → Matrix (Fin m) (Fin m) ℝ)
    (U : Fin N → Matrix (Fin m) (Fin n) ℝ) :
    IsFeasibleStandardCS prob P Y U ↔
      (∀ k : Fin (N - 1),
        P ⟨k.val + 1, by omega⟩ =
          fohCovStep (prob.A k) (prob.B_minus k) (prob.B_plus k) (prob.D k)
            (P ⟨k.val, by omega⟩) (U ⟨k.val, by omega⟩) (Y ⟨k.val, by omega⟩)
            (U ⟨k.val + 1, by omega⟩) (Y ⟨k.val + 1, by omega⟩)) ∧
      (∀ k : Fin N, (schurLMI (P k) (U k) (Y k)).PosSemidef) ∧
      P 0 = prob.P_init ∧
      (prob.P_term - P ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩).PosSemidef ∧
      (∀ k : Fin N, (P k).PosSemidef) := Iff.rfl

/-- The set of matrix triples `(P, U, Y)` satisfying the Schur complement LMI
`schurLMI P U Y ⪰ 0` is convex. -/
theorem convex_schurLMI_posSemidef (n m : ℕ) :
    Convex ℝ { X : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ×
        Matrix (Fin m) (Fin m) ℝ |
      (schurLMI X.1 X.2.1 X.2.2).PosSemidef } := by
  rintro ⟨P₁, U₁, Y₁⟩ h₁ ⟨P₂, U₂, Y₂⟩ h₂ a b ha hb _
  change (schurLMI (a • P₁ + b • P₂) (a • U₁ + b • U₂) (a • Y₁ + b • Y₂)).PosSemidef
  rw [schurLMI_add, schurLMI_smul, schurLMI_smul]
  exact (h₁.smul ha).add (h₂.smul hb)

/-- Convex combinations of feasible trajectories remain feasible in the standard covariance
steering SDP. -/
theorem isFeasibleStandardCS_convexComb {n m N : ℕ} [NeZero N]
    (prob : StandardCovarianceSteeringProblem n m N)
    {P₁ P₂ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {Y₁ Y₂ : Fin N → Matrix (Fin m) (Fin m) ℝ}
    {U₁ U₂ : Fin N → Matrix (Fin m) (Fin n) ℝ}
    (h₁ : IsFeasibleStandardCS prob P₁ Y₁ U₁)
    (h₂ : IsFeasibleStandardCS prob P₂ Y₂ U₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsFeasibleStandardCS prob (a • P₁ + b • P₂) (a • Y₁ + b • Y₂) (a • U₁ + b • U₂) := by
  rcases h₁ with ⟨hdyn₁, hlmi₁, hinit₁, hterm₁, hpsd₁⟩
  rcases h₂ with ⟨hdyn₂, hlmi₂, hinit₂, hterm₂, hpsd₂⟩
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_, ?_, fun k ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply]
    rw [hdyn₁ k, hdyn₂ k, fohCovStep_affine (hab := hab)]
  · simp only [Pi.add_apply, Pi.smul_apply]
    rw [schurLMI_add, schurLMI_smul, schurLMI_smul]
    exact ((hlmi₁ k).smul ha).add ((hlmi₂ k).smul hb)
  · simp only [Pi.add_apply, Pi.smul_apply, hinit₁, hinit₂, ← add_smul, hab, one_smul]
  · let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
    change (prob.P_term - (a • P₁ last + b • P₂ last)).PosSemidef
    have hsplit : prob.P_term - (a • P₁ last + b • P₂ last) =
        a • (prob.P_term - P₁ last) + b • (prob.P_term - P₂ last) := by
      calc prob.P_term - (a • P₁ last + b • P₂ last)
          = (a + b) • prob.P_term - (a • P₁ last + b • P₂ last) := by
              rw [hab, one_smul]
        _ = a • (prob.P_term - P₁ last) + b • (prob.P_term - P₂ last) := by
              simp only [add_smul, smul_sub]
              abel
    rw [hsplit]
    exact (hterm₁.smul ha).add (hterm₂.smul hb)
  · simp only [Pi.add_apply, Pi.smul_apply]
    exact ((hpsd₁ k).smul ha).add ((hpsd₂ k).smul hb)

/-- The feasible trajectory set of the standard covariance steering SDP is convex. -/
theorem convex_isFeasibleStandardCS {n m N : ℕ} [NeZero N]
    (prob : StandardCovarianceSteeringProblem n m N) :
    Convex ℝ { X : (Fin N → Matrix (Fin n) (Fin n) ℝ) ×
        (Fin N → Matrix (Fin m) (Fin m) ℝ) × (Fin N → Matrix (Fin m) (Fin n) ℝ) |
      IsFeasibleStandardCS prob X.1 X.2.1 X.2.2 } := by
  rintro ⟨P₁, Y₁, U₁⟩ h₁ ⟨P₂, Y₂, U₂⟩ h₂ a b ha hb hab
  exact isFeasibleStandardCS_convexComb prob h₁ h₂ ha hb hab

/-- The cumulative control variance objective `covarianceSteeringCost` is convex on `Set.univ`. -/
theorem convexOn_covarianceSteeringCost {m : ℕ} (N : ℕ) (dt : Fin (N - 1) → ℝ) :
    ConvexOn ℝ Set.univ (covarianceSteeringCost (m := m) N dt) := by
  refine ⟨convex_univ, fun Y₁ _ Y₂ _ a b _ _ hab ↦ ?_⟩
  rw [covarianceSteeringCost_add, covarianceSteeringCost_smul, covarianceSteeringCost_smul,
    smul_eq_mul, smul_eq_mul]

/-! ### Double-Integrator FOH Discretization and Feasible SDP Witness -/

/-- State transition matrix `Φ(t, s) = [[1, t - s], [0, 1]]` of the 1D double integrator. -/
def doubleIntegratorSTM (t s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, t - s; 0, 1]

/-- Constant control input matrix `B(tau) = [[0], [1]]` of the 1D double integrator. -/
def doubleIntegratorB (_tau : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  !![0; 1]

/-- Constant state matrix `A(tau) = [[0, 1], [0, 0]]` of the 1D double integrator. -/
def doubleIntegratorA (_tau : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 0, 0]

theorem doubleIntegratorSTM_one (s : ℝ) : doubleIntegratorSTM s s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [doubleIntegratorSTM]

theorem doubleIntegratorSTM_cocycle (t r s : ℝ) :
    doubleIntegratorSTM t r * doubleIntegratorSTM r s = doubleIntegratorSTM t s := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [doubleIntegratorSTM]

theorem doubleIntegratorSTM_deriv (s tau : ℝ) :
    HasDerivAt (fun t ↦ doubleIntegratorSTM t s)
      (doubleIntegratorA tau * doubleIntegratorSTM tau s) tau := by
  have hprod : doubleIntegratorA tau * doubleIntegratorSTM tau s = doubleIntegratorA 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [doubleIntegratorSTM, doubleIntegratorA]
  rw [hprod]
  have h := (hasDerivAt_const tau (1 : Matrix (Fin 2) (Fin 2) ℝ)).add
    (((hasDerivAt_id tau).sub_const s).smul_const (doubleIntegratorA 0))
  have h' : HasDerivAt (fun t ↦ doubleIntegratorSTM t s)
      (0 + (1 : ℝ) • doubleIntegratorA 0) tau := by
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [doubleIntegratorSTM, doubleIntegratorA]
  simpa using h'

private lemma intervalIntegral_matrix_2x1 (f : ℝ → Matrix (Fin 2) (Fin 1) ℝ)
    (hf : IntervalIntegrable f volume (0 : ℝ) 6) (i : Fin 2) :
    (∫ tau in (0 : ℝ)..6, f tau) i 0 = ∫ tau in (0 : ℝ)..6, f tau i 0 := by
  let e := clmOfLinear (E := Matrix (Fin 2) (Fin 1) ℝ) (F := ℝ)
    (Matrix.entryLinearMap ℝ ℝ i 0)
  exact (e.intervalIntegral_comp_comm hf).symm

/-- Exact FOH state transition matrix `A_0 = [[1, 6], [0, 1]]` for the double integrator on
`[0, 6]`. -/
theorem doubleIntegrator_fohStateMat :
    fohStateMat doubleIntegratorSTM 0 6 = !![1, 6; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [doubleIntegratorSTM]

/-- Exact FOH input matrix `B_0⁻ = [[12], [3]]` for the double integrator on `[0, 6]`. -/
theorem doubleIntegrator_fohInputMatMinus :
    fohInputMatMinus doubleIntegratorSTM doubleIntegratorB 0 6 = !![12; 3] := by
  let f : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun tau ↦
    fohWeightMinus 0 6 tau • (doubleIntegratorSTM 0 tau * doubleIntegratorB tau)
  have hf_cont : Continuous f := by
    have hf_eq : f = fun tau : ℝ ↦ !![((6 - tau) / 6) * (-tau); (6 - tau) / 6] := by
      ext tau i j
      fin_cases i <;> fin_cases j <;>
        simp [f, doubleIntegratorSTM, doubleIntegratorB, fohWeightMinus_def]
    rw [hf_eq]
    refine continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> (dsimp; fun_prop)
  have hf_int : IntervalIntegrable f volume (0 : ℝ) 6 := hf_cont.intervalIntegrable 0 6
  have h0 : (∫ tau in (0 : ℝ)..6, f tau) 0 0 = -6 := by
    rw [intervalIntegral_matrix_2x1 f hf_int 0]
    have hd : ∀ tau ∈ Set.uIcc (0 : ℝ) 6,
        HasDerivAt (fun t : ℝ ↦ (-1 / 2 : ℝ) * t ^ 2 + (1 / 18 : ℝ) * t ^ 3)
          (f tau 0 0) tau := by
      intro tau _
      refine ((HasDerivAt.const_mul (-1 / 2 : ℝ) (hasDerivAt_pow 2 tau)).add
        (HasDerivAt.const_mul (1 / 18 : ℝ) (hasDerivAt_pow 3 tau))).congr_deriv ?_
      simp [f, doubleIntegratorSTM, doubleIntegratorB, fohWeightMinus_def]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 6)]
    norm_num
  have h1 : (∫ tau in (0 : ℝ)..6, f tau) 1 0 = 3 := by
    rw [intervalIntegral_matrix_2x1 f hf_int 1]
    have hd : ∀ tau ∈ Set.uIcc (0 : ℝ) 6,
        HasDerivAt (fun t : ℝ ↦ t - (1 / 12 : ℝ) * t ^ 2) (f tau 1 0) tau := by
      intro tau _
      refine ((hasDerivAt_id tau).sub
        (HasDerivAt.const_mul (1 / 12 : ℝ) (hasDerivAt_pow 2 tau))).congr_deriv ?_
      simp [f, doubleIntegratorSTM, doubleIntegratorB, fohWeightMinus_def]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 6)]
    norm_num
  change (doubleIntegratorSTM 6 0 * ∫ tau in (0 : ℝ)..6, f tau) = !![12; 3]
  ext i j
  fin_cases i
  · fin_cases j
    dsimp
    rw [Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
    simp [doubleIntegratorSTM]
    norm_num
  · fin_cases j
    dsimp
    rw [Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
    simp [doubleIntegratorSTM]

/-- Exact FOH input matrix `B_0⁺ = [[6], [3]]` for the double integrator on `[0, 6]`. -/
theorem doubleIntegrator_fohInputMatPlus :
    fohInputMatPlus doubleIntegratorSTM doubleIntegratorB 0 6 = !![6; 3] := by
  let f : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun tau ↦
    fohWeightPlus 0 6 tau • (doubleIntegratorSTM 0 tau * doubleIntegratorB tau)
  have hf_cont : Continuous f := by
    have hf_eq : f = fun tau : ℝ ↦ !![(tau / 6) * (-tau); tau / 6] := by
      ext tau i j
      fin_cases i <;> fin_cases j <;>
        simp [f, doubleIntegratorSTM, doubleIntegratorB, fohWeightPlus_def]
    rw [hf_eq]
    refine continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> (dsimp; fun_prop)
  have hf_int : IntervalIntegrable f volume (0 : ℝ) 6 := hf_cont.intervalIntegrable 0 6
  have h0 : (∫ tau in (0 : ℝ)..6, f tau) 0 0 = -12 := by
    rw [intervalIntegral_matrix_2x1 f hf_int 0]
    have hd : ∀ tau ∈ Set.uIcc (0 : ℝ) 6,
        HasDerivAt (fun t : ℝ ↦ (-1 / 18 : ℝ) * t ^ 3) (f tau 0 0) tau := by
      intro tau _
      refine (HasDerivAt.const_mul (-1 / 18 : ℝ) (hasDerivAt_pow 3 tau)).congr_deriv ?_
      simp [f, doubleIntegratorSTM, doubleIntegratorB, fohWeightPlus_def]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 6)]
    norm_num
  have h1 : (∫ tau in (0 : ℝ)..6, f tau) 1 0 = 3 := by
    rw [intervalIntegral_matrix_2x1 f hf_int 1]
    have hd : ∀ tau ∈ Set.uIcc (0 : ℝ) 6,
        HasDerivAt (fun t : ℝ ↦ (1 / 12 : ℝ) * t ^ 2) (f tau 1 0) tau := by
      intro tau _
      refine (HasDerivAt.const_mul (1 / 12 : ℝ) (hasDerivAt_pow 2 tau)).congr_deriv ?_
      simp [f, doubleIntegratorSTM, doubleIntegratorB, fohWeightPlus_def]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 6)]
    norm_num
  change (doubleIntegratorSTM 6 0 * ∫ tau in (0 : ℝ)..6, f tau) = !![6; 3]
  ext i j
  fin_cases i
  · fin_cases j
    dsimp
    rw [Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
    simp [doubleIntegratorSTM]
    norm_num
  · fin_cases j
    dsimp
    rw [Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
    simp [doubleIntegratorSTM]

/-- Existence of a nontrivial feasible trajectory for the standard covariance steering SDP on a
2-state, 1-input, 2-node FOH double-integrator system with positive-definite initial, terminal,
and process noise covariances. -/
theorem exists_feasible_standardCS_witness :
    ∃ (prob : StandardCovarianceSteeringProblem 2 1 2)
      (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (Y : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ)
      (U : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ),
      prob.P_init.PosDef ∧ prob.P_term.PosDef ∧
        (∀ k : Fin 1, (prob.D k).PosDef) ∧
        IsFeasibleStandardCS prob P Y U := by
  let A0 : Matrix (Fin 2) (Fin 2) ℝ := fohStateMat doubleIntegratorSTM 0 6
  let Bm0 : Matrix (Fin 2) (Fin 1) ℝ :=
    fohInputMatMinus doubleIntegratorSTM doubleIntegratorB 0 6
  let Bp0 : Matrix (Fin 2) (Fin 1) ℝ :=
    fohInputMatPlus doubleIntegratorSTM doubleIntegratorB 0 6
  let D0 : Matrix (Fin 2) (Fin 2) ℝ := !![9, 8; 8, 8]
  let P0 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
  let P1 : Matrix (Fin 2) (Fin 2) ℝ := !![6, 0; 0, 2]
  let Pterm : Matrix (Fin 2) (Fin 2) ℝ := !![7, 0; 0, 3]
  let K0 : Matrix (Fin 1) (Fin 2) ℝ := !![0, -1 / 3]
  let K1 : Matrix (Fin 1) (Fin 2) ℝ := !![0, -1 / 3]
  let prob : StandardCovarianceSteeringProblem 2 1 2 :=
    { A := fun _ ↦ A0
      B_minus := fun _ ↦ Bm0
      B_plus := fun _ ↦ Bp0
      D := fun _ ↦ D0
      dt := fun _ ↦ 6
      P_init := P0
      P_term := Pterm }
  let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![P0, P1]
  let U : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := ![K0 * P0, K1 * P1]
  let Y : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![K0 * P0 * K0ᵀ, K1 * P1 * K1ᵀ]
  have hP0_eq : P0 = Matrix.diagonal ![1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P0]
  have hP1_eq : P1 = Matrix.diagonal ![6, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P1]
  have hPterm_eq : Pterm = Matrix.diagonal ![7, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Pterm]
  have hP0_pd : P0.PosDef := by
    rw [hP0_eq]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hP1_pd : P1.PosDef := by
    rw [hP1_eq]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hPterm_pd : Pterm.PosDef := by
    rw [hPterm_eq]
    exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hD0_pd : D0.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [D0]
    · have hq : star x ⬝ᵥ D0 *ᵥ x =
          (3 * x 0 + (8 / 3 : ℝ) * x 1) ^ 2 + (8 / 9 : ℝ) * x 1 ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, D0,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hq]
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := by
          intro h0
          apply hx
          ext i
          fin_cases i <;> simp [h0, hx1]
        have hsq : 0 < (3 * x 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero three_ne_zero hx0)
        simpa [hx1] using hsq
      · have h1 : 0 ≤ (3 * x 0 + (8 / 3 : ℝ) * x 1) ^ 2 := sq_nonneg _
        have h2 : 0 < (8 / 9 : ℝ) * x 1 ^ 2 :=
          mul_pos (by norm_num) (sq_pos_of_ne_zero hx1)
        linarith
  refine ⟨prob, P, Y, U, hP0_pd, hPterm_pd, fun _ ↦ hD0_pd, ?_⟩
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, rfl, ?_, fun k ↦ ?_⟩
  · fin_cases k
    refine foh_covariance_evolution_algebraic A0 Bm0 Bp0 D0 P0 P1 K0 K1
      (K0 * P0) (K0 * P0 * K0ᵀ) (K1 * P1) (K1 * P1 * K1ᵀ) ?_ ?_ rfl rfl rfl rfl ?_
    · exact hP0_pd.isHermitian.eq.symm
    · exact hP1_pd.isHermitian.eq.symm
    · simp only [A0, Bm0, Bp0, doubleIntegrator_fohStateMat,
        doubleIntegrator_fohInputMatMinus, doubleIntegrator_fohInputMatPlus]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [D0, P0, P1, K0, K1, Matrix.mul_apply, Matrix.vecHead, Matrix.vecTail, Function.swap,
          Fin.sum_univ_two] <;> norm_num
  · fin_cases k
    · exact posSemidef_schurLMI_of_feedback K0 (K0 * P0) (K0 * P0 * K0ᵀ) hP0_pd rfl rfl
    · exact posSemidef_schurLMI_of_feedback K1 (K1 * P1) (K1 * P1 * K1ᵀ) hP1_pd rfl rfl
  · change (Pterm - P1).PosSemidef
    have hdiff : Pterm - P1 = Matrix.diagonal ![1, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Pterm, P1] <;> norm_num
    rw [hdiff]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  · fin_cases k
    · exact hP0_pd.posSemidef
    · exact hP1_pd.posSemidef

end Papers.arxiv_2607_16914
