module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huilong Ren, "Plasticity as Directional
   Stationarity: Yielding, Flow, and Hardening from One Functional", arXiv:2608.25991 (v1),
   https://arxiv.org/abs/2608.25991v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_25991.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Analytical Solutions: Multi-Threshold Torsion and Tapered Bar

Closed-form directional-stationarity solutions for multi-threshold torsion of a circular annulus
and a non-uniform bar with linear kinematic hardening, formalizing Sections 4.1 and 4.2 of
Huilong Ren (`arXiv:2608.25991v1`) under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2608.25991v1`): Section 4.1
  (`\label{sec:ss_polar_multilambda_solution}`: `\label{eq:ss_polar_gamma}`); Section 4.2
  (`\label{sec:ss_tapered_bar_kinematic_solution}`: `\label{eq:ss_tapered_bar_functional}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_25991

open MeasureTheory Filter

/-! ### 1. Multi-Threshold Torsion of a Circular Annulus -/

/-- Engineering shear strain $\gamma(r) = \kappa r$ in circular annulus torsion. -/
def torsionShearStrain (κ r : ℝ) : ℝ := κ * r
theorem torsionShearStrain_def : torsionShearStrain = fun κ r ↦ κ * r := by rfl
@[simp, grind =] theorem torsionShearStrain_apply (κ r : ℝ) :
    torsionShearStrain κ r = κ * r := by rfl

/-- Multi-mechanism torsion shear stress $\tau(r) = G(\kappa r - \sum_a \lambda_a)$. -/
def torsionShearStress {ιA : Type*} [Fintype ιA] (G κ : ℝ) (lam : ιA → ℝ) (r : ℝ) : ℝ :=
  G * (κ * r - ∑ a, lam a)
theorem torsionShearStress_def {ιA : Type*} [Fintype ιA] (G κ : ℝ) (lam : ιA → ℝ) :
    torsionShearStress G κ lam = fun r ↦ G * (κ * r - ∑ a, lam a) := by rfl
@[simp, grind =] theorem torsionShearStress_apply {ιA : Type*} [Fintype ιA] (G κ : ℝ)
    (lam : ιA → ℝ) (r : ℝ) : torsionShearStress G κ lam r = G * (κ * r - ∑ a, lam a) := by rfl

/-- Local torsion energy density
$\frac{1}{2} G (\kappa r - \sum_a \lambda_a)^2 + \sum_a (Y_a \lambda_a + \frac{1}{2} H_a
\lambda_a^2)$. -/
noncomputable def torsionEnergyDensity {ιA : Type*} [Fintype ιA] (G κ : ℝ) (Y H lam : ιA → ℝ)
    (r : ℝ) : ℝ := (1 / 2 : ℝ) * G * (κ * r - ∑ a, lam a) ^ 2 +
  ∑ a, (Y a * lam a + (1 / 2 : ℝ) * H a * lam a ^ 2)
theorem torsionEnergyDensity_def {ιA : Type*} [Fintype ιA] (G κ : ℝ) (Y H lam : ιA → ℝ) :
    torsionEnergyDensity G κ Y H lam = fun r ↦ (1 / 2 : ℝ) * G * (κ * r - ∑ a, lam a) ^ 2 +
      ∑ a, (Y a * lam a + (1 / 2 : ℝ) * H a * lam a ^ 2) := by rfl
@[simp, grind =] theorem torsionEnergyDensity_apply {ιA : Type*} [Fintype ιA] (G κ : ℝ)
    (Y H lam : ιA → ℝ) (r : ℝ) : torsionEnergyDensity G κ Y H lam r = (1 / 2 : ℝ) * G *
      (κ * r - ∑ a, lam a) ^ 2 + ∑ a, (Y a * lam a + (1 / 2 : ℝ) * H a * lam a ^ 2) := by rfl

/-- Torsion generating functional per unit length on an annulus $[R_i, R_o]$. -/
noncomputable def torsionFunctional {ιA : Type*} [Fintype ιA] (Ri Ro G : ℝ) (Y H : ιA → ℝ)
    (T κ : ℝ) (lam : ιA → ℝ → ℝ) : ℝ := 2 * Real.pi * (∫ r in Ri..Ro,
  torsionEnergyDensity G κ Y H (fun a ↦ lam a r) r * r) - T * κ
theorem torsionFunctional_def {ιA : Type*} [Fintype ιA] (Ri Ro G : ℝ) (Y H : ιA → ℝ)
    (T κ : ℝ) : torsionFunctional Ri Ro G Y H T κ = fun lam ↦ 2 * Real.pi * (∫ r in Ri..Ro,
      torsionEnergyDensity G κ Y H (fun a ↦ lam a r) r * r) - T * κ := by rfl
@[simp, grind =] theorem torsionFunctional_apply {ιA : Type*} [Fintype ιA] (Ri Ro G : ℝ)
    (Y H : ιA → ℝ) (T κ : ℝ) (lam : ιA → ℝ → ℝ) : torsionFunctional Ri Ro G Y H T κ lam =
      2 * Real.pi * (∫ r in Ri..Ro, torsionEnergyDensity G κ Y H (fun a ↦ lam a r) r * r) -
        T * κ := by rfl

/-- Torque integral $2\pi \int_{R_i}^{R_o} r^2 \tau(r)\,\mathrm{d}r$. -/
noncomputable def torsionTorqueIntegral (Ri Ro : ℝ) (τ : ℝ → ℝ) : ℝ :=
  2 * Real.pi * ∫ r in Ri..Ro, r ^ 2 * τ r
theorem torsionTorqueIntegral_def (Ri Ro : ℝ) :
    torsionTorqueIntegral Ri Ro = fun τ ↦ 2 * Real.pi * ∫ r in Ri..Ro, r ^ 2 * τ r := by rfl
@[simp, grind =] theorem torsionTorqueIntegral_apply (Ri Ro : ℝ) (τ : ℝ → ℝ) :
    torsionTorqueIntegral Ri Ro τ = 2 * Real.pi * ∫ r in Ri..Ro, r ^ 2 * τ r := by rfl

/-- Directional force $F_a(r) = \tau(r) - Y_a - H_a \lambda_a$ for torsion mechanism $a$. -/
def torsionDirectionalForce {ιA : Type*} [Fintype ιA] (G κ : ℝ) (Y H lam : ιA → ℝ) (r : ℝ)
    (a : ιA) : ℝ := torsionShearStress G κ lam r - Y a - H a * lam a
theorem torsionDirectionalForce_def {ιA : Type*} [Fintype ιA] (G κ : ℝ) (Y H lam : ιA → ℝ)
    (r : ℝ) : torsionDirectionalForce G κ Y H lam r =
      fun a ↦ torsionShearStress G κ lam r - Y a - H a * lam a := by rfl
@[simp, grind =] theorem torsionDirectionalForce_apply {ιA : Type*} [Fintype ιA] (G κ : ℝ)
    (Y H lam : ιA → ℝ) (r : ℝ) (a : ιA) : torsionDirectionalForce G κ Y H lam r a =
      torsionShearStress G κ lam r - Y a - H a * lam a := by rfl

/-- Prefix active index set $\{i \in \mathrm{Fin}\,N \mid i < j\}$. -/
def torsionActivePrefix (N j : ℕ) : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ i.1 < j
theorem torsionActivePrefix_def (N : ℕ) :
    torsionActivePrefix N = fun j ↦ Finset.univ.filter fun i : Fin N ↦ i.1 < j := by rfl
@[simp, grind =] theorem mem_torsionActivePrefix_iff {N j : ℕ} {i : Fin N} :
    i ∈ torsionActivePrefix N j ↔ i.1 < j := by simp [torsionActivePrefix_def]

/-- Cumulative inverse hardening sum $S_j = \sum_{a < j} 1 / H_a$. -/
noncomputable def torsionCompliancePrefix {N : ℕ} (H : Fin N → ℝ) (j : ℕ) : ℝ :=
  ∑ a ∈ torsionActivePrefix N j, (1 / H a)
theorem torsionCompliancePrefix_def {N : ℕ} (H : Fin N → ℝ) :
    torsionCompliancePrefix H = fun j ↦ ∑ a ∈ torsionActivePrefix N j, (1 / H a) := by rfl
@[simp, grind =] theorem torsionCompliancePrefix_apply {N : ℕ} (H : Fin N → ℝ) (j : ℕ) :
    torsionCompliancePrefix H j = ∑ a ∈ torsionActivePrefix N j, (1 / H a) := by rfl

/-- Cumulative threshold-to-modulus sum $B_j = \sum_{a < j} Y_a / H_a$. -/
noncomputable def torsionThresholdPrefix {N : ℕ} (Y H : Fin N → ℝ) (j : ℕ) : ℝ :=
  ∑ a ∈ torsionActivePrefix N j, (Y a / H a)
theorem torsionThresholdPrefix_def {N : ℕ} (Y H : Fin N → ℝ) :
    torsionThresholdPrefix Y H = fun j ↦ ∑ a ∈ torsionActivePrefix N j, (Y a / H a) := by rfl
@[simp, grind =] theorem torsionThresholdPrefix_apply {N : ℕ} (Y H : Fin N → ℝ) (j : ℕ) :
    torsionThresholdPrefix Y H j = ∑ a ∈ torsionActivePrefix N j, (Y a / H a) := by rfl

/-- Active-set shear stress $\tau_{\mathcal{A}_j}(r) = (G\kappa r + G B_j) / (1 + G S_j)$. -/
noncomputable def torsionActiveStress {N : ℕ} (G κ : ℝ) (Y H : Fin N → ℝ) (j : ℕ) (r : ℝ) : ℝ :=
  (G * κ * r + G * torsionThresholdPrefix Y H j) / (1 + G * torsionCompliancePrefix H j)
theorem torsionActiveStress_def {N : ℕ} (G κ : ℝ) (Y H : Fin N → ℝ) (j : ℕ) :
    torsionActiveStress G κ Y H j = fun r ↦ (G * κ * r + G * torsionThresholdPrefix Y H j) /
      (1 + G * torsionCompliancePrefix H j) := by rfl
@[simp, grind =] theorem torsionActiveStress_apply {N : ℕ} (G κ : ℝ) (Y H : Fin N → ℝ) (j : ℕ)
    (r : ℝ) : torsionActiveStress G κ Y H j r = (G * κ * r + G * torsionThresholdPrefix Y H j) /
      (1 + G * torsionCompliancePrefix H j) := by rfl

/-- Activation radius $r_j(\kappa) = (Y_j (1 + G S_j) - G B_j) / (G \kappa)$ of mechanism $j$. -/
noncomputable def torsionActivationRadius (G κ : ℝ) {N : ℕ} (Y H : Fin N → ℝ) (j : Fin N) : ℝ :=
  (Y j * (1 + G * torsionCompliancePrefix H j.1) - G * torsionThresholdPrefix Y H j.1) / (G * κ)
theorem torsionActivationRadius_def (G κ : ℝ) {N : ℕ} (Y H : Fin N → ℝ) :
    torsionActivationRadius G κ Y H = fun j ↦ (Y j * (1 + G * torsionCompliancePrefix H j.1) -
      G * torsionThresholdPrefix Y H j.1) / (G * κ) := by rfl
@[simp, grind =] theorem torsionActivationRadius_apply (G κ : ℝ) {N : ℕ} (Y H : Fin N → ℝ)
    (j : Fin N) : torsionActivationRadius G κ Y H j = (Y j * (1 + G * torsionCompliancePrefix H
      j.1) - G * torsionThresholdPrefix Y H j.1) / (G * κ) := by rfl

/-- Radial clipping $\max(R_i, \min(R_o, r))$ onto $[R_i, R_o]$. -/
def torsionClippedRadius (Ri Ro r : ℝ) : ℝ := max Ri (min Ro r)
theorem torsionClippedRadius_def (Ri Ro : ℝ) :
    torsionClippedRadius Ri Ro = fun r ↦ max Ri (min Ro r) := by rfl
@[simp, grind =] theorem torsionClippedRadius_apply (Ri Ro r : ℝ) :
    torsionClippedRadius Ri Ro r = max Ri (min Ro r) := by rfl

/-- Clipped transition radii $\rho_0 = R_i$, $\rho_{j+1} = \mathrm{clip}(r_j)$,
$\rho_{N+1} = R_o$. -/
noncomputable def torsionNodeRadius (Ri Ro G κ : ℝ) {N : ℕ} (Y H : Fin N → ℝ) (k : ℕ) : ℝ :=
  if hk0 : k = 0 then Ri else if hk : k ≤ N then
    torsionClippedRadius Ri Ro (torsionActivationRadius G κ Y H ⟨k - 1, by omega⟩) else Ro
theorem torsionNodeRadius_def (Ri Ro G κ : ℝ) {N : ℕ} (Y H : Fin N → ℝ) :
    torsionNodeRadius Ri Ro G κ Y H = fun k ↦ if hk0 : k = 0 then Ri else if hk : k ≤ N then
      torsionClippedRadius Ri Ro (torsionActivationRadius G κ Y H ⟨k - 1, by omega⟩) else
      Ro := by rfl
@[simp, grind =] theorem torsionNodeRadius_apply (Ri Ro G κ : ℝ) {N : ℕ} (Y H : Fin N → ℝ)
    (k : ℕ) : torsionNodeRadius Ri Ro G κ Y H k = if hk0 : k = 0 then Ri else if hk : k ≤ N then
      torsionClippedRadius Ri Ro (torsionActivationRadius G κ Y H ⟨k - 1, by omega⟩) else
      Ro := by rfl

/-- Closed-form piecewise-annular torque $T(\kappa)$ summed over $N + 1$ active radial zones. -/
noncomputable def torsionClosedTorque (Ri Ro G κ : ℝ) {N : ℕ} (Y H : Fin N → ℝ) : ℝ :=
  2 * Real.pi * ∑ j : Fin (N + 1), ((G / (1 + G * torsionCompliancePrefix H j.1) * κ / 4) *
    (torsionNodeRadius Ri Ro G κ Y H (j.1 + 1) ^ 4 - torsionNodeRadius Ri Ro G κ Y H j.1 ^ 4) +
    (G * torsionThresholdPrefix Y H j.1 / (1 + G * torsionCompliancePrefix H j.1) / 3) *
      (torsionNodeRadius Ri Ro G κ Y H (j.1 + 1) ^ 3 - torsionNodeRadius Ri Ro G κ Y H j.1 ^ 3))
theorem torsionClosedTorque_def (Ri Ro G κ : ℝ) {N : ℕ} (Y : Fin N → ℝ) :
    torsionClosedTorque Ri Ro G κ Y = fun H ↦ 2 * Real.pi * ∑ j : Fin (N + 1),
      ((G / (1 + G * torsionCompliancePrefix H j.1) * κ / 4) * (torsionNodeRadius Ri Ro G κ Y H
        (j.1 + 1) ^ 4 - torsionNodeRadius Ri Ro G κ Y H j.1 ^ 4) + (G * torsionThresholdPrefix Y H
        j.1 / (1 + G * torsionCompliancePrefix H j.1) / 3) * (torsionNodeRadius Ri Ro G κ Y H
        (j.1 + 1) ^ 3 - torsionNodeRadius Ri Ro G κ Y H j.1 ^ 3)) := by rfl
@[simp, grind =] theorem torsionClosedTorque_apply (Ri Ro G κ : ℝ) {N : ℕ} (Y H : Fin N → ℝ) :
    torsionClosedTorque Ri Ro G κ Y H = 2 * Real.pi * ∑ j : Fin (N + 1),
      ((G / (1 + G * torsionCompliancePrefix H j.1) * κ / 4) * (torsionNodeRadius Ri Ro G κ Y H
        (j.1 + 1) ^ 4 - torsionNodeRadius Ri Ro G κ Y H j.1 ^ 4) + (G * torsionThresholdPrefix Y H
        j.1 / (1 + G * torsionCompliancePrefix H j.1) / 3) * (torsionNodeRadius Ri Ro G κ Y H
        (j.1 + 1) ^ 3 - torsionNodeRadius Ri Ro G κ Y H j.1 ^ 3)) := by rfl

/-- Area-averaged activity $\overline{\lambda}_a = \frac{2}{R_o^2 - R_i^2}
\int_{R_i}^{R_o} \lambda_a(r)\,r\,\mathrm{d}r$. -/
noncomputable def torsionAverageActivity (Ri Ro : ℝ) (lam : ℝ → ℝ) : ℝ :=
  (2 / (Ro ^ 2 - Ri ^ 2)) * ∫ r in Ri..Ro, lam r * r
theorem torsionAverageActivity_def (Ri Ro : ℝ) : torsionAverageActivity Ri Ro =
    fun lam ↦ (2 / (Ro ^ 2 - Ri ^ 2)) * ∫ r in Ri..Ro, lam r * r := by rfl
@[simp, grind =] theorem torsionAverageActivity_apply (Ri Ro : ℝ) (lam : ℝ → ℝ) :
    torsionAverageActivity Ri Ro lam = (2 / (Ro ^ 2 - Ri ^ 2)) *
      ∫ r in Ri..Ro, lam r * r := by rfl

/-- Number of torsion mechanisms whose activation radius precedes $r$. -/
noncomputable def torsionActiveCount (G κ : ℝ) {N : ℕ} (Y H : Fin N → ℝ) (r : ℝ) : ℕ :=
  (Finset.univ.filter fun a : Fin N ↦ torsionActivationRadius G κ Y H a < r).card
theorem torsionActiveCount_def (G κ : ℝ) {N : ℕ} (Y H : Fin N → ℝ) : torsionActiveCount G κ Y H =
    fun r ↦ (Finset.univ.filter fun a : Fin N ↦ torsionActivationRadius G κ Y H a < r).card := by
  rfl
@[simp, grind =] theorem torsionActiveCount_apply (G κ : ℝ) {N : ℕ} (Y H : Fin N → ℝ) (r : ℝ) :
    torsionActiveCount G κ Y H r =
      (Finset.univ.filter fun a : Fin N ↦ torsionActivationRadius G κ Y H a < r).card := by rfl

/-- Piecewise-active analytical shear-stress profile $\tau(r)$. -/
noncomputable def torsionProfileStress (G κ : ℝ) {N : ℕ} (Y H : Fin N → ℝ) (r : ℝ) : ℝ :=
  torsionActiveStress G κ Y H (torsionActiveCount G κ Y H r) r
theorem torsionProfileStress_def (G κ : ℝ) {N : ℕ} (Y H : Fin N → ℝ) :
    torsionProfileStress G κ Y H = fun r ↦
      torsionActiveStress G κ Y H (torsionActiveCount G κ Y H r) r := by rfl
@[simp, grind =] theorem torsionProfileStress_apply (G κ : ℝ) {N : ℕ} (Y H : Fin N → ℝ)
    (r : ℝ) : torsionProfileStress G κ Y H r =
      torsionActiveStress G κ Y H (torsionActiveCount G κ Y H r) r := by rfl

/-- Piecewise-active analytical plastic-activity profile $\lambda_a(r)$. -/
noncomputable def torsionProfileLam (G κ : ℝ) {N : ℕ} (Y H : Fin N → ℝ) (a : Fin N)
    (r : ℝ) : ℝ :=
  if a.1 < torsionActiveCount G κ Y H r then (torsionProfileStress G κ Y H r - Y a) / H a else 0
theorem torsionProfileLam_def (G κ : ℝ) {N : ℕ} (Y H : Fin N → ℝ) (a : Fin N) :
    torsionProfileLam G κ Y H a = fun r ↦ if a.1 < torsionActiveCount G κ Y H r then
      (torsionProfileStress G κ Y H r - Y a) / H a else 0 := by rfl
@[simp, grind =] theorem torsionProfileLam_apply (G κ : ℝ) {N : ℕ} (Y H : Fin N → ℝ) (a : Fin N)
    (r : ℝ) : torsionProfileLam G κ Y H a r = if a.1 < torsionActiveCount G κ Y H r then
      (torsionProfileStress G κ Y H r - Y a) / H a else 0 := by rfl

/-! #### 1a. First Variation, Active-Set Closed Form, and Uniqueness -/

private theorem continuousOn_sum' {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {t : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih => exact ((hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi))).congr fun x _ ↦ by simp [Finset.sum_insert ha]

private theorem hasDerivAt_affine (a b x : ℝ) : HasDerivAt (fun t ↦ a + t * b) b x := by
  simpa using ((hasDerivAt_id' x).mul_const b).const_add a

private theorem hasDerivAt_sq' {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ f t ^ 2) (2 * f x * f') x := by simpa using h.fun_pow 2

/-- Pointwise twist derivative of the torsion integrand equals $r^2 \tau(r)$. -/
theorem hasDerivAt_torsionEnergyDensity_kappa {ιA : Type*} [Fintype ιA] (G κ : ℝ)
    (Y H lam : ιA → ℝ) (r : ℝ) : HasDerivAt (fun k ↦ torsionEnergyDensity G k Y H lam r * r)
      (r ^ 2 * torsionShearStress G κ lam r) κ := by
  have hlin : HasDerivAt (fun k ↦ k * r - ∑ a, lam a) r κ := by
    simpa only [one_mul, sub_zero] using
      ((hasDerivAt_id' κ).mul_const r).fun_sub (hasDerivAt_const κ (∑ a, lam a))
  have hden : HasDerivAt (fun k ↦ torsionEnergyDensity G k Y H lam r)
      ((1 / 2 : ℝ) * G * (2 * (κ * r - ∑ a, lam a) * r)) κ := by
    simpa only [torsionEnergyDensity_apply] using ((hasDerivAt_sq' hlin).const_mul
      ((1 / 2 : ℝ) * G)).add_const (∑ a, (Y a * lam a + (1 / 2 : ℝ) * H a * lam a ^ 2))
  convert hden.mul_const r using 1; simp only [torsionShearStress_apply]; ring

/-- Twist first variation of `torsionFunctional` equals `torsionTorqueIntegral` minus `T`. -/
theorem hasDerivAt_torsionFunctional {ιA : Type*} [Fintype ιA] {Ri Ro G T κ : ℝ}
    {Y H : ιA → ℝ} {lam : ιA → ℝ → ℝ} (hlam : ∀ a, ContinuousOn (lam a) (Set.uIcc Ri Ro)) :
    HasDerivAt (fun k ↦ torsionFunctional Ri Ro G Y H T k lam)
      (torsionTorqueIntegral Ri Ro (fun r ↦ torsionShearStress G κ (fun a ↦ lam a r) r) - T)
      κ := by
  let c₂ : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * G * r ^ 3
  let c₁ : ℝ → ℝ := fun r ↦ -(G * r ^ 2 * ∑ a, lam a r)
  let c₀ : ℝ → ℝ := fun r ↦ ((1 / 2 : ℝ) * G * (∑ a, lam a r) ^ 2 +
    ∑ a, (Y a * lam a r + (1 / 2 : ℝ) * H a * lam a r ^ 2)) * r
  have hsum := continuousOn_sum' fun a (_ : a ∈ Finset.univ) ↦ hlam a
  have hc₂ : IntervalIntegrable c₂ volume Ri Ro :=
    (continuousOn_const.mul (continuousOn_id.pow 3)).intervalIntegrable
  have hc₁ : IntervalIntegrable c₁ volume Ri Ro :=
    ((continuousOn_const.mul (continuousOn_id.pow 2)).mul hsum).neg.intervalIntegrable
  have hc₀ : IntervalIntegrable c₀ volume Ri Ro := (((continuousOn_const.mul (hsum.pow 2)).add
    (continuousOn_sum' fun a _ ↦ (continuousOn_const.mul (hlam a)).add (continuousOn_const.mul
      ((hlam a).pow 2)))).mul continuousOn_id).intervalIntegrable
  have hpoly : ∀ k, torsionFunctional Ri Ro G Y H T k lam = 2 * Real.pi *
      ((∫ r in Ri..Ro, c₂ r) * k ^ 2 + (∫ r in Ri..Ro, c₁ r) * k + ∫ r in Ri..Ro, c₀ r) -
      T * k := fun k ↦ by
    rw [torsionFunctional_apply, intervalIntegral.integral_congr (g := fun r ↦ c₂ r * k ^ 2 +
        c₁ r * k + c₀ r) (fun r _ ↦ by simp only [torsionEnergyDensity_apply, c₂, c₁, c₀]; ring),
      intervalIntegral.integral_add ((hc₂.mul_const _).add (hc₁.mul_const _)) hc₀,
      intervalIntegral.integral_add (hc₂.mul_const _) (hc₁.mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  simp_rw [hpoly]
  have hd := (((hasDerivAt_sq' (hasDerivAt_id' κ)).const_mul (∫ r in Ri..Ro, c₂ r)).fun_add
    ((hasDerivAt_id' κ).const_mul (∫ r in Ri..Ro, c₁ r))).add_const (∫ r in Ri..Ro, c₀ r)
  convert (hd.const_mul (2 * Real.pi)).fun_sub ((hasDerivAt_id' κ).const_mul T) using 1
  simp only [torsionTorqueIntegral_apply, torsionShearStress_apply, mul_one]; congr 2
  rw [mul_comm (∫ r in Ri..Ro, c₂ r) (2 * κ), ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hc₂.const_mul (2 * κ)) hc₁]
  exact intervalIntegral.integral_congr fun r _ ↦ by dsimp only [c₂, c₁]; ring

/-- Pointwise directional derivative of `torsionEnergyDensity` wrt $\lambda$ along
$\delta\lambda$. -/
theorem hasDerivAt_torsionEnergyDensity_lam {ιA : Type*} [Fintype ιA] (G κ : ℝ)
    (Y H lam δlam : ιA → ℝ) (r : ℝ) :
    HasDerivAt (fun s ↦ torsionEnergyDensity G κ Y H (fun b ↦ lam b + s * δlam b) r)
      (-(∑ a, torsionDirectionalForce G κ Y H lam r a * δlam a)) 0 := by
  let hlin := fun b ↦ hasDerivAt_affine (lam b) (δlam b) 0
  have hel : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * G * (κ * r - ∑ b, (lam b + s * δlam b)) ^ 2)
      (-G * (κ * r - ∑ b, lam b) * ∑ b, δlam b) 0 := by
    convert ((hasDerivAt_sq' ((HasDerivAt.fun_sum fun b _ ↦ hlin b).const_sub (κ * r))).const_mul
      ((1 / 2 : ℝ) * G)) using 1; simp only [zero_mul, add_zero]; ring
  have hres : HasDerivAt (fun s ↦ ∑ b, (Y b * (lam b + s * δlam b) + (1 / 2 : ℝ) * H b *
      (lam b + s * δlam b) ^ 2)) (∑ b, (Y b + H b * lam b) * δlam b) 0 := by
    convert HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) ↦ ((hlin b).const_mul (Y b)).fun_add
      ((hasDerivAt_sq' (hlin b)).const_mul ((1 / 2 : ℝ) * H b)) using 1
    exact Finset.sum_congr rfl fun b _ ↦ by simp only [zero_mul, add_zero]; ring
  simp only [torsionEnergyDensity_apply]; convert hel.fun_add hres using 1
  simp only [torsionDirectionalForce_apply, torsionShearStress_apply, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

/-- Active-set closed form for $\lambda_a$ and $\tau(r)$ on an active subset $A$. -/
theorem torsion_active_set_closed_form {ιA : Type*} [Fintype ιA] {G κ r : ℝ}
    {Y H lam : ιA → ℝ} (hG : 0 < G) (hH : ∀ a, 0 < H a) (A : Finset ιA)
    (hA_out : ∀ a, a ∉ A → lam a = 0)
    (hA_in : ∀ a ∈ A, torsionDirectionalForce G κ Y H lam r a = 0) :
    (∀ a ∈ A, lam a = (torsionShearStress G κ lam r - Y a) / H a) ∧
      torsionShearStress G κ lam r =
        (G * κ * r + G * ∑ a ∈ A, (Y a / H a)) / (1 + G * ∑ a ∈ A, (1 / H a)) := by
  have hlam : ∀ a ∈ A, lam a = (torsionShearStress G κ lam r - Y a) / H a := fun a ha ↦ by
    have hF := hA_in a ha; simp only [torsionDirectionalForce_apply] at hF
    have hHa := (hH a).ne'; field_simp; linarith
  have hsum_lam : ∑ a, lam a = torsionShearStress G κ lam r * (∑ a ∈ A, (1 / H a)) -
      ∑ a ∈ A, (Y a / H a) := by
    rw [← Finset.sum_subset (Finset.subset_univ A) fun a _ ha ↦ hA_out a ha, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a ha ↦ by rw [hlam a ha]; ring
  have hden : 1 + G * ∑ a ∈ A, (1 / H a) ≠ 0 := by
    linarith [mul_nonneg hG.le (Finset.sum_nonneg (s := A) fun a _ ↦ (one_div_pos.mpr (hH a)).le)]
  have htau := torsionShearStress_apply G κ lam r; rw [hsum_lam] at htau
  exact ⟨hlam, by field_simp; linarith⟩

/-- KKT specialization of `torsion_active_set_closed_form` onto `activeMechanismSet`. -/
theorem torsion_kkt_active_set_closed_form {ιA : Type*} [Fintype ιA] {G κ r : ℝ}
    {Y H lam : ιA → ℝ} (hG : 0 < G) (hH : ∀ a, 0 < H a)
    (hKKT : IsDirectionalKKT (fun a ↦ torsionDirectionalForce G κ Y H lam r a) lam) :
    let A := activeMechanismSet (fun a ↦ torsionDirectionalForce G κ Y H lam r a)
    (∀ a ∈ A, lam a = (torsionShearStress G κ lam r - Y a) / H a) ∧
      torsionShearStress G κ lam r =
        (G * κ * r + G * ∑ a ∈ A, (Y a / H a)) / (1 + G * ∑ a ∈ A, (1 / H a)) := by
  intro A; rw [isDirectionalKKT_iff] at hKKT
  exact torsion_active_set_closed_form hG hH A (fun a ha ↦ (mul_eq_zero.mp
    (hKKT.2.2 a)).resolve_left (by simpa [A, mem_activeMechanismSet_iff] using ha))
    (fun a ha ↦ by simpa [A, mem_activeMechanismSet_iff] using ha)

/-- Strict convexity uniqueness of the KKT activity vector `lam : ιA → ℝ` at fixed `(G, κ, r)`. -/
theorem torsion_kkt_unique {ιA : Type*} [Fintype ιA] {G κ r : ℝ} {Y H lam₁ lam₂ : ιA → ℝ}
    (hG : 0 < G) (hH : ∀ a, 0 < H a)
    (hKKT₁ : IsDirectionalKKT (fun a ↦ torsionDirectionalForce G κ Y H lam₁ r a) lam₁)
    (hKKT₂ : IsDirectionalKKT (fun a ↦ torsionDirectionalForce G κ Y H lam₂ r a) lam₂) :
    lam₁ = lam₂ := by
  rw [isDirectionalKKT_iff] at hKKT₁ hKKT₂
  let F₁ := fun a ↦ torsionDirectionalForce G κ Y H lam₁ r a
  let F₂ := fun a ↦ torsionDirectionalForce G κ Y H lam₂ r a
  have hsum_neg : ∑ a, (F₁ a - F₂ a) * (lam₁ a - lam₂ a) = -G * (∑ b, (lam₁ b - lam₂ b)) ^ 2 -
      ∑ a, H a * (lam₁ a - lam₂ a) ^ 2 := by
    have hdiff : ∀ a, (F₁ a - F₂ a) * (lam₁ a - lam₂ a) = (-G * ∑ b, (lam₁ b - lam₂ b)) *
        (lam₁ a - lam₂ a) - H a * (lam₁ a - lam₂ a) ^ 2 := fun a ↦ by
      simp only [F₁, F₂, torsionDirectionalForce_apply, torsionShearStress_apply,
        Finset.sum_sub_distrib]; ring
    simp_rw [hdiff]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sq]; ring
  have hsum_nn : 0 ≤ ∑ a, (F₁ a - F₂ a) * (lam₁ a - lam₂ a) := Finset.sum_nonneg fun a _ ↦ by
    have h1 := hKKT₁.2.2 a; have h2 := hKKT₂.2.2 a
    nlinarith [mul_nonneg (neg_nonneg.mpr (hKKT₁.1 a)) (hKKT₂.2.1 a),
      mul_nonneg (neg_nonneg.mpr (hKKT₂.1 a)) (hKKT₁.2.1 a)]
  have htz : ∀ a ∈ (Finset.univ : Finset ιA), H a * (lam₁ a - lam₂ a) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_nonneg (hH a).le (sq_nonneg _)).mp (by
      linarith [mul_nonneg hG.le (sq_nonneg (∑ b, (lam₁ b - lam₂ b))), Finset.sum_nonneg fun a
        (_ : a ∈ Finset.univ) ↦ mul_nonneg (hH a).le (sq_nonneg (lam₁ a - lam₂ a))])
  funext a; linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp (htz a (Finset.mem_univ a))).resolve_left
    (hH a).ne')]

/-! #### 1b. Activation Radii, Piecewise KKT Profile, and Closed-Form Torque -/

private theorem torsionActivePrefix_succ {N : ℕ} (j : Fin N) :
    torsionActivePrefix N (j.1 + 1) = insert j (torsionActivePrefix N j.1) := by
  ext i; simp only [mem_torsionActivePrefix_iff, Finset.mem_insert, Fin.ext_iff]; omega

private theorem torsionCompliancePrefix_succ {N : ℕ} (H : Fin N → ℝ) (j : Fin N) :
    torsionCompliancePrefix H (j.1 + 1) = torsionCompliancePrefix H j.1 + 1 / H j := by
  simp [torsionCompliancePrefix_apply, torsionActivePrefix_succ, add_comm]

private theorem torsionThresholdPrefix_succ {N : ℕ} (Y H : Fin N → ℝ) (j : Fin N) :
    torsionThresholdPrefix Y H (j.1 + 1) = torsionThresholdPrefix Y H j.1 + Y j / H j := by
  simp [torsionThresholdPrefix_apply, torsionActivePrefix_succ, add_comm]

private theorem one_add_compliance_pos {N : ℕ} {G : ℝ} {H : Fin N → ℝ} (hG : 0 < G)
    (hH : ∀ a, 0 < H a) (j : ℕ) : 0 < 1 + G * torsionCompliancePrefix H j := by
  have hS : 0 ≤ torsionCompliancePrefix H j :=
    Finset.sum_nonneg fun a _ ↦ (one_div_pos.mpr (hH a)).le
  linarith [mul_nonneg hG.le hS]

private theorem torsionNodeRadius_of_pos_le (Ri Ro G κ : ℝ) {N : ℕ} (Y H : Fin N → ℝ) {k : ℕ}
    (hk0 : k ≠ 0) (hk : k ≤ N) : torsionNodeRadius Ri Ro G κ Y H k =
      torsionClippedRadius Ri Ro (torsionActivationRadius G κ Y H ⟨k - 1, by omega⟩) := by
  simp [torsionNodeRadius_apply, hk0, hk]

private theorem torsionNodeRadius_last (Ri Ro G κ : ℝ) {N : ℕ} (Y H : Fin N → ℝ) :
    torsionNodeRadius Ri Ro G κ Y H (N + 1) = Ro := by
  simp [torsionNodeRadius_apply, Nat.not_succ_le_self N]

/-- Threshold continuity from the left and right: $\tau_{\mathcal{A}_j}(r_j) = Y_j =
\tau_{\mathcal{A}_{j+1}}(r_j)$. -/
theorem torsionActiveStress_at_activationRadius_left {N : ℕ} {G κ : ℝ} {Y H : Fin N → ℝ}
    (hG : 0 < G) (hκ : κ ≠ 0) (hH : ∀ a, 0 < H a) (j : Fin N) :
    torsionActiveStress G κ Y H j.1 (torsionActivationRadius G κ Y H j) = Y j := by
  have hden := (one_add_compliance_pos hG hH j.1).ne'; have hGne := hG.ne'
  simp only [torsionActiveStress_apply, torsionActivationRadius_apply]; field_simp; ring

theorem torsionActiveStress_at_activationRadius_right {N : ℕ} {G κ : ℝ} {Y H : Fin N → ℝ}
    (hG : 0 < G) (hκ : κ ≠ 0) (hH : ∀ a, 0 < H a) (j : Fin N) :
    torsionActiveStress G κ Y H (j.1 + 1) (torsionActivationRadius G κ Y H j) = Y j := by
  have hS : 0 ≤ torsionCompliancePrefix H j.1 :=
    Finset.sum_nonneg fun a _ ↦ (one_div_pos.mpr (hH a)).le
  have hden : H j + G * (torsionCompliancePrefix H j.1 * H j + 1) ≠ 0 :=
    (by nlinarith [hH j, mul_nonneg hG.le (mul_nonneg hS (hH j).le)] :
      0 < H j + G * (torsionCompliancePrefix H j.1 * H j + 1)).ne'
  have hGne := hG.ne'; have hHne := (hH j).ne'
  simp only [torsionActiveStress_apply, torsionActivationRadius_apply,
    torsionCompliancePrefix_succ, torsionThresholdPrefix_succ]; field_simp; ring

/-- Automatic strict ordering and positivity of activation radii $0 < r_0 < \dots < r_{N-1}$. -/
theorem strictMono_torsionActivationRadius {N : ℕ} {G κ : ℝ} {Y H : Fin N → ℝ}
    (hG : 0 < G) (hκ : 0 < κ) (hH : ∀ a, 0 < H a) (hY : StrictMono Y) :
    StrictMono (torsionActivationRadius G κ Y H) := by
  cases N with
  | zero => exact fun a ↦ a.elim0
  | succ n =>
    refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ ?_
    have hstep : torsionActivationRadius G κ Y H j.succ - torsionActivationRadius G κ Y H
        j.castSucc = (Y j.succ - Y j.castSucc) * (1 + G * torsionCompliancePrefix H j.succ.1) /
        (G * κ) := by
      have hHne := (hH j.castSucc).ne'; have hGκ := (mul_pos hG hκ).ne'
      simp only [torsionActivationRadius_apply]
      rw [show j.succ.1 = j.castSucc.1 + 1 from rfl, torsionCompliancePrefix_succ,
        torsionThresholdPrefix_succ]; field_simp; ring
    linarith [div_pos (mul_pos (sub_pos.mpr (hY j.castSucc_lt_succ))
      (one_add_compliance_pos hG hH j.succ.1)) (mul_pos hG hκ)]

theorem torsionActivationRadius_pos {N : ℕ} {G κ : ℝ} {Y H : Fin N → ℝ}
    (hG : 0 < G) (hκ : 0 < κ) (hH : ∀ a, 0 < H a) (hY_pos : ∀ a, 0 < Y a)
    (hY : StrictMono Y) (j : Fin N) : 0 < torsionActivationRadius G κ Y H j := by
  have h0 : torsionActivePrefix N 0 = ∅ := by ext i; simp
  have hr0 : 0 < torsionActivationRadius G κ Y H ⟨0, j.pos⟩ := by
    simp only [torsionActivationRadius_apply, torsionCompliancePrefix_apply,
      torsionThresholdPrefix_apply, h0, Finset.sum_empty, mul_zero, add_zero, mul_one, sub_zero]
    exact div_pos (hY_pos ⟨0, j.pos⟩) (mul_pos hG hκ)
  exact hr0.trans_le ((strictMono_torsionActivationRadius hG hκ hH hY).monotone (Nat.zero_le _))

/-- Monotonicity of clipped radial nodes $\rho_k \le \rho_{k+1}$ for $k \le N$. -/
theorem monotone_torsionNodeRadius {N : ℕ} {Ri Ro G κ : ℝ} {Y H : Fin N → ℝ}
    (hR : Ri ≤ Ro) (hG : 0 < G) (hκ : 0 < κ) (hH : ∀ a, 0 < H a) (hY : StrictMono Y)
    {k : ℕ} (hk : k ≤ N) :
    torsionNodeRadius Ri Ro G κ Y H k ≤ torsionNodeRadius Ri Ro G κ Y H (k + 1) := by
  have hclip : ∀ r, torsionClippedRadius Ri Ro r ∈ Set.Icc Ri Ro := fun r ↦
    ⟨le_max_left _ _, max_le hR (min_le_left _ _)⟩
  by_cases hk0 : k = 0
  · subst hk0; cases N with
    | zero => simpa [torsionNodeRadius_apply, torsionNodeRadius_last] using hR
    | succ n =>
      rw [show torsionNodeRadius Ri Ro G κ Y H 0 = Ri by simp [torsionNodeRadius_apply],
        torsionNodeRadius_of_pos_le _ _ _ _ _ _ (by omega) (Nat.succ_le_succ (Nat.zero_le n))]
      exact (hclip _).1
  · by_cases hkN : k = N
    · subst hkN; rw [torsionNodeRadius_of_pos_le _ _ _ _ _ _ hk0 hk, torsionNodeRadius_last]
      exact (hclip _).2
    · rw [torsionNodeRadius_of_pos_le _ _ _ _ _ _ hk0 hk,
        torsionNodeRadius_of_pos_le _ _ _ _ _ _ (by omega) (by omega)]
      exact max_le_max_left _ (min_le_min_left _ ((strictMono_torsionActivationRadius hG hκ hH
        hY).monotone (Fin.mk_le_mk.mpr (by omega))))

private theorem torsionActivePrefix_of_strictMono {N : ℕ} {Y H : Fin N → ℝ} {G κ : ℝ}
    (hG : 0 < G) (hκ : 0 < κ) (hH : ∀ a, 0 < H a) (hY : StrictMono Y) (r : ℝ) :
    Finset.univ.filter (fun a : Fin N ↦ torsionActivationRadius G κ Y H a < r) =
      torsionActivePrefix N (torsionActiveCount G κ Y H r) := by
  set S := Finset.univ.filter (fun a : Fin N ↦ torsionActivationRadius G κ Y H a < r)
  have hmono := (strictMono_torsionActivationRadius hG hκ hH hY).monotone
  ext a; simp only [mem_torsionActivePrefix_iff, torsionActiveCount_apply]
  change a ∈ S ↔ a.1 < S.card; constructor
  · intro ha; have hsub : Finset.Iic a ⊆ S := fun x hx ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hmono (Finset.mem_Iic.mp hx)).trans_lt (Finset.mem_filter.mp ha).2⟩
    have hcard := (Fin.card_Iic a).symm.le.trans (Finset.card_le_card hsub); omega
  · intro ha; by_contra hna; have hsub : S ⊆ Finset.Iio a := fun x hx ↦ Finset.mem_Iio.mpr <| by
      by_contra hle; exact hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hmono (not_lt.mp hle)).trans_lt (Finset.mem_filter.mp hx).2⟩)
    have hcard := (Finset.card_le_card hsub).trans (Fin.card_Iio a).le; omega

/-- The piecewise-active profile `torsionProfileLam` reproduces `torsionProfileStress` via
`torsionShearStress`. -/
theorem torsionProfileStress_eq_shearStress {N : ℕ} {G κ : ℝ} {Y H : Fin N → ℝ}
    (hG : 0 < G) (hH : ∀ a, 0 < H a) (r : ℝ) :
    torsionShearStress G κ (fun a ↦ torsionProfileLam G κ Y H a r) r =
      torsionProfileStress G κ Y H r := by
  set j := torsionActiveCount G κ Y H r
  have hsum : ∑ a : Fin N, torsionProfileLam G κ Y H a r = torsionProfileStress G κ Y H r *
      torsionCompliancePrefix H j - torsionThresholdPrefix Y H j := by
    simp only [torsionProfileLam_apply, torsionCompliancePrefix_apply, torsionThresholdPrefix_apply]
    rw [← Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr (by ext a; simp only [mem_torsionActivePrefix_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]; rfl) fun _ _ ↦ by ring
  have hden := (one_add_compliance_pos hG hH j).ne'; dsimp only [j] at hden hsum
  rw [torsionShearStress_apply, hsum, torsionProfileStress_apply, torsionActiveStress_apply]
  field_simp; ring

/-- The explicit piecewise-active profile `torsionProfileLam` satisfies `IsDirectionalKKT` at
every radius `r : ℝ`. -/
theorem isDirectionalKKT_torsionProfileLam {N : ℕ} {G κ : ℝ} {Y H : Fin N → ℝ}
    (hG : 0 < G) (hκ : 0 < κ) (hH : ∀ a, 0 < H a) (hY : StrictMono Y) (r : ℝ) :
    IsDirectionalKKT
      (fun a ↦ torsionDirectionalForce G κ Y H (fun b ↦ torsionProfileLam G κ Y H b r) r a)
      (fun a ↦ torsionProfileLam G κ Y H a r) := by
  let j := torsionActiveCount G κ Y H r
  have hj_le : j ≤ N := (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  have hmem : ∀ a : Fin N, a.1 < j ↔ torsionActivationRadius G κ Y H a < r := fun a ↦ by
    rw [← mem_torsionActivePrefix_iff, ← torsionActivePrefix_of_strictMono hG hκ hH hY r,
      Finset.mem_filter]; simp
  have htau_ge : ∀ (hj0 : 0 < j), Y ⟨j - 1, by omega⟩ ≤ torsionProfileStress G κ Y H r := by
    intro hj0; let m : Fin N := ⟨j - 1, by omega⟩
    have hm_lt := (hmem m).mp (by simp [m]; omega)
    have heq := torsionActiveStress_at_activationRadius_right (Y := Y) hG hκ.ne' hH m
    rw [← show j = m.1 + 1 by simp [m]; omega] at heq
    rw [torsionProfileStress_apply, ← heq, torsionActiveStress_apply, torsionActiveStress_apply]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_pos hG hκ])
      (one_add_compliance_pos hG hH j).le
  have htau_le : ∀ (hjN : j < N), torsionProfileStress G κ Y H r ≤ Y ⟨j, hjN⟩ := by
    intro hjN; let m : Fin N := ⟨j, hjN⟩
    have hm_ge := not_lt.mp fun hlt ↦ absurd ((hmem m).mpr hlt) (by simp [m])
    rw [torsionProfileStress_apply, ← torsionActiveStress_at_activationRadius_left (Y := Y)
        hG hκ.ne' hH m, torsionActiveStress_apply, torsionActiveStress_apply]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_pos hG hκ])
      (one_add_compliance_pos hG hH j).le
  have hF_in : ∀ a : Fin N, a.1 < j →
      torsionDirectionalForce G κ Y H (fun b ↦ torsionProfileLam G κ Y H b r) r a = 0 := by
    intro a ha; rw [torsionDirectionalForce_apply, torsionProfileStress_eq_shearStress hG hH r,
      torsionProfileLam_apply, ite_eq_left_iff.mpr fun h ↦ absurd ha h]
    have hHa := (hH a).ne'; field_simp; linarith
  rw [isDirectionalKKT_iff]; refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · by_cases ha : a.1 < j
    · exact (hF_in a ha).le
    · rw [torsionDirectionalForce_apply, torsionProfileStress_eq_shearStress hG hH r,
        torsionProfileLam_apply, ite_eq_right_iff.mpr fun h ↦ absurd h ha, mul_zero, sub_zero]
      have hjN : j < N := lt_of_le_of_lt (not_lt.mp ha) a.2
      linarith [htau_le hjN, hY.monotone (Fin.le_def.mpr (not_lt.mp ha) : (⟨j, hjN⟩ : Fin N) ≤ a)]
  · rw [torsionProfileLam_apply]; split_ifs with ha
    · exact div_nonneg (sub_nonneg.mpr ((hY.monotone (Fin.mk_le_mk.mpr
        (by omega : a.1 ≤ j - 1))).trans (htau_ge (Nat.lt_of_le_of_lt (Nat.zero_le _) ha))))
        (hH a).le
    · rfl
  · by_cases ha : a.1 < j
    · rw [hF_in a ha, zero_mul]
    · rw [torsionProfileLam_apply, ite_eq_right_iff.mpr fun h ↦ absurd h ha, mul_zero]

private theorem torsionActiveCount_eq_on_Ioo {N : ℕ} {Ri Ro G κ : ℝ} {Y H : Fin N → ℝ}
    (hR : Ri ≤ Ro) (hG : 0 < G) (hκ : 0 < κ) (hH : ∀ a, 0 < H a) (hY : StrictMono Y)
    (j : Fin (N + 1)) {r : ℝ} (hr1 : torsionNodeRadius Ri Ro G κ Y H j.1 < r)
    (hr2 : r < torsionNodeRadius Ri Ro G κ Y H (j.1 + 1)) :
    torsionActiveCount G κ Y H r = j.1 := by
  let ρ := torsionNodeRadius Ri Ro G κ Y H; change ρ j.1 < r at hr1; change r < ρ (j.1 + 1) at hr2
  have hρ_mem : ∀ k, ρ k ∈ Set.Icc Ri Ro := fun k ↦ by
    simp only [ρ, torsionNodeRadius_apply]; split_ifs
    exacts [⟨le_rfl, hR⟩, ⟨le_max_left _ _, max_le hR (min_le_left _ _)⟩, ⟨hR, le_rfl⟩]
  have hclip_gt : ∀ {x}, Ri < torsionClippedRadius Ri Ro x → torsionClippedRadius Ri Ro x ≤ x :=
    fun {x} hx ↦ by simp only [torsionClippedRadius_apply] at hx ⊢; exact (max_eq_right
      ((lt_max_iff.mp hx).resolve_left (lt_irrefl Ri)).le).trans_le (min_le_right _ _)
  have hclip_lt : ∀ {x}, torsionClippedRadius Ri Ro x < Ro → x ≤ torsionClippedRadius Ri Ro x :=
    fun {x} hx ↦ by simp only [torsionClippedRadius_apply] at hx ⊢; exact (min_eq_right
      ((min_lt_iff.mp ((le_max_right Ri _).trans_lt hx)).resolve_left
        (lt_irrefl Ro)).le).symm.le.trans (le_max_right _ _)
  have hsub : Finset.univ.filter (fun i : Fin N ↦ torsionActivationRadius G κ Y H i < r) =
      torsionActivePrefix N j.1 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_torsionActivePrefix_iff]
    constructor
    · intro hi; by_contra hji
      have hij : j.1 ≤ i.1 := not_lt.mp hji; let jf : Fin N := ⟨j.1, lt_of_le_of_lt hij i.2⟩
      have hρ_eq : ρ (j.1 + 1) = torsionClippedRadius Ri Ro (torsionActivationRadius G κ Y H jf) :=
        torsionNodeRadius_of_pos_le Ri Ro G κ Y H (by omega) jf.2
      have hρ_le_r := hρ_eq ▸ hclip_gt (hρ_eq ▸ (hρ_mem j.1).1.trans_lt (hr1.trans hr2))
      linarith [(strictMono_torsionActivationRadius hG hκ hH hY).monotone (Fin.le_def.mpr hij :
        jf ≤ i)]
    · intro hij; have hj0 : 0 < j.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hij
      let jp : Fin N := ⟨j.1 - 1, by omega⟩
      have hρ_eq : ρ j.1 = torsionClippedRadius Ri Ro (torsionActivationRadius G κ Y H jp) :=
        torsionNodeRadius_of_pos_le Ri Ro G κ Y H hj0.ne' (Nat.le_of_lt_succ j.2)
      have hr_le_ρ := hρ_eq ▸ hclip_lt (hρ_eq ▸ (hr1.trans hr2).trans_le (hρ_mem (j.1 + 1)).2)
      exact ((strictMono_torsionActivationRadius hG hκ hH hY).monotone
        (Fin.le_def.mpr (by dsimp [jp]; omega))).trans hr_le_ρ |>.trans_lt hr1
  rw [torsionActiveCount_apply, hsub]
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ j.2) with hjN | hjlt
  · simp [hjN, torsionActivePrefix_def]
  · rw [show torsionActivePrefix N j.1 = Finset.Iio ⟨j.1, hjlt⟩ from by ext i; simp [Fin.lt_def],
      Fin.card_Iio]

/-- Torque integral of `torsionProfileStress` on `[Ri, Ro]` equals `torsionClosedTorque`. -/
theorem torsionTorqueIntegral_profile_eq_closedTorque {N : ℕ} {Ri Ro G κ : ℝ} {Y H : Fin N → ℝ}
    (hR : Ri ≤ Ro) (hG : 0 < G) (hκ : 0 < κ) (hH : ∀ a, 0 < H a) (hY : StrictMono Y) :
    torsionTorqueIntegral Ri Ro (torsionProfileStress G κ Y H) =
      torsionClosedTorque Ri Ro G κ Y H := by
  let ρ := torsionNodeRadius Ri Ro G κ Y H
  have hseg : ∀ j : Fin (N + 1),
      IntervalIntegrable (fun r ↦ r ^ 2 * torsionProfileStress G κ Y H r) volume
          (ρ j.1) (ρ (j.1 + 1)) ∧ (∫ r in ρ j.1..ρ (j.1 + 1), r ^ 2 *
          torsionProfileStress G κ Y H r) = (G / (1 + G * torsionCompliancePrefix H j.1) * κ / 4) *
          (ρ (j.1 + 1) ^ 4 - ρ j.1 ^ 4) + (G * torsionThresholdPrefix Y H j.1 / (1 + G *
          torsionCompliancePrefix H j.1) / 3) * (ρ (j.1 + 1) ^ 3 - ρ j.1 ^ 3) := by
    intro j; let a := G / (1 + G * torsionCompliancePrefix H j.1)
    let b := G * torsionThresholdPrefix Y H j.1 / (1 + G * torsionCompliancePrefix H j.1)
    rcases eq_or_lt_of_le (monotone_torsionNodeRadius hR hG hκ hH hY (Nat.le_of_lt_succ j.2))
      with heq | hlt
    · change ρ j.1 = ρ (j.1 + 1) at heq; rw [heq]; simp
    · have hae : ∀ᵐ r ∂volume, r ∈ Set.uIoc (ρ j.1) (ρ (j.1 + 1)) →
          r ^ 2 * torsionProfileStress G κ Y H r = r ^ 2 * (a * κ * r + b) := by
        filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ r ∂volume, r ≠ ρ (j.1 + 1))] with r hne hr
        rw [Set.uIoc_of_le hlt.le] at hr
        rw [torsionProfileStress_apply, torsionActiveCount_eq_on_Ioo hR hG hκ hH hY j hr.1
          (lt_of_le_of_ne hr.2 hne), show torsionActiveStress G κ Y H j.1 r = a * κ * r + b from
          by simp only [torsionActiveStress_apply, a, b]; ring]
      have hpoly : IntervalIntegrable (fun r ↦ r ^ 2 * (a * κ * r + b)) volume
          (ρ j.1) (ρ (j.1 + 1)) := ((continuous_id.pow 2).mul
        ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable _ _
      have hprof : IntervalIntegrable (fun r ↦ r ^ 2 * torsionProfileStress G κ Y H r) volume
          (ρ j.1) (ρ (j.1 + 1)) := intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp
        hpoly).congr_fun_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (hae.mono fun r h1 h2 ↦ (h1 h2).symm)))
      have hderiv : ∀ r ∈ Set.uIcc (ρ j.1) (ρ (j.1 + 1)), HasDerivAt
          (fun t ↦ (a * κ / 4) * t ^ 4 + (b / 3) * t ^ 3) (r ^ 2 * (a * κ * r + b)) r := by
        intro r _; convert ((hasDerivAt_pow 4 r).const_mul (a * κ / 4)).add
          ((hasDerivAt_pow 3 r).const_mul (b / 3)) using 1; ring
      refine ⟨hprof, ?_⟩
      rw [intervalIntegral.integral_congr_ae hae,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hpoly]; ring
  have hsum_int : ∑ j ∈ Finset.range (N + 1), ∫ r in ρ j..ρ (j + 1), r ^ 2 *
      torsionProfileStress G κ Y H r = ∫ r in Ri..Ro, r ^ 2 * torsionProfileStress G κ Y H r := by
    simpa [ρ, torsionNodeRadius_last, show ρ 0 = Ri by simp [ρ, torsionNodeRadius_apply]] using
      intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ (hseg ⟨k, hk⟩).1
  rw [torsionTorqueIntegral_apply, torsionClosedTorque_apply, ← hsum_int,
    ← Fin.sum_univ_eq_sum_range]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ (hseg j).2

/-- Area-averaged activity of a constant profile equals that constant. -/
theorem torsionAverageActivity_const {Ri Ro c : ℝ} (hRi : 0 ≤ Ri) (hR : Ri < Ro) :
    torsionAverageActivity Ri Ro (fun _ ↦ c) = c := by
  have hderiv : ∀ r ∈ Set.uIcc Ri Ro, HasDerivAt (fun t ↦ (c / 2) * t ^ 2) (c * r) r := by
    intro r _; convert (hasDerivAt_pow 2 r).const_mul (c / 2) using 1; ring
  rw [torsionAverageActivity_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul continuous_id).intervalIntegrable Ri Ro)]
  have hne : Ro ^ 2 - Ri ^ 2 ≠ 0 := by nlinarith
  field_simp

private theorem three_mech_prefixes :
    let Y : Fin 3 → ℝ := ![60, 82.5, 94.5]; let H : Fin 3 → ℝ := ![10000, 5000, 1000]
    torsionCompliancePrefix H 0 = 0 ∧ torsionCompliancePrefix H 1 = 1 / 10000 ∧
    torsionCompliancePrefix H 2 = 3 / 10000 ∧ torsionCompliancePrefix H 3 = 13 / 10000 ∧
    torsionThresholdPrefix Y H 0 = 0 ∧ torsionThresholdPrefix Y H 1 = 60 / 10000 ∧
    torsionThresholdPrefix Y H 2 = 225 / 10000 ∧ torsionThresholdPrefix Y H 3 = 117 / 1000 := by
  intro Y H
  have hp0 : torsionActivePrefix 3 0 = ∅ := by decide
  have hp1 : torsionActivePrefix 3 1 = {0} := by decide
  have hp2 : torsionActivePrefix 3 2 = {0, 1} := by decide
  have hp3 : torsionActivePrefix 3 3 = Finset.univ := by decide
  refine ⟨by simp [hp0], by simp [hp1, H], by simp [hp2, H]; norm_num,
    by simp [hp3, Fin.sum_univ_three, H]; norm_num, by simp [hp0], by simp [hp1, Y, H],
    by simp [hp2, Y, H]; norm_num, by simp [hp3, Fin.sum_univ_three, Y, H]; norm_num⟩

/-- Concrete 3-mechanism activation radii ($r_0 = 4, r_1 = 10, r_2 = 18$) and closed-form torque
at $\kappa = 0.0005$ for the analytical torsion benchmark. -/
theorem torsion_three_mechanism_radii :
    let Y : Fin 3 → ℝ := ![60, 82.5, 94.5]; let H : Fin 3 → ℝ := ![10000, 5000, 1000]
    torsionActivationRadius 30000 0.0005 Y H 0 = 4 ∧
      torsionActivationRadius 30000 0.0005 Y H 1 = 10 ∧
      torsionActivationRadius 30000 0.0005 Y H 2 = 18 := by
  intro Y H; dsimp only [Y, H]
  rcases three_mech_prefixes with ⟨hS0, hS1, hS2, _, hB0, hB1, hB2, _⟩
  simp only [torsionActivationRadius_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    hS0, hS1, hS2, hB0, hB1, hB2]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

theorem torsion_three_mechanism_closedTorque :
    let Y : Fin 3 → ℝ := ![60, 82.5, 94.5]; let H : Fin 3 → ℝ := ![10000, 5000, 1000]
    torsionClosedTorque 5 20 30000 0.0005 Y H = (3757161 / 8 : ℝ) * Real.pi := by
  intro Y H; rcases three_mech_prefixes with ⟨hS0, hS1, hS2, hS3, hB0, hB1, hB2, hB3⟩
  have hr := torsion_three_mechanism_radii; dsimp only at hr
  have hρ0 : torsionNodeRadius 5 20 30000 0.0005 Y H 0 = 5 := by simp
  have hρ4 : torsionNodeRadius 5 20 30000 0.0005 Y H 4 = 20 := torsionNodeRadius_last _ _ _ _ _ _
  have hρ123 : torsionNodeRadius 5 20 30000 0.0005 Y H 1 = 5 ∧ torsionNodeRadius 5 20 30000
      0.0005 Y H 2 = 10 ∧ torsionNodeRadius 5 20 30000 0.0005 Y H 3 = 18 := by
    rw [torsionNodeRadius_of_pos_le _ _ _ _ _ _ (by decide) (by decide),
      torsionNodeRadius_of_pos_le _ _ _ _ _ _ (by decide) (by decide),
      torsionNodeRadius_of_pos_le _ _ _ _ _ _ (by decide) (by decide)]
    dsimp only [Y, H] at *
    rw [show (⟨1 - 1, _⟩ : Fin 3) = 0 from rfl, hr.1, show (⟨2 - 1, _⟩ : Fin 3) = 1 from rfl,
      hr.2.1, show (⟨3 - 1, _⟩ : Fin 3) = 2 from rfl, hr.2.2]
    norm_num [torsionClippedRadius_apply]
  dsimp only [Y, H] at *; rw [torsionClosedTorque_apply, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl,
    hρ0, hρ123.1, hρ123.2.1, hρ123.2.2, hρ4, hS0, hS1, hS2, hS3, hB0, hB1, hB2, hB3]
  norm_num; ring

/-! ### 2. Non-Uniform Bar with Kinematic Hardening -/

/-- Local energy density
$\frac{1}{2} E(u' - p)^2 + \sigma_0 p + \frac{1}{2} H p^2 + \frac{1}{2} C p^2$. -/
noncomputable def taperedBarDensity (E σ₀ H C u' p : ℝ) : ℝ :=
  (1 / 2 : ℝ) * E * (u' - p) ^ 2 + σ₀ * p + (1 / 2 : ℝ) * H * p ^ 2 + (1 / 2 : ℝ) * C * p ^ 2
theorem taperedBarDensity_def (E σ₀ H C : ℝ) : taperedBarDensity E σ₀ H C = fun u' p ↦
    (1 / 2 : ℝ) * E * (u' - p) ^ 2 + σ₀ * p + (1 / 2 : ℝ) * H * p ^ 2 +
      (1 / 2 : ℝ) * C * p ^ 2 := by rfl
@[simp, grind =] theorem taperedBarDensity_apply (E σ₀ H C u' p : ℝ) :
    taperedBarDensity E σ₀ H C u' p = (1 / 2 : ℝ) * E * (u' - p) ^ 2 + σ₀ * p +
      (1 / 2 : ℝ) * H * p ^ 2 + (1 / 2 : ℝ) * C * p ^ 2 := by rfl

/-- Total generating functional $\Pi_N[u, p] = \int_0^L A(x) \psi(u'(x), p(x))\,\mathrm{d}x -
N u(L)$ for a tapered bar under end load $N$. -/
noncomputable def taperedBarFunctional (L : ℝ) (A : ℝ → ℝ) (E σ₀ H C N : ℝ) (u p : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..L, A x * taperedBarDensity E σ₀ H C (deriv u x) (p x)) - N * u L
theorem taperedBarFunctional_def (L : ℝ) (A : ℝ → ℝ) (E σ₀ H C N : ℝ) :
    taperedBarFunctional L A E σ₀ H C N = fun u p ↦ (∫ x in (0 : ℝ)..L,
      A x * taperedBarDensity E σ₀ H C (deriv u x) (p x)) - N * u L := by rfl
@[simp, grind =] theorem taperedBarFunctional_apply (L : ℝ) (A : ℝ → ℝ) (E σ₀ H C N : ℝ)
    (u p : ℝ → ℝ) : taperedBarFunctional L A E σ₀ H C N u p = (∫ x in (0 : ℝ)..L,
      A x * taperedBarDensity E σ₀ H C (deriv u x) (p x)) - N * u L := by rfl

/-- Reduced directional driving force $F = \sigma - C p - (\sigma_0 + H p)$ in the tapered bar. -/
def taperedBarForce (σ σ₀ C H p : ℝ) : ℝ := σ - C * p - (σ₀ + H * p)
theorem taperedBarForce_def :
    taperedBarForce = fun σ σ₀ C H p ↦ σ - C * p - (σ₀ + H * p) := by rfl
@[simp, grind =] theorem taperedBarForce_apply (σ σ₀ C H p : ℝ) :
    taperedBarForce σ σ₀ C H p = σ - C * p - (σ₀ + H * p) := by rfl

/-- Axial stress field $\sigma_N(x) = N / A(x)$. -/
noncomputable def taperedBarStress (N : ℝ) (A : ℝ → ℝ) (x : ℝ) : ℝ := N / A x
theorem taperedBarStress_def (N : ℝ) (A : ℝ → ℝ) : taperedBarStress N A = fun x ↦ N / A x := by rfl
@[simp, grind =] theorem taperedBarStress_apply (N : ℝ) (A : ℝ → ℝ) (x : ℝ) :
    taperedBarStress N A x = N / A x := by rfl

/-- Closed-form plastic strain $p_N(x) = \max((\sigma_N(x) - \sigma_0) / (C + H), 0)$. -/
noncomputable def taperedBarPlasticStrain (N σ₀ C H : ℝ) (A : ℝ → ℝ) (x : ℝ) : ℝ :=
  max ((taperedBarStress N A x - σ₀) / (C + H)) 0
theorem taperedBarPlasticStrain_def (N σ₀ C H : ℝ) (A : ℝ → ℝ) :
    taperedBarPlasticStrain N σ₀ C H A = fun x ↦
      max ((taperedBarStress N A x - σ₀) / (C + H)) 0 := by rfl
@[simp, grind =] theorem taperedBarPlasticStrain_apply (N σ₀ C H : ℝ) (A : ℝ → ℝ) (x : ℝ) :
    taperedBarPlasticStrain N σ₀ C H A x =
      max ((taperedBarStress N A x - σ₀) / (C + H)) 0 := by rfl

/-- Kinematic backstress field $X_N(x) = C p_N(x)$. -/
noncomputable def taperedBarBackstress (N σ₀ C H : ℝ) (A : ℝ → ℝ) (x : ℝ) : ℝ :=
  C * taperedBarPlasticStrain N σ₀ C H A x
theorem taperedBarBackstress_def (N σ₀ C H : ℝ) (A : ℝ → ℝ) :
    taperedBarBackstress N σ₀ C H A = fun x ↦ C * taperedBarPlasticStrain N σ₀ C H A x := by rfl
@[simp, grind =] theorem taperedBarBackstress_apply (N σ₀ C H : ℝ) (A : ℝ → ℝ) (x : ℝ) :
    taperedBarBackstress N σ₀ C H A x = C * taperedBarPlasticStrain N σ₀ C H A x := by rfl

/-- Total end elongation $U(N) = \int_0^L (\sigma_N(x) / E + p_N(x))\,\mathrm{d}x$. -/
noncomputable def taperedBarElongation (L E N σ₀ C H : ℝ) (A : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (taperedBarStress N A x / E + taperedBarPlasticStrain N σ₀ C H A x)
theorem taperedBarElongation_def (L E N σ₀ C H : ℝ) : taperedBarElongation L E N σ₀ C H = fun A ↦
    ∫ x in (0 : ℝ)..L, (taperedBarStress N A x / E + taperedBarPlasticStrain N σ₀ C H A x) := by
  rfl
@[simp, grind =] theorem taperedBarElongation_apply (L E N σ₀ C H : ℝ) (A : ℝ → ℝ) :
    taperedBarElongation L E N σ₀ C H A = ∫ x in (0 : ℝ)..L,
      (taperedBarStress N A x / E + taperedBarPlasticStrain N σ₀ C H A x) := by rfl

/-- Axial displacement field $u_N(x) = \int_0^x (\sigma_N(s) / E + p_N(s))\,\mathrm{d}s$. -/
noncomputable def taperedBarDisplacement (E N σ₀ C H : ℝ) (A : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, (taperedBarStress N A s / E + taperedBarPlasticStrain N σ₀ C H A s)
theorem taperedBarDisplacement_def (E N σ₀ C H : ℝ) (A : ℝ → ℝ) :
    taperedBarDisplacement E N σ₀ C H A = fun x ↦ ∫ s in (0 : ℝ)..x,
      (taperedBarStress N A s / E + taperedBarPlasticStrain N σ₀ C H A s) := by rfl
@[simp, grind =] theorem taperedBarDisplacement_apply (E N σ₀ C H : ℝ) (A : ℝ → ℝ) (x : ℝ) :
    taperedBarDisplacement E N σ₀ C H A x = ∫ s in (0 : ℝ)..x,
      (taperedBarStress N A s / E + taperedBarPlasticStrain N σ₀ C H A s) := by rfl

/-- Concrete Gaussian-tapered cross-sectional area profile
$A(x) = 1 - 0.42 \exp(-((x - 0.5) / 0.16)^2)$. -/
noncomputable def gaussianBarArea (x : ℝ) : ℝ :=
  1 - 0.42 * Real.exp (-((x - 0.5) / 0.16) ^ 2)
theorem gaussianBarArea_def :
    gaussianBarArea = fun x ↦ 1 - 0.42 * Real.exp (-((x - 0.5) / 0.16) ^ 2) := by rfl
@[simp, grind =] theorem gaussianBarArea_apply (x : ℝ) :
    gaussianBarArea x = 1 - 0.42 * Real.exp (-((x - 0.5) / 0.16) ^ 2) := by rfl

/-! #### 2a. First Variation, Equilibrium Integration by Parts, and KKT Solution -/

/-- Pointwise directional derivative of `taperedBarDensity` at $(u', p)$ along
$(\delta u', \delta p)$. -/
theorem hasDerivAt_taperedBarDensity (E σ₀ H C u' p δu' δp s : ℝ) :
    HasDerivAt (fun t ↦ taperedBarDensity E σ₀ H C (u' + t * δu') (p + t * δp))
      (E * ((u' + s * δu') - (p + s * δp)) * δu' -
        taperedBarForce (E * ((u' + s * δu') - (p + s * δp))) σ₀ C H (p + s * δp) * δp) s := by
  have hu' := hasDerivAt_affine u' δu' s; have hp := hasDerivAt_affine p δp s
  have hd := (((hasDerivAt_sq' (hu'.fun_sub hp)).const_mul ((1 / 2 : ℝ) * E)).fun_add
    (hp.const_mul σ₀)).fun_add ((hasDerivAt_sq' hp).const_mul ((1 / 2 : ℝ) * H)) |>.fun_add
      ((hasDerivAt_sq' hp).const_mul ((1 / 2 : ℝ) * C))
  simpa only [taperedBarDensity_apply] using
    (by convert hd using 1; simp only [taperedBarForce_apply]; ring)

/-- First variation of `taperedBarFunctional` along $(\delta u, \delta p)$. -/
theorem hasDerivAt_taperedBarFunctional {L E σ₀ H C N : ℝ} {A u δu p δp : ℝ → ℝ}
    (hL : 0 ≤ L) (hA : ContinuousOn A (Set.Icc 0 L))
    (hu : ∀ x ∈ Set.Icc 0 L, DifferentiableAt ℝ u x)
    (hδu : ∀ x ∈ Set.Icc 0 L, DifferentiableAt ℝ δu x)
    (hdu : ContinuousOn (deriv u) (Set.Icc 0 L))
    (hdδu : ContinuousOn (deriv δu) (Set.Icc 0 L))
    (hp : ContinuousOn p (Set.Icc 0 L)) (hδp : ContinuousOn δp (Set.Icc 0 L)) :
    HasDerivAt (fun s ↦ taperedBarFunctional L A E σ₀ H C N (fun x ↦ u x + s * δu x)
        (fun x ↦ p x + s * δp x))
      ((∫ x in (0 : ℝ)..L, A x * (E * (deriv u x - p x)) * deriv δu x) - N * δu L -
        ∫ x in (0 : ℝ)..L,
          A x * taperedBarForce (E * (deriv u x - p x)) σ₀ C H (p x) * δp x) 0 := by
  let c₀ : ℝ → ℝ := fun x ↦ A x * taperedBarDensity E σ₀ H C (deriv u x) (p x)
  let t₁ : ℝ → ℝ := fun x ↦ A x * (E * (deriv u x - p x)) * deriv δu x
  let t₂ : ℝ → ℝ := fun x ↦ A x * taperedBarForce (E * (deriv u x - p x)) σ₀ C H (p x) * δp x
  let c₂ : ℝ → ℝ := fun x ↦ A x * ((1 / 2 : ℝ) * E * (deriv δu x - δp x) ^ 2 +
    (1 / 2 : ℝ) * H * δp x ^ 2 + (1 / 2 : ℝ) * C * δp x ^ 2)
  have hI : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 L) → IntervalIntegrable f volume 0 L :=
    fun f hf ↦ (Set.uIcc_of_le hL ▸ hf).intervalIntegrable
  have hc₀ := hI c₀ (by simp only [c₀, taperedBarDensity_apply]; fun_prop)
  have ht₁ := hI t₁ (by dsimp only [t₁]; fun_prop)
  have ht₂ := hI t₂ (by simp only [t₂, taperedBarForce_apply]; fun_prop)
  have hc₂ := hI c₂ (by dsimp only [c₂]; fun_prop)
  have hpoly : ∀ s, taperedBarFunctional L A E σ₀ H C N (fun x ↦ u x + s * δu x)
      (fun x ↦ p x + s * δp x) = ((∫ x in (0 : ℝ)..L, c₀ x) - N * u L) +
      s * ((∫ x in (0 : ℝ)..L, t₁ x) - N * δu L - ∫ x in (0 : ℝ)..L, t₂ x) +
      s ^ 2 * (∫ x in (0 : ℝ)..L, c₂ x) := fun s ↦ by
    have hcongr : ∀ x ∈ Set.uIcc 0 L, A x * taperedBarDensity E σ₀ H C (deriv (fun y ↦ u y + s *
        δu y) x) (p x + s * δp x) = c₀ x + (s * (t₁ x - t₂ x) + s ^ 2 * c₂ x) := fun x hx ↦ by
      have hx' := Set.uIcc_of_le hL ▸ hx
      have hd : deriv (fun y ↦ u y + s * δu y) x = deriv u x + s * deriv δu x :=
        ((hu x hx').hasDerivAt.add ((hδu x hx').hasDerivAt.const_mul s)).deriv
      simp only [hd, c₀, t₁, t₂, c₂, taperedBarDensity_apply, taperedBarForce_apply]; ring
    rw [taperedBarFunctional_apply, intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add hc₀ ((ht₁.sub ht₂).const_mul s |>.add (hc₂.const_mul (s ^ 2))),
      intervalIntegral.integral_add ((ht₁.sub ht₂).const_mul s) (hc₂.const_mul (s ^ 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ht₁ ht₂]; ring
  simp_rw [hpoly]
  have hd1 := hasDerivAt_affine ((∫ x in (0 : ℝ)..L, c₀ x) - N * u L)
    ((∫ x in (0 : ℝ)..L, t₁ x) - N * δu L - ∫ x in (0 : ℝ)..L, t₂ x) 0
  have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * (∫ x in (0 : ℝ)..L, c₂ x)) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ x in (0 : ℝ)..L, c₂ x)
  simpa [t₁, t₂] using hd1.fun_add hd2

/-- Constancy of axial force $A(x)\sigma(x) = N$ on $[0, L]$ and equilibrium integration by
parts. -/
theorem taperedBar_const_axial_force {L N : ℝ} {A σ : ℝ → ℝ} (hL : 0 ≤ L)
    (hA : ∀ x ∈ Set.Icc 0 L, DifferentiableAt ℝ A x)
    (hσ : ∀ x ∈ Set.Icc 0 L, DifferentiableAt ℝ σ x)
    (hderiv : ∀ x ∈ Set.Icc 0 L, deriv (fun y ↦ A y * σ y) x = 0) (hbc : A L * σ L = N) :
    ∀ x ∈ Set.Icc 0 L, A x * σ x = N ∧ (A x ≠ 0 → σ x = taperedBarStress N A x) := by
  intro x hx; have hconst : A x * σ x = N := by
    rcases eq_or_lt_of_le hx.2 with rfl | hxL
    · exact hbc
    · have hd : ∀ y ∈ Set.Icc x L, DifferentiableAt ℝ (fun z ↦ A z * σ z) y := fun y hy ↦
        (hA y ⟨hx.1.trans hy.1, hy.2⟩).mul (hσ y ⟨hx.1.trans hy.1, hy.2⟩)
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun z ↦ A z * σ z) (fun _ ↦ 0) hxL
        (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt) fun y hy ↦ by
          simpa [hderiv y ⟨hx.1.trans hy.1.le, hy.2.le⟩] using
            (hd y ⟨hy.1.le, hy.2.le⟩).hasDerivAt
      linarith [(div_eq_zero_iff.mp hslope.symm).resolve_right (sub_pos.mpr hxL).ne']
  exact ⟨hconst, fun hAx ↦ by rw [taperedBarStress_apply, ← hconst, mul_div_cancel_left₀ _ hAx]⟩

theorem taperedBar_equilibrium_ibp {L N : ℝ} {A σ δu : ℝ → ℝ} (hL : 0 < L)
    (hA : ∀ x ∈ Set.Icc 0 L, DifferentiableAt ℝ A x)
    (hσ : ∀ x ∈ Set.Icc 0 L, DifferentiableAt ℝ σ x)
    (hderiv : ∀ x ∈ Set.Icc 0 L, deriv (fun y ↦ A y * σ y) x = 0)
    (hbc : A L * σ L = N) (hδu : ∀ x ∈ Set.Icc 0 L, DifferentiableAt ℝ δu x)
    (hδu0 : δu 0 = 0) (hδu_int : IntervalIntegrable (deriv δu) volume 0 L) :
    (∫ x in (0 : ℝ)..L, A x * σ x * deriv δu x) - N * δu L = 0 := by
  have hconst := taperedBar_const_axial_force hL.le hA hσ hderiv hbc
  have hftc : ∫ x in (0 : ℝ)..L, deriv δu x = δu L - δu 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ (hδu x (Set.uIcc_of_le hL.le ▸ hx)).hasDerivAt) hδu_int
  rw [intervalIntegral.integral_congr fun x hx ↦ by rw [(hconst x (Set.uIcc_of_le hL.le ▸ hx)).1],
    intervalIntegral.integral_const_mul, hftc, hδu0, sub_zero, sub_self]

/-- The explicit plastic strain $p_N(x)$ satisfies the scalar KKT conditions for $F_N(x)$ and
is their unique solution for $C + H > 0$. -/
theorem isScalarKKT_taperedBarPlasticStrain {N σ₀ C H : ℝ} {A : ℝ → ℝ} (hCH : 0 < C + H)
    (x : ℝ) : let p := taperedBarPlasticStrain N σ₀ C H A x
    IsScalarKKT (taperedBarForce (taperedBarStress N A x) σ₀ C H p) p p 1 := by
  intro p; rw [isScalarKKT_iff]
  rcases le_or_gt ((taperedBarStress N A x - σ₀) / (C + H)) 0 with hle | hgt
  · have hp0 : p = 0 := max_eq_right hle
    have hnum := mul_nonpos_of_nonpos_of_nonneg hle hCH.le; rw [div_mul_cancel₀ _ hCH.ne'] at hnum
    refine ⟨?_, by simp [hp0], by simp [hp0], by simp [hp0]⟩
    simp only [taperedBarForce_apply, hp0, mul_zero, sub_zero, add_zero]; linarith
  · have hp_pos : p = (taperedBarStress N A x - σ₀) / (C + H) := max_eq_left hgt.le
    have hF0 : taperedBarForce (taperedBarStress N A x) σ₀ C H p = 0 := by
      simp only [taperedBarForce_apply, hp_pos]; have hne := hCH.ne'; field_simp; ring
    refine ⟨hF0.le, hp_pos ▸ hgt.le, by rw [hF0, zero_mul], by simp⟩

theorem taperedBarPlasticStrain_unique {N σ₀ C H p x : ℝ} {A : ℝ → ℝ} (hCH : 0 < C + H)
    (hKKT : IsScalarKKT (taperedBarForce (taperedBarStress N A x) σ₀ C H p) p p 1) :
    p = taperedBarPlasticStrain N σ₀ C H A x := by
  rw [isScalarKKT_iff] at hKKT; rcases hKKT with ⟨hF, hp, hcomp, _⟩
  simp only [taperedBarForce_apply] at hF hcomp
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp only [mul_zero, sub_zero, add_zero] at hF
    rw [taperedBarPlasticStrain_apply, max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith)
      hCH.le)]
  · have hF0 := (mul_eq_zero.mp hcomp).resolve_right hp_pos.ne'
    have hpeq : p = (taperedBarStress N A x - σ₀) / (C + H) := by
      have hne := hCH.ne'; field_simp; linarith
    rw [taperedBarPlasticStrain_apply, ← hpeq, max_eq_left hp_pos.le]

/-- Active plastic zone equivalence $p_N(x) > 0 \iff A(x) < N / \sigma_0$. -/
theorem taperedBarPlasticStrain_pos_iff {N σ₀ C H : ℝ} {A : ℝ → ℝ} {x : ℝ}
    (hσ₀ : 0 < σ₀) (hA : 0 < A x) (hCH : 0 < C + H) :
    0 < taperedBarPlasticStrain N σ₀ C H A x ↔ A x < N / σ₀ := by
  simp only [taperedBarPlasticStrain_apply, lt_max_iff, lt_self_iff_false, or_false,
    taperedBarStress_apply, div_pos_iff]; constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · rw [sub_pos, lt_div_iff₀ hA] at h1; exact (lt_div_iff₀ hσ₀).mpr (by linarith)
    · linarith
  · intro hlt; left; refine ⟨?_, hCH⟩; rw [sub_pos, lt_div_iff₀ hA]
    linarith [(lt_div_iff₀ hσ₀).mp hlt]

/-- End conditions and constitutive recovery for `taperedBarDisplacement`. -/
theorem taperedBarDisplacement_zero (E N σ₀ C H : ℝ) (A : ℝ → ℝ) :
    taperedBarDisplacement E N σ₀ C H A 0 = 0 := by simp [taperedBarDisplacement_apply]

theorem taperedBarDisplacement_end (L E N σ₀ C H : ℝ) (A : ℝ → ℝ) :
    taperedBarDisplacement E N σ₀ C H A L = taperedBarElongation L E N σ₀ C H A := by rfl

theorem hasDerivAt_taperedBarDisplacement {E N σ₀ C H : ℝ} {A : ℝ → ℝ}
    (hE : 0 < E) (hA_cont : Continuous A) (hA_pos : ∀ x, 0 < A x) (x : ℝ) :
    HasDerivAt (taperedBarDisplacement E N σ₀ C H A)
      (taperedBarStress N A x / E + taperedBarPlasticStrain N σ₀ C H A x) x ∧
      E * (deriv (taperedBarDisplacement E N σ₀ C H A) x -
        taperedBarPlasticStrain N σ₀ C H A x) = taperedBarStress N A x := by
  let f : ℝ → ℝ := fun s ↦ taperedBarStress N A s / E + taperedBarPlasticStrain N σ₀ C H A s
  have hσ : Continuous (taperedBarStress N A) := continuous_const.div hA_cont fun y ↦ (hA_pos y).ne'
  have hf_cont : Continuous f :=
    (hσ.div_const E).add (((hσ.sub continuous_const).div_const (C + H)).max continuous_const)
  have hd : HasDerivAt (taperedBarDisplacement E N σ₀ C H A) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 x)
      hf_cont.stronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt
  refine ⟨hd, ?_⟩; rw [hd.deriv]; have hEne := hE.ne'; dsimp only [f]; field_simp; ring

/-- Continuity, strict positivity, midspan activation, and end-elasticity of the Gaussian
tapered-bar benchmark. -/
theorem continuous_gaussianBarArea : Continuous gaussianBarArea := by
  have h : Continuous fun x : ℝ ↦ 1 - 0.42 * Real.exp (-((x - 0.5) / 0.16) ^ 2) := by fun_prop
  simpa [gaussianBarArea_def] using h

theorem gaussianBarArea_pos (x : ℝ) : 0 < gaussianBarArea x := by
  rw [gaussianBarArea_apply]
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg ((x - 0.5) / 0.16)))]

theorem gaussianBarArea_mid_active : gaussianBarArea 0.5 < (230 : ℝ) / 250 ∧
    0 < taperedBarPlasticStrain 230 250 6000 1000 gaussianBarArea 0.5 := by
  have hA : gaussianBarArea 0.5 < (230 : ℝ) / 250 := by
    simp only [gaussianBarArea_apply, sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, neg_zero, Real.exp_zero, mul_one]; norm_num
  exact ⟨hA, (taperedBarPlasticStrain_pos_iff (by norm_num)
    (gaussianBarArea_pos 0.5) (by norm_num)).mpr hA⟩

theorem gaussianBarArea_zero_elastic : (230 : ℝ) / 250 < gaussianBarArea 0 ∧
    taperedBarPlasticStrain 230 250 6000 1000 gaussianBarArea 0 = 0 := by
  have hle : Real.exp (-((0 - 0.5 : ℝ) / 0.16) ^ 2) ≤ 64 / 689 := by
    have h1 : (689 / 64 : ℝ) ≤ Real.exp (((0 - 0.5 : ℝ) / 0.16) ^ 2) := by
      linarith [Real.add_one_le_exp (((0 - 0.5 : ℝ) / 0.16) ^ 2),
        show ((0 - 0.5 : ℝ) / 0.16) ^ 2 + 1 = 689 / 64 by norm_num]
    rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) h1).trans (by norm_num)
  have hA : (230 : ℝ) / 250 < gaussianBarArea 0 := by rw [gaussianBarArea_apply]; linarith
  have hp_le : (taperedBarStress 230 gaussianBarArea 0 - 250) / (6000 + 1000 : ℝ) ≤ 0 := by
    have hσ : taperedBarStress 230 gaussianBarArea 0 < 250 := by
      rw [taperedBarStress_apply, div_lt_iff₀ (gaussianBarArea_pos 0)]; linarith
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
  exact ⟨hA, by rw [taperedBarPlasticStrain_apply, max_eq_right hp_le]⟩

end Papers.arxiv_2608_25991
