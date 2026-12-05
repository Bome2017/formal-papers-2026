module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, David J. B. Lloyd,
   Daniel J. Ratliff, Patrick Sprenger, "Heteroclinic connections between finite-amplitude
   periodic orbits emerging from a codimension two singularity", arXiv:2602.05680,
   https://arxiv.org/abs/2602.05680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarHamiltonian.Heteroclinic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Heteroclinic Connections via the Unfolded Normal Form

Formalization of the unfolded normal-form theory for heteroclinic connections between conjugate
periodic orbits near a codimension-two singularity in `arXiv:2602.05680`, proven under standard
Lean axioms: unfolded normal-form ODEs and Hamiltonian conservation, conjugate periodic-orbit
roots and hyperbolicity, Case-1 disproofs of the literal half-factor ansatz and tanh rate,
sharp repaired tanh heteroclinic solutions, phase modulation integral and ratio bounds, bridge
to `ODE.heteroclinicSol`, and a concrete non-vacuous parameter witness.
-/

public section

namespace Papers.arxiv_2602_05680

open Filter Set Topology

/-! ### Unfolded normal-form ODEs and Hamiltonian -/

/-- The unfolded third-order normal-form ODE for the local wavenumber perturbation. -/
noncomputable def unfoldedThirdOrderODE (𝒦 Akkk α β : ℝ) (q : ℝ → ℝ) (X : ℝ) : ℝ :=
  𝒦 * iteratedDeriv 3 q X + (1 / 2) * Akkk * q X ^ 2 * deriv q X +
    α * deriv q X + β * q X * deriv q X
theorem unfoldedThirdOrderODE_def (𝒦 Akkk α β : ℝ) (q : ℝ → ℝ) :
    unfoldedThirdOrderODE 𝒦 Akkk α β q = fun X ↦ 𝒦 * iteratedDeriv 3 q X +
      (1 / 2) * Akkk * q X ^ 2 * deriv q X + α * deriv q X + β * q X * deriv q X := by rfl
@[simp] theorem unfoldedThirdOrderODE_apply (𝒦 Akkk α β : ℝ) (q : ℝ → ℝ) (X : ℝ) :
    unfoldedThirdOrderODE 𝒦 Akkk α β q X = 𝒦 * iteratedDeriv 3 q X +
      2⁻¹ * Akkk * q X ^ 2 * deriv q X + α * deriv q X + β * q X * deriv q X := by
  dsimp [unfoldedThirdOrderODE]; norm_num

/-- The integrated second-order unfolded normal-form ODE with action constant `I`. -/
noncomputable def unfoldedSecondOrderODE (𝒦 α β s I : ℝ) (q : ℝ → ℝ) (X : ℝ) : ℝ :=
  𝒦 * iteratedDeriv 2 q X + α * q X + (1 / 2) * β * q X ^ 2 + s * q X ^ 3 + I
theorem unfoldedSecondOrderODE_def (𝒦 α β s I : ℝ) (q : ℝ → ℝ) :
    unfoldedSecondOrderODE 𝒦 α β s I q = fun X ↦ 𝒦 * iteratedDeriv 2 q X + α * q X +
      (1 / 2) * β * q X ^ 2 + s * q X ^ 3 + I := by rfl
@[simp] theorem unfoldedSecondOrderODE_apply (𝒦 α β s I : ℝ) (q : ℝ → ℝ) (X : ℝ) :
    unfoldedSecondOrderODE 𝒦 α β s I q X = 𝒦 * iteratedDeriv 2 q X + α * q X +
      2⁻¹ * β * q X ^ 2 + s * q X ^ 3 + I := by dsimp [unfoldedSecondOrderODE]; norm_num

/-- The quartic potential of the integrated unfolded normal form. -/
noncomputable def unfoldedPotential (I α β s q : ℝ) : ℝ :=
  I * q + (1 / 2) * α * q ^ 2 + (1 / 6) * β * q ^ 3 + (s / 4) * q ^ 4
theorem unfoldedPotential_def (I α β s : ℝ) : unfoldedPotential I α β s = fun q ↦
    I * q + (1 / 2) * α * q ^ 2 + (1 / 6) * β * q ^ 3 + (s / 4) * q ^ 4 := by rfl
@[simp] theorem unfoldedPotential_apply (I α β s q : ℝ) : unfoldedPotential I α β s q =
    I * q + 2⁻¹ * α * q ^ 2 + 6⁻¹ * β * q ^ 3 + s / 4 * q ^ 4 := by
  dsimp [unfoldedPotential]; norm_num

/-- The kinetic-potential Hamiltonian of the integrated unfolded normal form. -/
noncomputable def normalFormHamiltonian (𝒦 I α β s q qX : ℝ) : ℝ :=
  (1 / 2) * 𝒦 * qX ^ 2 + unfoldedPotential I α β s q
theorem normalFormHamiltonian_def (𝒦 I α β s : ℝ) : normalFormHamiltonian 𝒦 I α β s =
    fun q qX ↦ (1 / 2) * 𝒦 * qX ^ 2 + unfoldedPotential I α β s q := by rfl
@[simp] theorem normalFormHamiltonian_apply (𝒦 I α β s q qX : ℝ) :
    normalFormHamiltonian 𝒦 I α β s q qX = 2⁻¹ * 𝒦 * qX ^ 2 +
      (I * q + 2⁻¹ * α * q ^ 2 + 6⁻¹ * β * q ^ 3 + s / 4 * q ^ 4) := by
  dsimp [normalFormHamiltonian, unfoldedPotential]; norm_num

/-- The linearized second-order ODE about a constant state `Q₀`. -/
noncomputable def linearizedNormalFormODE (𝒦 α β s Q₀ : ℝ) (δQ : ℝ → ℝ) (X : ℝ) : ℝ :=
  𝒦 * iteratedDeriv 2 δQ X + (α + β * Q₀ + 3 * s * Q₀ ^ 2) * δQ X
theorem linearizedNormalFormODE_def (𝒦 α β s Q₀ : ℝ) (δQ : ℝ → ℝ) :
    linearizedNormalFormODE 𝒦 α β s Q₀ δQ = fun X ↦
      𝒦 * iteratedDeriv 2 δQ X + (α + β * Q₀ + 3 * s * Q₀ ^ 2) * δQ X := by rfl
@[simp] theorem linearizedNormalFormODE_apply (𝒦 α β s Q₀ : ℝ) (δQ : ℝ → ℝ) (X : ℝ) :
    linearizedNormalFormODE 𝒦 α β s Q₀ δQ X =
      𝒦 * iteratedDeriv 2 δQ X + (α + β * Q₀ + 3 * s * Q₀ ^ 2) * δQ X := by rfl

/-- The first derivative of `unfoldedPotential I α β s` is the cubic equilibrium polynomial. -/
theorem hasDerivAt_unfoldedPotential (I α β s q : ℝ) :
    HasDerivAt (unfoldedPotential I α β s) (I + α * q + (1 / 2) * β * q ^ 2 + s * q ^ 3) q := by
  have h := ((((hasDerivAt_id q).const_mul I).fun_add ((hasDerivAt_pow 2 q).const_mul
    ((1 / 2 : ℝ) * α))).fun_add ((hasDerivAt_pow 3 q).const_mul ((1 / 6 : ℝ) * β))).fun_add
    ((hasDerivAt_pow 4 q).const_mul (s / 4))
  change HasDerivAt (unfoldedPotential I α β s) _ q at h; convert h using 1; norm_num; ring

/-- Explicit formula for the first derivative of `unfoldedPotential`. -/
theorem deriv_unfoldedPotential (I α β s q : ℝ) :
    deriv (unfoldedPotential I α β s) q = I + α * q + (1 / 2) * β * q ^ 2 + s * q ^ 3 :=
  (hasDerivAt_unfoldedPotential I α β s q).deriv

/-- Explicit formula for the second derivative of `unfoldedPotential`. -/
theorem iteratedDeriv_two_unfoldedPotential (I α β s q : ℝ) :
    iteratedDeriv 2 (unfoldedPotential I α β s) q = α + β * q + 3 * s * q ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (unfoldedPotential I α β s) = fun x ↦
    I + α * x + 1 / 2 * β * x ^ 2 + s * x ^ 3 from funext (deriv_unfoldedPotential I α β s)]
  have h := (((hasDerivAt_const q I).fun_add ((hasDerivAt_id q).const_mul α)).fun_add
    ((hasDerivAt_pow 2 q).const_mul ((1 / 2 : ℝ) * β))).fun_add ((hasDerivAt_pow 3 q).const_mul s)
  change HasDerivAt (fun x ↦ I + α * x + 1 / 2 * β * x ^ 2 + s * x ^ 3) _ q at h
  rw [h.deriv]; norm_num; ring

/-- The linearized normal-form ODE coefficient equals `iteratedDeriv 2` of `unfoldedPotential`. -/
theorem linearizedNormalFormODE_eq_iteratedDeriv (𝒦 I α β s Q₀ : ℝ) (δQ : ℝ → ℝ) (X : ℝ) :
    linearizedNormalFormODE 𝒦 α β s Q₀ δQ X = 𝒦 * iteratedDeriv 2 δQ X +
      iteratedDeriv 2 (unfoldedPotential I α β s) Q₀ * δQ X := by
  rw [iteratedDeriv_two_unfoldedPotential]; rfl

/-- Differentiating `normalFormHamiltonian` along `q` yields `q' * unfoldedSecondOrderODE`. -/
theorem hasDerivAt_normalFormHamiltonian (𝒦 I α β s : ℝ) {q : ℝ → ℝ} {X : ℝ}
    (hq : DifferentiableAt ℝ q X) (hq' : DifferentiableAt ℝ (deriv q) X) :
    HasDerivAt (fun x ↦ normalFormHamiltonian 𝒦 I α β s (q x) (deriv q x))
      (deriv q X * unfoldedSecondOrderODE 𝒦 α β s I q X) X := by
  have hqpp : HasDerivAt (deriv q) (iteratedDeriv 2 q X) X := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hq'.hasDerivAt
  have h := ((hqpp.fun_pow 2).const_mul ((1 / 2 : ℝ) * 𝒦)).fun_add
    ((hasDerivAt_unfoldedPotential I α β s (q X)).comp X hq.hasDerivAt)
  change HasDerivAt (fun x ↦ normalFormHamiltonian 𝒦 I α β s (q x) (deriv q x)) _ X at h
  convert h using 1; dsimp [unfoldedSecondOrderODE]; norm_num; ring

/-- Conservation of `normalFormHamiltonian` along solutions of `unfoldedSecondOrderODE`. -/
theorem normalFormHamiltonian_const_of_secondOrderODE (𝒦 I α β s : ℝ) {q : ℝ → ℝ}
    (hq : ∀ x, DifferentiableAt ℝ q x ∧ DifferentiableAt ℝ (deriv q) x)
    (hode : ∀ x, unfoldedSecondOrderODE 𝒦 α β s I q x = 0) (X Y : ℝ) :
    normalFormHamiltonian 𝒦 I α β s (q X) (deriv q X) =
      normalFormHamiltonian 𝒦 I α β s (q Y) (deriv q Y) :=
  is_const_of_deriv_eq_zero (fun x ↦ (hasDerivAt_normalFormHamiltonian 𝒦 I α β s
    (hq x).1 (hq x).2).differentiableAt) (fun x ↦ by
    rw [(hasDerivAt_normalFormHamiltonian 𝒦 I α β s (hq x).1 (hq x).2).deriv, hode x, mul_zero])
    X Y

/-- Differentiating the second-order ODE with `s = Akkk / 6` produces the third-order ODE. -/
theorem hasDerivAt_unfoldedSecondOrderODE (𝒦 Akkk α β I : ℝ) {q : ℝ → ℝ} {X : ℝ}
    (hq : DifferentiableAt ℝ q X) (hq'' : DifferentiableAt ℝ (iteratedDeriv 2 q) X) :
    HasDerivAt (unfoldedSecondOrderODE 𝒦 α β (Akkk / 6) I q)
      (unfoldedThirdOrderODE 𝒦 Akkk α β q X) X := by
  have h0 := hq.hasDerivAt
  have h2 : HasDerivAt (iteratedDeriv 2 q) (iteratedDeriv 3 q X) X := by
    rw [iteratedDeriv_succ (n := 2)]; exact hq''.hasDerivAt
  have h := ((((h2.const_mul 𝒦).fun_add (h0.const_mul α)).fun_add ((h0.fun_pow 2).const_mul
    ((1 / 2 : ℝ) * β))).fun_add ((h0.fun_pow 3).const_mul (Akkk / 6))).fun_add
    (hasDerivAt_const X I)
  change HasDerivAt (unfoldedSecondOrderODE 𝒦 α β (Akkk / 6) I q) _ X at h
  convert h using 1; dsimp [unfoldedThirdOrderODE]; norm_num; ring

/-- Every smooth enough solution of the second-order ODE satisfies the third-order ODE. -/
theorem unfoldedThirdOrderODE_eq_zero_of_secondOrderODE (𝒦 Akkk α β I : ℝ) {q : ℝ → ℝ}
    (hq : ∀ x, DifferentiableAt ℝ q x ∧ DifferentiableAt ℝ (iteratedDeriv 2 q) x)
    (hode : ∀ x, unfoldedSecondOrderODE 𝒦 α β (Akkk / 6) I q x = 0) (X : ℝ) :
    unfoldedThirdOrderODE 𝒦 Akkk α β q X = 0 := by
  have h1 := (hasDerivAt_unfoldedSecondOrderODE 𝒦 Akkk α β I (hq X).1 (hq X).2).deriv
  rw [show unfoldedSecondOrderODE 𝒦 α β (Akkk / 6) I q = fun _ ↦ 0 from funext hode,
    deriv_const] at h1; exact h1.symm

/-! ### Conjugate periodic-orbit roots, discriminant, and hyperbolicity -/

/-- Discriminant governing existence of real conjugate periodic-orbit equilibria. -/
noncomputable def discriminant (α β s : ℝ) : ℝ := (1 / 12) * β ^ 2 - s * α
theorem discriminant_def (α β s : ℝ) : discriminant α β s = (1 / 12) * β ^ 2 - s * α := by rfl

/-- Smaller conjugate periodic-orbit root `Q₁`. -/
noncomputable def conjugateRootMinus (α β s : ℝ) : ℝ :=
  -β / (6 * s) - Real.sqrt (discriminant α β s) / |s|
theorem conjugateRootMinus_def (α β s : ℝ) : conjugateRootMinus α β s =
    -β / (6 * s) - Real.sqrt (discriminant α β s) / |s| := by rfl

/-- Larger conjugate periodic-orbit root `Q₂`. -/
noncomputable def conjugateRootPlus (α β s : ℝ) : ℝ :=
  -β / (6 * s) + Real.sqrt (discriminant α β s) / |s|
theorem conjugateRootPlus_def (α β s : ℝ) : conjugateRootPlus α β s =
    -β / (6 * s) + Real.sqrt (discriminant α β s) / |s| := by rfl

/-- Conjugate action parameter `I` balancing potential energy at `Q₁` and `Q₂`. -/
noncomputable def conjugateActionI (α β s : ℝ) : ℝ := β / (108 * s ^ 2) * (18 * s * α - β ^ 2)
theorem conjugateActionI_def (α β s : ℝ) : conjugateActionI α β s =
    β / (108 * s ^ 2) * (18 * s * α - β ^ 2) := by rfl

/-- Common potential energy level `H_level` shared by the conjugate equilibria `Q₁, Q₂`. -/
noncomputable def conjugateEnergyLevel (α β s : ℝ) : ℝ :=
  -(18 * s * α - β ^ 2) ^ 2 / (1296 * s ^ 3)
theorem conjugateEnergyLevel_def (α β s : ℝ) : conjugateEnergyLevel α β s =
    -(18 * s * α - β ^ 2) ^ 2 / (1296 * s ^ 3) := by rfl

/-- Sum of the conjugate roots: `Q₁ + Q₂ = -β / (3 * s)`. -/
theorem conjugateRootMinus_add_conjugateRootPlus (α β s : ℝ) :
    conjugateRootMinus α β s + conjugateRootPlus α β s = -β / (3 * s) := by
  dsimp [conjugateRootMinus, conjugateRootPlus]; ring

/-- Relation `Q₂ = -Q₁ - β / (3 * s)`. -/
theorem conjugateRootPlus_eq (α β s : ℝ) :
    conjugateRootPlus α β s = -conjugateRootMinus α β s - β / (3 * s) := by
  dsimp [conjugateRootMinus, conjugateRootPlus]; ring

/-- Strict ordering `Q₁ < Q₂` holds if and only if the discriminant is positive (for `s ≠ 0`). -/
theorem conjugateRootMinus_lt_conjugateRootPlus_iff (α β : ℝ) {s : ℝ} (hs : s ≠ 0) :
    conjugateRootMinus α β s < conjugateRootPlus α β s ↔ 0 < discriminant α β s := by
  have habs : 0 < |s| := abs_pos.mpr hs; dsimp [conjugateRootMinus, conjugateRootPlus]
  refine ⟨fun h ↦ Real.sqrt_pos.mp ?_, fun h ↦ by linarith [div_pos (Real.sqrt_pos.mpr h) habs]⟩
  exact pos_of_mul_pos_left (by simpa [div_eq_mul_inv] using
    (by linarith : 0 < Real.sqrt (discriminant α β s) / |s|)) (inv_nonneg.mpr habs.le)

/-- Relation `H_level = -(9 * s / β ^ 2) * I ^ 2` when `β ≠ 0`. -/
theorem conjugateEnergyLevel_eq_mul_sq_conjugateActionI (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (s : ℝ) :
    conjugateEnergyLevel α β s = -(9 * s / β ^ 2) * conjugateActionI α β s ^ 2 := by
  dsimp [conjugateEnergyLevel, conjugateActionI]; field_simp; ring

private lemma deriv_unfoldedPotential_centered (α β : ℝ) {s : ℝ} (hs : s ≠ 0) (q : ℝ) :
    conjugateActionI α β s + α * q + 1 / 2 * β * q ^ 2 + s * q ^ 3 =
      s * (q + β / (6 * s)) * ((q + β / (6 * s)) ^ 2 - discriminant α β s / s ^ 2) := by
  dsimp [conjugateActionI, discriminant]; field_simp; ring

private lemma root_shift_sq_pair (α β s : ℝ) (hD : 0 ≤ discriminant α β s) :
    (conjugateRootMinus α β s + β / (6 * s)) ^ 2 = discriminant α β s / s ^ 2 ∧
      (conjugateRootPlus α β s + β / (6 * s)) ^ 2 = discriminant α β s / s ^ 2 := by
  have hsq : (Real.sqrt (discriminant α β s) / |s|) ^ 2 = discriminant α β s / s ^ 2 := by
    rw [div_pow, Real.sq_sqrt hD, sq_abs]
  dsimp [conjugateRootMinus, conjugateRootPlus]
  exact ⟨by linear_combination hsq, by linear_combination hsq⟩

private lemma root_prod_eq (α β s : ℝ) (hD : 0 ≤ discriminant α β s) (q : ℝ) :
    (q - conjugateRootMinus α β s) * (q - conjugateRootPlus α β s) =
      (q + β / (6 * s)) ^ 2 - discriminant α β s / s ^ 2 := by
  have hsq : (Real.sqrt (discriminant α β s) / |s|) ^ 2 = discriminant α β s / s ^ 2 := by
    rw [div_pow, Real.sq_sqrt hD, sq_abs]
  dsimp [conjugateRootMinus, conjugateRootPlus]; linear_combination -hsq

/-- The smaller conjugate root `Q₁` solves the equilibrium cubic equation. -/
theorem conjugateRootMinus_solves_cubic (α β : ℝ) {s : ℝ} (hs : s ≠ 0)
    (hD : 0 ≤ discriminant α β s) : let Q₁ := conjugateRootMinus α β s
    conjugateActionI α β s + α * Q₁ + (1 / 2) * β * Q₁ ^ 2 + s * Q₁ ^ 3 = 0 := by
  intro Q₁; rw [deriv_unfoldedPotential_centered α β hs Q₁,
    (root_shift_sq_pair α β s hD).1, sub_self, mul_zero]

/-- The larger conjugate root `Q₂` solves the equilibrium cubic equation. -/
theorem conjugateRootPlus_solves_cubic (α β : ℝ) {s : ℝ} (hs : s ≠ 0)
    (hD : 0 ≤ discriminant α β s) : let Q₂ := conjugateRootPlus α β s
    conjugateActionI α β s + α * Q₂ + (1 / 2) * β * Q₂ ^ 2 + s * Q₂ ^ 3 = 0 := by
  intro Q₂; rw [deriv_unfoldedPotential_centered α β hs Q₂,
    (root_shift_sq_pair α β s hD).2, sub_self, mul_zero]

/-- Factorization of `unfoldedPotential - H_level` as a double-well quartic in `Q₁, Q₂`. -/
theorem unfoldedPotential_sub_conjugateEnergyLevel (α β : ℝ) {s : ℝ} (hs : s ≠ 0)
    (hD : 0 ≤ discriminant α β s) (q : ℝ) :
    unfoldedPotential (conjugateActionI α β s) α β s q - conjugateEnergyLevel α β s =
      (s / 4) * (q - conjugateRootMinus α β s) ^ 2 * (q - conjugateRootPlus α β s) ^ 2 := by
  rw [show (s / 4) * (q - conjugateRootMinus α β s) ^ 2 * (q - conjugateRootPlus α β s) ^ 2 =
      (s / 4) * ((q + β / (6 * s)) ^ 2 - discriminant α β s / s ^ 2) ^ 2 by
    rw [← root_prod_eq α β s hD q]; ring]
  dsimp [unfoldedPotential, conjugateActionI, conjugateEnergyLevel, discriminant]; field_simp; ring

/-- Potential energy at `Q₁` equals `conjugateEnergyLevel α β s`. -/
theorem unfoldedPotential_conjugateRootMinus (α β : ℝ) {s : ℝ} (hs : s ≠ 0)
    (hD : 0 ≤ discriminant α β s) : unfoldedPotential (conjugateActionI α β s) α β s
      (conjugateRootMinus α β s) = conjugateEnergyLevel α β s := by
  have h := unfoldedPotential_sub_conjugateEnergyLevel α β hs hD (conjugateRootMinus α β s)
  simp only [sub_self, zero_pow two_ne_zero, mul_zero, zero_mul] at h; linarith

/-- Potential energy at `Q₂` equals `conjugateEnergyLevel α β s`. -/
theorem unfoldedPotential_conjugateRootPlus (α β : ℝ) {s : ℝ} (hs : s ≠ 0)
    (hD : 0 ≤ discriminant α β s) : unfoldedPotential (conjugateActionI α β s) α β s
      (conjugateRootPlus α β s) = conjugateEnergyLevel α β s := by
  have h := unfoldedPotential_sub_conjugateEnergyLevel α β hs hD (conjugateRootPlus α β s)
  simp only [sub_self, zero_pow two_ne_zero, mul_zero] at h; linarith

/-- Factorization of the cubic derivative `I + α q + (1/2) β q² + s q³` via `Q₁, Q₂`. -/
theorem deriv_unfoldedPotential_factor (α β : ℝ) {s : ℝ} (hs : s ≠ 0)
    (hD : 0 ≤ discriminant α β s) (q : ℝ) :
    conjugateActionI α β s + α * q + (1 / 2) * β * q ^ 2 + s * q ^ 3 =
      s * (q - (conjugateRootMinus α β s + conjugateRootPlus α β s) / 2) *
        (q - conjugateRootMinus α β s) * (q - conjugateRootPlus α β s) := by
  rw [deriv_unfoldedPotential_centered α β hs q, ← root_prod_eq α β s hD q,
    conjugateRootMinus_add_conjugateRootPlus]; ring

/-- Uniqueness of conjugate equilibria `(Q₁, Q₂, I)` solving the cubic and energy equations. -/
theorem conjugate_roots_unique {I α β s Q₁ Q₂ : ℝ} (hs : s ≠ 0) (hlt : Q₁ < Q₂)
    (h1 : deriv (unfoldedPotential I α β s) Q₁ = 0)
    (h2 : deriv (unfoldedPotential I α β s) Q₂ = 0)
    (hE : unfoldedPotential I α β s Q₁ = unfoldedPotential I α β s Q₂) :
    0 < discriminant α β s ∧ Q₁ = conjugateRootMinus α β s ∧
      Q₂ = conjugateRootPlus α β s ∧ I = conjugateActionI α β s ∧
      unfoldedPotential I α β s Q₁ = conjugateEnergyLevel α β s := by
  rw [deriv_unfoldedPotential] at h1 h2; have hne : Q₁ - Q₂ ≠ 0 := sub_ne_zero.mpr hlt.ne
  have hsum : Q₁ + Q₂ = -β / (3 * s) := by
    have hid : -(1 / 4) * (Q₁ - Q₂) ^ 3 * (s * (Q₁ + Q₂) + β / 3) = 0 := by
      dsimp [unfoldedPotential] at hE; linear_combination hE - 1 / 2 * (Q₁ - Q₂) * (h1 + h2)
    have := (mul_eq_zero.mp hid).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hne))
    field_simp; linarith
  have hsq_diff : (Q₂ - Q₁) ^ 2 = 4 * discriminant α β s / s ^ 2 := by
    have hdiff_eq : (Q₁ - Q₂) / 4 *
        (s * (Q₂ - Q₁) ^ 2 + 4 * α + 2 * β * (Q₁ + Q₂) + 3 * s * (Q₁ + Q₂) ^ 2) = 0 := by
      linear_combination h1 - h2
    rw [hsum] at hdiff_eq
    have hfac := (mul_eq_zero.mp hdiff_eq).resolve_left (div_ne_zero hne (by norm_num))
    dsimp [discriminant]; field_simp at hfac ⊢; linarith
  have hDpos : 0 < discriminant α β s := by
    have : 0 < 4 * discriminant α β s := by
      rw [show 4 * discriminant α β s = s ^ 2 * (Q₂ - Q₁) ^ 2 by rw [hsq_diff]; field_simp]
      exact mul_pos (sq_pos_of_ne_zero hs) (sq_pos_of_pos (sub_pos.mpr hlt))
    linarith
  have hdiff : Q₂ - Q₁ = 2 * (Real.sqrt (discriminant α β s) / |s|) :=
    (sq_eq_sq₀ (sub_nonneg.mpr hlt.le) (by positivity)).mp
      (by rw [hsq_diff, mul_pow, div_pow, Real.sq_sqrt hDpos.le, sq_abs]; ring)
  have hQ₁ : Q₁ = conjugateRootMinus α β s := by
    dsimp [conjugateRootMinus]; linear_combination 1 / 2 * hsum - 1 / 2 * hdiff
  have hQ₂ : Q₂ = conjugateRootPlus α β s := by
    dsimp [conjugateRootPlus]; linear_combination 1 / 2 * hsum + 1 / 2 * hdiff
  have hI : I = conjugateActionI α β s := by
    have hr := conjugateRootMinus_solves_cubic α β hs hDpos.le; rw [← hQ₁] at hr; linarith
  exact ⟨hDpos, hQ₁, hQ₂, hI,
    by rw [hQ₁, hI, unfoldedPotential_conjugateRootMinus α β hs hDpos.le]⟩

private lemma discriminant_rescaled_eq (Ak Akk Akkk : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    discriminant (Ak / ε ^ 2) (Akk / ε) (Akkk / 6) =
      (Akk ^ 2 - 2 * Ak * Akkk) / (12 * ε ^ 2) := by dsimp [discriminant]; field_simp; ring

/-- Rescaled nonnegativity of the discriminant: `D ≥ 0 ↔ Akk² ≥ 2 * Ak * Akkk`. -/
theorem discriminant_rescaled_nonneg_iff (Ak Akk Akkk : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    0 ≤ discriminant (Ak / ε ^ 2) (Akk / ε) (Akkk / 6) ↔ 2 * Ak * Akkk ≤ Akk ^ 2 := by
  rw [discriminant_rescaled_eq Ak Akk Akkk hε, le_div_iff₀ (by positivity), zero_mul, sub_nonneg]

/-- Rescaled positivity of the discriminant: `D > 0 ↔ Akk² > 2 * Ak * Akkk`. -/
theorem discriminant_rescaled_pos_iff (Ak Akk Akkk : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    0 < discriminant (Ak / ε ^ 2) (Akk / ε) (Akkk / 6) ↔ 2 * Ak * Akkk < Akk ^ 2 := by
  rw [discriminant_rescaled_eq Ak Akk Akkk hε, div_pos_iff_of_pos_right (by positivity), sub_pos]

private lemma iteratedDeriv_two_of_shift_sq {I α β s Q : ℝ} (hs : s ≠ 0)
    (hsq : (Q + β / (6 * s)) ^ 2 = discriminant α β s / s ^ 2) :
    iteratedDeriv 2 (unfoldedPotential I α β s) Q = 2 * discriminant α β s / s := by
  rw [iteratedDeriv_two_unfoldedPotential, show α + β * Q + 3 * s * Q ^ 2 = 3 * s *
    (Q + β / (6 * s)) ^ 2 - discriminant α β s / s by dsimp [discriminant]; field_simp; ring, hsq]
  field_simp; ring

/-- Second derivative of `unfoldedPotential` at `Q₁` equals `2 * D / s`. -/
theorem iteratedDeriv_two_unfoldedPotential_conjugateRootMinus (I α β : ℝ) {s : ℝ} (hs : s ≠ 0)
    (hD : 0 ≤ discriminant α β s) : iteratedDeriv 2 (unfoldedPotential I α β s)
      (conjugateRootMinus α β s) = 2 * discriminant α β s / s :=
  iteratedDeriv_two_of_shift_sq hs (root_shift_sq_pair α β s hD).1

/-- Second derivative of `unfoldedPotential` at `Q₂` equals `2 * D / s`. -/
theorem iteratedDeriv_two_unfoldedPotential_conjugateRootPlus (I α β : ℝ) {s : ℝ} (hs : s ≠ 0)
    (hD : 0 ≤ discriminant α β s) : iteratedDeriv 2 (unfoldedPotential I α β s)
      (conjugateRootPlus α β s) = 2 * discriminant α β s / s :=
  iteratedDeriv_two_of_shift_sq hs (root_shift_sq_pair α β s hD).2

/-- Equivalence between linearized hyperbolicity, `𝒦 * s < 0`, and `μ₄ * Akkk < 0`. -/
theorem hyperbolicity_criterion_iff {𝒦 α β s norm μ₄ Akkk : ℝ} (hs : s ≠ 0)
    (hD : 0 < discriminant α β s) (hnorm : 0 < norm) (h𝒦 : 𝒦 = norm * μ₄ / 24)
    (hs_eq : s = Akkk / 6) :
    (𝒦 * (2 * discriminant α β s / s) < 0 ↔ 𝒦 * s < 0) ∧ (𝒦 * s < 0 ↔ μ₄ * Akkk < 0) := by
  have h1 : 0 < 2 * discriminant α β s / s ^ 2 := by positivity
  have h2 : 0 < norm / 144 := by positivity
  rw [show 𝒦 * (2 * discriminant α β s / s) = (2 * discriminant α β s / s ^ 2) * (𝒦 * s)
      by field_simp, show 𝒦 * s = (norm / 144) * (μ₄ * Akkk) by rw [h𝒦, hs_eq]; ring]
  simp only [mul_neg_iff]
  exact ⟨⟨fun h ↦ h.elim (·.2) fun h' ↦ absurd h'.1 h1.not_gt, fun h ↦ Or.inl ⟨h1, h⟩⟩,
    ⟨fun h ↦ h.elim (·.2) fun h' ↦ absurd h'.1 h2.not_gt, fun h ↦ Or.inl ⟨h2, h⟩⟩⟩

/-! ### Case-1 disproofs of the literal half-factor ansatz and tanh rate -/

/-- The literal tanh decay rate printed in the source preprint (half the true rate). -/
noncomputable def literalDecayRate (𝒦 s Q₁ Q₂ : ℝ) : ℝ :=
  Real.sqrt (|s / (4 * 𝒦)|) * (Q₂ - Q₁) / (2 * Real.sqrt 2)
theorem literalDecayRate_def (𝒦 s Q₁ Q₂ : ℝ) : literalDecayRate 𝒦 s Q₁ Q₂ =
    Real.sqrt (|s / (4 * 𝒦)|) * (Q₂ - Q₁) / (2 * Real.sqrt 2) := by rfl

/-- The literal tanh profile printed in the source preprint using `literalDecayRate`. -/
noncomputable def literalHeteroclinic (𝒦 α β s σ_sign X : ℝ) : ℝ :=
  (conjugateRootMinus α β s + conjugateRootPlus α β s) / 2 +
    σ_sign * ((conjugateRootPlus α β s - conjugateRootMinus α β s) / 2) *
      Real.tanh (literalDecayRate 𝒦 s (conjugateRootMinus α β s) (conjugateRootPlus α β s) * X)
theorem literalHeteroclinic_def (𝒦 α β s σ_sign : ℝ) : literalHeteroclinic 𝒦 α β s σ_sign =
    fun X ↦ (conjugateRootMinus α β s + conjugateRootPlus α β s) / 2 +
      σ_sign * ((conjugateRootPlus α β s - conjugateRootMinus α β s) / 2) * Real.tanh
        (literalDecayRate 𝒦 s (conjugateRootMinus α β s) (conjugateRootPlus α β s) * X) := by
  rfl
@[simp] theorem literalHeteroclinic_apply (𝒦 α β s σ_sign X : ℝ) :
    literalHeteroclinic 𝒦 α β s σ_sign X =
      (conjugateRootMinus α β s + conjugateRootPlus α β s) / 2 +
        σ_sign * ((conjugateRootPlus α β s - conjugateRootMinus α β s) / 2) * Real.tanh
          (literalDecayRate 𝒦 s (conjugateRootMinus α β s) (conjugateRootPlus α β s) * X) := by
  rfl

private lemma abs_div_mul_neg {c 𝒦 s : ℝ} (hc : 0 < c) (hsign : 𝒦 * s < 0) :
    0 < -s / (c * 𝒦) ∧ |s / (c * 𝒦)| = -s / (c * 𝒦) := by
  have h𝒦 : 𝒦 ≠ 0 := (mul_ne_zero_iff.mp hsign.ne).1
  have hneg : s / (c * 𝒦) < 0 := by
    rw [show s / (c * 𝒦) = (𝒦 * s) / (c * 𝒦 ^ 2) by field_simp]
    exact div_neg_of_neg_of_pos hsign (by positivity)
  exact ⟨by rw [neg_div]; exact neg_pos.mpr hneg, by rw [abs_of_neg hneg, neg_div]⟩

private lemma hasDerivAt_tanh_mul (δ x : ℝ) :
    HasDerivAt (fun y ↦ Real.tanh (δ * y)) ((1 - Real.tanh (δ * x) ^ 2) * δ) x := by
  have h := (Real.hasDerivAt_tanh (δ * x)).comp x ((hasDerivAt_id x).const_mul δ)
  change HasDerivAt (fun y ↦ Real.tanh (δ * y)) _ x at h
  rwa [← Real.one_sub_tanh_sq (δ * x), mul_one] at h

private lemma unfoldedSecondOrderODE_tanhProfile {𝒦 α β s M a σ δ : ℝ} (hs : s ≠ 0)
    (hD : 0 ≤ discriminant α β s) (hM : M = (conjugateRootMinus α β s +
      conjugateRootPlus α β s) / 2) (ha : a = (conjugateRootPlus α β s -
      conjugateRootMinus α β s) / 2) (hσ : σ = 1 ∨ σ = -1) (X : ℝ) :
    let f : ℝ → ℝ := fun x ↦ M + σ * a * Real.tanh (δ * x)
    unfoldedSecondOrderODE 𝒦 α β s (conjugateActionI α β s) f X = -σ * a * Real.tanh (δ * X) *
      (1 - Real.tanh (δ * X) ^ 2) * (2 * 𝒦 * δ ^ 2 + s * a ^ 2) := by
  intro f
  have hd1 : ∀ x, HasDerivAt f (σ * a * δ * (1 - Real.tanh (δ * x) ^ 2)) x := fun x ↦ by
    convert (hasDerivAt_const x M).fun_add ((hasDerivAt_tanh_mul δ x).const_mul (σ * a))
      using 1; ring
  have hd2 : HasDerivAt (deriv f) (-2 * σ * a * δ ^ 2 * Real.tanh (δ * X) *
      (1 - Real.tanh (δ * X) ^ 2)) X := by
    rw [show deriv f = _ from funext fun x ↦ (hd1 x).deriv]
    convert (((hasDerivAt_const X (1 : ℝ)).fun_sub
      ((hasDerivAt_tanh_mul δ X).fun_pow 2)).const_mul (σ * a * δ)) using 1; norm_num; ring
  have hpot : conjugateActionI α β s + α * f X + 1 / 2 * β * f X ^ 2 + s * f X ^ 3 =
      -s * σ * a ^ 3 * Real.tanh (δ * X) * (1 - Real.tanh (δ * X) ^ 2) := by
    rw [deriv_unfoldedPotential_factor α β hs hD (f X), ← hM,
      show conjugateRootMinus α β s = M - a by rw [hM, ha]; ring,
      show conjugateRootPlus α β s = M + a by rw [hM, ha]; ring]
    dsimp [f]; rcases hσ with rfl | rfl <;> ring
  dsimp [unfoldedSecondOrderODE]; rw [iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv]
  linear_combination hpot

/-- Case-1 disproof: the literal first-order ansatz fails energy conservation everywhere on
`(Q₁, Q₂)`. -/
theorem literal_ode_4_15_fails_conservation {𝒦 α β s σ_sign q : ℝ} (hs : s ≠ 0) (h𝒦 : 𝒦 ≠ 0)
    (hD : 0 < discriminant α β s) (hsign : 𝒦 * s < 0) (hσ : σ_sign = 1 ∨ σ_sign = -1)
    (hq : conjugateRootMinus α β s < q ∧ q < conjugateRootPlus α β s) :
    let Q₁ := conjugateRootMinus α β s; let Q₂ := conjugateRootPlus α β s
    let qX := σ_sign * Real.sqrt (-s / (4 * 𝒦)) * (q - Q₁) * (Q₂ - q)
    normalFormHamiltonian 𝒦 (conjugateActionI α β s) α β s q qX -
        conjugateEnergyLevel α β s = (s / 8) * (q - Q₁) ^ 2 * (q - Q₂) ^ 2 ∧
      normalFormHamiltonian 𝒦 (conjugateActionI α β s) α β s q qX ≠
        conjugateEnergyLevel α β s := by
  intro Q₁ Q₂ qX; have hneg := (abs_div_mul_neg (by norm_num : (0 : ℝ) < 4) hsign).1
  have hσ2 : σ_sign ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hkin : 1 / 2 * 𝒦 * qX ^ 2 = -(s / 8) * (q - Q₁) ^ 2 * (q - Q₂) ^ 2 := by
    rw [show qX ^ 2 = (-s / (4 * 𝒦)) * (q - Q₁) ^ 2 * (Q₂ - q) ^ 2 by
      dsimp [qX]; rw [mul_pow, mul_pow, mul_pow, hσ2, one_mul, Real.sq_sqrt hneg.le]]
    field_simp; ring
  have hpot := unfoldedPotential_sub_conjugateEnergyLevel α β hs hD.le q
  have hdiff : normalFormHamiltonian 𝒦 (conjugateActionI α β s) α β s q qX -
      conjugateEnergyLevel α β s = (s / 8) * (q - Q₁) ^ 2 * (q - Q₂) ^ 2 := by
    dsimp [normalFormHamiltonian]; linarith
  refine ⟨hdiff, fun heq ↦ ?_⟩; rw [heq, sub_self] at hdiff
  exact mul_ne_zero (mul_ne_zero (div_ne_zero hs (by norm_num))
    (pow_ne_zero 2 (sub_ne_zero.mpr hq.1.ne'))) (pow_ne_zero 2 (sub_ne_zero.mpr hq.2.ne))
    hdiff.symm

/-- Case-1 disproof: the literal tanh profile fails the second-order normal-form ODE for every
`X ≠ 0`. -/
theorem literal_tanh_4_16_fails_ode {𝒦 α β s σ_sign X : ℝ} (hs : s ≠ 0) (h𝒦 : 𝒦 ≠ 0)
    (hD : 0 < discriminant α β s) (hsign : 𝒦 * s < 0) (hσ : σ_sign = 1 ∨ σ_sign = -1)
    (hX : X ≠ 0) : unfoldedSecondOrderODE 𝒦 α β s (conjugateActionI α β s)
      (literalHeteroclinic 𝒦 α β s σ_sign) X ≠ 0 := by
  let Q₁ := conjugateRootMinus α β s; let Q₂ := conjugateRootPlus α β s
  let a := (Q₂ - Q₁) / 2; let δ := literalDecayRate 𝒦 s Q₁ Q₂
  have hlt : 0 < Q₂ - Q₁ :=
    sub_pos.mpr ((conjugateRootMinus_lt_conjugateRootPlus_iff α β hs).mpr hD)
  have ha : 0 < a := by dsimp [a]; linarith
  have ⟨hneg4, habs4⟩ := abs_div_mul_neg (by norm_num : (0 : ℝ) < 4) hsign
  have hδ_pos : 0 < δ := by dsimp [δ, literalDecayRate]; rw [habs4]; positivity
  have hδ2 : 2 * 𝒦 * δ ^ 2 + s * a ^ 2 = (3 / 4) * s * a ^ 2 := by
    rw [show δ ^ 2 = Real.sqrt (|s / (4 * 𝒦)|) ^ 2 * (Q₂ - Q₁) ^ 2 / (4 * Real.sqrt 2 ^ 2) by
      dsimp [δ, literalDecayRate]; ring, habs4, Real.sq_sqrt hneg4.le, Real.sq_sqrt (by norm_num)]
    dsimp [a]; field_simp; ring
  have hode := unfoldedSecondOrderODE_tanhProfile (𝒦 := 𝒦) (α := α) (β := β) (s := s)
    (δ := δ) hs hD.le rfl rfl hσ X
  change unfoldedSecondOrderODE 𝒦 α β s (conjugateActionI α β s)
    (literalHeteroclinic 𝒦 α β s σ_sign) X = _ at hode; rw [hode, hδ2]
  have hσ0 : σ_sign ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have ht0 : Real.tanh (δ * X) ≠ 0 := fun ht ↦ hX (mul_eq_zero.mp
    (Real.tanh_strictMono.injective (by rw [ht, Real.tanh_zero])) |>.resolve_left hδ_pos.ne')
  have h1mt : 1 - Real.tanh (δ * X) ^ 2 ≠ 0 := by
    rw [Real.one_sub_tanh_sq]; exact div_ne_zero one_ne_zero (pow_ne_zero 2 (Real.cosh_pos _).ne')
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hσ0) ha.ne') ht0)
    h1mt) (mul_ne_zero (mul_ne_zero (by norm_num) hs) (pow_ne_zero 2 ha.ne'))

/-- Concrete numerical counterexample witnessing failure of the literal tanh profile at
`(𝒦, α, β, s, X) = (-2, -3, 0, 1, 1)`. -/
theorem literal_tanh_4_16_witness : (1 : ℝ) ≠ 0 ∧ (-2 : ℝ) ≠ 0 ∧ 0 < discriminant (-3) 0 1 ∧
    (-2 : ℝ) * 1 < 0 ∧ unfoldedSecondOrderODE (-2) (-3) 0 1 (conjugateActionI (-3) 0 1)
      (literalHeteroclinic (-2) (-3) 0 1 1) 1 ≠ 0 := by
  have hD : 0 < discriminant (-3 : ℝ) 0 1 := by dsimp [discriminant]; norm_num
  exact ⟨one_ne_zero, by norm_num, hD, by norm_num, literal_tanh_4_16_fails_ode one_ne_zero
    (by norm_num) hD (by norm_num) (Or.inl rfl) one_ne_zero⟩

/-! ### Sharp repaired tanh heteroclinics, phase integral, and asymptotic ratio -/

/-- The sharp repaired tanh decay rate `δ = √(|s / (2 * 𝒦)|) * (Q₂ - Q₁) / 2`. -/
noncomputable def repairedDecayRate (𝒦 s Q₁ Q₂ : ℝ) : ℝ :=
  Real.sqrt (|s / (2 * 𝒦)|) * (Q₂ - Q₁) / 2
theorem repairedDecayRate_def (𝒦 s Q₁ Q₂ : ℝ) :
    repairedDecayRate 𝒦 s Q₁ Q₂ = Real.sqrt (|s / (2 * 𝒦)|) * (Q₂ - Q₁) / 2 := by rfl

/-- Equivalent form `repairedDecayRate = √(-s / (8 * 𝒦)) * (Q₂ - Q₁)` when `𝒦 * s < 0`. -/
theorem repairedDecayRate_eq_of_mul_neg {𝒦 s : ℝ} (hsign : 𝒦 * s < 0) (Q₁ Q₂ : ℝ) :
    repairedDecayRate 𝒦 s Q₁ Q₂ = Real.sqrt (-s / (8 * 𝒦)) * (Q₂ - Q₁) := by
  have ⟨hneg, habs⟩ := abs_div_mul_neg two_pos hsign
  have hneg8 := (abs_div_mul_neg (by norm_num : (0 : ℝ) < 8) hsign).1
  have hsqrt : Real.sqrt (-s / (2 * 𝒦)) / 2 = Real.sqrt (-s / (8 * 𝒦)) :=
    (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      (by rw [div_pow, Real.sq_sqrt hneg.le, Real.sq_sqrt hneg8.le]; ring)
  dsimp [repairedDecayRate]; rw [habs, ← hsqrt]; ring

/-- The repaired decay rate is strictly positive whenever `𝒦 * s < 0` and `Q₁ < Q₂`. -/
theorem repairedDecayRate_pos {𝒦 s Q₁ Q₂ : ℝ} (hsign : 𝒦 * s < 0) (hlt : Q₁ < Q₂) :
    0 < repairedDecayRate 𝒦 s Q₁ Q₂ := by
  have ⟨hneg, habs⟩ := abs_div_mul_neg two_pos hsign; dsimp [repairedDecayRate]; rw [habs]
  exact div_pos (mul_pos (Real.sqrt_pos.mpr hneg) (sub_pos.mpr hlt)) two_pos

/-- The sharp repaired heteroclinic tanh solution connecting `Q₁` and `Q₂`. -/
noncomputable def repairedHeteroclinic (𝒦 α β s σ_sign X : ℝ) : ℝ :=
  (conjugateRootMinus α β s + conjugateRootPlus α β s) / 2 +
    σ_sign * ((conjugateRootPlus α β s - conjugateRootMinus α β s) / 2) *
      Real.tanh (repairedDecayRate 𝒦 s (conjugateRootMinus α β s) (conjugateRootPlus α β s) * X)
theorem repairedHeteroclinic_def (𝒦 α β s σ_sign : ℝ) : repairedHeteroclinic 𝒦 α β s σ_sign =
    fun X ↦ (conjugateRootMinus α β s + conjugateRootPlus α β s) / 2 +
      σ_sign * ((conjugateRootPlus α β s - conjugateRootMinus α β s) / 2) * Real.tanh
        (repairedDecayRate 𝒦 s (conjugateRootMinus α β s) (conjugateRootPlus α β s) * X) := by
  rfl
@[simp] theorem repairedHeteroclinic_apply (𝒦 α β s σ_sign X : ℝ) :
    repairedHeteroclinic 𝒦 α β s σ_sign X =
      (conjugateRootMinus α β s + conjugateRootPlus α β s) / 2 +
        σ_sign * ((conjugateRootPlus α β s - conjugateRootMinus α β s) / 2) * Real.tanh
          (repairedDecayRate 𝒦 s (conjugateRootMinus α β s) (conjugateRootPlus α β s) * X) := by
  rfl

private lemma abs_tanh_lt_one (u : ℝ) : |Real.tanh u| < 1 := by
  have := Real.one_sub_tanh_sq u
  have hsq : Real.tanh u ^ 2 < 1 := by
    linarith [div_pos one_pos (sq_pos_of_pos (Real.cosh_pos u))]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

/-- The repaired heteroclinic orbit stays strictly inside `(Q₁, Q₂)` for all `X`. -/
theorem repairedHeteroclinic_mem_Ioo {𝒦 α β s σ_sign : ℝ} (hs : s ≠ 0)
    (hD : 0 < discriminant α β s) (hσ : σ_sign = 1 ∨ σ_sign = -1) (X : ℝ) :
    repairedHeteroclinic 𝒦 α β s σ_sign X ∈
      Ioo (conjugateRootMinus α β s) (conjugateRootPlus α β s) := by
  have hlt := (conjugateRootMinus_lt_conjugateRootPlus_iff α β hs).mpr hD
  have hbd := abs_lt.mp (abs_tanh_lt_one
    (repairedDecayRate 𝒦 s (conjugateRootMinus α β s) (conjugateRootPlus α β s) * X))
  dsimp [repairedHeteroclinic]; rcases hσ with rfl | rfl <;> constructor <;> nlinarith

/-- First-order normal-form ODE satisfied everywhere by the repaired heteroclinic solution. -/
theorem repairedHeteroclinic_hasDerivAt {𝒦 α β s σ_sign : ℝ}
    (hsign : 𝒦 * s < 0) (hσ : σ_sign = 1 ∨ σ_sign = -1) (X : ℝ) :
    let Q₁ := conjugateRootMinus α β s; let Q₂ := conjugateRootPlus α β s
    let q := repairedHeteroclinic 𝒦 α β s σ_sign
    HasDerivAt q (σ_sign * Real.sqrt (-s / (2 * 𝒦)) * (q X - Q₁) * (Q₂ - q X)) X := by
  intro Q₁ Q₂ q; let δ := repairedDecayRate 𝒦 s Q₁ Q₂
  have hd := (hasDerivAt_const X ((Q₁ + Q₂) / 2)).fun_add
    ((hasDerivAt_tanh_mul δ X).const_mul (σ_sign * ((Q₂ - Q₁) / 2)))
  change HasDerivAt q _ X at hd; rw [zero_add] at hd
  have hδ : δ = Real.sqrt (-s / (2 * 𝒦)) * (Q₂ - Q₁) / 2 := by
    dsimp [δ, repairedDecayRate]; rw [(abs_div_mul_neg two_pos hsign).2]
  rwa [show σ_sign * ((Q₂ - Q₁) / 2) * ((1 - Real.tanh (δ * X) ^ 2) * δ) =
      σ_sign * Real.sqrt (-s / (2 * 𝒦)) * (q X - Q₁) * (Q₂ - q X) by
    dsimp [q, repairedHeteroclinic]
    change _ = σ_sign * Real.sqrt (-s / (2 * 𝒦)) *
      ((Q₁ + Q₂) / 2 + σ_sign * ((Q₂ - Q₁) / 2) * Real.tanh (δ * X) - Q₁) *
      (Q₂ - ((Q₁ + Q₂) / 2 + σ_sign * ((Q₂ - Q₁) / 2) * Real.tanh (δ * X)))
    rw [hδ]; rcases hσ with rfl | rfl <;> ring] at hd

/-- Derivative formula for the repaired heteroclinic solution. -/
theorem repairedHeteroclinic_deriv {𝒦 α β s σ_sign : ℝ}
    (hsign : 𝒦 * s < 0) (hσ : σ_sign = 1 ∨ σ_sign = -1) (X : ℝ) :
    deriv (repairedHeteroclinic 𝒦 α β s σ_sign) X =
      σ_sign * Real.sqrt (-s / (2 * 𝒦)) *
        (repairedHeteroclinic 𝒦 α β s σ_sign X - conjugateRootMinus α β s) *
        (conjugateRootPlus α β s - repairedHeteroclinic 𝒦 α β s σ_sign X) :=
  (repairedHeteroclinic_hasDerivAt hsign hσ X).deriv

/-- Conservation of `normalFormHamiltonian` at level `conjugateEnergyLevel` along the repaired
heteroclinic orbit. -/
theorem repairedHeteroclinic_normalFormHamiltonian {𝒦 α β s σ_sign : ℝ} (hs : s ≠ 0)
    (h𝒦 : 𝒦 ≠ 0) (hD : 0 ≤ discriminant α β s) (hsign : 𝒦 * s < 0)
    (hσ : σ_sign = 1 ∨ σ_sign = -1) (X : ℝ) :
    normalFormHamiltonian 𝒦 (conjugateActionI α β s) α β s
      (repairedHeteroclinic 𝒦 α β s σ_sign X)
      (deriv (repairedHeteroclinic 𝒦 α β s σ_sign) X) = conjugateEnergyLevel α β s := by
  let Q₁ := conjugateRootMinus α β s; let Q₂ := conjugateRootPlus α β s
  let q := repairedHeteroclinic 𝒦 α β s σ_sign
  have hneg := (abs_div_mul_neg two_pos hsign).1
  have hσ2 : σ_sign ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hkin : 1 / 2 * 𝒦 * deriv q X ^ 2 = -(s / 4) * (q X - Q₁) ^ 2 * (q X - Q₂) ^ 2 := by
    rw [repairedHeteroclinic_deriv hsign hσ X, mul_pow, mul_pow, mul_pow, hσ2, one_mul,
      Real.sq_sqrt hneg.le]; field_simp; ring
  have hpot := unfoldedPotential_sub_conjugateEnergyLevel α β hs hD (q X)
  dsimp [normalFormHamiltonian]; linarith

/-- The repaired heteroclinic solution solves the second-order unfolded normal-form ODE
everywhere. -/
theorem repairedHeteroclinic_secondOrderODE {𝒦 α β s σ_sign : ℝ} (hs : s ≠ 0) (h𝒦 : 𝒦 ≠ 0)
    (hD : 0 ≤ discriminant α β s) (hsign : 𝒦 * s < 0) (hσ : σ_sign = 1 ∨ σ_sign = -1) (X : ℝ) :
    unfoldedSecondOrderODE 𝒦 α β s (conjugateActionI α β s)
      (repairedHeteroclinic 𝒦 α β s σ_sign) X = 0 := by
  let Q₁ := conjugateRootMinus α β s; let Q₂ := conjugateRootPlus α β s
  let a := (Q₂ - Q₁) / 2; let δ := repairedDecayRate 𝒦 s Q₁ Q₂
  have hode := unfoldedSecondOrderODE_tanhProfile (𝒦 := 𝒦) (α := α) (β := β) (s := s)
    (δ := δ) hs hD rfl rfl hσ X
  change unfoldedSecondOrderODE 𝒦 α β s (conjugateActionI α β s)
      (repairedHeteroclinic 𝒦 α β s σ_sign) X = _ at hode
  have ⟨hneg, habs⟩ := abs_div_mul_neg two_pos hsign
  rw [hode, show 2 * 𝒦 * δ ^ 2 + s * a ^ 2 = 0 by
    rw [show δ = Real.sqrt (-s / (2 * 𝒦)) * a by dsimp [δ, repairedDecayRate, a]; rw [habs]; ring,
      mul_pow, Real.sq_sqrt hneg.le]; field_simp; ring, mul_zero]

/-- Second-derivative relation for the repaired heteroclinic solution. -/
theorem repairedHeteroclinic_hasDerivAt_deriv {𝒦 α β s σ_sign : ℝ} (hs : s ≠ 0) (h𝒦 : 𝒦 ≠ 0)
    (hD : 0 ≤ discriminant α β s) (hsign : 𝒦 * s < 0) (hσ : σ_sign = 1 ∨ σ_sign = -1) (X : ℝ) :
    let q := repairedHeteroclinic 𝒦 α β s σ_sign
    HasDerivAt (deriv q)
      (-(α * q X + (1 / 2) * β * q X ^ 2 + s * q X ^ 3 + conjugateActionI α β s) / 𝒦) X := by
  intro q; let Q₁ := conjugateRootMinus α β s; let Q₂ := conjugateRootPlus α β s
  let c := σ_sign * Real.sqrt (-s / (2 * 𝒦))
  have hq : ∀ x, HasDerivAt q (c * (q x - Q₁) * (Q₂ - q x)) x :=
    fun x ↦ repairedHeteroclinic_hasDerivAt hsign hσ x
  have hd : HasDerivAt (deriv q) (c ^ 2 * (q X - Q₁) * (Q₂ - q X) * (Q₁ + Q₂ - 2 * q X)) X := by
    rw [show deriv q = _ from funext fun x ↦ (hq x).deriv]
    convert (((hq X).fun_sub (hasDerivAt_const X Q₁)).const_mul c).fun_mul
      ((hasDerivAt_const X Q₂).fun_sub (hq X)) using 1; ring
  have hσ2 : σ_sign ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hc2 : c ^ 2 = -s / (2 * 𝒦) := by
    dsimp [c]; rw [mul_pow, hσ2, one_mul, Real.sq_sqrt (abs_div_mul_neg two_pos hsign).1.le]
  have hfac := deriv_unfoldedPotential_factor α β hs hD (q X)
  convert hd using 1
  rw [hc2, show -(α * q X + 1 / 2 * β * q X ^ 2 + s * q X ^ 3 + conjugateActionI α β s) =
    -(s * (q X - (Q₁ + Q₂) / 2) * (q X - Q₁) * (q X - Q₂)) by linarith]; field_simp; ring

/-- The repaired heteroclinic solution solves the third-order unfolded normal-form ODE
with `Akkk = 6 * s` everywhere. -/
theorem repairedHeteroclinic_thirdOrderODE {𝒦 α β s σ_sign : ℝ} (hs : s ≠ 0) (h𝒦 : 𝒦 ≠ 0)
    (hD : 0 ≤ discriminant α β s) (hsign : 𝒦 * s < 0) (hσ : σ_sign = 1 ∨ σ_sign = -1) (X : ℝ) :
    unfoldedThirdOrderODE 𝒦 (6 * s) α β (repairedHeteroclinic 𝒦 α β s σ_sign) X = 0 := by
  let q := repairedHeteroclinic 𝒦 α β s σ_sign
  have hq : ∀ x, DifferentiableAt ℝ q x := fun x ↦
    (repairedHeteroclinic_hasDerivAt hsign hσ x).differentiableAt
  have h2eq : iteratedDeriv 2 q = fun x ↦
      -(α * q x + 1 / 2 * β * q x ^ 2 + s * q x ^ 3 + conjugateActionI α β s) / 𝒦 :=
    funext fun x ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
                      exact (repairedHeteroclinic_hasDerivAt_deriv hs h𝒦 hD hsign hσ x).deriv
  have hq'' : ∀ x, DifferentiableAt ℝ (iteratedDeriv 2 q) x := fun x ↦ by
    rw [h2eq]; exact ((((hq x).const_mul α).fun_add (((hq x).pow 2).const_mul
      (1 / 2 * β))).fun_add (((hq x).pow 3).const_mul s)).fun_add
      (differentiableAt_const _) |>.neg.div_const 𝒦
  exact unfoldedThirdOrderODE_eq_zero_of_secondOrderODE 𝒦 (6 * s) α β (conjugateActionI α β s)
    (fun x ↦ ⟨hq x, hq'' x⟩) (fun x ↦ by
      rw [show 6 * s / 6 = s by ring]
      exact repairedHeteroclinic_secondOrderODE hs h𝒦 hD hsign hσ x) X

private lemma delta_pos {𝒦 α β s : ℝ} (hs : s ≠ 0) (hD : 0 < discriminant α β s)
    (hsign : 𝒦 * s < 0) :
    0 < repairedDecayRate 𝒦 s (conjugateRootMinus α β s) (conjugateRootPlus α β s) :=
  repairedDecayRate_pos hsign ((conjugateRootMinus_lt_conjugateRootPlus_iff α β hs).mpr hD)

private lemma tendsto_repaired_of_tanh {𝒦 α β s σ L : ℝ} {l : Filter ℝ}
    (ht : Tendsto (fun X ↦ Real.tanh (repairedDecayRate 𝒦 s (conjugateRootMinus α β s)
      (conjugateRootPlus α β s) * X)) l (𝓝 L)) :
    Tendsto (repairedHeteroclinic 𝒦 α β s σ) l (𝓝 ((conjugateRootMinus α β s +
      conjugateRootPlus α β s) / 2 + σ * ((conjugateRootPlus α β s -
      conjugateRootMinus α β s) / 2) * L)) :=
  (tendsto_const_nhds.add (ht.const_mul _)).congr fun _ ↦ rfl

/-- Ascending heteroclinic (`σ_sign = 1`) approaches `Q₂` as `X → +∞`. -/
theorem repairedHeteroclinic_tendsto_atTop_pos {𝒦 α β s : ℝ} (hs : s ≠ 0)
    (hD : 0 < discriminant α β s) (hsign : 𝒦 * s < 0) :
    Tendsto (repairedHeteroclinic 𝒦 α β s 1) atTop (𝓝 (conjugateRootPlus α β s)) := by
  convert tendsto_repaired_of_tanh (Real.tendsto_tanh_atTop.comp
    (tendsto_id.const_mul_atTop (delta_pos hs hD hsign))) using 2; ring

/-- Ascending heteroclinic (`σ_sign = 1`) approaches `Q₁` as `X → -∞`. -/
theorem repairedHeteroclinic_tendsto_atBot_pos {𝒦 α β s : ℝ} (hs : s ≠ 0)
    (hD : 0 < discriminant α β s) (hsign : 𝒦 * s < 0) :
    Tendsto (repairedHeteroclinic 𝒦 α β s 1) atBot (𝓝 (conjugateRootMinus α β s)) := by
  convert tendsto_repaired_of_tanh (Real.tendsto_tanh_atBot.comp
    (tendsto_id.const_mul_atBot (delta_pos hs hD hsign))) using 2; ring

/-- Descending heteroclinic (`σ_sign = -1`) approaches `Q₁` as `X → +∞`. -/
theorem repairedHeteroclinic_tendsto_atTop_neg {𝒦 α β s : ℝ} (hs : s ≠ 0)
    (hD : 0 < discriminant α β s) (hsign : 𝒦 * s < 0) :
    Tendsto (repairedHeteroclinic 𝒦 α β s (-1)) atTop (𝓝 (conjugateRootMinus α β s)) := by
  convert tendsto_repaired_of_tanh (Real.tendsto_tanh_atTop.comp
    (tendsto_id.const_mul_atTop (delta_pos hs hD hsign))) using 2; ring

/-- Descending heteroclinic (`σ_sign = -1`) approaches `Q₂` as `X → -∞`. -/
theorem repairedHeteroclinic_tendsto_atBot_neg {𝒦 α β s : ℝ} (hs : s ≠ 0)
    (hD : 0 < discriminant α β s) (hsign : 𝒦 * s < 0) :
    Tendsto (repairedHeteroclinic 𝒦 α β s (-1)) atBot (𝓝 (conjugateRootPlus α β s)) := by
  convert tendsto_repaired_of_tanh (Real.tendsto_tanh_atBot.comp
    (tendsto_id.const_mul_atBot (delta_pos hs hD hsign))) using 2; ring

/-- The phase modulation integral `φ(X) = ∫ q(Y) dY` associated with `repairedHeteroclinic`. -/
noncomputable def phaseModulation (𝒦 α β s σ_sign φ₀ X : ℝ) : ℝ :=
  ((conjugateRootMinus α β s + conjugateRootPlus α β s) / 2) * X +
    σ_sign * ((conjugateRootPlus α β s - conjugateRootMinus α β s) /
      (2 * repairedDecayRate 𝒦 s (conjugateRootMinus α β s) (conjugateRootPlus α β s))) *
      Real.log (Real.cosh (repairedDecayRate 𝒦 s (conjugateRootMinus α β s)
        (conjugateRootPlus α β s) * X)) + φ₀
theorem phaseModulation_def (𝒦 α β s σ_sign φ₀ : ℝ) : phaseModulation 𝒦 α β s σ_sign φ₀ =
    fun X ↦ ((conjugateRootMinus α β s + conjugateRootPlus α β s) / 2) * X +
      σ_sign * ((conjugateRootPlus α β s - conjugateRootMinus α β s) /
        (2 * repairedDecayRate 𝒦 s (conjugateRootMinus α β s) (conjugateRootPlus α β s))) *
        Real.log (Real.cosh (repairedDecayRate 𝒦 s (conjugateRootMinus α β s)
          (conjugateRootPlus α β s) * X)) + φ₀ := by rfl
@[simp] theorem phaseModulation_apply (𝒦 α β s σ_sign φ₀ X : ℝ) :
    phaseModulation 𝒦 α β s σ_sign φ₀ X =
      (conjugateRootMinus α β s + conjugateRootPlus α β s) / 2 * X +
        σ_sign * ((conjugateRootPlus α β s - conjugateRootMinus α β s) /
          (2 * repairedDecayRate 𝒦 s (conjugateRootMinus α β s) (conjugateRootPlus α β s))) *
          Real.log (Real.cosh (repairedDecayRate 𝒦 s (conjugateRootMinus α β s)
            (conjugateRootPlus α β s) * X)) + φ₀ := by rfl

/-- The phase modulation `φ(X)` is an antiderivative of `repairedHeteroclinic`. -/
theorem phaseModulation_hasDerivAt {𝒦 α β s σ_sign : ℝ} (hs : s ≠ 0)
    (hD : 0 < discriminant α β s) (hsign : 𝒦 * s < 0) (φ₀ X : ℝ) :
    HasDerivAt (phaseModulation 𝒦 α β s σ_sign φ₀)
      (repairedHeteroclinic 𝒦 α β s σ_sign X) X := by
  let Q₁ := conjugateRootMinus α β s; let Q₂ := conjugateRootPlus α β s
  let δ := repairedDecayRate 𝒦 s Q₁ Q₂; have hδ : δ ≠ 0 := (delta_pos hs hD hsign).ne'
  have hlog : HasDerivAt (fun x ↦ Real.log (Real.cosh (δ * x))) (Real.tanh (δ * X) * δ) X :=
    (Real.hasDerivAt_log_cosh (δ * X)).comp X (by simpa using (hasDerivAt_id X).const_mul δ)
  have hlin : HasDerivAt (fun x ↦ ((Q₁ + Q₂) / 2) * x) ((Q₁ + Q₂) / 2) X := by
    simpa using (hasDerivAt_id X).const_mul ((Q₁ + Q₂) / 2)
  have h := (hlin.fun_add (hlog.const_mul (σ_sign * ((Q₂ - Q₁) / (2 * δ))))).fun_add
    (hasDerivAt_const X φ₀)
  change HasDerivAt (phaseModulation 𝒦 α β s σ_sign φ₀) _ X at h
  have hδ' : repairedDecayRate 𝒦 s (conjugateRootMinus α β s) (conjugateRootPlus α β s) ≠ 0 := hδ
  convert h using 1; dsimp [repairedHeteroclinic, Q₁, Q₂, δ]; field_simp [hδ']; ring

/-- Uniform slope bound on the phase modulation via the mean value theorem. -/
theorem phaseModulation_sub_zero_abs_div_lt {𝒦 α β s σ_sign : ℝ} (hs : s ≠ 0)
    (hD : 0 < discriminant α β s) (hsign : 𝒦 * s < 0) (hσ : σ_sign = 1 ∨ σ_sign = -1)
    (φ₀ : ℝ) {X : ℝ} (hX : X ≠ 0) :
    |(phaseModulation 𝒦 α β s σ_sign φ₀ X - φ₀) / X| <
      max |conjugateRootMinus α β s| |conjugateRootPlus α β s| := by
  let Q₁ := conjugateRootMinus α β s; let Q₂ := conjugateRootPlus α β s
  let φ := phaseModulation 𝒦 α β s σ_sign φ₀
  have hderiv : ∀ x, HasDerivAt φ (repairedHeteroclinic 𝒦 α β s σ_sign x) x :=
    phaseModulation_hasDerivAt hs hD hsign φ₀
  have hcont : Continuous φ := continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt
  have hφ0 : φ 0 = φ₀ := by dsimp [φ, phaseModulation]; simp
  obtain ⟨Y, hY⟩ : ∃ Y, (φ X - φ₀) / X = repairedHeteroclinic 𝒦 α β s σ_sign Y := by
    rw [← hφ0]; rcases lt_or_gt_of_ne hX with h | h
    · obtain ⟨Y, _, hY⟩ := exists_hasDerivAt_eq_slope φ _ h hcont.continuousOn
        (fun x _ ↦ hderiv x)
      exact ⟨Y, by rw [hY]; field_simp [sub_ne_zero.mpr h.ne']; ring⟩
    · obtain ⟨Y, _, hY⟩ := exists_hasDerivAt_eq_slope φ _ h hcont.continuousOn
        (fun x _ ↦ hderiv x)
      exact ⟨Y, by rw [hY, sub_zero]⟩
  have hmem := repairedHeteroclinic_mem_Ioo (𝒦 := 𝒦) hs hD hσ Y; rw [hY]
  exact abs_lt.mpr ⟨by linarith [hmem.1, neg_abs_le Q₁, le_max_left |Q₁| |Q₂|],
    by linarith [hmem.2, le_abs_self Q₂, le_max_right |Q₁| |Q₂|]⟩

/-- Vanishing of the phase ratio `|φ(ε x) / (k₀ x)| → 0` as `ε → 0` for `φ₀ = 0`. -/
theorem phaseModulation_ratio_tendsto_zero {𝒦 α β s σ_sign k₀ x : ℝ} (hs : s ≠ 0)
    (hD : 0 < discriminant α β s) (hsign : 𝒦 * s < 0) (hσ : σ_sign = 1 ∨ σ_sign = -1)
    (hk₀ : k₀ ≠ 0) (hx : x ≠ 0) :
    Tendsto (fun ε ↦ |phaseModulation 𝒦 α β s σ_sign 0 (ε * x) / (k₀ * x)|) (𝓝 0) (𝓝 0) := by
  let M := max |conjugateRootMinus α β s| |conjugateRootPlus α β s|
  have hle : ∀ ε : ℝ, |phaseModulation 𝒦 α β s σ_sign 0 (ε * x) / (k₀ * x)| ≤ M / |k₀| * |ε| := by
    intro ε; rcases eq_or_ne ε 0 with rfl | hε
    · simp [phaseModulation]
    · have hbd := phaseModulation_sub_zero_abs_div_lt (𝒦 := 𝒦) hs hD hsign hσ 0
        (mul_ne_zero hε hx); rw [sub_zero] at hbd
      rw [show |phaseModulation 𝒦 α β s σ_sign 0 (ε * x) / (k₀ * x)| =
          |phaseModulation 𝒦 α β s σ_sign 0 (ε * x) / (ε * x)| * (|ε| / |k₀|) by
        rw [← abs_div, ← abs_mul]; congr 1; field_simp]
      calc _ ≤ M * (|ε| / |k₀|) := mul_le_mul_of_nonneg_right hbd.le (by positivity)
        _ = M / |k₀| * |ε| := by ring
  have hlim : Tendsto (fun ε : ℝ ↦ M / |k₀| * |ε|) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M / |k₀|)).mul
      (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ abs_nonneg _) hle

private lemma tendsto_log_cosh_div_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ Real.log (Real.cosh (c * x)) / x) atTop (𝓝 c) := by
  have hlo : ∀ᶠ x : ℝ in atTop, c - Real.log 2 / x ≤ Real.log (Real.cosh (c * x)) / x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h1 := Real.abs_sub_log_two_le_log_cosh (c * x); rw [abs_of_pos (mul_pos hc hx)] at h1
    simpa [sub_div, mul_div_cancel_right₀ _ hx.ne'] using div_le_div_of_nonneg_right h1 hx.le
  have hhi : ∀ᶠ x : ℝ in atTop, Real.log (Real.cosh (c * x)) / x ≤ c := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hcosh : Real.cosh (c * x) ≤ Real.exp (c * x) := by
      rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr
        (show -(c * x) ≤ c * x by linarith [mul_pos hc hx])]
    have hlog := Real.log_le_log (Real.cosh_pos _) hcosh
    rw [Real.log_exp] at hlog; exact (div_le_iff₀ hx).mpr (by linarith)
  have hlim : Tendsto (fun x : ℝ ↦ c - Real.log 2 / x) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).sub
      ((tendsto_const_nhds (x := Real.log 2)).div_atTop (tendsto_id : Tendsto id atTop atTop))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hlo hhi

private lemma phaseModulation_ratio_of_tendsto {𝒦 α β s σ_sign ε k₀ φ₀ L : ℝ}
    {l : Filter ℝ} (hs : s ≠ 0) (hD : 0 < discriminant α β s) (hsign : 𝒦 * s < 0)
    (hk₀ : k₀ ≠ 0) (hlog : Tendsto (fun x : ℝ ↦ Real.log (Real.cosh (repairedDecayRate 𝒦 s
      (conjugateRootMinus α β s) (conjugateRootPlus α β s) * ε * x)) / x) l (𝓝 L))
    (hφ : Tendsto (fun x : ℝ ↦ φ₀ / k₀ / x) l (𝓝 0)) (hne : ∀ᶠ x : ℝ in l, x ≠ 0) :
    Tendsto (fun x ↦ phaseModulation 𝒦 α β s σ_sign φ₀ (ε * x) / (k₀ * x)) l
      (𝓝 ((conjugateRootMinus α β s + conjugateRootPlus α β s) / 2 * ε / k₀ +
        σ_sign * (conjugateRootPlus α β s - conjugateRootMinus α β s) /
          (2 * repairedDecayRate 𝒦 s (conjugateRootMinus α β s) (conjugateRootPlus α β s) *
            k₀) * L)) := by
  let Q₁ := conjugateRootMinus α β s; let Q₂ := conjugateRootPlus α β s
  let δ := repairedDecayRate 𝒦 s Q₁ Q₂; have hδ : δ ≠ 0 := (delta_pos hs hD hsign).ne'
  have hsum := ((tendsto_const_nhds (x := (Q₁ + Q₂) / 2 * ε / k₀)).add
    (hlog.const_mul (σ_sign * (Q₂ - Q₁) / (2 * δ * k₀)))).add hφ
  rw [add_zero] at hsum; refine hsum.congr' ?_
  filter_upwards [hne] with x hx0; dsimp [phaseModulation, Q₁, Q₂, δ]; field_simp

/-- Large-`x` asymptotic slope of `φ(ε x) / (k₀ x)` as `x → +∞`. -/
theorem phaseModulation_ratio_tendsto_atTop {𝒦 α β s σ_sign ε k₀ φ₀ : ℝ} (hs : s ≠ 0)
    (hD : 0 < discriminant α β s) (hsign : 𝒦 * s < 0) (hε : 0 < ε) (hk₀ : k₀ ≠ 0) :
    Tendsto (fun x ↦ phaseModulation 𝒦 α β s σ_sign φ₀ (ε * x) / (k₀ * x)) atTop
      (𝓝 (ε * ((conjugateRootMinus α β s + conjugateRootPlus α β s) / 2 +
        σ_sign * (conjugateRootPlus α β s - conjugateRootMinus α β s) / 2) / k₀)) := by
  have hδ := delta_pos hs hD hsign
  have h := phaseModulation_ratio_of_tendsto (𝒦 := 𝒦) (α := α) (β := β) (s := s)
    (σ_sign := σ_sign) (ε := ε) (k₀ := k₀) (φ₀ := φ₀) hs hD hsign hk₀
    (by simpa only [mul_assoc] using tendsto_log_cosh_div_atTop (mul_pos hδ hε))
    ((tendsto_const_nhds (x := φ₀ / k₀)).div_atTop (tendsto_id : Tendsto id atTop atTop))
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ hx.ne')
  convert h using 2; field_simp [hδ.ne']

/-- Large-`x` asymptotic slope of `φ(ε x) / (k₀ x)` as `x → -∞`. -/
theorem phaseModulation_ratio_tendsto_atBot {𝒦 α β s σ_sign ε k₀ φ₀ : ℝ} (hs : s ≠ 0)
    (hD : 0 < discriminant α β s) (hsign : 𝒦 * s < 0) (hε : 0 < ε) (hk₀ : k₀ ≠ 0) :
    Tendsto (fun x ↦ phaseModulation 𝒦 α β s σ_sign φ₀ (ε * x) / (k₀ * x)) atBot
      (𝓝 (ε * ((conjugateRootMinus α β s + conjugateRootPlus α β s) / 2 -
        σ_sign * (conjugateRootPlus α β s - conjugateRootMinus α β s) / 2) / k₀)) := by
  have hδ := delta_pos hs hD hsign
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (Real.cosh (repairedDecayRate 𝒦 s
      (conjugateRootMinus α β s) (conjugateRootPlus α β s) * ε * x)) / x)
      atBot (𝓝 (-(repairedDecayRate 𝒦 s (conjugateRootMinus α β s)
        (conjugateRootPlus α β s) * ε))) := by
    refine ((tendsto_log_cosh_div_atTop (mul_pos hδ hε)).comp
      tendsto_neg_atBot_atTop).neg.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x _
    simp only [Function.comp_apply, mul_neg, Real.cosh_neg]; ring
  have h := phaseModulation_ratio_of_tendsto (𝒦 := 𝒦) (α := α) (β := β) (s := s)
    (σ_sign := σ_sign) (ε := ε) (k₀ := k₀) (φ₀ := φ₀) hs hD hsign hk₀ hlog
    ((tendsto_const_nhds (x := φ₀ / k₀)).div_atBot (tendsto_id : Tendsto id atBot atBot))
    ((eventually_lt_atBot (0 : ℝ)).mono fun _ hx ↦ hx.ne)
  convert h using 2; field_simp [hδ.ne']; ring

/-! ### Bridge to `ODE.heteroclinicSol` -/

/-- Shifted double-well potential aligned with `ODE.heteroclinicSol` at energy `E = 0`. -/
noncomputable def unfoldedShiftedPotential (𝒦 α β s y : ℝ) : ℝ :=
  (s / (2 * 𝒦)) * (((conjugateRootPlus α β s - conjugateRootMinus α β s) / 2) ^ 2 - y ^ 2) ^ 2
theorem unfoldedShiftedPotential_def (𝒦 α β s : ℝ) : unfoldedShiftedPotential 𝒦 α β s =
    fun y ↦ (s / (2 * 𝒦)) *
      (((conjugateRootPlus α β s - conjugateRootMinus α β s) / 2) ^ 2 - y ^ 2) ^ 2 := by rfl
@[simp] theorem unfoldedShiftedPotential_apply (𝒦 α β s y : ℝ) :
    unfoldedShiftedPotential 𝒦 α β s y = (s / (2 * 𝒦)) *
      (((conjugateRootPlus α β s - conjugateRootMinus α β s) / 2) ^ 2 - y ^ 2) ^ 2 := by rfl

private noncomputable def unfoldedShiftedForce (𝒦 α β s y : ℝ) : ℝ :=
  (s / 𝒦) * y * (((conjugateRootPlus α β s - conjugateRootMinus α β s) / 2) ^ 2 - y ^ 2)

private lemma unfoldedShiftedForce_eq {𝒦 α β s : ℝ} (hs : s ≠ 0) (h𝒦 : 𝒦 ≠ 0)
    (hD : 0 ≤ discriminant α β s) (q : ℝ) :
    -(α * q + 1 / 2 * β * q ^ 2 + s * q ^ 3 + conjugateActionI α β s) / 𝒦 =
      unfoldedShiftedForce 𝒦 α β s
        (q - (conjugateRootMinus α β s + conjugateRootPlus α β s) / 2) := by
  rw [show α * q + 1 / 2 * β * q ^ 2 + s * q ^ 3 + conjugateActionI α β s =
      conjugateActionI α β s + α * q + 1 / 2 * β * q ^ 2 + s * q ^ 3 by ring,
    deriv_unfoldedPotential_factor α β hs hD q]
  dsimp [unfoldedShiftedForce]; field_simp; ring

private lemma unfoldedShiftedEnergy_eq {𝒦 α β s : ℝ} (hs : s ≠ 0) (h𝒦 : 𝒦 ≠ 0)
    (hD : 0 ≤ discriminant α β s) (q q' : ℝ) :
    q' ^ 2 + unfoldedShiftedPotential 𝒦 α β s
        (q - (conjugateRootMinus α β s + conjugateRootPlus α β s) / 2) =
      (2 / 𝒦) * (normalFormHamiltonian 𝒦 (conjugateActionI α β s) α β s q q' -
        conjugateEnergyLevel α β s) := by
  have hpot := unfoldedPotential_sub_conjugateEnergyLevel α β hs hD q
  dsimp [normalFormHamiltonian] at *; rw [add_sub_assoc, hpot]
  dsimp [unfoldedShiftedPotential]; field_simp; ring

private lemma unfoldedShifted_setup {𝒦 α β s : ℝ} (hs : s ≠ 0) (h𝒦 : 𝒦 ≠ 0)
    (hD : 0 < discriminant α β s) (hsign : 𝒦 * s < 0) :
    let c := (conjugateRootPlus α β s - conjugateRootMinus α β s) / 2
    let U := unfoldedShiftedPotential 𝒦 α β s; let Q := unfoldedShiftedForce 𝒦 α β s
    0 < c ∧ (∀ x, HasDerivAt U (-2 * Q x) x) ∧ (∀ x, U (-x) = U x) ∧
      (∀ x ∈ Ico 0 c, U x < 0) ∧ Tendsto (ODE.quadratureTime U 0 0) (𝓝[<] c) atTop := by
  intro c U Q
  have hc : 0 < c := by
    have := (conjugateRootMinus_lt_conjugateRootPlus_iff α β hs).mpr hD; dsimp [c]; linarith
  have hpos := (abs_div_mul_neg two_pos hsign).1
  have hneg : s / (2 * 𝒦) < 0 := by rw [neg_div] at hpos; linarith
  have hU : ∀ x, HasDerivAt U (-2 * Q x) x := fun x ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ c ^ 2 - u ^ 2) (-2 * x) x := by
      convert (hasDerivAt_const x (c ^ 2)).fun_sub (hasDerivAt_pow 2 x) using 1; ring
    have h2 := (h1.fun_pow 2).const_mul (s / (2 * 𝒦)); change HasDerivAt U _ x at h2
    convert h2 using 1; dsimp [Q, unfoldedShiftedForce]; norm_num; field_simp; ring
  have hlt : ∀ x ∈ Ico 0 c, U x < 0 := fun x hx ↦ mul_neg_of_neg_of_pos hneg
    (sq_pos_of_pos (by change 0 < c ^ 2 - x ^ 2; nlinarith [hx.1, hx.2]))
  refine ⟨hc, hU, fun x ↦ by dsimp [U, unfoldedShiftedPotential]; ring, hlt,
    ODE.tendsto_quadratureTime_atTop_of_le_sq
      (continuous_iff_continuousAt.mpr fun x ↦ (hU x).continuousAt) hlt
      ⟨-s / (2 * 𝒦) * 4 * c ^ 2, by positivity, 0, ⟨le_rfl, hc⟩, fun u hu ↦ ?_⟩⟩
  rw [show 0 - U u = (-s / (2 * 𝒦)) * (c + u) ^ 2 * (c - u) ^ 2 by
    dsimp [U, unfoldedShiftedPotential]; ring, show -s / (2 * 𝒦) * 4 * c ^ 2 * (c - u) ^ 2 =
    (-s / (2 * 𝒦)) * (4 * c ^ 2) * (c - u) ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith [hu.1, hu.2])
    hpos.le) (sq_nonneg _)

/-- Exact identification of `repairedHeteroclinic` with `ODE.heteroclinicSol` under mean shift. -/
theorem repairedHeteroclinic_eq_heteroclinicSol {𝒦 α β s σ_sign : ℝ} (hs : s ≠ 0) (h𝒦 : 𝒦 ≠ 0)
    (hD : 0 < discriminant α β s) (hsign : 𝒦 * s < 0) (hσ : σ_sign = 1 ∨ σ_sign = -1)
    (X : ℝ) : repairedHeteroclinic 𝒦 α β s σ_sign X =
      (conjugateRootMinus α β s + conjugateRootPlus α β s) / 2 +
        ODE.heteroclinicSol (unfoldedShiftedPotential 𝒦 α β s) 0
          ((conjugateRootPlus α β s - conjugateRootMinus α β s) / 2) (σ_sign * X) := by
  let Q₁ := conjugateRootMinus α β s; let Q₂ := conjugateRootPlus α β s
  let M := (Q₁ + Q₂) / 2; let c := (Q₂ - Q₁) / 2
  let U := unfoldedShiftedPotential 𝒦 α β s; let Q := unfoldedShiftedForce 𝒦 α β s
  obtain ⟨hc, hU, hUeven, hlt, hdiv⟩ := unfoldedShifted_setup hs h𝒦 hD hsign
  have hUcont : Continuous U := continuous_iff_continuousAt.mpr fun x ↦ (hU x).continuousAt
  have hpos_branch : ∀ t, repairedHeteroclinic 𝒦 α β s 1 t - M = ODE.heteroclinicSol U 0 c t := by
    let v : ℝ → ℝ := fun t ↦ repairedHeteroclinic 𝒦 α β s 1 t - M
    let v' : ℝ → ℝ := deriv (repairedHeteroclinic 𝒦 α β s 1)
    have hv : ∀ t, HasDerivAt v (v' t) t := fun t ↦ by
      dsimp [v']; rw [repairedHeteroclinic_deriv hsign (Or.inl rfl) t]
      simpa only [sub_zero] using (repairedHeteroclinic_hasDerivAt (α := α) (β := β) hsign
        (Or.inl rfl) t).fun_sub (hasDerivAt_const t M)
    have hv' : ∀ t, HasDerivAt v' (Q (v t)) t := fun t ↦ by
      have h := repairedHeteroclinic_hasDerivAt_deriv hs h𝒦 hD.le hsign (Or.inl rfl) t
      dsimp only at h; rwa [unfoldedShiftedForce_eq hs h𝒦 hD.le] at h
    have hv0 : v 0 = 0 := by dsimp [v, M, Q₁, Q₂, repairedHeteroclinic]; simp
    have hv'0 : 0 < v' 0 := by
      have h := repairedHeteroclinic_deriv (α := α) (β := β) hsign (Or.inl rfl) 0
      rw [show repairedHeteroclinic 𝒦 α β s 1 0 = M by
        dsimp [M, Q₁, Q₂, repairedHeteroclinic]; simp] at h
      dsimp [v']; rw [h, one_mul, mul_assoc,
        show (M - Q₁) * (Q₂ - M) = c ^ 2 by dsimp [M, c]; ring]
      exact mul_pos (Real.sqrt_pos.mpr (abs_div_mul_neg two_pos hsign).1) (sq_pos_of_pos hc)
    have hE0 : v' 0 ^ 2 + U (v 0) = 0 := by
      rw [show v' 0 ^ 2 + U (v 0) = _ from unfoldedShiftedEnergy_eq hs h𝒦 hD.le _ _,
        repairedHeteroclinic_normalFormHamiltonian hs h𝒦 hD.le hsign (Or.inl rfl) 0,
        sub_self, mul_zero]
    obtain ⟨_, s₀, hs₀⟩ := ODE.heteroclinicSol_unique_shift_of_pos hc hU hUeven hlt hdiv
      hv hv' hE0 (by rw [hv0]; exact ⟨by linarith, hc⟩) hv'0
    have hs0 : s₀ = 0 := by
      have h0 := hs₀ 0; rw [hv0] at h0
      linarith [(ODE.strictMono_heteroclinicSol hc hUcont hlt hdiv).injective
        (h0.symm.trans (ODE.heteroclinicSol_zero hc hUcont hlt).symm)]
    intro t; change v t = _; rw [hs₀ t, hs0, sub_zero]
  rcases hσ with rfl | rfl
  · rw [one_mul]; dsimp [M] at hpos_branch; linarith [hpos_branch X]
  · have hneg_b : repairedHeteroclinic 𝒦 α β s (-1) X - M =
        -(repairedHeteroclinic 𝒦 α β s 1 X - M) := by dsimp [repairedHeteroclinic, M]; ring
    rw [neg_one_mul, ODE.heteroclinicSol_neg hc hUcont hlt X, ← hpos_branch X]
    dsimp [M] at hneg_b ⊢; linarith

/-- Unconditional shift-uniqueness for normal-form heteroclinic orbits via
`ODE.heteroclinicSol_unique_shift`. -/
theorem secondOrderODE_unique_shift_repairedHeteroclinic {𝒦 α β s : ℝ} {q q' : ℝ → ℝ} {t₀ : ℝ}
    (hs : s ≠ 0) (h𝒦 : 𝒦 ≠ 0) (hD : 0 < discriminant α β s) (hsign : 𝒦 * s < 0)
    (hq : ∀ t, HasDerivAt q (q' t) t) (hq' : ∀ t, HasDerivAt q'
      (-(α * q t + (1 / 2) * β * q t ^ 2 + s * q t ^ 3 + conjugateActionI α β s) / 𝒦) t)
    (hE₀ : normalFormHamiltonian 𝒦 (conjugateActionI α β s) α β s (q t₀) (q' t₀) =
      conjugateEnergyLevel α β s)
    (ht₀ : q t₀ ∈ Ioo (conjugateRootMinus α β s) (conjugateRootPlus α β s)) :
    ∃ s₀ : ℝ, (∀ t, q t = repairedHeteroclinic 𝒦 α β s 1 (t - s₀)) ∨
      (∀ t, q t = repairedHeteroclinic 𝒦 α β s (-1) (t - s₀)) := by
  let Q₁ := conjugateRootMinus α β s; let Q₂ := conjugateRootPlus α β s
  let M := (Q₁ + Q₂) / 2; let c := (Q₂ - Q₁) / 2
  let U := unfoldedShiftedPotential 𝒦 α β s; let Q := unfoldedShiftedForce 𝒦 α β s
  obtain ⟨hc, hU, hUeven, hlt, hdiv⟩ := unfoldedShifted_setup hs h𝒦 hD hsign
  let v : ℝ → ℝ := fun t ↦ q t - M
  have hv : ∀ t, HasDerivAt v (q' t) t := fun t ↦ by
    simpa only [sub_zero] using (hq t).fun_sub (hasDerivAt_const t M)
  have hv' : ∀ t, HasDerivAt q' (Q (v t)) t := fun t ↦ by
    have h := hq' t; rwa [unfoldedShiftedForce_eq hs h𝒦 hD.le] at h
  have hEv : q' t₀ ^ 2 + U (v t₀) = 0 := by
    rw [show q' t₀ ^ 2 + U (v t₀) = _ from unfoldedShiftedEnergy_eq hs h𝒦 hD.le _ _,
      hE₀, sub_self, mul_zero]
  have hv0 : v t₀ ∈ Ioo (-c) c := ⟨by dsimp [v, M, c]; linarith [ht₀.1],
    by dsimp [v, M, c]; linarith [ht₀.2]⟩
  obtain ⟨s₀, hs₀⟩ := ODE.heteroclinicSol_unique_shift hc hU hUeven hlt hdiv hv hv' hEv hv0
  refine ⟨s₀, hs₀.imp (fun h t ↦ ?_) (fun h t ↦ ?_)⟩
  · rw [repairedHeteroclinic_eq_heteroclinicSol hs h𝒦 hD hsign (Or.inl rfl) (t - s₀), one_mul]
    have ht := h t; dsimp [v, M] at ht; linarith
  · rw [repairedHeteroclinic_eq_heteroclinicSol hs h𝒦 hD hsign (Or.inr rfl) (t - s₀),
      neg_one_mul, neg_sub]
    have ht := h t; dsimp [v, M] at ht; linarith

/-! ### Concrete non-vacuous parameter witness -/

/-- Jointly non-vacuous parameter witness at `(𝒦, α, β, s) = (-2, -3, 0, 1)` verifying all
standing assumptions, root values, ODE solutions, bridge to `ODE.heteroclinicSol`, and both
Case-1 counterexamples. -/
theorem heteroclinicUnfolding_nonvacuous_witness :
    let 𝒦 : ℝ := -2; let α : ℝ := -3; let β : ℝ := 0; let s : ℝ := 1
    let Ak : ℝ := -3; let Akk : ℝ := 0; let Akkk : ℝ := 6; let μ₄ : ℝ := -48
    (s ≠ 0 ∧ 𝒦 ≠ 0 ∧ 0 < discriminant α β s ∧ 𝒦 * s < 0 ∧
      2 * Ak * Akkk < Akk ^ 2 ∧ μ₄ * Akkk < 0) ∧
    (conjugateRootMinus α β s = -Real.sqrt 3 ∧ conjugateRootPlus α β s = Real.sqrt 3 ∧
      conjugateActionI α β s = 0 ∧ conjugateEnergyLevel α β s = -9 / 4 ∧
      repairedDecayRate 𝒦 s (conjugateRootMinus α β s) (conjugateRootPlus α β s) =
        Real.sqrt 3 / 2) ∧
    (∀ X : ℝ, unfoldedSecondOrderODE 𝒦 α β s 0 (repairedHeteroclinic 𝒦 α β s 1) X = 0 ∧
      unfoldedThirdOrderODE 𝒦 Akkk α β (repairedHeteroclinic 𝒦 α β s 1) X = 0 ∧
      repairedHeteroclinic 𝒦 α β s 1 X =
        ODE.heteroclinicSol (unfoldedShiftedPotential 𝒦 α β s) 0 (Real.sqrt 3) X) ∧
    (normalFormHamiltonian 𝒦 0 α β s 0
        (Real.sqrt (-s / (4 * 𝒦)) * (0 - (-Real.sqrt 3)) * (Real.sqrt 3 - 0)) ≠ -9 / 4 ∧
      unfoldedSecondOrderODE 𝒦 α β s 0 (literalHeteroclinic 𝒦 α β s 1) 1 ≠ 0) := by
  intro 𝒦 α β s Ak Akk Akkk μ₄
  have hD : 0 < discriminant α β s := by dsimp [discriminant, α, β, s]; norm_num
  have hQ₁ : conjugateRootMinus α β s = -Real.sqrt 3 := by
    dsimp [conjugateRootMinus, discriminant, α, β, s]; norm_num
  have hQ₂ : conjugateRootPlus α β s = Real.sqrt 3 := by
    dsimp [conjugateRootPlus, discriminant, α, β, s]; norm_num
  have hI : conjugateActionI α β s = 0 := by dsimp [conjugateActionI, α, β, s]; norm_num
  have hH : conjugateEnergyLevel α β s = -9 / 4 := by
    dsimp [conjugateEnergyLevel, α, β, s]; norm_num
  have hδ : repairedDecayRate 𝒦 s (conjugateRootMinus α β s) (conjugateRootPlus α β s) =
      Real.sqrt 3 / 2 := by
    rw [repairedDecayRate_eq_of_mul_neg (by norm_num : 𝒦 * s < 0), hQ₁, hQ₂,
      show (-s / (8 * 𝒦) : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  have hce := literal_ode_4_15_fails_conservation (𝒦 := 𝒦) (α := α) (β := β) (s := s)
    (σ_sign := 1) (q := 0) one_ne_zero (by norm_num) hD (by norm_num) (Or.inl rfl)
    ⟨by rw [hQ₁]; exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (by norm_num)),
      by rw [hQ₂]; exact Real.sqrt_pos.mpr (by norm_num)⟩
  rw [hI, hQ₁, hQ₂, hH, one_mul] at hce
  refine ⟨⟨one_ne_zero, by norm_num, hD, by norm_num, by norm_num, by norm_num⟩,
    ⟨hQ₁, hQ₂, hI, hH, hδ⟩, fun X ↦ ?_, ⟨hce.2, ?_⟩⟩
  · have h2 := repairedHeteroclinic_secondOrderODE (𝒦 := 𝒦) (α := α) (β := β) (s := s)
      (σ_sign := 1) one_ne_zero (by norm_num) hD.le (by norm_num) (Or.inl rfl) X
    have h3 := repairedHeteroclinic_thirdOrderODE (𝒦 := 𝒦) (α := α) (β := β) (s := s)
      (σ_sign := 1) one_ne_zero (by norm_num) hD.le (by norm_num) (Or.inl rfl) X
    have hb := repairedHeteroclinic_eq_heteroclinicSol (𝒦 := 𝒦) (α := α) (β := β) (s := s)
      (σ_sign := 1) one_ne_zero (by norm_num) hD (by norm_num) (Or.inl rfl) X
    rw [hI] at h2; rw [hQ₁, hQ₂, one_mul] at hb; simp only [sub_neg_eq_add] at hb
    rw [show -Real.sqrt 3 + Real.sqrt 3 = 0 by ring, zero_div, zero_add,
      show (Real.sqrt 3 + Real.sqrt 3) / 2 = Real.sqrt 3 by ring] at hb
    exact ⟨h2, by rwa [show (6 : ℝ) * s = Akkk by norm_num] at h3, hb⟩
  · have hlit := literal_tanh_4_16_witness.2.2.2.2; rwa [hI] at hlit

end Papers.arxiv_2602_05680
