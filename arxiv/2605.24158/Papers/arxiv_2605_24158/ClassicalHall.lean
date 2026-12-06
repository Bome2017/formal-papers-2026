module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Márkus, Katalin Gambár, "Quantized
   thermal current vortices", arXiv:2605.24158 (v1), https://arxiv.org/abs/2605.24158. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelPotential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Classical Thermal Hall Deflection and Larmor-Like Vortex Precession

This module formalizes Sections 2 and 3 of Ferenc Márkus and Katalin Gambár,
*Quantized thermal current vortices* (`arXiv:2605.24158v1`), establishing the Lorentz-like
thermal Hall deflection law on three-dimensional Euclidean space `MeasureTheory.Euclid3`, the
solenoidality (zero divergence) of the deflected thermal and entropy currents under steady-state
Fourier heat conduction in a homogeneous magnetic field, and the Larmor-like precession of a
self-deflecting transverse thermal current and convective velocity along circular orbits.

## Main declarations

* `Papers.arxiv_2605_24158.vecCross3`: Euclidean three-vector cross product on `Euclid3`.
* `Papers.arxiv_2605_24158.thermalHallAction`,
  `Papers.arxiv_2605_24158.thermalHallDeflectionRate`: Lorentz-like thermal Hall action
  $\mathbf{E} = \mathbf{B} \times \mathbf{J}_q$ and deflection rate
  $\varepsilon (\mathbf{B} \times \mathbf{J}_q)$.
* `Papers.arxiv_2605_24158.fourierHeatFlux`,
  `Papers.arxiv_2605_24158.transverseEntropyCurrent`: steady-state Fourier heat flux
  $\mathbf{J}_q = \kappa \nabla T$ and transverse entropy current $\mathbf{J}'_{s\perp} = T^{-1}
  \mathbf{J}'_\perp$.
* `Papers.arxiv_2605_24158.thermalHallDeflectionRate_of_pulse`,
  `Papers.arxiv_2605_24158.thermalHallDeflectionRate_axis_aligned`: impulse-to-rate derivation
  and axis-aligned evaluation $(0, \varepsilon B_0 J_0, 0)$.
* `Papers.arxiv_2605_24158.divReal_vecCross3`,
  `Papers.arxiv_2605_24158.curlReal_gradReal_eq_zero`,
  `Papers.arxiv_2605_24158.divReal_deflectedCurrent_eq_zero`,
  `Papers.arxiv_2605_24158.divReal_entropyCurrent_eq_zero`: vector-calculus cross-product
  divergence identity and solenoidality of deflected thermal and entropy currents.
* `Papers.arxiv_2605_24158.angularVelocityPrecession_of_angleChange`,
  `Papers.arxiv_2605_24158.larmorPrecession_eq`,
  `Papers.arxiv_2605_24158.convectiveVelocity_larmorPrecession`,
  `Papers.arxiv_2605_24158.larmorPrecession_normSq_const`,
  `Papers.arxiv_2605_24158.larmorPrecession_inner_magneticField_const`,
  `Papers.arxiv_2605_24158.circularVortexCurrent`,
  `Papers.arxiv_2605_24158.hasDerivAt_circularVortexCurrent`: Larmor-like precession of a
  self-deflecting transverse current and convective velocity, conservation of speed and magnetic
  projection, and explicit circular vortex trajectory.

## Source correspondence

Corresponds to `Quantized_thermal_current_vortices_3.tex`
(`arXiv:2605.24158v1`):
* Sec. 2:
  * Eq. (1) & Fig. 1:
    `thermalHallAction`, `thermalHallAction_orthogonal_magneticField`,
    `thermalHallAction_orthogonal_heatFlux`.
  * Eqs. (2)–(3) & Fig. 2: `thermalHallDeflectionRate`,
    `thermalHallDeflectionRate_of_pulse`, `thermalHallDeflectionRate_orthogonal_magneticField`,
    `thermalHallDeflectionRate_orthogonal_heatFlux`.
* Sec. 3:
  * Eq. (4): `fourierHeatFlux`.
  * Eqs. (5)–(7): `thermalHallDeflectionRate_axis_aligned`.
  * Eq. (8): `divReal_vecCross3`,
    `curlReal_gradReal_eq_zero`, `divReal_deflectedCurrent_eq_zero`.
  * Eqs. (9)–(13) & Fig. 3:
    `angularVelocityPrecession_of_angleChange`, `larmorPrecession_eq`,
    `convectiveVelocity_larmorPrecession`, `larmorPrecession_normSq_const`,
    `larmorPrecession_inner_magneticField_const`, `circularVortexCurrent`,
    `norm_circularVortexCurrent`, `hasDerivAt_circularVortexCurrent`.
  * Eqs. (14)–(15): `transverseEntropyCurrent`, `divReal_entropyCurrent_eq_zero`.
-/

public section

namespace Papers.arxiv_2605_24158

open MeasureTheory Real
open scoped RealInnerProductSpace

/-- Cross product $\mathbf{a} \times \mathbf{b}$ on three-dimensional Euclidean space `Euclid3`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def vecCross3 (a b : Euclid3) : Euclid3 :=
  WithLp.toLp 2 (crossProduct a.ofLp b.ofLp)

/-- Unfolding lemma for `vecCross3`. -/
lemma vecCross3_def (a b : Euclid3) :
    vecCross3 a b = WithLp.toLp 2 (crossProduct a.ofLp b.ofLp) := rfl

@[simp] lemma vecCross3_apply_zero (a b : Euclid3) :
    vecCross3 a b 0 = a 1 * b 2 - a 2 * b 1 := rfl

@[simp] lemma vecCross3_apply_one (a b : Euclid3) :
    vecCross3 a b 1 = a 2 * b 0 - a 0 * b 2 := rfl

@[simp] lemma vecCross3_apply_two (a b : Euclid3) :
    vecCross3 a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

/-- Scalar multiplication in the left argument of `vecCross3`. -/
@[simp] lemma smul_vecCross3 (c : ℝ) (a b : Euclid3) :
    vecCross3 (c • a) b = c • vecCross3 a b := by
  ext j; fin_cases j <;> simp <;> ring

/-- Scalar multiplication in the right argument of `vecCross3`. -/
@[simp] lemma vecCross3_smul (c : ℝ) (a b : Euclid3) :
    vecCross3 a (c • b) = c • vecCross3 a b := by
  ext j; fin_cases j <;> simp <;> ring

/-- The cross product is orthogonal to its first argument. -/
lemma inner_left_vecCross3 (a b : Euclid3) :
    ⟪a, vecCross3 a b⟫ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_three, vecCross3_apply_zero, vecCross3_apply_one, vecCross3_apply_two]
  ring

/-- The cross product is orthogonal to its second argument. -/
lemma inner_right_vecCross3 (a b : Euclid3) :
    ⟪b, vecCross3 a b⟫ = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_three, vecCross3_apply_zero, vecCross3_apply_one, vecCross3_apply_two]
  ring

/-- Thermal Hall action field $\mathbf{E} = \mathbf{B} \times \mathbf{J}_q$ exerted by a magnetic
induction $\mathbf{B}$ on a thermal current density $\mathbf{J}_q$ (Eq. (1)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def thermalHallAction (B Jq : Euclid3) : Euclid3 :=
  vecCross3 B Jq

/-- Unfolding lemma for `thermalHallAction`. -/
lemma thermalHallAction_def (B Jq : Euclid3) :
    thermalHallAction B Jq = vecCross3 B Jq := rfl

/-- Orthogonality of the thermal Hall action field $\mathbf{E} = \mathbf{B} \times \mathbf{J}_q$
to the magnetic induction $\mathbf{B}$ (Fig. 1). -/
lemma thermalHallAction_orthogonal_magneticField (B Jq : Euclid3) :
    ⟪B, thermalHallAction B Jq⟫ = 0 :=
  inner_left_vecCross3 B Jq

/-- Orthogonality of the thermal Hall action field $\mathbf{E} = \mathbf{B} \times \mathbf{J}_q$
to the longitudinal thermal current $\mathbf{J}_q$ (Fig. 1). -/
lemma thermalHallAction_orthogonal_heatFlux (B Jq : Euclid3) :
    ⟪Jq, thermalHallAction B Jq⟫ = 0 :=
  inner_right_vecCross3 B Jq

/-- Deflection rate $\varepsilon (\mathbf{B} \times \mathbf{J}_q)$ of the transverse thermal
current in a magnetic field $\mathbf{B}$ with coupling parameter $\varepsilon$ (Eq. (3)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def thermalHallDeflectionRate (ε : ℝ) (B Jq : Euclid3) : Euclid3 :=
  ε • thermalHallAction B Jq

/-- Unfolding lemma for `thermalHallDeflectionRate`. -/
lemma thermalHallDeflectionRate_def (ε : ℝ) (B Jq : Euclid3) :
    thermalHallDeflectionRate ε B Jq = ε • vecCross3 B Jq := rfl

/-- Orthogonality of the deflection rate $\varepsilon (\mathbf{B} \times \mathbf{J}_q)$ to the
magnetic induction $\mathbf{B}$ (Fig. 2). -/
lemma thermalHallDeflectionRate_orthogonal_magneticField (ε : ℝ) (B Jq : Euclid3) :
    ⟪B, thermalHallDeflectionRate ε B Jq⟫ = 0 := by
  rw [thermalHallDeflectionRate_def, inner_smul_right, inner_left_vecCross3, mul_zero]

/-- Orthogonality of the deflection rate $\varepsilon (\mathbf{B} \times \mathbf{J}_q)$ to the
incident heat current $\mathbf{J}_q$ (Fig. 2). -/
lemma thermalHallDeflectionRate_orthogonal_heatFlux (ε : ℝ) (B Jq : Euclid3) :
    ⟪Jq, thermalHallDeflectionRate ε B Jq⟫ = 0 := by
  rw [thermalHallDeflectionRate_def, inner_smul_right, inner_right_vecCross3, mul_zero]

/-- Derivation of the thermal Hall deflection rate $\Delta \mathbf{J}_\perp / \Delta t =
\varepsilon (\mathbf{B} \times \mathbf{J}_q)$ from the action law
$\mathbf{E} = \mathbf{B} \times \mathbf{J}_q$ and the impulse relation
$\mathbf{E} \Delta t = \varepsilon^{-1} \Delta \mathbf{J}_\perp$ (Eqs. (1)–(3)). -/
theorem thermalHallDeflectionRate_of_pulse {ε Δt : ℝ} (hε : ε ≠ 0) (hΔt : Δt ≠ 0)
    {B Jq E ΔJperp : Euclid3} (hAction : E = thermalHallAction B Jq)
    (hPulse : Δt • E = ε⁻¹ • ΔJperp) :
    Δt⁻¹ • ΔJperp = thermalHallDeflectionRate ε B Jq := by
  have h1 : ε • (Δt • E) = ΔJperp := by
    rw [hPulse, smul_smul, mul_inv_cancel₀ hε, one_smul]
  calc
    Δt⁻¹ • ΔJperp = Δt⁻¹ • (ε • (Δt • E)) := by rw [h1]
    _ = (Δt⁻¹ * (ε * Δt)) • E := by rw [smul_smul, smul_smul, mul_assoc]
    _ = ε • E := by
      congr 1
      field_simp [hΔt]
    _ = thermalHallDeflectionRate ε B Jq := by
      rw [thermalHallAction_def] at hAction
      rw [thermalHallDeflectionRate_def, hAction]

/-- Evaluation of the thermal Hall deflection rate for an out-of-plane magnetic field
$\mathbf{B} = (0, 0, B_0)$ and longitudinal thermal current $\mathbf{J}_q = (J_0, 0, 0)$,
yielding $(0, \varepsilon B_0 J_0, 0)$ (Eqs. (5)–(7)). -/
theorem thermalHallDeflectionRate_axis_aligned (ε B₀ J₀ : ℝ) :
    thermalHallDeflectionRate ε (WithLp.toLp 2 ![0, 0, B₀]) (WithLp.toLp 2 ![J₀, 0, 0]) =
      WithLp.toLp 2 ![0, ε * B₀ * J₀, 0] := by
  ext j
  fin_cases j <;> simp [thermalHallDeflectionRate_def, mul_assoc]

/-- Fourier's law $\mathbf{J}_q(x) = \kappa \nabla T(x)$ expressing steady-state heat flux in
terms of thermal conductivity $\kappa$ and temperature gradient $\nabla T$ (Eq. (4)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def fourierHeatFlux (κ : ℝ) (T : Euclid3 → ℝ) (x : Euclid3) : Euclid3 :=
  κ • gradReal T x

/-- Unfolding lemma for `fourierHeatFlux`. -/
lemma fourierHeatFlux_def (κ : ℝ) (T : Euclid3 → ℝ) (x : Euclid3) :
    fourierHeatFlux κ T x = κ • gradReal T x := rfl

private lemma differentiableAt_coord {F : Euclid3 → Euclid3} {x : Euclid3}
    (hF : DifferentiableAt ℝ F x) (j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ F y j) x := by
  simpa [Function.comp_def] using (EuclideanSpace.proj j).differentiableAt.comp x hF

private lemma partialDerivReal_mul_at {f g : Euclid3 → ℝ} {x : Euclid3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    partialDerivReal j (fun y ↦ f y * g y) x =
      partialDerivReal j f x * g x + f x * partialDerivReal j g x := by
  simp only [partialDerivReal_apply]
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma partialDerivReal_sub_at' {f g : Euclid3 → ℝ} {x : Euclid3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    partialDerivReal j (fun y ↦ f y - g y) x =
      partialDerivReal j f x - partialDerivReal j g x := by
  simp only [partialDerivReal_apply]
  rw [fderiv_fun_sub hf hg]
  simp

private lemma partialDerivReal_const_smul_at (c : ℝ) {f : Euclid3 → ℝ} {x : Euclid3}
    (hf : DifferentiableAt ℝ f x) (j : Fin 3) :
    partialDerivReal j (fun y ↦ c * f y) x = c * partialDerivReal j f x := by
  simp only [partialDerivReal_apply]
  rw [fderiv_const_mul hf]
  simp

/-- Pointwise scaling of `divReal` by a constant scalar $c \in \mathbb{R}$. -/
lemma divReal_const_smul (c : ℝ) {F : Euclid3 → Euclid3} {x : Euclid3}
    (hF : DifferentiableAt ℝ F x) :
    divReal (fun y ↦ c • F y) x = c * divReal F x := by
  rw [divReal_apply, divReal_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact partialDerivReal_const_smul_at c (differentiableAt_coord hF j) j

/-- Pointwise scaling of `curlReal` by a constant scalar $c \in \mathbb{R}$. -/
lemma curlReal_const_smul (c : ℝ) {F : Euclid3 → Euclid3} {x : Euclid3}
    (hF : DifferentiableAt ℝ F x) :
    curlReal (fun y ↦ c • F y) x = c • curlReal F x := by
  have hd : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ F y k) x := differentiableAt_coord hF
  ext j
  fin_cases j <;> dsimp
  · rw [fderiv_const_mul (hd 2), fderiv_const_mul (hd 1)]
    simp only [smul_apply, smul_eq_mul]; ring
  · rw [fderiv_const_mul (hd 0), fderiv_const_mul (hd 2)]
    simp only [smul_apply, smul_eq_mul]; ring
  · rw [fderiv_const_mul (hd 1), fderiv_const_mul (hd 0)]
    simp only [smul_apply, smul_eq_mul]; ring

/-- Vector-calculus identity $\mathrm{div}(\mathbf{B} \times \mathbf{J})(x) =
\langle \mathrm{curl}\,\mathbf{B}(x), \mathbf{J}(x) \rangle -
\langle \mathbf{B}(x), \mathrm{curl}\,\mathbf{J}(x) \rangle$ on `Euclid3` (Eq. (8)). -/
theorem divReal_vecCross3 {B J : Euclid3 → Euclid3} {x : Euclid3}
    (hB : DifferentiableAt ℝ B x) (hJ : DifferentiableAt ℝ J x) :
    divReal (fun y ↦ vecCross3 (B y) (J y)) x =
      ⟪curlReal B x, J x⟫ - ⟪B x, curlReal J x⟫ := by
  have hBd : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ B y k) x := differentiableAt_coord hB
  have hJd : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ J y k) x := differentiableAt_coord hJ
  rw [divReal_apply, Fin.sum_univ_three]
  simp only [vecCross3_apply_zero, vecCross3_apply_one, vecCross3_apply_two]
  have hd0 := partialDerivReal_sub_at' (f := fun y ↦ B y 1 * J y 2)
    (g := fun y ↦ B y 2 * J y 1) ((hBd 1).mul (hJd 2)) ((hBd 2).mul (hJd 1)) 0
  have hd1 := partialDerivReal_sub_at' (f := fun y ↦ B y 2 * J y 0)
    (g := fun y ↦ B y 0 * J y 2) ((hBd 2).mul (hJd 0)) ((hBd 0).mul (hJd 2)) 1
  have hd2 := partialDerivReal_sub_at' (f := fun y ↦ B y 0 * J y 1)
    (g := fun y ↦ B y 1 * J y 0) ((hBd 0).mul (hJd 1)) ((hBd 1).mul (hJd 0)) 2
  rw [hd0, hd1, hd2,
    partialDerivReal_mul_at (hBd 1) (hJd 2) 0,
    partialDerivReal_mul_at (hBd 2) (hJd 1) 0,
    partialDerivReal_mul_at (hBd 2) (hJd 0) 1,
    partialDerivReal_mul_at (hBd 0) (hJd 2) 1,
    partialDerivReal_mul_at (hBd 0) (hJd 1) 2,
    partialDerivReal_mul_at (hBd 1) (hJd 0) 2]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_three, curlReal_apply_zero, curlReal_apply_one, curlReal_apply_two]
  ring

private lemma partialDerivReal_comm_at' {f : Euclid3 → ℝ} {x : Euclid3}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    partialDerivReal i (partialDerivReal j f) x = partialDerivReal j (partialDerivReal i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hf_j : partialDerivReal j f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1) :=
    funext fun y ↦ partialDerivReal_apply j f y
  have hf_i : partialDerivReal i f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1) :=
    funext fun y ↦ partialDerivReal_apply i f y
  simp only [partialDerivReal_apply]
  rw [hf_j, hf_i]
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have h2 : fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h1, h2]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq _ _

/-- The curl of a $C^2$ gradient field vanishes identically: $\mathrm{curl}(\nabla T)(x) = 0$. -/
theorem curlReal_gradReal_eq_zero {T : Euclid3 → ℝ} {x : Euclid3} (hT : ContDiffAt ℝ 2 T x) :
    curlReal (gradReal T) x = 0 := by
  ext j
  fin_cases j <;> dsimp
  · exact sub_eq_zero.mpr (partialDerivReal_comm_at' hT 1 2)
  · exact sub_eq_zero.mpr (partialDerivReal_comm_at' hT 2 0)
  · exact sub_eq_zero.mpr (partialDerivReal_comm_at' hT 0 1)

/-- The curl of a constant vector field vanishes: $\mathrm{curl}(y \mapsto \mathbf{B}_0)(x) = 0$. -/
theorem curlReal_const_eq_zero (B₀ x : Euclid3) :
    curlReal (fun _ ↦ B₀) x = 0 := by
  ext j
  fin_cases j <;> simp [partialDerivReal_apply]

private lemma differentiableAt_euclid3 {F : Euclid3 → Euclid3} {x : Euclid3}
    (hF : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ F y j) x) :
    DifferentiableAt ℝ F x := by
  have hpi : DifferentiableAt ℝ (fun y ↦ (F y).ofLp) x := differentiableAt_pi.mpr hF
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.differentiableAt.comp x
    hpi

private lemma differentiableAt_gradReal {T : Euclid3 → ℝ} {x : Euclid3}
    (hT : ContDiffAt ℝ 2 T x) : DifferentiableAt ℝ (gradReal T) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ T) x :=
    (hT.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine differentiableAt_euclid3 fun j ↦ ?_
  have hj : (fun y ↦ gradReal T y j) =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘ fderiv ℝ T :=
    funext fun y ↦ partialDerivReal_apply j T y
  rw [hj]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).differentiableAt.comp x hd

private lemma differentiableAt_vecCross3 {B J : Euclid3 → Euclid3} {x : Euclid3}
    (hB : DifferentiableAt ℝ B x) (hJ : DifferentiableAt ℝ J x) :
    DifferentiableAt ℝ (fun y ↦ vecCross3 (B y) (J y)) x := by
  have hBd : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ B y k) x := differentiableAt_coord hB
  have hJd : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ J y k) x := differentiableAt_coord hJ
  refine differentiableAt_euclid3 fun j ↦ ?_
  fin_cases j <;> dsimp
  · exact ((hBd 1).mul (hJd 2)).sub ((hBd 2).mul (hJd 1))
  · exact ((hBd 2).mul (hJd 0)).sub ((hBd 0).mul (hJd 2))
  · exact ((hBd 0).mul (hJd 1)).sub ((hBd 1).mul (hJd 0))

/-- Divergence-free deflected thermal current (Eq. (8)): for a spatially homogeneous magnetic
field $\mathbf{B}_0$ and steady-state Fourier heat flux $\mathbf{J}_q = \kappa \nabla T$ with
uniform thermal conductivity $\kappa$ and $C^2$ temperature field $T$, the deflected current
$\mathbf{J}_\perp(y) = \varepsilon (\mathbf{B}_0 \times \mathbf{J}_q(y))$ is source-free:
$\mathrm{div}\,\mathbf{J}_\perp(x) = 0$. -/
theorem divReal_deflectedCurrent_eq_zero (ε κ : ℝ) (B₀ : Euclid3) {T : Euclid3 → ℝ} {x : Euclid3}
    (hT : ContDiffAt ℝ 2 T x) :
    divReal (fun y ↦ thermalHallDeflectionRate ε B₀ (fourierHeatFlux κ T y)) x = 0 := by
  have hgrad : DifferentiableAt ℝ (gradReal T) x := differentiableAt_gradReal hT
  have hflux : DifferentiableAt ℝ (fourierHeatFlux κ T) x := hgrad.const_smul κ
  have hcross : DifferentiableAt ℝ (fun y ↦ vecCross3 B₀ (fourierHeatFlux κ T y)) x :=
    differentiableAt_vecCross3 (differentiableAt_const B₀) hflux
  have hfun : (fun y ↦ thermalHallDeflectionRate ε B₀ (fourierHeatFlux κ T y)) =
      fun y ↦ ε • vecCross3 B₀ (fourierHeatFlux κ T y) := rfl
  have hflux_eq : fourierHeatFlux κ T = fun y ↦ κ • gradReal T y := rfl
  rw [hfun, divReal_const_smul ε hcross,
    divReal_vecCross3 (differentiableAt_const B₀) hflux,
    curlReal_const_eq_zero, hflux_eq, curlReal_const_smul κ hgrad, curlReal_gradReal_eq_zero hT]
  simp

/-- Transverse entropy current $\mathbf{J}'_{s\perp} = T^{-1} \mathbf{J}'_\perp$ associated with
a deflected thermal current $\mathbf{J}'_\perp$ at temperature $T$ (Eq. (14)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def transverseEntropyCurrent (T : ℝ) (J'perp : Euclid3) : Euclid3 :=
  T⁻¹ • J'perp

/-- Unfolding lemma for `transverseEntropyCurrent`. -/
lemma transverseEntropyCurrent_def (T : ℝ) (J'perp : Euclid3) :
    transverseEntropyCurrent T J'perp = T⁻¹ • J'perp := rfl

/-- Zero entropy production of the deflected vortex flow in an isothermal region (Eq. (15)):
for locally homogeneous temperature $T_0$, any differentiable divergence-free transverse thermal
current $\mathbf{J}'_\perp$ yields a divergence-free entropy current
$\mathrm{div}\,\mathbf{J}'_{s\perp}(x) = 0$. -/
theorem divReal_entropyCurrent_eq_zero (T₀ : ℝ) {J'perp : Euclid3 → Euclid3} {x : Euclid3}
    (hJ : DifferentiableAt ℝ J'perp x) (hdiv : divReal J'perp x = 0) :
    divReal (fun y ↦ transverseEntropyCurrent T₀ (J'perp y)) x = 0 := by
  have hfun : (fun y ↦ transverseEntropyCurrent T₀ (J'perp y)) = fun y ↦ T₀⁻¹ • J'perp y := rfl
  rw [hfun, divReal_const_smul T₀⁻¹ hJ, hdiv, mul_zero]

/-- Angular-velocity precession rate from an infinitesimal rotation angle
$\Delta \boldsymbol{\varphi} = \Delta t \, \boldsymbol{\omega}$ and
$\Delta \mathbf{J}'_\perp = \Delta \boldsymbol{\varphi} \times \mathbf{J}'_\perp$
(Eqs. (10)–(11)). -/
theorem angularVelocityPrecession_of_angleChange {Δt : ℝ} (hΔt : Δt ≠ 0)
    {Δφ ω J'perp ΔJ'perp : Euclid3} (hAngle : Δφ = Δt • ω)
    (hRot : ΔJ'perp = vecCross3 Δφ J'perp) :
    Δt⁻¹ • ΔJ'perp = vecCross3 ω J'perp := by
  rw [hRot, hAngle, smul_vecCross3, smul_smul, inv_mul_cancel₀ hΔt, one_smul]

/-- Larmor-like precession identity (Eqs. (9)–(13)): the self-deflection rate
$\varepsilon (\mathbf{B}_0 \times \mathbf{J}'_\perp)$ coincides with rotational precession
$\boldsymbol{\omega} \times \mathbf{J}'_\perp$ at angular velocity $\boldsymbol{\omega} =
\varepsilon \mathbf{B}_0$. -/
theorem larmorPrecession_eq (ε : ℝ) (B₀ J'perp : Euclid3) :
    thermalHallDeflectionRate ε B₀ J'perp = vecCross3 (ε • B₀) J'perp := by
  rw [thermalHallDeflectionRate_def, smul_vecCross3]

/-- Convective thermal-flow precession (Eqs. (12)–(13)): when a self-deflecting transverse thermal
current $\mathbf{J}'_\perp(t) = \rho_q \mathbf{v}(t)$ is proportional to a convective velocity
field $\mathbf{v}(t)$ with nonzero thermal energy density $\rho_q \ne 0$, the velocity vector
undergoes Larmor-like precession $d\mathbf{v}/dt = (\varepsilon \mathbf{B}_0) \times \mathbf{v}(t)$
with effective gyromagnetic ratio $\gamma = \varepsilon$. -/
theorem convectiveVelocity_larmorPrecession {ε ρq : ℝ} (hρq : ρq ≠ 0) {B₀ : Euclid3}
    {J'perp v : ℝ → Euclid3}
    (hODE : ∀ t : ℝ, HasDerivAt J'perp (thermalHallDeflectionRate ε B₀ (J'perp t)) t)
    (hConv : ∀ t : ℝ, J'perp t = ρq • v t) (t : ℝ) :
    HasDerivAt v (vecCross3 (ε • B₀) (v t)) t := by
  have hv_eq : v = fun s ↦ ρq⁻¹ • J'perp s := by
    ext s
    rw [hConv s, smul_smul, inv_mul_cancel₀ hρq, one_smul]
  rw [hv_eq]
  convert (hODE t).const_smul ρq⁻¹ using 1
  dsimp only
  rw [larmorPrecession_eq, vecCross3_smul]

/-- Conservation of squared current amplitude along a self-deflecting Larmor precession
trajectory $d\mathbf{J}'_\perp / dt = \varepsilon (\mathbf{B}_0 \times \mathbf{J}'_\perp(t))$
(Eq. (9) & Fig. 3). -/
theorem larmorPrecession_normSq_const {ε : ℝ} {B₀ : Euclid3} {J'perp : ℝ → Euclid3}
    (hODE : ∀ t : ℝ, HasDerivAt J'perp (thermalHallDeflectionRate ε B₀ (J'perp t)) t)
    (t : ℝ) :
    ‖J'perp t‖ ^ 2 = ‖J'perp 0‖ ^ 2 := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u ↦ ‖J'perp u‖ ^ 2) 0 s := by
    intro s
    have h1 := (hODE s).inner (𝕜 := ℝ) (hODE s)
    have horth : ⟪J'perp s, thermalHallDeflectionRate ε B₀ (J'perp s)⟫ = 0 := by
      rw [thermalHallDeflectionRate_def, inner_smul_right,
        inner_right_vecCross3, mul_zero]
    rw [horth, real_inner_comm, horth, add_zero] at h1
    simpa only [real_inner_self_eq_norm_sq] using h1
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Conservation of the magnetic-field component $\langle \mathbf{B}_0, \mathbf{J}'_\perp(t)
\rangle$ along a self-deflecting Larmor precession trajectory, confining planar thermal currents
to the plane perpendicular to $\mathbf{B}_0$. -/
theorem larmorPrecession_inner_magneticField_const {ε : ℝ} {B₀ : Euclid3} {J'perp : ℝ → Euclid3}
    (hODE : ∀ t : ℝ, HasDerivAt J'perp (thermalHallDeflectionRate ε B₀ (J'perp t)) t)
    (t : ℝ) :
    ⟪B₀, J'perp t⟫ = ⟪B₀, J'perp 0⟫ := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u ↦ ⟪B₀, J'perp u⟫) 0 s := by
    intro s
    have h1 := (hasDerivAt_const s B₀).inner (𝕜 := ℝ) (hODE s)
    have horth : ⟪B₀, thermalHallDeflectionRate ε B₀ (J'perp s)⟫ = 0 := by
      rw [thermalHallDeflectionRate_def, inner_smul_right,
        inner_left_vecCross3, mul_zero]
    simpa [horth] using h1
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Closed circular thermal vortex trajectory $\mathbf{J}'_\perp(t) =
(-J_0 \sin(\varepsilon B_0 t), J_0 \cos(\varepsilon B_0 t), 0)$ rotating in the $(x,y)$-plane at
Larmor frequency $\omega = \varepsilon B_0$ (Fig. 3). -/
@[expose, nolint defsWithUnderscore]
noncomputable def circularVortexCurrent (J₀ B₀ ε t : ℝ) : Euclid3 :=
  WithLp.toLp 2 ![-J₀ * sin (ε * B₀ * t), J₀ * cos (ε * B₀ * t), 0]

/-- Constant Euclidean norm $\| \mathbf{J}'_\perp(t) \| = |J_0|$ along the circular thermal
vortex trajectory (Fig. 3). -/
theorem norm_circularVortexCurrent (J₀ B₀ ε t : ℝ) :
    ‖circularVortexCurrent J₀ B₀ ε t‖ = |J₀| := by
  have hsq : ‖circularVortexCurrent J₀ B₀ ε t‖ ^ 2 = J₀ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [circularVortexCurrent, Real.norm_eq_abs, sq_abs]
    dsimp
    calc
      (-J₀ * sin (ε * B₀ * t)) ^ 2 + (J₀ * cos (ε * B₀ * t)) ^ 2 + 0 ^ 2 =
          J₀ ^ 2 * (sin (ε * B₀ * t) ^ 2 + cos (ε * B₀ * t) ^ 2) := by ring
      _ = J₀ ^ 2 := by rw [sin_sq_add_cos_sq, mul_one]
  have h1 := congr_arg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at h1

/-- The explicit planar circular trajectory `circularVortexCurrent` solves the self-deflecting
Larmor precession equation $d\mathbf{J}'_\perp / dt = \varepsilon (\mathbf{B}_0 \times
\mathbf{J}'_\perp(t))$ for $\mathbf{B}_0 = (0, 0, B_0)$. -/
theorem hasDerivAt_circularVortexCurrent (J₀ B₀ ε t : ℝ) :
    HasDerivAt (circularVortexCurrent J₀ B₀ ε)
      (thermalHallDeflectionRate ε (WithLp.toLp 2 ![0, 0, B₀])
        (circularVortexCurrent J₀ B₀ ε t)) t := by
  have harg : HasDerivAt (fun s ↦ ε * B₀ * s) (ε * B₀) t := by
    simpa using (hasDerivAt_id t).const_mul (ε * B₀)
  have h0 : HasDerivAt (fun s ↦ -J₀ * sin (ε * B₀ * s))
      (-J₀ * (cos (ε * B₀ * t) * (ε * B₀))) t :=
    (harg.sin).const_mul (-J₀)
  have h1 : HasDerivAt (fun s ↦ J₀ * cos (ε * B₀ * s))
      (J₀ * (-sin (ε * B₀ * t) * (ε * B₀))) t :=
    (harg.cos).const_mul J₀
  have h2 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t 0
  have hpi : HasDerivAt (fun s ↦ ![-J₀ * sin (ε * B₀ * s), J₀ * cos (ε * B₀ * s), 0])
      ![-J₀ * (cos (ε * B₀ * t) * (ε * B₀)), J₀ * (-sin (ε * B₀ * t) * (ε * B₀)), 0] t := by
    have hf : HasFDerivAt (fun s ↦ ![-J₀ * sin (ε * B₀ * s), J₀ * cos (ε * B₀ * s), 0])
        (.pi fun j : Fin 3 ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (![-J₀ * (cos (ε * B₀ * t) * (ε * B₀)),
            J₀ * (-sin (ε * B₀ * t) * (ε * B₀)), 0] j)) t := by
      rw [hasFDerivAt_pi]
      intro j
      fin_cases j
      · exact h0.hasFDerivAt
      · exact h1.hasFDerivAt
      · exact h2.hasFDerivAt
    convert hf.hasDerivAt using 1
    ext j
    simp
  have hlp : HasDerivAt (circularVortexCurrent J₀ B₀ ε)
      (WithLp.toLp 2
        ![-J₀ * (cos (ε * B₀ * t) * (ε * B₀)), J₀ * (-sin (ε * B₀ * t) * (ε * B₀)), 0]) t :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
      t hpi
  convert hlp using 1
  ext j
  fin_cases j <;>
    simp [thermalHallDeflectionRate_def, circularVortexCurrent] <;> ring

end Papers.arxiv_2605_24158
