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
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Papers.arxiv_2608_25991.Defs
public import Papers.arxiv_2608_25991.HardeningAndGradient
public import Papers.arxiv_2608_25991.VariationalFoundation

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dimensional Homogeneity and Direction-Scaling Reparameterization

Formalization of Appendix B (`\label{app:ss_dimensional_check}`, lines 2496--2549) of Huilong Ren
(`arXiv:2608.25991v1`) under standard Lean axioms: `[M, L, T]` dimensional duality for internal
variables, conjugate thermodynamic forces, and directional driving forces (`eq:ss_dual_dimensions`,
`eq:ss_obstruction_dimensions`), together with positive direction-scaling reparameterization
`c_a > 0` (`eq:ss_direction_rescaling`--`eq:ss_rescaling_power`) and KKT invariance.

## Main declarations

- `Papers.arxiv_2608_25991.mltDim`,
  `Papers.arxiv_2608_25991.thermodynamic_duality_dimensions`,
  `Papers.arxiv_2608_25991.mlt_duality_checks`: `[M, L, T]` dimensional homogeneity and
  thermodynamic duality relations.
- `Papers.arxiv_2608_25991.scaledActivity`,
  `Papers.arxiv_2608_25991.scaledDirection`,
  `Papers.arxiv_2608_25991.scaledThreshold`,
  `Papers.arxiv_2608_25991.scaledResistance`,
  `Papers.arxiv_2608_25991.scaledHardening`,
  `Papers.arxiv_2608_25991.scaledHardeningMatrix`,
  `Papers.arxiv_2608_25991.coupledHardeningEnergy_scaledHardening`,
  `Papers.arxiv_2608_25991.scaled_internal_variation_eq`,
  `Papers.arxiv_2608_25991.scaled_multiReducedForce_eq`,
  `Papers.arxiv_2608_25991.scaled_resistance_work_eq`,
  `Papers.arxiv_2608_25991.scaled_complementarity_product_eq`,
  `Papers.arxiv_2608_25991.isDirectionalKKT_scaled_iff`,
  `Papers.arxiv_2608_25991.dimensional_scaling_witness_fin_two`: positive direction-scaling
  reparameterization, quadratic hardening invariance, and KKT equivalence.

## Source correspondence

- `main.tex` (`arXiv:2608.25991v1`, Appendix B):
  `\label{app:ss_dimensional_check}`, `\label{eq:ss_rescaling_power}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_25991

open Matrix
open scoped InnerProductSpace

/-! ### 1. Dimensional Homogeneity and Thermodynamic Duality (Appendix B.1) -/

section DimensionalChecks

/-- Additive exponent vector `[M, L, T]` on `Fin 3 → ℤ` representing a physical dimension
$\mathrm{M}^m \mathrm{L}^l \mathrm{T}^t$. -/
def mltDim (m l t : ℤ) : Fin 3 → ℤ := ![m, l, t]

theorem mltDim_def : mltDim = fun m l t ↦ ![m, l, t] := by rfl

@[simp, grind =]
theorem mltDim_apply (m l t : ℤ) : mltDim m l t = ![m, l, t] := by rfl

/-- Dimension of energy per unit volume $[\psi] = \mathrm{M}\mathrm{L}^{-1}\mathrm{T}^{-2}$. -/
def energyDensityDim : Fin 3 → ℤ := mltDim 1 (-1) (-2)

/-- Dimensionless strain exponent vector $[0, 0, 0]$. -/
def strainDim : Fin 3 → ℤ := mltDim 0 0 0

/-- Dimension of Cauchy stress $[\sigma] = \mathrm{M}\mathrm{L}^{-1}\mathrm{T}^{-2}$. -/
def stressDim : Fin 3 → ℤ := mltDim 1 (-1) (-2)

/-- Dimension of spatial strain gradient $[\nabla\varepsilon^p] = \mathrm{L}^{-1}$. -/
def strainGradientDim : Fin 3 → ℤ := mltDim 0 (-1) 0

/-- Dimension of higher-order couple stress $[\mu] = \mathrm{M}\mathrm{T}^{-2}$. -/
def coupleStressDim : Fin 3 → ℤ := mltDim 1 0 (-2)

/-- Abstract thermodynamic duality dimensional check (`eq:ss_dual_dimensions`,
`eq:ss_obstruction_dimensions`): if $[X_I] + [z_I] = [\psi]$, $[z_I] = [\lambda_a] +
[\mathcal{M}_{Ia}]$, and $[R_a] = [\psi] - [\lambda_a]$, then each pairing term
$[X_I] + [\mathcal{M}_{Ia}]$ equals $[R_a]$; in particular, when $[\lambda_a] = 0$
(dimensionless activity), $[\mathcal{M}_{Ia}] = [z_I]$ and
$[X_I] + [\mathcal{M}_{Ia}] = [R_a] = [F_a] = [\psi]$. -/
theorem thermodynamic_duality_dimensions {D : Type*} [AddCommGroup D]
    {ιI ιA : Type*} (dimψ : D) (dimX dimz : ιI → D) (dimM : ιI → ιA → D)
    (dimlam dimR dimF : ιA → D)
    (hdual : ∀ I, dimX I + dimz I = dimψ)
    (hpath : ∀ I a, dimlam a + dimM I a = dimz I)
    (hR : ∀ a, dimR a = dimψ - dimlam a)
    (hF : ∀ a, dimF a = dimR a) :
    (∀ I a, dimX I + dimM I a = dimψ - dimlam a) ∧
      (∀ I a, dimlam a = 0 →
        dimM I a = dimz I ∧ dimX I + dimM I a = dimψ ∧ dimR a = dimψ ∧ dimF a = dimψ) := by
  have hgen : ∀ I a, dimX I + dimM I a = dimψ - dimlam a := fun I a ↦ by
    have hz : dimM I a = dimz I - dimlam a := eq_sub_of_add_eq' (hpath I a)
    rw [hz, ← add_sub_assoc, hdual I]
  refine ⟨hgen, fun I a h0 ↦ ?_⟩
  have hM : dimM I a = dimz I := by simpa [h0] using hpath I a
  have hXM : dimX I + dimM I a = dimψ := by simpa [h0] using hgen I a
  have hRa : dimR a = dimψ := by simpa [h0] using hR a
  have hFa : dimF a = dimψ := (hF a).trans hRa
  exact ⟨hM, hXM, hRa, hFa⟩

/-- Concrete `[M, L, T]` verification for classical stress-strain duality, gradient-plasticity
higher-order stress duality, and dimensional distinction between a stress-valued force and a
dimensionless geometric yield indicator. -/
theorem mlt_duality_checks :
    strainDim + stressDim = energyDensityDim ∧
      strainGradientDim + coupleStressDim = energyDensityDim ∧
      stressDim ≠ strainDim := by
  refine ⟨?_, ?_, ?_⟩
  · ext k; fin_cases k <;> decide
  · ext k; fin_cases k <;> decide
  · intro h
    have h0 := congrFun h 0
    simp [stressDim, strainDim, mltDim] at h0

end DimensionalChecks

/-! ### 2. Direction-Scaling Reparameterization (Appendix B.1) -/

section DirectionRescaling

/-- Scaled activity variable $\widetilde\lambda_a = \lambda_a / c_a$
(`eq:ss_direction_rescaling`). -/
noncomputable def scaledActivity {ιA : Type*} (c lam : ιA → ℝ) (a : ιA) : ℝ :=
  lam a / c a

theorem scaledActivity_def {ιA : Type*} (c lam : ιA → ℝ) :
    scaledActivity c lam = fun a ↦ lam a / c a := by rfl

@[simp, grind =]
theorem scaledActivity_apply {ιA : Type*} (c lam : ιA → ℝ) (a : ιA) :
    scaledActivity c lam a = lam a / c a := by rfl

/-- Scaled plastic direction $\widetilde{\mathcal{M}}_{Ia} = c_a \mathcal{M}_{Ia}$
(`eq:ss_direction_rescaling`). -/
def scaledDirection {ιI ιA : Type*} {Z : ιI → Type*} [∀ I, SMul ℝ (Z I)]
    (c : ιA → ℝ) (M : ∀ I, ιA → Z I) (I : ιI) (a : ιA) : Z I :=
  c a • M I a

theorem scaledDirection_def {ιI ιA : Type*} {Z : ιI → Type*} [∀ I, SMul ℝ (Z I)]
    (c : ιA → ℝ) (M : ∀ I, ιA → Z I) :
    scaledDirection c M = fun I a ↦ c a • M I a := by rfl

@[simp, grind =]
theorem scaledDirection_apply {ιI ιA : Type*} {Z : ιI → Type*} [∀ I, SMul ℝ (Z I)]
    (c : ιA → ℝ) (M : ∀ I, ιA → Z I) (I : ιI) (a : ιA) :
    scaledDirection c M I a = c a • M I a := by rfl

/-- Scaled initial yield threshold $\widetilde\sigma_{0a} = c_a \sigma_{0a}$
(`eq:ss_direction_rescaling`). -/
def scaledThreshold {ιA : Type*} (c σ₀ : ιA → ℝ) (a : ιA) : ℝ :=
  c a * σ₀ a

theorem scaledThreshold_def {ιA : Type*} (c σ₀ : ιA → ℝ) :
    scaledThreshold c σ₀ = fun a ↦ c a * σ₀ a := by rfl

@[simp, grind =]
theorem scaledThreshold_apply {ιA : Type*} (c σ₀ : ιA → ℝ) (a : ιA) :
    scaledThreshold c σ₀ a = c a * σ₀ a := by rfl

/-- Scaled activity resistance $\widetilde R_a = c_a R_a$ (`eq:ss_rescaling_invariance`). -/
def scaledResistance {ιA : Type*} (c R : ιA → ℝ) (a : ιA) : ℝ :=
  c a * R a

theorem scaledResistance_def {ιA : Type*} (c R : ιA → ℝ) :
    scaledResistance c R = fun a ↦ c a * R a := by rfl

@[simp, grind =]
theorem scaledResistance_apply {ιA : Type*} (c R : ιA → ℝ) (a : ιA) :
    scaledResistance c R a = c a * R a := by rfl

/-- Reparameterized hardening potential $\widetilde H(\widetilde\lambda) =
H(\bm C \widetilde\lambda)$ with $\bm C = \mathrm{diag}(c_1, \dots, c_N)$. -/
noncomputable def scaledHardening {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    (c : ιA → ℝ) (H : (ιA → ℝ) → ℝ) (lamTilde : ιA → ℝ) : ℝ :=
  H (Matrix.diagonal c *ᵥ lamTilde)

theorem scaledHardening_def {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    (c : ιA → ℝ) (H : (ιA → ℝ) → ℝ) :
    scaledHardening c H = fun lamTilde ↦ H (Matrix.diagonal c *ᵥ lamTilde) := by rfl

@[simp, grind =]
theorem scaledHardening_apply {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    (c : ιA → ℝ) (H : (ιA → ℝ) → ℝ) (lamTilde : ιA → ℝ) :
    scaledHardening c H lamTilde = H (Matrix.diagonal c *ᵥ lamTilde) := by rfl

/-- Rescaled quadratic hardening matrix $\widetilde H_{\mathrm{mat}} = \bm C H_{\mathrm{mat}} \bm C$
associated with $\widetilde H(\widetilde\lambda) = H(\bm C \widetilde\lambda)$. -/
noncomputable def scaledHardeningMatrix {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    (c : ιA → ℝ) (Hmat : Matrix ιA ιA ℝ) : Matrix ιA ιA ℝ :=
  Matrix.diagonal c * Hmat * Matrix.diagonal c

theorem scaledHardeningMatrix_def {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    (c : ιA → ℝ) (Hmat : Matrix ιA ιA ℝ) :
    scaledHardeningMatrix c Hmat = Matrix.diagonal c * Hmat * Matrix.diagonal c := by rfl

@[simp, grind =]
theorem scaledHardeningMatrix_apply {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    (c : ιA → ℝ) (Hmat : Matrix ιA ιA ℝ) (a b : ιA) :
    scaledHardeningMatrix c Hmat a b = c a * Hmat a b * c b := by
  simp [scaledHardeningMatrix_def, Matrix.mul_apply, Matrix.diagonal_apply]

/-- Identification of `scaledDirection` with `reparamDirection` at reciprocal weights
$h'_a = c_a^{-1}$. -/
theorem scaledDirection_eq_reparamDirection {ιI ιA : Type*} {Z : ιI → Type*}
    [∀ I, SMul ℝ (Z I)] (c : ιA → ℝ) (M : ∀ I, ιA → Z I) :
    scaledDirection c M = reparamDirection (fun a ↦ (c a)⁻¹) M := by
  ext I a
  simp [scaledDirection_apply, reparamDirection_apply]

/-- Identification of `scaledResistance` with `reparamResistance` at reciprocal weights
$h'_a = c_a^{-1}$. -/
theorem scaledResistance_eq_reparamResistance {ιA : Type*} (c R : ιA → ℝ) :
    scaledResistance c R = reparamResistance (fun a ↦ (c a)⁻¹) R := by
  ext a
  simp [scaledResistance_apply, reparamResistance_apply, div_eq_mul_inv, mul_comm]

/-- Evaluating $\widetilde H$ at $\widetilde\lambda = \lambda / c$ recovers $H(\lambda)$ whenever
every $c_a \ne 0$. -/
theorem scaledHardening_scaledActivity {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    {c : ιA → ℝ} (hc : ∀ a, c a ≠ 0) (H : (ιA → ℝ) → ℝ) (lam : ιA → ℝ) :
    scaledHardening c H (scaledActivity c lam) = H lam := by
  rw [scaledHardening_apply]
  congr 1
  ext a
  simp [Matrix.mulVec_diagonal, scaledActivity_apply, mul_div_cancel₀ _ (hc a)]

/-- Coordinate derivative chain rule for $\widetilde H(\widetilde\lambda) =
H(\bm C\widetilde\lambda)$: $\partial_{\widetilde\lambda_a} \widetilde H(\widetilde\lambda) =
c_a\,(\partial_{\lambda_a} H)(\bm C\widetilde\lambda)$ (`eq:ss_rescaling_invariance`). -/
theorem hasDerivAt_scaledHardening_coord {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    (c : ιA → ℝ) (H : (ιA → ℝ) → ℝ) (lamTilde : ιA → ℝ) (a : ιA) (dHa : ℝ)
    (hH : HasDerivAt (fun t : ℝ ↦ H (Function.update (Matrix.diagonal c *ᵥ lamTilde) a t))
      dHa (c a * lamTilde a)) :
    HasDerivAt (fun t : ℝ ↦ scaledHardening c H (Function.update lamTilde a t))
      (c a * dHa) (lamTilde a) := by
  have hfun : (fun t : ℝ ↦ scaledHardening c H (Function.update lamTilde a t)) =
      (fun u : ℝ ↦ H (Function.update (Matrix.diagonal c *ᵥ lamTilde) a u)) ∘
        fun t : ℝ ↦ c a * t := by
    funext t
    rw [Function.comp_def, scaledHardening_apply]
    congr 1
    ext b
    by_cases hba : b = a
    · subst hba; simp [Matrix.mulVec_diagonal]
    · simp [hba, Matrix.mulVec_diagonal]
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ ↦ c a * t) (c a) (lamTilde a) := by
    simpa using (hasDerivAt_id (lamTilde a)).const_mul (c a)
  exact (hH.comp (lamTilde a) hlin).congr_deriv (mul_comm _ _)

/-- Resistance scaling identity $\widetilde R_a = c_a R_a$ from the reparameterized hardening
potential derivative (`eq:ss_rescaling_invariance`). -/
theorem scaled_resistance_from_hardening_deriv {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    (c σ₀ : ιA → ℝ) (H : (ιA → ℝ) → ℝ) (lamTilde : ιA → ℝ) (a : ιA) (dHa : ℝ)
    (hH : HasDerivAt (fun t : ℝ ↦ H (Function.update (Matrix.diagonal c *ᵥ lamTilde) a t))
      dHa (c a * lamTilde a)) :
    scaledThreshold c σ₀ a +
        deriv (fun t : ℝ ↦ scaledHardening c H (Function.update lamTilde a t)) (lamTilde a) =
      scaledResistance c (fun b ↦ σ₀ b + if b = a then dHa else 0) a := by
  rw [(hasDerivAt_scaledHardening_coord c H lamTilde a dHa hH).deriv,
    scaledThreshold_apply, scaledResistance_apply]
  simp [mul_add]

/-- Quadratic coupled hardening energy and resistance transformation under
$\bm C = \mathrm{diag}(c)$: $\frac{1}{2}\widetilde\lambda^{\mathsf{T}}
\widetilde H_{\mathrm{mat}} \widetilde\lambda =
\frac{1}{2} (\bm C\widetilde\lambda)^{\mathsf{T}} H_{\mathrm{mat}} (\bm C\widetilde\lambda)$
and $\widetilde R_a = c_a R_a$. -/
theorem coupledHardeningEnergy_scaledHardening {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    (c σ₀ : ιA → ℝ) (Hmat : Matrix ιA ιA ℝ) (lam : ιA → ℝ) (hc : ∀ a, c a ≠ 0) :
    coupledHardeningEnergy (scaledHardeningMatrix c Hmat) (scaledActivity c lam) =
        coupledHardeningEnergy Hmat lam ∧
      ∀ a, scaledThreshold c σ₀ a + (scaledHardeningMatrix c Hmat *ᵥ scaledActivity c lam) a =
        scaledResistance c (coupledResistance σ₀ Hmat lam) a := by
  have hvec : Matrix.diagonal c *ᵥ scaledActivity c lam = lam := by
    ext a
    simp [Matrix.mulVec_diagonal, scaledActivity_apply, mul_div_cancel₀ _ (hc a)]
  have hvecT : scaledActivity c lam ᵥ* Matrix.diagonal c = lam := by
    ext a
    simp [Matrix.vecMul_diagonal, scaledActivity_apply, div_mul_cancel₀ _ (hc a)]
  constructor
  · rw [coupledHardeningEnergy_apply, coupledHardeningEnergy_apply, scaledHardeningMatrix_def]
    have hmul : (Matrix.diagonal c * Hmat * Matrix.diagonal c) *ᵥ scaledActivity c lam =
        Matrix.diagonal c *ᵥ (Hmat *ᵥ lam) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hvec]
    rw [hmul, dotProduct_mulVec, hvecT]
  · intro a
    rw [scaledHardeningMatrix_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hvec, Matrix.mulVec_diagonal, scaledThreshold_apply, scaledResistance_apply,
      coupledResistance_apply]
    ring

/-- Invariance of internal-variable increments (`eq:ss_rescaling_invariance`):
$\sum_a \delta\widetilde\lambda_a \widetilde{\mathcal{M}}_{Ia} =
\sum_a \delta\lambda_a \mathcal{M}_{Ia}$. -/
theorem scaled_internal_variation_eq {ιI ιA : Type*} [Fintype ιA] {Z : ιI → Type*}
    [∀ I, AddCommGroup (Z I)] [∀ I, Module ℝ (Z I)]
    {c : ιA → ℝ} (hc : ∀ a, c a ≠ 0) (M : ∀ I, ιA → Z I) (δlam : ιA → ℝ) (I : ιI) :
    ∑ a, scaledActivity c δlam a • scaledDirection c M I a = ∑ a, δlam a • M I a := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [scaledActivity_apply, scaledDirection_apply, smul_smul, div_mul_cancel₀ _ (hc a)]

/-- Directional driving force scaling $\widetilde F_a = c_a F_a$ (`eq:ss_rescaling_invariance`). -/
theorem scaled_multiReducedForce_eq {ιI ιA : Type*} [Fintype ιI] {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    (c : ιA → ℝ) (X : ∀ I, Z I) (M : ∀ I, ιA → Z I) (R : ιA → ℝ) (a : ιA) :
    multiReducedForce X (scaledDirection c M) (scaledResistance c R) a =
      c a * multiReducedForce X M R a := by
  rw [multiReducedForce_apply, multiReducedForce_apply, scaledResistance_apply]
  simp only [scaledDirection_apply, inner_smul_right, ← Finset.mul_sum]
  ring

/-- Invariance of incremental resistance work (`eq:ss_rescaling_power`):
$\widetilde R_a\,\delta\widetilde\lambda_a = R_a\,\delta\lambda_a$. -/
theorem scaled_resistance_work_eq {ιA : Type*} {c : ιA → ℝ} (hc : ∀ a, c a ≠ 0)
    (R dlam : ιA → ℝ) (a : ιA) :
    scaledResistance c R a * scaledActivity c dlam a = R a * dlam a := by
  rw [scaledResistance_apply, scaledActivity_apply]
  field_simp [hc a]

/-- Invariance of the directional complementarity product (`eq:ss_rescaling_power`):
$\widetilde F_a\,\delta\widetilde\lambda_a = F_a\,\delta\lambda_a$. -/
theorem scaled_complementarity_product_eq {ιI ιA : Type*} [Fintype ιI] {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    {c : ιA → ℝ} (hc : ∀ a, c a ≠ 0) (X : ∀ I, Z I) (M : ∀ I, ιA → Z I)
    (R δlam : ιA → ℝ) (a : ιA) :
    multiReducedForce X (scaledDirection c M) (scaledResistance c R) a *
        scaledActivity c δlam a =
      multiReducedForce X M R a * δlam a := by
  rw [scaled_multiReducedForce_eq, scaledActivity_apply]
  field_simp [hc a]

/-- Exact equivalence of the KKT directional-stationarity system under positive direction
scaling $c_a > 0$. -/
theorem isDirectionalKKT_scaled_iff {ιI ιA : Type*} [Fintype ιI] {Z : ιI → Type*}
    [∀ I, NormedAddCommGroup (Z I)] [∀ I, InnerProductSpace ℝ (Z I)]
    {c : ιA → ℝ} (hc : ∀ a, 0 < c a) (X : ∀ I, Z I) (M : ∀ I, ιA → Z I)
    (R δlam : ιA → ℝ) :
    IsDirectionalKKT (multiReducedForce X (scaledDirection c M) (scaledResistance c R))
        (scaledActivity c δlam) ↔
      IsDirectionalKKT (multiReducedForce X M R) δlam := by
  have hc_inv : ∀ a, 0 < (c a)⁻¹ := fun a ↦ inv_pos.mpr (hc a)
  have h1 := isDirectionalKKT_reparam_iff hc_inv X M R δlam
  have hM : reparamDirection (fun a ↦ (c a)⁻¹) M = scaledDirection c M :=
    (scaledDirection_eq_reparamDirection c M).symm
  have hR : reparamResistance (fun a ↦ (c a)⁻¹) R = scaledResistance c R :=
    (scaledResistance_eq_reparamResistance c R).symm
  have hF : reparamReducedForce (fun a ↦ (c a)⁻¹) X M R =
      multiReducedForce X (scaledDirection c M) (scaledResistance c R) := by
    ext a
    rw [reparamReducedForce_apply, hM, hR]
  have hlam : (fun a ↦ (c a)⁻¹ * δlam a) = scaledActivity c δlam := by
    ext a
    rw [scaledActivity_apply, div_eq_inv_mul]
  rwa [hF, hlam] at h1

/-- Non-vacuity `Fin 2` witness confirming that nontrivial positive scaling `c ≠ 1` modifies
numerical multipliers and hardening moduli while leaving physical increments, resistance work,
complementarity products, and KKT admissibility invariant. -/
theorem dimensional_scaling_witness_fin_two :
    ∃ (c σ₀ lam δlam : Fin 2 → ℝ) (Hmat : Matrix (Fin 2) (Fin 2) ℝ)
      (X : Fin 1 → ℝ) (M : Fin 1 → Fin 2 → ℝ),
      (∀ a, 0 < c a) ∧
      scaledActivity c lam ≠ lam ∧
      scaledHardeningMatrix c Hmat ≠ Hmat ∧
      (∑ a, scaledActivity c δlam a • scaledDirection c M 0 a = ∑ a, δlam a • M 0 a) ∧
      (∀ a, scaledResistance c (coupledResistance σ₀ Hmat lam) a * scaledActivity c δlam a =
        coupledResistance σ₀ Hmat lam a * δlam a) ∧
      IsDirectionalKKT
        (multiReducedForce X (scaledDirection c M)
          (scaledResistance c (coupledResistance σ₀ Hmat lam)))
        (scaledActivity c δlam) ∧
      IsDirectionalKKT (multiReducedForce X M (coupledResistance σ₀ Hmat lam)) δlam := by
  let c : Fin 2 → ℝ := ![2, 1 / 3]
  let σ₀ : Fin 2 → ℝ := ![5, 4]
  let lam : Fin 2 → ℝ := ![1, 2]
  let δlam : Fin 2 → ℝ := ![1, 0]
  let Hmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let X : Fin 1 → ℝ := ![9]
  let M : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 1 / 3]
  have hc : ∀ a : Fin 2, 0 < c a := fun a ↦ by fin_cases a <;> norm_num [c]
  have hc_ne : ∀ a : Fin 2, c a ≠ 0 := fun a ↦ (hc a).ne'
  refine ⟨c, σ₀, lam, δlam, Hmat, X, M, hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    norm_num [scaledActivity_apply, c, lam] at h0
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num [scaledHardeningMatrix_apply, c, Hmat] at h00
  · exact scaled_internal_variation_eq hc_ne M δlam 0
  · exact fun a ↦ scaled_resistance_work_eq hc_ne (coupledResistance σ₀ Hmat lam) δlam a
  · rw [isDirectionalKKT_scaled_iff hc]
    rw [isDirectionalKKT_iff]
    refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩ <;> fin_cases a <;>
      norm_num [multiReducedForce_apply, coupledResistance_apply, mulVec, dotProduct,
        Fin.sum_univ_two, X, M, σ₀, Hmat, lam, δlam]
  · rw [isDirectionalKKT_iff]
    refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩ <;> fin_cases a <;>
      norm_num [multiReducedForce_apply, coupledResistance_apply, mulVec, dotProduct,
        Fin.sum_univ_two, X, M, σ₀, Hmat, lam, δlam]

end DirectionRescaling

end Papers.arxiv_2608_25991
