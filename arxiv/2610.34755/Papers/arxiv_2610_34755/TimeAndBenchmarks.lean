module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, "A High-Order
   Geometric-Compatible DGSEM with Subcell Limiting for the GPR System", arXiv:2610.34755,
   https://arxiv.org/abs/2610.34755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34755.PlanarModel
public import Papers.arxiv_2610_34755.DiscreteMassDrift

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 7.1 Translating Isentropic Vortex Benchmark and Error Diagnostics

Together with `Papers.arxiv_2610_34755.TimeIntegration` and
`Papers.arxiv_2610_34755.DiscreteMassDrift` (re-exported here), this module formalizes Section 6,
Remark 6.1, and Section 7.1 of Yang (`arXiv:2610.34755`) in Lean under standard Lean axioms:
* discrete nodal `L^2` error, refinement-rate, and maximum-in-time mass-drift diagnostics
  (`discreteNodalL2Error`, `discreteVelocityL2Error`, `refinementOrder`,
  `vortexMassDriftTimeStep`, `maxNormalizedMassDrift`, `maxNormalizedMassDrift_le_of_step_defect`,
  `refinementOrder_vortexMassDriftTimeStep_pow`);
* the exact time-dependent translating isentropic vortex continuum fields (`vortexRelCoord`,
  `vortexRadSq`, `vortexOmega`, `vortexTempFactor`, `vortexDensity`, `vortexPressure`,
  `vortexVelocity`, `vortexInitDistortion`, `vortexExactDistortion`, `vortexGasEOS`,
  `vortexExactState`), strict thermodynamic positivity (`vortexTempFactor_pos_benchmark`), and
  full verification of the reduced GPR distortion PDE, companion mass conservation, and 2D
  compressible Euler momentum and total-energy conservation laws (`vortex_exact_gpr_solution`).

## Main declarations

* `Papers.arxiv_2610_34755.discreteNodalL2Error`,
  `Papers.arxiv_2610_34755.discreteVelocityL2Error`,
  `Papers.arxiv_2610_34755.refinementOrder`,
  `Papers.arxiv_2610_34755.vortexMassDriftTimeStep`,
  `Papers.arxiv_2610_34755.maxNormalizedMassDrift`,
  `Papers.arxiv_2610_34755.maxNormalizedMassDrift_le_of_step_defect`,
  `Papers.arxiv_2610_34755.refinementOrder_vortexMassDriftTimeStep_pow`.
* `Papers.arxiv_2610_34755.vortexTempFactor_pos_benchmark`,
  `Papers.arxiv_2610_34755.vortexExactDistortion`,
  `Papers.arxiv_2610_34755.vortexGasEOS`,
  `Papers.arxiv_2610_34755.vortexExactState`,
  `Papers.arxiv_2610_34755.vortex_exact_gpr_solution`.

## Source correspondence

* Section 7.1 (`\label{sec:isentropic-vortex}`,
  `\eqref{eq:vortex-omega-theta}`–`\eqref{eq:vortex-mass-drift-rate}`): `discreteNodalL2Error`,
  `discreteVelocityL2Error`, `refinementOrder`, `vortexMassDriftTimeStep`,
  `maxNormalizedMassDrift`, `maxNormalizedMassDrift_le_of_step_defect`,
  `refinementOrder_vortexMassDriftTimeStep_pow`, `vortexRelCoord`, `vortexRadSq`, `vortexOmega`,
  `vortexTempFactor`, `vortexTempFactor_pos_benchmark`, `vortexDensity`, `vortexPressure`,
  `vortexVelocity`, `vortexInitDistortion`, `vortexExactDistortion`, `vortexGasEOS`,
  `vortexExactState`, `vortex_exact_gpr_solution`.

## Formalization Notes

None in the scope of this module (`arXiv:2610.34755`, Section 7.1).
-/

@[expose] public section

namespace Papers.arxiv_2610_34755

open Matrix NumericalAnalysis.SummationByParts

local notation "Mat3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Vec3" => Fin 3 → ℝ

/-! ### 1. Section 7.1 Error Norms, Time-Step Schedule, and Translating Isentropic Vortex -/

section VortexDiagnostics

/-- Discrete elementwise LGL `L^2` error. -/
noncomputable def discreteNodalL2Error {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (N : ℕ) (ah ae : κ → Fin (N + 1) → Fin (N + 1) → ℝ) : ℝ :=
  Real.sqrt (∑ K ∈ M.elems, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
    (M.elem K).subcellMass N i j * (ah K i j - ae K i j) ^ 2)

theorem discreteNodalL2Error_def {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (N : ℕ) (ah ae : κ → Fin (N + 1) → Fin (N + 1) → ℝ) :
    discreteNodalL2Error M N ah ae =
      Real.sqrt (∑ K ∈ M.elems, ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        (M.elem K).subcellMass N i j * (ah K i j - ae K i j) ^ 2) := rfl

theorem discreteNodalL2Error_nonneg {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (N : ℕ) (ah ae : κ → Fin (N + 1) → Fin (N + 1) → ℝ) :
    0 ≤ discreteNodalL2Error M N ah ae := Real.sqrt_nonneg _

@[simp, grind =] theorem discreteNodalL2Error_self {κ : Type*} [DecidableEq κ]
    (M : CartesianDGMesh κ) (N : ℕ) (a : κ → Fin (N + 1) → Fin (N + 1) → ℝ) :
    discreteNodalL2Error M N a a = 0 := by simp [discreteNodalL2Error_def]

/-- Combined 2D velocity `L^2` error `E_{\mathbf{v},2} = (E_{v_1,2}^2 + E_{v_2,2}^2)^{1/2}`. -/
noncomputable def discreteVelocityL2Error {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (N : ℕ) (v1h v2h v1e v2e : κ → Fin (N + 1) → Fin (N + 1) → ℝ) : ℝ :=
  Real.sqrt (discreteNodalL2Error M N v1h v1e ^ 2 + discreteNodalL2Error M N v2h v2e ^ 2)

theorem discreteVelocityL2Error_def {κ : Type*} [DecidableEq κ] (M : CartesianDGMesh κ)
    (N : ℕ) (v1h v2h v1e v2e : κ → Fin (N + 1) → Fin (N + 1) → ℝ) :
    discreteVelocityL2Error M N v1h v2h v1e v2e =
      Real.sqrt (discreteNodalL2Error M N v1h v1e ^ 2 + discreteNodalL2Error M N v2h v2e ^ 2) := rfl

@[simp, grind =] theorem discreteVelocityL2Error_self {κ : Type*} [DecidableEq κ]
    (M : CartesianDGMesh κ) (N : ℕ) (v1 v2 : κ → Fin (N + 1) → Fin (N + 1) → ℝ) :
    discreteVelocityL2Error M N v1 v2 v1 v2 = 0 := by simp [discreteVelocityL2Error_def]

/-- Experimental convergence rate `r = \log_2(e_{\mathrm{coarse}} / e_{\mathrm{fine}})`. -/
noncomputable def refinementOrder (eCoarse eFine : ℝ) : ℝ :=
  Real.log (eCoarse / eFine) / Real.log 2

theorem refinementOrder_def (eCoarse eFine : ℝ) :
    refinementOrder eCoarse eFine = Real.log (eCoarse / eFine) / Real.log 2 := rfl

theorem refinementOrder_rpow_two (r : ℝ) {e : ℝ} (he : 0 < e) :
    refinementOrder ((2 : ℝ) ^ r * e) e = r := by
  rw [refinementOrder_def, mul_div_cancel_right₀ _ he.ne', Real.log_rpow two_pos,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']

/-- Time-step schedule `\Delta t_\ell = 2^{-\ell} (2.0 \times 10^{-2})`. -/
noncomputable def vortexMassDriftTimeStep (ℓ : ℕ) : ℝ := (2 : ℝ) ^ (-(ℓ : ℤ)) * (2 / 100 : ℝ)

theorem vortexMassDriftTimeStep_def (ℓ : ℕ) :
    vortexMassDriftTimeStep ℓ = (2 : ℝ) ^ (-(ℓ : ℤ)) * (2 / 100 : ℝ) := rfl

theorem vortexMassDriftTimeStep_halving (ℓ : ℕ) :
    vortexMassDriftTimeStep (ℓ + 1) = vortexMassDriftTimeStep ℓ / 2 := by
  rw [vortexMassDriftTimeStep_def, vortexMassDriftTimeStep_def, Nat.cast_add, Nat.cast_one,
    neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), _root_.zpow_neg_one]; ring

/-- Maximum-in-time normalized mass drift `\varepsilon_M^{\max}`. -/
noncomputable def maxNormalizedMassDrift (eps : ℕ → ℝ) (nf : ℕ) : ℝ :=
  (Finset.range (nf + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos nf)⟩ eps

theorem maxNormalizedMassDrift_def (eps : ℕ → ℝ) (nf : ℕ) :
    maxNormalizedMassDrift eps nf =
      (Finset.range (nf + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos nf)⟩ eps := rfl

theorem le_maxNormalizedMassDrift (eps : ℕ → ℝ) {n nf : ℕ} (hn : n ≤ nf) :
    eps n ≤ maxNormalizedMassDrift eps nf :=
  Finset.le_sup' eps (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

theorem maxNormalizedMassDrift_le_iff (eps : ℕ → ℝ) (nf : ℕ) (B : ℝ) :
    maxNormalizedMassDrift eps nf ≤ B ↔ ∀ n ≤ nf, eps n ≤ B := by
  rw [maxNormalizedMassDrift_def]
  exact ⟨fun h n hn ↦ (Finset.le_sup' eps (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans h,
    fun h ↦ Finset.sup'_le _ _ fun n hn ↦ h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))⟩

/-- Order-`p` uniform bound on `\varepsilon_M^{\max}` over `0 ≤ n ≤ nf` at final time `nf * Δt`. -/
theorem maxNormalizedMassDrift_le_of_step_defect {Mseq Bseq : ℕ → ℝ} {Δt C_loc : ℝ} {p nf : ℕ}
    (hB0 : Bseq 0 = 0) (hM0 : 0 < Mseq 0) (hΔt : 0 ≤ Δt) (hC : 0 ≤ C_loc)
    (hloc : ∀ k < nf, |(Mseq (k + 1) - Mseq k) + (Bseq (k + 1) - Bseq k)| ≤ C_loc * Δt ^ (p + 1)) :
    maxNormalizedMassDrift (fun n ↦ normalizedMassDrift (Mseq 0) (Mseq n) (Bseq n)) nf ≤
      (C_loc * ((nf : ℝ) * Δt) / Mseq 0) * Δt ^ p := by
  rw [maxNormalizedMassDrift_le_iff]; intro n hn
  have hstep := (order_p_accumulated_mass_drift hB0 hM0 fun k hk ↦ hloc k (hk.trans_le hn)).2.1
  have hnT : (n : ℝ) * Δt ≤ (nf : ℝ) * Δt := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hΔt
  exact hstep.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnT hC) hM0.le) (pow_nonneg hΔt p))

/-- Exact observed mass-drift order `r_M = p` along the halving schedule `\Delta t_\ell`. -/
theorem refinementOrder_vortexMassDriftTimeStep_pow {C : ℝ} (hC : 0 < C) (ℓ p : ℕ) :
    refinementOrder (C * vortexMassDriftTimeStep ℓ ^ p)
      (C * vortexMassDriftTimeStep (ℓ + 1) ^ p) = p := by
  have hpos : 0 < vortexMassDriftTimeStep (ℓ + 1) := by
    rw [vortexMassDriftTimeStep_def]; exact mul_pos (zpow_pos two_pos _) (by norm_num)
  have heq : C * vortexMassDriftTimeStep ℓ ^ p =
      (2 : ℝ) ^ (p : ℝ) * (C * vortexMassDriftTimeStep (ℓ + 1) ^ p) := by
    rw [vortexMassDriftTimeStep_halving, Real.rpow_natCast]
    have h2 : vortexMassDriftTimeStep ℓ = 2 * (vortexMassDriftTimeStep ℓ / 2) := by ring
    conv_lhs => rw [h2, mul_pow]
    ring
  rw [heq]; exact refinementOrder_rpow_two (p : ℝ) (mul_pos hC (pow_pos hpos p))

end VortexDiagnostics

section TranslatingVortex

/-- Comoving planar coordinates `\boldsymbol{\xi} = (x - V_1 t, y - V_2 t)^T`. -/
def vortexRelCoord (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) : Fin 2 → ℝ :=
  ![x 0 - V 0 * t, x 1 - V 1 * t]

theorem vortexRelCoord_def (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) :
    vortexRelCoord V t x = ![x 0 - V 0 * t, x 1 - V 1 * t] := rfl

@[simp, grind =] theorem vortexRelCoord_0 (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) :
    vortexRelCoord V t x 0 = x 0 - V 0 * t := rfl

@[simp, grind =] theorem vortexRelCoord_1 (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) :
    vortexRelCoord V t x 1 = x 1 - V 1 * t := rfl

/-- Squared vortex radius `r^2 = |\boldsymbol{\xi}|^2 = \xi_1^2 + \xi_2^2`. -/
def vortexRadSq (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) : ℝ :=
  (vortexRelCoord V t x 0) ^ 2 + (vortexRelCoord V t x 1) ^ 2

theorem vortexRadSq_def (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) :
    vortexRadSq V t x = (vortexRelCoord V t x 0) ^ 2 + (vortexRelCoord V t x 1) ^ 2 := rfl

theorem vortexRadSq_nonneg (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) : 0 ≤ vortexRadSq V t x := by
  rw [vortexRadSq_def]; positivity

/-- Vortex angular profile `\omega(r) = \frac{\beta_{\mathrm{v}}}{2\pi} e^{(1 - r^2)/2}`. -/
noncomputable def vortexOmega (βv rSq : ℝ) : ℝ := (βv / (2 * Real.pi)) * Real.exp ((1 - rSq) / 2)

theorem vortexOmega_def (βv rSq : ℝ) :
    vortexOmega βv rSq = (βv / (2 * Real.pi)) * Real.exp ((1 - rSq) / 2) := rfl

/-- Vortex temperature factor `\mathcal{T}_{\mathrm{v}}(r)`. -/
noncomputable def vortexTempFactor (γ βv rSq : ℝ) : ℝ :=
  1 - ((γ - 1) * βv ^ 2 / (8 * γ * Real.pi ^ 2)) * Real.exp (1 - rSq)

theorem vortexTempFactor_def (γ βv rSq : ℝ) :
    vortexTempFactor γ βv rSq =
      1 - ((γ - 1) * βv ^ 2 / (8 * γ * Real.pi ^ 2)) * Real.exp (1 - rSq) := rfl

/-- **Strict positivity of `vortexTempFactor`** for `\gamma = 7/5`, `\beta_{\mathrm{v}} = 5`
at every `rSq ≥ 0`: `0 < vortexTempFactor (7/5) 5 rSq` (and `3 / 28 ≤ ...`). -/
theorem vortexTempFactor_pos_benchmark {rSq : ℝ} (hr : 0 ≤ rSq) :
    0 < vortexTempFactor (7 / 5) 5 rSq ∧ (3 / 28 : ℝ) ≤ vortexTempFactor (7 / 5) 5 rSq := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hexp_neg : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have hsq := mul_self_le_mul_self (by norm_num) hhalf
    rw [← Real.exp_add] at hsq; norm_num at hsq; exact hsq
  have hexp_one : Real.exp 1 ≤ 4 := by
    have hmul : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (1 : ℝ)]
  have hexp_le : Real.exp (1 - rSq) ≤ 4 := (Real.exp_le_exp.mpr (by linarith)).trans hexp_one
  have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  have hcoeff : ((7 / 5 : ℝ) - 1) * 5 ^ 2 / (8 * (7 / 5) * Real.pi ^ 2) ≤ 25 / 112 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [hpi2]
  have hprod : ((7 / 5 : ℝ) - 1) * 5 ^ 2 / (8 * (7 / 5) * Real.pi ^ 2) * Real.exp (1 - rSq) ≤
      (25 / 112 : ℝ) * 4 := mul_le_mul hcoeff hexp_le (Real.exp_pos _).le (by norm_num)
  rw [vortexTempFactor_def]; exact ⟨by linarith, by linarith⟩

/-- Exact vortex density `\rho_e = \mathcal{T}_{\mathrm{v}}^{1/(\gamma - 1)}`. -/
noncomputable def vortexDensity (γ βv : ℝ) (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) : ℝ :=
  (vortexTempFactor γ βv (vortexRadSq V t x)) ^ (1 / (γ - 1))

theorem vortexDensity_def (γ βv : ℝ) (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) :
    vortexDensity γ βv V t x = (vortexTempFactor γ βv (vortexRadSq V t x)) ^ (1 / (γ - 1)) := rfl

/-- Exact vortex pressure `p_e = \mathcal{T}_{\mathrm{v}}^{\gamma/(\gamma - 1)}`. -/
noncomputable def vortexPressure (γ βv : ℝ) (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) : ℝ :=
  (vortexTempFactor γ βv (vortexRadSq V t x)) ^ (γ / (γ - 1))

theorem vortexPressure_def (γ βv : ℝ) (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) :
    vortexPressure γ βv V t x = (vortexTempFactor γ βv (vortexRadSq V t x)) ^ (γ / (γ - 1)) := rfl

/-- Exact vortex velocity `\mathbf{v}_e = (V_1 - \omega \xi_2, V_2 + \omega \xi_1, 0)^T`. -/
noncomputable def vortexVelocity (βv : ℝ) (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) : Vec3 :=
  ![V 0 - vortexOmega βv (vortexRadSq V t x) * vortexRelCoord V t x 1,
    V 1 + vortexOmega βv (vortexRadSq V t x) * vortexRelCoord V t x 0, 0]

theorem vortexVelocity_def (βv : ℝ) (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) :
    vortexVelocity βv V t x =
      ![V 0 - vortexOmega βv (vortexRadSq V t x) * vortexRelCoord V t x 1,
        V 1 + vortexOmega βv (vortexRadSq V t x) * vortexRelCoord V t x 0, 0] := rfl

/-- Prescribed initial distortion `\A(x, y, 0) = (\rho_e(x, y, 0) / \rho_0)^{1/3} I_3`. -/
noncomputable def vortexInitDistortion (ρ₀ γ βv : ℝ) (x : Vec3) : Mat3 :=
  ((vortexDensity γ βv ![1, 1] 0 x / ρ₀) ^ (1 / 3 : ℝ)) • (1 : Mat3)

theorem vortexInitDistortion_def (ρ₀ γ βv : ℝ) (x : Vec3) :
    vortexInitDistortion ρ₀ γ βv x =
      ((vortexDensity γ βv ![1, 1] 0 x / ρ₀) ^ (1 / 3 : ℝ)) • (1 : Mat3) := rfl

/-- Exact time-dependent Lagrangian-twist distortion field for the translating isentropic vortex. -/
noncomputable def vortexExactDistortion (ρ₀ γ βv : ℝ) (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) : Mat3 :=
  let ξ₁ := vortexRelCoord V t x 0; let ξ₂ := vortexRelCoord V t x 1
  let ω := vortexOmega βv (vortexRadSq V t x); let θ := -t * ω
  let Rθ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]
  let Mtwist : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of
    ![![1 - t * ω * ξ₁ * ξ₂, -t * ω * ξ₂ ^ 2], ![t * ω * ξ₁ ^ 2, 1 + t * ω * ξ₁ * ξ₂]]
  let φ := (vortexDensity γ βv V t x / ρ₀) ^ (1 / 3 : ℝ)
  planarDistortionEmbed (φ • (Rθ * Mtwist)) φ

theorem vortexExactDistortion_def (ρ₀ γ βv : ℝ) (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) :
    vortexExactDistortion ρ₀ γ βv V t x =
      let ξ₁ := vortexRelCoord V t x 0; let ξ₂ := vortexRelCoord V t x 1
      let ω := vortexOmega βv (vortexRadSq V t x); let θ := -t * ω
      let Rθ : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]
      let Mtwist : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of
        ![![1 - t * ω * ξ₁ * ξ₂, -t * ω * ξ₂ ^ 2], ![t * ω * ξ₁ ^ 2, 1 + t * ω * ξ₁ * ξ₂]]
      let φ := (vortexDensity γ βv V t x / ρ₀) ^ (1 / 3 : ℝ)
      planarDistortionEmbed (φ • (Rθ * Mtwist)) φ := rfl

/-- Benchmark ideal-gas `StiffenedGasEOS` (`ρ₀ = 1`, `T₀ = 1`, `c_v = 5/2`, `γ = 7/5`, `p_∞ = 0`,
`c_s = c_h = 0`, `τ₁ = τ₂ = 1`). -/
noncomputable def vortexGasEOS : StiffenedGasEOS where
  ρ₀ := 1; T₀ := 1; c_v := 5 / 2; γ := 7 / 5; p_inf := 0; c_s := 0; c_h := 0; τ₁ := 1; τ₂ := 1

theorem vortexGasEOS_def : vortexGasEOS = ⟨1, 1, 5 / 2, 7 / 5, 0, 0, 0, 1, 1⟩ := rfl

/-- Exact reduced GPR state `U_e(t, x)` of the translating isentropic vortex. -/
noncomputable def vortexExactState (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) : ReducedGPRState :=
  let ρ := vortexDensity (7 / 5) 5 V t x; let p := vortexPressure (7 / 5) 5 V t x
  let v := vortexVelocity 5 V t x
  ⟨⟨ρ • v, p / (7 / 5 - 1 : ℝ) + (1 / 2 : ℝ) * ρ * (v ⬝ᵥ v)⟩,
    vortexExactDistortion 1 (7 / 5) 5 V t x, 0⟩

theorem vortexExactState_def (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) :
    vortexExactState V t x =
      let ρ := vortexDensity (7 / 5) 5 V t x; let p := vortexPressure (7 / 5) 5 V t x
      let v := vortexVelocity 5 V t x
      ⟨⟨ρ • v, p / (7 / 5 - 1 : ℝ) + (1 / 2 : ℝ) * ρ * (v ⬝ᵥ v)⟩,
        vortexExactDistortion 1 (7 / 5) 5 V t x, 0⟩ := rfl

/-! ### 2. Smoothness and Exact PDE Verification for `vortexExactDistortion` -/

private noncomputable def vortexPhi (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) : ℝ :=
  (vortexDensity (7 / 5) 5 V t x) ^ (1 / 3 : ℝ)

private noncomputable def vortexRotVec (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) : Fin 2 → ℝ :=
  let ξ₁ := vortexRelCoord V t x 0; let ξ₂ := vortexRelCoord V t x 1
  let θ := -t * vortexOmega 5 (vortexRadSq V t x)
  ![Real.cos θ * ξ₁ - Real.sin θ * ξ₂, Real.sin θ * ξ₁ + Real.cos θ * ξ₂]

private theorem hasDerivAt_update_single (x : Vec3) (k : Fin 3) :
    HasDerivAt (fun ξ : ℝ ↦ Function.update x k ξ) (Pi.single k 1) (x k) := by
  rw [hasDerivAt_pi]; intro j; by_cases hj : j = k
  · subst hj; simp [hasDerivAt_id' (x j)]
  · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj, hasDerivAt_const]

private theorem hasDerivAt_prod_update (t : ℝ) (x : Vec3) (k : Fin 3) :
    HasDerivAt (fun ξ : ℝ ↦ (t, Function.update x k ξ)) (0, Pi.single k 1) (x k) :=
  (hasDerivAt_const (x k) t).prodMk (hasDerivAt_update_single x k)

private theorem vortexRadSq_contDiff (V : Fin 2 → ℝ) :
    ContDiff ℝ 2 (fun q : ℝ × Vec3 ↦ vortexRadSq V q.1 q.2) := by
  have hc : ∀ j : Fin 3, ContDiff ℝ 2 (fun y : Vec3 ↦ y j) :=
    fun j ↦ contDiff_pi.mp contDiff_id j
  have h0 := ((hc 0).comp contDiff_snd).sub (contDiff_const (c := V 0) |>.mul contDiff_fst)
  have h1 := ((hc 1).comp contDiff_snd).sub (contDiff_const (c := V 1) |>.mul contDiff_fst)
  simp only [vortexRadSq_def, vortexRelCoord_0, vortexRelCoord_1]; exact (h0.pow 2).add (h1.pow 2)

private theorem vortexOmega_contDiff (V : Fin 2 → ℝ) :
    ContDiff ℝ 2 (fun q : ℝ × Vec3 ↦ vortexOmega 5 (vortexRadSq V q.1 q.2)) := by
  simp only [vortexOmega_def]
  exact contDiff_const.mul (((contDiff_const.sub (vortexRadSq_contDiff V)).div_const 2).exp)

private theorem vortexTempFactor_contDiff (V : Fin 2 → ℝ) :
    ContDiff ℝ 2 (fun q : ℝ × Vec3 ↦ vortexTempFactor (7 / 5) 5 (vortexRadSq V q.1 q.2)) := by
  simp only [vortexTempFactor_def]
  exact contDiff_const.sub (contDiff_const.mul (contDiff_const.sub (vortexRadSq_contDiff V)).exp)

private theorem vortexPhi_contDiff (V : Fin 2 → ℝ) :
    ContDiff ℝ 2 (fun q : ℝ × Vec3 ↦ vortexPhi V q.1 q.2) := by
  simp only [vortexPhi, vortexDensity_def]
  have hT_ne : ∀ q : ℝ × Vec3, vortexTempFactor (7 / 5) 5 (vortexRadSq V q.1 q.2) ≠ 0 :=
    fun q ↦ (vortexTempFactor_pos_benchmark (vortexRadSq_nonneg V q.1 q.2)).1.ne'
  have hd_ne : ∀ q : ℝ × Vec3,
      (vortexTempFactor (7 / 5) 5 (vortexRadSq V q.1 q.2)) ^ (1 / (7 / 5 - 1 : ℝ)) ≠ 0 :=
    fun q ↦ (Real.rpow_pos_of_pos
      (vortexTempFactor_pos_benchmark (vortexRadSq_nonneg V q.1 q.2)).1 _).ne'
  exact ((vortexTempFactor_contDiff V).rpow_const_of_ne hT_ne).rpow_const_of_ne hd_ne

private theorem vortexRotVec_contDiff (V : Fin 2 → ℝ) :
    ContDiff ℝ 2 (fun q : ℝ × Vec3 ↦ vortexRotVec V q.1 q.2) := by
  have hc : ∀ j : Fin 3, ContDiff ℝ 2 (fun y : Vec3 ↦ y j) :=
    fun j ↦ contDiff_pi.mp contDiff_id j
  have h0 := ((hc 0).comp contDiff_snd).sub (contDiff_const (c := V 0) |>.mul contDiff_fst)
  have h1 := ((hc 1).comp contDiff_snd).sub (contDiff_const (c := V 1) |>.mul contDiff_fst)
  have hθ := contDiff_fst.neg.mul (vortexOmega_contDiff V)
  rw [contDiff_pi]; intro i; fin_cases i
  · simpa [vortexRotVec] using (hθ.cos.mul h0).sub (hθ.sin.mul h1)
  · simpa [vortexRotVec] using (hθ.sin.mul h0).add (hθ.cos.mul h1)

private theorem hasDerivAt_time_slice {f : ℝ × Vec3 → ℝ} (hf : Differentiable ℝ f)
    (t : ℝ) (x : Vec3) : HasDerivAt (fun τ ↦ f (τ, x)) (deriv (fun τ ↦ f (τ, x)) t) t :=
  ((hf (t, x)).comp t (differentiableAt_id.prodMk (differentiableAt_const x))).hasDerivAt

private theorem hasDerivAt_space_slice {f : ℝ × Vec3 → ℝ} (hf : Differentiable ℝ f)
    (t : ℝ) (x : Vec3) (m : Fin 3) :
    HasDerivAt (fun ξ ↦ f (t, Function.update x m ξ)) (partialSpace m (fun y ↦ f (t, y)) x)
      (x m) := by
  have hc := ((hf (t, Function.update x m (x m))).comp (x m)
    ((differentiableAt_const t).prodMk (hasDerivAt_update_single x m).differentiableAt))
  rw [partialSpace_def]
  exact (show DifferentiableAt ℝ (fun ξ ↦ f (t, Function.update x m ξ)) (x m) by
    convert hc using 2; simp).hasDerivAt

private theorem partialSpace_mul {f g : Vec3 → ℝ} {x : Vec3} {m : Fin 3}
    (hf : HasDerivAt (fun ξ ↦ f (Function.update x m ξ)) (partialSpace m f x) (x m))
    (hg : HasDerivAt (fun ξ ↦ g (Function.update x m ξ)) (partialSpace m g x) (x m)) :
    partialSpace m (fun y ↦ f y * g y) x = partialSpace m f x * g x + f x * partialSpace m g x := by
  have hm := hf.fun_mul hg; rw [Function.update_eq_self] at hm
  rw [partialSpace_def]; exact hm.deriv

private theorem mixed_partial_symm_2d {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (a b : ℝ) :
    deriv (fun s ↦ deriv (fun u ↦ g (s, u)) b) a =
      deriv (fun u ↦ deriv (fun s ↦ g (s, u)) a) b := by
  have hsym := (hg.contDiffAt (x := (a, b))).isSymmSndFDerivAt (by simp)
  have hg_d := hg.differentiable (by norm_num)
  have hg_fd : ContDiff ℝ 1 (fderiv ℝ g) := ((contDiff_succ_iff_fderiv (n := 1)).mp hg).2.2
  have hg_fdd := hg_fd.differentiable (by norm_num)
  have hdu : ∀ s, deriv (fun u ↦ g (s, u)) b = fderiv ℝ g (s, b) (0, 1) := fun s ↦
    ((hg_d (s, b)).hasFDerivAt.comp_hasDerivAt b
      ((hasDerivAt_const b s).prodMk (hasDerivAt_id' b))).deriv
  have hds : ∀ u, deriv (fun s ↦ g (s, u)) a = fderiv ℝ g (a, u) (1, 0) := fun u ↦
    ((hg_d (a, u)).hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_id' a).prodMk (hasDerivAt_const a u))).deriv
  have hL : deriv (fun s ↦ deriv (fun u ↦ g (s, u)) b) a =
      fderiv ℝ (fderiv ℝ g) (a, b) (1, 0) (0, 1) := by
    simp_rw [hdu]
    have h := (((hg_fdd (a, b)).hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_id' a).prodMk (hasDerivAt_const a b))).clm_apply
      (hasDerivAt_const a ((0, 1) : ℝ × ℝ))).deriv
    simpa [Function.comp_def] using h
  have hR : deriv (fun u ↦ deriv (fun s ↦ g (s, u)) a) b =
      fderiv ℝ (fderiv ℝ g) (a, b) (0, 1) (1, 0) := by
    simp_rw [hds]
    have h := (((hg_fdd (a, b)).hasFDerivAt.comp_hasDerivAt b
      ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b))).clm_apply
      (hasDerivAt_const b ((1, 0) : ℝ × ℝ))).deriv
    simpa [Function.comp_def] using h
  rw [hL, hR, hsym.eq]

private theorem mixed_partial_space_time_slice {f : ℝ × Vec3 → ℝ} (hf : ContDiff ℝ 2 f)
    (t : ℝ) (x : Vec3) (k : Fin 3) :
    deriv (fun τ ↦ partialSpace k (fun y ↦ f (τ, y)) x) t =
      partialSpace k (fun y ↦ deriv (fun τ ↦ f (τ, y)) t) x := by
  let g : ℝ × ℝ → ℝ := fun p ↦ f (p.1, Function.update x k p.2)
  have hg : ContDiff ℝ 2 g := hf.comp
    (contDiff_fst.prodMk (contDiff_pi.mpr fun j ↦ by
      by_cases hj : j = k
      · subst hj; simpa using contDiff_snd
      · simpa [Function.update_of_ne hj] using contDiff_const))
  have hsym := mixed_partial_symm_2d hg t (x k)
  have hL : (fun τ ↦ partialSpace k (fun y ↦ f (τ, y)) x) =
      fun τ ↦ deriv (fun u ↦ g (τ, u)) (x k) :=
    funext fun τ ↦ by simp [g, partialSpace_def]
  have hR : partialSpace k (fun y ↦ deriv (fun τ ↦ f (τ, y)) t) x =
      deriv (fun u ↦ deriv (fun τ ↦ g (τ, u)) t) (x k) := by
    rw [partialSpace_def]
  rw [hL, hR, hsym]

private theorem mixed_partial_space_space_slice {f : ℝ × Vec3 → ℝ} (hf : ContDiff ℝ 2 f)
    (t : ℝ) (x : Vec3) (k₁ k₂ : Fin 3) :
    partialSpace k₁ (fun y ↦ partialSpace k₂ (fun z ↦ f (t, z)) y) x =
      partialSpace k₂ (fun y ↦ partialSpace k₁ (fun z ↦ f (t, z)) y) x := by
  rcases eq_or_ne k₁ k₂ with rfl | hne
  · rfl
  · let g : ℝ × ℝ → ℝ := fun p ↦ f (t, Function.update (Function.update x k₁ p.1) k₂ p.2)
    have hg : ContDiff ℝ 2 g := hf.comp
      (contDiff_const.prodMk (contDiff_pi.mpr fun j ↦ by
        by_cases h2 : j = k₂
        · subst h2; simpa using contDiff_snd
        · by_cases h1 : j = k₁
          · subst h1; simpa [Function.update_of_ne h2] using contDiff_fst
          · simpa [Function.update_of_ne h2, Function.update_of_ne h1] using contDiff_const))
    have hsym := mixed_partial_symm_2d hg (x k₁) (x k₂)
    have hL : partialSpace k₁ (fun y ↦ partialSpace k₂ (fun z ↦ f (t, z)) y) x =
        deriv (fun s ↦ deriv (fun u ↦ g (s, u)) (x k₂)) (x k₁) := by
      rw [partialSpace_def]; congr 1; funext s
      rw [partialSpace_def, Function.update_of_ne hne.symm]
    have hR : partialSpace k₂ (fun y ↦ partialSpace k₁ (fun z ↦ f (t, z)) y) x =
        deriv (fun u ↦ deriv (fun s ↦ g (s, u)) (x k₁)) (x k₂) := by
      rw [partialSpace_def]; congr 1; funext u
      rw [partialSpace_def, Function.update_of_ne hne]
      congr 1; funext s; simp only [g]; rw [Function.update_comm hne]
    rw [hL, hR, hsym]

private theorem partialSpace_contDiff_slice {f : ℝ × Vec3 → ℝ} (hf : ContDiff ℝ 2 f) (k : Fin 3) :
    ContDiff ℝ 1 (fun q : ℝ × Vec3 ↦ partialSpace k (fun y ↦ f (q.1, y)) q.2) := by
  have hf_fd : ContDiff ℝ 1 (fderiv ℝ f) := ((contDiff_succ_iff_fderiv (n := 1)).mp hf).2.2
  have hf_d := hf.differentiable (by norm_num)
  have heq : (fun q : ℝ × Vec3 ↦ partialSpace k (fun y ↦ f (q.1, y)) q.2) =
      fun q : ℝ × Vec3 ↦ fderiv ℝ f q (0, Pi.single k 1) := by
    funext q; rw [partialSpace_def]
    have hc := (hf_d (q.1, Function.update q.2 k (q.2 k))).hasFDerivAt.comp_hasDerivAt (q.2 k)
      (hasDerivAt_prod_update q.1 q.2 k)
    dsimp only [Function.comp_def] at hc
    rw [Function.update_eq_self] at hc; exact hc.deriv
  rw [heq]; exact hf_fd.clm_apply contDiff_const

private theorem distortionPDE_of_c2_advected_jacobian
    {W : ℝ → Vec3 → Fin 2 → ℝ} {φ : ℝ → Vec3 → ℝ} {v : ℝ → Vec3 → Vec3}
    (hW : ContDiff ℝ 2 (fun q : ℝ × Vec3 ↦ W q.1 q.2))
    (hφ : ContDiff ℝ 2 (fun q : ℝ × Vec3 ↦ φ q.1 q.2))
    (hv : ContDiff ℝ 1 (fun q : ℝ × Vec3 ↦ v q.1 q.2))
    (hφ_indep : ∀ t (x : Vec3) ξ, φ t (Function.update x 2 ξ) = φ t x)
    (hv_indep : ∀ t (x : Vec3) ξ, v t (Function.update x 2 ξ) = v t x)
    (hv2_zero : ∀ t x, v t x 2 = 0)
    (hW_adv : ∀ t x (i : Fin 2), deriv (fun τ ↦ W τ x i) t +
      v t x 0 * partialSpace 0 (fun y ↦ W t y i) x +
      v t x 1 * partialSpace 1 (fun y ↦ W t y i) x = 0)
    (hφ_adv : ∀ t x, deriv (fun τ ↦ φ τ x) t +
      v t x 0 * partialSpace 0 (fun y ↦ φ t y) x +
      v t x 1 * partialSpace 1 (fun y ↦ φ t y) x = 0) :
    let A : ℝ → Vec3 → Mat3 := fun t x ↦ planarDistortionEmbed
      (φ t x • Matrix.of fun i k : Fin 2 ↦ partialSpace k.castSucc (fun y ↦ W t y i) x) (φ t x)
    ∀ t x, DistortionPDEAt A v 0 t x := by
  intro A t x
  have hW_c2 : ∀ i : Fin 2, ContDiff ℝ 2 (fun q : ℝ × Vec3 ↦ W q.1 q.2 i) :=
    fun i ↦ (contDiff_pi.mp hW) i
  have hv_c1 : ∀ l : Fin 3, ContDiff ℝ 1 (fun q : ℝ × Vec3 ↦ v q.1 q.2 l) :=
    fun l ↦ (contDiff_pi.mp hv) l
  have hφ_c1 : ContDiff ℝ 1 (fun q : ℝ × Vec3 ↦ φ q.1 q.2) := hφ.of_le (by norm_num)
  let B : Fin 2 → Fin 2 → ℝ × Vec3 → ℝ :=
    fun i k q ↦ partialSpace k.castSucc (fun z ↦ W q.1 z i) q.2
  have hB_c1 : ∀ i k : Fin 2, ContDiff ℝ 1 (B i k) :=
    fun i k ↦ partialSpace_contDiff_slice (hW_c2 i) k.castSucc
  have hA_c1 : ∀ i k : Fin 3, ContDiff ℝ 1 (fun q : ℝ × Vec3 ↦ A q.1 q.2 i k) := by
    intro i k; dsimp only [A]; fin_cases i <;> fin_cases k
    · simpa [B] using hφ_c1.mul (hB_c1 0 0)
    · simpa [B] using hφ_c1.mul (hB_c1 0 1)
    · simpa using contDiff_const
    · simpa [B] using hφ_c1.mul (hB_c1 1 0)
    · simpa [B] using hφ_c1.mul (hB_c1 1 1)
    · simpa using contDiff_const
    · simpa using contDiff_const
    · simpa using contDiff_const
    · simpa using hφ_c1
  have hA_d := fun i k ↦ (hA_c1 i k).differentiable (by norm_num)
  have hv_d := fun l ↦ (hv_c1 l).differentiable (by norm_num)
  have hφ_d := hφ_c1.differentiable (by norm_num)
  rw [distortionPDEAt_iff]
  refine ⟨fun i k ↦ (hasDerivAt_time_slice (hA_d i k) t x).differentiableAt,
    fun m i k ↦ (hasDerivAt_space_slice (hA_d i k) t x m).differentiableAt,
    fun m l ↦ (hasDerivAt_space_slice (hv_d l) t x m).differentiableAt, fun i k ↦ ?_⟩
  have hflux_prod : partialSpace k (fun y ↦ ∑ m : Fin 3, A t y i m * v t y m) x =
      ∑ m : Fin 3, (partialSpace k (fun y ↦ A t y i m) x * v t x m +
        A t x i m * partialSpace k (fun y ↦ v t y m) x) := by
    refine (HasDerivAt.fun_sum fun m _ ↦ ?_).deriv
    have hm := (hasDerivAt_space_slice (hA_d i m) t x k).fun_mul
      (hasDerivAt_space_slice (hv_d m) t x k)
    rwa [Function.update_eq_self] at hm
  rw [hflux_prod]
  have hφ_z : partialSpace 2 (fun y ↦ φ t y) x = 0 := by
    simp_rw [partialSpace_def, hφ_indep]; exact deriv_const _ _
  have hv2_d : ∀ l : Fin 3, partialSpace l (fun y ↦ v t y 2) x = 0 := fun l ↦ by
    simp_rw [partialSpace_def, hv2_zero]; exact deriv_const _ _
  have h_in_plane : ∀ (i₂ k₂ : Fin 2), deriv (fun τ ↦ B i₂ k₂ (τ, x)) t +
      ∑ m : Fin 2, (partialSpace k₂.castSucc (fun y ↦ v t y m.castSucc) x * B i₂ m (t, x) +
        v t x m.castSucc * partialSpace m.castSucc (fun y ↦ B i₂ k₂ (t, y)) x) = 0 := by
    intro i₂ k₂
    have hmixed_t := mixed_partial_space_time_slice (hW_c2 i₂) t x k₂.castSucc
    have hmixed_m : ∀ m : Fin 2, partialSpace k₂.castSucc (fun y ↦ B i₂ m (t, y)) x =
        partialSpace m.castSucc (fun y ↦ B i₂ k₂ (t, y)) x :=
      fun m ↦ mixed_partial_space_space_slice (hW_c2 i₂) t x k₂.castSucc m.castSucc
    have ht_has : HasDerivAt (fun ξ ↦ deriv (fun τ ↦ W τ (Function.update x k₂.castSucc ξ) i₂) t)
        (deriv (fun τ ↦ B i₂ k₂ (τ, x)) t) (x k₂.castSucc) := by
      have hW_fd : ContDiff ℝ 1 (fderiv ℝ (fun p : ℝ × Vec3 ↦ W p.1 p.2 i₂)) :=
        ((contDiff_succ_iff_fderiv (n := 1)).mp (hW_c2 i₂)).2.2
      have hW_d := (hW_c2 i₂).differentiable (by norm_num)
      let dtW : Vec3 → ℝ := fun y ↦ deriv (fun τ ↦ W τ y i₂) t
      have hfn2 : dtW = fun y ↦ fderiv ℝ (fun p : ℝ × Vec3 ↦ W p.1 p.2 i₂) (t, y) (1, 0) :=
        funext fun y ↦ by
          simpa [Function.comp_def] using ((hW_d (t, y)).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))).deriv
      have hdiff_y : Differentiable ℝ dtW := by
        rw [hfn2]
        exact ((hW_fd.comp (contDiff_const.prodMk contDiff_id)).clm_apply
          contDiff_const).differentiable (by norm_num)
      have hd := (hdiff_y (Function.update x k₂.castSucc (x k₂.castSucc))).hasFDerivAt
        |>.comp_hasDerivAt (x k₂.castSucc) (hasDerivAt_update_single x k₂.castSucc)
      dsimp only [Function.comp_def] at hd; rw [Function.update_eq_self] at hd
      exact hd.congr_deriv (by rw [← hd.deriv, ← partialSpace_def, ← hmixed_t])
    have hB_x : ∀ m : Fin 2, HasDerivAt (fun ξ ↦ B i₂ m (t, Function.update x k₂.castSucc ξ))
        (partialSpace k₂.castSucc (fun y ↦ B i₂ m (t, y)) x) (x k₂.castSucc) := fun m ↦
      hasDerivAt_space_slice ((hB_c1 i₂ m).differentiable (by norm_num)) t x k₂.castSucc
    have hm0 := (hasDerivAt_space_slice (hv_d 0) t x k₂.castSucc).fun_mul (hB_x 0)
    have hm1 := (hasDerivAt_space_slice (hv_d 1) t x k₂.castSucc).fun_mul (hB_x 1)
    rw [Function.update_eq_self] at hm0 hm1
    have hder := (ht_has.fun_add (hm0.fun_add hm1)).deriv
    have hfn_eq : (fun ξ ↦ deriv (fun τ ↦ W τ (Function.update x k₂.castSucc ξ) i₂) t +
          (v t (Function.update x k₂.castSucc ξ) 0 * B i₂ 0 (t, Function.update x k₂.castSucc ξ) +
            v t (Function.update x k₂.castSucc ξ) 1 *
              B i₂ 1 (t, Function.update x k₂.castSucc ξ))) =
        fun ξ ↦ deriv (fun τ ↦ W τ (Function.update x k₂.castSucc ξ) i₂) t +
          v t (Function.update x k₂.castSucc ξ) 0 *
            partialSpace 0 (fun z ↦ W t z i₂) (Function.update x k₂.castSucc ξ) +
          v t (Function.update x k₂.castSucc ξ) 1 *
            partialSpace 1 (fun z ↦ W t z i₂) (Function.update x k₂.castSucc ξ) := by
      funext ξ; simp only [B, Fin.castSucc_zero, Fin.castSucc_one]; ring
    rw [hfn_eq] at hder; simp_rw [hW_adv] at hder; rw [deriv_const] at hder
    have hm0' := hmixed_m 0; have hm1' := hmixed_m 1
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at hm0' hm1'
    rw [Fin.sum_univ_two]; simp only [Fin.castSucc_zero, Fin.castSucc_one]
    rw [← hm0', ← hm1']; linarith [hder]
  have h_in_plane_prod : ∀ (i₂ k₂ : Fin 2),
      deriv (fun τ ↦ φ τ x * B i₂ k₂ (τ, x)) t +
        ∑ m : Fin 2,
          (partialSpace k₂.castSucc (fun y ↦ φ t y * B i₂ m (t, y)) x * v t x m.castSucc +
            (φ t x * B i₂ m (t, x)) * partialSpace k₂.castSucc (fun y ↦ v t y m.castSucc) x) +
        ∑ m : Fin 2, v t x m.castSucc *
          (partialSpace m.castSucc (fun y ↦ φ t y * B i₂ k₂ (t, y)) x -
            partialSpace k₂.castSucc (fun y ↦ φ t y * B i₂ m (t, y)) x) = 0 := by
    intro i₂ k₂
    have hφ_t := hasDerivAt_time_slice hφ_d t x
    have hB_t := hasDerivAt_time_slice ((hB_c1 i₂ k₂).differentiable (by norm_num)) t x
    have hφ_m : ∀ m : Fin 2, partialSpace m.castSucc (fun y ↦ φ t y * B i₂ k₂ (t, y)) x =
        partialSpace m.castSucc (fun y ↦ φ t y) x * B i₂ k₂ (t, x) +
          φ t x * partialSpace m.castSucc (fun y ↦ B i₂ k₂ (t, y)) x := fun m ↦
      partialSpace_mul (hasDerivAt_space_slice hφ_d t x m.castSucc)
        (hasDerivAt_space_slice ((hB_c1 i₂ k₂).differentiable (by norm_num)) t x m.castSucc)
    rw [(hφ_t.fun_mul hB_t).deriv, Fin.sum_univ_two, Fin.sum_univ_two, hφ_m 0, hφ_m 1]
    have h_p := hφ_adv t x; have h_w := h_in_plane i₂ k₂; rw [Fin.sum_univ_two] at h_w
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at h_w ⊢
    linear_combination B i₂ k₂ (t, x) * h_p + φ t x * h_w
  have hzp : ∀ c : Fin 3, partialSpace c (fun _ ↦ (0 : ℝ)) x = 0 := fun c ↦ by
    simp [partialSpace_def]
  have hzt : deriv (fun _ : ℝ ↦ (0 : ℝ)) t = 0 := deriv_const _ _
  have hv_z2 : ∀ l : Fin 3, partialSpace 2 (fun y ↦ v t y l) x = 0 := fun l ↦ by
    simp_rw [partialSpace_def, hv_indep]; exact deriv_const _ _
  have h00_2 : ∀ (i₂ k₂ : Fin 2),
      deriv (fun τ ↦ A τ x i₂.castSucc k₂.castSucc) t +
        ∑ m : Fin 3, (partialSpace k₂.castSucc (fun y ↦ A t y i₂.castSucc m) x * v t x m +
          A t x i₂.castSucc m * partialSpace k₂.castSucc (fun y ↦ v t y m) x) +
        ∑ m : Fin 3, v t x m * (partialSpace m (fun y ↦ A t y i₂.castSucc k₂.castSucc) x -
          partialSpace k₂.castSucc (fun y ↦ A t y i₂.castSucc m) x) = 0 := by
    dsimp only [A]
    simp_rw [Fin.sum_univ_three, Fin.forall_fin_two, Fin.castSucc_zero, Fin.castSucc_one]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simpa [B, hv2_zero, hv2_d, hzp, Fin.sum_univ_two] using h_in_plane_prod 0 0
    · simpa [B, hv2_zero, hv2_d, hzp, Fin.sum_univ_two] using h_in_plane_prod 0 1
    · simpa [B, hv2_zero, hv2_d, hzp, Fin.sum_univ_two] using h_in_plane_prod 1 0
    · simpa [B, hv2_zero, hv2_d, hzp, Fin.sum_univ_two] using h_in_plane_prod 1 1
  have h_col2 : ∀ i₂ : Fin 2,
      deriv (fun τ ↦ A τ x i₂.castSucc 2) t +
        ∑ m : Fin 3, (partialSpace 2 (fun y ↦ A t y i₂.castSucc m) x * v t x m +
          A t x i₂.castSucc m * partialSpace 2 (fun y ↦ v t y m) x) +
        ∑ m : Fin 3, v t x m * (partialSpace m (fun y ↦ A t y i₂.castSucc 2) x -
          partialSpace 2 (fun y ↦ A t y i₂.castSucc m) x) = 0 := by
    dsimp only [A]
    simp_rw [Fin.sum_univ_three, Fin.forall_fin_two, Fin.castSucc_zero, Fin.castSucc_one]
    refine ⟨?_, ?_⟩ <;> (simp [hv2_zero, hv_z2, hzt, hzp]; ring)
  have h_row2 : ∀ k₂ : Fin 2,
      deriv (fun τ ↦ A τ x 2 k₂.castSucc) t +
        ∑ m : Fin 3, (partialSpace k₂.castSucc (fun y ↦ A t y 2 m) x * v t x m +
          A t x 2 m * partialSpace k₂.castSucc (fun y ↦ v t y m) x) +
        ∑ m : Fin 3, v t x m * (partialSpace m (fun y ↦ A t y 2 k₂.castSucc) x -
          partialSpace k₂.castSucc (fun y ↦ A t y 2 m) x) = 0 := by
    dsimp only [A]
    simp_rw [Fin.sum_univ_three, Fin.forall_fin_two, Fin.castSucc_zero, Fin.castSucc_one]
    exact ⟨by simp [hv2_zero, hzt, hzp], by simp [hv2_zero, hzt, hzp]⟩
  have h_22 : deriv (fun τ ↦ A τ x 2 2) t +
      ∑ m : Fin 3, (partialSpace 2 (fun y ↦ A t y 2 m) x * v t x m +
        A t x 2 m * partialSpace 2 (fun y ↦ v t y m) x) +
      ∑ m : Fin 3, v t x m * (partialSpace m (fun y ↦ A t y 2 2) x -
        partialSpace 2 (fun y ↦ A t y 2 m) x) = 0 := by
    dsimp only [A]; rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp [hv2_zero, hzp, hφ_z]; linarith [hφ_adv t x]
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i₂, rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last k with ⟨k₂, rfl⟩ | rfl
  · exact h00_2 i₂ k₂
  · exact h_col2 i₂
  · exact h_row2 k₂
  · exact h_22

private theorem vortexRadSq_hasDerivAt_x (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) (k : Fin 2) :
    HasDerivAt (fun ξ ↦ vortexRadSq V t (Function.update x k.castSucc ξ))
      (2 * vortexRelCoord V t x k) (x k.castSucc) := by
  fin_cases k
  · have h0 : HasDerivAt (fun ξ ↦ (ξ - V 0 * t) ^ 2 + (x 1 - V 1 * t) ^ 2)
        (2 * (x 0 - V 0 * t)) (x 0) := by
      have hp := HasDerivAt.pow ((hasDerivAt_id' (x 0)).sub_const (V 0 * t)) 2
      simpa using hp.add_const ((x 1 - V 1 * t) ^ 2)
    simpa [vortexRadSq_def, vortexRelCoord_0, vortexRelCoord_1] using h0
  · have h1 : HasDerivAt (fun ξ ↦ (x 0 - V 0 * t) ^ 2 + (ξ - V 1 * t) ^ 2)
        (2 * (x 1 - V 1 * t)) (x 1) := by
      have hp := HasDerivAt.pow ((hasDerivAt_id' (x 1)).sub_const (V 1 * t)) 2
      simpa using hp.const_add ((x 0 - V 0 * t) ^ 2)
    simpa [vortexRadSq_def, vortexRelCoord_0, vortexRelCoord_1] using h1

private theorem vortex_scalar_transport_rules (V : Fin 2 → ℝ) :
    (∀ t x, partialSpace 2 (fun y ↦ vortexRadSq V t y) x = 0) ∧
    (∀ t x, deriv (fun τ ↦ vortexRelCoord V τ x 0) t +
        vortexVelocity 5 V t x 0 * partialSpace 0 (fun y ↦ vortexRelCoord V t y 0) x +
        vortexVelocity 5 V t x 1 * partialSpace 1 (fun y ↦ vortexRelCoord V t y 0) x =
      -vortexOmega 5 (vortexRadSq V t x) * vortexRelCoord V t x 1) ∧
    (∀ t x, deriv (fun τ ↦ vortexRelCoord V τ x 1) t +
        vortexVelocity 5 V t x 0 * partialSpace 0 (fun y ↦ vortexRelCoord V t y 1) x +
        vortexVelocity 5 V t x 1 * partialSpace 1 (fun y ↦ vortexRelCoord V t y 1) x =
      vortexOmega 5 (vortexRadSq V t x) * vortexRelCoord V t x 0) ∧
    (∀ t x, deriv (fun τ ↦ vortexRadSq V τ x) t +
        vortexVelocity 5 V t x 0 * partialSpace 0 (fun y ↦ vortexRadSq V t y) x +
        vortexVelocity 5 V t x 1 * partialSpace 1 (fun y ↦ vortexRadSq V t y) x = 0) := by
  have hξ0t : ∀ t x, deriv (fun τ ↦ vortexRelCoord V τ x 0) t = -V 0 := fun t x ↦ by
    simp [vortexRelCoord_0, (((hasDerivAt_id' t).const_mul (V 0)).const_sub (x 0)).deriv]
  have hξ1t : ∀ t x, deriv (fun τ ↦ vortexRelCoord V τ x 1) t = -V 1 := fun t x ↦ by
    simp [vortexRelCoord_1, (((hasDerivAt_id' t).const_mul (V 1)).const_sub (x 1)).deriv]
  have hξ0x0 : ∀ t x, partialSpace 0 (fun y ↦ vortexRelCoord V t y 0) x = 1 := fun t x ↦ by
    rw [partialSpace_def]; exact ((hasDerivAt_id' (x 0)).sub_const (V 0 * t)).deriv
  have hξ0x1 : ∀ t x, partialSpace 1 (fun y ↦ vortexRelCoord V t y 0) x = 0 := fun t x ↦ by
    simp [partialSpace_def, vortexRelCoord_0]
  have hξ1x0 : ∀ t x, partialSpace 0 (fun y ↦ vortexRelCoord V t y 1) x = 0 := fun t x ↦ by
    simp [partialSpace_def, vortexRelCoord_1]
  have hξ1x1 : ∀ t x, partialSpace 1 (fun y ↦ vortexRelCoord V t y 1) x = 1 := fun t x ↦ by
    rw [partialSpace_def]; exact ((hasDerivAt_id' (x 1)).sub_const (V 1 * t)).deriv
  have hr2_indep : ∀ t x ξ, vortexRadSq V t (Function.update x 2 ξ) = vortexRadSq V t x :=
    fun t x ξ ↦ by simp [vortexRadSq_def, vortexRelCoord_0, vortexRelCoord_1]
  refine ⟨fun t x ↦ by simp_rw [partialSpace_def, hr2_indep]; exact deriv_const _ _,
    fun t x ↦ ?_, fun t x ↦ ?_, fun t x ↦ ?_⟩
  · rw [hξ0t, hξ0x0, hξ0x1, vortexVelocity_def]; simp; ring
  · rw [hξ1t, hξ1x0, hξ1x1, vortexVelocity_def]; simp
  · have hr_t : HasDerivAt (fun τ ↦ vortexRadSq V τ x)
        (2 * vortexRelCoord V t x 0 * (-V 0) + 2 * vortexRelCoord V t x 1 * (-V 1)) t := by
      have h0 : HasDerivAt (fun τ ↦ (x 0 - V 0 * τ) ^ 2) (2 * (x 0 - V 0 * t) * (-V 0)) t :=
        (HasDerivAt.pow ((hasDerivAt_const t (x 0)).fun_sub
          ((hasDerivAt_id' t).const_mul (V 0))) 2).congr_deriv (by ring)
      have h1 : HasDerivAt (fun τ ↦ (x 1 - V 1 * τ) ^ 2) (2 * (x 1 - V 1 * t) * (-V 1)) t :=
        (HasDerivAt.pow ((hasDerivAt_const t (x 1)).fun_sub
          ((hasDerivAt_id' t).const_mul (V 1))) 2).congr_deriv (by ring)
      simpa [vortexRadSq_def, vortexRelCoord_0, vortexRelCoord_1] using h0.fun_add h1
    have hr_x0 : partialSpace 0 (fun y ↦ vortexRadSq V t y) x = 2 * vortexRelCoord V t x 0 := by
      rw [partialSpace_def]; exact (vortexRadSq_hasDerivAt_x V t x 0).deriv
    have hr_x1 : partialSpace 1 (fun y ↦ vortexRadSq V t y) x = 2 * vortexRelCoord V t x 1 := by
      rw [partialSpace_def]; exact (vortexRadSq_hasDerivAt_x V t x 1).deriv
    rw [hr_t.deriv, hr_x0, hr_x1, vortexVelocity_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private theorem vortex_radial_advection_zero {f : ℝ → ℝ}
    (hf : ∀ rSq : ℝ, 0 ≤ rSq → DifferentiableAt ℝ f rSq)
    (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) :
    deriv (fun τ ↦ f (vortexRadSq V τ x)) t +
      vortexVelocity 5 V t x 0 * partialSpace 0 (fun y ↦ f (vortexRadSq V t y)) x +
      vortexVelocity 5 V t x 1 * partialSpace 1 (fun y ↦ f (vortexRadSq V t y)) x = 0 := by
  have hr_d := (vortexRadSq_contDiff V).differentiable (by norm_num)
  have hf_at := hf (vortexRadSq V t x) (vortexRadSq_nonneg V t x)
  have hdt : deriv (fun τ ↦ f (vortexRadSq V τ x)) t =
      deriv f (vortexRadSq V t x) * deriv (fun τ ↦ vortexRadSq V τ x) t :=
    (hf_at.hasDerivAt.comp t (hasDerivAt_time_slice hr_d t x)).deriv
  have hdx : ∀ k : Fin 3, partialSpace k (fun y ↦ f (vortexRadSq V t y)) x =
      deriv f (vortexRadSq V t x) * partialSpace k (fun y ↦ vortexRadSq V t y) x := fun k ↦ by
    rw [partialSpace_def]
    have hxk : vortexRadSq V t (Function.update x k (x k)) = vortexRadSq V t x := by
      rw [Function.update_eq_self]
    exact (hf_at.hasDerivAt.comp_of_eq (x k) (hasDerivAt_space_slice hr_d t x k) hxk.symm).deriv
  rw [hdt, hdx 0, hdx 1]
  linear_combination deriv f (vortexRadSq V t x) * (vortex_scalar_transport_rules V).2.2.2 t x

private theorem vortex_phi_radial_derivs (V : Fin 2 → ℝ) :
    (∀ t x ξ, vortexPhi V t (Function.update x 2 ξ) = vortexPhi V t x) ∧
    (∀ t x, deriv (fun τ ↦ vortexPhi V τ x) t +
      vortexVelocity 5 V t x 0 * partialSpace 0 (fun y ↦ vortexPhi V t y) x +
      vortexVelocity 5 V t x 1 * partialSpace 1 (fun y ↦ vortexPhi V t y) x = 0) := by
  have hdiff : ∀ rSq : ℝ, 0 ≤ rSq → DifferentiableAt ℝ
      (fun r ↦ ((vortexTempFactor (7 / 5) 5 r) ^ (1 / (7 / 5 - 1 : ℝ))) ^ (1 / 3 : ℝ)) rSq :=
    fun rSq hr ↦ by
      have hT_pos := (vortexTempFactor_pos_benchmark hr).1
      have hT_d : DifferentiableAt ℝ (fun r ↦ vortexTempFactor (7 / 5) 5 r) rSq := by
        simp only [vortexTempFactor_def]
        exact (differentiableAt_const _).sub
          ((((differentiableAt_const 1).sub differentiableAt_id).exp).const_mul _)
      have hd_ne : (vortexTempFactor (7 / 5) 5 rSq) ^ (1 / (7 / 5 - 1 : ℝ)) ≠ 0 :=
        (Real.rpow_pos_of_pos hT_pos _).ne'
      exact ((hT_d.hasDerivAt.rpow_const (Or.inl hT_pos.ne')).rpow_const
        (Or.inl hd_ne)).differentiableAt
  refine ⟨fun t x ξ ↦ by simp [vortexPhi, vortexDensity_def, vortexRadSq_def,
    vortexRelCoord_0, vortexRelCoord_1], fun t x ↦ ?_⟩
  simpa [vortexPhi, vortexDensity_def] using vortex_radial_advection_zero hdiff V t x

private theorem vortexOmega_diff : Differentiable ℝ (fun rSq ↦ vortexOmega 5 rSq) := fun rSq ↦ by
  simp only [vortexOmega_def]
  exact (((differentiableAt_const 1).sub differentiableAt_id).div_const 2).exp.const_mul _

private theorem vortexOmega_deriv (rSq : ℝ) :
    deriv (fun r ↦ vortexOmega 5 r) rSq = -(1 / 2 : ℝ) * vortexOmega 5 rSq := by
  have hlin : HasDerivAt (fun r : ℝ ↦ (1 - r) / 2) (-(1 / 2 : ℝ)) rSq :=
    (((hasDerivAt_id' rSq).const_sub 1).div_const 2).congr_deriv (by ring)
  have hd := (hlin.exp).const_mul (5 / (2 * Real.pi))
  simp_rw [vortexOmega_def]; rw [hd.deriv]; ring

private theorem vortex_rot_jacobian_and_advection (V : Fin 2 → ℝ) :
    (∀ t x (i : Fin 2), deriv (fun τ ↦ vortexRotVec V τ x i) t +
      vortexVelocity 5 V t x 0 * partialSpace 0 (fun y ↦ vortexRotVec V t y i) x +
      vortexVelocity 5 V t x 1 * partialSpace 1 (fun y ↦ vortexRotVec V t y i) x = 0) ∧
    (∀ t x i k, vortexExactDistortion 1 (7 / 5) 5 V t x i k = planarDistortionEmbed
      (vortexPhi V t x • Matrix.of fun i₂ k₂ : Fin 2 ↦
        partialSpace k₂.castSucc (fun y ↦ vortexRotVec V t y i₂) x) (vortexPhi V t x) i k) := by
  have hω_adv := vortex_radial_advection_zero (fun r _ ↦ vortexOmega_diff r) V
  let θfn : ℝ → Vec3 → ℝ := fun t x ↦ -t * vortexOmega 5 (vortexRadSq V t x)
  have hθ_c2 : ContDiff ℝ 2 (fun q : ℝ × Vec3 ↦ θfn q.1 q.2) :=
    contDiff_fst.neg.mul (vortexOmega_contDiff V)
  have hθ_d := hθ_c2.differentiable (by norm_num)
  have hω_d := (vortexOmega_contDiff V).differentiable (by norm_num)
  have hθ_adv : ∀ t x, deriv (fun τ ↦ θfn τ x) t +
      vortexVelocity 5 V t x 0 * partialSpace 0 (fun y ↦ θfn t y) x +
      vortexVelocity 5 V t x 1 * partialSpace 1 (fun y ↦ θfn t y) x =
      -vortexOmega 5 (vortexRadSq V t x) := fun t x ↦ by
    have hθ_t : deriv (fun τ ↦ θfn τ x) t =
        -vortexOmega 5 (vortexRadSq V t x) +
          -t * deriv (fun τ ↦ vortexOmega 5 (vortexRadSq V τ x)) t := by
      have hm := (hasDerivAt_id' t).neg.fun_mul (hasDerivAt_time_slice hω_d t x)
      simpa [θfn] using hm.deriv
    have hθ_x : ∀ k : Fin 3, partialSpace k (fun y ↦ θfn t y) x =
        -t * partialSpace k (fun y ↦ vortexOmega 5 (vortexRadSq V t y)) x := fun k ↦ by
      rw [partialSpace_def]; exact ((hasDerivAt_space_slice hω_d t x k).const_mul (-t)).deriv
    rw [hθ_t, hθ_x 0, hθ_x 1]; linear_combination -t * hω_adv t x
  have hθ_grad : ∀ (k : Fin 2) t x, partialSpace k.castSucc (fun y ↦ θfn t y) x =
      t * vortexOmega 5 (vortexRadSq V t x) * vortexRelCoord V t x k := fun k t x ↦ by
    rw [partialSpace_def]
    have hxk : vortexRadSq V t (Function.update x k.castSucc (x k.castSucc)) =
        vortexRadSq V t x := by rw [Function.update_eq_self]
    have hc := ((vortexOmega_diff _).hasDerivAt.comp_of_eq (x k.castSucc)
      (vortexRadSq_hasDerivAt_x V t x k) hxk.symm).const_mul (-t)
    simp only [θfn]
    have hfn_eq : (fun ξ ↦ -t * vortexOmega 5 (vortexRadSq V t (Function.update x k.castSucc ξ))) =
        fun ξ ↦ -t * ((fun r ↦ vortexOmega 5 r) ∘
          fun ξ ↦ vortexRadSq V t (Function.update x k.castSucc ξ)) ξ := rfl
    rw [hfn_eq, hc.deriv, vortexOmega_deriv]; ring
  have hξ_x : ∀ (m k : Fin 2) t x,
      partialSpace k.castSucc (fun y ↦ vortexRelCoord V t y m) x = if m = k then 1 else 0 := by
    intro m k t x; fin_cases m <;> fin_cases k
    · rw [partialSpace_def]; exact ((hasDerivAt_id' (x 0)).sub_const (V 0 * t)).deriv
    · simp [partialSpace_def, vortexRelCoord_0]
    · simp [partialSpace_def, vortexRelCoord_1]
    · rw [partialSpace_def]; exact ((hasDerivAt_id' (x 1)).sub_const (V 1 * t)).deriv
  have hξ_d : ∀ m : Fin 2, Differentiable ℝ (fun q : ℝ × Vec3 ↦ vortexRelCoord V q.1 q.2 m) := by
    have hc : ∀ j : Fin 3, Differentiable ℝ (fun q : ℝ × Vec3 ↦ q.2 j) :=
      fun j ↦ ((contDiff_pi.mp (contDiff_snd (n := 1))) j).differentiable (by norm_num)
    rw [Fin.forall_fin_two]
    exact ⟨(hc 0).sub ((differentiable_const _).mul differentiable_fst),
      (hc 1).sub ((differentiable_const _).mul differentiable_fst)⟩
  have hR_t : ∀ t x,
      deriv (fun τ ↦ vortexRotVec V τ x 0) t = -(Real.sin (θfn t x) * vortexRelCoord V t x 0 +
          Real.cos (θfn t x) * vortexRelCoord V t x 1) * deriv (fun τ ↦ θfn τ x) t +
          (Real.cos (θfn t x) * deriv (fun τ ↦ vortexRelCoord V τ x 0) t -
            Real.sin (θfn t x) * deriv (fun τ ↦ vortexRelCoord V τ x 1) t) ∧
      deriv (fun τ ↦ vortexRotVec V τ x 1) t = (Real.cos (θfn t x) * vortexRelCoord V t x 0 -
          Real.sin (θfn t x) * vortexRelCoord V t x 1) * deriv (fun τ ↦ θfn τ x) t +
          (Real.sin (θfn t x) * deriv (fun τ ↦ vortexRelCoord V τ x 0) t +
            Real.cos (θfn t x) * deriv (fun τ ↦ vortexRelCoord V τ x 1) t) := fun t x ↦ by
    have ht_θ := hasDerivAt_time_slice hθ_d t x
    have ht_0 := hasDerivAt_time_slice (hξ_d 0) t x
    have ht_1 := hasDerivAt_time_slice (hξ_d 1) t x
    have hcos := (Real.hasDerivAt_cos (θfn t x)).comp t ht_θ
    have hsin := (Real.hasDerivAt_sin (θfn t x)).comp t ht_θ
    have hc0d := ((hcos.fun_mul ht_0).fun_sub (hsin.fun_mul ht_1)).deriv
    have hc1d := ((hsin.fun_mul ht_0).fun_add (hcos.fun_mul ht_1)).deriv
    dsimp only [Function.comp_def] at hc0d hc1d
    exact ⟨by simp_rw [vortexRotVec, Matrix.cons_val_zero]; rw [hc0d]; ring,
      by simp_rw [vortexRotVec, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [hc1d]; ring⟩
  have hR_x : ∀ (k : Fin 2) (t : ℝ) (x : Vec3),
      partialSpace k.castSucc (fun y ↦ vortexRotVec V t y 0) x =
        -(Real.sin (θfn t x) * vortexRelCoord V t x 0 +
            Real.cos (θfn t x) * vortexRelCoord V t x 1) *
            partialSpace k.castSucc (fun y ↦ θfn t y) x +
          (Real.cos (θfn t x) * partialSpace k.castSucc (fun y ↦ vortexRelCoord V t y 0) x -
            Real.sin (θfn t x) * partialSpace k.castSucc (fun y ↦ vortexRelCoord V t y 1) x) ∧
      partialSpace k.castSucc (fun y ↦ vortexRotVec V t y 1) x =
        (Real.cos (θfn t x) * vortexRelCoord V t x 0 -
            Real.sin (θfn t x) * vortexRelCoord V t x 1) *
            partialSpace k.castSucc (fun y ↦ θfn t y) x +
          (Real.sin (θfn t x) * partialSpace k.castSucc (fun y ↦ vortexRelCoord V t y 0) x +
            Real.cos (θfn t x) * partialSpace k.castSucc (fun y ↦ vortexRelCoord V t y 1) x) := by
    intro k t x
    have hx_θ := hasDerivAt_space_slice hθ_d t x k.castSucc
    have hx_0 := hasDerivAt_space_slice (hξ_d 0) t x k.castSucc
    have hx_1 := hasDerivAt_space_slice (hξ_d 1) t x k.castSucc
    have hx_eq : θfn t (Function.update x k.castSucc (x k.castSucc)) = θfn t x := by
      rw [Function.update_eq_self]
    have hcos := (Real.hasDerivAt_cos (θfn t x)).comp_of_eq (x k.castSucc) hx_θ hx_eq.symm
    have hsin := (Real.hasDerivAt_sin (θfn t x)).comp_of_eq (x k.castSucc) hx_θ hx_eq.symm
    have hm0 := ((hcos.fun_mul hx_0).fun_sub (hsin.fun_mul hx_1)).deriv
    have hm1 := ((hsin.fun_mul hx_0).fun_add (hcos.fun_mul hx_1)).deriv
    dsimp only [Function.comp_def] at hm0 hm1
    rw [Function.update_eq_self] at hm0 hm1
    refine ⟨?_, ?_⟩
    · rw [partialSpace_def]; simp_rw [vortexRotVec, Matrix.cons_val_zero]; rw [hm0]; ring
    · rw [partialSpace_def]; simp_rw [vortexRotVec, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hm1]; ring
  have hrules := vortex_scalar_transport_rules V
  refine ⟨fun t x ↦ ?_, fun t x i k ↦ ?_⟩
  · have ht := hR_t t x; have hx0 := hR_x 0 t x; have hx1 := hR_x 1 t x
    have hx01 := hx0.1; have hx02 := hx0.2; have hx11 := hx1.1; have hx12 := hx1.2
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at hx01 hx02 hx11 hx12
    have hθa := hθ_adv t x; have hξ0a := hrules.2.1 t x; have hξ1a := hrules.2.2.1 t x
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [ht.1, hx01, hx11]
      linear_combination -(Real.sin (θfn t x) * vortexRelCoord V t x 0 +
          Real.cos (θfn t x) * vortexRelCoord V t x 1) * hθa +
        Real.cos (θfn t x) * hξ0a - Real.sin (θfn t x) * hξ1a
    · rw [ht.2, hx02, hx12]
      linear_combination (Real.cos (θfn t x) * vortexRelCoord V t x 0 -
          Real.sin (θfn t x) * vortexRelCoord V t x 1) * hθa +
        Real.sin (θfn t x) * hξ0a + Real.cos (θfn t x) * hξ1a
  · have hD_rel : (vortexDensity (7 / 5) 5 V t x / 1) ^ (1 / 3 : ℝ) = vortexPhi V t x := by
      simp [vortexPhi]
    have hx0 := hR_x 0 t x; have hx1 := hR_x 1 t x
    have h00' := hx0.1; have h10' := hx0.2; have h01' := hx1.1; have h11' := hx1.2
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at h00' h01' h10' h11'
    have hg0 := hθ_grad 0 t x; have hg1 := hθ_grad 1 t x
    have hx00 := hξ_x 0 0 t x; have hx01_ := hξ_x 0 1 t x
    have hx10 := hξ_x 1 0 t x; have hx11_ := hξ_x 1 1 t x
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at hg0 hg1 hx00 hx01_ hx10 hx11_
    dsimp only [θfn] at hg0 hg1 h00' h01' h10' h11'
    rw [hg0, hx00, hx10] at h00' h10'
    rw [hg1, hx01_, hx11_] at h01' h11'
    simp only [Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte] at h00' h01' h10' h11'
    rw [vortexExactDistortion_def, hD_rel]
    have hmat : (vortexPhi V t x •
        (Matrix.of ![![Real.cos (-t * vortexOmega 5 (vortexRadSq V t x)),
            -Real.sin (-t * vortexOmega 5 (vortexRadSq V t x))],
          ![Real.sin (-t * vortexOmega 5 (vortexRadSq V t x)),
            Real.cos (-t * vortexOmega 5 (vortexRadSq V t x))]] *
        Matrix.of ![![1 - t * vortexOmega 5 (vortexRadSq V t x) * vortexRelCoord V t x 0 *
            vortexRelCoord V t x 1,
          -t * vortexOmega 5 (vortexRadSq V t x) * vortexRelCoord V t x 1 ^ 2],
          ![t * vortexOmega 5 (vortexRadSq V t x) * vortexRelCoord V t x 0 ^ 2,
          1 + t * vortexOmega 5 (vortexRadSq V t x) * vortexRelCoord V t x 0 *
            vortexRelCoord V t x 1]])) =
        vortexPhi V t x • Matrix.of fun i₂ k₂ : Fin 2 ↦
          partialSpace k₂.castSucc (fun y ↦ vortexRotVec V t y i₂) x := by
      rw [← Matrix.ext_iff]
      simp only [Fin.forall_fin_two, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.castSucc_zero, Fin.castSucc_one]
      exact ⟨⟨congrArg (vortexPhi V t x * ·) (by linear_combination -h00'),
          congrArg (vortexPhi V t x * ·) (by linear_combination -h01')⟩,
        ⟨congrArg (vortexPhi V t x * ·) (by linear_combination -h10'),
          congrArg (vortexPhi V t x * ·) (by linear_combination -h11')⟩⟩
    exact congrArg (fun M ↦ planarDistortionEmbed M (vortexPhi V t x) i k) hmat

private theorem vortex_velocity_div_and_grad (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) :
    spatialDiv (fun y ↦ vortexVelocity 5 V t y) x = 0 ∧
    (∀ i : Fin 2, deriv (fun τ ↦ vortexVelocity 5 V τ x i.castSucc) t +
      vortexVelocity 5 V t x 0 * partialSpace 0 (fun y ↦ vortexVelocity 5 V t y i.castSucc) x +
      vortexVelocity 5 V t x 1 * partialSpace 1 (fun y ↦ vortexVelocity 5 V t y i.castSucc) x +
      partialSpace i.castSucc (fun y ↦ vortexPressure (7 / 5) 5 V t y) x /
        vortexDensity (7 / 5) 5 V t x = 0) := by
  have hω_adv := vortex_radial_advection_zero (fun r _ ↦ vortexOmega_diff r) V t x
  have hrules := vortex_scalar_transport_rules V
  have hω_d := (vortexOmega_contDiff V).differentiable (by norm_num)
  have hω_gx : ∀ k : Fin 2, partialSpace k.castSucc (fun y ↦ vortexOmega 5 (vortexRadSq V t y)) x =
      -(vortexOmega 5 (vortexRadSq V t x)) * vortexRelCoord V t x k := fun k ↦ by
    rw [partialSpace_def]
    have hxk : vortexRadSq V t (Function.update x k.castSucc (x k.castSucc)) =
        vortexRadSq V t x := by rw [Function.update_eq_self]
    have hc := (vortexOmega_diff _).hasDerivAt.comp_of_eq (x k.castSucc)
      (vortexRadSq_hasDerivAt_x V t x k) hxk.symm
    change deriv (fun ξ ↦ ((fun r ↦ vortexOmega 5 r) ∘
      fun ξ ↦ vortexRadSq V t (Function.update x k.castSucc ξ)) ξ) (x k.castSucc) = _
    rw [hc.deriv, vortexOmega_deriv]; ring
  have hω_dx0 := hasDerivAt_space_slice hω_d t x 0
  have hω_dx1 := hasDerivAt_space_slice hω_d t x 1
  have hv0_0 : partialSpace 0 (fun y ↦ vortexVelocity 5 V t y 0) x =
      -(partialSpace 0 (fun y ↦ vortexOmega 5 (vortexRadSq V t y)) x *
        vortexRelCoord V t x 1) := by
    have hξ : HasDerivAt (fun ξ ↦ vortexRelCoord V t (Function.update x 0 ξ) 1) 0 (x 0) := by
      simp only [Fin.isValue, vortexRelCoord_1, ne_eq, one_ne_zero, not_false_eq_true,
        Function.update_of_ne]
      exact hasDerivAt_const _ _
    have hm := hω_dx0.fun_mul hξ; rw [Function.update_eq_self] at hm
    have hs := (hasDerivAt_const (x 0) (V 0)).fun_sub hm
    rw [partialSpace_def]
    have hfn : (fun ξ ↦ vortexVelocity 5 V t (Function.update x 0 ξ) 0) = fun ξ ↦
        V 0 - vortexOmega 5 (vortexRadSq V t (Function.update x 0 ξ)) *
          vortexRelCoord V t (Function.update x 0 ξ) 1 := rfl
    rw [hfn, hs.deriv]; simp only [mul_zero, add_zero, zero_sub]
  have hv1_1 : partialSpace 1 (fun y ↦ vortexVelocity 5 V t y 1) x =
      partialSpace 1 (fun y ↦ vortexOmega 5 (vortexRadSq V t y)) x * vortexRelCoord V t x 0 := by
    have hξ : HasDerivAt (fun ξ ↦ vortexRelCoord V t (Function.update x 1 ξ) 0) 0 (x 1) := by
      simp only [Fin.isValue, vortexRelCoord_0, ne_eq, zero_ne_one, not_false_eq_true,
        Function.update_of_ne]
      exact hasDerivAt_const _ _
    have hm := hω_dx1.fun_mul hξ; rw [Function.update_eq_self] at hm
    have hs := (hasDerivAt_const (x 1) (V 1)).fun_add hm
    rw [partialSpace_def]
    have hfn : (fun ξ ↦ vortexVelocity 5 V t (Function.update x 1 ξ) 1) = fun ξ ↦
        V 1 + vortexOmega 5 (vortexRadSq V t (Function.update x 1 ξ)) *
          vortexRelCoord V t (Function.update x 1 ξ) 0 := rfl
    rw [hfn, hs.deriv]; simp only [mul_zero, add_zero, zero_add]
  have hv2_2 : partialSpace 2 (fun y ↦ vortexVelocity 5 V t y 2) x = 0 := by
    simp [vortexVelocity_def, partialSpace_def]
  constructor
  · rw [spatialDiv_def, Fin.sum_univ_three]
    change partialSpace 0 (fun y ↦ vortexVelocity 5 V t y 0) x +
      partialSpace 1 (fun y ↦ vortexVelocity 5 V t y 1) x +
      partialSpace 2 (fun y ↦ vortexVelocity 5 V t y 2) x = 0
    have hg0 := hω_gx 0; have hg1 := hω_gx 1
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at hg0 hg1
    rw [hv0_0, hv1_1, hv2_2, hg0, hg1]; ring
  · intro i
    have hT_pos := (vortexTempFactor_pos_benchmark (vortexRadSq_nonneg V t x)).1
    have hT_deriv : ∀ rSq : ℝ, HasDerivAt (fun r ↦ vortexTempFactor (7 / 5) 5 r)
        (((7 / 5 : ℝ) - 1) * 5 ^ 2 / (8 * (7 / 5) * Real.pi ^ 2) * Real.exp (1 - rSq)) rSq :=
      fun rSq ↦ by
        have he : HasDerivAt (fun r : ℝ ↦ Real.exp (1 - r)) (-Real.exp (1 - rSq)) rSq := by
          simpa using ((hasDerivAt_id' rSq).const_sub 1).exp
        simpa [vortexTempFactor_def] using ((he.const_mul
          (((7 / 5 : ℝ) - 1) * 5 ^ 2 / (8 * (7 / 5) * Real.pi ^ 2))).const_sub 1).congr_deriv
          (by ring)
    have hP_deriv : HasDerivAt (fun r ↦ vortexTempFactor (7 / 5) 5 r ^ ((7 / 5 : ℝ) / (7 / 5 - 1)))
        (((7 / 5 : ℝ) / (7 / 5 - 1)) * vortexTempFactor (7 / 5) 5 (vortexRadSq V t x) ^
          (1 / (7 / 5 - 1 : ℝ)) *
          (((7 / 5 : ℝ) - 1) * 5 ^ 2 / (8 * (7 / 5) * Real.pi ^ 2) *
            Real.exp (1 - vortexRadSq V t x))) (vortexRadSq V t x) :=
      ((hT_deriv (vortexRadSq V t x)).rpow_const (Or.inl hT_pos.ne')).congr_deriv (by
        rw [show (7 / 5 : ℝ) / (7 / 5 - 1) - 1 = 1 / (7 / 5 - 1) by norm_num]; ring)
    have hp_grad : partialSpace i.castSucc (fun y ↦ vortexPressure (7 / 5) 5 V t y) x /
        vortexDensity (7 / 5) 5 V t x =
        vortexOmega 5 (vortexRadSq V t x) ^ 2 * vortexRelCoord V t x i := by
      have hxi : vortexRadSq V t (Function.update x i.castSucc (x i.castSucc)) =
          vortexRadSq V t x := by rw [Function.update_eq_self]
      have hcomp := hP_deriv.comp_of_eq (x i.castSucc) (vortexRadSq_hasDerivAt_x V t x i) hxi.symm
      simp_rw [vortexPressure_def, vortexDensity_def, partialSpace_def]
      rw [show (fun ξ ↦ vortexTempFactor (7 / 5) 5
          (vortexRadSq V t (Function.update x i.castSucc ξ)) ^ ((7 / 5 : ℝ) / (7 / 5 - 1))) =
        (fun r ↦ vortexTempFactor (7 / 5) 5 r ^ ((7 / 5 : ℝ) / (7 / 5 - 1))) ∘
          fun ξ ↦ vortexRadSq V t (Function.update x i.castSucc ξ) from rfl, hcomp.deriv]
      have h_omega_sq : vortexOmega 5 (vortexRadSq V t x) ^ 2 =
          (5 ^ 2 / (4 * Real.pi ^ 2)) * Real.exp (1 - vortexRadSq V t x) := by
        rw [vortexOmega_def, mul_pow, ← Real.exp_nat_mul]; congr 1 <;> [ring; (congr 1; ring)]
      have hT_ne : vortexTempFactor (7 / 5) 5 (vortexRadSq V t x) ^ (1 / (7 / 5 - 1 : ℝ)) ≠ 0 :=
        (Real.rpow_pos_of_pos hT_pos _).ne'
      rw [h_omega_sq]; field_simp [hT_ne]; ring
    have hω_t := hasDerivAt_time_slice hω_d t x
    have hξ0_t : HasDerivAt (fun τ ↦ vortexRelCoord V τ x 0)
        (deriv (fun τ ↦ vortexRelCoord V τ x 0) t) t := (((hasDerivAt_const t (x 0)).sub
      ((hasDerivAt_id' t).const_mul (V 0))).differentiableAt).hasDerivAt
    have hξ1_t : HasDerivAt (fun τ ↦ vortexRelCoord V τ x 1)
        (deriv (fun τ ↦ vortexRelCoord V τ x 1) t) t := (((hasDerivAt_const t (x 1)).sub
      ((hasDerivAt_id' t).const_mul (V 1))).differentiableAt).hasDerivAt
    rw [hp_grad]; clear hp_grad
    revert i; rw [Fin.forall_fin_two]; simp only [Fin.castSucc_zero, Fin.castSucc_one]
    refine ⟨?_, ?_⟩
    · have ht0 := ((hasDerivAt_const t (V 0)).fun_sub (hω_t.fun_mul hξ1_t)).deriv
      have hx01 : partialSpace 1 (fun y ↦ vortexVelocity 5 V t y 0) x =
          -(partialSpace 1 (fun y ↦ vortexOmega 5 (vortexRadSq V t y)) x *
            vortexRelCoord V t x 1 + vortexOmega 5 (vortexRadSq V t x)) := by
        have hξ1 : HasDerivAt (fun ξ ↦ vortexRelCoord V t (Function.update x 1 ξ) 1) 1 (x 1) := by
          simp only [vortexRelCoord_1, Function.update_self]
          exact (hasDerivAt_id' (x 1)).sub_const (V 1 * t)
        have hm := hω_dx1.fun_mul hξ1; rw [Function.update_eq_self] at hm
        rw [partialSpace_def]; simp_rw [vortexVelocity_def, Matrix.cons_val_zero]
        rw [((hasDerivAt_const (x 1) (V 0)).fun_sub hm).deriv]; ring
      have ht0' : deriv (fun τ ↦ vortexVelocity 5 V τ x 0) t =
          -(deriv (fun τ ↦ vortexOmega 5 (vortexRadSq V τ x)) t * vortexRelCoord V t x 1 +
            vortexOmega 5 (vortexRadSq V t x) * deriv (fun τ ↦ vortexRelCoord V τ x 1) t) := by
        simp_rw [vortexVelocity_def, Matrix.cons_val_zero]; rw [ht0]; dsimp only; ring
      rw [ht0', hv0_0, hx01]
      have ha1 := hrules.2.2.1 t x
      rw [show partialSpace 0 (fun y ↦ vortexRelCoord V t y 1) x = 0 by
          simp [partialSpace_def, vortexRelCoord_1],
        show partialSpace 1 (fun y ↦ vortexRelCoord V t y 1) x = 1 by
          rw [partialSpace_def]; exact ((hasDerivAt_id' (x 1)).sub_const (V 1 * t)).deriv] at ha1
      rw [vortexVelocity_def] at hω_adv ha1 ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hω_adv ha1 ⊢
      linear_combination -vortexRelCoord V t x 1 * hω_adv - vortexOmega 5 (vortexRadSq V t x) * ha1
    · have ht1 := ((hasDerivAt_const t (V 1)).fun_add (hω_t.fun_mul hξ0_t)).deriv
      have hx10 : partialSpace 0 (fun y ↦ vortexVelocity 5 V t y 1) x =
          partialSpace 0 (fun y ↦ vortexOmega 5 (vortexRadSq V t y)) x * vortexRelCoord V t x 0 +
            vortexOmega 5 (vortexRadSq V t x) := by
        have hξ0 : HasDerivAt (fun ξ ↦ vortexRelCoord V t (Function.update x 0 ξ) 0) 1 (x 0) := by
          simp only [vortexRelCoord_0, Function.update_self]
          exact (hasDerivAt_id' (x 0)).sub_const (V 0 * t)
        have hm := hω_dx0.fun_mul hξ0; rw [Function.update_eq_self] at hm
        rw [partialSpace_def]
        simp_rw [vortexVelocity_def, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [((hasDerivAt_const (x 0) (V 1)).fun_add hm).deriv]; ring
      have ht1' : deriv (fun τ ↦ vortexVelocity 5 V τ x 1) t =
          deriv (fun τ ↦ vortexOmega 5 (vortexRadSq V τ x)) t * vortexRelCoord V t x 0 +
            vortexOmega 5 (vortexRadSq V t x) * deriv (fun τ ↦ vortexRelCoord V τ x 0) t := by
        simp_rw [vortexVelocity_def, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [ht1]; dsimp only; ring
      rw [ht1', hx10, hv1_1]
      have ha0 := hrules.2.1 t x
      rw [show partialSpace 0 (fun y ↦ vortexRelCoord V t y 0) x = 1 by
          rw [partialSpace_def]; exact ((hasDerivAt_id' (x 0)).sub_const (V 0 * t)).deriv,
        show partialSpace 1 (fun y ↦ vortexRelCoord V t y 0) x = 0 by
          simp [partialSpace_def, vortexRelCoord_0]] at ha0
      rw [vortexVelocity_def] at hω_adv ha0 ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hω_adv ha0 ⊢
      linear_combination vortexRelCoord V t x 0 * hω_adv + vortexOmega 5 (vortexRadSq V t x) * ha0

private theorem vortex_det_eq (V : Fin 2 → ℝ) (τ : ℝ) (y : Vec3) :
    1 * (vortexExactDistortion 1 (7 / 5) 5 V τ y).det = vortexDensity (7 / 5) 5 V τ y := by
  have hT_pos := (vortexTempFactor_pos_benchmark (vortexRadSq_nonneg V τ y)).1
  rw [one_mul, vortexExactDistortion_def, det_planarDistortionEmbed, Matrix.det_smul,
    Fintype.card_fin, Matrix.det_mul]
  have hRdet : (Matrix.of ![![Real.cos (-τ * vortexOmega 5 (vortexRadSq V τ y)),
      -Real.sin (-τ * vortexOmega 5 (vortexRadSq V τ y))],
      ![Real.sin (-τ * vortexOmega 5 (vortexRadSq V τ y)),
        Real.cos (-τ * vortexOmega 5 (vortexRadSq V τ y))]]).det = 1 := by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [Real.sin_sq_add_cos_sq (-τ * vortexOmega 5 (vortexRadSq V τ y))]
  have hMdet : (Matrix.of ![![1 - τ * vortexOmega 5 (vortexRadSq V τ y) *
        vortexRelCoord V τ y 0 * vortexRelCoord V τ y 1,
      -τ * vortexOmega 5 (vortexRadSq V τ y) * vortexRelCoord V τ y 1 ^ 2],
      ![τ * vortexOmega 5 (vortexRadSq V τ y) * vortexRelCoord V τ y 0 ^ 2,
        1 + τ * vortexOmega 5 (vortexRadSq V τ y) *
          vortexRelCoord V τ y 0 * vortexRelCoord V τ y 1]]).det = 1 := by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hRdet, hMdet, mul_one, mul_one, ← pow_succ', vortexDensity_def, div_one,
    ← Real.rpow_natCast _ 3, ← Real.rpow_mul (Real.rpow_nonneg hT_pos.le _)]
  norm_num

private theorem vortex_init_and_admissible (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) :
    vortexExactDistortion 1 (7 / 5) 5 ![1, 1] 0 x = vortexInitDistortion 1 (7 / 5) 5 x ∧
    (stiffenedGasGPRClosure vortexGasEOS).IsAdmissible (vortexExactState V t x) ∧
    vortexDensity (7 / 5) 5 V t ![V 0 * t, V 1 * t, 0] ≠
      vortexDensity (7 / 5) 5 V t ![V 0 * t + 1, V 1 * t, 0] := by
  have hT_pos : ∀ τ y, 0 < vortexTempFactor (7 / 5) 5 (vortexRadSq V τ y) := fun τ y ↦
    (vortexTempFactor_pos_benchmark (vortexRadSq_nonneg V τ y)).1
  have hinit : vortexExactDistortion 1 (7 / 5) 5 ![1, 1] 0 x =
      vortexInitDistortion 1 (7 / 5) 5 x := by
    rw [vortexExactDistortion_def, vortexInitDistortion_def]
    simp only [zero_mul, neg_zero, Real.cos_zero, Real.sin_zero, sub_zero, add_zero]
    have hR : (Matrix.of ![![(1 : ℝ), 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hR, Matrix.mul_one]
    have hmul : ((vortexDensity (7 / 5) 5 ![1, 1] 0 x / 1) ^ (1 / 3 : ℝ)) * 1 =
        (vortexDensity (7 / 5) 5 ![1, 1] 0 x / 1) ^ (1 / 3 : ℝ) := mul_one _
    nth_rw 2 [← hmul]; rw [planarDistortionEmbed_smul, planarDistortionEmbed_one]
  have hadm : (stiffenedGasGPRClosure vortexGasEOS).IsAdmissible (vortexExactState V t x) := by
    rw [GPRClosure.isAdmissible_iff, stiffenedGasGPRClosure_rho0]
    have hdet_pos : 0 < (vortexExactState V t x).A.det := by
      have hd := vortex_det_eq V t x; rw [one_mul] at hd
      rw [vortexExactState_def]; dsimp; rw [hd]; exact Real.rpow_pos_of_pos (hT_pos t x) _
    have hρ_eq : recoveredDensity vortexGasEOS.ρ₀ (vortexExactState V t x) =
        vortexDensity (7 / 5) 5 V t x := by
      rw [recoveredDensity_def, vortexGasEOS_def]; exact vortex_det_eq V t x
    have hv_eq : recoveredVelocity vortexGasEOS.ρ₀ (vortexExactState V t x) =
        vortexVelocity 5 V t x := by
      have hρ_ne : vortexDensity (7 / 5) 5 V t x ≠ 0 := by
        rw [vortexDensity_def]; exact (Real.rpow_pos_of_pos (hT_pos t x) _).ne'
      rw [recoveredVelocity_def, hρ_eq, vortexExactState_def]
      dsimp; rw [smul_smul, inv_mul_cancel₀ hρ_ne, one_smul]
    have hT_state : 0 < (stiffenedGasGPRClosure vortexGasEOS).temperature
        (vortexExactState V t x) := by
      rw [stiffenedGasGPRClosure_temperature, hρ_eq, hv_eq]
      have hnh : nonHydroSpecificEnergy (vortexVelocity 5 V t x) vortexGasEOS.c_s
          vortexGasEOS.c_h (vortexExactState V t x).A (vortexExactState V t x).J =
          (1 / 2 : ℝ) * (vortexVelocity 5 V t x ⬝ᵥ vortexVelocity 5 V t x) := by
        change (1 / 2 : ℝ) * (vortexVelocity 5 V t x ⬝ᵥ vortexVelocity 5 V t x) +
          (1 / 4 : ℝ) * vortexGasEOS.c_s ^ 2 * shearInvariant (vortexExactState V t x).A +
          (1 / 2 : ℝ) * vortexGasEOS.c_h ^ 2 *
            ((vortexExactState V t x).J ⬝ᵥ (vortexExactState V t x).J) = _
        have hcs0 : vortexGasEOS.c_s = 0 := rfl; have hch0 : vortexGasEOS.c_h = 0 := rfl
        rw [hcs0, hch0]; ring
      rw [hnh, vortexGasEOS_def, vortexExactState_def]; dsimp
      have hp_pos : 0 < vortexPressure (7 / 5) 5 V t x := Real.rpow_pos_of_pos (hT_pos t x) _
      have hρ_pos : 0 < vortexDensity (7 / 5) 5 V t x := Real.rpow_pos_of_pos (hT_pos t x) _
      have he : ((vortexPressure (7 / 5) 5 V t x / (7 / 5 - 1 : ℝ) +
            1 / 2 * vortexDensity (7 / 5) 5 V t x *
              (vortexVelocity 5 V t x ⬝ᵥ vortexVelocity 5 V t x)) /
            vortexDensity (7 / 5) 5 V t x -
            1 / 2 * (vortexVelocity 5 V t x ⬝ᵥ vortexVelocity 5 V t x) -
            0 / vortexDensity (7 / 5) 5 V t x) / (5 / 2 : ℝ) =
          vortexPressure (7 / 5) 5 V t x / vortexDensity (7 / 5) 5 V t x := by
        field_simp [hρ_pos.ne']; ring
      rw [he]; exact div_pos hp_pos hρ_pos
    exact ⟨by simp [vortexGasEOS_def], hdet_pos, hT_state⟩
  have hnonconst : vortexDensity (7 / 5) 5 V t ![V 0 * t, V 1 * t, 0] ≠
      vortexDensity (7 / 5) 5 V t ![V 0 * t + 1, V 1 * t, 0] := by
    have hr0 : vortexRadSq V t ![V 0 * t, V 1 * t, 0] = 0 := by
      simp [vortexRadSq_def, vortexRelCoord_0, vortexRelCoord_1]
    have hr1 : vortexRadSq V t ![V 0 * t + 1, V 1 * t, 0] = 1 := by
      simp [vortexRadSq_def, vortexRelCoord_0, vortexRelCoord_1]
    have hlt : vortexTempFactor (7 / 5) 5 0 < vortexTempFactor (7 / 5) 5 1 := by
      rw [vortexTempFactor_def, vortexTempFactor_def]
      have hc : (0 : ℝ) < ((7 / 5 : ℝ) - 1) * 5 ^ 2 / (8 * (7 / 5) * Real.pi ^ 2) := by positivity
      linarith [mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num : (1 - 1 : ℝ) < 1 - 0)) hc]
    rw [vortexDensity_def, vortexDensity_def, hr0, hr1]
    exact (Real.rpow_lt_rpow (vortexTempFactor_pos_benchmark (rSq := 0) le_rfl).1.le
      hlt (by norm_num)).ne
  exact ⟨hinit, hadm, hnonconst⟩

private theorem vortex_distortion_pde_at (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) :
    DistortionPDEAt (vortexExactDistortion 1 (7 / 5) 5 V) (vortexVelocity 5 V) 0 t x := by
  have hrot := vortex_rot_jacobian_and_advection V
  have hphi := vortex_phi_radial_derivs V
  have hcoord : ∀ j : Fin 3, ContDiff ℝ 1 (fun q : ℝ × Vec3 ↦ q.2 j) :=
    fun j ↦ (contDiff_pi.mp contDiff_id j).comp contDiff_snd
  have hv_c1 : ContDiff ℝ 1 (fun q : ℝ × Vec3 ↦ vortexVelocity 5 V q.1 q.2) := by
    have h0 : ContDiff ℝ 1 (fun q : ℝ × Vec3 ↦ q.2 0 - V 0 * q.1) :=
      (hcoord 0).sub (contDiff_const (c := V 0) |>.mul contDiff_fst)
    have h1 : ContDiff ℝ 1 (fun q : ℝ × Vec3 ↦ q.2 1 - V 1 * q.1) :=
      (hcoord 1).sub (contDiff_const (c := V 1) |>.mul contDiff_fst)
    have hω1 : ContDiff ℝ 1 (fun q : ℝ × Vec3 ↦ vortexOmega 5 (vortexRadSq V q.1 q.2)) :=
      (vortexOmega_contDiff V).of_le (by norm_num)
    rw [contDiff_pi]; intro j; fin_cases j
    · simpa [vortexVelocity_def] using contDiff_const.sub (hω1.mul h1)
    · simpa [vortexVelocity_def] using contDiff_const.add (hω1.mul h0)
    · simpa [vortexVelocity_def] using contDiff_const
  have hpde0 := distortionPDE_of_c2_advected_jacobian
    (vortexRotVec_contDiff V) (vortexPhi_contDiff V) hv_c1 hphi.1
    (fun τ y ξ ↦ by simp [vortexVelocity_def, vortexRadSq_def, vortexRelCoord_0, vortexRelCoord_1])
    (fun τ y ↦ by simp [vortexVelocity_def]) hrot.1 hphi.2 t x
  have hA_eq : vortexExactDistortion 1 (7 / 5) 5 V = fun τ y ↦
      planarDistortionEmbed (vortexPhi V τ y • Matrix.of fun i₂ k₂ : Fin 2 ↦
        partialSpace k₂.castSucc (fun z ↦ vortexRotVec V τ z i₂) y) (vortexPhi V τ y) := by
    funext τ y; ext a b; exact hrot.2 τ y a b
  rwa [hA_eq]

private theorem vortex_euler_conservation_laws (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3)
    (hmass : deriv (fun τ ↦ vortexDensity (7 / 5) 5 V τ x) t +
      spatialDiv (fun y m ↦ vortexDensity (7 / 5) 5 V t y * vortexVelocity 5 V t y m) x = 0) :
    (∀ i : Fin 3,
      deriv (fun τ ↦ vortexDensity (7 / 5) 5 V τ x * vortexVelocity 5 V τ x i) t +
        spatialDiv (fun y m ↦
          vortexDensity (7 / 5) 5 V t y * vortexVelocity 5 V t y i * vortexVelocity 5 V t y m +
          (if i = m then vortexPressure (7 / 5) 5 V t y else 0)) x = 0) ∧
    (deriv (fun τ ↦ (vortexExactState V τ x).Y.totalEnergy) t +
      spatialDiv (fun y m ↦
        ((vortexExactState V t y).Y.totalEnergy + vortexPressure (7 / 5) 5 V t y) *
          vortexVelocity 5 V t y m) x = 0) := by
  have hT_pos : ∀ τ y, 0 < vortexTempFactor (7 / 5) 5 (vortexRadSq V τ y) := fun τ y ↦
    (vortexTempFactor_pos_benchmark (vortexRadSq_nonneg V τ y)).1
  have hT_cd := vortexTempFactor_contDiff V
  have hT_ne : ∀ q : ℝ × Vec3, vortexTempFactor (7 / 5) 5 (vortexRadSq V q.1 q.2) ≠ 0 :=
    fun q ↦ (hT_pos q.1 q.2).ne'
  have hρ_d : Differentiable ℝ (fun q : ℝ × Vec3 ↦ vortexDensity (7 / 5) 5 V q.1 q.2) := by
    simpa [vortexDensity_def] using (hT_cd.rpow_const_of_ne hT_ne).differentiable (by norm_num)
  have hp_d : Differentiable ℝ (fun q : ℝ × Vec3 ↦ vortexPressure (7 / 5) 5 V q.1 q.2) := by
    simpa [vortexPressure_def] using (hT_cd.rpow_const_of_ne hT_ne).differentiable (by norm_num)
  have hv_d : ∀ j : Fin 3, Differentiable ℝ (fun q : ℝ × Vec3 ↦ vortexVelocity 5 V q.1 q.2 j) := by
    have hω_d := (vortexOmega_contDiff V).differentiable (by norm_num)
    have hc : ContDiff ℝ 1 (fun q : ℝ × Vec3 ↦ q.2) := contDiff_snd
    have h0 : Differentiable ℝ (fun q : ℝ × Vec3 ↦ q.2 0) :=
      ((contDiff_pi.mp hc) 0).differentiable (by norm_num)
    have h1 : Differentiable ℝ (fun q : ℝ × Vec3 ↦ q.2 1) :=
      ((contDiff_pi.mp hc) 1).differentiable (by norm_num)
    intro j; fin_cases j
    · simpa [vortexVelocity_def, vortexRelCoord_1] using (differentiable_const (V 0)).fun_sub
        (hω_d.fun_mul (h1.fun_sub ((differentiable_const (V 1)).fun_mul differentiable_fst)))
    · simpa [vortexVelocity_def, vortexRelCoord_0] using (differentiable_const (V 1)).fun_add
        (hω_d.fun_mul (h0.fun_sub ((differentiable_const (V 0)).fun_mul differentiable_fst)))
    · simp [vortexVelocity_def]
  have hρ_t := hasDerivAt_time_slice hρ_d t x
  have hρ_x := fun m ↦ hasDerivAt_space_slice hρ_d t x m
  have hv_t := fun j ↦ hasDerivAt_time_slice (hv_d j) t x
  have hv_x := fun m j ↦ hasDerivAt_space_slice (hv_d j) t x m
  have hp_t := hasDerivAt_time_slice hp_d t x
  have hp_x := fun m ↦ hasDerivAt_space_slice hp_d t x m
  have hv2_z : ∀ τ y, vortexVelocity 5 V τ y 2 = 0 := fun τ y ↦ by simp [vortexVelocity_def]
  have hp_z : ∀ k : Fin 3, k = 2 →
      partialSpace k (fun y ↦ vortexPressure (7 / 5) 5 V t y) x = 0 := by
    intro k hk; subst hk
    have hi : ∀ ξ, vortexPressure (7 / 5) 5 V t (Function.update x 2 ξ) =
        vortexPressure (7 / 5) 5 V t x := fun ξ ↦ by
      simp [vortexPressure_def, vortexRadSq_def, vortexRelCoord_0, vortexRelCoord_1]
    simp_rw [partialSpace_def, hi]; exact deriv_const _ _
  have hmass_exp : deriv (fun τ ↦ vortexDensity (7 / 5) 5 V τ x) t +
      ∑ m : Fin 3, (partialSpace m (fun y ↦ vortexDensity (7 / 5) 5 V t y) x *
          vortexVelocity 5 V t x m +
        vortexDensity (7 / 5) 5 V t x * partialSpace m (fun y ↦ vortexVelocity 5 V t y m) x) =
      0 := by
    have hdiv_rw : spatialDiv (fun y m ↦ vortexDensity (7 / 5) 5 V t y *
          vortexVelocity 5 V t y m) x =
        ∑ m : Fin 3, (partialSpace m (fun y ↦ vortexDensity (7 / 5) 5 V t y) x *
            vortexVelocity 5 V t x m +
          vortexDensity (7 / 5) 5 V t x * partialSpace m (fun y ↦ vortexVelocity 5 V t y m) x) := by
      rw [spatialDiv_def]
      exact Finset.sum_congr rfl fun m _ ↦ partialSpace_mul (hρ_x m) (hv_x m m)
    rwa [← hdiv_rw]
  have hvdiv_grad := vortex_velocity_div_and_grad V t x
  have hρ_ne : vortexDensity (7 / 5) 5 V t x ≠ 0 := (Real.rpow_pos_of_pos (hT_pos t x) _).ne'
  have hmom : ∀ i : Fin 3,
      deriv (fun τ ↦ vortexDensity (7 / 5) 5 V τ x * vortexVelocity 5 V τ x i) t +
        spatialDiv (fun y m ↦
          vortexDensity (7 / 5) 5 V t y * vortexVelocity 5 V t y i * vortexVelocity 5 V t y m +
          (if i = m then vortexPressure (7 / 5) 5 V t y else 0)) x = 0 := by
    intro i
    have hdt : deriv (fun τ ↦ vortexDensity (7 / 5) 5 V τ x * vortexVelocity 5 V τ x i) t =
        deriv (fun τ ↦ vortexDensity (7 / 5) 5 V τ x) t * vortexVelocity 5 V t x i +
        vortexDensity (7 / 5) 5 V t x * deriv (fun τ ↦ vortexVelocity 5 V τ x i) t :=
      (hρ_t.fun_mul (hv_t i)).deriv
    have hdiv : spatialDiv (fun y m ↦
        vortexDensity (7 / 5) 5 V t y * vortexVelocity 5 V t y i * vortexVelocity 5 V t y m +
        (if i = m then vortexPressure (7 / 5) 5 V t y else 0)) x =
        ∑ m : Fin 3, (((partialSpace m (fun y ↦ vortexDensity (7 / 5) 5 V t y) x *
            vortexVelocity 5 V t x i +
            vortexDensity (7 / 5) 5 V t x * partialSpace m (fun y ↦ vortexVelocity 5 V t y i) x) *
            vortexVelocity 5 V t x m +
            (vortexDensity (7 / 5) 5 V t x * vortexVelocity 5 V t x i) *
              partialSpace m (fun y ↦ vortexVelocity 5 V t y m) x) +
          if i = m then partialSpace m (fun y ↦ vortexPressure (7 / 5) 5 V t y) x else 0) := by
      rw [spatialDiv_def]; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [partialSpace_def]
      have hp1 := ((hρ_x m).fun_mul (hv_x m i)).fun_mul (hv_x m m)
      have hp2 : HasDerivAt (fun ξ ↦ if i = m then
          vortexPressure (7 / 5) 5 V t (Function.update x m ξ) else 0)
          (if i = m then partialSpace m (fun y ↦ vortexPressure (7 / 5) 5 V t y) x else 0)
          (x m) := by split_ifs <;> [exact hp_x m; exact hasDerivAt_const _ _]
      have hp := hp1.fun_add hp2; rw [Function.update_eq_self] at hp; exact hp.deriv
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i₂, rfl⟩ | rfl
    · rw [hdt, hdiv, Finset.sum_add_distrib, Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_univ _),
        Fin.sum_univ_three, hv2_z, show partialSpace 2 (fun y ↦ vortexVelocity 5 V t y i₂.castSucc)
          x = 0 by
          have hi : ∀ ξ, vortexVelocity 5 V t (Function.update x 2 ξ) i₂.castSucc =
              vortexVelocity 5 V t x i₂.castSucc := fun ξ ↦ by
            fin_cases i₂ <;>
              simp [vortexVelocity_def, vortexRadSq_def, vortexRelCoord_0, vortexRelCoord_1]
          simp_rw [partialSpace_def, hi]; exact deriv_const _ _]
      have hkey : vortexDensity (7 / 5) 5 V t x *
          (partialSpace i₂.castSucc (fun y ↦ vortexPressure (7 / 5) 5 V t y) x /
            vortexDensity (7 / 5) 5 V t x) =
          partialSpace i₂.castSucc (fun y ↦ vortexPressure (7 / 5) 5 V t y) x :=
        mul_div_cancel₀ _ hρ_ne
      have hmass2 := hmass_exp; rw [Fin.sum_univ_three, hv2_z] at hmass2
      simp only [Fin.isValue, mul_zero] at hmass2
      linear_combination vortexVelocity 5 V t x i₂.castSucc * hmass2 +
        vortexDensity (7 / 5) 5 V t x * (hvdiv_grad.2 i₂) - hkey
    · change deriv (fun τ ↦ vortexDensity (7 / 5) 5 V τ x * vortexVelocity 5 V τ x 2) t +
          spatialDiv (fun y m ↦
            vortexDensity (7 / 5) 5 V t y * vortexVelocity 5 V t y 2 * vortexVelocity 5 V t y m +
            (if (2 : Fin 3) = m then vortexPressure (7 / 5) 5 V t y else 0)) x = 0
      simp_rw [hv2_z, mul_zero, zero_mul, zero_add]
      rw [deriv_const, zero_add, spatialDiv_def, Fin.sum_univ_three]
      have hi0 : (fun y ↦ if (2 : Fin 3) = 0 then vortexPressure (7 / 5) 5 V t y else 0) =
          fun _ ↦ 0 := rfl
      have hi1 : (fun y ↦ if (2 : Fin 3) = 1 then vortexPressure (7 / 5) 5 V t y else 0) =
          fun _ ↦ 0 := rfl
      have hi2 : (fun y ↦ if (2 : Fin 3) = 2 then vortexPressure (7 / 5) 5 V t y else 0) =
          fun y ↦ vortexPressure (7 / 5) 5 V t y := rfl
      rw [hi0, hi1, hi2, hp_z 2 rfl]; simp_rw [partialSpace_def, deriv_const]; ring
  have henergy : deriv (fun τ ↦ (vortexExactState V τ x).Y.totalEnergy) t +
      spatialDiv (fun y m ↦
        ((vortexExactState V t y).Y.totalEnergy + vortexPressure (7 / 5) 5 V t y) *
          vortexVelocity 5 V t y m) x = 0 := by
    have hE_eq : ∀ τ y, (vortexExactState V τ y).Y.totalEnergy =
        (5 / 2 : ℝ) * vortexPressure (7 / 5) 5 V τ y +
        (1 / 2 : ℝ) * vortexDensity (7 / 5) 5 V τ y *
          (vortexVelocity 5 V τ y 0 ^ 2 + vortexVelocity 5 V τ y 1 ^ 2) := fun τ y ↦ by
      rw [vortexExactState_def]; dsimp
      simp only [dotProduct, Fin.sum_univ_three, hv2_z, mul_zero, add_zero]; ring
    simp_rw [hE_eq]
    have hp_adv : deriv (fun τ ↦ vortexPressure (7 / 5) 5 V τ x) t +
        vortexVelocity 5 V t x 0 * partialSpace 0 (fun y ↦ vortexPressure (7 / 5) 5 V t y) x +
        vortexVelocity 5 V t x 1 * partialSpace 1 (fun y ↦ vortexPressure (7 / 5) 5 V t y) x =
        0 := by
      have hp_dr : ∀ rSq : ℝ, 0 ≤ rSq → DifferentiableAt ℝ
          (fun r ↦ vortexTempFactor (7 / 5) 5 r ^ ((7 / 5 : ℝ) / (7 / 5 - 1))) rSq :=
        fun rSq hr ↦ by
          have hT_pos' := (vortexTempFactor_pos_benchmark hr).1
          have hT_d : DifferentiableAt ℝ (fun r ↦ vortexTempFactor (7 / 5) 5 r) rSq := by
            simp only [vortexTempFactor_def]
            exact (differentiableAt_const _).sub
              ((((differentiableAt_const 1).sub differentiableAt_id).exp).const_mul _)
          exact (hT_d.hasDerivAt.rpow_const (Or.inl hT_pos'.ne')).differentiableAt
      simpa [vortexPressure_def] using vortex_radial_advection_zero hp_dr V t x
    have hkin_t : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * vortexDensity (7 / 5) 5 V τ x *
        (vortexVelocity 5 V τ x 0 ^ 2 + vortexVelocity 5 V τ x 1 ^ 2))
        ((1 / 2 : ℝ) * deriv (fun τ ↦ vortexDensity (7 / 5) 5 V τ x) t *
          (vortexVelocity 5 V t x 0 ^ 2 + vortexVelocity 5 V t x 1 ^ 2) +
          vortexDensity (7 / 5) 5 V t x * (vortexVelocity 5 V t x 0 *
            deriv (fun τ ↦ vortexVelocity 5 V τ x 0) t +
          vortexVelocity 5 V t x 1 * deriv (fun τ ↦ vortexVelocity 5 V τ x 1) t)) t := by
      have hsq : HasDerivAt (fun τ ↦ vortexVelocity 5 V τ x 0 ^ 2 + vortexVelocity 5 V τ x 1 ^ 2)
          (2 * vortexVelocity 5 V t x 0 * deriv (fun τ ↦ vortexVelocity 5 V τ x 0) t +
            2 * vortexVelocity 5 V t x 1 * deriv (fun τ ↦ vortexVelocity 5 V τ x 1) t) t := by
        simpa using ((hv_t 0).fun_pow 2).fun_add ((hv_t 1).fun_pow 2)
      exact (((hρ_t.const_mul (1 / 2 : ℝ)).fun_mul hsq)).congr_deriv (by ring)
    have hEt : deriv (fun τ ↦ (5 / 2 : ℝ) * vortexPressure (7 / 5) 5 V τ x +
        (1 / 2 : ℝ) * vortexDensity (7 / 5) 5 V τ x *
          (vortexVelocity 5 V τ x 0 ^ 2 + vortexVelocity 5 V τ x 1 ^ 2)) t =
        (5 / 2 : ℝ) * deriv (fun τ ↦ vortexPressure (7 / 5) 5 V τ x) t +
          (1 / 2 : ℝ) * deriv (fun τ ↦ vortexDensity (7 / 5) 5 V τ x) t *
            (vortexVelocity 5 V t x 0 ^ 2 + vortexVelocity 5 V t x 1 ^ 2) +
          vortexDensity (7 / 5) 5 V t x * (vortexVelocity 5 V t x 0 *
            deriv (fun τ ↦ vortexVelocity 5 V τ x 0) t +
            vortexVelocity 5 V t x 1 * deriv (fun τ ↦ vortexVelocity 5 V τ x 1) t) := by
      rw [((hp_t.const_mul (5 / 2 : ℝ)).fun_add hkin_t).deriv]; ring
    have hdiv_v : ∑ m : Fin 3, partialSpace m (fun y ↦ vortexVelocity 5 V t y m) x = 0 := by
      rw [← spatialDiv_def]; exact hvdiv_grad.1
    have hdiv_v3 : partialSpace 0 (fun y ↦ vortexVelocity 5 V t y 0) x +
        partialSpace 1 (fun y ↦ vortexVelocity 5 V t y 1) x +
        partialSpace 2 (fun y ↦ vortexVelocity 5 V t y 2) x = 0 := by
      simpa [Fin.sum_univ_three] using hdiv_v
    have hE_div : spatialDiv (fun y m ↦
        ((5 / 2 : ℝ) * vortexPressure (7 / 5) 5 V t y +
          (1 / 2 : ℝ) * vortexDensity (7 / 5) 5 V t y *
            (vortexVelocity 5 V t y 0 ^ 2 + vortexVelocity 5 V t y 1 ^ 2) +
          vortexPressure (7 / 5) 5 V t y) * vortexVelocity 5 V t y m) x =
        ∑ m : Fin 3, (((7 / 2 : ℝ) * partialSpace m (fun y ↦ vortexPressure (7 / 5) 5 V t y) x +
            (1 / 2 : ℝ) * partialSpace m (fun y ↦ vortexDensity (7 / 5) 5 V t y) x *
              (vortexVelocity 5 V t x 0 ^ 2 + vortexVelocity 5 V t x 1 ^ 2) +
            vortexDensity (7 / 5) 5 V t x * (vortexVelocity 5 V t x 0 *
                partialSpace m (fun y ↦ vortexVelocity 5 V t y 0) x +
              vortexVelocity 5 V t x 1 *
                partialSpace m (fun y ↦ vortexVelocity 5 V t y 1) x)) *
            vortexVelocity 5 V t x m +
          ((7 / 2 : ℝ) * vortexPressure (7 / 5) 5 V t x +
            (1 / 2 : ℝ) * vortexDensity (7 / 5) 5 V t x *
              (vortexVelocity 5 V t x 0 ^ 2 + vortexVelocity 5 V t x 1 ^ 2)) *
            partialSpace m (fun y ↦ vortexVelocity 5 V t y m) x) := by
      rw [spatialDiv_def]; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [partialSpace_def]
      have hsq : HasDerivAt (fun ξ ↦ vortexVelocity 5 V t (Function.update x m ξ) 0 ^ 2 +
          vortexVelocity 5 V t (Function.update x m ξ) 1 ^ 2)
          (2 * vortexVelocity 5 V t x 0 * partialSpace m (fun y ↦ vortexVelocity 5 V t y 0) x +
            2 * vortexVelocity 5 V t x 1 * partialSpace m (fun y ↦ vortexVelocity 5 V t y 1) x)
          (x m) := by
        simpa [Function.update_eq_self] using ((hv_x m 0).fun_pow 2).fun_add ((hv_x m 1).fun_pow 2)
      have hkin_m := ((hρ_x m).const_mul (1 / 2 : ℝ)).fun_mul hsq
      have htot_m := (((hp_x m).const_mul (5 / 2 : ℝ)).fun_add hkin_m).fun_add (hp_x m)
      have hm := htot_m.fun_mul (hv_x m m)
      rw [Function.update_eq_self] at hm
      exact (hm.congr_deriv (by ring)).deriv
    have hmom0 := hvdiv_grad.2 0; have hmom1 := hvdiv_grad.2 1
    simp only [Fin.castSucc_zero] at hmom0; simp only [Fin.castSucc_one] at hmom1
    have hkey0 : vortexDensity (7 / 5) 5 V t x *
        (partialSpace 0 (fun y ↦ vortexPressure (7 / 5) 5 V t y) x /
          vortexDensity (7 / 5) 5 V t x) =
        partialSpace 0 (fun y ↦ vortexPressure (7 / 5) 5 V t y) x := mul_div_cancel₀ _ hρ_ne
    have hkey1 : vortexDensity (7 / 5) 5 V t x *
        (partialSpace 1 (fun y ↦ vortexPressure (7 / 5) 5 V t y) x /
          vortexDensity (7 / 5) 5 V t x) =
        partialSpace 1 (fun y ↦ vortexPressure (7 / 5) 5 V t y) x := mul_div_cancel₀ _ hρ_ne
    rw [hEt, hE_div, Finset.sum_add_distrib, ← Finset.mul_sum, hdiv_v, mul_zero, add_zero,
      Fin.sum_univ_three, hv2_z]
    simp only [Fin.isValue, mul_zero, add_zero]
    rw [Fin.sum_univ_three, hv2_z] at hmass_exp
    simp only [Fin.isValue, mul_zero] at hmass_exp
    linear_combination (5 / 2 : ℝ) * hp_adv +
      (1 / 2 : ℝ) * (vortexVelocity 5 V t x 0 ^ 2 + vortexVelocity 5 V t x 1 ^ 2) * hmass_exp -
      (1 / 2 : ℝ) * (vortexVelocity 5 V t x 0 ^ 2 + vortexVelocity 5 V t x 1 ^ 2) *
        vortexDensity (7 / 5) 5 V t x * hdiv_v3 +
      vortexDensity (7 / 5) 5 V t x * vortexVelocity 5 V t x 0 * hmom0 +
      vortexDensity (7 / 5) 5 V t x * vortexVelocity 5 V t x 1 * hmom1 -
      vortexVelocity 5 V t x 0 * hkey0 - vortexVelocity 5 V t x 1 * hkey1
  exact ⟨hmom, henergy⟩

/-- **Translating isentropic vortex exact GPR / Euler solution theorem**. -/
theorem vortex_exact_gpr_solution (V : Fin 2 → ℝ) (t : ℝ) (x : Vec3) :
    vortexExactDistortion 1 (7 / 5) 5 ![1, 1] 0 x = vortexInitDistortion 1 (7 / 5) 5 x ∧
    1 * (vortexExactDistortion 1 (7 / 5) 5 V t x).det = vortexDensity (7 / 5) 5 V t x ∧
    (stiffenedGasGPRClosure vortexGasEOS).IsAdmissible (vortexExactState V t x) ∧
    vortexDensity (7 / 5) 5 V t ![V 0 * t, V 1 * t, 0] ≠
      vortexDensity (7 / 5) 5 V t ![V 0 * t + 1, V 1 * t, 0] ∧
    DistortionPDEAt (vortexExactDistortion 1 (7 / 5) 5 V) (vortexVelocity 5 V) 0 t x ∧
    (deriv (fun τ ↦ vortexDensity (7 / 5) 5 V τ x) t +
        spatialDiv (fun y m ↦ vortexDensity (7 / 5) 5 V t y * vortexVelocity 5 V t y m) x = 0) ∧
    (∀ i : Fin 3,
        deriv (fun τ ↦ vortexDensity (7 / 5) 5 V τ x * vortexVelocity 5 V τ x i) t +
          spatialDiv (fun y m ↦
            vortexDensity (7 / 5) 5 V t y * vortexVelocity 5 V t y i * vortexVelocity 5 V t y m +
            (if i = m then vortexPressure (7 / 5) 5 V t y else 0)) x = 0) ∧
    (deriv (fun τ ↦ (vortexExactState V τ x).Y.totalEnergy) t +
        spatialDiv (fun y m ↦
          ((vortexExactState V t y).Y.totalEnergy + vortexPressure (7 / 5) 5 V t y) *
            vortexVelocity 5 V t y m) x = 0) := by
  obtain ⟨hinit, hadm, hnonconst⟩ := vortex_init_and_admissible V t x
  have hpde := vortex_distortion_pde_at V t x
  have hmass : deriv (fun τ ↦ vortexDensity (7 / 5) 5 V τ x) t +
      spatialDiv (fun y m ↦ vortexDensity (7 / 5) 5 V t y * vortexVelocity 5 V t y m) x = 0 := by
    have hcomp := continuous_companion_density 1 hpde (by simp [frobeniusInner_zero_right])
    simp_rw [vortex_det_eq] at hcomp; exact hcomp
  obtain ⟨hmom, henergy⟩ := vortex_euler_conservation_laws V t x hmass
  exact ⟨hinit, vortex_det_eq V t x, hadm, hnonconst, hpde, hmass, hmom, henergy⟩

end TranslatingVortex

end Papers.arxiv_2610_34755
