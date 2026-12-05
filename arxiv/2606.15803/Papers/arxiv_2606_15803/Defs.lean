module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "Quantum vortex in a fluid
   flow: negative effective mass and a novel mechanism for turbulence formation",
   arXiv:2606.15803 (v1), https://arxiv.org/abs/2606.15803. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import PaperLib.Analysis.RadonTransform.BesselZero

/-!
# Core Definitions and Scales for a Quantum Vortex in a Pipe Flow

Physical scales, cylindrical pipe domain, local induction approximation (LIA) circular filament
fields, quantized circulation and energy spectra, effective mass, and quantum Reynolds numbers
for a circular quantum vortex filament in an infinite cylindrical pipe.

## Main declarations

* `Papers.arxiv_2606_15803.PipeMedium`: positive physical constants of the fluid, pipe,
  vortex core scale, and Galilean central charge.
* `Papers.arxiv_2606_15803.PipeMedium.pipeDomain`, `pipeBoundary`: infinite cylindrical pipe
  interior `D₃` and its cylindrical wall.
* `Papers.arxiv_2606_15803.PipeMedium.timeScale`, `energyScale`, `massConst`,
  `momentumScale`, `quantumEnergyScale`, `velocityScale`, `oscillatorCouplingSq`: classical
  and quantum dimensional scales (`t₀`, `ℰ₀`, `M₀`, `p_ℏ`, `E_ℏ`, `v_ℏ`, `σ_ph²`).
* `Papers.arxiv_2606_15803.liaRhs` and `circularVortexFilament`: LIA dynamical equation with
  core flow (`\label{LIE_pert}`) and exact helical-circular solution (`\label{our_sol}`).
* `Papers.arxiv_2606_15803.conditionalHamiltonian`: conditional Hamiltonian `H^#`
  (`\label{hamilt_1}`).
* `Papers.arxiv_2606_15803.circulationEigenvalue`, `conditionalEnergyEigenvalue`,
  `dimensionlessEnergy`, `trueEnergy`, `repairedDimensionlessEnergy`, `repairedTrueEnergy`:
  quantized circulation `\Gamma_{m,n}(p)` (`\label{Gamma_val}`), conditional energy
  `E^#_{m,n}(p)` (`\label{E_eigen1}`), dimensionless energy `\mathcal{E}_{m,n}(\kappa, \kappa_0)`
  (`\label{E_dim_less}`), physical energy `E_{m,n}(p; p_0)` (`\label{E_true}`), and the
  exact-factor-of-2 restored spectrum.
* `Papers.arxiv_2606_15803.effectiveMassInv`, `criticalReynoldsRatio`,
  `correctedCriticalReynoldsRatio`: inverse effective mass (`\label{M_def}`) and critical
  quantum Reynolds numbers (`\label{criterion}`).
* `Papers.arxiv_2606_15803.sampleMedium`: concrete non-degenerate physical witness.

## Source correspondence

* Section 1 (`Talalov_14_June_26.tex`, lines 130–297): `\label{tau_s}`, `\label{LIE_pert}`,
  `\label{our_sol}`, `\label{p_can}`, `\label{p_v_con}`, `\label{p_Gamma}`, `\label{new_set1}`,
  `\label{main_con}`, `\label{hamilt_1}`.
* Section 2 (`Talalov_14_June_26.tex`, lines 298–473): `\label{quant_rules}`,
  `\label{eq_sp_Gamma}`, `\label{H_quant}`, `\label{R_state}`, `\label{Gamma_val}`,
  `\label{E_eigen1}`, `\label{t_real}`, `\label{E_true}`, `\label{E_dim_less}`.
* Sections 3–5 (`Talalov_14_June_26.tex`, lines 474–730): `\label{M_def}`, `\label{p_v_con2}`,
  `\label{p_v_con3}`, `\label{est_1}`, `\label{ps_est}`, `\label{v_est}`, `\label{criterion}`.

## Formalization notes

See `README.md#formalization-notes` for three verified algebraic/sign discrepancies in
`arXiv:2606.15803v1` (Poisson bracket sign for `(p_i, q_j)`, factor of `2` in
`\mathcal{E}_{m,n}`, and factor of `\pi` and absolute value in `\mathfrak{R}_q^c`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_15803

open Real

/-- Positive physical parameters characterizing an infinite cylindrical pipe of radius `R₀`,
a fluid of density `ϱ₀` and sound speed `v₀`, minimal vortex radius `Rf ≤ R₀`, Galilean central
charge `μ₀`, Planck constant `ℏ`, and dimensionless core-flow frequency `ω`. -/
@[ext]
structure PipeMedium where
  /-- Radius of the infinite cylindrical pipe. -/
  R₀ : ℝ
  /-- Minimal admissible radius of the circular vortex ring. -/
  Rf : ℝ
  /-- Ambient fluid mass density. -/
  ϱ₀ : ℝ
  /-- Speed of sound in the ambient fluid. -/
  v₀ : ℝ
  /-- Central charge (conditional mass) of the extended Galilean algebra. -/
  μ₀ : ℝ
  /-- Reduced Planck constant. -/
  ℏ : ℝ
  /-- Dimensionless core-flow rotation parameter. -/
  ω : ℝ
  /-- Positivity of the pipe radius. -/
  hR₀ : 0 < R₀
  /-- Positivity of the minimal vortex radius. -/
  hRf : 0 < Rf
  /-- The minimal vortex ring fits inside the pipe. -/
  hRf_le : Rf ≤ R₀
  /-- Positivity of the fluid density. -/
  hϱ₀ : 0 < ϱ₀
  /-- Positivity of the sound speed. -/
  hv₀ : 0 < v₀
  /-- Positivity of the Galilean central charge. -/
  hμ₀ : 0 < μ₀
  /-- Positivity of the reduced Planck constant. -/
  hℏ : 0 < ℏ
  /-- Positivity of the core-flow parameter. -/
  hω : 0 < ω

namespace PipeMedium

/-- Open interior `D₃ = {(x, y, z) : x² + y² < R₀²}` of the infinite cylindrical pipe
(`Talalov_14_June_26.tex`, line 308). -/
def pipeDomain (P : PipeMedium) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 0 ^ 2 + q 1 ^ 2 < P.R₀ ^ 2}

theorem pipeDomain_def (P : PipeMedium) :
    P.pipeDomain = {q : EuclideanSpace ℝ (Fin 3) | q 0 ^ 2 + q 1 ^ 2 < P.R₀ ^ 2} := by rfl

@[simp]
theorem mem_pipeDomain_iff (P : PipeMedium) (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ P.pipeDomain ↔ q 0 ^ 2 + q 1 ^ 2 < P.R₀ ^ 2 := by rfl

/-- Cylindrical pipe boundary `{ (x, y, z) : x² + y² = R₀² }` (`Talalov_14_June_26.tex`,
line 353). -/
def pipeBoundary (P : PipeMedium) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | q 0 ^ 2 + q 1 ^ 2 = P.R₀ ^ 2}

theorem pipeBoundary_def (P : PipeMedium) :
    P.pipeBoundary = {q : EuclideanSpace ℝ (Fin 3) | q 0 ^ 2 + q 1 ^ 2 = P.R₀ ^ 2} := by rfl

@[simp]
theorem mem_pipeBoundary_iff (P : PipeMedium) (q : EuclideanSpace ℝ (Fin 3)) :
    q ∈ P.pipeBoundary ↔ q 0 ^ 2 + q 1 ^ 2 = P.R₀ ^ 2 := by rfl

/-- Classical time scale `t₀ = 2 R₀ / v₀` (`Talalov_14_June_26.tex`, line 145). -/
def timeScale (P : PipeMedium) : ℝ :=
  2 * P.R₀ / P.v₀

theorem timeScale_def (P : PipeMedium) : P.timeScale = 2 * P.R₀ / P.v₀ := by rfl

@[simp]
theorem timeScale_pos (P : PipeMedium) : 0 < P.timeScale :=
  div_pos (mul_pos two_pos P.hR₀) P.hv₀

/-- Classical energy scale `ℰ₀ = μ₀ v₀²` (`Talalov_14_June_26.tex`, line 145). -/
def energyScale (P : PipeMedium) : ℝ :=
  P.μ₀ * P.v₀ ^ 2

theorem energyScale_def (P : PipeMedium) : P.energyScale = P.μ₀ * P.v₀ ^ 2 := by rfl

@[simp]
theorem energyScale_pos (P : PipeMedium) : 0 < P.energyScale :=
  mul_pos P.hμ₀ (sq_pos_of_pos P.hv₀)

/-- Vortex mass constant `M₀ = π ϱ₀ Rf² R₀` (`Talalov_14_June_26.tex`, line 371). -/
def massConst (P : PipeMedium) : ℝ :=
  Real.pi * P.ϱ₀ * P.Rf ^ 2 * P.R₀

theorem massConst_def (P : PipeMedium) : P.massConst = Real.pi * P.ϱ₀ * P.Rf ^ 2 * P.R₀ := by
  rfl

@[simp]
theorem massConst_pos (P : PipeMedium) : 0 < P.massConst :=
  mul_pos (mul_pos (mul_pos Real.pi_pos P.hϱ₀) (sq_pos_of_pos P.hRf)) P.hR₀

/-- Quantum momentum scale `p_ℏ = ℏ / R₀` (`Talalov_14_June_26.tex`, line 373). -/
def momentumScale (P : PipeMedium) : ℝ :=
  P.ℏ / P.R₀

theorem momentumScale_def (P : PipeMedium) : P.momentumScale = P.ℏ / P.R₀ := by rfl

@[simp]
theorem momentumScale_pos (P : PipeMedium) : 0 < P.momentumScale :=
  div_pos P.hℏ P.hR₀

/-- Quantum energy scale `E_ℏ = ℏ² / (4 π M₀ Rf²)` (`Talalov_14_June_26.tex`, line 457). -/
def quantumEnergyScale (P : PipeMedium) : ℝ :=
  P.ℏ ^ 2 / (4 * Real.pi * P.massConst * P.Rf ^ 2)

theorem quantumEnergyScale_def (P : PipeMedium) :
    P.quantumEnergyScale = P.ℏ ^ 2 / (4 * Real.pi * P.massConst * P.Rf ^ 2) := by rfl

@[simp]
theorem quantumEnergyScale_pos (P : PipeMedium) : 0 < P.quantumEnergyScale :=
  div_pos (sq_pos_of_pos P.hℏ)
    (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) P.massConst_pos) (sq_pos_of_pos P.hRf))

/-- Characteristic velocity scale `v_ℏ = E_ℏ / p_ℏ` (`Talalov_14_June_26.tex`, line 551). -/
def velocityScale (P : PipeMedium) : ℝ :=
  P.quantumEnergyScale / P.momentumScale

theorem velocityScale_def (P : PipeMedium) :
    P.velocityScale = P.quantumEnergyScale / P.momentumScale := by rfl

@[simp]
theorem velocityScale_pos (P : PipeMedium) : 0 < P.velocityScale :=
  div_pos P.quantumEnergyScale_pos P.momentumScale_pos

/-- Squared dimensionless oscillator coupling `σ_ph² = ℏ / (ℰ₀ t₀)`
(`\label{quant_rules}`, line 318). -/
def oscillatorCouplingSq (P : PipeMedium) : ℝ :=
  P.ℏ / (P.energyScale * P.timeScale)

theorem oscillatorCouplingSq_def (P : PipeMedium) :
    P.oscillatorCouplingSq = P.ℏ / (P.energyScale * P.timeScale) := by rfl

@[simp]
theorem oscillatorCouplingSq_pos (P : PipeMedium) : 0 < P.oscillatorCouplingSq :=
  div_pos P.hℏ (mul_pos P.energyScale_pos P.timeScale_pos)

/-- Dimensionless oscillator coupling `σ_ph = √(ℏ / (ℰ₀ t₀))` (`\label{quant_rules}`, line 318). -/
def oscillatorCoupling (P : PipeMedium) : ℝ :=
  Real.sqrt P.oscillatorCouplingSq

theorem oscillatorCoupling_def (P : PipeMedium) :
    P.oscillatorCoupling = Real.sqrt P.oscillatorCouplingSq := by rfl

@[simp]
theorem oscillatorCoupling_pos (P : PipeMedium) : 0 < P.oscillatorCoupling :=
  Real.sqrt_pos.mpr P.oscillatorCouplingSq_pos

@[simp]
theorem oscillatorCoupling_sq (P : PipeMedium) :
    P.oscillatorCoupling ^ 2 = P.oscillatorCouplingSq :=
  Real.sq_sqrt P.oscillatorCouplingSq_pos.le

/-- Dimensionless axial momentum `κ = p / p_ℏ` (`Talalov_14_June_26.tex`, line 372). -/
def dimlessMomentum (P : PipeMedium) (p : ℝ) : ℝ :=
  p / P.momentumScale

theorem dimlessMomentum_def (P : PipeMedium) (p : ℝ) :
    P.dimlessMomentum p = p / P.momentumScale := by rfl

/-- Quantized squared vortex ring radius `R_n² = Rf² (1 + σ_ph² (n + 1/2))`
(`\label{E_true}`, line 455). -/
def quantizedRadiusSq (P : PipeMedium) (n : ℕ) : ℝ :=
  P.Rf ^ 2 * (1 + P.oscillatorCouplingSq * ((n : ℝ) + 1 / 2))

theorem quantizedRadiusSq_def (P : PipeMedium) (n : ℕ) :
    P.quantizedRadiusSq n = P.Rf ^ 2 * (1 + P.oscillatorCouplingSq * ((n : ℝ) + 1 / 2)) := by
  rfl

@[simp]
theorem quantizedRadiusSq_pos (P : PipeMedium) (n : ℕ) : 0 < P.quantizedRadiusSq n := by
  rw [quantizedRadiusSq_def]
  have h1 : 0 < (n : ℝ) + 1 / 2 := by positivity
  have h2 : 0 < 1 + P.oscillatorCouplingSq * ((n : ℝ) + 1 / 2) := by
    have := mul_pos P.oscillatorCouplingSq_pos h1
    linarith
  exact mul_pos (sq_pos_of_pos P.hRf) h2

/-- Quantum Reynolds number `Re_q = ϱ₀ v Rf⁴ / ℏ` (`\label{criterion}`, line 657). -/
def quantumReynolds (P : PipeMedium) (v : ℝ) : ℝ :=
  P.ϱ₀ * v * P.Rf ^ 4 / P.ℏ

theorem quantumReynolds_def (P : PipeMedium) (v : ℝ) :
    P.quantumReynolds v = P.ϱ₀ * v * P.Rf ^ 4 / P.ℏ := by rfl

end PipeMedium

/-- The `m`-th positive zero `ζ^{(0)}_m` of the Bessel function `J₀`
(`\label{R_state}`, line 359). -/
def besselZero (m : ℕ) : ℝ :=
  Real.besselJZero m

theorem besselZero_def (m : ℕ) : besselZero m = Real.besselJZero m := by rfl

theorem besselZero_pos {m : ℕ} (hm : 1 ≤ m) : 0 < besselZero m :=
  Real.besselJZero_pos hm

theorem besselJ_zero_at_besselZero {m : ℕ} (hm : 1 ≤ m) : Real.besselJ 0 (besselZero m) = 0 :=
  Real.besselJ_besselJZero hm

/-- Right-hand side of the local induction approximation (LIA) evolution equation with core flow
(`\label{LIE_pert}`, lines 163–167):
`α (∂_ξ r × ∂_ξ² r) + ω (2 ∂_ξ³ r + 3 ‖∂_ξ² r‖² ∂_ξ r)`. -/
def liaRhs (α ω : ℝ) (d1 d2 d3 : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let cp : Fin 3 → ℝ := crossProduct (d1 : Fin 3 → ℝ) (d2 : Fin 3 → ℝ)
  α • WithLp.toLp 2 cp + ω • ((2 : ℝ) • d3 + (3 * ‖d2‖ ^ 2) • d1)

theorem liaRhs_def (α ω : ℝ) (d1 d2 d3 : EuclideanSpace ℝ (Fin 3)) :
    liaRhs α ω d1 d2 d3 =
      α • WithLp.toLp 2 (crossProduct (d1 : Fin 3 → ℝ) (d2 : Fin 3 → ℝ)) +
        ω • ((2 : ℝ) • d3 + (3 * ‖d2‖ ^ 2) • d1) := by rfl

/-- Exact dimensionless circular-helical vortex filament solution `r(τ, ξ)` (`\label{our_sol}`,
lines 176–179) with center `q = (qx, qy, qz)`, radius `R`, initial phase `ϕ₀`, and core-flow
frequency `ω`. -/
def circularVortexFilament (α ω R ϕ₀ : ℝ) (q : EuclideanSpace ℝ (Fin 3))
    (τ ξ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![q 0 / R + Real.cos (ξ + (ϕ₀ + ω * τ)),
    q 1 / R + Real.sin (ξ + (ϕ₀ + ω * τ)),
    q 2 / R + α * τ]

theorem circularVortexFilament_def (α ω R ϕ₀ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (τ ξ : ℝ) :
    circularVortexFilament α ω R ϕ₀ q τ ξ =
      WithLp.toLp 2 ![q 0 / R + Real.cos (ξ + (ϕ₀ + ω * τ)),
        q 1 / R + Real.sin (ξ + (ϕ₀ + ω * τ)),
        q 2 / R + α * τ] := by rfl

/-- Oscillator coordinates `(χ, ϖ)` parametrizing the vortex ring radius `R ≥ Rf` and core phase
`ϕ₀ + ω τ` (`Talalov_14_June_26.tex`, line 236). -/
def oscillatorCoords (R Rf ϕ₀ ω τ : ℝ) : ℝ × ℝ :=
  (Real.sqrt (R ^ 2 - Rf ^ 2) / Rf * Real.cos (ϕ₀ + ω * τ),
    Real.sqrt (R ^ 2 - Rf ^ 2) / Rf * Real.sin (ϕ₀ + ω * τ))

theorem oscillatorCoords_def (R Rf ϕ₀ ω τ : ℝ) :
    oscillatorCoords R Rf ϕ₀ ω τ =
      (Real.sqrt (R ^ 2 - Rf ^ 2) / Rf * Real.cos (ϕ₀ + ω * τ),
        Real.sqrt (R ^ 2 - Rf ^ 2) / Rf * Real.sin (ϕ₀ + ω * τ)) := by rfl

/-- Conditional Hamiltonian `H^#(p; ϖ, χ) = ‖p‖² / (2 μ₀) + (ℰ₀ ω / 2)(ϖ² + χ²)`
(`\label{hamilt_1}`, line 268). -/
def conditionalHamiltonian (μ₀ ℰ₀ ω : ℝ) (p : EuclideanSpace ℝ (Fin 3))
    (ϖ χ : ℝ) : ℝ :=
  ‖p‖ ^ 2 / (2 * μ₀) + ℰ₀ * ω / 2 * (ϖ ^ 2 + χ ^ 2)

theorem conditionalHamiltonian_def (μ₀ ℰ₀ ω : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (ϖ χ : ℝ) :
    conditionalHamiltonian μ₀ ℰ₀ ω p ϖ χ =
      ‖p‖ ^ 2 / (2 * μ₀) + ℰ₀ * ω / 2 * (ϖ ^ 2 + χ ^ 2) := by rfl

/-- Quantized circulation spectrum `Γ_{m,n}(p)` for `ℓ = 0` (`\label{Gamma_val}`, line 366),
indexed by sign `sgn : ℝ` (`±1`), radial mode `m : ℕ`, and oscillator level `n : ℕ`. -/
def circulationEigenvalue (P : PipeMedium) (sgn : ℝ) (m n : ℕ)
    (p p₀ : ℝ) : ℝ :=
  sgn * (P.ℏ / P.massConst) *
    (Real.sqrt ((P.dimlessMomentum p - P.dimlessMomentum p₀) ^ 2 + besselZero m ^ 2) /
      (1 + P.oscillatorCouplingSq * ((n : ℝ) + 1 / 2)))

theorem circulationEigenvalue_def (P : PipeMedium) (sgn : ℝ) (m n : ℕ) (p p₀ : ℝ) :
    circulationEigenvalue P sgn m n p p₀ =
      sgn * (P.ℏ / P.massConst) *
        (Real.sqrt ((P.dimlessMomentum p - P.dimlessMomentum p₀) ^ 2 + besselZero m ^ 2) /
          (1 + P.oscillatorCouplingSq * ((n : ℝ) + 1 / 2))) := by rfl

/-- Conditional energy eigenvalues `E^#_{m,n}(p)` (`\label{E_eigen1}`, line 378). -/
def conditionalEnergyEigenvalue (P : PipeMedium) (m n : ℕ) (p : ℝ) : ℝ :=
  P.momentumScale ^ 2 / (2 * P.μ₀) * (P.dimlessMomentum p ^ 2 + besselZero m ^ 2) +
    P.ℏ * P.ω / P.timeScale * ((n : ℝ) + 1 / 2)

theorem conditionalEnergyEigenvalue_def (P : PipeMedium) (m n : ℕ) (p : ℝ) :
    conditionalEnergyEigenvalue P m n p =
      P.momentumScale ^ 2 / (2 * P.μ₀) * (P.dimlessMomentum p ^ 2 + besselZero m ^ 2) +
        P.ℏ * P.ω / P.timeScale * ((n : ℝ) + 1 / 2) := by rfl

/-- Dimensionless energy spectrum `ℰ_{m,n}(κ, κ₀)` written in `\label{E_dim_less}` (line 462). -/
def dimensionlessEnergy (ω σphSq : ℝ) (m n : ℕ) (κ κ₀ : ℝ) : ℝ :=
  Real.sqrt ((κ - κ₀) ^ 2 + besselZero m ^ 2) / (1 + σphSq * ((n : ℝ) + 1 / 2)) ^ 2 *
    (ω * ((n : ℝ) + 1 / 2) + σphSq * (κ ^ 2 + besselZero m ^ 2))

theorem dimensionlessEnergy_def (ω σphSq : ℝ) (m n : ℕ) (κ κ₀ : ℝ) :
    dimensionlessEnergy ω σphSq m n κ κ₀ =
      Real.sqrt ((κ - κ₀) ^ 2 + besselZero m ^ 2) / (1 + σphSq * ((n : ℝ) + 1 / 2)) ^ 2 *
        (ω * ((n : ℝ) + 1 / 2) + σphSq * (κ ^ 2 + besselZero m ^ 2)) := by rfl

/-- Repaired dimensionless energy spectrum obtained directly from `\label{E_true}` upon substituting
`\label{Gamma_val}` and `\label{E_eigen1}`, restoring the factor `2` in front of `σ_ph²` in the
numerator while retaining the printed denominator `(1 + σ_ph² (n + 1/2))²` from `\label{Gamma_val}`
and `\label{E_true}` (uniform `σ_ph² ↦ 2 σ_ph²` propagation is covered by `energyModel`). -/
def repairedDimensionlessEnergy (ω σphSq : ℝ) (m n : ℕ) (κ κ₀ : ℝ) : ℝ :=
  Real.sqrt ((κ - κ₀) ^ 2 + besselZero m ^ 2) / (1 + σphSq * ((n : ℝ) + 1 / 2)) ^ 2 *
    (ω * ((n : ℝ) + 1 / 2) + 2 * σphSq * (κ ^ 2 + besselZero m ^ 2))

theorem repairedDimensionlessEnergy_def (ω σphSq : ℝ) (m n : ℕ) (κ κ₀ : ℝ) :
    repairedDimensionlessEnergy ω σphSq m n κ κ₀ =
      Real.sqrt ((κ - κ₀) ^ 2 + besselZero m ^ 2) / (1 + σphSq * ((n : ℝ) + 1 / 2)) ^ 2 *
        (ω * ((n : ℝ) + 1 / 2) + 2 * σphSq * (κ ^ 2 + besselZero m ^ 2)) := by rfl

/-- Physical vortex energy spectrum `E_{m,n}(p; p₀) = E_ℏ ℰ_{m,n}(κ, κ₀)`
(`\label{E_true}`, line 455). -/
def trueEnergy (P : PipeMedium) (m n : ℕ) (p p₀ : ℝ) : ℝ :=
  P.quantumEnergyScale *
    dimensionlessEnergy P.ω P.oscillatorCouplingSq m n
      (P.dimlessMomentum p) (P.dimlessMomentum p₀)

theorem trueEnergy_def (P : PipeMedium) (m n : ℕ) (p p₀ : ℝ) :
    trueEnergy P m n p p₀ =
      P.quantumEnergyScale *
        dimensionlessEnergy P.ω P.oscillatorCouplingSq m n
          (P.dimlessMomentum p) (P.dimlessMomentum p₀) := by rfl

/-- Repaired physical vortex energy spectrum obtained from `(t₀ |Γ_{m,n}(p)| / (4 π R_n²)) E^#`. -/
def repairedTrueEnergy (P : PipeMedium) (m n : ℕ) (p p₀ : ℝ) : ℝ :=
  P.quantumEnergyScale *
    repairedDimensionlessEnergy P.ω P.oscillatorCouplingSq m n
      (P.dimlessMomentum p) (P.dimlessMomentum p₀)

theorem repairedTrueEnergy_def (P : PipeMedium) (m n : ℕ) (p p₀ : ℝ) :
    repairedTrueEnergy P m n p p₀ =
      P.quantumEnergyScale *
        repairedDimensionlessEnergy P.ω P.oscillatorCouplingSq m n
          (P.dimlessMomentum p) (P.dimlessMomentum p₀) := by rfl

/-- Inverse effective mass `M_eff⁻¹ = ∂²E / ∂p²` evaluated at `p` (`\label{M_def}`, line 511). -/
def effectiveMassInv (E : ℝ → ℝ) (p : ℝ) : ℝ :=
  iteratedDeriv 2 E p

theorem effectiveMassInv_def (E : ℝ → ℝ) (p : ℝ) :
    effectiveMassInv E p = iteratedDeriv 2 E p := by rfl

/-- Critical quantum Reynolds number expression `ℛ_q^c = (c₃)² / (4 π c₄)` written in
`\label{criterion}` (line 658). -/
def criticalReynoldsRatio (c₃ c₄ : ℝ) : ℝ :=
  c₃ ^ 2 / (4 * Real.pi * c₄)

theorem criticalReynoldsRatio_def (c₃ c₄ : ℝ) :
    criticalReynoldsRatio c₃ c₄ = c₃ ^ 2 / (4 * Real.pi * c₄) := by rfl

/-- Corrected critical quantum Reynolds number `(c₃)² / (4 π² |c₄|)` obtained from
`\label{est_1}` and `\label{v_est}` upon substituting `p_ℏ = ℏ / R₀`,
`E_ℏ = ℏ² / (4 π M₀ Rf²)`, and `M₀ = π ϱ₀ Rf² R₀`. -/
def correctedCriticalReynoldsRatio (c₃ c₄ : ℝ) : ℝ :=
  c₃ ^ 2 / (4 * Real.pi ^ 2 * |c₄|)

theorem correctedCriticalReynoldsRatio_def (c₃ c₄ : ℝ) :
    correctedCriticalReynoldsRatio c₃ c₄ = c₃ ^ 2 / (4 * Real.pi ^ 2 * |c₄|) := by rfl

/-- Non-degenerate physical parameter realization achieving `ω = 10⁻⁹` and `σ_ph² = 10⁻⁶`
as in Figures 2–5 (`Talalov_14_June_26.tex`, lines 485–486). -/
def sampleMedium : PipeMedium where
  R₀ := 1
  Rf := 1 / 10
  ϱ₀ := 1
  v₀ := 1
  μ₀ := 500000
  ℏ := 1
  ω := 1 / 1000000000
  hR₀ := by norm_num
  hRf := by norm_num
  hRf_le := by norm_num
  hϱ₀ := by norm_num
  hv₀ := by norm_num
  hμ₀ := by norm_num
  hℏ := by norm_num
  hω := by norm_num

@[simp]
theorem sampleMedium_R₀ : sampleMedium.R₀ = 1 := by rfl

@[simp]
theorem sampleMedium_Rf : sampleMedium.Rf = 1 / 10 := by rfl

@[simp]
theorem sampleMedium_ϱ₀ : sampleMedium.ϱ₀ = 1 := by rfl

@[simp]
theorem sampleMedium_v₀ : sampleMedium.v₀ = 1 := by rfl

@[simp]
theorem sampleMedium_μ₀ : sampleMedium.μ₀ = 500000 := by rfl

@[simp]
theorem sampleMedium_ℏ : sampleMedium.ℏ = 1 := by rfl

@[simp]
theorem sampleMedium_ω : sampleMedium.ω = 1 / 1000000000 := by rfl

@[simp]
theorem sampleMedium_oscillatorCouplingSq :
    sampleMedium.oscillatorCouplingSq = 1 / 1000000 := by
  rw [PipeMedium.oscillatorCouplingSq_def, PipeMedium.energyScale_def, PipeMedium.timeScale_def]
  simp
  norm_num

end Papers.arxiv_2606_15803
