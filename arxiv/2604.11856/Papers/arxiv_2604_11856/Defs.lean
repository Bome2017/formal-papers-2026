module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhe Zhang, Qizhen Hong, Xiaoyong Wang,
   Quanhua Sun, "RAPRAL v1.0: RAdiation Prediction using RAy tracing and Line-by-line methods
   for hypersonic air flows", arXiv:2604.11856 (v1), https://arxiv.org/abs/2604.11856v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Basic

/-!
# Core Definitions and Physical Carriers for RAPRAL (`arXiv:2604.11856v1`)

Defines the mathematical structures, discrete quantum-mechanical classifications, spectroscopic
parameter bundles, ray-segment geometry, and angular quadrature grids for the RAPRAL hypersonic
nonequilibrium radiation solver (`arXiv:2604.11856v1`).

## Main declarations

* `Papers.arxiv_2604_11856.RadiationConstants`, `cgsConstants`: fundamental physical constants
  and their CGS realization.
* `Papers.arxiv_2604_11856.martinRadiativeHeatFlux`: Martin's empirical hypersonic stagnation
  radiative heating correlation, with positivity and power-law scaling theorems.
* `Papers.arxiv_2604_11856.AtomicLevel`, `DiatomicSymmetry`, `RovibrationalConstants`,
  `HundCase`, `RotationalBranch`, `DoubletTransitionDir`, `DoubletBranch`, `DiatomicBandId`:
  atomic energy levels, nuclear-spin symmetry classes, Dunham rovibrational constants, Hund's
  coupling cases, rotational branches, and air band systems.
* `Papers.arxiv_2604_11856.CollisionalRates`: elementary collisional-radiative rate and density
  parameters for quasi-steady-state electronic state populations.
* `Papers.arxiv_2604_11856.PeachFitCoeffs`, `nitrogenPeachCoeffs`, `oxygenPeachCoeffs`,
  `BroadeningState`: atomic free-free Peach fitting coefficients and line-broadening environment.
* `Papers.arxiv_2604_11856.RaySegment`, `AngularGrid`, `IsHemisphericalPartition`:
  line-of-sight ray-marching segments and hemispherical angular discretization grids.

## Source correspondence

* Section 1, Eq. (1): `martinRadiativeHeatFlux`.
* Section 2.1, Eqs. (2)–(23), Table 2: `RadiationConstants`, `AtomicLevel`, `DiatomicSymmetry`,
  `CollisionalRates`.
* Section 2.2.1–2.2.2, Eqs. (24)–(53), Tables 3–7: `PeachFitCoeffs`, `BroadeningState`,
  `RovibrationalConstants`, `HundCase`, `RotationalBranch`, `DoubletTransitionDir`,
  `DoubletBranch`.
* Section 2.2.3 & Section 3.1, Eqs. (54)–(67), Table 8: `RaySegment`, `AngularGrid`,
  `IsHemisphericalPartition`, `DiatomicBandId`.

## Formalization Notes

None in the carrier definitions of this module; see
`Papers.arxiv_2604_11856.RadiativeTransfer` for the ray-marching and hemispherical quadrature
discrepancies.
-/

@[expose] public section

namespace Papers.arxiv_2604_11856

/-! ### Fundamental Physical Constants -/

/-- Fundamental physical constants used across collisional-radiative and spectral calculations:
Planck constant `h`, speed of light `c`, Boltzmann constant `kB`, electron mass `me`, elementary
charge `eCharge`, Bohr radius `a0`, and Avogadro number `nA`. -/
@[ext]
structure RadiationConstants where
  /-- Planck constant. -/
  h : ℝ
  /-- Speed of light in vacuum. -/
  c : ℝ
  /-- Boltzmann constant. -/
  kB : ℝ
  /-- Electron rest mass. -/
  me : ℝ
  /-- Elementary charge (in esu for CGS spectral formulas). -/
  eCharge : ℝ
  /-- Bohr radius (in cm). -/
  a0 : ℝ
  /-- Avogadro constant (in mol⁻¹). -/
  nA : ℝ

/-- Positivity predicate for physical constants in `RadiationConstants`. -/
def RadiationConstants.IsPositive (C : RadiationConstants) : Prop :=
  0 < C.h ∧ 0 < C.c ∧ 0 < C.kB ∧ 0 < C.me ∧ 0 < C.eCharge ∧ 0 < C.a0 ∧ 0 < C.nA

/-- Unfolding lemma for `RadiationConstants.IsPositive`. -/
lemma radiationConstants_isPositive_def (C : RadiationConstants) :
    C.IsPositive ↔
      0 < C.h ∧ 0 < C.c ∧ 0 < C.kB ∧ 0 < C.me ∧ 0 < C.eCharge ∧ 0 < C.a0 ∧ 0 < C.nA :=
  Iff.rfl

/-- Simplification lemma for `RadiationConstants.IsPositive`. -/
@[simp, grind =]
lemma radiationConstants_isPositive_iff (C : RadiationConstants) :
    C.IsPositive ↔
      0 < C.h ∧ 0 < C.c ∧ 0 < C.kB ∧ 0 < C.me ∧ 0 < C.eCharge ∧ 0 < C.a0 ∧ 0 < C.nA :=
  Iff.rfl

/-- Standard CGS physical constants specified in the RAPRAL formulation. -/
def cgsConstants : RadiationConstants where
  h := 6.626e-27
  c := 2.998e10
  kB := 1.380e-16
  me := 9.1093837e-28
  eCharge := 4.803204e-10
  a0 := 5.291772083e-9
  nA := 6.02214076e23

/-- The standard CGS constants `cgsConstants` are strictly positive. -/
theorem isPositive_cgsConstants : cgsConstants.IsPositive := by
  rw [radiationConstants_isPositive_iff]
  dsimp [cgsConstants]
  norm_num

/-! ### Empirical Stagnation-Point Radiative Heating Correlation -/

/-- Martin's empirical correlation for hypersonic stagnation-point radiative heat flux
`q_rad = C * R_nose * (ρ / ρ*)^(8/5) * (V_∞ / 10^4)^(17/2)`. -/
noncomputable def martinRadiativeHeatFlux (C rNose rho rhoStar vInf : ℝ) : ℝ :=
  C * rNose * (rho / rhoStar) ^ ((8 : ℝ) / 5) * (vInf / 10 ^ 4) ^ ((17 : ℝ) / 2)

/-- Definitional unfolding of `martinRadiativeHeatFlux`. -/
lemma martinRadiativeHeatFlux_def (C rNose rho rhoStar vInf : ℝ) :
    martinRadiativeHeatFlux C rNose rho rhoStar vInf =
      C * rNose * (rho / rhoStar) ^ ((8 : ℝ) / 5) * (vInf / 10 ^ 4) ^ ((17 : ℝ) / 2) :=
  rfl

/-- Evaluation rule for `martinRadiativeHeatFlux`. -/
@[simp, grind =]
lemma martinRadiativeHeatFlux_apply (C rNose rho rhoStar vInf : ℝ) :
    martinRadiativeHeatFlux C rNose rho rhoStar vInf =
      C * rNose * (rho / rhoStar) ^ ((8 : ℝ) / 5) * (vInf / 10 ^ 4) ^ ((17 : ℝ) / 2) :=
  rfl

/-- Strict positivity of `martinRadiativeHeatFlux` for positive physical flow parameters. -/
theorem martinRadiativeHeatFlux_pos {C rNose rho rhoStar vInf : ℝ}
    (hC : 0 < C) (hR : 0 < rNose) (hrho : 0 < rho) (hrhoS : 0 < rhoStar) (hv : 0 < vInf) :
    0 < martinRadiativeHeatFlux C rNose rho rhoStar vInf := by
  rw [martinRadiativeHeatFlux_apply]
  positivity

/-- Monotonicity of `martinRadiativeHeatFlux` with respect to freestream velocity `V_∞`. -/
theorem martinRadiativeHeatFlux_mono_velocity {C rNose rho rhoStar v₁ v₂ : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ rNose) (hrho : 0 ≤ rho) (hrhoS : 0 < rhoStar)
    (hv₁ : 0 ≤ v₁) (hv : v₁ ≤ v₂) :
    martinRadiativeHeatFlux C rNose rho rhoStar v₁ ≤
      martinRadiativeHeatFlux C rNose rho rhoStar v₂ := by
  rw [martinRadiativeHeatFlux_apply, martinRadiativeHeatFlux_apply]
  have hbase : 0 ≤ C * rNose * (rho / rhoStar) ^ ((8 : ℝ) / 5) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hbase
  exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hv (by positivity))
    (by norm_num)

/-! ### Atomic and Molecular Quantum-State Carriers -/

/-- Electronic energy level of an atomic or molecular species, specified by statistical
degeneracy `g_i` and electronic term energy `E_i` (in cm⁻¹). -/
@[ext]
structure AtomicLevel where
  /-- Electronic degeneracy `g_i`. -/
  degeneracy : ℝ
  /-- Electronic energy `E_i` in cm⁻¹. -/
  energy : ℝ

/-- Ground electronic state of atomic nitrogen (`^4S^o`, `g = 4`, `E = 0` cm⁻¹). -/
def nitrogenGroundLevel : AtomicLevel where
  degeneracy := 4
  energy := 0

/-- Excited electronic state of atomic nitrogen (`^2D^o`, `g = 10`, `E = 19224.464` cm⁻¹). -/
def nitrogenExcitedLevel : AtomicLevel where
  degeneracy := 10
  energy := 19224.464

/-- Positivity of degeneracies and strict energy ordering for the representative atomic nitrogen
levels. -/
theorem nitrogenLevels_ordered :
    0 < nitrogenGroundLevel.degeneracy ∧
      0 < nitrogenExcitedLevel.degeneracy ∧
      nitrogenGroundLevel.energy < nitrogenExcitedLevel.energy := by
  dsimp [nitrogenGroundLevel, nitrogenExcitedLevel]
  norm_num

/-- Symmetry classification of a diatomic molecular electronic-rotational level governing nuclear
spin statistical weights and line alternation (`L_alter`). -/
inductive DiatomicSymmetry where
  /-- Homonuclear diatomic molecule with `L = 0` (`Σ` state) and symmetric rotational level. -/
  | homonuclearSigmaSym
  /-- Homonuclear diatomic molecule with `L = 0` (`Σ` state) and antisymmetric rotational level. -/
  | homonuclearSigmaAntisym
  /-- Homonuclear diatomic molecule with `L > 0` (`Π, Δ, ...` state). -/
  | homonuclearHigherLambda
  /-- Heteronuclear diatomic molecule (`L ≥ 0`). -/
  | heteronuclear
  deriving DecidableEq, Repr

/-- Molecular symmetry factor `σ` (`2` for homonuclear, `1` for heteronuclear diatomic species). -/
def symmetryNumber : DiatomicSymmetry → ℝ
  | .homonuclearSigmaSym => 2
  | .homonuclearSigmaAntisym => 2
  | .homonuclearHigherLambda => 2
  | .heteronuclear => 1

/-- Definitional unfolding of `symmetryNumber`. -/
lemma symmetryNumber_def (s : DiatomicSymmetry) :
    symmetryNumber s = match s with
      | .homonuclearSigmaSym => 2
      | .homonuclearSigmaAntisym => 2
      | .homonuclearHigherLambda => 2
      | .heteronuclear => 1 :=
  rfl

@[simp, grind =] lemma symmetryNumber_homonuclearSigmaSym :
    symmetryNumber .homonuclearSigmaSym = 2 := rfl
@[simp, grind =] lemma symmetryNumber_homonuclearSigmaAntisym :
    symmetryNumber .homonuclearSigmaAntisym = 2 := rfl
@[simp, grind =] lemma symmetryNumber_homonuclearHigherLambda :
    symmetryNumber .homonuclearHigherLambda = 2 := rfl
@[simp, grind =] lemma symmetryNumber_heteronuclear :
    symmetryNumber .heteronuclear = 1 := rfl

/-- The molecular symmetry number `σ` is always at least `1` (hence strictly positive). -/
theorem one_le_symmetryNumber (s : DiatomicSymmetry) : 1 ≤ symmetryNumber s := by
  cases s <;> norm_num

/-- Spectroscopic vibrational and rotational Dunham constants of a diatomic electronic state. -/
@[ext]
structure RovibrationalConstants where
  /-- Harmonic vibrational frequency `ω_e` (cm⁻¹). -/
  omegaE : ℝ
  /-- First anharmonicity constant `ω_e x_e` (cm⁻¹). -/
  omegaEXe : ℝ
  /-- Second anharmonicity constant `ω_e y_e` (cm⁻¹). -/
  omegaEYe : ℝ
  /-- Equilibrium rotational constant `B_e` (cm⁻¹). -/
  bE : ℝ
  /-- Vibration-rotation interaction constant `α_e` (cm⁻¹). -/
  alphaE : ℝ
  /-- Centrifugal distortion constant `D_e` (cm⁻¹). -/
  dE : ℝ
  /-- Vibration-centrifugal distortion constant `β_e` (cm⁻¹). -/
  betaE : ℝ
  /-- Spin-orbit coupling constant `A` (cm⁻¹). -/
  spinOrbitA : ℝ
  /-- Spin-rotation coupling constant `γ` (cm⁻¹). -/
  spinRotationGamma : ℝ

/-- Representative spectroscopic constants for `N2+` (`B ^2Σ_u^+` upper state). -/
def n2PlusUpperConstants : RovibrationalConstants where
  omegaE := 2419.84
  omegaEXe := 23.19
  omegaEYe := -0.537
  bE := 2.074
  alphaE := 0.024
  dE := 6.17e-6
  betaE := 0
  spinOrbitA := 0
  spinRotationGamma := 0.008

/-- Representative spectroscopic constants for `NO` (`X ^2Π_r` ground state). -/
def noGroundConstants : RovibrationalConstants where
  omegaE := 1904.204
  omegaEXe := 14.075
  omegaEYe := 0.0077
  bE := 1.67195
  alphaE := 0.0171
  dE := 5.4e-6
  betaE := 0
  spinOrbitA := 123.26
  spinRotationGamma := 0

/-- Positivity of harmonic vibrational and rotational constants for `N2+` and `NO`. -/
theorem diatomicConstants_pos :
    0 < n2PlusUpperConstants.omegaE ∧ 0 < n2PlusUpperConstants.bE ∧
      0 < noGroundConstants.omegaE ∧ 0 < noGroundConstants.bE := by
  dsimp [n2PlusUpperConstants, noGroundConstants]
  norm_num

/-- Hund's angular momentum coupling cases considered for air diatomic species: case `(a)`,
case `(b)`, and intermediate spin-uncoupling `(a → b)`. -/
inductive HundCase where
  | caseA
  | caseB
  | intermediateAB
  deriving DecidableEq, Repr

/-- Rotational branch designation (`P`, `Q`, `R`) corresponding to `ΔJ = -1, 0, +1`. -/
inductive RotationalBranch where
  | P
  | Q
  | R
  deriving DecidableEq, Repr

/-- Signed rotational quantum number change `ΔJ = J_u - J_l` for a rotational branch. -/
def RotationalBranch.deltaJ : RotationalBranch → ℤ
  | .P => -1
  | .Q => 0
  | .R => 1

/-- Definitional unfolding of `RotationalBranch.deltaJ`. -/
lemma rotationalBranch_deltaJ_def (b : RotationalBranch) :
    b.deltaJ = match b with | .P => -1 | .Q => 0 | .R => 1 :=
  rfl

@[simp, grind =] lemma rotationalBranch_deltaJ_P : RotationalBranch.P.deltaJ = -1 := rfl
@[simp, grind =] lemma rotationalBranch_deltaJ_Q : RotationalBranch.Q.deltaJ = 0 := rfl
@[simp, grind =] lemma rotationalBranch_deltaJ_R : RotationalBranch.R.deltaJ = 1 := rfl

/-- Electronic transition direction for doublet intermediate coupling `^2Σ ↔ ^2Π`. -/
inductive DoubletTransitionDir where
  | piToSigma
  | sigmaToPi
  deriving DecidableEq, Repr

/-- The 12 rotational branches of a doublet `^2Σ ↔ ^2Π` band system in intermediate Hund's
case `(a → b)` coupling. -/
inductive DoubletBranch where
  | P2
  | OP12
  | QP21
  | P1
  | Q2
  | PQ12
  | RQ21
  | Q1
  | R2
  | QR12
  | SR21
  | R1
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance enumerating all 12 doublet rotational branches. -/
instance instFintypeDoubletBranch : Fintype DoubletBranch :=
  Fintype.ofList
    [.P2, .OP12, .QP21, .P1, .Q2, .PQ12, .RQ21, .Q1, .R2, .QR12, .SR21, .R1]
    (by intro x; cases x <;> simp)

/-- The 8 major diatomic air radiator band systems modeled in RAPRAL. -/
inductive DiatomicBandId where
  | n2FirstPos
  | n2SecondPos
  | n2PlusFirstNeg
  | noGamma
  | noBeta
  | noDelta
  | noEpsilon
  | o2SchumannRunge
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance enumerating all 8 diatomic air radiator band systems. -/
instance instFintypeDiatomicBandId : Fintype DiatomicBandId :=
  Fintype.ofList
    [.n2FirstPos, .n2SecondPos, .n2PlusFirstNeg, .noGamma, .noBeta, .noDelta, .noEpsilon,
      .o2SchumannRunge]
    (by intro x; cases x <;> simp)

/-- Upper and lower maximum vibrational quantum numbers `(v_{u,max}, v_{l,max})` included for
each air diatomic band system. -/
def DiatomicBandId.vibBounds : DiatomicBandId → ℕ × ℕ
  | .n2FirstPos => (19, 17)
  | .n2SecondPos => (5, 19)
  | .n2PlusFirstNeg => (9, 21)
  | .noGamma => (8, 23)
  | .noBeta => (22, 23)
  | .noDelta => (9, 23)
  | .noEpsilon => (6, 23)
  | .o2SchumannRunge => (9, 22)

/-- Definitional unfolding of `DiatomicBandId.vibBounds`. -/
lemma diatomicBandId_vibBounds_def (s : DiatomicBandId) :
    s.vibBounds = match s with
      | .n2FirstPos => (19, 17)
      | .n2SecondPos => (5, 19)
      | .n2PlusFirstNeg => (9, 21)
      | .noGamma => (8, 23)
      | .noBeta => (22, 23)
      | .noDelta => (9, 23)
      | .noEpsilon => (6, 23)
      | .o2SchumannRunge => (9, 22) :=
  rfl

/-- Characteristic spectral interval `(λ_min, λ_max)` in nm for each air diatomic band system. -/
def DiatomicBandId.wavelengthRangeNm : DiatomicBandId → ℝ × ℝ
  | .n2FirstPos => (500, 750)
  | .n2SecondPos => (282, 466.6)
  | .n2PlusFirstNeg => (300, 500)
  | .noGamma => (200, 300)
  | .noBeta => (200, 300)
  | .noDelta => (200, 300)
  | .noEpsilon => (200, 300)
  | .o2SchumannRunge => (175, 455)

/-- Definitional unfolding of `DiatomicBandId.wavelengthRangeNm`. -/
lemma diatomicBandId_wavelengthRangeNm_def (s : DiatomicBandId) :
    s.wavelengthRangeNm = match s with
      | .n2FirstPos => (500, 750)
      | .n2SecondPos => (282, 466.6)
      | .n2PlusFirstNeg => (300, 500)
      | .noGamma => (200, 300)
      | .noBeta => (200, 300)
      | .noDelta => (200, 300)
      | .noEpsilon => (200, 300)
      | .o2SchumannRunge => (175, 455) :=
  rfl

/-- Every diatomic air band system has positive lower wavelength bound strictly less than its
upper wavelength bound. -/
theorem diatomicBandId_wavelength_ordered (s : DiatomicBandId) :
    0 < s.wavelengthRangeNm.1 ∧ s.wavelengthRangeNm.1 < s.wavelengthRangeNm.2 := by
  cases s <;> simp [diatomicBandId_wavelengthRangeNm_def] <;> norm_num

/-! ### Collisional-Radiative Rate Parameters -/

/-- Modified Arrhenius kinetic parameters `(C_a, n_a, E_a)` for forward elementary processes. -/
@[ext]
structure ArrheniusCoeffs where
  /-- Pre-exponential factor `C_a`. -/
  cA : ℝ
  /-- Temperature exponent `n_a`. -/
  nA : ℝ
  /-- Activation temperature `E_a` (in K). -/
  eA : ℝ

/-- Complete set of collisional-radiative rate coefficients, escape factors, and partner species
number densities for an `l`-level electronic state manifold with `mHeavy` heavy colliders. -/
@[ext]
structure CollisionalRates (l mHeavy : ℕ) where
  /-- Heavy-particle impact excitation/de-excitation rate `k_HPIE(i, j)` (cm³/mol/s). -/
  hpieRate : Fin mHeavy → Fin l → Fin l → ℝ
  /-- Electron impact excitation/de-excitation rate `k_EIE(i, j)` (cm³/mol/s). -/
  eieRate : Fin l → Fin l → ℝ
  /-- Heavy-particle impact dissociation forward rate `k_HPID(i, d)` (cm³/mol/s). -/
  hpidForward : Fin mHeavy → Fin l → ℝ
  /-- Heavy-particle impact dissociation backward rate `k_HPID(d, i)` (cm⁶/mol²/s or scaled). -/
  hpidBackward : Fin mHeavy → Fin l → ℝ
  /-- Electron impact dissociation forward rate `k_EID(i, d)` (cm³/mol/s). -/
  eidForward : Fin l → ℝ
  /-- Electron impact dissociation backward rate `k_EID(d, i)`. -/
  eidBackward : Fin l → ℝ
  /-- Spontaneous bound-bound radiative transition rate `k_RT(i, j)` (s⁻¹). -/
  rtRate : Fin l → Fin l → ℝ
  /-- Optical escape factor `Λ_{i,j}(λ) ∈ [0, 1]`. -/
  escapeFactor : Fin l → Fin l → ℝ
  /-- Electron impact ionization forward rate `k_EII(i, c)` (cm³/mol/s). -/
  eiiForward : Fin l → ℝ
  /-- Electron impact ionization backward rate `k_EII(c, i)`. -/
  eiiBackward : Fin l → ℝ
  /-- Charge exchange forward rate `k_CE(i, E)` (cm³/mol/s). -/
  ceForward : Fin l → ℝ
  /-- Charge exchange backward rate `k_CE(E, i)` (cm³/mol/s). -/
  ceBackward : Fin l → ℝ
  /-- Heavy-particle collider number densities `N_M` (cm⁻³). -/
  heavyDensity : Fin mHeavy → ℝ
  /-- Free-electron number density `N_{e⁻}` (cm⁻³). -/
  electronDensity : ℝ
  /-- First dissociation product number density `N_X` (cm⁻³). -/
  dissocDensityX : ℝ
  /-- Second dissociation product number density `N_Y` (cm⁻³). -/
  dissocDensityY : ℝ
  /-- Ionized species number density `N_{i^+}` (cm⁻³). -/
  ionDensity : ℝ
  /-- Charge-exchange ion number density `N_{M^+}` (cm⁻³). -/
  ceIonDensity : ℝ
  /-- Charge-exchange neutral partner number density `N_E` (cm⁻³). -/
  ceNeutralDensity : ℝ
  /-- Total species number density `N_total` (cm⁻³). -/
  totalDensity : ℝ
  /-- Truncated upper electronic partition ratio `∑_{p=l+1}^{l*} Q_p / Q_l`. -/
  upperPartitionRatio : ℝ
  /-- Avogadro constant `N_A` (mol⁻¹). -/
  avogadro : ℝ

/-- Concrete two-level collisional-radiative parameter witness for atomic nitrogen. -/
def sampleNitrogenCRRates : CollisionalRates 2 1 where
  hpieRate := fun _ i j => if i == j then 0 else if i.val < j.val then 1.0e11 else 2.5e11
  eieRate := fun i j => if i == j then 0 else if i.val < j.val then 5.0e12 else 1.25e13
  hpidForward := fun _ _ => 1.0e8
  hpidBackward := fun _ _ => 0
  eidForward := fun _ => 2.0e9
  eidBackward := fun _ => 0
  rtRate := fun i j => if i.val > j.val then 1.0e8 else 0
  escapeFactor := fun _ _ => 1
  eiiForward := fun i => if i.val == 1 then 3.0e10 else 1.0e6
  eiiBackward := fun _ => 0
  ceForward := fun _ => 0
  ceBackward := fun _ => 0
  heavyDensity := fun _ => 1.0e18
  electronDensity := 1.0e17
  dissocDensityX := 0
  dissocDensityY := 0
  ionDensity := 1.0e17
  ceIonDensity := 0
  ceNeutralDensity := 0
  totalDensity := 1.6e18
  upperPartitionRatio := 0
  avogadro := 6.02214076e23

/-- Verification that `sampleNitrogenCRRates` has strictly positive Avogadro number and
total density. -/
theorem sampleNitrogenCRRates_pos :
    0 < sampleNitrogenCRRates.avogadro ∧ 0 < sampleNitrogenCRRates.totalDensity := by
  dsimp [sampleNitrogenCRRates]
  norm_num

/-! ### Spectral Broadening and Free-Free Continuum Parameters -/

/-- Fitting coefficients `(c_1, ..., c_8)` for the hydrogenic atomic free-free cross section. -/
@[ext]
structure PeachFitCoeffs where
  /-- Constant term `c_1` in `A_1(T_ee)`. -/
  c1 : ℝ
  /-- Exponential prefactor `c_2` in `A_1(T_ee)`. -/
  c2 : ℝ
  /-- Exponential decay rate `c_3` in `A_1(T_ee)`. -/
  c3 : ℝ
  /-- Constant term `c_4` in `A_2(T_ee)`. -/
  c4 : ℝ
  /-- First exponential prefactor `c_5` in `A_2(T_ee)`. -/
  c5 : ℝ
  /-- First exponential decay rate `c_6` in `A_2(T_ee)`. -/
  c6 : ℝ
  /-- Second exponential prefactor `c_7` in `A_2(T_ee)`. -/
  c7 : ℝ
  /-- Second exponential decay rate `c_8` in `A_2(T_ee)`. -/
  c8 : ℝ

/-- Peach free-free fitting parameters for atomic nitrogen (`N`). -/
def nitrogenPeachCoeffs : PeachFitCoeffs where
  c1 := 0.006805
  c2 := -0.00934
  c3 := 0.000116
  c4 := 0.508
  c5 := 1.046
  c6 := 5.77e-5
  c7 := 1.85
  c8 := 0.000343

/-- Peach free-free fitting parameters for atomic oxygen (`O`). -/
def oxygenPeachCoeffs : PeachFitCoeffs where
  c1 := 0.001905
  c2 := -0.005105
  c3 := 8.176e-5
  c4 := 0.4554
  c5 := 1.0238
  c6 := 5.329e-5
  c7 := 1.7587
  c8 := 0.003121

/-- Positivity of the exponential decay exponents `c_3, c_6, c_8` for atomic N and O Peach
free-free cross-section fits. -/
theorem peachCoeffs_pos :
    (0 < nitrogenPeachCoeffs.c3 ∧ 0 < nitrogenPeachCoeffs.c6 ∧ 0 < nitrogenPeachCoeffs.c8) ∧
      (0 < oxygenPeachCoeffs.c3 ∧ 0 < oxygenPeachCoeffs.c6 ∧ 0 < oxygenPeachCoeffs.c8) := by
  dsimp [nitrogenPeachCoeffs, oxygenPeachCoeffs]
  norm_num

/-- Thermodynamic and atomic line parameters determining Doppler, Stark, resonance, and Van der
Waals line broadening half-widths. -/
@[ext]
structure BroadeningState where
  /-- Central line wavelength `λ` (nm). -/
  wavelength : ℝ
  /-- Translational temperature `T_t` (K). -/
  tTrans : ℝ
  /-- Electron-electronic temperature `T_ee` (K). -/
  tElec : ℝ
  /-- Molar mass `M̄` of the radiating atom (g/mol). -/
  molarMass : ℝ
  /-- Number density `N` of the radiating atom (cm⁻³). -/
  atomDensity : ℝ
  /-- Ground-state number density `N_{i=0}` of the radiating atom (cm⁻³). -/
  groundDensity : ℝ
  /-- Free-electron number density `N_{e⁻}` (cm⁻³). -/
  electronDensity : ℝ
  /-- Number density `N_others` of non-identical colliding species (cm⁻³). -/
  otherDensity : ℝ
  /-- Mean molar mass `M̄_others` of non-identical colliding species (g/mol). -/
  otherMolarMass : ℝ
  /-- Lower-level degeneracy `g_l`. -/
  gLower : ℝ
  /-- Upper-level degeneracy `g_u`. -/
  gUpper : ℝ
  /-- Upper-level energy `E_u` (cm⁻¹). -/
  eUpper : ℝ
  /-- Ionization energy `E_ionize` of the radiating atom (cm⁻¹). -/
  eIonize : ℝ
  /-- Hydrogen ionization energy `E_ionize^H` (cm⁻¹). -/
  eIonizeH : ℝ
  /-- Resonance transition central wavelength `λ_r` (nm). -/
  resWavelength : ℝ
  /-- Resonance lower-level degeneracy `g_{l,r}`. -/
  resGLower : ℝ
  /-- Resonance upper-level degeneracy `g_{u,r}`. -/
  resGUpper : ℝ
  /-- Resonance spontaneous transition probability `A_{ul,r}` (s⁻¹). -/
  resEinsteinA : ℝ

/-- Representative atomic nitrogen line-broadening condition (`T_t = 18069.1` K,
`T_ee = 17202.0` K, `N(N) = 1.6063272e18` cm⁻³). -/
def sampleNitrogenBroadening : BroadeningState where
  wavelength := 746.83
  tTrans := 18069.1
  tElec := 17202.0
  molarMass := 14.007
  atomDensity := 1.6063272e18
  groundDensity := 1.5e18
  electronDensity := 1.6e17
  otherDensity := 1.0e17
  otherMolarMass := 16.0
  gLower := 4
  gUpper := 2
  eUpper := 96750.84
  eIonize := 117225.7
  eIonizeH := 109678.77
  resWavelength := 120.0
  resGLower := 4
  resGUpper := 6
  resEinsteinA := 4.0e8

/-- Verification that `sampleNitrogenBroadening` satisfies positive temperature, wavelength,
and hydrogen ionization energy bounds. -/
theorem sampleNitrogenBroadening_pos :
    0 < sampleNitrogenBroadening.wavelength ∧
      0 < sampleNitrogenBroadening.tTrans ∧
      0 < sampleNitrogenBroadening.tElec ∧
      0 < sampleNitrogenBroadening.eIonizeH := by
  dsimp [sampleNitrogenBroadening]
  norm_num

/-! ### Ray-Tracing Segments and Hemispherical Angular Grids -/

/-- A single line-of-sight segment `[sStart, sEnd]` with constant absorption coefficient `kappa`
and linearly varying emission coefficient from `jStart` to `jEnd`. -/
@[ext]
structure RaySegment where
  /-- Upstream coordinate `s_i`. -/
  sStart : ℝ
  /-- Downstream coordinate `s_{i+1}`. -/
  sEnd : ℝ
  /-- Segment absorption coefficient `κ_{λ,i}`. -/
  kappa : ℝ
  /-- Upstream emission coefficient `j_{λ,i}`. -/
  jStart : ℝ
  /-- Downstream emission coefficient `j_{λ,i+1}`. -/
  jEnd : ℝ

/-- Step length `Δs = s_{i+1} - s_i` of a ray segment. -/
def RaySegment.length (seg : RaySegment) : ℝ :=
  seg.sEnd - seg.sStart

/-- Definitional unfolding of `RaySegment.length`. -/
lemma raySegment_length_def (seg : RaySegment) :
    seg.length = seg.sEnd - seg.sStart :=
  rfl

/-- Simplification rule for `RaySegment.length`. -/
@[simp, grind =]
lemma raySegment_length_apply (seg : RaySegment) :
    seg.length = seg.sEnd - seg.sStart :=
  rfl

/-- Discrete angular grid `(φ_p, θ_t)` with `(nPhi + 1) × (nTheta + 1)` nodes and directional
integrated radiative intensities `flux p t`. -/
@[ext]
structure AngularGrid (nPhi nTheta : ℕ) where
  /-- Polar angle grid nodes `φ_p` (rad), indexed `0, ..., nPhi`. -/
  phi : Fin (nPhi + 1) → ℝ
  /-- Azimuthal angle grid nodes `θ_t` (rad), indexed `0, ..., nTheta`. -/
  theta : Fin (nTheta + 1) → ℝ
  /-- Spectrally integrated directional intensity `S^{φ_p, θ_t}(O)` at each grid node. -/
  flux : Fin (nPhi + 1) → Fin (nTheta + 1) → ℝ

/-- Predicate asserting that an `AngularGrid nPhi nTheta` is a strictly increasing partition of
the hemisphere `[0, π / 2] × [0, 2π]`. -/
def IsHemisphericalPartition {nPhi nTheta : ℕ} (G : AngularGrid nPhi nTheta) : Prop :=
  0 < nPhi ∧ 0 < nTheta ∧
    G.phi 0 = 0 ∧ G.phi ⟨nPhi, Nat.lt_succ_self nPhi⟩ = Real.pi / 2 ∧ StrictMono G.phi ∧
    G.theta 0 = 0 ∧ G.theta ⟨nTheta, Nat.lt_succ_self nTheta⟩ = 2 * Real.pi ∧ StrictMono G.theta

/-- Definitional unfolding of `IsHemisphericalPartition`. -/
lemma isHemisphericalPartition_def {nPhi nTheta : ℕ} (G : AngularGrid nPhi nTheta) :
    IsHemisphericalPartition G ↔
      0 < nPhi ∧ 0 < nTheta ∧
        G.phi 0 = 0 ∧ G.phi ⟨nPhi, Nat.lt_succ_self nPhi⟩ = Real.pi / 2 ∧ StrictMono G.phi ∧
        G.theta 0 = 0 ∧ G.theta ⟨nTheta, Nat.lt_succ_self nTheta⟩ = 2 * Real.pi ∧
        StrictMono G.theta :=
  Iff.rfl

/-- Simplification rule for `IsHemisphericalPartition`. -/
@[simp, grind =]
lemma isHemisphericalPartition_iff {nPhi nTheta : ℕ} (G : AngularGrid nPhi nTheta) :
    IsHemisphericalPartition G ↔
      0 < nPhi ∧ 0 < nTheta ∧
        G.phi 0 = 0 ∧ G.phi ⟨nPhi, Nat.lt_succ_self nPhi⟩ = Real.pi / 2 ∧ StrictMono G.phi ∧
        G.theta 0 = 0 ∧ G.theta ⟨nTheta, Nat.lt_succ_self nTheta⟩ = 2 * Real.pi ∧
        StrictMono G.theta :=
  Iff.rfl

/-- Uniform `nPhi × nTheta` hemispherical partition with constant intensity `I₀`. -/
noncomputable def uniformHemisphericalGrid (nPhi nTheta : ℕ) (I₀ : ℝ) :
    AngularGrid nPhi nTheta where
  phi p := (p.val : ℝ) / (nPhi : ℝ) * (Real.pi / 2)
  theta t := (t.val : ℝ) / (nTheta : ℝ) * (2 * Real.pi)
  flux _ _ := I₀

/-- For any positive grid counts `nPhi, nTheta > 0`, `uniformHemisphericalGrid nPhi nTheta I₀` is a
valid hemispherical partition. -/
theorem isHemisphericalPartition_uniform {nPhi nTheta : ℕ}
    (hnPhi : 0 < nPhi) (hnTheta : 0 < nTheta) (I₀ : ℝ) :
    IsHemisphericalPartition (uniformHemisphericalGrid nPhi nTheta I₀) := by
  rw [isHemisphericalPartition_iff]
  have hnPhi_pos : (0 : ℝ) < nPhi := Nat.cast_pos.mpr hnPhi
  have hnTheta_pos : (0 : ℝ) < nTheta := Nat.cast_pos.mpr hnTheta
  refine ⟨hnPhi, hnTheta, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [uniformHemisphericalGrid]
  · simp [uniformHemisphericalGrid, hnPhi_pos.ne']
  · intro a b hab
    dsimp [uniformHemisphericalGrid]
    exact mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) hnPhi_pos)
      (div_pos Real.pi_pos zero_lt_two)
  · simp [uniformHemisphericalGrid]
  · simp [uniformHemisphericalGrid, hnTheta_pos.ne']
  · intro a b hab
    dsimp [uniformHemisphericalGrid]
    exact mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) hnTheta_pos)
      (mul_pos zero_lt_two Real.pi_pos)

end Papers.arxiv_2604_11856
