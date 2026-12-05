module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E Aydiner, "Equation of Motion for
   Thermodynamic Systems and Their Dynamical Equivalence with Mechanical and Electrical
   Systems", arXiv:2609.07810 (v1), https://arxiv.org/abs/2609.07810. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel

/-!
# Dimensional Analysis of the First Law and Generalized Thermodynamic Equation

Formalization of Appendices A and B of E. Aydiner, *"Equation of Motion for Thermodynamic Systems
and Their Dynamical Equivalence with Mechanical and Electrical Systems"* (`arXiv:2609.07810v1`),
under standard Lean axioms.

Physical dimensions are represented on the SI base-dimension exponent lattice `ℤ⁵` corresponding
to `(kg, m, s, K, mol)` (equivalently `(M, L, T, Θ, N)`), where multiplication of physical units
corresponds to addition of exponent vectors, division corresponds to subtraction, integer powers
correspond to `ℤ`-scalar multiplication, and taking a time derivative `d/dt` subtracts `dimTime`.

## Main declarations

- `SIDim`: SI base-dimension exponent vector `(mass, length, time, temp, amount) : ℤ⁵`, equipped
  with canonical `AddCommGroup` and `Module ℤ` structures.
- `timeDerivDim`: dimensional shift `d ↦ d - dimTime` induced by time differentiation `d/dt`.
- `dimMass`, `dimLength`, `dimTime`, `dimTemp`, `dimAmount`: SI base unit dimensions.
- `dimForce`, `dimEnergy`, `dimPower`, `dimPressure`, `dimMolarPotential`: derived SI dimensions.
- `dim_U_dot`, `dim_T_S_dot`, `dim_p_V_dot`, `dim_mu_N_dot`, `first_law_terms_dim_homogeneous`:
  Appendix A dimensional homogeneity of the time-dependent first law.
- `dim_U_dot_sub_phi_dot`, `dimThermoM_eq`, `dimThermoK_eq`, `dimThermoR_eq`,
  `mrk_dimensional_hierarchy`, `dim_R_phiDot_eq_chemPot`, `power_level_terms_dimPower`,
  `force_level_terms_dimMolarPotential`: Appendix B dimensional consistency of the generalized
  thermodynamic equation `M φ̈ + R φ̇ + K φ = A(t)`.

## Source correspondence

- Appendix A (, `ata.tex` lines 1590–1674): `dimEntropy`, `dimVolume`,
  `dimChemPot`, `dimAmountNumber`, `dimPressure_eq_force_per_area`, `dimPower_si_base`,
  `dim_U_dot`, `dim_T_S_dot`, `dim_p_V_dot`, `dim_mu_N_dot`, `first_law_terms_dim_homogeneous`.
- Appendix B (, `ata.tex` lines 1680–2288): `dimPhi`, `dimPhiDot`,
  `dimPhiDDot`, `dim_U_dot_sub_phi_dot`, `dimAlpha`, `dimThermoM`, `dimThermoM_eq`, `dimLambda`,
  `dimKappaV`, `dimThermoK`, `dimThermoK_eq`, `dimThermoR`, `dimThermoR_eq`,
  `dim_R_phiDot_eq_chemPot`, `mrk_dimensional_hierarchy`, `power_level_terms_dimPower`,
  `force_level_terms_dimMolarPotential`.

## Formalization Notes

None for Appendices A and B; all dimensional identities in  and
 hold identically in `SIDim`.
-/

@[expose] public section

namespace Papers.arxiv_2609_07810

/-! ### SI Base-Dimension Exponent Lattice -/

/-- Base-dimension exponent vector `(mass, length, time, temp, amount) ∈ ℤ⁵` for the five
SI base units `(kg, m, s, K, mol)` (equivalently `(M, L, T, Θ, N)`). -/
@[ext]
structure SIDim where
  /-- Exponent of mass (`kg`, dimension `M`). -/
  mass : ℤ
  /-- Exponent of length (`m`, dimension `L`). -/
  length : ℤ
  /-- Exponent of time (`s`, dimension `T`). -/
  time : ℤ
  /-- Exponent of thermodynamic temperature (`K`, dimension `Θ`). -/
  temp : ℤ
  /-- Exponent of amount of substance (`mol`, dimension `N`). -/
  amount : ℤ
  deriving DecidableEq, Repr

instance instZeroSIDim : Zero SIDim := ⟨⟨0, 0, 0, 0, 0⟩⟩

instance instAddSIDim : Add SIDim :=
  ⟨fun a b =>
    ⟨a.mass + b.mass, a.length + b.length, a.time + b.time, a.temp + b.temp,
      a.amount + b.amount⟩⟩

instance instNegSIDim : Neg SIDim :=
  ⟨fun a => ⟨-a.mass, -a.length, -a.time, -a.temp, -a.amount⟩⟩

instance instSubSIDim : Sub SIDim :=
  ⟨fun a b =>
    ⟨a.mass - b.mass, a.length - b.length, a.time - b.time, a.temp - b.temp,
      a.amount - b.amount⟩⟩

instance instNSMulSIDim : SMul ℕ SIDim :=
  ⟨fun n a =>
    ⟨(n : ℤ) * a.mass, (n : ℤ) * a.length, (n : ℤ) * a.time, (n : ℤ) * a.temp,
      (n : ℤ) * a.amount⟩⟩

instance instZSMulSIDim : SMul ℤ SIDim :=
  ⟨fun z a =>
    ⟨z * a.mass, z * a.length, z * a.time, z * a.temp, z * a.amount⟩⟩

@[simp] theorem zero_mass : (0 : SIDim).mass = 0 := rfl
@[simp] theorem zero_length : (0 : SIDim).length = 0 := rfl
@[simp] theorem zero_time : (0 : SIDim).time = 0 := rfl
@[simp] theorem zero_temp : (0 : SIDim).temp = 0 := rfl
@[simp] theorem zero_amount : (0 : SIDim).amount = 0 := rfl

@[simp] theorem add_mass (a b : SIDim) : (a + b).mass = a.mass + b.mass := rfl
@[simp] theorem add_length (a b : SIDim) : (a + b).length = a.length + b.length := rfl
@[simp] theorem add_time (a b : SIDim) : (a + b).time = a.time + b.time := rfl
@[simp] theorem add_temp (a b : SIDim) : (a + b).temp = a.temp + b.temp := rfl
@[simp] theorem add_amount (a b : SIDim) : (a + b).amount = a.amount + b.amount := rfl

@[simp] theorem neg_mass (a : SIDim) : (-a).mass = -a.mass := rfl
@[simp] theorem neg_length (a : SIDim) : (-a).length = -a.length := rfl
@[simp] theorem neg_time (a : SIDim) : (-a).time = -a.time := rfl
@[simp] theorem neg_temp (a : SIDim) : (-a).temp = -a.temp := rfl
@[simp] theorem neg_amount (a : SIDim) : (-a).amount = -a.amount := rfl

@[simp] theorem sub_mass (a b : SIDim) : (a - b).mass = a.mass - b.mass := rfl
@[simp] theorem sub_length (a b : SIDim) : (a - b).length = a.length - b.length := rfl
@[simp] theorem sub_time (a b : SIDim) : (a - b).time = a.time - b.time := rfl
@[simp] theorem sub_temp (a b : SIDim) : (a - b).temp = a.temp - b.temp := rfl
@[simp] theorem sub_amount (a b : SIDim) : (a - b).amount = a.amount - b.amount := rfl

@[simp] theorem nsmul_mass (n : ℕ) (a : SIDim) : (n • a).mass = (n : ℤ) * a.mass := rfl
@[simp] theorem nsmul_length (n : ℕ) (a : SIDim) : (n • a).length = (n : ℤ) * a.length := rfl
@[simp] theorem nsmul_time (n : ℕ) (a : SIDim) : (n • a).time = (n : ℤ) * a.time := rfl
@[simp] theorem nsmul_temp (n : ℕ) (a : SIDim) : (n • a).temp = (n : ℤ) * a.temp := rfl
@[simp] theorem nsmul_amount (n : ℕ) (a : SIDim) : (n • a).amount = (n : ℤ) * a.amount := rfl

@[simp] theorem zsmul_mass (z : ℤ) (a : SIDim) : (z • a).mass = z * a.mass := rfl
@[simp] theorem zsmul_length (z : ℤ) (a : SIDim) : (z • a).length = z * a.length := rfl
@[simp] theorem zsmul_time (z : ℤ) (a : SIDim) : (z • a).time = z * a.time := rfl
@[simp] theorem zsmul_temp (z : ℤ) (a : SIDim) : (z • a).temp = z * a.temp := rfl
@[simp] theorem zsmul_amount (z : ℤ) (a : SIDim) : (z • a).amount = z * a.amount := rfl

instance instAddCommGroupSIDim : AddCommGroup SIDim where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> simp
  nsmul_succ n a := by ext <;> simp [add_mul]
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> simp
  zsmul_succ' n a := by ext <;> simp [add_mul]
  zsmul_neg' n a := by ext <;> simp [Int.negSucc_eq, add_mul]
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance instModuleIntSIDim : Module ℤ SIDim where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [mul_add]
  add_smul r s a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

/-! ### SI Base and Derived Dimensions -/

/-- SI base dimension of mass (`kg`, `M`). -/
def dimMass : SIDim := ⟨1, 0, 0, 0, 0⟩

/-- SI base dimension of length (`m`, `L`). -/
def dimLength : SIDim := ⟨0, 1, 0, 0, 0⟩

/-- SI base dimension of time (`s`, `T`). -/
def dimTime : SIDim := ⟨0, 0, 1, 0, 0⟩

/-- SI base dimension of thermodynamic temperature (`K`, `Θ`). -/
def dimTemp : SIDim := ⟨0, 0, 0, 1, 0⟩

/-- SI base dimension of amount of substance (`mol`, `N`). -/
def dimAmount : SIDim := ⟨0, 0, 0, 0, 1⟩

/-- Dimensional shift induced by differentiation with respect to time: `[dX/dt] = [X] - [s]`. -/
def timeDerivDim (d : SIDim) : SIDim := d - dimTime

/-- Second time differentiation subtracts `2 • dimTime`. -/
theorem timeDerivDim_two (d : SIDim) :
    timeDerivDim (timeDerivDim d) = d - (2 : ℤ) • dimTime := by
  simp only [timeDerivDim, two_zsmul, sub_sub]

/-- Derived SI dimension of force (`N = kg m s⁻²`). -/
def dimForce : SIDim := dimMass + dimLength - (2 : ℤ) • dimTime

/-- Derived SI dimension of energy (`J = kg m² s⁻²`). -/
def dimEnergy : SIDim := dimMass + (2 : ℤ) • dimLength - (2 : ℤ) • dimTime

/-- Derived SI dimension of power (`W = J s⁻¹ = kg m² s⁻³`). -/
def dimPower : SIDim := dimEnergy - dimTime

/-- Derived SI dimension of pressure (`Pa = J m⁻³ = N m⁻²`). -/
def dimPressure : SIDim := dimEnergy - (3 : ℤ) • dimLength

/-- Derived SI dimension of molar potential / affinity (`J mol⁻¹`). -/
def dimMolarPotential : SIDim := dimEnergy - dimAmount

/-! ### Appendix A: Dimensional Analysis of the First Law -/

/-- Dimension of thermodynamic entropy (`[S] = J K⁻¹`). -/
def dimEntropy : SIDim := dimEnergy - dimTemp

/-- Dimension of volume (`[V] = m³`). -/
def dimVolume : SIDim := (3 : ℤ) • dimLength

/-- Dimension of chemical potential (`[μ] = J mol⁻¹`). -/
def dimChemPot : SIDim := dimEnergy - dimAmount

/-- Dimension of amount of substance (`[N] = mol`). -/
def dimAmountNumber : SIDim := dimAmount

/-- Equivalence `[p] = Pa = J m⁻³ = N m⁻²`. -/
theorem dimPressure_eq_force_per_area :
    dimPressure = dimForce - (2 : ℤ) • dimLength := by
  ext <;> simp [dimPressure, dimForce, dimEnergy, dimMass, dimLength, dimTime]

/-- Expansion of power in SI base units: `[W] = J s⁻¹ = kg m² s⁻³`. -/
theorem dimPower_si_base :
    dimPower = dimMass + (2 : ℤ) • dimLength - (3 : ℤ) • dimTime := by
  ext <;> simp [dimPower, dimEnergy, dimMass, dimLength, dimTime]

/-- Internal-energy rate dimension: `[U̇] = [dU]/[dt] = J s⁻¹ = W`. -/
theorem dim_U_dot : timeDerivDim dimEnergy = dimPower := rfl

/-- Entropy-rate power term dimension: `[T Ṡ] = K (J K⁻¹ s⁻¹) = J s⁻¹ = W`. -/
theorem dim_T_S_dot : dimTemp + timeDerivDim dimEntropy = dimPower := by
  ext <;> simp [dimTemp, timeDerivDim, dimEntropy, dimPower, dimEnergy, dimTime]

/-- Pressure--volume power term dimension: `[p V̇] = (J m⁻³)(m³ s⁻¹) = J s⁻¹ = W`. -/
theorem dim_p_V_dot : dimPressure + timeDerivDim dimVolume = dimPower := by
  ext <;> simp [dimPressure, timeDerivDim, dimVolume, dimPower, dimEnergy, dimLength, dimTime]

/-- Particle-transfer power term dimension: `[μ Ṅ] = (J mol⁻¹)(mol s⁻¹) = J s⁻¹ = W`. -/
theorem dim_mu_N_dot : dimChemPot + timeDerivDim dimAmountNumber = dimPower := by
  ext <;> simp [dimChemPot, timeDerivDim, dimAmountNumber, dimPower, dimEnergy, dimAmount, dimTime]

/-- Dimensional homogeneity of all four terms in the time-dependent first law:
`[U̇] = [T Ṡ] = [p V̇] = [μ Ṅ] = W`. -/
theorem first_law_terms_dim_homogeneous :
    timeDerivDim dimEnergy = dimPower ∧
      dimTemp + timeDerivDim dimEntropy = dimPower ∧
      dimPressure + timeDerivDim dimVolume = dimPower ∧
      dimChemPot + timeDerivDim dimAmountNumber = dimPower :=
  ⟨dim_U_dot, dim_T_S_dot, dim_p_V_dot, dim_mu_N_dot⟩

/-! ### Appendix B: Dimensional Consistency of the Generalized Thermodynamic Equation -/

/-- Dimension of the generalized transfer coordinate (`[φ] = mol`). -/
def dimPhi : SIDim := dimAmount

/-- Dimension of the generalized transfer rate (`[φ̇] = mol s⁻¹`). -/
def dimPhiDot : SIDim := timeDerivDim dimPhi

/-- Dimension of the second time derivative of the transfer coordinate (`[φ̈] = mol s⁻²`). -/
def dimPhiDDot : SIDim := timeDerivDim dimPhiDot

/-- Dimensional ratio `[U̇]/[φ̇] = [U]/[φ] = J mol⁻¹`. -/
theorem dim_U_dot_sub_phi_dot :
    timeDerivDim dimEnergy - dimPhiDot = dimEnergy - dimPhi ∧
      dimEnergy - dimPhi = dimMolarPotential := by
  refine ⟨?_, rfl⟩
  ext <;> simp [timeDerivDim, dimPhiDot, dimPhi, dimEnergy, dimAmount, dimTime]

/-- Dimension of the nonequilibrium entropy coefficient (`[α] = J s² K⁻¹ mol⁻²`). -/
def dimAlpha : SIDim :=
  dimEnergy + (2 : ℤ) • dimTime - dimTemp - (2 : ℤ) • dimAmount

/-- Consistency of `[α]` with `S_eq - S = (α / 2) φ̇²`: `[S_eq - S] - 2 [φ̇] = [α]`. -/
theorem dimAlpha_from_entropy_flux :
    dimEntropy - (2 : ℤ) • dimPhiDot = dimAlpha := by
  ext <;> simp [dimEntropy, dimPhiDot, timeDerivDim, dimPhi, dimAlpha,
    dimEnergy, dimTime, dimTemp, dimAmount]

/-- Dimension of the thermodynamic inertial coefficient `M = α T` (`[M] = [α][T]`). -/
def dimThermoM : SIDim := dimAlpha + dimTemp

/-- Explicit SI dimension of `M`: `[M] = J s² mol⁻²`. -/
theorem dimThermoM_eq :
    dimThermoM = dimEnergy + (2 : ℤ) • dimTime - (2 : ℤ) • dimAmount := by
  ext <;> simp [dimThermoM, dimAlpha, dimTemp, dimEnergy, dimTime, dimAmount]

/-- Dimension of the volume--matter conversion coefficient (`[λ] = [V - V₀]/[φ] = m³ mol⁻¹`). -/
def dimLambda : SIDim := dimVolume - dimPhi

/-- Dimension of the volumetric stiffness (`[κ_V] = [p]/[V] = J m⁻⁶`). -/
def dimKappaV : SIDim := dimPressure - dimVolume

/-- Dimension of the thermodynamic restoring coefficient `K = κ_V λ²` (`[K] = [κ_V] + 2 [λ]`). -/
def dimThermoK : SIDim := dimKappaV + (2 : ℤ) • dimLambda

/-- Explicit SI dimension of `K`: `[K] = J mol⁻²`. -/
theorem dimThermoK_eq :
    dimThermoK = dimEnergy - (2 : ℤ) • dimAmount := by
  ext <;> simp [dimThermoK, dimKappaV, dimLambda, dimPressure, dimVolume, dimPhi,
    dimEnergy, dimLength, dimAmount] <;> abel

/-- Dimension of the thermodynamic resistance coefficient (`[R] = J s mol⁻²`). -/
def dimThermoR : SIDim := dimEnergy + dimTime - (2 : ℤ) • dimAmount

/-- Explicit SI dimension of `R`: `[R] = J s mol⁻²`. -/
theorem dimThermoR_eq :
    dimThermoR = dimEnergy + dimTime - (2 : ℤ) • dimAmount := rfl

/-- Dimensional hierarchy `[M] : [R] : [K] ~ s² : s : 1` apart from the common factor
`J mol⁻²`. -/
theorem mrk_dimensional_hierarchy :
    dimThermoM - dimThermoK = (2 : ℤ) • dimTime ∧
      dimThermoR - dimThermoK = dimTime := by
  constructor
  · ext <;> simp [dimThermoM_eq, dimThermoK_eq, dimEnergy, dimTime, dimAmount]
  · ext <;> simp [dimThermoR_eq, dimThermoK_eq, dimEnergy, dimTime, dimAmount]

/-- Linear-response dimensional consistency: `[R φ̇] = J mol⁻¹ = [Δμ]`. -/
theorem dim_R_phiDot_eq_chemPot : dimThermoR + dimPhiDot = dimChemPot := by
  ext <;> simp [dimThermoR, dimPhiDot, timeDerivDim, dimPhi, dimChemPot,
    dimEnergy, dimTime, dimAmount]; abel

/-- Power-level dimensional homogeneity:
`[M φ̇ φ̈] = [R φ̇²] = [K φ φ̇] = [A φ̇] = [U̇] = W = J s⁻¹`. -/
theorem power_level_terms_dimPower :
    dimThermoM + dimPhiDot + dimPhiDDot = dimPower ∧
      dimThermoR + (2 : ℤ) • dimPhiDot = dimPower ∧
      dimThermoK + dimPhi + dimPhiDot = dimPower ∧
      dimMolarPotential + dimPhiDot = dimPower := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> simp [dimThermoM_eq, dimPhiDot, dimPhiDDot, timeDerivDim, dimPhi,
      dimPower, dimEnergy, dimTime, dimAmount] <;> abel
  · ext <;> simp [dimThermoR_eq, dimPhiDot, timeDerivDim, dimPhi,
      dimPower, dimEnergy, dimTime, dimAmount]; abel
  · ext <;> simp [dimThermoK_eq, dimPhi, dimPhiDot, timeDerivDim,
      dimPower, dimEnergy, dimMass, dimLength, dimTime, dimAmount]
  · ext <;> simp [dimMolarPotential, dimPhiDot, timeDerivDim, dimPhi,
      dimPower, dimEnergy, dimTime, dimAmount]

/-- Generalized-force-level dimensional homogeneity:
`[M φ̈] = [R φ̇] = [K φ] = [A(t)] = J mol⁻¹`. -/
theorem force_level_terms_dimMolarPotential :
    dimThermoM + dimPhiDDot = dimMolarPotential ∧
      dimThermoR + dimPhiDot = dimMolarPotential ∧
      dimThermoK + dimPhi = dimMolarPotential := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp [dimThermoM_eq, dimPhiDDot, dimPhiDot, timeDerivDim, dimPhi,
      dimMolarPotential, dimEnergy, dimTime, dimAmount] <;> abel
  · ext <;> simp [dimThermoR_eq, dimPhiDot, timeDerivDim, dimPhi,
      dimMolarPotential, dimEnergy, dimTime, dimAmount]; abel
  · ext <;> simp [dimThermoK_eq, dimPhi, dimMolarPotential, dimEnergy, dimAmount]; abel

end Papers.arxiv_2609_07810

end
