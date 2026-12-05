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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2604_11856.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Molecular Rovibronic Spectra, Hönl–London Factors, and B-B Emission (`arXiv:2604.11856v1`)

Formalizes the diatomic molecular bound–bound emission model, rovibronic term energies across
Hund's coupling cases `(a)`, `(b)`, and `(a → b)`, and Hönl–London rotational line-strength
factors from Section 2.2.2 of RAPRAL (`arXiv:2604.11856v1`):

1. **Molecular bound–bound emission and Einstein `A` coefficients**: `molecularBBEmissivity`,
   `molecularEinsteinA`, `rePrime`, and `molecularEinsteinACombined`, with equivalence and
   positivity theorems.
2. **Rovibronic term energies in Hund's cases `(a)` and `(b)`**: `vibrationalEnergy`,
   `effectiveRotB`, `effectiveRotD`, `rovibronicEnergy`, `rotationalEnergyCaseA`,
   `rotationalEnergyCaseB`, zero-spin reduction, and `(2J + 1)`-weighted multiplet sums.
3. **Intermediate Hund's case `(a → b)` doublet and triplet rotational energies**:
   `spinOrbitCouplingY`, `rotationalEnergyCaseABDoublet`, `tripletCouplingZ1`,
   `tripletCouplingZ2`, `rotationalEnergyCaseABTriplet`, radicand positivity, and spin-multiplet
   sum identities.
4. **Hönl–London factors for Hund's cases `(a)` and `(b)`**: `HundCaseATransition`,
   `honlLondonCaseA`, `honlLondonCaseB`, `Λ_u = 0` parallel reduction, nonnegativity on
   physical quantum numbers, and `P + Q + R` branch sum rules.
5. **Hönl–London factors for doublet `^2Σ ↔ ^2Π` transitions in case `(a → b)`**:
   `rotationalCouplingRadicand`, `rotationalCouplingU`, `honlLondonDoubletByEpsilon`,
   `doubletBranchParams`, `honlLondonCaseABDoublet`, discriminant identities, nonnegativity
   across all 12 branches and both directions, satellite vanishing at `Y_u = 0`, and the
   12-branch sum rule `∑ b, S_b = 2 * (2 * J_u + 1)`.

## Main declarations

* `Papers.arxiv_2604_11856.molecularBBEmissivity`, `molecularEinsteinA`, `rePrime`,
  `molecularEinsteinACombined`, `molecularEinsteinACombined_eq_molecularEinsteinA`.
* `Papers.arxiv_2604_11856.vibrationalEnergy`, `effectiveRotB`, `effectiveRotD`,
  `rovibronicEnergy`, `rotationalEnergyCaseA`, `rotationalEnergyCaseB`,
  `rotationalEnergyCaseB_zero_spin`.
* `Papers.arxiv_2604_11856.spinOrbitCouplingY`, `rotationalEnergyCaseABDoublet`,
  `tripletCouplingZ1`, `tripletCouplingZ2`, `rotationalEnergyCaseABTriplet`,
  `rotationalEnergyCaseABDoublet_doublet_sum`, `rotationalEnergyCaseABTriplet_triplet_sum`.
* `Papers.arxiv_2604_11856.HundCaseATransition`, `honlLondonCaseA`,
  `sum_honlLondonCaseA_eq`, `honlLondonCaseB`, `sum_honlLondonCaseB_eq`.
* `Papers.arxiv_2604_11856.rotationalCouplingRadicand`, `rotationalCouplingU`,
  `honlLondonDoubletByEpsilon`, `doubletBranchParams`, `honlLondonCaseABDoublet`,
  `rotationalCouplingRadicand_pos`, `honlLondonCaseABDoublet_nonneg`,
  `sum_honlLondonCaseABDoublet_eq`.

## Source correspondence

* Section 2.2.2, Eqs. (45)–(47): `molecularBBEmissivity`, `molecularEinsteinA`, `rePrime`,
  `molecularEinsteinACombined`.
* Section 2.2.2, Eqs. (48)–(50): `vibrationalEnergy`, `effectiveRotB`, `effectiveRotD`,
  `rovibronicEnergy`, `rotationalEnergyCaseA`, `rotationalEnergyCaseB`.
* Section 2.2.2, Eqs. (51)–(52): `spinOrbitCouplingY`, `rotationalEnergyCaseABDoublet`,
  `tripletCouplingZ1`, `tripletCouplingZ2`, `rotationalEnergyCaseABTriplet`.
* Section 2.2.2, Table 4 & Table 5: `HundCaseATransition`, `honlLondonCaseA`,
  `honlLondonCaseB`.
* Section 2.2.2, Eq. (53), Tables 6–7: `rotationalCouplingRadicand`, `rotationalCouplingU`,
  `honlLondonDoubletByEpsilon`, `doubletBranchParams`, `honlLondonCaseABDoublet`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2604_11856

/-! ### Molecular Bound–Bound Spontaneous Emission and Einstein A Coefficients -/

/-- Spontaneous bound–bound emission coefficient `j_λ^{b-b}` (in `W/cm^3/sr/μm`) for a
diatomic molecular transition with upper-state number density `nUpper` (`cm^-3`), Einstein
transition probability `einsteinA` (`s^-1`), central wavelength `wavelength` (`nm`), and
wavelength-space lineshape `phiLambda` (`μm^-1`). -/
noncomputable def molecularBBEmissivity (C : RadiationConstants)
    (nUpper einsteinA wavelength phiLambda : ℝ) : ℝ :=
  (C.h * C.c / (4 * Real.pi)) * (nUpper * einsteinA / (wavelength * 1e-7)) * phiLambda

/-- Definitional unfolding of `molecularBBEmissivity`. -/
lemma molecularBBEmissivity_def (C : RadiationConstants)
    (nUpper einsteinA wavelength phiLambda : ℝ) :
    molecularBBEmissivity C nUpper einsteinA wavelength phiLambda =
      (C.h * C.c / (4 * Real.pi)) * (nUpper * einsteinA / (wavelength * 1e-7)) * phiLambda :=
  rfl

/-- Evaluation rule for `molecularBBEmissivity`. -/
@[simp, grind =]
lemma molecularBBEmissivity_apply (C : RadiationConstants)
    (nUpper einsteinA wavelength phiLambda : ℝ) :
    molecularBBEmissivity C nUpper einsteinA wavelength phiLambda =
      (C.h * C.c / (4 * Real.pi)) * (nUpper * einsteinA / (wavelength * 1e-7)) * phiLambda :=
  rfl

/-- Strict positivity of `molecularBBEmissivity` for positive physical constants, upper-state
number density, Einstein coefficient, wavelength, and lineshape value. -/
theorem molecularBBEmissivity_pos {C : RadiationConstants} (hC : C.IsPositive)
    {nUpper einsteinA wavelength phiLambda : ℝ}
    (hn : 0 < nUpper) (hA : 0 < einsteinA) (hlam : 0 < wavelength)
    (hphi : 0 < phiLambda) :
    0 < molecularBBEmissivity C nUpper einsteinA wavelength phiLambda := by
  rw [molecularBBEmissivity_apply]
  obtain ⟨hh, hc, _, _, _, _, _⟩ := hC
  positivity

/-- Nonnegativity of `molecularBBEmissivity` for nonnegative density, Einstein coefficient, and
lineshape value at positive wavelength. -/
theorem molecularBBEmissivity_nonneg {C : RadiationConstants} (hC : C.IsPositive)
    {nUpper einsteinA wavelength phiLambda : ℝ}
    (hn : 0 ≤ nUpper) (hA : 0 ≤ einsteinA) (hlam : 0 < wavelength)
    (hphi : 0 ≤ phiLambda) :
    0 ≤ molecularBBEmissivity C nUpper einsteinA wavelength phiLambda := by
  rw [molecularBBEmissivity_apply]
  obtain ⟨hh, hc, _, _, _, _, _⟩ := hC
  positivity

/-- Molecular Einstein spontaneous emission probability `A_{ul}^M` (in `s^-1`) expressed in
terms of central wavelength `wavelength` (`nm`), electronic transition moment `re`,
Franck–Condon factor `fcf`, Hönl–London factor `honlLondon`, and upper rotational quantum
number `jUpper`. -/
noncomputable def molecularEinsteinA (C : RadiationConstants)
    (wavelength re fcf honlLondon jUpper : ℝ) : ℝ :=
  (64 * Real.pi ^ 4 * 1e-7 / (3 * C.h * (wavelength * 1e-7) ^ 3)) *
    (C.eCharge * C.a0 * re) ^ 2 * fcf * (honlLondon / (2 * jUpper + 1))

/-- Definitional unfolding of `molecularEinsteinA`. -/
lemma molecularEinsteinA_def (C : RadiationConstants)
    (wavelength re fcf honlLondon jUpper : ℝ) :
    molecularEinsteinA C wavelength re fcf honlLondon jUpper =
      (64 * Real.pi ^ 4 * 1e-7 / (3 * C.h * (wavelength * 1e-7) ^ 3)) *
        (C.eCharge * C.a0 * re) ^ 2 * fcf * (honlLondon / (2 * jUpper + 1)) :=
  rfl

/-- Evaluation rule for `molecularEinsteinA`. -/
@[simp, grind =]
lemma molecularEinsteinA_apply (C : RadiationConstants)
    (wavelength re fcf honlLondon jUpper : ℝ) :
    molecularEinsteinA C wavelength re fcf honlLondon jUpper =
      (64 * Real.pi ^ 4 * 1e-7 / (3 * C.h * (wavelength * 1e-7) ^ 3)) *
        (C.eCharge * C.a0 * re) ^ 2 * fcf * (honlLondon / (2 * jUpper + 1)) :=
  rfl

/-- Strict positivity of `molecularEinsteinA` for positive physical constants, wavelength,
nonzero electronic transition moment, positive Franck–Condon and Hönl–London factors, and
`-1 / 2 < jUpper`. -/
theorem molecularEinsteinA_pos {C : RadiationConstants} (hC : C.IsPositive)
    {wavelength re fcf honlLondon jUpper : ℝ}
    (hlam : 0 < wavelength) (hre : re ≠ 0) (hfcf : 0 < fcf)
    (hS : 0 < honlLondon) (hj : -1 / 2 < jUpper) :
    0 < molecularEinsteinA C wavelength re fcf honlLondon jUpper := by
  rw [molecularEinsteinA_apply]
  obtain ⟨hh, _, _, _, he, ha0, _⟩ := hC
  have h2j : 0 < 2 * jUpper + 1 := by linarith
  have hdip : 0 < (C.eCharge * C.a0 * re) ^ 2 := sq_pos_of_ne_zero (by positivity)
  positivity

/-- Nonnegativity of `molecularEinsteinA` for nonnegative Franck–Condon and Hönl–London
factors at positive wavelength and `-1 / 2 < jUpper`. -/
theorem molecularEinsteinA_nonneg {C : RadiationConstants} (hC : C.IsPositive)
    {wavelength re fcf honlLondon jUpper : ℝ}
    (hlam : 0 < wavelength) (hfcf : 0 ≤ fcf)
    (hS : 0 ≤ honlLondon) (hj : -1 / 2 < jUpper) :
    0 ≤ molecularEinsteinA C wavelength re fcf honlLondon jUpper := by
  rw [molecularEinsteinA_apply]
  obtain ⟨hh, _, _, _, _, _, _⟩ := hC
  have h2j : 0 < 2 * jUpper + 1 := by linarith
  positivity

/-- Combined electronic–vibrational transition moment `Re' = sqrt(Re^2 * F_{V_u V_l})`. -/
noncomputable def rePrime (re fcf : ℝ) : ℝ :=
  Real.sqrt (re ^ 2 * fcf)

/-- Definitional unfolding of `rePrime`. -/
lemma rePrime_def (re fcf : ℝ) : rePrime re fcf = Real.sqrt (re ^ 2 * fcf) := rfl

/-- Evaluation rule for `rePrime`. -/
@[simp, grind =]
lemma rePrime_apply (re fcf : ℝ) : rePrime re fcf = Real.sqrt (re ^ 2 * fcf) := rfl

/-- Nonnegativity of `rePrime` for all real parameters. -/
theorem rePrime_nonneg (re fcf : ℝ) : 0 ≤ rePrime re fcf := by
  rw [rePrime_apply]
  exact Real.sqrt_nonneg _

/-- Strict positivity of `rePrime` for nonzero electronic transition moment `re` and strictly
positive Franck–Condon factor `fcf`. -/
theorem rePrime_pos {re fcf : ℝ} (hre : re ≠ 0) (hfcf : 0 < fcf) :
    0 < rePrime re fcf := by
  rw [rePrime_apply, Real.sqrt_pos]
  exact mul_pos (sq_pos_of_ne_zero hre) hfcf

/-- Squaring `rePrime re fcf` recovers `re ^ 2 * fcf` whenever `0 ≤ fcf`. -/
theorem rePrime_sq {re fcf : ℝ} (hfcf : 0 ≤ fcf) :
    rePrime re fcf ^ 2 = re ^ 2 * fcf := by
  rw [rePrime_apply]
  exact Real.sq_sqrt (mul_nonneg (sq_nonneg re) hfcf)

/-- Molecular Einstein spontaneous emission coefficient `A_{ul}^M` written in terms of the
combined vibronic transition moment `Re'`. -/
noncomputable def molecularEinsteinACombined (C : RadiationConstants)
    (wavelength rePrimeVal honlLondon jUpper : ℝ) : ℝ :=
  (64 * Real.pi ^ 4 * 1e-7 / (3 * C.h * (wavelength * 1e-7) ^ 3)) *
    (C.eCharge * C.a0 * rePrimeVal) ^ 2 * (honlLondon / (2 * jUpper + 1))

/-- Definitional unfolding of `molecularEinsteinACombined`. -/
lemma molecularEinsteinACombined_def (C : RadiationConstants)
    (wavelength rePrimeVal honlLondon jUpper : ℝ) :
    molecularEinsteinACombined C wavelength rePrimeVal honlLondon jUpper =
      (64 * Real.pi ^ 4 * 1e-7 / (3 * C.h * (wavelength * 1e-7) ^ 3)) *
        (C.eCharge * C.a0 * rePrimeVal) ^ 2 * (honlLondon / (2 * jUpper + 1)) :=
  rfl

/-- Evaluation rule for `molecularEinsteinACombined`. -/
@[simp, grind =]
lemma molecularEinsteinACombined_apply (C : RadiationConstants)
    (wavelength rePrimeVal honlLondon jUpper : ℝ) :
    molecularEinsteinACombined C wavelength rePrimeVal honlLondon jUpper =
      (64 * Real.pi ^ 4 * 1e-7 / (3 * C.h * (wavelength * 1e-7) ^ 3)) *
        (C.eCharge * C.a0 * rePrimeVal) ^ 2 * (honlLondon / (2 * jUpper + 1)) :=
  rfl

/-- Exact equivalence between the combined vibronic form `molecularEinsteinACombined` and
`molecularEinsteinA` for all nonnegative Franck–Condon factors `0 ≤ fcf`. -/
theorem molecularEinsteinACombined_eq_molecularEinsteinA (C : RadiationConstants)
    (wavelength re fcf honlLondon jUpper : ℝ) (hfcf : 0 ≤ fcf) :
    molecularEinsteinACombined C wavelength (rePrime re fcf) honlLondon jUpper =
      molecularEinsteinA C wavelength re fcf honlLondon jUpper := by
  rw [molecularEinsteinACombined_apply, molecularEinsteinA_apply]
  have hsq : (C.eCharge * C.a0 * rePrime re fcf) ^ 2 =
      (C.eCharge * C.a0 * re) ^ 2 * fcf := by
    rw [mul_pow, rePrime_sq hfcf]
    ring
  rw [hsq]
  ring

/-- Strict positivity of `molecularEinsteinACombined` for positive physical constants,
wavelength, nonzero `rePrimeVal`, positive Hönl–London factor, and `-1 / 2 < jUpper`. -/
theorem molecularEinsteinACombined_pos {C : RadiationConstants} (hC : C.IsPositive)
    {wavelength rePrimeVal honlLondon jUpper : ℝ}
    (hlam : 0 < wavelength) (hre : rePrimeVal ≠ 0)
    (hS : 0 < honlLondon) (hj : -1 / 2 < jUpper) :
    0 < molecularEinsteinACombined C wavelength rePrimeVal honlLondon jUpper := by
  rw [molecularEinsteinACombined_apply]
  obtain ⟨hh, _, _, _, he, ha0, _⟩ := hC
  have h2j : 0 < 2 * jUpper + 1 := by linarith
  have hdip : 0 < (C.eCharge * C.a0 * rePrimeVal) ^ 2 := sq_pos_of_ne_zero (by positivity)
  positivity

/-- Nonnegativity of `molecularEinsteinACombined` for nonnegative Hönl–London factor at
positive wavelength and `-1 / 2 < jUpper`. -/
theorem molecularEinsteinACombined_nonneg {C : RadiationConstants} (hC : C.IsPositive)
    {wavelength rePrimeVal honlLondon jUpper : ℝ}
    (hlam : 0 < wavelength) (hS : 0 ≤ honlLondon) (hj : -1 / 2 < jUpper) :
    0 ≤ molecularEinsteinACombined C wavelength rePrimeVal honlLondon jUpper := by
  rw [molecularEinsteinACombined_apply]
  obtain ⟨hh, _, _, _, _, _, _⟩ := hC
  have h2j : 0 < 2 * jUpper + 1 := by linarith
  positivity

/-! ### Rovibronic Term Energies and Hund's Cases (a) and (b) -/

/-- Dunham vibrational term energy `E_V` (in `cm^-1`) for vibrational quantum number `v`:
`ω_e * (v + 1/2) - ω_e x_e * (v + 1/2)^2 + ω_e y_e * (v + 1/2)^3`. -/
noncomputable def vibrationalEnergy (rc : RovibrationalConstants) (v : ℝ) : ℝ :=
  rc.omegaE * (v + 1 / 2) - rc.omegaEXe * (v + 1 / 2) ^ 2 +
    rc.omegaEYe * (v + 1 / 2) ^ 3

/-- Definitional unfolding of `vibrationalEnergy`. -/
lemma vibrationalEnergy_def (rc : RovibrationalConstants) (v : ℝ) :
    vibrationalEnergy rc v =
      rc.omegaE * (v + 1 / 2) - rc.omegaEXe * (v + 1 / 2) ^ 2 +
        rc.omegaEYe * (v + 1 / 2) ^ 3 :=
  rfl

/-- Evaluation rule for `vibrationalEnergy`. -/
@[simp, grind =]
lemma vibrationalEnergy_apply (rc : RovibrationalConstants) (v : ℝ) :
    vibrationalEnergy rc v =
      rc.omegaE * (v + 1 / 2) - rc.omegaEXe * (v + 1 / 2) ^ 2 +
        rc.omegaEYe * (v + 1 / 2) ^ 3 :=
  rfl

/-- Harmonic oscillator reduction of `vibrationalEnergy` when both anharmonicity constants
`ω_e x_e` and `ω_e y_e` vanish. -/
theorem vibrationalEnergy_harmonic (rc : RovibrationalConstants) (v : ℝ)
    (hx : rc.omegaEXe = 0) (hy : rc.omegaEYe = 0) :
    vibrationalEnergy rc v = rc.omegaE * (v + 1 / 2) := by
  rw [vibrationalEnergy_apply, hx, hy]
  ring

/-- Effective vibrational-state rotational constant `B_v = B_e - α_e * (v + 1/2)` (in `cm^-1`). -/
noncomputable def effectiveRotB (rc : RovibrationalConstants) (v : ℝ) : ℝ :=
  rc.bE - rc.alphaE * (v + 1 / 2)

/-- Definitional unfolding of `effectiveRotB`. -/
lemma effectiveRotB_def (rc : RovibrationalConstants) (v : ℝ) :
    effectiveRotB rc v = rc.bE - rc.alphaE * (v + 1 / 2) := rfl

/-- Evaluation rule for `effectiveRotB`. -/
@[simp, grind =]
lemma effectiveRotB_apply (rc : RovibrationalConstants) (v : ℝ) :
    effectiveRotB rc v = rc.bE - rc.alphaE * (v + 1 / 2) := rfl

/-- Effective vibrational-state centrifugal distortion constant
`D_v = D_e + β_e * (v + 1/2)` (in `cm^-1`). -/
noncomputable def effectiveRotD (rc : RovibrationalConstants) (v : ℝ) : ℝ :=
  rc.dE + rc.betaE * (v + 1 / 2)

/-- Definitional unfolding of `effectiveRotD`. -/
lemma effectiveRotD_def (rc : RovibrationalConstants) (v : ℝ) :
    effectiveRotD rc v = rc.dE + rc.betaE * (v + 1 / 2) := rfl

/-- Evaluation rule for `effectiveRotD`. -/
@[simp, grind =]
lemma effectiveRotD_apply (rc : RovibrationalConstants) (v : ℝ) :
    effectiveRotD rc v = rc.dE + rc.betaE * (v + 1 / 2) := rfl

/-- Total rovibronic term energy `E_{i,V,J} = E_i + E_V + E_J` (in `cm^-1`). -/
noncomputable def rovibronicEnergy (eElec : ℝ) (rc : RovibrationalConstants)
    (v eRot : ℝ) : ℝ :=
  eElec + vibrationalEnergy rc v + eRot

/-- Definitional unfolding of `rovibronicEnergy`. -/
lemma rovibronicEnergy_def (eElec : ℝ) (rc : RovibrationalConstants) (v eRot : ℝ) :
    rovibronicEnergy eElec rc v eRot = eElec + vibrationalEnergy rc v + eRot := rfl

/-- Evaluation rule for `rovibronicEnergy`. -/
@[simp, grind =]
lemma rovibronicEnergy_apply (eElec : ℝ) (rc : RovibrationalConstants) (v eRot : ℝ) :
    rovibronicEnergy eElec rc v eRot = eElec + vibrationalEnergy rc v + eRot := rfl

/-- Rotational term energy `E_J^{(a)} = B_v * J * (J + 1) - D_v * J^2 * (J + 1)^2` (in `cm^-1`)
for a diatomic state in Hund's coupling case `(a)`. -/
noncomputable def rotationalEnergyCaseA (rc : RovibrationalConstants) (v j : ℝ) : ℝ :=
  effectiveRotB rc v * (j * (j + 1)) - effectiveRotD rc v * (j ^ 2 * (j + 1) ^ 2)

/-- Definitional unfolding of `rotationalEnergyCaseA`. -/
lemma rotationalEnergyCaseA_def (rc : RovibrationalConstants) (v j : ℝ) :
    rotationalEnergyCaseA rc v j =
      effectiveRotB rc v * (j * (j + 1)) - effectiveRotD rc v * (j ^ 2 * (j + 1) ^ 2) :=
  rfl

/-- Evaluation rule for `rotationalEnergyCaseA`. -/
@[simp, grind =]
lemma rotationalEnergyCaseA_apply (rc : RovibrationalConstants) (v j : ℝ) :
    rotationalEnergyCaseA rc v j =
      effectiveRotB rc v * (j * (j + 1)) - effectiveRotD rc v * (j ^ 2 * (j + 1) ^ 2) :=
  rfl

/-- Vanishing of `rotationalEnergyCaseA` at `J = 0`. -/
theorem rotationalEnergyCaseA_zero (rc : RovibrationalConstants) (v : ℝ) :
    rotationalEnergyCaseA rc v 0 = 0 := by
  rw [rotationalEnergyCaseA_apply]
  ring

/-- Rotational term energy `E_J^{(b)}` (in `cm^-1`) for a diatomic state in Hund's coupling
case `(b)`, with nuclear rotational angular momentum `N = J - S` and spin–rotation coupling
constant `γ`. -/
noncomputable def rotationalEnergyCaseB (rc : RovibrationalConstants)
    (v j spinS : ℝ) : ℝ :=
  effectiveRotB rc v * ((j - spinS) * (j - spinS + 1)) -
    effectiveRotD rc v * ((j - spinS) ^ 2 * (j - spinS + 1) ^ 2) +
    spinS * rc.spinRotationGamma * (j - spinS + 1 / 2 - spinS)

/-- Definitional unfolding of `rotationalEnergyCaseB`. -/
lemma rotationalEnergyCaseB_def (rc : RovibrationalConstants) (v j spinS : ℝ) :
    rotationalEnergyCaseB rc v j spinS =
      effectiveRotB rc v * ((j - spinS) * (j - spinS + 1)) -
        effectiveRotD rc v * ((j - spinS) ^ 2 * (j - spinS + 1) ^ 2) +
        spinS * rc.spinRotationGamma * (j - spinS + 1 / 2 - spinS) :=
  rfl

/-- Evaluation rule for `rotationalEnergyCaseB`. -/
@[simp, grind =]
lemma rotationalEnergyCaseB_apply (rc : RovibrationalConstants) (v j spinS : ℝ) :
    rotationalEnergyCaseB rc v j spinS =
      effectiveRotB rc v * ((j - spinS) * (j - spinS + 1)) -
        effectiveRotD rc v * ((j - spinS) ^ 2 * (j - spinS + 1) ^ 2) +
        spinS * rc.spinRotationGamma * (j - spinS + 1 / 2 - spinS) :=
  rfl

/-- Zero-spin reduction: for `S = 0`, Hund's case `(b)` rotational energy reduces identically to
Hund's case `(a)` rotational energy. -/
theorem rotationalEnergyCaseB_zero_spin (rc : RovibrationalConstants) (v j : ℝ) :
    rotationalEnergyCaseB rc v j 0 = rotationalEnergyCaseA rc v j := by
  rw [rotationalEnergyCaseB_apply, rotationalEnergyCaseA_apply]
  ring

/-- When spin–rotation coupling vanishes (`γ = 0`), Hund's case `(b)` rotational energy equals
the case `(a)` formula evaluated at `N = J - S`. -/
theorem rotationalEnergyCaseB_zero_gamma (rc : RovibrationalConstants) (v j spinS : ℝ)
    (hgamma : rc.spinRotationGamma = 0) :
    rotationalEnergyCaseB rc v j spinS = rotationalEnergyCaseA rc v (j - spinS) := by
  rw [rotationalEnergyCaseB_apply, rotationalEnergyCaseA_apply, hgamma]
  ring

/-- Statistical-weight `(2J + 1)`-weighted sum over a case `(b)` doublet multiplet (`J = N ± 1/2`,
`S = ±1/2`): the spin–rotation interaction cancels identically, leaving
`2 * (2N + 1) * E_N^{(a)}`. -/
theorem rotationalEnergyCaseB_doublet_weighted_sum (rc : RovibrationalConstants)
    (v n : ℝ) :
    (2 * (n - 1 / 2) + 1) * rotationalEnergyCaseB rc v (n - 1 / 2) (-1 / 2) +
        (2 * (n + 1 / 2) + 1) * rotationalEnergyCaseB rc v (n + 1 / 2) (1 / 2) =
      2 * (2 * n + 1) * rotationalEnergyCaseA rc v n := by
  rw [rotationalEnergyCaseB_apply, rotationalEnergyCaseB_apply, rotationalEnergyCaseA_apply]
  ring

/-- Statistical-weight `(2J + 1)`-weighted sum over a case `(b)` triplet multiplet
(`J = N - 1, N, N + 1` with `S = -1, 0, +1`): the spin–rotation interaction cancels identically,
leaving `3 * (2N + 1) * E_N^{(a)}`. -/
theorem rotationalEnergyCaseB_triplet_weighted_sum (rc : RovibrationalConstants)
    (v n : ℝ) :
    (2 * (n - 1) + 1) * rotationalEnergyCaseB rc v (n - 1) (-1) +
        (2 * n + 1) * rotationalEnergyCaseB rc v n 0 +
        (2 * (n + 1) + 1) * rotationalEnergyCaseB rc v (n + 1) 1 =
      3 * (2 * n + 1) * rotationalEnergyCaseA rc v n := by
  rw [rotationalEnergyCaseB_apply, rotationalEnergyCaseB_apply, rotationalEnergyCaseB_apply,
    rotationalEnergyCaseA_apply]
  ring

/-! ### Intermediate Hund's Case (a → b) Doublet and Triplet Rotational Energies -/

/-- Dimensionless spin–orbit coupling parameter `Y = A / B_v`. -/
noncomputable def spinOrbitCouplingY (spinOrbitA bV : ℝ) : ℝ := spinOrbitA / bV

/-- Definitional unfolding of `spinOrbitCouplingY`. -/
lemma spinOrbitCouplingY_def (spinOrbitA bV : ℝ) :
    spinOrbitCouplingY spinOrbitA bV = spinOrbitA / bV := rfl

/-- Evaluation rule for `spinOrbitCouplingY`. -/
@[simp, grind =]
lemma spinOrbitCouplingY_apply (spinOrbitA bV : ℝ) :
    spinOrbitCouplingY spinOrbitA bV = spinOrbitA / bV := rfl

/-- Intermediate Hund's case `(a → b)` rotational term energy `E_J^{(a→b),doublet}` (in `cm^-1`)
for doublet electronic states (`S = ±1/2`). -/
noncomputable def rotationalEnergyCaseABDoublet (rc : RovibrationalConstants)
    (v j lambda spinS : ℝ) : ℝ :=
  effectiveRotB rc v * ((j + 1 / 2) ^ 2 - lambda ^ 2 -
    spinS * Real.sqrt (4 * (j + 1 / 2) ^ 2 +
      spinOrbitCouplingY rc.spinOrbitA (effectiveRotB rc v) *
        (spinOrbitCouplingY rc.spinOrbitA (effectiveRotB rc v) - 4) * lambda ^ 2)) -
    effectiveRotD rc v * (j + 1 / 2 - spinS) ^ 4

/-- Definitional unfolding of `rotationalEnergyCaseABDoublet`. -/
lemma rotationalEnergyCaseABDoublet_def (rc : RovibrationalConstants)
    (v j lambda spinS : ℝ) :
    rotationalEnergyCaseABDoublet rc v j lambda spinS =
      effectiveRotB rc v * ((j + 1 / 2) ^ 2 - lambda ^ 2 -
        spinS * Real.sqrt (4 * (j + 1 / 2) ^ 2 +
          spinOrbitCouplingY rc.spinOrbitA (effectiveRotB rc v) *
            (spinOrbitCouplingY rc.spinOrbitA (effectiveRotB rc v) - 4) * lambda ^ 2)) -
        effectiveRotD rc v * (j + 1 / 2 - spinS) ^ 4 :=
  rfl

/-- Evaluation rule for `rotationalEnergyCaseABDoublet`. -/
@[simp, grind =]
lemma rotationalEnergyCaseABDoublet_apply (rc : RovibrationalConstants)
    (v j lambda spinS : ℝ) :
    rotationalEnergyCaseABDoublet rc v j lambda spinS =
      effectiveRotB rc v * ((j + 1 / 2) ^ 2 - lambda ^ 2 -
        spinS * Real.sqrt (4 * (j + 1 / 2) ^ 2 +
          spinOrbitCouplingY rc.spinOrbitA (effectiveRotB rc v) *
            (spinOrbitCouplingY rc.spinOrbitA (effectiveRotB rc v) - 4) * lambda ^ 2)) -
        effectiveRotD rc v * (j + 1 / 2 - spinS) ^ 4 :=
  rfl

private lemma doubletEnergyRadicand_eq (j lambda y : ℝ) :
    4 * (j + 1 / 2) ^ 2 + y * (y - 4) * lambda ^ 2 =
      lambda ^ 2 * (y - 2) ^ 2 + (2 * j + 1 - 2 * lambda) * (2 * j + 1 + 2 * lambda) := by
  ring

/-- Nonnegativity of the doublet spin-uncoupling radicand for all `0 ≤ Λ` and physical total
angular momentum `Λ - 1/2 ≤ J`. -/
theorem doubletEnergyRadicand_nonneg {j lambda y : ℝ}
    (hLam : 0 ≤ lambda) (hj : lambda - 1 / 2 ≤ j) :
    0 ≤ 4 * (j + 1 / 2) ^ 2 + y * (y - 4) * lambda ^ 2 := by
  rw [doubletEnergyRadicand_eq]
  have h1 : 0 ≤ 2 * j + 1 - 2 * lambda := by linarith
  have h2 : 0 ≤ 2 * j + 1 + 2 * lambda := by linarith
  positivity

/-- Nonnegativity of the doublet spin-uncoupling radicand for `^2Σ` states (`Λ = 0`) across
all real `J` and `Y`. -/
theorem doubletEnergyRadicand_sigma_nonneg (j y : ℝ) :
    0 ≤ 4 * (j + 1 / 2) ^ 2 + y * (y - 4) * 0 ^ 2 := by
  have hid : 4 * (j + 1 / 2) ^ 2 + y * (y - 4) * 0 ^ 2 = (2 * j + 1) ^ 2 := by ring
  rw [hid]
  positivity

/-- Nonnegativity of the doublet spin-uncoupling radicand for `^2Π` states (`Λ = 1`) for all
`1/2 ≤ J`. -/
theorem doubletEnergyRadicand_pi_nonneg {j y : ℝ} (hj : 1 / 2 ≤ j) :
    0 ≤ 4 * (j + 1 / 2) ^ 2 + y * (y - 4) * 1 ^ 2 :=
  doubletEnergyRadicand_nonneg zero_le_one (by linarith)

/-- Spin-multiplet sum identity for doublet states in intermediate Hund's case `(a → b)`:
summing `E_J^{(a→b),doublet}` over `S = -1/2` and `S = +1/2` cancels the square-root coupling
term identically. -/
theorem rotationalEnergyCaseABDoublet_doublet_sum (rc : RovibrationalConstants)
    (v j lambda : ℝ) :
    rotationalEnergyCaseABDoublet rc v j lambda (-1 / 2) +
        rotationalEnergyCaseABDoublet rc v j lambda (1 / 2) =
      2 * effectiveRotB rc v * ((j + 1 / 2) ^ 2 - lambda ^ 2) -
        effectiveRotD rc v * (j ^ 4 + (j + 1) ^ 4) := by
  rw [rotationalEnergyCaseABDoublet_apply, rotationalEnergyCaseABDoublet_apply]
  ring

/-- Auxiliary coupling invariant `Z_1 = Λ^2 * Y * (Y - 4) + 4/3 + 4 * J * (J + 1)` in Budó's
intermediate Hund's case `(a → b)` triplet energy formula. -/
noncomputable def tripletCouplingZ1 (j lambda y : ℝ) : ℝ :=
  lambda ^ 2 * y * (y - 4) + 4 / 3 + 4 * (j * (j + 1))

/-- Definitional unfolding of `tripletCouplingZ1`. -/
lemma tripletCouplingZ1_def (j lambda y : ℝ) :
    tripletCouplingZ1 j lambda y = lambda ^ 2 * y * (y - 4) + 4 / 3 + 4 * (j * (j + 1)) := rfl

/-- Evaluation rule for `tripletCouplingZ1`. -/
@[simp, grind =]
lemma tripletCouplingZ1_apply (j lambda y : ℝ) :
    tripletCouplingZ1 j lambda y = lambda ^ 2 * y * (y - 4) + 4 / 3 + 4 * (j * (j + 1)) := rfl

/-- Exact sum-of-squares decomposition of `tripletCouplingZ1`:
`Z_1 = Λ^2 * (Y - 2)^2 + 4 * (J * (J + 1) - Λ^2) + 4/3`. -/
theorem tripletCouplingZ1_eq (j lambda y : ℝ) :
    tripletCouplingZ1 j lambda y =
      lambda ^ 2 * (y - 2) ^ 2 + 4 * (j * (j + 1) - lambda ^ 2) + 4 / 3 := by
  rw [tripletCouplingZ1_apply]
  ring

/-- Strict positivity of `tripletCouplingZ1` whenever `Λ^2 ≤ J * (J + 1)`. -/
theorem tripletCouplingZ1_pos {j lambda y : ℝ} (h : lambda ^ 2 ≤ j * (j + 1)) :
    0 < tripletCouplingZ1 j lambda y := by
  rw [tripletCouplingZ1_eq]
  have hdiff : 0 ≤ j * (j + 1) - lambda ^ 2 := sub_nonneg.mpr h
  positivity

/-- Strict positivity of `tripletCouplingZ1` for `^3Σ` states (`Λ = 0`) across all real `J` and
`Y`. -/
theorem tripletCouplingZ1_sigma_pos (j y : ℝ) : 0 < tripletCouplingZ1 j 0 y := by
  have hid : tripletCouplingZ1 j 0 y = (2 * j + 1) ^ 2 + 1 / 3 := by
    rw [tripletCouplingZ1_apply]
    ring
  rw [hid]
  positivity

/-- Strict positivity of `tripletCouplingZ1` for `^3Π` states (`Λ = 1`) for all `1 ≤ J`. -/
theorem tripletCouplingZ1_pi_pos {j y : ℝ} (hj : 1 ≤ j) : 0 < tripletCouplingZ1 j 1 y :=
  tripletCouplingZ1_pos (by nlinarith)

/-- Auxiliary coupling ratio
`Z_2 = (Λ^2 * Y * (Y - 1) - 4/9 - 2 * J * (J + 1)) / (3 * Z_1)` in Budó's intermediate
Hund's case `(a → b)` triplet energy formula. -/
noncomputable def tripletCouplingZ2 (j lambda y : ℝ) : ℝ :=
  (lambda ^ 2 * y * (y - 1) - 4 / 9 - 2 * (j * (j + 1))) /
    (3 * tripletCouplingZ1 j lambda y)

/-- Definitional unfolding of `tripletCouplingZ2`. -/
lemma tripletCouplingZ2_def (j lambda y : ℝ) :
    tripletCouplingZ2 j lambda y =
      (lambda ^ 2 * y * (y - 1) - 4 / 9 - 2 * (j * (j + 1))) /
        (3 * tripletCouplingZ1 j lambda y) :=
  rfl

/-- Evaluation rule for `tripletCouplingZ2`. -/
@[simp, grind =]
lemma tripletCouplingZ2_apply (j lambda y : ℝ) :
    tripletCouplingZ2 j lambda y =
      (lambda ^ 2 * y * (y - 1) - 4 / 9 - 2 * (j * (j + 1))) /
        (3 * tripletCouplingZ1 j lambda y) :=
  rfl

/-- Intermediate Hund's case `(a → b)` rotational term energy `E_J^{(a→b),triplet}` (in `cm^-1`)
for triplet electronic states (`S ∈ {-1, 0, +1}`). -/
noncomputable def rotationalEnergyCaseABTriplet (rc : RovibrationalConstants)
    (v j lambda spinS : ℝ) : ℝ :=
  effectiveRotB rc v * (j * (j + 1) -
    spinS * Real.sqrt
      (tripletCouplingZ1 j lambda (spinOrbitCouplingY rc.spinOrbitA (effectiveRotB rc v))) +
    tripletCouplingZ2 j lambda (spinOrbitCouplingY rc.spinOrbitA (effectiveRotB rc v)) *
      (4 - 6 * |spinS|)) -
    effectiveRotD rc v * (j + 1 / 2 - spinS) ^ 4

/-- Definitional unfolding of `rotationalEnergyCaseABTriplet`. -/
lemma rotationalEnergyCaseABTriplet_def (rc : RovibrationalConstants)
    (v j lambda spinS : ℝ) :
    rotationalEnergyCaseABTriplet rc v j lambda spinS =
      effectiveRotB rc v * (j * (j + 1) -
        spinS * Real.sqrt
          (tripletCouplingZ1 j lambda (spinOrbitCouplingY rc.spinOrbitA (effectiveRotB rc v))) +
        tripletCouplingZ2 j lambda (spinOrbitCouplingY rc.spinOrbitA (effectiveRotB rc v)) *
          (4 - 6 * |spinS|)) -
        effectiveRotD rc v * (j + 1 / 2 - spinS) ^ 4 :=
  rfl

/-- Evaluation rule for `rotationalEnergyCaseABTriplet`. -/
@[simp, grind =]
lemma rotationalEnergyCaseABTriplet_apply (rc : RovibrationalConstants)
    (v j lambda spinS : ℝ) :
    rotationalEnergyCaseABTriplet rc v j lambda spinS =
      effectiveRotB rc v * (j * (j + 1) -
        spinS * Real.sqrt
          (tripletCouplingZ1 j lambda (spinOrbitCouplingY rc.spinOrbitA (effectiveRotB rc v))) +
        tripletCouplingZ2 j lambda (spinOrbitCouplingY rc.spinOrbitA (effectiveRotB rc v)) *
          (4 - 6 * |spinS|)) -
        effectiveRotD rc v * (j + 1 / 2 - spinS) ^ 4 :=
  rfl

/-- Spin-multiplet sum identity for triplet states in intermediate Hund's case `(a → b)`:
summing `E_J^{(a→b),triplet}` over `S = -1, 0, +1` cancels both the `Z_1^{1/2}` and `Z_2`
spin-orbit coupling terms identically. -/
theorem rotationalEnergyCaseABTriplet_triplet_sum (rc : RovibrationalConstants)
    (v j lambda : ℝ) :
    rotationalEnergyCaseABTriplet rc v j lambda (-1) +
        rotationalEnergyCaseABTriplet rc v j lambda 0 +
        rotationalEnergyCaseABTriplet rc v j lambda 1 =
      3 * effectiveRotB rc v * (j * (j + 1)) -
        effectiveRotD rc v * ((j + 3 / 2) ^ 4 + (j + 1 / 2) ^ 4 + (j - 1 / 2) ^ 4) := by
  rw [rotationalEnergyCaseABTriplet_apply, rotationalEnergyCaseABTriplet_apply,
    rotationalEnergyCaseABTriplet_apply]
  norm_num
  ring

/-! ### Hönl–London Factors for Hund's Cases (a) and (b) -/

/-- Electronic orbital angular momentum selection category for Hund's case `(a)` Hönl–London
line-strength factors (`Λ_u = Λ_l = 0`, `ΔΛ = 0`, `ΔΛ = +1`, `ΔΛ = -1`). -/
inductive HundCaseATransition where
  /-- `Σ - Σ` transition with `Λ_u = Λ_l = 0`. -/
  | sigmaSigma
  /-- Parallel transition with `ΔΛ = Λ_u - Λ_l = 0`. -/
  | deltaLambdaZero
  /-- Perpendicular transition with `ΔΛ = Λ_u - Λ_l = +1`. -/
  | deltaLambdaPlusOne
  /-- Perpendicular transition with `ΔΛ = Λ_u - Λ_l = -1`. -/
  | deltaLambdaMinusOne
  deriving DecidableEq, Repr

/-- Hönl–London rotational line-strength factor `S_{J_u J_l}` for Hund's coupling case `(a)`
as a function of transition type `t`, rotational branch `b`, upper rotational quantum number
`jU`, and upper electronic orbital angular momentum projection `lambdaU`. -/
noncomputable def honlLondonCaseA (t : HundCaseATransition)
    (b : RotationalBranch) (jU lambdaU : ℝ) : ℝ :=
  match t, b with
  | .sigmaSigma, .P => jU + 1
  | .sigmaSigma, .Q => 0
  | .sigmaSigma, .R => jU
  | .deltaLambdaZero, .P => (jU + 1 + lambdaU) * (jU + 1 - lambdaU) / (jU + 1)
  | .deltaLambdaZero, .Q => (2 * jU + 1) * lambdaU ^ 2 / (jU * (jU + 1))
  | .deltaLambdaZero, .R => (jU + lambdaU) * (jU - lambdaU) / jU
  | .deltaLambdaPlusOne, .P => (jU + 1 - lambdaU) * (jU + 2 - lambdaU) / (2 * (jU + 1))
  | .deltaLambdaPlusOne, .Q =>
      (jU + lambdaU) * (jU + 1 - lambdaU) * (2 * jU + 1) / (2 * jU * (jU + 1))
  | .deltaLambdaPlusOne, .R => (jU + lambdaU) * (jU - 1 + lambdaU) / (2 * jU)
  | .deltaLambdaMinusOne, .P => (jU + 1 + lambdaU) * (jU + 2 + lambdaU) / (2 * (jU + 1))
  | .deltaLambdaMinusOne, .Q =>
      (jU - lambdaU) * (jU + 1 + lambdaU) * (2 * jU + 1) / (2 * jU * (jU + 1))
  | .deltaLambdaMinusOne, .R => (jU - lambdaU) * (jU - 1 - lambdaU) / (2 * jU)

/-- Definitional unfolding of `honlLondonCaseA`. -/
lemma honlLondonCaseA_def (t : HundCaseATransition)
    (b : RotationalBranch) (jU lambdaU : ℝ) :
    honlLondonCaseA t b jU lambdaU =
      match t, b with
      | .sigmaSigma, .P => jU + 1
      | .sigmaSigma, .Q => 0
      | .sigmaSigma, .R => jU
      | .deltaLambdaZero, .P => (jU + 1 + lambdaU) * (jU + 1 - lambdaU) / (jU + 1)
      | .deltaLambdaZero, .Q => (2 * jU + 1) * lambdaU ^ 2 / (jU * (jU + 1))
      | .deltaLambdaZero, .R => (jU + lambdaU) * (jU - lambdaU) / jU
      | .deltaLambdaPlusOne, .P => (jU + 1 - lambdaU) * (jU + 2 - lambdaU) / (2 * (jU + 1))
      | .deltaLambdaPlusOne, .Q =>
          (jU + lambdaU) * (jU + 1 - lambdaU) * (2 * jU + 1) / (2 * jU * (jU + 1))
      | .deltaLambdaPlusOne, .R => (jU + lambdaU) * (jU - 1 + lambdaU) / (2 * jU)
      | .deltaLambdaMinusOne, .P => (jU + 1 + lambdaU) * (jU + 2 + lambdaU) / (2 * (jU + 1))
      | .deltaLambdaMinusOne, .Q =>
          (jU - lambdaU) * (jU + 1 + lambdaU) * (2 * jU + 1) / (2 * jU * (jU + 1))
      | .deltaLambdaMinusOne, .R => (jU - lambdaU) * (jU - 1 - lambdaU) / (2 * jU) :=
  rfl

@[simp, grind =] lemma honlLondonCaseA_sigmaSigma_P (jU lambdaU : ℝ) :
    honlLondonCaseA .sigmaSigma .P jU lambdaU = jU + 1 := rfl
@[simp, grind =] lemma honlLondonCaseA_sigmaSigma_Q (jU lambdaU : ℝ) :
    honlLondonCaseA .sigmaSigma .Q jU lambdaU = 0 := rfl
@[simp, grind =] lemma honlLondonCaseA_sigmaSigma_R (jU lambdaU : ℝ) :
    honlLondonCaseA .sigmaSigma .R jU lambdaU = jU := rfl

@[simp, grind =] lemma honlLondonCaseA_deltaLambdaZero_P (jU lambdaU : ℝ) :
    honlLondonCaseA .deltaLambdaZero .P jU lambdaU =
      (jU + 1 + lambdaU) * (jU + 1 - lambdaU) / (jU + 1) := rfl
@[simp, grind =] lemma honlLondonCaseA_deltaLambdaZero_Q (jU lambdaU : ℝ) :
    honlLondonCaseA .deltaLambdaZero .Q jU lambdaU =
      (2 * jU + 1) * lambdaU ^ 2 / (jU * (jU + 1)) := rfl
@[simp, grind =] lemma honlLondonCaseA_deltaLambdaZero_R (jU lambdaU : ℝ) :
    honlLondonCaseA .deltaLambdaZero .R jU lambdaU =
      (jU + lambdaU) * (jU - lambdaU) / jU := rfl

@[simp, grind =] lemma honlLondonCaseA_deltaLambdaPlusOne_P (jU lambdaU : ℝ) :
    honlLondonCaseA .deltaLambdaPlusOne .P jU lambdaU =
      (jU + 1 - lambdaU) * (jU + 2 - lambdaU) / (2 * (jU + 1)) := rfl
@[simp, grind =] lemma honlLondonCaseA_deltaLambdaPlusOne_Q (jU lambdaU : ℝ) :
    honlLondonCaseA .deltaLambdaPlusOne .Q jU lambdaU =
      (jU + lambdaU) * (jU + 1 - lambdaU) * (2 * jU + 1) / (2 * jU * (jU + 1)) := rfl
@[simp, grind =] lemma honlLondonCaseA_deltaLambdaPlusOne_R (jU lambdaU : ℝ) :
    honlLondonCaseA .deltaLambdaPlusOne .R jU lambdaU =
      (jU + lambdaU) * (jU - 1 + lambdaU) / (2 * jU) := rfl

@[simp, grind =] lemma honlLondonCaseA_deltaLambdaMinusOne_P (jU lambdaU : ℝ) :
    honlLondonCaseA .deltaLambdaMinusOne .P jU lambdaU =
      (jU + 1 + lambdaU) * (jU + 2 + lambdaU) / (2 * (jU + 1)) := rfl
@[simp, grind =] lemma honlLondonCaseA_deltaLambdaMinusOne_Q (jU lambdaU : ℝ) :
    honlLondonCaseA .deltaLambdaMinusOne .Q jU lambdaU =
      (jU - lambdaU) * (jU + 1 + lambdaU) * (2 * jU + 1) / (2 * jU * (jU + 1)) := rfl
@[simp, grind =] lemma honlLondonCaseA_deltaLambdaMinusOne_R (jU lambdaU : ℝ) :
    honlLondonCaseA .deltaLambdaMinusOne .R jU lambdaU =
      (jU - lambdaU) * (jU - 1 - lambdaU) / (2 * jU) := rfl

/-- Parallel `ΔΛ = 0` Hönl–London factors at `Λ_u = 0` reduce identically to the
`Λ_u = Λ_l = 0` (`Σ - Σ`) Hönl–London factors whenever `jU + 1 ≠ 0` (in particular `0 ≤ jU`). -/
theorem honlLondonCaseA_deltaLambdaZero_at_zero (b : RotationalBranch)
    {jU : ℝ} (hj : jU + 1 ≠ 0) :
    honlLondonCaseA .deltaLambdaZero b jU 0 = honlLondonCaseA .sigmaSigma b jU 0 := by
  cases b
  · simp only [honlLondonCaseA_deltaLambdaZero_P, honlLondonCaseA_sigmaSigma_P]
    field_simp [hj]
    ring
  · simp only [honlLondonCaseA_deltaLambdaZero_Q, honlLondonCaseA_sigmaSigma_Q]
    ring
  · simp only [honlLondonCaseA_deltaLambdaZero_R, honlLondonCaseA_sigmaSigma_R]
    by_cases hj0 : jU = 0
    · simp [hj0]
    · field_simp [hj0]
      ring

/-- Nonnegativity of Hund's case `(a)` Hönl–London factors for `Σ - Σ` transitions when
`0 ≤ jU`. -/
theorem honlLondonCaseA_sigmaSigma_nonneg (b : RotationalBranch)
    {jU : ℝ} (hj : 0 ≤ jU) (lambdaU : ℝ) :
    0 ≤ honlLondonCaseA .sigmaSigma b jU lambdaU := by
  cases b
  · rw [honlLondonCaseA_sigmaSigma_P]; linarith
  · rw [honlLondonCaseA_sigmaSigma_Q]
  · rw [honlLondonCaseA_sigmaSigma_R]; exact hj

/-- Nonnegativity of Hund's case `(a)` Hönl–London factors for parallel `ΔΛ = 0` transitions on
physical quantum numbers `0 ≤ Λ_u ≤ J_u`. -/
theorem honlLondonCaseA_deltaLambdaZero_nonneg (b : RotationalBranch)
    {jU lambdaU : ℝ} (hLam : 0 ≤ lambdaU) (hj : lambdaU ≤ jU) :
    0 ≤ honlLondonCaseA .deltaLambdaZero b jU lambdaU := by
  cases b
  · rw [honlLondonCaseA_deltaLambdaZero_P]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  · rw [honlLondonCaseA_deltaLambdaZero_Q]
    exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg lambdaU))
      (mul_nonneg (by linarith) (by linarith))
  · rw [honlLondonCaseA_deltaLambdaZero_R]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

/-- Nonnegativity of Hund's case `(a)` Hönl–London factors for perpendicular `ΔΛ = +1`
transitions on physical quantum numbers `1 ≤ Λ_u ≤ J_u`. -/
theorem honlLondonCaseA_deltaLambdaPlusOne_nonneg (b : RotationalBranch)
    {jU lambdaU : ℝ} (hLam : 1 ≤ lambdaU) (hj : lambdaU ≤ jU) :
    0 ≤ honlLondonCaseA .deltaLambdaPlusOne b jU lambdaU := by
  cases b
  · rw [honlLondonCaseA_deltaLambdaPlusOne_P]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  · rw [honlLondonCaseA_deltaLambdaPlusOne_Q]
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      (mul_nonneg (by linarith) (by linarith))
  · rw [honlLondonCaseA_deltaLambdaPlusOne_R]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

/-- Nonnegativity of Hund's case `(a)` Hönl–London factors for perpendicular `ΔΛ = -1`
transitions on physical quantum numbers `0 ≤ Λ_u ≤ J_u` with `J_u = Λ_u` or `Λ_u + 1 ≤ J_u`. -/
theorem honlLondonCaseA_deltaLambdaMinusOne_nonneg (b : RotationalBranch)
    {jU lambdaU : ℝ} (hLam : 0 ≤ lambdaU) (hj : lambdaU ≤ jU)
    (hstep : jU = lambdaU ∨ lambdaU + 1 ≤ jU) :
    0 ≤ honlLondonCaseA .deltaLambdaMinusOne b jU lambdaU := by
  cases b
  · rw [honlLondonCaseA_deltaLambdaMinusOne_P]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  · rw [honlLondonCaseA_deltaLambdaMinusOne_Q]
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
      (mul_nonneg (by linarith) (by linarith))
  · rw [honlLondonCaseA_deltaLambdaMinusOne_R]
    rcases hstep with rfl | hge
    · simp
    · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

/-- Unified nonnegativity of Hund's case `(a)` Hönl–London factors across all transition
categories for integer rotational and orbital quantum numbers `Λ_u ≤ J_u` (with `1 ≤ Λ_u`
when `ΔΛ = +1`). -/
theorem honlLondonCaseA_nat_nonneg (t : HundCaseATransition) (b : RotationalBranch)
    {jU lambdaU : ℕ} (hj : lambdaU ≤ jU)
    (hplus : t = .deltaLambdaPlusOne → 1 ≤ lambdaU) :
    0 ≤ honlLondonCaseA t b jU lambdaU := by
  have hjR : (lambdaU : ℝ) ≤ jU := Nat.cast_le.mpr hj
  have hLamR : (0 : ℝ) ≤ lambdaU := Nat.cast_nonneg lambdaU
  cases t with
  | sigmaSigma => exact honlLondonCaseA_sigmaSigma_nonneg b (Nat.cast_nonneg jU) lambdaU
  | deltaLambdaZero => exact honlLondonCaseA_deltaLambdaZero_nonneg b hLamR hjR
  | deltaLambdaPlusOne =>
      have h1 : (1 : ℝ) ≤ lambdaU := by exact_mod_cast hplus rfl
      exact honlLondonCaseA_deltaLambdaPlusOne_nonneg b h1 hjR
  | deltaLambdaMinusOne =>
      refine honlLondonCaseA_deltaLambdaMinusOne_nonneg b hLamR hjR ?_
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr (by exact_mod_cast Nat.succ_le_of_lt hlt)

/-- Exact rotational branch sum rule `S_P + S_Q + S_R = 2 * J_u + 1` for Hund's case `(a)`
Hönl–London factors across all transition categories (`J_u ≠ 0` and `J_u + 1 ≠ 0`). -/
theorem sum_honlLondonCaseA_eq (t : HundCaseATransition)
    {jU : ℝ} (hj0 : jU ≠ 0) (hj1 : jU + 1 ≠ 0) (lambdaU : ℝ) :
    honlLondonCaseA t .P jU lambdaU + honlLondonCaseA t .Q jU lambdaU +
      honlLondonCaseA t .R jU lambdaU = 2 * jU + 1 := by
  cases t
  · simp only [honlLondonCaseA_sigmaSigma_P, honlLondonCaseA_sigmaSigma_Q,
      honlLondonCaseA_sigmaSigma_R]
    ring
  · simp only [honlLondonCaseA_deltaLambdaZero_P, honlLondonCaseA_deltaLambdaZero_Q,
      honlLondonCaseA_deltaLambdaZero_R]
    field_simp [hj0, hj1]
    ring
  · simp only [honlLondonCaseA_deltaLambdaPlusOne_P, honlLondonCaseA_deltaLambdaPlusOne_Q,
      honlLondonCaseA_deltaLambdaPlusOne_R]
    field_simp [hj0, hj1]
    ring
  · simp only [honlLondonCaseA_deltaLambdaMinusOne_P, honlLondonCaseA_deltaLambdaMinusOne_Q,
      honlLondonCaseA_deltaLambdaMinusOne_R]
    field_simp [hj0, hj1]
    ring

/-- Rotational branch sum rule `S_P + S_Q + S_R = 2 * J_u + 1` for Hund's case `(a)` when
`0 < J_u`. -/
theorem sum_honlLondonCaseA_pos (t : HundCaseATransition)
    {jU : ℝ} (hj : 0 < jU) (lambdaU : ℝ) :
    honlLondonCaseA t .P jU lambdaU + honlLondonCaseA t .Q jU lambdaU +
      honlLondonCaseA t .R jU lambdaU = 2 * jU + 1 :=
  sum_honlLondonCaseA_eq t hj.ne' (by linarith) lambdaU

/-- Hönl–London rotational line-strength factor `S_{J_u J_l}` for Hund's coupling case `(b)`
expressed in terms of the lower rotational quantum number `J_l`. -/
noncomputable def honlLondonCaseB (b : RotationalBranch) (jLower : ℝ) : ℝ :=
  match b with
  | .P => (jLower ^ 2 - 1 / 4) / jLower
  | .Q => (2 * jLower + 1) / (4 * jLower * (jLower + 1))
  | .R => ((jLower + 1) ^ 2 - 1 / 4) / (jLower + 1)

/-- Definitional unfolding of `honlLondonCaseB`. -/
lemma honlLondonCaseB_def (b : RotationalBranch) (jLower : ℝ) :
    honlLondonCaseB b jLower =
      match b with
      | .P => (jLower ^ 2 - 1 / 4) / jLower
      | .Q => (2 * jLower + 1) / (4 * jLower * (jLower + 1))
      | .R => ((jLower + 1) ^ 2 - 1 / 4) / (jLower + 1) :=
  rfl

@[simp, grind =] lemma honlLondonCaseB_P (jLower : ℝ) :
    honlLondonCaseB .P jLower = (jLower ^ 2 - 1 / 4) / jLower := rfl
@[simp, grind =] lemma honlLondonCaseB_Q (jLower : ℝ) :
    honlLondonCaseB .Q jLower = (2 * jLower + 1) / (4 * jLower * (jLower + 1)) := rfl
@[simp, grind =] lemma honlLondonCaseB_R (jLower : ℝ) :
    honlLondonCaseB .R jLower = ((jLower + 1) ^ 2 - 1 / 4) / (jLower + 1) := rfl

/-- Nonnegativity of Hund's case `(b)` Hönl–London factors for all physical half-integer
rotational quantum numbers `1/2 ≤ J_l`. -/
theorem honlLondonCaseB_nonneg (b : RotationalBranch) {jLower : ℝ}
    (hj : 1 / 2 ≤ jLower) :
    0 ≤ honlLondonCaseB b jLower := by
  cases b
  · rw [honlLondonCaseB_P]
    exact div_nonneg (by nlinarith) (by linarith)
  · rw [honlLondonCaseB_Q]
    exact div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  · rw [honlLondonCaseB_R]
    exact div_nonneg (by nlinarith) (by linarith)

/-- Exact rotational branch sum rule `S_P + S_Q + S_R = 2 * J_l + 1` for Hund's case `(b)`
Hönl–London factors (`J_l ≠ 0` and `J_l + 1 ≠ 0`). -/
theorem sum_honlLondonCaseB_eq {jLower : ℝ} (hj0 : jLower ≠ 0) (hj1 : jLower + 1 ≠ 0) :
    honlLondonCaseB .P jLower + honlLondonCaseB .Q jLower + honlLondonCaseB .R jLower =
      2 * jLower + 1 := by
  simp only [honlLondonCaseB_P, honlLondonCaseB_Q, honlLondonCaseB_R]
  field_simp [hj0, hj1]
  ring

/-- Rotational branch sum rule `S_P + S_Q + S_R = 2 * J_l + 1` for Hund's case `(b)` on
physical quantum numbers `1/2 ≤ J_l`. -/
theorem sum_honlLondonCaseB_of_half_le {jLower : ℝ} (hj : 1 / 2 ≤ jLower) :
    honlLondonCaseB .P jLower + honlLondonCaseB .Q jLower + honlLondonCaseB .R jLower =
      2 * jLower + 1 :=
  sum_honlLondonCaseB_eq (by linarith) (by linarith)

/-! ### Hönl–London Factors for Doublet States in Hund's Case (a → b) -/

/-- Radicand `Y_u^2 - 4 * Y_u + (2 * J_u + 1)^2` appearing in the rotational spin-uncoupling
factor `U_u` for doublet `^2Σ ↔ ^2Π` transitions. -/
noncomputable def rotationalCouplingRadicand (jU yU : ℝ) : ℝ :=
  yU ^ 2 - 4 * yU + (2 * jU + 1) ^ 2

/-- Definitional unfolding of `rotationalCouplingRadicand`. -/
lemma rotationalCouplingRadicand_def (jU yU : ℝ) :
    rotationalCouplingRadicand jU yU = yU ^ 2 - 4 * yU + (2 * jU + 1) ^ 2 := rfl

/-- Evaluation rule for `rotationalCouplingRadicand`. -/
@[simp, grind =]
lemma rotationalCouplingRadicand_apply (jU yU : ℝ) :
    rotationalCouplingRadicand jU yU = yU ^ 2 - 4 * yU + (2 * jU + 1) ^ 2 := rfl

/-- Exact algebraic factorization of `rotationalCouplingRadicand`:
`Y_u^2 - 4 * Y_u + (2 * J_u + 1)^2 = (Y_u - 2)^2 + (2 * J_u - 1) * (2 * J_u + 3)`. -/
theorem rotationalCouplingRadicand_eq (jU yU : ℝ) :
    rotationalCouplingRadicand jU yU =
      (yU - 2) ^ 2 + (2 * jU - 1) * (2 * jU + 3) := by
  rw [rotationalCouplingRadicand_apply]
  ring

/-- Nonnegativity of `rotationalCouplingRadicand` for all `1/2 ≤ J_u` and all `Y_u`. -/
theorem rotationalCouplingRadicand_nonneg {jU yU : ℝ} (hj : 1 / 2 ≤ jU) :
    0 ≤ rotationalCouplingRadicand jU yU := by
  rw [rotationalCouplingRadicand_eq]
  have h1 : 0 ≤ 2 * jU - 1 := by linarith
  have h2 : 0 ≤ 2 * jU + 3 := by linarith
  positivity

/-- Strict positivity of `rotationalCouplingRadicand` for all `1/2 < J_u` and all `Y_u`. -/
theorem rotationalCouplingRadicand_pos {jU yU : ℝ} (hj : 1 / 2 < jU) :
    0 < rotationalCouplingRadicand jU yU := by
  rw [rotationalCouplingRadicand_eq]
  have h1 : 0 < 2 * jU - 1 := by linarith
  have h2 : 0 < 2 * jU + 3 := by linarith
  positivity

/-- Strict positivity of `rotationalCouplingRadicand` at `1/2 ≤ J_u` whenever `Y_u ≠ 2`
(covering the lowest `J_u = 1/2` level of `^2Π_{1/2}` away from `A_u = 2 * B_{v,u}`). -/
theorem rotationalCouplingRadicand_pos_of_ne {jU yU : ℝ}
    (hj : 1 / 2 ≤ jU) (hy : yU ≠ 2) :
    0 < rotationalCouplingRadicand jU yU := by
  rw [rotationalCouplingRadicand_eq]
  have hsq : 0 < (yU - 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy)
  have h1 : 0 ≤ 2 * jU - 1 := by linarith
  have h2 : 0 ≤ 2 * jU + 3 := by linarith
  positivity

/-- Rotational spin-uncoupling coupling factor
`U_u = (Y_u^2 - 4 * Y_u + (2 * J_u + 1)^2)^(-1/2)` for doublet states in Hund's case
`(a → b)`. -/
noncomputable def rotationalCouplingU (jU yU : ℝ) : ℝ :=
  1 / Real.sqrt (rotationalCouplingRadicand jU yU)

/-- Definitional unfolding of `rotationalCouplingU`. -/
lemma rotationalCouplingU_def (jU yU : ℝ) :
    rotationalCouplingU jU yU = 1 / Real.sqrt (rotationalCouplingRadicand jU yU) := rfl

/-- Evaluation rule for `rotationalCouplingU`. -/
@[simp, grind =]
lemma rotationalCouplingU_apply (jU yU : ℝ) :
    rotationalCouplingU jU yU = 1 / Real.sqrt (rotationalCouplingRadicand jU yU) := rfl

/-- Nonnegativity of `rotationalCouplingU` across all real parameters. -/
theorem rotationalCouplingU_nonneg (jU yU : ℝ) : 0 ≤ rotationalCouplingU jU yU := by
  rw [rotationalCouplingU_apply]
  positivity

/-- Strict positivity of `rotationalCouplingU` for `1/2 < J_u`. -/
theorem rotationalCouplingU_pos {jU yU : ℝ} (hj : 1 / 2 < jU) :
    0 < rotationalCouplingU jU yU := by
  rw [rotationalCouplingU_apply]
  exact div_pos zero_lt_one (Real.sqrt_pos.mpr (rotationalCouplingRadicand_pos hj))

/-- Reciprocal-square identity `U_u^2 = 1 / rotationalCouplingRadicand jU yU` for `1/2 ≤ J_u`. -/
theorem rotationalCouplingU_sq {jU yU : ℝ} (hj : 1 / 2 ≤ jU) :
    rotationalCouplingU jU yU ^ 2 = 1 / rotationalCouplingRadicand jU yU := by
  rw [rotationalCouplingU_apply, div_pow, one_pow,
    Real.sq_sqrt (rotationalCouplingRadicand_nonneg hj)]

/-- Parameterized Hönl–London line-strength formula `S_{J_u J_l}(ε, η)` for doublet states in
intermediate Hund's case `(a → b)` indexed by `ε ∈ Fin 6` and sign `η ∈ {-1, +1}`. -/
noncomputable def honlLondonDoubletByEpsilon (eps : Fin 6) (eta jU yU : ℝ) : ℝ :=
  match eps with
  | 0 => ((2 * jU + 1) ^ 2 + eta * (2 * jU + 1) * rotationalCouplingU jU yU *
      (4 * jU ^ 2 + 4 * jU + 1 - 2 * yU)) / (16 * (jU + 1))
  | 1 => ((2 * jU + 1) ^ 2 + eta * (2 * jU + 1) * rotationalCouplingU jU yU *
      (4 * jU ^ 2 + 4 * jU - 7 + 2 * yU)) / (16 * (jU + 1))
  | 2 => (2 * jU + 1) * ((4 * jU ^ 2 + 4 * jU - 1) + eta * rotationalCouplingU jU yU *
      (8 * jU ^ 3 + 12 * jU ^ 2 - 2 * jU + 1 - 2 * yU)) / (16 * jU * (jU + 1))
  | 3 => (2 * jU + 1) * ((4 * jU ^ 2 + 4 * jU - 1) + eta * rotationalCouplingU jU yU *
      (8 * jU ^ 3 + 12 * jU ^ 2 - 2 * jU - 7 + 2 * yU)) / (16 * jU * (jU + 1))
  | 4 => ((2 * jU + 1) ^ 2 + eta * (2 * jU + 1) * rotationalCouplingU jU yU *
      (4 * jU ^ 2 + 4 * jU - 7 + 2 * yU)) / (16 * jU)
  | 5 => ((2 * jU + 1) ^ 2 + eta * (2 * jU + 1) * rotationalCouplingU jU yU *
      (4 * jU ^ 2 + 4 * jU + 1 - 2 * yU)) / (16 * jU)

/-- Definitional unfolding of `honlLondonDoubletByEpsilon`. -/
lemma honlLondonDoubletByEpsilon_def (eps : Fin 6) (eta jU yU : ℝ) :
    honlLondonDoubletByEpsilon eps eta jU yU =
      match eps with
      | 0 => ((2 * jU + 1) ^ 2 + eta * (2 * jU + 1) * rotationalCouplingU jU yU *
          (4 * jU ^ 2 + 4 * jU + 1 - 2 * yU)) / (16 * (jU + 1))
      | 1 => ((2 * jU + 1) ^ 2 + eta * (2 * jU + 1) * rotationalCouplingU jU yU *
          (4 * jU ^ 2 + 4 * jU - 7 + 2 * yU)) / (16 * (jU + 1))
      | 2 => (2 * jU + 1) * ((4 * jU ^ 2 + 4 * jU - 1) + eta * rotationalCouplingU jU yU *
          (8 * jU ^ 3 + 12 * jU ^ 2 - 2 * jU + 1 - 2 * yU)) / (16 * jU * (jU + 1))
      | 3 => (2 * jU + 1) * ((4 * jU ^ 2 + 4 * jU - 1) + eta * rotationalCouplingU jU yU *
          (8 * jU ^ 3 + 12 * jU ^ 2 - 2 * jU - 7 + 2 * yU)) / (16 * jU * (jU + 1))
      | 4 => ((2 * jU + 1) ^ 2 + eta * (2 * jU + 1) * rotationalCouplingU jU yU *
          (4 * jU ^ 2 + 4 * jU - 7 + 2 * yU)) / (16 * jU)
      | 5 => ((2 * jU + 1) ^ 2 + eta * (2 * jU + 1) * rotationalCouplingU jU yU *
          (4 * jU ^ 2 + 4 * jU + 1 - 2 * yU)) / (16 * jU) :=
  rfl

@[simp, grind =] lemma honlLondonDoubletByEpsilon_zero (eta jU yU : ℝ) :
    honlLondonDoubletByEpsilon 0 eta jU yU =
      ((2 * jU + 1) ^ 2 + eta * (2 * jU + 1) * rotationalCouplingU jU yU *
        (4 * jU ^ 2 + 4 * jU + 1 - 2 * yU)) / (16 * (jU + 1)) := rfl

@[simp, grind =] lemma honlLondonDoubletByEpsilon_one (eta jU yU : ℝ) :
    honlLondonDoubletByEpsilon 1 eta jU yU =
      ((2 * jU + 1) ^ 2 + eta * (2 * jU + 1) * rotationalCouplingU jU yU *
        (4 * jU ^ 2 + 4 * jU - 7 + 2 * yU)) / (16 * (jU + 1)) := rfl

@[simp, grind =] lemma honlLondonDoubletByEpsilon_two (eta jU yU : ℝ) :
    honlLondonDoubletByEpsilon 2 eta jU yU =
      (2 * jU + 1) * ((4 * jU ^ 2 + 4 * jU - 1) + eta * rotationalCouplingU jU yU *
        (8 * jU ^ 3 + 12 * jU ^ 2 - 2 * jU + 1 - 2 * yU)) / (16 * jU * (jU + 1)) := rfl

@[simp, grind =] lemma honlLondonDoubletByEpsilon_three (eta jU yU : ℝ) :
    honlLondonDoubletByEpsilon 3 eta jU yU =
      (2 * jU + 1) * ((4 * jU ^ 2 + 4 * jU - 1) + eta * rotationalCouplingU jU yU *
        (8 * jU ^ 3 + 12 * jU ^ 2 - 2 * jU - 7 + 2 * yU)) / (16 * jU * (jU + 1)) := rfl

@[simp, grind =] lemma honlLondonDoubletByEpsilon_four (eta jU yU : ℝ) :
    honlLondonDoubletByEpsilon 4 eta jU yU =
      ((2 * jU + 1) ^ 2 + eta * (2 * jU + 1) * rotationalCouplingU jU yU *
        (4 * jU ^ 2 + 4 * jU - 7 + 2 * yU)) / (16 * jU) := rfl

@[simp, grind =] lemma honlLondonDoubletByEpsilon_five (eta jU yU : ℝ) :
    honlLondonDoubletByEpsilon 5 eta jU yU =
      ((2 * jU + 1) ^ 2 + eta * (2 * jU + 1) * rotationalCouplingU jU yU *
        (4 * jU ^ 2 + 4 * jU + 1 - 2 * yU)) / (16 * jU) := rfl

/-- Branch index and sign pair `(ε, η)` for each of the 12 rotational branches of a doublet
`^2Σ ↔ ^2Π` transition in intermediate Hund's case `(a → b)`. -/
def doubletBranchParams (dir : DoubletTransitionDir) (b : DoubletBranch) : Fin 6 × ℝ :=
  match dir, b with
  | .piToSigma, .P2 => (0, 1)
  | .piToSigma, .OP12 => (0, -1)
  | .piToSigma, .QP21 => (1, -1)
  | .piToSigma, .P1 => (1, 1)
  | .piToSigma, .Q2 => (2, 1)
  | .piToSigma, .PQ12 => (2, -1)
  | .piToSigma, .RQ21 => (3, -1)
  | .piToSigma, .Q1 => (3, 1)
  | .piToSigma, .R2 => (4, 1)
  | .piToSigma, .QR12 => (4, -1)
  | .piToSigma, .SR21 => (5, -1)
  | .piToSigma, .R1 => (5, 1)
  | .sigmaToPi, .P2 => (4, 1)
  | .sigmaToPi, .OP12 => (5, -1)
  | .sigmaToPi, .QP21 => (4, -1)
  | .sigmaToPi, .P1 => (5, 1)
  | .sigmaToPi, .Q2 => (2, 1)
  | .sigmaToPi, .PQ12 => (3, -1)
  | .sigmaToPi, .RQ21 => (2, -1)
  | .sigmaToPi, .Q1 => (3, 1)
  | .sigmaToPi, .R2 => (0, 1)
  | .sigmaToPi, .QR12 => (1, -1)
  | .sigmaToPi, .SR21 => (0, -1)
  | .sigmaToPi, .R1 => (1, 1)

/-- Definitional unfolding of `doubletBranchParams`. -/
lemma doubletBranchParams_def (dir : DoubletTransitionDir) (b : DoubletBranch) :
    doubletBranchParams dir b =
      match dir, b with
      | .piToSigma, .P2 => (0, 1)
      | .piToSigma, .OP12 => (0, -1)
      | .piToSigma, .QP21 => (1, -1)
      | .piToSigma, .P1 => (1, 1)
      | .piToSigma, .Q2 => (2, 1)
      | .piToSigma, .PQ12 => (2, -1)
      | .piToSigma, .RQ21 => (3, -1)
      | .piToSigma, .Q1 => (3, 1)
      | .piToSigma, .R2 => (4, 1)
      | .piToSigma, .QR12 => (4, -1)
      | .piToSigma, .SR21 => (5, -1)
      | .piToSigma, .R1 => (5, 1)
      | .sigmaToPi, .P2 => (4, 1)
      | .sigmaToPi, .OP12 => (5, -1)
      | .sigmaToPi, .QP21 => (4, -1)
      | .sigmaToPi, .P1 => (5, 1)
      | .sigmaToPi, .Q2 => (2, 1)
      | .sigmaToPi, .PQ12 => (3, -1)
      | .sigmaToPi, .RQ21 => (2, -1)
      | .sigmaToPi, .Q1 => (3, 1)
      | .sigmaToPi, .R2 => (0, 1)
      | .sigmaToPi, .QR12 => (1, -1)
      | .sigmaToPi, .SR21 => (0, -1)
      | .sigmaToPi, .R1 => (1, 1) :=
  rfl

@[simp, grind =] lemma doubletBranchParams_piToSigma_P2 :
    doubletBranchParams .piToSigma .P2 = (0, 1) := rfl
@[simp, grind =] lemma doubletBranchParams_piToSigma_OP12 :
    doubletBranchParams .piToSigma .OP12 = (0, -1) := rfl
@[simp, grind =] lemma doubletBranchParams_piToSigma_QP21 :
    doubletBranchParams .piToSigma .QP21 = (1, -1) := rfl
@[simp, grind =] lemma doubletBranchParams_piToSigma_P1 :
    doubletBranchParams .piToSigma .P1 = (1, 1) := rfl
@[simp, grind =] lemma doubletBranchParams_piToSigma_Q2 :
    doubletBranchParams .piToSigma .Q2 = (2, 1) := rfl
@[simp, grind =] lemma doubletBranchParams_piToSigma_PQ12 :
    doubletBranchParams .piToSigma .PQ12 = (2, -1) := rfl
@[simp, grind =] lemma doubletBranchParams_piToSigma_RQ21 :
    doubletBranchParams .piToSigma .RQ21 = (3, -1) := rfl
@[simp, grind =] lemma doubletBranchParams_piToSigma_Q1 :
    doubletBranchParams .piToSigma .Q1 = (3, 1) := rfl
@[simp, grind =] lemma doubletBranchParams_piToSigma_R2 :
    doubletBranchParams .piToSigma .R2 = (4, 1) := rfl
@[simp, grind =] lemma doubletBranchParams_piToSigma_QR12 :
    doubletBranchParams .piToSigma .QR12 = (4, -1) := rfl
@[simp, grind =] lemma doubletBranchParams_piToSigma_SR21 :
    doubletBranchParams .piToSigma .SR21 = (5, -1) := rfl
@[simp, grind =] lemma doubletBranchParams_piToSigma_R1 :
    doubletBranchParams .piToSigma .R1 = (5, 1) := rfl

@[simp, grind =] lemma doubletBranchParams_sigmaToPi_P2 :
    doubletBranchParams .sigmaToPi .P2 = (4, 1) := rfl
@[simp, grind =] lemma doubletBranchParams_sigmaToPi_OP12 :
    doubletBranchParams .sigmaToPi .OP12 = (5, -1) := rfl
@[simp, grind =] lemma doubletBranchParams_sigmaToPi_QP21 :
    doubletBranchParams .sigmaToPi .QP21 = (4, -1) := rfl
@[simp, grind =] lemma doubletBranchParams_sigmaToPi_P1 :
    doubletBranchParams .sigmaToPi .P1 = (5, 1) := rfl
@[simp, grind =] lemma doubletBranchParams_sigmaToPi_Q2 :
    doubletBranchParams .sigmaToPi .Q2 = (2, 1) := rfl
@[simp, grind =] lemma doubletBranchParams_sigmaToPi_PQ12 :
    doubletBranchParams .sigmaToPi .PQ12 = (3, -1) := rfl
@[simp, grind =] lemma doubletBranchParams_sigmaToPi_RQ21 :
    doubletBranchParams .sigmaToPi .RQ21 = (2, -1) := rfl
@[simp, grind =] lemma doubletBranchParams_sigmaToPi_Q1 :
    doubletBranchParams .sigmaToPi .Q1 = (3, 1) := rfl
@[simp, grind =] lemma doubletBranchParams_sigmaToPi_R2 :
    doubletBranchParams .sigmaToPi .R2 = (0, 1) := rfl
@[simp, grind =] lemma doubletBranchParams_sigmaToPi_QR12 :
    doubletBranchParams .sigmaToPi .QR12 = (1, -1) := rfl
@[simp, grind =] lemma doubletBranchParams_sigmaToPi_SR21 :
    doubletBranchParams .sigmaToPi .SR21 = (0, -1) := rfl
@[simp, grind =] lemma doubletBranchParams_sigmaToPi_R1 :
    doubletBranchParams .sigmaToPi .R1 = (1, 1) := rfl

/-- Hönl–London rotational line-strength factor `S_{J_u J_l}` for a doublet `^2Σ ↔ ^2Π`
transition in intermediate Hund's coupling case `(a → b)`. -/
noncomputable def honlLondonCaseABDoublet (dir : DoubletTransitionDir)
    (b : DoubletBranch) (jU yU : ℝ) : ℝ :=
  honlLondonDoubletByEpsilon
    (doubletBranchParams dir b).1 (doubletBranchParams dir b).2 jU yU

/-- Definitional unfolding of `honlLondonCaseABDoublet`. -/
lemma honlLondonCaseABDoublet_def (dir : DoubletTransitionDir)
    (b : DoubletBranch) (jU yU : ℝ) :
    honlLondonCaseABDoublet dir b jU yU =
      honlLondonDoubletByEpsilon
        (doubletBranchParams dir b).1 (doubletBranchParams dir b).2 jU yU :=
  rfl

/-- Evaluation rule for `honlLondonCaseABDoublet`. -/
@[simp, grind =]
lemma honlLondonCaseABDoublet_apply (dir : DoubletTransitionDir)
    (b : DoubletBranch) (jU yU : ℝ) :
    honlLondonCaseABDoublet dir b jU yU =
      honlLondonDoubletByEpsilon
        (doubletBranchParams dir b).1 (doubletBranchParams dir b).2 jU yU :=
  rfl

/-- Discriminant identity for doublet Hönl–London branches `ε ∈ {0, 5}`:
`A^2 * R - B^2 = (2 * J_u - 1) * (2 * J_u + 3) * Y_u^2`. -/
theorem doubletDiscriminant_zero_five (jU yU : ℝ) :
    (2 * jU + 1) ^ 2 * rotationalCouplingRadicand jU yU -
        (4 * jU ^ 2 + 4 * jU + 1 - 2 * yU) ^ 2 =
      (2 * jU - 1) * (2 * jU + 3) * yU ^ 2 := by
  rw [rotationalCouplingRadicand_apply]
  ring

/-- Discriminant identity for doublet Hönl–London branches `ε ∈ {1, 4}`:
`A^2 * R - B^2 = (2 * J_u - 1) * (2 * J_u + 3) * (Y_u - 4)^2`. -/
theorem doubletDiscriminant_one_four (jU yU : ℝ) :
    (2 * jU + 1) ^ 2 * rotationalCouplingRadicand jU yU -
        (4 * jU ^ 2 + 4 * jU - 7 + 2 * yU) ^ 2 =
      (2 * jU - 1) * (2 * jU + 3) * (yU - 4) ^ 2 := by
  rw [rotationalCouplingRadicand_apply]
  ring

/-- Discriminant identity for doublet Hönl–London branch `ε = 2`:
`A^2 * R - B^2 = (2 * J_u - 1) * (2 * J_u + 3) * (4 * J_u - (2 * J_u + 1) * Y_u)^2`. -/
theorem doubletDiscriminant_two (jU yU : ℝ) :
    (4 * jU ^ 2 + 4 * jU - 1) ^ 2 * rotationalCouplingRadicand jU yU -
        (8 * jU ^ 3 + 12 * jU ^ 2 - 2 * jU + 1 - 2 * yU) ^ 2 =
      (2 * jU - 1) * (2 * jU + 3) * (4 * jU - (2 * jU + 1) * yU) ^ 2 := by
  rw [rotationalCouplingRadicand_apply]
  ring

/-- Discriminant identity for doublet Hönl–London branch `ε = 3`:
`A^2 * R - B^2 = (2 * J_u - 1) * (2 * J_u + 3) * ((2 * J_u + 1) * Y_u - 4 * (J_u + 1))^2`. -/
theorem doubletDiscriminant_three (jU yU : ℝ) :
    (4 * jU ^ 2 + 4 * jU - 1) ^ 2 * rotationalCouplingRadicand jU yU -
        (8 * jU ^ 3 + 12 * jU ^ 2 - 2 * jU - 7 + 2 * yU) ^ 2 =
      (2 * jU - 1) * (2 * jU + 3) * ((2 * jU + 1) * yU - 4 * (jU + 1)) ^ 2 := by
  rw [rotationalCouplingRadicand_apply]
  ring

private lemma add_unit_mul_inv_sqrt_nonneg {A B R eta : ℝ}
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hB : B ^ 2 ≤ A ^ 2 * R) (heta : eta ^ 2 = 1) :
    0 ≤ A + eta * (1 / Real.sqrt R) * B := by
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · simp [hA]
  · have hsq : (eta * (1 / Real.sqrt R) * B) ^ 2 ≤ A ^ 2 := by
      rw [mul_pow, mul_pow, heta, one_mul, one_div, inv_pow, Real.sq_sqrt hR_pos.le]
      rw [inv_mul_le_iff₀ hR_pos]
      nlinarith
    linarith [(abs_le_of_sq_le_sq' hsq hA).1]

private lemma sq_add_unit_mul_inv_sqrt_nonneg {A B R eta : ℝ}
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hB : B ^ 2 ≤ A ^ 2 * R) (heta : eta ^ 2 = 1) :
    0 ≤ A ^ 2 + eta * A * (1 / Real.sqrt R) * B := by
  have hlin : A ^ 2 + eta * A * (1 / Real.sqrt R) * B =
      A * (A + eta * (1 / Real.sqrt R) * B) := by
    ring
  rw [hlin]
  exact mul_nonneg hA (add_unit_mul_inv_sqrt_nonneg hA hR hB heta)

/-- Nonnegativity of `honlLondonDoubletByEpsilon eps eta jU yU` for every `eps : Fin 6`, sign
`eta ∈ {-1, +1}`, upper rotational quantum number `1/2 ≤ J_u`, and spin–orbit parameter
`Y_u : ℝ`. -/
theorem honlLondonDoubletByEpsilon_nonneg (eps : Fin 6) {eta jU : ℝ}
    (heta : eta = 1 ∨ eta = -1) (hj : 1 / 2 ≤ jU) (yU : ℝ) :
    0 ≤ honlLondonDoubletByEpsilon eps eta jU yU := by
  have heta2 : eta ^ 2 = 1 := by rcases heta with rfl | rfl <;> norm_num
  have hR : 0 ≤ rotationalCouplingRadicand jU yU := rotationalCouplingRadicand_nonneg hj
  have h2j1 : 0 ≤ 2 * jU + 1 := by linarith
  have hA2 : 0 ≤ 4 * jU ^ 2 + 4 * jU - 1 := by nlinarith
  have h2jm1 : 0 ≤ 2 * jU - 1 := by linarith
  have h2jp3 : 0 ≤ 2 * jU + 3 := by linarith
  have hB0 : (4 * jU ^ 2 + 4 * jU + 1 - 2 * yU) ^ 2 ≤
      (2 * jU + 1) ^ 2 * rotationalCouplingRadicand jU yU := by
    have hdiff := doubletDiscriminant_zero_five jU yU
    have hnonneg : 0 ≤ (2 * jU - 1) * (2 * jU + 3) * yU ^ 2 := by positivity
    linarith
  have hB1 : (4 * jU ^ 2 + 4 * jU - 7 + 2 * yU) ^ 2 ≤
      (2 * jU + 1) ^ 2 * rotationalCouplingRadicand jU yU := by
    have hdiff := doubletDiscriminant_one_four jU yU
    have hnonneg : 0 ≤ (2 * jU - 1) * (2 * jU + 3) * (yU - 4) ^ 2 := by positivity
    linarith
  have hB2 : (8 * jU ^ 3 + 12 * jU ^ 2 - 2 * jU + 1 - 2 * yU) ^ 2 ≤
      (4 * jU ^ 2 + 4 * jU - 1) ^ 2 * rotationalCouplingRadicand jU yU := by
    have hdiff := doubletDiscriminant_two jU yU
    have hnonneg :
        0 ≤ (2 * jU - 1) * (2 * jU + 3) * (4 * jU - (2 * jU + 1) * yU) ^ 2 := by
      positivity
    linarith
  have hB3 : (8 * jU ^ 3 + 12 * jU ^ 2 - 2 * jU - 7 + 2 * yU) ^ 2 ≤
      (4 * jU ^ 2 + 4 * jU - 1) ^ 2 * rotationalCouplingRadicand jU yU := by
    have hdiff := doubletDiscriminant_three jU yU
    have hnonneg :
        0 ≤ (2 * jU - 1) * (2 * jU + 3) * ((2 * jU + 1) * yU - 4 * (jU + 1)) ^ 2 := by
      positivity
    linarith
  fin_cases eps
  · change 0 ≤ honlLondonDoubletByEpsilon 0 eta jU yU
    rw [honlLondonDoubletByEpsilon_zero, rotationalCouplingU_apply]
    exact div_nonneg (sq_add_unit_mul_inv_sqrt_nonneg h2j1 hR hB0 heta2) (by linarith)
  · change 0 ≤ honlLondonDoubletByEpsilon 1 eta jU yU
    rw [honlLondonDoubletByEpsilon_one, rotationalCouplingU_apply]
    exact div_nonneg (sq_add_unit_mul_inv_sqrt_nonneg h2j1 hR hB1 heta2) (by linarith)
  · change 0 ≤ honlLondonDoubletByEpsilon 2 eta jU yU
    rw [honlLondonDoubletByEpsilon_two, rotationalCouplingU_apply]
    exact div_nonneg (mul_nonneg h2j1 (add_unit_mul_inv_sqrt_nonneg hA2 hR hB2 heta2))
      (mul_nonneg (by linarith) (by linarith))
  · change 0 ≤ honlLondonDoubletByEpsilon 3 eta jU yU
    rw [honlLondonDoubletByEpsilon_three, rotationalCouplingU_apply]
    exact div_nonneg (mul_nonneg h2j1 (add_unit_mul_inv_sqrt_nonneg hA2 hR hB3 heta2))
      (mul_nonneg (by linarith) (by linarith))
  · change 0 ≤ honlLondonDoubletByEpsilon 4 eta jU yU
    rw [honlLondonDoubletByEpsilon_four, rotationalCouplingU_apply]
    exact div_nonneg (sq_add_unit_mul_inv_sqrt_nonneg h2j1 hR hB1 heta2) (by linarith)
  · change 0 ≤ honlLondonDoubletByEpsilon 5 eta jU yU
    rw [honlLondonDoubletByEpsilon_five, rotationalCouplingU_apply]
    exact div_nonneg (sq_add_unit_mul_inv_sqrt_nonneg h2j1 hR hB0 heta2) (by linarith)

/-- Nonnegativity of doublet intermediate-coupling Hönl–London factors across all 12 rotational
branches and both electronic transition directions (`^2Π → ^2Σ` and `^2Σ → ^2Π`) for all
`1/2 ≤ J_u` and all spin–orbit parameters `Y_u : ℝ`. -/
theorem honlLondonCaseABDoublet_nonneg (dir : DoubletTransitionDir)
    (b : DoubletBranch) {jU : ℝ} (hj : 1 / 2 ≤ jU) (yU : ℝ) :
    0 ≤ honlLondonCaseABDoublet dir b jU yU := by
  rw [honlLondonCaseABDoublet_apply]
  refine honlLondonDoubletByEpsilon_nonneg _ ?_ hj yU
  cases dir <;> cases b <;> simp

/-- Vanishing of the `ΔN = ±2` satellite branches (`^O P_{12}` and `^S R_{21}`) in the Hund's
case `(b)` limit `Y_u = 0` for both `^2Π → ^2Σ` and `^2Σ → ^2Π` transitions when `1/2 ≤ J_u`. -/
theorem honlLondonCaseABDoublet_satellite_caseB_limit (dir : DoubletTransitionDir)
    {jU : ℝ} (hj : 1 / 2 ≤ jU) :
    honlLondonCaseABDoublet dir .OP12 jU 0 = 0 ∧
      honlLondonCaseABDoublet dir .SR21 jU 0 = 0 := by
  have h2j1 : 0 ≤ 2 * jU + 1 := by linarith
  have h2j1_ne : 2 * jU + 1 ≠ 0 := by linarith
  have hU : rotationalCouplingU jU 0 = 1 / (2 * jU + 1) := by
    rw [rotationalCouplingU_apply, rotationalCouplingRadicand_apply]
    have hrad : (0 : ℝ) ^ 2 - 4 * 0 + (2 * jU + 1) ^ 2 = (2 * jU + 1) ^ 2 := by ring
    rw [hrad, Real.sqrt_sq h2j1]
  cases dir <;> constructor
  · simp only [honlLondonCaseABDoublet_apply, doubletBranchParams_piToSigma_OP12,
      honlLondonDoubletByEpsilon_zero, hU]
    field_simp [h2j1_ne]
    ring
  · simp only [honlLondonCaseABDoublet_apply, doubletBranchParams_piToSigma_SR21,
      honlLondonDoubletByEpsilon_five, hU]
    field_simp [h2j1_ne]
    ring
  · simp only [honlLondonCaseABDoublet_apply, doubletBranchParams_sigmaToPi_OP12,
      honlLondonDoubletByEpsilon_five, hU]
    field_simp [h2j1_ne]
    ring
  · simp only [honlLondonCaseABDoublet_apply, doubletBranchParams_sigmaToPi_SR21,
      honlLondonDoubletByEpsilon_zero, hU]
    field_simp [h2j1_ne]
    ring

private lemma honlLondonDoubletByEpsilon_pair_sum (eps : Fin 6)
    {jU : ℝ} (hj0 : jU ≠ 0) (hj1 : jU + 1 ≠ 0) (yU : ℝ) :
    honlLondonDoubletByEpsilon eps 1 jU yU + honlLondonDoubletByEpsilon eps (-1) jU yU =
      match eps with
      | 0 => (2 * jU + 1) ^ 2 / (8 * (jU + 1))
      | 1 => (2 * jU + 1) ^ 2 / (8 * (jU + 1))
      | 2 => (2 * jU + 1) * (4 * jU ^ 2 + 4 * jU - 1) / (8 * jU * (jU + 1))
      | 3 => (2 * jU + 1) * (4 * jU ^ 2 + 4 * jU - 1) / (8 * jU * (jU + 1))
      | 4 => (2 * jU + 1) ^ 2 / (8 * jU)
      | 5 => (2 * jU + 1) ^ 2 / (8 * jU) := by
  fin_cases eps
  · change honlLondonDoubletByEpsilon 0 1 jU yU + honlLondonDoubletByEpsilon 0 (-1) jU yU = _
    rw [honlLondonDoubletByEpsilon_zero, honlLondonDoubletByEpsilon_zero]
    field_simp [hj1]; ring
  · change honlLondonDoubletByEpsilon 1 1 jU yU + honlLondonDoubletByEpsilon 1 (-1) jU yU = _
    rw [honlLondonDoubletByEpsilon_one, honlLondonDoubletByEpsilon_one]
    field_simp [hj1]; ring
  · change honlLondonDoubletByEpsilon 2 1 jU yU + honlLondonDoubletByEpsilon 2 (-1) jU yU = _
    rw [honlLondonDoubletByEpsilon_two, honlLondonDoubletByEpsilon_two]
    field_simp [hj0, hj1]; ring
  · change honlLondonDoubletByEpsilon 3 1 jU yU + honlLondonDoubletByEpsilon 3 (-1) jU yU = _
    rw [honlLondonDoubletByEpsilon_three, honlLondonDoubletByEpsilon_three]
    field_simp [hj0, hj1]; ring
  · change honlLondonDoubletByEpsilon 4 1 jU yU + honlLondonDoubletByEpsilon 4 (-1) jU yU = _
    rw [honlLondonDoubletByEpsilon_four, honlLondonDoubletByEpsilon_four]
    field_simp [hj0]; ring
  · change honlLondonDoubletByEpsilon 5 1 jU yU + honlLondonDoubletByEpsilon 5 (-1) jU yU = _
    rw [honlLondonDoubletByEpsilon_five, honlLondonDoubletByEpsilon_five]
    field_simp [hj0]; ring

private lemma sum_doubletBranch_eq (f : DoubletBranch → ℝ) :
    ∑ b : DoubletBranch, f b =
      f .P2 + (f .OP12 + (f .QP21 + (f .P1 + (f .Q2 + (f .PQ12 +
        (f .RQ21 + (f .Q1 + (f .R2 + (f .QR12 + (f .SR21 + (f .R1 + 0))))))))))) := by
  have hnodup :
      ([DoubletBranch.P2, .OP12, .QP21, .P1, .Q2, .PQ12, .RQ21, .Q1, .R2, .QR12, .SR21,
          .R1] :
        List DoubletBranch).Nodup := by
    decide
  change (Fintype.elems : Finset DoubletBranch).sum f = _
  have helems :
      (Fintype.elems : Finset DoubletBranch) =
        ([DoubletBranch.P2, .OP12, .QP21, .P1, .Q2, .PQ12, .RQ21, .Q1, .R2, .QR12, .SR21,
            .R1] :
          List DoubletBranch).toFinset :=
    rfl
  rw [helems, List.sum_toFinset f hnodup]
  rfl

/-- Exact 12-branch Hönl–London sum rule for doublet `^2Σ ↔ ^2Π` transitions in intermediate
Hund's case `(a → b)`: for both `^2Π → ^2Σ` and `^2Σ → ^2Π` directions, the sum over all 12
branches equals `2 * (2 * J_u + 1)` independently of the spin–orbit coupling constant `Y_u`. -/
theorem sum_honlLondonCaseABDoublet_eq (dir : DoubletTransitionDir)
    {jU : ℝ} (hj0 : jU ≠ 0) (hj1 : jU + 1 ≠ 0) (yU : ℝ) :
    ∑ b : DoubletBranch, honlLondonCaseABDoublet dir b jU yU = 2 * (2 * jU + 1) := by
  rw [sum_doubletBranch_eq]
  have h0 := honlLondonDoubletByEpsilon_pair_sum 0 hj0 hj1 yU
  have h1 := honlLondonDoubletByEpsilon_pair_sum 1 hj0 hj1 yU
  have h2 := honlLondonDoubletByEpsilon_pair_sum 2 hj0 hj1 yU
  have h3 := honlLondonDoubletByEpsilon_pair_sum 3 hj0 hj1 yU
  have h4 := honlLondonDoubletByEpsilon_pair_sum 4 hj0 hj1 yU
  have h5 := honlLondonDoubletByEpsilon_pair_sum 5 hj0 hj1 yU
  have hsum :
      (2 * jU + 1) ^ 2 / (8 * (jU + 1)) + (2 * jU + 1) ^ 2 / (8 * (jU + 1)) +
        (2 * jU + 1) * (4 * jU ^ 2 + 4 * jU - 1) / (8 * jU * (jU + 1)) +
        (2 * jU + 1) * (4 * jU ^ 2 + 4 * jU - 1) / (8 * jU * (jU + 1)) +
        (2 * jU + 1) ^ 2 / (8 * jU) + (2 * jU + 1) ^ 2 / (8 * jU) =
      2 * (2 * jU + 1) := by
    field_simp [hj0, hj1]
    ring
  cases dir <;>
    simp only [honlLondonCaseABDoublet_apply,
      doubletBranchParams_piToSigma_P2, doubletBranchParams_piToSigma_OP12,
      doubletBranchParams_piToSigma_QP21, doubletBranchParams_piToSigma_P1,
      doubletBranchParams_piToSigma_Q2, doubletBranchParams_piToSigma_PQ12,
      doubletBranchParams_piToSigma_RQ21, doubletBranchParams_piToSigma_Q1,
      doubletBranchParams_piToSigma_R2, doubletBranchParams_piToSigma_QR12,
      doubletBranchParams_piToSigma_SR21, doubletBranchParams_piToSigma_R1,
      doubletBranchParams_sigmaToPi_P2, doubletBranchParams_sigmaToPi_OP12,
      doubletBranchParams_sigmaToPi_QP21, doubletBranchParams_sigmaToPi_P1,
      doubletBranchParams_sigmaToPi_Q2, doubletBranchParams_sigmaToPi_PQ12,
      doubletBranchParams_sigmaToPi_RQ21, doubletBranchParams_sigmaToPi_Q1,
      doubletBranchParams_sigmaToPi_R2, doubletBranchParams_sigmaToPi_QR12,
      doubletBranchParams_sigmaToPi_SR21, doubletBranchParams_sigmaToPi_R1] <;>
    linear_combination h0 + h1 + h2 + h3 + h4 + h5 + hsum

/-- 12-branch Hönl–London sum rule `∑ b, S_b = 2 * (2 * J_u + 1)` for all physical doublet
upper rotational quantum numbers `1/2 ≤ J_u`. -/
theorem sum_honlLondonCaseABDoublet_of_half_le (dir : DoubletTransitionDir)
    {jU : ℝ} (hj : 1 / 2 ≤ jU) (yU : ℝ) :
    ∑ b : DoubletBranch, honlLondonCaseABDoublet dir b jU yU = 2 * (2 * jU + 1) :=
  sum_honlLondonCaseABDoublet_eq dir (by linarith) (by linarith) yU

/-! ### Physical Benchmarks on Air Diatomic Constants -/

/-- Positivity of the effective rotational constant `B_v`, spin–orbit coupling ratio `Y_v`,
and lowest-level (`J_u = 1/2`) doublet rotational uncoupling radicand whenever
`α_e * (v + 1/2) < B_e`, `0 < A`, and `A ≠ 2 * B_v`. -/
theorem doubletCoupling_pos_of_constants (rc : RovibrationalConstants) (v : ℝ)
    (hb : rc.alphaE * (v + 1 / 2) < rc.bE) (hA : 0 < rc.spinOrbitA)
    (hres : rc.spinOrbitA ≠ 2 * (rc.bE - rc.alphaE * (v + 1 / 2))) :
    0 < effectiveRotB rc v ∧
      0 < spinOrbitCouplingY rc.spinOrbitA (effectiveRotB rc v) ∧
      0 < rotationalCouplingRadicand (1 / 2)
        (spinOrbitCouplingY rc.spinOrbitA (effectiveRotB rc v)) := by
  have hb_pos : 0 < effectiveRotB rc v := by
    rw [effectiveRotB_apply]
    linarith
  have hy_pos : 0 < spinOrbitCouplingY rc.spinOrbitA (effectiveRotB rc v) := by
    rw [spinOrbitCouplingY_apply]
    exact div_pos hA hb_pos
  refine ⟨hb_pos, hy_pos, rotationalCouplingRadicand_pos_of_ne le_rfl ?_⟩
  intro hEq
  rw [spinOrbitCouplingY_apply, div_eq_iff hb_pos.ne', effectiveRotB_apply] at hEq
  exact hres hEq

/-- Equilibrium-point (`v = -1/2`) positivity of the effective rotational constant `B_v` for
the `NO` (`X ^2Π_r`) and `N2+` (`B ^2Σ_u^+`) spectroscopic constants. -/
theorem airConstants_effectiveRotB_eq_pos :
    0 < effectiveRotB noGroundConstants (-1 / 2) ∧
      0 < effectiveRotB n2PlusUpperConstants (-1 / 2) := by
  have h1 : effectiveRotB noGroundConstants (-1 / 2) = noGroundConstants.bE := by
    rw [effectiveRotB_apply]
    ring
  have h2 : effectiveRotB n2PlusUpperConstants (-1 / 2) = n2PlusUpperConstants.bE := by
    rw [effectiveRotB_apply]
    ring
  rw [h1, h2]
  exact ⟨diatomicConstants_pos.2.2.2, diatomicConstants_pos.2.1⟩

end Papers.arxiv_2604_11856
