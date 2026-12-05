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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2604_11856.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Collisional-Radiative Master Equations and QSS Linear System (`arXiv:2604.11856v1`)

Formalizes the state-to-state collisional-radiative (CR) kinetic rate laws, detailed-balance
relations, master-equation source terms, and quasi-steady-state (QSS) matrix formulation from
the collisional module of RAPRAL (`arXiv:2604.11856v1`):

1. **Elementary kinetic rate laws and detailed balance**: modified Arrhenius forward rate
   coefficients, detailed-balance backward rates for excitation, dissociation, electron-impact
   ionization, and charge exchange, VUV/UV-Vis optical escape factor, positivity bounds, and
   equilibrium flux cancellation identities.
2. **Collisional-radiative master equation source terms**: net population production rates from
   heavy-particle impact excitation (HPIE), electron impact excitation (EIE), heavy-particle
   impact dissociation (HPID), electron impact dissociation (EID), bound-bound radiative
   transitions (RT), electron impact ionization (EII), and charge exchange (CE), together with
   ground-state number-density closure, total collisional conservation, and detailed-balance
   equilibrium vanishing.
3. **Quasi-steady-state matrix system `R n = b`**: construction of the `l × l` QSS system matrix
   `crMatrix` and source vector `crSourceVec`, exact equivalence with ground-state closure and
   excited-state stationarity, entrywise sign structure, strict column diagonal dominance and
   M-matrix inverse-positivity of the excited submatrix, unique solvability of the full QSS
   system, nonnegativity under pure excitation, and instantiation on `sampleNitrogenCRRates`.

## Main declarations

* `Papers.arxiv_2604_11856.arrheniusRate`, `detailedBalanceRate`,
  `dissocDetailedBalanceRate`, `eiiDetailedBalanceRate`, `ceDetailedBalanceRate`,
  `opticalEscapeFactor`, `detailedBalanceRate_eq_zero_of_boltzmann`.
* `Papers.arxiv_2604_11856.hpieTerm`, `eieTerm`, `hpidTerm`, `eidTerm`, `rtTerm`, `eiiTerm`,
  `ceTerm`, `crMasterRate`, `groundStateClosure`, `hpieTerm_eq_zero_of_detailedBalance`,
  `eieTerm_eq_zero_of_detailedBalance`.
* `Papers.arxiv_2604_11856.CollisionalRates.IsNonneg`, `crMatrix`, `crSourceVec`,
  `crMatrix_mulVec_eq_iff`, `crMatrix_offDiag_nonneg`, `crMatrix_diag_nonpos`,
  `crSourceVec_excited_nonpos`.
* `Papers.arxiv_2604_11856.levelSinkRate`, `excitedNegCRMatrix`,
  `excitedNegCRMatrix_strictColDiagDom`, `excitedNegCRMatrix_mulVec_nonneg`,
  `excitedNegCRMatrix_inv_entry_nonneg`, `crMatrix_existsUnique_mulVec`,
  `crQSS_existsUnique_solution`, `crQSS_solution_nonneg_of_pureExcitation`,
  `crQSS_sampleNitrogen_existsUnique`.

## Source correspondence

* Section 2.1, Eqs. (6)–(8): `crMasterRate`, `groundStateClosure`.
* Section 2.1, Eqs. (9)–(11): `hpieTerm`, `arrheniusRate`, `detailedBalanceRate`.
* Section 2.1, Eqs. (12)–(15): `eieTerm`, `hpidTerm`, `dissocDetailedBalanceRate`, `eidTerm`.
* Section 2.1, Eqs. (16)–(19): `rtTerm`, `opticalEscapeFactor`, `eiiTerm`,
  `eiiDetailedBalanceRate`, `ceTerm`, `ceDetailedBalanceRate`.
* Section 2.1, Eqs. (21)–(23): `crMatrix`, `crSourceVec`, `crMatrix_mulVec_eq_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2604_11856

/-! ### Elementary Kinetic Rate Laws and Detailed Balance -/

/-- Modified Arrhenius forward reaction rate coefficient `k(T) = C_a * T^{n_a} * exp(-E_a / T)`. -/
noncomputable def arrheniusRate (A : ArrheniusCoeffs) (temp : ℝ) : ℝ :=
  A.cA * temp ^ A.nA * Real.exp (-A.eA / temp)

/-- Definitional unfolding of `arrheniusRate`. -/
lemma arrheniusRate_def (A : ArrheniusCoeffs) (temp : ℝ) :
    arrheniusRate A temp = A.cA * temp ^ A.nA * Real.exp (-A.eA / temp) := rfl

/-- Evaluation rule for `arrheniusRate`. -/
@[simp, grind =]
lemma arrheniusRate_apply (A : ArrheniusCoeffs) (temp : ℝ) :
    arrheniusRate A temp = A.cA * temp ^ A.nA * Real.exp (-A.eA / temp) := rfl

/-- Strict positivity of `arrheniusRate` for positive pre-exponential factor and temperature. -/
theorem arrheniusRate_pos {A : ArrheniusCoeffs} {temp : ℝ} (hcA : 0 < A.cA) (htemp : 0 < temp) :
    0 < arrheniusRate A temp := by
  rw [arrheniusRate_apply]
  exact mul_pos (mul_pos hcA (Real.rpow_pos_of_pos htemp _)) (Real.exp_pos _)

/-- Nonnegativity of `arrheniusRate` for nonnegative pre-exponential factor and temperature. -/
theorem arrheniusRate_nonneg {A : ArrheniusCoeffs} {temp : ℝ} (hcA : 0 ≤ A.cA) (htemp : 0 ≤ temp) :
    0 ≤ arrheniusRate A temp := by
  rw [arrheniusRate_apply]
  exact mul_nonneg (mul_nonneg hcA (Real.rpow_nonneg htemp _)) (Real.exp_pos _).le

/-- Detailed-balance backward excitation rate `k_b = k_f * (Q_l / Q_u)`. -/
noncomputable def detailedBalanceRate (kFwd qLower qUpper : ℝ) : ℝ := kFwd * (qLower / qUpper)

/-- Definitional unfolding of `detailedBalanceRate`. -/
lemma detailedBalanceRate_def (kFwd qLower qUpper : ℝ) :
    detailedBalanceRate kFwd qLower qUpper = kFwd * (qLower / qUpper) := rfl

/-- Evaluation rule for `detailedBalanceRate`. -/
@[simp, grind =]
lemma detailedBalanceRate_apply (kFwd qLower qUpper : ℝ) :
    detailedBalanceRate kFwd qLower qUpper = kFwd * (qLower / qUpper) := rfl

/-- Strict positivity of `detailedBalanceRate` for positive forward rate and partition weights. -/
theorem detailedBalanceRate_pos {kFwd qLower qUpper : ℝ}
    (hk : 0 < kFwd) (hqL : 0 < qLower) (hqU : 0 < qUpper) :
    0 < detailedBalanceRate kFwd qLower qUpper := by
  rw [detailedBalanceRate_apply]; exact mul_pos hk (div_pos hqL hqU)

/-- Nonnegativity of `detailedBalanceRate` for nonnegative parameters. -/
theorem detailedBalanceRate_nonneg {kFwd qLower qUpper : ℝ}
    (hk : 0 ≤ kFwd) (hqL : 0 ≤ qLower) (hqU : 0 ≤ qUpper) :
    0 ≤ detailedBalanceRate kFwd qLower qUpper := by
  rw [detailedBalanceRate_apply]; exact mul_nonneg hk (div_nonneg hqL hqU)

/-- Detailed-balance flux cancellation under Boltzmann equilibrium: when
`nUpper * qLower = nLower * qUpper` and `qUpper ≠ 0`, forward and backward collisional rates
balance identically. -/
theorem detailedBalanceRate_eq_zero_of_boltzmann
    (kFwd qLower qUpper nLower nUpper : ℝ) (hqU : qUpper ≠ 0)
    (hboltz : nUpper * qLower = nLower * qUpper) :
    detailedBalanceRate kFwd qLower qUpper * nUpper - kFwd * nLower = 0 := by
  rw [detailedBalanceRate_apply]; field_simp; linear_combination kFwd * hboltz

/-- Detailed-balance backward dissociation rate
`k_b = k_f * (Q_i / (Q_X * Q_Y)) * Q_t * exp(-D_0 / T)`. -/
noncomputable def dissocDetailedBalanceRate (kFwd qMol qProdX qProdY qTrans d0 temp : ℝ) : ℝ :=
  kFwd * (qMol / (qProdX * qProdY)) * qTrans * Real.exp (-d0 / temp)

/-- Definitional unfolding of `dissocDetailedBalanceRate`. -/
lemma dissocDetailedBalanceRate_def (kFwd qMol qProdX qProdY qTrans d0 temp : ℝ) :
    dissocDetailedBalanceRate kFwd qMol qProdX qProdY qTrans d0 temp =
      kFwd * (qMol / (qProdX * qProdY)) * qTrans * Real.exp (-d0 / temp) := rfl

/-- Evaluation rule for `dissocDetailedBalanceRate`. -/
@[simp, grind =]
lemma dissocDetailedBalanceRate_apply (kFwd qMol qProdX qProdY qTrans d0 temp : ℝ) :
    dissocDetailedBalanceRate kFwd qMol qProdX qProdY qTrans d0 temp =
      kFwd * (qMol / (qProdX * qProdY)) * qTrans * Real.exp (-d0 / temp) := rfl

/-- Strict positivity of `dissocDetailedBalanceRate` for positive rate and partition factors. -/
theorem dissocDetailedBalanceRate_pos {kFwd qMol qProdX qProdY qTrans d0 temp : ℝ}
    (hk : 0 < kFwd) (hqM : 0 < qMol) (hqX : 0 < qProdX) (hqY : 0 < qProdY) (hqT : 0 < qTrans) :
    0 < dissocDetailedBalanceRate kFwd qMol qProdX qProdY qTrans d0 temp := by
  rw [dissocDetailedBalanceRate_apply]; positivity

/-- Nonnegativity of `dissocDetailedBalanceRate` for nonnegative rate and partition factors. -/
theorem dissocDetailedBalanceRate_nonneg {kFwd qMol qProdX qProdY qTrans d0 temp : ℝ}
    (hk : 0 ≤ kFwd) (hqM : 0 ≤ qMol) (hqX : 0 ≤ qProdX) (hqY : 0 ≤ qProdY) (hqT : 0 ≤ qTrans) :
    0 ≤ dissocDetailedBalanceRate kFwd qMol qProdX qProdY qTrans d0 temp := by
  rw [dissocDetailedBalanceRate_apply]; positivity

/-- Mass-action cancellation for dissociation–recombination detailed balance. -/
theorem dissocDetailedBalanceRate_eq_zero_of_saha
    (kFwd qMol qProdX qProdY qTrans d0 temp nMol nX nY : ℝ)
    (hqX : qProdX ≠ 0) (hqY : qProdY ≠ 0)
    (hsaha : nX * nY * qMol * qTrans * Real.exp (-d0 / temp) = nMol * (qProdX * qProdY)) :
    dissocDetailedBalanceRate kFwd qMol qProdX qProdY qTrans d0 temp * nX * nY -
      kFwd * nMol = 0 := by
  rw [dissocDetailedBalanceRate_apply]; field_simp
  have hexp : Real.exp (-(d0 / temp)) = Real.exp (-d0 / temp) := by rw [neg_div]
  rw [hexp]; linear_combination kFwd * hsaha

/-- Detailed-balance backward electron-impact ionization rate
`k_b = k_f * (Q_i / (Q_{i^+} * Q_{e^-}))`. -/
noncomputable def eiiDetailedBalanceRate (kFwd qAtom qIon qElec : ℝ) : ℝ :=
  kFwd * (qAtom / (qIon * qElec))

/-- Definitional unfolding of `eiiDetailedBalanceRate`. -/
lemma eiiDetailedBalanceRate_def (kFwd qAtom qIon qElec : ℝ) :
    eiiDetailedBalanceRate kFwd qAtom qIon qElec = kFwd * (qAtom / (qIon * qElec)) := rfl

/-- Evaluation rule for `eiiDetailedBalanceRate`. -/
@[simp, grind =]
lemma eiiDetailedBalanceRate_apply (kFwd qAtom qIon qElec : ℝ) :
    eiiDetailedBalanceRate kFwd qAtom qIon qElec = kFwd * (qAtom / (qIon * qElec)) := rfl

/-- Strict positivity of `eiiDetailedBalanceRate` for positive rate and partition weights. -/
theorem eiiDetailedBalanceRate_pos {kFwd qAtom qIon qElec : ℝ}
    (hk : 0 < kFwd) (hqA : 0 < qAtom) (hqI : 0 < qIon) (hqE : 0 < qElec) :
    0 < eiiDetailedBalanceRate kFwd qAtom qIon qElec := by
  rw [eiiDetailedBalanceRate_apply]; exact mul_pos hk (div_pos hqA (mul_pos hqI hqE))

/-- Nonnegativity of `eiiDetailedBalanceRate` for nonnegative parameters. -/
theorem eiiDetailedBalanceRate_nonneg {kFwd qAtom qIon qElec : ℝ}
    (hk : 0 ≤ kFwd) (hqA : 0 ≤ qAtom) (hqI : 0 ≤ qIon) (hqE : 0 ≤ qElec) :
    0 ≤ eiiDetailedBalanceRate kFwd qAtom qIon qElec := by
  rw [eiiDetailedBalanceRate_apply]; exact mul_nonneg hk (div_nonneg hqA (mul_nonneg hqI hqE))

/-- Mass-action cancellation for electron-impact ionization and three-body recombination. -/
theorem eiiDetailedBalanceRate_eq_zero_of_saha
    (kFwd qAtom qIon qElec nAtom nIon nElec : ℝ) (hqI : qIon ≠ 0) (hqE : qElec ≠ 0)
    (hsaha : nIon * nElec * qAtom = nAtom * (qIon * qElec)) :
    eiiDetailedBalanceRate kFwd qAtom qIon qElec * nIon * nElec - kFwd * nAtom = 0 := by
  rw [eiiDetailedBalanceRate_apply]; field_simp; linear_combination kFwd * hsaha

/-- Detailed-balance backward charge-exchange rate
`k_b = k_f * (Q_{E^+} * Q_M / (Q_E * Q_{M^+}))`. -/
noncomputable def ceDetailedBalanceRate (kFwd qEPlus qM qE qMPlus : ℝ) : ℝ :=
  kFwd * (qEPlus * qM / (qE * qMPlus))

/-- Definitional unfolding of `ceDetailedBalanceRate`. -/
lemma ceDetailedBalanceRate_def (kFwd qEPlus qM qE qMPlus : ℝ) :
    ceDetailedBalanceRate kFwd qEPlus qM qE qMPlus = kFwd * (qEPlus * qM / (qE * qMPlus)) := rfl

/-- Evaluation rule for `ceDetailedBalanceRate`. -/
@[simp, grind =]
lemma ceDetailedBalanceRate_apply (kFwd qEPlus qM qE qMPlus : ℝ) :
    ceDetailedBalanceRate kFwd qEPlus qM qE qMPlus = kFwd * (qEPlus * qM / (qE * qMPlus)) := rfl

/-- Strict positivity of `ceDetailedBalanceRate` for positive rate and partition weights. -/
theorem ceDetailedBalanceRate_pos {kFwd qEPlus qM qE qMPlus : ℝ}
    (hk : 0 < kFwd) (hqEP : 0 < qEPlus) (hqM : 0 < qM) (hqE : 0 < qE) (hqMP : 0 < qMPlus) :
    0 < ceDetailedBalanceRate kFwd qEPlus qM qE qMPlus := by
  rw [ceDetailedBalanceRate_apply]; exact mul_pos hk (div_pos (mul_pos hqEP hqM) (mul_pos hqE hqMP))

/-- Nonnegativity of `ceDetailedBalanceRate` for nonnegative parameters. -/
theorem ceDetailedBalanceRate_nonneg {kFwd qEPlus qM qE qMPlus : ℝ}
    (hk : 0 ≤ kFwd) (hqEP : 0 ≤ qEPlus) (hqM : 0 ≤ qM) (hqE : 0 ≤ qE) (hqMP : 0 ≤ qMPlus) :
    0 ≤ ceDetailedBalanceRate kFwd qEPlus qM qE qMPlus := by
  rw [ceDetailedBalanceRate_apply]
  exact mul_nonneg hk (div_nonneg (mul_nonneg hqEP hqM) (mul_nonneg hqE hqMP))

/-- Equilibrium flux cancellation for charge exchange. -/
theorem ceDetailedBalanceRate_eq_zero_of_equilibrium
    (kFwd qEPlus qM qE qMPlus nAtom nM nE nMPlus : ℝ) (hqE : qE ≠ 0) (hqMP : qMPlus ≠ 0)
    (heq : nMPlus * nE * (qEPlus * qM) = nAtom * nM * (qE * qMPlus)) :
    ceDetailedBalanceRate kFwd qEPlus qM qE qMPlus * nMPlus * nE - kFwd * nAtom * nM = 0 := by
  rw [ceDetailedBalanceRate_apply]; field_simp; linear_combination kFwd * heq

/-- Radiative optical escape factor `Λ(λ)`: optically thick (`0`) in the VUV regime
`λ < 200` nm and optically thin (`1`) for `λ ≥ 200` nm. -/
noncomputable def opticalEscapeFactor (wavelengthNm : ℝ) : ℝ :=
  if wavelengthNm < 200 then 0 else 1

/-- Definitional unfolding of `opticalEscapeFactor`. -/
lemma opticalEscapeFactor_def (wavelengthNm : ℝ) :
    opticalEscapeFactor wavelengthNm = if wavelengthNm < 200 then 0 else 1 := rfl

/-- Evaluation rule for `opticalEscapeFactor`. -/
@[simp, grind =]
lemma opticalEscapeFactor_apply (wavelengthNm : ℝ) :
    opticalEscapeFactor wavelengthNm = if wavelengthNm < 200 then 0 else 1 := rfl

/-- In the VUV regime `λ < 200` nm, the optical escape factor vanishes. -/
theorem opticalEscapeFactor_of_lt {wavelengthNm : ℝ} (h : wavelengthNm < 200) :
    opticalEscapeFactor wavelengthNm = 0 := by
  rw [opticalEscapeFactor_apply, ite_eq_left_iff]; exact fun hnot => False.elim (hnot h)

/-- Outside the VUV regime (`200 ≤ λ`), the optical escape factor equals `1`. -/
theorem opticalEscapeFactor_of_ge {wavelengthNm : ℝ} (h : 200 ≤ wavelengthNm) :
    opticalEscapeFactor wavelengthNm = 1 := by
  rw [opticalEscapeFactor_apply, ite_eq_right_iff]; exact fun hlt => False.elim ((not_lt.mpr h) hlt)

/-- Nonnegativity of `opticalEscapeFactor` across all wavelengths. -/
theorem opticalEscapeFactor_nonneg (wavelengthNm : ℝ) : 0 ≤ opticalEscapeFactor wavelengthNm := by
  rw [opticalEscapeFactor_apply]; split_ifs <;> norm_num

/-- Upper bound `opticalEscapeFactor λ ≤ 1` across all wavelengths. -/
theorem opticalEscapeFactor_le_one (wavelengthNm : ℝ) : opticalEscapeFactor wavelengthNm ≤ 1 := by
  rw [opticalEscapeFactor_apply]; split_ifs <;> norm_num

/-- Evaluation of `opticalEscapeFactor` at the lower spectral endpoint of each diatomic air
band system: optically thick (`0`) at the VUV onset of `O2` Schumann–Runge (`175` nm) and
optically thin (`1`) across all remaining air bands (`λ_min ≥ 200` nm). -/
theorem opticalEscapeFactor_band_lower (b : DiatomicBandId) :
    opticalEscapeFactor b.wavelengthRangeNm.1 = if b = .o2SchumannRunge then 0 else 1 := by
  cases b <;>
    simp only [diatomicBandId_wavelengthRangeNm_def, opticalEscapeFactor_apply] <;>
    norm_num

/-! ### Collisional-Radiative Master Equation Source Terms -/

/-- Net heavy-particle impact excitation (HPIE) production rate `(dN_i / dt)_{HPIE}` for
electronic level `i`. -/
noncomputable def hpieTerm {l mHeavy : ℕ} (R : CollisionalRates l mHeavy)
    (n : Fin l → ℝ) (i : Fin l) : ℝ :=
  ∑ M : Fin mHeavy,
    ((∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        (R.hpieRate M j i / R.avogadro) * n j * R.heavyDensity M) -
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        (R.hpieRate M i j / R.avogadro) * n i * R.heavyDensity M))

/-- Definitional unfolding of `hpieTerm`. -/
lemma hpieTerm_def {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (n : Fin l → ℝ) (i : Fin l) :
    hpieTerm R n i = ∑ M : Fin mHeavy,
      ((∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
          (R.hpieRate M j i / R.avogadro) * n j * R.heavyDensity M) -
        (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
          (R.hpieRate M i j / R.avogadro) * n i * R.heavyDensity M)) := rfl

/-- Evaluation rule for `hpieTerm`. -/
@[simp, grind =]
lemma hpieTerm_apply {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (n : Fin l → ℝ) (i : Fin l) :
    hpieTerm R n i = ∑ M : Fin mHeavy,
      ((∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
          (R.hpieRate M j i / R.avogadro) * n j * R.heavyDensity M) -
        (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
          (R.hpieRate M i j / R.avogadro) * n i * R.heavyDensity M)) := rfl

/-- Net electron impact excitation (EIE) production rate `(dN_i / dt)_{EIE}` for
electronic level `i`. -/
noncomputable def eieTerm {l mHeavy : ℕ} (R : CollisionalRates l mHeavy)
    (n : Fin l → ℝ) (i : Fin l) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
      (R.eieRate j i / R.avogadro) * n j * R.electronDensity) -
    (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
      (R.eieRate i j / R.avogadro) * n i * R.electronDensity)

/-- Definitional unfolding of `eieTerm`. -/
lemma eieTerm_def {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (n : Fin l → ℝ) (i : Fin l) :
    eieTerm R n i =
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
          (R.eieRate j i / R.avogadro) * n j * R.electronDensity) -
        (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
          (R.eieRate i j / R.avogadro) * n i * R.electronDensity) := rfl

/-- Evaluation rule for `eieTerm`. -/
@[simp, grind =]
lemma eieTerm_apply {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (n : Fin l → ℝ) (i : Fin l) :
    eieTerm R n i =
      (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
          (R.eieRate j i / R.avogadro) * n j * R.electronDensity) -
        (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
          (R.eieRate i j / R.avogadro) * n i * R.electronDensity) := rfl

/-- Net heavy-particle impact dissociation (HPID) production rate `(dN_i / dt)_{HPID}` for
electronic level `i`. -/
noncomputable def hpidTerm {l mHeavy : ℕ} (R : CollisionalRates l mHeavy)
    (n : Fin l → ℝ) (i : Fin l) : ℝ :=
  (∑ M : Fin mHeavy,
      (R.hpidBackward M i / R.avogadro) *
        R.dissocDensityX * R.dissocDensityY * R.heavyDensity M) -
    (∑ M : Fin mHeavy, (R.hpidForward M i / R.avogadro) * n i * R.heavyDensity M)

/-- Definitional unfolding of `hpidTerm`. -/
lemma hpidTerm_def {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (n : Fin l → ℝ) (i : Fin l) :
    hpidTerm R n i =
      (∑ M : Fin mHeavy,
          (R.hpidBackward M i / R.avogadro) *
            R.dissocDensityX * R.dissocDensityY * R.heavyDensity M) -
        (∑ M : Fin mHeavy, (R.hpidForward M i / R.avogadro) * n i * R.heavyDensity M) := rfl

/-- Evaluation rule for `hpidTerm`. -/
@[simp, grind =]
lemma hpidTerm_apply {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (n : Fin l → ℝ) (i : Fin l) :
    hpidTerm R n i =
      (∑ M : Fin mHeavy,
          (R.hpidBackward M i / R.avogadro) *
            R.dissocDensityX * R.dissocDensityY * R.heavyDensity M) -
        (∑ M : Fin mHeavy, (R.hpidForward M i / R.avogadro) * n i * R.heavyDensity M) := rfl

/-- Net electron impact dissociation (EID) production rate `(dN_i / dt)_{EID}` for
electronic level `i`. -/
noncomputable def eidTerm {l mHeavy : ℕ} (R : CollisionalRates l mHeavy)
    (n : Fin l → ℝ) (i : Fin l) : ℝ :=
  (R.eidBackward i / R.avogadro) * R.dissocDensityX * R.dissocDensityY * R.electronDensity -
    (R.eidForward i / R.avogadro) * n i * R.electronDensity

/-- Definitional unfolding of `eidTerm`. -/
lemma eidTerm_def {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (n : Fin l → ℝ) (i : Fin l) :
    eidTerm R n i =
      (R.eidBackward i / R.avogadro) * R.dissocDensityX * R.dissocDensityY * R.electronDensity -
        (R.eidForward i / R.avogadro) * n i * R.electronDensity := rfl

/-- Evaluation rule for `eidTerm`. -/
@[simp, grind =]
lemma eidTerm_apply {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (n : Fin l → ℝ) (i : Fin l) :
    eidTerm R n i =
      (R.eidBackward i / R.avogadro) * R.dissocDensityX * R.dissocDensityY * R.electronDensity -
        (R.eidForward i / R.avogadro) * n i * R.electronDensity := rfl

/-- Net spontaneous bound-bound radiative transition (RT) production rate `(dN_i / dt)_{RT}`
for electronic level `i`. -/
noncomputable def rtTerm {l mHeavy : ℕ} (R : CollisionalRates l mHeavy)
    (n : Fin l → ℝ) (i : Fin l) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j => i < j), R.escapeFactor j i * R.rtRate j i * n j) -
    (∑ j ∈ Finset.univ.filter (fun j => j < i), R.escapeFactor i j * R.rtRate i j * n i)

/-- Definitional unfolding of `rtTerm`. -/
lemma rtTerm_def {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (n : Fin l → ℝ) (i : Fin l) :
    rtTerm R n i =
      (∑ j ∈ Finset.univ.filter (fun j => i < j), R.escapeFactor j i * R.rtRate j i * n j) -
        (∑ j ∈ Finset.univ.filter (fun j => j < i), R.escapeFactor i j * R.rtRate i j * n i) := rfl

/-- Evaluation rule for `rtTerm`. -/
@[simp, grind =]
lemma rtTerm_apply {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (n : Fin l → ℝ) (i : Fin l) :
    rtTerm R n i =
      (∑ j ∈ Finset.univ.filter (fun j => i < j), R.escapeFactor j i * R.rtRate j i * n j) -
        (∑ j ∈ Finset.univ.filter (fun j => j < i), R.escapeFactor i j * R.rtRate i j * n i) := rfl

/-- Net electron impact ionization (EII) production rate `(dN_i / dt)_{EII}` for
electronic level `i`. -/
noncomputable def eiiTerm {l mHeavy : ℕ} (R : CollisionalRates l mHeavy)
    (n : Fin l → ℝ) (i : Fin l) : ℝ :=
  (R.eiiBackward i / R.avogadro) * R.ionDensity * R.electronDensity * R.electronDensity -
    (R.eiiForward i / R.avogadro) * n i * R.electronDensity

/-- Definitional unfolding of `eiiTerm`. -/
lemma eiiTerm_def {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (n : Fin l → ℝ) (i : Fin l) :
    eiiTerm R n i =
      (R.eiiBackward i / R.avogadro) * R.ionDensity * R.electronDensity * R.electronDensity -
        (R.eiiForward i / R.avogadro) * n i * R.electronDensity := rfl

/-- Evaluation rule for `eiiTerm`. -/
@[simp, grind =]
lemma eiiTerm_apply {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (n : Fin l → ℝ) (i : Fin l) :
    eiiTerm R n i =
      (R.eiiBackward i / R.avogadro) * R.ionDensity * R.electronDensity * R.electronDensity -
        (R.eiiForward i / R.avogadro) * n i * R.electronDensity := rfl

/-- Net charge exchange (CE) production rate `(dN_i / dt)_{CE}` for electronic level `i`. -/
noncomputable def ceTerm {l mHeavy : ℕ} (R : CollisionalRates l mHeavy)
    (n : Fin l → ℝ) (i : Fin l) : ℝ :=
  (R.ceBackward i / R.avogadro) * R.ceIonDensity * R.ceNeutralDensity -
    (R.ceForward i / R.avogadro) * n i * (∑ M : Fin mHeavy, R.heavyDensity M)

/-- Definitional unfolding of `ceTerm`. -/
lemma ceTerm_def {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (n : Fin l → ℝ) (i : Fin l) :
    ceTerm R n i = (R.ceBackward i / R.avogadro) * R.ceIonDensity * R.ceNeutralDensity -
      (R.ceForward i / R.avogadro) * n i * (∑ M : Fin mHeavy, R.heavyDensity M) := rfl

/-- Evaluation rule for `ceTerm`. -/
@[simp, grind =]
lemma ceTerm_apply {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (n : Fin l → ℝ) (i : Fin l) :
    ceTerm R n i = (R.ceBackward i / R.avogadro) * R.ceIonDensity * R.ceNeutralDensity -
      (R.ceForward i / R.avogadro) * n i * (∑ M : Fin mHeavy, R.heavyDensity M) := rfl

/-- Total collisional-radiative master equation rate `dN_i / dt` summing HPIE, EIE, HPID, EID,
RT, EII, and CE source terms. -/
noncomputable def crMasterRate {l mHeavy : ℕ} (R : CollisionalRates l mHeavy)
    (n : Fin l → ℝ) (i : Fin l) : ℝ :=
  hpieTerm R n i + eieTerm R n i + hpidTerm R n i + eidTerm R n i +
    rtTerm R n i + eiiTerm R n i + ceTerm R n i

/-- Definitional unfolding of `crMasterRate`. -/
lemma crMasterRate_def {l mHeavy : ℕ} (R : CollisionalRates l mHeavy)
    (n : Fin l → ℝ) (i : Fin l) :
    crMasterRate R n i = hpieTerm R n i + eieTerm R n i + hpidTerm R n i + eidTerm R n i +
      rtTerm R n i + eiiTerm R n i + ceTerm R n i := rfl

/-- Evaluation rule for `crMasterRate`. -/
@[simp, grind =]
lemma crMasterRate_apply {l mHeavy : ℕ} (R : CollisionalRates l mHeavy)
    (n : Fin l → ℝ) (i : Fin l) :
    crMasterRate R n i = hpieTerm R n i + eieTerm R n i + hpidTerm R n i + eidTerm R n i +
      rtTerm R n i + eiiTerm R n i + ceTerm R n i := rfl

/-- Ground-state number density closure `N_{i=0} = N_{total} - ∑_{i ≥ 1} N_i`. -/
noncomputable def groundStateClosure {l mHeavy : ℕ} (R : CollisionalRates l mHeavy)
    (n : Fin l → ℝ) : ℝ :=
  R.totalDensity - ∑ i : Fin l, if i.val = 0 then 0 else n i

/-- Definitional unfolding of `groundStateClosure`. -/
lemma groundStateClosure_def {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (n : Fin l → ℝ) :
    groundStateClosure R n = R.totalDensity - ∑ i : Fin l, if i.val = 0 then 0 else n i := rfl

/-- Evaluation rule for `groundStateClosure`. -/
@[simp, grind =]
lemma groundStateClosure_apply {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (n : Fin l → ℝ) :
    groundStateClosure R n = R.totalDensity - ∑ i : Fin l, if i.val = 0 then 0 else n i := rfl

/-- Total number density conservation `∑_i N_i = N_{total}` holds if and only if the ground-state
population satisfies `N_0 = groundStateClosure R n`. -/
theorem sum_eq_totalDensity_iff_groundStateClosure {l mHeavy : ℕ}
    (R : CollisionalRates l mHeavy) (n : Fin l → ℝ) (hl : 0 < l) :
    ∑ i : Fin l, n i = R.totalDensity ↔ n ⟨0, hl⟩ = groundStateClosure R n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  rw [groundStateClosure_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, zero_add]
  exact eq_sub_iff_add_eq.symm

/-- Detailed-balance vanishing of heavy-particle impact excitation: when HPIE rates satisfy
detailed balance with partition weights `Q` (`0 < Q j`) and populations satisfy
`n v * Q u = n u * Q v`, `hpieTerm R n i = 0` for every level `i`. -/
theorem hpieTerm_eq_zero_of_detailedBalance {l mHeavy : ℕ}
    (R : CollisionalRates l mHeavy) (n Q : Fin l → ℝ) (i : Fin l) (hQpos : ∀ j : Fin l, 0 < Q j)
    (hdb : ∀ (M : Fin mHeavy) (u v : Fin l),
      R.hpieRate M v u = detailedBalanceRate (R.hpieRate M u v) (Q u) (Q v))
    (hn : ∀ u v : Fin l, n v * Q u = n u * Q v) :
    hpieTerm R n i = 0 := by
  rw [hpieTerm_apply]
  refine Finset.sum_eq_zero fun M _ => ?_
  rw [sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hQj : Q j ≠ 0 := (hQpos j).ne'
  rw [hdb M i j, detailedBalanceRate_apply]
  by_cases hav : R.avogadro = 0
  · simp [hav]
  · field_simp; linear_combination R.hpieRate M i j * R.heavyDensity M * (hn i j)

/-- Detailed-balance vanishing of electron impact excitation: when EIE rates satisfy detailed
balance with partition weights `Q` (`0 < Q j`) and populations satisfy `n v * Q u = n u * Q v`,
`eieTerm R n i = 0` for every level `i`. -/
theorem eieTerm_eq_zero_of_detailedBalance {l mHeavy : ℕ}
    (R : CollisionalRates l mHeavy) (n Q : Fin l → ℝ) (i : Fin l) (hQpos : ∀ j : Fin l, 0 < Q j)
    (hdb : ∀ u v : Fin l, R.eieRate v u = detailedBalanceRate (R.eieRate u v) (Q u) (Q v))
    (hn : ∀ u v : Fin l, n v * Q u = n u * Q v) :
    eieTerm R n i = 0 := by
  rw [eieTerm_apply, sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hQj : Q j ≠ 0 := (hQpos j).ne'
  rw [hdb i j, detailedBalanceRate_apply]
  by_cases hav : R.avogadro = 0
  · simp [hav]
  · field_simp; linear_combination R.eieRate i j * R.electronDensity * (hn i j)

/-- Total particle conservation across bound levels for heavy-particle impact excitation:
`∑_i (dN_i / dt)_{HPIE} = 0` for arbitrary rate constants and populations. -/
theorem sum_hpieTerm_eq_zero {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (n : Fin l → ℝ) :
    ∑ i : Fin l, hpieTerm R n i = 0 := by
  simp only [hpieTerm_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun M _ => ?_
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  · simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte, Ne.symm hij]

/-- Total particle conservation across bound levels for electron impact excitation:
`∑_i (dN_i / dt)_{EIE} = 0` for arbitrary rate constants and populations. -/
theorem sum_eieTerm_eq_zero {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (n : Fin l → ℝ) :
    ∑ i : Fin l, eieTerm R n i = 0 := by
  simp only [eieTerm_apply, Finset.sum_sub_distrib, sub_eq_zero, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  · simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte, Ne.symm hij]

/-! ### Quasi-Steady-State (QSS) Matrix System `R n = b` -/

/-- Physical nonnegativity predicate for collisional-radiative rate coefficients, escape
factors, partner species densities, upper partition ratio, and strict positivity of Avogadro's
number. -/
def CollisionalRates.IsNonneg {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) : Prop :=
  (∀ M i j, 0 ≤ R.hpieRate M i j) ∧ (∀ i j, 0 ≤ R.eieRate i j) ∧
  (∀ M i, 0 ≤ R.hpidForward M i) ∧ (∀ M i, 0 ≤ R.hpidBackward M i) ∧
  (∀ i, 0 ≤ R.eidForward i) ∧ (∀ i, 0 ≤ R.eidBackward i) ∧
  (∀ i j, 0 ≤ R.rtRate i j) ∧ (∀ i j, 0 ≤ R.escapeFactor i j) ∧
  (∀ i, 0 ≤ R.eiiForward i) ∧ (∀ i, 0 ≤ R.eiiBackward i) ∧
  (∀ i, 0 ≤ R.ceForward i) ∧ (∀ i, 0 ≤ R.ceBackward i) ∧
  (∀ M, 0 ≤ R.heavyDensity M) ∧ 0 ≤ R.electronDensity ∧
  0 ≤ R.dissocDensityX ∧ 0 ≤ R.dissocDensityY ∧ 0 ≤ R.ionDensity ∧
  0 ≤ R.ceIonDensity ∧ 0 ≤ R.ceNeutralDensity ∧ 0 ≤ R.totalDensity ∧
  0 ≤ R.upperPartitionRatio ∧ 0 < R.avogadro

/-- Definitional unfolding of `CollisionalRates.IsNonneg`. -/
lemma collisionalRates_isNonneg_def {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) :
    R.IsNonneg ↔
      (∀ M i j, 0 ≤ R.hpieRate M i j) ∧ (∀ i j, 0 ≤ R.eieRate i j) ∧
      (∀ M i, 0 ≤ R.hpidForward M i) ∧ (∀ M i, 0 ≤ R.hpidBackward M i) ∧
      (∀ i, 0 ≤ R.eidForward i) ∧ (∀ i, 0 ≤ R.eidBackward i) ∧
      (∀ i j, 0 ≤ R.rtRate i j) ∧ (∀ i j, 0 ≤ R.escapeFactor i j) ∧
      (∀ i, 0 ≤ R.eiiForward i) ∧ (∀ i, 0 ≤ R.eiiBackward i) ∧
      (∀ i, 0 ≤ R.ceForward i) ∧ (∀ i, 0 ≤ R.ceBackward i) ∧
      (∀ M, 0 ≤ R.heavyDensity M) ∧ 0 ≤ R.electronDensity ∧
      0 ≤ R.dissocDensityX ∧ 0 ≤ R.dissocDensityY ∧ 0 ≤ R.ionDensity ∧
      0 ≤ R.ceIonDensity ∧ 0 ≤ R.ceNeutralDensity ∧ 0 ≤ R.totalDensity ∧
      0 ≤ R.upperPartitionRatio ∧ 0 < R.avogadro := Iff.rfl

/-- Simplification rule for `CollisionalRates.IsNonneg`. -/
@[simp, grind =]
lemma collisionalRates_isNonneg_iff {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) :
    R.IsNonneg ↔
      (∀ M i j, 0 ≤ R.hpieRate M i j) ∧ (∀ i j, 0 ≤ R.eieRate i j) ∧
      (∀ M i, 0 ≤ R.hpidForward M i) ∧ (∀ M i, 0 ≤ R.hpidBackward M i) ∧
      (∀ i, 0 ≤ R.eidForward i) ∧ (∀ i, 0 ≤ R.eidBackward i) ∧
      (∀ i j, 0 ≤ R.rtRate i j) ∧ (∀ i j, 0 ≤ R.escapeFactor i j) ∧
      (∀ i, 0 ≤ R.eiiForward i) ∧ (∀ i, 0 ≤ R.eiiBackward i) ∧
      (∀ i, 0 ≤ R.ceForward i) ∧ (∀ i, 0 ≤ R.ceBackward i) ∧
      (∀ M, 0 ≤ R.heavyDensity M) ∧ 0 ≤ R.electronDensity ∧
      0 ≤ R.dissocDensityX ∧ 0 ≤ R.dissocDensityY ∧ 0 ≤ R.ionDensity ∧
      0 ≤ R.ceIonDensity ∧ 0 ≤ R.ceNeutralDensity ∧ 0 ≤ R.totalDensity ∧
      0 ≤ R.upperPartitionRatio ∧ 0 < R.avogadro := Iff.rfl

/-- Quasi-steady-state (QSS) coefficient matrix `R : Matrix (Fin l) (Fin l) ℝ`:
row `0` encodes number-density closure (including truncated upper electronic partition ratio),
and rows `i > 0` encode the linear collisional-radiative rate coefficients acting on `n`. -/
noncomputable def crMatrix {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) :
    Matrix (Fin l) (Fin l) ℝ :=
  Matrix.of fun i j =>
    if i.val = 0 then if j.val + 1 < l then 1 else 1 + R.upperPartitionRatio
    else if j = i then
      - (∑ m ∈ Finset.univ.filter (fun m => m ≠ i),
          ∑ M : Fin mHeavy, R.hpieRate M i m / R.avogadro * R.heavyDensity M) -
        (∑ m ∈ Finset.univ.filter (fun m => m ≠ i),
          R.eieRate i m / R.avogadro * R.electronDensity) -
        (∑ M : Fin mHeavy, R.hpidForward M i / R.avogadro * R.heavyDensity M) -
        R.eidForward i / R.avogadro * R.electronDensity -
        (∑ m ∈ Finset.univ.filter (fun m => m < i), R.escapeFactor i m * R.rtRate i m) -
        R.eiiForward i / R.avogadro * R.electronDensity -
        R.ceForward i / R.avogadro * (∑ M : Fin mHeavy, R.heavyDensity M)
    else if i < j then
      (∑ M : Fin mHeavy, R.hpieRate M j i / R.avogadro * R.heavyDensity M) +
        R.eieRate j i / R.avogadro * R.electronDensity + R.escapeFactor j i * R.rtRate j i
    else
      (∑ M : Fin mHeavy, R.hpieRate M j i / R.avogadro * R.heavyDensity M) +
        R.eieRate j i / R.avogadro * R.electronDensity

/-- Definitional unfolding of `crMatrix`. -/
lemma crMatrix_def {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) :
    crMatrix R = Matrix.of fun i j =>
      if i.val = 0 then if j.val + 1 < l then 1 else 1 + R.upperPartitionRatio
      else if j = i then
        - (∑ m ∈ Finset.univ.filter (fun m => m ≠ i),
            ∑ M : Fin mHeavy, R.hpieRate M i m / R.avogadro * R.heavyDensity M) -
          (∑ m ∈ Finset.univ.filter (fun m => m ≠ i),
            R.eieRate i m / R.avogadro * R.electronDensity) -
          (∑ M : Fin mHeavy, R.hpidForward M i / R.avogadro * R.heavyDensity M) -
          R.eidForward i / R.avogadro * R.electronDensity -
          (∑ m ∈ Finset.univ.filter (fun m => m < i), R.escapeFactor i m * R.rtRate i m) -
          R.eiiForward i / R.avogadro * R.electronDensity -
          R.ceForward i / R.avogadro * (∑ M : Fin mHeavy, R.heavyDensity M)
      else if i < j then
        (∑ M : Fin mHeavy, R.hpieRate M j i / R.avogadro * R.heavyDensity M) +
          R.eieRate j i / R.avogadro * R.electronDensity + R.escapeFactor j i * R.rtRate j i
      else
        (∑ M : Fin mHeavy, R.hpieRate M j i / R.avogadro * R.heavyDensity M) +
          R.eieRate j i / R.avogadro * R.electronDensity := rfl

/-- Entrywise evaluation rule for `crMatrix`. -/
@[simp, grind =]
lemma crMatrix_apply {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (i j : Fin l) :
    crMatrix R i j =
      if i.val = 0 then if j.val + 1 < l then 1 else 1 + R.upperPartitionRatio
      else if j = i then
        - (∑ m ∈ Finset.univ.filter (fun m => m ≠ i),
            ∑ M : Fin mHeavy, R.hpieRate M i m / R.avogadro * R.heavyDensity M) -
          (∑ m ∈ Finset.univ.filter (fun m => m ≠ i),
            R.eieRate i m / R.avogadro * R.electronDensity) -
          (∑ M : Fin mHeavy, R.hpidForward M i / R.avogadro * R.heavyDensity M) -
          R.eidForward i / R.avogadro * R.electronDensity -
          (∑ m ∈ Finset.univ.filter (fun m => m < i), R.escapeFactor i m * R.rtRate i m) -
          R.eiiForward i / R.avogadro * R.electronDensity -
          R.ceForward i / R.avogadro * (∑ M : Fin mHeavy, R.heavyDensity M)
      else if i < j then
        (∑ M : Fin mHeavy, R.hpieRate M j i / R.avogadro * R.heavyDensity M) +
          R.eieRate j i / R.avogadro * R.electronDensity + R.escapeFactor j i * R.rtRate j i
      else
        (∑ M : Fin mHeavy, R.hpieRate M j i / R.avogadro * R.heavyDensity M) +
          R.eieRate j i / R.avogadro * R.electronDensity := rfl

/-- Quasi-steady-state (QSS) right-hand-side source vector `b : Fin l → ℝ`:
row `0` equals `N_{total}`, and rows `i > 0` contain the negated recombination and association
source rates independent of the unknown bound-level populations `n`. -/
noncomputable def crSourceVec {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) : Fin l → ℝ :=
  fun i => if i.val = 0 then R.totalDensity
    else
      - (∑ M : Fin mHeavy,
          (R.hpidBackward M i / R.avogadro) *
            R.dissocDensityX * R.dissocDensityY * R.heavyDensity M) -
        (R.eidBackward i / R.avogadro) * R.dissocDensityX * R.dissocDensityY * R.electronDensity -
        (R.eiiBackward i / R.avogadro) * R.ionDensity * R.electronDensity * R.electronDensity -
        (R.ceBackward i / R.avogadro) * R.ceIonDensity * R.ceNeutralDensity

/-- Definitional unfolding of `crSourceVec`. -/
lemma crSourceVec_def {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) :
    crSourceVec R = fun i => if i.val = 0 then R.totalDensity
      else
        - (∑ M : Fin mHeavy,
            (R.hpidBackward M i / R.avogadro) *
              R.dissocDensityX * R.dissocDensityY * R.heavyDensity M) -
          (R.eidBackward i / R.avogadro) * R.dissocDensityX * R.dissocDensityY * R.electronDensity -
          (R.eiiBackward i / R.avogadro) * R.ionDensity * R.electronDensity * R.electronDensity -
          (R.ceBackward i / R.avogadro) * R.ceIonDensity * R.ceNeutralDensity := rfl

/-- Evaluation rule for `crSourceVec`. -/
@[simp, grind =]
lemma crSourceVec_apply {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (i : Fin l) :
    crSourceVec R i = if i.val = 0 then R.totalDensity
      else
        - (∑ M : Fin mHeavy,
            (R.hpidBackward M i / R.avogadro) *
              R.dissocDensityX * R.dissocDensityY * R.heavyDensity M) -
          (R.eidBackward i / R.avogadro) * R.dissocDensityX * R.dissocDensityY * R.electronDensity -
          (R.eiiBackward i / R.avogadro) * R.ionDensity * R.electronDensity * R.electronDensity -
          (R.ceBackward i / R.avogadro) * R.ceIonDensity * R.ceNeutralDensity := rfl

/-- Exact algebraic identity linking the excited-state rows (`0 < i.val`) of the QSS linear
system `crMatrix R *ᵥ n - crSourceVec R` to the master equation production rate
`crMasterRate R n i`. -/
theorem crMasterRate_eq_mulVec_sub {l mHeavy : ℕ} (R : CollisionalRates l mHeavy)
    (n : Fin l → ℝ) {i : Fin l} (hi : 0 < i.val) :
    crMasterRate R n i = (Matrix.mulVec (crMatrix R) n) i - crSourceVec R i := by
  have hi0 : i.val ≠ 0 := hi.ne'
  have hpt (j : Fin l) :
      crMatrix R i j * n j =
        (if j = i then crMatrix R i i * n i else 0) +
          (if j ≠ i then
            ((∑ M : Fin mHeavy, R.hpieRate M j i / R.avogadro * R.heavyDensity M) +
              R.eieRate j i / R.avogadro * R.electronDensity) * n j else 0) +
          (if i < j then (R.escapeFactor j i * R.rtRate j i) * n j else 0) := by
    by_cases hji : j = i
    · rw [hji]; simp only [↓reduceIte, ne_eq, not_true_eq_false, lt_self_iff_false, add_zero]
    · rw [crMatrix_apply]; simp only [hi0, ↓reduceIte, hji, ne_eq, not_false_eq_true, zero_add]
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte]; ring
      · simp only [hij, ↓reduceIte, add_zero]
  have hmul_row :
      (Matrix.mulVec (crMatrix R) n) i =
        crMatrix R i i * n i +
          (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
            ((∑ M : Fin mHeavy, R.hpieRate M j i / R.avogadro * R.heavyDensity M) +
              R.eieRate j i / R.avogadro * R.electronDensity) * n j) +
          (∑ j ∈ Finset.univ.filter (fun j => i < j),
            (R.escapeFactor j i * R.rtRate j i) * n j) := by
    calc (Matrix.mulVec (crMatrix R) n) i = ∑ j : Fin l, crMatrix R i j * n j := rfl
      _ = ∑ j : Fin l, ((if j = i then crMatrix R i i * n i else 0) +
            (if j ≠ i then ((∑ M : Fin mHeavy, R.hpieRate M j i / R.avogadro * R.heavyDensity M) +
              R.eieRate j i / R.avogadro * R.electronDensity) * n j else 0) +
            (if i < j then (R.escapeFactor j i * R.rtRate j i) * n j else 0)) :=
          Finset.sum_congr rfl fun j _ => hpt j
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            ← Finset.sum_filter]
  rw [hmul_row, crMatrix_apply]
  simp only [hi0, ↓reduceIte, crSourceVec_apply, crMasterRate_apply, hpieTerm_apply, eieTerm_apply,
    hpidTerm_apply, eidTerm_apply, rtTerm_apply, eiiTerm_apply, ceTerm_apply]
  simp only [mul_right_comm _ (n _), Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ.filter (fun j => j ≠ i))]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ.filter (fun j => j ≠ i))]
  simp only [← Finset.sum_mul, Finset.sum_add_distrib, add_mul]
  ring

/-- General row-`0` identity for `crMatrix R *ᵥ n` including the truncated upper electronic
partition ratio `upperPartitionRatio`. -/
theorem crMatrix_mulVec_zero_row {l mHeavy : ℕ} (R : CollisionalRates l mHeavy)
    (n : Fin l → ℝ) (hl : 0 < l) :
    (Matrix.mulVec (crMatrix R) n) ⟨0, hl⟩ =
      (∑ j : Fin l, n j) + R.upperPartitionRatio * n ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  let last : Fin (m + 1) := Fin.last m
  have hpt (j : Fin (m + 1)) :
      crMatrix R 0 j * n j = n j + (if j = last then R.upperPartitionRatio * n last else 0) := by
    rw [crMatrix_apply]; simp only [Fin.val_zero, ↓reduceIte]
    by_cases hj : j = last
    · subst hj
      have hnot : ¬ (last.val + 1 < m + 1) := by simp [last]
      simp only [hnot, ↓reduceIte]; ring
    · have hj_lt : j.val + 1 < m + 1 := Nat.succ_lt_succ (Fin.val_lt_last hj)
      simp only [hj_lt, ↓reduceIte, one_mul, hj, add_zero]
  calc (Matrix.mulVec (crMatrix R) n) ⟨0, hl⟩ = ∑ j : Fin (m + 1), crMatrix R 0 j * n j := rfl
    _ = ∑ j : Fin (m + 1), (n j + (if j = last then R.upperPartitionRatio * n last else 0)) :=
        Finset.sum_congr rfl fun j _ => hpt j
    _ = (∑ j : Fin (m + 1), n j) +
          R.upperPartitionRatio * n ⟨m + 1 - 1, Nat.sub_lt hl zero_lt_one⟩ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl

/-- Equivalence between the QSS matrix equation `crMatrix R *ᵥ n = crSourceVec R` (when `0 < l`
and `R.upperPartitionRatio = 0`) and the coupled system of total number-density conservation plus
zero master-equation net production rates across all excited levels `i > 0`. -/
theorem crMatrix_mulVec_eq_iff {l mHeavy : ℕ} (R : CollisionalRates l mHeavy)
    (hl : 0 < l) (hup : R.upperPartitionRatio = 0) (n : Fin l → ℝ) :
    Matrix.mulVec (crMatrix R) n = crSourceVec R ↔
      (∑ j : Fin l, n j = R.totalDensity) ∧ ∀ i : Fin l, 0 < i.val → crMasterRate R n i = 0 := by
  rw [funext_iff]
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · have h0 := h ⟨0, hl⟩
      rw [crMatrix_mulVec_zero_row R n hl, hup, zero_mul, add_zero, crSourceVec_apply] at h0
      exact h0
    · rw [crMasterRate_eq_mulVec_sub R n hi, h i, sub_self]
  · rintro ⟨hsum, hexc⟩ i
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hi_eq : i = ⟨0, hl⟩ := Fin.ext hi0
      subst hi_eq
      rw [crMatrix_mulVec_zero_row R n hl, hup, zero_mul, add_zero, crSourceVec_apply]
      exact hsum
    · have hi_eq := crMasterRate_eq_mulVec_sub R n hipos
      rw [hexc i hipos] at hi_eq
      exact sub_eq_zero.mp hi_eq.symm

/-! ### Sign Structure, Column Diagonal Dominance, and M-Matrix Inverse-Positivity -/

/-- Off-diagonal entries in excited rows (`0 < i.val`, `j ≠ i`) of `crMatrix R` are
nonnegative under physical nonnegativity assumptions. -/
theorem crMatrix_offDiag_nonneg {l mHeavy : ℕ} (R : CollisionalRates l mHeavy)
    (hR : R.IsNonneg) {i j : Fin l} (hi : 0 < i.val) (hij : j ≠ i) :
    0 ≤ crMatrix R i j := by
  rw [collisionalRates_isNonneg_iff] at hR
  rcases hR with ⟨hhpie, heie, _, _, _, _, hrt, hesc, _, _, _, _, hM, he, _, _, _, _, _, _, _, hav⟩
  have hav_le : 0 ≤ R.avogadro := hav.le
  rw [crMatrix_apply]; simp only [hi.ne', ↓reduceIte, hij]
  split_ifs
  · exact add_nonneg (add_nonneg
      (Finset.sum_nonneg fun M _ => mul_nonneg (div_nonneg (hhpie M j i) hav_le) (hM M))
      (mul_nonneg (div_nonneg (heie j i) hav_le) he)) (mul_nonneg (hesc j i) (hrt j i))
  · exact add_nonneg
      (Finset.sum_nonneg fun M _ => mul_nonneg (div_nonneg (hhpie M j i) hav_le) (hM M))
      (mul_nonneg (div_nonneg (heie j i) hav_le) he)

/-- Diagonal entries in excited rows (`0 < i.val`) of `crMatrix R` are nonpositive under
physical nonnegativity assumptions. -/
theorem crMatrix_diag_nonpos {l mHeavy : ℕ} (R : CollisionalRates l mHeavy)
    (hR : R.IsNonneg) {i : Fin l} (hi : 0 < i.val) :
    crMatrix R i i ≤ 0 := by
  rw [collisionalRates_isNonneg_iff] at hR
  rcases hR with ⟨hhpie, heie, hhpidF, _, heidF, _, hrt, hesc, heiiF, _, hceF, _, hM, he, _, _,
    _, _, _, _, _, hav⟩
  have hav_le : 0 ≤ R.avogadro := hav.le
  rw [crMatrix_apply]; simp only [hi.ne', ↓reduceIte]
  have ht1 : 0 ≤ ∑ m ∈ Finset.univ.filter (fun m => m ≠ i),
      ∑ M : Fin mHeavy, R.hpieRate M i m / R.avogadro * R.heavyDensity M :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun M _ =>
      mul_nonneg (div_nonneg (hhpie M i m) hav_le) (hM M)
  have ht2 : 0 ≤ ∑ m ∈ Finset.univ.filter (fun m => m ≠ i),
      R.eieRate i m / R.avogadro * R.electronDensity :=
    Finset.sum_nonneg fun m _ => mul_nonneg (div_nonneg (heie i m) hav_le) he
  have ht3 : 0 ≤ ∑ M : Fin mHeavy, R.hpidForward M i / R.avogadro * R.heavyDensity M :=
    Finset.sum_nonneg fun M _ => mul_nonneg (div_nonneg (hhpidF M i) hav_le) (hM M)
  have ht4 : 0 ≤ R.eidForward i / R.avogadro * R.electronDensity :=
    mul_nonneg (div_nonneg (heidF i) hav_le) he
  have ht5 : 0 ≤ ∑ m ∈ Finset.univ.filter (fun m => m < i), R.escapeFactor i m * R.rtRate i m :=
    Finset.sum_nonneg fun m _ => mul_nonneg (hesc i m) (hrt i m)
  have ht6 : 0 ≤ R.eiiForward i / R.avogadro * R.electronDensity :=
    mul_nonneg (div_nonneg (heiiF i) hav_le) he
  have ht7 : 0 ≤ R.ceForward i / R.avogadro * (∑ M : Fin mHeavy, R.heavyDensity M) :=
    mul_nonneg (div_nonneg (hceF i) hav_le) (Finset.sum_nonneg fun M _ => hM M)
  linarith

/-- Excited-row entries (`0 < i.val`) of `crSourceVec R` are nonpositive under physical
nonnegativity assumptions. -/
theorem crSourceVec_excited_nonpos {l mHeavy : ℕ} (R : CollisionalRates l mHeavy)
    (hR : R.IsNonneg) {i : Fin l} (hi : 0 < i.val) :
    crSourceVec R i ≤ 0 := by
  rw [collisionalRates_isNonneg_iff] at hR
  rcases hR with ⟨_, _, _, hhpidB, _, heidB, _, _, _, heiiB, _, hceB, hM, he, hx, hy, hion,
    hceI, hceN, _, _, hav⟩
  have hav_le : 0 ≤ R.avogadro := hav.le
  rw [crSourceVec_apply]; simp only [hi.ne', ↓reduceIte]
  have hs1 : 0 ≤ ∑ M : Fin mHeavy,
      (R.hpidBackward M i / R.avogadro) * R.dissocDensityX * R.dissocDensityY * R.heavyDensity M :=
    Finset.sum_nonneg fun M _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (hhpidB M i) hav_le) hx) hy) (hM M)
  have hs2 : 0 ≤ (R.eidBackward i / R.avogadro) *
      R.dissocDensityX * R.dissocDensityY * R.electronDensity :=
    mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (heidB i) hav_le) hx) hy) he
  have hs3 : 0 ≤ (R.eiiBackward i / R.avogadro) *
      R.ionDensity * R.electronDensity * R.electronDensity :=
    mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (heiiB i) hav_le) hion) he) he
  have hs4 : 0 ≤ (R.ceBackward i / R.avogadro) * R.ceIonDensity * R.ceNeutralDensity :=
    mul_nonneg (mul_nonneg (div_nonneg (hceB i) hav_le) hceI) hceN
  linarith

/-- Total outward sink rate from electronic level `i` directly to the ground state `0` or to
dissociation, ionization, and charge-exchange continuum channels. -/
noncomputable def levelSinkRate {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (i : Fin l) : ℝ :=
  let i0 : Fin l := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  (∑ M : Fin mHeavy, R.hpieRate M i i0 / R.avogadro * R.heavyDensity M) +
    R.eieRate i i0 / R.avogadro * R.electronDensity + R.escapeFactor i i0 * R.rtRate i i0 +
    (∑ M : Fin mHeavy, R.hpidForward M i / R.avogadro * R.heavyDensity M) +
    R.eidForward i / R.avogadro * R.electronDensity +
    R.eiiForward i / R.avogadro * R.electronDensity +
    R.ceForward i / R.avogadro * (∑ M : Fin mHeavy, R.heavyDensity M)

/-- Definitional unfolding of `levelSinkRate`. -/
lemma levelSinkRate_def {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (i : Fin l) :
    levelSinkRate R i =
      let i0 : Fin l := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
      (∑ M : Fin mHeavy, R.hpieRate M i i0 / R.avogadro * R.heavyDensity M) +
        R.eieRate i i0 / R.avogadro * R.electronDensity + R.escapeFactor i i0 * R.rtRate i i0 +
        (∑ M : Fin mHeavy, R.hpidForward M i / R.avogadro * R.heavyDensity M) +
        R.eidForward i / R.avogadro * R.electronDensity +
        R.eiiForward i / R.avogadro * R.electronDensity +
        R.ceForward i / R.avogadro * (∑ M : Fin mHeavy, R.heavyDensity M) := rfl

/-- Evaluation rule for `levelSinkRate`. -/
@[simp, grind =]
lemma levelSinkRate_apply {l mHeavy : ℕ} (R : CollisionalRates l mHeavy) (i : Fin l) :
    levelSinkRate R i =
      let i0 : Fin l := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
      (∑ M : Fin mHeavy, R.hpieRate M i i0 / R.avogadro * R.heavyDensity M) +
        R.eieRate i i0 / R.avogadro * R.electronDensity + R.escapeFactor i i0 * R.rtRate i i0 +
        (∑ M : Fin mHeavy, R.hpidForward M i / R.avogadro * R.heavyDensity M) +
        R.eidForward i / R.avogadro * R.electronDensity +
        R.eiiForward i / R.avogadro * R.electronDensity +
        R.ceForward i / R.avogadro * (∑ M : Fin mHeavy, R.heavyDensity M) := rfl

/-- Negated excited-state submatrix `M_exc = -R_{1..m, 1..m}` acting on the excited-state
populations `(N_1, ..., N_m)`. -/
noncomputable def excitedNegCRMatrix {m mHeavy : ℕ} (R : CollisionalRates (m + 1) mHeavy) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => -crMatrix R i.succ j.succ

/-- Definitional unfolding of `excitedNegCRMatrix`. -/
lemma excitedNegCRMatrix_def {m mHeavy : ℕ} (R : CollisionalRates (m + 1) mHeavy) :
    excitedNegCRMatrix R = Matrix.of fun i j => -crMatrix R i.succ j.succ := rfl

/-- Entrywise evaluation rule for `excitedNegCRMatrix`. -/
@[simp, grind =]
lemma excitedNegCRMatrix_apply {m mHeavy : ℕ} (R : CollisionalRates (m + 1) mHeavy) (i j : Fin m) :
    excitedNegCRMatrix R i j = -crMatrix R i.succ j.succ := rfl

/-- Z-matrix property of `excitedNegCRMatrix R`: all off-diagonal entries are nonpositive. -/
theorem excitedNegCRMatrix_offDiag_nonpos {m mHeavy : ℕ}
    (R : CollisionalRates (m + 1) mHeavy) (hR : R.IsNonneg) {i j : Fin m} (hij : i ≠ j) :
    excitedNegCRMatrix R i j ≤ 0 := by
  rw [excitedNegCRMatrix_apply, neg_nonpos]
  exact crMatrix_offDiag_nonneg R hR (Fin.succ_pos i) (Fin.succ_inj.ne.mpr hij.symm)

private lemma sum_filter_ne_succ {m : ℕ} (f : Fin (m + 1) → ℝ) (j : Fin m) :
    ∑ p ∈ Finset.univ.filter (fun p => p ≠ j.succ), f p =
      f 0 + ∑ i ∈ Finset.univ.filter (fun i => i ≠ j), f i.succ := by
  have h0 : (0 : Fin (m + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  simp only [Finset.sum_filter, Fin.sum_univ_succ, ne_eq, h0, not_false_eq_true, ↓reduceIte,
    Fin.succ_inj]

private lemma sum_filter_lt_succ {m : ℕ} (f : Fin (m + 1) → ℝ) (j : Fin m) :
    ∑ p ∈ Finset.univ.filter (fun p => p < j.succ), f p =
      f 0 + ∑ i ∈ Finset.univ.filter (fun i => i < j), f i.succ := by
  simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.succ_pos, ↓reduceIte, Fin.succ_lt_succ_iff]

/-- Exact column-sum conservation identity for `excitedNegCRMatrix R`: internal excited-state
transitions telescope across rows `1, ..., m`, leaving precisely the outward sink rate
`levelSinkRate R j.succ` to the ground state and continuum channels. -/
theorem sum_excitedNegCRMatrix_col {m mHeavy : ℕ}
    (R : CollisionalRates (m + 1) mHeavy) (j : Fin m) :
    ∑ i : Fin m, excitedNegCRMatrix R i j = levelSinkRate R j.succ := by
  have hk0 : j.succ.val ≠ 0 := Nat.succ_ne_zero j.val
  have hpt (i : Fin m) :
      crMatrix R i.succ j.succ =
        (if i = j then crMatrix R j.succ j.succ else 0) +
          (if i ≠ j then
            ((∑ M : Fin mHeavy, R.hpieRate M j.succ i.succ / R.avogadro * R.heavyDensity M) +
              R.eieRate j.succ i.succ / R.avogadro * R.electronDensity) else 0) +
          (if i < j then R.escapeFactor j.succ i.succ * R.rtRate j.succ i.succ else 0) := by
    by_cases hij : i = j
    · rw [hij]; simp only [↓reduceIte, ne_eq, not_true_eq_false, lt_self_iff_false, add_zero]
    · rw [crMatrix_apply]
      have hi0 : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val
      have hik_ne : j.succ ≠ i.succ := Fin.succ_inj.ne.mpr (Ne.symm hij)
      simp only [hi0, ↓reduceIte, hij, hik_ne, ne_eq, not_false_eq_true, zero_add]
      by_cases hij_lt : i < j
      · simp only [Fin.succ_lt_succ_iff.mpr hij_lt, hij_lt, ↓reduceIte]
      · have hik_not_lt : ¬ (i.succ < j.succ) := fun h => hij_lt (Fin.succ_lt_succ_iff.mp h)
        simp only [hik_not_lt, hij_lt, ↓reduceIte, add_zero]
  have hcol_split :
      (∑ i : Fin m, crMatrix R i.succ j.succ) =
        crMatrix R j.succ j.succ +
          (∑ i ∈ Finset.univ.filter (fun i => i ≠ j),
            ((∑ M : Fin mHeavy, R.hpieRate M j.succ i.succ / R.avogadro * R.heavyDensity M) +
              R.eieRate j.succ i.succ / R.avogadro * R.electronDensity)) +
          (∑ i ∈ Finset.univ.filter (fun i => i < j),
            R.escapeFactor j.succ i.succ * R.rtRate j.succ i.succ) := by
    calc (∑ i : Fin m, crMatrix R i.succ j.succ)
        = ∑ i : Fin m, ((if i = j then crMatrix R j.succ j.succ else 0) +
            (if i ≠ j then
              ((∑ M : Fin mHeavy, R.hpieRate M j.succ i.succ / R.avogadro * R.heavyDensity M) +
                R.eieRate j.succ i.succ / R.avogadro * R.electronDensity) else 0) +
            (if i < j then R.escapeFactor j.succ i.succ * R.rtRate j.succ i.succ else 0)) :=
          Finset.sum_congr rfl fun i _ => hpt i
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            ← Finset.sum_filter]
  have hneg_sum :
      ∑ i : Fin m, excitedNegCRMatrix R i j = - ∑ i : Fin m, crMatrix R i.succ j.succ := by
    simp_rw [excitedNegCRMatrix_apply, Finset.sum_neg_distrib]
  rw [hneg_sum, hcol_split, crMatrix_apply]
  simp only [hk0, ↓reduceIte]
  rw [sum_filter_ne_succ (fun p => ∑ M : Fin mHeavy,
    R.hpieRate M j.succ p / R.avogadro * R.heavyDensity M) j,
    sum_filter_ne_succ (fun p => R.eieRate j.succ p / R.avogadro * R.electronDensity) j,
    sum_filter_lt_succ (fun p => R.escapeFactor j.succ p * R.rtRate j.succ p) j,
    Finset.sum_add_distrib, levelSinkRate_apply]
  have hk0_fin : (⟨0, Nat.zero_lt_of_lt j.succ.isLt⟩ : Fin (m + 1)) = 0 := rfl
  rw [hk0_fin]; ring

/-- Strict column diagonal dominance of `excitedNegCRMatrix R` whenever each excited level has
strictly positive coupling to the ground state or continuum sinks. -/
theorem excitedNegCRMatrix_strictColDiagDom {m mHeavy : ℕ}
    (R : CollisionalRates (m + 1) mHeavy) (hR : R.IsNonneg)
    (hsink : ∀ i : Fin (m + 1), 0 < i.val → 0 < levelSinkRate R i) (j : Fin m) :
    ∑ i ∈ Finset.univ.erase j, ‖excitedNegCRMatrix R i j‖ < ‖excitedNegCRMatrix R j j‖ := by
  have hoff_norm :
      ∑ i ∈ Finset.univ.erase j, ‖excitedNegCRMatrix R i j‖ =
        - ∑ i ∈ Finset.univ.erase j, excitedNegCRMatrix R i j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi =>
      Real.norm_of_nonpos (excitedNegCRMatrix_offDiag_nonpos R hR (Finset.ne_of_mem_erase hi))
  have hcol_eq :
      excitedNegCRMatrix R j j + ∑ i ∈ Finset.univ.erase j, excitedNegCRMatrix R i j =
        levelSinkRate R j.succ := by
    rw [← sum_excitedNegCRMatrix_col R j]
    exact Finset.add_sum_erase Finset.univ (fun i => excitedNegCRMatrix R i j) (Finset.mem_univ j)
  have hcol_pos :
      0 < excitedNegCRMatrix R j j + ∑ i ∈ Finset.univ.erase j, excitedNegCRMatrix R i j := by
    rw [hcol_eq]; exact hsink j.succ (Fin.succ_pos j)
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase j, ‖excitedNegCRMatrix R i j‖ :=
    Finset.sum_nonneg fun i _ => norm_nonneg _
  have hdiag_pos : 0 < excitedNegCRMatrix R j j := by linarith
  rw [Real.norm_of_nonneg hdiag_pos.le]; linarith

/-- Nonsingularity (`det ≠ 0`) of `excitedNegCRMatrix R` under strict column diagonal
dominance. -/
theorem excitedNegCRMatrix_det_ne_zero {m mHeavy : ℕ}
    (R : CollisionalRates (m + 1) mHeavy) (hR : R.IsNonneg)
    (hsink : ∀ i : Fin (m + 1), 0 < i.val → 0 < levelSinkRate R i) :
    Matrix.det (excitedNegCRMatrix R) ≠ 0 :=
  det_ne_zero_of_sum_col_lt_diag (excitedNegCRMatrix_strictColDiagDom R hR hsink)

/-- General M-matrix inverse-positivity theorem: if a real matrix `M` has nonpositive
off-diagonal entries (`i ≠ j → M i j ≤ 0`) and strictly positive column sums (`0 < ∑ i, M i j`),
then `M *ᵥ v ≥ 0` implies `v ≥ 0` entrywise. -/
theorem mulVec_nonneg_of_offDiag_nonpos_of_colSum_pos
    {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (hoff : ∀ i j, i ≠ j → M i j ≤ 0)
    (hcol : ∀ j, 0 < ∑ i : ι, M i j) (v : ι → ℝ) (hv : ∀ i, 0 ≤ (M *ᵥ v) i) :
    ∀ j, 0 ≤ v j := by
  classical
  by_contra! hneg
  obtain ⟨j₀, hj₀⟩ := hneg
  set S : Finset ι := Finset.univ.filter (fun j => v j < 0)
  set Sc : Finset ι := Finset.univ.filter (fun j => ¬ (v j < 0))
  have hS_ne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  have hsum_nonneg : 0 ≤ ∑ i ∈ S, (M *ᵥ v) i := Finset.sum_nonneg fun i _ => hv i
  have hdecomp :
      ∑ i ∈ S, (M *ᵥ v) i =
        (∑ j ∈ S, (∑ i ∈ S, M i j) * v j) + (∑ j ∈ Sc, ∑ i ∈ S, M i j * v j) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => v j < 0)]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_mul]
  have hterm2_nonpos : ∑ j ∈ Sc, ∑ i ∈ S, M i j * v j ≤ 0 := by
    refine Finset.sum_nonpos fun j hj => Finset.sum_nonpos fun i hi => ?_
    have hj_not : ¬ (v j < 0) := (Finset.mem_filter.mp hj).2
    have hij : i ≠ j := fun h => hj_not (h ▸ (Finset.mem_filter.mp hi).2)
    exact mul_nonpos_of_nonpos_of_nonneg (hoff i j hij) (not_lt.mp hj_not)
  have hterm1_neg : ∑ j ∈ S, (∑ i ∈ S, M i j) * v j < 0 := by
    have hlt : ∑ j ∈ S, (∑ i ∈ S, M i j) * v j < ∑ _j ∈ S, (0 : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty hS_ne fun j hj => ?_
      have hj_neg : v j < 0 := (Finset.mem_filter.mp hj).2
      have hcol_S : 0 < ∑ i ∈ S, M i j := by
        have hsplit : (∑ i ∈ S, M i j) + (∑ i ∈ Sc, M i j) = ∑ i : ι, M i j :=
          Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => v i < 0) (fun i => M i j)
        have hcompl : ∑ i ∈ Sc, M i j ≤ 0 :=
          Finset.sum_nonpos fun i hi => hoff i j fun h => (Finset.mem_filter.mp hi).2 (h ▸ hj_neg)
        linarith [hcol j]
      exact mul_neg_of_pos_of_neg hcol_S hj_neg
    simpa only [Finset.sum_const_zero] using hlt
  linarith

/-- Inverse-positivity of the negated excited-state CR matrix `excitedNegCRMatrix R`:
if `(excitedNegCRMatrix R *ᵥ v) i ≥ 0` for all excited states `i`, then `v j ≥ 0` for all `j`. -/
theorem excitedNegCRMatrix_mulVec_nonneg {m mHeavy : ℕ}
    (R : CollisionalRates (m + 1) mHeavy) (hR : R.IsNonneg)
    (hsink : ∀ i : Fin (m + 1), 0 < i.val → 0 < levelSinkRate R i)
    (v : Fin m → ℝ) (hv : ∀ i : Fin m, 0 ≤ (excitedNegCRMatrix R *ᵥ v) i) :
    ∀ j : Fin m, 0 ≤ v j := by
  refine mulVec_nonneg_of_offDiag_nonpos_of_colSum_pos (excitedNegCRMatrix R)
    (fun _ _ hij => excitedNegCRMatrix_offDiag_nonpos R hR hij) (fun j => ?_) v hv
  rw [sum_excitedNegCRMatrix_col]; exact hsink j.succ (Fin.succ_pos j)

/-- Entrywise nonnegativity of the inverse excited-state CR matrix `(excitedNegCRMatrix R)⁻¹`. -/
theorem excitedNegCRMatrix_inv_entry_nonneg {m mHeavy : ℕ}
    (R : CollisionalRates (m + 1) mHeavy) (hR : R.IsNonneg)
    (hsink : ∀ i : Fin (m + 1), 0 < i.val → 0 < levelSinkRate R i) (i j : Fin m) :
    0 ≤ (excitedNegCRMatrix R)⁻¹ i j := by
  classical
  set M : Matrix (Fin m) (Fin m) ℝ := excitedNegCRMatrix R
  have hdet : IsUnit (Matrix.det M) :=
    isUnit_iff_ne_zero.mpr (excitedNegCRMatrix_det_ne_zero R hR hsink)
  have hmul : M *ᵥ (M⁻¹ *ᵥ Pi.single j (1 : ℝ)) = Pi.single j (1 : ℝ) := by
    rw [Matrix.mulVec_mulVec (Pi.single j (1 : ℝ)) M M⁻¹, Matrix.mul_nonsing_inv M hdet,
      Matrix.one_mulVec]
  have hnonneg : ∀ k : Fin m, 0 ≤ (M⁻¹ *ᵥ Pi.single j (1 : ℝ)) k := by
    refine excitedNegCRMatrix_mulVec_nonneg R hR hsink _ fun k => ?_
    rw [hmul]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  simpa [Matrix.mulVec_single] using hnonneg i

private lemma excitedNegCRMatrix_mulVec_iff {m mHeavy : ℕ}
    (R : CollisionalRates (m + 1) mHeavy) (hdet : IsUnit (Matrix.det (excitedNegCRMatrix R)))
    (n₀ : ℝ) (cExc bExc nExc : Fin m → ℝ) :
    excitedNegCRMatrix R *ᵥ nExc = n₀ • cExc + bExc ↔
      nExc = n₀ • ((excitedNegCRMatrix R)⁻¹ *ᵥ cExc) + ((excitedNegCRMatrix R)⁻¹ *ᵥ bExc) := by
  set M : Matrix (Fin m) (Fin m) ℝ := excitedNegCRMatrix R
  constructor
  · intro h
    calc nExc = (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ nExc := (Matrix.one_mulVec nExc).symm
      _ = (M⁻¹ * M) *ᵥ nExc := by rw [Matrix.nonsing_inv_mul M hdet]
      _ = M⁻¹ *ᵥ (M *ᵥ nExc) := (Matrix.mulVec_mulVec nExc M⁻¹ M).symm
      _ = n₀ • (M⁻¹ *ᵥ cExc) + (M⁻¹ *ᵥ bExc) := by rw [h, Matrix.mulVec_add, Matrix.mulVec_smul]
  · intro h
    rw [h, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec cExc M M⁻¹, Matrix.mulVec_mulVec bExc M M⁻¹,
      Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec, Matrix.one_mulVec]

private lemma crMatrix_mulVec_solve {m mHeavy : ℕ}
    (R : CollisionalRates (m + 1) mHeavy) (hR : R.IsNonneg)
    (hsink : ∀ i : Fin (m + 1), 0 < i.val → 0 < levelSinkRate R i) (b : Fin (m + 1) → ℝ) :
    ∃ nStar : Fin (m + 1) → ℝ,
      (∀ n : Fin (m + 1) → ℝ, Matrix.mulVec (crMatrix R) n = b ↔ n = nStar) ∧
      (0 ≤ b 0 → (∀ i : Fin (m + 1), 0 < i.val → b i = 0) →
        ∀ i : Fin (m + 1), 0 ≤ nStar i) := by
  set M : Matrix (Fin m) (Fin m) ℝ := excitedNegCRMatrix R
  have hdet : IsUnit (Matrix.det M) :=
    isUnit_iff_ne_zero.mpr (excitedNegCRMatrix_det_ne_zero R hR hsink)
  set alpha : ℝ := crMatrix R 0 0
  set w : Fin m → ℝ := fun j => crMatrix R 0 j.succ
  set cExc : Fin m → ℝ := fun i => crMatrix R i.succ 0
  set bExc : Fin m → ℝ := fun i => -b i.succ
  set u : Fin m → ℝ := M⁻¹ *ᵥ cExc
  set v₀ : Fin m → ℝ := M⁻¹ *ᵥ bExc
  have hMu : M *ᵥ u = cExc := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec cExc M M⁻¹, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  have hu_nonneg : ∀ j : Fin m, 0 ≤ u j := by
    refine excitedNegCRMatrix_mulVec_nonneg R hR hsink u fun i => ?_
    rw [hMu]; exact crMatrix_offDiag_nonneg R hR (Fin.succ_pos i) (Fin.succ_ne_zero i).symm
  have hup_nonneg : 0 ≤ R.upperPartitionRatio := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hw_nonneg : ∀ j : Fin m, 0 ≤ w j := fun j => by
    have h : w j = if j.succ.val + 1 < m + 1 then 1 else 1 + R.upperPartitionRatio := rfl
    rw [h]; split_ifs <;> linarith only [hup_nonneg]
  have halpha_ge : 1 ≤ alpha := by
    have h :
        alpha = if (0 : Fin (m + 1)).val + 1 < m + 1 then 1 else 1 + R.upperPartitionRatio := rfl
    rw [h]; split_ifs <;> linarith only [hup_nonneg]
  have hdenom_pos : 0 < alpha + w ⬝ᵥ u := by
    have hwu : 0 ≤ w ⬝ᵥ u := Finset.sum_nonneg fun j _ => mul_nonneg (hw_nonneg j) (hu_nonneg j)
    linarith only [halpha_ge, hwu]
  have hdenom_ne : alpha + w ⬝ᵥ u ≠ 0 := hdenom_pos.ne'
  set n₀Star : ℝ := (b 0 - w ⬝ᵥ v₀) / (alpha + w ⬝ᵥ u)
  set nExcStar : Fin m → ℝ := n₀Star • u + v₀
  set nStar : Fin (m + 1) → ℝ := Fin.cases n₀Star nExcStar
  have hsys_iff (n : Fin (m + 1) → ℝ) :
      Matrix.mulVec (crMatrix R) n = b ↔
        n 0 = n₀Star ∧ (fun j : Fin m => n j.succ) = n 0 • u + v₀ := by
    have hrow0 :
        (Matrix.mulVec (crMatrix R) n) 0 = alpha * n 0 + w ⬝ᵥ (fun j : Fin m => n j.succ) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; rfl
    have hrowExc : (∀ i : Fin m, (Matrix.mulVec (crMatrix R) n) i.succ = b i.succ) ↔
        M *ᵥ (fun j : Fin m => n j.succ) = n 0 • cExc + bExc := by
      simp only [funext_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, M, excitedNegCRMatrix_apply, cExc, bExc]
      refine forall_congr' fun i => ?_
      simp_rw [neg_mul, Finset.sum_neg_distrib]
      constructor <;> intro h <;> linarith only [h]
    rw [funext_iff, Fin.forall_fin_succ, hrow0, hrowExc,
      excitedNegCRMatrix_mulVec_iff R hdet (n 0) cExc bExc]
    change alpha * n 0 + w ⬝ᵥ (fun j : Fin m => n j.succ) = b 0 ∧
        (fun j : Fin m => n j.succ) = n 0 • u + v₀ ↔
      n 0 = n₀Star ∧ (fun j : Fin m => n j.succ) = n 0 • u + v₀
    constructor
    · rintro ⟨h0, hexc⟩
      refine ⟨?_, hexc⟩
      rw [hexc, dotProduct_add, dotProduct_smul, smul_eq_mul] at h0
      rw [eq_div_iff hdenom_ne]; linarith only [h0]
    · rintro ⟨h0, hexc⟩
      refine ⟨?_, hexc⟩
      rw [hexc, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hmul : n 0 * (alpha + w ⬝ᵥ u) = b 0 - w ⬝ᵥ v₀ := (eq_div_iff hdenom_ne).mp h0
      rw [mul_comm] at hmul; linarith only [hmul]
  refine ⟨nStar, fun n => ?_, fun hb0 hbExc i => ?_⟩
  · constructor
    · intro hn
      rw [hsys_iff] at hn
      ext k; cases k using Fin.cases with
      | zero => exact hn.1
      | succ j => have hj := congrFun hn.2 j; rw [hn.1] at hj; exact hj
    · rintro rfl; rw [hsys_iff]; exact ⟨rfl, rfl⟩
  · have hbExc_zero : bExc = 0 := by
      ext j; simp only [bExc, Pi.zero_apply, neg_eq_zero]; exact hbExc j.succ (Fin.succ_pos j)
    have hv₀_zero : v₀ = 0 := by dsimp [v₀]; rw [hbExc_zero, Matrix.mulVec_zero]
    have hn0_nonneg : 0 ≤ n₀Star := by
      dsimp [n₀Star]; rw [hv₀_zero, dotProduct_zero, sub_zero]
      exact div_nonneg hb0 hdenom_pos.le
    cases i using Fin.cases with
    | zero => exact hn0_nonneg
    | succ j =>
      simp only [nStar, Fin.cases_succ, nExcStar, hv₀_zero, add_zero, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg hn0_nonneg (hu_nonneg j)

/-- Unique solvability of `crMatrix R *ᵥ n = b` for arbitrary right-hand side `b : Fin l → ℝ`
whenever `R` satisfies physical nonnegativity and every excited level has positive coupling to
the ground state or continuum sinks. -/
theorem crMatrix_existsUnique_mulVec {l mHeavy : ℕ} (R : CollisionalRates l mHeavy)
    (hR : R.IsNonneg) (hsink : ∀ i : Fin l, 0 < i.val → 0 < levelSinkRate R i) (b : Fin l → ℝ) :
    ∃! n : Fin l → ℝ, Matrix.mulVec (crMatrix R) n = b := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact ⟨Fin.elim0, funext fun i => i.elim0, fun _ _ => funext fun i => i.elim0⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    obtain ⟨nStar, huniq, _⟩ := crMatrix_mulVec_solve R hR hsink b
    exact ⟨nStar, (huniq nStar).mpr rfl, fun n hn => (huniq n).mp hn⟩

/-- Unique solvability of the quasi-steady-state system `crMatrix R *ᵥ n = crSourceVec R`. -/
theorem crQSS_existsUnique_solution {l mHeavy : ℕ} (R : CollisionalRates l mHeavy)
    (hR : R.IsNonneg) (hsink : ∀ i : Fin l, 0 < i.val → 0 < levelSinkRate R i) :
    ∃! n : Fin l → ℝ, Matrix.mulVec (crMatrix R) n = crSourceVec R :=
  crMatrix_existsUnique_mulVec R hR hsink (crSourceVec R)

/-- Nonnegativity of QSS electronic-state populations under pure excitation (`crSourceVec R i = 0`
for all excited levels `i > 0` and `0 ≤ R.totalDensity`). -/
theorem crQSS_solution_nonneg_of_pureExcitation {l mHeavy : ℕ}
    (R : CollisionalRates l mHeavy) (hR : R.IsNonneg)
    (hsink : ∀ i : Fin l, 0 < i.val → 0 < levelSinkRate R i)
    (hpure : ∀ i : Fin l, 0 < i.val → crSourceVec R i = 0)
    {n : Fin l → ℝ} (hn : Matrix.mulVec (crMatrix R) n = crSourceVec R) :
    ∀ i : Fin l, 0 ≤ n i := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · intro i; exact i.elim0
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    obtain ⟨nStar, huniq, hnonneg⟩ := crMatrix_mulVec_solve R hR hsink (crSourceVec R)
    obtain rfl : n = nStar := (huniq n).mp hn
    have hb0 : 0 ≤ crSourceVec R 0 := by
      rw [crSourceVec_apply]; simp only [Fin.val_zero, ↓reduceIte]
      exact hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact hnonneg hb0 hpure

/-! ### Benchmark Instantiation on Two-Level Atomic Nitrogen (`sampleNitrogenCRRates`) -/

private lemma sampleN_hpie (M : Fin 1) (i j : Fin 2) :
    sampleNitrogenCRRates.hpieRate M i j =
      if i == j then 0 else if i.val < j.val then 1.0e11 else 2.5e11 := rfl
private lemma sampleN_eie (i j : Fin 2) :
    sampleNitrogenCRRates.eieRate i j =
      if i == j then 0 else if i.val < j.val then 5.0e12 else 1.25e13 := rfl
private lemma sampleN_rt (i j : Fin 2) :
    sampleNitrogenCRRates.rtRate i j = if i.val > j.val then 1.0e8 else 0 := rfl
private lemma sampleN_eiiF (i : Fin 2) :
    sampleNitrogenCRRates.eiiForward i = if i.val == 1 then 3.0e10 else 1.0e6 := rfl
private lemma sampleN_hM (M : Fin 1) : sampleNitrogenCRRates.heavyDensity M = (1.0e18 : ℝ) := rfl
private lemma sampleN_he : sampleNitrogenCRRates.electronDensity = (1.0e17 : ℝ) := rfl
private lemma sampleN_hesc (a b : Fin 2) : sampleNitrogenCRRates.escapeFactor a b = (1 : ℝ) := rfl
private lemma sampleN_hhpid (M : Fin 1) (a : Fin 2) :
    sampleNitrogenCRRates.hpidForward M a = (1.0e8 : ℝ) := rfl
private lemma sampleN_heid (a : Fin 2) : sampleNitrogenCRRates.eidForward a = (2.0e9 : ℝ) := rfl
private lemma sampleN_hce (a : Fin 2) : sampleNitrogenCRRates.ceForward a = (0 : ℝ) := rfl
private lemma sampleN_hav : sampleNitrogenCRRates.avogadro = (6.02214076e23 : ℝ) := rfl

/-- Verification that the two-level atomic nitrogen CR parameter set `sampleNitrogenCRRates`
satisfies all physical nonnegativity conditions. -/
theorem isNonneg_sampleNitrogenCRRates : sampleNitrogenCRRates.IsNonneg := by
  rw [collisionalRates_isNonneg_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M i j; rw [sampleN_hpie]; fin_cases M; fin_cases i <;> fin_cases j <;> norm_num
  · intro i j; rw [sampleN_eie]; fin_cases i <;> fin_cases j <;> norm_num
  · intro M i; rw [sampleN_hhpid]; norm_num
  · intro M i; change (0 : ℝ) ≤ 0; norm_num
  · intro i; rw [sampleN_heid]; norm_num
  · intro i; change (0 : ℝ) ≤ 0; norm_num
  · intro i j; rw [sampleN_rt]; fin_cases i <;> fin_cases j <;> norm_num
  · intro i j; rw [sampleN_hesc]; norm_num
  · intro i; rw [sampleN_eiiF]; fin_cases i <;> norm_num
  · intro i; change (0 : ℝ) ≤ 0; norm_num
  · intro i; exact le_of_eq (sampleN_hce i).symm
  · intro i; change (0 : ℝ) ≤ 0; norm_num
  · intro M; rw [sampleN_hM]; norm_num
  · rw [sampleN_he]; norm_num
  · change (0 : ℝ) ≤ 0; norm_num
  · change (0 : ℝ) ≤ 0; norm_num
  · change (0 : ℝ) ≤ 1.0e17; norm_num
  · change (0 : ℝ) ≤ 0; norm_num
  · change (0 : ℝ) ≤ 0; norm_num
  · change (0 : ℝ) ≤ 1.6e18; norm_num
  · change (0 : ℝ) ≤ 0; norm_num
  · rw [sampleN_hav]; norm_num

/-- Strict positivity of the excited-level sink rate for `sampleNitrogenCRRates`. -/
theorem levelSinkRate_sampleNitrogenCRRates_pos :
    ∀ i : Fin 2, 0 < i.val → 0 < levelSinkRate sampleNitrogenCRRates i := by
  intro i hi
  fin_cases i
  · contradiction
  · rw [levelSinkRate_apply]
    simp only [sampleN_hpie, sampleN_eie, sampleN_rt, sampleN_eiiF, sampleN_hM, sampleN_he,
      sampleN_hesc, sampleN_hhpid, sampleN_heid, sampleN_hce, sampleN_hav]
    norm_num

/-- Vanishing of excited-state source terms (`crSourceVec`) for `sampleNitrogenCRRates`. -/
theorem crSourceVec_sampleNitrogenCRRates_excited :
    ∀ i : Fin 2, 0 < i.val → crSourceVec sampleNitrogenCRRates i = 0 := by
  intro i hi
  fin_cases i
  · contradiction
  · rw [crSourceVec_apply]
    have hhpidB : ∀ M a, sampleNitrogenCRRates.hpidBackward M a = (0 : ℝ) := fun _ _ => rfl
    have heidB : ∀ a, sampleNitrogenCRRates.eidBackward a = (0 : ℝ) := fun _ => rfl
    have heiiB : ∀ a, sampleNitrogenCRRates.eiiBackward a = (0 : ℝ) := fun _ => rfl
    have hceB : ∀ a, sampleNitrogenCRRates.ceBackward a = (0 : ℝ) := fun _ => rfl
    simp only [Nat.one_ne_zero, ↓reduceIte, hhpidB, heidB, heiiB, hceB]
    norm_num

/-- Existence, uniqueness, strict positivity, total density conservation, and QSS stationarity
for the two-level atomic nitrogen collisional-radiative system `sampleNitrogenCRRates`. -/
theorem crQSS_sampleNitrogen_existsUnique :
    ∃! n : Fin 2 → ℝ,
      Matrix.mulVec (crMatrix sampleNitrogenCRRates) n = crSourceVec sampleNitrogenCRRates ∧
        (∀ i : Fin 2, 0 < n i) ∧ n 0 + n 1 = sampleNitrogenCRRates.totalDensity ∧
        crMasterRate sampleNitrogenCRRates n 1 = 0 := by
  obtain ⟨n, hn, huniq⟩ := crQSS_existsUnique_solution sampleNitrogenCRRates
    isNonneg_sampleNitrogenCRRates levelSinkRate_sampleNitrogenCRRates_pos
  have hn_nonneg : ∀ i : Fin 2, 0 ≤ n i :=
    crQSS_solution_nonneg_of_pureExcitation sampleNitrogenCRRates
      isNonneg_sampleNitrogenCRRates levelSinkRate_sampleNitrogenCRRates_pos
      crSourceVec_sampleNitrogenCRRates_excited hn
  have hup : sampleNitrogenCRRates.upperPartitionRatio = 0 := rfl
  have heq := (crMatrix_mulVec_eq_iff sampleNitrogenCRRates zero_lt_two hup n).mp hn
  have hsum : n 0 + n 1 = sampleNitrogenCRRates.totalDensity := by
    have hs := heq.1; rw [Fin.sum_univ_two] at hs; exact hs
  have hstat : crMasterRate sampleNitrogenCRRates n 1 = 0 := heq.2 1 zero_lt_one
  have hrow1 : crMatrix sampleNitrogenCRRates 1 0 * n 0 +
      crMatrix sampleNitrogenCRRates 1 1 * n 1 = 0 := by
    have h1 := congrFun hn 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    rw [crSourceVec_sampleNitrogenCRRates_excited 1 zero_lt_one] at h1
    exact h1
  have hr10 : 0 < crMatrix sampleNitrogenCRRates 1 0 := by
    rw [crMatrix_apply]
    simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, sampleN_hpie, sampleN_eie, sampleN_hM,
      sampleN_he, sampleN_hav]
    norm_num
  have hr11 : crMatrix sampleNitrogenCRRates 1 1 < 0 := by
    rw [crMatrix_apply]
    simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Finset.sum_filter, Fin.sum_univ_two,
      sampleN_hpie, sampleN_eie, sampleN_rt, sampleN_eiiF, sampleN_hM, sampleN_he, sampleN_hesc,
      sampleN_hhpid, sampleN_heid, sampleN_hce, sampleN_hav]
    norm_num
  have htot_eq : sampleNitrogenCRRates.totalDensity = (1.6e18 : ℝ) := rfl
  have hn0_pos : 0 < n 0 := by
    by_contra hn0
    have hn0_eq : n 0 = 0 := le_antisymm (not_lt.mp hn0) (hn_nonneg 0)
    have hmul1 : crMatrix sampleNitrogenCRRates 1 1 * n 1 = 0 := by
      rw [hn0_eq, mul_zero, zero_add] at hrow1; exact hrow1
    have hn1_eq : n 1 = 0 := (mul_eq_zero.mp hmul1).resolve_left hr11.ne
    linarith only [hsum, htot_eq, hn0_eq, hn1_eq]
  have hn1_pos : 0 < n 1 := by
    have hprod_pos : 0 < (-crMatrix sampleNitrogenCRRates 1 1) * n 1 := by
      have hpos1 : 0 < crMatrix sampleNitrogenCRRates 1 0 * n 0 := mul_pos hr10 hn0_pos
      linarith only [hrow1, hpos1]
    exact pos_of_mul_pos_right hprod_pos (neg_pos.mpr hr11).le
  refine ⟨n, ⟨hn, fun i => by fin_cases i <;> assumption, hsum, hstat⟩, fun n' ⟨hn', _⟩ =>
    huniq n' hn'⟩

end Papers.arxiv_2604_11856
