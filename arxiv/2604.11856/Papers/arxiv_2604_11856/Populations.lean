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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2604_11856.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Equilibrium State Populations and Nuclear-Spin Line Alternation (`arXiv:2604.11856v1`)

Formalizes the atomic and diatomic molecular thermodynamic population distributions and
nuclear-spin line alternation factors from the collisional module of RAPRAL (`arXiv:2604.11856v1`):

1. **Atomic electronic Boltzmann distribution**: partition weights, total electronic partition
   function, population normalization, Boltzmann ratio law, and energy-datum shift invariance.
2. **Atomic Saha–Boltzmann ionization equilibrium**: thermal de Broglie volume factor, level
   populations, internal Boltzmann consistency, mass-action product identity, and SI-to-CGS unit
   scaling behavior.
3. **Nuclear-spin line alternation factor**: exact formulas across homonuclear (`L = 0` symmetric,
   `L = 0` antisymmetric, `L > 0`) and heteronuclear diatomic species, the nuclear-spin
   statistical weight sum rule, and explicit evaluations for `N2+`, `O2`, and `NO`.
4. **Diatomic rovibrational partition function and rovibronic level populations**: coupled
   electronic-vibrational-rotational Boltzmann distributions, marginalization to electronic and
   total molecular number densities, and single-temperature thermal collapse.

## Main declarations

* `Papers.arxiv_2604_11856.boltzmannWeight`, `electronicPartitionFn`, `atomicBoltzmannPop`,
  `sum_atomicBoltzmannPop_eq`, `atomicBoltzmannPop_ratio`, `atomicBoltzmannPop_inv_ratio_mul`,
  `atomicBoltzmannPop_energy_shift`.
* `Papers.arxiv_2604_11856.thermalDeBroglieVolume`, `atomicSahaBoltzmannPop`,
  `atomicSahaBoltzmannPop_ratio`, `saha_mass_action_product`, `sahaBoltzmann_si_cgs_conversion`.
* `Papers.arxiv_2604_11856.nuclearSpinParityM`, `lineAlternationFactor`,
  `lineAlternationFactor_sym_add_antisym`, `lineAlternation_n2Plus`, `lineAlternation_o2`,
  `lineAlternation_no`.
* `Papers.arxiv_2604_11856.rovibrationalPartitionFn`, `molecularBoltzmannPop`,
  `rovibronicLevelPop`, `sum_rovibronicLevelPop_eq`, `sum_molecularBoltzmannPop_eq`,
  `rovibronicLevelPop_single_temp`.

## Source correspondence

* Section 2.1, Eq. (2): `boltzmannWeight`, `electronicPartitionFn`, `atomicBoltzmannPop`.
* Section 2.1, Eq. (3): `thermalDeBroglieVolume`, `atomicSahaBoltzmannPop`.
* Section 2.1, Table 2: `nuclearSpinParityM`, `lineAlternationFactor`.
* Section 2.1, Eqs. (4)–(5): `rovibrationalPartitionFn`, `molecularBoltzmannPop`,
  `rovibronicLevelPop`.

## Formalization Notes

* Section 2.1, Eq. (3) (repeated in Section 2.2.1, Eqs. (38), (39), and (43)): the prefactor
  `10^6` together with `m * 10^{-3}` inside `(h^2 / (2π m * 10^{-3} k T_{ee}))^{3/2}` assumes SI
  values for `h` (`J·s`) and `k` (`J/K`) alongside `m` in grams and number densities in `cm^{-3}`;
  substituting the CGS values of `h` and `k` given in the accompanying text scales the density by
  `10^{21/2}` (proved in `sahaBoltzmann_si_cgs_conversion`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2604_11856

/-! ### Atomic Electronic Boltzmann Distribution -/

/-- Unnormalized electronic Boltzmann statistical weight
`Q_{ele,i} = g_i * exp(-h * c * E_i / (k_B * T_{ee}))`. -/
noncomputable def boltzmannWeight (C : RadiationConstants) (level : AtomicLevel)
    (tElec : ℝ) : ℝ :=
  level.degeneracy * Real.exp (-(C.h * C.c * level.energy) / (C.kB * tElec))

/-- Definitional unfolding of `boltzmannWeight`. -/
lemma boltzmannWeight_def (C : RadiationConstants) (level : AtomicLevel) (tElec : ℝ) :
    boltzmannWeight C level tElec =
      level.degeneracy * Real.exp (-(C.h * C.c * level.energy) / (C.kB * tElec)) :=
  rfl

/-- Evaluation rule for `boltzmannWeight`. -/
@[simp, grind =]
lemma boltzmannWeight_apply (C : RadiationConstants) (level : AtomicLevel) (tElec : ℝ) :
    boltzmannWeight C level tElec =
      level.degeneracy * Real.exp (-(C.h * C.c * level.energy) / (C.kB * tElec)) :=
  rfl

/-- Positivity of `boltzmannWeight` for a level with positive statistical degeneracy. -/
theorem boltzmannWeight_pos (C : RadiationConstants) (level : AtomicLevel) (tElec : ℝ)
    (hg : 0 < level.degeneracy) :
    0 < boltzmannWeight C level tElec := by
  rw [boltzmannWeight_apply]
  exact mul_pos hg (Real.exp_pos _)

/-- Total electronic partition function `∑ j, Q_{ele,j}` over a finite manifold of levels. -/
noncomputable def electronicPartitionFn (C : RadiationConstants) {n : ℕ}
    (levels : Fin n → AtomicLevel) (tElec : ℝ) : ℝ :=
  ∑ j : Fin n, boltzmannWeight C (levels j) tElec

/-- Definitional unfolding of `electronicPartitionFn`. -/
lemma electronicPartitionFn_def (C : RadiationConstants) {n : ℕ}
    (levels : Fin n → AtomicLevel) (tElec : ℝ) :
    electronicPartitionFn C levels tElec =
      ∑ j : Fin n, boltzmannWeight C (levels j) tElec :=
  rfl

/-- Evaluation rule for `electronicPartitionFn`. -/
@[simp, grind =]
lemma electronicPartitionFn_apply (C : RadiationConstants) {n : ℕ}
    (levels : Fin n → AtomicLevel) (tElec : ℝ) :
    electronicPartitionFn C levels tElec =
      ∑ j : Fin n, boltzmannWeight C (levels j) tElec :=
  rfl

/-- Strict positivity of `electronicPartitionFn` whenever all degeneracies are nonnegative and
at least one level has positive degeneracy. -/
theorem electronicPartitionFn_pos (C : RadiationConstants) {n : ℕ}
    (levels : Fin n → AtomicLevel) (tElec : ℝ)
    (hnonneg : ∀ j : Fin n, 0 ≤ (levels j).degeneracy)
    (hex : ∃ j₀ : Fin n, 0 < (levels j₀).degeneracy) :
    0 < electronicPartitionFn C levels tElec := by
  rw [electronicPartitionFn_apply]
  obtain ⟨j₀, hj₀⟩ := hex
  exact Finset.sum_pos'
    (fun j _ => mul_nonneg (hnonneg j) (Real.exp_pos _).le)
    ⟨j₀, Finset.mem_univ j₀, boltzmannWeight_pos C (levels j₀) tElec hj₀⟩

/-- Equilibrium Boltzmann number density `N_i^B = N * Q_{ele,i} / ∑_j Q_{ele,j}` of electronic
state `i`. -/
noncomputable def atomicBoltzmannPop (C : RadiationConstants) {n : ℕ}
    (levels : Fin n → AtomicLevel) (nTotal tElec : ℝ) (i : Fin n) : ℝ :=
  nTotal * boltzmannWeight C (levels i) tElec / electronicPartitionFn C levels tElec

/-- Definitional unfolding of `atomicBoltzmannPop`. -/
lemma atomicBoltzmannPop_def (C : RadiationConstants) {n : ℕ}
    (levels : Fin n → AtomicLevel) (nTotal tElec : ℝ) (i : Fin n) :
    atomicBoltzmannPop C levels nTotal tElec i =
      nTotal * boltzmannWeight C (levels i) tElec / electronicPartitionFn C levels tElec :=
  rfl

/-- Evaluation rule for `atomicBoltzmannPop`. -/
@[simp, grind =]
lemma atomicBoltzmannPop_apply (C : RadiationConstants) {n : ℕ}
    (levels : Fin n → AtomicLevel) (nTotal tElec : ℝ) (i : Fin n) :
    atomicBoltzmannPop C levels nTotal tElec i =
      nTotal * boltzmannWeight C (levels i) tElec / electronicPartitionFn C levels tElec :=
  rfl

/-- Nonnegativity of Boltzmann state populations for nonnegative total density and degeneracies. -/
theorem atomicBoltzmannPop_nonneg (C : RadiationConstants) {n : ℕ}
    (levels : Fin n → AtomicLevel) (nTotal tElec : ℝ) (i : Fin n)
    (hN : 0 ≤ nTotal) (hnonneg : ∀ j : Fin n, 0 ≤ (levels j).degeneracy) :
    0 ≤ atomicBoltzmannPop C levels nTotal tElec i := by
  rw [atomicBoltzmannPop_apply]
  have hw : 0 ≤ boltzmannWeight C (levels i) tElec :=
    mul_nonneg (hnonneg i) (Real.exp_pos _).le
  have hZ : 0 ≤ electronicPartitionFn C levels tElec :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hnonneg j) (Real.exp_pos _).le
  exact div_nonneg (mul_nonneg hN hw) hZ

/-- Conservation of total species number density across all electronic states: `∑_i N_i^B = N`. -/
theorem sum_atomicBoltzmannPop_eq (C : RadiationConstants) {n : ℕ}
    (levels : Fin n → AtomicLevel) (nTotal tElec : ℝ)
    (hZ : electronicPartitionFn C levels tElec ≠ 0) :
    ∑ i : Fin n, atomicBoltzmannPop C levels nTotal tElec i = nTotal := by
  simp only [atomicBoltzmannPop_apply, ← Finset.sum_div, ← Finset.mul_sum]
  rw [← electronicPartitionFn_apply]
  exact mul_div_cancel_right₀ nTotal hZ

/-- Boltzmann ratio law between upper level `u` and lower level `l`:
`N_u^B / N_l^B = (g_u / g_l) * exp(-h * c * (E_u - E_l) / (k_B * T_{ee}))`. -/
theorem atomicBoltzmannPop_ratio (C : RadiationConstants) {n : ℕ}
    (levels : Fin n → AtomicLevel) (nTotal tElec : ℝ) (u l : Fin n)
    (hN : nTotal ≠ 0) (hgl : (levels l).degeneracy ≠ 0)
    (hZ : electronicPartitionFn C levels tElec ≠ 0) :
    atomicBoltzmannPop C levels nTotal tElec u /
        atomicBoltzmannPop C levels nTotal tElec l =
      ((levels u).degeneracy / (levels l).degeneracy) *
        Real.exp (-(C.h * C.c * ((levels u).energy - (levels l).energy)) /
          (C.kB * tElec)) := by
  rw [atomicBoltzmannPop_apply, atomicBoltzmannPop_apply]
  have hwl : boltzmannWeight C (levels l) tElec ≠ 0 := by
    rw [boltzmannWeight_apply]
    exact mul_ne_zero hgl (Real.exp_ne_zero _)
  rw [div_div_div_cancel_right₀ hZ, mul_div_mul_left _ _ hN]
  rw [boltzmannWeight_apply, boltzmannWeight_apply, mul_div_mul_comm, ← Real.exp_sub]
  congr 2
  ring

/-- Reciprocal Boltzmann ratio identity `(N_l^B / N_u^B) * (g_u / g_l) =
exp(h * c * (E_u - E_l) / (k_B * T_{ee}))`, connecting level populations to Planck's law. -/
theorem atomicBoltzmannPop_inv_ratio_mul (C : RadiationConstants) {n : ℕ}
    (levels : Fin n → AtomicLevel) (nTotal tElec : ℝ) (u l : Fin n)
    (hN : nTotal ≠ 0) (hgu : (levels u).degeneracy ≠ 0) (hgl : (levels l).degeneracy ≠ 0)
    (hZ : electronicPartitionFn C levels tElec ≠ 0) :
    (atomicBoltzmannPop C levels nTotal tElec l /
        atomicBoltzmannPop C levels nTotal tElec u) *
        ((levels u).degeneracy / (levels l).degeneracy) =
      Real.exp ((C.h * C.c * ((levels u).energy - (levels l).energy)) /
        (C.kB * tElec)) := by
  have hrat := atomicBoltzmannPop_ratio C levels nTotal tElec l u hN hgu hZ
  rw [hrat]
  have hdeg : ((levels l).degeneracy / (levels u).degeneracy) *
      ((levels u).degeneracy / (levels l).degeneracy) = 1 := by
    field_simp [hgu, hgl]
  calc
    ((levels l).degeneracy / (levels u).degeneracy) *
        Real.exp (-(C.h * C.c * ((levels l).energy - (levels u).energy)) / (C.kB * tElec)) *
        ((levels u).degeneracy / (levels l).degeneracy)
      = (((levels l).degeneracy / (levels u).degeneracy) *
          ((levels u).degeneracy / (levels l).degeneracy)) *
          Real.exp (-(C.h * C.c * ((levels l).energy - (levels u).energy)) / (C.kB * tElec)) := by
        ring
    _ = Real.exp ((C.h * C.c * ((levels u).energy - (levels l).energy)) / (C.kB * tElec)) := by
        rw [hdeg, one_mul]
        congr 1
        ring

/-- Shifting all electronic energy levels by a uniform offset `ΔE` leaves `atomicBoltzmannPop`
invariant. -/
theorem atomicBoltzmannPop_energy_shift (C : RadiationConstants) {n : ℕ}
    (levels : Fin n → AtomicLevel) (nTotal tElec deltaE : ℝ) (i : Fin n) :
    atomicBoltzmannPop C
        (fun j => ⟨(levels j).degeneracy, (levels j).energy + deltaE⟩) nTotal tElec i =
      atomicBoltzmannPop C levels nTotal tElec i := by
  simp only [atomicBoltzmannPop_apply, electronicPartitionFn_apply, boltzmannWeight_apply]
  set factor := Real.exp (-(C.h * C.c * deltaE) / (C.kB * tElec))
  have hfac_ne : factor ≠ 0 := Real.exp_ne_zero _
  have hterm (j : Fin n) :
      (levels j).degeneracy *
          Real.exp (-(C.h * C.c * ((levels j).energy + deltaE)) / (C.kB * tElec)) =
        factor *
          ((levels j).degeneracy *
            Real.exp (-(C.h * C.c * (levels j).energy) / (C.kB * tElec))) := by
    have hexp : -(C.h * C.c * ((levels j).energy + deltaE)) / (C.kB * tElec) =
        -(C.h * C.c * deltaE) / (C.kB * tElec) +
          -(C.h * C.c * (levels j).energy) / (C.kB * tElec) := by
      ring
    rw [hexp, Real.exp_add]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← mul_assoc, mul_comm nTotal factor, mul_assoc factor nTotal _]
  exact mul_div_mul_left _ _ hfac_ne

/-! ### Atomic Saha–Boltzmann Ionization Equilibrium -/

/-- Thermal de Broglie volume factor `(h^2 / (2π * m * 10^{-3} * k_B * T_{ee}))^{3/2}` appearing
in the mixed-unit Saha–Boltzmann formulation. -/
noncomputable def thermalDeBroglieVolume (C : RadiationConstants) (tElec : ℝ) : ℝ :=
  (C.h ^ 2 / (2 * Real.pi * (C.me * 1e-3) * C.kB * tElec)) ^ ((3 : ℝ) / 2)

/-- Definitional unfolding of `thermalDeBroglieVolume`. -/
lemma thermalDeBroglieVolume_def (C : RadiationConstants) (tElec : ℝ) :
    thermalDeBroglieVolume C tElec =
      (C.h ^ 2 / (2 * Real.pi * (C.me * 1e-3) * C.kB * tElec)) ^ ((3 : ℝ) / 2) :=
  rfl

/-- Evaluation rule for `thermalDeBroglieVolume`. -/
@[simp, grind =]
lemma thermalDeBroglieVolume_apply (C : RadiationConstants) (tElec : ℝ) :
    thermalDeBroglieVolume C tElec =
      (C.h ^ 2 / (2 * Real.pi * (C.me * 1e-3) * C.kB * tElec)) ^ ((3 : ℝ) / 2) :=
  rfl

/-- Strict positivity of `thermalDeBroglieVolume` for positive constants and temperature. -/
theorem thermalDeBroglieVolume_pos (C : RadiationConstants) (tElec : ℝ)
    (hC : C.IsPositive) (ht : 0 < tElec) :
    0 < thermalDeBroglieVolume C tElec := by
  rw [thermalDeBroglieVolume_apply]
  rcases hC with ⟨hh, _, hk, hme, _, _, _⟩
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Saha–Boltzmann equilibrium number density `N_i^{S-B}` of atomic electronic level `i` in terms
of ion density `N_+`, electron density `N_{e⁻}`, ionization energy `E_ionize`, and ionic
partition function `Q_+`. -/
noncomputable def atomicSahaBoltzmannPop (C : RadiationConstants) (level : AtomicLevel)
    (nIon nElec eIonize qIon tElec : ℝ) : ℝ :=
  1e6 * nIon * nElec * thermalDeBroglieVolume C tElec *
    (level.degeneracy *
      Real.exp (-(C.h * C.c * (level.energy - eIonize)) / (C.kB * tElec)) / (2 * qIon))

/-- Definitional unfolding of `atomicSahaBoltzmannPop`. -/
lemma atomicSahaBoltzmannPop_def (C : RadiationConstants) (level : AtomicLevel)
    (nIon nElec eIonize qIon tElec : ℝ) :
    atomicSahaBoltzmannPop C level nIon nElec eIonize qIon tElec =
      1e6 * nIon * nElec * thermalDeBroglieVolume C tElec *
        (level.degeneracy *
          Real.exp (-(C.h * C.c * (level.energy - eIonize)) / (C.kB * tElec)) / (2 * qIon)) :=
  rfl

/-- Evaluation rule for `atomicSahaBoltzmannPop`. -/
@[simp, grind =]
lemma atomicSahaBoltzmannPop_apply (C : RadiationConstants) (level : AtomicLevel)
    (nIon nElec eIonize qIon tElec : ℝ) :
    atomicSahaBoltzmannPop C level nIon nElec eIonize qIon tElec =
      1e6 * nIon * nElec * thermalDeBroglieVolume C tElec *
        (level.degeneracy *
          Real.exp (-(C.h * C.c * (level.energy - eIonize)) / (C.kB * tElec)) / (2 * qIon)) :=
  rfl

/-- Positivity of `atomicSahaBoltzmannPop` under positive physical parameters. -/
theorem atomicSahaBoltzmannPop_pos (C : RadiationConstants) (level : AtomicLevel)
    (nIon nElec eIonize qIon tElec : ℝ) (hC : C.IsPositive) (ht : 0 < tElec)
    (hnIon : 0 < nIon) (hnElec : 0 < nElec) (hg : 0 < level.degeneracy) (hq : 0 < qIon) :
    0 < atomicSahaBoltzmannPop C level nIon nElec eIonize qIon tElec := by
  rw [atomicSahaBoltzmannPop_apply]
  have hdb := thermalDeBroglieVolume_pos C tElec hC ht
  positivity

/-- Internal Boltzmann consistency of Saha–Boltzmann populations: the ratio of two electronic
levels `u` and `l` equals `(g_u / g_l) * exp(-h * c * (E_u - E_l) / (k_B * T_{ee}))`. -/
theorem atomicSahaBoltzmannPop_ratio (C : RadiationConstants) (u l : AtomicLevel)
    (nIon nElec eIonize qIon tElec : ℝ) (hC : C.IsPositive) (ht : 0 < tElec)
    (hnIon : nIon ≠ 0) (hnElec : nElec ≠ 0) (hq : qIon ≠ 0) :
    atomicSahaBoltzmannPop C u nIon nElec eIonize qIon tElec /
        atomicSahaBoltzmannPop C l nIon nElec eIonize qIon tElec =
      (u.degeneracy / l.degeneracy) *
        Real.exp (-(C.h * C.c * (u.energy - l.energy)) / (C.kB * tElec)) := by
  rw [atomicSahaBoltzmannPop_apply, atomicSahaBoltzmannPop_apply]
  have hpre : 1e6 * nIon * nElec * thermalDeBroglieVolume C tElec ≠ 0 := by
    have hdb := (thermalDeBroglieVolume_pos C tElec hC ht).ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hnIon) hnElec) hdb
  have hq2 : 2 * qIon ≠ 0 := mul_ne_zero two_ne_zero hq
  rw [mul_div_mul_left _ _ hpre, div_div_div_cancel_right₀ hq2]
  rw [mul_div_mul_comm, ← Real.exp_sub]
  congr 2
  ring

/-- Mass-action ionization ratio `N_+ * N_{e⁻} / ∑_i N_i^{S-B}` implied by summing the
Saha–Boltzmann distribution over all bound electronic levels. -/
theorem saha_mass_action_product (C : RadiationConstants) {n : ℕ}
    (levels : Fin n → AtomicLevel) (nIon nElec eIonize qIon tElec : ℝ)
    (hC : C.IsPositive) (ht : 0 < tElec) (hnIon : nIon ≠ 0) (hnElec : nElec ≠ 0)
    (hq : qIon ≠ 0) (hZ : electronicPartitionFn C levels tElec ≠ 0) :
    nIon * nElec /
        (∑ i : Fin n, atomicSahaBoltzmannPop C (levels i) nIon nElec eIonize qIon tElec) =
      (2 * qIon / (1e6 * thermalDeBroglieVolume C tElec * electronicPartitionFn C levels tElec)) *
        Real.exp (-(C.h * C.c * eIonize) / (C.kB * tElec)) := by
  have hkT : C.kB * tElec ≠ 0 := mul_ne_zero hC.2.2.1.ne' ht.ne'
  have hterm (i : Fin n) :
      atomicSahaBoltzmannPop C (levels i) nIon nElec eIonize qIon tElec =
        (1e6 * nIon * nElec * thermalDeBroglieVolume C tElec *
          Real.exp (C.h * C.c * eIonize / (C.kB * tElec)) / (2 * qIon)) *
          boltzmannWeight C (levels i) tElec := by
    rw [atomicSahaBoltzmannPop_apply, boltzmannWeight_apply]
    have hexp : -(C.h * C.c * ((levels i).energy - eIonize)) / (C.kB * tElec) =
        C.h * C.c * eIonize / (C.kB * tElec) +
          -(C.h * C.c * (levels i).energy) / (C.kB * tElec) := by
      field_simp [hkT]
      ring
    rw [hexp, Real.exp_add]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← electronicPartitionFn_apply]
  have hdb : thermalDeBroglieVolume C tElec ≠ 0 := (thermalDeBroglieVolume_pos C tElec hC ht).ne'
  have hexp_pos : Real.exp (C.h * C.c * eIonize / (C.kB * tElec)) ≠ 0 := Real.exp_ne_zero _
  have hexp_neg : Real.exp (-(C.h * C.c * eIonize) / (C.kB * tElec)) =
      (Real.exp (C.h * C.c * eIonize / (C.kB * tElec)))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [hexp_neg]
  field_simp [hnIon, hnElec, hdb, hq, hZ, hexp_pos]

/-- Exact SI-to-CGS unit conversion identity for the Saha–Boltzmann prefactor: when SI values
`h_SI = 10^{-7} h_CGS` and `k_SI = 10^{-7} k_CGS` are used inside `10^6 * thermalDeBroglieVolume`,
the prefactor equals the pure CGS thermal de Broglie volume `(h_CGS^2 / (2π m_g k_CGS T))^{3/2}`,
whereas substituting CGS values of `h` and `k` directly into `10^6 * thermalDeBroglieVolume`
introduces a spurious factor of `10^{21/2}`. -/
theorem sahaBoltzmann_si_cgs_conversion (C : RadiationConstants) (tElec : ℝ)
    (hC : C.IsPositive) (ht : 0 < tElec) :
    let cSI : RadiationConstants := ⟨1e-7 * C.h, C.c, 1e-7 * C.kB, C.me, C.eCharge, C.a0, C.nA⟩
    1e6 * thermalDeBroglieVolume cSI tElec =
        (C.h ^ 2 / (2 * Real.pi * C.me * C.kB * tElec)) ^ ((3 : ℝ) / 2) ∧
      1e6 * thermalDeBroglieVolume C tElec =
        (10 : ℝ) ^ ((21 : ℝ) / 2) *
          (C.h ^ 2 / (2 * Real.pi * C.me * C.kB * tElec)) ^ ((3 : ℝ) / 2) := by
  intro cSI
  rcases hC with ⟨hh, _, hk, hme, _, _, _⟩
  set base := C.h ^ 2 / (2 * Real.pi * C.me * C.kB * tElec)
  have hbase_pos : 0 < base := by positivity
  constructor
  · have hinner : cSI.h ^ 2 / (2 * Real.pi * (cSI.me * 1e-3) * cSI.kB * tElec) =
        (10 : ℝ) ^ (-4 : ℝ) * base := by
      dsimp [cSI, base]
      have h10 : (10 : ℝ) ^ (-4 : ℝ) = (1e-4 : ℝ) := by norm_num
      rw [h10]
      field_simp [Real.pi_ne_zero, hme.ne', hk.ne', ht.ne']
      norm_num
    rw [thermalDeBroglieVolume_apply, hinner, Real.mul_rpow (by positivity) hbase_pos.le]
    have hpow : ((10 : ℝ) ^ (-4 : ℝ)) ^ ((3 : ℝ) / 2) = (10 : ℝ) ^ (-6 : ℝ) := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    rw [hpow]
    have hmul : (1e6 : ℝ) * (10 : ℝ) ^ (-6 : ℝ) = 1 := by norm_num
    rw [← mul_assoc, hmul, one_mul]
  · have hinner : C.h ^ 2 / (2 * Real.pi * (C.me * 1e-3) * C.kB * tElec) =
        (10 : ℝ) ^ (3 : ℝ) * base := by
      dsimp [base]
      have h10 : (10 : ℝ) ^ (3 : ℝ) = (1e3 : ℝ) := by norm_num
      rw [h10]
      field_simp [Real.pi_ne_zero, hme.ne', hk.ne', ht.ne']
      norm_num
    rw [thermalDeBroglieVolume_apply, hinner, Real.mul_rpow (by positivity) hbase_pos.le]
    have hpow : ((10 : ℝ) ^ (3 : ℝ)) ^ ((3 : ℝ) / 2) = (10 : ℝ) ^ ((9 : ℝ) / 2) := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    rw [hpow, ← mul_assoc]
    congr 1
    have h1e6 : (1e6 : ℝ) = (10 : ℝ) ^ (6 : ℝ) := by norm_num
    rw [h1e6, ← Real.rpow_add (by positivity)]
    norm_num

/-! ### Nuclear-Spin Line Alternation Factor -/

/-- Nuclear-spin parity parameter `M` (`1` for integer nuclear spin `I`, `0` for half-integer
nuclear spin `I`). -/
def nuclearSpinParityM (isIntegerSpin : Bool) : ℝ :=
  if isIntegerSpin then 1 else 0

/-- Definitional unfolding of `nuclearSpinParityM`. -/
lemma nuclearSpinParityM_def (isIntegerSpin : Bool) :
    nuclearSpinParityM isIntegerSpin = if isIntegerSpin then 1 else 0 :=
  rfl

@[simp, grind =] lemma nuclearSpinParityM_true : nuclearSpinParityM true = 1 := rfl
@[simp, grind =] lemma nuclearSpinParityM_false : nuclearSpinParityM false = 0 := rfl

/-- Line alternation factor `L_alter` accounting for nuclear-spin statistical weights in diatomic
rotational transitions across homonuclear (`L = 0` symmetric/antisymmetric and `L > 0`) and
heteronuclear molecules. -/
noncomputable def lineAlternationFactor (sym : DiatomicSymmetry) (isIntegerSpin : Bool)
    (spinI spinI1 spinI2 : ℝ) : ℝ :=
  match sym with
  | .homonuclearSigmaSym => (2 * spinI + 1) * (spinI + nuclearSpinParityM isIntegerSpin)
  | .homonuclearSigmaAntisym =>
      (2 * spinI + 1) * (spinI + 1 - nuclearSpinParityM isIntegerSpin)
  | .homonuclearHigherLambda => (2 * spinI + 1) ^ 2 / 2
  | .heteronuclear => (2 * spinI1 + 1) * (2 * spinI2 + 1)

/-- Definitional unfolding of `lineAlternationFactor`. -/
lemma lineAlternationFactor_def (sym : DiatomicSymmetry) (isIntegerSpin : Bool)
    (spinI spinI1 spinI2 : ℝ) :
    lineAlternationFactor sym isIntegerSpin spinI spinI1 spinI2 =
      match sym with
      | .homonuclearSigmaSym => (2 * spinI + 1) * (spinI + nuclearSpinParityM isIntegerSpin)
      | .homonuclearSigmaAntisym =>
          (2 * spinI + 1) * (spinI + 1 - nuclearSpinParityM isIntegerSpin)
      | .homonuclearHigherLambda => (2 * spinI + 1) ^ 2 / 2
      | .heteronuclear => (2 * spinI1 + 1) * (2 * spinI2 + 1) :=
  rfl

@[simp, grind =] lemma lineAlternationFactor_homonuclearSigmaSym
    (isIntegerSpin : Bool) (spinI spinI1 spinI2 : ℝ) :
    lineAlternationFactor .homonuclearSigmaSym isIntegerSpin spinI spinI1 spinI2 =
      (2 * spinI + 1) * (spinI + nuclearSpinParityM isIntegerSpin) := rfl

@[simp, grind =] lemma lineAlternationFactor_homonuclearSigmaAntisym
    (isIntegerSpin : Bool) (spinI spinI1 spinI2 : ℝ) :
    lineAlternationFactor .homonuclearSigmaAntisym isIntegerSpin spinI spinI1 spinI2 =
      (2 * spinI + 1) * (spinI + 1 - nuclearSpinParityM isIntegerSpin) := rfl

@[simp, grind =] lemma lineAlternationFactor_homonuclearHigherLambda
    (isIntegerSpin : Bool) (spinI spinI1 spinI2 : ℝ) :
    lineAlternationFactor .homonuclearHigherLambda isIntegerSpin spinI spinI1 spinI2 =
      (2 * spinI + 1) ^ 2 / 2 := rfl

@[simp, grind =] lemma lineAlternationFactor_heteronuclear
    (isIntegerSpin : Bool) (spinI spinI1 spinI2 : ℝ) :
    lineAlternationFactor .heteronuclear isIntegerSpin spinI spinI1 spinI2 =
      (2 * spinI1 + 1) * (2 * spinI2 + 1) := rfl

/-- Nuclear-spin statistical weight sum rule: for any homonuclear `Σ` state (`L = 0`) and any
nuclear spin `I`, the symmetric and antisymmetric line alternation factors sum to `(2I + 1)^2`,
which equals twice the `L > 0` factor. -/
theorem lineAlternationFactor_sym_add_antisym (isIntegerSpin : Bool) (spinI : ℝ) :
    lineAlternationFactor .homonuclearSigmaSym isIntegerSpin spinI 0 0 +
        lineAlternationFactor .homonuclearSigmaAntisym isIntegerSpin spinI 0 0 =
      (2 * spinI + 1) ^ 2 ∧
      lineAlternationFactor .homonuclearSigmaSym isIntegerSpin spinI 0 0 +
          lineAlternationFactor .homonuclearSigmaAntisym isIntegerSpin spinI 0 0 =
        2 * lineAlternationFactor .homonuclearHigherLambda isIntegerSpin spinI 0 0 := by
  simp only [lineAlternationFactor_homonuclearSigmaSym,
    lineAlternationFactor_homonuclearSigmaAntisym, lineAlternationFactor_homonuclearHigherLambda]
  constructor <;> ring

/-- Nonnegativity of `lineAlternationFactor` for all nonnegative nuclear spins. -/
theorem lineAlternationFactor_nonneg (sym : DiatomicSymmetry) (isIntegerSpin : Bool)
    {spinI spinI1 spinI2 : ℝ} (hI : 0 ≤ spinI) (hI1 : 0 ≤ spinI1) (hI2 : 0 ≤ spinI2) :
    0 ≤ lineAlternationFactor sym isIntegerSpin spinI spinI1 spinI2 := by
  cases sym <;> cases isIntegerSpin <;> simp <;> nlinarith

/-- Concrete evaluation for `^{14}N_2^+` (`I = 1`, integer nuclear spin): symmetric rotational
levels carry weight `6` and antisymmetric rotational levels carry weight `3` (`2 : 1` intensity
alternation in the First Negative system). -/
theorem lineAlternation_n2Plus :
    lineAlternationFactor .homonuclearSigmaSym true 1 0 0 = 6 ∧
      lineAlternationFactor .homonuclearSigmaAntisym true 1 0 0 = 3 := by
  norm_num

/-- Concrete evaluation for `^{16}O_2` (`I = 0`, integer nuclear spin): symmetric rotational levels
carry weight `1` while antisymmetric rotational levels have weight `0` (missing alternate lines in
the Schumann–Runge system). -/
theorem lineAlternation_o2 :
    lineAlternationFactor .homonuclearSigmaSym true 0 0 0 = 1 ∧
      lineAlternationFactor .homonuclearSigmaAntisym true 0 0 0 = 0 := by
  norm_num

/-- Concrete evaluation for heteronuclear `^{14}N^{16}O` (`I_1 = 1, I_2 = 0`): uniform nuclear-spin
degeneracy factor `3` across all rotational levels. -/
theorem lineAlternation_no :
    lineAlternationFactor .heteronuclear true 0 1 0 = 3 := by
  norm_num

/-! ### Molecular Rovibrational Partition Function and Level Populations -/

/-- Coupled rovibrational partition function
`Q_{vr,i} = ∑_{V} exp(-h*c*E_V/(k_B*T_v)) * (1 / σ) * ∑_{J} (2J + 1) * L_alter *
exp(-h*c*E_J/(k_B*T_r))` associated with molecular electronic state `i`. -/
noncomputable def rovibrationalPartitionFn (C : RadiationConstants) {nV nJ : ℕ}
    (eVib : Fin nV → ℝ) (jVal : Fin nJ → ℝ) (lAlter : Fin nJ → ℝ)
    (eRot : Fin nV → Fin nJ → ℝ) (sym : DiatomicSymmetry) (tVib tRot : ℝ) : ℝ :=
  ∑ v : Fin nV,
    Real.exp (-(C.h * C.c * eVib v) / (C.kB * tVib)) *
      ((1 / symmetryNumber sym) *
        ∑ j : Fin nJ,
          (2 * jVal j + 1) * lAlter j *
            Real.exp (-(C.h * C.c * eRot v j) / (C.kB * tRot)))

/-- Definitional unfolding of `rovibrationalPartitionFn`. -/
lemma rovibrationalPartitionFn_def (C : RadiationConstants) {nV nJ : ℕ}
    (eVib : Fin nV → ℝ) (jVal : Fin nJ → ℝ) (lAlter : Fin nJ → ℝ)
    (eRot : Fin nV → Fin nJ → ℝ) (sym : DiatomicSymmetry) (tVib tRot : ℝ) :
    rovibrationalPartitionFn C eVib jVal lAlter eRot sym tVib tRot =
      ∑ v : Fin nV,
        Real.exp (-(C.h * C.c * eVib v) / (C.kB * tVib)) *
          ((1 / symmetryNumber sym) *
            ∑ j : Fin nJ,
              (2 * jVal j + 1) * lAlter j *
                Real.exp (-(C.h * C.c * eRot v j) / (C.kB * tRot))) :=
  rfl

/-- Evaluation rule for `rovibrationalPartitionFn`. -/
@[simp, grind =]
lemma rovibrationalPartitionFn_apply (C : RadiationConstants) {nV nJ : ℕ}
    (eVib : Fin nV → ℝ) (jVal : Fin nJ → ℝ) (lAlter : Fin nJ → ℝ)
    (eRot : Fin nV → Fin nJ → ℝ) (sym : DiatomicSymmetry) (tVib tRot : ℝ) :
    rovibrationalPartitionFn C eVib jVal lAlter eRot sym tVib tRot =
      ∑ v : Fin nV,
        Real.exp (-(C.h * C.c * eVib v) / (C.kB * tVib)) *
          ((1 / symmetryNumber sym) *
            ∑ j : Fin nJ,
              (2 * jVal j + 1) * lAlter j *
                Real.exp (-(C.h * C.c * eRot v j) / (C.kB * tRot))) :=
  rfl

/-- Positivity of `rovibrationalPartitionFn` when `Fin nV` is nonempty, all rotational weights
`(2J + 1) * L_alter` are nonnegative, and at least one `j₀` has strictly positive weight. -/
theorem rovibrationalPartitionFn_pos (C : RadiationConstants) {nV nJ : ℕ}
    (hv : Nonempty (Fin nV)) (eVib : Fin nV → ℝ) (jVal : Fin nJ → ℝ) (lAlter : Fin nJ → ℝ)
    (eRot : Fin nV → Fin nJ → ℝ) (sym : DiatomicSymmetry) (tVib tRot : ℝ)
    (hnonneg : ∀ j : Fin nJ, 0 ≤ (2 * jVal j + 1) * lAlter j)
    (hex : ∃ j₀ : Fin nJ, 0 < (2 * jVal j₀ + 1) * lAlter j₀) :
    0 < rovibrationalPartitionFn C eVib jVal lAlter eRot sym tVib tRot := by
  rw [rovibrationalPartitionFn_apply]
  obtain ⟨v₀⟩ := hv
  obtain ⟨j₀, hj₀⟩ := hex
  have hsig : 0 < 1 / symmetryNumber sym :=
    div_pos zero_lt_one (lt_of_lt_of_le zero_lt_one (one_le_symmetryNumber sym))
  refine Finset.sum_pos' ?_ ⟨v₀, Finset.mem_univ v₀, ?_⟩
  · intro v _
    refine mul_nonneg (Real.exp_pos _).le (mul_nonneg hsig.le ?_)
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hnonneg j) (Real.exp_pos _).le
  · refine mul_pos (Real.exp_pos _) (mul_pos hsig ?_)
    exact Finset.sum_pos'
      (fun j _ => mul_nonneg (hnonneg j) (Real.exp_pos _).le)
      ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (Real.exp_pos _)⟩

/-- Electronic Boltzmann population `N_{i,mol}^B` of molecular electronic level `i` across a
finite manifold of electronic states with rovibrational partition functions `qVR`. -/
noncomputable def molecularBoltzmannPop (C : RadiationConstants) {nE : ℕ}
    (levels : Fin nE → AtomicLevel) (qVR : Fin nE → ℝ) (nMol tElec : ℝ) (i : Fin nE) : ℝ :=
  nMol * (boltzmannWeight C (levels i) tElec * qVR i) /
    ∑ j : Fin nE, boltzmannWeight C (levels j) tElec * qVR j

/-- Definitional unfolding of `molecularBoltzmannPop`. -/
lemma molecularBoltzmannPop_def (C : RadiationConstants) {nE : ℕ}
    (levels : Fin nE → AtomicLevel) (qVR : Fin nE → ℝ) (nMol tElec : ℝ) (i : Fin nE) :
    molecularBoltzmannPop C levels qVR nMol tElec i =
      nMol * (boltzmannWeight C (levels i) tElec * qVR i) /
        ∑ j : Fin nE, boltzmannWeight C (levels j) tElec * qVR j :=
  rfl

/-- Evaluation rule for `molecularBoltzmannPop`. -/
@[simp, grind =]
lemma molecularBoltzmannPop_apply (C : RadiationConstants) {nE : ℕ}
    (levels : Fin nE → AtomicLevel) (qVR : Fin nE → ℝ) (nMol tElec : ℝ) (i : Fin nE) :
    molecularBoltzmannPop C levels qVR nMol tElec i =
      nMol * (boltzmannWeight C (levels i) tElec * qVR i) /
        ∑ j : Fin nE, boltzmannWeight C (levels j) tElec * qVR j :=
  rfl

/-- Total molecular number density conservation `∑_i N_{i,mol}^B = N_{mol}`. -/
theorem sum_molecularBoltzmannPop_eq (C : RadiationConstants) {nE : ℕ}
    (levels : Fin nE → AtomicLevel) (qVR : Fin nE → ℝ) (nMol tElec : ℝ)
    (hZ : ∑ j : Fin nE, boltzmannWeight C (levels j) tElec * qVR j ≠ 0) :
    ∑ i : Fin nE, molecularBoltzmannPop C levels qVR nMol tElec i = nMol := by
  simp only [molecularBoltzmannPop_apply, ← Finset.sum_div, ← Finset.mul_sum]
  exact mul_div_cancel_right₀ nMol hZ

/-- State-resolved rovibronic Boltzmann number density `N_{(i,V,J),mol}^B` of vibrational level `V`
and rotational level `J` within molecular electronic state `i`. -/
noncomputable def rovibronicLevelPop (C : RadiationConstants) (nElecMol sMulti : ℝ)
    (sym : DiatomicSymmetry) (jVal lAlter eVib eRot qVR tVib tRot : ℝ) : ℝ :=
  nElecMol * (sMulti / symmetryNumber sym) *
    ((2 * jVal + 1) * lAlter *
      Real.exp (-(C.h * C.c * eVib) / (C.kB * tVib) +
        -(C.h * C.c * eRot) / (C.kB * tRot)) / qVR)

/-- Definitional unfolding of `rovibronicLevelPop`. -/
lemma rovibronicLevelPop_def (C : RadiationConstants) (nElecMol sMulti : ℝ)
    (sym : DiatomicSymmetry) (jVal lAlter eVib eRot qVR tVib tRot : ℝ) :
    rovibronicLevelPop C nElecMol sMulti sym jVal lAlter eVib eRot qVR tVib tRot =
      nElecMol * (sMulti / symmetryNumber sym) *
        ((2 * jVal + 1) * lAlter *
          Real.exp (-(C.h * C.c * eVib) / (C.kB * tVib) +
            -(C.h * C.c * eRot) / (C.kB * tRot)) / qVR) :=
  rfl

/-- Evaluation rule for `rovibronicLevelPop`. -/
@[simp, grind =]
lemma rovibronicLevelPop_apply (C : RadiationConstants) (nElecMol sMulti : ℝ)
    (sym : DiatomicSymmetry) (jVal lAlter eVib eRot qVR tVib tRot : ℝ) :
    rovibronicLevelPop C nElecMol sMulti sym jVal lAlter eVib eRot qVR tVib tRot =
      nElecMol * (sMulti / symmetryNumber sym) *
        ((2 * jVal + 1) * lAlter *
          Real.exp (-(C.h * C.c * eVib) / (C.kB * tVib) +
            -(C.h * C.c * eRot) / (C.kB * tRot)) / qVR) :=
  rfl

/-- Rovibronic marginalization theorem: summing `N_{(i,V,J),mol}^B` (with unit spin multiplicity
factor `sMulti = 1`) over all vibrational levels `V` and rotational levels `J` recovers the
electronic population `N_{i,mol}^B`. -/
theorem sum_rovibronicLevelPop_eq (C : RadiationConstants) {nV nJ : ℕ}
    (nElecMol : ℝ) (eVib : Fin nV → ℝ) (jVal : Fin nJ → ℝ) (lAlter : Fin nJ → ℝ)
    (eRot : Fin nV → Fin nJ → ℝ) (sym : DiatomicSymmetry) (tVib tRot : ℝ)
    (hqVR : rovibrationalPartitionFn C eVib jVal lAlter eRot sym tVib tRot ≠ 0) :
    let qVR := rovibrationalPartitionFn C eVib jVal lAlter eRot sym tVib tRot
    ∑ v : Fin nV, ∑ j : Fin nJ,
      rovibronicLevelPop C nElecMol 1 sym (jVal j) (lAlter j) (eVib v) (eRot v j) qVR
        tVib tRot = nElecMol := by
  intro qVR
  have hterm (v : Fin nV) (j : Fin nJ) :
      rovibronicLevelPop C nElecMol 1 sym (jVal j) (lAlter j) (eVib v) (eRot v j) qVR
          tVib tRot =
        (nElecMol / qVR) *
          (Real.exp (-(C.h * C.c * eVib v) / (C.kB * tVib)) *
            ((1 / symmetryNumber sym) *
              ((2 * jVal j + 1) * lAlter j *
                Real.exp (-(C.h * C.c * eRot v j) / (C.kB * tRot))))) := by
    rw [rovibronicLevelPop_apply, Real.exp_add]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← rovibrationalPartitionFn_apply]
  exact div_mul_cancel₀ nElecMol hqVR

/-- Under thermal equilibrium `T_{ee} = T_v = T_r = T`, the product of electronic, vibrational, and
rotational Boltzmann exponentials collapses to the single-temperature rovibronic Boltzmann factor
`exp(-h * c * (E_i + E_V + E_J) / (k_B * T))`. -/
theorem rovibronicLevelPop_single_temp (C : RadiationConstants)
    (eElec eVib eRot temp : ℝ) :
    Real.exp (-(C.h * C.c * eElec) / (C.kB * temp)) *
        Real.exp (-(C.h * C.c * eVib) / (C.kB * temp) +
          -(C.h * C.c * eRot) / (C.kB * temp)) =
      Real.exp (-(C.h * C.c * (eElec + eVib + eRot)) / (C.kB * temp)) := by
  rw [← Real.exp_add]
  congr 1
  ring

end Papers.arxiv_2604_11856
