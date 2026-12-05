module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noe Blassel, Louis Carillo, Shiva Darshan,
   Raphael Gastaldello, Alessandra Iacobucci, Elisa Marini, Regis Santet, Xiaocheng Shang,
   Gabriel Stoltz, Urbain Vaes, "Mathematical analysis and numerical methods for the computation
   of transport coefficients in molecular dynamics", arXiv:2605.10507v1,
   https://arxiv.org/abs/2605.10507v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.HypoellipticDiffusion.GaussianSteinFisher
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Probability.Distributions.Gaussian.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Molecular Dynamics Ensembles and Paradigmatic Potentials (§2.1–2.2)

This module formalizes the statistical-physics setup and paradigmatic molecular dynamics models
of Sections 2.1–2.2 of `arXiv:2605.10507`:
1. Separable Hamiltonians `H(q, p) = \frac{1}{2} p^\top M^{-1} p + V(q)` on phase space
   `(Fin d → ℝ) × (Fin d → ℝ)` with diagonal positive mass matrix `m : Fin d → ℝ`.
2. Boltzmann–Gibbs canonical position measure `\nu` and phase-space measure `\mu`, positivity of
   the normalization partition functions, and factorization into position marginal `\nu` and
   Gaussian momentum marginal.
3. Paradigmatic potentials: two-dimensional entropic switch potential `entropicSwitchPotential`,
   one-dimensional nearest-neighbor atom chain Hamiltonians and bulk particle energies
   `chainHamiltonian` / `chainBulkEnergy` under fixed, free, and periodic boundary conditions,
   Fermi–Pasta–Ulam–Tsingou (FPUT) potential `fputPotential`, rotor potential `rotorPotential`,
   and pairwise 3D Lennard–Jones potential `lennardJonesPair` / `lennardJonesPotential` with exact
   value/minimizer properties at `r = \sigma` and `r = 2^{1/6}\sigma`.

## Main declarations

* `Papers.«arxiv-2605.10507».ChainBoundary`: boundary condition modes (fixed, free, periodic) for
  one-dimensional atom chains.
* `Papers.«arxiv-2605.10507».kineticEnergy`, `Papers.«arxiv-2605.10507».hamiltonian`: separable
  quadratic kinetic energy and Hamiltonian.
* `Papers.«arxiv-2605.10507».canonicalPositionDensity`,
  `Papers.«arxiv-2605.10507».positionPartitionFn`,
  `Papers.«arxiv-2605.10507».canonicalPositionMeasure`,
  `Papers.«arxiv-2605.10507».canonicalPhaseDensity`,
  `Papers.«arxiv-2605.10507».phasePartitionFn`,
  `Papers.«arxiv-2605.10507».canonicalPhaseMeasure`,
  `Papers.«arxiv-2605.10507».prod_canonicalPosition_momentumGaussian_eq_canonicalPhase`: canonical
  Boltzmann–Gibbs ensembles and factorization into position marginal `\nu` and Gaussian momentum
  marginal.
* `Papers.«arxiv-2605.10507».entropicSwitchPotential`,
  `Papers.«arxiv-2605.10507».contDiff_entropicSwitchPotential`: two-dimensional entropic switch
  potential and $C^\infty$ regularity.
* `Papers.«arxiv-2605.10507».chainLeftGhost`, `Papers.«arxiv-2605.10507».chainRightGhost`,
  `Papers.«arxiv-2605.10507».chainPosition`, `Papers.«arxiv-2605.10507».chainHamiltonian`,
  `Papers.«arxiv-2605.10507».chainBulkEnergy`,
  `Papers.«arxiv-2605.10507».fputPotential`,
  `Papers.«arxiv-2605.10507».rotorPotential`: one-dimensional atom chains, FPUT and rotor
  potentials.
* `Papers.«arxiv-2605.10507».lennardJonesPair`,
  `Papers.«arxiv-2605.10507».lennardJonesPotential`,
  `Papers.«arxiv-2605.10507».lennardJonesPair_sigma`,
  `Papers.«arxiv-2605.10507».lennardJonesPair_ge_neg_eps`,
  `Papers.«arxiv-2605.10507».lennardJonesPair_min`: Lennard–Jones pair and total potentials with
  exact minimum at $r = 2^{1/6}\sigma$.

## Source correspondence

* `noneq_review.tex` §2.1 (`\label{sec:stat_phys}`, L158–183): `kineticEnergy`, `hamiltonian`,
  `canonicalPositionDensity`, `canonicalPositionMeasure`, `canonicalPhaseMeasure`,
  `isProbabilityMeasure_canonicalPositionMeasure`,
  `prod_canonicalPosition_momentumGaussian_eq_canonicalPhase`,
  `isProbabilityMeasure_canonicalPhaseMeasure`,
  `position_marginal_canonicalPhaseMeasure`, `momentum_marginal_canonicalPhaseMeasure`.
* `noneq_review.tex` §2.2 (`\label{sec:example_systems}`, L185–269): `entropicSwitchPotential`,
  `ChainBoundary`, `chainHamiltonian`, `chainBulkEnergy`, `fputPotential`, `rotorPotential`,
  `lennardJonesPair`, `lennardJonesPotential`, `lennardJonesPair_sigma`,
  `lennardJonesPair_ge_neg_eps`, `lennardJonesPair_min`.

## Formalization notes

* Equation (L220) in §2.2 writes `V` for the elementary interaction potential `v`;
  `chainBulkEnergy` uses `v` consistently with (L216).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff NNReal ENNReal

namespace Papers.arxiv_2605_10507

section StatisticalPhysics

/-- Quadratic kinetic energy $\frac{1}{2} p^\top M^{-1} p = \sum_{i=1}^d \frac{p_i^2}{2 m_i}$
for a diagonal positive-mass vector `m : Fin d → ℝ`. -/
noncomputable def kineticEnergy {d : ℕ} (m p : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin d, (p i) ^ 2 / m i

/-- Function-level definitional equation for `kineticEnergy`. -/
lemma kineticEnergy_def {d : ℕ} (m : Fin d → ℝ) :
    kineticEnergy m = fun p ↦ (1 / 2 : ℝ) * ∑ i : Fin d, (p i) ^ 2 / m i := rfl

/-- Pointwise evaluation of `kineticEnergy`. -/
@[simp, grind =] lemma kineticEnergy_apply {d : ℕ} (m p : Fin d → ℝ) :
    kineticEnergy m p = (1 / 2 : ℝ) * ∑ i : Fin d, (p i) ^ 2 / m i := rfl

/-- Separable Hamiltonian $H(q, p) = \frac{1}{2} p^\top M^{-1} p + V(q)$ on phase space
`(Fin d → ℝ) × (Fin d → ℝ)`. -/
noncomputable def hamiltonian {d : ℕ} (m : Fin d → ℝ) (V : (Fin d → ℝ) → ℝ)
    (q p : Fin d → ℝ) : ℝ :=
  kineticEnergy m p + V q

/-- Definitional equation for `hamiltonian`. -/
lemma hamiltonian_def {d : ℕ} (m : Fin d → ℝ) (V : (Fin d → ℝ) → ℝ) :
    hamiltonian m V = fun q p ↦ kineticEnergy m p + V q := rfl

/-- Pointwise evaluation of `hamiltonian`. -/
@[simp, grind =] lemma hamiltonian_apply {d : ℕ} (m : Fin d → ℝ) (V : (Fin d → ℝ) → ℝ)
    (q p : Fin d → ℝ) : hamiltonian m V q p = kineticEnergy m p + V q := rfl

/-- Symmetry of the Hamiltonian under momentum reversal `p ↦ -p`. -/
lemma hamiltonian_neg_momentum {d : ℕ} (m : Fin d → ℝ) (V : (Fin d → ℝ) → ℝ)
    (q p : Fin d → ℝ) : hamiltonian m V q (-p) = hamiltonian m V q p := by
  simp [hamiltonian_apply, kineticEnergy_apply]

/-- Smoothness of `kineticEnergy` as a function of momenta `p : Fin d → ℝ`. -/
theorem contDiff_kineticEnergy {d : ℕ} (m : Fin d → ℝ) :
    ContDiff ℝ ∞ (kineticEnergy m) := by
  rw [kineticEnergy_def]
  fun_prop

/-- Unnormalized canonical Boltzmann factor $\exp(-\beta V(q))$ on configuration space. -/
noncomputable def canonicalPositionDensity {d : ℕ} (β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (q : Fin d → ℝ) : ℝ :=
  Real.exp (-β * V q)

/-- Pointwise evaluation of `canonicalPositionDensity`. -/
@[simp, grind =] lemma canonicalPositionDensity_apply {d : ℕ} (β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (q : Fin d → ℝ) : canonicalPositionDensity β V q = Real.exp (-β * V q) := rfl

/-- Strict positivity of `canonicalPositionDensity`. -/
theorem canonicalPositionDensity_pos {d : ℕ} (β : ℝ) (V : (Fin d → ℝ) → ℝ) (q : Fin d → ℝ) :
    0 < canonicalPositionDensity β V q :=
  Real.exp_pos _

/-- Configuration partition function $Z_\nu = \int_{\mathbb{R}^d} e^{-\beta V(q)}\,\mathrm{d}q$.
-/
noncomputable def positionPartitionFn {d : ℕ} (β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (refPos : Measure (Fin d → ℝ)) : ℝ :=
  ∫ q, canonicalPositionDensity β V q ∂refPos

/-- Normalized configurational Boltzmann–Gibbs measure $\nu(\mathrm{d}q) =
Z_\nu^{-1} e^{-\beta V(q)}\,\mathrm{d}q$ with respect to base reference measure `refPos`. -/
noncomputable def canonicalPositionMeasure {d : ℕ} (β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (refPos : Measure (Fin d → ℝ)) : Measure (Fin d → ℝ) :=
  refPos.withDensity fun q ↦
    ENNReal.ofReal ((positionPartitionFn β V refPos)⁻¹ * canonicalPositionDensity β V q)

/-- Definitional equation for `canonicalPositionMeasure`. -/
lemma canonicalPositionMeasure_def {d : ℕ} (β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (refPos : Measure (Fin d → ℝ)) :
    canonicalPositionMeasure β V refPos =
      refPos.withDensity fun q ↦
        ENNReal.ofReal ((positionPartitionFn β V refPos)⁻¹ * canonicalPositionDensity β V q) :=
  rfl

/-- Unnormalized canonical phase-space Boltzmann factor $\exp(-\beta H(q, p))$. -/
noncomputable def canonicalPhaseDensity {d : ℕ} (β : ℝ) (m : Fin d → ℝ) (V : (Fin d → ℝ) → ℝ)
    (x : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  Real.exp (-β * hamiltonian m V x.1 x.2)

/-- Pointwise evaluation of `canonicalPhaseDensity`. -/
@[simp, grind =] lemma canonicalPhaseDensity_apply {d : ℕ} (β : ℝ) (m : Fin d → ℝ)
    (V : (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) :
    canonicalPhaseDensity β m V (q, p) = Real.exp (-β * hamiltonian m V q p) := rfl

/-- Factorization of `canonicalPhaseDensity` into momentum and position Boltzmann factors. -/
theorem canonicalPhaseDensity_eq_mul {d : ℕ} (β : ℝ) (m : Fin d → ℝ) (V : (Fin d → ℝ) → ℝ)
    (q p : Fin d → ℝ) :
    canonicalPhaseDensity β m V (q, p) =
      canonicalPositionDensity β V q * Real.exp (-β * kineticEnergy m p) := by
  rw [canonicalPhaseDensity_apply, hamiltonian_apply,
    show -β * (kineticEnergy m p + V q) = -β * V q + -β * kineticEnergy m p by ring,
    Real.exp_add, canonicalPositionDensity_apply]

/-- Momentum Gaussian product measure $\bigotimes_{i=1}^d \mathcal{N}(0, m_i / \beta)$
representing the momentum marginal of the canonical ensemble at inverse temperature `β > 0`. -/
noncomputable def momentumGaussianMeasure {d : ℕ} (β : ℝ) (m : Fin d → ℝ) :
    Measure (Fin d → ℝ) :=
  Measure.pi fun i : Fin d ↦ gaussianReal 0 (Real.toNNReal (m i / β))

/-- Each coordinate of `momentumGaussianMeasure` is centered Gaussian with variance $m_i / \beta$.
-/
instance instIsProbabilityMeasureMomentumGaussian {d : ℕ} (β : ℝ) (m : Fin d → ℝ) :
    IsProbabilityMeasure (momentumGaussianMeasure β m) := by
  rw [momentumGaussianMeasure]
  infer_instance

/-- Exact Lebesgue density representation of `momentumGaussianMeasure`. -/
theorem momentumGaussianMeasure_eq_withDensity {d : ℕ} {β : ℝ} (hβ : 0 < β) {m : Fin d → ℝ}
    (hm : ∀ i, 0 < m i) :
    momentumGaussianMeasure β m =
      (volume : Measure (Fin d → ℝ)).withDensity fun p ↦
        ENNReal.ofReal ((∏ i : Fin d, (Real.sqrt (2 * Real.pi * (m i / β)))⁻¹) *
          Real.exp (-β * kineticEnergy m p)) := by
  rw [momentumGaussianMeasure]
  have hvar (i : Fin d) : Real.toNNReal (m i / β) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    exact div_pos (hm i) hβ
  have hcoe (i : Fin d) : ((Real.toNNReal (m i / β) : ℝ≥0) : ℝ) = m i / β :=
    Real.coe_toNNReal _ (div_pos (hm i) hβ).le
  simp_rw [gaussianReal_of_var_ne_zero 0 (hvar _)]
  have : ∀ i : Fin d, SigmaFinite ((volume : Measure ℝ).withDensity
      (gaussianPDF 0 (Real.toNNReal (m i / β)))) := fun i ↦ by
    rw [← gaussianReal_of_var_ne_zero 0 (hvar i)]
    infer_instance
  rw [TauCeti.pi_withDensity (fun _ : Fin d ↦ (volume : Measure ℝ))
    (fun i ↦ measurable_gaussianPDF 0 (Real.toNNReal (m i / β)))]
  change _ = (volume : Measure (Fin d → ℝ)).withDensity _
  congr 1 with p
  have hprod : ∏ i : Fin d, gaussianPDF 0 (Real.toNNReal (m i / β)) (p i) =
      ENNReal.ofReal (∏ i : Fin d, gaussianPDFReal 0 (Real.toNNReal (m i / β)) (p i)) := by
    simp only [gaussianPDF, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      gaussianPDFReal_nonneg 0 (Real.toNNReal (m i / β)) (p i)]
  rw [hprod]
  congr 1
  simp_rw [gaussianPDFReal, sub_zero, hcoe]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 1
  rw [kineticEnergy_apply]
  have hexp_eq : -β * (1 / 2 * ∑ i : Fin d, p i ^ 2 / m i) =
      ∑ i : Fin d, -(p i) ^ 2 / (2 * (m i / β)) := by
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmi : m i ≠ 0 := (hm i).ne'
    have hβne : β ≠ 0 := hβ.ne'
    field_simp
  exact congrArg Real.exp hexp_eq.symm

/-- Phase-space partition function $Z_\mu = \int e^{-\beta H(q,p)}\,\mathrm{d}q\,\mathrm{d}p$. -/
noncomputable def phasePartitionFn {d : ℕ} (β : ℝ) (m : Fin d → ℝ) (V : (Fin d → ℝ) → ℝ)
    (refPos : Measure (Fin d → ℝ)) : ℝ :=
  ∫ x, canonicalPhaseDensity β m V x ∂(refPos.prod (volume : Measure (Fin d → ℝ)))

/-- Normalized phase-space Boltzmann–Gibbs measure $\mu(\mathrm{d}q\,\mathrm{d}p) =
Z_\mu^{-1} e^{-\beta H(q,p)}\,\mathrm{d}q\,\mathrm{d}p$. -/
noncomputable def canonicalPhaseMeasure {d : ℕ} (β : ℝ) (m : Fin d → ℝ) (V : (Fin d → ℝ) → ℝ)
    (refPos : Measure (Fin d → ℝ)) : Measure ((Fin d → ℝ) × (Fin d → ℝ)) :=
  (refPos.prod (volume : Measure (Fin d → ℝ))).withDensity fun x ↦
    ENNReal.ofReal ((phasePartitionFn β m V refPos)⁻¹ * canonicalPhaseDensity β m V x)

/-- Positivity of the configuration partition function `Z_\nu` whenever the reference measure is
nonzero and `e^{-\beta V}` is integrable on `refPos`. -/
theorem positionPartitionFn_pos {d : ℕ} (β : ℝ) {V : (Fin d → ℝ) → ℝ}
    {refPos : Measure (Fin d → ℝ)} (href : refPos ≠ 0)
    (hint : Integrable (canonicalPositionDensity β V) refPos) :
    0 < positionPartitionFn β V refPos := by
  rw [positionPartitionFn, integral_pos_iff_support_of_nonneg
    (fun q ↦ (canonicalPositionDensity_pos β V q).le) hint]
  have hsupp : Function.support (canonicalPositionDensity β V) = Set.univ := by
    ext q
    simp [canonicalPositionDensity_apply, (Real.exp_pos _).ne']
  rw [hsupp]
  exact pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr href)

/-- `canonicalPositionMeasure` is a probability measure whenever `refPos ≠ 0` and
`e^{-\beta V} ∈ L^1(refPos)`. -/
theorem isProbabilityMeasure_canonicalPositionMeasure {d : ℕ} (β : ℝ) {V : (Fin d → ℝ) → ℝ}
    {refPos : Measure (Fin d → ℝ)} (href : refPos ≠ 0)
    (hint : Integrable (canonicalPositionDensity β V) refPos) :
    IsProbabilityMeasure (canonicalPositionMeasure β V refPos) := by
  have hZpos : 0 < positionPartitionFn β V refPos := positionPartitionFn_pos β href hint
  constructor
  rw [canonicalPositionMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hw : (fun q ↦ ENNReal.ofReal ((positionPartitionFn β V refPos)⁻¹ *
      canonicalPositionDensity β V q)) =
      fun q ↦ ENNReal.ofReal (positionPartitionFn β V refPos)⁻¹ *
        ENNReal.ofReal (canonicalPositionDensity β V q) := by
    ext q
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hZpos.le)]
  rw [hw, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hint_nn : 0 ≤ᵐ[refPos] canonicalPositionDensity β V :=
    ae_of_all _ fun q ↦ (canonicalPositionDensity_pos β V q).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hint_nn, ← positionPartitionFn,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hZpos.le), inv_mul_cancel₀ hZpos.ne', ENNReal.ofReal_one]

private theorem integrable_exp_neg_kineticEnergy {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) :
    Integrable (fun p : Fin d → ℝ ↦ Real.exp (-β * kineticEnergy m p))
      (volume : Measure (Fin d → ℝ)) := by
  have heq : (fun p : Fin d → ℝ ↦ Real.exp (-β * kineticEnergy m p)) =
      fun p ↦ ∏ i : Fin d, Real.exp (-(β / (2 * m i)) * (p i) ^ 2) := by
    ext p
    rw [kineticEnergy_apply, Finset.mul_sum, Finset.mul_sum, ← Real.exp_sum]
    refine congrArg Real.exp (Finset.sum_congr rfl fun i _ ↦ ?_)
    ring
  rw [heq]
  have hf_int (i : Fin d) : Integrable (fun x : ℝ ↦ Real.exp (-(β / (2 * m i)) * x ^ 2))
      (volume : Measure ℝ) :=
    integrable_exp_neg_mul_sq (by have := hm i; positivity)
  exact MeasureTheory.Integrable.fintype_prod hf_int

/-- Exact integral of `Real.exp (-β * kineticEnergy m p)` over Lebesgue measure on momenta. -/
theorem integral_exp_neg_kineticEnergy {d : ℕ} {β : ℝ} (hβ : 0 < β) {m : Fin d → ℝ}
    (hm : ∀ i, 0 < m i) :
    ∫ p : Fin d → ℝ, Real.exp (-β * kineticEnergy m p) =
      ∏ i : Fin d, Real.sqrt (2 * Real.pi * (m i / β)) := by
  let Cmom : ℝ := ∏ i : Fin d, (Real.sqrt (2 * Real.pi * (m i / β)))⁻¹
  have hCmom_pos : 0 < Cmom := Finset.prod_pos fun i _ ↦
    inv_pos.mpr (Real.sqrt_pos.mpr (by have := hm i; positivity))
  have hp_univ := measure_univ (μ := momentumGaussianMeasure β m)
  rw [momentumGaussianMeasure_eq_withDensity hβ hm, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ] at hp_univ
  have hint : Integrable (fun p : Fin d → ℝ ↦ Real.exp (-β * kineticEnergy m p))
      (volume : Measure (Fin d → ℝ)) := integrable_exp_neg_kineticEnergy hβ hm
  have hint_c : Integrable (fun p : Fin d → ℝ ↦ Cmom * Real.exp (-β * kineticEnergy m p))
      (volume : Measure (Fin d → ℝ)) := hint.const_mul Cmom
  have hnn : 0 ≤ᵐ[(volume : Measure (Fin d → ℝ))]
      fun p ↦ Cmom * Real.exp (-β * kineticEnergy m p) :=
    ae_of_all _ fun p ↦ mul_nonneg hCmom_pos.le (Real.exp_pos _).le
  have hreal := congrArg ENNReal.toReal hp_univ
  rw [ENNReal.toReal_one, ← ofReal_integral_eq_lintegral_ofReal hint_c hnn,
    ENNReal.toReal_ofReal (integral_nonneg fun p ↦ mul_nonneg hCmom_pos.le (Real.exp_pos _).le),
    integral_const_mul] at hreal
  have hdiv : ∫ p : Fin d → ℝ, Real.exp (-β * kineticEnergy m p) = Cmom⁻¹ :=
    eq_inv_of_mul_eq_one_right hreal
  rw [hdiv]
  simp only [Cmom, Finset.prod_inv_distrib, inv_inv]

/-- Exact formula relating `phasePartitionFn` and `positionPartitionFn` via the Gaussian momentum
integral factor. -/
theorem phasePartitionFn_eq_mul {d : ℕ} {β : ℝ} (hβ : 0 < β) {m : Fin d → ℝ}
    (hm : ∀ i, 0 < m i) {V : (Fin d → ℝ) → ℝ} {refPos : Measure (Fin d → ℝ)} [SFinite refPos]
    (hint : Integrable (canonicalPositionDensity β V) refPos) :
    phasePartitionFn β m V refPos =
      positionPartitionFn β V refPos * ∏ i : Fin d, Real.sqrt (2 * Real.pi * (m i / β)) := by
  rw [phasePartitionFn]
  have hprod : (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦ canonicalPhaseDensity β m V x) =
      fun x ↦ canonicalPositionDensity β V x.1 * Real.exp (-β * kineticEnergy m x.2) :=
    funext fun ⟨q, p⟩ ↦ canonicalPhaseDensity_eq_mul β m V q p
  rw [hprod]
  have hint_prod : Integrable (fun x : (Fin d → ℝ) × (Fin d → ℝ) ↦
      canonicalPositionDensity β V x.1 * Real.exp (-β * kineticEnergy m x.2))
      (refPos.prod (volume : Measure (Fin d → ℝ))) :=
    hint.mul_prod (integrable_exp_neg_kineticEnergy hβ hm)
  rw [integral_prod _ hint_prod]
  simp_rw [integral_const_mul]
  rw [integral_mul_const, ← positionPartitionFn, integral_exp_neg_kineticEnergy hβ hm]

/-- `phasePartitionFn` is strictly positive whenever `refPos ≠ 0` and `e^{-\beta V} ∈ L^1(refPos)`.
-/
theorem phasePartitionFn_pos {d : ℕ} {β : ℝ} (hβ : 0 < β) {m : Fin d → ℝ} (hm : ∀ i, 0 < m i)
    {V : (Fin d → ℝ) → ℝ} {refPos : Measure (Fin d → ℝ)} [SFinite refPos] (href : refPos ≠ 0)
    (hint : Integrable (canonicalPositionDensity β V) refPos) :
    0 < phasePartitionFn β m V refPos := by
  rw [phasePartitionFn_eq_mul hβ hm hint]
  exact mul_pos (positionPartitionFn_pos β href hint)
    (Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (by have := hm i; positivity))

/-- The product of `canonicalPositionMeasure` and `momentumGaussianMeasure` equals
`canonicalPhaseMeasure` when `refPos ≠ 0` and `e^{-\beta V} ∈ L^1(refPos)`. -/
theorem prod_canonicalPosition_momentumGaussian_eq_canonicalPhase {d : ℕ}
    {β : ℝ} (hβ : 0 < β) {m : Fin d → ℝ} (hm : ∀ i, 0 < m i)
    {V : (Fin d → ℝ) → ℝ} {refPos : Measure (Fin d → ℝ)} [SFinite refPos] (href : refPos ≠ 0)
    (hint : Integrable (canonicalPositionDensity β V) refPos) :
    (canonicalPositionMeasure β V refPos).prod (momentumGaussianMeasure β m) =
      canonicalPhaseMeasure β m V refPos := by
  have hZν_pos : 0 < positionPartitionFn β V refPos := positionPartitionFn_pos β href hint
  have hZμ_pos : 0 < phasePartitionFn β m V refPos := phasePartitionFn_pos hβ hm href hint
  let Cmom : ℝ := ∏ i : Fin d, (Real.sqrt (2 * Real.pi * (m i / β)))⁻¹
  have hCmom_pos : 0 < Cmom := Finset.prod_pos fun i _ ↦
    inv_pos.mpr (Real.sqrt_pos.mpr (by have := hm i; positivity))
  have hZmul : (positionPartitionFn β V refPos)⁻¹ * Cmom = (phasePartitionFn β m V refPos)⁻¹ := by
    rw [phasePartitionFn_eq_mul hβ hm hint]
    simp only [Cmom, Finset.prod_inv_distrib]
    have hsqrt : (∏ i : Fin d, Real.sqrt (2 * Real.pi * (m i / β))) ≠ 0 :=
      (Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (by have := hm i; positivity)).ne'
    have hZne : positionPartitionFn β V refPos ≠ 0 := hZν_pos.ne'
    field_simp
  rw [canonicalPositionMeasure, momentumGaussianMeasure_eq_withDensity hβ hm, canonicalPhaseMeasure]
  have hae_q : AEMeasurable (fun q ↦ ENNReal.ofReal
      ((positionPartitionFn β V refPos)⁻¹ * canonicalPositionDensity β V q)) refPos :=
    ((hint.aemeasurable.const_mul _).ennreal_ofReal)
  have hmeas_p : Measurable (fun p : Fin d → ℝ ↦
      ENNReal.ofReal (Cmom * Real.exp (-β * kineticEnergy m p))) :=
    ((Real.continuous_exp.comp (continuous_const.mul
      (contDiff_kineticEnergy m).continuous)).const_mul Cmom).measurable.ennreal_ofReal
  rw [prod_withDensity₀ hae_q hmeas_p.aemeasurable]
  congr 1 with ⟨q, p⟩
  dsimp only
  have h1 : 0 ≤ (positionPartitionFn β V refPos)⁻¹ * canonicalPositionDensity β V q :=
    mul_nonneg (inv_nonneg.mpr hZν_pos.le) (canonicalPositionDensity_pos β V q).le
  rw [← ENNReal.ofReal_mul h1, canonicalPhaseDensity_eq_mul β m V q p]
  congr 1
  calc ((positionPartitionFn β V refPos)⁻¹ * canonicalPositionDensity β V q) *
        (Cmom * Real.exp (-β * kineticEnergy m p)) =
      ((positionPartitionFn β V refPos)⁻¹ * Cmom) *
        (canonicalPositionDensity β V q * Real.exp (-β * kineticEnergy m p)) := by ring
    _ = (phasePartitionFn β m V refPos)⁻¹ *
        (canonicalPositionDensity β V q * Real.exp (-β * kineticEnergy m p)) := by rw [hZmul]

/-- `canonicalPhaseMeasure` is a probability measure whenever `refPos ≠ 0` and
`e^{-\beta V} ∈ L^1(refPos)`. -/
theorem isProbabilityMeasure_canonicalPhaseMeasure {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) {V : (Fin d → ℝ) → ℝ}
    {refPos : Measure (Fin d → ℝ)} [SFinite refPos] (href : refPos ≠ 0)
    (hint : Integrable (canonicalPositionDensity β V) refPos) :
    IsProbabilityMeasure (canonicalPhaseMeasure β m V refPos) := by
  rw [← prod_canonicalPosition_momentumGaussian_eq_canonicalPhase hβ hm href hint]
  have : IsProbabilityMeasure (canonicalPositionMeasure β V refPos) :=
    isProbabilityMeasure_canonicalPositionMeasure β href hint
  infer_instance

/-- The position marginal of `canonicalPhaseMeasure` equals `canonicalPositionMeasure`. -/
theorem position_marginal_canonicalPhaseMeasure {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) {V : (Fin d → ℝ) → ℝ}
    {refPos : Measure (Fin d → ℝ)} [SFinite refPos] (href : refPos ≠ 0)
    (hint : Integrable (canonicalPositionDensity β V) refPos) :
    (canonicalPhaseMeasure β m V refPos).map Prod.fst = canonicalPositionMeasure β V refPos := by
  have : IsProbabilityMeasure (canonicalPositionMeasure β V refPos) :=
    isProbabilityMeasure_canonicalPositionMeasure β href hint
  rw [← prod_canonicalPosition_momentumGaussian_eq_canonicalPhase hβ hm href hint,
    Measure.map_fst_prod, measure_univ, one_smul]

/-- The momentum marginal of `canonicalPhaseMeasure` equals `momentumGaussianMeasure`. -/
theorem momentum_marginal_canonicalPhaseMeasure {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {m : Fin d → ℝ} (hm : ∀ i, 0 < m i) {V : (Fin d → ℝ) → ℝ}
    {refPos : Measure (Fin d → ℝ)} [SFinite refPos] (href : refPos ≠ 0)
    (hint : Integrable (canonicalPositionDensity β V) refPos) :
    (canonicalPhaseMeasure β m V refPos).map Prod.snd = momentumGaussianMeasure β m := by
  have : IsProbabilityMeasure (canonicalPositionMeasure β V refPos) :=
    isProbabilityMeasure_canonicalPositionMeasure β href hint
  rw [← prod_canonicalPosition_momentumGaussian_eq_canonicalPhase hβ hm href hint,
    Measure.map_snd_prod, measure_univ, one_smul]

end StatisticalPhysics

section ParadigmaticSystems

/-- Boundary condition specification for one-dimensional atom chains (`fixed`, `free`, or
`periodic`). -/
inductive ChainBoundary
  | fixed
  | free
  | periodic
  deriving DecidableEq, Repr

/-- Two-dimensional entropic switch potential
$V(x, y) = 3 e^{-x^2}(e^{-(y - 1/3)^2} - e^{-(y - 5/3)^2})
  - 5 e^{-y^2}(e^{-(x - 1)^2} + e^{-(x + 1)^2}) + 0.2 x^4 + 0.2 (y - 1/3)^4$. -/
noncomputable def entropicSwitchPotential (q : Fin 2 → ℝ) : ℝ :=
  let x := q 0
  let y := q 1
  3 * Real.exp (-(x ^ 2)) *
      (Real.exp (-((y - 1 / 3) ^ 2)) - Real.exp (-((y - 5 / 3) ^ 2))) -
    5 * Real.exp (-(y ^ 2)) *
      (Real.exp (-((x - 1) ^ 2)) + Real.exp (-((x + 1) ^ 2))) +
    (1 / 5 : ℝ) * x ^ 4 + (1 / 5 : ℝ) * (y - 1 / 3) ^ 4

/-- Pointwise evaluation of `entropicSwitchPotential`. -/
@[simp, grind =] lemma entropicSwitchPotential_apply (q : Fin 2 → ℝ) :
    entropicSwitchPotential q =
      3 * Real.exp (-((q 0) ^ 2)) *
          (Real.exp (-((q 1 - 1 / 3) ^ 2)) - Real.exp (-((q 1 - 5 / 3) ^ 2))) -
        5 * Real.exp (-((q 1) ^ 2)) *
          (Real.exp (-((q 0 - 1) ^ 2)) + Real.exp (-((q 0 + 1) ^ 2))) +
        (1 / 5 : ℝ) * (q 0) ^ 4 + (1 / 5 : ℝ) * (q 1 - 1 / 3) ^ 4 := rfl

/-- Smoothness ($C^\infty$) of `entropicSwitchPotential`. -/
theorem contDiff_entropicSwitchPotential : ContDiff ℝ ∞ entropicSwitchPotential := by
  have hx : ContDiff ℝ ∞ (fun q : Fin 2 → ℝ ↦ q 0) :=
    contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0
  have hy : ContDiff ℝ ∞ (fun q : Fin 2 → ℝ ↦ q 1) :=
    contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1
  unfold entropicSwitchPotential
  fun_prop

/-- Left ghost coordinate $q_0$ for an $N$-atom chain under boundary condition `bc`. -/
def chainLeftGhost {N : ℕ} (hN : 0 < N) (bc : ChainBoundary) (q : Fin N → ℝ) : ℝ :=
  match bc with
  | .fixed => 0
  | .free => q ⟨0, hN⟩
  | .periodic => q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩

/-- Right ghost coordinate $q_{N+1}$ for an $N$-atom chain under boundary condition `bc`. -/
def chainRightGhost {N : ℕ} (hN : 0 < N) (bc : ChainBoundary) (q : Fin N → ℝ) : ℝ :=
  match bc with
  | .fixed => 0
  | .free => q ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  | .periodic => q ⟨0, hN⟩

/-- Extended coordinate $q_i$ for $0 \le i \le N + 1$ of an $N$-atom chain under `bc`. -/
def chainPosition {N : ℕ} (hN : 0 < N) (bc : ChainBoundary) (q : Fin N → ℝ) (i : ℕ) : ℝ :=
  if hi0 : i = 0 then chainLeftGhost hN bc q
  else if hiN : i ≤ N then q ⟨i - 1, by omega⟩
  else chainRightGhost hN bc q

@[simp, grind =] lemma chainPosition_zero {N : ℕ} (hN : 0 < N) (bc : ChainBoundary)
    (q : Fin N → ℝ) :
    chainPosition hN bc q 0 = chainLeftGhost hN bc q := rfl

lemma chainPosition_of_pos_le {N : ℕ} (hN : 0 < N) (bc : ChainBoundary) (q : Fin N → ℝ)
    {i : ℕ} (hi0 : i ≠ 0) (hiN : i ≤ N) :
    chainPosition hN bc q i = q ⟨i - 1, by omega⟩ := by
  dsimp only [chainPosition]; split_ifs <;> [exact absurd ‹_› hi0; rfl]

lemma chainPosition_of_gt {N : ℕ} (hN : 0 < N) (bc : ChainBoundary) (q : Fin N → ℝ)
    {i : ℕ} (hiN : N < i) :
    chainPosition hN bc q i = chainRightGhost hN bc q := by
  dsimp only [chainPosition]; split_ifs <;> [omega; omega; rfl]

/-- Interaction Hamiltonian
$H(q, p) = \sum_{i=1}^N \frac{p_i^2}{2 m_i} + \sum_{i=1}^{N+1} v(q_i - q_{i-1})$
for a one-dimensional nearest-neighbor atom chain of $N$ particles. -/
noncomputable def chainHamiltonian {N : ℕ} (hN : 0 < N) (bc : ChainBoundary)
    (m : Fin N → ℝ) (v : ℝ → ℝ) (q p : Fin N → ℝ) : ℝ :=
  kineticEnergy m p +
    ∑ i ∈ Finset.Icc 1 (N + 1), v (chainPosition hN bc q i - chainPosition hN bc q (i - 1))

/-- Bulk particle energy $e_i(q, p) = \frac{p_i^2}{2 m_i} +
\frac{1}{2}\bigl(v(q_i - q_{i-1}) + v(q_{i+1} - q_i)\bigr)$ of the $i$-th atom ($1 \le i \le N$). -/
noncomputable def chainBulkEnergy {N : ℕ} (hN : 0 < N) (bc : ChainBoundary)
    (m : Fin N → ℝ) (v : ℝ → ℝ) (q p : Fin N → ℝ) (i : Fin N) : ℝ :=
  (p i) ^ 2 / (2 * m i) +
    (1 / 2 : ℝ) *
      (v (q i - chainPosition hN bc q i.1) + v (chainPosition hN bc q (i.1 + 2) - q i))

@[simp, grind =] lemma chainBulkEnergy_apply {N : ℕ} (hN : 0 < N) (bc : ChainBoundary)
    (m : Fin N → ℝ) (v : ℝ → ℝ) (q p : Fin N → ℝ) (i : Fin N) :
    chainBulkEnergy hN bc m v q p i =
      (p i) ^ 2 / (2 * m i) +
        (1 / 2 : ℝ) *
          (v (q i - chainPosition hN bc q i.1) + v (chainPosition hN bc q (i.1 + 2) - q i)) := rfl

/-- Fermi–Pasta–Ulam–Tsingou (FPUT) elementary interaction potential
$v(r) = \frac{r^2}{2} + \frac{\alpha r^3}{3} + \frac{\beta r^4}{4}$. -/
noncomputable def fputPotential (α β r : ℝ) : ℝ :=
  r ^ 2 / 2 + α * r ^ 3 / 3 + β * r ^ 4 / 4

/-- Pointwise evaluation of `fputPotential`. -/
@[simp, grind =] lemma fputPotential_apply (α β r : ℝ) :
    fputPotential α β r = r ^ 2 / 2 + α * r ^ 3 / 3 + β * r ^ 4 / 4 := rfl

/-- Zero value at equilibrium separation for `fputPotential`. -/
lemma fputPotential_zero (α β : ℝ) : fputPotential α β 0 = 0 := by
  simp [fputPotential_apply]

/-- Smoothness of `fputPotential`. -/
theorem contDiff_fputPotential (α β : ℝ) : ContDiff ℝ ∞ (fputPotential α β) := by
  unfold fputPotential
  fun_prop

/-- Rotor elementary interaction potential $v(r) = 1 - \cos r$. -/
noncomputable def rotorPotential (r : ℝ) : ℝ := 1 - Real.cos r

/-- Pointwise evaluation of `rotorPotential`. -/
@[simp, grind =] lemma rotorPotential_apply (r : ℝ) : rotorPotential r = 1 - Real.cos r := rfl

/-- Zero value and global nonnegativity of `rotorPotential`. -/
lemma rotorPotential_zero : rotorPotential 0 = 0 := by simp [rotorPotential_apply]

lemma rotorPotential_nonneg (r : ℝ) : 0 ≤ rotorPotential r :=
  sub_nonneg.mpr (Real.cos_le_one r)

/-- Smoothness of `rotorPotential`. -/
theorem contDiff_rotorPotential : ContDiff ℝ ∞ rotorPotential := by
  unfold rotorPotential
  fun_prop

/-- Elementary Lennard–Jones pair interaction
$v_{\mathrm{LJ}}(r) = 4\varepsilon\bigl((\sigma/r)^{12} - (\sigma/r)^6\bigr)$. -/
noncomputable def lennardJonesPair (ε σ r : ℝ) : ℝ :=
  4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6)

/-- Pointwise evaluation of `lennardJonesPair`. -/
@[simp, grind =] lemma lennardJonesPair_apply (ε σ r : ℝ) :
    lennardJonesPair ε σ r = 4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6) := rfl

/-- At $r = \sigma \neq 0$, the Lennard–Jones pair interaction vanishes. -/
theorem lennardJonesPair_sigma (ε : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    lennardJonesPair ε σ σ = 0 := by
  rw [lennardJonesPair_apply, div_self hσ, one_pow, one_pow, sub_self, mul_zero]

/-- Sharp global lower bound $v_{\mathrm{LJ}}(r) \ge -\varepsilon$ for all $\varepsilon \ge 0$ and
all $r \in \mathbb{R}$. -/
theorem lennardJonesPair_ge_neg_eps {ε : ℝ} (hε : 0 ≤ ε) (σ r : ℝ) :
    -ε ≤ lennardJonesPair ε σ r := by
  rw [lennardJonesPair_apply]
  have hsq : 0 ≤ ((σ / r) ^ 6 - 1 / 2 : ℝ) ^ 2 := sq_nonneg _
  have hid : 4 * ((σ / r) ^ 12 - (σ / r) ^ 6) =
      4 * ((σ / r) ^ 6 - 1 / 2) ^ 2 - 1 := by ring
  nlinarith

/-- Exact global minimum value $v_{\mathrm{LJ}}(2^{1/6}\sigma) = -\varepsilon$ for $\sigma > 0$.
-/
theorem lennardJonesPair_min (ε : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    lennardJonesPair ε σ ((2 : ℝ) ^ ((1 : ℝ) / 6) * σ) = -ε := by
  rw [lennardJonesPair_apply]
  have h2pow : ((2 : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 = 2 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 6)) 6,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpos : (2 : ℝ) ^ ((1 : ℝ) / 6) ≠ 0 := by positivity
  have hdiv : σ / ((2 : ℝ) ^ ((1 : ℝ) / 6) * σ) = ((2 : ℝ) ^ ((1 : ℝ) / 6))⁻¹ := by
    field_simp [hσ.ne']
  have h6 : (σ / ((2 : ℝ) ^ ((1 : ℝ) / 6) * σ)) ^ 6 = (1 / 2 : ℝ) := by
    rw [hdiv, inv_pow, h2pow]; norm_num
  have h12 : (σ / ((2 : ℝ) ^ ((1 : ℝ) / 6) * σ)) ^ 12 = (1 / 4 : ℝ) := by
    rw [show (12 : ℕ) = 6 * 2 by rfl, pow_mul, h6]; norm_num
  rw [h12, h6]
  ring

/-- Pairwise 3D Lennard–Jones potential energy $V(q) = \sum_{1 \le i < j \le N}
v_{\mathrm{LJ}}(\|q_i - q_j\|_2)$ for $N$ atoms in $\mathbb{R}^3$. -/
noncomputable def lennardJonesPotential {N : ℕ} (ε σ : ℝ) (q : Fin N → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
    lennardJonesPair ε σ (Real.sqrt (∑ k : Fin 3, (q i k - q j k) ^ 2))

end ParadigmaticSystems

end Papers.arxiv_2605_10507
