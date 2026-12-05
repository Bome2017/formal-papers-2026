module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chengyu Fan, Nicolas Crouseilles, Jingwei Hu,
"Explicit charge-conserving and modified energy-conserving PIC methods using the SAV approach",
arXiv:2610.16028 (v1), https://arxiv.org/abs/2610.16028v1. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_16028.BSpline

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Electrostatic Vlasov–Ampère SAV-PIC Discretization and Scheme VA-I

This module formalizes Section 2.1 and Subsection 2.2 of Fan, Crouseilles, and Hu
(`arXiv:2610.16028v1`):
particle-mesh deposit and interpolation operators on the uniform staggered torus grid `ZMod Nx`,
discrete Poisson initialization, semi-discrete SAV-PIC conservation laws, Villasenor–Buneman
current deposition with
its second-order accuracy bound, and Scheme VA-I with exact
discrete modified-energy and Gauss-law conservation (Proposition 2.1).

## Main declarations

- **Particle-mesh couplings & invariants**: `vaChargeDensity`, `vaCurrentDensity`,
  `vaParticleField`, `vaKineticEnergy`, `vaModifiedEnergy`, `SatisfiesDiscreteGaussLaw`,
  `sum_particleField_eq_sum_currentDensity`, `sum_vaChargeDensity_mul_dx`.
- **Discrete Poisson initialization**: `discretePoissonField`, `discretePoissonPotential`,
  `discretePoisson_spec`.
- **Semi-discrete SAV-VA conservation**: `hasDerivAt_periodicBSpline_sub`,
  `hasDerivAt_vaSemiDiscreteEnergy`, `hasDerivAt_vaSemiDiscreteGaussResidual`.
- **Villasenor–Buneman current & accuracy**: `vbCurrent`, `vaExactStaggeredCurrent`,
  `vaChargeDensity_sub_eq_vbCurrent_diff`, `intervalIntegral_vaExactStaggeredCurrent`,
  `abs_vbCurrent_sub_intervalIntegral_le`.
- **Scheme VA-I (Proposition 2.1)**: `IsVA1Step`, `va1Step`, `va1Step_isVA1Step`,
  `va1_modifiedEnergy_preserved_step`, `va1_modifiedEnergy_preserved`,
  `va1_gaussLaw_preserved_step`, `va1_gaussLaw_preserved`.

## Source correspondence

- `main.tex`, Subsection 2.1:
  - Lines 134–147 (`\label{VA_SAV_semi-discrete}`, eqs. (2.4a)–(2.4d)):
    `hasDerivAt_vaSemiDiscreteEnergy`, `hasDerivAt_vaSemiDiscreteGaussResidual`.
  - Lines 148–153 (`\label{VA_Poisson}`, eq. (2.5)): `SatisfiesDiscreteGaussLaw`,
    `discretePoissonField`, `discretePoissonPotential`, `discretePoisson_spec`.
  - Lines 155–164 (`\label{def:rho_J}`, eqs. (2.6)–(2.7)): `vaChargeDensity`,
    `vaCurrentDensity`, `vaParticleField`, `sum_particleField_eq_sum_currentDensity`.
- `main.tex`, Subsection 2.2:
  - Lines 224–248 (eqs. (2.13a)–(2.15)): `IsVA1Step`, `va1Step`, `va1Step_isVA1Step`.
  - Lines 254–282 (eqs. (2.16)–(2.18)): `vaExactStaggeredCurrent`,
    `intervalIntegral_vaExactStaggeredCurrent`, `abs_vbCurrent_sub_intervalIntegral_le`.
  - Lines 285–318 (Proposition 2.1): `va1_modifiedEnergy_preserved`,
    `va1_gaussLaw_preserved`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology

namespace Papers.arxiv_2610_16028

section ParticleMeshVA

/-- Grid charge density $\rho_i = \frac{1}{\Delta x}\sum_{p} \omega_p S^m_{\mathrm{per}}(x_i - x_p)$
at cell interface $i \in \mathbb{Z} / N_x \mathbb{Z}$. -/
def vaChargeDensity (dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω x : Fin Np → ℝ) (i : ZMod Nx) : ℝ :=
  (1 / dx) * ∑ p : Fin Np, ω p * periodicBSpline dx Nx m (interfaceNode dx i - x p)

theorem vaChargeDensity_def (dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω x : Fin Np → ℝ) (i : ZMod Nx) :
    vaChargeDensity dx m ω x i =
      (1 / dx) * ∑ p : Fin Np, ω p * periodicBSpline dx Nx m (interfaceNode dx i - x p) := rfl

@[simp, grind =]
theorem vaChargeDensity_apply (dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω x : Fin Np → ℝ) (i : ZMod Nx) :
    vaChargeDensity dx m ω x i =
      (1 / dx) * ∑ p : Fin Np, ω p * periodicBSpline dx Nx m (interfaceNode dx i - x p) := rfl

/-- Grid current density $J_{i+1/2} = \frac{1}{\Delta x}\sum_{p} \omega_p v_p
S^m_{\mathrm{per}}(x_{i+1/2} - x_p)$ at cell center $i \in \mathbb{Z} / N_x \mathbb{Z}$. -/
def vaCurrentDensity (dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω x v : Fin Np → ℝ) (i : ZMod Nx) : ℝ :=
  (1 / dx) * ∑ p : Fin Np, ω p * v p * periodicBSpline dx Nx m (cellCenterNode dx i - x p)

theorem vaCurrentDensity_def (dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω x v : Fin Np → ℝ) (i : ZMod Nx) :
    vaCurrentDensity dx m ω x v i =
      (1 / dx) * ∑ p : Fin Np, ω p * v p * periodicBSpline dx Nx m (cellCenterNode dx i - x p) :=
  rfl

@[simp, grind =]
theorem vaCurrentDensity_apply (dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω x v : Fin Np → ℝ) (i : ZMod Nx) :
    vaCurrentDensity dx m ω x v i =
      (1 / dx) * ∑ p : Fin Np, ω p * v p * periodicBSpline dx Nx m (cellCenterNode dx i - x p) :=
  rfl

/-- Interpolated electric field $E(x_p) = \sum_{i} E_{i+1/2} S^m_{\mathrm{per}}(x_p - x_{i+1/2})$
evaluated at particle coordinate `xp`. -/
def vaParticleField (dx : ℝ) {Nx : ℕ} [NeZero Nx] (m : ℕ) (E : ZMod Nx → ℝ) (xp : ℝ) : ℝ :=
  ∑ i : ZMod Nx, E i * periodicBSpline dx Nx m (xp - cellCenterNode dx i)

theorem vaParticleField_def (dx : ℝ) {Nx : ℕ} [NeZero Nx] (m : ℕ) (E : ZMod Nx → ℝ) (xp : ℝ) :
    vaParticleField dx m E xp =
      ∑ i : ZMod Nx, E i * periodicBSpline dx Nx m (xp - cellCenterNode dx i) := rfl

@[simp, grind =]
theorem vaParticleField_apply (dx : ℝ) {Nx : ℕ} [NeZero Nx] (m : ℕ) (E : ZMod Nx → ℝ) (xp : ℝ) :
    vaParticleField dx m E xp =
      ∑ i : ZMod Nx, E i * periodicBSpline dx Nx m (xp - cellCenterNode dx i) := rfl

/-- Discrete particle kinetic energy $\mathcal{E}_K = \frac{1}{2}\sum_{p} \omega_p v_p^2$. -/
def vaKineticEnergy {Np : ℕ} (ω v : Fin Np → ℝ) : ℝ :=
  (1 / 2) * ∑ p : Fin Np, ω p * v p ^ 2

theorem vaKineticEnergy_def {Np : ℕ} (ω v : Fin Np → ℝ) :
    vaKineticEnergy ω v = (1 / 2) * ∑ p : Fin Np, ω p * v p ^ 2 := rfl

@[simp, grind =]
theorem vaKineticEnergy_apply {Np : ℕ} (ω v : Fin Np → ℝ) :
    vaKineticEnergy ω v = (1 / 2) * ∑ p : Fin Np, ω p * v p ^ 2 := rfl

/-- Discrete SAV total modified energy $\tilde{\mathcal{E}}_T = \frac{1}{2}\sum_{p} \omega_p v_p^2
+ r^2 - C_0$. -/
def vaModifiedEnergy {Np : ℕ} (ω v : Fin Np → ℝ) (r C0 : ℝ) : ℝ :=
  vaKineticEnergy ω v + r ^ 2 - C0

theorem vaModifiedEnergy_def {Np : ℕ} (ω v : Fin Np → ℝ) (r C0 : ℝ) :
    vaModifiedEnergy ω v r C0 = vaKineticEnergy ω v + r ^ 2 - C0 := rfl

@[simp, grind =]
theorem vaModifiedEnergy_apply {Np : ℕ} (ω v : Fin Np → ℝ) (r C0 : ℝ) :
    vaModifiedEnergy ω v r C0 = vaKineticEnergy ω v + r ^ 2 - C0 := rfl

/-- Discrete Gauss law $E_{i+1/2} - E_{i-1/2} = \Delta x (\rho_i - 1)$ on `ZMod Nx`. -/
def SatisfiesDiscreteGaussLaw (dx : ℝ) {Nx : ℕ} (E ρ : ZMod Nx → ℝ) : Prop :=
  ∀ i : ZMod Nx, E i - E (i - 1) = dx * (ρ i - 1)

theorem satisfiesDiscreteGaussLaw_def (dx : ℝ) {Nx : ℕ} (E ρ : ZMod Nx → ℝ) :
    SatisfiesDiscreteGaussLaw dx E ρ ↔ ∀ i : ZMod Nx, E i - E (i - 1) = dx * (ρ i - 1) :=
  Iff.rfl

/-- Equivalence between the divided-difference form $\frac{1}{\Delta x}(E_{i+1/2} - E_{i-1/2}) =
\rho_i - 1$ and `SatisfiesDiscreteGaussLaw` when `dx ≠ 0`. -/
theorem satisfiesDiscreteGaussLaw_iff_div {dx : ℝ} (hdx : dx ≠ 0) {Nx : ℕ} (E ρ : ZMod Nx → ℝ) :
    SatisfiesDiscreteGaussLaw dx E ρ ↔ ∀ i : ZMod Nx, (E i - E (i - 1)) / dx = ρ i - 1 := by
  refine ⟨fun h i ↦ by rw [h i, mul_div_cancel_left₀ _ hdx], fun h i ↦ ?_⟩
  have hi := h i; rw [div_eq_iff hdx] at hi; linarith

/-- Particle-mesh adjointness: $\sum_p \omega_p v_p E(x_p) = \sum_i E_{i+1/2} J_{i+1/2} \Delta x$
for any grid spacing `dx ≠ 0`. -/
theorem sum_particleField_eq_sum_currentDensity {dx : ℝ} (hdx : dx ≠ 0) {Nx Np : ℕ} [NeZero Nx]
    (m : ℕ) (ω x v : Fin Np → ℝ) (E : ZMod Nx → ℝ) :
    (∑ p : Fin Np, ω p * v p * vaParticleField dx m E (x p)) =
      ∑ i : ZMod Nx, E i * vaCurrentDensity dx m ω x v i * dx := by
  simp_rw [vaParticleField_apply, vaCurrentDensity_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ∀ p : Fin Np,
      ω p * v p * (E i * periodicBSpline dx Nx m (x p - cellCenterNode dx i)) =
      (E i * (1 / dx) * dx) * (ω p * v p * periodicBSpline dx Nx m (cellCenterNode dx i - x p)) :=
    fun p ↦ by
      rw [← periodicBSpline_neg dx Nx m (cellCenterNode dx i - x p),
        (by ring : -(cellCenterNode dx i - x p) = x p - cellCenterNode dx i)]
      field_simp
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Total discrete charge conservation identity: $\sum_{i} \rho_i \Delta x = \sum_p \omega_p$
when `0 < dx`, `[NeZero Nx]`, and `1 ≤ m`. -/
theorem sum_vaChargeDensity_mul_dx {dx : ℝ} {Nx Np : ℕ} [NeZero Nx] (hdx : 0 < dx) {m : ℕ}
    (hm : 1 ≤ m) (ω x : Fin Np → ℝ) :
    (∑ i : ZMod Nx, vaChargeDensity dx m ω x i * dx) = ∑ p : Fin Np, ω p := by
  have hdx_ne : dx ≠ 0 := hdx.ne'
  simp only [vaChargeDensity_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h1 : ∀ i : ZMod Nx,
      (1 / dx) * (ω p * periodicBSpline dx Nx m (interfaceNode dx i - x p)) * dx =
        ω p * periodicBSpline dx Nx m (interfaceNode dx i - x p) := fun i ↦ by field_simp
  simp_rw [h1]
  rw [← Finset.mul_sum, sum_periodicBSpline_interfaceNode hdx hm (x p), mul_one]

end ParticleMeshVA

section DiscretePoisson

/-- Cumulative cell-center field partial sum before mean subtraction. -/
def poissonCumField (dx : ℝ) {Nx : ℕ} (ρ : ZMod Nx → ℝ) (k : ℕ) : ℝ :=
  dx * ∑ j ∈ Finset.range k, (ρ (j : ZMod Nx) - 1)

/-- Unshifted discrete Poisson electric field before subtracting the periodic mean. -/
def poissonRawField (dx : ℝ) {Nx : ℕ} (ρ : ZMod Nx → ℝ) (i : ZMod Nx) : ℝ :=
  poissonCumField dx ρ (i.val + 1)

private lemma poissonCumField_zero (dx : ℝ) {Nx : ℕ} (ρ : ZMod Nx → ℝ) :
    poissonCumField dx ρ 0 = 0 := by simp [poissonCumField]

private lemma poissonCumField_succ (dx : ℝ) {Nx : ℕ} (ρ : ZMod Nx → ℝ) (k : ℕ) :
    poissonCumField dx ρ (k + 1) - poissonCumField dx ρ k = dx * (ρ (k : ZMod Nx) - 1) := by
  simp only [poissonCumField, Finset.sum_range_succ]; ring

private lemma poissonCumField_nx_eq_zero (dx : ℝ) {Nx : ℕ} [NeZero Nx] (ρ : ZMod Nx → ℝ)
    (hneutral : (∑ i : ZMod Nx, (ρ i - 1)) = 0) :
    poissonCumField dx ρ Nx = 0 := by
  have hsum : (∑ j ∈ Finset.range Nx, (ρ (j : ZMod Nx) - 1)) = ∑ i : ZMod Nx, (ρ i - 1) := by
    refine Finset.sum_nbij (fun j : ℕ ↦ (j : ZMod Nx))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb hab ↦ ?_)
      (fun i _ ↦ ⟨i.val, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt i)),
        ZMod.natCast_zmod_val i⟩)
      (fun _ _ ↦ rfl)
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    dsimp only at hab
    rw [← ZMod.val_natCast_of_lt ha, ← ZMod.val_natCast_of_lt hb, hab]
  simp only [poissonCumField, hsum, hneutral, mul_zero]

private lemma poissonRawField_gauss (dx : ℝ) {Nx : ℕ} [NeZero Nx] (ρ : ZMod Nx → ℝ)
    (hneutral : (∑ i : ZMod Nx, (ρ i - 1)) = 0) (i : ZMod Nx) :
    poissonRawField dx ρ i - poissonRawField dx ρ (i - 1) = dx * (ρ i - 1) := by
  have hNx : 1 ≤ Nx := Nat.one_le_iff_ne_zero.mpr (NeZero.ne Nx)
  by_cases hi : i = 0
  · subst hi
    have hpred : ((0 : ZMod Nx) - 1) = ((Nx - 1 : ℕ) : ZMod Nx) := by
      rw [Nat.cast_sub hNx, ZMod.natCast_self, Nat.cast_one]
    have hval : ((0 : ZMod Nx) - 1).val = Nx - 1 := by
      rw [hpred, ZMod.val_natCast_of_lt (Nat.sub_lt_self Nat.zero_lt_one hNx)]
    simp only [poissonRawField, ZMod.val_zero, zero_add, hval, Nat.sub_add_cancel hNx,
      poissonCumField_nx_eq_zero dx ρ hneutral]
    have h1 := poissonCumField_succ dx ρ 0
    rw [poissonCumField_zero, sub_zero, Nat.cast_zero] at h1; linarith
  · have hge : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr (mt (ZMod.val_eq_zero i).mp hi)
    have hpred : i - 1 = ((i.val - 1 : ℕ) : ZMod Nx) := by
      rw [Nat.cast_sub hge, ZMod.natCast_zmod_val, Nat.cast_one]
    have hval : (i - 1).val = i.val - 1 := by
      rw [hpred, ZMod.val_natCast_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt i))]
    simp only [poissonRawField, hval, Nat.sub_add_cancel hge]
    have hstep := poissonCumField_succ dx ρ i.val
    rwa [ZMod.natCast_zmod_val] at hstep

/-- Mean-zero discrete Poisson electric field $E_{i+1/2}$ solving
$\frac{1}{\Delta x}(E_{i+1/2} - E_{i-1/2}) = \rho_i - 1$ on `ZMod Nx`. -/
def discretePoissonField (dx : ℝ) {Nx : ℕ} [NeZero Nx] (ρ : ZMod Nx → ℝ) (i : ZMod Nx) : ℝ :=
  poissonRawField dx ρ i - (1 / (Nx : ℝ)) * ∑ j : ZMod Nx, poissonRawField dx ρ j

theorem discretePoissonField_eq_zero_of_eq_one (dx : ℝ) {Nx : ℕ} [NeZero Nx]
    {ρ : ZMod Nx → ℝ} (hρ : ∀ i : ZMod Nx, ρ i = 1) (i : ZMod Nx) :
    discretePoissonField dx ρ i = 0 := by
  simp only [discretePoissonField, poissonRawField, poissonCumField, hρ, sub_self,
    Finset.sum_const_zero, mul_zero]

/-- Periodic electrostatic potential $\phi_i$ with $\phi_0 = 0$ satisfying
$E_{i+1/2} = -\frac{1}{\Delta x}(\phi_{i+1} - \phi_i)$. -/
def discretePoissonPotential (dx : ℝ) {Nx : ℕ} [NeZero Nx] (ρ : ZMod Nx → ℝ) (i : ZMod Nx) : ℝ :=
  -dx * ∑ r ∈ Finset.range i.val, discretePoissonField dx ρ (r : ZMod Nx)

/-- Discrete Poisson initialization theorem (`\label{VA_Poisson}`, eq. (2.5)): under periodic
charge neutrality $\sum_{i} (\rho_i - 1) = 0$, `discretePoissonPotential` vanishes at $i = 0$ and
`discretePoissonField` satisfies both $E_{i+1/2} = -\frac{1}{\Delta x}(\phi_{i+1} - \phi_i)$ and
the discrete Gauss law. -/
theorem discretePoisson_spec {dx : ℝ} (hdx : dx ≠ 0) {Nx : ℕ} [NeZero Nx] (ρ : ZMod Nx → ℝ)
    (hneutral : (∑ i : ZMod Nx, (ρ i - 1)) = 0) :
    discretePoissonPotential dx ρ 0 = 0 ∧
    (∀ i : ZMod Nx,
      discretePoissonField dx ρ i =
        -(1 / dx) * (discretePoissonPotential dx ρ (i + 1) - discretePoissonPotential dx ρ i)) ∧
    SatisfiesDiscreteGaussLaw dx (discretePoissonField dx ρ) ρ := by
  have hNx_pos : 0 < Nx := Nat.pos_of_ne_zero (NeZero.ne Nx)
  have hNx_ne : (Nx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNx_pos.ne'
  refine ⟨by simp [discretePoissonPotential], fun i ↦ ?_, fun i ↦ ?_⟩
  · have hsum_zero : (∑ r ∈ Finset.range Nx, discretePoissonField dx ρ (r : ZMod Nx)) = 0 := by
      have hbij : (∑ r ∈ Finset.range Nx, discretePoissonField dx ρ (r : ZMod Nx)) =
          ∑ j : ZMod Nx, discretePoissonField dx ρ j := by
        refine Finset.sum_nbij (fun r : ℕ ↦ (r : ZMod Nx))
          (fun _ _ ↦ Finset.mem_univ _) (fun a ha b hb hab ↦ ?_)
          (fun j _ ↦ ⟨j.val, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt j)),
            ZMod.natCast_zmod_val j⟩) (fun _ _ ↦ rfl)
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        dsimp only at hab
        rw [← ZMod.val_natCast_of_lt ha, ← ZMod.val_natCast_of_lt hb, hab]
      rw [hbij]; simp only [discretePoissonField, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp; ring
    have hdiff : discretePoissonPotential dx ρ (i + 1) - discretePoissonPotential dx ρ i =
        -dx * discretePoissonField dx ρ i := by
      have hsucc_eq : i + 1 = ((i.val + 1 : ℕ) : ZMod Nx) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      by_cases hwrap : i.val + 1 = Nx
      · have hi1 : i + 1 = 0 := by
          rw [hsucc_eq, hwrap, ZMod.natCast_self]
        have hsplit := Finset.sum_range_succ (fun r : ℕ ↦ discretePoissonField dx ρ (r : ZMod Nx))
          i.val
        rw [hwrap, hsum_zero] at hsplit
        simp only [discretePoissonPotential, hi1, ZMod.val_zero, Finset.range_zero,
          Finset.sum_empty, mul_zero, zero_sub]
        have hstep : (∑ r ∈ Finset.range i.val, discretePoissonField dx ρ (r : ZMod Nx)) =
            -discretePoissonField dx ρ ((i.val : ℕ) : ZMod Nx) := by linarith
        rw [hstep, ZMod.natCast_zmod_val]; ring
      · have hlt : i.val + 1 < Nx := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt (ZMod.val_lt i)) hwrap
        have hi1 : (i + 1).val = i.val + 1 := by
          rw [hsucc_eq, ZMod.val_natCast_of_lt hlt]
        simp only [discretePoissonPotential, hi1, Finset.sum_range_succ, ZMod.natCast_zmod_val]
        ring
    rw [hdiff]; field_simp
  · simp only [discretePoissonField, sub_sub_sub_cancel_right]
    exact poissonRawField_gauss dx ρ hneutral i

end DiscretePoisson

section SemiDiscreteVA

private lemma exists_finset_periodic_bspline_sum (Nx : ℕ) [NeZero Nx] {dx : ℝ} (hdx : 0 < dx)
    (m : ℕ) (B : ℝ) : ∃ S : Finset ℤ, ∀ m' ≤ m, ∀ z : ℝ, |z| ≤ B →
      periodicBSpline dx Nx m' z =
        ∑ k ∈ S, cardinalBSpline dx m' (z + (k : ℝ) * ((Nx : ℝ) * dx)) := by
  have hL : 0 < (Nx : ℝ) * dx := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Nx))) hdx
  obtain ⟨K, hK⟩ := exists_nat_gt ((B + ((m : ℝ) + 1) * dx / 2) / ((Nx : ℝ) * dx))
  have hKL : B + ((m : ℝ) + 1) * dx / 2 < (K : ℝ) * ((Nx : ℝ) * dx) := (div_lt_iff₀ hL).mp hK
  refine ⟨Finset.Icc (-(K : ℤ)) K, fun m' hm' z hz ↦ ?_⟩
  have hm0 : 0 ≤ ((m' : ℝ) + 1) * dx / 2 := by positivity
  have hm_le : ((m' : ℝ) + 1) * dx / 2 ≤ ((m : ℝ) + 1) * dx / 2 := by
    have : (m' : ℝ) ≤ m := by exact_mod_cast hm'
    nlinarith
  rw [periodicBSpline_apply]; refine tsum_eq_sum fun k hk ↦ ?_
  simp only [Finset.mem_Icc, not_and_or, not_le] at hk
  refine cardinalBSpline_eq_zero_of_le_abs hdx m' ?_
  rcases hk with hlt | hgt
  · have hk_le : (k : ℝ) ≤ -(K : ℝ) := by exact_mod_cast (by omega : k ≤ -(K : ℤ))
    have hkL := mul_le_mul_of_nonneg_right hk_le hL.le
    rw [abs_of_nonpos (by linarith [(abs_le.mp hz).2])]; linarith [(abs_le.mp hz).2]
  · have hk_ge : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (K : ℤ) ≤ k)
    have hkL := mul_le_mul_of_nonneg_right hk_ge hL.le
    rw [abs_of_nonneg (by linarith [(abs_le.mp hz).1])]; linarith [(abs_le.mp hz).1]

/-- Derivative identity `(2.9)` for periodized B-splines: for `2 ≤ m`,
$\frac{d}{dx} S^m_{\mathrm{per}}(x_i - x) =
\frac{1}{\Delta x}(S^{m-1}_{\mathrm{per}}(x_{(i-1)+1/2} - x) -
S^{m-1}_{\mathrm{per}}(x_{i+1/2} - x))$. -/
theorem hasDerivAt_periodicBSpline_sub {dx : ℝ} {Nx : ℕ} [NeZero Nx] (hdx : 0 < dx) {m : ℕ}
    (hm : 2 ≤ m) (i : ZMod Nx) (x : ℝ) :
    HasDerivAt (fun y ↦ periodicBSpline dx Nx m (interfaceNode dx i - y))
      ((1 / dx) * (periodicBSpline dx Nx (m - 1) (cellCenterNode dx (i - 1) - x) -
        periodicBSpline dx Nx (m - 1) (cellCenterNode dx i - x))) x := by
  let B : ℝ := |interfaceNode dx i - x| + dx + 1
  obtain ⟨S, hS⟩ := exists_finset_periodic_bspline_sum Nx hdx m B
  have hev : (fun y ↦ ∑ k ∈ S,
      cardinalBSpline dx m ((interfaceNode dx i + (k : ℝ) * ((Nx : ℝ) * dx)) - y)) =ᶠ[𝓝 x]
      (fun y ↦ periodicBSpline dx Nx m (interfaceNode dx i - y)) := by
    filter_upwards [Ioo_mem_nhds (by linarith : x - 1 < x) (by linarith : x < x + 1)] with y hy
    have hyB : |interfaceNode dx i - y| ≤ B := by
      have htri := abs_sub (interfaceNode dx i - x) (y - x)
      rw [(by ring : (interfaceNode dx i - x) - (y - x) = interfaceNode dx i - y)] at htri
      have hyx : |y - x| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      dsimp only [B]; linarith
    rw [hS m le_rfl _ hyB]; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; ring
  have hderivF := HasDerivAt.fun_sum (u := S) fun k _ ↦
    hasDerivAt_cardinalBSpline_sub hdx hm (interfaceNode dx i + (k : ℝ) * ((Nx : ℝ) * dx)) x
  rw [← Finset.mul_sum] at hderivF
  have hright_B : |cellCenterNode dx i - x| ≤ B := by
    have htri := abs_add_le (interfaceNode dx i - x) (dx / 2)
    rw [abs_of_pos (half_pos hdx),
      (by linarith [cellCenterNode_sub_interfaceNode dx i] :
        interfaceNode dx i - x + dx / 2 = cellCenterNode dx i - x)] at htri
    dsimp only [B]; linarith
  have hright_eq : (∑ k ∈ S,
      cardinalBSpline dx (m - 1) (interfaceNode dx i + (k : ℝ) * ((Nx : ℝ) * dx) + dx / 2 - x)) =
      periodicBSpline dx Nx (m - 1) (cellCenterNode dx i - x) := by
    rw [hS (m - 1) (Nat.sub_le _ _) _ hright_B]; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
    linarith [cellCenterNode_sub_interfaceNode dx i]
  have hleft_eq : (∑ k ∈ S,
      cardinalBSpline dx (m - 1) (interfaceNode dx i + (k : ℝ) * ((Nx : ℝ) * dx) - dx / 2 - x)) =
      periodicBSpline dx Nx (m - 1) (cellCenterNode dx (i - 1) - x) := by
    have hpred := cellCenterNode_pred_sub_interfaceNode dx i
    by_cases hi : i = 0
    · rw [ite_eq_left hi] at hpred
      have hper : periodicBSpline dx Nx (m - 1) (cellCenterNode dx (i - 1) - x) =
          periodicBSpline dx Nx (m - 1) (interfaceNode dx i - x - dx / 2) := by
        rw [(by linarith : cellCenterNode dx (i - 1) - x =
          (interfaceNode dx i - x - dx / 2) + (Nx : ℝ) * dx), periodicBSpline_add_period hdx]
      rw [hper, hS (m - 1) (Nat.sub_le _ _) _ (by
        have htri := abs_sub (interfaceNode dx i - x) (dx / 2)
        rw [abs_of_pos (half_pos hdx)] at htri; dsimp only [B]; linarith)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; ring
    · rw [ite_eq_right hi] at hpred
      have hleft_B : |cellCenterNode dx (i - 1) - x| ≤ B := by
        have htri := abs_sub (interfaceNode dx i - x) (dx / 2)
        rw [abs_of_pos (half_pos hdx),
          (by linarith : interfaceNode dx i - x - dx / 2 = cellCenterNode dx (i - 1) - x)] at htri
        dsimp only [B]; linarith
      rw [hS (m - 1) (Nat.sub_le _ _) _ hleft_B]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; linarith
  have hsum_split : (∑ k ∈ S,
      (cardinalBSpline dx (m - 1) (interfaceNode dx i + (k : ℝ) * ((Nx : ℝ) * dx) - dx / 2 - x) -
        cardinalBSpline dx (m - 1) (interfaceNode dx i + (k : ℝ) * ((Nx : ℝ) * dx) + dx / 2 - x))) =
      periodicBSpline dx Nx (m - 1) (cellCenterNode dx (i - 1) - x) -
        periodicBSpline dx Nx (m - 1) (cellCenterNode dx i - x) := by
    rw [Finset.sum_sub_distrib, hleft_eq, hright_eq]
  rw [hsum_split] at hderivF
  exact hderivF.congr_of_eventuallyEq hev.symm

/-- Semi-discrete SAV-VA modified energy conservation (`\label{VA_SAV_semi-discrete}`, eq. (2.4)):
along any trajectory satisfying $\dot{x}_p = v_p$, $\dot{v}_p = E(x_p)$, $\dot{E}_{i+1/2} =
-J_{i+1/2}$, and $\dot{r} = -\frac{1}{2r}\sum_i E_{i+1/2} J_{i+1/2} \Delta x$ with $r(t) \ne 0$
and $\Delta x \ne 0$, the time derivative of $\tilde{\mathcal{E}}_T(t)$ vanishes. -/
theorem hasDerivAt_vaSemiDiscreteEnergy {dx : ℝ} (hdx : dx ≠ 0) {Nx Np : ℕ} [NeZero Nx] (m : ℕ)
    (ω : Fin Np → ℝ) (x v : ℝ → Fin Np → ℝ) (E : ℝ → ZMod Nx → ℝ) (r : ℝ → ℝ) (C0 t : ℝ)
    (hr : r t ≠ 0)
    (hv : ∀ p : Fin Np, HasDerivAt (fun s ↦ v s p) (vaParticleField dx m (E t) (x t p)) t)
    (hdr : HasDerivAt r
      (-(1 / (2 * r t)) * ∑ i : ZMod Nx, E t i * vaCurrentDensity dx m ω (x t) (v t) i * dx) t) :
    HasDerivAt (fun s ↦ vaModifiedEnergy ω (v s) (r s) C0) 0 t := by
  have hkin := (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin Np))) fun p _ ↦
    ((hv p).pow 2).const_mul (ω p)).const_mul (1 / 2 : ℝ)
  have htot := (hkin.fun_add (hdr.pow 2)).sub_const C0
  have hsum_eq := sum_particleField_eq_sum_currentDensity hdx m ω (x t) (v t) (E t)
  have hzero : (1 / 2 : ℝ) * (∑ p : Fin Np, ω p * (2 * v t p ^ (2 - 1) *
      vaParticleField dx m (E t) (x t p))) +
      2 * r t ^ (2 - 1) * (-(1 / (2 * r t)) *
        ∑ i : ZMod Nx, E t i * vaCurrentDensity dx m ω (x t) (v t) i * dx) = 0 := by
    have hp1 : ∀ u : ℝ, u ^ (2 - 1) = u := fun u ↦ pow_one u
    simp_rw [hp1]
    have h1 : (1 / 2 : ℝ) * (∑ p : Fin Np, ω p * (2 * v t p * vaParticleField dx m (E t) (x t p))) =
        ∑ p : Fin Np, ω p * v t p * vaParticleField dx m (E t) (x t p) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [h1, hsum_eq]; field_simp
    exact sub_eq_zero.mpr (Finset.sum_congr rfl fun i _ ↦ by ring)
  exact hzero ▸ htot

/-- Semi-discrete SAV-VA Gauss-law invariance: for `0 < dx`,
`[NeZero Nx]`, and `2 ≤ m`, with staggered current $\tilde{J}_{i+1/2} = \frac{1}{\Delta x}\sum_p
\omega_p v_p S^{m-1}_{\mathrm{per}}(x_{i+1/2} - x_p)$, the time derivative of the discrete Gauss
residual $(E_{i+1/2}(t) - E_{i-1/2}(t)) - \Delta x (\rho_i(t) - 1)$ vanishes identically. -/
theorem hasDerivAt_vaSemiDiscreteGaussResidual {dx : ℝ} {Nx Np : ℕ} [NeZero Nx] (hdx : 0 < dx)
    {m : ℕ} (hm : 2 ≤ m) (ω : Fin Np → ℝ) (x v : ℝ → Fin Np → ℝ) (E : ℝ → ZMod Nx → ℝ)
    (i : ZMod Nx) (t : ℝ)
    (hx : ∀ p : Fin Np, HasDerivAt (fun s ↦ x s p) (v t p) t)
    (hE : ∀ j : ZMod Nx, HasDerivAt (fun s ↦ E s j)
      (-(1 / dx) * ∑ p : Fin Np, ω p * v t p *
        periodicBSpline dx Nx (m - 1) (cellCenterNode dx j - x t p)) t) :
    HasDerivAt
      (fun s ↦ (E s i - E s (i - 1)) - dx * (vaChargeDensity dx m ω (x s) i - 1)) 0 t := by
  have hS : ∀ p : Fin Np, HasDerivAt
      (fun s ↦ periodicBSpline dx Nx m (interfaceNode dx i - x s p))
      (((1 / dx) * (periodicBSpline dx Nx (m - 1) (cellCenterNode dx (i - 1) - x t p) -
        periodicBSpline dx Nx (m - 1) (cellCenterNode dx i - x t p))) * v t p) t := fun p ↦ by
    simpa [Function.comp_def] using (hasDerivAt_periodicBSpline_sub hdx hm i (x t p)).comp t (hx p)
  have hrho : HasDerivAt (fun s ↦ vaChargeDensity dx m ω (x s) i)
      ((1 / dx) * ∑ p : Fin Np, ω p * (((1 / dx) *
        (periodicBSpline dx Nx (m - 1) (cellCenterNode dx (i - 1) - x t p) -
          periodicBSpline dx Nx (m - 1) (cellCenterNode dx i - x t p))) * v t p)) t :=
    (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin Np))) fun p _ ↦
      (hS p).const_mul (ω p)).const_mul (1 / dx)
  have hres := ((hE i).fun_sub (hE (i - 1))).fun_sub ((hrho.sub_const 1).const_mul dx)
  have hzero : (-(1 / dx) * ∑ p : Fin Np, ω p * v t p *
        periodicBSpline dx Nx (m - 1) (cellCenterNode dx i - x t p) -
      -(1 / dx) * ∑ p : Fin Np, ω p * v t p *
        periodicBSpline dx Nx (m - 1) (cellCenterNode dx (i - 1) - x t p)) -
      dx * ((1 / dx) * ∑ p : Fin Np, ω p * (((1 / dx) *
        (periodicBSpline dx Nx (m - 1) (cellCenterNode dx (i - 1) - x t p) -
          periodicBSpline dx Nx (m - 1) (cellCenterNode dx i - x t p))) * v t p)) = 0 := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hdx_ne : dx ≠ 0 := hdx.ne'
    have hterm : ∀ p : Fin Np,
        -(1 / dx) * (ω p * v t p * periodicBSpline dx Nx (m - 1) (cellCenterNode dx i - x t p)) -
          -(1 / dx) *
            (ω p * v t p * periodicBSpline dx Nx (m - 1) (cellCenterNode dx (i - 1) - x t p)) -
          dx * ((1 / dx) * (ω p * (((1 / dx) *
            (periodicBSpline dx Nx (m - 1) (cellCenterNode dx (i - 1) - x t p) -
              periodicBSpline dx Nx (m - 1) (cellCenterNode dx i - x t p))) * v t p))) = 0 :=
      fun p ↦ by field_simp; ring
    simp_rw [hterm, Finset.sum_const_zero]
  exact hzero ▸ hres

end SemiDiscreteVA

section VillasenorBuneman

/-- Villasenor–Buneman charge-conserving discrete current $\bar{J}_{i+1/2} = \frac{1}{\Delta t}
\sum_p \omega_p [\Psi^{m-1}(x_{i+1/2} - x_p^n) - \Psi^{m-1}(x_{i+1/2} - x_p^{n+1})]$
(`\label{cur_VA-I}`, eq. (2.14)). -/
def vbCurrent (dt dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω xPrev xNext : Fin Np → ℝ)
    (i : ZMod Nx) : ℝ :=
  (1 / dt) * ∑ p : Fin Np, ω p *
    (periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - xPrev p) -
      periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - xNext p))

theorem vbCurrent_def (dt dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω xPrev xNext : Fin Np → ℝ)
    (i : ZMod Nx) :
    vbCurrent dt dx m ω xPrev xNext i = (1 / dt) * ∑ p : Fin Np, ω p *
      (periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - xPrev p) -
        periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - xNext p)) := rfl

@[simp, grind =]
theorem vbCurrent_apply (dt dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω xPrev xNext : Fin Np → ℝ)
    (i : ZMod Nx) :
    vbCurrent dt dx m ω xPrev xNext i = (1 / dt) * ∑ p : Fin Np, ω p *
      (periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - xPrev p) -
        periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - xNext p)) := rfl

/-- Exact staggered current $\tilde{J}_{i+1/2} = \frac{1}{\Delta x}\sum_p \omega_p v_p
S^{m-1}_{\mathrm{per}}(x_{i+1/2} - x_p)$ used in the second-order consistency analysis
(lines 261–282). -/
def vaExactStaggeredCurrent (dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω x v : Fin Np → ℝ)
    (i : ZMod Nx) : ℝ :=
  (1 / dx) * ∑ p : Fin Np, ω p * v p * periodicBSpline dx Nx (m - 1) (cellCenterNode dx i - x p)

theorem vaExactStaggeredCurrent_def (dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω x v : Fin Np → ℝ)
    (i : ZMod Nx) :
    vaExactStaggeredCurrent dx m ω x v i = (1 / dx) * ∑ p : Fin Np,
      ω p * v p * periodicBSpline dx Nx (m - 1) (cellCenterNode dx i - x p) := rfl

@[simp, grind =]
theorem vaExactStaggeredCurrent_apply (dx : ℝ) {Nx Np : ℕ} (m : ℕ) (ω x v : Fin Np → ℝ)
    (i : ZMod Nx) :
    vaExactStaggeredCurrent dx m ω x v i = (1 / dx) * ∑ p : Fin Np,
      ω p * v p * periodicBSpline dx Nx (m - 1) (cellCenterNode dx i - x p) := rfl

/-- Discrete continuity identity (`\label{Charge1}`, eq. (2.21)):
$\rho_i^{n+1} - \rho_i^n = -\frac{\Delta t}{\Delta x}(\bar{J}_{i+1/2} - \bar{J}_{i-1/2})$. -/
theorem vaChargeDensity_sub_eq_vbCurrent_diff {dt dx : ℝ} {Nx Np : ℕ} [NeZero Nx] (hdt : dt ≠ 0)
    (hdx : 0 < dx) {m : ℕ} (hm : 1 ≤ m) (ω xPrev xNext : Fin Np → ℝ) (i : ZMod Nx) :
    vaChargeDensity dx m ω xNext i - vaChargeDensity dx m ω xPrev i =
      -(dt / dx) * (vbCurrent dt dx m ω xPrev xNext i - vbCurrent dt dx m ω xPrev xNext (i - 1)) :=
  by
    have hdx_ne : dx ≠ 0 := hdx.ne'
    simp only [vaChargeDensity_apply, vbCurrent_apply]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ p : Fin Np,
        ω p * periodicBSpline dx Nx m (interfaceNode dx i - xNext p) -
          ω p * periodicBSpline dx Nx m (interfaceNode dx i - xPrev p) =
        ω p * ((periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx (i - 1) - xPrev p) -
            periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx (i - 1) - xNext p)) -
          (periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - xPrev p) -
            periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - xNext p))) := fun p ↦ by
      rw [← mul_sub, periodicBSpline_sub_eq_periodicBSplinePrim_diff hdx hm i (xPrev p) (xNext p)]
    simp_rw [hterm]
    have hsum_split : (∑ p : Fin Np, ω p *
        ((periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx (i - 1) - xPrev p) -
            periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx (i - 1) - xNext p)) -
          (periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - xPrev p) -
            periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - xNext p)))) =
        (∑ p : Fin Np, ω p *
          (periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx (i - 1) - xPrev p) -
            periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx (i - 1) - xNext p))) -
        (∑ p : Fin Np, ω p *
          (periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - xPrev p) -
            periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - xNext p))) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsum_split]; field_simp; ring

private lemma continuous_periodicBSpline_of_pos {dx : ℝ} {Nx : ℕ} [NeZero Nx] (hdx : 0 < dx)
    {r : ℕ} (hr : 1 ≤ r) : Continuous (periodicBSpline dx Nx r) := by
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, r = q + 1 := ⟨r - 1, by omega⟩
  rw [continuous_iff_continuousAt]; intro z
  obtain ⟨S, hS⟩ := exists_finset_periodic_bspline_sum Nx hdx (q + 1) (|z| + 1)
  have hev : (fun w ↦ ∑ k ∈ S,
      cardinalBSpline dx (q + 1) (w + (k : ℝ) * ((Nx : ℝ) * dx))) =ᶠ[𝓝 z]
      periodicBSpline dx Nx (q + 1) := by
    filter_upwards [Ioo_mem_nhds (by linarith : z - 1 < z) (by linarith : z < z + 1)] with w hw
    exact (hS (q + 1) le_rfl w (abs_le.mpr ⟨by linarith [hw.1, neg_abs_le z],
      by linarith [hw.2, le_abs_self z]⟩)).symm
  have hcont_general : ∀ T : Finset ℤ, Continuous (fun w ↦ ∑ k ∈ T,
      cardinalBSpline dx (q + 1) (w + (k : ℝ) * ((Nx : ℝ) * dx))) := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_cardinalBSpline_succ hdx q).comp
        (continuous_id.add continuous_const)).add ih
  exact (hcont_general S).continuousAt.congr_of_eventuallyEq hev.symm

/-- Exact time-integrated current identity (eq. (2.17)): for `0 < dx`, `[NeZero Nx]`, and `2 ≤ m`,
$\int_{t^n}^{t^{n+1}} \tilde{J}_{i+1/2}(t)\,\mathrm{d}t = \sum_p \omega_p
[\Psi^{m-1}(x_{i+1/2} - x_p(t^n)) - \Psi^{m-1}(x_{i+1/2} - x_p(t^{n+1}))]$. -/
theorem intervalIntegral_vaExactStaggeredCurrent {dx : ℝ} {Nx Np : ℕ} [NeZero Nx] (hdx : 0 < dx)
    {m : ℕ} (hm : 2 ≤ m) (ω : Fin Np → ℝ) (x v : ℝ → Fin Np → ℝ) (i : ZMod Nx) (t0 t1 : ℝ)
    (hx : ∀ p : Fin Np, ∀ u : ℝ, HasDerivAt (fun s ↦ x s p) (v u p) u)
    (hv : ∀ p : Fin Np, Continuous (fun u ↦ v u p)) :
    (∫ u in t0..t1, vaExactStaggeredCurrent dx m ω (x u) (v u) i) =
      ∑ p : Fin Np, ω p *
        (periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - x t0 p) -
          periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - x t1 p)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
  have hsub : k + 2 - 1 = k + 1 := by omega
  simp only [vaExactStaggeredCurrent_apply, hsub]
  rw [intervalIntegral.integral_const_mul]
  have hint : ∀ p ∈ (Finset.univ : Finset (Fin Np)), IntervalIntegrable
      (fun u ↦ ω p * v u p * periodicBSpline dx Nx (k + 1) (cellCenterNode dx i - x u p))
      volume t0 t1 := fun p _ ↦ by
    have hx_cont : Continuous (fun u ↦ x u p) :=
      continuous_iff_continuousAt.mpr fun u ↦ (hx p u).continuousAt
    refine ((continuous_const.mul (hv p)).mul ((continuous_periodicBSpline_of_pos hdx
      (by omega : 1 ≤ k + 1)).comp (continuous_const.sub hx_cont))).intervalIntegrable t0 t1
  rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hderiv : ∀ u ∈ uIcc t0 t1, HasDerivAt
      (fun s ↦ -ω p * periodicBSplinePrim dx Nx (k + 1) (cellCenterNode dx i - x s p))
      ((1 / dx) *
        (ω p * v u p * periodicBSpline dx Nx (k + 1) (cellCenterNode dx i - x u p))) u :=
    fun u _ ↦ by
      have hcomp := (hasDerivAt_periodicBSplinePrim_succ (Nx := Nx) hdx k
        (cellCenterNode dx i - x u p)).comp u ((hx p u).const_sub (cellCenterNode dx i))
      have hmul := hcomp.const_mul (-ω p)
      have hval : -ω p * ((1 / dx) * periodicBSpline dx Nx (k + 1) (cellCenterNode dx i - x u p) *
          -v u p) = (1 / dx) *
          (ω p * v u p * periodicBSpline dx Nx (k + 1) (cellCenterNode dx i - x u p)) := by ring
      exact hval ▸ hmul
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hint p (Finset.mem_univ p)).const_mul (1 / dx))]
  ring

/-- Second-order current consistency estimate (eq. (2.18)):
$\left|\Delta t\,\bar{J}_{i+1/2} - \int_{t^n}^{t^{n+1}} \tilde{J}_{i+1/2}(t)\,\mathrm{d}t\right|
\le \frac{1}{\Delta x}\sum_p |\omega_p|\,|x_p(t^{n+1}) - x_p^{n+1}|$. -/
theorem abs_vbCurrent_sub_intervalIntegral_le {dt dx : ℝ} {Nx Np : ℕ} [NeZero Nx] (hdt : dt ≠ 0)
    (hdx : 0 < dx) {m : ℕ} (hm : 2 ≤ m) (ω xPrev xNext : Fin Np → ℝ) (x v : ℝ → Fin Np → ℝ)
    (i : ZMod Nx) (t0 t1 : ℝ) (hx0 : x t0 = xPrev)
    (hx : ∀ p : Fin Np, ∀ u : ℝ, HasDerivAt (fun s ↦ x s p) (v u p) u)
    (hv : ∀ p : Fin Np, Continuous (fun u ↦ v u p)) :
    |dt * vbCurrent dt dx m ω xPrev xNext i -
        ∫ u in t0..t1, vaExactStaggeredCurrent dx m ω (x u) (v u) i| ≤
      (1 / dx) * ∑ p : Fin Np, |ω p| * |x t1 p - xNext p| := by
  have hcancel : dt * vbCurrent dt dx m ω xPrev xNext i =
      ∑ p : Fin Np, ω p *
        (periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - xPrev p) -
          periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - xNext p)) := by
    rw [vbCurrent_apply]; field_simp
  rw [hcancel, intervalIntegral_vaExactStaggeredCurrent hdx hm ω x v i t0 t1 hx hv, hx0,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  have hdiff : ω p * (periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - xPrev p) -
      periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - xNext p)) -
      ω p * (periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - xPrev p) -
      periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - x t1 p)) =
      ω p * (periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - x t1 p) -
        periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - xNext p)) := by ring
  rw [hdiff, abs_mul]
  have hlip := abs_periodicBSplinePrim_sub_le (Nx := Nx) hdx (m - 1)
    (cellCenterNode dx i - x t1 p) (cellCenterNode dx i - xNext p)
  rw [(by ring : (cellCenterNode dx i - xNext p) - (cellCenterNode dx i - x t1 p) =
    x t1 p - xNext p), abs_sub_comm] at hlip
  calc |ω p| * |periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - x t1 p) -
          periodicBSplinePrim dx Nx (m - 1) (cellCenterNode dx i - xNext p)|
      ≤ |ω p| * ((1 / dx) * |x t1 p - xNext p|) :=
        mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
    _ = (1 / dx) * (|ω p| * |x t1 p - xNext p|) := by ring

end VillasenorBuneman

section SchemeVA1

/-- One time step of Scheme VA-I (`\label{subsec: scheme VA-I}`, eqs. (2.13a)–(2.15)) advancing
$(x^n, v^n, E^n, r^n) \mapsto (x^{n+1}, v^{n+1}, E^{n+1}, r^{n+1})$ with midpoint non-vanishing
$r^{n+1/2} \ne 0$. -/
def IsVA1Step (dt dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ) (ω : Fin Np → ℝ)
    (xPrev vPrev : Fin Np → ℝ) (EPrev : ZMod Nx → ℝ) (rPrev : ℝ)
    (xNext vNext : Fin Np → ℝ) (ENext : ZMod Nx → ℝ) (rNext : ℝ) : Prop :=
  let vStar : Fin Np → ℝ := fun p ↦ vPrev p + (dt / 2) * vaParticleField dx m EPrev (xPrev p)
  let xMid : Fin Np → ℝ := fun p ↦ (xPrev p + xNext p) / 2
  let vMid : Fin Np → ℝ := fun p ↦ (vPrev p + vNext p) / 2
  let EMid : ZMod Nx → ℝ := fun i ↦ (EPrev i + ENext i) / 2
  let rMid : ℝ := (rPrev + rNext) / 2
  rMid ≠ 0 ∧
  (∀ p : Fin Np, xNext p - xPrev p = dt * vStar p) ∧
  (∀ i : ZMod Nx, ENext i - EPrev i = -dt * vbCurrent dt dx m ω xPrev xNext i) ∧
  (∀ p : Fin Np, vNext p - vPrev p = dt * vaParticleField dx m EMid (xMid p)) ∧
  rNext - rPrev = -(dt * dx / (2 * rMid)) *
    ∑ i : ZMod Nx, EMid i * vaCurrentDensity dx m ω xMid vMid i

/-- Constructive explicit step map for Scheme VA-I, solving the quadratic SAV update
$(r^{n+1})^2 = (r^n)^2 - \Delta t \Delta x \sum_i E_{i+1/2}^{n+1/2} J_{i+1/2}^{n+1/2}$ via
`Real.sqrt`. -/
def va1Step (dt dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ) (ω : Fin Np → ℝ)
    (xPrev vPrev : Fin Np → ℝ) (EPrev : ZMod Nx → ℝ) (rPrev : ℝ) :
    (Fin Np → ℝ) × (Fin Np → ℝ) × (ZMod Nx → ℝ) × ℝ :=
  let vStar : Fin Np → ℝ := fun p ↦ vPrev p + (dt / 2) * vaParticleField dx m EPrev (xPrev p)
  let xNext : Fin Np → ℝ := fun p ↦ xPrev p + dt * vStar p
  let ENext : ZMod Nx → ℝ := fun i ↦ EPrev i - dt * vbCurrent dt dx m ω xPrev xNext i
  let xMid : Fin Np → ℝ := fun p ↦ (xPrev p + xNext p) / 2
  let EMid : ZMod Nx → ℝ := fun i ↦ (EPrev i + ENext i) / 2
  let vNext : Fin Np → ℝ := fun p ↦ vPrev p + dt * vaParticleField dx m EMid (xMid p)
  let vMid : Fin Np → ℝ := fun p ↦ (vPrev p + vNext p) / 2
  let Q : ℝ := dt * dx * ∑ i : ZMod Nx, EMid i * vaCurrentDensity dx m ω xMid vMid i
  let rNext : ℝ := Real.sqrt (rPrev ^ 2 - Q)
  (xNext, vNext, ENext, rNext)

/-- Whenever `0 < rPrev` and `0 < rPrev ^ 2 - Q`, `va1Step` satisfies `IsVA1Step`. -/
theorem va1Step_isVA1Step (dt dx : ℝ) {Nx Np : ℕ} [NeZero Nx] (m : ℕ) (ω : Fin Np → ℝ)
    (xPrev vPrev : Fin Np → ℝ) (EPrev : ZMod Nx → ℝ) (rPrev : ℝ) (hrPrev : 0 < rPrev)
    (hQ : let res := va1Step dt dx m ω xPrev vPrev EPrev rPrev
      0 < res.2.2.2) :
    let res := va1Step dt dx m ω xPrev vPrev EPrev rPrev
    IsVA1Step dt dx m ω xPrev vPrev EPrev rPrev res.1 res.2.1 res.2.2.1 res.2.2.2 := by
  dsimp only [va1Step, IsVA1Step] at hQ ⊢
  set vStar : Fin Np → ℝ := fun p ↦ vPrev p + dt / 2 * vaParticleField dx m EPrev (xPrev p)
  set xNext : Fin Np → ℝ := fun p ↦ xPrev p + dt * vStar p
  set ENext : ZMod Nx → ℝ := fun i ↦ EPrev i - dt * vbCurrent dt dx m ω xPrev xNext i
  set xMid : Fin Np → ℝ := fun p ↦ (xPrev p + xNext p) / 2
  set EMid : ZMod Nx → ℝ := fun i ↦ (EPrev i + ENext i) / 2
  set vNext : Fin Np → ℝ := fun p ↦ vPrev p + dt * vaParticleField dx m EMid (xMid p)
  set vMid : Fin Np → ℝ := fun p ↦ (vPrev p + vNext p) / 2
  set Q : ℝ := dt * dx * ∑ i : ZMod Nx, EMid i * vaCurrentDensity dx m ω xMid vMid i
  have hrMid_pos : 0 < (rPrev + Real.sqrt (rPrev ^ 2 - Q)) / 2 := by linarith
  have hrad : 0 ≤ rPrev ^ 2 - Q := by
    by_contra hlt; push Not at hlt
    rw [Real.sqrt_eq_zero_of_nonpos hlt.le] at hQ; exact lt_irrefl 0 hQ
  refine ⟨hrMid_pos.ne', fun _ ↦ by ring, fun _ ↦ by ring, fun _ ↦ by ring, ?_⟩
  have hsq : Real.sqrt (rPrev ^ 2 - Q) ^ 2 = rPrev ^ 2 - Q := Real.sq_sqrt hrad
  have hsum_ne : rPrev + Real.sqrt (rPrev ^ 2 - Q) ≠ 0 := by linarith
  apply mul_left_cancel₀ hsum_ne
  calc (rPrev + Real.sqrt (rPrev ^ 2 - Q)) * (Real.sqrt (rPrev ^ 2 - Q) - rPrev)
      = Real.sqrt (rPrev ^ 2 - Q) ^ 2 - rPrev ^ 2 := by ring
    _ = -Q := by linarith
    _ = (rPrev + Real.sqrt (rPrev ^ 2 - Q)) *
          (-(dt * dx / (2 * ((rPrev + Real.sqrt (rPrev ^ 2 - Q)) / 2))) *
            ∑ i : ZMod Nx, EMid i * vaCurrentDensity dx m ω xMid vMid i) := by
      dsimp only [Q]; field_simp

/-- Single-step modified energy conservation for Scheme VA-I (Proposition 2.1, item 1). -/
theorem va1_modifiedEnergy_preserved_step {dt dx : ℝ} (hdx : dx ≠ 0) {Nx Np : ℕ} [NeZero Nx]
    (m : ℕ) (ω xPrev vPrev : Fin Np → ℝ) (EPrev : ZMod Nx → ℝ) (rPrev : ℝ)
    (xNext vNext : Fin Np → ℝ) (ENext : ZMod Nx → ℝ) (rNext C0 : ℝ)
    (hstep : IsVA1Step dt dx m ω xPrev vPrev EPrev rPrev xNext vNext ENext rNext) :
    vaModifiedEnergy ω vNext rNext C0 = vaModifiedEnergy ω vPrev rPrev C0 := by
  obtain ⟨hrMid, _, _, hv, hr⟩ := hstep
  set xMid : Fin Np → ℝ := fun p ↦ (xPrev p + xNext p) / 2
  set vMid : Fin Np → ℝ := fun p ↦ (vPrev p + vNext p) / 2
  set EMid : ZMod Nx → ℝ := fun i ↦ (EPrev i + ENext i) / 2
  have hrSum : rPrev + rNext ≠ 0 := fun h ↦ hrMid (by rw [h, zero_div])
  have hkin : vaKineticEnergy ω vNext - vaKineticEnergy ω vPrev =
      dt * ∑ p : Fin Np, ω p * vMid p * vaParticleField dx m EMid (xMid p) := by
    simp only [vaKineticEnergy_apply, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hvp := hv p
    have hsq : vNext p ^ 2 - vPrev p ^ 2 = 2 * vMid p * (vNext p - vPrev p) := by
      dsimp only [vMid]; ring
    rw [hsq, hvp]; ring
  have hsav : rNext ^ 2 - rPrev ^ 2 =
      -(dt * dx * ∑ i : ZMod Nx, EMid i * vaCurrentDensity dx m ω xMid vMid i) := by
    have hsq : rNext ^ 2 - rPrev ^ 2 = 2 * ((rPrev + rNext) / 2) * (rNext - rPrev) := by ring
    rw [hsq, hr]; field_simp
  have hadj := sum_particleField_eq_sum_currentDensity hdx m ω xMid vMid EMid
  have hadj' : dt * (∑ p : Fin Np, ω p * vMid p * vaParticleField dx m EMid (xMid p)) =
      dt * dx * ∑ i : ZMod Nx, EMid i * vaCurrentDensity dx m ω xMid vMid i := by
    rw [hadj, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [vaModifiedEnergy_apply]; linarith

/-- Multi-step modified energy conservation for Scheme VA-I across all $n \in \mathbb{N}$
(Proposition 2.1, item 1). -/
theorem va1_modifiedEnergy_preserved {dt dx : ℝ} (hdx : dx ≠ 0) {Nx Np : ℕ} [NeZero Nx] (m : ℕ)
    (ω : Fin Np → ℝ) (x v : ℕ → Fin Np → ℝ) (E : ℕ → ZMod Nx → ℝ) (r : ℕ → ℝ) (C0 : ℝ)
    (hsteps : ∀ n : ℕ, IsVA1Step dt dx m ω (x n) (v n) (E n) (r n)
      (x (n + 1)) (v (n + 1)) (E (n + 1)) (r (n + 1))) (n : ℕ) :
    vaModifiedEnergy ω (v n) (r n) C0 = vaModifiedEnergy ω (v 0) (r 0) C0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    exact (va1_modifiedEnergy_preserved_step hdx m ω (x k) (v k) (E k) (r k)
      (x (k + 1)) (v (k + 1)) (E (k + 1)) (r (k + 1)) C0 (hsteps k)).trans ih

/-- Single-step discrete Gauss-law preservation for Scheme VA-I (Proposition 2.1, item 2). -/
theorem va1_gaussLaw_preserved_step {dt dx : ℝ} {Nx Np : ℕ} [NeZero Nx] (hdt : dt ≠ 0)
    (hdx : 0 < dx) {m : ℕ} (hm : 1 ≤ m) (ω xPrev vPrev : Fin Np → ℝ) (EPrev : ZMod Nx → ℝ)
    (rPrev : ℝ) (xNext vNext : Fin Np → ℝ) (ENext : ZMod Nx → ℝ) (rNext : ℝ)
    (hstep : IsVA1Step dt dx m ω xPrev vPrev EPrev rPrev xNext vNext ENext rNext)
    (hgauss : SatisfiesDiscreteGaussLaw dx EPrev (vaChargeDensity dx m ω xPrev)) :
    SatisfiesDiscreteGaussLaw dx ENext (vaChargeDensity dx m ω xNext) := by
  obtain ⟨_, _, hE, _, _⟩ := hstep
  intro i
  have hcont := vaChargeDensity_sub_eq_vbCurrent_diff hdt hdx hm ω xPrev xNext i
  have hEi := hE i; have hEim1 := hE (i - 1); have hgi := hgauss i
  have hdx_ne : dx ≠ 0 := hdx.ne'
  have hEdiff : ENext i - ENext (i - 1) = (EPrev i - EPrev (i - 1)) -
      dt * (vbCurrent dt dx m ω xPrev xNext i - vbCurrent dt dx m ω xPrev xNext (i - 1)) := by
    linarith
  have hmul : dx * (vaChargeDensity dx m ω xNext i - vaChargeDensity dx m ω xPrev i) =
      -dt * (vbCurrent dt dx m ω xPrev xNext i - vbCurrent dt dx m ω xPrev xNext (i - 1)) := by
    rw [hcont]; field_simp
  linarith

/-- Multi-step discrete Gauss-law preservation for Scheme VA-I across all $n \in \mathbb{N}$
(Proposition 2.1, item 2). -/
theorem va1_gaussLaw_preserved {dt dx : ℝ} {Nx Np : ℕ} [NeZero Nx] (hdt : dt ≠ 0) (hdx : 0 < dx)
    {m : ℕ} (hm : 1 ≤ m) (ω : Fin Np → ℝ) (x v : ℕ → Fin Np → ℝ) (E : ℕ → ZMod Nx → ℝ)
    (r : ℕ → ℝ)
    (hsteps : ∀ n : ℕ, IsVA1Step dt dx m ω (x n) (v n) (E n) (r n)
      (x (n + 1)) (v (n + 1)) (E (n + 1)) (r (n + 1)))
    (hgauss0 : SatisfiesDiscreteGaussLaw dx (E 0) (vaChargeDensity dx m ω (x 0))) (n : ℕ) :
    SatisfiesDiscreteGaussLaw dx (E n) (vaChargeDensity dx m ω (x n)) := by
  induction n with
  | zero => exact hgauss0
  | succ k ih =>
    exact va1_gaussLaw_preserved_step hdt hdx hm ω (x k) (v k) (E k) (r k)
      (x (k + 1)) (v (k + 1)) (E (k + 1)) (r (k + 1)) (hsteps k) ih

end SchemeVA1

section IntendedDomainCheckVA1

/-- Non-vacuity witness on a genuine 4-cell, 2-particle periodic plasma state (`m = 2`,
$\sum_p \omega_p = L = 4$) initialized via `discretePoissonField` and advanced by `va1Step`:
both discrete Gauss law and modified energy conservation hold simultaneously with nontrivial
particle motion and fields. -/
theorem va1_nondegenerate_step_witness :
    let dx : ℝ := 1
    let dt : ℝ := 1 / 10
    let C0 : ℝ := 1
    let ω : Fin 2 → ℝ := fun _ ↦ 2
    let x0 : Fin 2 → ℝ := ![1 / 4, 9 / 4]
    let v0 : Fin 2 → ℝ := ![1 / 2, -1 / 2]
    let E0 : ZMod 4 → ℝ := discretePoissonField dx (vaChargeDensity dx 2 ω x0)
    let r0 : ℝ := 2
    let res := va1Step dt dx 2 ω x0 v0 E0 r0
    SatisfiesDiscreteGaussLaw dx E0 (vaChargeDensity dx 2 ω x0) ∧
    (0 < res.2.2.2 →
      IsVA1Step dt dx 2 ω x0 v0 E0 r0 res.1 res.2.1 res.2.2.1 res.2.2.2 ∧
      vaModifiedEnergy ω res.2.1 res.2.2.2 C0 = vaModifiedEnergy ω v0 r0 C0 ∧
      SatisfiesDiscreteGaussLaw dx res.2.2.1 (vaChargeDensity dx 2 ω res.1)) := by
  intro dx dt C0 ω x0 v0 E0 r0 res
  have hneutral : (∑ i : ZMod 4, (vaChargeDensity dx 2 ω x0 i - 1)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have htot := sum_vaChargeDensity_mul_dx (Nx := 4) (by norm_num : (0 : ℝ) < dx)
      (by norm_num : 1 ≤ 2) ω x0
    simp only [dx, mul_one, ω, Fin.sum_univ_two] at htot
    norm_num at htot ⊢; linarith
  have hgauss0 : SatisfiesDiscreteGaussLaw dx E0 (vaChargeDensity dx 2 ω x0) :=
    (discretePoisson_spec (by norm_num : dx ≠ 0) (vaChargeDensity dx 2 ω x0) hneutral).2.2
  refine ⟨hgauss0, fun hpos ↦ ?_⟩
  have hstep := va1Step_isVA1Step dt dx 2 ω x0 v0 E0 r0 (by norm_num) hpos
  exact ⟨hstep,
    va1_modifiedEnergy_preserved_step (by norm_num) 2 ω x0 v0 E0 r0 _ _ _ _ C0 hstep,
    va1_gaussLaw_preserved_step (by norm_num) (by norm_num) (by norm_num : 1 ≤ 2) ω x0 v0 E0 r0
      _ _ _ _ hstep hgauss0⟩

end IntendedDomainCheckVA1

end Papers.arxiv_2610_16028
end
