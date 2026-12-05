module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aada Hakula, Pauliina Hirvi, Nuutti Hyvönen,
   Altti Jääskeläinen, Ville Kolehmainen, "Projections for handling uncertainties and enabling
   domain truncation in diffuse optical tomography", arXiv:2604.26548 (v1),
   https://arxiv.org/abs/2604.26548. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26548.MonteCarlo

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Diffuse Optical Tomography: Optode Coupling Coefficients and Coupling Jacobian

This module formalizes Section 2.4 and the coupling-Jacobian rank analysis
related to Section 3.1 of A. Hakula, P. Hirvi, N. Hyvönen, A. Jääskeläinen,
and V. Kolehmainen, *Projections for handling uncertainties and enabling domain truncation in
diffuse optical tomography* (`arXiv:2604.26548v1`).

## Main declarations

* `Papers.arxiv_2604_26548.optodeCoupling`, `Papers.arxiv_2604_26548.IsIdeallyCoupled`,
  `Papers.arxiv_2604_26548.coupledMeasurement`,
  `Papers.arxiv_2604_26548.coupledMeasurement_eq_optodeCoupling`: complex optode coupling factors
  and polar/logarithmic additivity of coupled frequency-domain measurements.
* `Papers.arxiv_2604_26548.optodeIncidence`, `Papers.arxiv_2604_26548.couplingJacobian`,
  `Papers.arxiv_2604_26548.couplingJacobian_apply_eq_zero_or_one`,
  `Papers.arxiv_2604_26548.couplingJacobian_mulVec`,
  `Papers.arxiv_2604_26548.coupledMeasurement_diff_eq_couplingJacobian_mulVec`: `{0, 1}`-valued
  block coupling Jacobian $J_c$ linking difference measurements to optode coupling perturbations.
* `Papers.arxiv_2604_26548.bipartiteGaugeVec`,
  `Papers.arxiv_2604_26548.not_injective_couplingJacobian_mulVec`,
  `Papers.arxiv_2604_26548.not_isUnit_transpose_mul_couplingJacobian`,
  `Papers.arxiv_2604_26548.groundedOptodeIncidence`,
  `Papers.arxiv_2604_26548.groundedCouplingJacobian`,
  `Papers.arxiv_2604_26548.witness_ungrounded_singular`,
  `Papers.arxiv_2604_26548.witness_grounded_full_column_rank`: bipartite gauge kernel of
  ungrounded $J_c$, gauge fixing by omitting a reference optode, and 2-source, 2-detector, 3-pair
  witnesses.

## Source correspondence

`arXiv:2604.26548v1`, Section 2.4 and Section 3.1:

* `\label{eq:measurement_without_coupling_error}`, `\label{eq:linear_coupling}`: `optodeCoupling`,
  `IsIdeallyCoupled`, `coupledMeasurement`, `coupledMeasurement_eq_optodeCoupling`,
  `fdLogAmplitude_coupledMeasurement`, `fdPhase_coupledMeasurement_coe_angle`,
  `log_coupledMeasurement_of_mem_Ioc`, `fdPhase_coupledMeasurement_of_mem_Ioc`.
* Coupling Jacobian $J_c$: `optodeIncidence`, `couplingJacobian`,
  `couplingJacobian_apply_eq_zero_or_one`, `couplingJacobian_mulVec`,
  `coupledMeasurement_diff_eq_couplingJacobian_mulVec`.
* Kernel and gauge-fixing analysis related to `\label{eq:proj}`: `bipartiteGaugeVec`,
  `not_injective_couplingJacobian_mulVec`, `not_isUnit_transpose_mul_couplingJacobian`,
  `groundedOptodeIncidence`, `groundedCouplingJacobian`, `witness_ungrounded_singular`,
  `witness_grounded_full_column_rank`.

## Formalization Notes

* In `\label{sec:ccs}`, the ungrounded all-optode coupling Jacobian
  $J_c : \mathbb{R}^{2(|S|+|D|)} \to \mathbb{R}^{2m}$ always has a nontrivial kernel containing
  source/detector gauge modes $(1, -1)$ whenever both $S$ and $D$ are nonempty, so $J_c^\top J_c$
  is not invertible without fixing a reference optode gauge (contrary to the remark after
  `\label{eq:proj}`).
-/

@[expose] public section

namespace Papers.arxiv_2604_26548

open scoped Matrix

/-! ### Optode coupling coefficients and coupling Jacobian -/

section CouplingCoefficients

/-- Complex optode coupling coefficient `A * exp (i * φ)` modeling amplitude loss `A` and phase
delay `φ`. -/
noncomputable def optodeCoupling (A φ : ℝ) : ℂ :=
  (A : ℂ) * Complex.exp (Complex.I * (φ : ℂ))

/-- Definitional expansion of `Papers.arxiv_2604_26548.optodeCoupling`. -/
theorem optodeCoupling_def (A φ : ℝ) :
    optodeCoupling A φ = (A : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) :=
  rfl

@[simp, grind =]
theorem optodeCoupling_one_zero : optodeCoupling 1 0 = 1 := by
  simp [optodeCoupling_def]

@[simp, grind =]
theorem optodeCoupling_zero_amp (φ : ℝ) : optodeCoupling 0 φ = 0 := by
  simp [optodeCoupling_def]

/-- Magnitude of an optode coupling coefficient with nonnegative amplitude. -/
theorem norm_optodeCoupling {A : ℝ} (hA : 0 ≤ A) (φ : ℝ) :
    ‖optodeCoupling A φ‖ = A := by
  rw [optodeCoupling_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Nonzero amplitude implies nonzero optode coupling coefficient. -/
theorem optodeCoupling_ne_zero {A : ℝ} (hA : A ≠ 0) (φ : ℝ) :
    optodeCoupling A φ ≠ 0 := by
  rw [optodeCoupling_def]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hA) (Complex.exp_ne_zero _)

/-- Multiplicative composition of two optode coupling coefficients. -/
theorem optodeCoupling_mul (A₁ φ₁ A₂ φ₂ : ℝ) :
    optodeCoupling A₁ φ₁ * optodeCoupling A₂ φ₂ = optodeCoupling (A₁ * A₂) (φ₁ + φ₂) := by
  rw [optodeCoupling_def, optodeCoupling_def, optodeCoupling_def, mul_mul_mul_comm,
    ← Complex.exp_add]
  push_cast
  ring_nf

/-- Predicate expressing ideal optode coupling: unit amplitude `A = 1` and zero phase delay
`φ = 0`. -/
def IsIdeallyCoupled (A φ : ℝ) : Prop :=
  A = 1 ∧ φ = 0

/-- Definitional expansion of `Papers.arxiv_2604_26548.IsIdeallyCoupled`. -/
theorem isIdeallyCoupled_def (A φ : ℝ) :
    IsIdeallyCoupled A φ ↔ A = 1 ∧ φ = 0 :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2604_26548.IsIdeallyCoupled`. -/
@[simp, grind =]
theorem isIdeallyCoupled_iff {A φ : ℝ} :
    IsIdeallyCoupled A φ ↔ A = 1 ∧ φ = 0 :=
  Iff.rfl

/-- An ideally coupled optode has unit complex coupling factor `1`. -/
theorem IsIdeallyCoupled.optodeCoupling_eq_one {A φ : ℝ} (h : IsIdeallyCoupled A φ) :
    optodeCoupling A φ = 1 := by
  rw [h.1, h.2, optodeCoupling_one_zero]

/-- Coupled complex measurement `c_i^(s) * c_j^(d) * w_{ij}` accounting for source and detector
coupling coefficients. -/
noncomputable def coupledMeasurement (As φs Ad φd Aij φij : ℝ) : ℂ :=
  optodeCoupling As φs * optodeCoupling Ad φd * optodeCoupling Aij φij

/-- Definitional expansion of `Papers.arxiv_2604_26548.coupledMeasurement`. -/
theorem coupledMeasurement_def (As φs Ad φd Aij φij : ℝ) :
    coupledMeasurement As φs Ad φd Aij φij =
      optodeCoupling As φs * optodeCoupling Ad φd * optodeCoupling Aij φij :=
  rfl

/-- When both source and detector are ideally coupled, `coupledMeasurement` reduces to the
uncontaminated measurement `optodeCoupling Aij φij`. -/
theorem coupledMeasurement_of_isIdeallyCoupled {As φs Ad φd : ℝ}
    (hs : IsIdeallyCoupled As φs) (hd : IsIdeallyCoupled Ad φd) (Aij φij : ℝ) :
    coupledMeasurement As φs Ad φd Aij φij = optodeCoupling Aij φij := by
  rw [coupledMeasurement_def, hs.optodeCoupling_eq_one, hd.optodeCoupling_eq_one, one_mul, one_mul]

/-- Exact polar factorization of the coupled measurement:
`c_i^(s) c_j^(d) w_{ij} = (As * Ad * Aij) exp (i (φij + φs + φd))`. -/
theorem coupledMeasurement_eq_optodeCoupling (As φs Ad φd Aij φij : ℝ) :
    coupledMeasurement As φs Ad φd Aij φij =
      optodeCoupling (As * Ad * Aij) (φij + φs + φd) := by
  rw [coupledMeasurement_def, optodeCoupling_mul, optodeCoupling_mul]
  congr 1
  ring

/-- Log-amplitude additivity for a coupled measurement with positive amplitudes. -/
theorem fdLogAmplitude_coupledMeasurement {As Ad Aij : ℝ}
    (hAs : 0 < As) (hAd : 0 < Ad) (hAij : 0 < Aij) (φs φd φij : ℝ) :
    fdLogAmplitude (coupledMeasurement As φs Ad φd Aij φij).re
        (coupledMeasurement As φs Ad φd Aij φij).im =
      Real.log Aij + Real.log As + Real.log Ad := by
  have hprod_pos : 0 < As * Ad * Aij := mul_pos (mul_pos hAs hAd) hAij
  rw [coupledMeasurement_eq_optodeCoupling, show (optodeCoupling (As * Ad * Aij)
      (φij + φs + φd)) = ⟨(optodeCoupling (As * Ad * Aij) (φij + φs + φd)).re,
      (optodeCoupling (As * Ad * Aij) (φij + φs + φd)).im⟩ from rfl,
    fdLogAmplitude_eq_log_norm, norm_optodeCoupling hprod_pos.le,
    Real.log_mul (mul_pos hAs hAd).ne' hAij.ne', Real.log_mul hAs.ne' hAd.ne']
  ring

/-- Unconditional phase additivity in `Real.Angle` (modulo `2π`) for positive amplitudes. -/
theorem fdPhase_coupledMeasurement_coe_angle {As Ad Aij : ℝ}
    (hAs : 0 < As) (hAd : 0 < Ad) (hAij : 0 < Aij) (φs φd φij : ℝ) :
    (fdPhase (coupledMeasurement As φs Ad φd Aij φij).re
        (coupledMeasurement As φs Ad φd Aij φij).im : Real.Angle) =
      (φij : Real.Angle) + (φs : Real.Angle) + (φd : Real.Angle) := by
  have hprod_pos : 0 < As * Ad * Aij := mul_pos (mul_pos hAs hAd) hAij
  rw [fdPhase_def, show (⟨(coupledMeasurement As φs Ad φd Aij φij).re,
      (coupledMeasurement As φs Ad φd Aij φij).im⟩ : ℂ) =
      coupledMeasurement As φs Ad φd Aij φij from rfl,
    coupledMeasurement_eq_optodeCoupling, optodeCoupling_def,
    Complex.arg_real_mul _ hprod_pos, mul_comm Complex.I, Complex.arg_exp_mul_I,
    Real.Angle.coe_toIocMod, Real.Angle.coe_add, Real.Angle.coe_add]

/-- Principal complex logarithm additivity when the combined phase `φij + φs + φd` lies in
`(-π, π]`. -/
theorem log_coupledMeasurement_of_mem_Ioc {As Ad Aij : ℝ}
    (hAs : 0 < As) (hAd : 0 < Ad) (hAij : 0 < Aij) {φs φd φij : ℝ}
    (hφ : φij + φs + φd ∈ Set.Ioc (-Real.pi) Real.pi) :
    Complex.log (coupledMeasurement As φs Ad φd Aij φij) =
      ((Real.log Aij + Real.log As + Real.log Ad : ℝ) : ℂ) +
        Complex.I * ((φij + φs + φd : ℝ) : ℂ) := by
  have hprod_pos : 0 < As * Ad * Aij := mul_pos (mul_pos hAs hAd) hAij
  let z : ℂ := ((Real.log (As * Ad * Aij) : ℝ) : ℂ) + ((φij + φs + φd : ℝ) : ℂ) * Complex.I
  have hzim : z.im = φij + φs + φd := by simp [z]
  have hexp : Complex.exp z = coupledMeasurement As φs Ad φd Aij φij := by
    rw [coupledMeasurement_eq_optodeCoupling, optodeCoupling_def, Complex.exp_add,
      ← Complex.ofReal_exp, Real.exp_log hprod_pos, mul_comm Complex.I]
  rw [← hexp, Complex.log_exp (hzim ▸ hφ.1) (hzim ▸ hφ.2)]
  have hlog : Real.log (As * Ad * Aij) = Real.log Aij + Real.log As + Real.log Ad := by
    rw [Real.log_mul (mul_pos hAs hAd).ne' hAij.ne', Real.log_mul hAs.ne' hAd.ne']
    ring
  simp [z, hlog, mul_comm Complex.I]

/-- Principal `fdPhase` additivity when the combined phase `φij + φs + φd` lies in `(-π, π]`. -/
theorem fdPhase_coupledMeasurement_of_mem_Ioc {As Ad Aij : ℝ}
    (hAs : 0 < As) (hAd : 0 < Ad) (hAij : 0 < Aij) {φs φd φij : ℝ}
    (hφ : φij + φs + φd ∈ Set.Ioc (-Real.pi) Real.pi) :
    fdPhase (coupledMeasurement As φs Ad φd Aij φij).re
        (coupledMeasurement As φs Ad φd Aij φij).im =
      φij + φs + φd := by
  rw [fdPhase_def, show (⟨(coupledMeasurement As φs Ad φd Aij φij).re,
      (coupledMeasurement As φs Ad φd Aij φij).im⟩ : ℂ) =
      coupledMeasurement As φs Ad φd Aij φij from rfl, ← Complex.log_im,
    log_coupledMeasurement_of_mem_Ioc hAs hAd hAij hφ]
  simp

/-- Incidence matrix `M × (S ⊕ D)` mapping source and detector coupling perturbations to the
per-pair sums `u (src k) + v (det k)`. Depends solely on the source-detector pairing `(src, det)`
and carries only `{0, 1}` entries. -/
def optodeIncidence {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) : Matrix M (S ⊕ D) ℝ :=
  Matrix.of fun k ↦ Sum.elim (fun s ↦ if s = src k then 1 else 0)
    (fun d ↦ if d = det k then 1 else 0)

/-- Definitional expansion of `Papers.arxiv_2604_26548.optodeIncidence`. -/
theorem optodeIncidence_def {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) :
    optodeIncidence src det =
      Matrix.of fun k ↦ Sum.elim (fun s ↦ if s = src k then 1 else 0)
        (fun d ↦ if d = det k then 1 else 0) :=
  rfl

@[simp, grind =]
theorem optodeIncidence_apply_inl {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) (k : M) (s : S) :
    optodeIncidence src det k (Sum.inl s) = if s = src k then 1 else 0 :=
  rfl

@[simp, grind =]
theorem optodeIncidence_apply_inr {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) (k : M) (d : D) :
    optodeIncidence src det k (Sum.inr d) = if d = det k then 1 else 0 :=
  rfl

/-- Every entry of `optodeIncidence` is `0` or `1`. -/
theorem optodeIncidence_apply_eq_zero_or_one {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) (k : M) (j : S ⊕ D) :
    optodeIncidence src det k j = 0 ∨ optodeIncidence src det k j = 1 := by
  rcases j with s | d
  · by_cases hs : s = src k <;> simp [hs]
  · by_cases hd : d = det k <;> simp [hd]

/-- Action of `optodeIncidence src det` on `(u, v) : S ⊕ D → ℝ`. -/
theorem optodeIncidence_mulVec {M S D : Type*} [Fintype S] [Fintype D]
    [DecidableEq S] [DecidableEq D] (src : M → S) (det : M → D)
    (u : S → ℝ) (v : D → ℝ) :
    (optodeIncidence src det).mulVec (Sum.elim u v) = fun k ↦ u (src k) + v (det k) := by
  ext k
  simp [Matrix.mulVec, dotProduct]

/-- Block-diagonal coupling Jacobian `J_c ∈ ℝ^{2m × 2(|S| + |D|)}` mapping perturbations of
source/detector log-amplitudes and phases to stacked difference measurements. -/
def couplingJacobian {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) : Matrix (M ⊕ M) ((S ⊕ D) ⊕ (S ⊕ D)) ℝ :=
  Matrix.fromBlocks (optodeIncidence src det) 0 0 (optodeIncidence src det)

/-- Definitional expansion of `Papers.arxiv_2604_26548.couplingJacobian`. -/
theorem couplingJacobian_def {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) :
    couplingJacobian src det =
      Matrix.fromBlocks (optodeIncidence src det) 0 0 (optodeIncidence src det) :=
  rfl

@[simp, grind =]
theorem couplingJacobian_apply₁₁ {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) (k : M) (j : S ⊕ D) :
    couplingJacobian src det (Sum.inl k) (Sum.inl j) = optodeIncidence src det k j :=
  rfl

@[simp, grind =]
theorem couplingJacobian_apply₁₂ {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) (k : M) (j : S ⊕ D) :
    couplingJacobian src det (Sum.inl k) (Sum.inr j) = 0 :=
  rfl

@[simp, grind =]
theorem couplingJacobian_apply₂₁ {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) (k : M) (j : S ⊕ D) :
    couplingJacobian src det (Sum.inr k) (Sum.inl j) = 0 :=
  rfl

@[simp, grind =]
theorem couplingJacobian_apply₂₂ {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) (k : M) (j : S ⊕ D) :
    couplingJacobian src det (Sum.inr k) (Sum.inr j) = optodeIncidence src det k j :=
  rfl

/-- Every entry of `couplingJacobian src det` is either `0` or `1`. -/
theorem couplingJacobian_apply_eq_zero_or_one {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) (i : M ⊕ M) (j : (S ⊕ D) ⊕ (S ⊕ D)) :
    couplingJacobian src det i j = 0 ∨ couplingJacobian src det i j = 1 := by
  rcases i with k | k <;> rcases j with j | j
  · exact optodeIncidence_apply_eq_zero_or_one src det k j
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact optodeIncidence_apply_eq_zero_or_one src det k j

/-- Exact linear action of `couplingJacobian src det` on source/detector log-amplitude and phase
perturbations. -/
theorem couplingJacobian_mulVec {M S D : Type*} [Fintype S] [Fintype D]
    [DecidableEq S] [DecidableEq D] (src : M → S) (det : M → D)
    (δlnAs : S → ℝ) (δlnAd : D → ℝ) (δφs : S → ℝ) (δφd : D → ℝ) :
    (couplingJacobian src det).mulVec (Sum.elim (Sum.elim δlnAs δlnAd) (Sum.elim δφs δφd)) =
      Sum.elim (fun k ↦ δlnAs (src k) + δlnAd (det k))
        (fun k ↦ δφs (src k) + δφd (det k)) := by
  rw [couplingJacobian_def, Matrix.fromBlocks_mulVec]
  simp [optodeIncidence_mulVec]

/-- Difference between coupled measurements and ideally coupled baseline measurements equals
`couplingJacobian` applied to the log-amplitudes and phases of the coupling coefficients (when
the phases lie in `(-π, π]`). -/
theorem coupledMeasurement_diff_eq_couplingJacobian_mulVec {M S D : Type*} [Fintype S] [Fintype D]
    [DecidableEq S] [DecidableEq D] (src : M → S) (det : M → D)
    {As : S → ℝ} {Ad : D → ℝ} {Aij : M → ℝ} (hAs : ∀ s, 0 < As s) (hAd : ∀ d, 0 < Ad d)
    (hAij : ∀ k, 0 < Aij k) (φs : S → ℝ) (φd : D → ℝ) (φij : M → ℝ)
    (hφij : ∀ k, φij k ∈ Set.Ioc (-Real.pi) Real.pi)
    (hφtot : ∀ k, φij k + φs (src k) + φd (det k) ∈ Set.Ioc (-Real.pi) Real.pi) :
    fdMeasurementVectorOfComplex
        (fun k ↦ coupledMeasurement (As (src k)) (φs (src k)) (Ad (det k)) (φd (det k))
          (Aij k) (φij k)) -
      fdMeasurementVectorOfComplex (fun k ↦ optodeCoupling (Aij k) (φij k)) =
      (couplingJacobian src det).mulVec
        (Sum.elim (Sum.elim (fun s ↦ Real.log (As s)) (fun d ↦ Real.log (Ad d)))
          (Sum.elim φs φd)) := by
  rw [couplingJacobian_mulVec]
  ext (k | k)
  · simp only [Pi.sub_apply, fdMeasurementVectorOfComplex_apply_inl, Sum.elim_inl]
    rw [fdLogAmplitude_coupledMeasurement (hAs _) (hAd _) (hAij k)]
    have h0 : fdLogAmplitude (optodeCoupling (Aij k) (φij k)).re
        (optodeCoupling (Aij k) (φij k)).im = Real.log (Aij k) := by
      have h1 := fdLogAmplitude_coupledMeasurement zero_lt_one zero_lt_one (hAij k) 0 0 (φij k)
      rw [coupledMeasurement_of_isIdeallyCoupled ⟨rfl, rfl⟩ ⟨rfl, rfl⟩] at h1
      simpa using h1
    rw [h0]
    ring
  · simp only [Pi.sub_apply, fdMeasurementVectorOfComplex_apply_inr, Sum.elim_inr]
    rw [fdPhase_coupledMeasurement_of_mem_Ioc (hAs _) (hAd _) (hAij k) (hφtot k)]
    have h0 : fdPhase (optodeCoupling (Aij k) (φij k)).re
        (optodeCoupling (Aij k) (φij k)).im = φij k := by
      have htot0 : φij k + 0 + 0 ∈ Set.Ioc (-Real.pi) Real.pi := by simpa using hφij k
      simpa [coupledMeasurement_def] using
        fdPhase_coupledMeasurement_of_mem_Ioc zero_lt_one zero_lt_one (hAij k) htot0
    rw [h0]
    ring

/-! #### Gauge kernel analysis and grounded coupling Jacobian -/

/-- Bipartite source-detector gauge vector assigning `+1` to every source and `-1` to every
detector. -/
def bipartiteGaugeVec {S D : Type*} : S ⊕ D → ℝ :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)

/-- Definitional expansion of `Papers.arxiv_2604_26548.bipartiteGaugeVec`. -/
theorem bipartiteGaugeVec_def {S D : Type*} :
    (bipartiteGaugeVec : S ⊕ D → ℝ) = Sum.elim (fun _ ↦ 1) (fun _ ↦ -1) :=
  rfl

@[simp, grind =]
theorem bipartiteGaugeVec_apply_inl {S D : Type*} (s : S) :
    (bipartiteGaugeVec : S ⊕ D → ℝ) (Sum.inl s) = 1 :=
  rfl

@[simp, grind =]
theorem bipartiteGaugeVec_apply_inr {S D : Type*} (d : D) :
    (bipartiteGaugeVec : S ⊕ D → ℝ) (Sum.inr d) = -1 :=
  rfl

/-- `bipartiteGaugeVec` is nonzero whenever `S ⊕ D` is nonempty (in particular whenever `S` or `D`
is nonempty). -/
theorem bipartiteGaugeVec_ne_zero {S D : Type*} [Nonempty (S ⊕ D)] :
    (bipartiteGaugeVec : S ⊕ D → ℝ) ≠ 0 := by
  intro h
  obtain ⟨s | d⟩ := ‹Nonempty (S ⊕ D)›
  · have h1 : (1 : ℝ) = 0 := by
      simpa [bipartiteGaugeVec_def] using congrFun h (Sum.inl s)
    norm_num at h1
  · have h1 : (-1 : ℝ) = 0 := by
      simpa [bipartiteGaugeVec_def] using congrFun h (Sum.inr d)
    norm_num at h1

/-- `bipartiteGaugeVec` lies in the kernel of `optodeIncidence src det` for every `(src, det)`. -/
theorem optodeIncidence_mulVec_bipartiteGaugeVec {M S D : Type*} [Fintype S] [Fintype D]
    [DecidableEq S] [DecidableEq D] (src : M → S) (det : M → D) :
    (optodeIncidence src det).mulVec (bipartiteGaugeVec : S ⊕ D → ℝ) = 0 := by
  rw [bipartiteGaugeVec_def, optodeIncidence_mulVec]
  ext k
  simp

/-- The amplitude gauge vector `Sum.elim bipartiteGaugeVec 0` lies in the kernel of
`couplingJacobian src det`. -/
theorem couplingJacobian_mulVec_gauge_left {M S D : Type*} [Fintype S] [Fintype D]
    [DecidableEq S] [DecidableEq D] (src : M → S) (det : M → D) :
    (couplingJacobian src det).mulVec (Sum.elim (bipartiteGaugeVec : S ⊕ D → ℝ) 0) = 0 := by
  rw [couplingJacobian_def, Matrix.fromBlocks_mulVec]
  simp [optodeIncidence_mulVec_bipartiteGaugeVec]

/-- The phase gauge vector `Sum.elim 0 bipartiteGaugeVec` lies in the kernel of
`couplingJacobian src det`. -/
theorem couplingJacobian_mulVec_gauge_right {M S D : Type*} [Fintype S] [Fintype D]
    [DecidableEq S] [DecidableEq D] (src : M → S) (det : M → D) :
    (couplingJacobian src det).mulVec (Sum.elim 0 (bipartiteGaugeVec : S ⊕ D → ℝ)) = 0 := by
  rw [couplingJacobian_def, Matrix.fromBlocks_mulVec]
  simp [optodeIncidence_mulVec_bipartiteGaugeVec]

/-- Whenever `S ⊕ D` is nonempty (e.g., `S` and `D` are nonempty), `optodeIncidence src det` has
nontrivial kernel. -/
theorem not_injective_optodeIncidence_mulVec {M S D : Type*} [Fintype S] [Fintype D]
    [DecidableEq S] [DecidableEq D] [Nonempty (S ⊕ D)] (src : M → S) (det : M → D) :
    ¬ Function.Injective (optodeIncidence src det).mulVec := by
  intro hinj
  have hzero : (optodeIncidence src det).mulVec (bipartiteGaugeVec : S ⊕ D → ℝ) =
      (optodeIncidence src det).mulVec 0 := by
    rw [optodeIncidence_mulVec_bipartiteGaugeVec, Matrix.mulVec_zero]
  exact bipartiteGaugeVec_ne_zero (hinj hzero)

/-- Whenever `S ⊕ D` is nonempty (e.g., `S` and `D` are nonempty), `couplingJacobian src det` is
never injective. -/
theorem not_injective_couplingJacobian_mulVec {M S D : Type*} [Fintype S] [Fintype D]
    [DecidableEq S] [DecidableEq D] [Nonempty (S ⊕ D)] (src : M → S) (det : M → D) :
    ¬ Function.Injective (couplingJacobian src det).mulVec := by
  intro hinj
  let g : (S ⊕ D) ⊕ (S ⊕ D) → ℝ := Sum.elim bipartiteGaugeVec 0
  have hzero : (couplingJacobian src det).mulVec g = (couplingJacobian src det).mulVec 0 := by
    rw [couplingJacobian_mulVec_gauge_left, Matrix.mulVec_zero]
  have hg : g = 0 := hinj hzero
  have hb : (bipartiteGaugeVec : S ⊕ D → ℝ) = 0 := by
    ext j
    simpa [g] using congrFun hg (Sum.inl j)
  exact bipartiteGaugeVec_ne_zero hb

/-- Whenever `S ⊕ D` is nonempty (e.g., `S` and `D` are nonempty), the Gram matrix
`(couplingJacobian src det)ᵀ * couplingJacobian src det` is singular (`¬ IsUnit`). -/
theorem not_isUnit_transpose_mul_couplingJacobian {M S D : Type*} [Fintype M] [Fintype S]
    [Fintype D] [DecidableEq S] [DecidableEq D] [Nonempty (S ⊕ D)]
    (src : M → S) (det : M → D) :
    ¬ IsUnit ((couplingJacobian src det)ᵀ * couplingJacobian src det) := by
  intro hunit
  apply not_injective_couplingJacobian_mulVec src det
  intro u v huv
  have hmul : ((couplingJacobian src det)ᵀ * couplingJacobian src det).mulVec u =
      ((couplingJacobian src det)ᵀ * couplingJacobian src det).mulVec v := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, huv]
  exact Matrix.mulVec_injective_of_isUnit hunit hmul

/-- Gauge-fixed optode incidence matrix obtained by dropping one reference detector `d₀ : D`
(fixing its coupling perturbation to zero). -/
def groundedOptodeIncidence {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) (d₀ : D) : Matrix M (S ⊕ { d : D // d ≠ d₀ }) ℝ :=
  Matrix.of fun k ↦ Sum.elim (fun s ↦ if s = src k then 1 else 0)
    (fun d ↦ if d.1 = det k then 1 else 0)

/-- Definitional expansion of `Papers.arxiv_2604_26548.groundedOptodeIncidence`. -/
theorem groundedOptodeIncidence_def {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) (d₀ : D) :
    groundedOptodeIncidence src det d₀ =
      Matrix.of fun k ↦ Sum.elim (fun s ↦ if s = src k then 1 else 0)
        (fun d ↦ if d.1 = det k then 1 else 0) :=
  rfl

@[simp, grind =]
theorem groundedOptodeIncidence_apply_inl {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) (d₀ : D) (k : M) (s : S) :
    groundedOptodeIncidence src det d₀ k (Sum.inl s) = if s = src k then 1 else 0 :=
  rfl

@[simp, grind =]
theorem groundedOptodeIncidence_apply_inr {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) (d₀ : D) (k : M) (d : { d : D // d ≠ d₀ }) :
    groundedOptodeIncidence src det d₀ k (Sum.inr d) = if d.1 = det k then 1 else 0 :=
  rfl

/-- `groundedOptodeIncidence` is the column submatrix of `optodeIncidence` omitting `d₀`. -/
theorem groundedOptodeIncidence_eq_submatrix {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) (d₀ : D) :
    groundedOptodeIncidence src det d₀ =
      (optodeIncidence src det).submatrix id (Sum.map id Subtype.val) := by
  ext k (s | d) <;> rfl

/-- Action of `groundedOptodeIncidence src det d₀` on `(u, v)`. -/
theorem groundedOptodeIncidence_mulVec {M S D : Type*} [Fintype S] [Fintype D]
    [DecidableEq S] [DecidableEq D] (src : M → S) (det : M → D) (d₀ : D)
    (u : S → ℝ) (v : { d : D // d ≠ d₀ } → ℝ) :
    (groundedOptodeIncidence src det d₀).mulVec (Sum.elim u v) =
      fun k ↦ u (src k) + if h : det k = d₀ then 0 else v ⟨det k, h⟩ := by
  ext k
  have hsum : ∑ d : { d : D // d ≠ d₀ }, (if d.1 = det k then (1 : ℝ) else 0) * v d =
      if h : det k = d₀ then 0 else v ⟨det k, h⟩ := by
    by_cases h : det k = d₀
    · simp only [h, ↓reduceDIte]
      exact Finset.sum_eq_zero fun d _ ↦ by simp [d.2]
    · simp only [h, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨det k, h⟩]
      · simp
      · intro d _ hd
        have hd' : d.1 ≠ det k := fun heq ↦ hd (Subtype.ext heq)
        simp [hd']
      · intro hmem
        exact absurd (Finset.mem_univ (⟨det k, h⟩ : { d : D // d ≠ d₀ })) hmem
  simpa [Matrix.mulVec, dotProduct] using congrArg (u (src k) + ·) hsum

/-- Gauge-fixed coupling Jacobian dropping one reference detector `d₀ : D` from both the
log-amplitude and phase blocks. -/
def groundedCouplingJacobian {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) (d₀ : D) :
    Matrix (M ⊕ M) ((S ⊕ { d : D // d ≠ d₀ }) ⊕ (S ⊕ { d : D // d ≠ d₀ })) ℝ :=
  Matrix.fromBlocks (groundedOptodeIncidence src det d₀) 0 0
    (groundedOptodeIncidence src det d₀)

/-- Definitional expansion of `Papers.arxiv_2604_26548.groundedCouplingJacobian`. -/
theorem groundedCouplingJacobian_def {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) (d₀ : D) :
    groundedCouplingJacobian src det d₀ =
      Matrix.fromBlocks (groundedOptodeIncidence src det d₀) 0 0
        (groundedOptodeIncidence src det d₀) :=
  rfl

@[simp, grind =]
theorem groundedCouplingJacobian_apply₁₁ {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) (d₀ : D) (k : M) (j : S ⊕ { d : D // d ≠ d₀ }) :
    groundedCouplingJacobian src det d₀ (Sum.inl k) (Sum.inl j) =
      groundedOptodeIncidence src det d₀ k j :=
  rfl

@[simp, grind =]
theorem groundedCouplingJacobian_apply₁₂ {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) (d₀ : D) (k : M) (j : S ⊕ { d : D // d ≠ d₀ }) :
    groundedCouplingJacobian src det d₀ (Sum.inl k) (Sum.inr j) = 0 :=
  rfl

@[simp, grind =]
theorem groundedCouplingJacobian_apply₂₁ {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) (d₀ : D) (k : M) (j : S ⊕ { d : D // d ≠ d₀ }) :
    groundedCouplingJacobian src det d₀ (Sum.inr k) (Sum.inl j) = 0 :=
  rfl

@[simp, grind =]
theorem groundedCouplingJacobian_apply₂₂ {M S D : Type*} [DecidableEq S] [DecidableEq D]
    (src : M → S) (det : M → D) (d₀ : D) (k : M) (j : S ⊕ { d : D // d ≠ d₀ }) :
    groundedCouplingJacobian src det d₀ (Sum.inr k) (Sum.inr j) =
      groundedOptodeIncidence src det d₀ k j :=
  rfl

/-- Every entry of `groundedCouplingJacobian src det d₀` is either `0` or `1`. -/
theorem groundedCouplingJacobian_apply_eq_zero_or_one {M S D : Type*}
    [DecidableEq S] [DecidableEq D] (src : M → S) (det : M → D) (d₀ : D) (i : M ⊕ M)
    (j : (S ⊕ { d : D // d ≠ d₀ }) ⊕ (S ⊕ { d : D // d ≠ d₀ })) :
    groundedCouplingJacobian src det d₀ i j = 0 ∨
      groundedCouplingJacobian src det d₀ i j = 1 := by
  rcases i with k | k <;> rcases j with (s | d) | (s | d)
  · by_cases hs : s = src k <;> simp [hs]
  · by_cases hd : d.1 = det k <;> simp [hd]
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · by_cases hs : s = src k <;> simp [hs]
  · by_cases hd : d.1 = det k <;> simp [hd]

/-- Exact linear action of `groundedCouplingJacobian src det d₀` on source and non-reference
detector perturbations. -/
theorem groundedCouplingJacobian_mulVec {M S D : Type*} [Fintype S] [Fintype D]
    [DecidableEq S] [DecidableEq D] (src : M → S) (det : M → D) (d₀ : D)
    (δlnAs : S → ℝ) (δlnAd : { d : D // d ≠ d₀ } → ℝ)
    (δφs : S → ℝ) (δφd : { d : D // d ≠ d₀ } → ℝ) :
    (groundedCouplingJacobian src det d₀).mulVec
        (Sum.elim (Sum.elim δlnAs δlnAd) (Sum.elim δφs δφd)) =
      Sum.elim (fun k ↦ δlnAs (src k) + if h : det k = d₀ then 0 else δlnAd ⟨det k, h⟩)
        (fun k ↦ δφs (src k) + if h : det k = d₀ then 0 else δφd ⟨det k, h⟩) := by
  rw [groundedCouplingJacobian_def, Matrix.fromBlocks_mulVec]
  simp [groundedOptodeIncidence_mulVec]

private lemma isUnit_transpose_mul_self_iff_mulVec_injective {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    IsUnit (Aᵀ * A) ↔ Function.Injective A.mulVec := by
  constructor
  · intro hunit u v huv
    have hmul : (Aᵀ * A).mulVec u = (Aᵀ * A).mulVec v := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, huv]
    exact Matrix.mulVec_injective_of_isUnit hunit hmul
  · intro hinj
    have hpos : (Aᴴ * A).PosDef := Matrix.PosDef.conjTranspose_mul_self A hinj
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpos
    exact hpos.isUnit

/-- `groundedCouplingJacobian src det d₀` has injective `mulVec` iff `groundedOptodeIncidence`
does. -/
theorem injective_groundedCouplingJacobian_mulVec_iff {M S D : Type*} [Fintype S] [Fintype D]
    [DecidableEq S] [DecidableEq D] (src : M → S) (det : M → D) (d₀ : D) :
    Function.Injective (groundedCouplingJacobian src det d₀).mulVec ↔
      Function.Injective (groundedOptodeIncidence src det d₀).mulVec := by
  constructor
  · intro hinj u₁ u₂ hu
    have heq : (groundedCouplingJacobian src det d₀).mulVec (Sum.elim u₁ 0) =
        (groundedCouplingJacobian src det d₀).mulVec (Sum.elim u₂ 0) := by
      rw [groundedCouplingJacobian_def, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
      simp [hu]
    have hsum := hinj heq
    ext j
    simpa using congrFun hsum (Sum.inl j)
  · intro hinj x y hxy
    have hxy' := hxy
    rw [groundedCouplingJacobian_def, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at hxy'
    simp only [Matrix.zero_mulVec, add_zero, zero_add] at hxy'
    have h1 : (groundedOptodeIncidence src det d₀).mulVec (x ∘ Sum.inl) =
        (groundedOptodeIncidence src det d₀).mulVec (y ∘ Sum.inl) := by
      ext k
      simpa using congrFun hxy' (Sum.inl k)
    have h2 : (groundedOptodeIncidence src det d₀).mulVec (x ∘ Sum.inr) =
        (groundedOptodeIncidence src det d₀).mulVec (y ∘ Sum.inr) := by
      ext k
      simpa using congrFun hxy' (Sum.inr k)
    have hx1 := hinj h1
    have hx2 := hinj h2
    ext (j | j)
    · exact congrFun hx1 j
    · exact congrFun hx2 j

/-- Witness source map on `Fin 3 → Fin 2` for a 2-source, 2-detector, 3-pair setup:
`(0, 0), (1, 0), (1, 1)`. -/
def witnessSrc (k : Fin 3) : Fin 2 :=
  if k = 0 then 0 else 1

/-- Definitional expansion of `Papers.arxiv_2604_26548.witnessSrc`. -/
theorem witnessSrc_def (k : Fin 3) : witnessSrc k = if k = 0 then 0 else 1 :=
  rfl

@[simp, grind =]
theorem witnessSrc_zero : witnessSrc 0 = 0 := rfl

@[simp, grind =]
theorem witnessSrc_one : witnessSrc 1 = 1 := rfl

@[simp, grind =]
theorem witnessSrc_two : witnessSrc 2 = 1 := rfl

/-- Witness detector map on `Fin 3 → Fin 2` for a 2-source, 2-detector, 3-pair setup:
`(0, 0), (1, 0), (1, 1)`. -/
def witnessDet (k : Fin 3) : Fin 2 :=
  if k = 2 then 1 else 0

/-- Definitional expansion of `Papers.arxiv_2604_26548.witnessDet`. -/
theorem witnessDet_def (k : Fin 3) : witnessDet k = if k = 2 then 1 else 0 :=
  rfl

@[simp, grind =]
theorem witnessDet_zero : witnessDet 0 = 0 := rfl

@[simp, grind =]
theorem witnessDet_one : witnessDet 1 = 0 := rfl

@[simp, grind =]
theorem witnessDet_two : witnessDet 2 = 1 := rfl

/-- On the 2-source, 2-detector, 3-pair witness, the ungrounded coupling Jacobian has a nontrivial
gauge kernel and a singular Gram matrix `J_cᵀ * J_c`. -/
theorem witness_ungrounded_singular :
    (couplingJacobian witnessSrc witnessDet).mulVec
        (Sum.elim (bipartiteGaugeVec : Fin 2 ⊕ Fin 2 → ℝ) 0) = 0 ∧
      ¬ Function.Injective (couplingJacobian witnessSrc witnessDet).mulVec ∧
      ¬ IsUnit ((couplingJacobian witnessSrc witnessDet)ᵀ *
        couplingJacobian witnessSrc witnessDet) :=
  ⟨couplingJacobian_mulVec_gauge_left witnessSrc witnessDet,
    not_injective_couplingJacobian_mulVec witnessSrc witnessDet,
    not_isUnit_transpose_mul_couplingJacobian witnessSrc witnessDet⟩

/-- Grounding detector `0 : Fin 2` in the 2-source, 2-detector, 3-pair witness yields full column
rank: `groundedCouplingJacobian.mulVec` is injective and `Jᵀ * J` is invertible (`IsUnit`). -/
theorem witness_grounded_full_column_rank :
    Function.Injective (groundedCouplingJacobian witnessSrc witnessDet 0).mulVec ∧
      IsUnit ((groundedCouplingJacobian witnessSrc witnessDet 0)ᵀ *
        groundedCouplingJacobian witnessSrc witnessDet 0) := by
  have hinj_inc : Function.Injective (groundedOptodeIncidence witnessSrc witnessDet 0).mulVec := by
    intro x y hxy
    let u₁ : Fin 2 → ℝ := x ∘ Sum.inl
    let v₁ : { d : Fin 2 // d ≠ 0 } → ℝ := x ∘ Sum.inr
    let u₂ : Fin 2 → ℝ := y ∘ Sum.inl
    let v₂ : { d : Fin 2 // d ≠ 0 } → ℝ := y ∘ Sum.inr
    have hx : x = Sum.elim u₁ v₁ := by ext (a | b) <;> rfl
    have hy : y = Sum.elim u₂ v₂ := by ext (a | b) <;> rfl
    rw [hx, hy, groundedOptodeIncidence_mulVec, groundedOptodeIncidence_mulVec] at hxy
    have h0 : u₁ 0 = u₂ 0 := by simpa using congrFun hxy 0
    have h1 : u₁ 1 = u₂ 1 := by simpa using congrFun hxy 1
    have h2 : u₁ 1 + v₁ ⟨1, by decide⟩ = u₂ 1 + v₂ ⟨1, by decide⟩ := by
      simpa using congrFun hxy 2
    have hv : v₁ ⟨1, by decide⟩ = v₂ ⟨1, by decide⟩ := by linarith
    ext (a | b)
    · fin_cases a <;> assumption
    · rcases b with ⟨b, hb⟩
      fin_cases b
      · exact absurd rfl hb
      · exact hv
  have hinj_full : Function.Injective (groundedCouplingJacobian witnessSrc witnessDet 0).mulVec :=
    (injective_groundedCouplingJacobian_mulVec_iff witnessSrc witnessDet 0).mpr hinj_inc
  refine ⟨hinj_full, ?_⟩
  exact (isUnit_transpose_mul_self_iff_mulVec_injective _).mpr hinj_full

end CouplingCoefficients

end Papers.arxiv_2604_26548
