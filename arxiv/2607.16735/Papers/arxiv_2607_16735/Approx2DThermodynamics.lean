module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Gaudreault, "Approximate
   thermodynamics of the two-dimensional Ising model in an external magnetic field",
   arXiv:2607.16735 (v1), https://arxiv.org/abs/2607.16735v1, DOI:
   https://doi.org/10.1088/1751-8121/adcd32. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16735.Approx2DFreeEnergy

/-!
# Approximate 2D Ising Thermodynamic Response Functions and Zero-Field Onsager Reductions

Closed-form approximate thermodynamic response functions ($\mathcal{M}_a, \chi_a, U_a, C_a$) for
the isotropic two-dimensional square-lattice Ising model in an external magnetic field $H$, exact
thermodynamic derivative relations away from the critical locus $\kappa'(\eta) = 0$, and zero-field
reductions recovering Onsager's exact internal energy and specific heat (`arXiv:2607.16735v1`,
`manuscript_v6.0.tex`).

## Main declarations

* `Papers.arxiv_2607_16735.mag2DApprox`, `Papers.arxiv_2607_16735.susc2DApprox`,
  `Papers.arxiv_2607_16735.internalEnergy2DApprox`,
  `Papers.arxiv_2607_16735.specHeat2DApprox`: approximate magnetization $\mathcal{M}_a$,
  magnetic susceptibility $\chi_a$, internal energy $U_a$, and specific heat $C_a$, together with
  their `_def` unfolding equations and `_neg_field` field-parity identities.
* `Papers.arxiv_2607_16735.onsagerKernelA`, `Papers.arxiv_2607_16735.onsagerKernelB`:
  normalized Onsager elliptic-integral kernels appearing in $\mathcal{M}_a, U_a$ and
  $\chi_a, C_a$, respectively.
* `Papers.arxiv_2607_16735.hasDerivAt_betaFreeEnergy2DApprox_eta`,
  `Papers.arxiv_2607_16735.hasDerivAt_betaFreeEnergy2DApprox_field`,
  `Papers.arxiv_2607_16735.hasDerivAt_freeEnergy2DApprox_field`,
  `Papers.arxiv_2607_16735.hasDerivAt_mag2DApprox_field`,
  `Papers.arxiv_2607_16735.hasDerivAt_hasDerivAt_freeEnergy2DApprox_field`,
  `Papers.arxiv_2607_16735.hasDerivAt_betaFreeEnergy2DApprox_beta`,
  `Papers.arxiv_2607_16735.hasDerivAt_internalEnergy2DApprox_beta`: exact thermodynamic
  derivatives with respect to $\eta$, external field $H$, and inverse temperature $\beta$ away
  from $\kappa'(\eta) = 0$.
* `Papers.arxiv_2607_16735.susc2DApproxZeroField`,
  `Papers.arxiv_2607_16735.exactOnsagerEnergy2D`,
  `Papers.arxiv_2607_16735.exactOnsagerSpecHeat2D`: zero-field ($H = 0$) reductions matching
  Onsager's exact zero-field internal energy and specific heat.

## Source correspondence

* `manuscript_v6.0.tex` (`arXiv:2607.16735v1`):
  - Section III.C (`lines 318–369`): `mag2DApprox`, `susc2DApprox`,
    `internalEnergy2DApprox`, `specHeat2DApprox`, `susc2DApproxZeroField`, exact derivative
    theorems, and $H = 0$ reductions.
  - Validation Section (`\label{sec:validation}`, `lines 887–908`): `exactOnsagerEnergy2D`,
    `exactOnsagerSpecHeat2D`,
    `internalEnergy2DApprox_zero_field`, `specHeat2DApprox_zero_field`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16735

open Real Filter MeasureTheory intervalIntegral Set
open scoped Topology

private lemma hasDerivAt_comp (x : ℝ) {f g : ℝ → ℝ} {f' g' : ℝ}
    (hg : HasDerivAt g g' x) (hf : HasDerivAt f f' (g x)) :
    HasDerivAt (fun t ↦ f (g t)) (f' * g') x :=
  hf.comp x hg

/-! ### Approximate magnetization, susceptibility, internal energy, and specific heat -/

/-- Approximate magnetization per spin $\mathcal{M}_a(\beta, J, H)$ of the 2D Ising model in the
small-angle approximation. -/
noncomputable def mag2DApprox (β J H : ℝ) : ℝ :=
  (1 / 2) * Real.tanh (2 * β * H) *
    (1 + (1 / 2) * Real.coth (2 * eta2D β J H) *
      (1 + (2 / π) * kappaPrime2D (eta2D β J H) * TauCeti.Real.legendreK (kappa2D (eta2D β J H))))

/-- Definitional unfolding of `mag2DApprox`. -/
theorem mag2DApprox_def (β J H : ℝ) :
    mag2DApprox β J H =
      (1 / 2) * Real.tanh (2 * β * H) *
        (1 + (1 / 2) * Real.coth (2 * eta2D β J H) *
          (1 + (2 / π) * kappaPrime2D (eta2D β J H) *
            TauCeti.Real.legendreK (kappa2D (eta2D β J H)))) := rfl

/-- Approximate magnetic susceptibility per spin $\chi_a(\beta, J, H)$ of the 2D Ising model in the
small-angle approximation. -/
noncomputable def susc2DApprox (β J H : ℝ) : ℝ :=
  let η := eta2D β J H
  let ψ := β * H
  let κ := kappa2D η
  let κ' := kappaPrime2D η
  (β / Real.cosh (2 * ψ) ^ 2) *
    (1 + (1 / 2) * Real.coth (2 * η) * (1 + (2 / π) * κ' * TauCeti.Real.legendreK κ)) +
  (β / (2 * π)) * Real.tanh (2 * ψ) ^ 2 * Real.coth (2 * η) ^ 2 *
    (2 * (TauCeti.Real.legendreK κ - TauCeti.Real.legendreEc κ) -
      (1 - κ') * (π / 2 + κ' * TauCeti.Real.legendreK κ))

/-- Definitional unfolding of `susc2DApprox`. -/
theorem susc2DApprox_def (β J H : ℝ) :
    susc2DApprox β J H =
      (β / Real.cosh (2 * (β * H)) ^ 2) *
        (1 + (1 / 2) * Real.coth (2 * eta2D β J H) *
          (1 + (2 / π) * kappaPrime2D (eta2D β J H) *
            TauCeti.Real.legendreK (kappa2D (eta2D β J H)))) +
      (β / (2 * π)) * Real.tanh (2 * (β * H)) ^ 2 * Real.coth (2 * eta2D β J H) ^ 2 *
        (2 * (TauCeti.Real.legendreK (kappa2D (eta2D β J H)) -
            TauCeti.Real.legendreEc (kappa2D (eta2D β J H))) -
          (1 - kappaPrime2D (eta2D β J H)) *
            (π / 2 + kappaPrime2D (eta2D β J H) *
              TauCeti.Real.legendreK (kappa2D (eta2D β J H)))) := rfl

/-- Approximate internal energy per spin $U_a(\beta, J, H)$ of the 2D Ising model in the
small-angle approximation. -/
noncomputable def internalEnergy2DApprox (β J H : ℝ) : ℝ :=
  -J * Real.coth (2 * eta2D β J H) *
    (1 + (2 / π) * kappaPrime2D (eta2D β J H) * TauCeti.Real.legendreK (kappa2D (eta2D β J H))) -
    H * mag2DApprox β J H

/-- Definitional unfolding of `internalEnergy2DApprox`. -/
theorem internalEnergy2DApprox_def (β J H : ℝ) :
    internalEnergy2DApprox β J H =
      -J * Real.coth (2 * eta2D β J H) *
        (1 + (2 / π) * kappaPrime2D (eta2D β J H) *
          TauCeti.Real.legendreK (kappa2D (eta2D β J H))) -
        H * mag2DApprox β J H := rfl

/-- Approximate specific heat per spin $C_a(\beta, J, H)$ of the 2D Ising model in the small-angle
approximation. -/
noncomputable def specHeat2DApprox (β J H : ℝ) : ℝ :=
  let η := eta2D β J H
  let ψ := β * H
  let κ := kappa2D η
  let κ' := kappaPrime2D η
  let B := 2 * (TauCeti.Real.legendreK κ - TauCeti.Real.legendreEc κ) -
    (1 - κ') * (π / 2 + κ' * TauCeti.Real.legendreK κ)
  (2 / π) * β ^ 2 * Real.coth (2 * η) ^ 2 * detaDBeta β J H ^ 2 * B -
    (3 / (2 * π)) * β * ψ * Real.tanh (2 * ψ) * Real.coth (2 * η) ^ 2 * detaDBeta β J H * B +
    (ψ ^ 2 / Real.cosh (2 * ψ) ^ 2) *
      (1 + (1 / 2) * Real.coth (2 * η) * (1 + (2 / π) * κ' * TauCeti.Real.legendreK κ))

/-- Definitional unfolding of `specHeat2DApprox`. -/
theorem specHeat2DApprox_def (β J H : ℝ) :
    specHeat2DApprox β J H =
      (2 / π) * β ^ 2 * Real.coth (2 * eta2D β J H) ^ 2 * detaDBeta β J H ^ 2 *
        (2 * (TauCeti.Real.legendreK (kappa2D (eta2D β J H)) -
            TauCeti.Real.legendreEc (kappa2D (eta2D β J H))) -
          (1 - kappaPrime2D (eta2D β J H)) *
            (π / 2 + kappaPrime2D (eta2D β J H) *
              TauCeti.Real.legendreK (kappa2D (eta2D β J H)))) -
      (3 / (2 * π)) * β * (β * H) * Real.tanh (2 * (β * H)) *
        Real.coth (2 * eta2D β J H) ^ 2 * detaDBeta β J H *
        (2 * (TauCeti.Real.legendreK (kappa2D (eta2D β J H)) -
            TauCeti.Real.legendreEc (kappa2D (eta2D β J H))) -
          (1 - kappaPrime2D (eta2D β J H)) *
            (π / 2 + kappaPrime2D (eta2D β J H) *
              TauCeti.Real.legendreK (kappa2D (eta2D β J H)))) +
      ((β * H) ^ 2 / Real.cosh (2 * (β * H)) ^ 2) *
        (1 + (1 / 2) * Real.coth (2 * eta2D β J H) *
          (1 + (2 / π) * kappaPrime2D (eta2D β J H) *
            TauCeti.Real.legendreK (kappa2D (eta2D β J H)))) := rfl

@[simp, grind =]
theorem mag2DApprox_neg_field (β J H : ℝ) : mag2DApprox β J (-H) = -mag2DApprox β J H := by
  rw [mag2DApprox_def, mag2DApprox_def, eta2D_neg_field, mul_neg, Real.tanh_neg]; ring

@[simp, grind =]
theorem susc2DApprox_neg_field (β J H : ℝ) : susc2DApprox β J (-H) = susc2DApprox β J H := by
  simp [susc2DApprox_def, mul_neg]

@[simp, grind =]
theorem internalEnergy2DApprox_neg_field (β J H : ℝ) :
    internalEnergy2DApprox β J (-H) = internalEnergy2DApprox β J H := by
  rw [internalEnergy2DApprox_def, internalEnergy2DApprox_def, eta2D_neg_field,
    mag2DApprox_neg_field]; ring

@[simp, grind =]
theorem specHeat2DApprox_neg_field (β J H : ℝ) :
    specHeat2DApprox β J (-H) = specHeat2DApprox β J H := by
  simp only [specHeat2DApprox_def, eta2D_neg_field, detaDBeta_neg_field, mul_neg, Real.tanh_neg,
    Real.cosh_neg, neg_sq]; ring

/-! ### Elliptic kernels and exact thermodynamic derivative theorems -/

/-- Onsager internal-energy kernel
$\mathcal{A}(\eta) = \coth(2\eta)\left(1 + \frac{2}{\pi}\kappa'(\eta) K(\kappa(\eta))\right)$. -/
noncomputable def onsagerKernelA (η : ℝ) : ℝ :=
  Real.coth (2 * η) * (1 + (2 / π) * kappaPrime2D η * TauCeti.Real.legendreK (kappa2D η))

/-- Definitional unfolding of `onsagerKernelA`. -/
theorem onsagerKernelA_def (η : ℝ) :
    onsagerKernelA η =
      Real.coth (2 * η) * (1 + (2 / π) * kappaPrime2D η * TauCeti.Real.legendreK (kappa2D η)) :=
  rfl

/-- Onsager specific-heat kernel
$\mathcal{B}(\eta) = 2(K(\kappa(\eta)) - E(\kappa(\eta))) -
(1 - \kappa'(\eta))(\frac{\pi}{2} + \kappa'(\eta) K(\kappa(\eta)))$. -/
noncomputable def onsagerKernelB (η : ℝ) : ℝ :=
  2 * (TauCeti.Real.legendreK (kappa2D η) - TauCeti.Real.legendreEc (kappa2D η)) -
    (1 - kappaPrime2D η) * (π / 2 + kappaPrime2D η * TauCeti.Real.legendreK (kappa2D η))

/-- Definitional unfolding of `onsagerKernelB`. -/
theorem onsagerKernelB_def (η : ℝ) :
    onsagerKernelB η =
      2 * (TauCeti.Real.legendreK (kappa2D η) - TauCeti.Real.legendreEc (kappa2D η)) -
        (1 - kappaPrime2D η) * (π / 2 + kappaPrime2D η * TauCeti.Real.legendreK (kappa2D η)) :=
  rfl

private noncomputable def betaFreeEnergyEtaPart (η : ℝ) : ℝ :=
  -Real.log (2 * Real.cosh (2 * η)) -
    (1 / π) * ∫ θ in (0 : ℝ)..(π / 2),
      Real.log ((1 / 2) * (1 + √(1 - kappa2D η ^ 2 * Real.sin θ ^ 2)))

private theorem betaFreeEnergy2DApprox_eq_etaPart_sub_log_cosh (β J H : ℝ) :
    betaFreeEnergy2DApprox β J H =
      betaFreeEnergyEtaPart (eta2D β J H) - Real.log (Real.cosh (2 * β * H)) := by
  have hc1 : 0 < 2 * Real.cosh (2 * eta2D β J H) := by positivity
  rw [betaFreeEnergy2DApprox_def, betaFreeEnergyEtaPart,
    Real.log_mul hc1.ne' (Real.cosh_pos _).ne']; ring

/-- Derivative of the $\eta$-dependent free-energy component with respect to $\eta > 0$ away from
$\kappa'(\eta) = 0$:
$\frac{d}{d\eta}\left[-\ln(2\cosh(2\eta)) -
\frac{1}{\pi}\int_0^{\pi/2}\ln\left(\frac{1}{2}(1 + \Delta)\right)\mathrm{d}\theta\right]
= -\coth(2\eta)\left(1 + \frac{2}{\pi}\kappa'(\eta)K(\kappa(\eta))\right)$. -/
theorem hasDerivAt_betaFreeEnergy2DApprox_eta {η : ℝ} (hη : 0 < η) (hkp : kappaPrime2D η ≠ 0) :
    HasDerivAt
      (fun x ↦ -Real.log (2 * Real.cosh (2 * x)) -
        (1 / π) * ∫ θ in (0 : ℝ)..(π / 2),
          Real.log ((1 / 2) * (1 + √(1 - kappa2D x ^ 2 * Real.sin θ ^ 2))))
      (-Real.coth (2 * η) *
        (1 + (2 / π) * kappaPrime2D η * TauCeti.Real.legendreK (kappa2D η))) η := by
  have hκ0 : 0 < kappa2D η := kappa2D_pos_of_pos hη
  have hκ1 : kappa2D η < 1 := by nlinarith [(kappa2D_sq_lt_one_iff η).mpr hkp]
  have hev : (fun x ↦ -Real.log (2 * Real.cosh (2 * x)) -
      (1 / π) * ∫ θ in (0 : ℝ)..(π / 2),
        Real.log ((1 / 2) * (1 + √(1 - kappa2D x ^ 2 * Real.sin θ ^ 2)))) =ᶠ[𝓝 η]
      fun x ↦ -(1 / 2) * Real.log (2 * Real.sinh (2 * x)) - ellipticI (kappa2D x) := by
    filter_upwards [lt_mem_nhds hη] with x hx
    simpa [betaFreeEnergy2DApprox_def] using
      betaFreeEnergy2DApprox_eq_neg_half_log_sub_ellipticI (β := x) (J := 1) (H := 0)
        (by simpa using hx)
  have h2 : HasDerivAt (fun x ↦ 2 * x) 2 η := by simpa using (hasDerivAt_id η).const_mul (2 : ℝ)
  have hsh_pos : 0 < 2 * Real.sinh (2 * η) :=
    mul_pos two_pos (Real.sinh_pos_iff.mpr (by linarith))
  have hd1 : HasDerivAt (fun x ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.sinh (2 * x)))
      (-Real.coth (2 * η)) η := by
    have hs := ((hasDerivAt_comp η h2 (Real.hasDerivAt_sinh _)).const_mul 2).congr_deriv
      (show 2 * (Real.cosh (2 * η) * 2) = 4 * Real.cosh (2 * η) by ring)
    refine ((hs.log hsh_pos.ne').const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
    have hne : Real.sinh (2 * η) ≠ 0 := (Real.sinh_pos_iff.mpr (by linarith)).ne'
    rw [Real.coth_def]; field_simp [hne]; ring
  have hdI := hasDerivAt_comp η (hasDerivAt_kappa2D η) (hasDerivAt_ellipticI hκ0 hκ1)
  refine ((hd1.sub hdI).congr_of_eventuallyEq hev).congr_deriv ?_
  have hlogk := deriv_kappa2D_div_kappa2D hη.ne'
  rw [(hasDerivAt_kappa2D η).deriv] at hlogk
  rw [show -TauCeti.Real.legendreK (kappa2D η) / (π * kappa2D η) *
      (-4 * kappaPrime2D η / Real.cosh (2 * η)) =
      -(TauCeti.Real.legendreK (kappa2D η) / π) *
        ((-4 * kappaPrime2D η / Real.cosh (2 * η)) / kappa2D η) by
    field_simp [Real.pi_ne_zero, hκ0.ne'], hlogk]; ring

private theorem hasDerivAt_onsagerKernelA {η : ℝ} (hη : 0 < η) (hkp : kappaPrime2D η ≠ 0) :
    HasDerivAt onsagerKernelA ((2 / π) * Real.coth (2 * η) ^ 2 * onsagerKernelB η) η := by
  have h2η : 2 * η ≠ 0 := by linarith
  have hs : Real.sinh (2 * η) ≠ 0 := Real.sinh_ne_zero.mpr h2η
  have hc : Real.cosh (2 * η) ≠ 0 := (Real.cosh_pos _).ne'
  have hκne : kappa2D η ≠ 0 := (kappa2D_pos_of_pos hη).ne'
  have hκsq : kappa2D η ^ 2 < 1 := (kappa2D_sq_lt_one_iff η).mpr hkp
  have h2 : HasDerivAt (fun x ↦ 2 * x) 2 η := by simpa using (hasDerivAt_id η).const_mul (2 : ℝ)
  have hdcoth : HasDerivAt (fun x ↦ Real.coth (2 * x)) (-2 / Real.sinh (2 * η) ^ 2) η :=
    (hasDerivAt_comp η h2 (Real.hasDerivAt_coth h2η)).congr_deriv (by ring)
  have hdK := hasDerivAt_comp η (hasDerivAt_kappa2D η) (hasDerivAt_legendreK_paper hκne hκsq)
  have hdkpK := (hasDerivAt_kappaPrime2D η).mul hdK
  have hdin : HasDerivAt
      (fun x ↦ 1 + (2 / π) * kappaPrime2D x * TauCeti.Real.legendreK (kappa2D x)) _ η :=
    ((hdkpK.const_mul (2 / π)).const_add 1).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
  rw [funext onsagerKernelA_def]
  refine (hdcoth.mul hdin).congr_deriv ?_
  have h1k : 1 - kappa2D η ^ 2 = kappaPrime2D η ^ 2 := by
    linarith [kappa2D_sq_add_kappaPrime2D_sq η]
  rw [onsagerKernelB_def, h1k]
  have hsub_kp : 1 - kappaPrime2D η = 2 / Real.cosh (2 * η) ^ 2 := by
    calc 1 - kappaPrime2D η = 2 * (1 - Real.tanh (2 * η) ^ 2) := by rw [kappaPrime2D_def]; ring
      _ = 2 / Real.cosh (2 * η) ^ 2 := by rw [Real.one_sub_tanh_sq]; ring
  have hcoth_sh : 1 / Real.sinh (2 * η) ^ 2 = Real.coth (2 * η) ^ 2 / Real.cosh (2 * η) ^ 2 := by
    rw [Real.coth_def]; field_simp [hs, hc]
  have hk_coth : 4 / (kappa2D η * Real.cosh (2 * η)) = 2 * Real.coth (2 * η) := by
    rw [kappa2D_def, Real.coth_def]; field_simp [hs, hc]; ring
  have hterm2 : (4 * kappa2D η / Real.cosh (2 * η) * TauCeti.Real.legendreK (kappa2D η) +
      kappaPrime2D η *
        ((TauCeti.Real.legendreEc (kappa2D η) / kappaPrime2D η ^ 2 -
            TauCeti.Real.legendreK (kappa2D η)) / kappa2D η *
          (-4 * kappaPrime2D η / Real.cosh (2 * η)))) =
      (4 / (kappa2D η * Real.cosh (2 * η))) *
        (TauCeti.Real.legendreK (kappa2D η) - TauCeti.Real.legendreEc (kappa2D η)) := by
    have hsum : kappa2D η ^ 2 = 1 - kappaPrime2D η ^ 2 := h1k ▸ by ring
    field_simp [hc, hκne, hkp, pow_ne_zero 2 hkp]
    rw [hsum]; ring
  rw [hterm2, hk_coth, hsub_kp,
    show -2 / Real.sinh (2 * η) ^ 2 = -2 * (1 / Real.sinh (2 * η) ^ 2) by ring, hcoth_sh]
  field_simp [hc, Real.pi_ne_zero]; ring

/-- Derivative of `betaFreeEnergy2DApprox` with respect to the external field $H$:
$\partial_H (\beta F_a) = -4 \beta \mathcal{M}_a(\beta, J, H)$. -/
theorem hasDerivAt_betaFreeEnergy2DApprox_field {β J H : ℝ}
    (hβ : 0 < β) (hJ : 0 < J) (hkp : kappaPrime2D (eta2D β J H) ≠ 0) :
    HasDerivAt (fun h ↦ betaFreeEnergy2DApprox β J h) (-4 * β * mag2DApprox β J H) H := by
  have hd_eta := hasDerivAt_comp H (hasDerivAt_eta2D_field β J H)
    (hasDerivAt_betaFreeEnergy2DApprox_eta (eta2D_pos hβ hJ H) hkp)
  have hlin : HasDerivAt (fun h ↦ 2 * β * h) (2 * β) H := by
    simpa using (hasDerivAt_id H).const_mul (2 * β)
  have hd_cosh := hasDerivAt_comp H hlin (Real.hasDerivAt_log_cosh _)
  rw [funext fun h ↦ betaFreeEnergy2DApprox_eq_etaPart_sub_log_cosh β J h]
  exact (hd_eta.sub hd_cosh).congr_deriv (by rw [mag2DApprox_def, detaDH_def]; ring)

/-- Derivative of `freeEnergy2DApprox` with respect to the external field $H$:
$\partial_H F_a = -4 \mathcal{M}_a$, so $\mathcal{M}_a = \frac{1}{4}(-\partial_H F_a)$. -/
theorem hasDerivAt_freeEnergy2DApprox_field {β J H : ℝ}
    (hβ : 0 < β) (hJ : 0 < J) (hkp : kappaPrime2D (eta2D β J H) ≠ 0) :
    HasDerivAt (fun h ↦ freeEnergy2DApprox β J h) (-4 * mag2DApprox β J H) H := by
  rw [funext fun h ↦ freeEnergy2DApprox_def β J h]
  exact ((hasDerivAt_betaFreeEnergy2DApprox_field hβ hJ hkp).div_const β).congr_deriv
    (by field_simp [hβ.ne'])

/-- Derivative of `mag2DApprox` with respect to the external field $H$:
$\partial_H \mathcal{M}_a = \chi_a$. -/
theorem hasDerivAt_mag2DApprox_field {β J H : ℝ}
    (hβ : 0 < β) (hJ : 0 < J) (hkp : kappaPrime2D (eta2D β J H) ≠ 0) :
    HasDerivAt (fun h ↦ mag2DApprox β J h) (susc2DApprox β J H) H := by
  have hlin : HasDerivAt (fun h ↦ 2 * β * h) (2 * β) H := by
    simpa using (hasDerivAt_id H).const_mul (2 * β)
  have hdtanh : HasDerivAt (fun h ↦ (1 / 2 : ℝ) * Real.tanh (2 * β * h))
      (β / Real.cosh (2 * β * H) ^ 2) H :=
    ((hasDerivAt_comp H hlin (Real.hasDerivAt_tanh _)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hdA := ((hasDerivAt_comp H (hasDerivAt_eta2D_field β J H)
    (hasDerivAt_onsagerKernelA (eta2D_pos hβ hJ H) hkp)).const_mul (1 / 2 : ℝ)).const_add 1
  have heq : (fun h ↦ mag2DApprox β J h) =
      fun h ↦ ((1 / 2 : ℝ) * Real.tanh (2 * β * h)) *
        (1 + (1 / 2 : ℝ) * onsagerKernelA (eta2D β J h)) := by
    funext h; simp only [mag2DApprox_def, onsagerKernelA_def]; ring
  rw [heq]
  refine (hdtanh.mul hdA).congr_deriv ?_
  simp only [susc2DApprox_def, onsagerKernelA_def, onsagerKernelB_def, detaDH_def, mul_assoc]; ring

/-- Second field derivative of `freeEnergy2DApprox` corrected by $1/4$:
$-\frac{1}{4}\frac{\partial^2 F_a}{\partial H^2} = \chi_a(\beta, J, H)$. -/
theorem hasDerivAt_hasDerivAt_freeEnergy2DApprox_field {β J H : ℝ}
    (hβ : 0 < β) (hJ : 0 < J) (hkp : kappaPrime2D (eta2D β J H) ≠ 0) :
    -(1 / 4) * deriv (deriv (fun h ↦ freeEnergy2DApprox β J h)) H = susc2DApprox β J H := by
  have hcont : Continuous fun h : ℝ ↦ kappaPrime2D (eta2D β J h) :=
    continuous_kappaPrime2D.comp (continuous_eta2D_field β J)
  have hev_deriv : deriv (fun h ↦ freeEnergy2DApprox β J h) =ᶠ[𝓝 H]
      fun h ↦ -4 * mag2DApprox β J h :=
    (hcont.continuousAt.eventually_ne hkp).mono fun _ hh ↦
      (hasDerivAt_freeEnergy2DApprox_field hβ hJ hh).deriv
  have hd2 : HasDerivAt (deriv (fun h ↦ freeEnergy2DApprox β J h)) (-4 * susc2DApprox β J H) H :=
    ((hasDerivAt_mag2DApprox_field hβ hJ hkp).const_mul (-4)).congr_of_eventuallyEq hev_deriv
  rw [hd2.deriv]; ring

/-- Derivative of `betaFreeEnergy2DApprox` with respect to $\beta$:
$\partial_\beta (\beta F_a) = U_a(\beta, J, H) - 3 H \mathcal{M}_a(\beta, J, H)$, so correcting the
raw field term $4 H \mathcal{M}_a$ by $1/4$ gives $U_a(\beta, J, H)$. -/
theorem hasDerivAt_betaFreeEnergy2DApprox_beta {β J H : ℝ}
    (hβ : 0 < β) (hJ : 0 < J) (hkp : kappaPrime2D (eta2D β J H) ≠ 0) :
    HasDerivAt (fun b ↦ betaFreeEnergy2DApprox b J H)
      (internalEnergy2DApprox β J H - 3 * H * mag2DApprox β J H) β := by
  have hd_eta := hasDerivAt_comp β (hasDerivAt_eta2D_beta β J H)
    (hasDerivAt_betaFreeEnergy2DApprox_eta (eta2D_pos hβ hJ H) hkp)
  have hlin : HasDerivAt (fun b ↦ 2 * b * H) (2 * H) β := by
    simpa [mul_assoc] using ((hasDerivAt_id β).const_mul 2).mul_const H
  have hd_cosh := hasDerivAt_comp β hlin (Real.hasDerivAt_log_cosh _)
  rw [funext fun b ↦ betaFreeEnergy2DApprox_eq_etaPart_sub_log_cosh b J H]
  exact (hd_eta.sub hd_cosh).congr_deriv
    (by rw [internalEnergy2DApprox_def, mag2DApprox_def, detaDBeta_def]; ring)

/-- Derivative of `internalEnergy2DApprox` with respect to $\beta$:
$\partial_\beta U_a = -C_a(\beta, J, H) / \beta^2$, i.e. $C_a = -\beta^2 \partial_\beta U_a$. -/
theorem hasDerivAt_internalEnergy2DApprox_beta {β J H : ℝ}
    (hβ : 0 < β) (hJ : 0 < J) (hkp : kappaPrime2D (eta2D β J H) ≠ 0) :
    HasDerivAt (fun b ↦ internalEnergy2DApprox b J H) (-specHeat2DApprox β J H / β ^ 2) β := by
  have hdA := hasDerivAt_comp β (hasDerivAt_eta2D_beta β J H)
    (hasDerivAt_onsagerKernelA (eta2D_pos hβ hJ H) hkp)
  have hlin : HasDerivAt (fun b ↦ 2 * b * H) (2 * H) β := by
    simpa [mul_assoc] using ((hasDerivAt_id β).const_mul 2).mul_const H
  have hdtanh : HasDerivAt (fun b ↦ (1 / 2 : ℝ) * Real.tanh (2 * b * H))
      (H / Real.cosh (2 * β * H) ^ 2) β :=
    ((hasDerivAt_comp β hlin (Real.hasDerivAt_tanh _)).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hdM : HasDerivAt (fun b ↦ mag2DApprox b J H)
      ((H / Real.cosh (2 * β * H) ^ 2) * (1 + (1 / 2 : ℝ) * onsagerKernelA (eta2D β J H)) +
        ((1 / 2 : ℝ) * Real.tanh (2 * β * H)) *
          ((1 / 2 : ℝ) * ((2 / π) * Real.coth (2 * eta2D β J H) ^ 2 *
            onsagerKernelB (eta2D β J H) * detaDBeta β J H))) β := by
    have heqM : (fun b ↦ mag2DApprox b J H) =
        fun b ↦ ((1 / 2 : ℝ) * Real.tanh (2 * b * H)) *
          (1 + (1 / 2 : ℝ) * onsagerKernelA (eta2D b J H)) := by
      funext b; simp only [mag2DApprox_def, onsagerKernelA_def]; ring
    rw [heqM]; exact hdtanh.mul ((hdA.const_mul (1 / 2 : ℝ)).const_add 1)
  have heqU : (fun b ↦ internalEnergy2DApprox b J H) =
      fun b ↦ -J * onsagerKernelA (eta2D b J H) - H * mag2DApprox b J H := by
    funext b; simp only [internalEnergy2DApprox_def, onsagerKernelA_def]; ring
  rw [heqU]
  refine ((hdA.const_mul (-J)).sub (hdM.const_mul H)).congr_deriv ?_
  simp only [specHeat2DApprox_def, detaDBeta_def, onsagerKernelA_def, onsagerKernelB_def,
    mul_assoc]
  field_simp [hβ.ne']; ring

/-! ### Zero-field ($H = 0$) reductions and exact Onsager energy & specific heat -/

/-- Approximate zero-field magnetic susceptibility
$\chi_a^{H=0}(\beta, J) = \beta\left\{1 +
\frac{1}{2}\coth(2\beta J)\left[1 + \frac{2}{\pi}\kappa'(\beta J)K(\kappa(\beta J))\right]
\right\}$. -/
noncomputable def susc2DApproxZeroField (β J : ℝ) : ℝ :=
  β * (1 + (1 / 2) * Real.coth (2 * β * J) *
    (1 + (2 / π) * kappaPrime2D (β * J) * TauCeti.Real.legendreK (kappa2D (β * J))))

/-- Definitional unfolding of `susc2DApproxZeroField`. -/
theorem susc2DApproxZeroField_def (β J : ℝ) :
    susc2DApproxZeroField β J =
      β * (1 + (1 / 2) * Real.coth (2 * β * J) *
        (1 + (2 / π) * kappaPrime2D (β * J) * TauCeti.Real.legendreK (kappa2D (β * J)))) := rfl

/-- Onsager's exact zero-field internal energy per spin for the isotropic 2D Ising model:
$U_{H=0}(\beta, J) = -J\coth(2\beta J)\left[1 +
\frac{2}{\pi}\kappa'(\beta J)K(\kappa(\beta J))\right]$. -/
noncomputable def exactOnsagerEnergy2D (β J : ℝ) : ℝ :=
  -J * Real.coth (2 * β * J) *
    (1 + (2 / π) * kappaPrime2D (β * J) * TauCeti.Real.legendreK (kappa2D (β * J)))

/-- Definitional unfolding of `exactOnsagerEnergy2D`. -/
theorem exactOnsagerEnergy2D_def (β J : ℝ) :
    exactOnsagerEnergy2D β J =
      -J * Real.coth (2 * β * J) *
        (1 + (2 / π) * kappaPrime2D (β * J) * TauCeti.Real.legendreK (kappa2D (β * J))) := rfl

/-- Onsager's exact zero-field specific heat per spin for the isotropic 2D Ising model. -/
noncomputable def exactOnsagerSpecHeat2D (β J : ℝ) : ℝ :=
  let κ := kappa2D (β * J)
  let κ' := kappaPrime2D (β * J)
  (2 / π) * (β * J) ^ 2 * Real.coth (2 * β * J) ^ 2 *
    (2 * (TauCeti.Real.legendreK κ - TauCeti.Real.legendreEc κ) -
      (1 - κ') * (π / 2 + κ' * TauCeti.Real.legendreK κ))

/-- Definitional unfolding of `exactOnsagerSpecHeat2D`. -/
theorem exactOnsagerSpecHeat2D_def (β J : ℝ) :
    exactOnsagerSpecHeat2D β J =
      (2 / π) * (β * J) ^ 2 * Real.coth (2 * β * J) ^ 2 *
        (2 * (TauCeti.Real.legendreK (kappa2D (β * J)) -
            TauCeti.Real.legendreEc (kappa2D (β * J))) -
          (1 - kappaPrime2D (β * J)) *
            (π / 2 + kappaPrime2D (β * J) * TauCeti.Real.legendreK (kappa2D (β * J)))) := rfl

@[simp, grind =]
theorem mag2DApprox_zero_field (β J : ℝ) : mag2DApprox β J 0 = 0 := by simp [mag2DApprox_def]

@[simp, grind =]
theorem susc2DApprox_zero_field (β J : ℝ) : susc2DApprox β J 0 = susc2DApproxZeroField β J := by
  simp [susc2DApprox_def, susc2DApproxZeroField_def, mul_assoc]

@[simp, grind =]
theorem internalEnergy2DApprox_zero_field (β J : ℝ) :
    internalEnergy2DApprox β J 0 = exactOnsagerEnergy2D β J := by
  simp [internalEnergy2DApprox_def, exactOnsagerEnergy2D_def, mul_assoc]

@[simp, grind =]
theorem specHeat2DApprox_zero_field (β J : ℝ) :
    specHeat2DApprox β J 0 = exactOnsagerSpecHeat2D β J := by
  simp only [specHeat2DApprox_def, exactOnsagerSpecHeat2D_def, eta2D_zero_field,
    detaDBeta_zero_field, mul_zero, Real.tanh_zero, Real.cosh_zero, mul_assoc]; ring

end Papers.arxiv_2607_16735
