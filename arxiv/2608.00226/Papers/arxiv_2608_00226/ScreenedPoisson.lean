module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Ken Lu, "Analytical Charge Density
   Profile of Vortex Core in Weak-Coupling Superconductor", arXiv:2608.00226 (v1),
   https://arxiv.org/abs/2608.00226v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Papers.arxiv_2608_00226.ChargeDensity

/-!
# Screened Poisson Replacement Trick and Error Analysis

Formalization of the two-dimensional radially symmetric Thomas–Fermi screened Poisson equation,
the two-term replacement potential for the asymptotic vortex-core bound-state charge density,
exact cancellation of smooth background charge components, and the complex modulated-envelope
error analysis proving second-order modulus protection of the replacement approximation
$\nabla^2 \to -q^2$.

## Main declarations

* `radialLaplacian`, `radialLaplacianC`: real and complex two-dimensional radial Laplacians
  $u''(r) + r^{-1} u'(r)$.
* `totalScreenedCharge`, `bare_poisson_iff_screened_poisson`: equivalence between the bare
  Poisson equation with screened total charge $\delta n_{\mathrm{total}}$ and the screened
  Poisson equation
  $(\nabla^2 - k_{\mathrm{TF}}^2)\phi = -(4\pi e/\varepsilon)\delta n_{\mathrm{bound}}$.
* `twoTermPotential`, `survivingChargeDensity`, `totalScreenedCharge_twoTermPotential_eq`,
  `exists_abs_totalScreenedCharge_innerChargeDensity_sub_surviving_le`, `survivingFraction`,
  `survivingFraction_bounds`: exact cancellation of the smooth $1$ and $(\pi k_F r)^{-1}$
  components in the two-term replacement potential applied to `innerChargeDensityAsymp`, the
  $O((k_{\mathrm{F}} r)^{-2})$ end-to-end bound for the exact in-core density `innerChargeDensity`,
  and metallic-range bounds $[1/2, 25/34] \subset [1/2, 3/4]$ on the surviving $2 k_F$ ripple
  fraction $4 k_F^2 / (4 k_F^2 + k_{\mathrm{TF}}^2)$.
* `radialLaplacianC_sub_mul_envelope`, `radialLaplacian_sub_im_envelope`,
  `radialLaplacianC_sub_exp_div`, `replacement_criterion_bounds`: exact radial Helmholtz action
  on modulated envelopes $\Psi(r) e^{i q r}$ and $e^{i q r} / r$, together with the validity
  criteria for the ripple ($q > 0$) and smooth ($q = 0$) regimes.
* `envelopeCorrectionEps1`, `envelopeCorrectionEps2`, `firstIterEnvelopeCoeff`,
  `firstIterEnvelopeCoeff_eq_div`, `firstIterEnvelopeCoeff_solves_algebraic`,
  `norm_firstIterEnvelopeCoeff_eq`, `exists_norm_firstIterEnvelopeCoeff_ratio_sub_one_le`,
  `arg_firstIterEnvelopeCoeff_div_eq`, `exists_arg_firstIterEnvelopeCoeff_div_add_eps1_le`:
  first-iteration envelope amplitude $A(r)$ solving the radial envelope equation for a
  $e^{i q r} / r$ source, exact polar decomposition, $O(r^{-2})$ protection of $|A(r)| / |A_0|$,
  and leading-order phase shift $\arg(A / A_0) = -\varepsilon_1 + O(r^{-2})$.

## Source correspondence

* `vortex_density_arxiv.tex` (`arXiv:2608.00226v1`):
  - Section IV.A: `radialLaplacian`,
    `totalScreenedCharge`, `bare_poisson_iff_screened_poisson`.
  - Section IV.B–C:
    `twoTermPotential`, `survivingChargeDensity`, `totalScreenedCharge_twoTermPotential_eq`,
    `exists_abs_totalScreenedCharge_innerChargeDensity_sub_surviving_le`, `survivingFraction`,
    `survivingFraction_bounds`.
  - Supplemental Material Section S1:
    `radialLaplacianC`, `radialLaplacianC_sub_exp_div`, `replacement_criterion_bounds`.
  - Supplemental Material Section S3: `radialLaplacianC_sub_mul_envelope`,
    `radialLaplacian_sub_im_envelope`,
    `envelopeCorrectionEps1`, `envelopeCorrectionEps2`, `firstIterEnvelopeCoeff`,
    `firstIterEnvelopeCoeff_eq_div`, `firstIterEnvelopeCoeff_solves_algebraic`,
    `norm_firstIterEnvelopeCoeff_eq`, `exists_norm_firstIterEnvelopeCoeff_ratio_sub_one_le`,
    `arg_firstIterEnvelopeCoeff_div_eq`, `exists_arg_firstIterEnvelopeCoeff_div_add_eps1_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2608_00226

/-! ### 1. 2D Radial Laplacian and Thomas–Fermi Screened Poisson Equation -/

/-- Two-dimensional cylindrical radial Laplacian `(d²/dr² + r⁻¹ d/dr) u(r)` on real functions. -/
@[expose] def radialLaplacian (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv u) r + r⁻¹ * deriv u r

@[simp]
theorem radialLaplacian_apply (u : ℝ → ℝ) (r : ℝ) :
    radialLaplacian u r = deriv (deriv u) r + r⁻¹ * deriv u r :=
  rfl

/-- Two-dimensional cylindrical radial Laplacian `(d²/dr² + r⁻¹ d/dr) u(r)` on complex-valued
functions of a real radial coordinate. -/
@[expose] def radialLaplacianC (u : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv (deriv u) r + (r : ℂ)⁻¹ * deriv u r

@[simp]
theorem radialLaplacianC_apply (u : ℝ → ℂ) (r : ℝ) :
    radialLaplacianC u r = deriv (deriv u) r + (r : ℂ)⁻¹ * deriv u r :=
  rfl

/-- Total measured charge density deviation
`δn_total(r) = δn_bound(r) - (ε k_TF² / (4 π e)) ϕ(r)` combining the bound-state source
and the linear Thomas–Fermi screening response. -/
@[expose] def totalScreenedCharge (δnBound : ℝ → ℝ) (ε kTF e : ℝ) (ϕ : ℝ → ℝ) (r : ℝ) : ℝ :=
  δnBound r - (ε * kTF ^ 2 / (4 * Real.pi * e)) * ϕ r

@[simp]
theorem totalScreenedCharge_apply (δnBound : ℝ → ℝ) (ε kTF e : ℝ) (ϕ : ℝ → ℝ) (r : ℝ) :
    totalScreenedCharge δnBound ε kTF e ϕ r =
      δnBound r - (ε * kTF ^ 2 / (4 * Real.pi * e)) * ϕ r :=
  rfl

/-- Equivalence between the bare Poisson equation `∇² ϕ = -(4 π e / ε) δn_total` and the
Thomas–Fermi screened Poisson equation `(∇² - k_TF²) ϕ = -(4 π e / ε) δn_bound`. -/
theorem bare_poisson_iff_screened_poisson
    {δnBound ϕ : ℝ → ℝ} {ε kTF e r : ℝ} (hε : ε ≠ 0) (he : e ≠ 0) :
    radialLaplacian ϕ r = -(4 * Real.pi * e / ε) * totalScreenedCharge δnBound ε kTF e ϕ r ↔
      radialLaplacian ϕ r - kTF ^ 2 * ϕ r = -(4 * Real.pi * e / ε) * δnBound r := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [totalScreenedCharge_apply]
  constructor <;> intro h
  · have h' : radialLaplacian ϕ r = -(4 * Real.pi * e / ε) * δnBound r + kTF ^ 2 * ϕ r := by
      rw [h]; field_simp; ring
    linarith
  · calc
      radialLaplacian ϕ r = -(4 * Real.pi * e / ε) * δnBound r + kTF ^ 2 * ϕ r := by linarith
      _ = -(4 * Real.pi * e / ε) *
            (δnBound r - (ε * kTF ^ 2 / (4 * Real.pi * e)) * ϕ r) := by field_simp; ring

/-! ### 2. Two-Term Replacement Potential, Smooth Cancellation, and Surviving Ripple -/

/-- Two-term replacement potential obtained by replacing `∇²` by `0` on the smooth `1` and
`(π k_F r)⁻¹` components and by `-(2 k_F)²` on the oscillating `2 k_F` ripple. -/
@[expose] def twoTermPotential (Csq kF kTF e ε r : ℝ) : ℝ :=
  (4 * Real.pi * e * Csq / ε) *
    (1 / kTF ^ 2 -
      (1 / (Real.pi * kF * r)) * (1 / kTF ^ 2 + Real.sin (2 * kF * r) / (4 * kF ^ 2 + kTF ^ 2)))

@[simp]
theorem twoTermPotential_apply (Csq kF kTF e ε r : ℝ) :
    twoTermPotential Csq kF kTF e ε r =
      (4 * Real.pi * e * Csq / ε) *
        (1 / kTF ^ 2 -
          (1 / (Real.pi * kF * r)) *
            (1 / kTF ^ 2 + Real.sin (2 * kF * r) / (4 * kF ^ 2 + kTF ^ 2))) :=
  rfl

/-- Surviving screened charge density `-⟨C²⟩ [4 k_F² / (4 k_F² + k_TF²)] sin(2 k_F r) / (π k_F r)`
remaining after Thomas–Fermi screening cancels the smooth components identically. -/
@[expose] def survivingChargeDensity (Csq kF kTF r : ℝ) : ℝ :=
  -Csq * (4 * kF ^ 2 / (4 * kF ^ 2 + kTF ^ 2)) * (Real.sin (2 * kF * r) / (Real.pi * kF * r))

@[simp]
theorem survivingChargeDensity_apply (Csq kF kTF r : ℝ) :
    survivingChargeDensity Csq kF kTF r =
      -Csq * (4 * kF ^ 2 / (4 * kF ^ 2 + kTF ^ 2)) * (Real.sin (2 * kF * r) / (Real.pi * kF * r)) :=
  rfl

/-- Exact cancellation of the uniform and `(π k_F r)⁻¹` smooth pieces in `totalScreenedCharge`
applied to the large-`k_F r` asymptotic density `innerChargeDensityAsymp` under the two-term
replacement potential, leaving only the reduced `2 k_F` ripple. -/
theorem totalScreenedCharge_twoTermPotential_eq
    {Csq kF kTF e ε r : ℝ} (hε : ε ≠ 0) (he : e ≠ 0) (hkTF : kTF ≠ 0)
    (hkF : kF ≠ 0) (hr : r ≠ 0) :
    totalScreenedCharge (innerChargeDensityAsymp Csq kF) ε kTF e
        (twoTermPotential Csq kF kTF e ε) r =
      survivingChargeDensity Csq kF kTF r := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hdenom : 4 * kF ^ 2 + kTF ^ 2 ≠ 0 := by positivity
  simp only [totalScreenedCharge_apply, innerChargeDensityAsymp_def, twoTermPotential_apply,
    survivingChargeDensity_apply]
  field_simp
  ring

/-- End-to-end screening error bound: applying `totalScreenedCharge` directly to the exact
in-core bound-state density `innerChargeDensity` (from `ChargeDensity.lean`) with
`twoTermPotential` differs from `survivingChargeDensity` by at most `O((k_F r)⁻²)` uniformly
for `1 ≤ k_F r`. -/
theorem exists_abs_totalScreenedCharge_innerChargeDensity_sub_surviving_le
    {Csq : ℝ} (hC : 0 ≤ Csq) {ε kTF e : ℝ} (hε : ε ≠ 0) (he : e ≠ 0) (hkTF : kTF ≠ 0) :
    ∃ C ≥ 0, ∀ kF r : ℝ, 0 < kF → 1 ≤ kF * r →
      |totalScreenedCharge (innerChargeDensity Csq kF) ε kTF e
          (twoTermPotential Csq kF kTF e ε) r -
        survivingChargeDensity Csq kF kTF r| ≤ C * (kF * r) ^ (-2 : ℝ) := by
  obtain ⟨C, hC0, hbound⟩ := exists_abs_innerChargeDensity_sub_asymp_le hC
  refine ⟨C, hC0, fun kF r hkF hkr ↦ ?_⟩
  have hr : r ≠ 0 := by
    intro hr0
    rw [hr0, mul_zero] at hkr
    linarith
  have hcancel := totalScreenedCharge_twoTermPotential_eq (Csq := Csq) hε he hkTF hkF.ne' hr
  have hdiff :
      totalScreenedCharge (innerChargeDensity Csq kF) ε kTF e
          (twoTermPotential Csq kF kTF e ε) r -
        survivingChargeDensity Csq kF kTF r =
      innerChargeDensity Csq kF r - innerChargeDensityAsymp Csq kF r := by
    rw [← hcancel]
    simp only [totalScreenedCharge_apply]
    ring
  rw [hdiff]
  exact hbound kF r hkr

/-- Unscreened fraction `4 k_F² / (4 k_F² + k_TF²)` of the `2 k_F` charge ripple. -/
@[expose] def survivingFraction (kF kTF : ℝ) : ℝ :=
  4 * kF ^ 2 / (4 * kF ^ 2 + kTF ^ 2)

@[simp]
theorem survivingFraction_apply (kF kTF : ℝ) :
    survivingFraction kF kTF = 4 * kF ^ 2 / (4 * kF ^ 2 + kTF ^ 2) :=
  rfl

/-- Bounds on the surviving ripple fraction: strictly inside `(0, 1)` for all `k_F, k_TF > 0`,
and confined to `[1/2, 25/34]` (hence `[1/2, 3/4]`) across the metallic range
`1.2 ≤ k_TF / k_F ≤ 2.0`. -/
theorem survivingFraction_bounds :
    (∀ {kF kTF : ℝ}, 0 < kF → 0 < kTF →
      0 < survivingFraction kF kTF ∧ survivingFraction kF kTF < 1) ∧
    (∀ {kF kTF : ℝ}, 0 < kF → 1.2 * kF ≤ kTF → kTF ≤ 2.0 * kF →
      1 / 2 ≤ survivingFraction kF kTF ∧ survivingFraction kF kTF ≤ 25 / 34) := by
  refine ⟨fun {kF kTF} hkF hkTF ↦ ?_, fun {kF kTF} hkF hlo hhi ↦ ?_⟩
  · simp only [survivingFraction_apply]
    have hnum : 0 < 4 * kF ^ 2 := by positivity
    have hkTF2 : 0 < kTF ^ 2 := by positivity
    have hden : 0 < 4 * kF ^ 2 + kTF ^ 2 := by linarith
    exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (by linarith)⟩
  · simp only [survivingFraction_apply]
    have hkF2 : 0 < kF ^ 2 := by positivity
    have hden : 0 < 4 * kF ^ 2 + kTF ^ 2 := by positivity
    have hkTF_nonneg : 0 ≤ kTF := by linarith
    have hsq_lo : (1.2 * kF) ^ 2 ≤ kTF ^ 2 := by nlinarith
    have hsq_hi : kTF ^ 2 ≤ (2.0 * kF) ^ 2 := by nlinarith
    rw [le_div_iff₀ hden, div_le_iff₀ hden]
    exact ⟨by nlinarith, by nlinarith⟩

/-! ### 3. Exact Radial Helmholtz Action on Modulated Envelopes and `e^{i q r} / r` -/

private lemma hasDerivAt_ofReal_id (r : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 r := by
  simpa [Function.comp_def] using (hasDerivAt_id r).ofReal_comp

private lemma hasDerivAt_cexp_I_mul (q r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (s : ℂ)))
      (Complex.exp (Complex.I * (q : ℂ) * (r : ℂ)) * (Complex.I * (q : ℂ))) r := by
  have h2 : HasDerivAt (fun s : ℝ ↦ Complex.I * (q : ℂ) * (s : ℂ)) (Complex.I * (q : ℂ)) r := by
    simpa using (hasDerivAt_ofReal_id r).const_mul (Complex.I * (q : ℂ))
  simpa using h2.cexp

private lemma hasDerivAt_envelope_mul
    {Ψ : ℝ → ℂ} {Ψ' : ℂ} {q r : ℝ} (hΨ : HasDerivAt Ψ Ψ' r) :
    HasDerivAt (fun s : ℝ ↦ Ψ s * Complex.exp (Complex.I * (q : ℂ) * (s : ℂ)))
      ((Ψ' + Complex.I * (q : ℂ) * Ψ r) * Complex.exp (Complex.I * (q : ℂ) * (r : ℂ))) r := by
  convert hΨ.mul (hasDerivAt_cexp_I_mul q r) using 1; ring

/-- Exact action of the complex 2D radial Helmholtz operator `∇_rad² - k_TF²` on a modulated
wave `Ψ(r) e^{i q r}` with twice-differentiable complex envelope `Ψ`. -/
theorem radialLaplacianC_sub_mul_envelope
    {Ψ : ℝ → ℂ} {q kTF r : ℝ} (hr : r ≠ 0)
    (hΨ : ∀ᶠ s in nhds r, DifferentiableAt ℝ Ψ s)
    (hΨ' : DifferentiableAt ℝ (deriv Ψ) r) :
    radialLaplacianC (fun s : ℝ ↦ Ψ s * Complex.exp (Complex.I * (q : ℂ) * (s : ℂ))) r -
        (kTF : ℂ) ^ 2 * (Ψ r * Complex.exp (Complex.I * (q : ℂ) * (r : ℂ))) =
      Complex.exp (Complex.I * (q : ℂ) * (r : ℂ)) *
        (deriv (deriv Ψ) r + (2 * Complex.I * (q : ℂ) + (r : ℂ)⁻¹) * deriv Ψ r -
          (((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2 - Complex.I * (q : ℂ) / (r : ℂ)) * Ψ r)) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hd1_ev :
      deriv (fun s : ℝ ↦ Ψ s * Complex.exp (Complex.I * (q : ℂ) * (s : ℂ))) =ᶠ[nhds r]
        fun s : ℝ ↦
          (deriv Ψ s + Complex.I * (q : ℂ) * Ψ s) *
            Complex.exp (Complex.I * (q : ℂ) * (s : ℂ)) := by
    filter_upwards [hΨ] with s hs; exact (hasDerivAt_envelope_mul hs.hasDerivAt).deriv
  have hcomb :
      HasDerivAt (fun s : ℝ ↦ deriv Ψ s + Complex.I * (q : ℂ) * Ψ s)
        (deriv (deriv Ψ) r + Complex.I * (q : ℂ) * deriv Ψ r) r :=
    hΨ'.hasDerivAt.add (hΨ.self_of_nhds.hasDerivAt.const_mul (Complex.I * (q : ℂ)))
  have hd2_at :
      deriv (deriv (fun s : ℝ ↦ Ψ s * Complex.exp (Complex.I * (q : ℂ) * (s : ℂ)))) r =
        ((deriv (deriv Ψ) r + Complex.I * (q : ℂ) * deriv Ψ r) +
          Complex.I * (q : ℂ) * (deriv Ψ r + Complex.I * (q : ℂ) * Ψ r)) *
          Complex.exp (Complex.I * (q : ℂ) * (r : ℂ)) := by
    rw [hd1_ev.deriv_eq]; exact (hasDerivAt_envelope_mul hcomb).deriv
  rw [radialLaplacianC_apply, hd1_ev.self_of_nhds, hd2_at]
  field_simp; ring_nf; simp only [Complex.I_sq]; ring

private lemma radialLaplacian_im_sub_eq
    {g : ℝ → ℂ} {kTF r : ℝ}
    (hg : ∀ᶠ s in nhds r, DifferentiableAt ℝ g s)
    (hg' : DifferentiableAt ℝ (deriv g) r) :
    radialLaplacian (fun s : ℝ ↦ (g s).im) r - kTF ^ 2 * (g r).im =
      (radialLaplacianC g r - (kTF : ℂ) ^ 2 * g r).im := by
  have hd1_ev : deriv (fun s : ℝ ↦ (g s).im) =ᶠ[nhds r] fun s : ℝ ↦ (deriv g s).im := by
    filter_upwards [hg] with s hs
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt).deriv
  have hd1_at : deriv (fun s : ℝ ↦ (g s).im) r = (deriv g r).im := hd1_ev.self_of_nhds
  have hd2_at : deriv (deriv (fun s : ℝ ↦ (g s).im)) r = (deriv (deriv g) r).im := by
    rw [hd1_ev.deriv_eq]
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hg'.hasDerivAt).deriv
  simp only [radialLaplacian_apply, radialLaplacianC_apply, hd1_at, hd2_at]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.sub_im, Complex.add_im,
    Complex.im_ofReal_mul, Complex.im_ofReal_mul]

/-- Imaginary-part envelope identity for `ϕ(r) = Im[Ψ(r) e^{i q r}]`, reproducing Eq. (S14)
of Supplemental Material Section S3. -/
theorem radialLaplacian_sub_im_envelope
    {Ψ : ℝ → ℂ} {q kTF r : ℝ} (hr : r ≠ 0)
    (hΨ : ∀ᶠ s in nhds r, DifferentiableAt ℝ Ψ s)
    (hΨ' : DifferentiableAt ℝ (deriv Ψ) r) :
    radialLaplacian (fun s : ℝ ↦ (Ψ s * Complex.exp (Complex.I * (q : ℂ) * (s : ℂ))).im) r -
        kTF ^ 2 * (Ψ r * Complex.exp (Complex.I * (q : ℂ) * (r : ℂ))).im =
      (Complex.exp (Complex.I * (q : ℂ) * (r : ℂ)) *
        (deriv (deriv Ψ) r + (2 * Complex.I * (q : ℂ) + (r : ℂ)⁻¹) * deriv Ψ r -
          (((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2 - Complex.I * (q : ℂ) / (r : ℂ)) * Ψ r))).im := by
  have hg : ∀ᶠ s in nhds r,
      DifferentiableAt ℝ
        (fun t : ℝ ↦ Ψ t * Complex.exp (Complex.I * (q : ℂ) * (t : ℂ))) s := by
    filter_upwards [hΨ] with s hs
    exact (hasDerivAt_envelope_mul hs.hasDerivAt).differentiableAt
  have hd1_ev :
      deriv (fun t : ℝ ↦ Ψ t * Complex.exp (Complex.I * (q : ℂ) * (t : ℂ))) =ᶠ[nhds r]
        fun s : ℝ ↦
          (deriv Ψ s + Complex.I * (q : ℂ) * Ψ s) *
            Complex.exp (Complex.I * (q : ℂ) * (s : ℂ)) := by
    filter_upwards [hΨ] with s hs
    exact (hasDerivAt_envelope_mul hs.hasDerivAt).deriv
  have hg' : DifferentiableAt ℝ
      (deriv (fun t : ℝ ↦ Ψ t * Complex.exp (Complex.I * (q : ℂ) * (t : ℂ)))) r := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hd1_ev
    have hcomb :
        HasDerivAt (fun s : ℝ ↦ deriv Ψ s + Complex.I * (q : ℂ) * Ψ s)
          (deriv (deriv Ψ) r + Complex.I * (q : ℂ) * deriv Ψ r) r :=
      hΨ'.hasDerivAt.add (hΨ.self_of_nhds.hasDerivAt.const_mul (Complex.I * (q : ℂ)))
    exact (hasDerivAt_envelope_mul hcomb).differentiableAt
  rw [radialLaplacian_im_sub_eq hg hg', radialLaplacianC_sub_mul_envelope hr hΨ hΨ']

private lemma hasDerivAt_ofReal_inv {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ)⁻¹) (-((s : ℂ) ^ 2)⁻¹) s := by
  convert (hasDerivAt_ofReal_id s).inv (Complex.ofReal_ne_zero.mpr hs) using 1
  ring

private lemma hasDerivAt_neg_ofReal_sq_inv {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -((t : ℂ) ^ 2)⁻¹) (2 * ((s : ℂ) ^ 3)⁻¹) s := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (s : ℂ)) s := by
    have hm := (hasDerivAt_ofReal_id s).mul (hasDerivAt_ofReal_id s)
    simp_rw [← sq] at hm; convert hm using 1; ring
  convert (h2.inv (pow_ne_zero 2 hsC)).neg using 1; field_simp

/-- Exact action of `∇_rad² - k_TF²` on `e^{i q r} / r`, exhibiting the discarded curvature
terms `i q / r - 1 / r²` in Eq. (S11) of Supplemental Material Section S1. -/
theorem radialLaplacianC_sub_exp_div {q kTF r : ℝ} (hr : r ≠ 0) :
    radialLaplacianC (fun s : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (s : ℂ)) / (s : ℂ)) r -
        (kTF : ℂ) ^ 2 * (Complex.exp (Complex.I * (q : ℂ) * (r : ℂ)) / (r : ℂ)) =
      -(((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2 + Complex.I * (q : ℂ) / (r : ℂ) - ((r : ℂ) ^ 2)⁻¹) *
        (Complex.exp (Complex.I * (q : ℂ) * (r : ℂ)) / (r : ℂ))) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hfn :
      (fun s : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (s : ℂ)) / (s : ℂ)) =
        fun s : ℝ ↦ (s : ℂ)⁻¹ * Complex.exp (Complex.I * (q : ℂ) * (s : ℂ)) := by
    ext s; rw [div_eq_inv_mul, mul_comm]
  have hΨ_ev : ∀ᶠ s in nhds r, DifferentiableAt ℝ (fun t : ℝ ↦ (t : ℂ)⁻¹) s := by
    filter_upwards [eventually_ne_nhds hr] with s hs
    exact (hasDerivAt_ofReal_inv hs).differentiableAt
  have hd1_ev : deriv (fun t : ℝ ↦ (t : ℂ)⁻¹) =ᶠ[nhds r] fun s : ℝ ↦ -((s : ℂ) ^ 2)⁻¹ := by
    filter_upwards [eventually_ne_nhds hr] with s hs
    exact (hasDerivAt_ofReal_inv hs).deriv
  have hΨ' : DifferentiableAt ℝ (deriv (fun t : ℝ ↦ (t : ℂ)⁻¹)) r :=
    DifferentiableAt.congr_of_eventuallyEq (hasDerivAt_neg_ofReal_sq_inv hr).differentiableAt hd1_ev
  have hd1_r : deriv (fun t : ℝ ↦ (t : ℂ)⁻¹) r = -((r : ℂ) ^ 2)⁻¹ :=
    (hasDerivAt_ofReal_inv hr).deriv
  have hd2_r : deriv (deriv (fun t : ℝ ↦ (t : ℂ)⁻¹)) r = 2 * ((r : ℂ) ^ 3)⁻¹ := by
    rw [hd1_ev.deriv_eq]; exact (hasDerivAt_neg_ofReal_sq_inv hr).deriv
  have hterm : Complex.exp (Complex.I * (q : ℂ) * (r : ℂ)) / (r : ℂ) =
      (r : ℂ)⁻¹ * Complex.exp (Complex.I * (q : ℂ) * (r : ℂ)) := by rw [div_eq_inv_mul, mul_comm]
  rw [hfn, hterm, radialLaplacianC_sub_mul_envelope hr hΨ_ev hΨ', hd1_r, hd2_r]
  field_simp; ring

/-- Validity criterion for the replacement approximation (Eq.):
for `0 ≤ q`, `0 < r`, and `0 < ε`, the discarded radial curvature satisfies
`‖i q / r - r⁻²‖ ≤ q / r + 1 / r²`, simplifies to `1 / r²` when `q = 0`, and satisfies
`‖i q / r - r⁻²‖ ≤ ε (q² + k_TF²)` both in the ripple regime (`0 < q`, `1 ≤ q r`,
`2 / ε ≤ q r`) and in the smooth regime (`q = 0`, `1 / ε ≤ (k_TF r)²`). -/
theorem replacement_criterion_bounds {q kTF r ε : ℝ}
    (hq : 0 ≤ q) (hr : 0 < r) (hε : 0 < ε) :
    ‖Complex.I * (q : ℂ) / (r : ℂ) - ((r : ℂ) ^ 2)⁻¹‖ ≤ q / r + 1 / r ^ 2 ∧
    (q = 0 → ‖Complex.I * (q : ℂ) / (r : ℂ) - ((r : ℂ) ^ 2)⁻¹‖ = 1 / r ^ 2) ∧
    (0 < q → 1 ≤ q * r → 2 / ε ≤ q * r →
      ‖Complex.I * (q : ℂ) / (r : ℂ) - ((r : ℂ) ^ 2)⁻¹‖ ≤ ε * (q ^ 2 + kTF ^ 2)) ∧
    (q = 0 → 1 / ε ≤ (kTF * r) ^ 2 →
      ‖Complex.I * (q : ℂ) / (r : ℂ) - ((r : ℂ) ^ 2)⁻¹‖ ≤ ε * (q ^ 2 + kTF ^ 2)) := by
  have h1 : ‖Complex.I * (q : ℂ) / (r : ℂ)‖ = q / r := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hq, Real.norm_of_nonneg hr.le]
  have h2 : ‖((r : ℂ) ^ 2)⁻¹‖ = 1 / r ^ 2 := by
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le, one_div]
  have htri : ‖Complex.I * (q : ℂ) / (r : ℂ) - ((r : ℂ) ^ 2)⁻¹‖ ≤ q / r + 1 / r ^ 2 :=
    (norm_sub_le _ _).trans (by rw [h1, h2])
  refine ⟨htri, ?_, ?_, ?_⟩
  · intro hq0
    subst hq0
    simp only [Complex.ofReal_zero, mul_zero, zero_div, zero_sub, norm_neg]
    exact h2
  · intro hqpos hqr1 hqr2
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    have hinv_le : 1 / r ^ 2 ≤ q / r := by
      rw [div_le_div_iff₀ hr2 hr]
      nlinarith
    have h2qr : 2 * (q / r) ≤ ε * q ^ 2 := by
      have hmul : 2 ≤ ε * (q * r) := (div_le_iff₀' hε).mp hqr2
      rw [mul_div_assoc', div_le_iff₀ hr]
      calc
        2 * q ≤ (ε * (q * r)) * q := mul_le_mul_of_nonneg_right hmul hq
        _ = ε * q ^ 2 * r := by ring
    have hq2_le : ε * q ^ 2 ≤ ε * (q ^ 2 + kTF ^ 2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg kTF)) hε.le
    linarith
  · intro hq0 hkTFr
    subst hq0
    have hnorm : ‖Complex.I * ((0 : ℝ) : ℂ) / (r : ℂ) - ((r : ℂ) ^ 2)⁻¹‖ = 1 / r ^ 2 := by
      simp only [Complex.ofReal_zero, mul_zero, zero_div, zero_sub, norm_neg]
      exact h2
    rw [hnorm, zero_pow two_ne_zero, zero_add]
    have hkTFr2 : (kTF * r) ^ 2 = kTF ^ 2 * r ^ 2 := by ring
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    rw [div_le_iff₀ hr2]
    have hmul : 1 ≤ ε * (kTF * r) ^ 2 := (div_le_iff₀' hε).mp (by simpa [one_div] using hkTFr)
    calc
      (1 : ℝ) ≤ ε * (kTF * r) ^ 2 := hmul
      _ = ε * kTF ^ 2 * r ^ 2 := by rw [hkTFr2]; ring

/-! ### 4. Error Analysis of the Replacement Trick -/

/-- First-order dimensionless phase-correction parameter `ε₁(r) = q / [(q² + k_TF²) r]`. -/
@[expose] def envelopeCorrectionEps1 (q kTF r : ℝ) : ℝ :=
  q / ((q ^ 2 + kTF ^ 2) * r)

@[simp]
theorem envelopeCorrectionEps1_apply (q kTF r : ℝ) :
    envelopeCorrectionEps1 q kTF r = q / ((q ^ 2 + kTF ^ 2) * r) :=
  rfl

/-- Second-order dimensionless curvature-correction parameter
`ε₂(r) = 1 / [(q² + k_TF²) r²]`. -/
@[expose] def envelopeCorrectionEps2 (q kTF r : ℝ) : ℝ :=
  1 / ((q ^ 2 + kTF ^ 2) * r ^ 2)

@[simp]
theorem envelopeCorrectionEps2_apply (q kTF r : ℝ) :
    envelopeCorrectionEps2 q kTF r = 1 / ((q ^ 2 + kTF ^ 2) * r ^ 2) :=
  rfl

/-- First-iteration envelope amplitude `A(r) = a / [(q² + k_TF²) + i q / r - 1 / r²]` for an
oscillating source `Im[a e^{i q r} / r]` (Eq. (S17)). -/
@[expose] def firstIterEnvelopeCoeff (a q kTF r : ℂ) : ℂ :=
  a / (((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2) + Complex.I * (q : ℂ) / (r : ℂ) - ((r : ℂ) ^ 2)⁻¹)

@[simp]
theorem firstIterEnvelopeCoeff_apply (a q kTF r : ℂ) :
    firstIterEnvelopeCoeff a q kTF r =
      a / (((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2) + Complex.I * (q : ℂ) / (r : ℂ) - ((r : ℂ) ^ 2)⁻¹) :=
  rfl

/-- Normalized form `A(r) = A₀ / (1 + i ε₁ - ε₂)` with `A₀ = a / (q² + k_TF²)` (Eq. (S17)). -/
theorem firstIterEnvelopeCoeff_eq_div
    {a : ℂ} {q kTF r : ℝ} (hqk : q ^ 2 + kTF ^ 2 ≠ 0) (hr : r ≠ 0) :
    firstIterEnvelopeCoeff a q kTF r =
      (a / ((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2)) /
        (1 + Complex.I * (envelopeCorrectionEps1 q kTF r : ℂ) -
          (envelopeCorrectionEps2 q kTF r : ℂ)) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hqkC : (q : ℂ) ^ 2 + (kTF : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hqk
  simp only [firstIterEnvelopeCoeff_apply, envelopeCorrectionEps1_apply,
    envelopeCorrectionEps2_apply, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_one]
  field_simp

/-- The constant-coefficient trial envelope `Ψ(s) = A(r) / s` solves the exact radial envelope
equation (Eq. (S15)) with source `-a / r` at `r` whenever the denominator of `A(r)` is nonzero. -/
theorem firstIterEnvelopeCoeff_solves_algebraic
    {a : ℂ} {q kTF r : ℝ} (hr : r ≠ 0)
    (hdenom :
      ((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2) + Complex.I * (q : ℂ) / (r : ℂ) - ((r : ℂ) ^ 2)⁻¹ ≠ 0) :
    let A := firstIterEnvelopeCoeff a q kTF r
    let Ψ : ℝ → ℂ := fun s ↦ A / (s : ℂ)
    deriv (deriv Ψ) r + (2 * Complex.I * (q : ℂ) + (r : ℂ)⁻¹) * deriv Ψ r -
      (((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2 - Complex.I * (q : ℂ) / (r : ℂ)) * Ψ r) = -a / (r : ℂ) := by
  intro A Ψ
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hΨ_eq : Ψ = fun s : ℝ ↦ A * (s : ℂ)⁻¹ := by ext s; exact div_eq_mul_inv A (s : ℂ)
  have hd1_ev : deriv Ψ =ᶠ[nhds r] fun s : ℝ ↦ A * -((s : ℂ) ^ 2)⁻¹ := by
    rw [hΨ_eq]
    filter_upwards [eventually_ne_nhds hr] with s hs
    exact ((hasDerivAt_ofReal_inv hs).const_mul A).deriv
  have hd1_r : deriv Ψ r = A * -((r : ℂ) ^ 2)⁻¹ := hd1_ev.self_of_nhds
  have hd2_r : deriv (deriv Ψ) r = A * (2 * ((r : ℂ) ^ 3)⁻¹) := by
    rw [hd1_ev.deriv_eq]; exact ((hasDerivAt_neg_ofReal_sq_inv hr).const_mul A).deriv
  have hΨ_r : Ψ r = A / (r : ℂ) := rfl
  rw [hd1_r, hd2_r, hΨ_r]
  dsimp only [A, firstIterEnvelopeCoeff]
  set D : ℂ :=
    ((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2) + Complex.I * (q : ℂ) / (r : ℂ) - ((r : ℂ) ^ 2)⁻¹
  have hfactor :
      (a / D) * (2 * ((r : ℂ) ^ 3)⁻¹) +
        (2 * Complex.I * (q : ℂ) + (r : ℂ)⁻¹) * ((a / D) * -((r : ℂ) ^ 2)⁻¹) -
        (((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2 - Complex.I * (q : ℂ) / (r : ℂ)) * (a / D / (r : ℂ))) =
      -(a / D / (r : ℂ)) * D := by
    dsimp only [D]; field_simp; ring
  rw [hfactor]
  field_simp

private def correctionFactorC (q kTF r : ℝ) : ℂ :=
  1 + Complex.I * (envelopeCorrectionEps1 q kTF r : ℂ) - (envelopeCorrectionEps2 q kTF r : ℂ)

private lemma correctionFactorC_re (q kTF r : ℝ) :
    (correctionFactorC q kTF r).re = 1 - envelopeCorrectionEps2 q kTF r := by
  simp [correctionFactorC, -envelopeCorrectionEps1_apply, -envelopeCorrectionEps2_apply]

private lemma correctionFactorC_im (q kTF r : ℝ) :
    (correctionFactorC q kTF r).im = envelopeCorrectionEps1 q kTF r := by
  simp [correctionFactorC, -envelopeCorrectionEps1_apply, -envelopeCorrectionEps2_apply]

private lemma normSq_correctionFactorC (q kTF r : ℝ) :
    Complex.normSq (correctionFactorC q kTF r) =
      (1 - envelopeCorrectionEps2 q kTF r) ^ 2 + envelopeCorrectionEps1 q kTF r ^ 2 := by
  rw [Complex.normSq_apply, correctionFactorC_re, correctionFactorC_im, sq, sq]

private lemma envelopeCorrectionEps2_bounds
    {q kTF r : ℝ} (hqk : 0 < q ^ 2 + kTF ^ 2) (hr : 0 < r)
    (hlarge : 2 ≤ (q ^ 2 + kTF ^ 2) * r ^ 2) :
    0 < envelopeCorrectionEps2 q kTF r ∧ envelopeCorrectionEps2 q kTF r ≤ 1 / 2 := by
  dsimp [envelopeCorrectionEps2]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Exact modulus ratio `|A(r)| / |A₀| = ((1 - ε₂)² + ε₁²)⁻¹/²` (Eq. (S18)). -/
theorem norm_firstIterEnvelopeCoeff_eq
    {a : ℂ} {q kTF r : ℝ} (hqk : 0 < q ^ 2 + kTF ^ 2) (ha : a ≠ 0) (hr : r ≠ 0) :
    ‖firstIterEnvelopeCoeff a q kTF r‖ / ‖a / ((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2)‖ =
      ((1 - envelopeCorrectionEps2 q kTF r) ^ 2 + envelopeCorrectionEps1 q kTF r ^ 2) ^
        (-(1 / 2 : ℝ)) := by
  have hqkC : (q : ℂ) ^ 2 + (kTF : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hqk.ne'
  have hA0 : ‖a / ((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (div_ne_zero ha hqkC)
  rw [firstIterEnvelopeCoeff_eq_div hqk.ne' hr]
  change ‖(a / ((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2)) / correctionFactorC q kTF r‖ /
      ‖a / ((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2)‖ = _
  rw [norm_div]
  have hcancel :
      ‖a / ((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2)‖ / ‖correctionFactorC q kTF r‖ /
        ‖a / ((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2)‖ = ‖correctionFactorC q kTF r‖⁻¹ := by
    field_simp
  rw [hcancel, Complex.norm_def, normSq_correctionFactorC, Real.sqrt_eq_rpow,
    ← Real.rpow_neg (by positivity)]

/-- Second-order amplitude protection (Eq. (S19)): `|A(r)| / |A₀| - 1` vanishes at rate
`O(r⁻²)` with no `O(r⁻¹)` contribution because the leading `O(r⁻¹)` correction `i ε₁` enters
in quadrature. -/
theorem exists_norm_firstIterEnvelopeCoeff_ratio_sub_one_le
    {q kTF : ℝ} {a : ℂ} (hqk : 0 < q ^ 2 + kTF ^ 2) (ha : a ≠ 0) :
    ∃ C > 0, ∀ r : ℝ, 2 ≤ (q ^ 2 + kTF ^ 2) * r ^ 2 → 1 ≤ r →
      |‖firstIterEnvelopeCoeff a q kTF r‖ / ‖a / ((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2)‖ - 1| ≤
        C / r ^ 2 := by
  let D := q ^ 2 + kTF ^ 2
  let K := (q ^ 2 + 1) / D ^ 2 + 2 / D
  refine ⟨2 * K, by positivity, fun r hlarge hr1 ↦ ?_⟩
  have hr_pos : 0 < r := by linarith
  rw [norm_firstIterEnvelopeCoeff_eq hqk ha hr_pos.ne']
  set ε₁ := envelopeCorrectionEps1 q kTF r
  set ε₂ := envelopeCorrectionEps2 q kTF r
  set X := (1 - ε₂) ^ 2 + ε₁ ^ 2
  obtain ⟨hε₂_pos, hε₂_le⟩ := envelopeCorrectionEps2_bounds hqk hr_pos hlarge
  have hX_ge : 1 / 4 ≤ X := by
    have h1 : 1 / 2 ≤ 1 - ε₂ := by linarith
    have h2 : 1 / 4 ≤ (1 - ε₂) ^ 2 := by nlinarith
    have h3 : 0 ≤ ε₁ ^ 2 := sq_nonneg ε₁
    dsimp [X]; linarith
  have hsqrt_ge : 1 / 2 ≤ Real.sqrt X := by
    have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact h14 ▸ Real.sqrt_le_sqrt hX_ge
  have hX_pos : 0 < X := by linarith
  have hsqrt_pos : 0 < Real.sqrt X := by linarith
  have hid : X ^ (-(1 / 2 : ℝ)) - 1 = (1 - X) / (Real.sqrt X * (1 + Real.sqrt X)) := by
    rw [Real.rpow_neg hX_pos.le, ← Real.sqrt_eq_rpow, inv_eq_one_div, div_sub_one hsqrt_pos.ne']
    have hden_ne : Real.sqrt X * (1 + Real.sqrt X) ≠ 0 := by positivity
    rw [eq_div_iff hden_ne]
    calc
      (1 - Real.sqrt X) / Real.sqrt X * (Real.sqrt X * (1 + Real.sqrt X)) =
          1 - Real.sqrt X ^ 2 := by field_simp; ring
      _ = 1 - X := by rw [Real.sq_sqrt hX_pos.le]
  have hX_sub : |1 - X| ≤ K / r ^ 2 := by
    have hX_expand : 1 - X = 2 * ε₂ - ε₂ ^ 2 - ε₁ ^ 2 := by dsimp [X]; ring
    have hr2_le_r4 : r ^ 2 ≤ r ^ 4 := by
      have : r ^ 2 ≤ r ^ 2 * r ^ 2 := le_mul_of_one_le_right (sq_nonneg r) (by nlinarith)
      linarith [show r ^ 4 = r ^ 2 * r ^ 2 by ring]
    have hε₁_sq : ε₁ ^ 2 = (q ^ 2 / D ^ 2) / r ^ 2 := by
      dsimp [ε₁, envelopeCorrectionEps1, D]; field_simp
    have hε₂_sq : ε₂ ^ 2 ≤ (1 / D ^ 2) / r ^ 2 := by
      have h1 : ε₂ ^ 2 = 1 / (D ^ 2 * r ^ 4) := by
        dsimp [ε₂, envelopeCorrectionEps2, D]; field_simp
      rw [h1, div_div]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left hr2_le_r4 (sq_nonneg D))
    have h2ε₂ : 2 * ε₂ = (2 / D) / r ^ 2 := by
      dsimp [ε₂, envelopeCorrectionEps2, D]; field_simp
    rw [hX_expand]
    have htri : |2 * ε₂ - ε₂ ^ 2 - ε₁ ^ 2| ≤ 2 * ε₂ + ε₂ ^ 2 + ε₁ ^ 2 := by
      calc
        |2 * ε₂ - ε₂ ^ 2 - ε₁ ^ 2| ≤ |2 * ε₂ - ε₂ ^ 2| + |ε₁ ^ 2| := abs_sub _ _
        _ ≤ (|2 * ε₂| + |ε₂ ^ 2|) + |ε₁ ^ 2| := add_le_add (abs_sub _ _) le_rfl
        _ = 2 * ε₂ + ε₂ ^ 2 + ε₁ ^ 2 := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _),
              abs_of_nonneg (sq_nonneg _)]
    have hK_eq : K / r ^ 2 = (2 / D) / r ^ 2 + (1 / D ^ 2) / r ^ 2 + (q ^ 2 / D ^ 2) / r ^ 2 := by
      dsimp [K]; ring
    linarith
  have hden_pos : 0 < Real.sqrt X * (1 + Real.sqrt X) := by positivity
  have hdenom_ge : 1 / 2 ≤ Real.sqrt X * (1 + Real.sqrt X) := by nlinarith
  rw [hid, abs_div, abs_of_pos hden_pos]
  calc
    |1 - X| / (Real.sqrt X * (1 + Real.sqrt X))
      ≤ (K / r ^ 2) / (1 / 2) := div_le_div₀ (by positivity) hX_sub (by norm_num) hdenom_ge
    _ = 2 * K / r ^ 2 := by ring

private lemma arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.arg z = Real.arctan (z.im / z.re) := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr (by intro h0; simp [h0] at hz)
  have hcos_eq : z.re = ‖z‖ * Real.cos (Complex.arg z) := by simp
  have hcos_pos : 0 < Real.cos (Complex.arg z) := by nlinarith [hz, hnorm_pos, hcos_eq]
  have harg_gt : -(Real.pi / 2) < Complex.arg z := by
    by_contra hle; push Not at hle
    have hcos_neg_le : Real.cos (-Complex.arg z) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith)
        (by linarith [Real.pi_pos, Complex.neg_pi_lt_arg z])
    rw [Real.cos_neg] at hcos_neg_le; linarith
  have harg_lt : Complex.arg z < Real.pi / 2 := by
    by_contra hle; push Not at hle
    have hcos_le : Real.cos (Complex.arg z) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [Real.pi_pos, Complex.arg_le_pi z])
    linarith
  rw [← Complex.tan_arg z, Real.arctan_tan harg_gt harg_lt]

/-- Exact phase shift `arg(A(r) / A₀) = -arctan(ε₁ / (1 - ε₂))` (Eq. (S18)). -/
theorem arg_firstIterEnvelopeCoeff_div_eq
    {a : ℂ} {q kTF r : ℝ} (hqk : 0 < q ^ 2 + kTF ^ 2) (ha : a ≠ 0)
    (hr : r ≠ 0) (hlarge : 2 ≤ (q ^ 2 + kTF ^ 2) * r ^ 2) :
    Complex.arg (firstIterEnvelopeCoeff a q kTF r / (a / ((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2))) =
      -Real.arctan (envelopeCorrectionEps1 q kTF r / (1 - envelopeCorrectionEps2 q kTF r)) := by
  have hqkC : (q : ℂ) ^ 2 + (kTF : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hqk.ne'
  have hA0 : a / ((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2) ≠ 0 := div_ne_zero ha hqkC
  rw [firstIterEnvelopeCoeff_eq_div hqk.ne' hr]
  change Complex.arg
      ((a / ((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2)) / correctionFactorC q kTF r /
        (a / ((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2))) = _
  have hcancel :
      (a / ((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2)) / correctionFactorC q kTF r /
        (a / ((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2)) = (correctionFactorC q kTF r)⁻¹ := by
    field_simp
  rw [hcancel]
  have hε₂_le : envelopeCorrectionEps2 q kTF r ≤ 1 / 2 := by
    dsimp [envelopeCorrectionEps2]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hre_pos : 0 < (correctionFactorC q kTF r).re := by rw [correctionFactorC_re]; linarith
  have harg_ne_pi : Complex.arg (correctionFactorC q kTF r) ≠ Real.pi :=
    (Complex.arg_lt_pi_iff.mpr (Or.inl hre_pos.le)).ne
  rw [Complex.arg_inv, ite_eq_right_iff.mpr (fun h ↦ absurd h harg_ne_pi),
    arg_eq_arctan_of_re_pos hre_pos, correctionFactorC_re, correctionFactorC_im]

private lemma abs_arctan_sub_self_le_sq (x : ℝ) : |Real.arctan x - x| ≤ x ^ 2 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ Real.arctan u - u) (1 / (1 + t ^ 2) - 1) t := by
    intro t; convert (Real.hasDerivAt_arctan t).sub (hasDerivAt_id' t) using 1
  have hbound : ∀ t ∈ Set.Icc (min 0 x) (max 0 x), ‖1 / (1 + t ^ 2) - 1‖ ≤ |x| := by
    intro t ht
    have ht_le : |t| ≤ |x| := by
      rcases le_total 0 x with hx | hx
      · rw [min_eq_left hx, max_eq_right hx] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg hx]; exact ht.2
      · rw [min_eq_right hx, max_eq_left hx] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hx]; linarith [ht.1]
    have h1t : 0 < 1 + t ^ 2 := by positivity
    have hval : 1 / (1 + t ^ 2) - 1 = -(t ^ 2 / (1 + t ^ 2)) := by field_simp; ring
    rw [Real.norm_eq_abs, hval, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ h1t]
    have hsq : t ^ 2 ≤ |t| * (1 + t ^ 2) := by
      have habs2 : |t| ^ 2 = t ^ 2 := sq_abs t
      rcases le_total |t| 1 with ht1 | ht1 <;> nlinarith [abs_nonneg t, sq_nonneg t]
    exact hsq.trans (mul_le_mul_of_nonneg_right ht_le h1t.le)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) hbound (convex_Icc _ _)
    (Set.left_mem_Icc.mpr inf_le_sup) (Set.right_mem_Icc.mpr inf_le_sup)
  rcases le_total 0 x with hx | hx
  · rw [min_eq_left hx, max_eq_right hx] at hmvt
    simpa [Real.norm_eq_abs, sq_abs, sq] using hmvt
  · rw [min_eq_right hx, max_eq_left hx] at hmvt
    rw [norm_sub_rev] at hmvt
    simpa [Real.norm_eq_abs, sq_abs, sq] using hmvt

/-- Leading-order phase shift (Eq. (S19)): `arg(A(r) / A₀) = -ε₁ + O(r⁻²)`. -/
theorem exists_arg_firstIterEnvelopeCoeff_div_add_eps1_le
    {q kTF : ℝ} {a : ℂ} (hqk : 0 < q ^ 2 + kTF ^ 2) (ha : a ≠ 0) :
    ∃ C > 0, ∀ r : ℝ, 2 ≤ (q ^ 2 + kTF ^ 2) * r ^ 2 → 1 ≤ r →
      |Complex.arg (firstIterEnvelopeCoeff a q kTF r / (a / ((q : ℂ) ^ 2 + (kTF : ℂ) ^ 2))) +
          envelopeCorrectionEps1 q kTF r| ≤
        C / r ^ 2 := by
  let D := q ^ 2 + kTF ^ 2
  let K := 4 * (q ^ 2 / D ^ 2) + 2 * |q| / D ^ 2 + 1
  refine ⟨K, by positivity, fun r hlarge hr1 ↦ ?_⟩
  have hr_pos : 0 < r := by linarith
  rw [arg_firstIterEnvelopeCoeff_div_eq hqk ha hr_pos.ne' hlarge]
  set ε₁ := envelopeCorrectionEps1 q kTF r
  set ε₂ := envelopeCorrectionEps2 q kTF r
  obtain ⟨hε₂_pos, hε₂_le⟩ := envelopeCorrectionEps2_bounds hqk hr_pos hlarge
  have hden_ge : 1 / 2 ≤ 1 - ε₂ := by linarith
  have hden_pos : 0 < 1 - ε₂ := by linarith
  have hratio_sub : |ε₁ / (1 - ε₂) - ε₁| ≤ (2 * |q| / D ^ 2) / r ^ 2 := by
    have hid : ε₁ / (1 - ε₂) - ε₁ = ε₁ * ε₂ / (1 - ε₂) := by field_simp; ring
    rw [hid, abs_div, abs_mul, abs_of_pos hε₂_pos, abs_of_pos hden_pos]
    have hε₁_abs : |ε₁| = |q| / (D * r) := by
      dsimp [ε₁, envelopeCorrectionEps1, D]; rw [abs_div, abs_of_pos (mul_pos hqk hr_pos)]
    have hprod : |ε₁| * ε₂ ≤ (|q| / D ^ 2) / r ^ 2 := by
      rw [hε₁_abs]
      have h1 : |q| / (D * r) * envelopeCorrectionEps2 q kTF r = (|q| / D ^ 2) / r ^ 3 := by
        dsimp [envelopeCorrectionEps2, D]; field_simp
      rw [h1]
      have hr2_le_r3 : r ^ 2 ≤ r ^ 3 := by
        have : r ^ 2 ≤ r ^ 2 * r := le_mul_of_one_le_right (sq_nonneg r) hr1
        linarith [show r ^ 3 = r ^ 2 * r by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hr2_le_r3
    calc
      |ε₁| * ε₂ / (1 - ε₂) ≤ ((|q| / D ^ 2) / r ^ 2) / (1 / 2) :=
        div_le_div₀ (by positivity) hprod (by norm_num) hden_ge
      _ = (2 * |q| / D ^ 2) / r ^ 2 := by ring
  have hε₁_sq : ε₁ ^ 2 = (q ^ 2 / D ^ 2) / r ^ 2 := by
    dsimp [ε₁, envelopeCorrectionEps1, D]; field_simp
  have harctan_err :
      |Real.arctan (ε₁ / (1 - ε₂)) - ε₁ / (1 - ε₂)| ≤ (4 * (q ^ 2 / D ^ 2)) / r ^ 2 := by
    have h2 : (ε₁ / (1 - ε₂)) ^ 2 ≤ 4 * ε₁ ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have hden2 : 1 / 4 ≤ (1 - ε₂) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ε₁]
    calc
      |Real.arctan (ε₁ / (1 - ε₂)) - ε₁ / (1 - ε₂)|
        ≤ (ε₁ / (1 - ε₂)) ^ 2 := abs_arctan_sub_self_le_sq _
      _ ≤ 4 * ε₁ ^ 2 := h2
      _ = (4 * (q ^ 2 / D ^ 2)) / r ^ 2 := by rw [hε₁_sq]; ring
  have habs_eq : |-Real.arctan (ε₁ / (1 - ε₂)) + ε₁| =
      |(Real.arctan (ε₁ / (1 - ε₂)) - ε₁ / (1 - ε₂)) + (ε₁ / (1 - ε₂) - ε₁)| := by
    rw [← abs_neg]; congr 1; ring
  have hK_le : 4 * (q ^ 2 / D ^ 2) + 2 * |q| / D ^ 2 ≤ K := by dsimp [K]; linarith
  have htri : |-Real.arctan (ε₁ / (1 - ε₂)) + ε₁| ≤
      (4 * (q ^ 2 / D ^ 2) + 2 * |q| / D ^ 2) / r ^ 2 := by
    rw [habs_eq]
    have hadd := abs_add_le (Real.arctan (ε₁ / (1 - ε₂)) - ε₁ / (1 - ε₂))
      (ε₁ / (1 - ε₂) - ε₁)
    linarith [show (4 * (q ^ 2 / D ^ 2)) / r ^ 2 + (2 * |q| / D ^ 2) / r ^ 2 =
      (4 * (q ^ 2 / D ^ 2) + 2 * |q| / D ^ 2) / r ^ 2 by ring]
  exact htri.trans (div_le_div_of_nonneg_right hK_le (sq_nonneg r))

end Papers.arxiv_2608_00226
