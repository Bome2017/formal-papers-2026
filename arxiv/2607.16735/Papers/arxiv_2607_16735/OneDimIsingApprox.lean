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

public import Papers.arxiv_2607_16735.OneDimIsingExact

/-!
# Small-Angle Approximate 1D Ising Thermodynamics and Zero-Coupling Coincidence

Small-angle approximate thermodynamic functions ($\beta F_a$, $F_a$, $\mathcal{M}_a^{1\mathrm{D}}$,
$\chi_a^{1\mathrm{D}}$, $U_a^{1\mathrm{D}}$, $C_a^{1\mathrm{D}}$) for the 1D Ising model in
field $H$, field-inversion parity and $H = 0$ reductions, rescaled thermodynamic derivative
identities ($H \to 2H$, factor of $1/2$), and exact $J = 0$ coincidence with the exact 1D
solution and ideal paramagnet (`arXiv:2607.16735v1`, `manuscript_v6.0.tex`, Supplementary Material,
`lines 821–861`).

## Main declarations

- **Small-angle 1D functions**: `cothOmega1DApprox`, `omega1DApprox`, `coth_omega1DApprox_eq`,
  `betaFreeEnergy1DApprox`, `freeEnergy1DApprox`, `mag1DApprox`, `susc1DApprox`,
  `internalEnergy1DApprox`, `specHeat1DApprox`.
- **Parity & zero-field reductions**: `*_neg_field`, `*_zero_field`,
  `susc1DApprox_zero_field_eq_tanh`.
- **Rescaled calculus identities**: `hasDerivAt_betaFreeEnergy1DApprox_field`,
  `hasDerivAt_freeEnergy1DApprox_field`, `hasDerivAt_mag1DApprox_field`,
  `hasDerivAt_betaFreeEnergy1DApprox_beta`, `hasDerivAt_internalEnergy1DApprox_beta`,
  `neg_beta_sq_mul_deriv_internalEnergy1DApprox_beta`.
- **Zero-coupling ($J = 0$) coincidence**: `betaFreeEnergy1DExact_zero_coupling`,
  `betaFreeEnergy1DApprox_zero_coupling`,
  `{mag,susc,internalEnergy,specHeat}1DApprox_zero_coupling_eq_exact`,
  `{mag,susc,internalEnergy,specHeat}1DApprox_zero_coupling_eq_idealParamagnet`.

## Source correspondence

In `manuscript_v6.0.tex` (`lines 821–861`):
`\label{eq:tanhOmega_approx}` (`cothOmega1DApprox`, `omega1DApprox`, `coth_omega1DApprox_eq`);
`\label{eq:freeEnergy_1D_approx}`, `\label{eq:ma_1d}`–`\label{eq:ca_1d}`
(`betaFreeEnergy1DApprox`, `mag1DApprox`–`specHeat1DApprox` and `HasDerivAt` identities);
`line 860` (`*_zero_coupling_eq_exact`, `*_zero_coupling_eq_idealParamagnet`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16735

open ProbabilityTheory
open scoped Topology

/-! ### Small-angle 1D effective parameter and thermodynamic functions -/

section SmallAngleDefs1D

/-- Small-angle hyperbolic cotangent $\coth(\omega_a) = \cosh(2\beta H) e^{2\beta J}$. -/
noncomputable def cothOmega1DApprox (β J H : ℝ) : ℝ :=
  Real.cosh (2 * β * H) * Real.exp (2 * β * J)
theorem cothOmega1DApprox_def (β J H : ℝ) :
    cothOmega1DApprox β J H = Real.cosh (2 * β * H) * Real.exp (2 * β * J) := rfl
theorem cothOmega1DApprox_pos (β J H : ℝ) : 0 < cothOmega1DApprox β J H :=
  mul_pos (Real.cosh_pos _) (Real.exp_pos _)
theorem one_lt_cothOmega1DApprox {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    1 < cothOmega1DApprox β J H := by
  rw [cothOmega1DApprox_def]
  have h1 : 1 ≤ Real.cosh (2 * β * H) := Real.one_le_cosh _
  have h2 : 1 < Real.exp (2 * β * J) := Real.one_lt_exp_iff.mpr (by linarith)
  nlinarith

/-- Small-angle hyperbolic angle $\omega_a = \mathrm{artanh}(1 / \coth(\omega_a))$. -/
noncomputable def omega1DApprox (β J H : ℝ) : ℝ :=
  Real.artanh (1 / cothOmega1DApprox β J H)
theorem omega1DApprox_def (β J H : ℝ) :
    omega1DApprox β J H = Real.artanh (1 / cothOmega1DApprox β J H) := rfl
/-- Evaluation of $\tanh(\omega_a)$ when $\coth(\omega_a) > 1$. -/
theorem tanh_omega1DApprox {β J H : ℝ} (hc : 1 < cothOmega1DApprox β J H) :
    Real.tanh (omega1DApprox β J H) = 1 / cothOmega1DApprox β J H := by
  rw [omega1DApprox_def]
  have hpos : 0 < 1 / cothOmega1DApprox β J H := div_pos zero_lt_one (by linarith)
  exact Real.tanh_artanh ⟨by linarith, (div_lt_one (by linarith)).mpr hc⟩
/-- Evaluation of $\coth(\omega_a)$ when $\coth(\omega_a) > 1$. -/
theorem coth_omega1DApprox_eq {β J H : ℝ} (hc : 1 < cothOmega1DApprox β J H) :
    Real.coth (omega1DApprox β J H) = cothOmega1DApprox β J H := by
  rw [Real.coth_eq_inv_tanh, tanh_omega1DApprox hc, one_div, inv_inv]
/-- Evaluation of $\coth(\omega_a)$ when $0 < \beta J$. -/
theorem coth_omega1DApprox_eq_of_pos {β J : ℝ} (hβJ : 0 < β * J) (H : ℝ) :
    Real.coth (omega1DApprox β J H) = cothOmega1DApprox β J H :=
  coth_omega1DApprox_eq (one_lt_cothOmega1DApprox hβJ H)

/-- Small-angle approximate dimensionless 1D free energy
$(\beta F)_a = \beta J - \ln(\coth(\omega_a) + 1)$. -/
noncomputable def betaFreeEnergy1DApprox (β J H : ℝ) : ℝ :=
  β * J - Real.log (cothOmega1DApprox β J H + 1)
theorem betaFreeEnergy1DApprox_def (β J H : ℝ) :
    betaFreeEnergy1DApprox β J H = β * J - Real.log (cothOmega1DApprox β J H + 1) := rfl
/-- Angle-form representation of $(\beta F)_a$ in terms of $\omega_a$. -/
theorem betaFreeEnergy1DApprox_eq_omega1DApprox {β J H : ℝ} (hc : 1 < cothOmega1DApprox β J H) :
    betaFreeEnergy1DApprox β J H = β * J - Real.log (Real.coth (omega1DApprox β J H) + 1) := by
  rw [betaFreeEnergy1DApprox_def, coth_omega1DApprox_eq hc]

/-- Small-angle approximate 1D Helmholtz free energy $F_a = (\beta F)_a / \beta$. -/
noncomputable def freeEnergy1DApprox (β J H : ℝ) : ℝ := betaFreeEnergy1DApprox β J H / β
theorem freeEnergy1DApprox_def (β J H : ℝ) :
    freeEnergy1DApprox β J H = betaFreeEnergy1DApprox β J H / β := rfl

/-- Small-angle approximate 1D magnetization
$\mathcal{M}_a^{1\mathrm{D}} = \frac{\sinh(2\beta H)e^{2\beta J}}{1 + \coth(\omega_a)}$. -/
noncomputable def mag1DApprox (β J H : ℝ) : ℝ :=
  Real.sinh (2 * β * H) * Real.exp (2 * β * J) / (1 + cothOmega1DApprox β J H)
theorem mag1DApprox_def (β J H : ℝ) : mag1DApprox β J H =
    Real.sinh (2 * β * H) * Real.exp (2 * β * J) / (1 + cothOmega1DApprox β J H) := rfl

/-- Small-angle approximate 1D susceptibility $\chi_a^{1\mathrm{D}}$. -/
noncomputable def susc1DApprox (β J H : ℝ) : ℝ :=
  2 * β * Real.exp (4 * β * J) * (1 + Real.cosh (2 * β * H) * Real.exp (-2 * β * J)) /
    (1 + cothOmega1DApprox β J H) ^ 2
theorem susc1DApprox_def (β J H : ℝ) : susc1DApprox β J H =
    2 * β * Real.exp (4 * β * J) * (1 + Real.cosh (2 * β * H) * Real.exp (-2 * β * J)) /
      (1 + cothOmega1DApprox β J H) ^ 2 := rfl

/-- Small-angle approximate 1D internal energy
$U_a^{1\mathrm{D}} = J\frac{1 - \coth(\omega_a)}{1 + \coth(\omega_a)} -
H\mathcal{M}_a^{1\mathrm{D}}$. -/
noncomputable def internalEnergy1DApprox (β J H : ℝ) : ℝ :=
  J * (1 - cothOmega1DApprox β J H) / (1 + cothOmega1DApprox β J H) - H * mag1DApprox β J H
theorem internalEnergy1DApprox_def (β J H : ℝ) : internalEnergy1DApprox β J H =
    J * (1 - cothOmega1DApprox β J H) / (1 + cothOmega1DApprox β J H) -
      H * mag1DApprox β J H := rfl

/-- Small-angle approximate 1D specific heat $C_a^{1\mathrm{D}}$. -/
noncomputable def specHeat1DApprox (β J H : ℝ) : ℝ :=
  2 * β ^ 2 * Real.exp (2 * β * J) *
      (2 * J ^ 2 * Real.cosh (2 * β * H) + 3 * J * H * Real.sinh (2 * β * H) +
        H ^ 2 * (Real.cosh (2 * β * H) + Real.exp (2 * β * J))) /
    (1 + cothOmega1DApprox β J H) ^ 2
theorem specHeat1DApprox_def (β J H : ℝ) : specHeat1DApprox β J H =
    2 * β ^ 2 * Real.exp (2 * β * J) *
        (2 * J ^ 2 * Real.cosh (2 * β * H) + 3 * J * H * Real.sinh (2 * β * H) +
          H ^ 2 * (Real.cosh (2 * β * H) + Real.exp (2 * β * J))) /
      (1 + cothOmega1DApprox β J H) ^ 2 := rfl

end SmallAngleDefs1D

/-! ### Field-inversion parity and zero-field reductions -/

section ParityAndZeroField1D

@[simp, grind =] theorem cothOmega1DApprox_neg_field (β J H : ℝ) :
    cothOmega1DApprox β J (-H) = cothOmega1DApprox β J H := by
  rw [cothOmega1DApprox_def, cothOmega1DApprox_def, mul_neg, Real.cosh_neg]
@[simp, grind =] theorem betaFreeEnergy1DApprox_neg_field (β J H : ℝ) :
    betaFreeEnergy1DApprox β J (-H) = betaFreeEnergy1DApprox β J H := by
  rw [betaFreeEnergy1DApprox_def, betaFreeEnergy1DApprox_def, cothOmega1DApprox_neg_field]
@[simp, grind =] theorem freeEnergy1DApprox_neg_field (β J H : ℝ) :
    freeEnergy1DApprox β J (-H) = freeEnergy1DApprox β J H := by
  rw [freeEnergy1DApprox_def, freeEnergy1DApprox_def, betaFreeEnergy1DApprox_neg_field]
@[simp, grind =] theorem mag1DApprox_neg_field (β J H : ℝ) :
    mag1DApprox β J (-H) = -mag1DApprox β J H := by
  rw [mag1DApprox_def, mag1DApprox_def, cothOmega1DApprox_neg_field, mul_neg, Real.sinh_neg]; ring
@[simp, grind =] theorem susc1DApprox_neg_field (β J H : ℝ) :
    susc1DApprox β J (-H) = susc1DApprox β J H := by
  rw [susc1DApprox_def, susc1DApprox_def, cothOmega1DApprox_neg_field, mul_neg, Real.cosh_neg]
@[simp, grind =] theorem internalEnergy1DApprox_neg_field (β J H : ℝ) :
    internalEnergy1DApprox β J (-H) = internalEnergy1DApprox β J H := by
  rw [internalEnergy1DApprox_def, internalEnergy1DApprox_def, cothOmega1DApprox_neg_field,
    mag1DApprox_neg_field]; ring
@[simp, grind =] theorem specHeat1DApprox_neg_field (β J H : ℝ) :
    specHeat1DApprox β J (-H) = specHeat1DApprox β J H := by
  rw [specHeat1DApprox_def, specHeat1DApprox_def, cothOmega1DApprox_neg_field, mul_neg,
    Real.cosh_neg, Real.sinh_neg]; ring
@[simp, grind =] theorem cothOmega1DApprox_zero_field (β J : ℝ) :
    cothOmega1DApprox β J 0 = Real.exp (2 * β * J) := by simp [cothOmega1DApprox_def]
private lemma one_sub_exp_two_div_one_add_exp_two (x : ℝ) :
    (1 - Real.exp (2 * x)) / (1 + Real.exp (2 * x)) = -Real.tanh x := by
  have hexp := (Real.exp_pos x).ne'; have hden : 1 + Real.exp (2 * x) ≠ 0 := by positivity
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  field_simp [hexp, hden]
  rw [show Real.exp x ^ 2 = Real.exp (2 * x) by rw [← Real.exp_nat_mul]; ring_nf]; ring
@[simp, grind =] theorem betaFreeEnergy1DApprox_zero_field (β J : ℝ) :
    betaFreeEnergy1DApprox β J 0 = -Real.log (2 * Real.cosh (β * J)) := by
  have h2c : 2 * Real.cosh (β * J) = Real.exp (-(β * J)) * (Real.exp (2 * β * J) + 1) := by
    rw [Real.cosh_eq, mul_add, ← Real.exp_add, show -(β * J) + 2 * β * J = β * J by ring]; ring
  rw [betaFreeEnergy1DApprox_def, cothOmega1DApprox_zero_field, h2c,
    Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]; ring
@[simp, grind =] theorem mag1DApprox_zero_field (β J : ℝ) : mag1DApprox β J 0 = 0 := by
  simp [mag1DApprox_def]
@[simp, grind =] theorem susc1DApprox_zero_field (β J : ℝ) :
    susc1DApprox β J 0 = 2 * β * Real.exp (2 * β * J) / (1 + Real.exp (2 * β * J)) := by
  have hden : 1 + Real.exp (2 * β * J) ≠ 0 := by positivity
  have h4 : Real.exp (4 * β * J) = Real.exp (2 * β * J) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hn2 : Real.exp (-2 * β * J) = (Real.exp (2 * β * J))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [susc1DApprox_def, cothOmega1DApprox_zero_field, mul_zero, Real.cosh_zero, one_mul, h4, hn2]
  field_simp [hden, (Real.exp_pos (2 * β * J)).ne']; ring
/-- Zero-field susceptibility $\chi_a^{1\mathrm{D}}(\beta, J, 0) = \beta (1 + \tanh(\beta J))$. -/
theorem susc1DApprox_zero_field_eq_tanh (β J : ℝ) :
    susc1DApprox β J 0 = β * (1 + Real.tanh (β * J)) := by
  have hden : 1 + Real.exp (2 * β * J) ≠ 0 := by positivity
  rw [susc1DApprox_zero_field, ← neg_neg (Real.tanh (β * J)),
    ← one_sub_exp_two_div_one_add_exp_two (β * J), show 2 * (β * J) = 2 * β * J by ring]
  field_simp [hden]; ring
@[simp, grind =] theorem internalEnergy1DApprox_zero_field (β J : ℝ) :
    internalEnergy1DApprox β J 0 = -J * Real.tanh (β * J) := by
  rw [internalEnergy1DApprox_def, cothOmega1DApprox_zero_field, mag1DApprox_zero_field, mul_zero,
    sub_zero, mul_div_assoc, ← show 2 * (β * J) = 2 * β * J by ring,
    one_sub_exp_two_div_one_add_exp_two]; ring
@[simp, grind =] theorem specHeat1DApprox_zero_field (β J : ℝ) :
    specHeat1DApprox β J 0 = (β * J) ^ 2 / Real.cosh (β * J) ^ 2 := by
  have he := (Real.exp_pos (β * J)).ne'
  have hden : 1 + Real.exp (β * J) ^ 2 ≠ 0 := by positivity
  rw [specHeat1DApprox_def, cothOmega1DApprox_zero_field]
  simp only [mul_zero, Real.cosh_zero, Real.sinh_zero, zero_pow two_ne_zero, mul_one, zero_mul,
    add_zero]
  rw [Real.cosh_eq, Real.exp_neg,
    show Real.exp (2 * β * J) = Real.exp (β * J) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; ring]
  field_simp [he, hden]; ring

end ParityAndZeroField1D

/-! ### Rescaled thermodynamic derivative identities -/

section Derivatives1DApprox

private lemma hasDerivAt_cothOmega1DApprox_field (β J H : ℝ) :
    HasDerivAt (fun h ↦ cothOmega1DApprox β J h)
      (2 * β * Real.sinh (2 * β * H) * Real.exp (2 * β * J)) H := by
  have hl : HasDerivAt (fun h ↦ 2 * β * h) (2 * β) H := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id H).const_mul (2 * β)
  simp_rw [cothOmega1DApprox_def]
  exact (hl.cosh.mul_const (Real.exp (2 * β * J))).congr_deriv (by ring)

/-- Field derivative of approximate dimensionless free energy:
$\frac{\partial}{\partial H}(\beta F)_a = -2\beta \mathcal{M}_a^{1\mathrm{D}}$. -/
theorem hasDerivAt_betaFreeEnergy1DApprox_field (β J H : ℝ) :
    HasDerivAt (fun h ↦ betaFreeEnergy1DApprox β J h) (-2 * β * mag1DApprox β J H) H := by
  have hpos : 0 < cothOmega1DApprox β J H + 1 := by linarith [cothOmega1DApprox_pos β J H]
  simp_rw [betaFreeEnergy1DApprox_def]
  refine ((((hasDerivAt_cothOmega1DApprox_field β J H).add_const 1).log hpos.ne').const_sub
    (β * J)).congr_deriv ?_
  rw [mag1DApprox_def, add_comm (cothOmega1DApprox β J H) 1]; ring

/-- Field derivative of approximate free energy for $\beta \ne 0$:
$\frac{\partial F_a}{\partial H} = -2\mathcal{M}_a^{1\mathrm{D}}$. -/
theorem hasDerivAt_freeEnergy1DApprox_field {β : ℝ} (hβ : β ≠ 0) (J H : ℝ) :
    HasDerivAt (fun h ↦ freeEnergy1DApprox β J h) (-2 * mag1DApprox β J H) H := by
  simp_rw [freeEnergy1DApprox_def]
  exact ((hasDerivAt_betaFreeEnergy1DApprox_field β J H).div_const β).congr_deriv
    (by field_simp [hβ])

/-- Field derivative of approximate magnetization:
$\frac{\partial\mathcal{M}_a^{1\mathrm{D}}}{\partial H} = \chi_a^{1\mathrm{D}}$. -/
theorem hasDerivAt_mag1DApprox_field (β J H : ℝ) :
    HasDerivAt (fun h ↦ mag1DApprox β J h) (susc1DApprox β J H) H := by
  have hden : 1 + cothOmega1DApprox β J H ≠ 0 := by linarith [cothOmega1DApprox_pos β J H]
  have hl : HasDerivAt (fun h ↦ 2 * β * h) (2 * β) H := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id H).const_mul (2 * β)
  simp_rw [mag1DApprox_def]
  refine ((hl.sinh.mul_const (Real.exp (2 * β * J))).div
    ((hasDerivAt_cothOmega1DApprox_field β J H).const_add 1) hden).congr_deriv ?_
  have he4 : Real.exp (4 * β * J) = Real.exp (2 * β * J) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hen2 : Real.exp (-2 * β * J) = (Real.exp (2 * β * J))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [susc1DApprox_def, cothOmega1DApprox_def, he4, hen2]
  field_simp [hden, (Real.exp_pos (2 * β * J)).ne']
  linear_combination (β * Real.exp (2 * β * J)) * Real.cosh_sq_sub_sinh_sq (2 * β * H)

private lemma hasDerivAt_cothOmega1DApprox_beta (β J H : ℝ) :
    HasDerivAt (fun b ↦ cothOmega1DApprox b J H)
      (2 * Real.exp (2 * β * J) * (H * Real.sinh (2 * β * H) + J * Real.cosh (2 * β * H))) β := by
  have h1 : HasDerivAt (fun b ↦ 2 * b * H) (2 * H) β := by
    simpa only [id_eq, mul_one, one_mul] using ((hasDerivAt_id β).const_mul 2).mul_const H
  have h2 : HasDerivAt (fun b ↦ 2 * b * J) (2 * J) β := by
    simpa only [id_eq, mul_one, one_mul] using ((hasDerivAt_id β).const_mul 2).mul_const J
  simp_rw [cothOmega1DApprox_def]
  exact (h1.cosh.fun_mul h2.exp).congr_deriv (by ring)

/-- Inverse-temperature derivative of approximate dimensionless free energy:
$\frac{\partial}{\partial\beta}(\beta F)_a = U_a^{1\mathrm{D}} - H \mathcal{M}_a^{1\mathrm{D}}$. -/
theorem hasDerivAt_betaFreeEnergy1DApprox_beta (β J H : ℝ) :
    HasDerivAt (fun b ↦ betaFreeEnergy1DApprox b J H)
      (internalEnergy1DApprox β J H - H * mag1DApprox β J H) β := by
  have hpos : cothOmega1DApprox β J H + 1 ≠ 0 := by linarith [cothOmega1DApprox_pos β J H]
  have hlin : HasDerivAt (fun b ↦ b * J) J β := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id β).mul_const J
  simp_rw [betaFreeEnergy1DApprox_def]
  refine (hlin.sub (((hasDerivAt_cothOmega1DApprox_beta β J H).add_const 1).log hpos)).congr_deriv
    ?_
  rw [internalEnergy1DApprox_def, mag1DApprox_def, cothOmega1DApprox_def]; field_simp [hpos]; ring

private lemma hasDerivAt_internalEnergy1DApprox_beta_raw (β J H : ℝ) :
    HasDerivAt (fun b ↦ internalEnergy1DApprox b J H)
      (-2 * Real.exp (2 * β * J) *
          (2 * J ^ 2 * Real.cosh (2 * β * H) + 3 * J * H * Real.sinh (2 * β * H) +
            H ^ 2 * (Real.cosh (2 * β * H) + Real.exp (2 * β * J))) /
        (1 + cothOmega1DApprox β J H) ^ 2) β := by
  have hden : 1 + cothOmega1DApprox β J H ≠ 0 := by linarith [cothOmega1DApprox_pos β J H]
  have h1 : HasDerivAt (fun b ↦ 2 * b * H) (2 * H) β := by
    simpa only [id_eq, mul_one, one_mul] using ((hasDerivAt_id β).const_mul 2).mul_const H
  have h2 : HasDerivAt (fun b ↦ 2 * b * J) (2 * J) β := by
    simpa only [id_eq, mul_one, one_mul] using ((hasDerivAt_id β).const_mul 2).mul_const J
  have hcoth := hasDerivAt_cothOmega1DApprox_beta β J H
  have heq : (fun b ↦ internalEnergy1DApprox b J H) = fun b ↦
      (J * (1 - cothOmega1DApprox b J H) - H * (Real.sinh (2 * b * H) * Real.exp (2 * b * J))) /
        (1 + cothOmega1DApprox b J H) := by
    funext b; rw [internalEnergy1DApprox_def, mag1DApprox_def]; ring
  rw [heq]
  refine ((((hcoth.const_sub 1).const_mul J).fun_sub
    ((h1.sinh.fun_mul h2.exp).const_mul H)).fun_div (hcoth.const_add 1) hden).congr_deriv ?_
  rw [cothOmega1DApprox_def]; field_simp [hden]; rw [show J * 2 * β = 2 * β * J by ring]
  linear_combination -(H ^ 2 * Real.exp (2 * β * J)) * Real.cosh_sq_sub_sinh_sq (2 * β * H)

/-- Inverse-temperature derivative of approximate internal energy for $\beta \ne 0$:
$\frac{\partial U_a^{1\mathrm{D}}}{\partial\beta} = -C_a^{1\mathrm{D}} / \beta^2$. -/
theorem hasDerivAt_internalEnergy1DApprox_beta {β : ℝ} (hβ : β ≠ 0) (J H : ℝ) :
    HasDerivAt (fun b ↦ internalEnergy1DApprox b J H) (-specHeat1DApprox β J H / β ^ 2) β := by
  refine (hasDerivAt_internalEnergy1DApprox_beta_raw β J H).congr_deriv ?_
  rw [specHeat1DApprox_def]; field_simp [hβ]

/-- Specific-heat identity $-\beta^2 \partial_\beta U_a^{1\mathrm{D}} = C_a^{1\mathrm{D}}$. -/
theorem neg_beta_sq_mul_deriv_internalEnergy1DApprox_beta (β J H : ℝ) :
    -β ^ 2 * deriv (fun b ↦ internalEnergy1DApprox b J H) β = specHeat1DApprox β J H := by
  rw [(hasDerivAt_internalEnergy1DApprox_beta_raw β J H).deriv, specHeat1DApprox_def]; ring

end Derivatives1DApprox

/-! ### Zero-coupling ($J = 0$) exact coincidence -/

section ZeroCouplingCoincidence1D

private lemma secVarphi1D_zero_coupling (β H : ℝ) :
    secVarphi1D β 0 H = Real.cosh (β * H) := by
  rw [secVarphi1D_def, mul_zero, Real.exp_zero, mul_one,
    show 1 + Real.sinh (β * H) ^ 2 = Real.cosh (β * H) ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq (β * H)],
    Real.sqrt_sq (Real.cosh_pos _).le]

private lemma one_add_cosh_two_mul (x : ℝ) : 1 + Real.cosh (2 * x) = 2 * Real.cosh x ^ 2 := by
  rw [Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq x]

/-- Exact 1D dimensionless free energy at $J = 0$. -/
theorem betaFreeEnergy1DExact_zero_coupling (β H : ℝ) :
    betaFreeEnergy1DExact β 0 H = -Real.log (2 * Real.cosh (β * H)) := by
  rw [betaFreeEnergy1DExact_eq_neg_log_eigenvalueMax1D, eigenvalueMax1D_def,
    show √(Real.exp (2 * β * 0) * Real.sinh (β * H) ^ 2 + Real.exp (-2 * β * 0)) =
      Real.cosh (β * H) by
      simp only [mul_zero, Real.exp_zero, one_mul,
        show Real.sinh (β * H) ^ 2 + 1 = Real.cosh (β * H) ^ 2 by
          linarith [Real.cosh_sq_sub_sinh_sq (β * H)],
        Real.sqrt_sq (Real.cosh_pos _).le],
    mul_zero, Real.exp_zero, one_mul, ← two_mul]

/-- Relation between approximate and exact dimensionless free energies at $J = 0$. -/
theorem betaFreeEnergy1DApprox_zero_coupling (β H : ℝ) :
    betaFreeEnergy1DApprox β 0 H = 2 * betaFreeEnergy1DExact β 0 H + Real.log 2 := by
  rw [betaFreeEnergy1DApprox_def, cothOmega1DApprox_def, mul_zero, zero_sub,
    show 2 * β * 0 = 0 by ring, Real.exp_zero, mul_one, add_comm (Real.cosh (2 * β * H)) 1,
    show 2 * β * H = 2 * (β * H) by ring, one_add_cosh_two_mul,
    Real.log_mul two_ne_zero (pow_pos (Real.cosh_pos _) 2).ne', Real.log_pow,
    betaFreeEnergy1DExact_zero_coupling, Real.log_mul two_ne_zero (Real.cosh_pos _).ne']
  push_cast; ring

/-- At $J = 0$, `mag1DExact` equals `idealParamagnetMag`. -/
theorem mag1DExact_zero_coupling_eq_idealParamagnet (β H : ℝ) :
    mag1DExact β 0 H = idealParamagnetMag β H := by
  rw [mag1DExact_def, sinVarphi1D_def, secVarphi1D_zero_coupling, mul_zero, Real.exp_zero,
    mul_one, idealParamagnetMag_def, Real.tanh_eq_sinh_div_cosh]

/-- At $J = 0$, `susc1DExact` equals `idealParamagnetSusc`. -/
theorem susc1DExact_zero_coupling_eq_idealParamagnet (β H : ℝ) :
    susc1DExact β 0 H = idealParamagnetSusc β H := by
  rw [susc1DExact_def, cosVarphi1D_def, cothOmega1D_def, secVarphi1D_zero_coupling, mul_zero,
    Real.exp_zero, mul_one, div_self (Real.cosh_pos _).ne', mul_one, idealParamagnetSusc_def]; ring

/-- At $J = 0$, `internalEnergy1DExact` equals `idealParamagnetEnergy`. -/
theorem internalEnergy1DExact_zero_coupling_eq_idealParamagnet (β H : ℝ) :
    internalEnergy1DExact β 0 H = idealParamagnetEnergy β H := by
  rw [internalEnergy1DExact_def, zero_mul, zero_sub, mag1DExact_zero_coupling_eq_idealParamagnet,
    idealParamagnetMag_def, idealParamagnetEnergy_def]; ring

/-- At $J = 0$, `specHeat1DExact` equals `idealParamagnetSpecHeat`. -/
theorem specHeat1DExact_zero_coupling_eq_idealParamagnet (β H : ℝ) :
    specHeat1DExact β 0 H = idealParamagnetSpecHeat β H := by
  rw [specHeat1DExact_def, cosVarphi1D_def, cothOmega1D_def, secVarphi1D_zero_coupling]
  simp only [mul_zero, Real.exp_zero, mul_one, div_self (Real.cosh_pos _).ne', zero_pow two_ne_zero,
    zero_mul, zero_div, zero_add, add_zero]
  rw [idealParamagnetSpecHeat_def]; ring

/-- At $J = 0$, `mag1DApprox` coincides identically with `mag1DExact`. -/
theorem mag1DApprox_zero_coupling_eq_exact (β H : ℝ) :
    mag1DApprox β 0 H = mag1DExact β 0 H := by
  have hc := (Real.cosh_pos (β * H)).ne'
  rw [mag1DApprox_def, cothOmega1DApprox_def, mul_zero, Real.exp_zero, mul_one, mul_one,
    show 2 * β * H = 2 * (β * H) by ring, one_add_cosh_two_mul, Real.sinh_two_mul,
    mag1DExact_zero_coupling_eq_idealParamagnet, idealParamagnetMag_def, Real.tanh_eq_sinh_div_cosh]
  field_simp [hc]

/-- At $J = 0$, `susc1DApprox` coincides identically with `susc1DExact`. -/
theorem susc1DApprox_zero_coupling_eq_exact (β H : ℝ) :
    susc1DApprox β 0 H = susc1DExact β 0 H := by
  have hc := (Real.cosh_pos (β * H)).ne'
  rw [susc1DApprox_def, cothOmega1DApprox_def, susc1DExact_zero_coupling_eq_idealParamagnet,
    idealParamagnetSusc_def]
  simp only [mul_zero, Real.exp_zero, mul_one]
  rw [show 2 * β * H = 2 * (β * H) by ring, one_add_cosh_two_mul]; field_simp [hc]

/-- At $J = 0$, `internalEnergy1DApprox` coincides identically with `internalEnergy1DExact`. -/
theorem internalEnergy1DApprox_zero_coupling_eq_exact (β H : ℝ) :
    internalEnergy1DApprox β 0 H = internalEnergy1DExact β 0 H := by
  rw [internalEnergy1DApprox_def, zero_mul, zero_div, zero_sub,
    mag1DApprox_zero_coupling_eq_exact, mag1DExact_zero_coupling_eq_idealParamagnet,
    internalEnergy1DExact_zero_coupling_eq_idealParamagnet, idealParamagnetEnergy_def,
    idealParamagnetMag_def]; ring

/-- At $J = 0$, `specHeat1DApprox` coincides identically with `specHeat1DExact`. -/
theorem specHeat1DApprox_zero_coupling_eq_exact (β H : ℝ) :
    specHeat1DApprox β 0 H = specHeat1DExact β 0 H := by
  have hc := (Real.cosh_pos (β * H)).ne'
  rw [specHeat1DApprox_def, cothOmega1DApprox_def, specHeat1DExact_zero_coupling_eq_idealParamagnet,
    idealParamagnetSpecHeat_def]
  simp only [mul_zero, Real.exp_zero, mul_one, zero_pow two_ne_zero, zero_mul, zero_add]
  rw [add_comm (Real.cosh (2 * β * H)) 1, show 2 * β * H = 2 * (β * H) by ring,
    one_add_cosh_two_mul]; field_simp [hc]

/-- At $J = 0$, `mag1DApprox` equals `idealParamagnetMag`. -/
theorem mag1DApprox_zero_coupling_eq_idealParamagnet (β H : ℝ) :
    mag1DApprox β 0 H = idealParamagnetMag β H :=
  (mag1DApprox_zero_coupling_eq_exact β H).trans (mag1DExact_zero_coupling_eq_idealParamagnet β H)
/-- At $J = 0$, `susc1DApprox` equals `idealParamagnetSusc`. -/
theorem susc1DApprox_zero_coupling_eq_idealParamagnet (β H : ℝ) :
    susc1DApprox β 0 H = idealParamagnetSusc β H :=
  (susc1DApprox_zero_coupling_eq_exact β H).trans (susc1DExact_zero_coupling_eq_idealParamagnet β H)
/-- At $J = 0$, `internalEnergy1DApprox` equals `idealParamagnetEnergy`. -/
theorem internalEnergy1DApprox_zero_coupling_eq_idealParamagnet (β H : ℝ) :
    internalEnergy1DApprox β 0 H = idealParamagnetEnergy β H :=
  (internalEnergy1DApprox_zero_coupling_eq_exact β H).trans
    (internalEnergy1DExact_zero_coupling_eq_idealParamagnet β H)
/-- At $J = 0$, `specHeat1DApprox` equals `idealParamagnetSpecHeat`. -/
theorem specHeat1DApprox_zero_coupling_eq_idealParamagnet (β H : ℝ) :
    specHeat1DApprox β 0 H = idealParamagnetSpecHeat β H :=
  (specHeat1DApprox_zero_coupling_eq_exact β H).trans
    (specHeat1DExact_zero_coupling_eq_idealParamagnet β H)

end ZeroCouplingCoincidence1D

end Papers.arxiv_2607_16735
