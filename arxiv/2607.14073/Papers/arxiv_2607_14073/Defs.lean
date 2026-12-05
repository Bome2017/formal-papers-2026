module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Jangid, Soumyabrata Saha, Kapil
   Sharma, Jitendra Kethepalli, Benjamin Guiselin, Jacopo De Nardis, Tridib Sadhu, "An exactly
   solvable macroscopic fluctuation theory of single-file diffusion", arXiv:2607.14073 (v1),
   https://arxiv.org/abs/2607.14073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Core Definitions for Macroscopic Fluctuation Theory of Single-File Diffusion

Foundational definitions and analytic API for the macroscopic fluctuation theory (MFT) of
extended Brownian hard rods (BHR) and multi-site symmetric simple exclusion processes (M-SSEP).

## Main declarations

- `hardRodDiffusivity`, `hardRodMobility`, `pointParticleDiffusivity`, `pointParticleMobility`:
  transport coefficients $D_a(\rho) = (1 - a\rho)^{-2}$ and $\sigma_a(\rho) = 2\rho$ and their
  zero-size point-particle limit $a = 0$.
- `mssepDiffusivity`, `mssepMobility`: transport coefficients $D_M(\rho) = (1 - M\rho)^{-2}$ and
  $\sigma_M(\rho) = 2\rho(1 - (M + 1)\rho)/(1 - M\rho)$ for the multi-site exclusion process.
- `renormDensity`, `invRenormDensity`: the bijection $r = \rho / (1 - a\rho)$ and
  $\rho = r / (1 + ar)$ mapping hard-rod densities to point-particle densities.
- `erfcHalf`, `erfcHalfTail`: the error-function kernel $H(u) = \frac{1}{2}\mathrm{erfc}(u/2)$
  and its improper upper tail integral $\int_\xi^\infty H(u)\,\mathrm{d}u$, together with their
  reflection identities, derivatives, Gaussian tail bounds, and exact values at the origin.
- `integratedCurrent`, `localHeight`, `IsTracerPosition`: the macroscopic integrated-current,
  local-height, and implicit tracer-position observables on density trajectories.
- `mftHamiltonianDensity`, `mftActionDensity`, `initialFreeEnergyIntegrand`, `gcemsConstant`:
  the MSRJD dynamical action density, initial free-energy integrand, and
  Gallavotti–Cohen–Evans–Morriss fluctuation-symmetry constants.

## Source correspondence

- `arXiv:2607.14073v1` (`letter.tex`, Eqs. (2)–(5), (7)–(8), (E.1), (E.9)–(E.10), End Matter;
  `supplement.tex`, Sections 1–3).

## Formalization notes

None in this module; see `Papers/arxiv_2607_14073/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14073

open MeasureTheory Set Filter Topology Real
open scoped Interval

/-! ## Transport Coefficients & Renormalized Density Bijection -/

/-- Diffusivity $D_a(\rho) = (1 - a\rho)^{-2}$ of Brownian hard rods of length $a$ at density
$\rho$ (`letter.tex`, Eq. (5)). -/
def hardRodDiffusivity (a ρ : ℝ) : ℝ :=
  1 / (1 - a * ρ) ^ 2

theorem hardRodDiffusivity_def (a ρ : ℝ) :
    hardRodDiffusivity a ρ = 1 / (1 - a * ρ) ^ 2 := by
  rw [hardRodDiffusivity]

@[simp]
theorem hardRodDiffusivity_zero (ρ : ℝ) : hardRodDiffusivity 0 ρ = 1 := by
  simp [hardRodDiffusivity_def]

/-- Mobility $\sigma_a(\rho) = 2\rho$ of Brownian hard rods (`letter.tex`, Eq. (5)). -/
def hardRodMobility (ρ : ℝ) : ℝ :=
  2 * ρ

theorem hardRodMobility_def (ρ : ℝ) : hardRodMobility ρ = 2 * ρ := by
  rw [hardRodMobility]

/-- Point-particle diffusivity $D_0(r) = 1$ (`letter.tex`, point-particle mapping). -/
def pointParticleDiffusivity (_r : ℝ) : ℝ :=
  1

@[simp]
theorem pointParticleDiffusivity_apply (r : ℝ) : pointParticleDiffusivity r = 1 := by
  rw [pointParticleDiffusivity]

/-- Point-particle mobility $\sigma_0(r) = 2r$ (`letter.tex`, point-particle mapping). -/
def pointParticleMobility (r : ℝ) : ℝ :=
  2 * r

theorem pointParticleMobility_def (r : ℝ) : pointParticleMobility r = 2 * r := by
  rw [pointParticleMobility]

/-- Multi-site symmetric simple exclusion process (M-SSEP) diffusivity
$D_M(\rho) = (1 - M\rho)^{-2}$ (`letter.tex`, End Matter). -/
def mssepDiffusivity (M ρ : ℝ) : ℝ :=
  1 / (1 - M * ρ) ^ 2

theorem mssepDiffusivity_def (M ρ : ℝ) : mssepDiffusivity M ρ = 1 / (1 - M * ρ) ^ 2 := by
  rw [mssepDiffusivity]

/-- Multi-site symmetric simple exclusion process (M-SSEP) mobility
$\sigma_M(\rho) = 2\rho(1 - (M + 1)\rho)/(1 - M\rho)$ (`letter.tex`, End Matter). -/
def mssepMobility (M ρ : ℝ) : ℝ :=
  2 * ρ * (1 - (M + 1) * ρ) / (1 - M * ρ)

theorem mssepMobility_def (M ρ : ℝ) :
    mssepMobility M ρ = 2 * ρ * (1 - (M + 1) * ρ) / (1 - M * ρ) := by
  rw [mssepMobility]

@[simp]
theorem mssepMobility_zero (ρ : ℝ) : mssepMobility 0 ρ = 2 * ρ * (1 - ρ) := by
  simp [mssepMobility_def]

/-- Renormalized point-particle density $r = \rho / (1 - a\rho)$ (`letter.tex`, Eq. (9b);
`supplement.tex`, Eq. (5)). -/
def renormDensity (a ρ : ℝ) : ℝ :=
  ρ / (1 - a * ρ)

theorem renormDensity_def (a ρ : ℝ) : renormDensity a ρ = ρ / (1 - a * ρ) := by
  rw [renormDensity]

@[simp]
theorem renormDensity_zero_left (ρ : ℝ) : renormDensity 0 ρ = ρ := by
  simp [renormDensity_def]

@[simp]
theorem renormDensity_zero_right (a : ℝ) : renormDensity a 0 = 0 := by
  simp [renormDensity_def]

/-- Inverse renormalized density $\rho = r / (1 + ar)$ mapping point-particle density back to
hard-rod density (`letter.tex`, Optimal trajectory; `supplement.tex`, Eq. (5)). -/
def invRenormDensity (a r : ℝ) : ℝ :=
  r / (1 + a * r)

theorem invRenormDensity_def (a r : ℝ) : invRenormDensity a r = r / (1 + a * r) := by
  rw [invRenormDensity]

@[simp]
theorem invRenormDensity_zero_left (r : ℝ) : invRenormDensity 0 r = r := by
  simp [invRenormDensity_def]

@[simp]
theorem invRenormDensity_zero_right (a : ℝ) : invRenormDensity a 0 = 0 := by
  simp [invRenormDensity_def]

/-- Fundamental Jacobian relation $1 + a \cdot \mathrm{renormDensity}(a, \rho) = (1 - a\rho)^{-1}$
when $1 - a\rho \ne 0$. -/
theorem one_add_mul_renormDensity {a ρ : ℝ} (h : 1 - a * ρ ≠ 0) :
    1 + a * renormDensity a ρ = (1 - a * ρ)⁻¹ := by
  rw [renormDensity_def]
  field_simp [h]
  ring

/-- Dual Jacobian relation $1 - a \cdot \mathrm{invRenormDensity}(a, r) = (1 + ar)^{-1}$
when $1 + ar \ne 0$. -/
theorem one_sub_mul_invRenormDensity {a r : ℝ} (h : 1 + a * r ≠ 0) :
    1 - a * invRenormDensity a r = (1 + a * r)⁻¹ := by
  rw [invRenormDensity_def]
  field_simp [h]
  ring

/-- Left inverse property $\rho = r / (1 + ar)$ for $r = \rho / (1 - a\rho)$ when $1 - a\rho \ne 0$.
-/
theorem invRenormDensity_renormDensity {a ρ : ℝ} (h : 1 - a * ρ ≠ 0) :
    invRenormDensity a (renormDensity a ρ) = ρ := by
  rw [invRenormDensity_def, renormDensity_def]
  have h1 : 1 + a * (ρ / (1 - a * ρ)) = (1 - a * ρ)⁻¹ := by
    field_simp [h]
    ring
  rw [h1, div_inv_eq_mul, div_mul_cancel₀ _ h]

/-- Right inverse property $r = \rho / (1 - a\rho)$ for $\rho = r / (1 + ar)$ when $1 + ar \ne 0$.
-/
theorem renormDensity_invRenormDensity {a r : ℝ} (h : 1 + a * r ≠ 0) :
    renormDensity a (invRenormDensity a r) = r := by
  rw [renormDensity_def, invRenormDensity_def]
  have h1 : 1 - a * (r / (1 + a * r)) = (1 + a * r)⁻¹ := by
    field_simp [h]
    ring
  rw [h1, div_inv_eq_mul, div_mul_cancel₀ _ h]

/-- Positivity of $1 - a\rho$ from $1 + ar > 0$ under $\rho = r / (1 + ar)$. -/
theorem one_sub_mul_invRenormDensity_pos {a r : ℝ} (h : 0 < 1 + a * r) :
    0 < 1 - a * invRenormDensity a r := by
  rw [one_sub_mul_invRenormDensity h.ne']
  exact inv_pos.mpr h

/-- Positivity of $1 + ar$ from $1 - a\rho > 0$ under $r = \rho / (1 - a\rho)$. -/
theorem one_add_mul_renormDensity_pos {a ρ : ℝ} (h : 0 < 1 - a * ρ) :
    0 < 1 + a * renormDensity a ρ := by
  rw [one_add_mul_renormDensity h.ne']
  exact inv_pos.mpr h

/-- Step density profile $\bar{\rho}(x) = \bar{\rho}_- \mathbf{1}_{x < 0} + \bar{\rho}_+
\mathbf{1}_{0 \le x}$ (`letter.tex`, Model and setup). -/
def stepProfile (ρMinus ρPlus x : ℝ) : ℝ :=
  if x < 0 then ρMinus else ρPlus

theorem stepProfile_def (ρMinus ρPlus x : ℝ) :
    stepProfile ρMinus ρPlus x = if x < 0 then ρMinus else ρPlus := by
  rw [stepProfile]

@[simp]
theorem stepProfile_of_neg {ρMinus ρPlus x : ℝ} (hx : x < 0) :
    stepProfile ρMinus ρPlus x = ρMinus := by
  simp [stepProfile_def, hx]

@[simp]
theorem stepProfile_of_nonneg {ρMinus ρPlus x : ℝ} (hx : 0 ≤ x) :
    stepProfile ρMinus ρPlus x = ρPlus := by
  simp [stepProfile_def, hx]

/-- Renormalizing a step profile yields a step profile with renormalized left/right densities. -/
theorem renormDensity_stepProfile (a ρMinus ρPlus x : ℝ) :
    renormDensity a (stepProfile ρMinus ρPlus x) =
      stepProfile (renormDensity a ρMinus) (renormDensity a ρPlus) x := by
  by_cases hx : x < 0
  · simp [hx]
  · simp [not_lt.mp hx]

/-! ## Error-Function Kernel $H(u) = \frac{1}{2}\mathrm{erfc}(u / 2)$ & Tail Integral -/

/-- The complementary error-function kernel $H(u) = \frac{1}{2}\mathrm{erfc}(u/2)$
(`letter.tex`, Eq. (3)). -/
def erfcHalf (u : ℝ) : ℝ :=
  (1 / 2) * TauCeti.Real.erfc (u / 2)

theorem erfcHalf_def (u : ℝ) : erfcHalf u = (1 / 2) * TauCeti.Real.erfc (u / 2) := by
  rw [erfcHalf]

@[simp]
theorem erfcHalf_zero : erfcHalf 0 = 1 / 2 := by
  simp [erfcHalf_def]

@[simp]
theorem erfcHalf_neg (u : ℝ) : erfcHalf (-u) = 1 - erfcHalf u := by
  rw [erfcHalf_def, erfcHalf_def, neg_div, TauCeti.Real.erfc_neg]
  ring

theorem erfcHalf_add_neg (u : ℝ) : erfcHalf u + erfcHalf (-u) = 1 := by
  rw [erfcHalf_neg]; ring

theorem erfcHalf_pos (u : ℝ) : 0 < erfcHalf u := by
  rw [erfcHalf_def]
  linarith [TauCeti.Real.erfc_pos (u / 2)]

theorem erfcHalf_lt_one (u : ℝ) : erfcHalf u < 1 := by
  rw [erfcHalf_def]
  linarith [TauCeti.Real.erfc_lt_two (u / 2)]

theorem erfcHalf_nonneg (u : ℝ) : 0 ≤ erfcHalf u :=
  (erfcHalf_pos u).le

theorem erfcHalf_le_one (u : ℝ) : erfcHalf u ≤ 1 :=
  (erfcHalf_lt_one u).le

/-- Derivative $H'(u) = -\frac{1}{2\sqrt{\pi}}\mathrm{e}^{-u^2/4}$. -/
theorem hasDerivAt_erfcHalf (u : ℝ) :
    HasDerivAt erfcHalf (-(1 / (2 * √π) * Real.exp (-u ^ 2 / 4))) u := by
  have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) u := (hasDerivAt_id u).div_const 2
  have h2 := (TauCeti.Real.hasDerivAt_erfc (u / 2)).comp u h1
  have h3 := h2.const_mul (1 / 2 : ℝ)
  convert h3 using 1
  · ext x; rfl
  · have hsq : -(u / 2) ^ 2 = -u ^ 2 / 4 := by ring
    rw [hsq]
    ring

theorem differentiable_erfcHalf : Differentiable ℝ erfcHalf :=
  fun u => (hasDerivAt_erfcHalf u).differentiableAt

@[fun_prop]
theorem continuous_erfcHalf : Continuous erfcHalf :=
  differentiable_erfcHalf.continuous

theorem strictAnti_erfcHalf : StrictAnti erfcHalf := by
  intro a b hab
  rw [erfcHalf_def, erfcHalf_def]
  exact mul_lt_mul_of_pos_left (TauCeti.Real.strictAnti_erfc (by linarith)) (by positivity)

theorem tendsto_erfcHalf_atTop : Tendsto erfcHalf atTop (𝓝 0) := by
  rw [funext erfcHalf_def]
  have h := (TauCeti.Real.tendsto_erfc_atTop.comp
    (tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < 2))).const_mul (1 / 2 : ℝ)
  simpa using h

theorem tendsto_erfcHalf_atBot : Tendsto erfcHalf atBot (𝓝 1) := by
  rw [funext erfcHalf_def]
  have h := (TauCeti.Real.tendsto_erfc_atBot.comp
    (tendsto_id.atBot_div_const (by positivity : (0 : ℝ) < 2))).const_mul (1 / 2 : ℝ)
  simpa using h

/-- Gaussian upper bound $\mathrm{erfc}(x) \le \mathrm{e}^{-x^2}$ for $x \ge 0$. -/
private theorem erfc_le_exp_neg_sq {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.Real.erfc x ≤ Real.exp (-x ^ 2) := by
  have h_le : ∀ t : ℝ, 0 ≤ t →
      Real.exp (-(x + t) ^ 2) ≤ Real.exp (-x ^ 2) * Real.exp (-t ^ 2) := by
    intro t ht
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have h_int_base : IntegrableOn (fun s : ℝ => Real.exp (-s ^ 2)) (Ioi x) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Ioi x)
  have h_int0 : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn (s := Ioi 0)
  have h_int1 : IntegrableOn (fun t : ℝ => Real.exp (-(x + t) ^ 2)) (Ioi 0) := by
    refine (h_int0.const_mul (Real.exp (-x ^ 2))).mono'
      (by fun_prop : Continuous fun t : ℝ => Real.exp (-(x + t) ^ 2)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact h_le t ht.out.le
  have h_int2 : IntegrableOn (fun t : ℝ => Real.exp (-x ^ 2) * Real.exp (-t ^ 2)) (Ioi 0) :=
    h_int0.const_mul (Real.exp (-x ^ 2))
  have h_mono : ∫ t in Ioi (0 : ℝ), Real.exp (-(x + t) ^ 2) ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-x ^ 2) * Real.exp (-t ^ 2) :=
    setIntegral_mono_on h_int1 h_int2 measurableSet_Ioi fun t ht => h_le t ht.out.le
  have h_shift_eq : ∫ t in Ioi (0 : ℝ), Real.exp (-(x + t) ^ 2) =
      ∫ s in Ioi x, Real.exp (-s ^ 2) := by
    have h_lim1 : Tendsto (fun b : ℝ => ∫ t in (0 : ℝ)..b, Real.exp (-(x + t) ^ 2))
        atTop (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-(x + t) ^ 2))) :=
      intervalIntegral_tendsto_integral_Ioi 0 h_int1 tendsto_id
    have h_lim2 : Tendsto (fun b : ℝ => ∫ s in x..(x + b), Real.exp (-s ^ 2))
        atTop (𝓝 (∫ s in Ioi x, Real.exp (-s ^ 2))) :=
      intervalIntegral_tendsto_integral_Ioi x h_int_base (tendsto_const_nhds.add_atTop tendsto_id)
    have h_congr : (fun b : ℝ => ∫ t in (0 : ℝ)..b, Real.exp (-(x + t) ^ 2)) =
        (fun b : ℝ => ∫ s in x..(x + b), Real.exp (-s ^ 2)) := by
      ext b
      simpa [add_zero] using
        intervalIntegral.integral_comp_add_left (fun s : ℝ => Real.exp (-s ^ 2)) x (a := 0) (b := b)
    rw [h_congr] at h_lim1
    exact tendsto_nhds_unique h_lim1 h_lim2
  have h_gauss0 : ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) = √π / 2 := by
    simpa using integral_gaussian_Ioi 1
  have h_split : (∫ s in Ioi (0 : ℝ), Real.exp (-s ^ 2)) =
      (∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2)) + ∫ s in Ioi x, Real.exp (-s ^ 2) := by
    have h_ioc : IntegrableOn (fun s : ℝ => Real.exp (-s ^ 2)) (Ioc 0 x) :=
      (by fun_prop : Continuous fun s : ℝ => Real.exp (-s ^ 2)).integrableOn_Ioc
    have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h_ioc h_int_base
    rw [Ioc_union_Ioi_eq_Ioi hx, ← intervalIntegral.integral_of_le hx] at hu
    exact hu
  have h_erfc_eq : TauCeti.Real.erfc x = (2 / √π) * ∫ s in Ioi x, Real.exp (-s ^ 2) := by
    rw [TauCeti.Real.erfc_def, TauCeti.Real.erf_def]
    have hπ : √π ≠ 0 := by positivity
    have h_tail : (∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2)) =
        √π / 2 - ∫ s in Ioi x, Real.exp (-s ^ 2) := by linarith
    rw [h_tail]
    field_simp [hπ]
    ring
  rw [h_erfc_eq]
  rw [integral_const_mul, h_gauss0, h_shift_eq] at h_mono
  have hπ_pos : 0 < 2 / √π := by positivity
  calc (2 / √π) * ∫ s in Ioi x, Real.exp (-s ^ 2)
      ≤ (2 / √π) * (Real.exp (-x ^ 2) * (√π / 2)) := mul_le_mul_of_nonneg_left h_mono hπ_pos.le
    _ = Real.exp (-x ^ 2) := by
        have hπ : √π ≠ 0 := by positivity
        field_simp [hπ]

/-- Gaussian upper bound $H(u) \le \frac{1}{2}\mathrm{e}^{-u^2/4}$ for $u \ge 0$. -/
theorem erfcHalf_le_half_exp_neg_sq {u : ℝ} (hu : 0 ≤ u) :
    erfcHalf u ≤ (1 / 2) * Real.exp (-u ^ 2 / 4) := by
  rw [erfcHalf_def]
  have h := erfc_le_exp_neg_sq (by linarith : 0 ≤ u / 2)
  have hsq : -(u / 2) ^ 2 = -u ^ 2 / 4 := by ring
  rw [hsq] at h
  linarith

/-- Improper integrability of $H(u)$ on $(\xi, \infty)$ for every $\xi \in \mathbb{R}$. -/
theorem integrableOn_erfcHalf_Ioi (ξ : ℝ) : IntegrableOn erfcHalf (Ioi ξ) := by
  have h_pos_int : IntegrableOn erfcHalf (Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun u : ℝ => (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) (Ioi 0) :=
      ((integrable_exp_neg_mul_sq (b := 1 / 4) (by positivity)).integrableOn).const_mul (1 / 2 : ℝ)
    refine hdom.mono' continuous_erfcHalf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (erfcHalf_nonneg u)]
    have h_ub := erfcHalf_le_half_exp_neg_sq hu.out.le
    rwa [show -u ^ 2 / 4 = -(1 / 4 : ℝ) * u ^ 2 by ring] at h_ub
  rcases le_total 0 ξ with hξ | hξ
  · exact h_pos_int.mono_set (Ioi_subset_Ioi hξ)
  · have h_ic : IntegrableOn erfcHalf (Ioc ξ 0) := continuous_erfcHalf.integrableOn_Ioc
    rw [← Ioc_union_Ioi_eq_Ioi hξ]
    exact h_ic.union h_pos_int

/-- The improper tail integral $\int_\xi^\infty H(u)\,\mathrm{d}u$ appearing in the SCGFs
(`letter.tex`, Eq. (3)). -/
def erfcHalfTail (ξ : ℝ) : ℝ :=
  ∫ u in Ioi ξ, erfcHalf u

theorem erfcHalfTail_def (ξ : ℝ) : erfcHalfTail ξ = ∫ u in Ioi ξ, erfcHalf u := by
  rw [erfcHalfTail]

theorem erfcHalfTail_pos (ξ : ℝ) : 0 < erfcHalfTail ξ := by
  rw [erfcHalfTail_def]
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun u => erfcHalf_nonneg u) (integrableOn_erfcHalf_Ioi ξ)]
  have hsupp : Function.support erfcHalf ∩ Ioi ξ = Ioi ξ := by
    ext u
    simp [(erfcHalf_pos u).ne']
  rw [hsupp, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- Splitting identity $\int_a^\infty H(u)\,\mathrm{d}u = \int_a^b H(u)\,\mathrm{d}u +
\int_b^\infty H(u)\,\mathrm{d}u$. -/
theorem erfcHalfTail_eq_intervalIntegral_add (a b : ℝ) :
    erfcHalfTail a = (∫ u in a..b, erfcHalf u) + erfcHalfTail b := by
  rw [erfcHalfTail_def, erfcHalfTail_def]
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab, ← Ioc_union_Ioi_eq_Ioi hab]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      continuous_erfcHalf.integrableOn_Ioc (integrableOn_erfcHalf_Ioi b)
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hba,
      ← Ioc_union_Ioi_eq_Ioi hba,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        continuous_erfcHalf.integrableOn_Ioc (integrableOn_erfcHalf_Ioi a)]
    ring

/-- Reflection identity $\int_{-\xi}^\infty H(u)\,\mathrm{d}u - \int_\xi^\infty H(u)\,\mathrm{d}u =
\xi$ used in the Gallavotti–Cohen fluctuation symmetry. -/
theorem erfcHalfTail_neg_sub (ξ : ℝ) :
    erfcHalfTail (-ξ) - erfcHalfTail ξ = ξ := by
  rw [erfcHalfTail_eq_intervalIntegral_add (-ξ) ξ]
  have h_even : (∫ u in (-ξ)..ξ, erfcHalf u) = ξ := by
    have h_sym := intervalIntegral.integral_comp_neg (a := -ξ) (b := ξ) erfcHalf
    simp only [neg_neg] at h_sym
    have h_add : (∫ u in (-ξ)..ξ, erfcHalf u) + (∫ u in (-ξ)..ξ, erfcHalf (-u)) =
        ∫ u in (-ξ)..ξ, (erfcHalf u + erfcHalf (-u)) :=
      (intervalIntegral.integral_add (continuous_erfcHalf.intervalIntegrable _ _)
        ((continuous_erfcHalf.comp continuous_neg).intervalIntegrable _ _)).symm
    simp only [erfcHalf_add_neg, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h_add
    linarith
  linarith

/-- Derivative $\frac{\mathrm{d}}{\mathrm{d}\xi}\int_\xi^\infty H(u)\,\mathrm{d}u = -H(\xi)$. -/
theorem hasDerivAt_erfcHalfTail (ξ : ℝ) :
    HasDerivAt erfcHalfTail (-erfcHalf ξ) ξ := by
  have h1 : ∀ x : ℝ, erfcHalfTail x = erfcHalfTail 0 - ∫ u in (0 : ℝ)..x, erfcHalf u := by
    intro x
    have := erfcHalfTail_eq_intervalIntegral_add 0 x
    linarith
  rw [funext h1]
  exact (continuous_erfcHalf.integral_hasStrictDerivAt 0 ξ).hasDerivAt.const_sub (erfcHalfTail 0)

theorem differentiable_erfcHalfTail : Differentiable ℝ erfcHalfTail :=
  fun ξ => (hasDerivAt_erfcHalfTail ξ).differentiableAt

@[fun_prop]
theorem continuous_erfcHalfTail : Continuous erfcHalfTail :=
  differentiable_erfcHalfTail.continuous

theorem strictAnti_erfcHalfTail : StrictAnti erfcHalfTail :=
  strictAnti_of_hasDerivAt_neg hasDerivAt_erfcHalfTail fun ξ => neg_lt_zero.mpr (erfcHalf_pos ξ)

/-- Exact value $\int_0^\infty H(u)\,\mathrm{d}u = 1 / \sqrt{\pi}$ (`letter.tex`, Eqs. (E.5)–(E.6)).
-/
theorem erfcHalfTail_zero : erfcHalfTail 0 = 1 / √π := by
  have h_ibp : ∀ b : ℝ, 0 ≤ b →
      (∫ u in (0 : ℝ)..b, erfcHalf u) =
        b * erfcHalf b + (1 / √π) * (1 - Real.exp (-b ^ 2 / 4)) := by
    intro b _
    have h_deriv : ∀ u ∈ uIcc (0 : ℝ) b,
        HasDerivAt (fun x : ℝ => x * erfcHalf x - (1 / √π) * Real.exp (-x ^ 2 / 4))
          (erfcHalf u) u := by
      intro u _
      have hd1 : HasDerivAt (fun x : ℝ => x * erfcHalf x)
          (1 * erfcHalf u + u * (-(1 / (2 * √π) * Real.exp (-u ^ 2 / 4)))) u :=
        (hasDerivAt_id u).mul (hasDerivAt_erfcHalf u)
      have hd2 : HasDerivAt (fun x : ℝ => (1 / √π) * Real.exp (-x ^ 2 / 4))
          ((1 / √π) * (Real.exp (-u ^ 2 / 4) * (-2 * u / 4))) u := by
        have hinner : HasDerivAt (fun x : ℝ => -x ^ 2 / 4) (-2 * u / 4) u := by
          convert ((hasDerivAt_pow 2 u).neg.div_const 4) using 1
          ring
        exact (Real.hasDerivAt_exp _).comp u hinner |>.const_mul (1 / √π)
      convert hd1.sub hd2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv
      (continuous_erfcHalf.intervalIntegrable 0 b)]
    simp only [zero_mul, zero_sub]
    have hz : -(0 : ℝ) ^ 2 / 4 = 0 := by ring
    rw [hz, Real.exp_zero]
    ring
  have h_tendsto_int : Tendsto (fun b : ℝ => ∫ u in (0 : ℝ)..b, erfcHalf u)
      atTop (𝓝 (erfcHalfTail 0)) :=
    intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_erfcHalf_Ioi 0) tendsto_id
  have h_tendsto_rhs : Tendsto
      (fun b : ℝ => b * erfcHalf b + (1 / √π) * (1 - Real.exp (-b ^ 2 / 4)))
      atTop (𝓝 (1 / √π)) := by
    have h_b_erfc : Tendsto (fun b : ℝ => b * erfcHalf b) atTop (𝓝 0) := by
      have h_exp : Tendsto (fun b : ℝ => Real.exp (-(1 / 4 : ℝ) * b ^ 2) * b) atTop (𝓝 0) := by
        have h_lim := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have h_scale : Tendsto (fun b : ℝ => (1 / 4 : ℝ) * b ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by positivity)
        have h_sq : Tendsto (fun b : ℝ =>
            ((1 / 4 : ℝ) * b ^ 2) ^ 1 * Real.exp (-((1 / 4 : ℝ) * b ^ 2))) atTop (𝓝 0) :=
          h_lim.comp h_scale
        have h_bound : ∀ᶠ b : ℝ in atTop,
            Real.exp (-(1 / 4 : ℝ) * b ^ 2) * b ≤
              4 * (((1 / 4 : ℝ) * b ^ 2) ^ 1 * Real.exp (-((1 / 4 : ℝ) * b ^ 2))) := by
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
          have : b ≤ b ^ 2 := by nlinarith
          have hlin : Real.exp (-(1 / 4 : ℝ) * b ^ 2) * b ≤
              Real.exp (-(1 / 4 : ℝ) * b ^ 2) * b ^ 2 := by gcongr
          have h_eq' : Real.exp (-(1 / 4 : ℝ) * b ^ 2) * b ^ 2 =
              4 * (((1 / 4 : ℝ) * b ^ 2) ^ 1 * Real.exp (-((1 / 4 : ℝ) * b ^ 2))) := by
            rw [show -((1 / 4 : ℝ) * b ^ 2) = -(1 / 4 : ℝ) * b ^ 2 by ring]
            ring
          linarith [h_eq']
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (f := fun b : ℝ => Real.exp (-(1 / 4 : ℝ) * b ^ 2) * b)
          (g := fun _ : ℝ => (0 : ℝ))
          (h := fun b : ℝ =>
            4 * (((1 / 4 : ℝ) * b ^ 2) ^ 1 * Real.exp (-((1 / 4 : ℝ) * b ^ 2))))
          (tendsto_const_nhds (x := (0 : ℝ)))
          (by simpa using h_sq.const_mul 4)
          (by
            filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
            positivity)
          h_bound
      have h_upper : Tendsto (fun b : ℝ => b * ((1 / 2) * Real.exp (-(1 / 4 : ℝ) * b ^ 2)))
          atTop (𝓝 0) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using h_exp.const_mul (1 / 2 : ℝ)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (f := fun b : ℝ => b * erfcHalf b)
        (g := fun _ : ℝ => (0 : ℝ))
        (h := fun b : ℝ => b * ((1 / 2) * Real.exp (-(1 / 4 : ℝ) * b ^ 2)))
        (tendsto_const_nhds (x := (0 : ℝ)))
        h_upper
        (by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
          exact mul_nonneg hb (erfcHalf_nonneg b))
        (by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
          have h_ub := erfcHalf_le_half_exp_neg_sq hb
          rw [show -b ^ 2 / 4 = -(1 / 4 : ℝ) * b ^ 2 by ring] at h_ub
          exact mul_le_mul_of_nonneg_left h_ub hb)
    have h_exp2 : Tendsto (fun b : ℝ => Real.exp (-b ^ 2 / 4)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have h_scale : Tendsto (fun b : ℝ => b ^ 2 / 4) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by positivity)
      have h_neg := tendsto_neg_atTop_atBot.comp h_scale
      exact h_neg.congr fun b => by simp only [Function.comp_apply]; ring
    have h_main := h_b_erfc.add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub h_exp2).const_mul (1 / √π))
    simpa using h_main
  have h_eq : ∀ᶠ b : ℝ in atTop,
      (∫ u in (0 : ℝ)..b, erfcHalf u) =
        b * erfcHalf b + (1 / √π) * (1 - Real.exp (-b ^ 2 / 4)) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    exact h_ibp b hb
  exact tendsto_nhds_unique (h_tendsto_int.congr' h_eq) h_tendsto_rhs

/-! ## Macroscopic Observables & Action Functionals -/

/-- Rescaled integrated current $j[\rho] = \int_0^\infty (\rho(x,1) - \rho(x,0))\,\mathrm{d}x$
across the origin (`letter.tex`, Eq. (8); `supplement.tex`, Eq. (20)). -/
def integratedCurrent (ρ : ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), (ρ x 1 - ρ x 0)

theorem integratedCurrent_def (ρ : ℝ → ℝ → ℝ) :
    integratedCurrent ρ = ∫ x in Ioi (0 : ℝ), (ρ x 1 - ρ x 0) := by
  rw [integratedCurrent]

/-- Rescaled local height $\kappa^{(\zeta)}[\rho] = j[\rho] - \int_0^\zeta \rho(x,1)\,\mathrm{d}x$
measured at rescaled position $\zeta$ (`letter.tex`, Eq. (E.1); `supplement.tex`, Eq. (22)). -/
def localHeight (ρ : ℝ → ℝ → ℝ) (ζ : ℝ) : ℝ :=
  integratedCurrent ρ - ∫ x in (0 : ℝ)..ζ, ρ x 1

theorem localHeight_def (ρ : ℝ → ℝ → ℝ) (ζ : ℝ) :
    localHeight ρ ζ = integratedCurrent ρ - ∫ x in (0 : ℝ)..ζ, ρ x 1 := by
  rw [localHeight]

/-- Integrated current equals the local height at the origin: $j[\rho] = \kappa^{(0)}[\rho]$
(`letter.tex`, Eq. (E.10); `supplement.tex`, Eq. (33)). -/
@[simp]
theorem localHeight_zero (ρ : ℝ → ℝ → ℝ) : localHeight ρ 0 = integratedCurrent ρ := by
  simp [localHeight_def]

/-- Implicit tracer-position relation $\int_0^\xi \rho(x,1)\,\mathrm{d}x = j[\rho]$
(`letter.tex`, Eq. (7); `supplement.tex`, Eq. (15)). -/
def IsTracerPosition (ρ : ℝ → ℝ → ℝ) (ξ : ℝ) : Prop :=
  ∫ x in (0 : ℝ)..ξ, ρ x 1 = integratedCurrent ρ

theorem isTracerPosition_def (ρ : ℝ → ℝ → ℝ) (ξ : ℝ) :
    IsTracerPosition ρ ξ ↔ ∫ x in (0 : ℝ)..ξ, ρ x 1 = integratedCurrent ρ := by
  rw [IsTracerPosition]

/-- Tracer position corresponds to a zero of the local-height field:
$\xi[\rho] = \zeta \iff \kappa^{(\zeta)}[\rho] = 0$ (`letter.tex`, Eq. (E.9);
`supplement.tex`, Eq. (27)). -/
theorem isTracerPosition_iff_localHeight_eq_zero (ρ : ℝ → ℝ → ℝ) (ξ : ℝ) :
    IsTracerPosition ρ ξ ↔ localHeight ρ ξ = 0 := by
  rw [isTracerPosition_def, localHeight_def, sub_eq_zero, eq_comm]

/-- MSRJD Hamiltonian density $\left[\frac{\sigma(\rho)}{2}\partial_x\hat{\rho} -
D(\rho)\partial_x\rho\right]\partial_x\hat{\rho}$ (`letter.tex`, Eq. (6);
`supplement.tex`, Eq. (44)). -/
def mftHamiltonianDensity (D σ _ρ dρ dρHat : ℝ) : ℝ :=
  ((σ / 2) * dρHat - D * dρ) * dρHat

theorem mftHamiltonianDensity_def (D σ ρ dρ dρHat : ℝ) :
    mftHamiltonianDensity D σ ρ dρ dρHat = ((σ / 2) * dρHat - D * dρ) * dρHat := by
  rw [mftHamiltonianDensity]

/-- MSRJD dynamical action density $\hat{\rho}\partial_s\rho - \mathcal{H}$
(`letter.tex`, Eq. (6); `supplement.tex`, Eq. (40)). -/
def mftActionDensity (D σ ρ dtρ dxρ dxρHat ρHat : ℝ) : ℝ :=
  ρHat * dtρ - mftHamiltonianDensity D σ ρ dxρ dxρHat

theorem mftActionDensity_def (D σ ρ dtρ dxρ dxρHat ρHat : ℝ) :
    mftActionDensity D σ ρ dtρ dxρ dxρHat ρHat =
      ρHat * dtρ - mftHamiltonianDensity D σ ρ dxρ dxρHat := by
  rw [mftActionDensity]

/-- Initial free-energy density $\int_{\bar{\rho}}^{\rho_0} (\rho_0 - w)\frac{2D(w)}{\sigma(w)}\,
\mathrm{d}w$ (`letter.tex`, Eq. (7); `supplement.tex`, Eq. (39)). -/
def initialFreeEnergyIntegrand (D σ : ℝ → ℝ) (ρBar ρ₀ : ℝ) : ℝ :=
  ∫ w in ρBar..ρ₀, (ρ₀ - w) * (2 * D w / σ w)

theorem initialFreeEnergyIntegrand_def (D σ : ℝ → ℝ) (ρBar ρ₀ : ℝ) :
    initialFreeEnergyIntegrand D σ ρBar ρ₀ = ∫ w in ρBar..ρ₀, (ρ₀ - w) * (2 * D w / σ w) := by
  rw [initialFreeEnergyIntegrand]

/-- Gallavotti–Cohen–Evans–Morriss fluctuation-symmetry constant
$c_n = \int_{\bar{\rho}_-}^{\bar{\rho}_+} w^n \frac{2D(w)}{\sigma(w)}\,\mathrm{d}w$
(`letter.tex`, Eq. (4)). -/
def gcemsConstant (D σ : ℝ → ℝ) (n : ℕ) (ρMinus ρPlus : ℝ) : ℝ :=
  ∫ w in ρMinus..ρPlus, w ^ n * (2 * D w / σ w)

theorem gcemsConstant_def (D σ : ℝ → ℝ) (n : ℕ) (ρMinus ρPlus : ℝ) :
    gcemsConstant D σ n ρMinus ρPlus = ∫ w in ρMinus..ρPlus, w ^ n * (2 * D w / σ w) := by
  rw [gcemsConstant]

end Papers.arxiv_2607_14073
