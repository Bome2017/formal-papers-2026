module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helge Kristian Jenssen, "Cumulative Euler
   flows", arXiv:2604.22073v1, https://arxiv.org/abs/2604.22073v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22073.AffineSetup
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial Affine Flows with Vanishing Separation Constant ($\lambda = 0$)

Formalization of Section 8 of Helge Kristian Jenssen,
*Cumulative Euler flows* (`arXiv:2604.22073v1`).

We formalize the $\lambda = 0$ radial affine Euler flows (`\label{rad_aff_density_0}`–
`\label{rad_aff_pressure_0}`), their expanding ($b > 0$) and purely inertial accumulating
($b < 0$) regimes, the finite-mass vs. bounded-temperature dichotomy (Features (3)–(4)),
1-characteristics (`\label{1_chars}`–`\label{1-char_lam_0}`), and Example 8.1
covering power-law densities $s^k$ ($k \ne -2$), constant density ($k = 0$), straight-line
characteristics ($n(\gamma - 1) = 2$), and the singular $n = 3$, $\bar{\rho}(s) = s^{-2}$ case
including the verified erratum and repair for line 1180.

## Source correspondence

Corresponds to `Cumulative_Euler_flows.tex` (`arXiv:2604.22073v1`),
Section 8 (lines 1040–1206):
- `\label{rad_aff_density_0}`–`\label{rad_aff_pressure_0}` and Features (1)–(4):
  `affineZeroRho`, `affineZeroVel`, `affineZeroPressure`, `affineZero_isRadialEulerFlow`,
  `affineZero_expanding_global`, `affineZero_accumulating`,
  `affineZero_pos_inf_infinite_mass`, `affineZero_finite_mass_unbounded_temp`.
- `\label{1_chars}`, Example `\label{ex_lam_0}`:
  `affineZero_oneChar_ode_iff`, `affineZero_oneChar_integral`, `example_lam_zero_power`,
  `example_lam_zero_const`, `example_lam_zero_const_linear`,
  `erratum_ex_lam_0_inv_sq_literal_counterexample`, `example_lam_zero_inv_sq_repaired`.

## Formalization Notes

- Line 1180 (Example `\label{ex_lam_0}`, $\bar{\rho}(s) = s^{-2}$, $n = 3$): the explicit
  1-characteristic formula omits the factor $m = \frac{2\sqrt{\gamma p_0}}{3|b|(\gamma - 1)}$
  inside the exponential. Witnessed by `erratum_ex_lam_0_inv_sq_literal_counterexample` and
  repaired in `example_lam_zero_inv_sq_repaired`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_22073

open CompressibleEuler Filter Topology MeasureTheory

/-! ### Section 8: Radial affine flows with separation constant $\lambda = 0$ -/

section ZeroLambda

/-- Density field for $\lambda = 0$ radial affine flows:
$\rho(t, r) = (1 + b t)^{-n} \bar{\rho}(r / (1 + b t))$. -/
def affineZeroRho (n : ℕ) (ρBar : ℝ → ℝ) (b t r : ℝ) : ℝ :=
  ρBar (r / (1 + b * t)) / (1 + b * t) ^ n

theorem affineZeroRho_def (n : ℕ) (ρBar : ℝ → ℝ) (b t r : ℝ) :
    affineZeroRho n ρBar b t r = ρBar (r / (1 + b * t)) / (1 + b * t) ^ n := by rfl

/-- Velocity field for $\lambda = 0$ radial affine flows:
$u(t, r) = \frac{b r}{1 + b t}$. -/
def affineZeroVel (b t r : ℝ) : ℝ := b * r / (1 + b * t)

theorem affineZeroVel_def (b t r : ℝ) : affineZeroVel b t r = b * r / (1 + b * t) := by rfl

/-- Spatially uniform pressure field for $\lambda = 0$ radial affine flows: $p(t, r) = p_0 (1 +
b t)^{-n\gamma}$. -/
def affineZeroPressure (n : ℕ) (γ p₀ b t _r : ℝ) : ℝ :=
  p₀ / (1 + b * t) ^ ((n : ℝ) * γ)

theorem affineZeroPressure_def (n : ℕ) (γ p₀ b t r : ℝ) :
    affineZeroPressure n γ p₀ b t r = p₀ / (1 + b * t) ^ ((n : ℝ) * γ) := by rfl

/-- The $\lambda = 0$ affine family (`\label{rad_aff_density_0}`–`\label{rad_aff_pressure_0}`)
solves the radial Euler system `IsRadialEulerFlow` wherever $1 + b t > 0$ and $r > 0$. -/
theorem affineZero_isRadialEulerFlow {n : ℕ} (hn : 1 ≤ n) {γ p₀ b t r : ℝ}
    {ρBar : ℝ → ℝ} (hα_pos : 0 < 1 + b * t) (hr_ne : r ≠ 0)
    (hρ_diff : DifferentiableAt ℝ ρBar (r / (1 + b * t))) :
    IsRadialEulerFlow n γ (affineZeroRho n ρBar b) (affineZeroVel b)
      (affineZeroPressure n γ p₀ b) t r := by
  set α := 1 + b * t with hα_eq
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hα_hasDeriv : HasDerivAt (fun τ ↦ 1 + b * τ) b t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul b)
  have hur : deriv (affineZeroVel b t) r = b / α := by
    have h : HasDerivAt (fun ξ ↦ b * ξ / α) (b / α) r := by
      simpa [mul_div_assoc] using ((hasDerivAt_id' r).const_mul b).div_const α
    rw [show affineZeroVel b t = fun ξ ↦ b * ξ / α from funext (affineZeroVel_def b t)]
    exact h.deriv
  have hut : deriv (fun τ ↦ affineZeroVel b τ r) t = -(b ^ 2 * r) / α ^ 2 := by
    have h : HasDerivAt (fun τ ↦ b * r / (1 + b * τ)) ((0 * α - (b * r) * b) / α ^ 2) t :=
      (hasDerivAt_const t (b * r)).fun_div hα_hasDeriv hα_ne
    have h' : deriv (fun τ ↦ affineZeroVel b τ r) t = (0 * α - (b * r) * b) / α ^ 2 := h.deriv
    rw [h']; ring
  have hpr : deriv (affineZeroPressure n γ p₀ b t) r = 0 := by
    rw [show affineZeroPressure n γ p₀ b t = fun _ ↦ p₀ / α ^ ((n : ℝ) * γ) from
      funext (affineZeroPressure_def n γ p₀ b t)]
    exact deriv_const r _
  have hdiv_u : deriv (affineZeroVel b t) r + ((n : ℝ) - 1) * affineZeroVel b t r / r =
      (n : ℝ) * b / α := by
    rw [hur, affineZeroVel_def, ← hα_eq]
    field_simp [hα_ne, hr_ne]
    ring
  rw [isRadialEulerFlow_iff, radialMassEq_iff, radialMomEq_iff, radialPressureIdealEq_iff]
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Mass equation.
    have hρr : deriv (affineZeroRho n ρBar b t) r =
        deriv ρBar (r / α) * α⁻¹ / α ^ n := by
      have harg : HasDerivAt (fun ξ ↦ ξ / α) α⁻¹ r := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id' r).div_const α
      have hcomp := (HasDerivAt.comp r hρ_diff.hasDerivAt harg).div_const (α ^ n)
      exact hcomp.deriv
    have hρt : deriv (fun τ ↦ affineZeroRho n ρBar b τ r) t =
        (deriv ρBar (r / α) * (-(r * b) / α ^ 2) * α ^ n -
          ρBar (r / α) * ((n : ℝ) * α ^ (n - 1) * b)) / (α ^ n) ^ 2 := by
      have harg : HasDerivAt (fun τ ↦ r / (1 + b * τ)) ((0 * α - r * b) / α ^ 2) t :=
        (hasDerivAt_const t r).fun_div hα_hasDeriv hα_ne
      have hnum : HasDerivAt (fun τ ↦ ρBar (r / (1 + b * τ)))
          (deriv ρBar (r / α) * ((0 * α - r * b) / α ^ 2)) t :=
        HasDerivAt.comp t hρ_diff.hasDerivAt harg
      have hden : HasDerivAt (fun τ ↦ (1 + b * τ) ^ n) ((n : ℝ) * α ^ (n - 1) * b) t :=
        hα_hasDeriv.fun_pow n
      have hq := hnum.fun_div hden (pow_ne_zero n hα_ne)
      have hd : deriv (fun τ ↦ affineZeroRho n ρBar b τ r) t = _ := hq.deriv
      rw [hd]; ring
    rw [hρt, hρr, hdiv_u, affineZeroVel_def, affineZeroRho_def, ← hα_eq]
    have hαn : α ^ n = α ^ (n - 1) * α := by rw [← pow_succ, Nat.sub_add_cancel hn]
    have hαn_ne : α ^ n ≠ 0 := pow_ne_zero n hα_ne
    have hαn1_ne : α ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) hα_ne
    field_simp [hα_ne, hαn_ne, hαn1_ne]
    rw [hαn]
    ring
  · -- (2) Momentum equation.
    rw [hut, hur, hpr, affineZeroVel_def, ← hα_eq]
    field_simp [hα_ne]
    ring
  · -- (3) Pressure equation.
    have hpt : deriv (fun τ ↦ affineZeroPressure n γ p₀ b τ r) t =
        -(p₀ * ((n : ℝ) * γ * α ^ ((n : ℝ) * γ - 1) * b)) / (α ^ ((n : ℝ) * γ)) ^ 2 := by
      have hden : HasDerivAt (fun τ ↦ (1 + b * τ) ^ ((n : ℝ) * γ))
          ((n : ℝ) * γ * α ^ ((n : ℝ) * γ - 1) * b) t := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          hα_hasDeriv.rpow_const (p := (n : ℝ) * γ) (Or.inl hα_ne)
      have hq := (hasDerivAt_const t p₀).fun_div hden (Real.rpow_pos_of_pos hα_pos _).ne'
      have hd : deriv (fun τ ↦ affineZeroPressure n γ p₀ b τ r) t = _ := hq.deriv
      rw [hd]; ring
    rw [hpt, hpr, hdiv_u, affineZeroPressure_def, ← hα_eq]
    have hpow_ne : α ^ ((n : ℝ) * γ) ≠ 0 := (Real.rpow_pos_of_pos hα_pos _).ne'
    have hpow_rel : α ^ ((n : ℝ) * γ - 1) = α ^ ((n : ℝ) * γ) / α := by
      rw [Real.rpow_sub hα_pos, Real.rpow_one]
    rw [hpow_rel]
    field_simp [hα_ne, hpow_ne]
    ring

/-- Expanding $\lambda = 0$ flow ($b > 0$, Section 8, line 1070): globally defined for $t \ge 0$,
every particle $s > 0$ escapes to $+\infty$, and the pressure decays to $0$ as $t \to \infty$. -/
theorem affineZero_expanding_global {n : ℕ} (hn : 1 ≤ n) {γ p₀ b : ℝ}
    (hγ : 0 < γ) (hb : 0 < b) :
    (∀ t ≥ 0, 0 < 1 + b * t) ∧
      (∀ s > 0, Tendsto (fun t ↦ (1 + b * t) * s) atTop atTop) ∧
      ∀ r, Tendsto (fun t ↦ affineZeroPressure n γ p₀ b t r) atTop (𝓝 0) := by
  have hnγ_pos : 0 < (n : ℝ) * γ := mul_pos (Nat.cast_pos.mpr (by omega)) hγ
  refine ⟨fun t ht ↦ by positivity, fun s hs ↦ ?_, fun r ↦ ?_⟩
  · have h1 : Tendsto (fun t : ℝ ↦ 1 + b * t) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop hb tendsto_id)
    exact Tendsto.atTop_mul_const hs h1
  · have h1 : Tendsto (fun t : ℝ ↦ 1 + b * t) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop hb tendsto_id)
    have hpow : Tendsto (fun t : ℝ ↦ (1 + b * t) ^ ((n : ℝ) * γ)) atTop atTop :=
      (tendsto_rpow_atTop hnγ_pos).comp h1
    simpa [affineZeroPressure_def] using tendsto_const_nhds.div_atTop hpow

/-- Accumulating $\lambda = 0$ flow ($b < 0$, Section 8, lines 1070–1082): all fluid particles
accumulate at the origin at $t_c = -1/b > 0$, while the pressure gradient vanishes identically
for all $t < t_c$ (purely inertial accumulation). -/
theorem affineZero_accumulating {n : ℕ} {γ p₀ b : ℝ} (hb : b < 0) :
    let tc := -b⁻¹
    0 < tc ∧
      IsAccumulatingMotion (n := n) (radialMotion (fun t s ↦ (1 + b * t) * s)) 0 tc ∧
      (∀ t < tc, ∀ r, deriv (affineZeroPressure n γ p₀ b t) r = 0) := by
  intro tc
  have htc : 0 < tc := neg_pos.mpr (inv_lt_zero.mpr hb)
  have hα : Tendsto (fun t ↦ 1 + b * t) (𝓝[<] tc) (𝓝 0) := by
    have hcont : ContinuousAt (fun t ↦ 1 + b * t) tc := by fun_prop
    have hval : 1 + b * tc = 0 := by simp only [tc]; field_simp [hb.ne]; ring
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨htc, (affine_radial_accumulation_of_tendsto_zero htc hα).2 n, fun t _ r ↦ ?_⟩
  rw [show affineZeroPressure n γ p₀ b t = fun _ ↦ p₀ / (1 + b * t) ^ ((n : ℝ) * γ) from
    funext (affineZeroPressure_def n γ p₀ b t)]
  exact deriv_const r _

/-- Feature (4) of Section 8 (lines 1090–1091): if the initial density profile $\bar{\rho}(s)$ is
uniformly bounded away from vacuum ($\bar{\rho}(s) \ge c > 0$ for all $s > 0$), then the total
radial mass $\int_0^\infty s^{n-1}\bar{\rho}(s)\,ds$ is infinite. -/
theorem affineZero_pos_inf_infinite_mass {n : ℕ} {c : ℝ} {ρBar : ℝ → ℝ}
    (hc : 0 < c) (hρ : ∀ s ∈ Set.Ioi (0 : ℝ), c ≤ ρBar s) :
    ¬ IntegrableOn (fun s : ℝ ↦ s ^ (n - 1) * ρBar s) (Set.Ioi 0) := by
  intro hInt
  have hInt1 : IntegrableOn (fun s : ℝ ↦ s ^ (n - 1) * ρBar s) (Set.Ioi 1) :=
    hInt.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hle : ∫⁻ _s in Set.Ioi (1 : ℝ), ENNReal.ofReal c ≤
      ∫⁻ s in Set.Ioi (1 : ℝ), ‖s ^ (n - 1) * ρBar s‖ₑ := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs1 : (1 : ℝ) ≤ s := le_of_lt hs
    have hs0 : s ∈ Set.Ioi (0 : ℝ) := lt_trans zero_lt_one hs
    have hpow : 1 ≤ s ^ (n - 1) := one_le_pow₀ hs1
    have hmul : c ≤ s ^ (n - 1) * ρBar s := by
      calc c = 1 * c := (one_mul c).symm
        _ ≤ s ^ (n - 1) * ρBar s := mul_le_mul hpow (hρ s hs0) hc.le (by positivity)
    rw [Real.eNorm_eq_ofReal (le_trans hc.le hmul)]
    exact ENNReal.ofReal_le_ofReal hmul
  have htop : ∫⁻ _s in Set.Ioi (1 : ℝ), ENNReal.ofReal c = ⊤ := by
    rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
  rw [htop] at hle
  exact hInt1.hasFiniteIntegral.ne (top_unique hle)

/-- Feature (3) of Section 8 (lines 1086–1089): for a $\lambda = 0$ radial affine flow with
constant initial pressure $p_0 > 0$, if the total radial mass is finite, then the initial
temperature field $\bar{\theta}(s) = \frac{p_0}{c_v(\gamma - 1)\bar{\rho}(s)}$ is unbounded on
$(0, \infty)$. -/
theorem affineZero_finite_mass_unbounded_temp {n : ℕ} {γ p₀ cv : ℝ}
    {ρBar : ℝ → ℝ} (hγ : 1 < γ) (hp₀ : 0 < p₀) (hcv : 0 < cv)
    (hρ_pos : ∀ s > 0, 0 < ρBar s)
    (hInt : IntegrableOn (fun s : ℝ ↦ s ^ (n - 1) * ρBar s) (Set.Ioi 0)) :
    ∀ M : ℝ, ∃ s > 0, M < p₀ / (cv * (γ - 1) * ρBar s) := by
  intro M
  by_contra h
  push Not at h
  set B : ℝ := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hγ1 : 0 < γ - 1 := by linarith
  set c : ℝ := p₀ / (cv * (γ - 1) * B)
  have hc_pos : 0 < c := by positivity
  have hlow : ∀ s ∈ Set.Ioi (0 : ℝ), c ≤ ρBar s := by
    intro s hs
    have hρs : 0 < ρBar s := hρ_pos s hs
    have hleB : p₀ / (cv * (γ - 1) * ρBar s) ≤ B := le_trans (h s hs) (le_max_left M 1)
    have hmul : p₀ ≤ B * (cv * (γ - 1) * ρBar s) :=
      (div_le_iff₀ (by positivity)).mp hleB
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact affineZero_pos_inf_infinite_mass hc_pos hlow hInt

/-- Equivalence between the 1-characteristic ODE for $\lambda = 0$ and the
auxiliary ODE for $F(t) = r(t)/(1 + b t)$ (Section 8, lines 1117–1125). -/
theorem affineZero_oneChar_ode_iff {n : ℕ} {γ p₀ b t : ℝ} {ρBar r : ℝ → ℝ}
    (hγ : 0 < γ) (hp₀ : 0 < p₀) (hα_pos : 0 < 1 + b * t)
    (hρ_pos : 0 < ρBar (r t / (1 + b * t))) (hr_diff : DifferentiableAt ℝ r t) :
    let F : ℝ → ℝ := fun τ ↦ r τ / (1 + b * τ)
    deriv r t = affineZeroVel b t (r t) -
      soundSpeed γ (affineZeroRho n ρBar b t (r t)) (affineZeroPressure n γ p₀ b t (r t)) ↔
    Real.sqrt (ρBar (F t)) * deriv F t =
      -Real.sqrt (γ * p₀) * (1 + b * t) ^ (-(n : ℝ) * (γ - 1) / 2 - 1) := by
  intro F
  set α := 1 + b * t with hα_eq
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hF_deriv : deriv F t = (deriv r t * α - r t * b) / α ^ 2 := by
    have hαd : HasDerivAt (fun τ ↦ 1 + b * τ) b t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul b)
    exact (hr_diff.hasDerivAt.fun_div hαd hα_ne).deriv
  have hc_eq : soundSpeed γ (affineZeroRho n ρBar b t (r t))
      (affineZeroPressure n γ p₀ b t (r t)) =
      Real.sqrt (γ * p₀) * α ^ (-(n : ℝ) * (γ - 1) / 2) / Real.sqrt (ρBar (F t)) := by
    rw [soundSpeed_def, polytropicSoundSpeedSq_def, affineZeroRho_def, affineZeroPressure_def,
      ← hα_eq]
    have hpow_comb : α ^ n / α ^ ((n : ℝ) * γ) = α ^ (-(n : ℝ) * (γ - 1)) := by
      rw [← Real.rpow_natCast α n, ← Real.rpow_sub hα_pos]
      congr 1; ring
    have hquot : γ * (p₀ / α ^ ((n : ℝ) * γ)) / (ρBar (F t) / α ^ n) =
        (γ * p₀) * α ^ (-(n : ℝ) * (γ - 1)) / ρBar (F t) := by
      have hαn : α ^ n ≠ 0 := pow_ne_zero n hα_ne
      have hαγ : α ^ ((n : ℝ) * γ) ≠ 0 := (Real.rpow_pos_of_pos hα_pos _).ne'
      rw [← hpow_comb]
      field_simp [hαn, hαγ, hρ_pos.ne']
    have hsqrt_pow : Real.sqrt (α ^ (-(n : ℝ) * (γ - 1))) = α ^ (-(n : ℝ) * (γ - 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hα_pos.le]
      congr 1; ring
    rw [show r t / α = F t from rfl, hquot,
      Real.sqrt_div (mul_nonneg (mul_nonneg hγ.le hp₀.le) (Real.rpow_nonneg hα_pos.le _)),
      Real.sqrt_mul (mul_nonneg hγ.le hp₀.le), hsqrt_pow]
  have hsqrt_ne : Real.sqrt (ρBar (F t)) ≠ 0 := (Real.sqrt_pos.mpr hρ_pos).ne'
  have hpow_sub : α ^ (-(n : ℝ) * (γ - 1) / 2 - 1) = α ^ (-(n : ℝ) * (γ - 1) / 2) / α := by
    rw [Real.rpow_sub hα_pos, Real.rpow_one]
  rw [hc_eq, hF_deriv, hpow_sub, affineZeroVel_def, ← hα_eq]
  constructor
  · intro h
    have h1 : deriv r t * α - r t * b =
        -(Real.sqrt (γ * p₀) * α ^ (-(n : ℝ) * (γ - 1) / 2) * α / Real.sqrt (ρBar (F t))) := by
      rw [h]; field_simp [hα_ne, hsqrt_ne]; ring
    rw [h1]
    field_simp [hα_ne, hsqrt_ne]
  · intro h
    have h1 : deriv r t * α - r t * b =
        -(Real.sqrt (γ * p₀) * α ^ (-(n : ℝ) * (γ - 1) / 2) * α / Real.sqrt (ρBar (F t))) := by
      have hmul : Real.sqrt (ρBar (F t)) * ((deriv r t * α - r t * b) / α ^ 2) =
          -Real.sqrt (γ * p₀) * (α ^ (-(n : ℝ) * (γ - 1) / 2) / α) := h
      field_simp [hα_ne, hsqrt_ne] at hmul ⊢
      linarith
    field_simp [hα_ne, hsqrt_ne] at h1 ⊢
    linarith

/-- Integrated 1-characteristic relation for $\lambda = 0$, $b < 0$:
$\int_{F(t)}^{r(0)} \sqrt{\bar{\rho}(\xi)}\,d\xi =
m\bigl[(1 + b t)^{-n(\gamma - 1)/2} - 1\bigr]$ with
$m = \frac{2\sqrt{\gamma p_0}}{|b| n(\gamma - 1)}$. -/
theorem affineZero_oneChar_integral {n : ℕ} (hn : 1 ≤ n) {γ p₀ b t : ℝ}
    {ρBar r : ℝ → ℝ} (hγ : 1 < γ) (hb : b < 0) (ht : 0 ≤ t)
    (hα_pos : 0 < 1 + b * t)
    (hρ_cont : ContinuousOn (fun ξ ↦ Real.sqrt (ρBar ξ)) (Set.Icc (r t / (1 + b * t)) (r 0)))
    (hF_in : ∀ τ ∈ Set.Icc 0 t,
      r τ / (1 + b * τ) ∈ Set.Icc (r t / (1 + b * t)) (r 0))
    (hr_diff : ∀ τ ∈ Set.Icc 0 t, DifferentiableAt ℝ r τ)
    (hode : ∀ τ ∈ Set.Icc 0 t,
      Real.sqrt (ρBar (r τ / (1 + b * τ))) * deriv (fun σ ↦ r σ / (1 + b * σ)) τ =
        -Real.sqrt (γ * p₀) * (1 + b * τ) ^ (-(n : ℝ) * (γ - 1) / 2 - 1)) :
    let F : ℝ → ℝ := fun τ ↦ r τ / (1 + b * τ)
    let m : ℝ := 2 * Real.sqrt (γ * p₀) / (|b| * (n : ℝ) * (γ - 1))
    ∫ ξ in F t..r 0, Real.sqrt (ρBar ξ) =
      m * ((1 + b * t) ^ (-(n : ℝ) * (γ - 1) / 2) - 1) := by
  intro F m
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hγ1 : 0 < γ - 1 := by linarith
  have habs_b : |b| = -b := abs_of_neg hb
  -- Define `g(τ) = ∫ ξ in F τ..r 0, √(ρBar ξ) - m * ((1 + b τ)^{-n(γ-1)/2} - 1)`.
  let H : ℝ → ℝ := fun x ↦ ∫ ξ in x..r 0, Real.sqrt (ρBar ξ)
  let g : ℝ → ℝ := fun τ ↦ H (F τ) - m * ((1 + b * τ) ^ (-(n : ℝ) * (γ - 1) / 2) - 1)
  have hF0 : F 0 = r 0 := by simp [F]
  have hg0 : g 0 = 0 := by simp [g, H, hF0]
  have hα_pos_on : ∀ τ ∈ Set.Icc 0 t, 0 < 1 + b * τ := fun τ hτ ↦ by
    nlinarith [hτ.2]
  have hg_deriv : ∀ τ ∈ Set.Icc 0 t, HasDerivWithinAt g 0 (Set.Icc 0 t) τ := by
    intro τ hτ
    have hατ : 0 < 1 + b * τ := hα_pos_on τ hτ
    have hF_deriv : HasDerivAt F (deriv F τ) τ := by
      have hαd : HasDerivAt (fun σ ↦ 1 + b * σ) b τ := by
        simpa using (hasDerivAt_const τ (1 : ℝ)).fun_add ((hasDerivAt_id' τ).const_mul b)
      exact ((hr_diff τ hτ).hasDerivAt.fun_div hαd hατ.ne').differentiableAt.hasDerivAt
    have hH_deriv : HasDerivWithinAt H (-Real.sqrt (ρBar (F τ)))
        (Set.Icc (F t) (r 0)) (F τ) := by
      have hint : IntervalIntegrable (fun ξ ↦ Real.sqrt (ρBar ξ)) volume (r 0) (F τ) := by
        have hsub : Set.uIcc (r 0) (F τ) ⊆ Set.Icc (F t) (r 0) := by
          rw [Set.uIcc_of_ge (hF_in τ hτ).2]
          exact Set.Icc_subset_Icc_left (hF_in τ hτ).1
        exact (hρ_cont.mono hsub).intervalIntegrable
      have hmeas : StronglyMeasurableAtFilter (fun ξ ↦ Real.sqrt (ρBar ξ))
          (𝓝[Set.Icc (F t) (r 0)] (F τ)) volume :=
        hρ_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc (F τ)
      have hcont_at : ContinuousWithinAt (fun ξ ↦ Real.sqrt (ρBar ξ))
          (Set.Icc (F t) (r 0)) (F τ) := hρ_cont (F τ) (hF_in τ hτ)
      let _ : Fact (F τ ∈ Set.Icc (F t) (r 0)) := ⟨hF_in τ hτ⟩
      have hright := intervalIntegral.integral_hasDerivWithinAt_right
        (s := Set.Icc (F t) (r 0)) hint hmeas hcont_at
      have hneg := hright.fun_neg
      have hfun : (fun x ↦ -(∫ ξ in r 0..x, Real.sqrt (ρBar ξ))) = H := by
        ext x; dsimp only [H]; rw [intervalIntegral.integral_symm (a := x) (b := r 0)]; ring
      rwa [hfun] at hneg
    have hHF : HasDerivWithinAt (fun σ ↦ H (F σ)) (-Real.sqrt (ρBar (F τ)) * deriv F τ)
        (Set.Icc 0 t) τ :=
      hH_deriv.comp τ hF_deriv.hasDerivWithinAt (fun σ hσ ↦ hF_in σ hσ)
    have hRHS : HasDerivAt (fun σ ↦ m * ((1 + b * σ) ^ (-(n : ℝ) * (γ - 1) / 2) - 1))
        (Real.sqrt (γ * p₀) * (1 + b * τ) ^ (-(n : ℝ) * (γ - 1) / 2 - 1)) τ := by
      have hαd : HasDerivAt (fun σ ↦ 1 + b * σ) b τ := by
        simpa using (hasDerivAt_const τ (1 : ℝ)).fun_add ((hasDerivAt_id' τ).const_mul b)
      have hp := hαd.rpow_const (p := -(n : ℝ) * (γ - 1) / 2) (Or.inl hατ.ne')
      have hsub := hp.sub_const 1
      have hmul := hsub.const_mul m
      convert hmul using 1
      simp only [m, habs_b]
      field_simp [hb.ne, hn_pos.ne', hγ1.ne']
    have hdiff := hHF.fun_sub hRHS.hasDerivWithinAt
    convert hdiff using 1
    have hode_τ := hode τ hτ
    linarith
  have hconst : g t = g 0 := by
    have hbound := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      hg_deriv (fun _ _ ↦ by simp) (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
    have hzero : ‖g t - g 0‖ ≤ 0 := by simpa using hbound
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)
  linarith [hconst, hg0]

/-- Example 8.1 (`\label{ex_lam_0}`, power-law initial density $\bar{\rho}(s) = s^k$, $k \ne -2$):
the explicit 1-characteristic formula solves `\label{1_chars}` wherever its interior bracket is
strictly positive. -/
theorem example_lam_zero_power {n : ℕ} (hn : 1 ≤ n) {γ p₀ b k r₀ t : ℝ}
    (hγ : 1 < γ) (hp₀ : 0 < p₀) (hb : b < 0) (hk : k + 2 ≠ 0) (hr₀ : 0 < r₀)
    (hα_pos : 0 < 1 + b * t)
    (hB_pos : 0 < 1 + r₀ ^ (-(k + 2) / 2) * ((k + 2) / 2) *
      (2 * Real.sqrt (γ * p₀) / (|b| * (n : ℝ) * (γ - 1))) *
      (1 - (1 + b * t) ^ (-(n : ℝ) * (γ - 1) / 2))) :
    let m : ℝ := 2 * Real.sqrt (γ * p₀) / (|b| * (n : ℝ) * (γ - 1))
    let r : ℝ → ℝ := fun τ ↦ r₀ * (1 + b * τ) *
      (1 + r₀ ^ (-(k + 2) / 2) * ((k + 2) / 2) * m *
        (1 - (1 + b * τ) ^ (-(n : ℝ) * (γ - 1) / 2))) ^ (2 / (k + 2))
    deriv r t = affineZeroVel b t (r t) -
      soundSpeed γ (affineZeroRho n (fun s ↦ s ^ k) b t (r t))
        (affineZeroPressure n γ p₀ b t (r t)) := by
  intro m r
  set α := 1 + b * t with hα_eq
  set B : ℝ → ℝ := fun τ ↦ 1 + r₀ ^ (-(k + 2) / 2) * ((k + 2) / 2) * m *
    (1 - (1 + b * τ) ^ (-(n : ℝ) * (γ - 1) / 2))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hγ1 : 0 < γ - 1 := by linarith
  have habs_b : |b| = -b := abs_of_neg hb
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hB_t : 0 < B t := hB_pos
  have hαd : HasDerivAt (fun τ ↦ 1 + b * τ) b t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul b)
  have hBd : HasDerivAt B
      (-r₀ ^ (-(k + 2) / 2) * ((k + 2) / 2) * Real.sqrt (γ * p₀) *
        α ^ (-(n : ℝ) * (γ - 1) / 2 - 1)) t := by
    have hp := hαd.rpow_const (p := -(n : ℝ) * (γ - 1) / 2) (Or.inl hα_ne)
    have h1 := ((hasDerivAt_const t (1 : ℝ)).fun_sub hp).const_mul
      (r₀ ^ (-(k + 2) / 2) * ((k + 2) / 2) * m)
    have h2 := (hasDerivAt_const t (1 : ℝ)).fun_add h1
    convert h2 using 1
    simp only [m, habs_b]
    field_simp [hb.ne, hn_pos.ne', hγ1.ne']
    ring
  have hBpow : HasDerivAt (fun τ ↦ (B τ) ^ (2 / (k + 2)))
      ((2 / (k + 2)) * (B t) ^ (2 / (k + 2) - 1) *
        (-r₀ ^ (-(k + 2) / 2) * ((k + 2) / 2) * Real.sqrt (γ * p₀) *
          α ^ (-(n : ℝ) * (γ - 1) / 2 - 1))) t := by
    have h := hBd.rpow_const (p := 2 / (k + 2)) (Or.inl hB_t.ne')
    convert h using 1
    ring
  have hr_diff : DifferentiableAt ℝ r t := by
    have h1 : HasDerivAt (fun τ ↦ r₀ * (1 + b * τ)) (r₀ * b) t := hαd.const_mul r₀
    exact (h1.fun_mul hBpow).differentiableAt
  have hF_pos : 0 < r t / α := by
    have hrt_eq : r t / α = r₀ * (B t) ^ (2 / (k + 2)) := by
      simp only [r, B, ← hα_eq]; field_simp [hα_ne]
    rw [hrt_eq]; positivity
  refine (affineZero_oneChar_ode_iff (n := n) (γ := γ) (ρBar := fun s ↦ s ^ k)
    (by linarith) hp₀ hα_pos (Real.rpow_pos_of_pos hF_pos k) hr_diff).mpr ?_
  have hF_ev : (fun τ ↦ r τ / (1 + b * τ)) =ᶠ[𝓝 t] (fun τ ↦ r₀ * (B τ) ^ (2 / (k + 2))) := by
    have hne : ∀ᶠ τ in 𝓝 t, 1 + b * τ ≠ 0 :=
      (show ContinuousAt (fun τ ↦ 1 + b * τ) t by fun_prop).eventually
        (isOpen_ne.mem_nhds hα_ne)
    filter_upwards [hne] with τ hτ
    simp only [r, B]
    field_simp [hτ]
  have hF_deriv : deriv (fun τ ↦ r τ / (1 + b * τ)) t =
      r₀ * ((2 / (k + 2)) * (B t) ^ (2 / (k + 2) - 1) *
        (-r₀ ^ (-(k + 2) / 2) * ((k + 2) / 2) * Real.sqrt (γ * p₀) *
          α ^ (-(n : ℝ) * (γ - 1) / 2 - 1))) := by
    rw [Filter.EventuallyEq.deriv_eq hF_ev]
    exact (hBpow.const_mul r₀).deriv
  have hFt : r t / α = r₀ * (B t) ^ (2 / (k + 2)) := hF_ev.self_of_nhds
  dsimp only
  rw [hF_deriv, ← hα_eq, hFt]
  have hsqrt_pow : Real.sqrt ((r₀ * (B t) ^ (2 / (k + 2))) ^ k) =
      r₀ ^ (k / 2) * (B t) ^ (k / (k + 2)) := by
    rw [Real.mul_rpow hr₀.le (Real.rpow_nonneg hB_t.le _),
      ← Real.rpow_mul hB_t.le,
      Real.sqrt_mul (Real.rpow_nonneg hr₀.le _),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hr₀.le, ← Real.rpow_mul hB_t.le]
    congr 2 <;> ring
  rw [hsqrt_pow]
  have hr₀_comb : r₀ ^ (k / 2) * r₀ * r₀ ^ (-(k + 2) / 2) = 1 := by
    rw [← Real.rpow_add_one hr₀.ne', ← Real.rpow_add hr₀]
    have hexp : k / 2 + 1 + -(k + 2) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hB_comb : (B t) ^ (k / (k + 2)) * (B t) ^ (2 / (k + 2) - 1) = 1 := by
    rw [← Real.rpow_add hB_t]
    have hexp : k / (k + 2) + (2 / (k + 2) - 1) = 0 := by field_simp [hk]; ring
    rw [hexp, Real.rpow_zero]
  have h2k : (2 / (k + 2)) * ((k + 2) / 2) = 1 := by field_simp [hk]
  calc r₀ ^ (k / 2) * (B t) ^ (k / (k + 2)) *
        (r₀ * (2 / (k + 2) * (B t) ^ (2 / (k + 2) - 1) *
          (-r₀ ^ (-(k + 2) / 2) * ((k + 2) / 2) * Real.sqrt (γ * p₀) *
            α ^ (-(n : ℝ) * (γ - 1) / 2 - 1))))
      = -(r₀ ^ (k / 2) * r₀ * r₀ ^ (-(k + 2) / 2)) *
          ((B t) ^ (k / (k + 2)) * (B t) ^ (2 / (k + 2) - 1)) *
          ((2 / (k + 2)) * ((k + 2) / 2)) *
          Real.sqrt (γ * p₀) * α ^ (-(n : ℝ) * (γ - 1) / 2 - 1) := by ring
    _ = -Real.sqrt (γ * p₀) * α ^ (-(n : ℝ) * (γ - 1) / 2 - 1) := by
          rw [hr₀_comb, hB_comb, h2k]; ring

/-- Example 8.1 (`\label{ex_lam_0}`, constant initial density $k = 0$): each 1-characteristic
reaches $r = 0$ at an explicit arrival
time $t_{\mathrm{arr}}(r_0) < t_c = -1/b$, and $t_{\mathrm{arr}}(r_0) \to t_c$ as
$r_0 \to +\infty$. -/
theorem example_lam_zero_const {n : ℕ} (hn : 1 ≤ n) {γ p₀ b : ℝ}
    (hγ : 1 < γ) (hp₀ : 0 < p₀) (hb : b < 0) :
    let m : ℝ := 2 * Real.sqrt (γ * p₀) / (|b| * (n : ℝ) * (γ - 1))
    let rChar : ℝ → ℝ → ℝ := fun r₀ t ↦
      m * (1 + b * t) * ((1 + r₀ / m) - (1 + b * t) ^ (-(n : ℝ) * (γ - 1) / 2))
    let tArr : ℝ → ℝ := fun r₀ ↦
      ((1 + r₀ / m) ^ (-2 / ((n : ℝ) * (γ - 1))) - 1) / b
    (∀ r₀ > 0, 0 < tArr r₀ ∧ tArr r₀ < -b⁻¹ ∧ rChar r₀ (tArr r₀) = 0) ∧
      Tendsto tArr atTop (𝓝 (-b⁻¹)) := by
  intro m rChar tArr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hγ1 : 0 < γ - 1 := by linarith
  have hβ_pos : 0 < (n : ℝ) * (γ - 1) / 2 := by positivity
  have hm_pos : 0 < m := by
    simp only [m]
    have hgp : 0 < γ * p₀ := mul_pos (by linarith) hp₀
    have hab : 0 < |b| := abs_pos.mpr hb.ne
    positivity
  refine ⟨fun r₀ hr₀ ↦ ?_, ?_⟩
  · have h1_lt : 1 < 1 + r₀ / m := by linarith [div_pos hr₀ hm_pos]
    have hpow_pos : 0 < (1 + r₀ / m) ^ (-2 / ((n : ℝ) * (γ - 1))) :=
      Real.rpow_pos_of_pos (by linarith) _
    have hpow_lt1 : (1 + r₀ / m) ^ (-2 / ((n : ℝ) * (γ - 1))) < 1 := by
      have hexp_neg : -2 / ((n : ℝ) * (γ - 1)) < 0 :=
        div_neg_of_neg_of_pos (by norm_num) (mul_pos hn_pos hγ1)
      exact Real.rpow_lt_one_of_one_lt_of_neg h1_lt hexp_neg
    have hα_val : 1 + b * tArr r₀ = (1 + r₀ / m) ^ (-2 / ((n : ℝ) * (γ - 1))) := by
      simp only [tArr]; field_simp [hb.ne]; ring
    refine ⟨?_, ?_, ?_⟩
    · simp only [tArr]
      exact div_pos_of_neg_of_neg (by linarith) hb
    · simp only [tArr]
      rw [div_lt_iff_of_neg hb]
      have hmul : -b⁻¹ * b = -1 := by field_simp [hb.ne]
      linarith
    · simp only [rChar, hα_val]
      rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 + r₀ / m)]
      have hexp : -2 / ((n : ℝ) * (γ - 1)) * (-(n : ℝ) * (γ - 1) / 2) = 1 := by
        field_simp [hn_pos.ne', hγ1.ne']
      rw [hexp, Real.rpow_one, sub_self, mul_zero]
  · have h1 : Tendsto (fun r₀ : ℝ ↦ 1 + r₀ / m) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 (Tendsto.atTop_div_const hm_pos tendsto_id)
    have hpos_exp : 0 < 2 / ((n : ℝ) * (γ - 1)) := by positivity
    have hpow_base : Tendsto (fun x : ℝ ↦ x ^ (-(2 / ((n : ℝ) * (γ - 1))))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hpos_exp
    have hpow : Tendsto (fun r₀ : ℝ ↦ (1 + r₀ / m) ^ (-2 / ((n : ℝ) * (γ - 1)))) atTop (𝓝 0) := by
      have heq : (fun r₀ : ℝ ↦ (1 + r₀ / m) ^ (-2 / ((n : ℝ) * (γ - 1)))) =
          (fun x : ℝ ↦ x ^ (-(2 / ((n : ℝ) * (γ - 1))))) ∘ (fun r₀ : ℝ ↦ 1 + r₀ / m) := by
        ext r₀; simp [neg_div]
      rw [heq]
      exact hpow_base.comp h1
    have hlim : Tendsto tArr atTop (𝓝 ((0 - 1) / b)) :=
      (hpow.sub_const 1).div_const b
    have hval : (0 - 1) / b = -b⁻¹ := by field_simp [hb.ne]; ring
    rwa [hval] at hlim

/-- Example 8.1 (`\label{ex_lam_0}`, $k = 0$ and $n(\gamma - 1) = 2$): the 1-characteristics
`\label{1_char_const_init_dens}` reduce to straight lines with $m = \sqrt{\gamma p_0} / |b|$. -/
theorem example_lam_zero_const_linear {n : ℕ} {γ p₀ b r₀ t : ℝ}
    (hβ : (n : ℝ) * (γ - 1) = 2) (hα_pos : 0 < 1 + b * t) :
    let m : ℝ := 2 * Real.sqrt (γ * p₀) / (|b| * (n : ℝ) * (γ - 1))
    m = Real.sqrt (γ * p₀) / |b| ∧
      m * (1 + b * t) * ((1 + r₀ / m) - (1 + b * t) ^ (-(n : ℝ) * (γ - 1) / 2)) =
        m * ((1 + r₀ / m) * (1 + b * t) - 1) := by
  intro m
  have hm : m = Real.sqrt (γ * p₀) / |b| := by
    simp only [m]
    rw [mul_assoc, hβ]
    ring
  refine ⟨hm, ?_⟩
  have hexp : -(n : ℝ) * (γ - 1) / 2 = -1 := by linarith
  rw [hexp, Real.rpow_neg_one]
  field_simp [hα_pos.ne']

/-- Erratum counterexample for line 1180 (`\label{ex_lam_0}`,
$\bar{\rho}(s) = s^{-2}$, $n = 3$): for $n = 3$, $\gamma = 5/3$, $b = -1$, $p_0 = 15$, $r_0 = 1$
(where $m = 5 \ne 1$), the literal formula
$r_{\mathrm{lit}}(t) = r_0(1 + b t)\exp[1 - (1 + b t)^{-3(\gamma - 1)/2}]$ fails the
1-characteristic ODE `\label{1_chars}` at $t = 0$ ($\dot{r}_{\mathrm{lit}}(0) = -2 \ne -6$). -/
theorem erratum_ex_lam_0_inv_sq_literal_counterexample :
    let n : ℕ := 3
    let γ : ℝ := 5 / 3
    let b : ℝ := -1
    let p₀ : ℝ := 15
    let r₀ : ℝ := 1
    let ρBar : ℝ → ℝ := fun s ↦ s ^ (-2 : ℝ)
    let rLit : ℝ → ℝ := fun t ↦
      r₀ * (1 + b * t) * Real.exp (1 - (1 + b * t) ^ (-(3 : ℝ) * (γ - 1) / 2))
    deriv rLit 0 ≠ affineZeroVel b 0 (rLit 0) -
      soundSpeed γ (affineZeroRho n ρBar b 0 (rLit 0))
        (affineZeroPressure n γ p₀ b 0 (rLit 0)) := by
  intro n γ b p₀ r₀ ρBar rLit
  have h1 : deriv rLit 0 = -2 := by
    have hα : HasDerivAt (fun τ : ℝ ↦ 1 + (-1 : ℝ) * τ) (-1) 0 := by
      simpa using
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_id' (0 : ℝ)).const_mul (-1))
    have hexp_val : -(3 : ℝ) * (5 / 3 - 1) / 2 = -1 := by norm_num
    have hp : HasDerivAt (fun τ : ℝ ↦ (1 + (-1 : ℝ) * τ) ^ (-1 : ℝ)) 1 0 := by
      have h := hα.rpow_const (p := (-1 : ℝ)) (Or.inl (by norm_num))
      convert h using 1; norm_num
    have he : HasDerivAt (fun τ : ℝ ↦ Real.exp (1 - (1 + (-1 : ℝ) * τ) ^ (-1 : ℝ))) (-1) 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hp).exp
      convert h using 1; norm_num
    have hmul : HasDerivAt (fun τ : ℝ ↦ (1 : ℝ) * (1 + (-1 : ℝ) * τ) *
        Real.exp (1 - (1 + (-1 : ℝ) * τ) ^ (-1 : ℝ))) (-2) 0 := by
      have h := (hα.const_mul (1 : ℝ)).fun_mul he
      convert h using 1; norm_num
    have heq : rLit = fun τ : ℝ ↦ (1 : ℝ) * (1 + (-1 : ℝ) * τ) *
        Real.exp (1 - (1 + (-1 : ℝ) * τ) ^ (-1 : ℝ)) := by
      ext τ; simp only [rLit, r₀, b, γ, hexp_val]
    rw [heq]
    exact hmul.deriv
  have h2 : affineZeroVel b 0 (rLit 0) -
      soundSpeed γ (affineZeroRho n ρBar b 0 (rLit 0))
        (affineZeroPressure n γ p₀ b 0 (rLit 0)) = -6 := by
    have hr0 : rLit 0 = 1 := by simp [rLit, r₀, b]
    rw [hr0, affineZeroVel_def, soundSpeed_def, polytropicSoundSpeedSq_def,
      affineZeroRho_def, affineZeroPressure_def]
    simp only [n, γ, b, p₀, ρBar]
    norm_num
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [h1, h2]
  norm_num

/-- Repaired Example 8.1 (`\label{ex_lam_0}`, $\bar{\rho}(s) = s^{-2}$, $n = 3$):
(i) $s^2 \bar{\rho}(s)$ is locally integrable on $(0, R]$;
(ii) the repaired formula $r(t) = r_0(1 + b t)\exp\bigl[m(1 - (1 + b t)^{-3(\gamma - 1)/2})\bigr]$
with $m = \frac{2\sqrt{\gamma p_0}}{3|b|(\gamma - 1)}$ solves `\label{1_chars}` and stays positive
on $[0, -1/b)$;
(iii) $r(t) \to 0$ and $\dot{r}(t) \to 0$ as $t \uparrow t_c = -1/b$ (all 1-characteristics
accumulate at the origin with vanishing speed). -/
theorem example_lam_zero_inv_sq_repaired {γ p₀ b r₀ : ℝ}
    (hγ : 1 < γ) (hp₀ : 0 < p₀) (hb : b < 0) (hr₀ : 0 < r₀) :
    let m : ℝ := 2 * Real.sqrt (γ * p₀) / (3 * |b| * (γ - 1))
    let r : ℝ → ℝ := fun t ↦
      r₀ * (1 + b * t) * Real.exp (m * (1 - (1 + b * t) ^ (-(3 : ℝ) * (γ - 1) / 2)))
    (∀ R > 0, IntegrableOn (fun s : ℝ ↦ s ^ (3 - 1) * s ^ (-2 : ℝ)) (Set.Ioc 0 R)) ∧
      (∀ t, 0 ≤ t → t < -b⁻¹ →
        0 < r t ∧
        deriv r t = affineZeroVel b t (r t) -
          soundSpeed γ (affineZeroRho 3 (fun s ↦ s ^ (-2 : ℝ)) b t (r t))
            (affineZeroPressure 3 γ p₀ b t (r t))) ∧
      Tendsto r (𝓝[<] (-b⁻¹)) (𝓝 0) ∧
      Tendsto (deriv r) (𝓝[<] (-b⁻¹)) (𝓝 0) := by
  intro m r
  have hγ1 : 0 < γ - 1 := by linarith
  have hβ_pos : 0 < (3 : ℝ) * (γ - 1) / 2 := by positivity
  have habs_b : |b| = -b := abs_of_neg hb
  have hm_pos : 0 < m := by
    simp only [m]
    have hgp : 0 < γ * p₀ := mul_pos (by linarith) hp₀
    have hab : 0 < |b| := abs_pos.mpr hb.ne
    positivity
  have hα_pos_of_lt : ∀ t, t < -b⁻¹ → 0 < 1 + b * t := fun t ht ↦ by
    have h1 : b * (-b⁻¹) < b * t := mul_lt_mul_of_neg_left ht hb
    have h2 : b * (-b⁻¹) = -1 := by field_simp [hb.ne]
    linarith
  -- Compute `deriv r t` for any `t < -b⁻¹`.
  have hr_hasDeriv : ∀ t, t < -b⁻¹ →
      HasDerivAt r (r₀ * b * Real.exp (m * (1 - (1 + b * t) ^ (-(3 : ℝ) * (γ - 1) / 2))) *
        (1 + m * ((3 : ℝ) * (γ - 1) / 2) * (1 + b * t) ^ (-(3 : ℝ) * (γ - 1) / 2))) t := by
    intro t ht
    have hα_pos : 0 < 1 + b * t := hα_pos_of_lt t ht
    have hαd : HasDerivAt (fun τ ↦ 1 + b * τ) b t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul b)
    have hpow := hαd.rpow_const (p := -(3 : ℝ) * (γ - 1) / 2) (Or.inl hα_pos.ne')
    have hexp := (((hasDerivAt_const t (1 : ℝ)).fun_sub hpow).const_mul m).exp
    have hprod := (hαd.const_mul r₀).fun_mul hexp
    convert hprod using 1
    have hpow_comb : (1 + b * t) ^ (-(3 : ℝ) * (γ - 1) / 2 - 1) =
        (1 + b * t) ^ (-(3 : ℝ) * (γ - 1) / 2) / (1 + b * t) := by
      rw [Real.rpow_sub hα_pos, Real.rpow_one]
    rw [hpow_comb]
    field_simp [hα_pos.ne']
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (i) Local integrability on `(0, R]`.
    intro R _hR
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc 0 R) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hconst.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    have hs_pos : 0 < s := hs.1
    rw [show (3 - 1 : ℕ) = 2 by rfl, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hs_pos.le, Real.rpow_natCast]
    exact (mul_inv_cancel₀ (pow_ne_zero 2 hs_pos.ne')).symm
  · -- (ii) Positivity and ODE verification on `[0, -1/b)`.
    intro t _ht0 ht_lt
    have hα_pos : 0 < 1 + b * t := hα_pos_of_lt t ht_lt
    have hr_pos : 0 < r t := by simp only [r]; positivity
    refine ⟨hr_pos, ?_⟩
    have hF_pos : 0 < r t / (1 + b * t) := div_pos hr_pos hα_pos
    refine (affineZero_oneChar_ode_iff (n := 3) (γ := γ) (ρBar := fun s ↦ s ^ (-2 : ℝ))
      (by linarith) hp₀ hα_pos (Real.rpow_pos_of_pos hF_pos (-2 : ℝ))
      (hr_hasDeriv t ht_lt).differentiableAt).mpr ?_
    have hF_ev : (fun τ ↦ r τ / (1 + b * τ)) =ᶠ[𝓝 t]
        (fun τ ↦ r₀ * Real.exp (m * (1 - (1 + b * τ) ^ (-(3 : ℝ) * (γ - 1) / 2)))) := by
      have hne : ∀ᶠ τ in 𝓝 t, 1 + b * τ ≠ 0 :=
        (show ContinuousAt (fun τ ↦ 1 + b * τ) t by fun_prop).eventually
          (isOpen_ne.mem_nhds hα_pos.ne')
      filter_upwards [hne] with τ hτ
      simp only [r]; field_simp [hτ]
    have hF_deriv : deriv (fun τ ↦ r τ / (1 + b * τ)) t =
        r₀ * Real.exp (m * (1 - (1 + b * t) ^ (-(3 : ℝ) * (γ - 1) / 2))) *
          (-Real.sqrt (γ * p₀) * (1 + b * t) ^ (-(3 : ℝ) * (γ - 1) / 2 - 1)) := by
      rw [Filter.EventuallyEq.deriv_eq hF_ev]
      have hαd : HasDerivAt (fun τ ↦ 1 + b * τ) b t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id' t).const_mul b)
      have hpow := hαd.rpow_const (p := -(3 : ℝ) * (γ - 1) / 2) (Or.inl hα_pos.ne')
      have hexp := (((hasDerivAt_const t (1 : ℝ)).fun_sub hpow).const_mul m).exp.const_mul r₀
      rw [hexp.deriv]
      simp only [m, habs_b]
      field_simp [hb.ne, hγ1.ne']
      ring
    have hFt : r t / (1 + b * t) =
        r₀ * Real.exp (m * (1 - (1 + b * t) ^ (-(3 : ℝ) * (γ - 1) / 2))) := hF_ev.self_of_nhds
    have hFt_pos : 0 < r₀ * Real.exp (m * (1 - (1 + b * t) ^ (-(3 : ℝ) * (γ - 1) / 2))) := by
      positivity
    dsimp only
    rw [hF_deriv, hFt, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hFt_pos.le, Real.rpow_natCast, Real.sqrt_inv, Real.sqrt_sq hFt_pos.le,
      Nat.cast_ofNat]
    field_simp [hFt_pos.ne']
  · -- (iii-a) `r(t) → 0` as `t ↑ -b⁻¹`.
    have hα_to_0 : Tendsto (fun t ↦ 1 + b * t) (𝓝[<] (-b⁻¹)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun t ↦ 1 + b * t) (-b⁻¹) := by fun_prop
        have hval : 1 + b * (-b⁻¹) = 0 := by field_simp [hb.ne]; ring
        rw [← hval]
        exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact hα_pos_of_lt t ht
    -- Squeeze `0 ≤ r(t) ≤ r₀ * exp(m) * (1 + b t)` for `t < -b⁻¹`.
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hα_to_0.mono_right nhdsWithin_le_nhds).const_mul (r₀ * Real.exp m)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hα_pos : 0 < 1 + b * t := hα_pos_of_lt t ht
      simp only [r]; positivity
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hα_pos : 0 < 1 + b * t := hα_pos_of_lt t ht
      simp only [r]
      have hexp_le : Real.exp (m * (1 - (1 + b * t) ^ (-(3 : ℝ) * (γ - 1) / 2))) ≤ Real.exp m := by
        apply Real.exp_le_exp.mpr
        have hpow_pos : 0 ≤ (1 + b * t) ^ (-(3 : ℝ) * (γ - 1) / 2) := Real.rpow_nonneg hα_pos.le _
        nlinarith
      calc r₀ * (1 + b * t) * Real.exp (m * (1 - (1 + b * t) ^ (-(3 : ℝ) * (γ - 1) / 2)))
          ≤ r₀ * (1 + b * t) * Real.exp m := by
            exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = r₀ * Real.exp m * (1 + b * t) := by ring
  · -- (iii-b) `deriv r t → 0` as `t ↑ -b⁻¹`.
    have hα_to_0 : Tendsto (fun t ↦ 1 + b * t) (𝓝[<] (-b⁻¹)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun t ↦ 1 + b * t) (-b⁻¹) := by fun_prop
        have hval : 1 + b * (-b⁻¹) = 0 := by field_simp [hb.ne]; ring
        rw [← hval]
        exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact hα_pos_of_lt t ht
    -- Let `y(t) = m * (1 + b t)^{-3(γ-1)/2} → +∞`.
    have hy_top : Tendsto (fun t ↦ m * (1 + b * t) ^ (-(3 : ℝ) * (γ - 1) / 2))
        (𝓝[<] (-b⁻¹)) atTop := by
      have hpow_top : Tendsto (fun t ↦ (1 + b * t) ^ (-(3 : ℝ) * (γ - 1) / 2))
          (𝓝[<] (-b⁻¹)) atTop := by
        rw [Filter.tendsto_atTop]
        intro M
        set B : ℝ := max M 1
        have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
        set δ : ℝ := B ^ (-(((3 : ℝ) * (γ - 1) / 2)⁻¹))
        have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hB_pos _
        filter_upwards [hα_to_0 (Ioo_mem_nhdsGT hδ_pos)] with t ⟨hpos, hlt⟩
        have h1 := Real.rpow_lt_rpow hpos.le hlt hβ_pos
        have hδp : δ ^ ((3 : ℝ) * (γ - 1) / 2) = B⁻¹ := by
          simp only [δ]
          rw [← Real.rpow_mul hB_pos.le, neg_mul, inv_mul_cancel₀ hβ_pos.ne', Real.rpow_neg_one]
        rw [hδp] at h1
        have hinv : B < ((1 + b * t) ^ ((3 : ℝ) * (γ - 1) / 2))⁻¹ := by
          rw [lt_inv_comm₀ hB_pos (Real.rpow_pos_of_pos hpos _)]
          exact h1
        rw [show -(3 : ℝ) * (γ - 1) / 2 = -((3 : ℝ) * (γ - 1) / 2) by ring,
          Real.rpow_neg hpos.le]
        exact le_trans (le_max_left M 1) hinv.le
      exact Tendsto.const_mul_atTop hm_pos hpow_top
    have hexp_0 : Tendsto (fun y : ℝ ↦ Real.exp (-y)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have hyexp_0 : Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hcomb : Tendsto (fun y : ℝ ↦ r₀ * b * Real.exp m *
        (Real.exp (-y) + ((3 : ℝ) * (γ - 1) / 2) * (y * Real.exp (-y)))) atTop (𝓝 0) := by
      have hsum : Tendsto (fun y : ℝ ↦
          Real.exp (-y) + ((3 : ℝ) * (γ - 1) / 2) * (y * Real.exp (-y))) atTop (𝓝 0) := by
        simpa using hexp_0.add (hyexp_0.const_mul ((3 : ℝ) * (γ - 1) / 2))
      simpa using hsum.const_mul (r₀ * b * Real.exp m)
    refine (hcomb.comp hy_top).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [(hr_hasDeriv t ht).deriv]
    have hmul_sub : m * (1 - (1 + b * t) ^ (-(3 : ℝ) * (γ - 1) / 2)) =
        m + -(m * (1 + b * t) ^ (-(3 : ℝ) * (γ - 1) / 2)) := by ring
    rw [hmul_sub, Real.exp_add]
    dsimp only [Function.comp_def]
    ring

end ZeroLambda


end Papers.arxiv_2604_22073
