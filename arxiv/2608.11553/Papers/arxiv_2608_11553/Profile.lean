module

/- Source paper attribution (adapted work):
Title: Pure-swirl loss of boundedness under $L^1_tL^2_x$ forcing: exact mixed-norm ranges
Authors: Hugo Beirão da Veiga, Jiaqi Yang
Source: arXiv:2608.11553 (August 2026), https://arxiv.org/abs/2608.11553
Copyright: Copyright (c) 2026 Hugo Beirão da Veiga, Jiaqi Yang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Annular Self-Similar Profile and Axisymmetric Cancellation

Construction and properties of the annular bump $A \in C_c^\infty((a, b))$, the cancellation
profile $\phi_0 \in C^\infty([0, \infty))$ vanishing near $0$ and matching $-\beta/\rho$ outside
$[a, b]$, and its backward self-similar rescaling $\phi(r, t) = R(t)^{-1}\phi_0(r/R(t))$ with
$R(t) = \sqrt{2(T - t)}$.

## Main declarations

* `AnnularBump`, `AnnularBump.canonical`: parameter bundle and constructive `ContDiffBump` witness
  for every $T > 0$.
* `AnnularBump.k`, `AnnularBump.phi0Integrand`, `AnnularBump.phi0`, `AnnularBump.beta`.
* `AnnularBump.contDiff_phi0`, `AnnularBump.phi0_ode`, `AnnularBump.phi0_inner_zero`,
  `AnnularBump.phi0_outer`, `AnnularBump.phi0_bounds`.
* `AnnularBump.rescaleR`, `AnnularBump.scaledPhi`, `AnnularBump.scaledH`,
  `AnnularBump.contDiffOn_scaledPhi`, `AnnularBump.contDiffOn_scaledH`,
  `AnnularBump.scaledPhi_pde`, `AnnularBump.scaledPhi_pointwise`,
  `AnnularBump.scaledPhi_inner_zero`, `AnnularBump.scaledPhi_outer`.

## Source correspondence (`main.tex`)

* Section 3 (`\eqref{eq:ab-choice}`–`\eqref{eq:beta-def}`): `AnnularBump`, `AnnularBump.canonical`,
  `AnnularBump.k`, `AnnularBump.phi0`, `AnnularBump.beta`, `AnnularBump.A_eq_integral_k`,
  `AnnularBump.integral_exp_neg_mul_k_eq_zero`.
* Lemma `\label{lem:profile}` (`\eqref{eq:profile-ode}`–`\eqref{eq:profile-bounds}`):
  `AnnularBump.contDiff_phi0`, `AnnularBump.phi0_ode`, `AnnularBump.phi0_inner_zero`,
  `AnnularBump.phi0_outer`, `AnnularBump.phi0_bounds`.
* Equations `\eqref{eq:phi-h-def}`–`\eqref{eq:outer-phi}`: `AnnularBump.rescaleR`,
  `AnnularBump.scaledPhi`, `AnnularBump.scaledH`, `AnnularBump.scaledPhi_pde`,
  `AnnularBump.scaledPhi_pointwise`, `AnnularBump.scaledPhi_inner_zero`,
  `AnnularBump.scaledPhi_outer`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_11553

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

/-- Parameters and smooth nonnegative nonzero annular cutoff $A \in C_c^\infty((a, b))$ with
$0 < a < b < \min\{1, 1/\sqrt{2T}\}$ on $(0, T)$. -/
structure AnnularBump where
  /-- Terminal time $T > 0$. -/
  T : ℝ
  /-- Inner support endpoint $a > 0$. -/
  a : ℝ
  /-- Outer support endpoint $b > a$. -/
  b : ℝ
  /-- Nonnegative, nonzero smooth bump function $A \in C_c^\infty((a, b))$. -/
  A : ℝ → ℝ
  T_pos : 0 < T
  a_pos : 0 < a
  a_lt_b : a < b
  b_lt_one : b < 1
  b_lt_inv_sqrt : b < 1 / Real.sqrt (2 * T)
  A_contDiff : ContDiff ℝ ∞ A
  A_nonneg : ∀ ρ, 0 ≤ A ρ
  A_tsupport : tsupport A ⊆ Ioo a b
  A_nonzero : ∃ ρ, A ρ ≠ 0

namespace AnnularBump

/-- Constructive `AnnularBump` witness for every terminal time $T > 0$, built from Mathlib's
`ContDiffBump`. -/
def canonical (T : ℝ) (hT : 0 < T) : AnnularBump :=
  let m : ℝ := min 1 (1 / Real.sqrt (2 * T))
  let a : ℝ := m / 4
  let b : ℝ := 3 * m / 4
  let c : ℝ := m / 2
  let rIn : ℝ := m / 12
  let rOut : ℝ := m / 6
  let hm_pos : 0 < m := lt_min zero_lt_one (div_pos zero_lt_one (Real.sqrt_pos.mpr (by positivity)))
  let bump : ContDiffBump c :=
    { rIn := rIn
      rOut := rOut
      rIn_pos := by dsimp [rIn]; positivity
      rIn_lt_rOut := by dsimp [rIn, rOut]; linarith }
  { T := T
    a := a
    b := b
    A := fun ρ ↦ bump ρ
    T_pos := hT
    a_pos := by dsimp [a]; positivity
    a_lt_b := by dsimp [a, b]; linarith
    b_lt_one := by
      dsimp [b]
      have hm1 : m ≤ 1 := min_le_left _ _
      linarith
    b_lt_inv_sqrt := by
      dsimp [b]
      have hm2 : m ≤ 1 / Real.sqrt (2 * T) := min_le_right _ _
      linarith
    A_contDiff := bump.contDiff
    A_nonneg := fun _ ↦ bump.nonneg
    A_tsupport := by
      have hts : tsupport (fun ρ ↦ bump ρ) = closedBall c rOut := bump.tsupport_eq
      rw [hts]
      intro ρ hρ
      rw [mem_closedBall, Real.dist_eq, abs_le] at hρ
      dsimp only [c, rOut, a, b] at hρ ⊢
      exact ⟨by linarith, by linarith⟩
    A_nonzero := ⟨c, by
      rw [bump.one_of_mem_closedBall (mem_closedBall_self bump.rIn_pos.le)]
      exact one_ne_zero⟩ }

section Core

variable (P : AnnularBump)

theorem b_pos : 0 < P.b := P.a_pos.trans P.a_lt_b

/-- Profile source function $k(\rho) = -e^{\rho^2/2} A'(\rho)$. -/
def k (ρ : ℝ) : ℝ :=
  -Real.exp (ρ ^ 2 / 2) * deriv P.A ρ

theorem k_def (ρ : ℝ) : P.k ρ = -Real.exp (ρ ^ 2 / 2) * deriv P.A ρ := rfl

/-- Integrand $s e^{s^2/2} A(s)$ defining the profile $\phi_0$ and constant $\beta$. -/
def phi0Integrand (s : ℝ) : ℝ :=
  s * Real.exp (s ^ 2 / 2) * P.A s

theorem phi0Integrand_def (s : ℝ) :
    P.phi0Integrand s = s * Real.exp (s ^ 2 / 2) * P.A s := rfl

/-- Annular cancellation profile $\phi_0(\rho) = -\rho^{-1} \int_0^\rho s e^{s^2/2} A(s)\,ds$
for $\rho > 0$ and $\phi_0(\rho) = 0$ for $\rho \le 0$. -/
def phi0 (ρ : ℝ) : ℝ :=
  if ρ ≤ 0 then 0 else -(∫ s in (0 : ℝ)..ρ, P.phi0Integrand s) / ρ

theorem phi0_def (ρ : ℝ) :
    P.phi0 ρ = if ρ ≤ 0 then 0 else -(∫ s in (0 : ℝ)..ρ, P.phi0Integrand s) / ρ := rfl

/-- Strictly positive outer circulation constant $\beta = \int_0^b s e^{s^2/2} A(s)\,ds > 0$. -/
def beta : ℝ :=
  ∫ s in (0 : ℝ)..P.b, P.phi0Integrand s

theorem beta_def : P.beta = ∫ s in (0 : ℝ)..P.b, P.phi0Integrand s := rfl

@[fun_prop]
theorem contDiff_k : ContDiff ℝ ∞ P.k := by
  have hderiv : ContDiff ℝ ∞ (deriv P.A) := (contDiff_infty_iff_deriv.mp P.A_contDiff).2
  have hexp : ContDiff ℝ ∞ (fun ρ : ℝ ↦ -Real.exp (ρ ^ 2 / 2)) :=
    ((contDiff_id.pow 2).div_const 2).exp.neg
  change ContDiff ℝ ∞ (fun ρ : ℝ ↦ -Real.exp (ρ ^ 2 / 2) * deriv P.A ρ)
  exact hexp.mul hderiv

@[fun_prop]
theorem contDiff_phi0Integrand : ContDiff ℝ ∞ P.phi0Integrand := by
  change ContDiff ℝ ∞ (fun s : ℝ ↦ s * Real.exp (s ^ 2 / 2) * P.A s)
  exact (contDiff_id.mul (((contDiff_id.pow 2).div_const 2).exp)).mul P.A_contDiff

theorem A_eq_zero_of_notMem_Ioo {ρ : ℝ} (hρ : ρ ∉ Ioo P.a P.b) : P.A ρ = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem ↦ hρ (P.A_tsupport hmem)

theorem k_eq_zero_of_notMem_Ioo {ρ : ℝ} (hρ : ρ ∉ Ioo P.a P.b) : P.k ρ = 0 := by
  have hts : tsupport (deriv P.A) ⊆ Ioo P.a P.b :=
    (tsupport_deriv_subset (f := P.A) (𝕜 := ℝ)).trans P.A_tsupport
  have hd0 : deriv P.A ρ = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hρ (hts hmem)
  simp [k_def, hd0]

theorem phi0Integrand_eq_zero_of_notMem_Ioo {s : ℝ} (hs : s ∉ Ioo P.a P.b) :
    P.phi0Integrand s = 0 := by
  simp [phi0Integrand_def, P.A_eq_zero_of_notMem_Ioo hs]

theorem beta_pos : 0 < P.beta := by
  obtain ⟨ρ₀, hρ₀⟩ := P.A_nonzero
  have hρ₀_mem : ρ₀ ∈ Ioo P.a P.b := by
    by_contra hnot
    exact hρ₀ (P.A_eq_zero_of_notMem_Ioo hnot)
  have hρ₀_pos : 0 < ρ₀ := P.a_pos.trans hρ₀_mem.1
  have hρ₀_icc : ρ₀ ∈ Icc (0 : ℝ) P.b := ⟨hρ₀_pos.le, hρ₀_mem.2.le⟩
  have hA_pos : 0 < P.A ρ₀ := lt_of_le_of_ne (P.A_nonneg ρ₀) (Ne.symm hρ₀)
  have hint_pos : 0 < P.phi0Integrand ρ₀ := by
    rw [phi0Integrand_def]
    positivity
  have hcont : ContinuousOn P.phi0Integrand (Icc (0 : ℝ) P.b) :=
    P.contDiff_phi0Integrand.continuous.continuousOn
  have hnonneg : ∀ s ∈ Ioc (0 : ℝ) P.b, 0 ≤ P.phi0Integrand s := fun s hs ↦ by
    rw [phi0Integrand_def]
    exact mul_nonneg (mul_nonneg hs.1.le (Real.exp_pos _).le) (P.A_nonneg s)
  rw [beta_def]
  exact intervalIntegral.integral_pos P.b_pos hcont hnonneg ⟨ρ₀, hρ₀_icc, hint_pos⟩

theorem beta_eq_setIntegral_Ioi :
    P.beta = ∫ s in Ioi (0 : ℝ), P.phi0Integrand s ∂volume := by
  rw [beta_def, intervalIntegral.integral_of_le P.b_pos.le]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun s ⟨_, hs2⟩ ↦ ?_).symm
  refine P.phi0Integrand_eq_zero_of_notMem_Ioo fun hmem ↦ ?_
  exact hs2 ⟨P.a_pos.trans hmem.1, hmem.2.le⟩

theorem A_eq_integral_k (ρ : ℝ) :
    P.A ρ = ∫ ℓ in ρ..P.b, Real.exp (-(ℓ ^ 2 / 2)) * P.k ℓ := by
  have hF : ∀ ℓ ∈ uIcc ρ P.b,
      HasDerivAt (fun t ↦ -P.A t) (Real.exp (-(ℓ ^ 2 / 2)) * P.k ℓ) ℓ := fun ℓ _ ↦ by
    have hd := (P.A_contDiff.differentiable (by simp) ℓ).hasDerivAt.neg
    convert hd using 1
    rw [k_def]
    have hexp : Real.exp (-(ℓ ^ 2 / 2)) * Real.exp (ℓ ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc Real.exp (-(ℓ ^ 2 / 2)) * (-Real.exp (ℓ ^ 2 / 2) * deriv P.A ℓ)
        = -(Real.exp (-(ℓ ^ 2 / 2)) * Real.exp (ℓ ^ 2 / 2)) * deriv P.A ℓ := by ring
      _ = -deriv P.A ℓ := by rw [hexp]; ring
  have hcont : Continuous fun ℓ : ℝ ↦ Real.exp (-(ℓ ^ 2 / 2)) * P.k ℓ :=
    Real.continuous_exp.comp ((continuous_id.pow 2).div_const 2).neg |>.mul P.contDiff_k.continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable _ _),
    P.A_eq_zero_of_notMem_Ioo (fun h ↦ lt_irrefl P.b h.2)]
  ring

theorem integral_exp_neg_mul_k_eq_zero :
    ∫ ℓ in (0 : ℝ)..P.b, Real.exp (-(ℓ ^ 2 / 2)) * P.k ℓ = 0 := by
  rw [← P.A_eq_integral_k 0]
  exact P.A_eq_zero_of_notMem_Ioo (fun h ↦ lt_irrefl (0 : ℝ) (P.a_pos.trans h.1))

/-- Exact inner formula `\eqref{eq:inner-outer-profile}`: $\phi_0(\rho) = 0$ for $\rho \le a$. -/
theorem phi0_inner_zero {ρ : ℝ} (hρ : ρ ≤ P.a) : P.phi0 ρ = 0 := by
  rw [phi0_def]
  split_ifs with h0
  · rfl
  · have hzero : EqOn P.phi0Integrand (fun _ ↦ 0) (uIcc (0 : ℝ) ρ) := fun s hs ↦ by
      rw [uIcc_of_le (not_le.mp h0).le] at hs
      exact P.phi0Integrand_eq_zero_of_notMem_Ioo fun hmem ↦ (hs.2.trans hρ).not_gt hmem.1
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
    simp

/-- Exact outer formula `\eqref{eq:inner-outer-profile}`: $\phi_0(\rho) = -\beta/\rho$ for
$\rho \ge b$. -/
theorem phi0_outer {ρ : ℝ} (hρ : P.b ≤ ρ) : P.phi0 ρ = -P.beta / ρ := by
  have hρ_pos : 0 < ρ := P.b_pos.trans_le hρ
  rw [phi0_def, ite_eq_right hρ_pos.not_ge]
  have hint_split : ∫ s in (0 : ℝ)..ρ, P.phi0Integrand s =
      (∫ s in (0 : ℝ)..P.b, P.phi0Integrand s) + ∫ s in P.b..ρ, P.phi0Integrand s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (P.contDiff_phi0Integrand.continuous.intervalIntegrable _ _)
      (P.contDiff_phi0Integrand.continuous.intervalIntegrable _ _)).symm
  have hzero : ∫ s in P.b..ρ, P.phi0Integrand s = 0 := by
    have heq : EqOn P.phi0Integrand (fun _ ↦ 0) (uIcc P.b ρ) := fun s hs ↦ by
      rw [uIcc_of_le hρ] at hs
      exact P.phi0Integrand_eq_zero_of_notMem_Ioo fun hmem ↦ hs.1.not_gt hmem.2
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  rw [hint_split, hzero, add_zero, ← beta_def]

private def phi0Antideriv (ρ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..ρ, P.phi0Integrand s

private lemma hasDerivAt_phi0Antideriv (ρ : ℝ) :
    HasDerivAt P.phi0Antideriv (P.phi0Integrand ρ) ρ :=
  intervalIntegral.integral_hasDerivAt_right
    (P.contDiff_phi0Integrand.continuous.intervalIntegrable _ _)
    (P.contDiff_phi0Integrand.continuous.stronglyMeasurableAtFilter _ _)
    P.contDiff_phi0Integrand.continuous.continuousAt

private lemma contDiff_phi0Antideriv : ContDiff ℝ ∞ P.phi0Antideriv := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun ρ ↦ (P.hasDerivAt_phi0Antideriv ρ).differentiableAt, ?_⟩
  have hdrv : deriv P.phi0Antideriv = P.phi0Integrand :=
    funext fun ρ ↦ (P.hasDerivAt_phi0Antideriv ρ).deriv
  rw [hdrv]
  exact P.contDiff_phi0Integrand

/-- Smoothness of `\label{lem:profile}`: $\phi_0 \in C^\infty(\mathbb{R})$ (and hence
$C^\infty([0, \infty))$). -/
@[fun_prop]
theorem contDiff_phi0 : ContDiff ℝ ∞ P.phi0 := by
  rw [contDiff_iff_contDiffAt]
  intro ρ
  rcases lt_or_ge ρ P.a with hlt | hge
  · have hev : P.phi0 =ᶠ[𝓝 ρ] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ P.phi0_inner_zero (le_of_lt hs)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hρ_pos : 0 < ρ := P.a_pos.trans_le hge
    have hev : P.phi0 =ᶠ[𝓝 ρ] fun s ↦ -P.phi0Antideriv s / s :=
      Filter.eventually_of_mem (Ioi_mem_nhds hρ_pos) fun s (hs : 0 < s) ↦ by
        rw [phi0_def, ite_eq_right hs.not_ge]
        rfl
    exact (P.contDiff_phi0Antideriv.contDiffAt.neg.div contDiffAt_id
      hρ_pos.ne').congr_of_eventuallyEq hev

/-- Profile ODE `\eqref{eq:profile-ode}` of `\label{lem:profile}`:
$\phi_0''(\rho) + \rho^{-1}\phi_0'(\rho) - \rho^{-2}\phi_0(\rho) - \phi_0(\rho) -
\rho\phi_0'(\rho) = k(\rho)$ for all $\rho > 0$. -/
theorem phi0_ode {ρ : ℝ} (hρ : 0 < ρ) :
    deriv (deriv P.phi0) ρ + (1 / ρ) * deriv P.phi0 ρ - (1 / ρ ^ 2) * P.phi0 ρ -
        P.phi0 ρ - ρ * deriv P.phi0 ρ = P.k ρ := by
  let g : ℝ → ℝ := fun s ↦ s * P.phi0 s
  have hg_drv1 : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt g (-P.phi0Integrand s) s := fun s (hs : 0 < s) ↦ by
    have hev : g =ᶠ[𝓝 s] fun t ↦ -P.phi0Antideriv t :=
      Filter.eventually_of_mem (Ioi_mem_nhds hs) fun t (ht : 0 < t) ↦ by
        dsimp only [g]
        rw [phi0_def, ite_eq_right ht.not_ge]
        change t * (-P.phi0Antideriv t / t) = -P.phi0Antideriv t
        field_simp [ht.ne']
    exact (P.hasDerivAt_phi0Antideriv s).neg.congr_of_eventuallyEq hev
  have hg' : deriv g =ᶠ[𝓝 ρ] fun s ↦ -P.phi0Integrand s :=
    Filter.eventually_of_mem (Ioi_mem_nhds hρ) fun s hs ↦ (hg_drv1 s hs).deriv
  have hd_phi0 : HasDerivAt P.phi0 (deriv P.phi0 ρ) ρ :=
    (P.contDiff_phi0.differentiable (by simp) ρ).hasDerivAt
  have hd_phi0' : HasDerivAt (deriv P.phi0) (deriv (deriv P.phi0) ρ) ρ :=
    ((contDiff_infty_iff_deriv.mp P.contDiff_phi0).2.differentiable (by simp) ρ).hasDerivAt
  have hid (s : ℝ) : HasDerivAt (fun x : ℝ ↦ x) 1 s := hasDerivAt_id s
  have hg_prod1 : deriv g ρ = P.phi0 ρ + ρ * deriv P.phi0 ρ := by
    have h1 : HasDerivAt g (1 * P.phi0 ρ + ρ * deriv P.phi0 ρ) ρ := (hid ρ).fun_mul hd_phi0
    simpa [g] using h1.deriv
  have hg_prod2 : deriv (deriv g) ρ = 2 * deriv P.phi0 ρ + ρ * deriv (deriv P.phi0) ρ := by
    have hev_prod : deriv g =ᶠ[𝓝 ρ] fun s ↦ P.phi0 s + s * deriv P.phi0 s :=
      Filter.Eventually.of_forall fun s ↦ by
        have hds := (P.contDiff_phi0.differentiable (by simp) s).hasDerivAt
        have h1 : HasDerivAt g (1 * P.phi0 s + s * deriv P.phi0 s) s := (hid s).fun_mul hds
        simpa [g] using h1.deriv
    have hsum : HasDerivAt (fun s ↦ P.phi0 s + s * deriv P.phi0 s)
        (deriv P.phi0 ρ + (1 * deriv P.phi0 ρ + ρ * deriv (deriv P.phi0) ρ)) ρ :=
      hd_phi0.fun_add ((hid ρ).fun_mul hd_phi0')
    have hderiv_rhs : deriv (fun s ↦ P.phi0 s + s * deriv P.phi0 s) ρ =
        2 * deriv P.phi0 ρ + ρ * deriv (deriv P.phi0) ρ := by
      rw [hsum.deriv]
      ring
    rw [hev_prod.deriv_eq, hderiv_rhs]
  have hd_k : deriv (fun s ↦ -P.phi0Integrand s) ρ =
      -(1 + ρ ^ 2) * Real.exp (ρ ^ 2 / 2) * P.A ρ - ρ * Real.exp (ρ ^ 2 / 2) * deriv P.A ρ := by
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) ρ ρ := by
      convert (hasDerivAt_pow 2 ρ).div_const 2 using 1
      ring
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s ^ 2 / 2)) (ρ * Real.exp (ρ ^ 2 / 2)) ρ := by
      simpa [mul_comm] using hpow.exp
    have hA : HasDerivAt P.A (deriv P.A ρ) ρ := (P.A_contDiff.differentiable (by simp) ρ).hasDerivAt
    have hprod : HasDerivAt (fun s ↦ -(s * Real.exp (s ^ 2 / 2) * P.A s))
        (-((1 * Real.exp (ρ ^ 2 / 2) + ρ * (ρ * Real.exp (ρ ^ 2 / 2))) * P.A ρ +
          ρ * Real.exp (ρ ^ 2 / 2) * deriv P.A ρ)) ρ :=
      (((hid ρ).fun_mul hexp).fun_mul hA).fun_neg
    have heq_fn : (fun s ↦ -P.phi0Integrand s) =
        fun s ↦ -(s * Real.exp (s ^ 2 / 2) * P.A s) := rfl
    rw [heq_fn, hprod.deriv]
    ring
  have hg''_eq : deriv (deriv g) ρ =
      (1 / ρ + ρ) * deriv g ρ + ρ * P.k ρ := by
    rw [hg'.deriv_eq, hd_k, (hg_drv1 ρ hρ).deriv, phi0Integrand_def, k_def]
    field_simp [hρ.ne']
    ring
  rw [hg_prod2, hg_prod1] at hg''_eq
  have hdiff : ρ * (deriv (deriv P.phi0) ρ + (1 / ρ) * deriv P.phi0 ρ - (1 / ρ ^ 2) * P.phi0 ρ -
      P.phi0 ρ - ρ * deriv P.phi0 ρ - P.k ρ) = 0 := by
    field_simp [hρ.ne'] at hg''_eq ⊢
    linarith
  rcases mul_eq_zero.mp hdiff with h0 | h0
  · exact absurd h0 hρ.ne'
  · linarith

/-- Decay bounds `\eqref{eq:profile-bounds}` of `\label{lem:profile}`:
$|\phi_0(\rho)| \le C \rho / (1 + \rho^2)$ and $|\phi_0'(\rho)| \le C / (1 + \rho^2)$ for all
$\rho \ge 0$. -/
theorem phi0_bounds :
    ∃ C > 0, ∀ ρ : ℝ, 0 ≤ ρ →
      |P.phi0 ρ| ≤ C * (ρ / (1 + ρ ^ 2)) ∧ |deriv P.phi0 ρ| ≤ C / (1 + ρ ^ 2) := by
  have hcont1 : ContinuousOn (fun ρ : ℝ ↦ (1 + ρ ^ 2) / ρ * |P.phi0 ρ|) (Icc P.a P.b) := by
    refine ContinuousOn.mul ?_ P.contDiff_phi0.continuous.abs.continuousOn
    exact (continuous_const.add (continuous_id.pow 2)).continuousOn.div continuousOn_id
      fun ρ hρ ↦ (P.a_pos.trans_le hρ.1).ne'
  have hcont2 : ContinuousOn (fun ρ : ℝ ↦ (1 + ρ ^ 2) * |deriv P.phi0 ρ|) (Icc P.a P.b) :=
    ((continuous_const.add (continuous_id.pow 2)).mul
      ((contDiff_infty_iff_deriv.mp P.contDiff_phi0).2.continuous.abs)).continuousOn
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hcont1
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.bddAbove_image hcont2
  let C : ℝ := max (max M₁ M₂) (P.beta * (1 / P.b ^ 2 + 1))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity [P.beta_pos]) (le_max_right _ _)
  refine ⟨C, hC_pos, fun ρ hρ ↦ ?_⟩
  rcases le_or_gt ρ P.a with hle_a | hgt_a
  · have hzero1 : P.phi0 ρ = 0 := P.phi0_inner_zero hle_a
    have hzero2 : deriv P.phi0 ρ = 0 := by
      rcases lt_or_eq_of_le hle_a with hlt_a | rfl
      · have hev : P.phi0 =ᶠ[𝓝 ρ] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt_a) fun s hs ↦ P.phi0_inner_zero (le_of_lt hs)
        rw [hev.deriv_eq, deriv_const]
      · have hcont_d : Continuous (deriv P.phi0) :=
          (contDiff_infty_iff_deriv.mp P.contDiff_phi0).2.continuous
        have hlim : Tendsto (deriv P.phi0) (𝓝[<] P.a) (𝓝 (deriv P.phi0 P.a)) :=
          hcont_d.continuousWithinAt.tendsto
        have hev : (deriv P.phi0) =ᶠ[𝓝[<] P.a] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ by
            have hev_s : P.phi0 =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
              Filter.eventually_of_mem (Iio_mem_nhds hs) fun u hu ↦ P.phi0_inner_zero (le_of_lt hu)
            rw [hev_s.deriv_eq, deriv_const]
        exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
    rw [hzero1, hzero2, abs_zero]
    exact ⟨mul_nonneg hC_pos.le (div_nonneg hρ (by positivity)),
      div_nonneg hC_pos.le (by positivity)⟩
  · rcases le_or_gt ρ P.b with hle_b | hgt_b
    · have hmem : ρ ∈ Icc P.a P.b := ⟨hgt_a.le, hle_b⟩
      have h1 : (1 + ρ ^ 2) / ρ * |P.phi0 ρ| ≤ C :=
        (hM₁ ⟨ρ, hmem, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
      have h2 : (1 + ρ ^ 2) * |deriv P.phi0 ρ| ≤ C :=
        (hM₂ ⟨ρ, hmem, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
      have hρ_pos : 0 < ρ := P.a_pos.trans hgt_a
      have hpos2 : 0 < 1 + ρ ^ 2 := by positivity
      refine ⟨?_, (le_div_iff₀' hpos2).mpr h2⟩
      calc |P.phi0 ρ| = (ρ / (1 + ρ ^ 2)) * ((1 + ρ ^ 2) / ρ * |P.phi0 ρ|) := by
            field_simp [hρ_pos.ne', hpos2.ne']
        _ ≤ (ρ / (1 + ρ ^ 2)) * C := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = C * (ρ / (1 + ρ ^ 2)) := mul_comm _ _
    · have hρ_pos : 0 < ρ := P.b_pos.trans hgt_b
      have houter : P.phi0 ρ = -P.beta / ρ := P.phi0_outer hgt_b.le
      have houter_d : deriv P.phi0 ρ = P.beta / ρ ^ 2 := by
        have hev : P.phi0 =ᶠ[𝓝 ρ] fun s ↦ -P.beta / s :=
          Filter.eventually_of_mem (Ioi_mem_nhds hgt_b) fun s (hs : P.b < s) ↦ P.phi0_outer hs.le
        have hd : HasDerivAt (fun s : ℝ ↦ -P.beta / s) (P.beta / ρ ^ 2) ρ := by
          have hc : HasDerivAt (fun _ : ℝ ↦ -P.beta) 0 ρ := hasDerivAt_const ρ (-P.beta)
          have hid' : HasDerivAt (fun s : ℝ ↦ s) 1 ρ := hasDerivAt_id ρ
          convert hc.fun_div hid' hρ_pos.ne' using 1
          ring
        rw [hev.deriv_eq, hd.deriv]
      have hbd_ratio : P.beta * (1 + ρ ^ 2) / ρ ^ 2 ≤ C := by
        have hinv : 1 / ρ ^ 2 ≤ 1 / P.b ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos P.b_pos)
            (sq_le_sq' (by linarith [P.b_pos]) hgt_b.le)
        calc P.beta * (1 + ρ ^ 2) / ρ ^ 2 = P.beta * (1 / ρ ^ 2 + 1) := by
              field_simp [hρ_pos.ne']
          _ ≤ P.beta * (1 / P.b ^ 2 + 1) := by
              gcongr
              exact P.beta_pos.le
          _ ≤ C := le_max_right _ _
      have hpos2 : 0 < 1 + ρ ^ 2 := by positivity
      refine ⟨?_, ?_⟩
      · rw [houter, abs_div, abs_neg, abs_of_pos P.beta_pos, abs_of_pos hρ_pos]
        calc P.beta / ρ = (P.beta * (1 + ρ ^ 2) / ρ ^ 2) * (ρ / (1 + ρ ^ 2)) := by
              field_simp [hρ_pos.ne', hpos2.ne']
          _ ≤ C * (ρ / (1 + ρ ^ 2)) := mul_le_mul_of_nonneg_right hbd_ratio (by positivity)
      · rw [houter_d, abs_div, abs_of_pos P.beta_pos, abs_of_pos (sq_pos_of_pos hρ_pos)]
        calc P.beta / ρ ^ 2 = (P.beta * (1 + ρ ^ 2) / ρ ^ 2) / (1 + ρ ^ 2) := by
              field_simp [hρ_pos.ne', hpos2.ne']
          _ ≤ C / (1 + ρ ^ 2) := div_le_div_of_nonneg_right hbd_ratio hpos2.le

/-! ### Backward self-similar rescaling (`\eqref{eq:phi-h-def}`–`\eqref{eq:outer-phi}`) -/

/-- Self-similar radial scale $R(t) = \sqrt{2(T - t)}$ for $t < T$. -/
def rescaleR (t : ℝ) : ℝ :=
  Real.sqrt (2 * (P.T - t))

theorem rescaleR_def (t : ℝ) : P.rescaleR t = Real.sqrt (2 * (P.T - t)) := rfl

theorem rescaleR_pos {t : ℝ} (ht : t < P.T) : 0 < P.rescaleR t :=
  Real.sqrt_pos.mpr (by linarith)

theorem rescaleR_sq {t : ℝ} (ht : t ≤ P.T) : P.rescaleR t ^ 2 = 2 * (P.T - t) :=
  Real.sq_sqrt (by linarith)

theorem b_mul_rescaleR_lt_one {t : ℝ} (ht0 : 0 ≤ t) (_htT : t ≤ P.T) :
    P.b * P.rescaleR t < 1 := by
  have h1 : P.rescaleR t ≤ Real.sqrt (2 * P.T) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (2 * P.T) := Real.sqrt_pos.mpr (by linarith [P.T_pos])
  calc P.b * P.rescaleR t ≤ P.b * Real.sqrt (2 * P.T) := mul_le_mul_of_nonneg_left h1 P.b_pos.le
    _ < (1 / Real.sqrt (2 * P.T)) * Real.sqrt (2 * P.T) :=
        mul_lt_mul_of_pos_right P.b_lt_inv_sqrt hsqrt_pos
    _ = 1 := one_div_mul_cancel hsqrt_pos.ne'

/-- Self-similarly rescaled profile $\phi(r, t) = R(t)^{-1}\phi_0(r/R(t))$. -/
def scaledPhi (r t : ℝ) : ℝ :=
  P.phi0 (r / P.rescaleR t) / P.rescaleR t

theorem scaledPhi_def (r t : ℝ) :
    P.scaledPhi r t = P.phi0 (r / P.rescaleR t) / P.rescaleR t := rfl

/-- Self-similarly rescaled source $h(r, t) = R(t)^{-3} k(r/R(t))$. -/
def scaledH (r t : ℝ) : ℝ :=
  P.k (r / P.rescaleR t) / P.rescaleR t ^ 3

theorem scaledH_def (r t : ℝ) :
    P.scaledH r t = P.k (r / P.rescaleR t) / P.rescaleR t ^ 3 := rfl

theorem contDiffOn_rescaleR : ContDiffOn ℝ ∞ P.rescaleR (Iio P.T) := fun t ht ↦ by
  have hpos : 2 * (P.T - t) ≠ 0 := by linarith [mem_Iio.mp ht]
  exact ((Real.contDiffAt_sqrt hpos).comp t
    ((contDiff_const.mul (contDiff_const.sub contDiff_id)).contDiffAt)).contDiffWithinAt

theorem contDiffOn_scaledPhi :
    ContDiffOn ℝ ∞ (Function.uncurry P.scaledPhi) (univ ×ˢ Iio P.T) := fun ⟨r, t⟩ ⟨_, ht⟩ ↦ by
  have hR_cd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ P.rescaleR q.2) (r, t) :=
    (P.contDiffOn_rescaleR.contDiffAt (Iio_mem_nhds (mem_Iio.mp ht))).comp (r, t) contDiffAt_snd
  have hR_ne : P.rescaleR t ≠ 0 := (P.rescaleR_pos (mem_Iio.mp ht)).ne'
  have harg : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ q.1 / P.rescaleR q.2) (r, t) :=
    contDiffAt_fst.div hR_cd hR_ne
  exact (((P.contDiff_phi0.contDiffAt.comp _ harg).div hR_cd hR_ne)).contDiffWithinAt

theorem contDiffOn_scaledH :
    ContDiffOn ℝ ∞ (Function.uncurry P.scaledH) (univ ×ˢ Iio P.T) := fun ⟨r, t⟩ ⟨_, ht⟩ ↦ by
  have hR_cd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ P.rescaleR q.2) (r, t) :=
    (P.contDiffOn_rescaleR.contDiffAt (Iio_mem_nhds (mem_Iio.mp ht))).comp (r, t) contDiffAt_snd
  have hR_ne : P.rescaleR t ≠ 0 := (P.rescaleR_pos (mem_Iio.mp ht)).ne'
  have harg : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ q.1 / P.rescaleR q.2) (r, t) :=
    contDiffAt_fst.div hR_cd hR_ne
  exact (((P.contDiff_k.contDiffAt.comp _ harg).div (hR_cd.pow 3)
    (pow_ne_zero 3 hR_ne))).contDiffWithinAt

theorem deriv_r_scaledPhi {r t : ℝ} (ht : t < P.T) :
    deriv (fun ρ ↦ P.scaledPhi ρ t) r =
      deriv P.phi0 (r / P.rescaleR t) / P.rescaleR t ^ 2 := by
  have hR_ne : P.rescaleR t ≠ 0 := (P.rescaleR_pos ht).ne'
  have hd_arg : HasDerivAt (fun ρ ↦ ρ / P.rescaleR t) (P.rescaleR t)⁻¹ r := by
    have hid : HasDerivAt (fun ρ : ℝ ↦ ρ) 1 r := hasDerivAt_id r
    simpa using hid.div_const (P.rescaleR t)
  have hd_phi0 : HasDerivAt P.phi0 (deriv P.phi0 (r / P.rescaleR t)) (r / P.rescaleR t) :=
    (P.contDiff_phi0.differentiable (by simp) _).hasDerivAt
  have hd := (hd_phi0.comp r hd_arg).div_const (P.rescaleR t)
  change HasDerivAt (fun ρ ↦ P.phi0 (ρ / P.rescaleR t) / P.rescaleR t)
      (deriv P.phi0 (r / P.rescaleR t) * (P.rescaleR t)⁻¹ / P.rescaleR t) r at hd
  have hfn : (fun ρ ↦ P.scaledPhi ρ t) = fun ρ ↦ P.phi0 (ρ / P.rescaleR t) / P.rescaleR t := rfl
  rw [hfn, hd.deriv]
  ring

/-- Self-similar PDE `\eqref{eq:phi-equation}`:
$(\partial_r^2 + r^{-1}\partial_r - r^{-2})\phi - \partial_t \phi = h$ for $r > 0$ and $t < T$. -/
theorem scaledPhi_pde {r t : ℝ} (hr : 0 < r) (ht : t < P.T) :
    deriv (fun u ↦ deriv (fun ρ ↦ P.scaledPhi ρ t) u) r +
      (1 / r) * deriv (fun ρ ↦ P.scaledPhi ρ t) r -
      (1 / r ^ 2) * P.scaledPhi r t -
      deriv (fun s ↦ P.scaledPhi r s) t = P.scaledH r t := by
  have hR_pos : 0 < P.rescaleR t := P.rescaleR_pos ht
  have hR_ne : P.rescaleR t ≠ 0 := hR_pos.ne'
  let ρ : ℝ := r / P.rescaleR t
  have hρ_pos : 0 < ρ := div_pos hr hR_pos
  have hd_arg_r : HasDerivAt (fun u ↦ u / P.rescaleR t) (P.rescaleR t)⁻¹ r := by
    have hid : HasDerivAt (fun u : ℝ ↦ u) 1 r := hasDerivAt_id r
    simpa using hid.div_const (P.rescaleR t)
  have hd_phi0' : HasDerivAt (deriv P.phi0) (deriv (deriv P.phi0) ρ) ρ :=
    ((contDiff_infty_iff_deriv.mp P.contDiff_phi0).2.differentiable (by simp) ρ).hasDerivAt
  have hrr : deriv (fun u ↦ deriv (fun x ↦ P.scaledPhi x t) u) r =
      deriv (deriv P.phi0) ρ / P.rescaleR t ^ 3 := by
    have hev : (fun u ↦ deriv (fun x ↦ P.scaledPhi x t) u) =
        fun u ↦ deriv P.phi0 (u / P.rescaleR t) / P.rescaleR t ^ 2 :=
      funext fun _ ↦ P.deriv_r_scaledPhi ht
    have hd_r := (hd_phi0'.comp r hd_arg_r).div_const (P.rescaleR t ^ 2)
    change HasDerivAt (fun u ↦ deriv P.phi0 (u / P.rescaleR t) / P.rescaleR t ^ 2)
        (deriv (deriv P.phi0) ρ * (P.rescaleR t)⁻¹ / P.rescaleR t ^ 2) r at hd_r
    rw [hev, hd_r.deriv]
    ring
  have hd_R : HasDerivAt P.rescaleR (-(P.rescaleR t)⁻¹) t := by
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * (P.T - s)) (-2) t := by
      have hc : HasDerivAt (fun _ : ℝ ↦ P.T) 0 t := hasDerivAt_const t P.T
      have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
      convert (hc.fun_sub hid).const_mul 2 using 1
      ring
    have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (2 * (P.T - s)))
        (1 / (2 * Real.sqrt (2 * (P.T - t))) * (-2)) t :=
      (Real.hasDerivAt_sqrt (by linarith : 2 * (P.T - t) ≠ 0)).comp t h2
    change HasDerivAt (fun s ↦ Real.sqrt (2 * (P.T - s))) (-(P.rescaleR t)⁻¹) t
    convert hsqrt using 1
    rw [rescaleR_def]
    field_simp [show Real.sqrt (2 * (P.T - t)) ≠ 0 by simpa [rescaleR_def] using hR_ne]
  have hd_t : deriv (fun s ↦ P.scaledPhi r s) t =
      (P.phi0 ρ + ρ * deriv P.phi0 ρ) / P.rescaleR t ^ 3 := by
    have hd_arg_t : HasDerivAt (fun s ↦ r / P.rescaleR s) (r / P.rescaleR t ^ 3) t := by
      have hc : HasDerivAt (fun _ : ℝ ↦ r) 0 t := hasDerivAt_const t r
      have hd_inv := hc.fun_div hd_R hR_ne
      convert hd_inv using 1
      field_simp [hR_ne]
      ring
    have hd_num : HasDerivAt (fun s ↦ P.phi0 (r / P.rescaleR s))
        (deriv P.phi0 ρ * (r / P.rescaleR t ^ 3)) t := by
      have hd_phi0_r : HasDerivAt P.phi0 (deriv P.phi0 ρ) (r / P.rescaleR t) :=
        (P.contDiff_phi0.differentiable (by simp) (r / P.rescaleR t)).hasDerivAt
      exact hd_phi0_r.comp t hd_arg_t
    have hd_q := hd_num.fun_div hd_R hR_ne
    rw [show (fun s ↦ P.scaledPhi r s) = fun s ↦ P.phi0 (r / P.rescaleR s) / P.rescaleR s from rfl,
      hd_q.deriv]
    dsimp only [ρ]
    field_simp [hR_ne]
    ring
  rw [hrr, P.deriv_r_scaledPhi ht, scaledPhi_def, hd_t, scaledH_def]
  have hode := P.phi0_ode hρ_pos
  have halg : deriv (deriv P.phi0) ρ / P.rescaleR t ^ 3 +
      1 / r * (deriv P.phi0 ρ / P.rescaleR t ^ 2) -
      1 / r ^ 2 * (P.phi0 ρ / P.rescaleR t) -
      (P.phi0 ρ + ρ * deriv P.phi0 ρ) / P.rescaleR t ^ 3 =
      (deriv (deriv P.phi0) ρ + (1 / ρ) * deriv P.phi0 ρ - (1 / ρ ^ 2) * P.phi0 ρ -
        P.phi0 ρ - ρ * deriv P.phi0 ρ) / P.rescaleR t ^ 3 := by
    dsimp only [ρ]
    field_simp [hr.ne', hR_ne]
    ring
  rw [halg, hode]

/-- Pointwise bounds `\eqref{eq:phi-pointwise}`: $|\phi(r,t)| \le C r / (r^2 + T - t)$ and
$|\partial_r\phi(r,t)| \le C / (r^2 + T - t)$ for $r \ge 0$ and $t < T$. -/
theorem scaledPhi_pointwise :
    ∃ C > 0, ∀ r : ℝ, 0 ≤ r → ∀ t : ℝ, t < P.T →
      |P.scaledPhi r t| ≤ C * (r / (r ^ 2 + (P.T - t))) ∧
      |deriv (fun ρ ↦ P.scaledPhi ρ t) r| ≤ C / (r ^ 2 + (P.T - t)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := P.phi0_bounds
  refine ⟨C₀, hC₀_pos, fun r hr t ht ↦ ?_⟩
  have hR_pos : 0 < P.rescaleR t := P.rescaleR_pos ht
  have hR_sq : P.rescaleR t ^ 2 = 2 * (P.T - t) := P.rescaleR_sq ht.le
  obtain ⟨hb1, hb2⟩ := hC₀ (r / P.rescaleR t) (div_nonneg hr hR_pos.le)
  have hden : r ^ 2 + (P.T - t) ≤ r ^ 2 + 2 * (P.T - t) := by linarith
  have hpos1 : 0 < r ^ 2 + (P.T - t) := by positivity [show 0 < P.T - t by linarith]
  have hid1 : (r / P.rescaleR t) / (1 + (r / P.rescaleR t) ^ 2) / P.rescaleR t =
      r / (r ^ 2 + 2 * (P.T - t)) := by
    rw [← hR_sq]
    field_simp [hR_pos.ne']
    ring
  have hid2 : 1 / (1 + (r / P.rescaleR t) ^ 2) / P.rescaleR t ^ 2 =
      1 / (r ^ 2 + 2 * (P.T - t)) := by
    rw [← hR_sq]
    field_simp [hR_pos.ne']
    ring
  refine ⟨?_, ?_⟩
  · rw [scaledPhi_def, abs_div, abs_of_pos hR_pos]
    calc |P.phi0 (r / P.rescaleR t)| / P.rescaleR t
        ≤ (C₀ * ((r / P.rescaleR t) / (1 + (r / P.rescaleR t) ^ 2))) / P.rescaleR t :=
          div_le_div_of_nonneg_right hb1 hR_pos.le
      _ = C₀ * (r / (r ^ 2 + 2 * (P.T - t))) := by rw [← hid1]; ring
      _ ≤ C₀ * (r / (r ^ 2 + (P.T - t))) := by gcongr
  · rw [P.deriv_r_scaledPhi ht, abs_div, abs_of_pos (sq_pos_of_pos hR_pos)]
    calc |deriv P.phi0 (r / P.rescaleR t)| / P.rescaleR t ^ 2
        ≤ (C₀ / (1 + (r / P.rescaleR t) ^ 2)) / P.rescaleR t ^ 2 :=
          div_le_div_of_nonneg_right hb2 (sq_nonneg _)
      _ = C₀ * (1 / (1 + (r / P.rescaleR t) ^ 2) / P.rescaleR t ^ 2) := by ring
      _ = C₀ / (r ^ 2 + 2 * (P.T - t)) := by rw [hid2]; ring
      _ ≤ C₀ / (r ^ 2 + (P.T - t)) := div_le_div_of_nonneg_left hC₀_pos.le hpos1 hden

/-- Inner axis vanishing `\eqref{eq:inner-zero}`: $\phi(r,t) = h(r,t) = 0$ for $r \le a R(t)$. -/
theorem scaledPhi_inner_zero {r t : ℝ} (ht : t < P.T) (hr : r ≤ P.a * P.rescaleR t) :
    P.scaledPhi r t = 0 ∧ P.scaledH r t = 0 := by
  have hR_pos : 0 < P.rescaleR t := P.rescaleR_pos ht
  have hdiv : r / P.rescaleR t ≤ P.a := (div_le_iff₀ hR_pos).mpr hr
  have hnot : r / P.rescaleR t ∉ Ioo P.a P.b := fun h ↦ hdiv.not_gt h.1
  rw [scaledPhi_def, scaledH_def, P.phi0_inner_zero hdiv, P.k_eq_zero_of_notMem_Ioo hnot]
  simp

theorem deriv_r_scaledPhi_inner_zero {r t : ℝ} (ht : t < P.T) (hr : r ≤ P.a * P.rescaleR t) :
    deriv (fun ρ ↦ P.scaledPhi ρ t) r = 0 := by
  have hcont : Continuous (deriv (fun ρ ↦ P.scaledPhi ρ t)) := by
    have hfn : (deriv fun ρ ↦ P.scaledPhi ρ t) =
        fun ρ ↦ deriv P.phi0 (ρ / P.rescaleR t) / P.rescaleR t ^ 2 :=
      funext fun _ ↦ P.deriv_r_scaledPhi ht
    rw [hfn]
    exact ((contDiff_infty_iff_deriv.mp P.contDiff_phi0).2.continuous.comp
      (continuous_id.div_const _)).div_const _
  have hlim : Tendsto (deriv (fun ρ ↦ P.scaledPhi ρ t)) (𝓝[<] r)
      (𝓝 (deriv (fun ρ ↦ P.scaledPhi ρ t) r)) :=
    hcont.continuousWithinAt.tendsto
  have hev : (deriv fun ρ ↦ P.scaledPhi ρ t) =ᶠ[𝓝[<] r] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ by
      have hs_lt : s < r := hs
      have hev_s : (fun ρ ↦ P.scaledPhi ρ t) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hs_lt) fun u hu ↦
          (P.scaledPhi_inner_zero ht ((le_of_lt hu).trans hr)).1
      rw [hev_s.deriv_eq, deriv_const]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)

/-- Outer region identities `\eqref{eq:outer-phi}`: $\phi(r, t) = -\beta/r$,
$\partial_r\phi(r, t) = \beta/r^2$, and $h(r, t) = 0$ for $r \ge b R(t)$ ($t < T$). -/
theorem scaledPhi_outer {r t : ℝ} (ht : t < P.T) (hr : P.b * P.rescaleR t ≤ r) :
    P.scaledPhi r t = -P.beta / r ∧
    deriv (fun ρ ↦ P.scaledPhi ρ t) r = P.beta / r ^ 2 ∧
    P.scaledH r t = 0 := by
  have hR_pos : 0 < P.rescaleR t := P.rescaleR_pos ht
  have hdiv : P.b ≤ r / P.rescaleR t := (le_div_iff₀ hR_pos).mpr hr
  have hr_pos : 0 < r := (mul_pos P.b_pos hR_pos).trans_le hr
  have houter_phi : P.scaledPhi r t = -P.beta / r := by
    rw [scaledPhi_def, P.phi0_outer hdiv]
    field_simp [hR_pos.ne', hr_pos.ne']
  have houter_dphi : deriv (fun ρ ↦ P.scaledPhi ρ t) r = P.beta / r ^ 2 := by
    have hcont : ContinuousAt (deriv (fun ρ ↦ P.scaledPhi ρ t)) r := by
      have hfn : (deriv fun ρ ↦ P.scaledPhi ρ t) =
          fun ρ ↦ deriv P.phi0 (ρ / P.rescaleR t) / P.rescaleR t ^ 2 :=
        funext fun _ ↦ P.deriv_r_scaledPhi ht
      rw [hfn]
      exact (((contDiff_infty_iff_deriv.mp P.contDiff_phi0).2.continuous.comp
        (continuous_id.div_const _)).div_const _).continuousAt
    have hev_d : deriv (fun ρ ↦ P.scaledPhi ρ t) =ᶠ[𝓝[>] r] fun ρ ↦ P.beta / ρ ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      have hρ_gt : r < ρ := hρ
      have hev_ρ : (fun u ↦ P.scaledPhi u t) =ᶠ[𝓝 ρ] fun u ↦ -P.beta / u :=
        Filter.eventually_of_mem (Ioi_mem_nhds hρ_gt) fun u (hu : r < u) ↦ by
          dsimp only
          rw [scaledPhi_def, P.phi0_outer ((le_div_iff₀ hR_pos).mpr (hr.trans hu.le))]
          field_simp [hR_pos.ne', (hr_pos.trans hu).ne']
      have hd_u : HasDerivAt (fun u : ℝ ↦ -P.beta / u) (P.beta / ρ ^ 2) ρ := by
        have hc : HasDerivAt (fun _ : ℝ ↦ -P.beta) 0 ρ := hasDerivAt_const ρ (-P.beta)
        have hid : HasDerivAt (fun u : ℝ ↦ u) 1 ρ := hasDerivAt_id ρ
        convert hc.fun_div hid (hr_pos.trans hρ_gt).ne' using 1
        ring
      rw [hev_ρ.deriv_eq, hd_u.deriv]
    have hcont_rhs : ContinuousAt (fun ρ ↦ P.beta / ρ ^ 2) r :=
      continuousAt_const.div (continuousAt_id.pow 2) (sq_pos_of_pos hr_pos).ne'
    exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_d.symm)
  have hnot : r / P.rescaleR t ∉ Ioo P.a P.b := fun h ↦ hdiv.not_gt h.2
  have houter_h : P.scaledH r t = 0 := by
    rw [scaledH_def, P.k_eq_zero_of_notMem_Ioo hnot, zero_div]
  exact ⟨houter_phi, houter_dphi, houter_h⟩

end Core

end AnnularBump

end Papers.arxiv_2608_11553
