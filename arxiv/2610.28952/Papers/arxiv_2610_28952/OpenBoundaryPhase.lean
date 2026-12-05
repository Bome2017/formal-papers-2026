module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustav Jennetten, Bhargav R. Karamched, "On
   the Road Again: How the $N$-Lane TASEP and Local Reservoirs Drive Jamming in Axonal
   Transport", arXiv:2610.28952 (v1), https://arxiv.org/abs/2610.28952v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28952.MultiTrackReduction
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Open-Boundary Multi-Track Phase Diagram and Total-Density Geometry

Formalizes the open-boundary equilibrium conditions $\bar{\rho}(0) = \alpha$ and
$\bar{\rho}(L) = 1 - \beta$, the three-phase partition into Low-Density (LD), High-Density (HD),
and Maximal-Current (MC) regimes, spatial constancy of the diffusive-advective flux at steady
state, continuity and linear $N$-scaling of the macroscopic bulk flux $J = N\rho_b(1 - \rho_b)$,
and the $N$-dependent deformation of the phase boundaries in total-density coordinates
$(\rho(0), \rho(L))$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_28952.openLeftBoundaryEquilibrium_iff`,
  `Papers.arxiv_2610_28952.openRightBoundaryEquilibrium_iff`: open-boundary flux balance
  characterizations $\bar{\rho}_0 = \alpha$ and $\bar{\rho}_L = 1 - \beta$.
- `Papers.arxiv_2610_28952.IsOpenBoundaryLD`, `Papers.arxiv_2610_28952.IsOpenBoundaryHD`,
  `Papers.arxiv_2610_28952.IsOpenBoundaryMC`,
  `Papers.arxiv_2610_28952.openBoundary_rates_iff`,
  `Papers.arxiv_2610_28952.openBoundary_phases_disjoint`,
  `Papers.arxiv_2610_28952.openBoundary_phase_trichotomy`: phase region predicates, $(\alpha,
  \beta)$ rate translations, mutual exclusivity, and trichotomy off the coexistence lines.
- `Papers.arxiv_2610_28952.openBoundaryBulkDensity`,
  `Papers.arxiv_2610_28952.openBoundaryBulkFlux`,
  `Papers.arxiv_2610_28952.continuous_openBoundaryBulkFlux`,
  `Papers.arxiv_2610_28952.openBoundaryBulkFlux_linear_scaling`: bulk on-track density selector,
  continuous steady-state bulk flux on $\mathbb{R} \times \mathbb{R}$, linear $N$-scaling, and
  sharp network capacity bound $J \le N/4$.
- `Papers.arxiv_2610_28952.multiTrackSpatialFlux`,
  `Papers.arxiv_2610_28952.multiTrack_conservation_flux_form`,
  `Papers.arxiv_2610_28952.deriv_multiTrackSpatialFlux_eq_zero_of_steadyState`,
  `Papers.arxiv_2610_28952.multiTrackSpatialFlux_const_of_steadyState`: spatial
  diffusive-advective flux $J = N\bar{\rho}(1 - \bar{\rho}) - \frac{N\varepsilon}{2}\partial_x
  \bar{\rho}$, continuity law $\partial_\tau \rho + \partial_x J = 0$, steady-state spatial
  constancy, and gradient-free bulk reduction.
- `Papers.arxiv_2610_28952.totalDensityPhaseThreshold`,
  `Papers.arxiv_2610_28952.totalDensity_phase_correspondence`,
  `Papers.arxiv_2610_28952.totalDensityLD_mono_tracks`,
  `Papers.arxiv_2610_28952.totalDensityHD_anti_tracks`,
  `Papers.arxiv_2610_28952.strictMono_totalDensityPhaseThreshold`,
  `Papers.arxiv_2610_28952.eventually_lt_totalDensityPhaseThreshold`: total-density phase
  threshold $\rho_{\mathrm{crit}}(N) = \frac{N}{2} + \frac{\Omega_D}{\Omega_A}$, exact phase
  correspondence under $f_a$, LD expansion, HD shrinkage, upward MC threshold shift, and eventual
  right-boundary insensitivity as $N$ grows.
- `Papers.arxiv_2610_28952.openBoundary_highDensity_benchmark`,
  `Papers.arxiv_2610_28952.openBoundary_lowDensity_benchmark`,
  `Papers.arxiv_2610_28952.openBoundary_maximalCurrent_benchmark`,
  `Papers.arxiv_2610_28952.openBoundary_bulkOffTrack_benchmarks`: concrete parameter benchmarks
  at $(N, \Omega_A, \Omega_D) = (5, 1/2, 1/10)$.

## Source correspondence

- `main_JPCL.tex` (`arXiv:2610.28952v1`), lines 131--161 and
  Figure 2 (`NDIM_PHASE_COMBINED.pdf`, panels A--E):
  - Lines 132--136: partition of $(\alpha, \beta)$ and $(\bar{\rho}(0), \bar{\rho}(L))$ into
    Low-Density (LD), High-Density (HD), and Maximal-Current (MC) regimes with capacity $N/4$.
  - Lines 145--155, Eqs. (13)--(14) (`eq:lbound`, `eq:rbound`): open-boundary flux balance
    yielding $\bar{\rho}(0) = \alpha$ and $\bar{\rho}(L) = 1 - \beta$.
  - Lines 157--158 and Figure 2A--B: mapping $(\rho(0), \rho(L)) = (f_a(\bar{\rho}(0)),
    f_a(\bar{\rho}(L)))$ into total-density coordinates, LD growth, HD shrinkage, higher
    $\rho(0)$ requirement for MC, and eventual insensitivity to $\rho(L)$ as $N$ increases.
  - Lines 159--160: conservation form $\rho_t + J_x = 0$ with $J = N\bar{\rho}(1 - \bar{\rho}) -
    \frac{N\varepsilon}{2}\bar{\rho}_x$, steady-state constancy of $J$, bulk reduction to
    $J = N\rho_b(1 - \rho_b)$, $N$-independence of $\rho_b$, and linear scaling of $J$ with $N$.
  - Line 141 and Figure 2C--E: concrete benchmarks at $N = 5, \Omega_A = 0.5, \Omega_D = 0.1$ for
    $(\alpha, \beta) = (0.9, 0.3)$ (panel C, HD), $(0.2, 0.8)$ (panel D, LD), and $(0.7, 0.8)$
    (panel E, MC), including bulk on-track, off-track, and total densities.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_28952

open ProbabilityTheory Set Filter
open scoped Topology

section BoundaryConditionsAndPhases

/-- Left open-boundary flux balance: for $N \ge 1$ and $\bar{\rho}_0 < 1$,
$N\alpha(1 - \bar{\rho}_0) - N\bar{\rho}_0(1 - \bar{\rho}_0) = 0 \iff \bar{\rho}_0 = \alpha$. -/
theorem openLeftBoundaryEquilibrium_iff {N : ℕ} (hN : 1 ≤ N) (α : ℝ)
    {ρbar₀ : ℝ} (hρbar₀ : ρbar₀ < 1) :
    (N : ℝ) * α * (1 - ρbar₀) - (N : ℝ) * ρbar₀ * (1 - ρbar₀) = 0 ↔ ρbar₀ = α := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1_ne : 1 - ρbar₀ ≠ 0 := by linarith
  constructor
  · intro h
    have hfac : (N : ℝ) * (1 - ρbar₀) * (α - ρbar₀) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hN1 | hsub
    · exact False.elim (mul_ne_zero hN_ne h1_ne hN1)
    · linarith
  · rintro rfl
    ring

/-- Right open-boundary flux balance: for $N \ge 1$ and $0 < \bar{\rho}_L$,
$-N\beta\bar{\rho}_L + N\bar{\rho}_L(1 - \bar{\rho}_L) = 0 \iff \bar{\rho}_L = 1 - \beta$. -/
theorem openRightBoundaryEquilibrium_iff {N : ℕ} (hN : 1 ≤ N) (β : ℝ)
    {ρbarL : ℝ} (hρbarL : 0 < ρbarL) :
    -(N : ℝ) * β * ρbarL + (N : ℝ) * ρbarL * (1 - ρbarL) = 0 ↔ ρbarL = 1 - β := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL_ne : ρbarL ≠ 0 := ne_of_gt hρbarL
  constructor
  · intro h
    have hfac : (N : ℝ) * ρbarL * (1 - β - ρbarL) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hNL | hsub
    · exact False.elim (mul_ne_zero hN_ne hL_ne hNL)
    · linarith
  · rintro rfl
    ring

/-- Low-density (LD) region in $(\bar{\rho}_0, \bar{\rho}_L)$ boundary-density space:
$\bar{\rho}_0 < 1/2$ and $\bar{\rho}_0 + \bar{\rho}_L < 1$. -/
def IsOpenBoundaryLD (ρbar₀ ρbarL : ℝ) : Prop :=
  ρbar₀ < 1 / 2 ∧ ρbar₀ + ρbarL < 1

lemma isOpenBoundaryLD_def (ρbar₀ ρbarL : ℝ) :
    IsOpenBoundaryLD ρbar₀ ρbarL = (ρbar₀ < 1 / 2 ∧ ρbar₀ + ρbarL < 1) := by rfl

@[simp, grind =]
lemma isOpenBoundaryLD_iff (ρbar₀ ρbarL : ℝ) :
    IsOpenBoundaryLD ρbar₀ ρbarL ↔ ρbar₀ < 1 / 2 ∧ ρbar₀ + ρbarL < 1 := by rfl

/-- High-density (HD) region in $(\bar{\rho}_0, \bar{\rho}_L)$ boundary-density space:
$1/2 < \bar{\rho}_L$ and $1 < \bar{\rho}_0 + \bar{\rho}_L$. -/
def IsOpenBoundaryHD (ρbar₀ ρbarL : ℝ) : Prop :=
  1 / 2 < ρbarL ∧ 1 < ρbar₀ + ρbarL

lemma isOpenBoundaryHD_def (ρbar₀ ρbarL : ℝ) :
    IsOpenBoundaryHD ρbar₀ ρbarL = (1 / 2 < ρbarL ∧ 1 < ρbar₀ + ρbarL) := by rfl

@[simp, grind =]
lemma isOpenBoundaryHD_iff (ρbar₀ ρbarL : ℝ) :
    IsOpenBoundaryHD ρbar₀ ρbarL ↔ 1 / 2 < ρbarL ∧ 1 < ρbar₀ + ρbarL := by rfl

/-- Maximal-current (MC) region in $(\bar{\rho}_0, \bar{\rho}_L)$ boundary-density space:
$1/2 < \bar{\rho}_0$ and $\bar{\rho}_L < 1/2$. -/
def IsOpenBoundaryMC (ρbar₀ ρbarL : ℝ) : Prop :=
  1 / 2 < ρbar₀ ∧ ρbarL < 1 / 2

lemma isOpenBoundaryMC_def (ρbar₀ ρbarL : ℝ) :
    IsOpenBoundaryMC ρbar₀ ρbarL = (1 / 2 < ρbar₀ ∧ ρbarL < 1 / 2) := by rfl

@[simp, grind =]
lemma isOpenBoundaryMC_iff (ρbar₀ ρbarL : ℝ) :
    IsOpenBoundaryMC ρbar₀ ρbarL ↔ 1 / 2 < ρbar₀ ∧ ρbarL < 1 / 2 := by rfl

/-- Translation of the open-boundary phase predicates between $(\alpha, \beta)$ entry/exit
rates and $(\bar{\rho}_0, \bar{\rho}_L) = (\alpha, 1 - \beta)$ boundary densities. -/
theorem openBoundary_rates_iff (α β : ℝ) :
    (IsOpenBoundaryLD α (1 - β) ↔ α < 1 / 2 ∧ α < β) ∧
      (IsOpenBoundaryHD α (1 - β) ↔ β < 1 / 2 ∧ β < α) ∧
      (IsOpenBoundaryMC α (1 - β) ↔ 1 / 2 < α ∧ 1 / 2 < β) := by
  rw [isOpenBoundaryLD_iff, isOpenBoundaryHD_iff, isOpenBoundaryMC_iff]
  refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- Mutual exclusivity of the LD, HD, and MC open-boundary regions. -/
theorem openBoundary_phases_disjoint (ρbar₀ ρbarL : ℝ) :
    ¬ (IsOpenBoundaryLD ρbar₀ ρbarL ∧ IsOpenBoundaryHD ρbar₀ ρbarL) ∧
      ¬ (IsOpenBoundaryLD ρbar₀ ρbarL ∧ IsOpenBoundaryMC ρbar₀ ρbarL) ∧
      ¬ (IsOpenBoundaryHD ρbar₀ ρbarL ∧ IsOpenBoundaryMC ρbar₀ ρbarL) := by
  rw [isOpenBoundaryLD_iff, isOpenBoundaryHD_iff, isOpenBoundaryMC_iff]
  refine ⟨?_, ?_, ?_⟩ <;> intro ⟨h₁, h₂⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- Off the three coexistence boundaries ($\bar{\rho}_0 + \bar{\rho}_L = 1$,
$\bar{\rho}_0 = 1/2$, $\bar{\rho}_L = 1/2$), every boundary state $(\bar{\rho}_0, \bar{\rho}_L)$
belongs to at least one (hence by disjointness, a unique one) of LD, HD, or MC. -/
theorem openBoundary_phase_trichotomy {ρbar₀ ρbarL : ℝ}
    (hne₀ : ρbar₀ ≠ 1 / 2) (hneL : ρbarL ≠ 1 / 2) (hnesum : ρbar₀ + ρbarL ≠ 1) :
    IsOpenBoundaryLD ρbar₀ ρbarL ∨ IsOpenBoundaryHD ρbar₀ ρbarL ∨
      IsOpenBoundaryMC ρbar₀ ρbarL := by
  rw [isOpenBoundaryLD_iff, isOpenBoundaryHD_iff, isOpenBoundaryMC_iff]
  rcases lt_or_gt_of_ne hne₀ with h0_lt | h0_gt
  · rcases lt_or_gt_of_ne hnesum with hsum_lt | hsum_gt
    · exact Or.inl ⟨h0_lt, hsum_lt⟩
    · exact Or.inr (Or.inl ⟨by linarith, hsum_gt⟩)
  · rcases lt_or_gt_of_ne hneL with hL_lt | hL_gt
    · exact Or.inr (Or.inr ⟨h0_gt, hL_lt⟩)
    · exact Or.inr (Or.inl ⟨hL_gt, by linarith⟩)

end BoundaryConditionsAndPhases

section BulkFluxAndSteadyStateConstancy

/-- Per-track bulk density $\rho_b$ selected by the open-boundary densities
$(\bar{\rho}_0, \bar{\rho}_L)$: equals $1/2$ in the maximal-current sector
($1/2 \le \bar{\rho}_0$ and $\bar{\rho}_L \le 1/2$), $\bar{\rho}_0$ when
$\bar{\rho}_0 + \bar{\rho}_L \le 1$ outside maximal current, and $\bar{\rho}_L$ otherwise. -/
noncomputable def openBoundaryBulkDensity (ρbar₀ ρbarL : ℝ) : ℝ :=
  if 1 / 2 ≤ ρbar₀ ∧ ρbarL ≤ 1 / 2 then 1 / 2
  else if ρbar₀ + ρbarL ≤ 1 then ρbar₀
  else ρbarL

lemma openBoundaryBulkDensity_def :
    openBoundaryBulkDensity = fun ρbar₀ ρbarL ↦
      if 1 / 2 ≤ ρbar₀ ∧ ρbarL ≤ 1 / 2 then 1 / 2
      else if ρbar₀ + ρbarL ≤ 1 then ρbar₀
      else ρbarL := by rfl

@[grind =]
lemma openBoundaryBulkDensity_apply (ρbar₀ ρbarL : ℝ) :
    openBoundaryBulkDensity ρbar₀ ρbarL =
      if 1 / 2 ≤ ρbar₀ ∧ ρbarL ≤ 1 / 2 then 1 / 2
      else if ρbar₀ + ρbarL ≤ 1 then ρbar₀
      else ρbarL := by rfl

/-- In the low-density (LD) regime, the per-track bulk density equals the left-boundary density
$\bar{\rho}_0$. -/
theorem openBoundaryBulkDensity_of_LD {ρbar₀ ρbarL : ℝ}
    (h : IsOpenBoundaryLD ρbar₀ ρbarL) :
    openBoundaryBulkDensity ρbar₀ ρbarL = ρbar₀ := by
  rw [isOpenBoundaryLD_iff] at h
  rw [openBoundaryBulkDensity_apply]
  split_ifs with hMC hsum
  · linarith [h.1, hMC.1]
  · rfl
  · linarith [h.2]

/-- In the high-density (HD) regime, the per-track bulk density equals the right-boundary density
$\bar{\rho}_L$. -/
theorem openBoundaryBulkDensity_of_HD {ρbar₀ ρbarL : ℝ}
    (h : IsOpenBoundaryHD ρbar₀ ρbarL) :
    openBoundaryBulkDensity ρbar₀ ρbarL = ρbarL := by
  rw [isOpenBoundaryHD_iff] at h
  rw [openBoundaryBulkDensity_apply]
  split_ifs with hMC hsum
  · linarith [h.1, hMC.2]
  · linarith [h.2]
  · rfl

/-- In the maximal-current (MC) regime, the per-track bulk density equals $1/2$. -/
theorem openBoundaryBulkDensity_of_MC {ρbar₀ ρbarL : ℝ}
    (h : IsOpenBoundaryMC ρbar₀ ρbarL) :
    openBoundaryBulkDensity ρbar₀ ρbarL = 1 / 2 := by
  rw [isOpenBoundaryMC_iff] at h
  rw [openBoundaryBulkDensity_apply, ite_eq_left_iff]
  intro hnot
  exact False.elim (hnot ⟨h.1.le, h.2.le⟩)

/-- Steady-state macroscopic bulk flux $J = N \rho_b (1 - \rho_b)$ determined by the
open-boundary densities $(\bar{\rho}_0, \bar{\rho}_L)$. -/
noncomputable def openBoundaryBulkFlux (N : ℕ) (ρbar₀ ρbarL : ℝ) : ℝ :=
  (N : ℝ) * tasepFlux (openBoundaryBulkDensity ρbar₀ ρbarL)

lemma openBoundaryBulkFlux_def :
    openBoundaryBulkFlux = fun (N : ℕ) ρbar₀ ρbarL ↦
      (N : ℝ) * tasepFlux (openBoundaryBulkDensity ρbar₀ ρbarL) := by rfl

@[simp, grind =]
lemma openBoundaryBulkFlux_apply (N : ℕ) (ρbar₀ ρbarL : ℝ) :
    openBoundaryBulkFlux N ρbar₀ ρbarL =
      (N : ℝ) * tasepFlux (openBoundaryBulkDensity ρbar₀ ρbarL) := by rfl

/-- Spatial diffusive-advective flux $J(x) = N\bar{\rho}(x)(1 - \bar{\rho}(x)) -
\frac{N\varepsilon}{2}\partial_x\bar{\rho}(x)$ of the $N$-track conservation equation. -/
noncomputable def multiTrackSpatialFlux (N : ℕ) (ε : ℝ) (ρbar : ℝ → ℝ) (x : ℝ) : ℝ :=
  (N : ℝ) * tasepFlux (ρbar x) - ((N : ℝ) * ε / 2) * deriv ρbar x

lemma multiTrackSpatialFlux_def :
    multiTrackSpatialFlux = fun (N : ℕ) ε ρbar x ↦
      (N : ℝ) * tasepFlux (ρbar x) - ((N : ℝ) * ε / 2) * deriv ρbar x := by rfl

@[simp, grind =]
lemma multiTrackSpatialFlux_apply (N : ℕ) (ε : ℝ) (ρbar : ℝ → ℝ) (x : ℝ) :
    multiTrackSpatialFlux N ε ρbar x =
      (N : ℝ) * tasepFlux (ρbar x) - ((N : ℝ) * ε / 2) * deriv ρbar x := by rfl

/-- Exact spatial derivative of the multi-track diffusive-advective flux for any profile
differentiable twice at $x$. -/
theorem hasDerivAt_multiTrackSpatialFlux (N : ℕ) (ε : ℝ) {ρbar : ℝ → ℝ} {x : ℝ}
    (hx : DifferentiableAt ℝ ρbar x) (hxx : DifferentiableAt ℝ (deriv ρbar) x) :
    HasDerivAt (multiTrackSpatialFlux N ε ρbar)
      ((N : ℝ) * deriv (fun y ↦ tasepFlux (ρbar y)) x -
        ((N : ℝ) * ε / 2) * iteratedDeriv 2 ρbar x) x := by
  have hflux_diff : DifferentiableAt ℝ (fun y ↦ tasepFlux (ρbar y)) x := by
    rw [show (fun y ↦ tasepFlux (ρbar y)) = fun y ↦ ρbar y * (1 - ρbar y) from
      funext fun y ↦ tasepFlux_def (ρbar y)]
    exact hx.mul ((differentiableAt_const (1 : ℝ)).sub hx)
  have hiter2 : iteratedDeriv 2 ρbar x = deriv (deriv ρbar) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [multiTrackSpatialFlux_def, hiter2]
  exact (hflux_diff.hasDerivAt.const_mul (N : ℝ)).sub
    (hxx.hasDerivAt.const_mul ((N : ℝ) * ε / 2))

/-- Continuity-equation form $\partial_\tau (\rho_0 + N\bar{\rho}) + \partial_x J = 0$ of the
total motor conservation law for any solution of the continuum mean-field PDE system. -/
theorem multiTrack_conservation_flux_form {N : ℕ} {ΩA ΩD ε : ℝ}
    {ρ₀ ρbar : ℝ × ℝ → ℝ} {x τ : ℝ}
    (hsol : IsMultiTrackMeanFieldSolAt N ΩA ΩD ε ρ₀ ρbar x τ) :
    deriv (fun s ↦ ρ₀ (x, s) + (N : ℝ) * ρbar (x, s)) τ +
      deriv (multiTrackSpatialFlux N ε (fun y ↦ ρbar (y, τ))) x = 0 := by
  have hcons := (multiTrack_total_conservation hsol).2
  rw [isMultiTrackMeanFieldSolAt_iff] at hsol
  obtain ⟨_, _, hxbar, hxxbar, _, _⟩ := hsol
  have hdJ := (hasDerivAt_multiTrackSpatialFlux N ε hxbar hxxbar).deriv
  rw [hcons, hdJ]
  ring

/-- At any steady-state point ($\partial_\tau \bar{\rho} = 0$) of the reduced adiabatic PDE,
the spatial derivative of the diffusive-advective flux vanishes ($\partial_x J = 0$). -/
theorem deriv_multiTrackSpatialFlux_eq_zero_of_steadyState {N : ℕ} {ΩA ΩD ε : ℝ}
    {ρbar : ℝ × ℝ → ℝ} {x τ : ℝ}
    (hsol : IsAdiabaticReducedSolAt N ΩA ΩD ε ρbar x τ)
    (hsteady : deriv (fun s ↦ ρbar (x, s)) τ = 0) :
    deriv (multiTrackSpatialFlux N ε (fun y ↦ ρbar (y, τ))) x = 0 := by
  rw [isAdiabaticReducedSolAt_iff] at hsol
  obtain ⟨_, hxbar, hxxbar, hpde⟩ := hsol
  rw [hsteady, mul_zero] at hpde
  rw [(hasDerivAt_multiTrackSpatialFlux N ε hxbar hxxbar).deriv]
  linear_combination (N : ℝ) * hpde

/-- Spatial constancy of the steady-state flux: if $\bar{\rho}$ solves the reduced adiabatic PDE
with $\partial_\tau \bar{\rho}(x, \tau) = 0$ at every $x \in [a, b]$ ($a \le b$), then the
diffusive-advective flux takes the same value at $a$ and $b$. -/
theorem multiTrackSpatialFlux_const_of_steadyState {N : ℕ} {ΩA ΩD ε : ℝ}
    {ρbar : ℝ × ℝ → ℝ} {a b τ : ℝ} (hab : a ≤ b)
    (hsol : ∀ x ∈ Icc a b, IsAdiabaticReducedSolAt N ΩA ΩD ε ρbar x τ)
    (hsteady : ∀ x ∈ Icc a b, deriv (fun s ↦ ρbar (x, s)) τ = 0) :
    multiTrackSpatialFlux N ε (fun y ↦ ρbar (y, τ)) a =
      multiTrackSpatialFlux N ε (fun y ↦ ρbar (y, τ)) b := by
  set J : ℝ → ℝ := multiTrackSpatialFlux N ε (fun y ↦ ρbar (y, τ))
  have hJ_hd : ∀ x ∈ Icc a b, HasDerivAt J 0 x := fun x hx ↦ by
    have hdx0 := deriv_multiTrackSpatialFlux_eq_zero_of_steadyState (hsol x hx) (hsteady x hx)
    have h := hsol x hx
    rw [isAdiabaticReducedSolAt_iff] at h
    obtain ⟨_, hxbar, hxxbar, _⟩ := h
    have hd := hasDerivAt_multiTrackSpatialFlux N ε hxbar hxxbar
    rwa [← hd.deriv, hdx0] at hd
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · have hcont : ContinuousOn J (Icc a b) := fun x hx ↦
      (hJ_hd x hx).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope J (fun _ ↦ 0) hlt hcont
      fun x hx ↦ hJ_hd x ⟨hx.1.le, hx.2.le⟩
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hsub : J b - J a = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
    linarith

/-- At any bulk location where the spatial density gradient vanishes
($\partial_x \bar{\rho} = 0$), the diffusive-advective flux reduces to the purely convective
expression $N \cdot \mathrm{tasepFlux}(\bar{\rho}(x))$. -/
theorem multiTrackSpatialFlux_of_deriv_eq_zero (N : ℕ) (ε : ℝ) {ρbar : ℝ → ℝ} {x : ℝ}
    (hgrad : deriv ρbar x = 0) :
    multiTrackSpatialFlux N ε ρbar x = (N : ℝ) * tasepFlux (ρbar x) := by
  rw [multiTrackSpatialFlux_apply, hgrad, mul_zero, sub_zero]

/-- Under open-boundary conditions, the steady-state macroscopic bulk flux scales linearly with
the track count $N$:
$J_N(\bar{\rho}_0, \bar{\rho}_L) = N \cdot J_1(\bar{\rho}_0, \bar{\rho}_L)$. -/
theorem openBoundaryBulkFlux_linear_scaling (N : ℕ) (ρbar₀ ρbarL : ℝ) :
    openBoundaryBulkFlux N ρbar₀ ρbarL = (N : ℝ) * openBoundaryBulkFlux 1 ρbar₀ ρbarL := by
  simp [openBoundaryBulkFlux_apply]

/-- Universal network capacity bound: for every track count $N$ and boundary state
$(\bar{\rho}_0, \bar{\rho}_L)$, the steady-state bulk flux satisfies $J \le N / 4$. -/
theorem openBoundaryBulkFlux_le_capacity (N : ℕ) (ρbar₀ ρbarL : ℝ) :
    openBoundaryBulkFlux N ρbar₀ ρbarL ≤ (N : ℝ) / 4 := by
  rw [openBoundaryBulkFlux_apply]
  have hle : tasepFlux (openBoundaryBulkDensity ρbar₀ ρbarL) ≤ 1 / 4 :=
    tasepFlux_le_quarter _
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

/-- In the maximal-current (MC) regime, the steady-state bulk flux attains the full network
capacity $N / 4$. -/
theorem openBoundaryBulkFlux_eq_capacity_of_MC (N : ℕ) {ρbar₀ ρbarL : ℝ}
    (hMC : IsOpenBoundaryMC ρbar₀ ρbarL) :
    openBoundaryBulkFlux N ρbar₀ ρbarL = (N : ℝ) / 4 := by
  rw [openBoundaryBulkFlux_apply, openBoundaryBulkDensity_of_MC hMC, tasepFlux_half]
  ring

/-- In the low-density (LD) regime with $N \ge 1$, the steady-state bulk flux is strictly below
the network capacity $N / 4$. -/
theorem openBoundaryBulkFlux_lt_capacity_of_LD {N : ℕ} (hN : 1 ≤ N) {ρbar₀ ρbarL : ℝ}
    (hLD : IsOpenBoundaryLD ρbar₀ ρbarL) :
    openBoundaryBulkFlux N ρbar₀ ρbarL < (N : ℝ) / 4 := by
  rw [openBoundaryBulkFlux_apply, openBoundaryBulkDensity_of_LD hLD, tasepFlux_def]
  rw [isOpenBoundaryLD_iff] at hLD
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsq : 0 < (ρbar₀ - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hLD.1))
  have hlt : ρbar₀ * (1 - ρbar₀) < 1 / 4 := by nlinarith
  nlinarith

/-- In the high-density (HD) regime with $N \ge 1$, the steady-state bulk flux is strictly below
the network capacity $N / 4$. -/
theorem openBoundaryBulkFlux_lt_capacity_of_HD {N : ℕ} (hN : 1 ≤ N) {ρbar₀ ρbarL : ℝ}
    (hHD : IsOpenBoundaryHD ρbar₀ ρbarL) :
    openBoundaryBulkFlux N ρbar₀ ρbarL < (N : ℝ) / 4 := by
  rw [openBoundaryBulkFlux_apply, openBoundaryBulkDensity_of_HD hHD, tasepFlux_def]
  rw [isOpenBoundaryHD_iff] at hHD
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsq : 0 < (ρbarL - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt hHD.1))
  have hlt : ρbarL * (1 - ρbarL) < 1 / 4 := by nlinarith
  nlinarith

private lemma continuous_tasepFlux : Continuous tasepFlux := by
  rw [show tasepFlux = fun r : ℝ ↦ r * (1 - r) from funext tasepFlux_def]
  exact continuous_id.mul (continuous_const.sub continuous_id)

/-- Although the bulk density jumps across the shock coexistence line $\bar{\rho}_0 + \bar{\rho}_L
= 1$, the steady-state macroscopic bulk flux is continuous across all of $\mathbb{R}^2$, including
all three phase boundaries. -/
theorem continuous_openBoundaryBulkFlux (N : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ openBoundaryBulkFlux N p.1 p.2) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ if p.1 + p.2 ≤ 1 then tasepFlux p.1 else tasepFlux p.2
  have hg : Continuous g := by
    refine continuous_if_le (continuous_fst.add continuous_snd) continuous_const
      (continuous_tasepFlux.comp continuous_fst).continuousOn
      (continuous_tasepFlux.comp continuous_snd).continuousOn fun p hp ↦ ?_
    have hp2 : p.2 = 1 - p.1 := by linarith
    rw [hp2, tasepFlux_symm]
  let φ : ℝ × ℝ → ℝ := fun p ↦ max (1 / 2 - p.1) (p.2 - 1 / 2)
  have hφ : Continuous φ :=
    (continuous_const.sub continuous_fst).max (continuous_snd.sub continuous_const)
  have hflux : Continuous (fun p : ℝ × ℝ ↦ if φ p ≤ 0 then tasepFlux (1 / 2) else g p) := by
    refine continuous_if_le hφ continuous_const continuous_const.continuousOn hg.continuousOn
      fun p hp ↦ ?_
    have hle : max (1 / 2 - p.1) (p.2 - 1 / 2) ≤ 0 := hp.le
    rw [max_le_iff] at hle
    dsimp only [g]
    split_ifs with hsum
    · have hp1 : p.1 = 1 / 2 := by
        by_contra hne
        have hgt : 1 / 2 < p.1 := lt_of_le_of_ne (by linarith [hle.1]) (Ne.symm hne)
        have hlt2 : p.2 < 1 / 2 := by linarith
        have hmax_lt : max (1 / 2 - p.1) (p.2 - 1 / 2) < 0 :=
          max_lt_iff.mpr ⟨by linarith, by linarith⟩
        linarith [hp]
      rw [hp1]
    · have hp2 : p.2 = 1 / 2 := by
        by_contra hne
        have hlt2 : p.2 < 1 / 2 := lt_of_le_of_ne (by linarith [hle.2]) hne
        have hp1_le : p.1 ≤ 1 / 2 := by
          by_contra hgt1
          push Not at hgt1
          have hmax_lt : max (1 / 2 - p.1) (p.2 - 1 / 2) < 0 :=
            max_lt_iff.mpr ⟨by linarith, by linarith⟩
          linarith [hp]
        linarith
      rw [hp2]
  have heq : (fun p : ℝ × ℝ ↦ openBoundaryBulkFlux N p.1 p.2) =
      fun p : ℝ × ℝ ↦ (N : ℝ) * (if φ p ≤ 0 then tasepFlux (1 / 2) else g p) := by
    ext ⟨x, y⟩
    have hiff : φ (x, y) ≤ 0 ↔ 1 / 2 ≤ x ∧ y ≤ 1 / 2 := by
      dsimp only [φ]
      rw [max_le_iff]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [openBoundaryBulkFlux_apply, openBoundaryBulkDensity_apply]
    by_cases hmc : 1 / 2 ≤ x ∧ y ≤ 1 / 2
    · have hφ0 : φ (x, y) ≤ 0 := hiff.mpr hmc
      simp only [hmc, and_self, ↓reduceIte, hφ0]
    · have hφ0 : ¬ φ (x, y) ≤ 0 := fun h ↦ hmc (hiff.mp h)
      simp only [hmc, ↓reduceIte, hφ0, g]
      split_ifs <;> rfl
  rw [heq]
  exact continuous_const.mul hflux

end BulkFluxAndSteadyStateConstancy

section TotalDensityCoordinatesAndNShift

/-- Critical total boundary density $\rho_{\mathrm{crit}}(N) = f_a(1/2)$ separating the
maximal-current regime from low-density and high-density regimes in total-density coordinates
$(\rho_0, \rho_L)$. -/
noncomputable def totalDensityPhaseThreshold (N : ℕ) (ΩA ΩD : ℝ) : ℝ :=
  totalDensityFromOnTrack N ΩA ΩD (1 / 2)

lemma totalDensityPhaseThreshold_def :
    totalDensityPhaseThreshold = fun N ΩA ΩD ↦ totalDensityFromOnTrack N ΩA ΩD (1 / 2) := by rfl

@[simp, grind =]
lemma totalDensityPhaseThreshold_apply (N : ℕ) (ΩA ΩD : ℝ) :
    totalDensityPhaseThreshold N ΩA ΩD = totalDensityFromOnTrack N ΩA ΩD (1 / 2) := by rfl

/-- Closed-form formula $\rho_{\mathrm{crit}}(N) = \frac{N}{2} + \frac{\Omega_D}{\Omega_A}$
for $\Omega_A \ne 0$. -/
theorem totalDensityPhaseThreshold_eq (N : ℕ) {ΩA : ℝ} (hΩA : ΩA ≠ 0) (ΩD : ℝ) :
    totalDensityPhaseThreshold N ΩA ΩD = (N : ℝ) / 2 + ΩD / ΩA := by
  rw [totalDensityPhaseThreshold_apply, totalDensityFromOnTrack_def]
  field_simp [hΩA]
  ring

/-- Total-density LD region in $(\rho_0, \rho_L) \in [0, \infty)^2$:
$\rho_0 < \rho_{\mathrm{crit}}(N)$ and $f_a^{-1}(\rho_0) + f_a^{-1}(\rho_L) < 1$. -/
def IsTotalDensityLD (N : ℕ) (ΩA ΩD ρ₀ ρL : ℝ) : Prop :=
  ρ₀ < totalDensityPhaseThreshold N ΩA ΩD ∧
    onTrackFromTotal N ΩA ΩD ρ₀ + onTrackFromTotal N ΩA ΩD ρL < 1

lemma isTotalDensityLD_def (N : ℕ) (ΩA ΩD ρ₀ ρL : ℝ) :
    IsTotalDensityLD N ΩA ΩD ρ₀ ρL =
      (ρ₀ < totalDensityPhaseThreshold N ΩA ΩD ∧
        onTrackFromTotal N ΩA ΩD ρ₀ + onTrackFromTotal N ΩA ΩD ρL < 1) := by rfl

@[simp, grind =]
lemma isTotalDensityLD_iff (N : ℕ) (ΩA ΩD ρ₀ ρL : ℝ) :
    IsTotalDensityLD N ΩA ΩD ρ₀ ρL ↔
      ρ₀ < totalDensityPhaseThreshold N ΩA ΩD ∧
        onTrackFromTotal N ΩA ΩD ρ₀ + onTrackFromTotal N ΩA ΩD ρL < 1 := by rfl

/-- Total-density HD region in $(\rho_0, \rho_L) \in [0, \infty)^2$:
$\rho_{\mathrm{crit}}(N) < \rho_L$ and $1 < f_a^{-1}(\rho_0) + f_a^{-1}(\rho_L)$. -/
def IsTotalDensityHD (N : ℕ) (ΩA ΩD ρ₀ ρL : ℝ) : Prop :=
  totalDensityPhaseThreshold N ΩA ΩD < ρL ∧
    1 < onTrackFromTotal N ΩA ΩD ρ₀ + onTrackFromTotal N ΩA ΩD ρL

lemma isTotalDensityHD_def (N : ℕ) (ΩA ΩD ρ₀ ρL : ℝ) :
    IsTotalDensityHD N ΩA ΩD ρ₀ ρL =
      (totalDensityPhaseThreshold N ΩA ΩD < ρL ∧
        1 < onTrackFromTotal N ΩA ΩD ρ₀ + onTrackFromTotal N ΩA ΩD ρL) := by rfl

@[simp, grind =]
lemma isTotalDensityHD_iff (N : ℕ) (ΩA ΩD ρ₀ ρL : ℝ) :
    IsTotalDensityHD N ΩA ΩD ρ₀ ρL ↔
      totalDensityPhaseThreshold N ΩA ΩD < ρL ∧
        1 < onTrackFromTotal N ΩA ΩD ρ₀ + onTrackFromTotal N ΩA ΩD ρL := by rfl

/-- Total-density MC region in $(\rho_0, \rho_L) \in [0, \infty)^2$:
$\rho_{\mathrm{crit}}(N) < \rho_0$ and $\rho_L < \rho_{\mathrm{crit}}(N)$. -/
def IsTotalDensityMC (N : ℕ) (ΩA ΩD ρ₀ ρL : ℝ) : Prop :=
  totalDensityPhaseThreshold N ΩA ΩD < ρ₀ ∧ ρL < totalDensityPhaseThreshold N ΩA ΩD

lemma isTotalDensityMC_def (N : ℕ) (ΩA ΩD ρ₀ ρL : ℝ) :
    IsTotalDensityMC N ΩA ΩD ρ₀ ρL =
      (totalDensityPhaseThreshold N ΩA ΩD < ρ₀ ∧
        ρL < totalDensityPhaseThreshold N ΩA ΩD) := by rfl

@[simp, grind =]
lemma isTotalDensityMC_iff (N : ℕ) (ΩA ΩD ρ₀ ρL : ℝ) :
    IsTotalDensityMC N ΩA ΩD ρ₀ ρL ↔
      totalDensityPhaseThreshold N ΩA ΩD < ρ₀ ∧
        ρL < totalDensityPhaseThreshold N ΩA ΩD := by rfl

/-- Mutual exclusivity of the LD, HD, and MC phase regions in total-density coordinates. -/
theorem totalDensity_phases_disjoint (N : ℕ) (ΩA ΩD ρ₀ ρL : ℝ) :
    ¬ (IsTotalDensityLD N ΩA ΩD ρ₀ ρL ∧ IsTotalDensityHD N ΩA ΩD ρ₀ ρL) ∧
      ¬ (IsTotalDensityLD N ΩA ΩD ρ₀ ρL ∧ IsTotalDensityMC N ΩA ΩD ρ₀ ρL) ∧
      ¬ (IsTotalDensityHD N ΩA ΩD ρ₀ ρL ∧ IsTotalDensityMC N ΩA ΩD ρ₀ ρL) := by
  rw [isTotalDensityLD_iff, isTotalDensityHD_iff, isTotalDensityMC_iff]
  refine ⟨?_, ?_, ?_⟩ <;> intro ⟨h₁, h₂⟩ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- Exact correspondence between the open-boundary phase diagram in on-track boundary coordinates
$(\bar{\rho}_0, \bar{\rho}_L) \in [0, 1)^2$ and the transformed phase diagram in total-density
coordinates $(\rho_0, \rho_L) = (f_a(\bar{\rho}_0), f_a(\bar{\rho}_L))$. -/
theorem totalDensity_phase_correspondence {N : ℕ} (hN : 1 ≤ N) {ΩA ΩD : ℝ}
    (hΩA : 0 < ΩA) (hΩD : 0 < ΩD) {ρbar₀ ρbarL : ℝ}
    (h₀ : ρbar₀ ∈ Ico 0 1) (hL : ρbarL ∈ Ico 0 1) :
    (IsTotalDensityLD N ΩA ΩD (totalDensityFromOnTrack N ΩA ΩD ρbar₀)
      (totalDensityFromOnTrack N ΩA ΩD ρbarL) ↔ IsOpenBoundaryLD ρbar₀ ρbarL) ∧
    (IsTotalDensityHD N ΩA ΩD (totalDensityFromOnTrack N ΩA ΩD ρbar₀)
      (totalDensityFromOnTrack N ΩA ΩD ρbarL) ↔ IsOpenBoundaryHD ρbar₀ ρbarL) ∧
    (IsTotalDensityMC N ΩA ΩD (totalDensityFromOnTrack N ΩA ΩD ρbar₀)
      (totalDensityFromOnTrack N ΩA ΩD ρbarL) ↔ IsOpenBoundaryMC ρbar₀ ρbarL) := by
  have hmono := strictMonoOn_totalDensityFromOnTrack hN hΩA hΩD
  have hhalf : (1 / 2 : ℝ) ∈ Ico 0 1 := ⟨by norm_num, by norm_num⟩
  have hinv₀ := onTrackFromTotal_totalDensityFromOnTrack hN hΩA hΩD h₀
  have hinvL := onTrackFromTotal_totalDensityFromOnTrack hN hΩA hΩD hL
  refine ⟨?_, ?_, ?_⟩
  · rw [isTotalDensityLD_iff, isOpenBoundaryLD_iff, totalDensityPhaseThreshold_apply, hinv₀,
      hinvL]
    exact and_congr_left' (hmono.lt_iff_lt h₀ hhalf)
  · rw [isTotalDensityHD_iff, isOpenBoundaryHD_iff, totalDensityPhaseThreshold_apply, hinv₀,
      hinvL]
    exact and_congr_left' (hmono.lt_iff_lt hhalf hL)
  · rw [isTotalDensityMC_iff, isOpenBoundaryMC_iff, totalDensityPhaseThreshold_apply]
    exact and_congr (hmono.lt_iff_lt hhalf h₀) (hmono.lt_iff_lt hL hhalf)

/-- Zero total density maps to zero on-track density for any $N \ge 1$ and $\Omega_A, \Omega_D >
0$. -/
theorem onTrackFromTotal_zero {N : ℕ} (hN : 1 ≤ N) {ΩA ΩD : ℝ}
    (hΩA : 0 < ΩA) (hΩD : 0 < ΩD) :
    onTrackFromTotal N ΩA ΩD 0 = 0 := by
  have hz := onTrackFromTotal_totalDensityFromOnTrack hN hΩA hΩD
    (ρbar := 0) ⟨le_rfl, zero_lt_one⟩
  rwa [totalDensityFromOnTrack_zero] at hz

/-- Increasing the track count $N$ strictly decreases the induced on-track density
$f_a^{-1}(\rho)$ for every positive total density $\rho > 0$. -/
theorem onTrackFromTotal_strictAnti_tracks {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ < N₂)
    {ΩA ΩD ρ : ℝ} (hΩA : 0 < ΩA) (hΩD : 0 < ΩD) (hρ : 0 < ρ) :
    onTrackFromTotal N₂ ΩA ΩD ρ < onTrackFromTotal N₁ ΩA ΩD ρ := by
  have hN₂ : 1 ≤ N₂ := by omega
  obtain ⟨hu₁_mem, hfa₁⟩ := onTrackFromTotal_mem_and_right_inv hN₁ hΩA hΩD hρ.le
  obtain ⟨hu₂_mem, hfa₂⟩ := onTrackFromTotal_mem_and_right_inv hN₂ hΩA hΩD hρ.le
  set u₂ : ℝ := onTrackFromTotal N₂ ΩA ΩD ρ
  have hu₂_pos : 0 < u₂ := by
    by_contra hle
    have hu₂_zero : u₂ = 0 := le_antisymm (not_lt.mp hle) hu₂_mem.1
    have hfa_zero : totalDensityFromOnTrack N₂ ΩA ΩD u₂ = 0 := by
      rw [hu₂_zero, totalDensityFromOnTrack_zero]
    linarith
  have hlt_fa : totalDensityFromOnTrack N₁ ΩA ΩD u₂ < totalDensityFromOnTrack N₂ ΩA ΩD u₂ := by
    rw [totalDensityFromOnTrack_def, totalDensityFromOnTrack_def]
    have hN12 : (N₁ : ℝ) < (N₂ : ℝ) := Nat.cast_lt.mpr hN
    nlinarith
  rw [hfa₂, ← hfa₁] at hlt_fa
  exact (strictMonoOn_totalDensityFromOnTrack hN₁ hΩA hΩD).lt_iff_lt hu₂_mem hu₁_mem |>.mp hlt_fa

private lemma onTrackFromTotal_anti_tracks {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂)
    {ΩA ΩD ρ : ℝ} (hΩA : 0 < ΩA) (hΩD : 0 < ΩD) (hρ : 0 ≤ ρ) :
    onTrackFromTotal N₂ ΩA ΩD ρ ≤ onTrackFromTotal N₁ ΩA ΩD ρ := by
  rcases eq_or_lt_of_le hN with rfl | hN_lt
  · exact le_rfl
  · rcases eq_or_lt_of_le hρ with rfl | hρ_pos
    · have hN₂ : 1 ≤ N₂ := by omega
      rw [onTrackFromTotal_zero hN₂ hΩA hΩD, onTrackFromTotal_zero hN₁ hΩA hΩD]
    · exact (onTrackFromTotal_strictAnti_tracks hN₁ hN_lt hΩA hΩD hρ_pos).le

/-- Strict upward shift of the maximal-current threshold $\rho_{\mathrm{crit}}(N)$ as the track
count $N$ increases, showing that entering the MC phase requires a strictly larger left-boundary
total density $\rho_0$ at larger $N$. -/
theorem strictMono_totalDensityPhaseThreshold {ΩA : ℝ} (hΩA : ΩA ≠ 0) (ΩD : ℝ) :
    StrictMono (fun N : ℕ ↦ totalDensityPhaseThreshold N ΩA ΩD) := by
  intro N₁ N₂ hlt
  dsimp only
  rw [totalDensityPhaseThreshold_eq N₁ hΩA ΩD, totalDensityPhaseThreshold_eq N₂ hΩA ΩD]
  have hcast : (N₁ : ℝ) < (N₂ : ℝ) := Nat.cast_lt.mpr hlt
  linarith

/-- Eventual right-boundary insensitivity of the maximal-current threshold: any fixed
right-boundary total density $\rho_L$ eventually lies strictly below $\rho_{\mathrm{crit}}(N)$ for
all sufficiently large $N$, so membership in the MC regime depends only on
$\rho_{\mathrm{crit}}(N) < \rho_0$. -/
theorem eventually_lt_totalDensityPhaseThreshold {ΩA : ℝ} (hΩA : ΩA ≠ 0) (ΩD ρL : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, ρL < totalDensityPhaseThreshold N ΩA ΩD := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (ρL - ΩD / ΩA))
  refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
  rw [totalDensityPhaseThreshold_eq N hΩA ΩD]
  have hcast : 2 * (ρL - ΩD / ΩA) < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN)
  linarith

/-- For any fixed right-boundary total density $\rho_L$, membership in the total-density MC phase
eventually reduces solely to the left-boundary threshold condition
$\rho_{\mathrm{crit}}(N) < \rho_0$. -/
theorem eventually_isTotalDensityMC_iff {ΩA : ℝ} (hΩA : ΩA ≠ 0) (ΩD ρL : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ ρ₀ : ℝ,
      IsTotalDensityMC N ΩA ΩD ρ₀ ρL ↔ totalDensityPhaseThreshold N ΩA ΩD < ρ₀ := by
  refine (eventually_lt_totalDensityPhaseThreshold hΩA ΩD ρL).mono fun N hN ρ₀ ↦ ?_
  rw [isTotalDensityMC_iff]
  exact and_iff_left hN

/-- Monotone expansion of the LD region in total-density space: if $(\rho_0, \rho_L) \in
[0, \infty)^2$ lies in the LD phase for $N_1 \ge 1$ tracks, then it remains in the LD phase for
every larger track count $N_2 > N_1$. -/
theorem totalDensityLD_mono_tracks {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ < N₂)
    {ΩA ΩD ρ₀ ρL : ℝ} (hΩA : 0 < ΩA) (hΩD : 0 < ΩD) (hρ₀ : 0 ≤ ρ₀) (hρL : 0 ≤ ρL)
    (hLD : IsTotalDensityLD N₁ ΩA ΩD ρ₀ ρL) :
    IsTotalDensityLD N₂ ΩA ΩD ρ₀ ρL := by
  rw [isTotalDensityLD_iff] at hLD ⊢
  have hthr := strictMono_totalDensityPhaseThreshold (ne_of_gt hΩA) ΩD hN
  have hle₀ := onTrackFromTotal_anti_tracks hN₁ hN.le hΩA hΩD hρ₀
  have hleL := onTrackFromTotal_anti_tracks hN₁ hN.le hΩA hΩD hρL
  exact ⟨lt_trans hLD.1 hthr, by linarith [hLD.2]⟩

/-- Monotone shrinkage of the HD region in total-density space: if $(\rho_0, \rho_L) \in
[0, \infty)^2$ lies in the HD phase for $N_2$ tracks, then it already lies in the HD phase for
every smaller track count $1 \le N_1 < N_2$; equivalently, as $N$ increases from $N_1$ to $N_2$,
the HD region shrinks inside the $N_1$-track HD region. -/
theorem totalDensityHD_anti_tracks {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ < N₂)
    {ΩA ΩD ρ₀ ρL : ℝ} (hΩA : 0 < ΩA) (hΩD : 0 < ΩD) (hρ₀ : 0 ≤ ρ₀) (hρL : 0 ≤ ρL)
    (hHD : IsTotalDensityHD N₂ ΩA ΩD ρ₀ ρL) :
    IsTotalDensityHD N₁ ΩA ΩD ρ₀ ρL := by
  rw [isTotalDensityHD_iff] at hHD ⊢
  have hthr := strictMono_totalDensityPhaseThreshold (ne_of_gt hΩA) ΩD hN
  have hle₀ := onTrackFromTotal_anti_tracks hN₁ hN.le hΩA hΩD hρ₀
  have hleL := onTrackFromTotal_anti_tracks hN₁ hN.le hΩA hΩD hρL
  exact ⟨lt_trans hthr hHD.1, by linarith [hHD.2]⟩

/-- For any fixed boundary total densities $\rho_0, \rho_L \ge 0$, increasing the track count $N$
sufficiently large eventually places the system in the LD phase. -/
theorem exists_tracks_totalDensityLD {ΩA ΩD ρ₀ ρL : ℝ}
    (hΩA : 0 < ΩA) (hΩD : 0 < ΩD) (hρ₀ : 0 ≤ ρ₀) (hρL : 0 ≤ ρL) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → IsTotalDensityLD N ΩA ΩD ρ₀ ρL := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (ρ₀ + ρL) + 1)
  refine ⟨max 1 N₀, le_max_left 1 N₀, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left 1 N₀) hN
  have hN_gt : 2 * (ρ₀ + ρL) + 1 < (N : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_right 1 N₀) hN))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hu₀_le : onTrackFromTotal N ΩA ΩD ρ₀ ≤ ρ₀ / (N : ℝ) := by
    obtain ⟨hm, hfa⟩ := onTrackFromTotal_mem_and_right_inv hN1 hΩA hΩD hρ₀
    have hnonneg : 0 ≤ ΩD * onTrackFromTotal N ΩA ΩD ρ₀ /
        (ΩA * (1 - onTrackFromTotal N ΩA ΩD ρ₀)) :=
      div_nonneg (mul_nonneg hΩD.le hm.1) (mul_nonneg hΩA.le (by linarith [hm.2]))
    rw [totalDensityFromOnTrack_def] at hfa
    rw [le_div_iff₀ hN_pos]
    nlinarith
  have huL_le : onTrackFromTotal N ΩA ΩD ρL ≤ ρL / (N : ℝ) := by
    obtain ⟨hm, hfa⟩ := onTrackFromTotal_mem_and_right_inv hN1 hΩA hΩD hρL
    have hnonneg : 0 ≤ ΩD * onTrackFromTotal N ΩA ΩD ρL /
        (ΩA * (1 - onTrackFromTotal N ΩA ΩD ρL)) :=
      div_nonneg (mul_nonneg hΩD.le hm.1) (mul_nonneg hΩA.le (by linarith [hm.2]))
    rw [totalDensityFromOnTrack_def] at hfa
    rw [le_div_iff₀ hN_pos]
    nlinarith
  rw [isTotalDensityLD_iff]
  refine ⟨?_, ?_⟩
  · rw [totalDensityPhaseThreshold_eq N (ne_of_gt hΩA)]
    have hpos_ratio : 0 < ΩD / ΩA := div_pos hΩD hΩA
    linarith
  · have hsum_div : ρ₀ / (N : ℝ) + ρL / (N : ℝ) = (ρ₀ + ρL) / (N : ℝ) := by ring
    have hlt1 : (ρ₀ + ρL) / (N : ℝ) < 1 := by
      rw [div_lt_one hN_pos]
      linarith
    linarith

end TotalDensityCoordinatesAndNShift

section ConcretePhaseBenchmarks

/-- At benchmark parameters $N = 5, \Omega_A = 1/2, \Omega_D = 1/10$, the total-density phase
threshold equals $27/10$. -/
theorem totalDensityPhaseThreshold_five_benchmark :
    totalDensityPhaseThreshold 5 (1 / 2) (1 / 10) = 27 / 10 := by
  rw [totalDensityPhaseThreshold_eq 5 (by norm_num) (1 / 10)]
  norm_num

/-- High-density benchmark at $(N, \Omega_A, \Omega_D) = (5, 1/2, 1/10)$ and $(\alpha, \beta) =
(9/10, 3/10)$: the boundary state lies in the HD phase in both on-track and total-density
coordinates, with bulk on-track density $7/10$ and steady-state bulk flux $21/20 < 5/4$. -/
theorem openBoundary_highDensity_benchmark :
    IsOpenBoundaryHD (9 / 10) (1 - 3 / 10) ∧
      openBoundaryBulkDensity (9 / 10) (1 - 3 / 10) = 7 / 10 ∧
      openBoundaryBulkFlux 5 (9 / 10) (1 - 3 / 10) = 21 / 20 ∧
      IsTotalDensityHD 5 (1 / 2) (1 / 10) (63 / 10) (119 / 30) := by
  have hHD : IsOpenBoundaryHD (9 / 10) (1 - 3 / 10) := by
    rw [isOpenBoundaryHD_iff]; norm_num
  have hb : openBoundaryBulkDensity (9 / 10) (1 - 3 / 10) = 7 / 10 := by
    rw [openBoundaryBulkDensity_of_HD hHD]; norm_num
  have hJ : openBoundaryBulkFlux 5 (9 / 10) (1 - 3 / 10) = 21 / 20 := by
    rw [openBoundaryBulkFlux_apply, hb, tasepFlux_def]; norm_num
  have htot₀ : totalDensityFromOnTrack 5 (1 / 2) (1 / 10) (9 / 10) = 63 / 10 := by
    rw [totalDensityFromOnTrack_def]; norm_num
  have htotL : totalDensityFromOnTrack 5 (1 / 2) (1 / 10) (1 - 3 / 10) = 119 / 30 := by
    rw [totalDensityFromOnTrack_def]; norm_num
  have hcorr := (totalDensity_phase_correspondence (N := 5) (by omega)
    (ΩA := 1 / 2) (ΩD := 1 / 10) (by norm_num) (by norm_num)
    (ρbar₀ := 9 / 10) (ρbarL := 1 - 3 / 10)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).2.1
  rw [htot₀, htotL] at hcorr
  exact ⟨hHD, hb, hJ, hcorr.mpr hHD⟩

/-- Low-density benchmark at $(N, \Omega_A, \Omega_D) = (5, 1/2, 1/10)$ and $(\alpha, \beta) =
(2/10, 8/10)$: the boundary state lies in the LD phase in both on-track and total-density
coordinates, with bulk on-track density $1/5$ and steady-state bulk flux $4/5 < 5/4$. -/
theorem openBoundary_lowDensity_benchmark :
    IsOpenBoundaryLD (2 / 10) (1 - 8 / 10) ∧
      openBoundaryBulkDensity (2 / 10) (1 - 8 / 10) = 1 / 5 ∧
      openBoundaryBulkFlux 5 (2 / 10) (1 - 8 / 10) = 4 / 5 ∧
      IsTotalDensityLD 5 (1 / 2) (1 / 10) (21 / 20) (21 / 20) := by
  have hLD : IsOpenBoundaryLD (2 / 10) (1 - 8 / 10) := by
    rw [isOpenBoundaryLD_iff]; norm_num
  have hb : openBoundaryBulkDensity (2 / 10) (1 - 8 / 10) = 1 / 5 := by
    rw [openBoundaryBulkDensity_of_LD hLD]; norm_num
  have hJ : openBoundaryBulkFlux 5 (2 / 10) (1 - 8 / 10) = 4 / 5 := by
    rw [openBoundaryBulkFlux_apply, hb, tasepFlux_def]; norm_num
  have htot₀ : totalDensityFromOnTrack 5 (1 / 2) (1 / 10) (2 / 10) = 21 / 20 := by
    rw [totalDensityFromOnTrack_def]; norm_num
  have htotL : totalDensityFromOnTrack 5 (1 / 2) (1 / 10) (1 - 8 / 10) = 21 / 20 := by
    rw [totalDensityFromOnTrack_def]; norm_num
  have hcorr := (totalDensity_phase_correspondence (N := 5) (by omega)
    (ΩA := 1 / 2) (ΩD := 1 / 10) (by norm_num) (by norm_num)
    (ρbar₀ := 2 / 10) (ρbarL := 1 - 8 / 10)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).1
  rw [htot₀, htotL] at hcorr
  exact ⟨hLD, hb, hJ, hcorr.mpr hLD⟩

/-- Maximal-current benchmark at $(N, \Omega_A, \Omega_D) = (5, 1/2, 1/10)$ and $(\alpha, \beta) =
(7/10, 8/10)$: the boundary state lies in the MC phase in both on-track and total-density
coordinates, with bulk on-track density $1/2$ and maximal steady-state bulk flux $5/4$. -/
theorem openBoundary_maximalCurrent_benchmark :
    IsOpenBoundaryMC (7 / 10) (1 - 8 / 10) ∧
      openBoundaryBulkDensity (7 / 10) (1 - 8 / 10) = 1 / 2 ∧
      openBoundaryBulkFlux 5 (7 / 10) (1 - 8 / 10) = 5 / 4 ∧
      IsTotalDensityMC 5 (1 / 2) (1 / 10) (119 / 30) (21 / 20) := by
  have hMC : IsOpenBoundaryMC (7 / 10) (1 - 8 / 10) := by
    rw [isOpenBoundaryMC_iff]; norm_num
  have hb : openBoundaryBulkDensity (7 / 10) (1 - 8 / 10) = 1 / 2 :=
    openBoundaryBulkDensity_of_MC hMC
  have hJ : openBoundaryBulkFlux 5 (7 / 10) (1 - 8 / 10) = 5 / 4 :=
    openBoundaryBulkFlux_eq_capacity_of_MC 5 hMC
  have htot₀ : totalDensityFromOnTrack 5 (1 / 2) (1 / 10) (7 / 10) = 119 / 30 := by
    rw [totalDensityFromOnTrack_def]; norm_num
  have htotL : totalDensityFromOnTrack 5 (1 / 2) (1 / 10) (1 - 8 / 10) = 21 / 20 := by
    rw [totalDensityFromOnTrack_def]; norm_num
  have hcorr := (totalDensity_phase_correspondence (N := 5) (by omega)
    (ΩA := 1 / 2) (ΩD := 1 / 10) (by norm_num) (by norm_num)
    (ρbar₀ := 7 / 10) (ρbarL := 1 - 8 / 10)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).2.2
  rw [htot₀, htotL] at hcorr
  exact ⟨hMC, hb, hJ, hcorr.mpr hMC⟩

/-- Quasi-stationary bulk off-track reservoir concentrations $f_0^{-1}(f_a(\rho_b))$ for the three
benchmark bulk on-track densities $\rho_b \in \{7/10, 1/5, 1/2\}$ at
$(N, \Omega_A, \Omega_D) = (5, 1/2, 1/10)$ equal $7/15$, $1/20$, and $1/5$ respectively. -/
theorem openBoundary_bulkOffTrack_benchmarks :
    offTrackFromTotal 5 (1 / 2) (1 / 10)
        (totalDensityFromOnTrack 5 (1 / 2) (1 / 10) (7 / 10)) = 7 / 15 ∧
      offTrackFromTotal 5 (1 / 2) (1 / 10)
        (totalDensityFromOnTrack 5 (1 / 2) (1 / 10) (1 / 5)) = 1 / 20 ∧
      offTrackFromTotal 5 (1 / 2) (1 / 10)
        (totalDensityFromOnTrack 5 (1 / 2) (1 / 10) (1 / 2)) = 1 / 5 := by
  have h7 : onTrackFromTotal 5 (1 / 2) (1 / 10)
      (totalDensityFromOnTrack 5 (1 / 2) (1 / 10) (7 / 10)) = 7 / 10 :=
    onTrackFromTotal_totalDensityFromOnTrack (by omega) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩
  have h2 : onTrackFromTotal 5 (1 / 2) (1 / 10)
      (totalDensityFromOnTrack 5 (1 / 2) (1 / 10) (1 / 5)) = 1 / 5 :=
    onTrackFromTotal_totalDensityFromOnTrack (by omega) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩
  have h5 : onTrackFromTotal 5 (1 / 2) (1 / 10)
      (totalDensityFromOnTrack 5 (1 / 2) (1 / 10) (1 / 2)) = 1 / 2 :=
    onTrackFromTotal_totalDensityFromOnTrack (by omega) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [offTrackFromTotal_def, h7, totalDensityFromOnTrack_def]; norm_num
  · rw [offTrackFromTotal_def, h2, totalDensityFromOnTrack_def]; norm_num
  · rw [offTrackFromTotal_def, h5, totalDensityFromOnTrack_def]; norm_num

end ConcretePhaseBenchmarks

end Papers.arxiv_2610_28952
