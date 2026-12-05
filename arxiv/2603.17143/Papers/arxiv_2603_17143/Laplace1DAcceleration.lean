module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Sambataro, Irina Tezaur, "On the
   role of relaxation and acceleration in the non-overlapping Schwarz alternating method for
   coupling", arXiv:2603.17143 (v1), https://arxiv.org/abs/2603.17143. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.SimplexMixing
public import Papers.arxiv_2603_17143.Aitken
public import Papers.arxiv_2603_17143.Laplace1DSubproblems

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Relaxation, Aitken Acceleration, and Anderson Acceleration for the 1D Laplace Problem

This module formalizes Section 3.1 (lines 990–1183) of Giulia Sambataro and Irina Tezaur, *On the
role of relaxation and acceleration in the non-overlapping Schwarz alternating method for coupling*
(`arXiv:2603.17143v1`), proved under standard Lean axioms: canonical DtN/NtD and residual bridges,
optimal Aitken parameter identity $\rho^{(k)} = \bar{x}$ and 3-iteration `aitkenScheduleSeq`
convergence, classical Krasnoselskii relaxation rate $\lambda(\rho) = |1 - \rho / \bar{x}|$ with
necessary and sufficient convergence range $0 < \rho < 2 \bar{x}$ and unrelaxed ($\rho = 1$)
dichotomy across $\bar{x} = 1 / 2$, and depth-one Anderson acceleration exactness, post-convergence
weights $[0, 1]^{\mathsf{T}}$, and full `IsAndersonTrajectory` realization.

## Main declarations

- **DtN/NtD and residual bridges**: `conformingSchwarzOp_laplace1D`,
  `relaxedSchwarzOp_id_laplace1D`, `andersonResidual_laplace1DOp_eq_one_sub_div`,
  `andersonResidual_laplace1DOp_sub`.
- **Optimal Aitken parameter and 3-step schedule**: `aitkenParam_laplace1DOp_eq_xBar`,
  `aitkenSecantObj_laplace1DOp_eq_zero_iff`, `aitkenStep_laplace1DOp_eq_xBar`,
  `aitkenScheduleSeq_laplace1DOp_exact`, `laplace1D_aitken_benchmark_seven_tenths`.
- **Classical relaxation and unrelaxed dichotomy**: `krasnoselskiiAvg_laplace1DOp_eq_affine`,
  `iterate_krasnoselskiiAvg_laplace1DOp_sub_xBar`, `laplace1DRelaxRate`,
  `abs_krasnoselskiiAvg_laplace1DOp_sub_xBar`, `krasnoselskiiAvg_laplace1DOp_self`,
  `optimalRelax_subdomain_recovery`, `laplace1DRelaxRate_lt_one_iff`,
  `tendsto_iterate_krasnoselskiiAvg_laplace1DOp_iff`, `laplace1DRelaxRate_one_lt_one_iff`,
  `tendsto_iterate_laplace1DOp_of_half_lt`, `not_tendsto_iterate_laplace1DOp_half`,
  `tendsto_abs_sub_iterate_laplace1DOp_atTop_of_lt_half`,
  `not_tendsto_iterate_laplace1DOp_of_lt_half`.
- **Depth-one Anderson acceleration**: `laplace1DAndersonWeightZero`, `laplace1DAndersonWeightOne`,
  `isAndersonMinimizer_laplace1DJump_iff`, `laplace1D_anderson_gmix_eq_xBar`,
  `andersonStep_laplace1DOp_eq_xBar`, `isAndersonMinimizer_laplace1DJump_postConv_iff`,
  `laplace1DAndersonSeq`, `laplace1DAndersonWeights`, `isAndersonTrajectory_laplace1DOp`,
  `laplace1D_anderson_benchmark_seven_tenths`.

## Source correspondence

- Section 3.1, Theorem 3 (`\label{thm:laplace_optimal_rho}`, `\eqref{eq:u2_laplace}`,
  `\eqref{eq:aitken_laplace}`, lines 992–1015) and Section 3.1.2 (lines 1110–1116, Tables
  `\ref{tab:laplace_iters}`–`\ref{tab:laplace_errors}`, Figure `\ref{fig:iter_solutions}`(b)):
  `conformingSchwarzOp_laplace1D`, `andersonResidual_laplace1DOp_eq_one_sub_div`,
  `andersonResidual_laplace1DOp_sub`, `aitkenParam_laplace1DOp_eq_xBar`,
  `aitkenSecantObj_laplace1DOp_eq_zero_iff`, `aitkenStep_laplace1DOp_eq_xBar`,
  `aitkenScheduleSeq_laplace1DOp_exact`, `laplace1D_aitken_benchmark_seven_tenths`.
- Section 3.1.1 (`\label{sec:results_laplace_classical}`, `\eqref{eq:relaxation_laplace}`,
  `\eqref{eq:lambda}`, lines 1066–1106, Figure `\ref{fig:iter_solutions}`(a)):
  `relaxedSchwarzOp_id_laplace1D`, `krasnoselskiiAvg_laplace1DOp_eq_affine`,
  `iterate_krasnoselskiiAvg_laplace1DOp_sub_xBar`, `laplace1DRelaxRate`,
  `abs_krasnoselskiiAvg_laplace1DOp_sub_xBar`, `krasnoselskiiAvg_laplace1DOp_self`,
  `optimalRelax_subdomain_recovery`, `laplace1DRelaxRate_lt_one_iff`,
  `tendsto_iterate_krasnoselskiiAvg_laplace1DOp_iff`, `laplace1DRelaxRate_one_lt_one_iff`,
  `tendsto_iterate_laplace1DOp_of_half_lt`, `not_tendsto_iterate_laplace1DOp_half`,
  `tendsto_abs_sub_iterate_laplace1DOp_atTop_of_lt_half`,
  `not_tendsto_iterate_laplace1DOp_of_lt_half`.
- Section 3.1.3 (lines 1117–1160, `\eqref{eq:anderson_gmix}`, Figure `\ref{fig:iter_solutions}`(c)):
  `laplace1DAndersonWeightZero`, `laplace1DAndersonWeightOne`,
  `isAndersonMinimizer_laplace1DJump_iff`, `laplace1D_anderson_gmix_eq_xBar`,
  `andersonStep_laplace1DOp_eq_xBar`, `isAndersonMinimizer_laplace1DJump_postConv_iff`,
  `laplace1DAndersonSeq`, `laplace1DAndersonWeights`, `isAndersonTrajectory_laplace1DOp`,
  `laplace1D_anderson_benchmark_seven_tenths`.
-/

public section

namespace Papers.arxiv_2603_17143

/-! ### 1. Bridge to Canonical DtN/NtD Interface Operators and Fixed-Point Residuals -/

section CanonicalInterfaceBridge

/-- Conforming Dirichlet–Neumann Schwarz identity on the 1D Laplace DtN/NtD pair. -/
theorem conformingSchwarzOp_laplace1D (xBar : ℝ) :
    conformingSchwarzOp (laplace1DDtN xBar) (laplace1DNtD xBar) = laplace1DOp xBar := by
  ext g; rw [conformingSchwarzOp_apply, laplace1DNtD_neg_laplace1DDtN]

/-- With identity transfers, `schwarzInterfaceOp` on the 1D Laplace pair equals `laplace1DOp`. -/
theorem schwarzInterfaceOp_id_laplace1D (xBar : ℝ) :
    schwarzInterfaceOp id (laplace1DDtN xBar) id (laplace1DNtD xBar) = laplace1DOp xBar := by
  rw [schwarzInterfaceOp_id, conformingSchwarzOp_laplace1D]

/-- With identity transfers, `relaxedSchwarzOp` equals `krasnoselskiiAvg ρ (laplace1DOp xBar)`. -/
theorem relaxedSchwarzOp_id_laplace1D (ρ xBar : ℝ) :
    relaxedSchwarzOp ρ id (laplace1DDtN xBar) id (laplace1DNtD xBar) =
      krasnoselskiiAvg ρ (laplace1DOp xBar) := by
  ext g; rw [relaxedSchwarzOp_eq_krasnoselskiiAvg, schwarzInterfaceOp_id_laplace1D]

/-- Conforming jump identity `interfaceJump g (laplace1DOp xBar g) = laplace1DJump xBar g`. -/
theorem interfaceJump_laplace1DOp (xBar g : ℝ) :
    interfaceJump g (laplace1DOp xBar g) = laplace1DJump xBar g := by
  rw [interfaceJump_conforming, laplace1DJump_eq_andersonResidual]

/-- Closed-form residual $T(g) - g = 1 - g / \bar{x}$ of `laplace1DOp xBar` when $\bar{x} \ne 0$. -/
theorem andersonResidual_laplace1DOp_eq_one_sub_div {xBar : ℝ} (hxBar : xBar ≠ 0) (g : ℝ) :
    andersonResidual (laplace1DOp xBar) g = 1 - g / xBar := by
  rw [← laplace1DJump_eq_andersonResidual, laplace1DJump_eq_one_sub_div hxBar]

/-- Residual difference $(g_{\mathrm{prev}} - g_{\mathrm{curr}}) / \bar{x}$ ($\bar{x} \ne 0$). -/
theorem andersonResidual_laplace1DOp_sub {xBar : ℝ} (hxBar : xBar ≠ 0) (gPrev gCurr : ℝ) :
    andersonResidual (laplace1DOp xBar) gCurr - andersonResidual (laplace1DOp xBar) gPrev =
      (gPrev - gCurr) / xBar := by
  rw [andersonResidual_laplace1DOp_eq_one_sub_div hxBar,
    andersonResidual_laplace1DOp_eq_one_sub_div hxBar]; ring

/-- For $\bar{x} \ne 0$, consecutive residuals of `laplace1DOp xBar` differ iff iterates differ. -/
theorem andersonResidual_laplace1DOp_ne_iff {xBar gPrev gCurr : ℝ} (hxBar : xBar ≠ 0) :
    andersonResidual (laplace1DOp xBar) gCurr ≠ andersonResidual (laplace1DOp xBar) gPrev ↔
      gCurr ≠ gPrev := by
  rw [← sub_ne_zero, andersonResidual_laplace1DOp_sub hxBar, div_ne_zero_iff, sub_ne_zero, ne_comm]
  exact and_iff_left hxBar

end CanonicalInterfaceBridge

/-! ### 2. Optimal Aitken Parameter and Three-Iteration Schedule Convergence -/

section AitkenAcceleration

/-- Optimal Aitken parameter for the 1D Laplace Schwarz operator: when $\bar{x} \ne 0$ and
$g_{\mathrm{curr}} \ne g_{\mathrm{prev}}$, `aitkenParam (laplace1DOp xBar) gPrev gCurr = xBar`. -/
theorem aitkenParam_laplace1DOp_eq_xBar {xBar gPrev gCurr : ℝ} (hxBar : xBar ≠ 0)
    (hne : gCurr ≠ gPrev) : aitkenParam (laplace1DOp xBar) gPrev gCurr = xBar := by
  rw [aitkenParam_real_eq_neg_div (laplace1DOp xBar)
    ((andersonResidual_laplace1DOp_ne_iff hxBar).mpr hne), andersonResidual_laplace1DOp_sub hxBar]
  field_simp [hxBar, sub_ne_zero.mpr hne.symm]; ring

/-- For $\bar{x} \ne 0$ and $g_{\mathrm{curr}} \ne g_{\mathrm{prev}}$, `aitkenSecantObj` on
`laplace1DOp xBar` vanishes if and only if $\rho = \bar{x}$. -/
theorem aitkenSecantObj_laplace1DOp_eq_zero_iff {xBar gPrev gCurr ρ : ℝ} (hxBar : xBar ≠ 0)
    (hne : gCurr ≠ gPrev) : aitkenSecantObj (gCurr - gPrev)
      (andersonResidual (laplace1DOp xBar) gCurr - andersonResidual (laplace1DOp xBar) gPrev) ρ =
      0 ↔ ρ = xBar := by
  rw [aitkenSecantObj_apply, sq_eq_zero_iff, norm_eq_zero, andersonResidual_laplace1DOp_sub hxBar,
    smul_eq_mul, show (gCurr - gPrev) + ρ * ((gPrev - gCurr) / xBar) =
      (gCurr - gPrev) * (1 - ρ / xBar) by field_simp [hxBar]; ring,
    mul_eq_zero, or_iff_right (sub_ne_zero.mpr hne), sub_eq_zero, eq_comm, div_eq_one_iff_eq hxBar]

/-- For $\bar{x} \in [0, 1]$ with $\bar{x} \ne 0$ and $g_{\mathrm{curr}} \ne g_{\mathrm{prev}}$,
`aitkenClampedRho` leaves `aitkenParam` equal to $\bar{x}$. -/
theorem aitkenClampedRho_aitkenParam_laplace1DOp {xBar gPrev gCurr : ℝ}
    (hxBar : xBar ∈ Set.Icc (0 : ℝ) 1) (hxBar₀ : xBar ≠ 0) (hne : gCurr ≠ gPrev) (ρ₁ : ℝ) :
    aitkenClampedRho ρ₁ (aitkenParam (laplace1DOp xBar) gPrev gCurr) = xBar := by
  rw [aitkenParam_laplace1DOp_eq_xBar hxBar₀ hne, aitkenClampedRho_eq_self hxBar]

/-- One-step exactness of `aitkenStep` for `laplace1DOp xBar` when $\bar{x} \ne 0$ and
$g_{\mathrm{curr}} \ne g_{\mathrm{prev}}$. -/
theorem aitkenStep_laplace1DOp_eq_xBar {xBar gPrev gCurr : ℝ} (hxBar : xBar ≠ 0)
    (hne : gCurr ≠ gPrev) : aitkenStep (laplace1DOp xBar) gPrev gCurr = xBar := by
  rw [aitkenStep_apply, aitkenParam_laplace1DOp_eq_xBar hxBar hne,
    andersonResidual_laplace1DOp_eq_one_sub_div hxBar, smul_eq_mul]; field_simp [hxBar]; ring

/-- Three-iteration exact convergence of `aitkenScheduleSeq (laplace1DOp xBar) ρ₁ 2 g₁` for
$\bar{x} \ne 0$, $\rho_1 \ne 0$, and $g_1 \ne \bar{x}$. -/
theorem aitkenScheduleSeq_laplace1DOp_exact {xBar ρ₁ g₁ : ℝ} (hxBar : xBar ≠ 0) (hρ₁ : ρ₁ ≠ 0)
    (hg₁ : g₁ ≠ xBar) : aitkenScheduleSeq (laplace1DOp xBar) ρ₁ 2 g₁ 2 ≠ g₁ ∧
      aitkenParam (laplace1DOp xBar) (aitkenScheduleSeq (laplace1DOp xBar) ρ₁ 2 g₁ 1)
        (aitkenScheduleSeq (laplace1DOp xBar) ρ₁ 2 g₁ 2) = xBar ∧
      (∀ k ≥ 3, aitkenScheduleSeq (laplace1DOp xBar) ρ₁ 2 g₁ k = xBar) ∧
      aitkenScheduleSeq (laplace1DOp xBar) ρ₁ 2 g₁ 4 -
        aitkenScheduleSeq (laplace1DOp xBar) ρ₁ 2 g₁ 3 = 0 := by
  obtain ⟨_, hstep⟩ := isAitkenScheduleSeq_iff.mp
    (isAitkenScheduleSeq_aitkenScheduleSeq (laplace1DOp xBar) ρ₁ 2 g₁)
  have hg₂_ne : aitkenScheduleSeq (laplace1DOp xBar) ρ₁ 2 g₁ 2 ≠ g₁ := by
    rw [aitkenScheduleSeq_two]; intro heq
    exact hg₁ ((laplace1DOp_eq_self_iff hxBar).mp ((isFixedPt_krasnoselskiiAvg_iff hρ₁).mp heq).eq)
  have hparam : aitkenParam (laplace1DOp xBar) (aitkenScheduleSeq (laplace1DOp xBar) ρ₁ 2 g₁ 1)
      (aitkenScheduleSeq (laplace1DOp xBar) ρ₁ 2 g₁ 2) = xBar := by
    rw [aitkenScheduleSeq_one]; exact aitkenParam_laplace1DOp_eq_xBar hxBar hg₂_ne
  have hg_ge3 : ∀ k ≥ 3, aitkenScheduleSeq (laplace1DOp xBar) ρ₁ 2 g₁ k = xBar := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => rw [hstep 2 le_rfl le_rfl, show 2 - 1 = 1 by rfl, aitkenScheduleSeq_one]
              exact aitkenStep_laplace1DOp_eq_xBar hxBar hg₂_ne
    | succ k hk ih => rw [hstep k (by omega) (by omega), ih]
                      exact aitkenStep_of_isFixedPt_right _ (laplace1DOp_fixedPt hxBar)
  exact ⟨hg₂_ne, hparam, hg_ge3, by rw [hg_ge3 4 (by omega), hg_ge3 3 le_rfl, sub_self]⟩

/-- Concrete Aitken benchmark for $\bar{x} = 7 / 10$, $g_1 = 3 / 10$, $\rho_1 = 1$, $N_0 = 2$. -/
theorem laplace1D_aitken_benchmark_seven_tenths :
    aitkenScheduleSeq (laplace1DOp (7 / 10)) 1 2 (3 / 10) 1 = 3 / 10 ∧
      laplace1DJump (7 / 10) (3 / 10) = 4 / 7 ∧
      aitkenScheduleSeq (laplace1DOp (7 / 10)) 1 2 (3 / 10) 2 = 61 / 70 ∧
      aitkenParam (laplace1DOp (7 / 10)) (aitkenScheduleSeq (laplace1DOp (7 / 10)) 1 2 (3 / 10) 1)
        (aitkenScheduleSeq (laplace1DOp (7 / 10)) 1 2 (3 / 10) 2) = 7 / 10 ∧
      ∀ k ≥ 3, aitkenScheduleSeq (laplace1DOp (7 / 10)) 1 2 (3 / 10) k = 7 / 10 := by
  have hexact := aitkenScheduleSeq_laplace1DOp_exact (xBar := 7 / 10) (ρ₁ := 1) (g₁ := 3 / 10)
    (by norm_num) one_ne_zero (by norm_num)
  refine ⟨by rw [aitkenScheduleSeq_one], ?_, ?_, hexact.2.1, hexact.2.2.1⟩
  · rw [laplace1DJump_eq_one_sub_div (by norm_num)]; norm_num
  · rw [aitkenScheduleSeq_two, krasnoselskiiAvg_one, laplace1DOp_apply]; norm_num

end AitkenAcceleration

/-! ### 3. Classical Krasnoselskii Relaxation and Unrelaxed Dichotomy -/

section ClassicalRelaxation

/-- Affine formula $T^{\mathrm{r}}_\rho(g) = (1 - \rho / \bar{x}) g + \rho$ ($\bar{x} \ne 0$). -/
theorem krasnoselskiiAvg_laplace1DOp_eq_affine {xBar : ℝ} (hxBar : xBar ≠ 0) (ρ g : ℝ) :
    krasnoselskiiAvg ρ (laplace1DOp xBar) g = (1 - ρ / xBar) * g + ρ := by
  rw [krasnoselskiiAvg_apply, laplace1DOp_eq_affine hxBar, smul_eq_mul, smul_eq_mul]
  field_simp [hxBar]; ring

/-- Signed error recurrence for `krasnoselskiiAvg ρ (laplace1DOp xBar)` when $\bar{x} \ne 0$. -/
theorem krasnoselskiiAvg_laplace1DOp_sub_xBar {xBar : ℝ} (hxBar : xBar ≠ 0) (ρ g : ℝ) :
    krasnoselskiiAvg ρ (laplace1DOp xBar) g - xBar = (1 - ρ / xBar) * (g - xBar) := by
  rw [krasnoselskiiAvg_laplace1DOp_eq_affine hxBar]; field_simp [hxBar]; ring

/-- Multi-step signed error for `krasnoselskiiAvg ρ (laplace1DOp xBar)` when $\bar{x} \ne 0$. -/
theorem iterate_krasnoselskiiAvg_laplace1DOp_sub_xBar {xBar : ℝ} (hxBar : xBar ≠ 0) (ρ g : ℝ)
    (k : ℕ) :
    (krasnoselskiiAvg ρ (laplace1DOp xBar))^[k] g - xBar = (1 - ρ / xBar) ^ k * (g - xBar) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', krasnoselskiiAvg_laplace1DOp_sub_xBar hxBar, ih, pow_succ']
    ring

/-- Classical relaxation contraction rate $\lambda(\rho) = |1 - \rho / \bar{x}|$. -/
noncomputable def laplace1DRelaxRate (xBar ρ : ℝ) : ℝ := |1 - ρ / xBar|
theorem laplace1DRelaxRate_def : laplace1DRelaxRate = fun xBar ρ ↦ |1 - ρ / xBar| := by rfl
@[simp, grind =] theorem laplace1DRelaxRate_apply (xBar ρ : ℝ) :
    laplace1DRelaxRate xBar ρ = |1 - ρ / xBar| := by rfl

/-- Single-step absolute error identity for `laplace1DRelaxRate` when $\bar{x} \ne 0$. -/
theorem abs_krasnoselskiiAvg_laplace1DOp_sub_xBar {xBar : ℝ} (hxBar : xBar ≠ 0) (ρ g : ℝ) :
    |krasnoselskiiAvg ρ (laplace1DOp xBar) g - xBar| = laplace1DRelaxRate xBar ρ * |g - xBar| := by
  rw [krasnoselskiiAvg_laplace1DOp_sub_xBar hxBar, abs_mul, laplace1DRelaxRate_apply]

/-- Multi-step absolute error identity for `laplace1DRelaxRate` when $\bar{x} \ne 0$. -/
theorem abs_iterate_krasnoselskiiAvg_laplace1DOp_sub_xBar {xBar : ℝ} (hxBar : xBar ≠ 0) (ρ g : ℝ)
    (k : ℕ) : |(krasnoselskiiAvg ρ (laplace1DOp xBar))^[k] g - xBar| =
      laplace1DRelaxRate xBar ρ ^ k * |g - xBar| := by
  rw [iterate_krasnoselskiiAvg_laplace1DOp_sub_xBar hxBar, abs_mul, abs_pow]; rfl

/-- Error-ratio identity for `laplace1DRelaxRate` when $\bar{x} \ne 0$ and $g \ne \bar{x}$. -/
theorem abs_krasnoselskiiAvg_laplace1DOp_sub_div_eq_rate {xBar ρ g : ℝ} (hxBar : xBar ≠ 0)
    (hg : g ≠ xBar) : |krasnoselskiiAvg ρ (laplace1DOp xBar) g - xBar| / |g - xBar| =
      laplace1DRelaxRate xBar ρ := by
  rw [abs_krasnoselskiiAvg_laplace1DOp_sub_xBar hxBar,
    mul_div_cancel_right₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hg))]

/-- For $\bar{x} \ne 0$, $\lambda(\rho) = 0$ if and only if $\rho = \bar{x}$. -/
theorem laplace1DRelaxRate_eq_zero_iff {xBar : ℝ} (hxBar : xBar ≠ 0) {ρ : ℝ} :
    laplace1DRelaxRate xBar ρ = 0 ↔ ρ = xBar := by
  rw [laplace1DRelaxRate_apply, abs_eq_zero, sub_eq_zero, eq_comm, div_eq_one_iff_eq hxBar]

/-- Optimal classical relaxation $\rho = \bar{x}$: for $\bar{x} \ne 0$, one relaxed step yields
$\bar{x}$ from any $g \in \mathbb{R}$, and $\lambda(\bar{x}) = 0$. -/
theorem krasnoselskiiAvg_laplace1DOp_self {xBar : ℝ} (hxBar : xBar ≠ 0) (g : ℝ) :
    krasnoselskiiAvg xBar (laplace1DOp xBar) g = xBar ∧ laplace1DRelaxRate xBar xBar = 0 := by
  refine ⟨?_, (laplace1DRelaxRate_eq_zero_iff hxBar).mpr rfl⟩
  have h := krasnoselskiiAvg_laplace1DOp_sub_xBar hxBar xBar g
  rw [div_self hxBar, sub_self, zero_mul] at h; exact sub_eq_zero.mp h

/-- Global subdomain solution recovery after one optimal-relaxation step ($\rho = \bar{x} \in
(0, 1)$): for $g_2 = T^{\mathrm{r}}_{\bar{x}}(g_1)$, the subdomain solutions equal
`laplace1DExactSol`, glue to satisfy `IsLaplace1DGlobalSol`, and give zero `interfaceAbsError` at
$g_3 = T^{\mathrm{r}}_{\bar{x}}(g_2)$. -/
theorem optimalRelax_subdomain_recovery {xBar : ℝ} (hxBar : xBar ∈ Set.Ioo (0 : ℝ) 1) (g₁ : ℝ) :
    let g₂ := krasnoselskiiAvg xBar (laplace1DOp xBar) g₁
    let g₃ := krasnoselskiiAvg xBar (laplace1DOp xBar) g₂
    g₂ = xBar ∧ g₃ = xBar ∧
      interfaceAbsError g₂ g₃ (laplace1DOp xBar g₂) (laplace1DOp xBar g₃) = 0 ∧
      (∀ x ∈ Set.Icc 0 xBar, laplace1DDirichletSol xBar g₂ x = laplace1DExactSol x) ∧
      (∀ x ∈ Set.Icc xBar 1, laplace1DNeumannSol (laplace1DDtN xBar g₂) x = laplace1DExactSol x) ∧
      IsLaplace1DGlobalSol (fun x ↦ if x ≤ xBar then laplace1DDirichletSol xBar g₂ x
        else laplace1DNeumannSol (laplace1DDtN xBar g₂) x) := by
  have hg₂ := (krasnoselskiiAvg_laplace1DOp_self hxBar.1.ne' g₁).1
  have hg₃ := (krasnoselskiiAvg_laplace1DOp_self hxBar.1.ne' xBar).1
  have hu₁ := isLaplace1DDirichletSubSol_laplace1DDirichletSol hxBar.1 xBar
  have hu₂ : IsLaplace1DNeumannSubSol xBar
      (derivWithin (laplace1DDirichletSol xBar xBar) (Set.Icc 0 xBar) xBar)
      (laplace1DNeumannSol (laplace1DDtN xBar xBar)) := by
    rw [hu₁.derivWithin_xBar_eq_laplace1DDtN hxBar.1]
    exact isLaplace1DNeumannSubSol_laplace1DNeumannSol xBar (laplace1DDtN xBar xBar)
  obtain ⟨hrec₁, hrec₂⟩ := exactSol_recovery_of_subSol_at_xBar hxBar hu₁ hu₂
  refine ⟨hg₂, by rw [hg₂, hg₃], by rw [hg₂, hg₃, interfaceAbsError_eq_zero_iff]; exact ⟨rfl, rfl⟩,
    by simpa only [hg₂] using hrec₁, by simpa only [hg₂] using hrec₂,
    by simpa only [hg₂] using isLaplace1DGlobalSol_piecewise_of_subSol_at_xBar hxBar hu₁ hu₂⟩

/-- For $\bar{x} > 0$, `laplace1DRelaxRate xBar ρ < 1` holds iff $0 < \rho < 2 \bar{x}$. -/
theorem laplace1DRelaxRate_lt_one_iff {xBar : ℝ} (hxBar : 0 < xBar) {ρ : ℝ} :
    laplace1DRelaxRate xBar ρ < 1 ↔ 0 < ρ ∧ ρ < 2 * xBar := by
  rw [laplace1DRelaxRate_apply, abs_lt]
  exact ⟨fun ⟨hlo, hhi⟩ ↦ ⟨(div_pos_iff_of_pos_right hxBar).mp (by linarith),
      (div_lt_iff₀ hxBar).mp (by linarith)⟩,
    fun ⟨hρ₀, hρ₂⟩ ↦ ⟨by linarith [(div_lt_iff₀ hxBar).mpr hρ₂], by linarith [div_pos hρ₀ hxBar]⟩⟩

/-- Necessary and sufficient convergence criterion for classical relaxation: for $\bar{x} > 0$ and
$g \ne \bar{x}$, `(krasnoselskiiAvg ρ (laplace1DOp xBar))^[k] g` converges to $\bar{x}$ iff
$0 < \rho < 2 \bar{x}$. -/
theorem tendsto_iterate_krasnoselskiiAvg_laplace1DOp_iff {xBar ρ g : ℝ} (hxBar : 0 < xBar)
    (hg : g ≠ xBar) : Filter.Tendsto (fun k ↦ (krasnoselskiiAvg ρ (laplace1DOp xBar))^[k] g)
      Filter.atTop (nhds xBar) ↔ 0 < ρ ∧ ρ < 2 * xBar := by
  rw [← laplace1DRelaxRate_lt_one_iff hxBar, tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [Real.norm_eq_abs, abs_iterate_krasnoselskiiAvg_laplace1DOp_sub_xBar hxBar.ne']
  have habs_pos : 0 < |g - xBar| := abs_pos.mpr (sub_ne_zero.mpr hg)
  refine ⟨fun htend ↦ ?_, fun hlt ↦ ?_⟩
  · have hpow : Filter.Tendsto (fun k ↦ laplace1DRelaxRate xBar ρ ^ k) Filter.atTop (nhds 0) := by
      simpa [mul_inv_cancel_right₀ habs_pos.ne'] using htend.mul_const |g - xBar|⁻¹
    by_contra hnot
    linarith [ge_of_tendsto hpow (Filter.Eventually.of_forall fun k : ℕ ↦
      one_le_pow₀ (a := laplace1DRelaxRate xBar ρ) (n := k) (not_lt.mp hnot))]
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hlt).mul_const |g - xBar|

/-- For $\bar{x} > 0$, `laplace1DRelaxRate xBar 1 < 1` holds iff $1 / 2 < \bar{x}$. -/
theorem laplace1DRelaxRate_one_lt_one_iff {xBar : ℝ} (hxBar : 0 < xBar) :
    laplace1DRelaxRate xBar 1 < 1 ↔ 1 / 2 < xBar := by
  rw [laplace1DRelaxRate_lt_one_iff hxBar]
  exact ⟨fun ⟨_, h⟩ ↦ by linarith, fun h ↦ ⟨zero_lt_one, by linarith⟩⟩

/-- When $1 / 2 < \bar{x}$, `(laplace1DOp xBar)^[k] g` converges to $\bar{x}$ for all $g$. -/
theorem tendsto_iterate_laplace1DOp_of_half_lt {xBar : ℝ} (hxBar : 1 / 2 < xBar) (g : ℝ) :
    Filter.Tendsto (fun k ↦ (laplace1DOp xBar)^[k] g) Filter.atTop (nhds xBar) := by
  have hxBar₀ : 0 < xBar := by linarith
  by_cases hg : g = xBar
  · simp_rw [hg, (Function.IsFixedPt.iterate (laplace1DOp_fixedPt hxBar₀.ne') _).eq]
    exact tendsto_const_nhds
  · simpa only [krasnoselskiiAvg_one] using
      (tendsto_iterate_krasnoselskiiAvg_laplace1DOp_iff (ρ := 1) hxBar₀ hg).mpr
        ⟨zero_lt_one, by linarith⟩

/-- At $\bar{x} = 1 / 2$, `laplace1DOp (1 / 2)` is the involutive reflection $g \mapsto 1 - g$ and
preserves distance $|g - 1 / 2|$ at every iterate. -/
theorem abs_iterate_laplace1DOp_half_sub (g : ℝ) (k : ℕ) :
    laplace1DOp (1 / 2) g = 1 - g ∧ laplace1DOp (1 / 2) (laplace1DOp (1 / 2) g) = g ∧
      |(laplace1DOp (1 / 2))^[k] g - 1 / 2| = |g - 1 / 2| := by
  refine ⟨by rw [laplace1DOp_apply]; ring, by rw [laplace1DOp_apply, laplace1DOp_apply]; ring, ?_⟩
  rw [← krasnoselskiiAvg_one (laplace1DOp (1 / 2)),
    abs_iterate_krasnoselskiiAvg_laplace1DOp_sub_xBar (by norm_num)]
  norm_num [laplace1DRelaxRate_apply]

/-- At $\bar{x} = 1 / 2$, `(laplace1DOp (1 / 2))^[k] g` diverges whenever $g \ne 1 / 2$. -/
theorem not_tendsto_iterate_laplace1DOp_half {g : ℝ} (hg : g ≠ 1 / 2) :
    ¬ Filter.Tendsto (fun k ↦ (laplace1DOp (1 / 2))^[k] g) Filter.atTop (nhds (1 / 2)) := by
  rw [← krasnoselskiiAvg_one (laplace1DOp (1 / 2)),
    tendsto_iterate_krasnoselskiiAvg_laplace1DOp_iff (by norm_num) hg]; norm_num

/-- Unbounded error blowup $|T^k(g) - \bar{x}| \to +\infty$ of unrelaxed Schwarz when
$0 < \bar{x} < 1 / 2$ and $g \ne \bar{x}$. -/
theorem tendsto_abs_sub_iterate_laplace1DOp_atTop_of_lt_half {xBar g : ℝ} (hxBar₀ : 0 < xBar)
    (hxBar₁ : xBar < 1 / 2) (hg : g ≠ xBar) :
    Filter.Tendsto (fun k ↦ |(laplace1DOp xBar)^[k] g - xBar|) Filter.atTop Filter.atTop := by
  have hdiv : 2 < 1 / xBar := (lt_div_iff₀ hxBar₀).mpr (by linarith)
  have hrate : 1 < laplace1DRelaxRate xBar 1 := by
    rw [laplace1DRelaxRate_apply, abs_of_neg (by linarith)]; linarith
  have heq : ∀ k, |(laplace1DOp xBar)^[k] g - xBar| = laplace1DRelaxRate xBar 1 ^ k * |g - xBar| :=
    fun k ↦ by rw [← krasnoselskiiAvg_one (laplace1DOp xBar),
      abs_iterate_krasnoselskiiAvg_laplace1DOp_sub_xBar hxBar₀.ne']
  simp_rw [heq]
  exact (tendsto_pow_atTop_atTop_of_one_lt hrate).atTop_mul_const (abs_pos.mpr (sub_ne_zero.mpr hg))

/-- Divergence of `(laplace1DOp xBar)^[k] g` when $0 < \bar{x} < 1 / 2$ and $g \ne \bar{x}$. -/
theorem not_tendsto_iterate_laplace1DOp_of_lt_half {xBar g : ℝ} (hxBar₀ : 0 < xBar)
    (hxBar₁ : xBar < 1 / 2) (hg : g ≠ xBar) :
    ¬ Filter.Tendsto (fun k ↦ (laplace1DOp xBar)^[k] g) Filter.atTop (nhds xBar) := by
  rw [← krasnoselskiiAvg_one (laplace1DOp xBar),
    tendsto_iterate_krasnoselskiiAvg_laplace1DOp_iff hxBar₀ hg]; rintro ⟨_, h⟩; linarith

end ClassicalRelaxation

/-! ### 4. Depth-One Anderson Acceleration and Full Trajectory Realization -/

section AndersonAcceleration

/-- Leading constrained Anderson weight
$\alpha_0 = (g_{\mathrm{curr}} - \bar{x}) / (g_{\mathrm{curr}} - g_{\mathrm{prev}})$. -/
noncomputable def laplace1DAndersonWeightZero (xBar gPrev gCurr : ℝ) : ℝ :=
  (gCurr - xBar) / (gCurr - gPrev)
theorem laplace1DAndersonWeightZero_def :
    laplace1DAndersonWeightZero = fun xBar gPrev gCurr ↦ (gCurr - xBar) / (gCurr - gPrev) := by rfl
@[simp, grind =] theorem laplace1DAndersonWeightZero_apply (xBar gPrev gCurr : ℝ) :
    laplace1DAndersonWeightZero xBar gPrev gCurr = (gCurr - xBar) / (gCurr - gPrev) := by rfl

/-- Trailing constrained Anderson weight
$\alpha_1 = (\bar{x} - g_{\mathrm{prev}}) / (g_{\mathrm{curr}} - g_{\mathrm{prev}})$. -/
noncomputable def laplace1DAndersonWeightOne (xBar gPrev gCurr : ℝ) : ℝ :=
  (xBar - gPrev) / (gCurr - gPrev)
theorem laplace1DAndersonWeightOne_def :
    laplace1DAndersonWeightOne = fun xBar gPrev gCurr ↦ (xBar - gPrev) / (gCurr - gPrev) := by rfl
@[simp, grind =] theorem laplace1DAndersonWeightOne_apply (xBar gPrev gCurr : ℝ) :
    laplace1DAndersonWeightOne xBar gPrev gCurr = (xBar - gPrev) / (gCurr - gPrev) := by rfl

/-- Evaluation of `andersonOneWeight` under `LinearMap.mul ℝ ℝ` on consecutive 1D Laplace residuals
when $\bar{x} \ne 0$ and $g_{\mathrm{curr}} \ne g_{\mathrm{prev}}$. -/
theorem andersonOneWeight_laplace1DOp {xBar gPrev gCurr : ℝ} (hxBar : xBar ≠ 0)
    (hne : gCurr ≠ gPrev) :
    andersonOneWeight (LinearMap.mul ℝ ℝ) (andersonResidual (laplace1DOp xBar) gPrev)
        (andersonResidual (laplace1DOp xBar) gCurr) =
      laplace1DAndersonWeightOne xBar gPrev gCurr := by
  rw [andersonOneWeight_def, formNorm_sq isInnerProductForm_mul_real,
    andersonResidual_laplace1DOp_eq_one_sub_div hxBar,
    andersonResidual_laplace1DOp_eq_one_sub_div hxBar, laplace1DAndersonWeightOne_apply]
  simp only [LinearMap.mul_apply']; field_simp [hxBar, sub_ne_zero.mpr hne]; ring

/-- Unique characterization of the constrained depth-one Anderson minimizer on the chronological 1D
Laplace residual pair when $\bar{x} \ne 0$ and $g_{\mathrm{curr}} \ne g_{\mathrm{prev}}$. -/
theorem isAndersonMinimizer_laplace1DJump_iff {xBar gPrev gCurr : ℝ} (hxBar : xBar ≠ 0)
    (hne : gCurr ≠ gPrev) (α : Fin 2 → ℝ) :
    IsAndersonMinimizer (LinearMap.mul ℝ ℝ)
        ![andersonResidual (laplace1DOp xBar) gPrev,
          andersonResidual (laplace1DOp xBar) gCurr] α ↔
      α = ![laplace1DAndersonWeightZero xBar gPrev gCurr,
        laplace1DAndersonWeightOne xBar gPrev gCurr] := by
  have hw_ne :
      andersonResidual (laplace1DOp xBar) gPrev ≠ andersonResidual (laplace1DOp xBar) gCurr :=
    fun heq ↦ ((andersonResidual_laplace1DOp_ne_iff hxBar).mpr hne) heq.symm
  have hw₁ := andersonOneWeight_laplace1DOp hxBar hne
  have hw₀ : 1 - andersonOneWeight (LinearMap.mul ℝ ℝ) (andersonResidual (laplace1DOp xBar) gPrev)
      (andersonResidual (laplace1DOp xBar) gCurr) =
      laplace1DAndersonWeightZero xBar gPrev gCurr := by
    rw [hw₁, laplace1DAndersonWeightOne_apply, laplace1DAndersonWeightZero_apply]
    field_simp [sub_ne_zero.mpr hne]; ring
  have hα_eta : α = ![α 0, α 1] := by ext i; fin_cases i <;> rfl
  refine ⟨fun hmin ↦ ?_, fun hα ↦ ?_⟩
  · rw [hα_eta] at hmin ⊢
    rw [(eq_one_sub_andersonOneWeight_of_isAndersonMinimizer isInnerProductForm_mul_real hw_ne
      hmin).trans hw₀, (eq_andersonOneWeight_of_isAndersonMinimizer isInnerProductForm_mul_real
      hw_ne hmin).trans hw₁]
  · rw [hα, ← hw₀, ← hw₁]
    exact isAndersonMinimizer_andersonOneWeight isInnerProductForm_mul_real _ _

/-- Mixed interface iterate identity $\alpha_0 g_{\mathrm{prev}} + \alpha_1 g_{\mathrm{curr}} =
\bar{x}$ for $g_{\mathrm{curr}} \ne g_{\mathrm{prev}}$. -/
theorem laplace1D_anderson_gmix_eq_xBar (xBar : ℝ) {gPrev gCurr : ℝ} (hne : gCurr ≠ gPrev) :
    laplace1DAndersonWeightZero xBar gPrev gCurr * gPrev +
      laplace1DAndersonWeightOne xBar gPrev gCurr * gCurr = xBar := by
  rw [laplace1DAndersonWeightZero_apply, laplace1DAndersonWeightOne_apply]
  field_simp [sub_ne_zero.mpr hne]; ring

/-- Affine-combination covariance of `laplace1DOp xBar` for any unit-sum affine weight $\alpha$. -/
theorem laplace1DOp_affineComb {m : ℕ} (xBar : ℝ) (u : Fin (m + 1) → ℝ) {α : Fin (m + 1) → ℝ}
    (hα : IsAffineWeight α) :
    affineComb (fun j ↦ laplace1DOp xBar (u j)) α = laplace1DOp xBar (affineComb u α) := by
  have hterm : ∀ j : Fin (m + 1),
      α j * (1 - u j / xBar * (1 - xBar)) = α j - α j * u j * ((1 - xBar) / xBar) :=
    fun _ ↦ by ring
  simp only [affineComb_def, laplace1DOp_apply, smul_eq_mul, hterm, Finset.sum_sub_distrib,
    ← Finset.sum_mul, isAffineWeight_iff.mp hα]; ring

/-- One-step exactness of unrelaxed depth-one `andersonStep` for `laplace1DOp xBar` when
$\bar{x} \ne 0$ and $g_{\mathrm{curr}} \ne g_{\mathrm{prev}}$. -/
theorem andersonStep_laplace1DOp_eq_xBar {xBar gPrev gCurr : ℝ} {α : Fin 2 → ℝ}
    (hxBar : xBar ≠ 0) (hne : gCurr ≠ gPrev)
    (hα : IsAndersonMinimizer (LinearMap.mul ℝ ℝ)
      ![andersonResidual (laplace1DOp xBar) gPrev,
        andersonResidual (laplace1DOp xBar) gCurr] α) :
    andersonStep (laplace1DOp xBar) ![gPrev, gCurr] α 1 = xBar := by
  have hgmix : affineComb ![gPrev, gCurr] α = xBar := by
    rw [(isAndersonMinimizer_laplace1DJump_iff hxBar hne α).mp hα, affineComb_def, Fin.sum_univ_two]
    simpa using laplace1D_anderson_gmix_eq_xBar xBar hne
  rw [andersonStep_one_eq_affineComb, laplace1DOp_affineComb xBar ![gPrev, gCurr] hα.isAffineWeight,
    hgmix, laplace1DOp_fixedPt hxBar]

/-- Post-convergence Anderson weights: when $g_{\mathrm{curr}} = \bar{x}$ and $g_{\mathrm{prev}} \ne
\bar{x}$ ($\bar{x} \ne 0$), the unique Anderson minimizer on `(gPrev, xBar)` is `![0, 1]`. -/
theorem isAndersonMinimizer_laplace1DJump_postConv_iff {xBar gPrev : ℝ} (hxBar : xBar ≠ 0)
    (hgPrev : gPrev ≠ xBar) (α : Fin 2 → ℝ) :
    IsAndersonMinimizer (LinearMap.mul ℝ ℝ)
        ![andersonResidual (laplace1DOp xBar) gPrev,
          andersonResidual (laplace1DOp xBar) xBar] α ↔ α = ![0, 1] := by
  rw [isAndersonMinimizer_laplace1DJump_iff hxBar hgPrev.symm α, laplace1DAndersonWeightZero_apply,
    laplace1DAndersonWeightOne_apply, sub_self, zero_div, div_self (sub_ne_zero.mpr hgPrev.symm)]

/-- After one unrelaxed startup step $g_1 = \mathrm{laplace1DOp}(\bar{x}, g_0)$ from $g_0 \ne
\bar{x}$ ($\bar{x} \ne 0$), the chronological Anderson weights equal $1 - \bar{x}$ and $\bar{x}$. -/
theorem laplace1DAndersonWeights_startup_eq {xBar g₀ : ℝ} (hxBar : xBar ≠ 0) (hg₀ : g₀ ≠ xBar) :
    laplace1DAndersonWeightZero xBar g₀ (laplace1DOp xBar g₀) = 1 - xBar ∧
      laplace1DAndersonWeightOne xBar g₀ (laplace1DOp xBar g₀) = xBar := by
  have hden : laplace1DOp xBar g₀ - g₀ = (xBar - g₀) / xBar := by
    rw [← laplace1DJump_apply, laplace1DJump_eq_one_sub_div hxBar]; field_simp [hxBar]
  have hnum : laplace1DOp xBar g₀ - xBar = (1 - xBar) * ((xBar - g₀) / xBar) := by
    rw [laplace1DOp_apply]; field_simp [hxBar]; ring
  have hsub : xBar - g₀ ≠ 0 := sub_ne_zero.mpr hg₀.symm
  exact ⟨by rw [laplace1DAndersonWeightZero_apply, hnum, hden,
      mul_div_cancel_right₀ _ (div_ne_zero hsub hxBar)],
    by rw [laplace1DAndersonWeightOne_apply, hden]; field_simp [hxBar, hsub]⟩

/-- Depth-one unrelaxed Anderson iterate sequence $(g_0, T(g_0), \bar{x}, \bar{x}, \dots)$. -/
noncomputable def laplace1DAndersonSeq (xBar g₀ : ℝ) : ℕ → ℝ
  | 0 => g₀ | 1 => laplace1DOp xBar g₀ | _ + 2 => xBar

theorem laplace1DAndersonSeq_def (xBar g₀ : ℝ) :
    laplace1DAndersonSeq xBar g₀ = fun | 0 => g₀ | 1 => laplace1DOp xBar g₀ | _ + 2 => xBar := by
  rfl
@[simp, grind =] theorem laplace1DAndersonSeq_zero (xBar g₀ : ℝ) :
    laplace1DAndersonSeq xBar g₀ 0 = g₀ := by rfl
@[simp, grind =] theorem laplace1DAndersonSeq_one (xBar g₀ : ℝ) :
    laplace1DAndersonSeq xBar g₀ 1 = laplace1DOp xBar g₀ := by rfl
@[simp, grind =] theorem laplace1DAndersonSeq_add_two (xBar g₀ : ℝ) (n : ℕ) :
    laplace1DAndersonSeq xBar g₀ (n + 2) = xBar := by rfl

/-- Sliding-window Anderson weight schedule accompanying `laplace1DAndersonSeq` under
`andersonWindow` indexing $(u_k, u_{k-1})$. -/
noncomputable def laplace1DAndersonWeights (xBar g₀ : ℝ) : ∀ k : ℕ, Fin (min k 1 + 1) → ℝ
  | 0 => Pi.single 0 1
  | 1 => ![laplace1DAndersonWeightOne xBar g₀ (laplace1DOp xBar g₀),
      laplace1DAndersonWeightZero xBar g₀ (laplace1DOp xBar g₀)]
  | _ + 2 => Pi.single 0 1

theorem laplace1DAndersonWeights_def (xBar g₀ : ℝ) : laplace1DAndersonWeights xBar g₀ = fun
    | 0 => Pi.single 0 1
    | 1 => ![laplace1DAndersonWeightOne xBar g₀ (laplace1DOp xBar g₀),
        laplace1DAndersonWeightZero xBar g₀ (laplace1DOp xBar g₀)]
    | _ + 2 => Pi.single 0 1 := by rfl
@[simp, grind =] theorem laplace1DAndersonWeights_zero (xBar g₀ : ℝ) :
    laplace1DAndersonWeights xBar g₀ 0 = Pi.single 0 1 := by rfl
@[simp, grind =] theorem laplace1DAndersonWeights_one (xBar g₀ : ℝ) :
    laplace1DAndersonWeights xBar g₀ 1 = ![laplace1DAndersonWeightOne xBar g₀ (laplace1DOp xBar g₀),
      laplace1DAndersonWeightZero xBar g₀ (laplace1DOp xBar g₀)] := by rfl
@[simp, grind =] theorem laplace1DAndersonWeights_add_two (xBar g₀ : ℝ) (n : ℕ) :
    laplace1DAndersonWeights xBar g₀ (n + 2) = Pi.single 0 1 := by rfl

private theorem affineComb_window_one {xBar g₀ : ℝ} (hxBar : xBar ≠ 0) (hg₀ : g₀ ≠ xBar)
    (F : ℝ → ℝ) : affineComb (fun j : Fin (min 1 1 + 1) ↦
        F (andersonWindow (laplace1DAndersonSeq xBar g₀) 1 1 j))
      (laplace1DAndersonWeights xBar g₀ 1) =
      xBar * F (laplace1DOp xBar g₀) + (1 - xBar) * F g₀ := by
  obtain ⟨hw₀, hw₁⟩ := laplace1DAndersonWeights_startup_eq hxBar hg₀
  have hm : 2 = min 1 1 + 1 := by simp
  rw [affineComb_def, ← (finCongr hm).sum_comp, Fin.sum_univ_two, show finCongr hm 0 = 0 from rfl,
    show finCongr hm 1 = 1 from rfl, laplace1DAndersonWeights_one]
  simp only [andersonWindow_apply, Fin.val_zero, Nat.sub_zero, Fin.val_one, Nat.sub_self,
    laplace1DAndersonSeq_one, laplace1DAndersonSeq_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, hw₀, hw₁, smul_eq_mul]

/-- Full `IsAndersonTrajectory` realization for `laplace1DOp xBar` ($m = 1$, $\beta \equiv 1$,
$\bar{x} \ne 0$, $g_0 \ne \bar{x}$), reaching $\bar{x}$ for all $k \ge 2$. -/
theorem isAndersonTrajectory_laplace1DOp {xBar g₀ : ℝ} (hxBar : xBar ≠ 0) (hg₀ : g₀ ≠ xBar) :
    IsAndersonTrajectory (LinearMap.mul ℝ ℝ) (laplace1DOp xBar) 1 (fun _ ↦ 1)
        (laplace1DAndersonSeq xBar g₀) (laplace1DAndersonWeights xBar g₀) ∧
      ∀ k ≥ 2, laplace1DAndersonSeq xBar g₀ k = xBar := by
  refine ⟨isAndersonTrajectory_iff.mpr ⟨rfl, fun k _ ↦ ?_⟩, fun k hk ↦ ?_⟩
  · match k with
    | 1 =>
      have haff : IsAffineWeight (laplace1DAndersonWeights xBar g₀ 1) := by
        have hc := affineComb_window_one hxBar hg₀ fun _ ↦ (1 : ℝ)
        simp only [affineComb_def, smul_eq_mul, mul_one] at hc
        exact isAffineWeight_iff.mpr (by linarith)
      refine ⟨isAndersonMinimizer_iff.mpr ⟨haff, fun _ _ ↦ ?_⟩, ?_⟩
      · have h0 := affineComb_window_one hxBar hg₀ (andersonResidual (laplace1DOp xBar))
        rw [andersonResidual_laplace1DOp_eq_one_sub_div hxBar,
          andersonResidual_laplace1DOp_eq_one_sub_div hxBar, laplace1DOp_apply] at h0
        rw [show xBar * (1 - (1 - g₀ / xBar * (1 - xBar)) / xBar) + (1 - xBar) * (1 - g₀ / xBar) =
          0 by field_simp [hxBar]; ring] at h0
        rw [h0, formNorm_zero]; exact formNorm_nonneg _ _
      · have hgmix := affineComb_window_one hxBar hg₀ id
        simp only [id_eq, laplace1DOp_apply] at hgmix
        rw [laplace1DAndersonSeq_add_two, andersonStep_one_eq_affineComb,
          laplace1DOp_affineComb xBar _ haff, hgmix,
          show xBar * (1 - g₀ / xBar * (1 - xBar)) + (1 - xBar) * g₀ = xBar by
            field_simp [hxBar]; ring,
          laplace1DOp_fixedPt hxBar]
    | n + 2 =>
      have haff2 : IsAffineWeight (laplace1DAndersonWeights xBar g₀ (n + 2)) := by
        rw [laplace1DAndersonWeights_add_two]; exact isAffineWeight_single_zero _
      refine ⟨isAndersonMinimizer_iff.mpr ⟨haff2, fun _ _ ↦ ?_⟩, ?_⟩
      · rw [laplace1DAndersonWeights_add_two, affineComb_single_zero, andersonWindow_apply,
          Fin.val_zero, Nat.sub_zero, laplace1DAndersonSeq_add_two, andersonResidual_apply,
          laplace1DOp_fixedPt hxBar, sub_self, formNorm_zero]; exact formNorm_nonneg _ _
      · rw [laplace1DAndersonWeights_add_two, andersonStep_single_zero_one, andersonWindow_apply,
          Fin.val_zero, Nat.sub_zero, laplace1DAndersonSeq_add_two, laplace1DAndersonSeq_add_two,
          laplace1DOp_fixedPt hxBar]
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    exact laplace1DAndersonSeq_add_two xBar g₀ n

/-- Concrete depth-one Anderson benchmark for $\bar{x} = 7 / 10$ and $g_0 = 3 / 10$: iterates
$(3 / 10, 61 / 70, 7 / 10, 7 / 10, \dots)$, startup weights $[3 / 10, 7 / 10]$ (also satisfying
`IsSimplexAndersonMinimizer`), and unique post-convergence weights $[0, 1]$. -/
theorem laplace1D_anderson_benchmark_seven_tenths :
    IsAndersonTrajectory (LinearMap.mul ℝ ℝ) (laplace1DOp (7 / 10)) 1 (fun _ ↦ 1)
        (laplace1DAndersonSeq (7 / 10) (3 / 10)) (laplace1DAndersonWeights (7 / 10) (3 / 10)) ∧
      laplace1DAndersonSeq (7 / 10) (3 / 10) 0 = 3 / 10 ∧
      laplace1DAndersonSeq (7 / 10) (3 / 10) 1 = 61 / 70 ∧
      (∀ k ≥ 2, laplace1DAndersonSeq (7 / 10) (3 / 10) k = 7 / 10) ∧
      laplace1DAndersonWeightZero (7 / 10) (3 / 10) (laplace1DOp (7 / 10) (3 / 10)) = 3 / 10 ∧
      laplace1DAndersonWeightOne (7 / 10) (3 / 10) (laplace1DOp (7 / 10) (3 / 10)) = 7 / 10 ∧
      IsSimplexAndersonMinimizer (LinearMap.mul ℝ ℝ)
        ![andersonResidual (laplace1DOp (7 / 10)) (3 / 10),
          andersonResidual (laplace1DOp (7 / 10)) (61 / 70)] ![3 / 10, 7 / 10] ∧
      ∀ α : Fin 2 → ℝ, IsAndersonMinimizer (LinearMap.mul ℝ ℝ)
          ![andersonResidual (laplace1DOp (7 / 10)) (61 / 70),
            andersonResidual (laplace1DOp (7 / 10)) (7 / 10)] α ↔ α = ![0, 1] := by
  have htraj := isAndersonTrajectory_laplace1DOp (xBar := 7 / 10) (g₀ := 3 / 10)
    (by norm_num) (by norm_num)
  have hw := laplace1DAndersonWeights_startup_eq (xBar := 7 / 10) (g₀ := 3 / 10)
    (by norm_num) (by norm_num)
  have hmin : IsAndersonMinimizer (LinearMap.mul ℝ ℝ)
      ![andersonResidual (laplace1DOp (7 / 10)) (3 / 10),
        andersonResidual (laplace1DOp (7 / 10)) (61 / 70)] ![3 / 10, 7 / 10] := by
    rw [isAndersonMinimizer_laplace1DJump_iff (by norm_num) (by norm_num)]
    ext i; fin_cases i <;> norm_num [laplace1DAndersonWeightZero_apply,
      laplace1DAndersonWeightOne_apply]
  refine ⟨htraj.1, by rfl, by rw [laplace1DAndersonSeq_one, laplace1DOp_apply]; norm_num, htraj.2,
    by linarith [hw.1], hw.2,
    hmin.isSimplexAndersonMinimizer_of_nonneg fun j ↦ by fin_cases j <;> norm_num,
    isAndersonMinimizer_laplace1DJump_postConv_iff (by norm_num) (by norm_num)⟩

end AndersonAcceleration

end Papers.arxiv_2603_17143
