module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton V. Proskurnikov,
"Solvability of the Output Corridor Control Problem by Pulse-Modulated Feedback",
arXiv:2601.12210 (v2), https://arxiv.org/abs/2601.12210.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2601_12210/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2601_12210.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Neuromuscular Blockade PKPD Wiener Model Cohort and Feasibility Analysis

This file formalizes Section 5 (`\label{sec:application}`) of `arXiv:2601.12210v2`
(`solvability-arxiv.tex`):
* Population pharmacokinetic constants ($v_1 = 1$, $v_2 = 4$, $v_3 = 10$), pharmacodynamic
  half-maximal concentration ($C_{50} = 3.2425$), patient-cohort parameter ranges
  ($\alpha \in [0.0270, 0.0524]$, $\gamma \in [1.4030, 5.5619]$), clinical train-of-four output
  corridor ($[y_{\min}^*, y_{\max}^*] = [2, 10]$), and upper dosing bounds
  ($\lambda_{\max} = 600$, $T_{\max} = 45$).
* The pharmacokinetic transfer function $W(s)$ (`nmbTransferFunction`), static gain normalization
  $W(0) = 1$ (`nmbTransferFunction_zero`), the general and atracurium-cohort state-space models
  (`pkCascadeSystem`, `nmbCascadeSystem`), and the time-rescaling homogeneity of the normalized
  1-cycle output $z(\tau, T)$ with respect to the patient parameter $\alpha$
  (`pkCascadeSystem_zOutput`, `nmbCascadeSystem_zOutput`).
* The pharmacodynamic Hill function $\varphi(\bar y)$ (`hillFunction`, `nmbHill`) and its inverse
  $\varphi^{-1}(y)$ (`invHillFunction`, `nmbInvHill`), their strict anti-monotonicity, two-sided
  inversion on $(0, \infty) \leftrightarrow (0, 100)$, Step 2 corridor inversion equivalence, and
  the $C_{50}$-independence and low-$\gamma$ asymptotic limit of the converted concentration
  design ratio $\bar y_{\max}^* / (\bar y_{\max}^* - \bar y_{\min}^*)$.

## Main declarations

* `Papers.arxiv_2601_12210.nmbV1`, `Papers.arxiv_2601_12210.nmbV2`,
  `Papers.arxiv_2601_12210.nmbV3`, `Papers.arxiv_2601_12210.nmbC50`: population pharmacokinetic and
  pharmacodynamic constants for atracurium.
* `Papers.arxiv_2601_12210.nmbAlphaMin`, `Papers.arxiv_2601_12210.nmbAlphaMean`,
  `Papers.arxiv_2601_12210.nmbAlphaMax`, `Papers.arxiv_2601_12210.nmbGammaMin`,
  `Papers.arxiv_2601_12210.nmbGammaMean`, `Papers.arxiv_2601_12210.nmbGammaMax`: patient cohort
  parameter bounds and means from clinical data.
* `Papers.arxiv_2601_12210.clinicalYMin`, `Papers.arxiv_2601_12210.clinicalYMax`,
  `Papers.arxiv_2601_12210.clinicalLambdaMax`, `Papers.arxiv_2601_12210.clinicalTMax`: clinical
  train-of-four target corridor and feasibility limits.
* `Papers.arxiv_2601_12210.nmbTransferFunction`, `Papers.arxiv_2601_12210.nmbTransferFunction_zero`:
  pharmacokinetic transfer function $W(s)$ and its unit static gain $W(0) = 1$.
* `Papers.arxiv_2601_12210.pkCascadeSystem`, `Papers.arxiv_2601_12210.nmbCascadeSystem`:
  state-space cascade realizations of the pharmacokinetic block and their $\alpha$-homogeneity
  (`nmbCascadeSystem_zOutput`).
* `Papers.arxiv_2601_12210.hillFunction`, `Papers.arxiv_2601_12210.invHillFunction`,
  `Papers.arxiv_2601_12210.nmbHill`, `Papers.arxiv_2601_12210.nmbInvHill`: pharmacodynamic Hill
  nonlinearity and its inverse.
* `Papers.arxiv_2601_12210.hillFunction_invHillFunction`,
  `Papers.arxiv_2601_12210.invHillFunction_hillFunction`: two-sided inversion between drug
  concentration $\bar y \in (0, \infty)$ and neuromuscular blockade response $y \in (0, 100)$.
* `Papers.arxiv_2601_12210.mem_Icc_invHillFunction_iff_hillFunction_mem_Icc`: Step 2 equivalence
  between the target effect corridor $[y_{\min}^*, y_{\max}^*]$ and the serum concentration corridor
  $[\bar y_{\min}^*, \bar y_{\max}^*]$.
* `Papers.arxiv_2601_12210.invHillFunction_design_ratio`,
  `Papers.arxiv_2601_12210.tendsto_invHillFunction_design_ratio`: explicit formula and
  $\gamma \to 0^+$ limit for the converted design ratio
  $\bar y_{\max}^* / (\bar y_{\max}^* - \bar y_{\min}^*)$.

## Source correspondence

* Section 5.1 population and cohort parameters ->
  `Papers.arxiv_2601_12210.nmbV1`, `Papers.arxiv_2601_12210.nmbV2`, `Papers.arxiv_2601_12210.nmbV3`,
  `Papers.arxiv_2601_12210.nmbC50`, `Papers.arxiv_2601_12210.nmbAlphaMean`,
  `Papers.arxiv_2601_12210.nmbGammaMean`, `Papers.arxiv_2601_12210.nmbAlphaMin`,
  `Papers.arxiv_2601_12210.nmbAlphaMax`, `Papers.arxiv_2601_12210.nmbGammaMin`,
  `Papers.arxiv_2601_12210.nmbGammaMax`
* `\label{eq:lin_NMB}` -> `Papers.arxiv_2601_12210.nmbTransferFunction`,
  `Papers.arxiv_2601_12210.nmbTransferFunction_zero`
* `\label{eq:1nl}` -> `Papers.arxiv_2601_12210.pkCascadeSystem`,
  `Papers.arxiv_2601_12210.nmbCascadeSystem`, `Papers.arxiv_2601_12210.pkCascadeSystem_zOutput`,
  `Papers.arxiv_2601_12210.nmbCascadeSystem_zOutput`
* `\label{eq:nonlin_NMB}` -> `Papers.arxiv_2601_12210.hillFunction`,
  `Papers.arxiv_2601_12210.nmbHill`, `Papers.arxiv_2601_12210.hillFunction_zero`,
  `Papers.arxiv_2601_12210.hillFunction_self`, `Papers.arxiv_2601_12210.strictAntiOn_hillFunction`
* Section 5.2 Step 1–Step 5 feasibility procedure ->
  `Papers.arxiv_2601_12210.clinicalYMin`, `Papers.arxiv_2601_12210.clinicalYMax`,
  `Papers.arxiv_2601_12210.clinicalLambdaMax`, `Papers.arxiv_2601_12210.clinicalTMax`,
  `Papers.arxiv_2601_12210.invHillFunction`, `Papers.arxiv_2601_12210.nmbInvHill`,
  `Papers.arxiv_2601_12210.mem_Icc_invHillFunction_iff_hillFunction_mem_Icc`,
  `Papers.arxiv_2601_12210.invHillFunction_design_ratio`,
  `Papers.arxiv_2601_12210.tendsto_invHillFunction_design_ratio`
-/

public section

noncomputable section

namespace Papers.arxiv_2601_12210

open Filter Topology

/-! ### Population and Clinical Cohort Constants (Section 5.1 & 5.2) -/

/-- Population pharmacokinetic rate factor $v_1 = 1$ for atracurium (Section 5.1). -/
def nmbV1 : ℝ := 1

theorem nmbV1_def : nmbV1 = 1 := by rfl

/-- Population pharmacokinetic rate factor $v_2 = 4$ for atracurium (Section 5.1). -/
def nmbV2 : ℝ := 4

theorem nmbV2_def : nmbV2 = 4 := by rfl

/-- Population pharmacokinetic rate factor $v_3 = 10$ for atracurium (Section 5.1). -/
def nmbV3 : ℝ := 10

theorem nmbV3_def : nmbV3 = 10 := by rfl

/-- Positivity of $v_1 = 1$. -/
theorem nmbV1_pos : 0 < nmbV1 := by norm_num [nmbV1]

/-- Positivity of $v_2 = 4$. -/
theorem nmbV2_pos : 0 < nmbV2 := by norm_num [nmbV2]

/-- Positivity of $v_3 = 10$. -/
theorem nmbV3_pos : 0 < nmbV3 := by norm_num [nmbV3]

/-- Strict ordering $v_1 < v_2$. -/
theorem nmbV1_lt_nmbV2 : nmbV1 < nmbV2 := by norm_num [nmbV1, nmbV2]

/-- Strict ordering $v_2 < v_3$. -/
theorem nmbV2_lt_nmbV3 : nmbV2 < nmbV3 := by norm_num [nmbV2, nmbV3]

/-- Pharmacodynamic half-maximal concentration $C_{50} = 3.2425\;\mu\mathrm{g}\,\mathrm{ml}^{-1}$
yielding $50\%$ of maximum neuromuscular blockade effect (Section 5.1, equation (14)). -/
def nmbC50 : ℝ := 3.2425

theorem nmbC50_def : nmbC50 = 3.2425 := by rfl

/-- Positivity of the half-maximal concentration $C_{50} > 0$. -/
theorem nmbC50_pos : 0 < nmbC50 := by norm_num [nmbC50]

/-- Cohort mean value $\bar{\alpha} = 0.0374$ of the patient-specific pharmacokinetic parameter
$\alpha$ across the 48-patient dataset (Section 5.1). -/
def nmbAlphaMean : ℝ := 0.0374

theorem nmbAlphaMean_def : nmbAlphaMean = 0.0374 := by rfl

/-- Cohort mean value $\bar{\gamma} = 2.6677$ of the patient-specific Hill exponent $\gamma$
across the 48-patient dataset (Section 5.1). -/
def nmbGammaMean : ℝ := 2.6677

theorem nmbGammaMean_def : nmbGammaMean = 2.6677 := by rfl

/-- Minimum cohort value $\alpha_{\min} = 0.0270$ of $\alpha$ in the 48-patient dataset
(Fig. 2 caption). -/
def nmbAlphaMin : ℝ := 0.0270

theorem nmbAlphaMin_def : nmbAlphaMin = 0.0270 := by rfl

/-- Maximum cohort value $\alpha_{\max} = 0.0524$ of $\alpha$ in the 48-patient dataset
(Fig. 2 caption, PIN 26). -/
def nmbAlphaMax : ℝ := 0.0524

theorem nmbAlphaMax_def : nmbAlphaMax = 0.0524 := by rfl

/-- Minimum cohort value $\gamma_{\min} = 1.4030$ of $\gamma$ in the 48-patient dataset
(Fig. 2 caption, PIN 26). -/
def nmbGammaMin : ℝ := 1.4030

theorem nmbGammaMin_def : nmbGammaMin = 1.4030 := by rfl

/-- Maximum cohort value $\gamma_{\max} = 5.5619$ of $\gamma$ in the 48-patient dataset
(Fig. 2 caption, PIN 27). -/
def nmbGammaMax : ℝ := 5.5619

theorem nmbGammaMax_def : nmbGammaMax = 5.5619 := by rfl

/-- Recommended clinical lower corridor limit $y_{\min}^* = 2$ ($2\%$ ToF response,
Section 5.2, Step 1). -/
def clinicalYMin : ℝ := 2

theorem clinicalYMin_def : clinicalYMin = 2 := by rfl

/-- Recommended clinical upper corridor limit $y_{\max}^* = 10$ ($10\%$ ToF response,
Section 5.2, Step 1). -/
def clinicalYMax : ℝ := 10

theorem clinicalYMax_def : clinicalYMax = 10 := by rfl

/-- Highest clinically feasible maintenance bolus dose
$\lambda_{\max} = 600\;\mu\mathrm{g}/\mathrm{kg}$ (Fig. 3 caption). -/
def clinicalLambdaMax : ℝ := 600

theorem clinicalLambdaMax_def : clinicalLambdaMax = 600 := by rfl

/-- Highest clinically feasible inter-bolus dosing interval $T_{\max} = 45\;\mathrm{min}$
(Fig. 3 caption). -/
def clinicalTMax : ℝ := 45

theorem clinicalTMax_def : clinicalTMax = 45 := by rfl

/-- Positivity of the lower clinical corridor bound $0 < y_{\min}^*$. -/
theorem clinicalYMin_pos : 0 < clinicalYMin := by norm_num [clinicalYMin]

/-- Strict ordering of the clinical output corridor $y_{\min}^* < y_{\max}^*$. -/
theorem clinicalYMin_lt_clinicalYMax : clinicalYMin < clinicalYMax := by
  norm_num [clinicalYMin, clinicalYMax]

/-- Positivity of the upper clinical corridor bound $0 < y_{\max}^*$. -/
theorem clinicalYMax_pos : 0 < clinicalYMax := by norm_num [clinicalYMax]

/-- The upper clinical corridor bound lies strictly below the $100\%$ baseline level. -/
theorem clinicalYMax_lt_hundred : clinicalYMax < 100 := by norm_num [clinicalYMax]

/-- Positivity of $\alpha_{\min} > 0$. -/
theorem nmbAlphaMin_pos : 0 < nmbAlphaMin := by norm_num [nmbAlphaMin]

/-- Ordering $\alpha_{\min} \le \bar{\alpha}$ in the clinical cohort. -/
theorem nmbAlphaMin_le_nmbAlphaMean : nmbAlphaMin ≤ nmbAlphaMean := by
  norm_num [nmbAlphaMin, nmbAlphaMean]

/-- Ordering $\bar{\alpha} \le \alpha_{\max}$ in the clinical cohort. -/
theorem nmbAlphaMean_le_nmbAlphaMax : nmbAlphaMean ≤ nmbAlphaMax := by
  norm_num [nmbAlphaMean, nmbAlphaMax]

/-- Upper bound $\alpha_{\max} \le 0.1$ on the cohort pharmacokinetic parameter (Section 5.1). -/
theorem nmbAlphaMax_le_one_tenth : nmbAlphaMax ≤ 0.1 := by norm_num [nmbAlphaMax]

/-- Positivity of $\gamma_{\min} > 0$. -/
theorem nmbGammaMin_pos : 0 < nmbGammaMin := by norm_num [nmbGammaMin]

/-- Ordering $\gamma_{\min} \le \bar{\gamma}$ in the clinical cohort. -/
theorem nmbGammaMin_le_nmbGammaMean : nmbGammaMin ≤ nmbGammaMean := by
  norm_num [nmbGammaMin, nmbGammaMean]

/-- Ordering $\bar{\gamma} \le \gamma_{\max}$ in the clinical cohort. -/
theorem nmbGammaMean_le_nmbGammaMax : nmbGammaMean ≤ nmbGammaMax := by
  norm_num [nmbGammaMean, nmbGammaMax]

/-- Positivity of the maximum clinically feasible bolus dose $\lambda_{\max} > 0$. -/
theorem clinicalLambdaMax_pos : 0 < clinicalLambdaMax := by norm_num [clinicalLambdaMax]

/-- Positivity of the maximum clinically feasible dosing interval $T_{\max} > 0$. -/
theorem clinicalTMax_pos : 0 < clinicalTMax := by norm_num [clinicalTMax]

/-! ### Pharmacokinetic Transfer Function and State-Space Cascade Realization -/

/-- The pharmacokinetic transfer function
$$W(s) = \frac{v_1 v_2 v_3 \alpha^3}{(s + v_1 \alpha)(s + v_2 \alpha)(s + v_3 \alpha)}$$
from drug input $u(t)$ to serum drug concentration $\bar{y}(t)$ (equation (12)). -/
def nmbTransferFunction (v₁ v₂ v₃ α s : ℝ) : ℝ :=
  (v₁ * v₂ * v₃ * α ^ 3) / ((s + v₁ * α) * (s + v₂ * α) * (s + v₃ * α))

theorem nmbTransferFunction_def (v₁ v₂ v₃ α s : ℝ) :
    nmbTransferFunction v₁ v₂ v₃ α s =
      (v₁ * v₂ * v₃ * α ^ 3) / ((s + v₁ * α) * (s + v₂ * α) * (s + v₃ * α)) := by rfl

@[grind =]
theorem nmbTransferFunction_apply (v₁ v₂ v₃ α s : ℝ) :
    nmbTransferFunction v₁ v₂ v₃ α s =
      (v₁ * v₂ * v₃ * α ^ 3) / ((s + v₁ * α) * (s + v₂ * α) * (s + v₃ * α)) := by rfl

/-- The static gain $W(0)$ of the pharmacokinetic transfer function (equation (12)) is normalized
to $1$ for any nonzero parameters $v_1, v_2, v_3, \alpha \ne 0$. -/
@[simp, grind =]
theorem nmbTransferFunction_zero {v₁ v₂ v₃ α : ℝ}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hv₃ : v₃ ≠ 0) (hα : α ≠ 0) :
    nmbTransferFunction v₁ v₂ v₃ α 0 = 1 := by
  rw [nmbTransferFunction_def, zero_add, zero_add, zero_add]
  have hden : (v₁ * α) * (v₂ * α) * (v₃ * α) = v₁ * v₂ * v₃ * α ^ 3 := by ring
  rw [hden]
  exact div_self (mul_ne_zero (mul_ne_zero (mul_ne_zero hv₁ hv₂) hv₃) (pow_ne_zero 3 hα))

/-- State-space `CascadeSystem` realization of the general pharmacokinetic model (equation (13))
with parameters $a_1 = v_1 \alpha$, $a_2 = v_2 \alpha$, $a_3 = v_3 \alpha$, $g_1 = v_1 \alpha$,
and $g_2 = v_2 v_3 \alpha^2$ for distinct positive $v_1, v_2, v_3 > 0$ and $\alpha > 0$. -/
def pkCascadeSystem (v₁ v₂ v₃ α : ℝ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₃ : 0 < v₃)
    (h₁₂ : v₁ ≠ v₂) (h₁₃ : v₁ ≠ v₃) (h₂₃ : v₂ ≠ v₃) (hα : 0 < α) : CascadeSystem where
  a₁ := v₁ * α
  a₂ := v₂ * α
  a₃ := v₃ * α
  g₁ := v₁ * α
  g₂ := v₂ * v₃ * α ^ 2
  a₁_pos := mul_pos hv₁ hα
  a₂_pos := mul_pos hv₂ hα
  a₃_pos := mul_pos hv₃ hα
  a₁_ne_a₂ := fun h ↦ h₁₂ (mul_right_cancel₀ hα.ne' h)
  a₁_ne_a₃ := fun h ↦ h₁₃ (mul_right_cancel₀ hα.ne' h)
  a₂_ne_a₃ := fun h ↦ h₂₃ (mul_right_cancel₀ hα.ne' h)
  g₁_pos := mul_pos hv₁ hα
  g₂_pos := mul_pos (mul_pos hv₂ hv₃) (sq_pos_of_pos hα)

@[simp, grind =]
theorem pkCascadeSystem_a₁ (v₁ v₂ v₃ α : ℝ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₃ : 0 < v₃)
    (h₁₂ : v₁ ≠ v₂) (h₁₃ : v₁ ≠ v₃) (h₂₃ : v₂ ≠ v₃) (hα : 0 < α) :
    (pkCascadeSystem v₁ v₂ v₃ α hv₁ hv₂ hv₃ h₁₂ h₁₃ h₂₃ hα).a₁ = v₁ * α := by rfl

@[simp, grind =]
theorem pkCascadeSystem_a₂ (v₁ v₂ v₃ α : ℝ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₃ : 0 < v₃)
    (h₁₂ : v₁ ≠ v₂) (h₁₃ : v₁ ≠ v₃) (h₂₃ : v₂ ≠ v₃) (hα : 0 < α) :
    (pkCascadeSystem v₁ v₂ v₃ α hv₁ hv₂ hv₃ h₁₂ h₁₃ h₂₃ hα).a₂ = v₂ * α := by rfl

@[simp, grind =]
theorem pkCascadeSystem_a₃ (v₁ v₂ v₃ α : ℝ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₃ : 0 < v₃)
    (h₁₂ : v₁ ≠ v₂) (h₁₃ : v₁ ≠ v₃) (h₂₃ : v₂ ≠ v₃) (hα : 0 < α) :
    (pkCascadeSystem v₁ v₂ v₃ α hv₁ hv₂ hv₃ h₁₂ h₁₃ h₂₃ hα).a₃ = v₃ * α := by rfl

@[simp, grind =]
theorem pkCascadeSystem_g₁ (v₁ v₂ v₃ α : ℝ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₃ : 0 < v₃)
    (h₁₂ : v₁ ≠ v₂) (h₁₃ : v₁ ≠ v₃) (h₂₃ : v₂ ≠ v₃) (hα : 0 < α) :
    (pkCascadeSystem v₁ v₂ v₃ α hv₁ hv₂ hv₃ h₁₂ h₁₃ h₂₃ hα).g₁ = v₁ * α := by rfl

@[simp, grind =]
theorem pkCascadeSystem_g₂ (v₁ v₂ v₃ α : ℝ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₃ : 0 < v₃)
    (h₁₂ : v₁ ≠ v₂) (h₁₃ : v₁ ≠ v₃) (h₂₃ : v₂ ≠ v₃) (hα : 0 < α) :
    (pkCascadeSystem v₁ v₂ v₃ α hv₁ hv₂ hv₃ h₁₂ h₁₃ h₂₃ hα).g₂ = v₂ * v₃ * α ^ 2 := by rfl

/-- Time-rescaling homogeneity of the normalized 1-cycle output $z(\tau, T)$ of `pkCascadeSystem`
with respect to $\alpha > 0$:
$$z_\alpha(\tau, T) = \alpha \, z_1(\alpha \tau, \alpha T).$$ -/
theorem pkCascadeSystem_zOutput (v₁ v₂ v₃ α : ℝ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hv₃ : 0 < v₃)
    (h₁₂ : v₁ ≠ v₂) (h₁₃ : v₁ ≠ v₃) (h₂₃ : v₂ ≠ v₃) (hα : 0 < α) (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    (pkCascadeSystem v₁ v₂ v₃ α hv₁ hv₂ hv₃ h₁₂ h₁₃ h₂₃ hα).zOutput τ T =
      α * (pkCascadeSystem v₁ v₂ v₃ 1 hv₁ hv₂ hv₃ h₁₂ h₁₃ h₂₃ one_pos).zOutput
        (α * τ) (α * T) := by
  have hαT : 0 < α * T := mul_pos hα hT
  rw [(pkCascadeSystem v₁ v₂ v₃ α hv₁ hv₂ hv₃ h₁₂ h₁₃ h₂₃ hα).zOutput_eq_modal_sum τ hT,
    (pkCascadeSystem v₁ v₂ v₃ 1 hv₁ hv₂ hv₃ h₁₂ h₁₃ h₂₃ one_pos).zOutput_eq_modal_sum
      (α * τ) hαT]
  simp only [pkCascadeSystem_a₁, pkCascadeSystem_a₂, pkCascadeSystem_a₃,
    pkCascadeSystem_g₁, pkCascadeSystem_g₂, mul_one, one_pow]
  have hτ₁ : -(v₁ * α) * τ = -v₁ * (α * τ) := by ring
  have hτ₂ : -(v₂ * α) * τ = -v₂ * (α * τ) := by ring
  have hτ₃ : -(v₃ * α) * τ = -v₃ * (α * τ) := by ring
  have hT₁ : -(v₁ * α) * T = -v₁ * (α * T) := by ring
  have hT₂ : -(v₂ * α) * T = -v₂ * (α * T) := by ring
  have hT₃ : -(v₃ * α) * T = -v₃ * (α * T) := by ring
  rw [hτ₁, hτ₂, hτ₃, hT₁, hT₂, hT₃]
  have hα_ne : α ≠ 0 := hα.ne'
  have h1 :
      Real.exp (-v₁ * (α * τ)) /
        ((1 - Real.exp (-v₁ * (α * T))) * (v₂ * α - v₁ * α) * (v₃ * α - v₁ * α)) =
      (Real.exp (-v₁ * (α * τ)) /
        ((1 - Real.exp (-v₁ * (α * T))) * (v₂ - v₁) * (v₃ - v₁))) / α ^ 2 := by
    rw [div_div]
    congr 1
    ring
  have h2 :
      Real.exp (-v₂ * (α * τ)) /
        ((1 - Real.exp (-v₂ * (α * T))) * (v₁ * α - v₂ * α) * (v₃ * α - v₂ * α)) =
      (Real.exp (-v₂ * (α * τ)) /
        ((1 - Real.exp (-v₂ * (α * T))) * (v₁ - v₂) * (v₃ - v₂))) / α ^ 2 := by
    rw [div_div]
    congr 1
    ring
  have h3 :
      Real.exp (-v₃ * (α * τ)) /
        ((1 - Real.exp (-v₃ * (α * T))) * (v₁ * α - v₃ * α) * (v₂ * α - v₃ * α)) =
      (Real.exp (-v₃ * (α * τ)) /
        ((1 - Real.exp (-v₃ * (α * T))) * (v₁ - v₃) * (v₂ - v₃))) / α ^ 2 := by
    rw [div_div]
    congr 1
    ring
  rw [h1, h2, h3, ← add_div, ← add_div]
  have hmul : v₁ * α * (v₂ * v₃ * α ^ 2) = (α * (v₁ * (v₂ * v₃))) * α ^ 2 := by ring
  rw [hmul, mul_assoc (α * (v₁ * (v₂ * v₃))), mul_div_cancel₀ _ (pow_ne_zero 2 hα_ne), mul_assoc]

/-- The atracurium patient pharmacokinetic `CascadeSystem` model with fixed population parameters
$v_1 = 1$, $v_2 = 4$, $v_3 = 10$ ($a_1 = \alpha$, $a_2 = 4\alpha$, $a_3 = 10\alpha$,
$g_1 = \alpha$, $g_2 = 40\alpha^2$) and patient-specific parameter $\alpha > 0$
(Section 5.1, equation (13)). -/
def nmbCascadeSystem (α : ℝ) (hα : 0 < α) : CascadeSystem where
  a₁ := α
  a₂ := 4 * α
  a₃ := 10 * α
  g₁ := α
  g₂ := 40 * α ^ 2
  a₁_pos := hα
  a₂_pos := by linarith
  a₃_pos := by linarith
  a₁_ne_a₂ := by linarith
  a₁_ne_a₃ := by linarith
  a₂_ne_a₃ := by linarith
  g₁_pos := hα
  g₂_pos := mul_pos (by norm_num) (sq_pos_of_pos hα)

@[simp, grind =]
theorem nmbCascadeSystem_a₁ (α : ℝ) (hα : 0 < α) : (nmbCascadeSystem α hα).a₁ = α := by rfl

@[simp, grind =]
theorem nmbCascadeSystem_a₂ (α : ℝ) (hα : 0 < α) : (nmbCascadeSystem α hα).a₂ = 4 * α := by rfl

@[simp, grind =]
theorem nmbCascadeSystem_a₃ (α : ℝ) (hα : 0 < α) : (nmbCascadeSystem α hα).a₃ = 10 * α := by rfl

@[simp, grind =]
theorem nmbCascadeSystem_g₁ (α : ℝ) (hα : 0 < α) : (nmbCascadeSystem α hα).g₁ = α := by rfl

@[simp, grind =]
theorem nmbCascadeSystem_g₂ (α : ℝ) (hα : 0 < α) :
    (nmbCascadeSystem α hα).g₂ = 40 * α ^ 2 := by rfl

/-- `nmbCascadeSystem` is the specialization of `pkCascadeSystem` to the population constants
$v_1 = 1$, $v_2 = 4$, $v_3 = 10$. -/
theorem nmbCascadeSystem_eq_pkCascadeSystem (α : ℝ) (hα : 0 < α) :
    nmbCascadeSystem α hα =
      pkCascadeSystem nmbV1 nmbV2 nmbV3 α nmbV1_pos nmbV2_pos nmbV3_pos
        nmbV1_lt_nmbV2.ne (nmbV1_lt_nmbV2.trans nmbV2_lt_nmbV3).ne nmbV2_lt_nmbV3.ne hα := by
  ext <;>
    simp only [nmbCascadeSystem_a₁, nmbCascadeSystem_a₂, nmbCascadeSystem_a₃,
      nmbCascadeSystem_g₁, nmbCascadeSystem_g₂, pkCascadeSystem_a₁, pkCascadeSystem_a₂,
      pkCascadeSystem_a₃, pkCascadeSystem_g₁, pkCascadeSystem_g₂, nmbV1_def, nmbV2_def,
      nmbV3_def] <;>
    ring

/-- Time-rescaling homogeneity of the atracurium pharmacokinetic model `nmbCascadeSystem` relative
to the unit-$\alpha$ model:
$$(nmbCascadeSystem\;\alpha).zOutput\;\tau\;T =
  \alpha \cdot (nmbCascadeSystem\;1).zOutput\;(\alpha \tau)\;(\alpha T).$$ -/
theorem nmbCascadeSystem_zOutput (α : ℝ) (hα : 0 < α) (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    (nmbCascadeSystem α hα).zOutput τ T =
      α * (nmbCascadeSystem 1 one_pos).zOutput (α * τ) (α * T) := by
  rw [nmbCascadeSystem_eq_pkCascadeSystem α hα, nmbCascadeSystem_eq_pkCascadeSystem 1 one_pos]
  exact pkCascadeSystem_zOutput nmbV1 nmbV2 nmbV3 α nmbV1_pos nmbV2_pos nmbV3_pos
    nmbV1_lt_nmbV2.ne (nmbV1_lt_nmbV2.trans nmbV2_lt_nmbV3).ne nmbV2_lt_nmbV3.ne hα τ hT

/-! ### Pharmacodynamic Hill Function $\varphi(\bar{y})$ and Inverse $\varphi^{-1}(y)$ -/

/-- The pharmacodynamic Hill function of order $\gamma$:
$$\varphi(\bar{y}) = \frac{100 \, C_{50}^\gamma}{C_{50}^\gamma + \bar{y}^\gamma}$$
mapping serum drug concentration $\bar{y}$ to percentage neuromuscular response $y \in (0, 100]$
(equation (14)). -/
def hillFunction (C₅₀ γ yBar : ℝ) : ℝ :=
  100 * C₅₀ ^ γ / (C₅₀ ^ γ + yBar ^ γ)

theorem hillFunction_def (C₅₀ γ yBar : ℝ) :
    hillFunction C₅₀ γ yBar = 100 * C₅₀ ^ γ / (C₅₀ ^ γ + yBar ^ γ) := by rfl

@[grind =]
theorem hillFunction_apply (C₅₀ γ yBar : ℝ) :
    hillFunction C₅₀ γ yBar = 100 * C₅₀ ^ γ / (C₅₀ ^ γ + yBar ^ γ) := by rfl

/-- Specialization of the Hill function to the atracurium half-maximal concentration
$C_{50} = 3.2425\;\mu\mathrm{g}\,\mathrm{ml}^{-1}$. -/
def nmbHill (γ yBar : ℝ) : ℝ :=
  hillFunction nmbC50 γ yBar

theorem nmbHill_def (γ yBar : ℝ) : nmbHill γ yBar = hillFunction nmbC50 γ yBar := by rfl

@[simp, grind =]
theorem nmbHill_apply (γ yBar : ℝ) : nmbHill γ yBar = hillFunction nmbC50 γ yBar := by rfl

/-- The inverse pharmacodynamic Hill function:
$$\varphi^{-1}(y) = C_{50} \left(\frac{100 - y}{y}\right)^{1/\gamma}$$
mapping target neuromuscular blockade effect $y \in (0, 100)$ to the corresponding serum drug
concentration $\bar{y}$ (Section 5.2, Step 2). -/
def invHillFunction (C₅₀ γ y : ℝ) : ℝ :=
  C₅₀ * ((100 - y) / y) ^ (1 / γ)

theorem invHillFunction_def (C₅₀ γ y : ℝ) :
    invHillFunction C₅₀ γ y = C₅₀ * ((100 - y) / y) ^ (1 / γ) := by rfl

@[grind =]
theorem invHillFunction_apply (C₅₀ γ y : ℝ) :
    invHillFunction C₅₀ γ y = C₅₀ * ((100 - y) / y) ^ (1 / γ) := by rfl

/-- Specialization of the inverse Hill function to the atracurium half-maximal concentration
$C_{50} = 3.2425\;\mu\mathrm{g}\,\mathrm{ml}^{-1}$. -/
def nmbInvHill (γ y : ℝ) : ℝ :=
  invHillFunction nmbC50 γ y

theorem nmbInvHill_def (γ y : ℝ) : nmbInvHill γ y = invHillFunction nmbC50 γ y := by rfl

@[simp, grind =]
theorem nmbInvHill_apply (γ y : ℝ) : nmbInvHill γ y = invHillFunction nmbC50 γ y := by rfl

/-- When there is no drug in the bloodstream ($\bar{y} = 0$), the Hill function attains its
maximal level $\varphi(0) = 100$ ($100\%$ ToF response, Section 5.1, line 255). -/
@[simp, grind =]
theorem hillFunction_zero {C₅₀ γ : ℝ} (hC : 0 < C₅₀) (hγ : 0 < γ) :
    hillFunction C₅₀ γ 0 = 100 := by
  rw [hillFunction_def, Real.zero_rpow hγ.ne', add_zero,
    mul_div_cancel_right₀ 100 (Real.rpow_pos_of_pos hC γ).ne']

/-- At the half-maximal concentration $\bar{y} = C_{50}$, the Hill function yields $50\%$ of the
maximum effect: $\varphi(C_{50}) = 50$ (Section 5.1, line 254). -/
@[simp, grind =]
theorem hillFunction_self {C₅₀ : ℝ} (hC : 0 < C₅₀) (γ : ℝ) :
    hillFunction C₅₀ γ C₅₀ = 50 := by
  rw [hillFunction_def]
  have hpos : (C₅₀ ^ γ : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hC γ).ne'
  have hden : C₅₀ ^ γ + C₅₀ ^ γ = 2 * C₅₀ ^ γ := by ring
  rw [hden, mul_div_mul_right 100 2 hpos]
  norm_num

/-- For $\bar{y} \ge 0$ and $C_{50} > 0$, the Hill function output is strictly positive:
$\varphi(\bar{y}) > 0$. -/
theorem hillFunction_pos {C₅₀ γ yBar : ℝ} (hC : 0 < C₅₀) (hy : 0 ≤ yBar) :
    0 < hillFunction C₅₀ γ yBar := by
  rw [hillFunction_def]
  have hCγ : 0 < C₅₀ ^ γ := Real.rpow_pos_of_pos hC γ
  have hyγ : 0 ≤ yBar ^ γ := Real.rpow_nonneg hy γ
  exact div_pos (by linarith) (by linarith)

/-- For $\bar{y} \ge 0$ and $C_{50} > 0$, the Hill function output does not exceed the baseline
level $100$: $\varphi(\bar{y}) \le 100$. -/
theorem hillFunction_le_hundred {C₅₀ γ yBar : ℝ} (hC : 0 < C₅₀) (hy : 0 ≤ yBar) :
    hillFunction C₅₀ γ yBar ≤ 100 := by
  rw [hillFunction_def]
  have hCγ : 0 < C₅₀ ^ γ := Real.rpow_pos_of_pos hC γ
  have hyγ : 0 ≤ yBar ^ γ := Real.rpow_nonneg hy γ
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- For $\bar{y} > 0$ and $C_{50} > 0$, the Hill function output is strictly below $100$:
$\varphi(\bar{y}) < 100$. -/
theorem hillFunction_lt_hundred {C₅₀ γ yBar : ℝ} (hC : 0 < C₅₀) (hy : 0 < yBar) :
    hillFunction C₅₀ γ yBar < 100 := by
  rw [hillFunction_def]
  have hCγ : 0 < C₅₀ ^ γ := Real.rpow_pos_of_pos hC γ
  have hyγ : 0 < yBar ^ γ := Real.rpow_pos_of_pos hy γ
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- For $\bar{y} > 0$ and $C_{50} > 0$, $\varphi(\bar{y}) \in (0, 100)$. -/
theorem hillFunction_mem_Ioo {C₅₀ γ yBar : ℝ} (hC : 0 < C₅₀) (hy : 0 < yBar) :
    hillFunction C₅₀ γ yBar ∈ Set.Ioo 0 100 :=
  ⟨hillFunction_pos hC hy.le, hillFunction_lt_hundred hC hy⟩

/-- The pharmacodynamic Hill function $\varphi(\bar{y})$ is strictly decreasing on $[0, \infty)$
for $C_{50} > 0$ and $\gamma > 0$. -/
theorem strictAntiOn_hillFunction {C₅₀ γ : ℝ} (hC : 0 < C₅₀) (hγ : 0 < γ) :
    StrictAntiOn (hillFunction C₅₀ γ) (Set.Ici 0) := by
  intro y₁ hy₁ y₂ _ hy₁₂
  rw [hillFunction_def, hillFunction_def]
  have hCγ : 0 < C₅₀ ^ γ := Real.rpow_pos_of_pos hC γ
  have hy₁γ : 0 ≤ y₁ ^ γ := Real.rpow_nonneg hy₁ γ
  have hlt : y₁ ^ γ < y₂ ^ γ := Real.rpow_lt_rpow hy₁ hy₁₂ hγ
  exact div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)

/-- For $y \in (0, 100)$ and $C_{50} > 0$, the inverse Hill function value is strictly positive:
$\varphi^{-1}(y) > 0$. -/
theorem invHillFunction_pos {C₅₀ γ y : ℝ} (hC : 0 < C₅₀) (hy₀ : 0 < y) (hy₁₀₀ : y < 100) :
    0 < invHillFunction C₅₀ γ y := by
  rw [invHillFunction_def]
  have hratio : 0 < (100 - y) / y := div_pos (sub_pos.mpr hy₁₀₀) hy₀
  exact mul_pos hC (Real.rpow_pos_of_pos hratio (1 / γ))

/-- At $y = 100$, the inverse Hill function vanishes: $\varphi^{-1}(100) = 0$ for $\gamma > 0$. -/
@[simp, grind =]
theorem invHillFunction_hundred {C₅₀ γ : ℝ} (hγ : 0 < γ) :
    invHillFunction C₅₀ γ 100 = 0 := by
  rw [invHillFunction_def, sub_self, zero_div, Real.zero_rpow (one_div_ne_zero hγ.ne'), mul_zero]

/-- At $y = 50$, the inverse Hill function equals the half-maximal concentration:
$\varphi^{-1}(50) = C_{50}$. -/
@[simp, grind =]
theorem invHillFunction_fifty (C₅₀ γ : ℝ) :
    invHillFunction C₅₀ γ 50 = C₅₀ := by
  rw [invHillFunction_def]
  have hratio : (100 - (50 : ℝ)) / 50 = 1 := by norm_num
  rw [hratio, Real.one_rpow, mul_one]

/-- The inverse Hill function $\varphi^{-1}(y)$ is strictly decreasing on $(0, 100)$ for
$C_{50} > 0$ and $\gamma > 0$. -/
theorem strictAntiOn_invHillFunction {C₅₀ γ : ℝ} (hC : 0 < C₅₀) (hγ : 0 < γ) :
    StrictAntiOn (invHillFunction C₅₀ γ) (Set.Ioo 0 100) := by
  intro y₁ hy₁ y₂ hy₂ hy₁₂
  rw [invHillFunction_def, invHillFunction_def]
  have hr₂_pos : 0 < (100 - y₂) / y₂ := div_pos (sub_pos.mpr hy₂.2) hy₂.1
  have hr_lt : (100 - y₂) / y₂ < (100 - y₁) / y₁ := by
    rw [div_lt_div_iff₀ hy₂.1 hy₁.1]
    nlinarith
  have hpow : ((100 - y₂) / y₂) ^ (1 / γ) < ((100 - y₁) / y₁) ^ (1 / γ) :=
    Real.rpow_lt_rpow hr₂_pos.le hr_lt (one_div_pos.mpr hγ)
  exact mul_lt_mul_of_pos_left hpow hC

/-- Right-inverse identity $\varphi(\varphi^{-1}(y)) = y$ for $C_{50} > 0$, $\gamma > 0$, and
$y \in (0, 100)$. -/
theorem hillFunction_invHillFunction {C₅₀ γ y : ℝ}
    (hC : 0 < C₅₀) (hγ : 0 < γ) (hy₀ : 0 < y) (hy₁₀₀ : y < 100) :
    hillFunction C₅₀ γ (invHillFunction C₅₀ γ y) = y := by
  rw [hillFunction_def, invHillFunction_def]
  have hr : 0 < (100 - y) / y := div_pos (sub_pos.mpr hy₁₀₀) hy₀
  have hpow : (C₅₀ * ((100 - y) / y) ^ (1 / γ)) ^ γ = C₅₀ ^ γ * ((100 - y) / y) := by
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le,
      one_div_mul_cancel hγ.ne', Real.rpow_one]
  rw [hpow]
  have hCγ : C₅₀ ^ γ ≠ 0 := (Real.rpow_pos_of_pos hC γ).ne'
  have hy_ne : y ≠ 0 := hy₀.ne'
  field_simp
  ring

/-- Left-inverse identity $\varphi^{-1}(\varphi(\bar{y})) = \bar{y}$ for $C_{50} > 0$, $\gamma > 0$,
and $\bar{y} > 0$. -/
theorem invHillFunction_hillFunction {C₅₀ γ yBar : ℝ}
    (hC : 0 < C₅₀) (hγ : 0 < γ) (hy : 0 < yBar) :
    invHillFunction C₅₀ γ (hillFunction C₅₀ γ yBar) = yBar := by
  rw [invHillFunction_def, hillFunction_def]
  have hCγ_pos : 0 < C₅₀ ^ γ := Real.rpow_pos_of_pos hC γ
  have hyγ_pos : 0 < yBar ^ γ := Real.rpow_pos_of_pos hy γ
  have hden_ne : C₅₀ ^ γ + yBar ^ γ ≠ 0 := (add_pos hCγ_pos hyγ_pos).ne'
  have hCγ_ne : C₅₀ ^ γ ≠ 0 := hCγ_pos.ne'
  have hquot :
      (100 - 100 * C₅₀ ^ γ / (C₅₀ ^ γ + yBar ^ γ)) /
        (100 * C₅₀ ^ γ / (C₅₀ ^ γ + yBar ^ γ)) = (yBar / C₅₀) ^ γ := by
    rw [Real.div_rpow hy.le hC.le]
    field_simp
    ring
  rw [hquot, ← Real.rpow_mul (div_pos hy hC).le, mul_one_div_cancel hγ.ne', Real.rpow_one,
    mul_div_cancel₀ yBar hC.ne']

/-- Left-inverse identity $\varphi^{-1}(\varphi(\bar{y})) = \bar{y}$ on $[0, \infty)$ for
$C_{50} > 0$ and $\gamma > 0$. -/
theorem invHillFunction_hillFunction_of_nonneg {C₅₀ γ yBar : ℝ}
    (hC : 0 < C₅₀) (hγ : 0 < γ) (hy : 0 ≤ yBar) :
    invHillFunction C₅₀ γ (hillFunction C₅₀ γ yBar) = yBar := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · rw [hillFunction_zero hC hγ, invHillFunction_hundred hγ]
  · exact invHillFunction_hillFunction hC hγ hy_pos

/-! ### Step 2 Corridor Inversion and Low-$\gamma$ Design Ratio Asymptotics -/

/-- Step 2 concentration corridor ordering: for $0 < y_{\min}^* < y_{\max}^* < 100$, the inverted
concentration bounds $\bar{y}_{\min}^* = \varphi^{-1}(y_{\max}^*)$ and
$\bar{y}_{\max}^* = \varphi^{-1}(y_{\min}^*)$ satisfy $0 < \bar{y}_{\min}^* < \bar{y}_{\max}^*$. -/
theorem invHillFunction_lt_invHillFunction {C₅₀ γ yMinStar yMaxStar : ℝ}
    (hC : 0 < C₅₀) (hγ : 0 < γ)
    (hyMin : 0 < yMinStar) (hMinMax : yMinStar < yMaxStar) (hyMax : yMaxStar < 100) :
    invHillFunction C₅₀ γ yMaxStar < invHillFunction C₅₀ γ yMinStar :=
  strictAntiOn_invHillFunction hC hγ
    ⟨hyMin, hMinMax.trans hyMax⟩ ⟨hyMin.trans hMinMax, hyMax⟩ hMinMax

/-- Step 2 corridor inversion equivalence (Section 5.2, lines 272–277): for $C_{50} > 0$,
$\gamma > 0$, target output corridor $0 < y_{\min}^* < y_{\max}^* < 100$, and nonnegative serum
concentration $\bar{y} \ge 0$, the output $\varphi(\bar{y})$ lies in $[y_{\min}^*, y_{\max}^*]$
if and only if $\bar{y}$ lies in the inverted concentration corridor
$[\varphi^{-1}(y_{\max}^*), \varphi^{-1}(y_{\min}^*)]$. -/
theorem mem_Icc_invHillFunction_iff_hillFunction_mem_Icc
    {C₅₀ γ yMinStar yMaxStar yBar : ℝ}
    (hC : 0 < C₅₀) (hγ : 0 < γ)
    (hyMin : 0 < yMinStar) (hMinMax : yMinStar < yMaxStar) (hyMax : yMaxStar < 100)
    (hyBar : 0 ≤ yBar) :
    yBar ∈ Set.Icc (invHillFunction C₅₀ γ yMaxStar) (invHillFunction C₅₀ γ yMinStar) ↔
      hillFunction C₅₀ γ yBar ∈ Set.Icc yMinStar yMaxStar := by
  have hanti := strictAntiOn_hillFunction hC hγ
  have hbarMin_nonneg : 0 ≤ invHillFunction C₅₀ γ yMaxStar :=
    (invHillFunction_pos hC (hyMin.trans hMinMax) hyMax).le
  have hbarMax_nonneg : 0 ≤ invHillFunction C₅₀ γ yMinStar :=
    (invHillFunction_pos hC hyMin (hMinMax.trans hyMax)).le
  have h1 : invHillFunction C₅₀ γ yMaxStar ≤ yBar ↔
      hillFunction C₅₀ γ yBar ≤ yMaxStar := by
    have hle := (hanti.le_iff_ge hyBar hbarMin_nonneg).symm
    rwa [hillFunction_invHillFunction hC hγ (hyMin.trans hMinMax) hyMax] at hle
  have h2 : yBar ≤ invHillFunction C₅₀ γ yMinStar ↔
      yMinStar ≤ hillFunction C₅₀ γ yBar := by
    have hle := (hanti.le_iff_ge hbarMax_nonneg hyBar).symm
    rwa [hillFunction_invHillFunction hC hγ hyMin (hMinMax.trans hyMax)] at hle
  simp only [Set.mem_Icc, h1, h2, and_comm]

/-- Explicit $C_{50}$-independent formula for the Step 3 converted concentration design ratio
$\frac{\bar{y}_{\max}^*}{\bar{y}_{\max}^* - \bar{y}_{\min}^*}$ where
$\bar{y}_{\min}^* = \varphi^{-1}(y_{\max}^*)$ and $\bar{y}_{\max}^* = \varphi^{-1}(y_{\min}^*)$:
$$\frac{\bar{y}_{\max}^*}{\bar{y}_{\max}^* - \bar{y}_{\min}^*} =
  \left(1 - \left(\frac{(100 - y_{\max}^*) / y_{\max}^*}{(100 - y_{\min}^*) / y_{\min}^*}
  \right)^{1/\gamma}\right)^{-1}.$$ -/
theorem invHillFunction_design_ratio {C₅₀ γ yMinStar yMaxStar : ℝ}
    (hC : 0 < C₅₀)
    (hyMin : 0 < yMinStar) (hMinMax : yMinStar < yMaxStar) (hyMax : yMaxStar < 100) :
    invHillFunction C₅₀ γ yMinStar /
        (invHillFunction C₅₀ γ yMinStar - invHillFunction C₅₀ γ yMaxStar) =
      (1 - (((100 - yMaxStar) / yMaxStar) / ((100 - yMinStar) / yMinStar)) ^ (1 / γ))⁻¹ := by
  rw [invHillFunction_def, invHillFunction_def]
  have hrMin : 0 < (100 - yMinStar) / yMinStar :=
    div_pos (sub_pos.mpr (hMinMax.trans hyMax)) hyMin
  have hrMax : 0 < (100 - yMaxStar) / yMaxStar :=
    div_pos (sub_pos.mpr hyMax) (hyMin.trans hMinMax)
  rw [Real.div_rpow hrMax.le hrMin.le]
  have hC_ne : C₅₀ ≠ 0 := hC.ne'
  have hrMin_pow_ne : ((100 - yMinStar) / yMinStar) ^ (1 / γ) ≠ 0 :=
    (Real.rpow_pos_of_pos hrMin (1 / γ)).ne'
  field_simp

/-- For $C_{50} > 0$, $\gamma > 0$, and $0 < y_{\min}^* < y_{\max}^* < 100$, the converted
concentration design ratio $\frac{\bar{y}_{\max}^*}{\bar{y}_{\max}^* - \bar{y}_{\min}^*}$ is
strictly greater than $1$ (ensuring solvability of the Step 3 design equation by Theorem 3). -/
theorem one_lt_invHillFunction_design_ratio {C₅₀ γ yMinStar yMaxStar : ℝ}
    (hC : 0 < C₅₀) (hγ : 0 < γ)
    (hyMin : 0 < yMinStar) (hMinMax : yMinStar < yMaxStar) (hyMax : yMaxStar < 100) :
    1 < invHillFunction C₅₀ γ yMinStar /
        (invHillFunction C₅₀ γ yMinStar - invHillFunction C₅₀ γ yMaxStar) := by
  have hmin_pos : 0 < invHillFunction C₅₀ γ yMaxStar :=
    invHillFunction_pos hC (hyMin.trans hMinMax) hyMax
  have hlt : invHillFunction C₅₀ γ yMaxStar < invHillFunction C₅₀ γ yMinStar :=
    invHillFunction_lt_invHillFunction hC hγ hyMin hMinMax hyMax
  rw [one_lt_div (sub_pos.mpr hlt)]
  linarith

/-- As the Hill slope exponent $\gamma \to 0^+$, the converted concentration design ratio
$\frac{\bar{y}_{\max}^*}{\bar{y}_{\max}^* - \bar{y}_{\min}^*}$ converges to $1$ independently of
$C_{50}$ and $\alpha$ (explaining Section 5.2, line 288: because $\lim_{T \to \infty} \Psi(T) = 1$,
low values of $\gamma$ force the required inter-dosing period $T^*$ to diverge regardless of
$\alpha$). -/
theorem tendsto_invHillFunction_design_ratio {C₅₀ yMinStar yMaxStar : ℝ}
    (hC : 0 < C₅₀)
    (hyMin : 0 < yMinStar) (hMinMax : yMinStar < yMaxStar) (hyMax : yMaxStar < 100) :
    Tendsto
      (fun γ ↦ invHillFunction C₅₀ γ yMinStar /
        (invHillFunction C₅₀ γ yMinStar - invHillFunction C₅₀ γ yMaxStar))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  let q : ℝ := ((100 - yMaxStar) / yMaxStar) / ((100 - yMinStar) / yMinStar)
  have hrMin : 0 < (100 - yMinStar) / yMinStar :=
    div_pos (sub_pos.mpr (hMinMax.trans hyMax)) hyMin
  have hrMax : 0 < (100 - yMaxStar) / yMaxStar :=
    div_pos (sub_pos.mpr hyMax) (hyMin.trans hMinMax)
  have hr_lt : (100 - yMaxStar) / yMaxStar < (100 - yMinStar) / yMinStar := by
    rw [div_lt_div_iff₀ (hyMin.trans hMinMax) hyMin]
    nlinarith
  have hq_nonneg : 0 ≤ q := (div_pos hrMax hrMin).le
  have hq_lt_one : q < 1 := (div_lt_one hrMin).mpr hr_lt
  have hfun :
      (fun γ ↦ invHillFunction C₅₀ γ yMinStar /
        (invHillFunction C₅₀ γ yMinStar - invHillFunction C₅₀ γ yMaxStar)) =
      (fun γ ↦ (1 - q ^ (1 / γ))⁻¹) := by
    ext γ
    exact invHillFunction_design_ratio hC hyMin hMinMax hyMax
  rw [hfun]
  have hinv : Tendsto (fun γ : ℝ ↦ 1 / γ) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hpow : Tendsto (fun γ : ℝ ↦ q ^ (1 / γ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (tendsto_rpow_atTop_of_base_lt_one q (by linarith) hq_lt_one).comp hinv
  have hsub : Tendsto (fun γ : ℝ ↦ 1 - q ^ (1 / γ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using tendsto_const_nhds.sub hpow
  simpa using hsub.inv₀ one_ne_zero

/-! ### Atracurium Cohort Specialization (`nmbHill`, `nmbInvHill`, Clinical Corridor) -/

/-- Baseline $100\%$ ToF response for the atracurium Hill function at zero drug concentration. -/
theorem nmbHill_zero {γ : ℝ} (hγ : 0 < γ) : nmbHill γ 0 = 100 :=
  hillFunction_zero nmbC50_pos hγ

/-- Half-maximal $50\%$ ToF response for the atracurium Hill function at $\bar{y} = C_{50}$. -/
theorem nmbHill_self (γ : ℝ) : nmbHill γ nmbC50 = 50 :=
  hillFunction_self nmbC50_pos γ

/-- Strict anti-monotonicity of the atracurium Hill function on $[0, \infty)$ for $\gamma > 0$. -/
theorem strictAntiOn_nmbHill {γ : ℝ} (hγ : 0 < γ) :
    StrictAntiOn (nmbHill γ) (Set.Ici 0) :=
  strictAntiOn_hillFunction nmbC50_pos hγ

/-- Strict anti-monotonicity of the inverse atracurium Hill function on $(0, 100)$ for
$\gamma > 0$. -/
theorem strictAntiOn_nmbInvHill {γ : ℝ} (hγ : 0 < γ) :
    StrictAntiOn (nmbInvHill γ) (Set.Ioo 0 100) :=
  strictAntiOn_invHillFunction nmbC50_pos hγ

/-- Right-inverse identity $\varphi(\varphi^{-1}(y)) = y$ for the atracurium PD model on
$(0, 100)$. -/
theorem nmbHill_nmbInvHill {γ y : ℝ} (hγ : 0 < γ) (hy₀ : 0 < y) (hy₁₀₀ : y < 100) :
    nmbHill γ (nmbInvHill γ y) = y :=
  hillFunction_invHillFunction nmbC50_pos hγ hy₀ hy₁₀₀

/-- Left-inverse identity $\varphi^{-1}(\varphi(\bar{y})) = \bar{y}$ for the atracurium PD model on
$(0, \infty)$. -/
theorem nmbInvHill_nmbHill {γ yBar : ℝ} (hγ : 0 < γ) (hy : 0 < yBar) :
    nmbInvHill γ (nmbHill γ yBar) = yBar :=
  invHillFunction_hillFunction nmbC50_pos hγ hy

/-- Equivalence between the recommended clinical ToF corridor $[2, 10]$ and the inverted
atracurium serum concentration corridor
$[\varphi^{-1}(10), \varphi^{-1}(2)]$ for $\gamma > 0$ and $\bar{y} \ge 0$
(Section 5.2, Steps 1–2). -/
theorem mem_Icc_nmbInvHill_clinical_iff {γ yBar : ℝ} (hγ : 0 < γ) (hyBar : 0 ≤ yBar) :
    yBar ∈ Set.Icc (nmbInvHill γ clinicalYMax) (nmbInvHill γ clinicalYMin) ↔
      nmbHill γ yBar ∈ Set.Icc clinicalYMin clinicalYMax :=
  mem_Icc_invHillFunction_iff_hillFunction_mem_Icc nmbC50_pos hγ
    clinicalYMin_pos clinicalYMin_lt_clinicalYMax clinicalYMax_lt_hundred hyBar

/-- For the recommended clinical corridor $[y_{\min}^*, y_{\max}^*] = [2, 10]$, the converted
concentration design ratio $\frac{\bar{y}_{\max}^*}{\bar{y}_{\max}^* - \bar{y}_{\min}^*}$ equals
$(1 - (9 / 49)^{1/\gamma})^{-1}$. -/
theorem nmbInvHill_clinical_design_ratio (γ : ℝ) :
    nmbInvHill γ clinicalYMin / (nmbInvHill γ clinicalYMin - nmbInvHill γ clinicalYMax) =
      (1 - (9 / 49 : ℝ) ^ (1 / γ))⁻¹ := by
  rw [nmbInvHill_def, nmbInvHill_def,
    invHillFunction_design_ratio nmbC50_pos clinicalYMin_pos clinicalYMin_lt_clinicalYMax
      clinicalYMax_lt_hundred]
  norm_num [clinicalYMin, clinicalYMax]

end Papers.arxiv_2601_12210

end
