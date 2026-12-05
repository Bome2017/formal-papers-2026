module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vo Phi Son, Van-Dinh Nguyen,
Nhan Thanh Nguyen, Tuan-Vu Truong, and Symeon Shatzinotas (S. Chatzinotas),
"Performance Analysis and Sensing-Aware Resource Allocation for Full-Duplex
Massive MIMO ISCC Networks", arXiv:2610.10598 (v1),
https://arxiv.org/abs/2610.10598. Original paper copyright (c) 2026 the
author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2610_10598/README.md.
-/

public import Papers.arxiv_2610_10598.SystemModel
public import Mathlib.Analysis.Convex.Function

/-!
# Computational Latency, Energy Model, and SCA Surrogates for Full-Duplex ISCC

Formalizes Section IV-A (latency and energy model), Section IV-B (slack reformulation, four SCA
surrogates with tightness, global majorization/minorization, `ConcaveOn`/`ConvexOn` proofs, and
affine CRLB equivalence), and the Section IV-C rotated second-order cone (SOC) cubic reformulation
from Vo Phi Son, Van-Dinh Nguyen, Nhan Thanh Nguyen, Tuan-Vu Truong, and Symeon Shatzinotas
(S. Chatzinotas), *Performance Analysis and Sensing-Aware Resource Allocation for Full-Duplex
Massive MIMO ISCC Networks* (`main_1stSubmission.tex`,
`arXiv:2610.10598v1`).

## Source correspondence (`namespace Papers.arxiv_2610_10598`)

- **Section IV-A** (`\label{subsec_Problem_main}`, lines 283–308):
  `uplinkOffloadTime` (`\label{t_up_origin}`, line 286), `edgeComputeTime` (line 290),
  `localComputeTime` (line 294), `e2eLatency` (`\label{eq:total_latency}`, line 298),
  `avgE2eLatency` (`\label{eq:Maina}`, line 312), `localComputeEnergy`, `uplinkOffloadEnergy`,
  `totalMecEnergy` (lines 303–307).
- **Section IV-B** (`\label{subsection_proposed_solution}`, lines 325–416):
  `relaxedE2eLatency`, `relaxedMecEnergy`;
  `scaLogLowerBound`, `concaveOn_scaLogLowerBound`, `scaRateLowerBound`,
  `concaveOn_scaRateLowerBound`, `scaMecUplinkRate`, `scaCommUplinkRate`;
  `scaBilinearUpperBound`, `convexOn_scaBilinearUpperBound`,
  `scaUplinkOffloadTime`, `scaFracUpperBound`, `convexOn_scaFracUpperBound`, `scaEdgeComputeTime`,
  `scaE2eLatency`, `scaTrilinearUpperBound`, `convexOn_scaTrilinearUpperBound`, `scaMecEnergy`;
  `affineSensingLhs`,
  `alignedCrlbTheta_le_iff_affineSensingLhs_nonpos`,
  `alignedCrlbPhi_le_iff_affineSensingLhs_nonpos` (`\label{eq:SCA_CRLB}`, lines 407–416).
- **Section IV-C** (`\label{subsec_complexity_analysis}`, line 444):
  `cubic_le_iff_exists_soc` (rotated SOC reformulation of cubic epigraph inequalities).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_10598

open scoped BigOperators

/-! ### Elementary Algebraic and Convexity Helpers -/

private theorem one_div_le_of_one_div_le {ϱ R : ℝ} (hϱ : 0 < ϱ) (hR : 1 / ϱ ≤ R) : 1 / R ≤ ϱ := by
  have h1 := one_div_le_one_div_of_le (one_div_pos.mpr hϱ) hR
  rwa [one_div_one_div] at h1

private theorem inv_convex_step {a b u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hu : 0 < u) (hv : 0 < v) :
    1 / (a * u + b * v) ≤ a * (1 / u) + b * (1 / v) := by
  have huv : 0 < a * u + b * v := by
    rcases ha.eq_or_lt with rfl | ha'
    · rw [show b = 1 by linarith]; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hu) (mul_nonneg hb hv.le)
  have hdiff : a * (1 / u) + b * (1 / v) - 1 / (a * u + b * v) =
      a * b * (u - v) ^ 2 / (u * v * (a * u + b * v)) := by
    have := ne_of_gt hu; have := ne_of_gt hv; have := ne_of_gt huv
    field_simp; rw [show b = 1 - a by linarith]; ring
  have : 0 ≤ a * b * (u - v) ^ 2 / (u * v * (a * u + b * v)) := by positivity
  linarith

private theorem sq_convex_step {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
  have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    rw [show b = 1 - a by linarith]; ring
  have : 0 ≤ a * b * (u - v) ^ 2 := by positivity
  linarith

private theorem cube_convex_step {a b u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (a * u + b * v) ^ 3 ≤ a * u ^ 3 + b * v ^ 3 := by
  have hdiff : a * u ^ 3 + b * v ^ 3 - (a * u + b * v) ^ 3 =
      a * b * (u - v) ^ 2 * ((1 + a) * u + (1 + b) * v) := by
    rw [show b = 1 - a by linarith]; ring
  have : 0 ≤ a * b * (u - v) ^ 2 * ((1 + a) * u + (1 + b) * v) := by positivity
  linarith

/-! ### Section IV-A: Computational Latency and Energy Model -/

/-- Uplink transmission time $t_k^{\mathtt{up}} = \varphi_k D_k / R_k^{\mathtt{cp}}$. -/
noncomputable def uplinkOffloadTime (φ_k D_k R_k : ℝ) : ℝ := φ_k * D_k / R_k
theorem uplinkOffloadTime_def (φ_k D_k R_k : ℝ) :
    uplinkOffloadTime φ_k D_k R_k = φ_k * D_k / R_k := by rfl
theorem uplinkOffloadTime_nonneg {φ_k D_k R_k : ℝ}
    (hφ : 0 ≤ φ_k) (hD : 0 ≤ D_k) (hR : 0 ≤ R_k) : 0 ≤ uplinkOffloadTime φ_k D_k R_k := by
  rw [uplinkOffloadTime_def]; exact div_nonneg (mul_nonneg hφ hD) hR

/-- Edge server execution time $t_k^{\mathtt{es}} = \varphi_k C_k / f_k$. -/
noncomputable def edgeComputeTime (φ_k C_k f_k : ℝ) : ℝ := φ_k * C_k / f_k
theorem edgeComputeTime_def (φ_k C_k f_k : ℝ) :
    edgeComputeTime φ_k C_k f_k = φ_k * C_k / f_k := by rfl
theorem edgeComputeTime_nonneg {φ_k C_k f_k : ℝ}
    (hφ : 0 ≤ φ_k) (hC : 0 ≤ C_k) (hf : 0 ≤ f_k) : 0 ≤ edgeComputeTime φ_k C_k f_k := by
  rw [edgeComputeTime_def]; exact div_nonneg (mul_nonneg hφ hC) hf

/-- Local UE processing time $t_k^{\mathtt{loc}} = (1 - \varphi_k) C_k / f_k^{\mathtt{ue}}$. -/
noncomputable def localComputeTime (φ_k C_k f_ue_k : ℝ) : ℝ := (1 - φ_k) * C_k / f_ue_k
theorem localComputeTime_def (φ_k C_k f_ue_k : ℝ) :
    localComputeTime φ_k C_k f_ue_k = (1 - φ_k) * C_k / f_ue_k := by rfl
theorem localComputeTime_nonneg {φ_k C_k f_ue_k : ℝ}
    (hφ : φ_k ≤ 1) (hC : 0 ≤ C_k) (hf : 0 ≤ f_ue_k) : 0 ≤ localComputeTime φ_k C_k f_ue_k := by
  rw [localComputeTime_def]; exact div_nonneg (mul_nonneg (sub_nonneg.mpr hφ) hC) hf

/-- End-to-end task completion latency
$T_k^{\mathtt{e2e}} = \max(t_k^{\mathtt{loc}}, t_p + t_k^{\mathtt{up}} + t_k^{\mathtt{es}})$. -/
noncomputable def e2eLatency (t_p φ_k D_k C_k f_ue_k R_k f_k : ℝ) : ℝ :=
  max (localComputeTime φ_k C_k f_ue_k)
    (t_p + uplinkOffloadTime φ_k D_k R_k + edgeComputeTime φ_k C_k f_k)
theorem e2eLatency_def (t_p φ_k D_k C_k f_ue_k R_k f_k : ℝ) :
    e2eLatency t_p φ_k D_k C_k f_ue_k R_k f_k = max (localComputeTime φ_k C_k f_ue_k)
      (t_p + uplinkOffloadTime φ_k D_k R_k + edgeComputeTime φ_k C_k f_k) := by rfl
theorem e2eLatency_nonneg {t_p φ_k D_k C_k f_ue_k R_k f_k : ℝ}
    (hφ : φ_k ≤ 1) (hC : 0 ≤ C_k) (hf_ue : 0 ≤ f_ue_k) :
    0 ≤ e2eLatency t_p φ_k D_k C_k f_ue_k R_k f_k := by
  rw [e2eLatency_def]; exact le_trans (localComputeTime_nonneg hφ hC hf_ue) (le_max_left _ _)

/-- Average end-to-end latency $\frac{1}{K_{\mathtt{MEC}}} \sum_{k \in \mathcal{K}_{\mathtt{MEC}}}
T_k^{\mathtt{e2e}}$ across priority MEC users. -/
noncomputable def avgE2eLatency {K_MEC : Type*} [Fintype K_MEC] (T_e2e : K_MEC → ℝ) : ℝ :=
  (1 / (Fintype.card K_MEC : ℝ)) * ∑ k : K_MEC, T_e2e k
theorem avgE2eLatency_def {K_MEC : Type*} [Fintype K_MEC] (T_e2e : K_MEC → ℝ) :
    avgE2eLatency T_e2e = (1 / (Fintype.card K_MEC : ℝ)) * ∑ k : K_MEC, T_e2e k := by rfl
theorem avgE2eLatency_nonneg {K_MEC : Type*} [Fintype K_MEC] {T_e2e : K_MEC → ℝ}
    (hT : ∀ k, 0 ≤ T_e2e k) : 0 ≤ avgE2eLatency T_e2e := by
  rw [avgE2eLatency_def]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun k _ ↦ hT k)
theorem avgE2eLatency_mono {K_MEC : Type*} [Fintype K_MEC] {T₁ T₂ : K_MEC → ℝ}
    (h : ∀ k, T₁ k ≤ T₂ k) : avgE2eLatency T₁ ≤ avgE2eLatency T₂ := by
  rw [avgE2eLatency_def, avgE2eLatency_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ h k)
    (one_div_nonneg.mpr (Nat.cast_nonneg _))

/-- Local computation energy
$E_k^{\mathtt{loc}} = \frac{\mu_k}{2}(1 - \varphi_k) C_k (f_k^{\mathtt{ue}})^2$. -/
noncomputable def localComputeEnergy (μ_k φ_k C_k f_ue_k : ℝ) : ℝ :=
  (μ_k / 2) * (1 - φ_k) * C_k * f_ue_k ^ 2
theorem localComputeEnergy_def (μ_k φ_k C_k f_ue_k : ℝ) :
    localComputeEnergy μ_k φ_k C_k f_ue_k = (μ_k / 2) * (1 - φ_k) * C_k * f_ue_k ^ 2 := by rfl
theorem localComputeEnergy_nonneg {μ_k φ_k C_k f_ue_k : ℝ}
    (hμ : 0 ≤ μ_k) (hφ : φ_k ≤ 1) (hC : 0 ≤ C_k) :
    0 ≤ localComputeEnergy μ_k φ_k C_k f_ue_k := by
  rw [localComputeEnergy_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hμ zero_le_two) (sub_nonneg.mpr hφ)) hC)
    (sq_nonneg f_ue_k)

/-- Uplink offloading transmission energy $E_k^{\mathtt{up}} = p_k \varphi_k D_k / R_k$. -/
noncomputable def uplinkOffloadEnergy (p_k φ_k D_k R_k : ℝ) : ℝ := p_k * (φ_k * D_k / R_k)
theorem uplinkOffloadEnergy_def (p_k φ_k D_k R_k : ℝ) :
    uplinkOffloadEnergy p_k φ_k D_k R_k = p_k * (φ_k * D_k / R_k) := by rfl
theorem uplinkOffloadEnergy_eq_mul_uplinkOffloadTime (p_k φ_k D_k R_k : ℝ) :
    uplinkOffloadEnergy p_k φ_k D_k R_k = p_k * uplinkOffloadTime φ_k D_k R_k := by rfl
theorem uplinkOffloadEnergy_nonneg {p_k φ_k D_k R_k : ℝ}
    (hp : 0 ≤ p_k) (hφ : 0 ≤ φ_k) (hD : 0 ≤ D_k) (hR : 0 ≤ R_k) :
    0 ≤ uplinkOffloadEnergy p_k φ_k D_k R_k := by
  rw [uplinkOffloadEnergy_def]; exact mul_nonneg hp (div_nonneg (mul_nonneg hφ hD) hR)

/-- Total MEC user energy
$E_k = E_k^{\mathtt{loc}} + E_k^{\mathtt{up}} + \vartheta_k \tau_p T_s$. -/
noncomputable def totalMecEnergy (μ_k φ_k C_k f_ue_k p_k D_k R_k ϑ_k τ_p T_s : ℝ) : ℝ :=
  localComputeEnergy μ_k φ_k C_k f_ue_k + uplinkOffloadEnergy p_k φ_k D_k R_k + ϑ_k * τ_p * T_s
theorem totalMecEnergy_def (μ_k φ_k C_k f_ue_k p_k D_k R_k ϑ_k τ_p T_s : ℝ) :
    totalMecEnergy μ_k φ_k C_k f_ue_k p_k D_k R_k ϑ_k τ_p T_s =
      localComputeEnergy μ_k φ_k C_k f_ue_k + uplinkOffloadEnergy p_k φ_k D_k R_k +
        ϑ_k * τ_p * T_s := by rfl
theorem totalMecEnergy_nonneg {μ_k φ_k C_k f_ue_k p_k D_k R_k ϑ_k τ_p T_s : ℝ}
    (hμ : 0 ≤ μ_k) (hφ0 : 0 ≤ φ_k) (hφ1 : φ_k ≤ 1) (hC : 0 ≤ C_k) (hp : 0 ≤ p_k)
    (hD : 0 ≤ D_k) (hR : 0 ≤ R_k) (hϑ : 0 ≤ ϑ_k) (hτ : 0 ≤ τ_p) (hT : 0 ≤ T_s) :
    0 ≤ totalMecEnergy μ_k φ_k C_k f_ue_k p_k D_k R_k ϑ_k τ_p T_s := by
  rw [totalMecEnergy_def]
  exact add_nonneg (add_nonneg (localComputeEnergy_nonneg hμ hφ1 hC)
    (uplinkOffloadEnergy_nonneg hp hφ0 hD hR)) (mul_nonneg (mul_nonneg hϑ hτ) hT)

/-! ### Section IV-B: Slack Variable Reformulation -/

/-- Slack-reformulated latency
$T_k^{'\mathtt{e2e}} = \max(t_k^{\mathtt{loc}}, t_p + \varphi_k \varrho_k D_k +
\varphi_k C_k / f_k)$. -/
noncomputable def relaxedE2eLatency (t_p φ_k ϱ_k D_k C_k f_ue_k f_k : ℝ) : ℝ :=
  max (localComputeTime φ_k C_k f_ue_k) (t_p + φ_k * ϱ_k * D_k + edgeComputeTime φ_k C_k f_k)
theorem relaxedE2eLatency_def (t_p φ_k ϱ_k D_k C_k f_ue_k f_k : ℝ) :
    relaxedE2eLatency t_p φ_k ϱ_k D_k C_k f_ue_k f_k = max (localComputeTime φ_k C_k f_ue_k)
      (t_p + φ_k * ϱ_k * D_k + edgeComputeTime φ_k C_k f_k) := by rfl
/-- Under $R_k \ge 1/\varrho_k$ with $\varrho_k > 0$, `e2eLatency ≤ relaxedE2eLatency`. -/
theorem e2eLatency_le_relaxedE2eLatency {t_p φ_k ϱ_k D_k C_k f_ue_k R_k f_k : ℝ}
    (hφ : 0 ≤ φ_k) (hD : 0 ≤ D_k) (hϱ : 0 < ϱ_k) (hR : 1 / ϱ_k ≤ R_k) :
    e2eLatency t_p φ_k D_k C_k f_ue_k R_k f_k ≤
      relaxedE2eLatency t_p φ_k ϱ_k D_k C_k f_ue_k f_k := by
  rw [e2eLatency_def, relaxedE2eLatency_def, uplinkOffloadTime_def]; apply max_le_max le_rfl
  have h_up := mul_le_mul_of_nonneg_left (one_div_le_of_one_div_le hϱ hR) (mul_nonneg hφ hD)
  have h1 : φ_k * D_k / R_k = (φ_k * D_k) * (1 / R_k) := by ring
  linarith
/-- When $\varrho_k = 1 / R_k$, `relaxedE2eLatency` equals `e2eLatency`. -/
theorem relaxedE2eLatency_eq_e2eLatency_of_inv (t_p φ_k D_k C_k f_ue_k R_k f_k : ℝ) :
    relaxedE2eLatency t_p φ_k (1 / R_k) D_k C_k f_ue_k f_k =
      e2eLatency t_p φ_k D_k C_k f_ue_k R_k f_k := by
  rw [relaxedE2eLatency_def, e2eLatency_def, uplinkOffloadTime_def]; congr 1; ring

/-- Slack-reformulated total MEC user energy consumption
$\frac{\mu_k}{2}(1 - \varphi_k) C_k (f_k^{\mathtt{ue}})^2 + p_k \varphi_k \varrho_k D_k +
\vartheta_k \tau_p T_s$. -/
noncomputable def relaxedMecEnergy (μ_k φ_k C_k f_ue_k p_k ϱ_k D_k ϑ_k τ_p T_s : ℝ) : ℝ :=
  localComputeEnergy μ_k φ_k C_k f_ue_k + p_k * φ_k * ϱ_k * D_k + ϑ_k * τ_p * T_s
theorem relaxedMecEnergy_def (μ_k φ_k C_k f_ue_k p_k ϱ_k D_k ϑ_k τ_p T_s : ℝ) :
    relaxedMecEnergy μ_k φ_k C_k f_ue_k p_k ϱ_k D_k ϑ_k τ_p T_s =
      localComputeEnergy μ_k φ_k C_k f_ue_k + p_k * φ_k * ϱ_k * D_k + ϑ_k * τ_p * T_s := by rfl
/-- Under $R_k \ge 1/\varrho_k$ with $\varrho_k > 0$, `totalMecEnergy ≤ relaxedMecEnergy`. -/
theorem totalMecEnergy_le_relaxedMecEnergy {μ_k φ_k C_k f_ue_k p_k ϱ_k D_k R_k ϑ_k τ_p T_s : ℝ}
    (hp : 0 ≤ p_k) (hφ : 0 ≤ φ_k) (hD : 0 ≤ D_k) (hϱ : 0 < ϱ_k) (hR : 1 / ϱ_k ≤ R_k) :
    totalMecEnergy μ_k φ_k C_k f_ue_k p_k D_k R_k ϑ_k τ_p T_s ≤
      relaxedMecEnergy μ_k φ_k C_k f_ue_k p_k ϱ_k D_k ϑ_k τ_p T_s := by
  rw [totalMecEnergy_def, relaxedMecEnergy_def, uplinkOffloadEnergy_def]
  have h_up := mul_le_mul_of_nonneg_left (one_div_le_of_one_div_le hϱ hR)
    (mul_nonneg (mul_nonneg hp hφ) hD)
  have h1 : p_k * (φ_k * D_k / R_k) = (p_k * φ_k * D_k) * (1 / R_k) := by ring
  linarith
/-- When $\varrho_k = 1 / R_k$, `relaxedMecEnergy` equals `totalMecEnergy`. -/
theorem relaxedMecEnergy_eq_totalMecEnergy_of_inv (μ_k φ_k C_k f_ue_k p_k D_k R_k ϑ_k τ_p T_s : ℝ) :
    relaxedMecEnergy μ_k φ_k C_k f_ue_k p_k (1 / R_k) D_k ϑ_k τ_p T_s =
      totalMecEnergy μ_k φ_k C_k f_ue_k p_k D_k R_k ϑ_k τ_p T_s := by
  rw [relaxedMecEnergy_def, totalMecEnergy_def, uplinkOffloadEnergy_def]; ring

/-! ### SCA Inequality 1: Concave Lower Bound for $\ln(1 + x / y)$ and Uplink Rates -/

/-- First-order concave SCA lower-bounding surrogate for $\ln(1 + x / y)$ around $(x_0, y_0)$. -/
noncomputable def scaLogLowerBound (x_0 y_0 x y : ℝ) : ℝ :=
  Real.log (1 + x_0 / y_0) + 2 * x_0 / (x_0 + y_0) -
    x_0 ^ 2 / (x_0 + y_0) * (1 / x) - x_0 / ((x_0 + y_0) * y_0) * y
theorem scaLogLowerBound_def (x_0 y_0 x y : ℝ) :
    scaLogLowerBound x_0 y_0 x y = Real.log (1 + x_0 / y_0) + 2 * x_0 / (x_0 + y_0) -
      x_0 ^ 2 / (x_0 + y_0) * (1 / x) - x_0 / ((x_0 + y_0) * y_0) * y := by rfl
/-- At $(x, y) = (x_0, y_0)$, `scaLogLowerBound` equals $\ln(1 + x_0 / y_0)$. -/
theorem scaLogLowerBound_self {x_0 y_0 : ℝ} (hx0 : x_0 ≠ 0) (hy0 : y_0 ≠ 0) :
    scaLogLowerBound x_0 y_0 x_0 y_0 = Real.log (1 + x_0 / y_0) := by
  rw [scaLogLowerBound_def]
  have h1 : x_0 ^ 2 / (x_0 + y_0) * (1 / x_0) = (x_0 / (x_0 + y_0)) * (x_0 / x_0) := by ring
  have h2 : x_0 / ((x_0 + y_0) * y_0) * y_0 = (x_0 / (x_0 + y_0)) * (y_0 / y_0) := by
    rw [div_mul_eq_div_div]; ring
  rw [h1, h2, div_self hx0, div_self hy0]; ring

/-- Global concave minorization `scaLogLowerBound x_0 y_0 x y ≤ Real.log (1 + x / y)`. -/
theorem scaLogLowerBound_le_log_one_add_div
    {x_0 y_0 x y : ℝ} (hx0 : 0 < x_0) (hy0 : 0 < y_0) (hx : 0 < x) (hy : 0 < y) :
    scaLogLowerBound x_0 y_0 x y ≤ Real.log (1 + x / y) := by
  set a : ℝ := x_0 / x; set b : ℝ := y / y_0; set c : ℝ := x_0 / y_0
  have ha : 0 < a := div_pos hx0 hx; have hb : 0 < b := div_pos hy hy0
  have hc : 0 < c := div_pos hx0 hy0; have hc1 : 0 < c + 1 := by linarith
  have hxy0 : 0 < x_0 + y_0 := add_pos hx0 hy0
  set r : ℝ := Real.sqrt (a * b)
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hr_sq : r ^ 2 = a * b := Real.sq_sqrt (mul_nonneg ha.le hb.le)
  have h_amgm : 2 * r ≤ a + b := by
    have hsq : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
    rw [sub_sq, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, mul_assoc, ← Real.sqrt_mul ha.le] at hsq
    dsimp [r]; linarith
  have h_rew : scaLogLowerBound x_0 y_0 x y = Real.log (1 + c) + (c / (c + 1)) * (2 - a - b) := by
    rw [scaLogLowerBound_def]; dsimp [a, b, c]
    have := ne_of_gt hx0; have := ne_of_gt hy0; have := ne_of_gt hx
    have := ne_of_gt hxy0; have := ne_of_gt hc1; field_simp; ring
  have h_step1 : (c / (c + 1)) * (2 - a - b) ≤ 2 * ((c / (c + 1)) * (1 - r)) := by
    have := mul_le_mul_of_nonneg_left (show 2 - a - b ≤ 2 * (1 - r) by linarith)
      (div_nonneg hc.le hc1.le); linarith
  have hcr1 : 0 < c * r + 1 := by positivity
  have h_log_tangent : (c / (c + 1)) * (1 - r) ≤ Real.log ((c + 1) / (c * r + 1)) := by
    set u : ℝ := (c / (c + 1)) * (r - 1)
    have hu1 : u + 1 = (c * r + 1) / (c + 1) := by
      dsimp [u]; have := ne_of_gt hc1; field_simp; ring
    have hlog_u : Real.log ((c * r + 1) / (c + 1)) ≤ u := by
      have h1 := Real.log_le_log (div_pos hcr1 hc1) (hu1 ▸ Real.add_one_le_exp u)
      rwa [Real.log_exp] at h1
    rw [Real.log_div (ne_of_gt hc1) (ne_of_gt hcr1)]
    rw [Real.log_div (ne_of_gt hcr1) (ne_of_gt hc1)] at hlog_u; dsimp [u] at hlog_u; linarith
  have h_poly : ((c + 1) / (c * r + 1)) ^ 2 ≤ (1 + x / y) / (1 + c) := by
    have h_rel : (1 + x / y) * r ^ 2 = r ^ 2 + c := by
      rw [hr_sq]; dsimp [a, b, c]
      have := ne_of_gt hx; have := ne_of_gt hy; have := ne_of_gt hy0; field_simp
    have h_xy_eq : (1 + x / y) / (1 + c) = (r ^ 2 + c) / (r ^ 2 * (c + 1)) := by
      rw [div_eq_div_iff (by linarith) (mul_ne_zero (ne_of_gt (sq_pos_of_pos hr)) (ne_of_gt hc1)),
        ← mul_assoc, h_rel]; ring
    rw [h_xy_eq]
    have h_diff : (r ^ 2 + c) / (r ^ 2 * (c + 1)) - ((c + 1) / (c * r + 1)) ^ 2 =
        (c * (r - 1) ^ 2 * (c * r ^ 2 + 2 * (c + 1) * r + 1)) /
          (r ^ 2 * (c + 1) * (c * r + 1) ^ 2) := by
      have := ne_of_gt (sq_pos_of_pos hr); have := ne_of_gt hc1; have := ne_of_gt hcr1
      field_simp; ring
    have : 0 ≤ (c * (r - 1) ^ 2 * (c * r ^ 2 + 2 * (c + 1) * r + 1)) /
        (r ^ 2 * (c + 1) * (c * r + 1) ^ 2) := by positivity
    linarith
  have h_log_poly :
      2 * Real.log ((c + 1) / (c * r + 1)) ≤ Real.log (1 + x / y) - Real.log (1 + c) := by
    have hpos_q : 0 < (c + 1) / (c * r + 1) := div_pos hc1 hcr1
    have h2 := Real.log_le_log (sq_pos_of_pos hpos_q) h_poly
    rw [Real.log_pow, Real.log_div (ne_of_gt (add_pos zero_lt_one (div_pos hx hy))) (by linarith)]
      at h2
    push_cast at h2; linarith
  rw [h_rew]; linarith

/-- Joint concavity of `scaLogLowerBound x_0 y_0` on $(0, \infty) \times \mathbb{R}$. -/
theorem concaveOn_scaLogLowerBound {x_0 y_0 : ℝ} (hx0 : 0 < x_0) (hy0 : 0 < y_0) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
      (fun p : ℝ × ℝ ↦ scaLogLowerBound x_0 y_0 p.1 p.2) := by
  refine ⟨(convex_Ioi (0 : ℝ)).prod convex_univ, fun p hp q hq a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true] at hp hq
  simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  rw [scaLogLowerBound_def, scaLogLowerBound_def, scaLogLowerBound_def]
  have hmul := mul_le_mul_of_nonneg_left (inv_convex_step ha hb hab hp hq)
    (show 0 ≤ x_0 ^ 2 / (x_0 + y_0) by positivity)
  have hconst : (a + b) * (Real.log (1 + x_0 / y_0) + 2 * x_0 / (x_0 + y_0)) =
      Real.log (1 + x_0 / y_0) + 2 * x_0 / (x_0 + y_0) := by rw [hab, one_mul]
  linarith

/-- First-order concave SCA lower bound $R^{(i)} = \frac{B}{\ln 2} \mathrm{scaLogLowerBound}$. -/
noncomputable def scaRateLowerBound (B x_0 y_0 x y : ℝ) : ℝ :=
  (B / Real.log 2) * scaLogLowerBound x_0 y_0 x y
theorem scaRateLowerBound_def (B x_0 y_0 x y : ℝ) :
    scaRateLowerBound B x_0 y_0 x y = (B / Real.log 2) * scaLogLowerBound x_0 y_0 x y := by rfl
/-- At $(x, y) = (x_0, y_0)$, `scaRateLowerBound` coincides with $B \log_2(1 + x_0 / y_0)$. -/
theorem scaRateLowerBound_self {B x_0 y_0 : ℝ} (hx0 : x_0 ≠ 0) (hy0 : y_0 ≠ 0) :
    scaRateLowerBound B x_0 y_0 x_0 y_0 = B * Real.logb 2 (1 + x_0 / y_0) := by
  rw [scaRateLowerBound_def, Real.logb, scaLogLowerBound_self hx0 hy0]; ring
/-- The SCA rate surrogate minorizes `uplinkRateFormula`. -/
theorem scaRateLowerBound_le_uplinkRateFormula {B p_u dof ξ_u I_er I_se σ_c_sq x_0 y_0 : ℝ}
    (hB : 0 ≤ B) (hx0 : 0 < x_0) (hy0 : 0 < y_0)
    (hp : 0 < p_u) (hdof : 0 < dof) (hξ : 0 < ξ_u) (hI : 0 < I_er + I_se + σ_c_sq) :
    scaRateLowerBound B x_0 y_0 (p_u * dof * ξ_u) (I_er + I_se + σ_c_sq) ≤
      uplinkRateFormula B p_u dof ξ_u I_er I_se σ_c_sq := by
  rw [scaRateLowerBound_def, uplinkRateFormula_def, Real.logb]
  have h := mul_le_mul_of_nonneg_left
    (scaLogLowerBound_le_log_one_add_div hx0 hy0 (mul_pos (mul_pos hp hdof) hξ) hI)
    (div_nonneg hB (Real.log_pos one_lt_two).le)
  linarith [show B * (Real.log (1 + p_u * dof * ξ_u / (I_er + I_se + σ_c_sq)) / Real.log 2) =
    (B / Real.log 2) * Real.log (1 + p_u * dof * ξ_u / (I_er + I_se + σ_c_sq)) by ring]
/-- Joint concavity of `scaRateLowerBound B x_0 y_0` on $(0, \infty) \times \mathbb{R}$. -/
theorem concaveOn_scaRateLowerBound {B x_0 y_0 : ℝ}
    (hB : 0 < B) (hx0 : 0 < x_0) (hy0 : 0 < y_0) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
      (fun p : ℝ × ℝ ↦ scaRateLowerBound B x_0 y_0 p.1 p.2) := by
  simpa only [scaRateLowerBound_def, Pi.smul_apply, smul_eq_mul] using
    (concaveOn_scaLogLowerBound hx0 hy0).smul (div_nonneg hB.le (Real.log_pos one_lt_two).le)

/-- SCA concave lower bound $R_k^{\mathtt{cp},(i)}(\boldsymbol{p},\rho)$ for MEC user $k$. -/
noncomputable def scaMecUplinkRate {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (B : ℝ) (N_r N_t : ℕ) (p_MEC_0 p_MEC ξ_MEC ε_MEC : K_MEC → ℝ)
    (p_com_0 p_com ε_com : K_com → ℝ) (α_sq χ_SI κ_SI D_H D_V ρ_0 ρ σ_c_sq : ℝ) (k : K_MEC) : ℝ :=
  let dof := (N_r : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ)
  scaRateLowerBound B (p_MEC_0 k * dof * ξ_MEC k)
    (interUserErrorInterf p_MEC_0 ε_MEC p_com_0 ε_com +
      radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ_0 + σ_c_sq)
    (p_MEC k * dof * ξ_MEC k)
    (interUserErrorInterf p_MEC ε_MEC p_com ε_com +
      radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ + σ_c_sq)
theorem scaMecUplinkRate_def {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (B : ℝ) (N_r N_t : ℕ) (p_MEC_0 p_MEC ξ_MEC ε_MEC : K_MEC → ℝ)
    (p_com_0 p_com ε_com : K_com → ℝ) (α_sq χ_SI κ_SI D_H D_V ρ_0 ρ σ_c_sq : ℝ) (k : K_MEC) :
    scaMecUplinkRate B N_r N_t p_MEC_0 p_MEC ξ_MEC ε_MEC p_com_0 p_com ε_com
        α_sq χ_SI κ_SI D_H D_V ρ_0 ρ σ_c_sq k =
      scaRateLowerBound B
        (p_MEC_0 k * ((N_r : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ)) * ξ_MEC k)
        (interUserErrorInterf p_MEC_0 ε_MEC p_com_0 ε_com +
          radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ_0 + σ_c_sq)
        (p_MEC k * ((N_r : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ)) * ξ_MEC k)
        (interUserErrorInterf p_MEC ε_MEC p_com ε_com +
          radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ + σ_c_sq) := by rfl
/-- At the expansion iterate $(\boldsymbol{p}^{(i)}, \rho^{(i)})$, `scaMecUplinkRate` equals
`mecUplinkRate`. -/
theorem scaMecUplinkRate_self {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    {B : ℝ} {N_r N_t : ℕ} {p_MEC ξ_MEC ε_MEC : K_MEC → ℝ} {p_com ε_com : K_com → ℝ}
    {α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq : ℝ} {k : K_MEC}
    (hNr : Fintype.card K_MEC + Fintype.card K_com < N_r) (hpk : 0 < p_MEC k) (hξk : 0 < ξ_MEC k)
    (hI : 0 < interUserErrorInterf p_MEC ε_MEC p_com ε_com +
      radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ + σ_c_sq) :
    scaMecUplinkRate B N_r N_t p_MEC p_MEC ξ_MEC ε_MEC p_com p_com ε_com
      α_sq χ_SI κ_SI D_H D_V ρ ρ σ_c_sq k =
    mecUplinkRate B N_r N_t p_MEC ξ_MEC ε_MEC p_com ε_com α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq k := by
  rw [scaMecUplinkRate_def, mecUplinkRate_def, uplinkRateFormula_def]
  exact scaRateLowerBound_self
    (ne_of_gt (mul_pos (mul_pos hpk (sub_pos.mpr (Nat.cast_lt.mpr hNr))) hξk)) (ne_of_gt hI)
/-- `scaMecUplinkRate` is a global lower bound on `mecUplinkRate`. -/
theorem scaMecUplinkRate_le_mecUplinkRate {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    {B : ℝ} {N_r N_t : ℕ} {p_MEC_0 p_MEC ξ_MEC ε_MEC : K_MEC → ℝ} {p_com_0 p_com ε_com : K_com → ℝ}
    {α_sq χ_SI κ_SI D_H D_V ρ_0 ρ σ_c_sq : ℝ} {k : K_MEC}
    (hB : 0 ≤ B) (hNr : Fintype.card K_MEC + Fintype.card K_com < N_r)
    (hpk0 : 0 < p_MEC_0 k) (hpk : 0 < p_MEC k) (hξk : 0 < ξ_MEC k)
    (hI0 : 0 < interUserErrorInterf p_MEC_0 ε_MEC p_com_0 ε_com +
      radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ_0 + σ_c_sq)
    (hI : 0 < interUserErrorInterf p_MEC ε_MEC p_com ε_com +
      radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ + σ_c_sq) :
    scaMecUplinkRate B N_r N_t p_MEC_0 p_MEC ξ_MEC ε_MEC p_com_0 p_com ε_com
      α_sq χ_SI κ_SI D_H D_V ρ_0 ρ σ_c_sq k ≤
    mecUplinkRate B N_r N_t p_MEC ξ_MEC ε_MEC p_com ε_com α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq k := by
  rw [scaMecUplinkRate_def, mecUplinkRate_def]
  have hdof : 0 < (N_r : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr hNr)
  exact scaRateLowerBound_le_uplinkRateFormula hB (mul_pos (mul_pos hpk0 hdof) hξk) hI0 hpk hdof
    hξk hI

/-- SCA concave lower bound $R_{k'}^{\mathtt{cm},(i)}(\boldsymbol{p},\rho)$ for communication user
$k'$. -/
noncomputable def scaCommUplinkRate {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (B : ℝ) (N_r N_t : ℕ) (p_MEC_0 p_MEC ε_MEC : K_MEC → ℝ)
    (p_com_0 p_com ξ_com ε_com : K_com → ℝ) (α_sq χ_SI κ_SI D_H D_V ρ_0 ρ σ_c_sq : ℝ)
    (k' : K_com) : ℝ :=
  let dof := (N_r : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ)
  scaRateLowerBound B (p_com_0 k' * dof * ξ_com k')
    (interUserErrorInterf p_MEC_0 ε_MEC p_com_0 ε_com +
      radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ_0 + σ_c_sq)
    (p_com k' * dof * ξ_com k')
    (interUserErrorInterf p_MEC ε_MEC p_com ε_com +
      radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ + σ_c_sq)
theorem scaCommUplinkRate_def {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (B : ℝ) (N_r N_t : ℕ) (p_MEC_0 p_MEC ε_MEC : K_MEC → ℝ)
    (p_com_0 p_com ξ_com ε_com : K_com → ℝ) (α_sq χ_SI κ_SI D_H D_V ρ_0 ρ σ_c_sq : ℝ)
    (k' : K_com) :
    scaCommUplinkRate B N_r N_t p_MEC_0 p_MEC ε_MEC p_com_0 p_com ξ_com ε_com
        α_sq χ_SI κ_SI D_H D_V ρ_0 ρ σ_c_sq k' =
      scaRateLowerBound B
        (p_com_0 k' * ((N_r : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ)) * ξ_com k')
        (interUserErrorInterf p_MEC_0 ε_MEC p_com_0 ε_com +
          radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ_0 + σ_c_sq)
        (p_com k' * ((N_r : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ)) * ξ_com k')
        (interUserErrorInterf p_MEC ε_MEC p_com ε_com +
          radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ + σ_c_sq) := by rfl
/-- At the expansion iterate $(\boldsymbol{p}^{(i)}, \rho^{(i)})$, `scaCommUplinkRate` equals
`commUplinkRate`. -/
theorem scaCommUplinkRate_self {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    {B : ℝ} {N_r N_t : ℕ} {p_MEC ε_MEC : K_MEC → ℝ} {p_com ξ_com ε_com : K_com → ℝ}
    {α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq : ℝ} {k' : K_com}
    (hNr : Fintype.card K_MEC + Fintype.card K_com < N_r)
    (hpk' : 0 < p_com k') (hξk' : 0 < ξ_com k')
    (hI : 0 < interUserErrorInterf p_MEC ε_MEC p_com ε_com +
      radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ + σ_c_sq) :
    scaCommUplinkRate B N_r N_t p_MEC p_MEC ε_MEC p_com p_com ξ_com ε_com
      α_sq χ_SI κ_SI D_H D_V ρ ρ σ_c_sq k' =
    commUplinkRate B N_r N_t p_MEC ε_MEC p_com ξ_com ε_com α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq k' := by
  rw [scaCommUplinkRate_def, commUplinkRate_def, uplinkRateFormula_def]
  exact scaRateLowerBound_self
    (ne_of_gt (mul_pos (mul_pos hpk' (sub_pos.mpr (Nat.cast_lt.mpr hNr))) hξk')) (ne_of_gt hI)
/-- `scaCommUplinkRate` is a global lower bound on `commUplinkRate`. -/
theorem scaCommUplinkRate_le_commUplinkRate {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    {B : ℝ} {N_r N_t : ℕ} {p_MEC_0 p_MEC ε_MEC : K_MEC → ℝ} {p_com_0 p_com ξ_com ε_com : K_com → ℝ}
    {α_sq χ_SI κ_SI D_H D_V ρ_0 ρ σ_c_sq : ℝ} {k' : K_com}
    (hB : 0 ≤ B) (hNr : Fintype.card K_MEC + Fintype.card K_com < N_r)
    (hpk'0 : 0 < p_com_0 k') (hpk' : 0 < p_com k') (hξk' : 0 < ξ_com k')
    (hI0 : 0 < interUserErrorInterf p_MEC_0 ε_MEC p_com_0 ε_com +
      radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ_0 + σ_c_sq)
    (hI : 0 < interUserErrorInterf p_MEC ε_MEC p_com ε_com +
      radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ + σ_c_sq) :
    scaCommUplinkRate B N_r N_t p_MEC_0 p_MEC ε_MEC p_com_0 p_com ξ_com ε_com
      α_sq χ_SI κ_SI D_H D_V ρ_0 ρ σ_c_sq k' ≤
    commUplinkRate B N_r N_t p_MEC ε_MEC p_com ξ_com ε_com α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq k' := by
  rw [scaCommUplinkRate_def, commUplinkRate_def]
  have hdof : 0 < (N_r : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr hNr)
  exact scaRateLowerBound_le_uplinkRateFormula hB (mul_pos (mul_pos hpk'0 hdof) hξk') hI0 hpk' hdof
    hξk' hI

/-! ### SCA Inequality 2: Quadratic Upper Bound for Bilinear Product $x y$ -/

/-- Convex quadratic SCA upper bound $\frac{1}{2}((x_0 / y_0) y^2 + (y_0 / x_0) x^2)$. -/
noncomputable def scaBilinearUpperBound (x_0 y_0 x y : ℝ) : ℝ :=
  (1 / 2) * ((x_0 / y_0) * y ^ 2 + (y_0 / x_0) * x ^ 2)
theorem scaBilinearUpperBound_def (x_0 y_0 x y : ℝ) :
    scaBilinearUpperBound x_0 y_0 x y =
      (1 / 2) * ((x_0 / y_0) * y ^ 2 + (y_0 / x_0) * x ^ 2) := by rfl
/-- At $(x, y) = (x_0, y_0)$, the bilinear SCA upper bound equals $x_0 y_0$. -/
theorem scaBilinearUpperBound_self {x_0 y_0 : ℝ} (hx0 : x_0 ≠ 0) (hy0 : y_0 ≠ 0) :
    scaBilinearUpperBound x_0 y_0 x_0 y_0 = x_0 * y_0 := by
  rw [scaBilinearUpperBound_def]; field_simp; ring
/-- Global bilinear majorization inequality `x * y ≤ scaBilinearUpperBound x_0 y_0 x y`. -/
theorem mul_le_scaBilinearUpperBound {x_0 y_0 x y : ℝ} (hx0 : 0 < x_0) (hy0 : 0 < y_0) :
    x * y ≤ scaBilinearUpperBound x_0 y_0 x y := by
  rw [scaBilinearUpperBound_def]
  have hdiff : (1 / 2) * ((x_0 / y_0) * y ^ 2 + (y_0 / x_0) * x ^ 2) - x * y =
      (x_0 * y - y_0 * x) ^ 2 / (2 * x_0 * y_0) := by
    have := ne_of_gt hx0; have := ne_of_gt hy0; field_simp; ring
  have : 0 ≤ (x_0 * y - y_0 * x) ^ 2 / (2 * x_0 * y_0) := by positivity
  linarith
/-- Joint convexity of `scaBilinearUpperBound x_0 y_0` on $\mathbb{R} \times \mathbb{R}$. -/
theorem convexOn_scaBilinearUpperBound {x_0 y_0 : ℝ} (hx0 : 0 < x_0) (hy0 : 0 < y_0) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ scaBilinearUpperBound x_0 y_0 p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  rw [scaBilinearUpperBound_def, scaBilinearUpperBound_def, scaBilinearUpperBound_def]
  have h1 := mul_le_mul_of_nonneg_left (sq_convex_step (u := p.2) (v := q.2) ha hb hab)
    (div_nonneg hx0.le hy0.le)
  have h2 := mul_le_mul_of_nonneg_left (sq_convex_step (u := p.1) (v := q.1) ha hb hab)
    (div_nonneg hy0.le hx0.le)
  linarith

/-- Convex quadratic SCA surrogate $t_k^{\mathtt{up},(i)}$ for the uplink offloading time. -/
noncomputable def scaUplinkOffloadTime (D_k φ_0 ϱ_0 φ_k ϱ_k : ℝ) : ℝ :=
  D_k * scaBilinearUpperBound φ_0 ϱ_0 φ_k ϱ_k
theorem scaUplinkOffloadTime_def (D_k φ_0 ϱ_0 φ_k ϱ_k : ℝ) :
    scaUplinkOffloadTime D_k φ_0 ϱ_0 φ_k ϱ_k =
      D_k * scaBilinearUpperBound φ_0 ϱ_0 φ_k ϱ_k := by rfl
theorem scaUplinkOffloadTime_self {D_k φ_0 ϱ_0 : ℝ} (hφ0 : φ_0 ≠ 0) (hϱ0 : ϱ_0 ≠ 0) :
    scaUplinkOffloadTime D_k φ_0 ϱ_0 φ_0 ϱ_0 = φ_0 * ϱ_0 * D_k := by
  rw [scaUplinkOffloadTime_def, scaBilinearUpperBound_self hφ0 hϱ0]; ring
theorem mul_mul_le_scaUplinkOffloadTime {D_k φ_0 ϱ_0 φ_k ϱ_k : ℝ}
    (hD : 0 ≤ D_k) (hφ0 : 0 < φ_0) (hϱ0 : 0 < ϱ_0) :
    φ_k * ϱ_k * D_k ≤ scaUplinkOffloadTime D_k φ_0 ϱ_0 φ_k ϱ_k := by
  rw [scaUplinkOffloadTime_def]
  have := mul_le_mul_of_nonneg_left (mul_le_scaBilinearUpperBound (x := φ_k) (y := ϱ_k) hφ0 hϱ0) hD
  linarith
/-- When $R_k \ge 1 / \varrho_k$, `uplinkOffloadTime ≤ scaUplinkOffloadTime`. -/
theorem uplinkOffloadTime_le_scaUplinkOffloadTime {D_k φ_0 ϱ_0 φ_k ϱ_k R_k : ℝ}
    (hφ : 0 ≤ φ_k) (hD : 0 ≤ D_k) (hφ0 : 0 < φ_0) (hϱ0 : 0 < ϱ_0)
    (hϱ : 0 < ϱ_k) (hR : 1 / ϱ_k ≤ R_k) :
    uplinkOffloadTime φ_k D_k R_k ≤ scaUplinkOffloadTime D_k φ_0 ϱ_0 φ_k ϱ_k := by
  rw [uplinkOffloadTime_def]
  have h1 := mul_le_mul_of_nonneg_left (one_div_le_of_one_div_le hϱ hR) (mul_nonneg hφ hD)
  have h2 := mul_mul_le_scaUplinkOffloadTime (φ_k := φ_k) (ϱ_k := ϱ_k) hD hφ0 hϱ0
  linarith [show φ_k * D_k / R_k = (φ_k * D_k) * (1 / R_k) by ring]

/-! ### SCA Inequality 3: Convex Fractional Upper Bound for $x / y$ and $t_k^{\mathtt{es}}$ -/

/-- Convex fractional SCA upper bound
$\frac{1}{2}(x^2 / (x_0 y_0) + x_0 y_0 / (2 y y_0 - y_0^2))$. -/
noncomputable def scaFracUpperBound (x_0 y_0 x y : ℝ) : ℝ :=
  (1 / 2) * (x ^ 2 / (x_0 * y_0) + x_0 * y_0 / (2 * y * y_0 - y_0 ^ 2))
theorem scaFracUpperBound_def (x_0 y_0 x y : ℝ) :
    scaFracUpperBound x_0 y_0 x y =
      (1 / 2) * (x ^ 2 / (x_0 * y_0) + x_0 * y_0 / (2 * y * y_0 - y_0 ^ 2)) := by rfl
/-- At $(x, y) = (x_0, y_0)$, the fractional SCA upper bound equals $x_0 / y_0$. -/
theorem scaFracUpperBound_self {x_0 y_0 : ℝ} (hx0 : x_0 ≠ 0) (hy0 : y_0 ≠ 0) :
    scaFracUpperBound x_0 y_0 x_0 y_0 = x_0 / y_0 := by
  rw [scaFracUpperBound_def, show 2 * y_0 * y_0 - y_0 ^ 2 = y_0 ^ 2 by ring]; field_simp; ring
/-- Global fractional majorization `x / y ≤ scaFracUpperBound x_0 y_0 x y` for $y > y_0 / 2$. -/
theorem div_le_scaFracUpperBound {x_0 y_0 x y : ℝ}
    (hx0 : 0 < x_0) (hy0 : 0 < y_0) (hy : y_0 / 2 < y) :
    x / y ≤ scaFracUpperBound x_0 y_0 x y := by
  rw [scaFracUpperBound_def]
  have hy_pos : 0 < y := lt_trans (half_pos hy0) hy
  have h2y : 0 < 2 * y - y_0 := by linarith
  have hden : 0 < 2 * y * y_0 - y_0 ^ 2 := by
    rw [show 2 * y * y_0 - y_0 ^ 2 = y_0 * (2 * y - y_0) by ring]; exact mul_pos hy0 h2y
  have hdiff : (1 / 2) * (x ^ 2 / (x_0 * y_0) + x_0 * y_0 / (2 * y * y_0 - y_0 ^ 2)) - x / y =
      (x * y - x_0 * y_0) ^ 2 / (2 * x_0 * y_0 * y ^ 2) +
        (x_0 * y_0 * (y - y_0) ^ 2) / (2 * y ^ 2 * (2 * y * y_0 - y_0 ^ 2)) := by
    have := ne_of_gt hx0; have := ne_of_gt hy0; have := ne_of_gt hy_pos
    have := ne_of_gt h2y; have := ne_of_gt hden; field_simp; ring
  have : 0 ≤ (x * y - x_0 * y_0) ^ 2 / (2 * x_0 * y_0 * y ^ 2) +
      (x_0 * y_0 * (y - y_0) ^ 2) / (2 * y ^ 2 * (2 * y * y_0 - y_0 ^ 2)) := by positivity
  linarith
/-- Joint convexity of `scaFracUpperBound x_0 y_0` on its natural domain
$\mathbb{R} \times (y_0 / 2, \infty)$. -/
theorem convexOn_scaFracUpperBound {x_0 y_0 : ℝ} (hx0 : 0 < x_0) (hy0 : 0 < y_0) :
    ConvexOn ℝ (Set.univ ×ˢ Set.Ioi (y_0 / 2))
      (fun p : ℝ × ℝ ↦ scaFracUpperBound x_0 y_0 p.1 p.2) := by
  refine ⟨convex_univ.prod (convex_Ioi (y_0 / 2)), fun p hp q hq a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_prod, Set.mem_univ, Set.mem_Ioi, true_and] at hp hq
  simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  rw [scaFracUpperBound_def, scaFracUpperBound_def, scaFracUpperBound_def]
  set d₁ : ℝ := 2 * p.2 * y_0 - y_0 ^ 2; set d₂ : ℝ := 2 * q.2 * y_0 - y_0 ^ 2
  have hd₁ : 0 < d₁ := by
    rw [show d₁ = y_0 * (2 * p.2 - y_0) by dsimp [d₁]; ring]; exact mul_pos hy0 (by linarith)
  have hd₂ : 0 < d₂ := by
    rw [show d₂ = y_0 * (2 * q.2 - y_0) by dsimp [d₂]; ring]; exact mul_pos hy0 (by linarith)
  rw [show 2 * (a * p.2 + b * q.2) * y_0 - y_0 ^ 2 = a * d₁ + b * d₂ by
    dsimp [d₁, d₂]; rw [show b = 1 - a by linarith]; ring]
  have h1 := div_le_div_of_nonneg_right
    (sq_convex_step (u := p.1) (v := q.1) ha hb hab) (mul_nonneg hx0.le hy0.le)
  have h2 := mul_le_mul_of_nonneg_left
    (inv_convex_step ha hb hab hd₁ hd₂) (mul_nonneg hx0.le hy0.le)
  have hsq : (a * p.1 ^ 2 + b * q.1 ^ 2) / (x_0 * y_0) =
      a * (p.1 ^ 2 / (x_0 * y_0)) + b * (q.1 ^ 2 / (x_0 * y_0)) := by ring
  have hinv : x_0 * y_0 * (1 / (a * d₁ + b * d₂)) = x_0 * y_0 / (a * d₁ + b * d₂) ∧
      x_0 * y_0 * (a * (1 / d₁) + b * (1 / d₂)) =
        a * (x_0 * y_0 / d₁) + b * (x_0 * y_0 / d₂) := ⟨by ring, by ring⟩
  linarith

/-- Convex SCA surrogate $t_k^{\mathtt{es},(i)}$ for the edge computing time $t_k^{\mathtt{es}}$. -/
noncomputable def scaEdgeComputeTime (C_k φ_0 f_0 φ_k f_k : ℝ) : ℝ :=
  C_k * scaFracUpperBound φ_0 f_0 φ_k f_k
theorem scaEdgeComputeTime_def (C_k φ_0 f_0 φ_k f_k : ℝ) :
    scaEdgeComputeTime C_k φ_0 f_0 φ_k f_k = C_k * scaFracUpperBound φ_0 f_0 φ_k f_k := by rfl
theorem scaEdgeComputeTime_self {C_k φ_0 f_0 : ℝ} (hφ0 : φ_0 ≠ 0) (hf0 : f_0 ≠ 0) :
    scaEdgeComputeTime C_k φ_0 f_0 φ_0 f_0 = edgeComputeTime φ_0 C_k f_0 := by
  rw [scaEdgeComputeTime_def, edgeComputeTime_def, scaFracUpperBound_self hφ0 hf0]; ring
theorem edgeComputeTime_le_scaEdgeComputeTime {C_k φ_0 f_0 φ_k f_k : ℝ}
    (hC : 0 ≤ C_k) (hφ0 : 0 < φ_0) (hf0 : 0 < f_0) (hf : f_0 / 2 < f_k) :
    edgeComputeTime φ_k C_k f_k ≤ scaEdgeComputeTime C_k φ_0 f_0 φ_k f_k := by
  rw [edgeComputeTime_def, scaEdgeComputeTime_def]
  have := mul_le_mul_of_nonneg_left (div_le_scaFracUpperBound (x := φ_k) hφ0 hf0 hf) hC
  linarith [show φ_k * C_k / f_k = C_k * (φ_k / f_k) by ring]

/-- Convex SCA end-to-end latency surrogate
$T_k^{'\mathtt{e2e},(i)} = \max(t_k^{\mathtt{loc}}, t_p + t_k^{\mathtt{up},(i)} +
t_k^{\mathtt{es},(i)})$. -/
noncomputable def scaE2eLatency (t_p D_k C_k f_ue_k φ_0 ϱ_0 f_0 φ_k ϱ_k f_k : ℝ) : ℝ :=
  max (localComputeTime φ_k C_k f_ue_k)
    (t_p + scaUplinkOffloadTime D_k φ_0 ϱ_0 φ_k ϱ_k + scaEdgeComputeTime C_k φ_0 f_0 φ_k f_k)
theorem scaE2eLatency_def (t_p D_k C_k f_ue_k φ_0 ϱ_0 f_0 φ_k ϱ_k f_k : ℝ) :
    scaE2eLatency t_p D_k C_k f_ue_k φ_0 ϱ_0 f_0 φ_k ϱ_k f_k = max (localComputeTime φ_k C_k f_ue_k)
      (t_p + scaUplinkOffloadTime D_k φ_0 ϱ_0 φ_k ϱ_k +
        scaEdgeComputeTime C_k φ_0 f_0 φ_k f_k) := by rfl
/-- At $(\varphi_0, \varrho_0, f_0)$, `scaE2eLatency` equals `relaxedE2eLatency`. -/
theorem scaE2eLatency_self {t_p D_k C_k f_ue_k φ_0 ϱ_0 f_0 : ℝ}
    (hφ0 : φ_0 ≠ 0) (hϱ0 : ϱ_0 ≠ 0) (hf0 : f_0 ≠ 0) :
    scaE2eLatency t_p D_k C_k f_ue_k φ_0 ϱ_0 f_0 φ_0 ϱ_0 f_0 =
      relaxedE2eLatency t_p φ_0 ϱ_0 D_k C_k f_ue_k f_0 := by
  rw [scaE2eLatency_def, relaxedE2eLatency_def,
    scaUplinkOffloadTime_self hφ0 hϱ0, scaEdgeComputeTime_self hφ0 hf0]
/-- `scaE2eLatency` majorizes `relaxedE2eLatency` whenever $f_k > f_0 / 2$. -/
theorem relaxedE2eLatency_le_scaE2eLatency {t_p D_k C_k f_ue_k φ_0 ϱ_0 f_0 φ_k ϱ_k f_k : ℝ}
    (hD : 0 ≤ D_k) (hC : 0 ≤ C_k) (hφ0 : 0 < φ_0) (hϱ0 : 0 < ϱ_0) (hf0 : 0 < f_0)
    (hf : f_0 / 2 < f_k) :
    relaxedE2eLatency t_p φ_k ϱ_k D_k C_k f_ue_k f_k ≤
      scaE2eLatency t_p D_k C_k f_ue_k φ_0 ϱ_0 f_0 φ_k ϱ_k f_k := by
  rw [relaxedE2eLatency_def, scaE2eLatency_def]; apply max_le_max le_rfl
  linarith [mul_mul_le_scaUplinkOffloadTime (φ_k := φ_k) (ϱ_k := ϱ_k) hD hφ0 hϱ0,
    edgeComputeTime_le_scaEdgeComputeTime (φ_k := φ_k) hC hφ0 hf0 hf]
/-- When $R_k \ge 1 / \varrho_k$ and $f_k > f_0 / 2$, `scaE2eLatency` majorizes `e2eLatency`. -/
theorem e2eLatency_le_scaE2eLatency {t_p D_k C_k f_ue_k φ_0 ϱ_0 f_0 φ_k ϱ_k R_k f_k : ℝ}
    (hφ : 0 ≤ φ_k) (hD : 0 ≤ D_k) (hC : 0 ≤ C_k) (hφ0 : 0 < φ_0) (hϱ0 : 0 < ϱ_0) (hf0 : 0 < f_0)
    (hϱ : 0 < ϱ_k) (hR : 1 / ϱ_k ≤ R_k) (hf : f_0 / 2 < f_k) :
    e2eLatency t_p φ_k D_k C_k f_ue_k R_k f_k ≤
      scaE2eLatency t_p D_k C_k f_ue_k φ_0 ϱ_0 f_0 φ_k ϱ_k f_k :=
  le_trans (e2eLatency_le_relaxedE2eLatency hφ hD hϱ hR)
    (relaxedE2eLatency_le_scaE2eLatency hD hC hφ0 hϱ0 hf0 hf)

/-! ### SCA Inequality 4: Trilinear Cubic Upper Bound and Rotated SOC Reformulation -/

/-- Convex cubic SCA upper bound $\frac{x_0 y_0 z_0}{3}(x^3/x_0^3 + y^3/y_0^3 + z^3/z_0^3)$. -/
noncomputable def scaTrilinearUpperBound (x_0 y_0 z_0 x y z : ℝ) : ℝ :=
  (x_0 * y_0 * z_0 / 3) * (x ^ 3 / x_0 ^ 3 + y ^ 3 / y_0 ^ 3 + z ^ 3 / z_0 ^ 3)
theorem scaTrilinearUpperBound_def (x_0 y_0 z_0 x y z : ℝ) :
    scaTrilinearUpperBound x_0 y_0 z_0 x y z =
      (x_0 * y_0 * z_0 / 3) * (x ^ 3 / x_0 ^ 3 + y ^ 3 / y_0 ^ 3 + z ^ 3 / z_0 ^ 3) := by rfl
/-- At $(x, y, z) = (x_0, y_0, z_0)$, the trilinear SCA upper bound equals $x_0 y_0 z_0$. -/
theorem scaTrilinearUpperBound_self {x_0 y_0 z_0 : ℝ}
    (hx0 : x_0 ≠ 0) (hy0 : y_0 ≠ 0) (hz0 : z_0 ≠ 0) :
    scaTrilinearUpperBound x_0 y_0 z_0 x_0 y_0 z_0 = x_0 * y_0 * z_0 := by
  rw [scaTrilinearUpperBound_def, div_self (pow_ne_zero 3 hx0), div_self (pow_ne_zero 3 hy0),
    div_self (pow_ne_zero 3 hz0)]; ring
/-- Global trilinear majorization `x * y * z ≤ scaTrilinearUpperBound x_0 y_0 z_0 x y z`. -/
theorem mul_mul_le_scaTrilinearUpperBound {x_0 y_0 z_0 x y z : ℝ}
    (hx0 : 0 < x_0) (hy0 : 0 < y_0) (hz0 : 0 < z_0) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ scaTrilinearUpperBound x_0 y_0 z_0 x y z := by
  rw [scaTrilinearUpperBound_def]
  set a : ℝ := x / x_0; set b : ℝ := y / y_0; set c : ℝ := z / z_0
  have ha : 0 ≤ a := div_nonneg hx hx0.le; have hb : 0 ≤ b := div_nonneg hy hy0.le
  have hc : 0 ≤ c := div_nonneg hz hz0.le
  have hdiff : (x_0 * y_0 * z_0 / 3) * (x ^ 3 / x_0 ^ 3 + y ^ 3 / y_0 ^ 3 + z ^ 3 / z_0 ^ 3) -
      x * y * z = (x_0 * y_0 * z_0 / 6) * (a + b + c) *
        ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
    dsimp [a, b, c]; have := ne_of_gt hx0; have := ne_of_gt hy0; have := ne_of_gt hz0
    field_simp; ring
  have : 0 ≤ (x_0 * y_0 * z_0 / 6) * (a + b + c) *
      ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by positivity
  linarith
/-- Joint convexity of `scaTrilinearUpperBound x_0 y_0 z_0` on $[0, \infty)^3$. -/
theorem convexOn_scaTrilinearUpperBound {x_0 y_0 z_0 : ℝ}
    (hx0 : 0 < x_0) (hy0 : 0 < y_0) (hz0 : 0 < z_0) :
    ConvexOn ℝ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
      (fun p : ℝ × ℝ × ℝ ↦ scaTrilinearUpperBound x_0 y_0 z_0 p.1 p.2.1 p.2.2) := by
  refine ⟨(convex_Ici (0 : ℝ)).prod ((convex_Ici (0 : ℝ)).prod (convex_Ici (0 : ℝ))),
    fun p hp q hq a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_prod, Set.mem_Ici] at hp hq
  simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  rw [scaTrilinearUpperBound_def, scaTrilinearUpperBound_def, scaTrilinearUpperBound_def]
  have hc := fun {u v} hu hv ↦ cube_convex_step (u := u) (v := v) ha hb hab hu hv
  have h1 := div_le_div_of_nonneg_right (hc hp.1 hq.1) (pow_nonneg hx0.le 3)
  have h2 := div_le_div_of_nonneg_right (hc hp.2.1 hq.2.1) (pow_nonneg hy0.le 3)
  have h3 := div_le_div_of_nonneg_right (hc hp.2.2 hq.2.2) (pow_nonneg hz0.le 3)
  have hsplit : (a * p.1 ^ 3 + b * q.1 ^ 3) / x_0 ^ 3 + (a * p.2.1 ^ 3 + b * q.2.1 ^ 3) / y_0 ^ 3 +
      (a * p.2.2 ^ 3 + b * q.2.2 ^ 3) / z_0 ^ 3 =
      a * (p.1 ^ 3 / x_0 ^ 3 + p.2.1 ^ 3 / y_0 ^ 3 + p.2.2 ^ 3 / z_0 ^ 3) +
        b * (q.1 ^ 3 / x_0 ^ 3 + q.2.1 ^ 3 / y_0 ^ 3 + q.2.2 ^ 3 / z_0 ^ 3) := by ring
  calc (x_0 * y_0 * z_0 / 3) * ((a * p.1 + b * q.1) ^ 3 / x_0 ^ 3 +
          (a * p.2.1 + b * q.2.1) ^ 3 / y_0 ^ 3 + (a * p.2.2 + b * q.2.2) ^ 3 / z_0 ^ 3)
      ≤ (x_0 * y_0 * z_0 / 3) *
          (a * (p.1 ^ 3 / x_0 ^ 3 + p.2.1 ^ 3 / y_0 ^ 3 + p.2.2 ^ 3 / z_0 ^ 3) +
            b * (q.1 ^ 3 / x_0 ^ 3 + q.2.1 ^ 3 / y_0 ^ 3 + q.2.2 ^ 3 / z_0 ^ 3)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- Convex SCA surrogate for the total MEC user energy consumption. -/
noncomputable def scaMecEnergy (μ_k C_k f_ue_k D_k ϑ_k τ_p T_s p_0 φ_0 ϱ_0 p_k φ_k ϱ_k : ℝ) : ℝ :=
  localComputeEnergy μ_k φ_k C_k f_ue_k +
    D_k * scaTrilinearUpperBound p_0 φ_0 ϱ_0 p_k φ_k ϱ_k + ϑ_k * τ_p * T_s
theorem scaMecEnergy_def (μ_k C_k f_ue_k D_k ϑ_k τ_p T_s p_0 φ_0 ϱ_0 p_k φ_k ϱ_k : ℝ) :
    scaMecEnergy μ_k C_k f_ue_k D_k ϑ_k τ_p T_s p_0 φ_0 ϱ_0 p_k φ_k ϱ_k =
      localComputeEnergy μ_k φ_k C_k f_ue_k +
        D_k * scaTrilinearUpperBound p_0 φ_0 ϱ_0 p_k φ_k ϱ_k + ϑ_k * τ_p * T_s := by rfl
/-- At $(p_0, \varphi_0, \varrho_0)$, `scaMecEnergy` equals `relaxedMecEnergy`. -/
theorem scaMecEnergy_self {μ_k C_k f_ue_k D_k ϑ_k τ_p T_s p_0 φ_0 ϱ_0 : ℝ}
    (hp0 : p_0 ≠ 0) (hφ0 : φ_0 ≠ 0) (hϱ0 : ϱ_0 ≠ 0) :
    scaMecEnergy μ_k C_k f_ue_k D_k ϑ_k τ_p T_s p_0 φ_0 ϱ_0 p_0 φ_0 ϱ_0 =
      relaxedMecEnergy μ_k φ_0 C_k f_ue_k p_0 ϱ_0 D_k ϑ_k τ_p T_s := by
  rw [scaMecEnergy_def, relaxedMecEnergy_def, scaTrilinearUpperBound_self hp0 hφ0 hϱ0]; ring
/-- `scaMecEnergy` majorizes `relaxedMecEnergy`. -/
theorem relaxedMecEnergy_le_scaMecEnergy
    {μ_k C_k f_ue_k D_k ϑ_k τ_p T_s p_0 φ_0 ϱ_0 p_k φ_k ϱ_k : ℝ}
    (hD : 0 ≤ D_k) (hp0 : 0 < p_0) (hφ0 : 0 < φ_0) (hϱ0 : 0 < ϱ_0)
    (hp : 0 ≤ p_k) (hφ : 0 ≤ φ_k) (hϱ : 0 ≤ ϱ_k) :
    relaxedMecEnergy μ_k φ_k C_k f_ue_k p_k ϱ_k D_k ϑ_k τ_p T_s ≤
      scaMecEnergy μ_k C_k f_ue_k D_k ϑ_k τ_p T_s p_0 φ_0 ϱ_0 p_k φ_k ϱ_k := by
  rw [relaxedMecEnergy_def, scaMecEnergy_def]
  have := mul_le_mul_of_nonneg_left (mul_mul_le_scaTrilinearUpperBound hp0 hφ0 hϱ0 hp hφ hϱ) hD
  linarith
/-- When $R_k \ge 1 / \varrho_k$, `scaMecEnergy` majorizes `totalMecEnergy`. -/
theorem totalMecEnergy_le_scaMecEnergy
    {μ_k C_k f_ue_k D_k R_k ϑ_k τ_p T_s p_0 φ_0 ϱ_0 p_k φ_k ϱ_k : ℝ}
    (hD : 0 ≤ D_k) (hp0 : 0 < p_0) (hφ0 : 0 < φ_0) (hϱ0 : 0 < ϱ_0)
    (hp : 0 ≤ p_k) (hφ : 0 ≤ φ_k) (hϱ : 0 < ϱ_k) (hR : 1 / ϱ_k ≤ R_k) :
    totalMecEnergy μ_k φ_k C_k f_ue_k p_k D_k R_k ϑ_k τ_p T_s ≤
      scaMecEnergy μ_k C_k f_ue_k D_k ϑ_k τ_p T_s p_0 φ_0 ϱ_0 p_k φ_k ϱ_k :=
  le_trans (totalMecEnergy_le_relaxedMecEnergy hp hφ hD hϱ hR)
    (relaxedMecEnergy_le_scaMecEnergy hD hp0 hφ0 hϱ0 hp hφ hϱ.le)

/-- Rotated second-order cone (SOC) reformulation of a nonnegative cubic epigraph inequality:
for $x \ge 0$ and $t \ge 0$, $x^3 \le t$ holds if and only if there exists $u \ge 0$ satisfying
$(2x)^2 + (u - 1)^2 \le (u + 1)^2$ and $(2u)^2 + (t - x)^2 \le (t + x)^2$. -/
theorem cubic_le_iff_exists_soc {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    x ^ 3 ≤ t ↔ ∃ u : ℝ, 0 ≤ u ∧ (2 * x) ^ 2 + (u - 1) ^ 2 ≤ (u + 1) ^ 2 ∧
      (2 * u) ^ 2 + (t - x) ^ 2 ≤ (t + x) ^ 2 := by
  constructor
  · intro h; refine ⟨x ^ 2, sq_nonneg x, by linarith, ?_⟩
    have : 0 ≤ 4 * x * (t - x ^ 3) := mul_nonneg (by linarith) (sub_nonneg.mpr h)
    linarith [show (t + x) ^ 2 - ((2 * x ^ 2) ^ 2 + (t - x) ^ 2) = 4 * x * (t - x ^ 3) by ring]
  · rintro ⟨u, _, h1, h2⟩
    have hu1 : x ^ 2 ≤ u := by nlinarith
    have hu2 : u ^ 2 ≤ t * x := by nlinarith
    have hx4 : x ^ 4 ≤ t * x := by nlinarith [show (x ^ 2) ^ 2 ≤ u ^ 2 by nlinarith]
    rcases hx.eq_or_lt with rfl | hx_pos
    · simpa using ht
    · nlinarith

/-! ### Affine Sensing Constraint Equivalence -/

/-- Left-hand side of the affine radar sensing constraint:
$(\Delta_\psi / \Phi_\psi^0) I^{\mathtt{up}} +
\rho((\Delta_\psi / \Phi_\psi^0)\chi_{\mathtt{SI}} - 1) +
(\Delta_\psi / \Phi_\psi^0)\sigma_c^2$. -/
noncomputable def affineSensingLhs (Δ_ψ Φ_ψ_0 I_up χ_SI σ_c_sq ρ : ℝ) : ℝ :=
  (Δ_ψ / Φ_ψ_0) * I_up + ρ * ((Δ_ψ / Φ_ψ_0) * χ_SI - 1) + (Δ_ψ / Φ_ψ_0) * σ_c_sq
theorem affineSensingLhs_def (Δ_ψ Φ_ψ_0 I_up χ_SI σ_c_sq ρ : ℝ) :
    affineSensingLhs Δ_ψ Φ_ψ_0 I_up χ_SI σ_c_sq ρ =
      (Δ_ψ / Φ_ψ_0) * I_up + ρ * ((Δ_ψ / Φ_ψ_0) * χ_SI - 1) +
        (Δ_ψ / Φ_ψ_0) * σ_c_sq := by rfl

private theorem crlb_le_iff_affineSensingLhs_nonpos
    {Δ_ψ Φ_ψ_0 I_up χ_SI σ_c_sq ρ : ℝ} (hρ : 0 < ρ) (hΦ : 0 < Φ_ψ_0) :
    (I_up + radarEffNoiseVar χ_SI σ_c_sq ρ) / ρ * Δ_ψ ≤ Φ_ψ_0 ↔
      affineSensingLhs Δ_ψ Φ_ψ_0 I_up χ_SI σ_c_sq ρ ≤ 0 := by
  rw [radarEffNoiseVar_def, affineSensingLhs_def]
  have h_id : (I_up + (χ_SI * ρ + σ_c_sq)) / ρ * Δ_ψ - Φ_ψ_0 =
      (Φ_ψ_0 / ρ) * ((Δ_ψ / Φ_ψ_0) * I_up + ρ * ((Δ_ψ / Φ_ψ_0) * χ_SI - 1) +
        (Δ_ψ / Φ_ψ_0) * σ_c_sq) := by
    have := ne_of_gt hρ; have := ne_of_gt hΦ; field_simp; ring
  have hfac_pos : 0 < Φ_ψ_0 / ρ := div_pos hΦ hρ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub : (I_up + (χ_SI * ρ + σ_c_sq)) / ρ * Δ_ψ - Φ_ψ_0 ≤ 0 := sub_nonpos.mpr h
    rw [h_id] at hsub; exact nonpos_of_mul_nonpos_right hsub hfac_pos
  · have hmul := mul_nonpos_of_nonneg_of_nonpos hfac_pos.le h
    rw [← h_id] at hmul; exact sub_nonpos.mp hmul

/-- For $\rho, \Phi_\theta^0 > 0$, $\mathrm{CRLB}_\theta(\boldsymbol{p},\rho) \le \Phi_\theta^0$ is
equivalent to `affineSensingLhs ≤ 0`. -/
theorem alignedCrlbTheta_le_iff_affineSensingLhs_nonpos
    {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    {L N_t N_rh N_rv : ℕ} {p_MEC β_MEC : K_MEC → ℝ} {p_com β_com : K_com → ℝ}
    {χ_SI σ_c_sq α_sq θ φ ρ Φ_θ_0 : ℝ} (hρ : 0 < ρ) (hΦ : 0 < Φ_θ_0) :
    alignedCrlbTheta L N_t N_rh N_rv p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq θ φ ρ ≤ Φ_θ_0 ↔
      affineSensingLhs (crlbDeltaTheta L N_t N_rh N_rv α_sq θ φ) Φ_θ_0
        (uplinkSensingInterf p_MEC β_MEC p_com β_com) χ_SI σ_c_sq ρ ≤ 0 := by
  rw [alignedCrlbTheta_def]; exact crlb_le_iff_affineSensingLhs_nonpos hρ hΦ

/-- For $\rho, \Phi_\phi^0 > 0$, $\mathrm{CRLB}_\phi(\boldsymbol{p},\rho) \le \Phi_\phi^0$ is
equivalent to `affineSensingLhs ≤ 0`. -/
theorem alignedCrlbPhi_le_iff_affineSensingLhs_nonpos
    {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    {L N_t N_rh N_rv : ℕ} {p_MEC β_MEC : K_MEC → ℝ} {p_com β_com : K_com → ℝ}
    {χ_SI σ_c_sq α_sq φ ρ Φ_φ_0 : ℝ} (hρ : 0 < ρ) (hΦ : 0 < Φ_φ_0) :
    alignedCrlbPhi L N_t N_rh N_rv p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq φ ρ ≤ Φ_φ_0 ↔
      affineSensingLhs (crlbDeltaPhi L N_t N_rh N_rv α_sq φ) Φ_φ_0
        (uplinkSensingInterf p_MEC β_MEC p_com β_com) χ_SI σ_c_sq ρ ≤ 0 := by
  rw [alignedCrlbPhi_def]; exact crlb_le_iff_affineSensingLhs_nonpos hρ hΦ

end Papers.arxiv_2610_10598
