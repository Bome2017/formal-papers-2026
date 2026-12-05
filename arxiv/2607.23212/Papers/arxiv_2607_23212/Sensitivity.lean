module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengbo Ma, Luhao Xue, Zhiwen Zhang,
   "Parametric Sensitivity of POD Reduced-Order Models for Semilinear Evolution Equations with
   Applications to G-Equations", arXiv:2607.23212, https://arxiv.org/abs/2607.23212. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23212.ProblemSettings
public import Papers.arxiv_2607_23212.PodDiscretization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Parametric Sensitivity of Exact and POD Solutions

This module formalizes Section 3 of `arXiv:2607.23212`,
establishing time-step stability conditions, continuous and discrete parametric sensitivity bounds,
uniform $L^2(0, T; V)$ bounds independent of the POD dimension and time-step count, and the
dimension-independent POD parametric sensitivity theorem.

## Main declarations

- **Time-step stability conditions**: `Papers.arxiv_2607_23212.IsSensitivityStepStable`,
  `Papers.arxiv_2607_23212.IsPodErrorStepStable`, `Papers.arxiv_2607_23212.IsTimeStepStable`,
  `Papers.arxiv_2607_23212.IsSensitivityStepStable.step_inv_le`,
  `Papers.arxiv_2607_23212.IsPodErrorStepStable.step_inv_le`,
  `Papers.arxiv_2607_23212.IsPodErrorStepStable.zarantonello_step`.
- **Exact and POD solution sensitivity**:
  `Papers.arxiv_2607_23212.exact_solution_sensitivity_on_Icc`,
  `Papers.arxiv_2607_23212.exact_solution_sensitivity`,
  `Papers.arxiv_2607_23212.pod_solution_sensitivity`.
- **Uniform $L^2(0, T; V)$ bounds and sensitivity constant**:
  `Papers.arxiv_2607_23212.exactUniformBoundConstant`,
  `Papers.arxiv_2607_23212.romUniformBoundConstant`,
  `Papers.arxiv_2607_23212.sensitivityConst`,
  `Papers.arxiv_2607_23212.sensitivityConst_pos`,
  `Papers.arxiv_2607_23212.exact_solution_uniform_L2V_bound`,
  `Papers.arxiv_2607_23212.pod_solution_uniform_L2V_bound`.
- **Main sensitivity theorem**:
  `Papers.arxiv_2607_23212.pod_parametric_sensitivity_explicit`,
  `Papers.arxiv_2607_23212.pod_parametric_sensitivity`.

## Source correspondence

- `ex_article_V5_26pages.tex` (`arXiv:2607.23212`, Section 3):
  - `\eqref{stability_cond}`: time-step stability conditions.
  - `\label{lem:uk-u1k}` (`\eqref{inequality:uk-u1k}`): exact solution sensitivity.
  - `\label{lem:Uk-U1k}` (`\eqref{inequality:U_k-U^1_k}`): POD Galerkin solution sensitivity.
  - `\eqref{eq:uniform-exact-V-bound}` and `\eqref{eq:uniform-rom-V-bound}`: uniform
    $L^2(0, T; V)$ bounds.
  - `\label{thm:sensitive analysis}` (`\eqref{eqn: sensitivity d1<d+cr}`): parametric sensitivity
    of the POD approximation error.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23212

open MeasureTheory Filter Set TopologicalSpace intervalIntegral
open scoped Topology InnerProductSpace BigOperators

/-! ### Time-Step Stability Conditions -/

section StabilityConditions

private lemma inv_one_sub_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : (1 / 2 : ℝ) ≤ 1 - x) :
    (1 - x)⁻¹ ≤ 1 + 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  rw [inv_le_iff_one_le_mul₀ hpos]
  nlinarith

/-- Sensitivity time-step stability condition $1 - E_{\mathcal{P}} \Delta t \ge \frac{1}{2}$. -/
def IsSensitivityStepStable (P : Set ℝ) (κ L_F : ℝ → ℝ) (T : ℝ) (m : ℕ) : Prop :=
  (1 / 2 : ℝ) ≤ 1 - expRate P κ L_F * timeStep T m

/-- Defining equality for `Papers.arxiv_2607_23212.IsSensitivityStepStable`. -/
theorem isSensitivityStepStable_def (P : Set ℝ) (κ L_F : ℝ → ℝ) (T : ℝ) (m : ℕ) :
    IsSensitivityStepStable P κ L_F T m =
      ((1 / 2 : ℝ) ≤ 1 - expRate P κ L_F * timeStep T m) := by
  rfl

/-- Characterization of `Papers.arxiv_2607_23212.IsSensitivityStepStable`. -/
@[simp, grind =]
theorem isSensitivityStepStable_iff (P : Set ℝ) (κ L_F : ℝ → ℝ) (T : ℝ) (m : ℕ) :
    IsSensitivityStepStable P κ L_F T m ↔
      (1 / 2 : ℝ) ≤ 1 - expRate P κ L_F * timeStep T m := by
  exact Iff.rfl

/-- Reference POD error time-step stability condition
$1 - \left(1 + L_F(\mu_0) + \frac{L_F(\mu_0)^2}{2\kappa(\mu_0)}\right) \Delta t \ge
\frac{1}{2}$. -/
def IsPodErrorStepStable (κ L_F : ℝ → ℝ) (μ₀ T : ℝ) (m : ℕ) : Prop :=
  (1 / 2 : ℝ) ≤ 1 - (1 + L_F μ₀ + L_F μ₀ ^ 2 / (2 * κ μ₀)) * timeStep T m

/-- Defining equality for `Papers.arxiv_2607_23212.IsPodErrorStepStable`. -/
theorem isPodErrorStepStable_def (κ L_F : ℝ → ℝ) (μ₀ T : ℝ) (m : ℕ) :
    IsPodErrorStepStable κ L_F μ₀ T m =
      ((1 / 2 : ℝ) ≤ 1 - (1 + L_F μ₀ + L_F μ₀ ^ 2 / (2 * κ μ₀)) * timeStep T m) := by
  rfl

/-- Characterization of `Papers.arxiv_2607_23212.IsPodErrorStepStable`. -/
@[simp, grind =]
theorem isPodErrorStepStable_iff (κ L_F : ℝ → ℝ) (μ₀ T : ℝ) (m : ℕ) :
    IsPodErrorStepStable κ L_F μ₀ T m ↔
      (1 / 2 : ℝ) ≤ 1 - (1 + L_F μ₀ + L_F μ₀ ^ 2 / (2 * κ μ₀)) * timeStep T m := by
  exact Iff.rfl

/-- Combined time-step stability condition requiring both `IsSensitivityStepStable` and
`IsPodErrorStepStable`. -/
def IsTimeStepStable (P : Set ℝ) (κ L_F : ℝ → ℝ) (μ₀ T : ℝ) (m : ℕ) : Prop :=
  IsSensitivityStepStable P κ L_F T m ∧ IsPodErrorStepStable κ L_F μ₀ T m

/-- Defining equality for `Papers.arxiv_2607_23212.IsTimeStepStable`. -/
theorem isTimeStepStable_def (P : Set ℝ) (κ L_F : ℝ → ℝ) (μ₀ T : ℝ) (m : ℕ) :
    IsTimeStepStable P κ L_F μ₀ T m =
      (IsSensitivityStepStable P κ L_F T m ∧ IsPodErrorStepStable κ L_F μ₀ T m) := by
  rfl

/-- Characterization of `Papers.arxiv_2607_23212.IsTimeStepStable`. -/
@[simp, grind =]
theorem isTimeStepStable_iff (P : Set ℝ) (κ L_F : ℝ → ℝ) (μ₀ T : ℝ) (m : ℕ) :
    IsTimeStepStable P κ L_F μ₀ T m ↔
      IsSensitivityStepStable P κ L_F T m ∧ IsPodErrorStepStable κ L_F μ₀ T m := by
  exact Iff.rfl

/-- Extract the sensitivity step stability condition from `IsTimeStepStable`. -/
theorem IsTimeStepStable.sensitivity {P : Set ℝ} {κ L_F : ℝ → ℝ} {μ₀ T : ℝ} {m : ℕ}
    (h : IsTimeStepStable P κ L_F μ₀ T m) : IsSensitivityStepStable P κ L_F T m :=
  h.1

/-- Extract the POD error step stability condition from `IsTimeStepStable`. -/
theorem IsTimeStepStable.podError {P : Set ℝ} {κ L_F : ℝ → ℝ} {μ₀ T : ℝ} {m : ℕ}
    (h : IsTimeStepStable P κ L_F μ₀ T m) : IsPodErrorStepStable κ L_F μ₀ T m :=
  h.2

/-- Inverse growth-factor bound $(1 - E_{\mathcal{P}} \Delta t)^{-1} \le 1 + 2 E_{\mathcal{P}}
\Delta t$ under `IsSensitivityStepStable`. -/
theorem IsSensitivityStepStable.step_inv_le {P : Set ℝ} {κ L_F : ℝ → ℝ} {T : ℝ} {m : ℕ}
    (h : IsSensitivityStepStable P κ L_F T m)
    (hnn : 0 ≤ expRate P κ L_F * timeStep T m) :
    (1 - expRate P κ L_F * timeStep T m)⁻¹ ≤ 1 + 2 * (expRate P κ L_F * timeStep T m) := by
  rw [isSensitivityStepStable_iff] at h
  exact inv_one_sub_le_one_add_two_mul hnn h

/-- Inverse growth-factor bound under `IsPodErrorStepStable`, where
$C_3 = 2\left(1 + L_F(\mu_0) + \frac{L_F(\mu_0)^2}{2\kappa(\mu_0)}\right)$. -/
theorem IsPodErrorStepStable.step_inv_le {κ L_F : ℝ → ℝ} {μ₀ T : ℝ} {m : ℕ}
    (h : IsPodErrorStepStable κ L_F μ₀ T m) (hT : 0 ≤ T) (hL : 0 ≤ L_F μ₀) (hκ : 0 ≤ κ μ₀) :
    (1 - (1 + L_F μ₀ + L_F μ₀ ^ 2 / (2 * κ μ₀)) * timeStep T m)⁻¹ ≤
      1 + 2 * (1 + L_F μ₀ + L_F μ₀ ^ 2 / (2 * κ μ₀)) * timeStep T m := by
  rw [isPodErrorStepStable_iff] at h
  have hC_nn : 0 ≤ 1 + L_F μ₀ + L_F μ₀ ^ 2 / (2 * κ μ₀) :=
    add_nonneg (add_nonneg zero_le_one hL) (div_nonneg (sq_nonneg _) (by linarith))
  simpa [mul_assoc] using inv_one_sub_le_one_add_two_mul (mul_nonneg hC_nn (timeStep_nonneg hT)) h

/-- Zarantonello step condition $\Delta t \frac{L_F(\mu_0)^2}{2 \kappa(\mu_0)} < 1$ implied by
`IsPodErrorStepStable`. -/
theorem IsPodErrorStepStable.zarantonello_step {κ L_F : ℝ → ℝ} {μ₀ T : ℝ} {m : ℕ}
    (h : IsPodErrorStepStable κ L_F μ₀ T m) (hT : 0 ≤ T) (hL : 0 ≤ L_F μ₀) :
    timeStep T m * (L_F μ₀ ^ 2 / (2 * κ μ₀)) < 1 := by
  rw [isPodErrorStepStable_iff] at h
  have hle : L_F μ₀ ^ 2 / (2 * κ μ₀) ≤ 1 + L_F μ₀ + L_F μ₀ ^ 2 / (2 * κ μ₀) := by linarith
  have hmul : timeStep T m * (L_F μ₀ ^ 2 / (2 * κ μ₀)) ≤
      (1 + L_F μ₀ + L_F μ₀ ^ 2 / (2 * κ μ₀)) * timeStep T m := by
    rw [mul_comm (1 + L_F μ₀ + L_F μ₀ ^ 2 / (2 * κ μ₀))]
    exact mul_le_mul_of_nonneg_left hle (timeStep_nonneg hT)
  linarith

end StabilityConditions

/-! ### Shared Energy, Grönwall, and RMS Helpers -/

section Helpers

private lemma young_sq_of_norm_sq_le {A c x y α : ℝ} (hA : 0 < A) (hα : 0 ≤ α)
    (hxy : x ^ 2 ≤ α * y ^ 2) :
    c * x ≤ A * y ^ 2 + α * c ^ 2 / (4 * A) := by
  let L : ℝ := A * y ^ 2
  let R : ℝ := α * c ^ 2 / (4 * A)
  have hL : 0 ≤ L := mul_nonneg hA.le (sq_nonneg y)
  have hR : 0 ≤ R := div_nonneg (mul_nonneg hα (sq_nonneg c)) (by linarith)
  have h4LR : 4 * L * R = α * c ^ 2 * y ^ 2 := by
    dsimp only [L, R]
    field_simp [hA.ne']
  have hsq : (c * x) ^ 2 ≤ (L + R) ^ 2 := by
    have hcx : (c * x) ^ 2 ≤ 4 * L * R := by
      rw [h4LR, mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left hxy (sq_nonneg c)]
    exact hcx.trans (by nlinarith [sq_nonneg (L - R)])
  by_contra hgt
  rw [not_le] at hgt
  nlinarith

private lemma pde_diff_energy_pointwise
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Set ℝ} {ι : V →L[ℝ] H} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → V → H}
    {κ L_F ωa ωF : ℝ → ℝ} {α : ℝ}
    (hP_cpt : IsCompact P) (ha2 : IsBilinearCoercive P a κ)
    (ha3 : IsBilinearParamCont P a ωa) (hF1 : IsCrossSpaceLipschitz P F L_F)
    (hF2 : IsNonlinearParamCont P F ωF) (hα : 0 < α)
    (h_emb : ∀ v : V, ‖ι v‖ ^ 2 ≤ α * ‖v‖ ^ 2)
    {μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ P) (hμ₁ : μ₁ ∈ P)
    {u₀ u₁ : V} {d : H}
    (heq : ⟪d, ι (u₀ - u₁)⟫_ℝ + a μ₀ u₀ (u₀ - u₁) - a μ₁ u₁ (u₀ - u₁) +
      ⟪F μ₀ u₀ - F μ₁ u₁, ι (u₀ - u₁)⟫_ℝ = 0) :
    2 * ⟪d, ι (u₀ - u₁)⟫_ℝ ≤
      expRate P κ L_F * ‖ι (u₀ - u₁)‖ ^ 2 +
        stabCoeff P α κ * combinedModulus ωa ωF |μ₁ - μ₀| ^ 2 * (1 + ‖u₀‖ ^ 2) := by
  let e : V := u₀ - u₁
  let κ_min : ℝ := kappaMin P κ
  let L_max : ℝ := lipschitzMax P L_F
  let δ : ℝ := |μ₁ - μ₀|
  let ρ : ℝ := combinedModulus ωa ωF δ
  have hκ_pos : 0 < κ_min := ha2.kappaMin_pos hP_cpt ⟨μ₀, hμ₀⟩
  have hωa_nn : 0 ≤ ωa δ := ha3.isContinuityModulus.nonneg δ (abs_nonneg _)
  have hωF_nn : 0 ≤ ωF δ := hF2.isContinuityModulus.nonneg δ (abs_nonneg _)
  have hcoer : κ_min * ‖e‖ ^ 2 ≤ a μ₁ e e :=
    (mul_le_mul_of_nonneg_right (ha2.kappaMin_le hP_cpt hμ₁) (sq_nonneg ‖e‖)).trans
      (ha2.coercive hμ₁ e)
  have hsplit : a μ₀ u₀ e - a μ₁ u₁ e = (a μ₀ u₀ e - a μ₁ u₀ e) + a μ₁ e e := by
    have he : a μ₁ e e = a μ₁ u₀ e - a μ₁ u₁ e := by
      simp only [e, map_sub, sub_apply]
      ring
    linarith
  have hstep : ⟪d, ι e⟫_ℝ + κ_min * ‖e‖ ^ 2 ≤
      |a μ₀ u₀ e - a μ₁ u₀ e| + ‖F μ₀ u₀ - F μ₁ u₁‖ * ‖ι e‖ := by
    have h1 : -⟪F μ₀ u₀ - F μ₁ u₁, ι e⟫_ℝ ≤ ‖F μ₀ u₀ - F μ₁ u₁‖ * ‖ι e‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have h2 : -(a μ₀ u₀ e - a μ₁ u₀ e) ≤ |a μ₀ u₀ e - a μ₁ u₀ e| := neg_le_abs _
    linarith
  have ha_bd : |a μ₀ u₀ e - a μ₁ u₀ e| ≤ ωa δ * ‖u₀‖ * ‖e‖ := by
    rw [show δ = |μ₀ - μ₁| from abs_sub_comm μ₁ μ₀]
    exact ha3.bound hμ₀ hμ₁ u₀ e
  have hF_bd : ‖F μ₀ u₀ - F μ₁ u₁‖ ≤ ωF δ * (‖u₀‖ + 1) + L_max * ‖e‖ := by
    have h1 := norm_nonlinear_sub_le_combined hF1 hF2 hμ₀ hμ₁ u₀ u₁
    have h3 : L_F μ₁ * ‖e‖ ≤ L_max * ‖e‖ :=
      mul_le_mul_of_nonneg_right (hF1.le_lipschitzMax hP_cpt hμ₁) (norm_nonneg _)
    rw [show δ = |μ₀ - μ₁| from abs_sub_comm μ₁ μ₀]
    exact h1.trans (by gcongr)
  have hy1 : ωa δ * ‖u₀‖ * ‖e‖ ≤ (κ_min / 4) * ‖e‖ ^ 2 + ωa δ ^ 2 / κ_min * ‖u₀‖ ^ 2 := by
    have hy := young_sq_of_norm_sq_le (A := κ_min / 4) (c := ωa δ * ‖u₀‖) (x := ‖e‖)
      (y := ‖e‖) (α := 1) (by linarith) zero_le_one (by rw [one_mul])
    have hrhs : 1 * (ωa δ * ‖u₀‖) ^ 2 / (4 * (κ_min / 4)) = ωa δ ^ 2 / κ_min * ‖u₀‖ ^ 2 := by
      field_simp [hκ_pos.ne']
    simpa only [hrhs] using hy
  have hy2 : ωF δ * (‖u₀‖ + 1) * ‖ι e‖ ≤
      (κ_min / 4) * ‖e‖ ^ 2 + α * ωF δ ^ 2 / κ_min * (‖u₀‖ + 1) ^ 2 := by
    have hy := young_sq_of_norm_sq_le (A := κ_min / 4) (c := ωF δ * (‖u₀‖ + 1))
      (x := ‖ι e‖) (y := ‖e‖) (α := α) (by linarith) hα.le (h_emb e)
    have hrhs : α * (ωF δ * (‖u₀‖ + 1)) ^ 2 / (4 * (κ_min / 4)) =
        α * ωF δ ^ 2 / κ_min * (‖u₀‖ + 1) ^ 2 := by
      field_simp [hκ_pos.ne']
    simpa only [hrhs] using hy
  have hy3 : L_max * ‖ι e‖ * ‖e‖ ≤
      (κ_min / 2) * ‖e‖ ^ 2 + L_max ^ 2 / (2 * κ_min) * ‖ι e‖ ^ 2 := by
    have hy := young_sq_of_norm_sq_le (A := κ_min / 2) (c := L_max * ‖ι e‖) (x := ‖e‖)
      (y := ‖e‖) (α := 1) (by linarith) zero_le_one (by rw [one_mul])
    have hrhs : 1 * (L_max * ‖ι e‖) ^ 2 / (4 * (κ_min / 2)) =
        L_max ^ 2 / (2 * κ_min) * ‖ι e‖ ^ 2 := by
      field_simp [hκ_pos.ne']; ring
    simpa only [hrhs] using hy
  have hF_mul : ‖F μ₀ u₀ - F μ₁ u₁‖ * ‖ι e‖ ≤
      ωF δ * (‖u₀‖ + 1) * ‖ι e‖ + L_max * ‖ι e‖ * ‖e‖ := by
    calc ‖F μ₀ u₀ - F μ₁ u₁‖ * ‖ι e‖
        ≤ (ωF δ * (‖u₀‖ + 1) + L_max * ‖e‖) * ‖ι e‖ :=
          mul_le_mul_of_nonneg_right hF_bd (norm_nonneg _)
      _ = ωF δ * (‖u₀‖ + 1) * ‖ι e‖ + L_max * ‖ι e‖ * ‖e‖ := by ring
  have hhalf : ⟪d, ι e⟫_ℝ ≤ L_max ^ 2 / (2 * κ_min) * ‖ι e‖ ^ 2 +
      ωa δ ^ 2 / κ_min * ‖u₀‖ ^ 2 + α * ωF δ ^ 2 / κ_min * (‖u₀‖ + 1) ^ 2 := by linarith
  have hsq_u : (‖u₀‖ + 1) ^ 2 ≤ 2 * (1 + ‖u₀‖ ^ 2) := by nlinarith [sq_nonneg (‖u₀‖ - 1)]
  have hu0_le : ‖u₀‖ ^ 2 ≤ 1 + ‖u₀‖ ^ 2 := by linarith
  have hωa_le : ωa δ ^ 2 ≤ ρ ^ 2 :=
    pow_le_pow_left₀ hωa_nn (le_combinedModulus_left hF2.isContinuityModulus (abs_nonneg _)) 2
  have hωF_le : ωF δ ^ 2 ≤ ρ ^ 2 :=
    pow_le_pow_left₀ hωF_nn (le_combinedModulus_right ha3.isContinuityModulus (abs_nonneg _)) 2
  have hterm1 : 2 * (ωa δ ^ 2 / κ_min * ‖u₀‖ ^ 2) ≤ 2 * ρ ^ 2 / κ_min * (1 + ‖u₀‖ ^ 2) := by
    calc 2 * (ωa δ ^ 2 / κ_min * ‖u₀‖ ^ 2)
        ≤ 2 * (ρ ^ 2 / κ_min * (1 + ‖u₀‖ ^ 2)) := by gcongr
      _ = 2 * ρ ^ 2 / κ_min * (1 + ‖u₀‖ ^ 2) := by ring
  have hterm2 : 2 * (α * ωF δ ^ 2 / κ_min * (‖u₀‖ + 1) ^ 2) ≤
      4 * α * ρ ^ 2 / κ_min * (1 + ‖u₀‖ ^ 2) := by
    calc 2 * (α * ωF δ ^ 2 / κ_min * (‖u₀‖ + 1) ^ 2)
        ≤ 2 * (α * ρ ^ 2 / κ_min * (2 * (1 + ‖u₀‖ ^ 2))) := by gcongr
      _ = 4 * α * ρ ^ 2 / κ_min * (1 + ‖u₀‖ ^ 2) := by ring
  have hexp_eq : 2 * (L_max ^ 2 / (2 * κ_min) * ‖ι e‖ ^ 2) = expRate P κ L_F * ‖ι e‖ ^ 2 := by
    rw [expRate_def]
    ring
  have hstab_eq : 2 * ρ ^ 2 / κ_min * (1 + ‖u₀‖ ^ 2) +
      4 * α * ρ ^ 2 / κ_min * (1 + ‖u₀‖ ^ 2) =
      stabCoeff P α κ * ρ ^ 2 * (1 + ‖u₀‖ ^ 2) := by
    rw [stabCoeff_def]; change _ = (2 + 4 * α) / κ_min * ρ ^ 2 * (1 + ‖u₀‖ ^ 2); ring
  linarith

private lemma continuous_gronwall_on_Icc {T E : ℝ} (hT : 0 < T) {w g h : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc 0 T)) (hg_cont : ContinuousOn g (Icc 0 T))
    (hh_cont : ContinuousOn h (Icc 0 T))
    (hw_eq : ∀ t ∈ Icc 0 T, w t = w 0 + ∫ r in (0 : ℝ)..t, g r)
    (hpt : ∀ t ∈ Icc 0 T, g t ≤ E * w t + h t) :
    ∀ t ∈ Icc 0 T,
      Real.exp (-E * t) * w t ≤ w 0 + ∫ s in (0 : ℝ)..t, Real.exp (-(E * s)) * h s := by
  let hfun : ℝ → ℝ := fun s ↦ Real.exp (-(E * s)) * h s
  have hhfun_cont : ContinuousOn hfun (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul hh_cont
  let Φ : ℝ → ℝ := fun u ↦ Real.exp (-E * u) * w u - ∫ s in (0 : ℝ)..u, hfun s
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) := by
    have hint_on : IntegrableOn hfun (Set.uIcc 0 T) volume := by
      rw [Set.uIcc_of_le hT.le]; exact hhfun_cont.integrableOn_Icc
    have hint_cont : ContinuousOn (fun u ↦ ∫ s in (0 : ℝ)..u, hfun s) (Icc 0 T) := by
      simpa only [Set.uIcc_of_le hT.le] using
        intervalIntegral.continuousOn_primitive_interval hint_on
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      hw_cont).sub hint_cont
  have hΦ_antitone : AntitoneOn Φ (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hΦ_cont
      (f' := fun x ↦ Real.exp (-E * x) * (g x - E * w x - h x)) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have hnhds : Icc 0 T ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
      have hw_ev : (fun u ↦ w 0 + ∫ r in (0 : ℝ)..u, g r) =ᶠ[𝓝 x] w :=
        Filter.eventually_of_mem hnhds fun u hu ↦ (hw_eq u hu).symm
      have hg_int : IntervalIntegrable g volume 0 x :=
        (hg_cont.mono (Set.Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le
      have hw_deriv : HasDerivAt w (g x) x := by
        have hI := (intervalIntegral.integral_hasDerivAt_right hg_int
          (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
            (hg_cont.mono Ioo_subset_Icc_self) x hx)
          ((hg_cont.continuousWithinAt (Ioo_subset_Icc_self hx)).continuousAt hnhds)).const_add
          (w 0)
        simpa only [zero_add] using hI.congr_of_eventuallyEq hw_ev.symm
      have hh_int : IntervalIntegrable hfun volume 0 x :=
        (hhfun_cont.mono (Set.Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le
      have hI_deriv : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, hfun s) (hfun x) x :=
        intervalIntegral.integral_hasDerivAt_right hh_int
          (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
            (hhfun_cont.mono Ioo_subset_Icc_self) x hx)
          ((hhfun_cont.continuousWithinAt (Ioo_subset_Icc_self hx)).continuousAt hnhds)
      have hexp_deriv : HasDerivAt (fun u ↦ Real.exp (-E * u)) (-E * Real.exp (-E * x)) x := by
        simpa [mul_comm] using (((hasDerivAt_id x).const_mul (-E)).exp)
      refine ((hexp_deriv.mul hw_deriv).sub hI_deriv).hasDerivWithinAt.congr_deriv ?_
      dsimp only [hfun]
      rw [← neg_mul]
      ring
    · intro x hx
      rw [interior_Icc] at hx
      have hle := hpt x (Ioo_subset_Icc_self hx)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  intro t ht
  have hΦ_le : Φ t ≤ Φ 0 := hΦ_antitone (left_mem_Icc.2 hT.le) ht ht.1
  have hΦ_0 : Φ 0 = w 0 := by simp [Φ]
  dsimp only [Φ] at hΦ_le
  linarith

private lemma discrete_gronwall_recursion (a b : ℕ → ℝ) (R : ℝ) (m : ℕ) (hR : 0 ≤ R)
    (hrec : ∀ k ∈ Finset.Icc 1 m, a k ≤ R * (a (k - 1) + b k)) :
    ∀ k ≤ m, a k ≤ R ^ k * a 0 + ∑ q ∈ Finset.Icc 1 k, R ^ (k + 1 - q) * b q := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have ihk := ih (Nat.le_of_succ_le hk)
    have hstep := hrec (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩)
    simp only [Nat.add_sub_cancel] at hstep
    have hsum_eq : ∑ q ∈ Finset.Icc 1 (k + 1), R ^ (k + 1 + 1 - q) * b q =
        (∑ q ∈ Finset.Icc 1 k, R * (R ^ (k + 1 - q) * b q)) + R * b (k + 1) := by
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), Nat.add_sub_cancel_left, pow_one]
      congr 1
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqk : q ≤ k := (Finset.mem_Icc.mp hq).2
      rw [show k + 1 + 1 - q = (k + 1 - q) + 1 by omega, pow_succ', mul_assoc]
    calc a (k + 1) ≤ R * (a k + b (k + 1)) := hstep
      _ ≤ R * ((R ^ k * a 0 + ∑ q ∈ Finset.Icc 1 k, R ^ (k + 1 - q) * b q) + b (k + 1)) := by
          gcongr
      _ = R ^ (k + 1) * a 0 +
            ((∑ q ∈ Finset.Icc 1 k, R * (R ^ (k + 1 - q) * b q)) + R * b (k + 1)) := by
          rw [mul_add, mul_add, Finset.mul_sum, pow_succ']
          linarith
      _ = R ^ (k + 1) * a 0 + ∑ q ∈ Finset.Icc 1 (k + 1), R ^ (k + 1 + 1 - q) * b q := by
          rw [hsum_eq]

private lemma pde_energy_uniform_pointwise
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Set ℝ} {ι : V →L[ℝ] H} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → V → H}
    {f : ℝ → H} {T : ℝ} {κ L_F : ℝ → ℝ} {α : ℝ}
    (hP_cpt : IsCompact P) (ha2 : IsBilinearCoercive P a κ)
    (hα : 0 < α) (h_emb : ∀ v : V, ‖ι v‖ ^ 2 ≤ α * ‖v‖ ^ 2)
    {μ : ℝ} (hμ : μ ∈ P) {u : V} {d f_val : H}
    (hf_bd : ‖f_val‖ + ‖F μ u‖ ≤ paramDataBound P T F f + lipschitzMax P L_F * ‖u‖)
    (heq : ⟪d, ι u⟫_ℝ + a μ u u + ⟪F μ u, ι u⟫_ℝ = ⟪f_val, ι u⟫_ℝ) :
    2 * ⟪d, ι u⟫_ℝ + (kappaMin P κ / 2) * ‖u‖ ^ 2 ≤
      expRate P κ L_F * ‖ι u‖ ^ 2 + 2 * α * paramDataBound P T F f ^ 2 / kappaMin P κ := by
  let κ_min : ℝ := kappaMin P κ
  let L_max : ℝ := lipschitzMax P L_F
  let M_P : ℝ := paramDataBound P T F f
  have hκ_pos : 0 < κ_min := ha2.kappaMin_pos hP_cpt ⟨μ, hμ⟩
  have hcoer : κ_min * ‖u‖ ^ 2 ≤ a μ u u :=
    (mul_le_mul_of_nonneg_right (ha2.kappaMin_le hP_cpt hμ) (sq_nonneg ‖u‖)).trans
      (ha2.coercive hμ u)
  have hstep : ⟪d, ι u⟫_ℝ + κ_min * ‖u‖ ^ 2 ≤ M_P * ‖ι u‖ + L_max * ‖ι u‖ * ‖u‖ := by
    have h1 : ⟪f_val, ι u⟫_ℝ ≤ ‖f_val‖ * ‖ι u‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have h2 : -⟪F μ u, ι u⟫_ℝ ≤ ‖F μ u‖ * ‖ι u‖ := (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have h3 : (‖f_val‖ + ‖F μ u‖) * ‖ι u‖ ≤ (M_P + L_max * ‖u‖) * ‖ι u‖ :=
      mul_le_mul_of_nonneg_right hf_bd (norm_nonneg _)
    linarith
  have hy1 : M_P * ‖ι u‖ ≤ (κ_min / 4) * ‖u‖ ^ 2 + α * M_P ^ 2 / κ_min := by
    have hy := young_sq_of_norm_sq_le (A := κ_min / 4) (c := M_P) (x := ‖ι u‖) (y := ‖u‖)
      (α := α) (by linarith) hα.le (h_emb u)
    have hrhs : α * M_P ^ 2 / (4 * (κ_min / 4)) = α * M_P ^ 2 / κ_min := by field_simp [hκ_pos.ne']
    simpa only [hrhs] using hy
  have hy2 : L_max * ‖ι u‖ * ‖u‖ ≤
      (κ_min / 2) * ‖u‖ ^ 2 + L_max ^ 2 / (2 * κ_min) * ‖ι u‖ ^ 2 := by
    have hy := young_sq_of_norm_sq_le (A := κ_min / 2) (c := L_max * ‖ι u‖) (x := ‖u‖)
      (y := ‖u‖) (α := 1) (by linarith) zero_le_one (by rw [one_mul])
    have hrhs : 1 * (L_max * ‖ι u‖) ^ 2 / (4 * (κ_min / 2)) =
        L_max ^ 2 / (2 * κ_min) * ‖ι u‖ ^ 2 := by field_simp [hκ_pos.ne']; ring
    simpa only [hrhs] using hy
  have hexp_eq : 2 * (L_max ^ 2 / (2 * κ_min) * ‖ι u‖ ^ 2) = expRate P κ L_F * ‖ι u‖ ^ 2 := by
    rw [expRate_def]
    ring
  have hcf_eq : 2 * (α * M_P ^ 2 / κ_min) = 2 * α * M_P ^ 2 / κ_min := by ring
  linarith

private lemma two_mul_inner_backwardDiff_ge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Δt : ℝ) (hΔt : 0 < Δt) (x : ℕ → H) (k : ℕ) :
    ‖x k‖ ^ 2 - ‖x (k - 1)‖ ^ 2 ≤ 2 * Δt * ⟪Δt⁻¹ • (x k - x (k - 1)), x k⟫_ℝ := by
  have hinner : ⟪Δt⁻¹ • (x k - x (k - 1)), x k⟫_ℝ =
      Δt⁻¹ * (‖x k‖ ^ 2 - ⟪x (k - 1), x k⟫_ℝ) := by
    rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]
  have hcs : ⟪x (k - 1), x k⟫_ℝ ≤ (1 / 2 : ℝ) * ‖x (k - 1)‖ ^ 2 + (1 / 2 : ℝ) * ‖x k‖ ^ 2 := by
    have h1 : ⟪x (k - 1), x k⟫_ℝ ≤ ‖x (k - 1)‖ * ‖x k‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    nlinarith [sq_nonneg (‖x (k - 1)‖ - ‖x k‖)]
  rw [hinner, ← mul_assoc, mul_assoc 2 Δt Δt⁻¹, mul_inv_cancel₀ hΔt.ne', mul_one]
  linarith

private lemma sum_Icc_sub_prev (g : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (g (k - 1) - g k) = g 0 - g m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih, Nat.add_sub_cancel]; ring

private lemma rms_Icc_add_le {m : ℕ} (hm : 0 < m) {a b : ℕ → ℝ} {c : ℝ}
    (ha_nn : ∀ k ∈ Finset.Icc 1 m, 0 ≤ a k) (hc_nn : 0 ≤ c)
    (hpt : ∀ k ∈ Finset.Icc 1 m, a k ≤ b k + c) :
    Real.sqrt ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, a k ^ 2) ≤
      Real.sqrt ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, b k ^ 2) + c := by
  let S_a : ℝ := ∑ k ∈ Finset.Icc 1 m, a k ^ 2
  let S_b : ℝ := ∑ k ∈ Finset.Icc 1 m, b k ^ 2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hS_le : S_a ≤ S_b + 2 * c * (∑ k ∈ Finset.Icc 1 m, b k) + (m : ℝ) * c ^ 2 := by
    have h1 : S_a ≤ ∑ k ∈ Finset.Icc 1 m, (b k + c) ^ 2 :=
      Finset.sum_le_sum fun k hk ↦ pow_le_pow_left₀ (ha_nn k hk) (hpt k hk) 2
    have h2 : ∑ k ∈ Finset.Icc 1 m, (b k + c) ^ 2 =
        S_b + 2 * c * (∑ k ∈ Finset.Icc 1 m, b k) + (m : ℝ) * c ^ 2 := by
      simp only [add_sq, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul]
      have hmid : ∑ k ∈ Finset.Icc 1 m, 2 * b k * c = 2 * c * ∑ k ∈ Finset.Icc 1 m, b k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hmid]
    exact h1.trans_eq h2
  have hcs : ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, b k) ^ 2 ≤ (m : ℝ)⁻¹ * S_b := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 m) (fun _ ↦ (1 : ℝ)) b
    simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one] at hsq
    calc ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, b k) ^ 2
        = ((m : ℝ)⁻¹) ^ 2 * (∑ k ∈ Finset.Icc 1 m, b k) ^ 2 := mul_pow _ _ 2
      _ ≤ ((m : ℝ)⁻¹) ^ 2 * ((m : ℝ) * S_b) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = (m : ℝ)⁻¹ * S_b := by field_simp [hm_pos.ne']
  have havg_b : (m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, b k ≤ Real.sqrt ((m : ℝ)⁻¹ * S_b) :=
    (Real.le_sqrt_of_sq_le le_rfl).trans (Real.sqrt_le_sqrt hcs)
  have hS_avg : (m : ℝ)⁻¹ * S_a ≤ (Real.sqrt ((m : ℝ)⁻¹ * S_b) + c) ^ 2 := by
    have hSb_nn : 0 ≤ (m : ℝ)⁻¹ * S_b :=
      mul_nonneg (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h1 : (m : ℝ)⁻¹ * S_a ≤
        (m : ℝ)⁻¹ * S_b + 2 * c * ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, b k) + c ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hS_le (inv_nonneg.mpr hm_pos.le)
      have hrew : (m : ℝ)⁻¹ * (S_b + 2 * c * (∑ k ∈ Finset.Icc 1 m, b k) + (m : ℝ) * c ^ 2) =
          (m : ℝ)⁻¹ * S_b + 2 * c * ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, b k) + c ^ 2 := by
        field_simp [hm_pos.ne']
      exact hmul.trans_eq hrew
    have h2 : (m : ℝ)⁻¹ * S_b + 2 * c * ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, b k) + c ^ 2 ≤
        (Real.sqrt ((m : ℝ)⁻¹ * S_b) + c) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left havg_b (by linarith : 0 ≤ 2 * c)
      rw [add_sq, Real.sq_sqrt hSb_nn]
      linarith
    exact h1.trans h2
  calc Real.sqrt ((m : ℝ)⁻¹ * S_a)
      ≤ Real.sqrt ((Real.sqrt ((m : ℝ)⁻¹ * S_b) + c) ^ 2) := Real.sqrt_le_sqrt hS_avg
    _ = Real.sqrt ((m : ℝ)⁻¹ * S_b) + c :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) hc_nn)

end Helpers

/-! ### Exact Solution Sensitivity -/

section ExactSensitivity

/-- Pointwise parametric sensitivity estimate at any time $t \in [0, T]$ for regular exact
solutions $u_0, u_1$ corresponding to parameters $\mu_0, \mu_1 \in \mathcal{P}$. -/
theorem exact_solution_sensitivity_on_Icc
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Set ℝ} {ι : V →L[ℝ] H} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → V → H} {f : ℝ → H}
    {φ : V} {T : ℝ} {κ L_F ωa ωF : ℝ → ℝ} {α : ℝ}
    (hP_cpt : IsCompact P) (ha2 : IsBilinearCoercive P a κ)
    (ha3 : IsBilinearParamCont P a ωa) (hF1 : IsCrossSpaceLipschitz P F L_F)
    (hF2 : IsNonlinearParamCont P F ωF) (hα : 0 < α)
    (h_emb : ∀ v : V, ‖ι v‖ ^ 2 ≤ α * ‖v‖ ^ 2)
    (hT : 0 < T) (hf : ContinuousOn f (Icc 0 T))
    {μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ P) (hμ₁ : μ₁ ∈ P)
    {u₀ u₁ : ℝ → V} {ut₀ ut₁ utt₀ utt₁ : ℝ → H}
    (hu₀ : IsRegularPdeSol ι (a μ₀) (F μ₀) f φ T u₀ ut₀ utt₀)
    (hu₁ : IsRegularPdeSol ι (a μ₁) (F μ₁) f φ T u₁ ut₁ utt₁)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖ι (u₀ t - u₁ t)‖ ^ 2 ≤
      stabCoeff P α κ * combinedModulus ωa ωF |μ₁ - μ₀| ^ 2 *
        Real.exp (expRate P κ L_F * T) *
        ∫ s in (0 : ℝ)..T, Real.exp (-(expRate P κ L_F * s)) * (1 + ‖u₀ s‖ ^ 2) := by
  let E_P : ℝ := expRate P κ L_F
  let Λ_P : ℝ := stabCoeff P α κ
  let ρ : ℝ := combinedModulus ωa ωF |μ₁ - μ₀|
  let w : ℝ → ℝ := fun r ↦ ‖ι (u₀ r - u₁ r)‖ ^ 2
  let g : ℝ → ℝ := fun r ↦ 2 * ⟪ut₀ r - ut₁ r, ι (u₀ r - u₁ r)⟫_ℝ
  let hfun : ℝ → ℝ := fun r ↦ Real.exp (-(E_P * r)) * (1 + ‖u₀ r‖ ^ 2)
  have hE_nn : 0 ≤ E_P := expRate_nonneg L_F hP_cpt ⟨μ₀, hμ₀⟩ ha2.continuousOn fun _ h ↦ ha2.pos h
  have hw0 : w 0 = 0 := by simp [w, hu₀.init, hu₁.init]
  have hw_eq : ∀ u ∈ Icc 0 T, w u = w 0 + ∫ r in (0 : ℝ)..u, g r := fun u hu ↦ by
    have hnorm := hu₀.norm_sq_sub_norm_sq_eq hu₁ (left_mem_Icc.2 hT.le) hu
    change w u - w 0 = 2 * ∫ r in (0 : ℝ)..u, ⟪ut₀ r - ut₁ r, ι (u₀ r - u₁ r)⟫_ℝ at hnorm
    rw [← intervalIntegral.integral_const_mul] at hnorm
    linarith
  have hw_cont : ContinuousOn w (Icc 0 T) :=
    (ι.continuous.comp_continuousOn (hu₀.continuousOn.sub hu₁.continuousOn)).norm.pow 2
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    continuousOn_const.mul ((hu₀.continuousOn_deriv.sub hu₁.continuousOn_deriv).inner
      (ι.continuous.comp_continuousOn (hu₀.continuousOn.sub hu₁.continuousOn)))
  have hrhs_cont : ContinuousOn (fun r ↦ Λ_P * ρ ^ 2 * (1 + ‖u₀ r‖ ^ 2)) (Icc 0 T) :=
    continuousOn_const.mul (continuousOn_const.add (hu₀.continuousOn.norm.pow 2))
  have hg_bound : ∀ r ∈ Icc 0 T, g r ≤ E_P * w r + Λ_P * ρ ^ 2 * (1 + ‖u₀ r‖ ^ 2) := by
    intro r hr
    have hpde₀ := hu₀.pde_eq_everywhere_of_lip hT hf (hF1.bound hμ₀) hr (u₀ r - u₁ r)
    have hpde₁ := hu₁.pde_eq_everywhere_of_lip hT hf (hF1.bound hμ₁) hr (u₀ r - u₁ r)
    have heq : ⟪ut₀ r - ut₁ r, ι (u₀ r - u₁ r)⟫_ℝ + a μ₀ (u₀ r) (u₀ r - u₁ r) -
        a μ₁ (u₁ r) (u₀ r - u₁ r) + ⟪F μ₀ (u₀ r) - F μ₁ (u₁ r), ι (u₀ r - u₁ r)⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_sub_left]; linarith
    exact pde_diff_energy_pointwise hP_cpt ha2 ha3 hF1 hF2 hα h_emb hμ₀ hμ₁ heq
  have hgron := continuous_gronwall_on_Icc hT hw_cont hg_cont hrhs_cont hw_eq hg_bound t ht
  rw [hw0, zero_add] at hgron
  have hwt_le : Real.exp (-E_P * t) * w t ≤ Λ_P * ρ ^ 2 * ∫ s in (0 : ℝ)..t, hfun s := by
    have hpull : ∫ s in (0 : ℝ)..t, Real.exp (-(E_P * s)) * (Λ_P * ρ ^ 2 * (1 + ‖u₀ s‖ ^ 2)) =
        Λ_P * ρ ^ 2 * ∫ s in (0 : ℝ)..t, hfun s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ by dsimp only [hfun]; ring
    linarith [hpull]
  have hh_cont : ContinuousOn hfun (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).mul
      (continuousOn_const.add (hu₀.continuousOn.norm.pow 2))
  have hint_mono : ∫ s in (0 : ℝ)..t, hfun s ≤ ∫ s in (0 : ℝ)..T, hfun s := by
    refine intervalIntegral.integral_mono_interval (le_refl 0) ht.1 ht.2
      (Filter.Eventually.of_forall fun s ↦ mul_nonneg (Real.exp_pos _).le (by positivity))
      (hh_cont.intervalIntegrable_of_Icc hT.le)
  have hexp_le : Real.exp (E_P * t) ≤ Real.exp (E_P * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hE_nn)
  have hC_nn : 0 ≤ Λ_P * ρ ^ 2 :=
    mul_nonneg (stabCoeff_pos hα.le hP_cpt ⟨μ₀, hμ₀⟩ ha2.continuousOn fun _ h ↦ ha2.pos h).le
      (sq_nonneg _)
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, hfun s :=
    intervalIntegral.integral_nonneg ht.1 fun s _ ↦ mul_nonneg (Real.exp_pos _).le (by positivity)
  calc w t = Real.exp (E_P * t) * (Real.exp (-E_P * t) * w t) := by
        rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (E_P * t) * (Λ_P * ρ ^ 2 * ∫ s in (0 : ℝ)..t, hfun s) :=
        mul_le_mul_of_nonneg_left hwt_le (Real.exp_pos _).le
    _ ≤ Real.exp (E_P * T) * (Λ_P * ρ ^ 2 * ∫ s in (0 : ℝ)..t, hfun s) :=
        mul_le_mul_of_nonneg_right hexp_le (mul_nonneg hC_nn hint_nn)
    _ ≤ Real.exp (E_P * T) * (Λ_P * ρ ^ 2 * ∫ s in (0 : ℝ)..T, hfun s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_mono hC_nn) (Real.exp_pos _).le
    _ = Λ_P * ρ ^ 2 * Real.exp (E_P * T) * ∫ s in (0 : ℝ)..T, hfun s := by ring

/-- Parametric sensitivity estimate at uniform time nodes $t_k$ ($k \le m$) for regular exact
solutions $u_0, u_1$ corresponding to parameters $\mu_0, \mu_1 \in \mathcal{P}$. -/
theorem exact_solution_sensitivity
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Set ℝ} {ι : V →L[ℝ] H} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → V → H} {f : ℝ → H}
    {φ : V} {T : ℝ} {κ L_F ωa ωF : ℝ → ℝ} {α : ℝ} {m : ℕ}
    (hP_cpt : IsCompact P) (ha2 : IsBilinearCoercive P a κ)
    (ha3 : IsBilinearParamCont P a ωa) (hF1 : IsCrossSpaceLipschitz P F L_F)
    (hF2 : IsNonlinearParamCont P F ωF) (hα : 0 < α)
    (h_emb : ∀ v : V, ‖ι v‖ ^ 2 ≤ α * ‖v‖ ^ 2)
    (hT : 0 < T) (hm : 0 < m) (hf : ContinuousOn f (Icc 0 T))
    {μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ P) (hμ₁ : μ₁ ∈ P)
    {u₀ u₁ : ℝ → V} {ut₀ ut₁ utt₀ utt₁ : ℝ → H}
    (hu₀ : IsRegularPdeSol ι (a μ₀) (F μ₀) f φ T u₀ ut₀ utt₀)
    (hu₁ : IsRegularPdeSol ι (a μ₁) (F μ₁) f φ T u₁ ut₁ utt₁)
    {k : ℕ} (hk : k ≤ m) :
    ‖ι (u₀ (timeNode T m k) - u₁ (timeNode T m k))‖ ^ 2 ≤
      stabCoeff P α κ * combinedModulus ωa ωF |μ₁ - μ₀| ^ 2 *
        Real.exp (expRate P κ L_F * T) *
        ∫ s in (0 : ℝ)..T, Real.exp (-(expRate P κ L_F * s)) * (1 + ‖u₀ s‖ ^ 2) :=
  exact_solution_sensitivity_on_Icc hP_cpt ha2 ha3 hF1 hF2 hα h_emb hT hf hμ₀ hμ₁ hu₀ hu₁
    (timeNode_mem_Icc hT.le hm hk)

end ExactSensitivity

/-! ### POD Solution Sensitivity -/

section PodSensitivity

/-- Discrete parametric sensitivity bound at step index $k \le m$ for Backward Euler–Galerkin
solutions $U_0, U_1$ in the same subspace $W \subseteq V$ at parameters $\mu_0, \mu_1 \in
\mathcal{P}$. -/
theorem pod_solution_sensitivity
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Set ℝ} {ι : V →L[ℝ] H} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → V → H} {f : ℝ → H}
    {φ : V} {T : ℝ} {κ L_F ωa ωF : ℝ → ℝ} {α : ℝ} {m : ℕ}
    (hP_cpt : IsCompact P) (ha2 : IsBilinearCoercive P a κ)
    (ha3 : IsBilinearParamCont P a ωa) (hF1 : IsCrossSpaceLipschitz P F L_F)
    (hF2 : IsNonlinearParamCont P F ωF) (hα : 0 < α)
    (h_emb : ∀ v : V, ‖ι v‖ ^ 2 ≤ α * ‖v‖ ^ 2)
    (hT : 0 < T) (hm : 0 < m) (hstab : IsSensitivityStepStable P κ L_F T m)
    (W : Submodule ℝ V) {μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ P) (hμ₁ : μ₁ ∈ P)
    {U₀ U₁ : ℕ → V}
    (hU₀ : IsPodGalerkinScheme ι (a μ₀) (F μ₀) f φ T m W U₀)
    (hU₁ : IsPodGalerkinScheme ι (a μ₁) (F μ₁) f φ T m W U₁)
    {k : ℕ} (hk : k ≤ m) :
    ‖ι (U₀ k - U₁ k)‖ ^ 2 ≤
      stabCoeff P α κ * combinedModulus ωa ωF |μ₁ - μ₀| ^ 2 *
        Real.exp (2 * expRate P κ L_F * T) * timeStep T m *
        ∑ q ∈ Finset.Icc 1 m,
          Real.exp (2 * expRate P κ L_F * ((1 - (q : ℝ)) * timeStep T m)) * (‖U₀ q‖ ^ 2 + 1) := by
  let Δt : ℝ := timeStep T m
  let E_P : ℝ := expRate P κ L_F
  let Λ_P : ℝ := stabCoeff P α κ
  let ρ : ℝ := combinedModulus ωa ωF |μ₁ - μ₀|
  let ξ : ℕ → V := fun j ↦ U₀ j - U₁ j
  let R : ℝ := 1 + 2 * (E_P * Δt)
  let b : ℕ → ℝ := fun q ↦ Λ_P * ρ ^ 2 * Δt * (‖U₀ q‖ ^ 2 + 1)
  have hΔt_pos : 0 < Δt := timeStep_pos hT hm
  have hE_nn : 0 ≤ E_P := expRate_nonneg L_F hP_cpt ⟨μ₀, hμ₀⟩ ha2.continuousOn fun _ h ↦ ha2.pos h
  have hΛ_pos : 0 < Λ_P :=
    stabCoeff_pos hα.le hP_cpt ⟨μ₀, hμ₀⟩ ha2.continuousOn fun _ h ↦ ha2.pos h
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  have hb_nn : ∀ q : ℕ, 0 ≤ b q := fun q ↦ by dsimp only [b]; positivity
  have hξ0 : ‖ι (ξ 0)‖ ^ 2 = 0 := by
    have hmem0 : ξ 0 ∈ W := W.sub_mem (hU₀.mem (Nat.zero_le m)) (hU₁.mem (Nat.zero_le m))
    have h0 := hU₀.init_eq hmem0
    have h1 := hU₁.init_eq hmem0
    have hinner : ⟪ι (ξ 0), ι (ξ 0)⟫_ℝ = 0 := by
      have hsub : ι (ξ 0) = ι (U₀ 0) - ι (U₁ 0) := map_sub ι (U₀ 0) (U₁ 0)
      calc ⟪ι (ξ 0), ι (ξ 0)⟫_ℝ
          = ⟪ι (U₀ 0) - ι (U₁ 0), ι (ξ 0)⟫_ℝ := by rw [hsub]
        _ = ⟪ι (U₀ 0), ι (ξ 0)⟫_ℝ - ⟪ι (U₁ 0), ι (ξ 0)⟫_ℝ :=
            inner_sub_left (ι (U₀ 0)) (ι (U₁ 0)) (ι (ξ 0))
        _ = ⟪ι φ, ι (ξ 0)⟫_ℝ - ⟪ι φ, ι (ξ 0)⟫_ℝ := by rw [h0, h1]
        _ = 0 := sub_self _
    rw [← real_inner_self_eq_norm_sq, hinner]
  have hstep_inv := hstab.step_inv_le (mul_nonneg hE_nn hΔt_pos.le)
  have hpos_stab : 0 < 1 - E_P * Δt := by rw [isSensitivityStepStable_iff] at hstab; linarith
  have hrec : ∀ j ∈ Finset.Icc 1 m, ‖ι (ξ j)‖ ^ 2 ≤ R * (‖ι (ξ (j - 1))‖ ^ 2 + b j) := by
    intro j hj
    have hj_le : j ≤ m := (Finset.mem_Icc.mp hj).2
    have hmem_j : ξ j ∈ W := W.sub_mem (hU₀.mem hj_le) (hU₁.mem hj_le)
    have h0 := hU₀.step_eq hj hmem_j
    have h1 := hU₁.step_eq hj hmem_j
    have heq : ⟪ι (discreteBackwardDiff Δt ξ j), ι (ξ j)⟫_ℝ + a μ₀ (U₀ j) (ξ j) -
        a μ₁ (U₁ j) (ξ j) + ⟪F μ₀ (U₀ j) - F μ₁ (U₁ j), ι (ξ j)⟫_ℝ = 0 := by
      rw [discreteBackwardDiff_sub Δt U₀ U₁ j, map_sub, inner_sub_left, inner_sub_left]; linarith
    have hpd := pde_diff_energy_pointwise hP_cpt ha2 ha3 hF1 hF2 hα h_emb hμ₀ hμ₁ heq
    have hbd_diff := two_mul_inner_backwardDiff_ge Δt hΔt_pos (fun i ↦ ι (ξ i)) j
    rw [← show ι (discreteBackwardDiff Δt ξ j) = Δt⁻¹ • (ι (ξ j) - ι (ξ (j - 1))) by
      rw [discreteBackwardDiff_def, map_smul, map_sub]] at hbd_diff
    have hmul : ‖ι (ξ j)‖ ^ 2 - ‖ι (ξ (j - 1))‖ ^ 2 ≤
        Δt * (E_P * ‖ι (ξ j)‖ ^ 2 + Λ_P * ρ ^ 2 * (1 + ‖U₀ j‖ ^ 2)) := by
      have hsc : Δt * (2 * ⟪ι (discreteBackwardDiff Δt ξ j), ι (ξ j)⟫_ℝ) ≤
          Δt * (E_P * ‖ι (ξ j)‖ ^ 2 + Λ_P * ρ ^ 2 * (1 + ‖U₀ j‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hpd hΔt_pos.le
      linarith
    have hrearr : (1 - E_P * Δt) * ‖ι (ξ j)‖ ^ 2 ≤ ‖ι (ξ (j - 1))‖ ^ 2 + b j := by
      dsimp only [b]; linarith
    calc ‖ι (ξ j)‖ ^ 2
        = (1 - E_P * Δt)⁻¹ * ((1 - E_P * Δt) * ‖ι (ξ j)‖ ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos_stab.ne', one_mul]
      _ ≤ (1 - E_P * Δt)⁻¹ * (‖ι (ξ (j - 1))‖ ^ 2 + b j) :=
          mul_le_mul_of_nonneg_left hrearr (inv_nonneg.mpr hpos_stab.le)
      _ ≤ R * (‖ι (ξ (j - 1))‖ ^ 2 + b j) :=
          mul_le_mul_of_nonneg_right hstep_inv (add_nonneg (sq_nonneg _) (hb_nn j))
  have hgron := discrete_gronwall_recursion (fun j ↦ ‖ι (ξ j)‖ ^ 2) b R m hR_nn hrec k hk
  rw [hξ0, mul_zero, zero_add] at hgron
  have hR_exp : R ≤ Real.exp (2 * (E_P * Δt)) := by
    simpa [R, add_comm] using Real.add_one_le_exp (2 * (E_P * Δt))
  have hterm_le : ∀ q ∈ Finset.Icc 1 k, R ^ (k + 1 - q) * b q ≤
      Λ_P * ρ ^ 2 * Real.exp (2 * E_P * T) * Δt *
        (Real.exp (2 * E_P * ((1 - (q : ℝ)) * Δt)) * (‖U₀ q‖ ^ 2 + 1)) := by
    intro q hq
    obtain ⟨hq1, hqk⟩ := Finset.mem_Icc.mp hq
    have hpow : R ^ (k + 1 - q) ≤
        Real.exp (2 * E_P * T) * Real.exp (2 * E_P * ((1 - (q : ℝ)) * Δt)) := by
      have h1 : R ^ (k + 1 - q) ≤ (Real.exp (2 * (E_P * Δt))) ^ (k + 1 - q) :=
        pow_le_pow_left₀ hR_nn hR_exp _
      have h2 : (Real.exp (2 * (E_P * Δt))) ^ (k + 1 - q) =
          Real.exp (2 * E_P * ((k : ℝ) * Δt)) * Real.exp (2 * E_P * ((1 - (q : ℝ)) * Δt)) := by
        rw [← Real.exp_nat_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one,
          ← Real.exp_add]
        congr 1; ring
      have hkT : (k : ℝ) * Δt ≤ T :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hΔt_pos.le).trans_eq
          (natCast_mul_timeStep hm)
      have hexp_kT : Real.exp (2 * E_P * ((k : ℝ) * Δt)) ≤ Real.exp (2 * E_P * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hkT (by linarith))
      exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right hexp_kT (Real.exp_pos _).le)
    calc R ^ (k + 1 - q) * b q
        ≤ (Real.exp (2 * E_P * T) * Real.exp (2 * E_P * ((1 - (q : ℝ)) * Δt))) * b q :=
          mul_le_mul_of_nonneg_right hpow (hb_nn q)
      _ = Λ_P * ρ ^ 2 * Real.exp (2 * E_P * T) * Δt *
            (Real.exp (2 * E_P * ((1 - (q : ℝ)) * Δt)) * (‖U₀ q‖ ^ 2 + 1)) := by
          dsimp only [b]; ring
  have hsum_k : ∑ q ∈ Finset.Icc 1 k, R ^ (k + 1 - q) * b q ≤
      Λ_P * ρ ^ 2 * Real.exp (2 * E_P * T) * Δt *
        ∑ q ∈ Finset.Icc 1 k, Real.exp (2 * E_P * ((1 - (q : ℝ)) * Δt)) * (‖U₀ q‖ ^ 2 + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
  have hsum_m :
      ∑ q ∈ Finset.Icc 1 k, Real.exp (2 * E_P * ((1 - (q : ℝ)) * Δt)) * (‖U₀ q‖ ^ 2 + 1) ≤
        ∑ q ∈ Finset.Icc 1 m, Real.exp (2 * E_P * ((1 - (q : ℝ)) * Δt)) * (‖U₀ q‖ ^ 2 + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hk) fun _ _ _ ↦ by positivity
  have hC_nn : 0 ≤ Λ_P * ρ ^ 2 * Real.exp (2 * E_P * T) * Δt := by positivity
  exact hgron.trans (hsum_k.trans (mul_le_mul_of_nonneg_left hsum_m hC_nn))

end PodSensitivity

/-! ### Uniform $L^2(0, T; V)$ Bounds and Sensitivity Constant -/

section UniformBounds

/-- Uniform $L^2(0, T; V)$ energy bound constant $M_{\mathrm{ex}}$ for regular exact solutions
across the compact parameter set $\mathcal{P}$. -/
def exactUniformBoundConstant {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (P : Set ℝ) (ι : V →L[ℝ] H) (F : ℝ → V → H) (f : ℝ → H) (φ : V)
    (T : ℝ) (κ L_F : ℝ → ℝ) (α : ℝ) : ℝ :=
  let C_f := 2 * α * paramDataBound P T F f ^ 2 / kappaMin P κ
  ‖ι φ‖ ^ 2 +
    expRate P κ L_F * T * Real.exp (expRate P κ L_F * T) * (‖ι φ‖ ^ 2 + C_f * T) + C_f * T

/-- Defining formula for `Papers.arxiv_2607_23212.exactUniformBoundConstant`. -/
theorem exactUniformBoundConstant_def {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (P : Set ℝ) (ι : V →L[ℝ] H) (F : ℝ → V → H) (f : ℝ → H) (φ : V)
    (T : ℝ) (κ L_F : ℝ → ℝ) (α : ℝ) :
    exactUniformBoundConstant P ι F f φ T κ L_F α =
      ‖ι φ‖ ^ 2 +
        expRate P κ L_F * T * Real.exp (expRate P κ L_F * T) *
          (‖ι φ‖ ^ 2 + 2 * α * paramDataBound P T F f ^ 2 / kappaMin P κ * T) +
        2 * α * paramDataBound P T F f ^ 2 / kappaMin P κ * T := by
  rfl

/-- Nonnegativity of `exactUniformBoundConstant`. -/
theorem exactUniformBoundConstant_nonneg {V H : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {P : Set ℝ} (ι : V →L[ℝ] H) (F : ℝ → V → H) (f : ℝ → H) (φ : V)
    {T : ℝ} {κ : ℝ → ℝ} (L_F : ℝ → ℝ) {α : ℝ}
    (hP_cpt : IsCompact P) (hP_ne : P.Nonempty) (hκ_cont : ContinuousOn κ P)
    (hκ_pos : ∀ μ ∈ P, 0 < κ μ) (hα : 0 ≤ α) (hT : 0 ≤ T) :
    0 ≤ exactUniformBoundConstant P ι F f φ T κ L_F α := by
  have hκ : 0 < kappaMin P κ := kappaMin_pos hP_cpt hP_ne hκ_cont hκ_pos
  have hE : 0 ≤ expRate P κ L_F := expRate_nonneg L_F hP_cpt hP_ne hκ_cont hκ_pos
  rw [exactUniformBoundConstant_def]
  positivity

/-- Uniform discrete $L^2(0, T; V)$ energy bound constant $M_{\mathrm{rom}}$ for Backward
Euler–Galerkin solutions across the compact parameter set $\mathcal{P}$. -/
def romUniformBoundConstant {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (P : Set ℝ) (ι : V →L[ℝ] H) (F : ℝ → V → H) (f : ℝ → H) (φ : V)
    (T : ℝ) (κ L_F : ℝ → ℝ) (α : ℝ) : ℝ :=
  let C_f := 2 * α * paramDataBound P T F f ^ 2 / kappaMin P κ
  ‖ι φ‖ ^ 2 +
    expRate P κ L_F * T * Real.exp (2 * expRate P κ L_F * T) * (‖ι φ‖ ^ 2 + C_f * T) + C_f * T

/-- Defining formula for `Papers.arxiv_2607_23212.romUniformBoundConstant`. -/
theorem romUniformBoundConstant_def {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (P : Set ℝ) (ι : V →L[ℝ] H) (F : ℝ → V → H) (f : ℝ → H) (φ : V)
    (T : ℝ) (κ L_F : ℝ → ℝ) (α : ℝ) :
    romUniformBoundConstant P ι F f φ T κ L_F α =
      ‖ι φ‖ ^ 2 +
        expRate P κ L_F * T * Real.exp (2 * expRate P κ L_F * T) *
          (‖ι φ‖ ^ 2 + 2 * α * paramDataBound P T F f ^ 2 / kappaMin P κ * T) +
        2 * α * paramDataBound P T F f ^ 2 / kappaMin P κ * T := by
  rfl

/-- Nonnegativity of `romUniformBoundConstant`. -/
theorem romUniformBoundConstant_nonneg {V H : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {P : Set ℝ} (ι : V →L[ℝ] H) (F : ℝ → V → H) (f : ℝ → H) (φ : V)
    {T : ℝ} {κ : ℝ → ℝ} (L_F : ℝ → ℝ) {α : ℝ}
    (hP_cpt : IsCompact P) (hP_ne : P.Nonempty) (hκ_cont : ContinuousOn κ P)
    (hκ_pos : ∀ μ ∈ P, 0 < κ μ) (hα : 0 ≤ α) (hT : 0 ≤ T) :
    0 ≤ romUniformBoundConstant P ι F f φ T κ L_F α := by
  have hκ : 0 < kappaMin P κ := kappaMin_pos hP_cpt hP_ne hκ_cont hκ_pos
  have hE : 0 ≤ expRate P κ L_F := expRate_nonneg L_F hP_cpt hP_ne hκ_cont hκ_pos
  rw [romUniformBoundConstant_def]
  positivity

/-- Uniform parametric sensitivity constant $\widehat{C}$, independent of the Galerkin subspace
$W$, step count $m$, and parameter pair $\mu_0, \mu_1 \in \mathcal{P}$. -/
def sensitivityConst {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (P : Set ℝ) (ι : V →L[ℝ] H) (F : ℝ → V → H) (f : ℝ → H) (φ : V)
    (T : ℝ) (κ L_F : ℝ → ℝ) (α : ℝ) : ℝ :=
  Real.sqrt (stabCoeff P α κ * Real.exp (expRate P κ L_F * T) *
      (T + 2 * exactUniformBoundConstant P ι F f φ T κ L_F α / kappaMin P κ)) +
    Real.sqrt (stabCoeff P α κ * Real.exp (2 * expRate P κ L_F * T) *
      (T + 2 * romUniformBoundConstant P ι F f φ T κ L_F α / kappaMin P κ))

/-- Defining formula for `Papers.arxiv_2607_23212.sensitivityConst`. -/
theorem sensitivityConst_def {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (P : Set ℝ) (ι : V →L[ℝ] H) (F : ℝ → V → H) (f : ℝ → H) (φ : V)
    (T : ℝ) (κ L_F : ℝ → ℝ) (α : ℝ) :
    sensitivityConst P ι F f φ T κ L_F α =
      Real.sqrt (stabCoeff P α κ * Real.exp (expRate P κ L_F * T) *
          (T + 2 * exactUniformBoundConstant P ι F f φ T κ L_F α / kappaMin P κ)) +
        Real.sqrt (stabCoeff P α κ * Real.exp (2 * expRate P κ L_F * T) *
          (T + 2 * romUniformBoundConstant P ι F f φ T κ L_F α / kappaMin P κ)) := by
  rfl

/-- Strict positivity of $\widehat{C}$ for $T > 0$ on a compact nonempty parameter set. -/
theorem sensitivityConst_pos {V H : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    {P : Set ℝ} (ι : V →L[ℝ] H) (F : ℝ → V → H) (f : ℝ → H) (φ : V)
    {T : ℝ} {κ : ℝ → ℝ} (L_F : ℝ → ℝ) {α : ℝ}
    (hP_cpt : IsCompact P) (hP_ne : P.Nonempty) (hκ_cont : ContinuousOn κ P)
    (hκ_pos : ∀ μ ∈ P, 0 < κ μ) (hα : 0 ≤ α) (hT : 0 < T) :
    0 < sensitivityConst P ι F f φ T κ L_F α := by
  have hκ : 0 < kappaMin P κ := kappaMin_pos hP_cpt hP_ne hκ_cont hκ_pos
  have hΛ : 0 < stabCoeff P α κ := stabCoeff_pos hα hP_cpt hP_ne hκ_cont hκ_pos
  have hMex : 0 ≤ exactUniformBoundConstant P ι F f φ T κ L_F α :=
    exactUniformBoundConstant_nonneg ι F f φ L_F hP_cpt hP_ne hκ_cont hκ_pos hα hT.le
  have hMrom : 0 ≤ romUniformBoundConstant P ι F f φ T κ L_F α :=
    romUniformBoundConstant_nonneg ι F f φ L_F hP_cpt hP_ne hκ_cont hκ_pos hα hT.le
  have hterm1 : 0 < Real.sqrt (stabCoeff P α κ * Real.exp (expRate P κ L_F * T) *
      (T + 2 * exactUniformBoundConstant P ι F f φ T κ L_F α / kappaMin P κ)) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [sensitivityConst_def]
  linarith [Real.sqrt_nonneg (stabCoeff P α κ * Real.exp (2 * expRate P κ L_F * T) *
    (T + 2 * romUniformBoundConstant P ι F f φ T κ L_F α / kappaMin P κ))]

/-- Uniform $L^2(0, T; V)$ energy bound for regular exact solutions $u_\mu$ across parameters
$\mu \in \mathcal{P}$. -/
theorem exact_solution_uniform_L2V_bound
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Set ℝ} {ι : V →L[ℝ] H} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → V → H} {f : ℝ → H}
    {φ : V} {T : ℝ} {κ L_F ωF : ℝ → ℝ} {α : ℝ}
    (hP_cpt : IsCompact P) (ha2 : IsBilinearCoercive P a κ)
    (hF1 : IsCrossSpaceLipschitz P F L_F) (hF2 : IsNonlinearParamCont P F ωF)
    (hα : 0 < α) (h_emb : ∀ v : V, ‖ι v‖ ^ 2 ≤ α * ‖v‖ ^ 2)
    (hT : 0 < T) (hf : ContinuousOn f (Icc 0 T))
    {μ : ℝ} (hμ : μ ∈ P) {u : ℝ → V} {ut utt : ℝ → H}
    (hu : IsRegularPdeSol ι (a μ) (F μ) f φ T u ut utt) :
    (kappaMin P κ / 2) * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 ≤
      exactUniformBoundConstant P ι F f φ T κ L_F α := by
  let κ_min : ℝ := kappaMin P κ
  let E_P : ℝ := expRate P κ L_F
  let C_f : ℝ := 2 * α * paramDataBound P T F f ^ 2 / κ_min
  let w : ℝ → ℝ := fun t ↦ ‖ι (u t)‖ ^ 2
  let g : ℝ → ℝ := fun t ↦ 2 * ⟪ut t, ι (u t)⟫_ℝ
  have hκ_pos : 0 < κ_min := ha2.kappaMin_pos hP_cpt ⟨μ, hμ⟩
  have hE_nn : 0 ≤ E_P := expRate_nonneg L_F hP_cpt ⟨μ, hμ⟩ ha2.continuousOn fun _ h ↦ ha2.pos h
  have hCf_nn : 0 ≤ C_f := by dsimp only [C_f]; positivity
  have hw0 : w 0 = ‖ι φ‖ ^ 2 := by simp only [w, hu.init]
  have hw_eq : ∀ t ∈ Icc 0 T, w t = w 0 + ∫ r in (0 : ℝ)..t, g r := fun t ht ↦ by
    have hnorm := hu.norm_sq_sub_norm_sq_eq_self (left_mem_Icc.2 hT.le) ht
    change w t - w 0 = 2 * ∫ r in (0 : ℝ)..t, ⟪ut r, ι (u r)⟫_ℝ at hnorm
    rw [← intervalIntegral.integral_const_mul] at hnorm
    linarith
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    continuousOn_const.mul
      (hu.continuousOn_deriv.inner (ι.continuous.comp_continuousOn hu.continuousOn))
  have hw_cont : ContinuousOn w (Icc 0 T) :=
    (ι.continuous.comp_continuousOn hu.continuousOn).norm.pow 2
  have hu_sq_cont : ContinuousOn (fun t ↦ ‖u t‖ ^ 2) (Icc 0 T) := hu.continuousOn.norm.pow 2
  have hpt : ∀ t ∈ Icc 0 T, g t + (κ_min / 2) * ‖u t‖ ^ 2 ≤ E_P * w t + C_f := fun t ht ↦
    pde_energy_uniform_pointwise (F := F) hP_cpt ha2 hα h_emb hμ
      (norm_forcing_add_nonlinear_le hP_cpt hF1 hF2 hf hμ ht (u t))
      (hu.pde_eq_everywhere_of_lip hT hf (hF1.bound hμ) ht (u t))
  have hgron := continuous_gronwall_on_Icc (E := E_P) (h := fun _ ↦ C_f) hT hw_cont hg_cont
    continuousOn_const hw_eq
    (fun t ht ↦ by
      have h1 := hpt t ht
      have h2 : 0 ≤ (κ_min / 2) * ‖u t‖ ^ 2 := by positivity
      linarith)
  have hw_unif : ∀ t ∈ Icc 0 T, w t ≤ Real.exp (E_P * T) * (‖ι φ‖ ^ 2 + C_f * T) := by
    intro t ht
    have h1 := hgron t ht
    have hint_le : ∫ s in (0 : ℝ)..t, Real.exp (-(E_P * s)) * C_f ≤ C_f * T := by
      have hmono : ∫ s in (0 : ℝ)..t, Real.exp (-(E_P * s)) * C_f ≤ ∫ _ in (0 : ℝ)..t, C_f :=
        intervalIntegral.integral_mono_on ht.1
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
            continuousOn_const).intervalIntegrable_of_Icc ht.1)
          intervalIntegrable_const fun s hs ↦ by
            have hexp1 : Real.exp (-(E_P * s)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hE_nn hs.1))
            calc Real.exp (-(E_P * s)) * C_f ≤ 1 * C_f := mul_le_mul_of_nonneg_right hexp1 hCf_nn
              _ = C_f := one_mul _
      have hconst : ∫ _ in (0 : ℝ)..t, C_f = t * C_f := by simp [smul_eq_mul]
      have htC : t * C_f ≤ C_f * T := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left ht.2 hCf_nn
      linarith
    have hbound1 : Real.exp (-E_P * t) * w t ≤ ‖ι φ‖ ^ 2 + C_f * T := by linarith
    have hexp_le : Real.exp (E_P * t) ≤ Real.exp (E_P * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hE_nn)
    calc w t = Real.exp (E_P * t) * (Real.exp (-E_P * t) * w t) := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (E_P * t) * (‖ι φ‖ ^ 2 + C_f * T) :=
          mul_le_mul_of_nonneg_left hbound1 (Real.exp_pos _).le
      _ ≤ Real.exp (E_P * T) * (‖ι φ‖ ^ 2 + C_f * T) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
  let B : ℝ := E_P * (Real.exp (E_P * T) * (‖ι φ‖ ^ 2 + C_f * T)) + C_f
  have hint_le : ∫ t in (0 : ℝ)..T, (g t + (κ_min / 2) * ‖u t‖ ^ 2) ≤ ∫ _ in (0 : ℝ)..T, B := by
    refine intervalIntegral.integral_mono_on hT.le
      ((hg_cont.add (ContinuousOn.mul continuousOn_const hu_sq_cont)).intervalIntegrable_of_Icc
        hT.le)
      intervalIntegrable_const fun t ht ↦ ?_
    exact (hpt t ht).trans (by
      have := mul_le_mul_of_nonneg_left (hw_unif t ht) hE_nn; dsimp only [B]; linarith)
  have hlhs : ∫ t in (0 : ℝ)..T, (g t + (κ_min / 2) * ‖u t‖ ^ 2) =
      (w T - ‖ι φ‖ ^ 2) + (κ_min / 2) * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 := by
    have hsum : ∫ t in (0 : ℝ)..T, (g t + (κ_min / 2) * ‖u t‖ ^ 2) =
        (∫ t in (0 : ℝ)..T, g t) + ∫ t in (0 : ℝ)..T, (κ_min / 2) * ‖u t‖ ^ 2 :=
      intervalIntegral.integral_add (hg_cont.intervalIntegrable_of_Icc hT.le)
        ((ContinuousOn.mul continuousOn_const hu_sq_cont).intervalIntegrable_of_Icc hT.le)
    rw [hsum, intervalIntegral.integral_const_mul]
    have hnorm := hu.norm_sq_sub_norm_sq_eq_self (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le)
    change w T - w 0 = 2 * ∫ t in (0 : ℝ)..T, ⟪ut t, ι (u t)⟫_ℝ at hnorm
    rw [hw0] at hnorm
    rw [hnorm, intervalIntegral.integral_const_mul]
  have hrhs : ∫ _ in (0 : ℝ)..T, B = T * B := by simp [smul_eq_mul]
  have hwT_nn : 0 ≤ w T := sq_nonneg _
  rw [exactUniformBoundConstant_def]
  change (κ_min / 2) * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 ≤
    ‖ι φ‖ ^ 2 + E_P * T * Real.exp (E_P * T) * (‖ι φ‖ ^ 2 + C_f * T) + C_f * T
  calc (κ_min / 2) * ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 ≤ ‖ι φ‖ ^ 2 + T * B := by linarith
    _ = ‖ι φ‖ ^ 2 + E_P * T * Real.exp (E_P * T) * (‖ι φ‖ ^ 2 + C_f * T) + C_f * T := by
        dsimp only [B]; ring

/-- Uniform discrete $L^2(0, T; V)$ energy bound for Backward Euler–Galerkin solutions $U$ across
$\mu \in \mathcal{P}$, independent of the Galerkin subspace $W$ and time-step count $m$. -/
theorem pod_solution_uniform_L2V_bound
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Set ℝ} {ι : V →L[ℝ] H} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → V → H} {f : ℝ → H}
    {φ : V} {T : ℝ} {κ L_F ωF : ℝ → ℝ} {α : ℝ} {m : ℕ}
    (hP_cpt : IsCompact P) (ha2 : IsBilinearCoercive P a κ)
    (hF1 : IsCrossSpaceLipschitz P F L_F) (hF2 : IsNonlinearParamCont P F ωF)
    (hα : 0 < α) (h_emb : ∀ v : V, ‖ι v‖ ^ 2 ≤ α * ‖v‖ ^ 2)
    (hT : 0 < T) (hm : 0 < m) (hf : ContinuousOn f (Icc 0 T))
    (hstab : IsSensitivityStepStable P κ L_F T m)
    (W : Submodule ℝ V) {μ : ℝ} (hμ : μ ∈ P) {U : ℕ → V}
    (hU : IsPodGalerkinScheme ι (a μ) (F μ) f φ T m W U) :
    (kappaMin P κ / 2) * timeStep T m * ∑ k ∈ Finset.Icc 1 m, ‖U k‖ ^ 2 ≤
      romUniformBoundConstant P ι F f φ T κ L_F α := by
  let Δt : ℝ := timeStep T m
  let κ_min : ℝ := kappaMin P κ
  let E_P : ℝ := expRate P κ L_F
  let C_f : ℝ := 2 * α * paramDataBound P T F f ^ 2 / κ_min
  let R : ℝ := 1 + 2 * (E_P * Δt)
  have hΔt_pos : 0 < Δt := timeStep_pos hT hm
  have hκ_pos : 0 < κ_min := ha2.kappaMin_pos hP_cpt ⟨μ, hμ⟩
  have hE_nn : 0 ≤ E_P := expRate_nonneg L_F hP_cpt ⟨μ, hμ⟩ ha2.continuousOn fun _ h ↦ ha2.pos h
  have hCf_nn : 0 ≤ C_f := by dsimp only [C_f]; positivity
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  have hR_ge1 : 1 ≤ R := by dsimp only [R]; linarith [mul_nonneg hE_nn hΔt_pos.le]
  have hstep_main : ∀ k ∈ Finset.Icc 1 m,
      (1 - E_P * Δt) * ‖ι (U k)‖ ^ 2 + (κ_min / 2) * Δt * ‖U k‖ ^ 2 ≤
        ‖ι (U (k - 1))‖ ^ 2 + C_f * Δt := by
    intro k hk
    have hk_le : k ≤ m := (Finset.mem_Icc.mp hk).2
    have hpd := pde_energy_uniform_pointwise (F := F) hP_cpt ha2 hα h_emb hμ
      (norm_forcing_add_nonlinear_le hP_cpt hF1 hF2 hf hμ (timeNode_mem_Icc hT.le hm hk_le) (U k))
      (hU.step_eq hk (hU.mem hk_le))
    have hbd_diff := two_mul_inner_backwardDiff_ge Δt hΔt_pos (fun i ↦ ι (U i)) k
    rw [← show ι (discreteBackwardDiff Δt U k) = Δt⁻¹ • (ι (U k) - ι (U (k - 1))) by
      rw [discreteBackwardDiff_def, map_smul, map_sub]] at hbd_diff
    have h1 := mul_le_mul_of_nonneg_left hpd hΔt_pos.le
    linarith
  have hU0_sq : ‖ι (U 0)‖ ^ 2 ≤ ‖ι φ‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_init_le_of_isPodGalerkinScheme hU) 2
  have hstep_inv := hstab.step_inv_le (mul_nonneg hE_nn hΔt_pos.le)
  have hpos_stab : 0 < 1 - E_P * Δt := by rw [isSensitivityStepStable_iff] at hstab; linarith
  have hrec : ∀ k ∈ Finset.Icc 1 m, ‖ι (U k)‖ ^ 2 ≤ R * (‖ι (U (k - 1))‖ ^ 2 + C_f * Δt) := by
    intro k hk
    have hm1 := hstep_main k hk
    have hm2 : (1 - E_P * Δt) * ‖ι (U k)‖ ^ 2 ≤ ‖ι (U (k - 1))‖ ^ 2 + C_f * Δt := by
      have : 0 ≤ (κ_min / 2) * Δt * ‖U k‖ ^ 2 := by positivity
      linarith
    calc ‖ι (U k)‖ ^ 2
        = (1 - E_P * Δt)⁻¹ * ((1 - E_P * Δt) * ‖ι (U k)‖ ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos_stab.ne', one_mul]
      _ ≤ (1 - E_P * Δt)⁻¹ * (‖ι (U (k - 1))‖ ^ 2 + C_f * Δt) :=
          mul_le_mul_of_nonneg_left hm2 (inv_nonneg.mpr hpos_stab.le)
      _ ≤ R * (‖ι (U (k - 1))‖ ^ 2 + C_f * Δt) :=
          mul_le_mul_of_nonneg_right hstep_inv (by positivity)
  have hgron :=
    discrete_gronwall_recursion (fun k ↦ ‖ι (U k)‖ ^ 2) (fun _ ↦ C_f * Δt) R m hR_nn hrec
  have hRm_exp : R ^ m ≤ Real.exp (2 * E_P * T) := by
    have h1 : R ≤ Real.exp (2 * (E_P * Δt)) := by
      simpa [R, add_comm] using Real.add_one_le_exp (2 * (E_P * Δt))
    calc R ^ m ≤ (Real.exp (2 * (E_P * Δt))) ^ m := pow_le_pow_left₀ hR_nn h1 m
      _ = Real.exp ((m : ℝ) * (2 * (E_P * Δt))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (2 * E_P * T) := by
          congr 1; rw [show (m : ℝ) * (2 * (E_P * Δt)) = 2 * E_P * ((m : ℝ) * Δt) by ring,
            natCast_mul_timeStep hm]
  have hU_unif : ∀ k ≤ m, ‖ι (U k)‖ ^ 2 ≤ Real.exp (2 * E_P * T) * (‖ι φ‖ ^ 2 + C_f * T) := by
    intro k hk
    have hsum_le : ∑ q ∈ Finset.Icc 1 k, R ^ (k + 1 - q) * (C_f * Δt) ≤ R ^ m * (C_f * T) := by
      have hterm : ∀ q ∈ Finset.Icc 1 k, R ^ (k + 1 - q) * (C_f * Δt) ≤ R ^ m * (C_f * Δt) := by
        intro q hq
        have hq_exp : k + 1 - q ≤ m := by have := (Finset.mem_Icc.mp hq).1; omega
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR_ge1 hq_exp)
          (mul_nonneg hCf_nn hΔt_pos.le)
      calc ∑ q ∈ Finset.Icc 1 k, R ^ (k + 1 - q) * (C_f * Δt)
          ≤ ∑ _q ∈ Finset.Icc 1 k, R ^ m * (C_f * Δt) := Finset.sum_le_sum hterm
        _ = R ^ m * (C_f * ((k : ℝ) * Δt)) := by simp; ring
        _ ≤ R ^ m * (C_f * T) := by
            have hkT : (k : ℝ) * Δt ≤ T :=
              (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hΔt_pos.le).trans_eq
                (natCast_mul_timeStep hm)
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkT hCf_nn)
              (pow_nonneg hR_nn m)
    calc ‖ι (U k)‖ ^ 2
        ≤ R ^ k * ‖ι (U 0)‖ ^ 2 + ∑ q ∈ Finset.Icc 1 k, R ^ (k + 1 - q) * (C_f * Δt) := hgron k hk
      _ ≤ R ^ m * ‖ι φ‖ ^ 2 + R ^ m * (C_f * T) :=
          add_le_add (mul_le_mul (pow_le_pow_right₀ hR_ge1 hk) hU0_sq (sq_nonneg _)
            (pow_nonneg hR_nn m)) hsum_le
      _ = R ^ m * (‖ι φ‖ ^ 2 + C_f * T) := by ring
      _ ≤ Real.exp (2 * E_P * T) * (‖ι φ‖ ^ 2 + C_f * T) :=
          mul_le_mul_of_nonneg_right hRm_exp (by positivity)
  have hsum_terms :
      ∑ k ∈ Finset.Icc 1 m, (κ_min / 2) * Δt * ‖U k‖ ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 m,
          ((‖ι (U (k - 1))‖ ^ 2 - ‖ι (U k)‖ ^ 2) +
            E_P * Δt * (Real.exp (2 * E_P * T) * (‖ι φ‖ ^ 2 + C_f * T)) + C_f * Δt) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hsm := hstep_main k hk
    have hEk : E_P * Δt * ‖ι (U k)‖ ^ 2 ≤
        E_P * Δt * (Real.exp (2 * E_P * T) * (‖ι φ‖ ^ 2 + C_f * T)) :=
      mul_le_mul_of_nonneg_left (hU_unif k (Finset.mem_Icc.mp hk).2) (mul_nonneg hE_nn hΔt_pos.le)
    linarith
  have htel : ∑ k ∈ Finset.Icc 1 m, (‖ι (U (k - 1))‖ ^ 2 - ‖ι (U k)‖ ^ 2) ≤ ‖ι φ‖ ^ 2 := by
    rw [sum_Icc_sub_prev (fun j ↦ ‖ι (U j)‖ ^ 2) m]
    linarith [sq_nonneg ‖ι (U m)‖]
  have hmT : (m : ℝ) * (E_P * Δt * (Real.exp (2 * E_P * T) * (‖ι φ‖ ^ 2 + C_f * T)) + C_f * Δt) =
      E_P * T * Real.exp (2 * E_P * T) * (‖ι φ‖ ^ 2 + C_f * T) + C_f * T := by
    have hm_dt : (m : ℝ) * Δt = T := natCast_mul_timeStep hm
    calc (m : ℝ) * (E_P * Δt * (Real.exp (2 * E_P * T) * (‖ι φ‖ ^ 2 + C_f * T)) + C_f * Δt)
        = E_P * ((m : ℝ) * Δt) * Real.exp (2 * E_P * T) * (‖ι φ‖ ^ 2 + C_f * T) +
            C_f * ((m : ℝ) * Δt) := by ring
      _ = E_P * T * Real.exp (2 * E_P * T) * (‖ι φ‖ ^ 2 + C_f * T) + C_f * T := by rw [hm_dt]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_const, Nat.card_Icc] at hsum_terms
  simp only [Nat.add_sub_cancel, nsmul_eq_mul] at hsum_terms
  rw [romUniformBoundConstant_def]
  change (κ_min / 2) * Δt * ∑ k ∈ Finset.Icc 1 m, ‖U k‖ ^ 2 ≤
    ‖ι φ‖ ^ 2 + E_P * T * Real.exp (2 * E_P * T) * (‖ι φ‖ ^ 2 + C_f * T) + C_f * T
  linarith

end UniformBounds

/-! ### Parametric Sensitivity of POD Approximation Error -/

section MainSensitivityTheorem

/-- Explicit-constant root-mean-square parametric sensitivity estimate bounding the query
Backward Euler–Galerkin approximation error in any subspace $W \subseteq V$ by the reference
approximation error plus `sensitivityConst * combinedModulus`. -/
theorem pod_parametric_sensitivity_explicit
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Set ℝ} {ι : V →L[ℝ] H} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → V → H} {f : ℝ → H}
    {φ : V} {T : ℝ} {κ L_F ωa ωF : ℝ → ℝ} {α : ℝ}
    (hP_cpt : IsCompact P) (ha2 : IsBilinearCoercive P a κ)
    (ha3 : IsBilinearParamCont P a ωa) (hF1 : IsCrossSpaceLipschitz P F L_F)
    (hF2 : IsNonlinearParamCont P F ωF) (hα : 0 < α)
    (h_emb : ∀ v : V, ‖ι v‖ ^ 2 ≤ α * ‖v‖ ^ 2)
    (hT : 0 < T) (hf : ContinuousOn f (Icc 0 T))
    {m : ℕ} (hm : 0 < m) (hstab : IsSensitivityStepStable P κ L_F T m)
    (W : Submodule ℝ V) {μ₀ μ₁ : ℝ} (hμ₀ : μ₀ ∈ P) (hμ₁ : μ₁ ∈ P)
    {u₀ u₁ : ℝ → V} {ut₀ ut₁ utt₀ utt₁ : ℝ → H}
    (hu₀ : IsRegularPdeSol ι (a μ₀) (F μ₀) f φ T u₀ ut₀ utt₀)
    (hu₁ : IsRegularPdeSol ι (a μ₁) (F μ₁) f φ T u₁ ut₁ utt₁)
    {U₀ U₁ : ℕ → V}
    (hU₀ : IsPodGalerkinScheme ι (a μ₀) (F μ₀) f φ T m W U₀)
    (hU₁ : IsPodGalerkinScheme ι (a μ₁) (F μ₁) f φ T m W U₁) :
    Real.sqrt ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ‖ι (u₁ (timeNode T m k) - U₁ k)‖ ^ 2) ≤
      Real.sqrt ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ‖ι (u₀ (timeNode T m k) - U₀ k)‖ ^ 2) +
        sensitivityConst P ι F f φ T κ L_F α * combinedModulus ωa ωF |μ₁ - μ₀| := by
  let κ_min : ℝ := kappaMin P κ
  let E_P : ℝ := expRate P κ L_F
  let Λ_P : ℝ := stabCoeff P α κ
  let ρ : ℝ := combinedModulus ωa ωF |μ₁ - μ₀|
  let M_ex : ℝ := exactUniformBoundConstant P ι F f φ T κ L_F α
  let M_rom : ℝ := romUniformBoundConstant P ι F f φ T κ L_F α
  have hκ_pos : 0 < κ_min := ha2.kappaMin_pos hP_cpt ⟨μ₀, hμ₀⟩
  have hE_nn : 0 ≤ E_P := expRate_nonneg L_F hP_cpt ⟨μ₀, hμ₀⟩ ha2.continuousOn fun _ h ↦ ha2.pos h
  have hΛ_nn : 0 ≤ Λ_P :=
    (stabCoeff_pos hα.le hP_cpt ⟨μ₀, hμ₀⟩ ha2.continuousOn fun _ h ↦ ha2.pos h).le
  have hρ_nn : 0 ≤ ρ := combinedModulus_nonneg ha3.isContinuityModulus hF2.isContinuityModulus
    (abs_nonneg _)
  have hΔt_nn : 0 ≤ timeStep T m := timeStep_nonneg hT.le
  have hex_int_le :
      ∫ s in (0 : ℝ)..T, Real.exp (-(E_P * s)) * (1 + ‖u₀ s‖ ^ 2) ≤ T + 2 * M_ex / κ_min := by
    have hu_sq_cont : ContinuousOn (fun s ↦ ‖u₀ s‖ ^ 2) (Icc 0 T) := hu₀.continuousOn.norm.pow 2
    have h1_cont : ContinuousOn (fun s ↦ Real.exp (-(E_P * s)) * (1 + ‖u₀ s‖ ^ 2)) (Icc 0 T) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
        (continuousOn_const.add hu_sq_cont)
    have hmono : ∫ s in (0 : ℝ)..T, Real.exp (-(E_P * s)) * (1 + ‖u₀ s‖ ^ 2) ≤
        ∫ s in (0 : ℝ)..T, (1 + ‖u₀ s‖ ^ 2) :=
      intervalIntegral.integral_mono_on hT.le (h1_cont.intervalIntegrable_of_Icc hT.le)
        ((continuousOn_const.add hu_sq_cont).intervalIntegrable_of_Icc hT.le) fun s hs ↦ by
          have hexp1 : Real.exp (-(E_P * s)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hE_nn hs.1))
          simpa using mul_le_mul_of_nonneg_right hexp1 (by positivity : 0 ≤ 1 + ‖u₀ s‖ ^ 2)
    have hsplit : ∫ s in (0 : ℝ)..T, (1 + ‖u₀ s‖ ^ 2) = T + ∫ s in (0 : ℝ)..T, ‖u₀ s‖ ^ 2 := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (hu_sq_cont.intervalIntegrable_of_Icc hT.le)]
      simp [smul_eq_mul]
    have hL2_bd := exact_solution_uniform_L2V_bound hP_cpt ha2 hF1 hF2 hα h_emb hT hf hμ₀ hu₀
    have hdiv : ∫ s in (0 : ℝ)..T, ‖u₀ s‖ ^ 2 ≤ 2 * M_ex / κ_min := by
      rw [le_div_iff₀ hκ_pos]
      change (κ_min / 2) * ∫ s in (0 : ℝ)..T, ‖u₀ s‖ ^ 2 ≤ M_ex at hL2_bd
      linarith
    linarith
  have hrom_sum_le :
      timeStep T m * ∑ q ∈ Finset.Icc 1 m,
          Real.exp (2 * E_P * ((1 - (q : ℝ)) * timeStep T m)) * (‖U₀ q‖ ^ 2 + 1) ≤
        T + 2 * M_rom / κ_min := by
    have hterm : ∀ q ∈ Finset.Icc 1 m,
        Real.exp (2 * E_P * ((1 - (q : ℝ)) * timeStep T m)) * (‖U₀ q‖ ^ 2 + 1) ≤
          ‖U₀ q‖ ^ 2 + 1 := by
      intro q hq
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
      have hneg : 2 * E_P * ((1 - (q : ℝ)) * timeStep T m) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) hΔt_nn)
      simpa using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hneg)
        (by positivity : 0 ≤ ‖U₀ q‖ ^ 2 + 1)
    have hsum1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hΔt_nn
    have hsplit : timeStep T m * ∑ q ∈ Finset.Icc 1 m, (‖U₀ q‖ ^ 2 + 1) =
        timeStep T m * ∑ q ∈ Finset.Icc 1 m, ‖U₀ q‖ ^ 2 + T := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, mul_one, mul_add]
      rw [mul_comm (timeStep T m) (m : ℝ), natCast_mul_timeStep hm]
    have hL2_rom := pod_solution_uniform_L2V_bound hP_cpt ha2 hF1 hF2 hα h_emb hT hm hf hstab
      W hμ₀ hU₀
    have hdiv : timeStep T m * ∑ q ∈ Finset.Icc 1 m, ‖U₀ q‖ ^ 2 ≤ 2 * M_rom / κ_min := by
      rw [le_div_iff₀ hκ_pos]
      change (κ_min / 2) * timeStep T m * ∑ q ∈ Finset.Icc 1 m, ‖U₀ q‖ ^ 2 ≤ M_rom at hL2_rom
      linarith
    linarith
  let A_ex : ℝ := Λ_P * Real.exp (E_P * T) * (T + 2 * M_ex / κ_min)
  let A_rom : ℝ := Λ_P * Real.exp (2 * E_P * T) * (T + 2 * M_rom / κ_min)
  have hMex_nn : 0 ≤ M_ex := exactUniformBoundConstant_nonneg ι F f φ L_F hP_cpt ⟨μ₀, hμ₀⟩
    ha2.continuousOn (fun _ h ↦ ha2.pos h) hα.le hT.le
  have hMrom_nn : 0 ≤ M_rom := romUniformBoundConstant_nonneg ι F f φ L_F hP_cpt ⟨μ₀, hμ₀⟩
    ha2.continuousOn (fun _ h ↦ ha2.pos h) hα.le hT.le
  have hAex_nn : 0 ≤ A_ex := by dsimp only [A_ex]; positivity
  have hArom_nn : 0 ≤ A_rom := by dsimp only [A_rom]; positivity
  have hC_eq : sensitivityConst P ι F f φ T κ L_F α = Real.sqrt A_ex + Real.sqrt A_rom := rfl
  let c : ℝ := sensitivityConst P ι F f φ T κ L_F α * ρ
  have hc_nn : 0 ≤ c := mul_nonneg (by rw [hC_eq]; positivity) hρ_nn
  refine rms_Icc_add_le hm (fun _ _ ↦ norm_nonneg _) hc_nn fun k hk ↦ ?_
  have hk_le : k ≤ m := (Finset.mem_Icc.mp hk).2
  have hex_sq := exact_solution_sensitivity hP_cpt ha2 ha3 hF1 hF2 hα h_emb hT hm hf hμ₀ hμ₁
    hu₀ hu₁ hk_le
  have hrom_sq := pod_solution_sensitivity hP_cpt ha2 ha3 hF1 hF2 hα h_emb hT hm hstab W hμ₀ hμ₁
    hU₀ hU₁ hk_le
  have hex_le : ‖ι (u₀ (timeNode T m k) - u₁ (timeNode T m k))‖ ≤ Real.sqrt A_ex * ρ := by
    have h1 : ‖ι (u₀ (timeNode T m k) - u₁ (timeNode T m k))‖ ^ 2 ≤ A_ex * ρ ^ 2 := by
      calc ‖ι (u₀ (timeNode T m k) - u₁ (timeNode T m k))‖ ^ 2
          ≤ Λ_P * ρ ^ 2 * Real.exp (E_P * T) *
              ∫ s in (0 : ℝ)..T, Real.exp (-(E_P * s)) * (1 + ‖u₀ s‖ ^ 2) := hex_sq
        _ ≤ Λ_P * ρ ^ 2 * Real.exp (E_P * T) * (T + 2 * M_ex / κ_min) :=
            mul_le_mul_of_nonneg_left hex_int_le (by positivity)
        _ = A_ex * ρ ^ 2 := by dsimp only [A_ex]; ring
    calc ‖ι (u₀ (timeNode T m k) - u₁ (timeNode T m k))‖
        = Real.sqrt (‖ι (u₀ (timeNode T m k) - u₁ (timeNode T m k))‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (A_ex * ρ ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt A_ex * ρ := by rw [Real.sqrt_mul hAex_nn, Real.sqrt_sq hρ_nn]
  have hrom_le : ‖ι (U₀ k - U₁ k)‖ ≤ Real.sqrt A_rom * ρ := by
    have h1 : ‖ι (U₀ k - U₁ k)‖ ^ 2 ≤ A_rom * ρ ^ 2 := by
      calc ‖ι (U₀ k - U₁ k)‖ ^ 2
          ≤ Λ_P * ρ ^ 2 * Real.exp (2 * E_P * T) * timeStep T m *
              ∑ q ∈ Finset.Icc 1 m,
                Real.exp (2 * E_P * ((1 - (q : ℝ)) * timeStep T m)) * (‖U₀ q‖ ^ 2 + 1) :=
            hrom_sq
        _ ≤ Λ_P * ρ ^ 2 * Real.exp (2 * E_P * T) * (T + 2 * M_rom / κ_min) := by
            rw [mul_assoc (Λ_P * ρ ^ 2 * Real.exp (2 * E_P * T))]
            exact mul_le_mul_of_nonneg_left hrom_sum_le (by positivity)
        _ = A_rom * ρ ^ 2 := by dsimp only [A_rom]; ring
    calc ‖ι (U₀ k - U₁ k)‖
        = Real.sqrt (‖ι (U₀ k - U₁ k)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (A_rom * ρ ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt A_rom * ρ := by rw [Real.sqrt_mul hArom_nn, Real.sqrt_sq hρ_nn]
  have hsplit : ι (u₁ (timeNode T m k) - U₁ k) =
      ι (u₁ (timeNode T m k) - u₀ (timeNode T m k)) + ι (u₀ (timeNode T m k) - U₀ k) +
        ι (U₀ k - U₁ k) := by
    rw [← map_add, ← map_add]; congr 1; abel
  have htri : ‖ι (u₁ (timeNode T m k) - U₁ k)‖ ≤
      ‖ι (u₀ (timeNode T m k) - u₁ (timeNode T m k))‖ +
        ‖ι (u₀ (timeNode T m k) - U₀ k)‖ + ‖ι (U₀ k - U₁ k)‖ := by
    rw [hsplit]
    have hrev : ‖ι (u₁ (timeNode T m k) - u₀ (timeNode T m k))‖ =
        ‖ι (u₀ (timeNode T m k) - u₁ (timeNode T m k))‖ := by
      rw [← neg_sub (u₀ (timeNode T m k)), map_neg, norm_neg]
    have hstep1 : ‖ι (u₁ (timeNode T m k) - u₀ (timeNode T m k)) +
            ι (u₀ (timeNode T m k) - U₀ k) + ι (U₀ k - U₁ k)‖ ≤
        ‖ι (u₁ (timeNode T m k) - u₀ (timeNode T m k)) + ι (u₀ (timeNode T m k) - U₀ k)‖ +
          ‖ι (U₀ k - U₁ k)‖ := norm_add_le _ _
    have hstep2 : ‖ι (u₁ (timeNode T m k) - u₀ (timeNode T m k)) +
            ι (u₀ (timeNode T m k) - U₀ k)‖ ≤
        ‖ι (u₁ (timeNode T m k) - u₀ (timeNode T m k))‖ + ‖ι (u₀ (timeNode T m k) - U₀ k)‖ :=
      norm_add_le _ _
    linarith
  calc ‖ι (u₁ (timeNode T m k) - U₁ k)‖
      ≤ Real.sqrt A_ex * ρ + ‖ι (u₀ (timeNode T m k) - U₀ k)‖ + Real.sqrt A_rom * ρ := by linarith
    _ = ‖ι (u₀ (timeNode T m k) - U₀ k)‖ + c := by dsimp only [c]; rw [hC_eq]; ring

/-- Existence of a positive constant $\widehat{C} > 0$, independent of the Galerkin subspace $W$,
time-step count $m$, and parameter pair $\mu_0, \mu_1 \in \mathcal{P}$, controlling the
root-mean-square sensitivity of the Backward Euler–Galerkin approximation error in terms of
$\rho_{\mathcal{P}}(|\mu_1 - \mu_0|)$. -/
theorem pod_parametric_sensitivity
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Set ℝ} {ι : V →L[ℝ] H} {a : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → V → H} {f : ℝ → H}
    {φ : V} {T : ℝ} {κ L_F ωa ωF : ℝ → ℝ} {α : ℝ}
    (hP_cpt : IsCompact P) (hP_ne : P.Nonempty) (ha2 : IsBilinearCoercive P a κ)
    (ha3 : IsBilinearParamCont P a ωa) (hF1 : IsCrossSpaceLipschitz P F L_F)
    (hF2 : IsNonlinearParamCont P F ωF) (hα : 0 < α)
    (h_emb : ∀ v : V, ‖ι v‖ ^ 2 ≤ α * ‖v‖ ^ 2)
    (hT : 0 < T) (hf : ContinuousOn f (Icc 0 T)) :
    ∃ C_hat > 0, ∀ (m : ℕ), 0 < m → IsSensitivityStepStable P κ L_F T m →
      ∀ (W : Submodule ℝ V) (μ₀ : ℝ), μ₀ ∈ P → ∀ (μ₁ : ℝ), μ₁ ∈ P →
      ∀ (u₀ u₁ : ℝ → V) (ut₀ ut₁ utt₀ utt₁ : ℝ → H),
      IsRegularPdeSol ι (a μ₀) (F μ₀) f φ T u₀ ut₀ utt₀ →
      IsRegularPdeSol ι (a μ₁) (F μ₁) f φ T u₁ ut₁ utt₁ →
      ∀ (U₀ U₁ : ℕ → V),
      IsPodGalerkinScheme ι (a μ₀) (F μ₀) f φ T m W U₀ →
      IsPodGalerkinScheme ι (a μ₁) (F μ₁) f φ T m W U₁ →
      Real.sqrt ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ‖ι (u₁ (timeNode T m k) - U₁ k)‖ ^ 2) ≤
        Real.sqrt ((m : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 m, ‖ι (u₀ (timeNode T m k) - U₀ k)‖ ^ 2) +
          C_hat * combinedModulus ωa ωF |μ₁ - μ₀| :=
  ⟨sensitivityConst P ι F f φ T κ L_F α,
    sensitivityConst_pos ι F f φ L_F hP_cpt hP_ne ha2.continuousOn (fun _ h ↦ ha2.pos h) hα.le hT,
    fun _ hm hstab W _ hμ₀ _ hμ₁ _ _ _ _ _ _ hu₀ hu₁ _ _ hU₀ hU₁ ↦
      pod_parametric_sensitivity_explicit hP_cpt ha2 ha3 hF1 hF2 hα h_emb hT hf hm hstab W
        hμ₀ hμ₁ hu₀ hu₁ hU₀ hU₁⟩

end MainSensitivityTheorem

end Papers.arxiv_2607_23212

end
