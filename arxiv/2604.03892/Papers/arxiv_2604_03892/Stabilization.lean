module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, Iasson Karafyllis, Luke
   Bhan, Carina Veil, "Lotka-Sharpe Neural Operators for Control of Population PDEs",
   arXiv:2604.03892 (v1), https://arxiv.org/abs/2604.03892. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03892.ControlPerturbation
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.CompactExit

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FinCases

/-!
# Stabilization with Lotka-Sharpe Neural Operator

This module formalizes the closed-loop semi-global practical asymptotic stability (SPAS) theory,
positive-control invariance, neural-operator stabilization corollary, and Lyapunov sandwich-ratio
majorization of Krstic, Karafyllis, Bhan, and Veil, *Lotka-Sharpe Neural Operators for Control of
Population PDEs* (`arXiv:2604.03892v1`, Section 6.1, Section 6.2, and Section 7.2):

## Main declarations

- `PredatorPreyController.B₁`, `PredatorPreyController.B₂`, `PredatorPreyController.mC`,
  `PredatorPreyController.MC`, `PredatorPreyController.abs_apply_zero_le_B₁`,
  `PredatorPreyController.abs_apply_one_le_B₂`, `PredatorPreyController.isCompact_Omega`,
  `PredatorPreyController.isOpen_dStarDomain`, `PredatorPreyController.mC_mul_rNorm_sq_le_V₁`,
  `PredatorPreyController.V₁_le_MC_mul_rNorm_sq`: Sublevel coordinate bounds, compactness of
  `\Omega_c`, openness of `\mathcal{D}_*`, and the quadratic sandwich `m_c r^2 \le V_1 \le M_c r^2`.
- `PredatorPreyController.cDeltaStar`, `PredatorPreyController.cZeroStar`,
  `PredatorPreyController.cZeroStar_pos`, `PredatorPreyController.mem_Ioo_cZeroStar_spec`,
  `PredatorPreyController.exists_pos_cDeltaStar_pos`, `PredatorPreyController.rMax`,
  `PredatorPreyController.rMax_mem_Ioo`: Admissible sublevel thresholds `c_\delta^*` and `c_0^*`,
  strict positivity, uniform positive-control margins, and maximum nonlinear norm `R(c)`.
- `PredatorPreyController.contDiff_closedLoopRHS`,
  `PredatorPreyController.locallyLipschitzOn_closedLoopRHS`, `PredatorPreyController.betaC`,
  `PredatorPreyController.isClassKL_betaC`, `PredatorPreyController.muC`,
  `PredatorPreyController.isClassK_muC`: Smoothness and local Lipschitz regularity of the perturbed
  closed-loop vector field and explicit `\mathcal{KL}` and `\mathcal{K}` comparison functions.
- `PredatorPreyController.spas_under_parameter_errors`,
  `PredatorPreyController.spas_under_fixed_delta_threshold`,
  `PredatorPreyController.spas_under_neural_operator`,
  `PredatorPreyController.spas_under_neural_operator_fixed_delta`: Global forward ODE existence,
  uniqueness, sublevel forward invariance, non-negative dilution control, and practical exponential
  stability under Lotka-Sharpe parameter errors and neural-operator approximations.
- `PredatorPreyController.qZero`, `PredatorPreyController.qParam`,
  `PredatorPreyController.MC_div_mC_eq`, `PredatorPreyController.MC_div_mC_le`: Exact formula and
  repaired four-branch sum majorization for `M_c / m_c`.

## Source correspondence

- `\label{eq:cdelta-star}` (`main.tex:1906–1914`): `PredatorPreyController.cDeltaStar`,
  `PredatorPreyController.cZeroStar`.
- `\label{thm-spas}` (`main.tex:1873–1935`, proof `main.tex:2242–2418`):
  `PredatorPreyController.spas_under_parameter_errors`,
  `PredatorPreyController.spas_under_fixed_delta_threshold`.
- `\label{cor-main}` (`main.tex:1941–1965`):
  `PredatorPreyController.spas_under_neural_operator`,
  `PredatorPreyController.spas_under_neural_operator_fixed_delta`.
- Sublevel sandwich constants and ratio bound (`main.tex:2380–2411`):
  `PredatorPreyController.betaC`, `PredatorPreyController.muC`, `PredatorPreyController.mC`,
  `PredatorPreyController.MC`, `PredatorPreyController.B₁`, `PredatorPreyController.B₂`,
  `PredatorPreyController.qZero`, `PredatorPreyController.qParam`,
  `PredatorPreyController.MC_div_mC_le`.
-/

@[expose] public section

namespace Papers.arxiv_2604_03892

open Filter Metric Set Topology

section SublevelSandwich

private lemma one_add_sq_le_exp_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    1 + u + u ^ 2 / 2 ≤ Real.exp u := by
  let g : ℝ → ℝ := fun x ↦ Real.exp x - (1 + x + x ^ 2 / 2)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (Real.exp x - (1 + x)) x := fun x ↦ by
    have hquad : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    exact ((Real.hasDerivAt_exp x).sub
      (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)).add hquad)).congr_deriv (by ring)
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt)
      (fun x _ ↦ by rw [(hg_deriv x).deriv]; linarith [Real.add_one_le_exp x])
  have h0 : g 0 ≤ g u := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
  dsimp [g] at h0; linarith [Real.exp_zero]

private lemma abs_le_one_add_of_exp_sub_le {u M : ℝ} (hM : 0 ≤ M)
    (hu : Real.exp u - u - 1 ≤ M) : |u| ≤ 1 + M := by
  rcases le_total u 0 with hneg | hpos
  · rw [abs_of_nonpos hneg]; linarith [Real.exp_pos u]
  · rw [abs_of_nonneg hpos]
    have hsq : u ^ 2 ≤ 2 * M := by linarith [one_add_sq_le_exp_of_nonneg hpos]
    exact le_of_sq_le_sq (by nlinarith : u ^ 2 ≤ (1 + M) ^ 2) (by linarith)

private lemma hasDerivAt_exp_lin (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp y - y - 1) (Real.exp x - 1) x :=
  (((Real.hasDerivAt_exp x).sub (hasDerivAt_id' x)).sub_const 1).congr_deriv (by ring)

private lemma hasDerivAt_exp_quad (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 / 2) * a * (Real.exp y - 1) ^ 2)
      (a * Real.exp x * (Real.exp x - 1)) x := by
  have heq : (fun y : ℝ ↦ (1 / 2) * a * (Real.exp y - 1) ^ 2) =
      fun y : ℝ ↦ (1 / 2) * a * (Real.exp (2 * y) - 2 * Real.exp y + 1) := by
    ext y; rw [show 2 * y = y + y by ring, Real.exp_add]; ring
  rw [heq]
  have h2x : HasDerivAt (fun y : ℝ ↦ Real.exp (2 * y)) (Real.exp (2 * x) * 2) x :=
    ((hasDerivAt_id' x).const_mul 2).exp.congr_deriv (by ring)
  exact (((h2x.sub ((Real.hasDerivAt_exp x).const_mul 2)).add_const 1).const_mul
    ((1 / 2) * a)).congr_deriv (by rw [show 2 * x = x + x by ring, Real.exp_add]; ring)

private lemma exp_sub_sandwich {u B : ℝ} (hB : 0 ≤ B) (hu : |u| ≤ B) :
    (1 / 2) * Real.exp (-3 * B) * (Real.exp u - 1) ^ 2 ≤ Real.exp u - u - 1 ∧
      Real.exp u - u - 1 ≤ (1 / 2) * Real.exp (3 * B) * (Real.exp u - 1) ^ 2 := by
  obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp hu
  let fLow : ℝ → ℝ := fun x ↦ (Real.exp x - x - 1) - (1 / 2) * Real.exp (-B) * (Real.exp x - 1) ^ 2
  have hfLow_deriv : ∀ x : ℝ,
      HasDerivAt fLow ((Real.exp x - 1) * (1 - Real.exp (x - B))) x := fun x ↦
    ((hasDerivAt_exp_lin x).sub (hasDerivAt_exp_quad (Real.exp (-B)) x)).congr_deriv
      (by rw [sub_eq_add_neg x B, Real.exp_add]; ring)
  have hlow_B : (1 / 2) * Real.exp (-B) * (Real.exp u - 1) ^ 2 ≤ Real.exp u - u - 1 := by
    suffices h0 : fLow 0 ≤ fLow u by dsimp [fLow] at h0; rw [Real.exp_zero] at h0; linarith
    rcases le_total u 0 with hneg | hpos
    · refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun x _ ↦ (hfLow_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hfLow_deriv x).differentiableAt.differentiableWithinAt) (fun x hx ↦ ?_)
        hneg (le_rfl : (0 : ℝ) ∈ Iic 0) hneg
      rw [interior_Iic, mem_Iio] at hx; rw [(hfLow_deriv x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.exp_le_one_iff.mpr hx.le])
        (by linarith [Real.exp_le_one_iff.mpr (by linarith : x - B ≤ 0)])
    · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 B)
        (fun x _ ↦ (hfLow_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hfLow_deriv x).differentiableAt.differentiableWithinAt) (fun x hx ↦ ?_)
        ⟨le_rfl, hB⟩ ⟨hpos, hu_hi⟩ hpos
      rw [interior_Icc] at hx; rw [(hfLow_deriv x).deriv]
      exact mul_nonneg (by linarith [Real.one_le_exp hx.1.le])
        (by linarith [Real.exp_le_one_iff.mpr (by linarith [hx.2] : x - B ≤ 0)])
  let fHigh : ℝ → ℝ := fun x ↦ (1 / 2) * Real.exp B * (Real.exp x - 1) ^ 2 - (Real.exp x - x - 1)
  have hfHigh_deriv : ∀ x : ℝ,
      HasDerivAt fHigh ((Real.exp x - 1) * (Real.exp (x + B) - 1)) x := fun x ↦
    ((hasDerivAt_exp_quad (Real.exp B) x).sub (hasDerivAt_exp_lin x)).congr_deriv
      (by rw [Real.exp_add]; ring)
  have hhigh_B : Real.exp u - u - 1 ≤ (1 / 2) * Real.exp B * (Real.exp u - 1) ^ 2 := by
    suffices h0 : fHigh 0 ≤ fHigh u by dsimp [fHigh] at h0; rw [Real.exp_zero] at h0; linarith
    rcases le_total u 0 with hneg | hpos
    · refine antitoneOn_of_deriv_nonpos (convex_Icc (-B) 0)
        (fun x _ ↦ (hfHigh_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hfHigh_deriv x).differentiableAt.differentiableWithinAt) (fun x hx ↦ ?_)
        ⟨hu_lo, hneg⟩ ⟨by linarith, le_rfl⟩ hneg
      rw [interior_Icc] at hx; rw [(hfHigh_deriv x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.exp_le_one_iff.mpr hx.2.le])
        (by linarith [Real.one_le_exp (by linarith [hx.1] : 0 ≤ x + B)])
    · refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ ↦ (hfHigh_deriv x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hfHigh_deriv x).differentiableAt.differentiableWithinAt) (fun x hx ↦ ?_)
        (le_rfl : (0 : ℝ) ∈ Ici 0) hpos hpos
      rw [interior_Ici, mem_Ioi] at hx; rw [(hfHigh_deriv x).deriv]
      exact mul_nonneg (by linarith [Real.one_le_exp hx.le])
        (by linarith [Real.one_le_exp (by linarith [hx] : 0 ≤ x + B)])
  exact ⟨(mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
      (sq_nonneg _)).trans hlow_B,
    hhigh_B.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
      (sq_nonneg _))⟩

namespace PredatorPreyController

/-- First coordinate bound constant `B_1(c) = 1 + c / a` on `\Omega_c`. -/
noncomputable def B₁ {A : ℝ} (c : PredatorPreyController A) (lv : ℝ) : ℝ :=
  1 + lv / c.aParam

/-- Defining formula for `B₁`. -/
theorem B₁_def {A : ℝ} (c : PredatorPreyController A) (lv : ℝ) :
    c.B₁ lv = 1 + lv / c.aParam := rfl

/-- Lower bound `1 \le B_1(c)` for `0 \le c`. -/
theorem one_le_B₁ {A : ℝ} (c : PredatorPreyController A) {lv : ℝ} (hlv : 0 ≤ lv) :
    1 ≤ c.B₁ lv := by rw [B₁_def]; linarith [div_nonneg hlv c.aParam_pos.le]

/-- Strict positivity `0 < B_1(c)` for `0 \le c`. -/
theorem B₁_pos {A : ℝ} (c : PredatorPreyController A) {lv : ℝ} (hlv : 0 ≤ lv) :
    0 < c.B₁ lv := lt_of_lt_of_le zero_lt_one (c.one_le_B₁ hlv)

/-- Second coordinate bound constant `B_2(c) = 1 + c / ((1 + \varepsilon) b)` on `\Omega_c`. -/
noncomputable def B₂ {A : ℝ} (c : PredatorPreyController A) (lv : ℝ) : ℝ :=
  1 + lv / ((1 + c.ε) * c.bParam)

/-- Defining formula for `B₂`. -/
theorem B₂_def {A : ℝ} (c : PredatorPreyController A) (lv : ℝ) :
    c.B₂ lv = 1 + lv / ((1 + c.ε) * c.bParam) := rfl

/-- Lower bound `1 \le B_2(c)` for `0 \le c`. -/
theorem one_le_B₂ {A : ℝ} (c : PredatorPreyController A) {lv : ℝ} (hlv : 0 ≤ lv) :
    1 ≤ c.B₂ lv := by
  rw [B₂_def]; linarith [div_nonneg hlv (mul_pos c.one_add_ε_pos c.bParam_pos).le]

/-- Strict positivity `0 < B_2(c)` for `0 \le c`. -/
theorem B₂_pos {A : ℝ} (c : PredatorPreyController A) {lv : ℝ} (hlv : 0 ≤ lv) :
    0 < c.B₂ lv := lt_of_lt_of_le zero_lt_one (c.one_le_B₂ hlv)

/-- Lower quadratic sandwich constant
`m_c = \frac{1}{2} \min\{e^{-3 B_1(c)} / a, (1 + \varepsilon) e^{-3 B_2(c)} / b\}`. -/
noncomputable def mC {A : ℝ} (c : PredatorPreyController A) (lv : ℝ) : ℝ :=
  (1 / 2) * min (Real.exp (-3 * c.B₁ lv) / c.aParam)
    ((1 + c.ε) * Real.exp (-3 * c.B₂ lv) / c.bParam)

/-- Defining formula for `mC`. -/
theorem mC_def {A : ℝ} (c : PredatorPreyController A) (lv : ℝ) :
    c.mC lv = (1 / 2) * min (Real.exp (-3 * c.B₁ lv) / c.aParam)
      ((1 + c.ε) * Real.exp (-3 * c.B₂ lv) / c.bParam) := rfl

/-- Strict positivity `0 < m_c`. -/
theorem mC_pos {A : ℝ} (c : PredatorPreyController A) (lv : ℝ) : 0 < c.mC lv := by
  rw [mC_def]; exact mul_pos (by norm_num) (lt_min (div_pos (Real.exp_pos _) c.aParam_pos)
    (div_pos (mul_pos c.one_add_ε_pos (Real.exp_pos _)) c.bParam_pos))

/-- Upper quadratic sandwich constant
`M_c = \frac{1}{2} \max\{e^{3 B_1(c)} / a, (1 + \varepsilon) e^{3 B_2(c)} / b\}`. -/
noncomputable def MC {A : ℝ} (c : PredatorPreyController A) (lv : ℝ) : ℝ :=
  (1 / 2) * max (Real.exp (3 * c.B₁ lv) / c.aParam)
    ((1 + c.ε) * Real.exp (3 * c.B₂ lv) / c.bParam)

/-- Defining formula for `MC`. -/
theorem MC_def {A : ℝ} (c : PredatorPreyController A) (lv : ℝ) :
    c.MC lv = (1 / 2) * max (Real.exp (3 * c.B₁ lv) / c.aParam)
      ((1 + c.ε) * Real.exp (3 * c.B₂ lv) / c.bParam) := rfl

/-- Strict positivity `0 < M_c`. -/
theorem MC_pos {A : ℝ} (c : PredatorPreyController A) (lv : ℝ) : 0 < c.MC lv := by
  rw [MC_def]
  exact mul_pos (by norm_num) (lt_max_of_lt_left (div_pos (Real.exp_pos _) c.aParam_pos))

/-- Ordering `m_c \le M_c` for `0 \le c`. -/
theorem mC_le_MC {A : ℝ} (c : PredatorPreyController A) {lv : ℝ} (hlv : 0 ≤ lv) :
    c.mC lv ≤ c.MC lv := by
  rw [mC_def, MC_def]
  have hB₁ : 0 ≤ c.B₁ lv := (c.B₁_pos hlv).le
  have hle : Real.exp (-3 * c.B₁ lv) / c.aParam ≤ Real.exp (3 * c.B₁ lv) / c.aParam :=
    div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) c.aParam_pos.le
  exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hle.trans (le_max_left _ _)))
    (by norm_num)

/-- Monotonicity of sublevel sets `\Omega_{c_1} \subseteq \Omega_{c_2}` for `c_1 \le c_2`. -/
theorem Omega_mono {A : ℝ} (c : PredatorPreyController A) {lv₁ lv₂ : ℝ} (hle : lv₁ ≤ lv₂) :
    c.Omega lv₁ ⊆ c.Omega lv₂ := fun _ hη ↦ c.mem_Omega_iff.mpr ((c.mem_Omega_iff.mp hη).trans hle)

/-- First coordinate bound `|\eta_1| \le B_1(c)` on `\Omega_c` (`0 \le c`). -/
theorem abs_apply_zero_le_B₁ {A : ℝ} (c : PredatorPreyController A) {lv : ℝ} (hlv : 0 ≤ lv)
    {η : EuclideanSpace ℝ (Fin 2)} (hη : η ∈ c.Omega lv) : |η 0| ≤ c.B₁ lv := by
  have hV := c.mem_Omega_iff.mp hη; rw [c.V₁_def] at hV
  have hterm₂ : 0 ≤ (1 + c.ε) * c.bParam * (Real.exp (η 1) - η 1 - 1) :=
    mul_nonneg (mul_nonneg c.one_add_ε_pos.le c.bParam_pos.le)
      (by linarith [Real.add_one_le_exp (η 1)])
  have hterm₁ : Real.exp (-η 0) - (-η 0) - 1 ≤ lv / c.aParam := by
    rw [le_div_iff₀ c.aParam_pos]; linarith
  have habs := abs_le_one_add_of_exp_sub_le (div_nonneg hlv c.aParam_pos.le) hterm₁
  rwa [abs_neg, ← B₁_def] at habs

/-- Second coordinate bound `|\eta_2| \le B_2(c)` on `\Omega_c` (`0 \le c`). -/
theorem abs_apply_one_le_B₂ {A : ℝ} (c : PredatorPreyController A) {lv : ℝ} (hlv : 0 ≤ lv)
    {η : EuclideanSpace ℝ (Fin 2)} (hη : η ∈ c.Omega lv) : |η 1| ≤ c.B₂ lv := by
  have hV := c.mem_Omega_iff.mp hη; rw [c.V₁_def] at hV
  have hterm₁ : 0 ≤ c.aParam * (Real.exp (-η 0) + η 0 - 1) :=
    mul_nonneg c.aParam_pos.le (by linarith [Real.add_one_le_exp (-η 0)])
  have hden : 0 < (1 + c.ε) * c.bParam := mul_pos c.one_add_ε_pos c.bParam_pos
  have hterm₂ : Real.exp (η 1) - η 1 - 1 ≤ lv / ((1 + c.ε) * c.bParam) := by
    rw [le_div_iff₀ hden]; linarith
  rw [B₂_def]; exact abs_le_one_add_of_exp_sub_le (div_nonneg hlv hden.le) hterm₂

/-- Compactness of every sublevel set `\Omega_c` in `\mathbb{R}^2`. -/
theorem isCompact_Omega {A : ℝ} (c : PredatorPreyController A) (lv : ℝ) :
    IsCompact (c.Omega lv) := by
  rcases lt_or_ge lv 0 with hneg | hlv
  · convert isCompact_empty
    ext η; simp only [c.mem_Omega_iff, mem_empty_iff_false, iff_false]; linarith [c.V₁_nonneg η]
  · refine Metric.isCompact_of_isClosed_isBounded (c.isClosed_Omega lv)
      (isBounded_iff_forall_norm_le.mpr ⟨c.B₁ lv + c.B₂ lv, fun η hη ↦ ?_⟩)
    have h0 := c.abs_apply_zero_le_B₁ hlv hη
    have h1 := c.abs_apply_one_le_B₂ hlv hη
    refine le_of_sq_le_sq ?_ (add_nonneg (c.B₁_pos hlv).le (c.B₂_pos hlv).le)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (η 0), abs_nonneg (η 1)]

/-- Openness of the domain `\mathcal{D}_* = \{\eta \in \mathbb{R}^2 : r(\eta) < \min\{a, b\}\}`. -/
theorem isOpen_dStarDomain {A : ℝ} (c : PredatorPreyController A) : IsOpen c.dStarDomain := by
  rw [show c.dStarDomain = {η | c.rNorm η < min c.aParam c.bParam} from
    Set.ext fun _ ↦ c.mem_dStarDomain_iff]
  exact isOpen_lt c.continuous_rNorm continuous_const

/-- Lower quadratic bound `m_c r(\eta)^2 \le V_1(\eta)` on `\Omega_c` (`0 \le c`). -/
theorem mC_mul_rNorm_sq_le_V₁ {A : ℝ} (c : PredatorPreyController A) {lv : ℝ} (hlv : 0 ≤ lv)
    {η : EuclideanSpace ℝ (Fin 2)} (hη : η ∈ c.Omega lv) :
    c.mC lv * c.rNorm η ^ 2 ≤ c.V₁ η := by
  have hs₁ := (exp_sub_sandwich (c.B₁_pos hlv).le
    (by rw [abs_neg]; exact c.abs_apply_zero_le_B₁ hlv hη)).1
  have hs₂ := (exp_sub_sandwich (c.B₂_pos hlv).le (c.abs_apply_one_le_B₂ hlv hη)).1
  have hm₁ := mul_le_mul_of_nonneg_left hs₁ c.aParam_pos.le
  have hm₂ := mul_le_mul_of_nonneg_left hs₂ (mul_pos c.one_add_ε_pos c.bParam_pos).le
  have hid₁ : c.aParam * ((1 / 2) * Real.exp (-3 * c.B₁ lv) * (Real.exp (-η 0) - 1) ^ 2) =
      (1 / 2) * (Real.exp (-3 * c.B₁ lv) / c.aParam) * c.φ₁ (η 0) ^ 2 := by
    rw [c.φ₁_def]; field_simp [c.aParam_pos.ne']; ring
  have hid₂ : (1 + c.ε) * c.bParam *
        ((1 / 2) * Real.exp (-3 * c.B₂ lv) * (Real.exp (η 1) - 1) ^ 2) =
      (1 / 2) * ((1 + c.ε) * Real.exp (-3 * c.B₂ lv) / c.bParam) * c.φ₂ (η 1) ^ 2 := by
    rw [c.φ₂_def]; field_simp [c.bParam_pos.ne']
  rw [hid₁] at hm₁; rw [hid₂] at hm₂; rw [c.V₁_def, c.rNorm_sq, c.mC_def]
  have hl := min_le_left (Real.exp (-3 * c.B₁ lv) / c.aParam)
    ((1 + c.ε) * Real.exp (-3 * c.B₂ lv) / c.bParam)
  have hr := min_le_right (Real.exp (-3 * c.B₁ lv) / c.aParam)
    ((1 + c.ε) * Real.exp (-3 * c.B₂ lv) / c.bParam)
  nlinarith [sq_nonneg (c.φ₁ (η 0)), sq_nonneg (c.φ₂ (η 1))]

/-- Upper quadratic bound `V_1(\eta) \le M_c r(\eta)^2` on `\Omega_c` (`0 \le c`). -/
theorem V₁_le_MC_mul_rNorm_sq {A : ℝ} (c : PredatorPreyController A) {lv : ℝ} (hlv : 0 ≤ lv)
    {η : EuclideanSpace ℝ (Fin 2)} (hη : η ∈ c.Omega lv) :
    c.V₁ η ≤ c.MC lv * c.rNorm η ^ 2 := by
  have hs₁ := (exp_sub_sandwich (c.B₁_pos hlv).le
    (by rw [abs_neg]; exact c.abs_apply_zero_le_B₁ hlv hη)).2
  have hs₂ := (exp_sub_sandwich (c.B₂_pos hlv).le (c.abs_apply_one_le_B₂ hlv hη)).2
  have hm₁ := mul_le_mul_of_nonneg_left hs₁ c.aParam_pos.le
  have hm₂ := mul_le_mul_of_nonneg_left hs₂ (mul_pos c.one_add_ε_pos c.bParam_pos).le
  have hid₁ : c.aParam * ((1 / 2) * Real.exp (3 * c.B₁ lv) * (Real.exp (-η 0) - 1) ^ 2) =
      (1 / 2) * (Real.exp (3 * c.B₁ lv) / c.aParam) * c.φ₁ (η 0) ^ 2 := by
    rw [c.φ₁_def]; field_simp [c.aParam_pos.ne']; ring
  have hid₂ : (1 + c.ε) * c.bParam *
        ((1 / 2) * Real.exp (3 * c.B₂ lv) * (Real.exp (η 1) - 1) ^ 2) =
      (1 / 2) * ((1 + c.ε) * Real.exp (3 * c.B₂ lv) / c.bParam) * c.φ₂ (η 1) ^ 2 := by
    rw [c.φ₂_def]; field_simp [c.bParam_pos.ne']
  rw [hid₁] at hm₁; rw [hid₂] at hm₂; rw [c.V₁_def, c.rNorm_sq, c.MC_def]
  have hl := le_max_left (Real.exp (3 * c.B₁ lv) / c.aParam)
    ((1 + c.ε) * Real.exp (3 * c.B₂ lv) / c.bParam)
  have hr := le_max_right (Real.exp (3 * c.B₁ lv) / c.aParam)
    ((1 + c.ε) * Real.exp (3 * c.B₂ lv) / c.bParam)
  nlinarith [sq_nonneg (c.φ₁ (η 0)), sq_nonneg (c.φ₂ (η 1))]

/-- Positive definiteness `V_1(\eta) = 0 \leftrightarrow \eta = 0`. -/
theorem V₁_eq_zero_iff {A : ℝ} (c : PredatorPreyController A) (η : EuclideanSpace ℝ (Fin 2)) :
    c.V₁ η = 0 ↔ η = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ c.V₁_zero⟩
  have hlow := c.mC_mul_rNorm_sq_le_V₁ le_rfl (c.mem_Omega_iff.mpr h.le); rw [h] at hlow
  have hsq0 : c.rNorm η ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hlow (c.mC_pos 0)
  exact (c.rNorm_eq_zero_iff η).mp
    (le_antisymm (by nlinarith [c.rNorm_nonneg η]) (c.rNorm_nonneg η))

end PredatorPreyController

end SublevelSandwich

section AdmissibleThresholds

namespace PredatorPreyController

/-- Continuity of the nominal feedback law `u_{\mathrm{nom}}(\eta)`. -/
@[continuity, fun_prop]
theorem continuous_uNom {A : ℝ} (c : PredatorPreyController A) : Continuous c.uNom := by
  have h0 : Continuous fun η : EuclideanSpace ℝ (Fin 2) ↦ η 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous fun η : EuclideanSpace ℝ (Fin 2) ↦ η 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have heq : c.uNom = fun η : EuclideanSpace ℝ (Fin 2) ↦
      c.model.ζ₂ - c.aParam + c.β * (c.aParam * (1 - Real.exp (-η 0)) +
        (1 + c.ε) * (c.bParam * (Real.exp (η 1) - 1))) := by
    ext η; rw [c.uNom_eq_phi, c.φ₁_def, c.φ₂_def]
  rw [heq]; fun_prop

private lemma bddAbove_of_subset_dStarDomain {A : ℝ} (c : PredatorPreyController A)
    {S : Set ℝ} (hS : ∀ lv ∈ S, c.Omega lv ⊆ c.dStarDomain) : BddAbove S := by
  let η₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  refine ⟨c.V₁ η₁, fun lv hlv ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have hd : c.rNorm η₁ < min c.aParam c.bParam :=
    c.mem_dStarDomain_iff.mp (hS lv hlv (c.mem_Omega_iff.mpr hgt.le))
  have hφ₂ : c.bParam ≤ c.φ₂ (η₁ 1) := by
    rw [c.φ₂_def, show η₁ 1 = 1 by simp [η₁]]
    nlinarith [c.bParam_pos, Real.add_one_le_exp (1 : ℝ)]
  have hr : c.bParam ≤ c.rNorm η₁ := le_of_sq_le_sq
    (by rw [c.rNorm_sq, show η₁ 0 = 0 by simp [η₁], c.φ₁_zero]; nlinarith [c.bParam_pos])
    (c.rNorm_nonneg η₁)
  linarith [min_le_right c.aParam c.bParam]

/-- Perturbed admissible sublevel threshold
`c_\delta^* = \sup\{c > 0 : \Omega_c \subseteq \mathcal{D}_* \land
\forall \eta \in \Omega_c, \forall |e_1| + |e_2| \le \delta, 0 \le \hat u(\eta, e_1, e_2)\}`. -/
noncomputable def cDeltaStar {A : ℝ} (c : PredatorPreyController A) (δ : ℝ) : ℝ :=
  sSup {lv : ℝ | 0 < lv ∧ c.Omega lv ⊆ c.dStarDomain ∧
    ∀ η ∈ c.Omega lv, ∀ e₁ e₂ : ℝ, |e₁| + |e₂| ≤ δ → 0 ≤ c.uApprox e₁ e₂ η}

/-- Defining formula for `cDeltaStar`. -/
theorem cDeltaStar_def {A : ℝ} (c : PredatorPreyController A) (δ : ℝ) :
    c.cDeltaStar δ = sSup {lv : ℝ | 0 < lv ∧ c.Omega lv ⊆ c.dStarDomain ∧
      ∀ η ∈ c.Omega lv, ∀ e₁ e₂ : ℝ, |e₁| + |e₂| ≤ δ → 0 ≤ c.uApprox e₁ e₂ η} := rfl

/-- Nominal admissible sublevel threshold
`c_0^* = \sup\{c > 0 : \Omega_c \subseteq \mathcal{D}_* \land
\forall \eta \in \Omega_c, 0 < u_{\mathrm{nom}}(\eta)\}`. -/
noncomputable def cZeroStar {A : ℝ} (c : PredatorPreyController A) : ℝ :=
  sSup {lv : ℝ | 0 < lv ∧ c.Omega lv ⊆ c.dStarDomain ∧ ∀ η ∈ c.Omega lv, 0 < c.uNom η}

/-- Defining formula for `cZeroStar`. -/
theorem cZeroStar_def {A : ℝ} (c : PredatorPreyController A) :
    c.cZeroStar =
      sSup {lv : ℝ | 0 < lv ∧ c.Omega lv ⊆ c.dStarDomain ∧ ∀ η ∈ c.Omega lv, 0 < c.uNom η} := rfl

/-- Strict positivity of the nominal admissible sublevel threshold `0 < c_0^*`. -/
theorem cZeroStar_pos {A : ℝ} (c : PredatorPreyController A) : 0 < c.cZeroStar := by
  let U₀ : Set (EuclideanSpace ℝ (Fin 2)) := c.dStarDomain ∩ {η | 0 < c.uNom η}
  have hU₀_open : IsOpen U₀ :=
    c.isOpen_dStarDomain.inter (isOpen_lt continuous_const c.continuous_uNom)
  have h0U₀ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U₀ :=
    ⟨c.zero_mem_dStarDomain, show 0 < c.uNom 0 by rw [c.uNom_zero]; exact c.uStar_pos⟩
  let K : Set (EuclideanSpace ℝ (Fin 2)) := c.Omega 1 \ U₀
  have hK_comp : IsCompact K := (c.isCompact_Omega 1).diff hU₀_open
  have hex : ∃ lv > 0, c.Omega lv ⊆ U₀ := by
    rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
    · exact ⟨1, zero_lt_one, Set.sdiff_eq_empty.mp hK_emp⟩
    · obtain ⟨η_min, hη_min, hmin⟩ := hK_comp.exists_isMinOn hK_ne c.continuous_V₁.continuousOn
      have hη_ne : η_min ≠ 0 := fun h0 ↦ hη_min.2 (h0 ▸ h0U₀)
      have hV_pos : 0 < c.V₁ η_min :=
        lt_of_le_of_ne (c.V₁_nonneg η_min)
          (Ne.symm ((not_congr (c.V₁_eq_zero_iff η_min)).mpr hη_ne))
      refine ⟨min 1 (c.V₁ η_min / 2), lt_min zero_lt_one (half_pos hV_pos), fun η hη ↦ ?_⟩
      by_contra hnot
      have hle_min : c.V₁ η_min ≤ c.V₁ η := hmin ⟨c.Omega_mono (min_le_left _ _) hη, hnot⟩
      linarith [(c.mem_Omega_iff.mp hη).trans (min_le_right _ _)]
  obtain ⟨lv, hlv_pos, hlv_sub⟩ := hex
  let S₀ := {r : ℝ | 0 < r ∧ c.Omega r ⊆ c.dStarDomain ∧ ∀ η ∈ c.Omega r, 0 < c.uNom η}
  have hmem : lv ∈ S₀ := ⟨hlv_pos, fun η h ↦ (hlv_sub h).1, fun η h ↦ (hlv_sub h).2⟩
  rw [cZeroStar_def]
  exact hlv_pos.trans_le (le_csSup (c.bddAbove_of_subset_dStarDomain fun _ hr ↦ hr.2.1) hmem)

/-- Every sublevel `c \in (0, c_0^*)` lies inside `\mathcal{D}_*` and enjoys a uniform positive
lower bound `u_{\min} > 0` on `u_{\mathrm{nom}}`. -/
theorem mem_Ioo_cZeroStar_spec {A : ℝ} (c : PredatorPreyController A) {lv : ℝ}
    (hlv : lv ∈ Ioo 0 c.cZeroStar) :
    c.Omega lv ⊆ c.dStarDomain ∧ ∃ uMin > 0, ∀ η ∈ c.Omega lv, uMin ≤ c.uNom η := by
  let S₀ := {r : ℝ | 0 < r ∧ c.Omega r ⊆ c.dStarDomain ∧ ∀ η ∈ c.Omega r, 0 < c.uNom η}
  have hne : S₀.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hc0 : c.cZeroStar = 0 := by dsimp [S₀] at hemp; rw [cZeroStar_def, hemp, Real.sSup_empty]
    linarith [hlv.1, hlv.2]
  obtain ⟨lv', hlv'_mem, hlt⟩ := exists_lt_of_lt_csSup hne (c.cZeroStar_def ▸ hlv.2)
  have hsub_Omega : c.Omega lv ⊆ c.Omega lv' := c.Omega_mono hlt.le
  obtain ⟨η_min, hη_min, hmin⟩ := (c.isCompact_Omega lv).exists_isMinOn
    ⟨0, c.zero_mem_Omega hlv.1.le⟩ c.continuous_uNom.continuousOn
  exact ⟨hsub_Omega.trans hlv'_mem.2.1, c.uNom η_min, hlv'_mem.2.2 η_min (hsub_Omega hη_min),
    fun η hη ↦ hmin hη⟩

/-- Every sublevel `c \in (0, c_\delta^*)` lies inside `\mathcal{D}_*` and maintains non-negative
approximate control `0 \le \hat u(\eta, e_1, e_2)` for all `|e_1| + |e_2| \le \delta`. -/
theorem mem_Ioo_cDeltaStar_spec {A : ℝ} (c : PredatorPreyController A) {δ lv : ℝ}
    (hlv : lv ∈ Ioo 0 (c.cDeltaStar δ)) :
    c.Omega lv ⊆ c.dStarDomain ∧
      ∀ η ∈ c.Omega lv, ∀ e₁ e₂ : ℝ, |e₁| + |e₂| ≤ δ → 0 ≤ c.uApprox e₁ e₂ η := by
  let Sδ := {r : ℝ | 0 < r ∧ c.Omega r ⊆ c.dStarDomain ∧
    ∀ η ∈ c.Omega r, ∀ e₁ e₂ : ℝ, |e₁| + |e₂| ≤ δ → 0 ≤ c.uApprox e₁ e₂ η}
  have hne : Sδ.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hc0 : c.cDeltaStar δ = 0 := by
      dsimp [Sδ] at hemp; rw [cDeltaStar_def, hemp, Real.sSup_empty]
    linarith [hlv.1, hlv.2]
  obtain ⟨lv', hlv'_mem, hlt⟩ := exists_lt_of_lt_csSup hne (c.cDeltaStar_def δ ▸ hlv.2)
  have hsub : c.Omega lv ⊆ c.Omega lv' := c.Omega_mono hlt.le
  exact ⟨hsub.trans hlv'_mem.2.1, fun η hη ↦ hlv'_mem.2.2 η (hsub hη)⟩

/-- Maximum nonlinear coordinate norm `R(c) = \sup_{\eta \in \Omega_c} r(\eta)`. -/
noncomputable def rMax {A : ℝ} (c : PredatorPreyController A) (lv : ℝ) : ℝ :=
  sSup (c.rNorm '' c.Omega lv)

/-- Defining formula for `rMax`. -/
theorem rMax_def {A : ℝ} (c : PredatorPreyController A) (lv : ℝ) :
    c.rMax lv = sSup (c.rNorm '' c.Omega lv) := rfl

/-- Pointwise bound `r(\eta) \le R(c)` for all `\eta \in \Omega_c`. -/
theorem rNorm_le_rMax {A : ℝ} (c : PredatorPreyController A) {lv : ℝ}
    {η : EuclideanSpace ℝ (Fin 2)} (hη : η ∈ c.Omega lv) : c.rNorm η ≤ c.rMax lv :=
  le_csSup (((c.isCompact_Omega lv).image c.continuous_rNorm).bddAbove) ⟨η, hη, rfl⟩

/-- When `0 < c` and `\Omega_c \subseteq \mathcal{D}_*`, the maximum nonlinear norm satisfies
`0 < R(c)` and `R(c) < \min\{a, b\}`. -/
theorem rMax_mem_Ioo {A : ℝ} (c : PredatorPreyController A) {lv : ℝ}
    (hlv : 0 < lv) (hsub : c.Omega lv ⊆ c.dStarDomain) :
    0 < c.rMax lv ∧ c.rMax lv < min c.aParam c.bParam := by
  refine ⟨?_, ?_⟩
  · let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hγ_cont : Continuous fun s : ℝ ↦ c.V₁ (γ s) :=
      c.continuous_V₁.comp (continuous_id.smul continuous_const)
    have hγ0 : c.V₁ (γ 0) = 0 := by simp [γ]
    obtain ⟨ρ, hρ_pos, hρ⟩ :=
      Metric.continuousAt_iff.mp (hγ_cont.continuousAt (x := 0)) (lv / 2) (half_pos hlv)
    have hs₀_pos : 0 < ρ / 2 := half_pos hρ_pos
    have hdist : dist (ρ / 2) 0 < ρ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs₀_pos]; exact half_lt_self hρ_pos
    have hV_lt : c.V₁ (γ (ρ / 2)) < lv := by
      linarith [(abs_lt.mp (by simpa [Real.dist_eq, hγ0] using hρ hdist)).2]
    have hne : γ (ρ / 2) ≠ 0 := fun h0 ↦ hs₀_pos.ne' (by simpa [γ] using congrArg (fun v ↦ v 1) h0)
    exact (lt_of_le_of_ne (c.rNorm_nonneg _)
      (Ne.symm ((not_congr (c.rNorm_eq_zero_iff _)).mpr hne))).trans_le
      (c.rNorm_le_rMax (c.mem_Omega_iff.mpr hV_lt.le))
  · obtain ⟨η_max, hη_max, hmax⟩ := (c.isCompact_Omega lv).exists_isMaxOn
      ⟨0, c.zero_mem_Omega hlv.le⟩ c.continuous_rNorm.continuousOn
    have hle : c.rMax lv ≤ c.rNorm η_max := by
      rw [rMax_def]; exact csSup_le ⟨0, 0, c.zero_mem_Omega hlv.le, c.rNorm_zero⟩
        (by rintro _ ⟨η, hη, rfl⟩; exact hmax hη)
    exact hle.trans_lt (c.mem_dStarDomain_iff.mp (hsub hη_max))

/-- Non-vacuity of `c_\delta^*`: there exists `\delta_0 > 0` such that `0 < c_\delta^*` for all
`\delta \in (0, \delta_0)`. -/
theorem exists_pos_cDeltaStar_pos {A : ℝ} (c : PredatorPreyController A) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, 0 < c.cDeltaStar δ := by
  let lv₀ : ℝ := c.cZeroStar / 2
  have hlv₀_pos : 0 < lv₀ := half_pos c.cZeroStar_pos
  obtain ⟨hsub, uMin, huMin_pos, huMin⟩ :=
    c.mem_Ioo_cZeroStar_spec ⟨hlv₀_pos, half_lt_self c.cZeroStar_pos⟩
  have hR := c.rMax_mem_Ioo hlv₀_pos hsub
  obtain ⟨CR, hCR_pos, hCR⟩ := c.deltaU_bound zero_lt_one ⟨hR.1, hR.2⟩
  refine ⟨min 1 (uMin / CR), lt_min zero_lt_one (div_pos huMin_pos hCR_pos), fun δ hδ ↦ ?_⟩
  let Sδ := {r : ℝ | 0 < r ∧ c.Omega r ⊆ c.dStarDomain ∧
    ∀ η ∈ c.Omega r, ∀ e₁ e₂ : ℝ, |e₁| + |e₂| ≤ δ → 0 ≤ c.uApprox e₁ e₂ η}
  have hlv₀_Sδ : lv₀ ∈ Sδ := by
    refine ⟨hlv₀_pos, hsub, fun η hη e₁ e₂ he ↦ ?_⟩
    have hδu : CR * δ ≤ uMin := by
      have := (le_div_iff₀ hCR_pos).mp (hδ.2.le.trans (min_le_right 1 (uMin / CR))); linarith
    have hdu := hCR η (c.rNorm_le_rMax hη) e₁ e₂ (he.trans (hδ.2.le.trans (min_le_left _ _)))
    have hdecomp : c.uApprox e₁ e₂ η = c.uNom η + c.deltaU e₁ e₂ η := by
      rw [c.deltaU_def, c.uNom_def]; ring
    linarith [(abs_le.mp hdu).1, mul_le_mul_of_nonneg_left he hCR_pos.le, huMin η hη]
  rw [cDeltaStar_def]
  exact hlv₀_pos.trans_le (le_csSup (c.bddAbove_of_subset_dStarDomain fun _ hr ↦ hr.2.1) hlv₀_Sδ)

end PredatorPreyController

end AdmissibleThresholds

section ClosedLoopSmoothnessAndComparison

namespace PredatorPreyController

/-- Smoothness (`C^\infty`) of the perturbed closed-loop vector field
`\eta \mapsto \mathrm{closedLoopRHS}(e_1, e_2, \eta)` on `\mathbb{R}^2`. -/
theorem contDiff_closedLoopRHS {A : ℝ} (c : PredatorPreyController A) (e₁ e₂ : ℝ)
    {n : WithTop ℕ∞} : ContDiff ℝ n (c.closedLoopRHS e₁ e₂) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hp₀ : ContDiff ℝ n p₀ := p₀.contDiff
  have hp₁ : ContDiff ℝ n p₁ := p₁.contDiff
  have hu : ContDiff ℝ n (c.uApprox e₁ e₂) := by
    have heq : c.uApprox e₁ e₂ = fun η : EuclideanSpace ℝ (Fin 2) ↦
        c.ζHat₂ e₂ - c.aHat e₁ + c.β * ((1 + c.ε) * (c.ζHat₂ e₂ - c.ζHat₁ e₁) -
          c.ε * c.aHat e₁ - c.m₁Hat e₁ * Real.exp (-p₀ η) +
          (1 + c.ε) * c.m₂Hat e₂ * Real.exp (p₁ η)) := by
      ext η; rw [c.uApprox_def, c.SApprox_def]; rfl
    rw [heq]; fun_prop
  have hrhs : c.closedLoopRHS e₁ e₂ = fun η : EuclideanSpace ℝ (Fin 2) ↦
      (c.model.ζ₁ - c.bParam * Real.exp (p₁ η) - c.uApprox e₁ e₂ η) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (c.model.ζ₂ - c.aParam * Real.exp (-p₀ η) - c.uApprox e₁ e₂ η) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext η i; rw [c.closedLoopRHS_def, c.openLoopRHS_def]; fin_cases i <;> simp [p₀, p₁]
  rw [hrhs]; fun_prop

/-- Local Lipschitz regularity of `closedLoopRHS` across `\mathbb{R}^2`. -/
theorem locallyLipschitzOn_closedLoopRHS {A : ℝ} (c : PredatorPreyController A) (e₁ e₂ : ℝ) :
    LocallyLipschitzOn univ (c.closedLoopRHS e₁ e₂) :=
  (c.contDiff_closedLoopRHS (n := 1) e₁ e₂).contDiffOn.locallyLipschitzOn convex_univ

/-- Explicit class-`\mathcal{KL}` transient decay function
`\beta_c(s, t) = \sqrt{M_c / m_c} \, e^{-(\lambda_* / (4 M_c)) t} \, s`. -/
noncomputable def betaC {A : ℝ} (c : PredatorPreyController A) (lv : ℝ) (s t : ℝ) : ℝ :=
  Real.sqrt (c.MC lv / c.mC lv) * Real.exp (-(c.lambdaStar / (4 * c.MC lv)) * t) * s

/-- Defining formula for `betaC`. -/
theorem betaC_def {A : ℝ} (c : PredatorPreyController A) (lv s t : ℝ) :
    c.betaC lv s t =
      Real.sqrt (c.MC lv / c.mC lv) * Real.exp (-(c.lambdaStar / (4 * c.MC lv)) * t) * s := rfl

/-- Membership `\beta_c \in \mathcal{KL}`. -/
theorem isClassKL_betaC {A : ℝ} (c : PredatorPreyController A) (lv : ℝ) :
    ODE.IsClassKL (c.betaC lv) := by
  have hC : 0 < Real.sqrt (c.MC lv / c.mC lv) :=
    Real.sqrt_pos.mpr (div_pos (c.MC_pos lv) (c.mC_pos lv))
  have hrate : 0 < c.lambdaStar / (4 * c.MC lv) :=
    div_pos c.lambdaStar_pos (mul_pos (by norm_num) (c.MC_pos lv))
  convert ODE.isClassKL_mul_exp hC hrate using 1
  ext s t; rw [betaC_def]; ring

/-- Explicit class-`\mathcal{K}` asymptotic gain function
`\mu_c(C_R, r) = (c_\varepsilon / \lambda_*) \sqrt{M_c / m_c} \, C_R \, r`. -/
noncomputable def muC {A : ℝ} (c : PredatorPreyController A) (lv CR r : ℝ) : ℝ :=
  (c.cEps / c.lambdaStar) * Real.sqrt (c.MC lv / c.mC lv) * CR * r

/-- Defining formula for `muC`. -/
theorem muC_def {A : ℝ} (c : PredatorPreyController A) (lv CR r : ℝ) :
    c.muC lv CR r = (c.cEps / c.lambdaStar) * Real.sqrt (c.MC lv / c.mC lv) * CR * r := rfl

/-- Membership `\mu_c(C_R, \cdot) \in \mathcal{K}` for `0 < C_R`. -/
theorem isClassK_muC {A : ℝ} (c : PredatorPreyController A) (lv : ℝ) {CR : ℝ} (hCR : 0 < CR) :
    ODE.IsClassK (c.muC lv CR) := by
  have hgain : 0 < (c.cEps / c.lambdaStar) * Real.sqrt (c.MC lv / c.mC lv) * CR :=
    mul_pos (mul_pos (div_pos c.cEps_pos c.lambdaStar_pos)
      (Real.sqrt_pos.mpr (div_pos (c.MC_pos lv) (c.mC_pos lv)))) hCR
  exact ODE.isClassK_mul_left hgain

end PredatorPreyController

end ClosedLoopSmoothnessAndComparison

section MainStabilizationTheorems

private lemma model_ζ₁_eq {A : ℝ} (m : PredatorPreyModel A) :
    m.ζ₁ = lotkaSharpeOp A m.agePos.le m.k₁ m.μ₁ := rfl

private lemma model_ζ₂_eq {A : ℝ} (m : PredatorPreyModel A) :
    m.ζ₂ = lotkaSharpeOp A m.agePos.le m.k₂ m.μ₂ := rfl

namespace PredatorPreyController

private lemma spas_core_engine {A : ℝ} (c : PredatorPreyController A) {lv δ CR e₁ e₂ : ℝ}
    (hlv : 0 < lv) (hδ : 0 ≤ δ) (hCR_pos : 0 < CR)
    (hdu : ∀ η ∈ c.Omega lv, |c.deltaU e₁ e₂ η| ≤ CR * δ)
    (hu_nonneg : ∀ η ∈ c.Omega lv, 0 ≤ c.uApprox e₁ e₂ η)
    (hinv : (c.cEps / c.lambdaStar) * CR * δ < Real.sqrt (lv / c.MC lv))
    {η₀ : EuclideanSpace ℝ (Fin 2)} (hη₀ : η₀ ∈ c.Omega lv) :
    ∃ η : ℝ → EuclideanSpace ℝ (Fin 2),
      ODE.IsGlobalForwardODESol (c.closedLoopRHS e₁ e₂) univ η₀ η ∧
      (∀ ξ : ℝ → EuclideanSpace ℝ (Fin 2),
        ODE.IsGlobalForwardODESol (c.closedLoopRHS e₁ e₂) univ η₀ ξ → EqOn ξ η (Ici 0)) ∧
      ∀ t : ℝ, 0 ≤ t →
        η t ∈ c.Omega lv ∧ 0 ≤ c.uApprox e₁ e₂ (η t) ∧
          c.rNorm (η t) ≤ c.betaC lv (c.rNorm η₀) t + c.muC lv CR δ := by
  have hlam : 0 < c.lambdaStar := c.lambdaStar_pos
  have hcEps : 0 < c.cEps := c.cEps_pos
  have hMC : 0 < c.MC lv := c.MC_pos lv
  have hmC : 0 < c.mC lv := c.mC_pos lv
  have hres_lt : c.cEps ^ 2 / (2 * c.lambdaStar) * (CR * δ) ^ 2 <
      (c.lambdaStar / 2) * (lv / c.MC lv) := by
    have hsq : ((c.cEps / c.lambdaStar) * CR * δ) ^ 2 < (Real.sqrt (lv / c.MC lv)) ^ 2 :=
      pow_lt_pow_left₀ hinv (by positivity) (by norm_num)
    rw [Real.sq_sqrt (div_nonneg hlv.le hMC.le)] at hsq
    convert mul_lt_mul_of_pos_left hsq (half_pos hlam) using 1; field_simp [hlam.ne']
  have htrap : ∀ T ≥ 0, ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
      ODE.IsLocalForwardODESol (c.closedLoopRHS e₁ e₂) univ η₀ T x →
      ∀ t ∈ Icc 0 T, x t ∈ c.Omega lv := by
    intro T _ x hx t₁ ht₁; by_contra hnot
    let W : ℝ → ℝ := fun s ↦ c.V₁ (x s)
    have hW_cont : ContinuousOn W (Icc 0 t₁) :=
      c.continuous_V₁.comp_continuousOn (hx.continuousOn.mono (Icc_subset_Icc_right ht₁.2))
    have hW0 : W 0 ≤ lv := by dsimp [W]; rw [hx.apply_zero]; exact c.mem_Omega_iff.mp hη₀
    have hWt₁ : lv < W t₁ := not_le.mp fun hle ↦ hnot (c.mem_Omega_iff.mpr hle)
    let Wr : Icc 0 t₁ → ℝ := (Icc 0 t₁).domRestrict W
    let Wext : ℝ → ℝ := IccExtend ht₁.1 Wr
    have hWext_cont : Continuous Wext :=
      continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hW_cont)
    have hWext_eq : ∀ {s : ℝ}, s ∈ Icc 0 t₁ → Wext s = W s := fun hs ↦ IccExtend_of_mem ht₁.1 Wr hs
    let S : Set ℝ := Icc 0 t₁ ∩ {s | Wext s ≤ lv}
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hWext_cont continuous_const)
    have hS_ne : S.Nonempty :=
      ⟨0, ⟨le_rfl, ht₁.1⟩, show Wext 0 ≤ lv by rw [hWext_eq ⟨le_rfl, ht₁.1⟩]; exact hW0⟩
    have hS_bdd : BddAbove S := ⟨t₁, fun _ hs ↦ hs.1.2⟩
    let t₀ : ℝ := sSup S
    have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht₀_Icc : t₀ ∈ Icc 0 t₁ := ht₀_mem.1
    have hWt₀_le : W t₀ ≤ lv := by
      have hle : Wext t₀ ≤ lv := ht₀_mem.2; rwa [hWext_eq ht₀_Icc] at hle
    have ht₀_lt_t₁ : t₀ < t₁ := lt_of_le_of_ne ht₀_Icc.2 fun heq ↦ by linarith [heq ▸ hWt₀_le]
    have hgt_on_Ioc : ∀ s ∈ Ioc t₀ t₁, lv < W s := fun s hs ↦ by
      have hs_Icc : s ∈ Icc 0 t₁ := ⟨ht₀_Icc.1.trans hs.1.le, hs.2⟩
      by_contra hle; push Not at hle
      have hs_mem : s ∈ S := ⟨hs_Icc, show Wext s ≤ lv by rw [hWext_eq hs_Icc]; exact hle⟩
      linarith [le_csSup hS_bdd hs_mem, hs.1]
    have hWt₀_eq : W t₀ = lv := by
      refine le_antisymm hWt₀_le ?_
      by_contra hlt; push Not at hlt
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp (isOpen_lt hWext_cont continuous_const)
        t₀ (show Wext t₀ < lv by rwa [hWext_eq ht₀_Icc])
      let s₁ : ℝ := min t₁ (t₀ + r / 2)
      have hs₁_Ioc : s₁ ∈ Ioc t₀ t₁ := ⟨lt_min ht₀_lt_t₁ (by linarith), min_le_left _ _⟩
      have hs₁_Icc : s₁ ∈ Icc 0 t₁ := ⟨ht₀_Icc.1.trans hs₁_Ioc.1.le, hs₁_Ioc.2⟩
      have hdist : s₁ ∈ ball t₀ r := by
        rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs₁_Ioc.1)]
        linarith [min_le_right t₁ (t₀ + r / 2)]
      have hlt_s₁ : W s₁ < lv := by
        have hlt_w : Wext s₁ < lv := hr_ball hdist; rwa [hWext_eq hs₁_Icc] at hlt_w
      linarith [hgt_on_Ioc s₁ hs₁_Ioc]
    have hxt₀_mem : x t₀ ∈ c.Omega lv := c.mem_Omega_iff.mpr hWt₀_eq.le
    have hr_sq : lv / c.MC lv ≤ c.rNorm (x t₀) ^ 2 := by
      rw [div_le_iff₀ hMC, mul_comm]; exact hWt₀_eq ▸ c.V₁_le_MC_mul_rNorm_sq hlv.le hxt₀_mem
    have hdu_sq : c.deltaU e₁ e₂ (x t₀) ^ 2 ≤ (CR * δ) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg hCR_pos.le hδ)]; exact hdu (x t₀) hxt₀_mem)
    obtain ⟨d, hd, hd_le⟩ := c.hasDerivWithinAt_V₁_comp_le
      (hx.hasDerivWithinAt_Ici ⟨ht₀_Icc.1, ht₀_lt_t₁.trans_le ht₁.2⟩)
    have hd_neg : d < 0 := by
      have h1 : -(c.lambdaStar / 2) * c.rNorm (x t₀) ^ 2 ≤
          -(c.lambdaStar / 2) * (lv / c.MC lv) := mul_le_mul_of_nonpos_left hr_sq (by linarith)
      have h2 : c.cEps ^ 2 / (2 * c.lambdaStar) * c.deltaU e₁ e₂ (x t₀) ^ 2 ≤
          c.cEps ^ 2 / (2 * c.lambdaStar) * (CR * δ) ^ 2 :=
        mul_le_mul_of_nonneg_left hdu_sq (by positivity)
      linarith
    have hslope : Tendsto (slope W t₀) (𝓝[Ioi t₀] t₀) (𝓝 d) := by
      simpa [hasDerivWithinAt_iff_tendsto_slope] using hd.mono Ioi_subset_Ici_self
    have hev₁ : ∀ᶠ s in 𝓝[Ioi t₀] t₀, slope W t₀ s < 0 := hslope.eventually (Iio_mem_nhds hd_neg)
    have hev₂ : ∀ᶠ s in 𝓝[Ioi t₀] t₀, s ∈ Ioc t₀ t₁ :=
      mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds ht₀_lt_t₁)) fun _ hs ↦ ⟨hs.1, hs.2.le⟩
    obtain ⟨s, hs_neg, hs_ioc⟩ := (hev₁.and hev₂).exists; rw [slope_def_field] at hs_neg
    linarith [div_pos (by linarith [hgt_on_Ioc s hs_ioc, hWt₀_eq] : 0 < W s - W t₀)
      (sub_pos.mpr hs_ioc.1)]
  obtain ⟨η, hη_sol, hη_Omega, hη_uniq⟩ :=
    ODE.existsUnique_globalForwardODESol_of_compact_trap isOpen_univ
      (c.locallyLipschitzOn_closedLoopRHS e₁ e₂) (c.isCompact_Omega lv) (subset_univ _) hη₀ htrap
  refine ⟨η, hη_sol, hη_uniq, fun t ht ↦ ⟨hη_Omega t ht, hu_nonneg (η t) (hη_Omega t ht), ?_⟩⟩
  classical
  let μ : ℝ := c.lambdaStar / (2 * c.MC lv)
  let cAff : ℝ := c.cEps ^ 2 / (2 * c.lambdaStar) * (CR * δ) ^ 2
  have hμ_pos : 0 < μ := div_pos hlam (mul_pos (by norm_num) hMC)
  have hex_v : ∀ s : ℝ, ∃ v : ℝ, s ∈ Ici 0 →
      HasDerivWithinAt (fun τ ↦ c.V₁ (η τ)) v (Ici s) s ∧
        v ≤ -μ * c.V₁ (η s) + cAff := fun s ↦ by
    by_cases hs : s ∈ Ici 0
    · obtain ⟨v, hv_d, hv_le⟩ := c.hasDerivWithinAt_V₁_comp_le (hη_sol.hasDerivWithinAt_Ici hs)
      refine ⟨v, fun _ ↦ ⟨hv_d, ?_⟩⟩
      have hr_ge : c.V₁ (η s) / c.MC lv ≤ c.rNorm (η s) ^ 2 := (div_le_iff₀ hMC).mpr
        (by rw [mul_comm]; exact c.V₁_le_MC_mul_rNorm_sq hlv.le (hη_Omega s hs))
      have h1 : -(c.lambdaStar / 2) * c.rNorm (η s) ^ 2 ≤ -μ * c.V₁ (η s) :=
        (mul_le_mul_of_nonpos_left hr_ge (by linarith)).trans_eq (by dsimp [μ]; ring)
      have hdu_s : c.deltaU e₁ e₂ (η s) ^ 2 ≤ (CR * δ) ^ 2 := sq_le_sq.mpr
        (by rw [abs_of_nonneg (mul_nonneg hCR_pos.le hδ)]; exact hdu (η s) (hη_Omega s hs))
      have h2 : c.cEps ^ 2 / (2 * c.lambdaStar) * c.deltaU e₁ e₂ (η s) ^ 2 ≤ cAff :=
        mul_le_mul_of_nonneg_left hdu_s (by positivity)
      linarith
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose V' hV' using hex_v
  have hV_cont : ContinuousOn (fun τ ↦ c.V₁ (η τ)) (Ici 0) :=
    c.continuous_V₁.comp_continuousOn hη_sol.continuousOn
  have hV_aff := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hμ_pos hV_cont
    (fun s hs ↦ (hV' s hs).1) (fun s hs ↦ (hV' s hs).2) ht
  have hcAff_div : cAff / μ = c.MC lv * ((c.cEps / c.lambdaStar) * CR * δ) ^ 2 := by
    dsimp [cAff, μ]; field_simp [hlam.ne', hMC.ne']
  have hV_bound : c.V₁ (η t) ≤ c.V₁ η₀ * Real.exp (-μ * t) +
      c.MC lv * ((c.cEps / c.lambdaStar) * CR * δ) ^ 2 := by
    rw [hη_sol.apply_zero, hcAff_div] at hV_aff
    have h1_sub : 1 - Real.exp (-μ * t) ≤ 1 := by linarith [Real.exp_pos (-μ * t)]
    linarith [mul_le_mul_of_nonneg_left h1_sub
      (by positivity : 0 ≤ c.MC lv * ((c.cEps / c.lambdaStar) * CR * δ) ^ 2)]
  have hV0_le : c.V₁ η₀ ≤ c.MC lv * c.rNorm η₀ ^ 2 := c.V₁_le_MC_mul_rNorm_sq hlv.le hη₀
  have hmC_le : c.mC lv * c.rNorm (η t) ^ 2 ≤ c.V₁ (η t) :=
    c.mC_mul_rNorm_sq_le_V₁ hlv.le (hη_Omega t ht)
  have hbeta_nonneg : 0 ≤ c.betaC lv (c.rNorm η₀) t := by
    rw [betaC_def]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) (c.rNorm_nonneg η₀)
  have hmu_nonneg : 0 ≤ c.muC lv CR δ := by rw [muC_def]; positivity
  refine le_of_sq_le_sq ?_ (add_nonneg hbeta_nonneg hmu_nonneg)
  have hbeta_sq : c.betaC lv (c.rNorm η₀) t ^ 2 =
      (c.MC lv / c.mC lv) * Real.exp (-μ * t) * c.rNorm η₀ ^ 2 := by
    rw [betaC_def, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hMC.le hmC.le), sq, ← Real.exp_add,
      show -(c.lambdaStar / (4 * c.MC lv)) * t + -(c.lambdaStar / (4 * c.MC lv)) * t = -μ * t by
        dsimp [μ]; ring]
  have hmu_sq : c.muC lv CR δ ^ 2 =
      (c.MC lv / c.mC lv) * ((c.cEps / c.lambdaStar) * CR * δ) ^ 2 := by
    rw [muC_def, show ((c.cEps / c.lambdaStar) * Real.sqrt (c.MC lv / c.mC lv) * CR * δ) ^ 2 =
      Real.sqrt (c.MC lv / c.mC lv) ^ 2 * ((c.cEps / c.lambdaStar) * CR * δ) ^ 2 by ring,
      Real.sq_sqrt (div_nonneg hMC.le hmC.le)]
  have hr_sq_le : c.rNorm (η t) ^ 2 ≤
      c.betaC lv (c.rNorm η₀) t ^ 2 + c.muC lv CR δ ^ 2 := by
    rw [hbeta_sq, hmu_sq]
    have hmul_V0 : c.V₁ η₀ * Real.exp (-μ * t) ≤ c.MC lv * c.rNorm η₀ ^ 2 * Real.exp (-μ * t) :=
      mul_le_mul_of_nonneg_right hV0_le (Real.exp_pos _).le
    refine ((le_div_iff₀ hmC).mpr (show c.rNorm (η t) ^ 2 * c.mC lv ≤
      c.MC lv * Real.exp (-μ * t) * c.rNorm η₀ ^ 2 +
        c.MC lv * ((c.cEps / c.lambdaStar) * CR * δ) ^ 2 by linarith)).trans_eq ?_
    field_simp [hmC.ne']
  nlinarith

/-- Semi-global practical asymptotic stability under Lotka-Sharpe parameter errors: for every
admissible sublevel `c \in (0, c_0^*)`, there exist an error threshold `\delta^* > 0` and a
perturbation gain `C_R > 0` such that `\beta_c \in \mathcal{KL}`,
`\mu_c(C_R, \cdot) \in \mathcal{K}`, `\Omega_c \subseteq \mathcal{D}_*`, and for every
`\delta \in [0, \delta^*]`, every error pair `|e_1| + |e_2| \le \delta`, and every
`\eta_0 \in \Omega_c`, the closed-loop ODE admits a unique global forward solution on `[0, \infty)`
remaining in `\Omega_c` with non-negative control and
`r(\eta(t)) \le \beta_c(r(\eta_0), t) + \mu_c(C_R, \delta)`. -/
theorem spas_under_parameter_errors {A : ℝ} (c : PredatorPreyController A) {lv : ℝ}
    (hlv : lv ∈ Ioo 0 c.cZeroStar) :
    ∃ δStar > 0, ∃ CR > 0,
      ODE.IsClassKL (c.betaC lv) ∧
      ODE.IsClassK (c.muC lv CR) ∧
      c.Omega lv ⊆ c.dStarDomain ∧
      ∀ δ ∈ Icc 0 δStar, ∀ e₁ e₂ : ℝ, |e₁| + |e₂| ≤ δ → ∀ η₀ ∈ c.Omega lv,
        ∃ η : ℝ → EuclideanSpace ℝ (Fin 2),
          ODE.IsGlobalForwardODESol (c.closedLoopRHS e₁ e₂) univ η₀ η ∧
          (∀ ξ : ℝ → EuclideanSpace ℝ (Fin 2),
            ODE.IsGlobalForwardODESol (c.closedLoopRHS e₁ e₂) univ η₀ ξ → EqOn ξ η (Ici 0)) ∧
          ∀ t : ℝ, 0 ≤ t →
            η t ∈ c.Omega lv ∧ 0 ≤ c.uApprox e₁ e₂ (η t) ∧
              c.rNorm (η t) ≤ c.betaC lv (c.rNorm η₀) t + c.muC lv CR δ := by
  obtain ⟨hsub, uMin, huMin_pos, huMin⟩ := c.mem_Ioo_cZeroStar_spec hlv
  have hR := c.rMax_mem_Ioo hlv.1 hsub
  obtain ⟨CR, hCR_pos, hCR⟩ := c.deltaU_bound zero_lt_one ⟨hR.1, hR.2⟩
  have hlam : 0 < c.lambdaStar := c.lambdaStar_pos
  have hcEps : 0 < c.cEps := c.cEps_pos
  let δInv : ℝ := (1 / 2) * Real.sqrt (lv / c.MC lv) * (c.lambdaStar / (c.cEps * CR))
  have hδInv_pos : 0 < δInv :=
    mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hlv.1 (c.MC_pos lv))))
      (div_pos hlam (mul_pos hcEps hCR_pos))
  let δStar : ℝ := min 1 (min (uMin / CR) δInv)
  have hδStar_pos : 0 < δStar :=
    lt_min zero_lt_one (lt_min (div_pos huMin_pos hCR_pos) hδInv_pos)
  refine ⟨δStar, hδStar_pos, CR, hCR_pos, c.isClassKL_betaC lv, c.isClassK_muC lv hCR_pos,
    hsub, fun δ hδ e₁ e₂ he η₀ hη₀ ↦ ?_⟩
  have hδ1 : δ ≤ 1 := hδ.2.trans (min_le_left _ _)
  have hδ_u : δ ≤ uMin / CR := hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_inv : δ ≤ δInv := hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hdu : ∀ η ∈ c.Omega lv, |c.deltaU e₁ e₂ η| ≤ CR * δ := fun η hη ↦
    (hCR η (c.rNorm_le_rMax hη) e₁ e₂ (he.trans hδ1)).trans
      (mul_le_mul_of_nonneg_left he hCR_pos.le)
  have hu_nn : ∀ η ∈ c.Omega lv, 0 ≤ c.uApprox e₁ e₂ η := fun η hη ↦ by
    have hdecomp : c.uApprox e₁ e₂ η = c.uNom η + c.deltaU e₁ e₂ η := by
      rw [c.deltaU_def, c.uNom_def]; ring
    have hCRδ : CR * δ ≤ uMin := by have := (le_div_iff₀ hCR_pos).mp hδ_u; linarith
    linarith [(abs_le.mp (hdu η hη)).1, huMin η hη]
  have hinv : (c.cEps / c.lambdaStar) * CR * δ < Real.sqrt (lv / c.MC lv) := by
    have hle : (c.cEps / c.lambdaStar) * CR * δ ≤ (1 / 2) * Real.sqrt (lv / c.MC lv) := by
      calc (c.cEps / c.lambdaStar) * CR * δ
          ≤ (c.cEps / c.lambdaStar) * CR * δInv :=
            mul_le_mul_of_nonneg_left hδ_inv (by positivity)
        _ = (1 / 2) * Real.sqrt (lv / c.MC lv) := by
            dsimp [δInv]; field_simp [hlam.ne', hcEps.ne', hCR_pos.ne']
    linarith [Real.sqrt_pos.mpr (div_pos hlv.1 (c.MC_pos lv))]
  exact c.spas_core_engine hlv.1 hδ.1 hCR_pos hdu hu_nn hinv hη₀

/-- Fixed-`\delta` threshold form of practical asymptotic stability: given `\delta > 0` and
`c \in (0, c_\delta^*)` satisfying the strict sublevel invariance threshold
`(c_\varepsilon / \lambda_*) C_{R(c),\delta} \delta < \sqrt{c / M_c}` with
`C_{R(c),\delta} = c.\mathrm{deltaUGain}\;\delta\;(c.\mathrm{rMax}\;c)`, every error pair
`|e_1| + |e_2| \le \delta` and initial state `\eta_0 \in \Omega_c` admits a unique global forward
closed-loop solution in `\Omega_c \subseteq \mathcal{D}_*` with `0 \le \hat u(\eta(t), e_1, e_2)`
and `r(\eta(t)) \le \beta_c(r(\eta_0), t) + \mu_c(C_{R(c),\delta}, \delta)`. -/
theorem spas_under_fixed_delta_threshold {A : ℝ} (c : PredatorPreyController A) {δ lv : ℝ}
    (hδ : 0 < δ) (hlv : lv ∈ Ioo 0 (c.cDeltaStar δ))
    (hinv : (c.cEps / c.lambdaStar) * c.deltaUGain δ (c.rMax lv) * δ <
      Real.sqrt (lv / c.MC lv)) :
    ODE.IsClassKL (c.betaC lv) ∧
    ODE.IsClassK (c.muC lv (c.deltaUGain δ (c.rMax lv))) ∧
    c.Omega lv ⊆ c.dStarDomain ∧
    ∀ e₁ e₂ : ℝ, |e₁| + |e₂| ≤ δ → ∀ η₀ ∈ c.Omega lv,
      ∃ η : ℝ → EuclideanSpace ℝ (Fin 2),
        ODE.IsGlobalForwardODESol (c.closedLoopRHS e₁ e₂) univ η₀ η ∧
        (∀ ξ : ℝ → EuclideanSpace ℝ (Fin 2),
          ODE.IsGlobalForwardODESol (c.closedLoopRHS e₁ e₂) univ η₀ ξ → EqOn ξ η (Ici 0)) ∧
        ∀ t : ℝ, 0 ≤ t →
          η t ∈ c.Omega lv ∧ 0 ≤ c.uApprox e₁ e₂ (η t) ∧
            c.rNorm (η t) ≤ c.betaC lv (c.rNorm η₀) t +
              c.muC lv (c.deltaUGain δ (c.rMax lv)) δ := by
  obtain ⟨hsub, hu_adm⟩ := c.mem_Ioo_cDeltaStar_spec hlv
  have hR := c.rMax_mem_Ioo hlv.1 hsub
  have hCR_pos := c.deltaUGain_pos δ (c.rMax lv)
  refine ⟨c.isClassKL_betaC lv, c.isClassK_muC lv hCR_pos, hsub, fun e₁ e₂ he η₀ hη₀ ↦ ?_⟩
  have hdu : ∀ η ∈ c.Omega lv, |c.deltaU e₁ e₂ η| ≤ c.deltaUGain δ (c.rMax lv) * δ := fun η hη ↦
    (c.abs_deltaU_le_deltaUGain hδ hR (c.rNorm_le_rMax hη) he).trans
      (mul_le_mul_of_nonneg_left he hCR_pos.le)
  exact c.spas_core_engine hlv.1 hδ.le hCR_pos hdu (fun η hη ↦ hu_adm η hη e₁ e₂ he) hinv hη₀

/-- Semi-global practical asymptotic stability under an approximate Lotka-Sharpe operator
`\widehat{\mathcal{G}}_{\mathrm{LS}}`: for every `c \in (0, c_0^*)`, there exist `\delta^* > 0` and
`C_R > 0` such that whenever `\delta \in [0, \delta^*]` and `\widehat{\mathcal{G}}_{\mathrm{LS}}`
approximates `\mathcal{G}_{\mathrm{LS}}` on `(k_1, \mu_1)` and `(k_2, \mu_2)` within `< \delta / 2`,
the induced errors `e_i = \zeta_i - \widehat{\mathcal{G}}_{\mathrm{LS}}(k_i, \mu_i)` satisfy
`|e_1| + |e_2| < \delta` and every `\eta_0 \in \Omega_c` yields a unique global forward closed-loop
solution staying in `\Omega_c \subseteq \mathcal{D}_*` with non-negative control and
`r(\eta(t)) \le \beta_c(r(\eta_0), t) + \mu_c(C_R, \delta)`. -/
theorem spas_under_neural_operator {A : ℝ} (c : PredatorPreyController A) {lv : ℝ}
    (hlv : lv ∈ Ioo 0 c.cZeroStar) :
    ∃ δStar > 0, ∃ CR > 0,
      ODE.IsClassKL (c.betaC lv) ∧
      ODE.IsClassK (c.muC lv CR) ∧
      c.Omega lv ⊆ c.dStarDomain ∧
      ∀ δ ∈ Icc 0 δStar, ∀ gHat : AgeProfile A → AgeProfile A → ℝ,
        |lotkaSharpeOp A c.model.agePos.le c.model.k₁ c.model.μ₁ -
          gHat c.model.k₁ c.model.μ₁| < δ / 2 →
        |lotkaSharpeOp A c.model.agePos.le c.model.k₂ c.model.μ₂ -
          gHat c.model.k₂ c.model.μ₂| < δ / 2 →
        let e₁ := c.model.ζ₁ - gHat c.model.k₁ c.model.μ₁
        let e₂ := c.model.ζ₂ - gHat c.model.k₂ c.model.μ₂
        |e₁| + |e₂| < δ ∧
          ∀ η₀ ∈ c.Omega lv,
            ∃ η : ℝ → EuclideanSpace ℝ (Fin 2),
              ODE.IsGlobalForwardODESol (c.closedLoopRHS e₁ e₂) univ η₀ η ∧
              (∀ ξ : ℝ → EuclideanSpace ℝ (Fin 2),
                ODE.IsGlobalForwardODESol (c.closedLoopRHS e₁ e₂) univ η₀ ξ →
                  EqOn ξ η (Ici 0)) ∧
              ∀ t : ℝ, 0 ≤ t →
                η t ∈ c.Omega lv ∧ 0 ≤ c.uApprox e₁ e₂ (η t) ∧
                  c.rNorm (η t) ≤ c.betaC lv (c.rNorm η₀) t + c.muC lv CR δ := by
  obtain ⟨δStar, hδStar_pos, CR, hCR_pos, hKL, hK, hsub, hspas⟩ :=
    c.spas_under_parameter_errors hlv
  refine ⟨δStar, hδStar_pos, CR, hCR_pos, hKL, hK, hsub, fun δ hδ gHat h₁ h₂ ↦ ?_⟩
  dsimp only
  have he₁ : |c.model.ζ₁ - gHat c.model.k₁ c.model.μ₁| < δ / 2 := by rwa [model_ζ₁_eq]
  have he₂ : |c.model.ζ₂ - gHat c.model.k₂ c.model.μ₂| < δ / 2 := by rwa [model_ζ₂_eq]
  have hsum : |c.model.ζ₁ - gHat c.model.k₁ c.model.μ₁| +
      |c.model.ζ₂ - gHat c.model.k₂ c.model.μ₂| < δ := by linarith
  exact ⟨hsum, fun η₀ hη₀ ↦ hspas δ hδ _ _ hsum.le η₀ hη₀⟩

/-- Fixed-`\delta` neural-operator stabilization on `c \in (0, c_\delta^*)` under the strict
invariance threshold `(c_\varepsilon / \lambda_*) C_{R(c),\delta} \delta < \sqrt{c / M_c}` and
pairwise operator accuracy `< \delta / 2`. -/
theorem spas_under_neural_operator_fixed_delta {A : ℝ} (c : PredatorPreyController A)
    {δ lv : ℝ} (hδ : 0 < δ) (hlv : lv ∈ Ioo 0 (c.cDeltaStar δ))
    (hinv : (c.cEps / c.lambdaStar) * c.deltaUGain δ (c.rMax lv) * δ <
      Real.sqrt (lv / c.MC lv))
    (gHat : AgeProfile A → AgeProfile A → ℝ)
    (h₁ : |lotkaSharpeOp A c.model.agePos.le c.model.k₁ c.model.μ₁ -
      gHat c.model.k₁ c.model.μ₁| < δ / 2)
    (h₂ : |lotkaSharpeOp A c.model.agePos.le c.model.k₂ c.model.μ₂ -
      gHat c.model.k₂ c.model.μ₂| < δ / 2) :
    let e₁ := c.model.ζ₁ - gHat c.model.k₁ c.model.μ₁
    let e₂ := c.model.ζ₂ - gHat c.model.k₂ c.model.μ₂
    |e₁| + |e₂| < δ ∧
      ODE.IsClassKL (c.betaC lv) ∧
      ODE.IsClassK (c.muC lv (c.deltaUGain δ (c.rMax lv))) ∧
      c.Omega lv ⊆ c.dStarDomain ∧
      ∀ η₀ ∈ c.Omega lv,
        ∃ η : ℝ → EuclideanSpace ℝ (Fin 2),
          ODE.IsGlobalForwardODESol (c.closedLoopRHS e₁ e₂) univ η₀ η ∧
          (∀ ξ : ℝ → EuclideanSpace ℝ (Fin 2),
            ODE.IsGlobalForwardODESol (c.closedLoopRHS e₁ e₂) univ η₀ ξ → EqOn ξ η (Ici 0)) ∧
          ∀ t : ℝ, 0 ≤ t →
            η t ∈ c.Omega lv ∧ 0 ≤ c.uApprox e₁ e₂ (η t) ∧
              c.rNorm (η t) ≤ c.betaC lv (c.rNorm η₀) t +
                c.muC lv (c.deltaUGain δ (c.rMax lv)) δ := by
  obtain ⟨hKL, hK, hsub, hspas⟩ := c.spas_under_fixed_delta_threshold hδ hlv hinv
  dsimp only
  have he₁ : |c.model.ζ₁ - gHat c.model.k₁ c.model.μ₁| < δ / 2 := by rwa [model_ζ₁_eq]
  have he₂ : |c.model.ζ₂ - gHat c.model.k₂ c.model.μ₂| < δ / 2 := by rwa [model_ζ₂_eq]
  have hsum : |c.model.ζ₁ - gHat c.model.k₁ c.model.μ₁| +
      |c.model.ζ₂ - gHat c.model.k₂ c.model.μ₂| < δ := by linarith
  exact ⟨hsum, hKL, hK, hsub, fun η₀ hη₀ ↦ hspas _ _ hsum.le η₀ hη₀⟩

end PredatorPreyController

end MainStabilizationTheorems

section RatioMajorization

namespace PredatorPreyController

/-- Equilibrium ratio parameter `q_0 = 1 / (1 + (\zeta_1 - \zeta_2) x_1^*(0) \gamma_2)`. -/
noncomputable def qZero {A : ℝ} (c : PredatorPreyController A) : ℝ :=
  1 / (1 + (c.model.ζ₁ - c.model.ζ₂) * c.x₁StarZero * c.model.γ₂)

/-- Defining formula for `qZero`. -/
theorem qZero_def {A : ℝ} (c : PredatorPreyController A) :
    c.qZero = 1 / (1 + (c.model.ζ₁ - c.model.ζ₂) * c.x₁StarZero * c.model.γ₂) := rfl

/-- Exact equilibrium identity `q_0 = a / b`. -/
theorem qZero_eq_aParam_div_bParam {A : ℝ} (c : PredatorPreyController A) :
    c.qZero = c.aParam / c.bParam := by
  have hprod : c.x₁StarZero * c.model.γ₂ = c.aParam⁻¹ := by rw [c.aParam_def, inv_inv]
  have hden : 1 + (c.model.ζ₁ - c.model.ζ₂) * c.aParam⁻¹ = c.bParam / c.aParam := by
    rw [c.bParam_def]; field_simp [c.aParam_pos.ne']; ring
  rw [qZero_def, mul_assoc, hprod, hden, one_div_div]

/-- Strict positivity `0 < q_0`. -/
theorem qZero_pos {A : ℝ} (c : PredatorPreyController A) : 0 < c.qZero := by
  rw [c.qZero_eq_aParam_div_bParam]; exact div_pos c.aParam_pos c.bParam_pos

/-- Scaled ratio parameter
`q(c) = (1 + \varepsilon) q_0 \exp(-3 c \, x_1^*(0) \gamma_2 (1 - q_0 / (1 + \varepsilon)))`. -/
noncomputable def qParam {A : ℝ} (c : PredatorPreyController A) (lv : ℝ) : ℝ :=
  (1 + c.ε) * c.qZero *
    Real.exp (-3 * lv * c.x₁StarZero * c.model.γ₂ * (1 - c.qZero / (1 + c.ε)))

/-- Defining formula for `qParam`. -/
theorem qParam_def {A : ℝ} (c : PredatorPreyController A) (lv : ℝ) :
    c.qParam lv = (1 + c.ε) * c.qZero *
      Real.exp (-3 * lv * c.x₁StarZero * c.model.γ₂ * (1 - c.qZero / (1 + c.ε))) := rfl

/-- Strict positivity `0 < q(c)`. -/
theorem qParam_pos {A : ℝ} (c : PredatorPreyController A) (lv : ℝ) : 0 < c.qParam lv := by
  rw [qParam_def]; exact mul_pos (mul_pos c.one_add_ε_pos c.qZero_pos) (Real.exp_pos _)

/-- Simplified form `q(c) = (1 + \varepsilon) q_0 e^{-3(B_1(c) - B_2(c))}`. -/
theorem qParam_eq {A : ℝ} (c : PredatorPreyController A) (lv : ℝ) :
    c.qParam lv = (1 + c.ε) * c.qZero * Real.exp (-3 * (c.B₁ lv - c.B₂ lv)) := by
  rw [qParam_def, c.B₁_def, c.B₂_def]; congr 1; congr 1
  have hprod : c.x₁StarZero * c.model.γ₂ = c.aParam⁻¹ := by rw [c.aParam_def, inv_inv]
  rw [show -3 * lv * c.x₁StarZero * c.model.γ₂ * (1 - c.qZero / (1 + c.ε)) =
    -3 * lv * (c.x₁StarZero * c.model.γ₂) * (1 - c.qZero / (1 + c.ε)) by ring,
    hprod, c.qZero_eq_aParam_div_bParam]
  field_simp [c.aParam_pos.ne', c.bParam_pos.ne', c.one_add_ε_pos.ne']; ring

private lemma max_div_min_eq {u₁ u₂ l₁ l₂ : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    max u₁ u₂ / min l₁ l₂ = max (max (u₁ / l₁) (u₂ / l₂)) (max (u₂ / l₁) (u₁ / l₂)) := by
  rcases le_total u₁ u₂ with hu | hu <;> rcases le_total l₁ l₂ with hl | hl
  · rw [max_eq_right hu, min_eq_left hl]
    have h2 : u₂ / l₂ ≤ u₂ / l₁ := div_le_div_of_nonneg_left hu₂.le hl₁ hl
    exact (max_eq_right (max_le ((div_le_div_of_nonneg_right hu hl₁.le).trans (le_max_left _ _))
      (h2.trans (le_max_left _ _)))).trans
      (max_eq_left ((div_le_div_of_nonneg_right hu hl₂.le).trans h2)) |>.symm
  · rw [max_eq_right hu, min_eq_right hl]
    have h2 : u₂ / l₁ ≤ u₂ / l₂ := div_le_div_of_nonneg_left hu₂.le hl₂ hl
    exact (max_eq_left (max_le (h2.trans (le_max_right _ _))
      ((div_le_div_of_nonneg_right hu hl₂.le).trans (le_max_right _ _)))).trans
      (max_eq_right ((div_le_div_of_nonneg_right hu hl₁.le).trans h2)) |>.symm
  · rw [max_eq_left hu, min_eq_left hl]
    have h2 : u₁ / l₂ ≤ u₁ / l₁ := div_le_div_of_nonneg_left hu₁.le hl₁ hl
    exact (max_eq_left (max_le ((div_le_div_of_nonneg_right hu hl₁.le).trans (le_max_left _ _))
      (h2.trans (le_max_left _ _)))).trans
      (max_eq_left ((div_le_div_of_nonneg_right hu hl₂.le).trans h2)) |>.symm
  · rw [max_eq_left hu, min_eq_right hl]
    have h2 : u₁ / l₁ ≤ u₁ / l₂ := div_le_div_of_nonneg_left hu₁.le hl₂ hl
    exact (max_eq_right (max_le (h2.trans (le_max_right _ _))
      ((div_le_div_of_nonneg_right hu hl₂.le).trans (le_max_right _ _)))).trans
      (max_eq_right ((div_le_div_of_nonneg_right hu hl₁.le).trans h2)) |>.symm

/-- Exact four-branch formula for the sandwich ratio `M_c / m_c`. -/
theorem MC_div_mC_eq {A : ℝ} (c : PredatorPreyController A) (lv : ℝ) :
    c.MC lv / c.mC lv =
      Real.exp (3 * (c.B₁ lv + c.B₂ lv)) *
        max (max (Real.exp (3 * (c.B₁ lv - c.B₂ lv))) (Real.exp (-3 * (c.B₁ lv - c.B₂ lv))))
          (max ((1 + c.ε) * c.qZero) (((1 + c.ε) * c.qZero)⁻¹)) := by
  rw [c.MC_def, c.mC_def, mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have hu₁ : 0 < Real.exp (3 * c.B₁ lv) / c.aParam := div_pos (Real.exp_pos _) c.aParam_pos
  have hu₂ : 0 < (1 + c.ε) * Real.exp (3 * c.B₂ lv) / c.bParam :=
    div_pos (mul_pos c.one_add_ε_pos (Real.exp_pos _)) c.bParam_pos
  have hl₁ : 0 < Real.exp (-3 * c.B₁ lv) / c.aParam := div_pos (Real.exp_pos _) c.aParam_pos
  have hl₂ : 0 < (1 + c.ε) * Real.exp (-3 * c.B₂ lv) / c.bParam :=
    div_pos (mul_pos c.one_add_ε_pos (Real.exp_pos _)) c.bParam_pos
  rw [max_div_min_eq hu₁ hu₂ hl₁ hl₂]
  have hr₁ : (Real.exp (3 * c.B₁ lv) / c.aParam) / (Real.exp (-3 * c.B₁ lv) / c.aParam) =
      Real.exp (3 * (c.B₁ lv + c.B₂ lv)) * Real.exp (3 * (c.B₁ lv - c.B₂ lv)) := by
    rw [div_div_div_cancel_right₀ c.aParam_pos.ne', ← Real.exp_sub, ← Real.exp_add]; congr 1; ring
  have hr₂ : ((1 + c.ε) * Real.exp (3 * c.B₂ lv) / c.bParam) /
        ((1 + c.ε) * Real.exp (-3 * c.B₂ lv) / c.bParam) =
      Real.exp (3 * (c.B₁ lv + c.B₂ lv)) * Real.exp (-3 * (c.B₁ lv - c.B₂ lv)) := by
    rw [div_div_div_cancel_right₀ c.bParam_pos.ne',
      mul_div_mul_left _ _ c.one_add_ε_pos.ne', ← Real.exp_sub, ← Real.exp_add]; congr 1; ring
  have hr₃ : ((1 + c.ε) * Real.exp (3 * c.B₂ lv) / c.bParam) /
        (Real.exp (-3 * c.B₁ lv) / c.aParam) =
      Real.exp (3 * (c.B₁ lv + c.B₂ lv)) * ((1 + c.ε) * c.qZero) := by
    rw [c.qZero_eq_aParam_div_bParam, show Real.exp (3 * (c.B₁ lv + c.B₂ lv)) =
      Real.exp (3 * c.B₂ lv) / Real.exp (-3 * c.B₁ lv) by rw [← Real.exp_sub]; congr 1; ring]
    field_simp [c.aParam_pos.ne', c.bParam_pos.ne', (Real.exp_pos _).ne']
  have hr₄ : (Real.exp (3 * c.B₁ lv) / c.aParam) /
        ((1 + c.ε) * Real.exp (-3 * c.B₂ lv) / c.bParam) =
      Real.exp (3 * (c.B₁ lv + c.B₂ lv)) * ((1 + c.ε) * c.qZero)⁻¹ := by
    rw [c.qZero_eq_aParam_div_bParam, show Real.exp (3 * (c.B₁ lv + c.B₂ lv)) =
      Real.exp (3 * c.B₁ lv) / Real.exp (-3 * c.B₂ lv) by rw [← Real.exp_sub]; congr 1; ring]
    field_simp [c.aParam_pos.ne', c.bParam_pos.ne', c.one_add_ε_pos.ne', (Real.exp_pos _).ne']
  rw [hr₁, hr₂, hr₃, hr₄, ← mul_max_of_nonneg _ _ (Real.exp_pos _).le,
    ← mul_max_of_nonneg _ _ (Real.exp_pos _).le, ← mul_max_of_nonneg _ _ (Real.exp_pos _).le]

/-- Repaired four-term sum majorization for the Lyapunov sandwich ratio `M_c / m_c`. -/
theorem MC_div_mC_le {A : ℝ} (c : PredatorPreyController A) (lv : ℝ) :
    c.MC lv / c.mC lv ≤
      Real.exp (3 * (c.B₁ lv + c.B₂ lv)) *
        (Real.exp (3 * (c.B₁ lv - c.B₂ lv)) + Real.exp (-3 * (c.B₁ lv - c.B₂ lv)) +
          (1 + c.ε) * c.qZero + ((1 + c.ε) * c.qZero)⁻¹) := by
  rw [c.MC_div_mC_eq lv]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h1 : 0 < Real.exp (3 * (c.B₁ lv - c.B₂ lv)) := Real.exp_pos _
  have h2 : 0 < Real.exp (-3 * (c.B₁ lv - c.B₂ lv)) := Real.exp_pos _
  have h3 : 0 < (1 + c.ε) * c.qZero := mul_pos c.one_add_ε_pos c.qZero_pos
  have h4 : 0 < ((1 + c.ε) * c.qZero)⁻¹ := inv_pos.mpr h3
  exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))

end PredatorPreyController

end RatioMajorization

end Papers.arxiv_2604_03892

end
