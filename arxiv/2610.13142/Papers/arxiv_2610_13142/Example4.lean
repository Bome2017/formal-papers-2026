module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Inoue, Michel Mandjes, Liron
   Ravner, "Structure-Aware Online Optimization of the Age of Information with Unknown System
   Statistics", arXiv:2610.13142 (v1), https://arxiv.org/abs/2610.13142. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13142.AoIModel

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Example 4 (Part I): Generate-at-Will Threshold Waiting and Exact Differentiation

This module formalizes the threshold waiting rule, non-overtaking informative-packet extraction,
stationary mean AoI formula, structural gradient, and exact $C^1(0, \infty)$ parametric
differentiation for Example 4 of the structure-aware Age of Information (AoI) online optimization
framework under standard Lean axioms (see `Papers.arxiv_2610_13142.Example4Convergence` for
the empirical estimator, $O(1/n)$ MSE bound, almost-sure SGD convergence, and witness):

* **Generate-at-will threshold policy and stationary mean AoI**:
  waiting rule $\xi_\lambda(x) = \mathbf{1}\{x < 1/\lambda\}(1/\lambda - x)$, non-overtaking
  reception monotonicity (`strictMono_gaw_receptionTime`), informative packet extraction
  $G_{n+1}^\dagger = H_n + \xi_\lambda(H_n)$ and $D_n^\dagger = H_n$, stationary mean AoI
  $\mathbb{E}_\lambda[A] = \mathbb{E}[(H + \xi_\lambda(H))^2] / (2\,\mathbb{E}[H +
  \xi_\lambda(H)]) + \mathbb{E}[H]$, and identification with `stationaryMeanAoIFormula`.
* **Exact parametric differentiation and $C^1(0, \infty)$ smoothness**:
  under `NullSingletonClass μH` (including every law $\mu_H \ll \mathrm{volume}$), dominated
  slope convergence yields exact differentiation of $\mathbb{E}[\max(H, 1/\lambda)]$ and
  $\mathbb{E}[\max(H, 1/\lambda)^2]$, establishing
  $g(\lambda; \theta) = \frac{\theta_2}{2\lambda^2\theta_0^2}
  (\theta_1 - \frac{2}{\lambda}\theta_0)$ and $C^1(0, \infty)$ smoothness
  (`contDiffOn_gawMeanAoI`).

## Main declarations

* `Papers.arxiv_2610_13142.gawWait`, `Papers.arxiv_2610_13142.add_gawWait_eq_max`,
  `Papers.arxiv_2610_13142.gawInterGen`,
  `Papers.arxiv_2610_13142.strictMono_gaw_receptionTime`,
  `Papers.arxiv_2610_13142.integrable_add_gawWait`,
  `Papers.arxiv_2610_13142.memLp_two_add_gawWait`,
  `Papers.arxiv_2610_13142.integral_add_gawWait_ge_inv`,
  `Papers.arxiv_2610_13142.gawMeanAoI`,
  `Papers.arxiv_2610_13142.gawMeanAoI_eq_stationaryMeanAoIFormula`.
* `Papers.arxiv_2610_13142.gawTrueParam`, `Papers.arxiv_2610_13142.gawGrad`,
  `Papers.arxiv_2610_13142.nullSingletonClass_of_absolutelyContinuous_volume`,
  `Papers.arxiv_2610_13142.continuousOn_gawTrueParam`,
  `Papers.arxiv_2610_13142.hasDerivAt_gawMeanAoI`,
  `Papers.arxiv_2610_13142.hasDerivAt_gawMeanAoI_of_ac`,
  `Papers.arxiv_2610_13142.contDiffOn_gawMeanAoI`.

## Source correspondence

* `arXiv:2610.13142v1`, Section II-C (`\label{ssec:examples}`, Example 4, `\eqref{eq:xi}`,
  `\eqref{eq:gEx4}`, `\eqref{eq:thetaEx4}`, lines 596–690).
-/

public section

open Filter MeasureTheory Set Topology
open scoped MeasureTheory

namespace Papers.arxiv_2610_13142

/-! ### Internal Inequality Helper -/

private lemma abs_max_sub_max_le (h a b : ℝ) : |max h a - max h b| ≤ |a - b| := by
  rcases le_total h a with ha | ha <;> rcases le_total h b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith)]
    exact le_trans (by linarith) (le_abs_self (a - b))
  · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith)]
    exact le_trans (by linarith) (neg_le_abs (a - b))
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _


/-! ### Threshold Waiting Policy, Reception Monotonicity, and Stationary Mean AoI -/

/-- Threshold post-delivery waiting rule $\xi_\lambda(x) = \mathbf{1}\{x < 1/\lambda\}
(1/\lambda - x)$ in the generate-at-will update system. -/
noncomputable def gawWait (lam x : ℝ) : ℝ :=
  if x < lam⁻¹ then lam⁻¹ - x else 0

/-- Unapplied characterization of `gawWait`. -/
theorem gawWait_def : gawWait = fun lam x ↦ if x < lam⁻¹ then lam⁻¹ - x else 0 := by rfl

/-- Pointwise evaluation of `gawWait`. -/
@[simp]
theorem gawWait_apply (lam x : ℝ) : gawWait lam x = if x < lam⁻¹ then lam⁻¹ - x else 0 := by rfl

/-- Nonnegativity of `gawWait lam x` for all $\lambda, x \in \mathbb{R}$. -/
theorem gawWait_nonneg (lam x : ℝ) : 0 ≤ gawWait lam x := by
  rw [gawWait_apply]; split_ifs with h <;> linarith

/-- Exact threshold-sum identity $x + \xi_\lambda(x) = \max(x, 1/\lambda)$. -/
theorem add_gawWait_eq_max (lam x : ℝ) : x + gawWait lam x = max x lam⁻¹ := by
  rw [gawWait_apply]
  by_cases h : x < lam⁻¹
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim, max_eq_right h.le]; ring
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, add_zero, max_eq_left (le_of_not_gt h)]

/-- Inter-generation sequence $G_0 = 0$, $G_{n+1} = H_n + \xi_\lambda(H_n)$ of the
generate-at-will system with service-time path $H$. -/
noncomputable def gawInterGen (lam : ℝ) (H : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => H n + gawWait lam (H n)

/-- Unapplied characterization of `gawInterGen`. -/
theorem gawInterGen_def (lam : ℝ) (H : ℕ → ℝ) :
    gawInterGen lam H = fun n ↦ match n with | 0 => 0 | m + 1 => H m + gawWait lam (H m) := by
  ext n; cases n <;> rfl

/-- Zero-index evaluation of `gawInterGen`. -/
@[simp]
theorem gawInterGen_zero (lam : ℝ) (H : ℕ → ℝ) : gawInterGen lam H 0 = 0 := by rfl

/-- Successor evaluation of `gawInterGen`. -/
@[simp]
theorem gawInterGen_succ (lam : ℝ) (H : ℕ → ℝ) (n : ℕ) :
    gawInterGen lam H (n + 1) = H n + gawWait lam (H n) := by rfl

/-- Exact inter-reception gap $\beta_{n+1} - \beta_n = \xi_\lambda(H_n) + H_{n+1}$ in the
generate-at-will system with zero queueing delay ($D_n = H_n$). -/
theorem gaw_receptionTime_sub (α₀ lam : ℝ) (H : ℕ → ℝ) (n : ℕ) :
    receptionTime α₀ (gawInterGen lam H) H (n + 1) -
      receptionTime α₀ (gawInterGen lam H) H n = gawWait lam (H n) + H (n + 1) := by
  rw [receptionTime_apply, receptionTime_apply, arrivalTime_succ, gawInterGen_succ]; ring

/-- Strict monotonicity of reception timestamps $\beta_n$ in the generate-at-will system whenever
service times $H_{n+1} > 0$ are positive. -/
theorem strictMono_gaw_receptionTime (α₀ lam : ℝ) {H : ℕ → ℝ} (hH : ∀ n, 0 < H (n + 1)) :
    StrictMono (receptionTime α₀ (gawInterGen lam H) H) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    linarith [gaw_receptionTime_sub α₀ lam H n, gawWait_nonneg lam (H n), hH n]

/-- Every delivered packet in the generate-at-will system is informative ($\mathcal{I} =
\mathbb{N}$) whenever service times are positive. -/
theorem gaw_informativePackets_eq_univ (α₀ lam : ℝ) {H : ℕ → ℝ} (hH : ∀ n, 0 < H (n + 1)) :
    informativePackets (receptionTime α₀ (gawInterGen lam H) H) = Set.univ :=
  informativePackets_eq_univ_of_strictMono (strictMono_gaw_receptionTime α₀ lam hH)

/-- Informative inter-generation times satisfy $G_{n+1}^\dagger = H_n + \xi_\lambda(H_n)$ in the
generate-at-will system. -/
theorem gaw_informativeInterGen_succ (α₀ lam : ℝ) {H : ℕ → ℝ} (hH : ∀ n, 0 < H (n + 1)) (n : ℕ) :
    informativeInterGen α₀ (gawInterGen lam H) H (n + 1) = H n + gawWait lam (H n) := by
  rw [informativeInterGen_succ_of_strictMono (strictMono_gaw_receptionTime α₀ lam hH),
    gawInterGen_succ]

/-- Informative packet delays satisfy $D_n^\dagger = H_n$ in the generate-at-will system. -/
theorem gaw_informativeDelay (α₀ lam : ℝ) {H : ℕ → ℝ} (hH : ∀ n, 0 < H (n + 1)) (n : ℕ) :
    informativeDelay α₀ (gawInterGen lam H) H n = H n :=
  informativeDelay_of_strictMono (strictMono_gaw_receptionTime α₀ lam hH) n

/-- Stationary mean Age of Information $\mathbb{E}_\lambda[A] =
\mathbb{E}[(H + \xi_\lambda(H))^2] / (2\,\mathbb{E}[H + \xi_\lambda(H)]) + \mathbb{E}[H]$
for the generate-at-will system under threshold waiting. -/
noncomputable def gawMeanAoI (μH : Measure ℝ) (lam : ℝ) : ℝ :=
  (∫ h, (h + gawWait lam h) ^ 2 ∂μH) / (2 * ∫ h, (h + gawWait lam h) ∂μH) + ∫ h, h ∂μH

/-- Unapplied characterization of `gawMeanAoI`. -/
theorem gawMeanAoI_def (μH : Measure ℝ) :
    gawMeanAoI μH = fun lam ↦
      (∫ h, (h + gawWait lam h) ^ 2 ∂μH) / (2 * ∫ h, (h + gawWait lam h) ∂μH) + ∫ h, h ∂μH := by
  rfl

/-- Pointwise evaluation of `gawMeanAoI`. -/
@[simp]
theorem gawMeanAoI_apply (μH : Measure ℝ) (lam : ℝ) :
    gawMeanAoI μH lam =
      (∫ h, (h + gawWait lam h) ^ 2 ∂μH) / (2 * ∫ h, (h + gawWait lam h) ∂μH) + ∫ h, h ∂μH := by
  rfl

/-- Integrability of $h \mapsto h + \xi_\lambda(h)$ under $\mu_H$ whenever
$\mathbb{E}[H] < \infty$. -/
theorem integrable_add_gawWait {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hIntH : Integrable id μH) (lam : ℝ) : Integrable (fun h ↦ h + gawWait lam h) μH := by
  rw [show (fun h ↦ h + gawWait lam h) = fun h ↦ max h lam⁻¹ from funext (add_gawWait_eq_max lam)]
  exact hIntH.sup (integrable_const lam⁻¹)

/-- $L^2(\mu_H)$-integrability of $h \mapsto h + \xi_\lambda(h)$ whenever
$\mathbb{E}[H^2] < \infty$. -/
theorem memLp_two_add_gawWait {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hH2 : MemLp id 2 μH) (lam : ℝ) : MemLp (fun h ↦ h + gawWait lam h) 2 μH := by
  rw [show (fun h ↦ h + gawWait lam h) = fun h ↦ max h lam⁻¹ from funext (add_gawWait_eq_max lam)]
  have hmeas : AEStronglyMeasurable (fun h : ℝ ↦ max h lam⁻¹) μH :=
    (continuous_id.max continuous_const).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hmeas).mpr
    ((hH2.integrable_sq.add (integrable_const (lam⁻¹ ^ 2))).mono' (hmeas.pow 2)
      (Eventually.of_forall fun h ↦ ?_))
  change ‖(max h lam⁻¹) ^ 2‖ ≤ h ^ 2 + lam⁻¹ ^ 2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases le_total h lam⁻¹ with hle | hge
  · rw [max_eq_right hle]; nlinarith [sq_nonneg h]
  · rw [max_eq_left hge]; nlinarith [sq_nonneg lam⁻¹]

/-- Lower bound $1/\lambda \le \mathbb{E}[H + \xi_\lambda(H)]$ for any probability measure $\mu_H$
with finite mean. -/
theorem integral_add_gawWait_ge_inv {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hIntH : Integrable id μH) (lam : ℝ) : lam⁻¹ ≤ ∫ h, (h + gawWait lam h) ∂μH := by
  calc lam⁻¹ = ∫ _h, lam⁻¹ ∂μH := by simp
    _ ≤ ∫ h, (h + gawWait lam h) ∂μH :=
        integral_mono (integrable_const lam⁻¹) (integrable_add_gawWait hIntH lam) fun h ↦ by
          rw [add_gawWait_eq_max]; exact le_max_right h lam⁻¹

/-- Bridge identifying `gawMeanAoI μH lam` with `stationaryMeanAoIFormula` when $G_{n+1}^\dagger =
H_n + \xi_\lambda(H_n)$ and $D_{n+1}^\dagger = H_{n+1}$ are independent so
$\mathbb{E}[G^\dagger D^\dagger] = \mathbb{E}[G^\dagger]\,\mathbb{E}[H]$. -/
theorem gawMeanAoI_eq_stationaryMeanAoIFormula {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hH2 : MemLp id 2 μH) {lam : ℝ} (hlam : 0 < lam) :
    gawMeanAoI μH lam =
      stationaryMeanAoIFormula ((∫ h, (h + gawWait lam h) ∂μH) * (∫ h, h ∂μH))
        (∫ h, (h + gawWait lam h) ∂μH) (∫ h, (h + gawWait lam h) ^ 2 ∂μH) := by
  have hIntH : Integrable id μH := hH2.integrable one_le_two
  have hG_pos : 0 < ∫ h, (h + gawWait lam h) ∂μH :=
    (inv_pos.mpr hlam).trans_le (integral_add_gawWait_ge_inv hIntH lam)
  rw [gawMeanAoI_apply, stationaryMeanAoIFormula_apply]; field_simp [hG_pos.ne']; ring

/-! ### Parameter Vector, Structural Gradient, and Exact Parametric Differentiation -/

/-- True unknown parameter vector $\theta_\lambda = (\mathbb{E}[G^\dagger],
\mathbb{E}[(G^\dagger)^2], \Pr(H < 1/\lambda)) \in \mathbb{R}^3$ for Example 4. -/
noncomputable def gawTrueParam (μH : Measure ℝ) (lam : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ match i with
    | ⟨0, _⟩ => ∫ h, (h + gawWait lam h) ∂μH
    | ⟨1, _⟩ => ∫ h, (h + gawWait lam h) ^ 2 ∂μH
    | ⟨2, _⟩ => μH.real (Set.Iio lam⁻¹))

/-- Unapplied characterization of `gawTrueParam`. -/
theorem gawTrueParam_def (μH : Measure ℝ) :
    gawTrueParam μH = fun lam ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ match i with
      | ⟨0, _⟩ => ∫ h, (h + gawWait lam h) ∂μH
      | ⟨1, _⟩ => ∫ h, (h + gawWait lam h) ^ 2 ∂μH
      | ⟨2, _⟩ => μH.real (Set.Iio lam⁻¹)) := by rfl

/-- First coordinate $\mathbb{E}[H + \xi_\lambda(H)]$ of `gawTrueParam`. -/
@[simp]
theorem gawTrueParam_zero (μH : Measure ℝ) (lam : ℝ) :
    gawTrueParam μH lam 0 = ∫ h, (h + gawWait lam h) ∂μH := by rfl

/-- Second coordinate $\mathbb{E}[(H + \xi_\lambda(H))^2]$ of `gawTrueParam`. -/
@[simp]
theorem gawTrueParam_one (μH : Measure ℝ) (lam : ℝ) :
    gawTrueParam μH lam 1 = ∫ h, (h + gawWait lam h) ^ 2 ∂μH := by rfl

/-- Third coordinate $\Pr(H < 1/\lambda)$ of `gawTrueParam`. -/
@[simp]
theorem gawTrueParam_two (μH : Measure ℝ) (lam : ℝ) :
    gawTrueParam μH lam 2 = μH.real (Set.Iio lam⁻¹) := by rfl

/-- Structural AoI gradient
$g(\lambda; \theta) = \frac{\theta_2}{2 \lambda^2 \theta_0^2} (\theta_1 - \frac{2}{\lambda}
\theta_0)$ for the generate-at-will threshold system. -/
noncomputable def gawGrad (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (θ 2 / (2 * lam ^ 2 * (θ 0) ^ 2)) * (θ 1 - (2 / lam) * θ 0)

/-- Unapplied characterization of `gawGrad`. -/
theorem gawGrad_def :
    gawGrad = fun lam (θ : EuclideanSpace ℝ (Fin 3)) ↦
      (θ 2 / (2 * lam ^ 2 * (θ 0) ^ 2)) * (θ 1 - (2 / lam) * θ 0) := by rfl

/-- Pointwise evaluation of `gawGrad`. -/
@[simp]
theorem gawGrad_apply (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 3)) :
    gawGrad lam θ = (θ 2 / (2 * lam ^ 2 * (θ 0) ^ 2)) * (θ 1 - (2 / lam) * θ 0) := by rfl

/-- Any measure $\mu_H$ on $\mathbb{R}$ that is absolutely continuous with respect to Lebesgue
measure `volume` is atomless (`NullSingletonClass μH`). -/
theorem nullSingletonClass_of_absolutelyContinuous_volume {μH : Measure ℝ}
    (hAC : μH ≪ volume) : NullSingletonClass μH :=
  ⟨fun x ↦ hAC (measure_singleton x)⟩

private lemma hasDerivAt_max_inv {h lam : ℝ} (hlam : 0 < lam) (hne : h ≠ lam⁻¹) :
    HasDerivAt (fun l : ℝ ↦ max h l⁻¹) (if h < lam⁻¹ then -(lam ^ 2)⁻¹ else 0) lam := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hlt).elim]
    have hev : (fun l : ℝ ↦ max h l⁻¹) =ᶠ[𝓝 lam] fun l : ℝ ↦ l⁻¹ := by
      filter_upwards [(continuousAt_inv₀ hlam.ne').tendsto.eventually (Ioi_mem_nhds hlt)] with
        l hl
      exact max_eq_right hl.le
    exact (hasDerivAt_inv hlam.ne').congr_of_eventuallyEq hev
  · rw [ite_eq_right_iff.mpr fun hc ↦ (hgt.not_gt hc).elim]
    have hev : (fun l : ℝ ↦ max h l⁻¹) =ᶠ[𝓝 lam] fun _ : ℝ ↦ h := by
      filter_upwards [(continuousAt_inv₀ hlam.ne').tendsto.eventually (Iio_mem_nhds hgt)] with
        l hl
      exact max_eq_left hl.le
    exact (hasDerivAt_const lam h).congr_of_eventuallyEq hev

private lemma max_inv_slope_le {h l lam : ℝ} (hlam : 0 < lam)
    (hl : l ∈ Set.Ioo (lam / 2) (2 * lam)) :
    |max h l⁻¹ - max h lam⁻¹| ≤ (2 / lam ^ 2) * |l - lam| := by
  have hl_pos : 0 < l := (by linarith : 0 < lam / 2).trans hl.1
  have hdiff : l⁻¹ - lam⁻¹ = (lam - l) / (l * lam) := by field_simp [hl_pos.ne', hlam.ne']
  calc |max h l⁻¹ - max h lam⁻¹|
      ≤ |l⁻¹ - lam⁻¹| := abs_max_sub_max_le h l⁻¹ lam⁻¹
    _ = |l - lam| / (l * lam) := by
        rw [hdiff, abs_div, abs_sub_comm, abs_of_pos (mul_pos hl_pos hlam)]
    _ ≤ |l - lam| / ((lam / 2) * lam) := by gcongr; exact hl.1.le
    _ = (2 / lam ^ 2) * |l - lam| := by ring

private lemma hasDerivAt_integral_pow_max_inv {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (k : ℕ) (hk : k = 1 ∨ k = 2)
    (hInt : ∀ l, Integrable (fun h ↦ (max h l⁻¹) ^ k) μH) {lam : ℝ} {c : ℝ}
    (hSlopeLim : ∀ᵐ h ∂μH, Tendsto (fun l ↦ slope (fun x ↦ (max h x⁻¹) ^ k) lam l)
      (𝓝[≠] lam) (𝓝 (if h < lam⁻¹ then c else 0)))
    (C : ℝ) (hBound : ∀ᶠ l in 𝓝[≠] lam, ∀ᵐ h ∂μH,
      ‖slope (fun x ↦ (max h x⁻¹) ^ k) lam l‖ ≤ C) :
    HasDerivAt (fun l ↦ ∫ h, (h + gawWait l h) ^ k ∂μH) (c * μH.real (Set.Iio lam⁻¹)) lam := by
  rw [show (fun l ↦ ∫ h, (h + gawWait l h) ^ k ∂μH) = fun l ↦ ∫ h, (max h l⁻¹) ^ k ∂μH from
    funext fun l ↦ integral_congr_ae (Filter.Eventually.of_forall fun h ↦ by
      simp only [add_gawWait_eq_max]), hasDerivAt_iff_tendsto_slope]
  have hMeas : ∀ᶠ l in 𝓝[≠] lam,
      AEStronglyMeasurable (fun h ↦ slope (fun x ↦ (max h x⁻¹) ^ k) lam l) μH :=
    Filter.Eventually.of_forall fun l ↦ by
      have hc : Continuous (fun h : ℝ ↦ ((max h l⁻¹) ^ k - (max h lam⁻¹) ^ k) / (l - lam)) := by
        rcases hk with rfl | rfl <;> fun_prop
      simpa only [slope_def_field] using hc.aestronglyMeasurable
  have hLim := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    hMeas hBound (integrable_const _) hSlopeLim
  have hTarget : ∫ h, (if h < lam⁻¹ then c else (0 : ℝ)) ∂μH = c * μH.real (Set.Iio lam⁻¹) := by
    rw [show (fun h : ℝ ↦ if h < lam⁻¹ then c else (0 : ℝ)) =
      (Set.Iio lam⁻¹).indicator fun _ ↦ c by ext h; simp [Set.indicator_apply],
      integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_comm]
  rw [hTarget] at hLim
  refine hLim.congr' (by
    filter_upwards [self_mem_nhdsWithin] with l _
    rw [slope_def_field, ← integral_sub (hInt l) (hInt lam), div_eq_mul_inv, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun h ↦ by
      dsimp only; rw [slope_def_field, div_eq_mul_inv]))

private lemma hasDerivAt_integral_add_gawWait {μH : Measure ℝ} [IsProbabilityMeasure μH]
    [NullSingletonClass μH] (hIntH : Integrable id μH) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun l ↦ ∫ h, (h + gawWait l h) ∂μH)
      (-(lam ^ 2)⁻¹ * μH.real (Set.Iio lam⁻¹)) lam := by
  have hIoo : Set.Ioo (lam / 2) (2 * lam) ∈ 𝓝 lam := Ioo_mem_nhds (by linarith) (by linarith)
  have hSlope_lim : ∀ᵐ h ∂μH, Tendsto (fun l ↦ slope (fun x ↦ (max h x⁻¹) ^ 1) lam l)
      (𝓝[≠] lam) (𝓝 (if h < lam⁻¹ then -(lam ^ 2)⁻¹ else 0)) := by
    filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ h ∂μH, h ≠ lam⁻¹)] with h hne
    simpa only [pow_one] using hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_max_inv hlam hne)
  have hBound : ∀ᶠ l in 𝓝[≠] lam, ∀ᵐ h ∂μH,
      ‖slope (fun x ↦ (max h x⁻¹) ^ 1) lam l‖ ≤ 2 / lam ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with l hl hne
    refine Filter.Eventually.of_forall fun h ↦ ?_
    simp only [pow_one, slope_def_field, Real.norm_eq_abs, abs_div]
    exact (div_le_div_of_nonneg_right (max_inv_slope_le hlam hl) (abs_nonneg _)).trans_eq
      (mul_div_cancel_right₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hne)))
  have hInt : ∀ l, Integrable (fun h ↦ (max h l⁻¹) ^ 1) μH := fun l ↦ by
    simpa only [pow_one, add_gawWait_eq_max] using integrable_add_gawWait hIntH l
  simpa only [pow_one] using
    hasDerivAt_integral_pow_max_inv 1 (Or.inl rfl) hInt hSlope_lim (2 / lam ^ 2) hBound

private lemma hasDerivAt_integral_add_gawWait_sq {μH : Measure ℝ} [IsProbabilityMeasure μH]
    [NullSingletonClass μH] (hH2 : MemLp id 2 μH) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun l ↦ ∫ h, (h + gawWait l h) ^ 2 ∂μH)
      ((-2 / lam ^ 3) * μH.real (Set.Iio lam⁻¹)) lam := by
  have hIoo : Set.Ioo (lam / 2) (2 * lam) ∈ 𝓝 lam := Ioo_mem_nhds (by linarith) (by linarith)
  have hSlope_lim : ∀ᵐ h ∂μH, Tendsto (fun l ↦ slope (fun x ↦ (max h x⁻¹) ^ 2) lam l)
      (𝓝[≠] lam) (𝓝 (if h < lam⁻¹ then -2 / lam ^ 3 else 0)) := by
    filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ h ∂μH, h ≠ lam⁻¹)] with h hne
    have hd : 2 * max h lam⁻¹ ^ (2 - 1) * (if h < lam⁻¹ then -(lam ^ 2)⁻¹ else 0) =
        if h < lam⁻¹ then -2 / lam ^ 3 else 0 := by
      split_ifs with hlt
      · rw [max_eq_right hlt.le]; simp; ring
      · simp
    exact hasDerivAt_iff_tendsto_slope.mp (((hasDerivAt_max_inv hlam hne).pow 2).congr_deriv hd)
  have hBound : ∀ᶠ l in 𝓝[≠] lam, ∀ᵐ h ∂μH,
      ‖slope (fun x ↦ (max h x⁻¹) ^ 2) lam l‖ ≤ 8 / lam ^ 3 := by
    filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with l hl hne
    refine Filter.Eventually.of_forall fun h ↦ ?_
    rw [slope_def_field, Real.norm_eq_abs, abs_div]
    have hl_pos : 0 < l := (by linarith : 0 < lam / 2).trans hl.1
    have hnum : |(max h l⁻¹) ^ 2 - (max h lam⁻¹) ^ 2| ≤ (8 / lam ^ 3) * |l - lam| := by
      by_cases hbig : max l⁻¹ lam⁻¹ ≤ h
      · rw [max_eq_left ((le_max_left _ _).trans hbig),
          max_eq_left ((le_max_right _ _).trans hbig), sub_self, abs_zero]; positivity
      · push Not at hbig
        have hl_inv : l⁻¹ ≤ 2 / lam := (inv_anti₀ (by linarith [hl.1]) hl.1.le).trans_eq (by ring)
        have hlam_inv : lam⁻¹ ≤ 2 / lam :=
          (inv_eq_one_div lam).trans_le (div_le_div_of_nonneg_right (by norm_num) hlam.le)
        have hlt_2div : h < 2 / lam := lt_of_lt_of_le hbig (max_le hl_inv hlam_inv)
        have hsum_nn : 0 ≤ max h l⁻¹ + max h lam⁻¹ :=
          add_nonneg ((inv_nonneg.mpr hl_pos.le).trans (le_max_right _ _))
            ((inv_nonneg.mpr hlam.le).trans (le_max_right _ _))
        have hsum_le : max h l⁻¹ + max h lam⁻¹ ≤ 4 / lam :=
          (add_le_add (max_le hlt_2div.le hl_inv) (max_le hlt_2div.le hlam_inv)).trans_eq (by ring)
        rw [sq_sub_sq, abs_mul, abs_of_nonneg hsum_nn]
        exact (mul_le_mul hsum_le (max_inv_slope_le hlam hl) (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
    exact (div_le_div_of_nonneg_right hnum (abs_nonneg _)).trans_eq
      (mul_div_cancel_right₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hne)))
  have hInt : ∀ l, Integrable (fun h ↦ (max h l⁻¹) ^ 2) μH := fun l ↦ by
    simpa only [add_gawWait_eq_max] using (memLp_two_add_gawWait hH2 l).integrable_sq
  exact hasDerivAt_integral_pow_max_inv 2 (Or.inr rfl) hInt hSlope_lim (8 / lam ^ 3) hBound

/-- Exact structural derivative of `gawMeanAoI μH` at every $\lambda > 0$ under an atomless
service-time distribution (`NullSingletonClass μH`) with $\mathbb{E}[H^2] < \infty$. -/
theorem hasDerivAt_gawMeanAoI {μH : Measure ℝ} [IsProbabilityMeasure μH]
    [NullSingletonClass μH] (hH2 : MemLp id 2 μH) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (gawMeanAoI μH) (gawGrad lam (gawTrueParam μH lam)) lam := by
  have hIntH : Integrable id μH := hH2.integrable one_le_two
  have hG_pos : 0 < ∫ h, (h + gawWait lam h) ∂μH :=
    (inv_pos.mpr hlam).trans_le (integral_add_gawWait_ge_inv hIntH lam)
  have hq := ((hasDerivAt_integral_add_gawWait_sq hH2 hlam).div
    ((hasDerivAt_integral_add_gawWait hIntH hlam).const_mul 2) (by positivity)).add_const
    (∫ h, h ∂μH)
  rw [gawMeanAoI_def]
  refine hq.congr_deriv ?_
  rw [gawGrad_apply, gawTrueParam_zero, gawTrueParam_one, gawTrueParam_two]
  field_simp [hlam.ne', hG_pos.ne']; ring

/-- Corollary of `hasDerivAt_gawMeanAoI` when the service-time law $\mu_H$ is absolutely
continuous with respect to Lebesgue measure (`μH ≪ volume`). -/
theorem hasDerivAt_gawMeanAoI_of_ac {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hAC : μH ≪ volume) (hH2 : MemLp id 2 μH) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (gawMeanAoI μH) (gawGrad lam (gawTrueParam μH lam)) lam := by
  have _ : NullSingletonClass μH := nullSingletonClass_of_absolutelyContinuous_volume hAC
  exact hasDerivAt_gawMeanAoI hH2 hlam

private lemma continuousOn_measureReal_Iio_inv {μH : Measure ℝ} [IsProbabilityMeasure μH]
    [NullSingletonClass μH] :
    ContinuousOn (fun lam : ℝ ↦ μH.real (Set.Iio lam⁻¹)) (Set.Ioi 0) := by
  intro lam hlam
  rw [continuousWithinAt_iff_continuousAt (Ioi_mem_nhds hlam)]
  have hLim : Tendsto (fun l : ℝ ↦ ∫ h, (Set.Iio l⁻¹).indicator (fun _ ↦ (1 : ℝ)) h ∂μH)
      (𝓝 lam) (𝓝 (∫ h, (Set.Iio lam⁻¹).indicator (fun _ ↦ (1 : ℝ)) h ∂μH)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Filter.Eventually.of_forall fun l ↦ aestronglyMeasurable_const.indicator measurableSet_Iio)
      (Filter.Eventually.of_forall fun l ↦ Filter.Eventually.of_forall fun h ↦ by
        by_cases hh : h < l⁻¹ <;> simp [hh]) (integrable_const _) ?_
    filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ h ∂μH, h ≠ lam⁻¹)] with h hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [Set.indicator_of_mem hlt]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(continuousAt_inv₀ hlam.ne').tendsto.eventually (Ioi_mem_nhds hlt)] with l hl
      simp [hl]
    · rw [Set.indicator_of_notMem (not_lt_of_ge hgt.le)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(continuousAt_inv₀ hlam.ne').tendsto.eventually (Iio_mem_nhds hgt)] with l hl
      simp [not_lt_of_ge hl.le]
  change Tendsto (fun l : ℝ ↦ μH.real (Set.Iio l⁻¹)) (𝓝 lam) (𝓝 (μH.real (Set.Iio lam⁻¹)))
  simpa only [integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one]
    using hLim

/-- Continuity of $\lambda \mapsto \theta_\lambda$ on $(0, \infty)$ under
`NullSingletonClass μH` and $\mathbb{E}[H^2] < \infty$. -/
theorem continuousOn_gawTrueParam {μH : Measure ℝ} [IsProbabilityMeasure μH]
    [NullSingletonClass μH] (hH2 : MemLp id 2 μH) :
    ContinuousOn (gawTrueParam μH) (Set.Ioi 0) := by
  have hIntH : Integrable id μH := hH2.integrable one_le_two
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp_continuousOn
    (continuousOn_pi.mpr fun j ↦ ?_)
  fin_cases j
  · exact fun lam hlam ↦
      (hasDerivAt_integral_add_gawWait hIntH hlam).continuousAt.continuousWithinAt
  · exact fun lam hlam ↦
      (hasDerivAt_integral_add_gawWait_sq hH2 hlam).continuousAt.continuousWithinAt
  · exact continuousOn_measureReal_Iio_inv

/-- Continuous differentiability ($C^1$) of `gawMeanAoI μH` on $(0, \infty)$ under
`NullSingletonClass μH` and $\mathbb{E}[H^2] < \infty$. -/
theorem contDiffOn_gawMeanAoI {μH : Measure ℝ} [IsProbabilityMeasure μH]
    [NullSingletonClass μH] (hH2 : MemLp id 2 μH) :
    ContDiffOn ℝ 1 (gawMeanAoI μH) (Set.Ioi 0) := by
  have hIntH : Integrable id μH := hH2.integrable one_le_two
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from (zero_add 1).symm,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun lam hlam ↦
      (hasDerivAt_gawMeanAoI hH2 hlam).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, contDiffOn_zero.mpr ?_⟩
  have hEq : Set.EqOn (deriv (gawMeanAoI μH))
      (fun lam ↦ gawGrad lam (gawTrueParam μH lam)) (Set.Ioi 0) :=
    fun lam hlam ↦ (hasDerivAt_gawMeanAoI hH2 hlam).deriv
  refine ContinuousOn.congr ?_ hEq
  have hθ := continuousOn_gawTrueParam hH2
  have h0 := (PiLp.continuous_apply 2 _ 0).comp_continuousOn hθ
  have h1 := (PiLp.continuous_apply 2 _ 1).comp_continuousOn hθ
  have h2 := (PiLp.continuous_apply 2 _ 2).comp_continuousOn hθ
  have hdiv1 : ContinuousOn (fun lam : ℝ ↦
      gawTrueParam μH lam 2 / (2 * lam ^ 2 * (gawTrueParam μH lam 0) ^ 2)) (Set.Ioi 0) :=
    h2.div (((continuousOn_const.mul (continuousOn_id.pow 2)).mul (h0.pow 2))) fun lam hlam ↦
      mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (ne_of_gt hlam)))
        (pow_ne_zero 2 ((inv_pos.mpr hlam).trans_le
          (integral_add_gawWait_ge_inv hIntH lam)).ne')
  exact hdiv1.mul
    (h1.sub ((continuousOn_const.div continuousOn_id fun _ hlam ↦ ne_of_gt hlam).mul h0))

end Papers.arxiv_2610_13142
