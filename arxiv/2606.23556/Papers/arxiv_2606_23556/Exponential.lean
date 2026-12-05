module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Barvinok, "Computing Gaussian and exponential integrals in R^n", arXiv:2606.23556
(v3), https://arxiv.org/abs/2606.23556. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2606.23556/README.md. -/

public import Papers.arxiv_2606_23556.Defs

import PaperLib.Analysis.Complex.LipschitzLogBranch
import PaperLib.Probability.Concentration.LaplaceConcentration
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Non-Vanishing of Exponential Integrals under `ℓ¹`-Lipschitz and Support Bounds

This module formalizes Ledoux's two-level exponential concentration inequality on product
symmetric exponential space, the phase-cancellation lower bound for complex-valued `ℓ¹`-Lipschitz
functions, and the inductive non-vanishing theorem for sparse sums of `ℓ¹`-Lipschitz functions
with respect to `stdExponentialPi n`.

## Main declarations

* `Papers.«arxiv-2606.23556».integrable_of_isL1Lipschitz`: integrability of any
  `ℓ¹`-Lipschitz function under `stdExponentialPi n`.
* `Papers.«arxiv-2606.23556».exponential_differentiable_mgf_le`,
  `Papers.«arxiv-2606.23556».exponential_differentiable_tail_le`,
  `Papers.«arxiv-2606.23556».exponential_differentiable_abs_tail_le`: two-level MGF and
  concentration tail bounds for differentiable functions on `stdExponentialPi n`.
* `Papers.«arxiv-2606.23556».exponential_norm_integral_exp_ge_half_of_le`,
  `Papers.«arxiv-2606.23556».exponential_norm_integral_exp_ge_half`: lower bound
  `‖∫ exp f‖ ≥ (1 / 2) ∫ ‖exp f‖` for complex `ℓ¹`-Lipschitz functions with small Lipschitz
  constant.
* `Papers.«arxiv-2606.23556».exponential_perturbation_aux`,
  `Papers.«arxiv-2606.23556».exponential_base_case`,
  `Papers.«arxiv-2606.23556».exponential_inductive_step`,
  `Papers.«arxiv-2606.23556».exponential_claim_6_3`,
  `Papers.«arxiv-2606.23556».exponential_integral_ne_zero`: inductive perturbation ratio bound
  and non-vanishing of `∫ exp (∑ i, ϕ_i)` under `stdExponentialPi n`.

## Source correspondence

Corresponds to Section 1.3 (lines 138–149) and Section 6 (lines 687–844) of
`lipschitz.tex` (`arXiv:2606.23556v3`).

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2606_23556

/-! ### Integrability of `ℓ¹`-Lipschitz functions under `stdExponentialPi` -/

/-- Any `ℓ¹`-Lipschitz function `f : (Fin n → ℝ) → ℂ` is integrable with respect to
`stdExponentialPi n`. -/
theorem integrable_of_isL1Lipschitz {n : ℕ} {L : ℝ} {f : (Fin n → ℝ) → ℂ}
    (hf : IsL1Lipschitz L f) :
    Integrable f (stdExponentialPi n) := by
  let L₀ : ℝ := max L 0
  have hL₀_nonneg : 0 ≤ L₀ := le_max_right L 0
  have hint_dom : Integrable
      (fun x : Fin n → ℝ ↦ ‖f 0‖ + (2 * L₀) * Real.exp ((1 / 2 : ℝ) * l1Norm x))
      (stdExponentialPi n) :=
    (integrable_const ‖f 0‖).add
      ((integrable_exp_mul_l1Norm_stdExponentialPi n (by norm_num)).const_mul (2 * L₀))
  refine hint_dom.mono' hf.continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hl1_exp : l1Norm x ≤ 2 * Real.exp ((1 / 2 : ℝ) * l1Norm x) := by
    linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * l1Norm x)]
  have hfx : ‖f x‖ ≤ ‖f 0‖ + L₀ * l1Norm x := by
    calc ‖f x‖ = ‖f 0 + (f x - f 0)‖ := by ring_nf
      _ ≤ ‖f 0‖ + ‖f x - f 0‖ := norm_add_le _ _
      _ ≤ ‖f 0‖ + L * l1Norm (x - 0) := add_le_add le_rfl (hf x 0)
      _ ≤ ‖f 0‖ + L₀ * l1Norm x := by
          rw [sub_zero]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left L 0) (l1Norm_nonneg x))
  calc ‖f x‖ ≤ ‖f 0‖ + L₀ * l1Norm x := hfx
    _ ≤ ‖f 0‖ + L₀ * (2 * Real.exp ((1 / 2 : ℝ) * l1Norm x)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hl1_exp hL₀_nonneg)
    _ = ‖f 0‖ + (2 * L₀) * Real.exp ((1 / 2 : ℝ) * l1Norm x) := by ring

/-! ### Two-level exponential concentration on `stdExponentialPi` -/

private lemma integrable_exp_mul_stdExponentialPi {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hF : Differentiable ℝ F) (hmean : ∫ x, F x ∂stdExponentialPi n = 0)
    (hinf : ∀ x j, |deriv (fun y ↦ F (Function.update x j y)) (x j)| ≤ 1)
    {a : ℝ} (ha : 0 < a)
    (hl2 : ∀ x, ∑ j : Fin n, deriv (fun y ↦ F (Function.update x j y)) (x j) ^ 2 ≤ a ^ 2)
    {lam : ℝ} (hlam_lo : -1 / 2 ≤ lam) (hlam_hi : lam ≤ 1 / 2) :
    Integrable (fun x ↦ Real.exp (lam * F x)) (stdExponentialPi n) := by
  rw [stdExponentialPi_def] at hmean ⊢
  exact ProbabilityTheory.integrable_exp_mul_pi_laplaceMeasure
    hF hmean hinf hl2 ha.le hlam_lo hlam_hi

/-- Moment-generating function bound for differentiable centered functions on `stdExponentialPi n`
with coordinatewise partial derivatives bounded by `1` in `ℓ^∞` and by `a > 0` in `ℓ^2`. -/
theorem exponential_differentiable_mgf_le {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hF : Differentiable ℝ F) (hmean : ∫ x, F x ∂stdExponentialPi n = 0)
    (hinf : ∀ x j, |deriv (fun y ↦ F (Function.update x j y)) (x j)| ≤ 1)
    {a : ℝ} (ha : 0 < a)
    (hl2 : ∀ x, ∑ j : Fin n, deriv (fun y ↦ F (Function.update x j y)) (x j) ^ 2 ≤ a ^ 2)
    {lam : ℝ} (hlam_lo : -1 / 2 ≤ lam) (hlam_hi : lam ≤ 1 / 2) :
    ∫ x, Real.exp (lam * F x) ∂stdExponentialPi n ≤ Real.exp (4 * a ^ 2 * lam ^ 2) := by
  rw [stdExponentialPi_def] at hmean ⊢
  exact ProbabilityTheory.integral_exp_mul_pi_laplaceMeasure_le
    hF hmean hinf hl2 ha.le hlam_lo hlam_hi

/-- One-sided two-level exponential tail bound for differentiable centered functions on
`stdExponentialPi n`. -/
theorem exponential_differentiable_tail_le {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hF : Differentiable ℝ F) (hmean : ∫ x, F x ∂stdExponentialPi n = 0)
    (hinf : ∀ x j, |deriv (fun y ↦ F (Function.update x j y)) (x j)| ≤ 1)
    {a : ℝ} (ha : 0 < a)
    (hl2 : ∀ x, ∑ j : Fin n, deriv (fun y ↦ F (Function.update x j y)) (x j) ^ 2 ≤ a ^ 2)
    {r : ℝ} (hr : 0 ≤ r) :
    (stdExponentialPi n).real {x | r ≤ F x} ≤ Real.exp (-1 / 4 * min r (r ^ 2 / (4 * a ^ 2))) := by
  rw [stdExponentialPi_def] at hmean ⊢
  exact ProbabilityTheory.measureReal_ge_pi_laplaceMeasure_le hF hmean hinf ha hl2 hr

/-- Two-sided two-level exponential tail bound for differentiable centered functions on
`stdExponentialPi n`. -/
theorem exponential_differentiable_abs_tail_le {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hF : Differentiable ℝ F) (hmean : ∫ x, F x ∂stdExponentialPi n = 0)
    (hinf : ∀ x j, |deriv (fun y ↦ F (Function.update x j y)) (x j)| ≤ 1)
    {a : ℝ} (ha : 0 < a)
    (hl2 : ∀ x, ∑ j : Fin n, deriv (fun y ↦ F (Function.update x j y)) (x j) ^ 2 ≤ a ^ 2)
    {r : ℝ} (hr : 0 ≤ r) :
    (stdExponentialPi n).real {x | r ≤ |F x|} ≤
      2 * Real.exp (-1 / 4 * min r (r ^ 2 / (4 * a ^ 2))) := by
  rw [stdExponentialPi_def] at hmean ⊢
  exact ProbabilityTheory.measureReal_abs_ge_pi_laplaceMeasure_le hF hmean hinf ha hl2 hr

/-! ### Phase-cancellation lower bound via Gaussian mollification -/

private lemma integrable_abs_gaussianReal :
    Integrable (fun ω : ℝ ↦ |ω|) (gaussianReal 0 1) := by
  simpa using ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm

private lemma integral_abs_gaussianReal_le_one :
    ∫ ω : ℝ, |ω| ∂gaussianReal 0 1 ≤ 1 := by
  have hsq_int : Integrable (fun ω : ℝ ↦ ω ^ 2) (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
  simp only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] at hvar
  calc ∫ ω : ℝ, |ω| ∂gaussianReal 0 1
      ≤ ∫ ω : ℝ, (1 + ω ^ 2) / 2 ∂gaussianReal 0 1 :=
        integral_mono integrable_abs_gaussianReal (((integrable_const 1).add hsq_int).div_const 2)
          fun ω ↦ by nlinarith [sq_abs ω, sq_nonneg (|ω| - 1)]
    _ = (∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 + ∫ ω : ℝ, ω ^ 2 ∂gaussianReal 0 1) / 2 := by
        rw [integral_div, integral_add (integrable_const 1) hsq_int]
    _ = 1 := by rw [integral_const, probReal_univ, one_smul, hvar]; norm_num

private lemma integrable_l1Norm_stdGaussianPi (n : ℕ) :
    Integrable l1Norm (stdGaussianPi n) := by
  have hfn : (l1Norm : (Fin n → ℝ) → ℝ) = fun y ↦ ∑ j : Fin n, |y j| := funext l1Norm_def
  rw [hfn]
  refine integrable_finsetSum _ fun j _ ↦ ?_
  rw [stdGaussianPi_def]
  exact (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j).integrable_comp_of_integrable
    integrable_abs_gaussianReal

private lemma integral_l1Norm_stdGaussianPi_le (n : ℕ) :
    ∫ y, l1Norm y ∂stdGaussianPi n ≤ n := by
  have hint_j : ∀ j : Fin n, Integrable (fun y : Fin n → ℝ ↦ |y j|) (stdGaussianPi n) := fun j ↦ by
    rw [stdGaussianPi_def]
    exact (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1)
      j).integrable_comp_of_integrable integrable_abs_gaussianReal
  have heq_j : ∀ j : Fin n,
      ∫ y : Fin n → ℝ, |y j| ∂stdGaussianPi n = ∫ ω : ℝ, |ω| ∂gaussianReal 0 1 := fun j ↦ by
    have hmp : MeasurePreserving (Function.eval j) (stdGaussianPi n) (gaussianReal 0 1) := by
      rw [stdGaussianPi_def]; exact measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j
    rw [← hmp.map_eq]
    exact (integral_map (μ := stdGaussianPi n) (measurable_pi_apply j).aemeasurable
      continuous_abs.aestronglyMeasurable).symm
  have hfn : (l1Norm : (Fin n → ℝ) → ℝ) = fun y ↦ ∑ j : Fin n, |y j| := funext l1Norm_def
  rw [hfn, integral_finsetSum _ fun j _ ↦ hint_j j]
  simp_rw [heq_j]
  calc ∑ _j : Fin n, ∫ ω : ℝ, |ω| ∂gaussianReal 0 1
      ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ integral_abs_gaussianReal_le_one
    _ = n := by simp

private noncomputable def mollifyExp (n : ℕ) (σ : ℝ) (f : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  ∫ y, f (x - σ • y) ∂stdGaussianPi n

private lemma integrable_sub_smul_stdGaussianPi {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {f : (Fin n → ℝ) → ℂ} (hf : IsL1Lipschitz L f) (σ : ℝ) (x : Fin n → ℝ) :
    Integrable (fun y ↦ f (x - σ • y)) (stdGaussianPi n) := by
  have hint_dom : Integrable
      (fun y : Fin n → ℝ ↦ ‖f x‖ + (L * |σ| * √(n : ℝ)) * Real.exp (1 * l2Norm y))
      (stdGaussianPi n) :=
    (integrable_const ‖f x‖).add ((integrable_exp_mul_l2Norm_stdGaussianPi n 1).const_mul _)
  refine hint_dom.mono' (hf.continuous.comp (by fun_prop)).aestronglyMeasurable
    (.of_forall fun y ↦ ?_)
  have hsub : (x - σ • y) - x = -(σ • y) := by abel
  have hl2_exp : l2Norm y ≤ Real.exp (1 * l2Norm y) := by
    rw [one_mul]; linarith [Real.add_one_le_exp (l2Norm y)]
  calc ‖f (x - σ • y)‖ = ‖f x + (f (x - σ • y) - f x)‖ := by ring_nf
    _ ≤ ‖f x‖ + ‖f (x - σ • y) - f x‖ := norm_add_le _ _
    _ ≤ ‖f x‖ + L * l1Norm ((x - σ • y) - x) := add_le_add le_rfl (hf (x - σ • y) x)
    _ = ‖f x‖ + (L * |σ|) * l1Norm y := by rw [hsub, l1Norm_neg, l1Norm_smul]; ring
    _ ≤ ‖f x‖ + (L * |σ|) * (√(n : ℝ) * l2Norm y) := by
        gcongr; exact l1Norm_le_sqrt_mul_l2Norm y
    _ ≤ ‖f x‖ + (L * |σ| * √(n : ℝ)) * Real.exp (1 * l2Norm y) := by
        rw [mul_assoc (L * |σ|) √(n : ℝ)]; gcongr

private lemma isL1Lipschitz_mollifyExp {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {f : (Fin n → ℝ) → ℂ} (hf : IsL1Lipschitz L f) (σ : ℝ) :
    IsL1Lipschitz L (mollifyExp n σ f) := by
  intro x₁ x₂
  dsimp only [mollifyExp]
  rw [← integral_sub (integrable_sub_smul_stdGaussianPi hL hf σ x₁)
    (integrable_sub_smul_stdGaussianPi hL hf σ x₂)]
  calc ‖∫ y, (f (x₁ - σ • y) - f (x₂ - σ • y)) ∂stdGaussianPi n‖
      ≤ ∫ y, ‖f (x₁ - σ • y) - f (x₂ - σ • y)‖ ∂stdGaussianPi n :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _y, L * l1Norm (x₁ - x₂) ∂stdGaussianPi n := by
        refine integral_mono
          ((integrable_sub_smul_stdGaussianPi hL hf σ x₁).sub
            (integrable_sub_smul_stdGaussianPi hL hf σ x₂)).norm
          (integrable_const _) fun y ↦ ?_
        have hdiff : (x₁ - σ • y) - (x₂ - σ • y) = x₁ - x₂ := by abel
        simpa [hdiff] using hf (x₁ - σ • y) (x₂ - σ • y)
    _ = L * l1Norm (x₁ - x₂) := by simp

private lemma norm_mollifyExp_sub_le {n : ℕ} {L σ : ℝ} (hL : 0 ≤ L) (hσ : 0 < σ)
    {f : (Fin n → ℝ) → ℂ} (hf : IsL1Lipschitz L f) (x : Fin n → ℝ) :
    ‖mollifyExp n σ f x - f x‖ ≤ L * σ * n := by
  have hconst : f x = ∫ _y : Fin n → ℝ, f x ∂stdGaussianPi n := by simp
  dsimp only [mollifyExp]
  rw [hconst, ← integral_sub (integrable_sub_smul_stdGaussianPi hL hf σ x)
    (integrable_const (f x))]
  calc ‖∫ y, (f (x - σ • y) - f x) ∂stdGaussianPi n‖
      ≤ ∫ y, ‖f (x - σ • y) - f x‖ ∂stdGaussianPi n := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (L * σ) * l1Norm y ∂stdGaussianPi n := by
        refine integral_mono
          ((integrable_sub_smul_stdGaussianPi hL hf σ x).sub (integrable_const (f x))).norm
          ((integrable_l1Norm_stdGaussianPi n).const_mul (L * σ)) fun y ↦ ?_
        have hdiff : (x - σ • y) - x = -(σ • y) := by abel
        calc ‖f (x - σ • y) - f x‖ ≤ L * l1Norm ((x - σ • y) - x) := hf (x - σ • y) x
          _ = (L * σ) * l1Norm y := by
              rw [hdiff, l1Norm_neg, l1Norm_smul, abs_of_pos hσ, mul_assoc]
    _ = (L * σ) * ∫ y, l1Norm y ∂stdGaussianPi n := integral_const_mul _ _
    _ ≤ (L * σ) * n :=
        mul_le_mul_of_nonneg_left (integral_l1Norm_stdGaussianPi_le n) (by positivity)
    _ = L * σ * n := by ring

private lemma mollifyExp_eq_integral_volume {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (f : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) :
    mollifyExp n σ f x =
      ∫ u : Fin n → ℝ,
        ((2 * π) ^ (-(n : ℝ) / 2) * σ⁻¹ ^ n *
          Real.exp (-(∑ j : Fin n, (x j - u j) ^ 2) / (2 * σ ^ 2))) • f u := by
  let w : (Fin n → ℝ) → ℝ :=
    fun y ↦ (2 * π) ^ (-(n : ℝ) / 2) * Real.exp (-(∑ j : Fin n, y j ^ 2) / 2)
  have hw_nonneg : ∀ y, 0 ≤ w y := fun y ↦ by positivity
  have hw_meas : Measurable (fun y ↦ ENNReal.ofReal (w y)) :=
    (ENNReal.continuous_ofReal.comp (by fun_prop)).measurable
  dsimp only [mollifyExp]
  rw [stdGaussianPi_eq_withDensity]
  change ∫ y, f (x - σ • y) ∂((volume : Measure (Fin n → ℝ)).withDensity
    fun y ↦ ENNReal.ofReal (w y)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hw_meas
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hw_nonneg _)]
  let H : (Fin n → ℝ) → ℂ := fun v ↦ w (σ⁻¹ • v) • f (x - v)
  have hH_eq : (fun y : Fin n → ℝ ↦ w y • f (x - σ • y)) = fun y ↦ H (σ • y) := by
    ext y; simp only [H, inv_smul_smul₀ hσ.ne']
  rw [hH_eq, Measure.integral_comp_smul (volume : Measure (Fin n → ℝ)) H σ,
    Module.finrank_fin_fun ℝ, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hσ.le n)), inv_pow]
  let Φ : (Fin n → ℝ) → ℂ := fun u ↦ w (σ⁻¹ • (x - u)) • f u
  have hΦ_eq : H = fun v ↦ Φ (x + (-v)) := by
    ext v; simp only [H, Φ, ← sub_eq_add_neg, sub_sub_cancel]
  rw [hΦ_eq, integral_neg_eq_self (fun z ↦ Φ (x + z)), integral_add_left_eq_self Φ x,
    ← integral_smul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only [Φ, w]; rw [smul_smul]; congr 1
  have hterm : ∀ j : Fin n, (σ⁻¹ • (x - u)) j ^ 2 = (x j - u j) ^ 2 / σ ^ 2 := fun j ↦ by
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hsum_eq : -(∑ j : Fin n, (σ⁻¹ • (x - u)) j ^ 2) / 2 =
      -(∑ j : Fin n, (x j - u j) ^ 2) / (2 * σ ^ 2) := by
    simp_rw [hterm, ← Finset.sum_div]; ring
  rw [hsum_eq]; ring

private lemma differentiable_mollifyExp {n : ℕ} (hn : 0 < n) {L σ : ℝ}
    (hL : 0 < L) (hσ : 0 < σ) {f : (Fin n → ℝ) → ℂ} (hf : IsL1Lipschitz L f) :
    Differentiable ℝ (mollifyExp n σ f) := by
  intro x₀
  let c : ℝ := (2 * π) ^ (-(n : ℝ) / 2) * σ⁻¹ ^ n
  let φ : (Fin n → ℝ) → ℝ :=
    fun z ↦ c * Real.exp (-(2 * σ ^ 2)⁻¹ * ∑ j : Fin n, z j ^ 2)
  have hφ_nonneg : ∀ z, 0 ≤ φ z := fun z ↦ by positivity
  have hφ_cont : Continuous φ := by fun_prop
  let proj : Fin n → (Fin n → ℝ) →L[ℝ] ℝ :=
    fun j ↦ ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) j
  let φ' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ :=
    fun z ↦ (-(φ z / σ ^ 2)) • ∑ j : Fin n, z j • proj j
  have hφ_deriv : ∀ z : Fin n → ℝ, HasFDerivAt φ (φ' z) z := by
    intro z
    have hcoord : ∀ j : Fin n, HasFDerivAt (fun w : Fin n → ℝ ↦ w j ^ 2)
        ((2 • z j ^ (2 - 1)) • proj j) z := fun j ↦ (hasFDerivAt_apply j z).pow 2
    have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun j _ ↦ hcoord j
    refine (((hsum.const_mul (-(2 * σ ^ 2)⁻¹)).exp).const_mul c).congr_fderiv ?_
    ext h
    simp only [φ, φ', proj, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul, Nat.add_one_sub_one, pow_one]
    rw [← mul_assoc, ← mul_assoc, Finset.mul_sum]; symm; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hσ.ne']; ring
  have hφ'_norm : ∀ z : Fin n → ℝ, ‖φ' z‖ ≤ (φ z / σ ^ 2) * l1Norm z := by
    intro z
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (div_nonneg (hφ_nonneg z) (sq_nonneg σ)) (l1Norm_nonneg z)) fun h ↦ ?_
    simp only [φ', proj, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (div_nonneg (hφ_nonneg z) (sq_nonneg σ))]
    have hsum_le : |∑ j : Fin n, z j * h j| ≤ l1Norm z * ‖h‖ := by
      calc |∑ j : Fin n, z j * h j| ≤ ∑ j : Fin n, |z j * h j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, |z j| * |h j| := by simp_rw [abs_mul]
        _ ≤ ∑ j : Fin n, |z j| * ‖h‖ := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm h j) (abs_nonneg _)
        _ = l1Norm z * ‖h‖ := by rw [← Finset.sum_mul, l1Norm_def]
    calc (φ z / σ ^ 2) * |∑ j : Fin n, z j * h j|
        ≤ (φ z / σ ^ 2) * (l1Norm z * ‖h‖) :=
          mul_le_mul_of_nonneg_left hsum_le (div_nonneg (hφ_nonneg z) (sq_nonneg σ))
      _ = ((φ z / σ ^ 2) * l1Norm z) * ‖h‖ := by ring
  let G : (Fin n → ℝ) → (Fin n → ℝ) → ℂ := fun x u ↦ φ (x - u) • f u
  let G' : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℂ :=
    fun x u ↦ (φ' (x - u)).smulRight (f u)
  have hG_diff : ∀ u x : Fin n → ℝ, HasFDerivAt (G · u) (G' x u) x := fun u x ↦ by
    refine (((hφ_deriv (x - u)).comp x ((hasFDerivAt_id x).sub_const u)).smul_const
      (f u)).congr_fderiv ?_
    ext h; simp [G']
  let b : ℝ := 1 / (16 * σ ^ 2)
  have hb_pos : 0 < b := by positivity
  let C₁ : ℝ := c * √(n : ℝ) * 2 / σ
  have hC₁_nonneg : 0 ≤ C₁ := by positivity
  let C₂ : ℝ := ‖f x₀‖ + 2 * σ * L * √(n : ℝ)
  have hC₂_nonneg : 0 ≤ C₂ := by positivity
  let C : ℝ := C₁ * Real.exp ((n : ℝ) / (4 * σ ^ 2)) * C₂
  let gaussProd : (Fin n → ℝ) → ℝ := fun u ↦ ∏ j : Fin n, Real.exp (-b * (u j - x₀ j) ^ 2)
  have hgauss_int : Integrable gaussProd (volume : Measure (Fin n → ℝ)) :=
    Integrable.fintype_prod fun j : Fin n ↦
      (measurePreserving_sub_right (volume : Measure ℝ) (x₀ j)).integrable_comp_of_integrable
        (integrable_exp_neg_mul_sq hb_pos)
  have hgauss_eq : ∀ u : Fin n → ℝ,
      gaussProd u = Real.exp (-(∑ j : Fin n, (x₀ j - u j) ^ 2) / (16 * σ ^ 2)) := fun u ↦ by
    dsimp only [gaussProd, b]; rw [← Real.exp_sum]; congr 1
    have hterm : ∀ j : Fin n, -(1 / (16 * σ ^ 2)) * (u j - x₀ j) ^ 2 =
        -((x₀ j - u j) ^ 2 / (16 * σ ^ 2)) := fun j ↦ by ring
    simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
  have h_lin_exp : ∀ t : ℝ, t ≤ Real.exp (t ^ 2 / 4) := fun t ↦
    (by nlinarith [sq_nonneg (t - 2)] : t ≤ 1 + t ^ 2 / 4).trans
      (by linarith [Real.add_one_le_exp (t ^ 2 / 4)])
  have hsqrt_bound : ∀ S : ℝ, 0 ≤ S → √S ≤ 2 * σ * Real.exp (S / (16 * σ ^ 2)) := fun S hS ↦ by
    have h1 := h_lin_exp (√S / (2 * σ))
    rw [div_pow, Real.sq_sqrt hS, div_div, show (2 * σ) ^ 2 * 4 = 16 * σ ^ 2 by ring] at h1
    calc √S = 2 * σ * (√S / (2 * σ)) := by field_simp [hσ.ne']
      _ ≤ 2 * σ * Real.exp (S / (16 * σ ^ 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hfu_bound : ∀ u : Fin n → ℝ,
      ‖f u‖ ≤ C₂ * Real.exp ((∑ j : Fin n, (x₀ j - u j) ^ 2) / (16 * σ ^ 2)) := fun u ↦ by
    let S₀ : ℝ := ∑ j : Fin n, (x₀ j - u j) ^ 2
    have hS₀_nonneg : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hl1_le : l1Norm (u - x₀) ≤ √(n : ℝ) * √S₀ := by
      calc l1Norm (u - x₀) ≤ √(n : ℝ) * l2Norm (u - x₀) := l1Norm_le_sqrt_mul_l2Norm _
        _ = √(n : ℝ) * √S₀ := by
            rw [l2Norm_def]; congr 2; exact Finset.sum_congr rfl fun j _ ↦ by simp; ring
    have hone_le : 1 ≤ Real.exp (S₀ / (16 * σ ^ 2)) := Real.one_le_exp (by positivity)
    calc ‖f u‖ = ‖f x₀ + (f u - f x₀)‖ := by ring_nf
      _ ≤ ‖f x₀‖ + ‖f u - f x₀‖ := norm_add_le _ _
      _ ≤ ‖f x₀‖ + L * l1Norm (u - x₀) := add_le_add le_rfl (hf u x₀)
      _ ≤ ‖f x₀‖ + L * (√(n : ℝ) * √S₀) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hl1_le hL.le)
      _ ≤ ‖f x₀‖ + L * (√(n : ℝ) * (2 * σ * Real.exp (S₀ / (16 * σ ^ 2)))) := by
          gcongr; exact hsqrt_bound S₀ hS₀_nonneg
      _ = ‖f x₀‖ * 1 + (2 * σ * L * √(n : ℝ)) * Real.exp (S₀ / (16 * σ ^ 2)) := by ring
      _ ≤ ‖f x₀‖ * Real.exp (S₀ / (16 * σ ^ 2)) +
            (2 * σ * L * √(n : ℝ)) * Real.exp (S₀ / (16 * σ ^ 2)) := by gcongr
      _ = C₂ * Real.exp (S₀ / (16 * σ ^ 2)) := by dsimp [C₂]; ring
  have hG'_bound : ∀ u : Fin n → ℝ, ∀ x ∈ Metric.ball x₀ 1, ‖G' x u‖ ≤ C * gaussProd u := by
    intro u x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    let Sx : ℝ := ∑ j : Fin n, (x j - u j) ^ 2
    let S₀ : ℝ := ∑ j : Fin n, (x₀ j - u j) ^ 2
    have hSx_nonneg : 0 ≤ Sx := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hS₀_nonneg : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hφ'_le : ‖φ' (x - u)‖ ≤ C₁ * Real.exp (-Sx / (4 * σ ^ 2)) := by
      have hexp_split : Real.exp (-(2 * σ ^ 2)⁻¹ * Sx) * Real.exp (Sx / (16 * σ ^ 2)) ≤
          Real.exp (-Sx / (4 * σ ^ 2)) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hpos_div : 0 ≤ Sx / σ ^ 2 := div_nonneg hSx_nonneg (sq_nonneg σ)
        linarith [show -(2 * σ ^ 2)⁻¹ * Sx + Sx / (16 * σ ^ 2) = -(7 / 16) * (Sx / σ ^ 2) by ring,
          show -Sx / (4 * σ ^ 2) = -(4 / 16) * (Sx / σ ^ 2) by ring]
      calc ‖φ' (x - u)‖ ≤ (φ (x - u) / σ ^ 2) * l1Norm (x - u) := hφ'_norm (x - u)
        _ ≤ (φ (x - u) / σ ^ 2) * (√(n : ℝ) * √Sx) :=
            mul_le_mul_of_nonneg_left (l1Norm_le_sqrt_mul_l2Norm _)
              (div_nonneg (hφ_nonneg _) (sq_nonneg σ))
        _ ≤ (φ (x - u) / σ ^ 2) * (√(n : ℝ) * (2 * σ * Real.exp (Sx / (16 * σ ^ 2)))) := by
            gcongr; exact hsqrt_bound Sx hSx_nonneg
        _ = C₁ * (Real.exp (-(2 * σ ^ 2)⁻¹ * Sx) * Real.exp (Sx / (16 * σ ^ 2))) := by
            dsimp [φ, C₁, Sx]; field_simp [hσ.ne']
        _ ≤ C₁ * Real.exp (-Sx / (4 * σ ^ 2)) := mul_le_mul_of_nonneg_left hexp_split hC₁_nonneg
    have hS₀_le : S₀ ≤ 2 * Sx + 2 * n := by
      have hdiff_le : ∑ j : Fin n, (x j - x₀ j) ^ 2 ≤ n := by
        calc ∑ j : Fin n, (x j - x₀ j) ^ 2
            ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              have hj : |x j - x₀ j| ≤ 1 := by
                simpa [Real.norm_eq_abs, Pi.sub_apply] using
                  (norm_le_pi_norm (x - x₀) j).trans hx.le
              nlinarith [sq_abs (x j - x₀ j), abs_nonneg (x j - x₀ j)]
          _ = n := by simp
      calc S₀ = ∑ j : Fin n, (x₀ j - u j) ^ 2 := rfl
        _ ≤ ∑ j : Fin n, (2 * (x j - u j) ^ 2 + 2 * (x j - x₀ j) ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ by nlinarith [sq_nonneg ((x₀ j - u j) - 2 * (x j - u j))]
        _ = 2 * Sx + 2 * ∑ j : Fin n, (x j - x₀ j) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * Sx + 2 * n := by linarith
    have hexp_shift : Real.exp (-Sx / (4 * σ ^ 2)) ≤
        Real.exp ((n : ℝ) / (4 * σ ^ 2)) * Real.exp (-S₀ / (8 * σ ^ 2)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hdiv1 : S₀ / (8 * σ ^ 2) ≤ (2 * Sx + 2 * n) / (8 * σ ^ 2) :=
        div_le_div_of_nonneg_right hS₀_le (by positivity)
      have hdiv2 : (2 * Sx + 2 * n) / (8 * σ ^ 2) = Sx / (4 * σ ^ 2) + (n : ℝ) / (4 * σ ^ 2) := by
        ring
      rw [neg_div, neg_div]; linarith
    have hsmul_norm : ‖G' x u‖ ≤ ‖φ' (x - u)‖ * ‖f u‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ by
        dsimp only [G', ContinuousLinearMap.smulRight_apply]; rw [norm_smul]
        exact (mul_le_mul_of_nonneg_right ((φ' (x - u)).le_opNorm h) (norm_nonneg (f u))).trans_eq
          (by ring)
    calc ‖G' x u‖ ≤ ‖φ' (x - u)‖ * ‖f u‖ := hsmul_norm
      _ ≤ (C₁ * Real.exp (-Sx / (4 * σ ^ 2))) * (C₂ * Real.exp (S₀ / (16 * σ ^ 2))) :=
          mul_le_mul hφ'_le (hfu_bound u) (norm_nonneg _) (by positivity)
      _ ≤ (C₁ * (Real.exp ((n : ℝ) / (4 * σ ^ 2)) * Real.exp (-S₀ / (8 * σ ^ 2)))) *
            (C₂ * Real.exp (S₀ / (16 * σ ^ 2))) := by gcongr
      _ = C * (Real.exp (-S₀ / (8 * σ ^ 2)) * Real.exp (S₀ / (16 * σ ^ 2))) := by
          dsimp [C]; ring
      _ = C * gaussProd u := by
          rw [← Real.exp_add,
            show -S₀ / (8 * σ ^ 2) + S₀ / (16 * σ ^ 2) = -S₀ / (16 * σ ^ 2) by ring, hgauss_eq u]
  have hG_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (G x) (volume : Measure (Fin n → ℝ)) :=
    .of_forall fun x ↦
      ((hφ_cont.comp (continuous_const.sub continuous_id)).smul hf.continuous).aestronglyMeasurable
  have hG_int : Integrable (G x₀) (volume : Measure (Fin n → ℝ)) := by
    refine (hgauss_int.const_mul (c * C₂)).mono'
      ((hφ_cont.comp (continuous_const.sub continuous_id)).smul hf.continuous).aestronglyMeasurable
      (.of_forall fun u ↦ ?_)
    let S₀ : ℝ := ∑ j : Fin n, (x₀ j - u j) ^ 2
    have hS₀_nonneg : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp_le : Real.exp (-(2 * σ ^ 2)⁻¹ * S₀) * Real.exp (S₀ / (16 * σ ^ 2)) ≤
        Real.exp (-S₀ / (16 * σ ^ 2)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hpos_div : 0 ≤ S₀ / σ ^ 2 := div_nonneg hS₀_nonneg (sq_nonneg σ)
      linarith [show -(2 * σ ^ 2)⁻¹ * S₀ + S₀ / (16 * σ ^ 2) = -(7 / 16) * (S₀ / σ ^ 2) by ring,
        show -S₀ / (16 * σ ^ 2) = -(1 / 16) * (S₀ / σ ^ 2) by ring]
    calc ‖G x₀ u‖ = φ (x₀ - u) * ‖f u‖ := by
          dsimp only [G]; rw [norm_smul, Real.norm_of_nonneg (hφ_nonneg _)]
      _ ≤ (c * Real.exp (-(2 * σ ^ 2)⁻¹ * S₀)) * (C₂ * Real.exp (S₀ / (16 * σ ^ 2))) :=
          mul_le_mul_of_nonneg_left (hfu_bound u) (hφ_nonneg _)
      _ = c * C₂ * (Real.exp (-(2 * σ ^ 2)⁻¹ * S₀) * Real.exp (S₀ / (16 * σ ^ 2))) := by ring
      _ ≤ c * C₂ * Real.exp (-S₀ / (16 * σ ^ 2)) := by gcongr
      _ = (c * C₂) * gaussProd u := by rw [hgauss_eq u]
  have hG'_cont : Continuous (G' x₀) := by
    have hφ'_cont : Continuous φ' := by dsimp only [φ']; fun_prop
    exact (ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) ℂ).continuous₂.comp₂
      (hφ'_cont.comp (continuous_const.sub continuous_id)) hf.continuous
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds x₀ zero_lt_one) hG_meas hG_int hG'_cont.aestronglyMeasurable
    (.of_forall hG'_bound) (hgauss_int.const_mul C) (.of_forall fun u x _ ↦ hG_diff u x)
  have hfun_eq : (fun x ↦ ∫ u, G x u) = mollifyExp n σ f := funext fun x ↦ by
    rw [mollifyExp_eq_integral_volume hσ f x]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [G, φ]
    have hexp_eq :
        Real.exp (-(2 * σ ^ 2)⁻¹ * ∑ j : Fin n, (x - u) j ^ 2) =
          Real.exp (-(∑ j : Fin n, (x j - u j) ^ 2) / (2 * σ ^ 2)) := by
      congr 1
      have hsum_eq : ∑ j : Fin n, (x - u) j ^ 2 = ∑ j : Fin n, (x j - u j) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.sub_apply]
      rw [hsum_eq]; ring
    rw [hexp_eq]
  rw [hfun_eq] at hderiv; exact hderiv.differentiableAt

private lemma differentiableAt_update_coord {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    DifferentiableAt ℝ (fun y : ℝ ↦ Function.update x j y) (x j) := by
  rw [differentiableAt_pi]; intro k
  by_cases hkj : k = j
  · subst hkj; simp
  · simp only [Function.update_of_ne hkj]; exact differentiableAt_const _

private lemma partialDeriv_abs_le_of_isL1Lipschitz {n : ℕ} {L : ℝ}
    {g : (Fin n → ℝ) → ℝ} (hg_diff : Differentiable ℝ g)
    (hg_lip : ∀ x y : Fin n → ℝ, |g x - g y| ≤ L * l1Norm (x - y))
    (x : Fin n → ℝ) (j : Fin n) :
    |deriv (fun y ↦ g (Function.update x j y)) (x j)| ≤ L := by
  let ψ : ℝ → ℝ := fun y ↦ g (Function.update x j y)
  have hψ_diff : DifferentiableAt ℝ ψ (x j) :=
    (hg_diff _).comp (x j) (differentiableAt_update_coord x j)
  have htend : Tendsto (fun y ↦ ‖slope ψ (x j) y‖) (𝓝[≠] (x j)) (𝓝 ‖deriv ψ (x j)‖) :=
    (hasDerivAt_iff_tendsto_slope.mp hψ_diff.hasDerivAt).norm
  rw [← Real.norm_eq_abs]
  refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun y (hy : y ≠ x j) ↦ ?_)
  rw [slope_def_field, Real.norm_eq_abs, abs_div, div_eq_mul_inv]
  have hupd_diff : l1Norm (Function.update x j y - Function.update x j (x j)) = |y - x j| := by
    rw [l1Norm_def, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hdiff_le : |ψ y - ψ (x j)| ≤ L * |y - x j| :=
    (hg_lip (Function.update x j y) (Function.update x j (x j))).trans_eq (by rw [hupd_diff])
  have hpos : 0 < |y - x j| := abs_pos.mpr (sub_ne_zero.mpr hy)
  exact (mul_le_mul_of_nonneg_right hdiff_le (inv_nonneg.mpr hpos.le)).trans_eq
    (by rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one])

private lemma rescaled_partial_props {n : ℕ} {L : ℝ} (hL_pos : 0 < L)
    {g : (Fin n → ℝ) → ℝ} (hg_diff : Differentiable ℝ g)
    (hg_mean : ∫ x, g x ∂stdExponentialPi n = 0)
    (hg_pd : ∀ x j, |deriv (fun y ↦ g (Function.update x j y)) (x j)| ≤ L) :
    let G : (Fin n → ℝ) → ℝ := fun x ↦ L⁻¹ * g x
    Differentiable ℝ G ∧ (∫ x, G x ∂stdExponentialPi n = 0) ∧
      (∀ x j, |deriv (fun y ↦ G (Function.update x j y)) (x j)| ≤ 1) ∧
      (∀ x, ∑ j : Fin n, deriv (fun y ↦ G (Function.update x j y)) (x j) ^ 2 ≤
        (√(n : ℝ)) ^ 2) := by
  intro G
  have hG_inf : ∀ x j, |deriv (fun y ↦ G (Function.update x j y)) (x j)| ≤ 1 := fun x j ↦ by
    have hd : deriv (fun y ↦ L⁻¹ * g (Function.update x j y)) (x j) =
        L⁻¹ * deriv (fun y ↦ g (Function.update x j y)) (x j) :=
      deriv_const_mul L⁻¹ ((hg_diff _).comp (x j) (differentiableAt_update_coord x j))
    dsimp only [G]; rw [hd, abs_mul, abs_of_pos (inv_pos.mpr hL_pos)]
    exact (mul_le_mul_of_nonneg_left (hg_pd x j) (inv_nonneg.mpr hL_pos.le)).trans_eq
      (inv_mul_cancel₀ hL_pos.ne')
  refine ⟨hg_diff.const_mul L⁻¹, by simp only [G, integral_const_mul, hg_mean, mul_zero],
    hG_inf, fun x ↦ ?_⟩
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ j : Fin n, deriv (fun y ↦ G (Function.update x j y)) (x j) ^ 2
      ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hG_inf x j) 2
    _ = n := by simp

private lemma exponential_norm_integral_exp_ge_half_of_differentiable {n : ℕ} (hn : 0 < n)
    {L : ℝ} (hL_pos : 0 < L) (hL_le : L ≤ min (1 / (12 * √(n : ℝ))) (1 / 36))
    {f : (Fin n → ℝ) → ℂ} (hf_diff : Differentiable ℝ f) (hf_lip : IsL1Lipschitz L f) :
    (1 / 2 : ℝ) * ∫ x, ‖Complex.exp (f x)‖ ∂stdExponentialPi n ≤
      ‖∫ x, Complex.exp (f x) ∂stdExponentialPi n‖ := by
  have hL_36 : L ≤ 1 / 36 := hL_le.trans (min_le_right _ _)
  have hL_n : L ≤ 1 / (12 * √(n : ℝ)) := hL_le.trans (min_le_left _ _)
  have hf_int : Integrable f (stdExponentialPi n) := integrable_of_isL1Lipschitz hf_lip
  let m : ℂ := ∫ x, f x ∂stdExponentialPi n
  let f₀ : (Fin n → ℝ) → ℂ := fun x ↦ f x - m
  have hf₀_diff : Differentiable ℝ f₀ := hf_diff.sub_const m
  have hf₀_lip : IsL1Lipschitz L f₀ := fun x y ↦ by
    dsimp only [f₀]; rw [sub_sub_sub_cancel_right]; exact hf_lip x y
  have hf₀_int : Integrable f₀ (stdExponentialPi n) := hf_int.sub (integrable_const m)
  have hf₀_mean : ∫ x, f₀ x ∂stdExponentialPi n = 0 := by
    simp only [f₀]; rw [integral_sub hf_int (integrable_const m)]; simp [m]
  have hexp_re_int : Integrable (fun x ↦ Real.exp (f₀ x).re) (stdExponentialPi n) := by
    simpa [Complex.norm_exp] using (integrable_exp_of_isL1Lipschitz (by linarith) hf₀_lip).norm
  let g : (Fin n → ℝ) → ℝ := fun x ↦ (f₀ x).re
  let h : (Fin n → ℝ) → ℝ := fun x ↦ (f₀ x).im
  have hg_diff : Differentiable ℝ g := Complex.reCLM.differentiable.comp hf₀_diff
  have hh_diff : Differentiable ℝ h := Complex.imCLM.differentiable.comp hf₀_diff
  have hg_mean : ∫ x, g x ∂stdExponentialPi n = 0 := by
    change ∫ x, Complex.reCLM (f₀ x) ∂stdExponentialPi n = 0
    rw [Complex.reCLM.integral_comp_comm hf₀_int, hf₀_mean, map_zero]
  have hh_mean : ∫ x, h x ∂stdExponentialPi n = 0 := by
    change ∫ x, Complex.imCLM (f₀ x) ∂stdExponentialPi n = 0
    rw [Complex.imCLM.integral_comp_comm hf₀_int, hf₀_mean, map_zero]
  have hg_lip : ∀ x y : Fin n → ℝ, |g x - g y| ≤ L * l1Norm (x - y) := fun x y ↦ by
    simpa [g, ← Complex.ofReal_sub] using hf₀_lip.re x y
  have hh_lip : ∀ x y : Fin n → ℝ, |h x - h y| ≤ L * l1Norm (x - y) := fun x y ↦ by
    simpa [h, ← Complex.ofReal_sub] using hf₀_lip.im x y
  let G : (Fin n → ℝ) → ℝ := fun x ↦ L⁻¹ * g x
  let H : (Fin n → ℝ) → ℝ := fun x ↦ L⁻¹ * h x
  obtain ⟨hG_diff, hG_mean, hG_inf, hG_l2⟩ := rescaled_partial_props hL_pos hg_diff hg_mean
    (partialDeriv_abs_le_of_isL1Lipschitz hg_diff hg_lip)
  obtain ⟨hH_diff, hH_mean, hH_inf, hH_l2⟩ := rescaled_partial_props hL_pos hh_diff hh_mean
    (partialDeriv_abs_le_of_isL1Lipschitz hh_diff hh_lip)
  let a : ℝ := √(n : ℝ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have ha_sq : a ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have h18_eq : (fun x ↦ Real.exp (18 * (f₀ x).re)) = fun x ↦ Real.exp ((18 * L) * G x) :=
    funext fun x ↦ by dsimp [G, g]; congr 1; field_simp [hL_pos.ne']
  have hp_exp_int : Integrable (fun x ↦ Real.exp (18 * (f₀ x).re)) (stdExponentialPi n) := by
    rw [h18_eq]
    exact integrable_exp_mul_stdExponentialPi hG_diff hG_mean hG_inf ha_pos hG_l2
      (by linarith) (by linarith)
  have hmgf : ∫ x, Real.exp (18 * (f₀ x).re) ∂stdExponentialPi n ≤ Real.exp 9 := by
    rw [h18_eq]
    refine (exponential_differentiable_mgf_le hG_diff hG_mean hG_inf ha_pos hG_l2
      (by linarith) (by linarith)).trans (Real.exp_le_exp.mpr ?_)
    have hprod_le : 12 * √(n : ℝ) * L ≤ 1 :=
      (le_div_iff₀' (by positivity : 0 < 12 * √(n : ℝ))).mp hL_n
    have hsq_le : 144 * (n : ℝ) * L ^ 2 ≤ 1 := by
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 12 * √(n : ℝ) * L) hprod_le 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq; linarith
    rw [ha_sq]; linarith
  have hp_rpow : (∫ x, Real.exp (18 * (f₀ x).re) ∂stdExponentialPi n) ^ (18 : ℝ)⁻¹ ≤
      Real.exp (1 / 2) :=
    (Real.rpow_le_rpow (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hmgf
      (by norm_num)).trans_eq (by rw [← Real.exp_mul]; norm_num)
  have htail : (stdExponentialPi n).real {x | 1 < |(f₀ x).im|} ≤ 2 * Real.exp (-9) := by
    have hsub : {x | 1 < |(f₀ x).im|} ⊆ {x | L⁻¹ ≤ |H x|} := fun x hx ↦ by
      rw [mem_ofPred_eq] at hx ⊢
      calc L⁻¹ = L⁻¹ * 1 := (mul_one L⁻¹).symm
        _ ≤ L⁻¹ * |h x| := mul_le_mul_of_nonneg_left hx.le (inv_nonneg.mpr hL_pos.le)
        _ = |H x| := by dsimp only [H]; rw [abs_mul, abs_of_pos (inv_pos.mpr hL_pos)]
    have hmin_ge : 36 ≤ min L⁻¹ (L⁻¹ ^ 2 / (4 * a ^ 2)) := by
      refine le_min (by rw [← one_div]; exact (le_one_div (by norm_num) hL_pos).mpr hL_36) ?_
      rw [ha_sq]
      have h12 : 12 * √(n : ℝ) ≤ L⁻¹ := by
        rw [← one_div]; exact (le_one_div (by positivity) hL_pos).mpr hL_n
      have hsq : 144 * (n : ℝ) ≤ L⁻¹ ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ 12 * √(n : ℝ)) h12 2
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h1; linarith
      exact (le_div_iff₀ (by positivity : 0 < 4 * (n : ℝ))).mpr (by linarith)
    calc (stdExponentialPi n).real {x | 1 < |(f₀ x).im|}
        ≤ (stdExponentialPi n).real {x | L⁻¹ ≤ |H x|} := measureReal_mono hsub
      _ ≤ 2 * Real.exp (-1 / 4 * min L⁻¹ (L⁻¹ ^ 2 / (4 * a ^ 2))) :=
          exponential_differentiable_abs_tail_le (a := a) hH_diff hH_mean hH_inf ha_pos hH_l2
            (inv_nonneg.mpr hL_pos.le)
      _ ≤ 2 * Real.exp (-9) := by gcongr; linarith
  have hq_rpow : ((stdExponentialPi n).real {x | 1 < |(f₀ x).im|}) ^ (18 / 17 : ℝ)⁻¹ ≤
      2 * Real.exp (-17 / 2) := by
    rw [show (18 / 17 : ℝ)⁻¹ = 17 / 18 by norm_num]
    have h2_le : (2 : ℝ) ^ (17 / 18 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 2)
    calc ((stdExponentialPi n).real {x | 1 < |(f₀ x).im|}) ^ (17 / 18 : ℝ)
        ≤ (2 * Real.exp (-9)) ^ (17 / 18 : ℝ) :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg htail (by norm_num)
      _ = (2 : ℝ) ^ (17 / 18 : ℝ) * (Real.exp (-9)) ^ (17 / 18 : ℝ) :=
          Real.mul_rpow (by norm_num) (Real.exp_pos _).le
      _ ≤ 2 * Real.exp (-17 / 2) := by
          rw [← Real.exp_mul, show -9 * (17 / 18 : ℝ) = -17 / 2 by norm_num]
          exact mul_le_mul_of_nonneg_right h2_le (Real.exp_pos _).le
  have hholder_bound : ((stdExponentialPi n).real {x | 1 < |(f₀ x).im|}) ^ (18 / 17 : ℝ)⁻¹ *
      (∫ x, Real.exp (18 * (f₀ x).re) ∂stdExponentialPi n) ^ (18 : ℝ)⁻¹ ≤ 2 * Real.exp (-7) := by
    calc ((stdExponentialPi n).real {x | 1 < |(f₀ x).im|}) ^ (18 / 17 : ℝ)⁻¹ *
          (∫ x, Real.exp (18 * (f₀ x).re) ∂stdExponentialPi n) ^ (18 : ℝ)⁻¹
        ≤ (2 * Real.exp (-17 / 2)) * Real.exp (1 / 2) :=
          mul_le_mul hq_rpow hp_rpow
            (Real.rpow_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) _) (by positivity)
      _ = 2 * Real.exp (-8) := by rw [mul_assoc, ← Real.exp_add]; norm_num
      _ ≤ 2 * Real.exp (-7) := by gcongr; norm_num
  have hpq : Real.HolderConjugate (18 : ℝ) (18 / 17 : ℝ) := by
    rw [Real.holderConjugate_iff]; norm_num
  have hf₀_half := norm_integral_exp_ge_half_integral_norm_of_holder (stdExponentialPi n)
    hf₀_diff.continuous hf₀_int hf₀_mean hexp_re_int hpq hp_exp_int hholder_bound
  have hexp_factor : ∀ x : Fin n → ℝ, Complex.exp (f x) = Complex.exp m * Complex.exp (f₀ x) :=
    fun x ↦ by rw [← Complex.exp_add]; congr 1; dsimp [f₀]; ring
  have hnorm_factor : ∀ x : Fin n → ℝ,
      ‖Complex.exp (f x)‖ = ‖Complex.exp m‖ * ‖Complex.exp (f₀ x)‖ := fun x ↦ by
    rw [hexp_factor x, norm_mul]
  rw [show (fun x ↦ ‖Complex.exp (f x)‖) = fun x ↦ ‖Complex.exp m‖ * ‖Complex.exp (f₀ x)‖
    from funext hnorm_factor,
    show (fun x ↦ Complex.exp (f x)) = fun x ↦ Complex.exp m * Complex.exp (f₀ x)
    from funext hexp_factor,
    integral_const_mul, integral_const_mul, norm_mul]
  calc (1 / 2 : ℝ) * (‖Complex.exp m‖ * ∫ x, ‖Complex.exp (f₀ x)‖ ∂stdExponentialPi n)
      = ‖Complex.exp m‖ * ((1 / 2 : ℝ) * ∫ x, ‖Complex.exp (f₀ x)‖ ∂stdExponentialPi n) := by ring
    _ ≤ ‖Complex.exp m‖ * ‖∫ x, Complex.exp (f₀ x) ∂stdExponentialPi n‖ :=
        mul_le_mul_of_nonneg_left hf₀_half (norm_nonneg _)

/-- Phase-cancellation lower bound for complex `ℓ¹`-Lipschitz functions with Lipschitz constant
`L ≤ min (1 / (12 * √n)) (1 / 36)` under `stdExponentialPi n`. -/
theorem exponential_norm_integral_exp_ge_half_of_le {n : ℕ} {L : ℝ}
    (hL : L ≤ min (1 / (12 * √(n : ℝ))) (1 / 36))
    {f : (Fin n → ℝ) → ℂ} (hf : IsL1Lipschitz L f) :
    (1 / 2 : ℝ) * ∫ x, ‖Complex.exp (f x)‖ ∂stdExponentialPi n ≤
      ‖∫ x, Complex.exp (f x) ∂stdExponentialPi n‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : (fun x : Fin 0 → ℝ ↦ Complex.exp (f x)) = fun _ ↦ Complex.exp (f 0) :=
      funext fun x ↦ by rw [Subsingleton.elim x 0]
    have h2 : (fun x : Fin 0 → ℝ ↦ ‖Complex.exp (f x)‖) = fun _ ↦ ‖Complex.exp (f 0)‖ :=
      funext fun x ↦ by rw [Subsingleton.elim x 0]
    rw [h1, h2, integral_const, integral_const, probReal_univ, one_smul, one_smul]
    linarith [norm_nonneg (Complex.exp (f 0))]
  · let L₀ : ℝ := min (1 / (12 * √(n : ℝ))) (1 / 36)
    have hL₀_pos : 0 < L₀ := lt_min
      (by have h1 : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn); positivity)
      (by norm_num)
    have hf₀ : IsL1Lipschitz L₀ f := hf.mono hL
    let σ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hσ_pos : ∀ k : ℕ, 0 < σ k := fun k ↦ by positivity
    have hσ_le1 : ∀ k : ℕ, σ k ≤ 1 := fun k ↦
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    let fseq : ℕ → (Fin n → ℝ) → ℂ := fun k ↦ mollifyExp n (σ k) f
    have hstep : ∀ k : ℕ,
        (1 / 2 : ℝ) * ∫ x, ‖Complex.exp (fseq k x)‖ ∂stdExponentialPi n ≤
          ‖∫ x, Complex.exp (fseq k x) ∂stdExponentialPi n‖ := fun k ↦
      exponential_norm_integral_exp_ge_half_of_differentiable hn hL₀_pos le_rfl
        (differentiable_mollifyExp hn hL₀_pos (hσ_pos k) hf₀)
        (isL1Lipschitz_mollifyExp hL₀_pos.le hf₀ (σ k))
    have hL₀_lt1 : L₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let bound : (Fin n → ℝ) → ℝ :=
      fun x ↦ Real.exp (‖f 0‖ + L₀ * n) * Real.exp (L₀ * l1Norm x)
    have hbound_int : Integrable bound (stdExponentialPi n) :=
      (integrable_exp_mul_l1Norm_stdExponentialPi n hL₀_lt1).const_mul _
    have hfseq_cont : ∀ k : ℕ, Continuous (fseq k) :=
      fun k ↦ (isL1Lipschitz_mollifyExp hL₀_pos.le hf₀ (σ k)).continuous
    have hfseq_bound : ∀ k : ℕ, ∀ x : Fin n → ℝ, ‖Complex.exp (fseq k x)‖ ≤ bound x := fun k x ↦ by
      rw [Complex.norm_exp]
      have h1 : (fseq k x).re ≤ ‖f 0‖ + L₀ * n + L₀ * l1Norm x := by
        calc (fseq k x).re ≤ ‖fseq k x‖ := Complex.re_le_norm _
          _ = ‖(fseq k x - f x) + (f x - f 0) + f 0‖ := by ring_nf
          _ ≤ ‖(fseq k x - f x) + (f x - f 0)‖ + ‖f 0‖ := norm_add_le _ _
          _ ≤ ‖fseq k x - f x‖ + ‖f x - f 0‖ + ‖f 0‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ L₀ * σ k * n + L₀ * l1Norm (x - 0) + ‖f 0‖ :=
              add_le_add (add_le_add (norm_mollifyExp_sub_le hL₀_pos.le (hσ_pos k) hf₀ x)
                (hf₀ x 0)) le_rfl
          _ ≤ L₀ * 1 * n + L₀ * l1Norm x + ‖f 0‖ := by rw [sub_zero]; gcongr; exact hσ_le1 k
          _ = ‖f 0‖ + L₀ * n + L₀ * l1Norm x := by ring
      exact (Real.exp_le_exp.mpr h1).trans_eq (by dsimp [bound]; rw [Real.exp_add])
    have hσ_tend : Tendsto σ atTop (𝓝 0) := by
      simp only [σ, one_div]
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hfseq_tend : ∀ x : Fin n → ℝ, Tendsto (fun k ↦ fseq k x) atTop (𝓝 (f x)) := fun x ↦
      tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm (f := fun k ↦ fseq k x - f x)
        (fun k ↦ norm_mollifyExp_sub_le hL₀_pos.le (hσ_pos k) hf₀ x)
        (by simpa using (hσ_tend.const_mul L₀).mul_const (n : ℝ)))
    have htend_cexp := tendsto_integral_of_dominated_convergence bound
      (fun k ↦ (Complex.continuous_exp.comp (hfseq_cont k)).aestronglyMeasurable) hbound_int
      (fun k ↦ .of_forall (hfseq_bound k))
      (.of_forall fun x ↦ (Complex.continuous_exp.tendsto _).comp (hfseq_tend x))
    have htend_norm := tendsto_integral_of_dominated_convergence bound
      (fun k ↦ (Complex.continuous_exp.comp (hfseq_cont k)).norm.aestronglyMeasurable) hbound_int
      (fun k ↦ .of_forall fun x ↦ by simpa using hfseq_bound k x)
      (.of_forall fun x ↦
        (continuous_norm.tendsto _).comp ((Complex.continuous_exp.tendsto _).comp (hfseq_tend x)))
    exact le_of_tendsto_of_tendsto' (htend_norm.const_mul (1 / 2 : ℝ)) htend_cexp.norm hstep

/-- Phase-cancellation lower bound for complex `ℓ¹`-Lipschitz functions with Lipschitz constant
`min (1 / (12 * √n)) (1 / 36)` under `stdExponentialPi n`. -/
theorem exponential_norm_integral_exp_ge_half {n : ℕ}
    {f : (Fin n → ℝ) → ℂ}
    (hf : IsL1Lipschitz (min (1 / (12 * √(n : ℝ))) (1 / 36)) f) :
    (1 / 2 : ℝ) * ∫ x, ‖Complex.exp (f x)‖ ∂stdExponentialPi n ≤
      ‖∫ x, Complex.exp (f x) ∂stdExponentialPi n‖ :=
  exponential_norm_integral_exp_ge_half_of_le le_rfl hf

/-! ### Inductive perturbation bound and non-vanishing of sparse exponential integrals -/

private lemma three_le_sqrt {r : ℝ} (hr : 9 ≤ r) : (3 : ℝ) ≤ √r := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by linarith)

private lemma exponential_norm_integral_exp_ge_half_of_coordSupport {n : ℕ} {r L : ℝ}
    (hr : 9 ≤ r) (hL0 : 0 ≤ L) (hL : L ≤ 1 / (12 * √r))
    {J : Finset (Fin n)} (hJ_card : (J.card : ℝ) ≤ r)
    {F : (Fin n → ℝ) → ℂ} (hsupp : coordSupport F ⊆ J) (hF : IsL1Lipschitz L F) :
    (1 / 2 : ℝ) * ∫ x, ‖Complex.exp (F x)‖ ∂stdExponentialPi n ≤
      ‖∫ x, Complex.exp (F x) ∂stdExponentialPi n‖ := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  let k : ℕ := Nat.floor r
  have hr_nonneg : 0 ≤ r := by linarith
  have hk_ge9 : 9 ≤ k := Nat.le_floor (by exact_mod_cast hr)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  let e : {j : Fin n // j ∈ J} ↪ Fin k :=
    (J.orderIsoOfFin rfl).symm.toEquiv.toEmbedding.trans
      (Fin.castLEEmb ((Nat.le_floor_iff hr_nonneg).mpr hJ_card))
  have hL_bound : L ≤ min (1 / (12 * √(k : ℝ))) (1 / 36) := le_min
    (hL.trans (one_div_le_one_div_of_le (by positivity)
      (by linarith [Real.sqrt_le_sqrt (Nat.floor_le hr_nonneg)])))
    (hL.trans (one_div_le_one_div_of_le (by norm_num) (by linarith [three_le_sqrt hr])))
  have hhalf := exponential_norm_integral_exp_ge_half_of_le hL_bound
    (isL1Lipschitz_liftFromEmbedding J e hL0 hF)
  have hsupp_exp : coordSupport (fun x ↦ Complex.exp (F x)) ⊆ J :=
    (coordSupport_comp_subset Complex.exp F).trans hsupp
  rw [stdExponentialPi_def,
    integral_pi_eq_of_coordSupport_subset J e (TauCeti.Probability.laplaceMeasure 0 1)
      (fun x ↦ Complex.exp (F x)) hsupp_exp,
    integral_pi_eq_of_coordSupport_subset J e (TauCeti.Probability.laplaceMeasure 0 1)
      (fun x ↦ ‖Complex.exp (F x)‖)
      ((coordSupport_comp_subset norm (fun x ↦ Complex.exp (F x))).trans hsupp_exp),
    ← stdExponentialPi_def]
  exact hhalf

private lemma exponential_homotopy_bound {n : ℕ} {L L_ψ τ : ℝ}
    (hL : 0 ≤ L) (hτ : 0 ≤ τ)
    {ϕ ϕ_hat ψ_ext : (Fin n → ℝ) → ℂ}
    (hlip : IsL1Lipschitz L ϕ) (hlip_hat : IsL1Lipschitz L ϕ_hat)
    (hlip_ψ : IsL1Lipschitz L_ψ ψ_ext)
    (hdiff : ∀ x : Fin n → ℝ, ‖ϕ x - ϕ_hat x‖ ≤ τ)
    (hL_dom : 4 * L + L_ψ < 1)
    (hhalf : ∀ s ∈ Icc (0 : ℝ) 1,
      let Φ : (Fin n → ℝ) → ℂ :=
        fun x ↦ ((1 - s : ℝ) : ℂ) * ϕ x + (s : ℂ) * ϕ_hat x + ψ_ext x
      (1 / 2 : ℝ) * ∫ x, ‖Complex.exp (Φ x)‖ ∂stdExponentialPi n ≤
        ‖∫ x, Complex.exp (Φ x) ∂stdExponentialPi n‖) :
    let I_hat : ℂ := ∫ x, Complex.exp (ϕ_hat x + ψ_ext x) ∂stdExponentialPi n
    let I : ℂ := ∫ x, Complex.exp (ϕ x + ψ_ext x) ∂stdExponentialPi n
    I_hat ≠ 0 ∧ I ≠ 0 ∧ ∃ α : ℂ, I_hat = Complex.exp α * I ∧ ‖α‖ ≤ 2 * τ := by
  let Φ : ℝ → (Fin n → ℝ) → ℂ :=
    fun s x ↦ ((1 - s : ℝ) : ℂ) * ϕ x + (s : ℂ) * ϕ_hat x + ψ_ext x
  let G : ℝ → ℂ := fun s ↦ ∫ x, Complex.exp (Φ s x) ∂stdExponentialPi n
  let G' : ℝ → ℂ := fun s ↦ ∫ x, (ϕ_hat x - ϕ x) * Complex.exp (Φ s x) ∂stdExponentialPi n
  have hΦ_lip : ∀ s ∈ Icc (-1 : ℝ) 2, IsL1Lipschitz (4 * L + L_ψ) (Φ s) := fun s hs ↦ by
    have h1s : ‖((1 - s : ℝ) : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hs.2],
        by linarith [hs.1]⟩
    have hs2 : ‖(s : ℂ)‖ ≤ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hs.1],
        by linarith [hs.2]⟩
    have hcomb : IsL1Lipschitz (4 * L) (fun x ↦ ((1 - s : ℝ) : ℂ) * ϕ x + (s : ℂ) * ϕ_hat x) := by
      convert ((hlip.const_mul ((1 - s : ℝ) : ℂ)).mono (mul_le_mul_of_nonneg_right h1s hL)).add
        ((hlip_hat.const_mul (s : ℂ)).mono (mul_le_mul_of_nonneg_right hs2 hL)) using 1; ring
    exact hcomb.add hlip_ψ
  have hΦ_cont : ∀ s : ℝ, Continuous (Φ s) := fun s ↦
    ((continuous_const.mul hlip.continuous).add
      (continuous_const.mul hlip_hat.continuous)).add hlip_ψ.continuous
  let A₀ : ℝ := ‖ϕ 0‖ + 2 * τ + ‖ψ_ext 0‖
  let L₀ : ℝ := L + L_ψ
  have hL₀_lt1 : L₀ < 1 := by linarith
  let bound : (Fin n → ℝ) → ℝ := fun x ↦ Real.exp A₀ * Real.exp (L₀ * l1Norm x)
  have hbound_int : Integrable bound (stdExponentialPi n) :=
    (integrable_exp_mul_l1Norm_stdExponentialPi n hL₀_lt1).const_mul _
  have hexp_bound : ∀ s ∈ Icc (-1 : ℝ) 2, ∀ x : Fin n → ℝ,
      ‖Complex.exp (Φ s x)‖ ≤ bound x := fun s hs x ↦ by
    rw [Complex.norm_exp]
    have hs_abs : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hϕx : ‖ϕ x‖ ≤ ‖ϕ 0‖ + L * l1Norm x := by
      simpa using (norm_add_le (ϕ 0) (ϕ x - ϕ 0)).trans' (by rw [add_sub_cancel]) |>.trans
        (add_le_add le_rfl (hlip x 0))
    have hψx : ‖ψ_ext x‖ ≤ ‖ψ_ext 0‖ + L_ψ * l1Norm x := by
      simpa using (norm_add_le (ψ_ext 0) (ψ_ext x - ψ_ext 0)).trans'
        (by rw [add_sub_cancel]) |>.trans (add_le_add le_rfl (hlip_ψ x 0))
    have hΦ_eq : Φ s x = (ϕ x + (s : ℂ) * (ϕ_hat x - ϕ x)) + ψ_ext x := by
      dsimp [Φ]; push_cast; ring
    have hre : (Φ s x).re ≤ A₀ + L₀ * l1Norm x := by
      calc (Φ s x).re ≤ ‖Φ s x‖ := Complex.re_le_norm _
        _ ≤ (‖ϕ x‖ + |s| * ‖ϕ_hat x - ϕ x‖) + ‖ψ_ext x‖ := by
            rw [hΦ_eq]; refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
            refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ((‖ϕ 0‖ + L * l1Norm x) + 2 * τ) + (‖ψ_ext 0‖ + L_ψ * l1Norm x) := by
            gcongr; rw [norm_sub_rev]; exact hdiff x
        _ = A₀ + L₀ * l1Norm x := by dsimp [A₀, L₀]; ring
    exact (Real.exp_le_exp.mpr hre).trans_eq (by dsimp [bound]; rw [Real.exp_add])
  have hderiv_bound : ∀ s ∈ Icc (-1 : ℝ) 2, ∀ x : Fin n → ℝ,
      ‖(ϕ_hat x - ϕ x) * Complex.exp (Φ s x)‖ ≤ τ * bound x := fun s hs x ↦ by
    rw [norm_mul]
    exact mul_le_mul (by rw [norm_sub_rev]; exact hdiff x) (hexp_bound s hs x) (norm_nonneg _) hτ
  have hderiv_meas : ∀ s : ℝ,
      AEStronglyMeasurable (fun x ↦ (ϕ_hat x - ϕ x) * Complex.exp (Φ s x))
        (stdExponentialPi n) := fun s ↦
    ((hlip_hat.continuous.sub hlip.continuous).mul
      (Complex.continuous_exp.comp (hΦ_cont s))).aestronglyMeasurable
  have hG_deriv_ioo : ∀ s₀ ∈ Ioo (-1 : ℝ) 2, HasDerivAt G (G' s₀) s₀ := fun s₀ hs₀ ↦ by
    have hF_int : Integrable (fun x ↦ Complex.exp (Φ s₀ x)) (stdExponentialPi n) :=
      integrable_exp_of_isL1Lipschitz hL_dom (hΦ_lip s₀ (Ioo_subset_Icc_self hs₀))
    have h_diff : ∀ᵐ x ∂stdExponentialPi n, ∀ s ∈ Ioo (-1 : ℝ) 2,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (Φ t x))
          ((ϕ_hat x - ϕ x) * Complex.exp (Φ s x)) s := .of_forall fun x s _ ↦ by
      have hΦ_eq : (fun t : ℝ ↦ Φ t x) =
          fun t : ℝ ↦ ϕ x + (t : ℂ) * (ϕ_hat x - ϕ x) + ψ_ext x := by
        ext t; dsimp [Φ]; push_cast; ring
      have hd1 : HasDerivAt (fun t : ℝ ↦ Φ t x) (ϕ_hat x - ϕ x) s := by
        rw [hΦ_eq]; simpa using ((Complex.ofRealCLM.hasDerivAt.mul_const
          (ϕ_hat x - ϕ x)).const_add (ϕ x)).add_const (ψ_ext x)
      exact hd1.cexp.congr_deriv (mul_comm _ _)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds hs₀)
      (.of_forall fun s ↦ (Complex.continuous_exp.comp (hΦ_cont s)).aestronglyMeasurable)
      hF_int (hderiv_meas s₀)
      (.of_forall fun x s hs ↦ hderiv_bound s (Ioo_subset_Icc_self hs) x)
      (hbound_int.const_mul τ) h_diff).2
  have hG_cont : ContinuousOn G (Icc 0 1) := fun s₀ hs₀ ↦
    (hG_deriv_ioo s₀ ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩).continuousAt.continuousWithinAt
  have hG_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt G (G' s) s := fun s hs ↦
    hG_deriv_ioo s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hG'_cont : ContinuousOn G' (Icc 0 1) := fun s₀ hs₀ ↦ by
    have hnhds : Ioo (-1 : ℝ) 2 ∈ 𝓝 s₀ :=
      isOpen_Ioo.mem_nhds ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
    have hcont_pt : ∀ x : Fin n → ℝ,
        ContinuousAt (fun s : ℝ ↦ (ϕ_hat x - ϕ x) * Complex.exp (Φ s x)) s₀ := fun x ↦
      (by dsimp [Φ]; fun_prop :
        Continuous (fun s : ℝ ↦ (ϕ_hat x - ϕ x) * Complex.exp (Φ s x))).continuousAt
    exact (continuousAt_of_dominated
      (F := fun s x ↦ (ϕ_hat x - ϕ x) * Complex.exp (Φ s x))
      (.of_forall hderiv_meas) (eventually_of_mem hnhds fun s hs ↦
        .of_forall fun x ↦ hderiv_bound s (Ioo_subset_Icc_self hs) x)
      (hbound_int.const_mul τ) (.of_forall hcont_pt)).continuousWithinAt
  have hG_ne : ∀ s ∈ Icc (0 : ℝ) 1, G s ≠ 0 := fun s hs ↦ by
    have hint_norm : Integrable (fun x ↦ ‖Complex.exp (Φ s x)‖) (stdExponentialPi n) :=
      (integrable_exp_of_isL1Lipschitz hL_dom
        (hΦ_lip s ⟨by linarith [hs.1], by linarith [hs.2]⟩)).norm
    have hsupp_univ : Function.support (fun x ↦ ‖Complex.exp (Φ s x)‖) = Set.univ := by
      ext x; simp [Complex.norm_exp, (Real.exp_pos _).ne']
    have hint_pos : 0 < ∫ x, ‖Complex.exp (Φ s x)‖ ∂stdExponentialPi n := by
      rw [integral_pos_iff_support_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _) hint_norm,
        hsupp_univ, measure_univ]; simp
    have hle := hhalf s hs; dsimp only at hle
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hle)
  have hG'_le : ∀ s ∈ Icc (0 : ℝ) 1, ‖G' s‖ ≤ (2 * τ) * ‖G s‖ := fun s hs ↦ by
    have hint_norm : Integrable (fun x ↦ ‖Complex.exp (Φ s x)‖) (stdExponentialPi n) :=
      (integrable_exp_of_isL1Lipschitz hL_dom
        (hΦ_lip s ⟨by linarith [hs.1], by linarith [hs.2]⟩)).norm
    have hint_G' : Integrable
        (fun x ↦ (ϕ_hat x - ϕ x) * Complex.exp (Φ s x)) (stdExponentialPi n) :=
      (hbound_int.const_mul τ).mono' (hderiv_meas s)
        (.of_forall fun x ↦ hderiv_bound s ⟨by linarith [hs.1], by linarith [hs.2]⟩ x)
    have h1 : ‖G' s‖ ≤ τ * ∫ x, ‖Complex.exp (Φ s x)‖ ∂stdExponentialPi n := by
      calc ‖G' s‖ ≤ ∫ x, ‖(ϕ_hat x - ϕ x) * Complex.exp (Φ s x)‖ ∂stdExponentialPi n :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x, τ * ‖Complex.exp (Φ s x)‖ ∂stdExponentialPi n := by
            refine integral_mono hint_G'.norm (hint_norm.const_mul τ) fun x ↦ ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (by rw [norm_sub_rev]; exact hdiff x) (norm_nonneg _)
        _ = τ * ∫ x, ‖Complex.exp (Φ s x)‖ ∂stdExponentialPi n := integral_const_mul _ _
    have h2 : ∫ x, ‖Complex.exp (Φ s x)‖ ∂stdExponentialPi n ≤ 2 * ‖G s‖ := by
      have hle := hhalf s hs; dsimp only at hle; linarith
    calc ‖G' s‖ ≤ τ * ∫ x, ‖Complex.exp (Φ s x)‖ ∂stdExponentialPi n := h1
      _ ≤ τ * (2 * ‖G s‖) := mul_le_mul_of_nonneg_left h2 hτ
      _ = (2 * τ) * ‖G s‖ := by ring
  obtain ⟨α, hG1_eq, hα_le⟩ :=
    exists_exp_mul_eq_of_hasDerivAt_Icc hG_cont hG'_cont hG_deriv hG_ne hG'_le
  have hG1 : G 1 = ∫ x, Complex.exp (ϕ_hat x + ψ_ext x) ∂stdExponentialPi n :=
    integral_congr_ae (.of_forall fun x ↦ by simp [Φ])
  have hG0 : G 0 = ∫ x, Complex.exp (ϕ x + ψ_ext x) ∂stdExponentialPi n :=
    integral_congr_ae (.of_forall fun x ↦ by simp [Φ])
  rw [hG1, hG0] at hG1_eq
  refine ⟨?_, ?_, α, hG1_eq, hα_le⟩
  · simpa [hG1] using hG_ne 1 (right_mem_Icc.mpr zero_le_one)
  · simpa [hG0] using hG_ne 0 (left_mem_Icc.mpr zero_le_one)

private lemma exponential_perturbation_base {n : ℕ} {r L : ℝ} (hr : 9 ≤ r)
    (hL0 : 0 ≤ L) (hL : L ≤ 1 / (12 * √r))
    {J : Finset (Fin n)} (hJ_card : (J.card : ℝ) ≤ r)
    {ϕ ϕ_hat : (Fin n → ℝ) → ℂ}
    (hlip : IsL1Lipschitz L ϕ) (hsupp : coordSupport ϕ ⊆ J)
    (hlip_hat : IsL1Lipschitz L ϕ_hat) (hsupp_hat : coordSupport ϕ_hat ⊆ J)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hdiff : ∀ x : Fin n → ℝ, ‖ϕ x - ϕ_hat x‖ ≤ τ) :
    let I_hat : ℂ := ∫ x, Complex.exp (ϕ_hat x) ∂stdExponentialPi n
    let I : ℂ := ∫ x, Complex.exp (ϕ x) ∂stdExponentialPi n
    I_hat ≠ 0 ∧ I ≠ 0 ∧ ∃ α : ℂ, I_hat = Complex.exp α * I ∧ ‖α‖ ≤ 2 * τ := by
  have hsqrt3 : (3 : ℝ) ≤ √r := three_le_sqrt hr
  have hL_dom : 4 * L + 0 < 1 := by
    have h1 : 1 / (12 * √r) ≤ 1 / 36 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hhalf : ∀ s ∈ Icc (0 : ℝ) 1,
      let Φ : (Fin n → ℝ) → ℂ :=
        fun x ↦ ((1 - s : ℝ) : ℂ) * ϕ x + (s : ℂ) * ϕ_hat x + 0
      (1 / 2 : ℝ) * ∫ x, ‖Complex.exp (Φ x)‖ ∂stdExponentialPi n ≤
        ‖∫ x, Complex.exp (Φ x) ∂stdExponentialPi n‖ := fun s hs ↦ by
    let Φ : (Fin n → ℝ) → ℂ :=
      fun x ↦ ((1 - s : ℝ) : ℂ) * ϕ x + (s : ℂ) * ϕ_hat x + 0
    have hΦ_supp : coordSupport Φ ⊆ J := coordSupport_subset_of_dependsOn Φ J fun x y hxy ↦ by
      simp [Φ, eq_of_eqOn_coordSupport ϕ fun j hj ↦ hxy j (hsupp hj),
        eq_of_eqOn_coordSupport ϕ_hat fun j hj ↦ hxy j (hsupp_hat hj)]
    have hΦ_lip : IsL1Lipschitz L Φ := by simpa [Φ] using hlip.convexCombo hlip_hat hs.1 hs.2
    exact exponential_norm_integral_exp_ge_half_of_coordSupport hr hL0 hL hJ_card hΦ_supp hΦ_lip
  simpa using exponential_homotopy_bound hL0 hτ hlip hlip_hat (isL1Lipschitz_const 0)
    hdiff hL_dom hhalf

private lemma isL1Lipschitz_sum_of_coordSupport {n m : ℕ} {B : ℝ}
    {S : Fin m → Finset (Fin n)} {ϕ : Fin m → (Fin n → ℝ) → ℂ} {L : Fin m → ℝ}
    (hL0 : ∀ i : Fin m, 0 ≤ L i)
    (hlip : ∀ i : Fin m, IsL1Lipschitz (L i) (ϕ i))
    (hsupp : ∀ i : Fin m, coordSupport (ϕ i) ⊆ S i)
    (hsum : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ S i, L i) ≤ B) :
    IsL1Lipschitz B (fun x ↦ ∑ i : Fin m, ϕ i x) := by
  classical
  intro x y
  calc ‖∑ i : Fin m, ϕ i x - ∑ i : Fin m, ϕ i y‖
      = ‖∑ i : Fin m, (ϕ i x - ϕ i y)‖ := by rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin m, ‖ϕ i x - ϕ i y‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin m, L i * ∑ j ∈ coordSupport (ϕ i), |x j - y j| :=
        Finset.sum_le_sum fun i _ ↦
          norm_sub_le_of_isL1Lipschitz_coordSupport (hL0 i) (hlip i) x y
    _ ≤ ∑ i : Fin m, L i * ∑ j ∈ S i, |x j - y j| :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (hsupp i) fun _ _ _ ↦ abs_nonneg _) (hL0 i)
    _ = ∑ i : Fin m, ∑ j : Fin n, (if j ∈ S i then L i * |x j - y j| else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_univ_mem]
    _ = ∑ j : Fin n, ∑ i : Fin m, (if j ∈ S i then L i * |x j - y j| else 0) := Finset.sum_comm
    _ = ∑ j : Fin n,
          (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ S i, L i) * |x j - y j| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul, Finset.sum_filter]
    _ ≤ ∑ j : Fin n, B * |x j - y j| :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hsum j) (abs_nonneg _)
    _ = B * l1Norm (x - y) := by rw [← Finset.mul_sum]; simp only [l1Norm_def, Pi.sub_apply]

private abbrev ExpPerturbStmt (n m : ℕ) (r : ℝ) : Prop :=
  ∀ {S : Fin (m + 1) → Finset (Fin n)} {ϕ : Fin (m + 1) → (Fin n → ℝ) → ℂ}
    {L : Fin (m + 1) → ℝ}, (∀ i, 0 ≤ L i) →
    (∀ i : Fin (m + 1), IsL1Lipschitz (L i) (ϕ i)) →
    (∀ i : Fin (m + 1), coordSupport (ϕ i) ⊆ S i) →
    (∀ i : Fin (m + 1), ((S i).card : ℝ) ≤ r) →
    (∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin (m + 1) ↦ j ∈ S i, L i) ≤ 1 / (24 * √r)) →
    ∀ {ϕ_hat : (Fin n → ℝ) → ℂ}, IsL1Lipschitz (L (Fin.last m)) ϕ_hat →
    coordSupport ϕ_hat ⊆ S (Fin.last m) →
    ∀ {τ : ℝ}, 0 ≤ τ →
    (∀ x : Fin n → ℝ, ‖ϕ (Fin.last m) x - ϕ_hat x‖ ≤ τ) →
    let I_hat : ℂ := ∫ x, Complex.exp (ϕ_hat x + ∑ i : Fin m, ϕ i.castSucc x)
      ∂stdExponentialPi n
    let I : ℂ := ∫ x, Complex.exp (ϕ (Fin.last m) x + ∑ i : Fin m, ϕ i.castSucc x)
      ∂stdExponentialPi n
    I_hat ≠ 0 ∧ I ≠ 0 ∧ ∃ α : ℂ, I_hat = Complex.exp α * I ∧ ‖α‖ ≤ 2 * τ

private lemma exponential_perturbation_coord {n m : ℕ} {r : ℝ} (ih : ExpPerturbStmt n m r)
    (k : Fin (m + 1)) {S : Fin (m + 1) → Finset (Fin n)}
    {ϕ : Fin (m + 1) → (Fin n → ℝ) → ℂ} {L : Fin (m + 1) → ℝ}
    (hL0 : ∀ i : Fin (m + 1), 0 ≤ L i)
    (hlip : ∀ i : Fin (m + 1), IsL1Lipschitz (L i) (ϕ i))
    (hsupp : ∀ i : Fin (m + 1), coordSupport (ϕ i) ⊆ S i)
    (hcard : ∀ i : Fin (m + 1), ((S i).card : ℝ) ≤ r)
    (hsum : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin (m + 1) ↦ j ∈ S i, L i) ≤ 1 / (24 * √r))
    {ϕ_hat : (Fin n → ℝ) → ℂ} (hlip_hat : IsL1Lipschitz (L k) ϕ_hat)
    (hsupp_hat : coordSupport ϕ_hat ⊆ S k)
    {τ : ℝ} (hτ : 0 ≤ τ) (hdiff : ∀ x : Fin n → ℝ, ‖ϕ k x - ϕ_hat x‖ ≤ τ) :
    let I_hat : ℂ :=
      ∫ x, Complex.exp (∑ i : Fin (m + 1), Function.update ϕ k ϕ_hat i x)
        ∂stdExponentialPi n
    let I : ℂ := ∫ x, Complex.exp (∑ i : Fin (m + 1), ϕ i x) ∂stdExponentialPi n
    I_hat ≠ 0 ∧ I ≠ 0 ∧ ∃ α : ℂ, I_hat = Complex.exp α * I ∧ ‖α‖ ≤ 2 * τ := by
  let σ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap k (Fin.last m)
  have hσ_last : σ (Fin.last m) = k := Equiv.swap_apply_right k (Fin.last m)
  let S' : Fin (m + 1) → Finset (Fin n) := S ∘ σ
  let ϕ' : Fin (m + 1) → (Fin n → ℝ) → ℂ := ϕ ∘ σ
  let L' : Fin (m + 1) → ℝ := L ∘ σ
  have hsum' : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin (m + 1) ↦ j ∈ S' i, L' i) ≤
        1 / (24 * √r) := fun j ↦ by
    have heq : (∑ i ∈ Finset.univ.filter fun i : Fin (m + 1) ↦ j ∈ S' i, L' i) =
        ∑ i ∈ Finset.univ.filter fun i : Fin (m + 1) ↦ j ∈ S i, L i := by
      simp_rw [Finset.sum_filter]; exact Equiv.sum_comp σ (fun i ↦ if j ∈ S i then L i else 0)
    rw [heq]; exact hsum j
  have hres := ih (S := S') (ϕ := ϕ') (L := L')
    (fun i ↦ hL0 (σ i)) (fun i ↦ hlip (σ i)) (fun i ↦ hsupp (σ i)) (fun i ↦ hcard (σ i)) hsum'
    (by simpa [L', hσ_last] using hlip_hat) (by simpa [S', hσ_last] using hsupp_hat) hτ
    (by simpa [ϕ', hσ_last] using hdiff)
  dsimp only at hres ⊢
  have hsum1 : ∀ x : Fin n → ℝ,
      ϕ_hat x + ∑ i : Fin m, ϕ' i.castSucc x =
        ∑ i : Fin (m + 1), Function.update ϕ k ϕ_hat i x := fun x ↦ by
    rw [← Equiv.sum_comp σ (fun i ↦ Function.update ϕ k ϕ_hat i x), Fin.sum_univ_castSucc,
      hσ_last, Function.update_self, add_comm]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : σ i.castSucc ≠ k :=
      fun h ↦ Fin.castSucc_ne_last i (σ.injective (h.trans hσ_last.symm))
    simp [ϕ', Function.update_of_ne hne]
  have hsum2 : ∀ x : Fin n → ℝ,
      ϕ' (Fin.last m) x + ∑ i : Fin m, ϕ' i.castSucc x = ∑ i : Fin (m + 1), ϕ i x := fun x ↦ by
    rw [add_comm (ϕ' (Fin.last m) x), ← Fin.sum_univ_castSucc (fun i ↦ ϕ' i x)]
    exact Equiv.sum_comp σ (fun i ↦ ϕ i x)
  simp_rw [hsum1, hsum2] at hres; exact hres

private lemma exponential_perturbation_step_quad {n m : ℕ} {r : ℝ} (ih : ExpPerturbStmt n m r)
    {S : Fin (m + 2) → Finset (Fin n)} {ϕ : Fin (m + 2) → (Fin n → ℝ) → ℂ}
    {L : Fin (m + 2) → ℝ} (hL0 : ∀ i : Fin (m + 2), 0 ≤ L i)
    (hlip : ∀ i : Fin (m + 2), IsL1Lipschitz (L i) (ϕ i))
    (hsupp : ∀ i : Fin (m + 2), coordSupport (ϕ i) ⊆ S i)
    (hcard : ∀ i : Fin (m + 2), ((S i).card : ℝ) ≤ r)
    (hsum : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin (m + 2) ↦ j ∈ S i, L i) ≤ 1 / (24 * √r))
    (hsum_le : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin (m + 1) ↦ j ∈ S i.castSucc, L i.castSucc) ≤
        1 / (24 * √r)) :
    let J : Finset (Fin n) := S (Fin.last (m + 1))
    let EJ := PiLp 1 (fun _ : {j : Fin n // j ∈ J} ↦ ℝ)
    let Ψ : EJ → ℂ := fun xJ ↦
      ∫ y, Complex.exp (∑ i : Fin (m + 1), fixCoords J (ϕ i.castSucc) xJ.ofLp y)
        ∂stdExponentialPi n
    ∀ xJ₁ xJ₂ : EJ,
      Ψ xJ₁ ≠ 0 ∧ Ψ xJ₂ ≠ 0 ∧
        ∃ α : ℂ, Ψ xJ₁ = Complex.exp α * Ψ xJ₂ ∧
          ‖α‖ ≤ 2 * (1 / (24 * √r) - L (Fin.last (m + 1))) * ‖xJ₁ - xJ₂‖ := by
  intro J EJ Ψ xJ₁ xJ₂
  let S' : Fin (m + 1) → Finset (Fin n) := fun i ↦ S i.castSucc
  let L' : Fin (m + 1) → ℝ := fun i ↦ L i.castSucc
  have hsum_J : ∀ j : {j : Fin n // j ∈ J},
      (∑ i ∈ Finset.univ.filter fun i : Fin (m + 1) ↦ j.1 ∈ S' i, L' i) ≤
        1 / (24 * √r) - L (Fin.last (m + 1)) := fun j ↦ by
    have hsplit : (∑ i ∈ Finset.univ.filter fun i : Fin (m + 2) ↦ j.1 ∈ S i, L i) =
        (∑ i ∈ Finset.univ.filter fun i : Fin (m + 1) ↦ j.1 ∈ S' i, L' i) +
          L (Fin.last (m + 1)) := by
      simp_rw [Finset.sum_filter, Fin.sum_univ_castSucc]; simp [S', L', J, j.2]
    linarith [hsum j.1]
  let g_seq : ℕ → Fin (m + 1) → (Fin n → ℝ) → ℂ := fun k i y ↦
    if (i : ℕ) < k then fixCoords J (ϕ i.castSucc) xJ₁.ofLp y
    else fixCoords J (ϕ i.castSucc) xJ₂.ofLp y
  let I_seq : ℕ → ℂ := fun k ↦
    ∫ y, Complex.exp (∑ i : Fin (m + 1), g_seq k i y) ∂stdExponentialPi n
  let τ_fn : Fin (m + 1) → ℝ := fun k ↦
    L' k * ∑ j : {j : Fin n // j ∈ J}, if j.1 ∈ S' k then |xJ₁ j - xJ₂ j| else 0
  have hg_lip : ∀ k : ℕ, ∀ i : Fin (m + 1), IsL1Lipschitz (L' i) (g_seq k i) := fun k i ↦ by
    dsimp only [g_seq, L']; split_ifs
    · exact (hlip i.castSucc).fixCoords (hL0 i.castSucc) J xJ₁.ofLp
    · exact (hlip i.castSucc).fixCoords (hL0 i.castSucc) J xJ₂.ofLp
  have hg_supp : ∀ k : ℕ, ∀ i : Fin (m + 1), coordSupport (g_seq k i) ⊆ S' i := fun k i ↦ by
    dsimp only [g_seq, S']; split_ifs <;>
      exact (coordSupport_fixCoords_subset J (ϕ i.castSucc) _).trans
        (Finset.sdiff_subset.trans (hsupp i.castSucc))
  have hstep_seq : ∀ k : Fin (m + 1),
      I_seq (k + 1) ≠ 0 ∧ I_seq k ≠ 0 ∧
        ∃ α : ℂ, I_seq (k + 1) = Complex.exp α * I_seq k ∧ ‖α‖ ≤ 2 * τ_fn k := fun k ↦ by
    let ϕ_k_hat : (Fin n → ℝ) → ℂ := fixCoords J (ϕ k.castSucc) xJ₁.ofLp
    have hupd_eq : g_seq (k + 1) = Function.update (g_seq k) k ϕ_k_hat := by
      ext i y; rcases eq_or_ne i k with rfl | hik
      · simp [g_seq, ϕ_k_hat]
      · have hik_val : (i : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hik
        have hlt_iff : ((i : ℕ) < (k : ℕ) + 1) ↔ ((i : ℕ) < (k : ℕ)) := by omega
        simp [g_seq, Function.update_of_ne hik, hlt_iff]
    have hdiff_k : ∀ y : Fin n → ℝ, ‖g_seq k k y - ϕ_k_hat y‖ ≤ τ_fn k := fun y ↦ by
      rw [show g_seq k k y = fixCoords J (ϕ k.castSucc) xJ₂.ofLp y by simp [g_seq]]
      refine (norm_fixCoords_sub_le_l1_of_lip (hL0 k.castSucc) (hlip k.castSucc)
        J xJ₂.ofLp xJ₁.ofLp y).trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (hL0 k.castSucc))
      by_cases hj1 : j.1 ∈ coordSupport (ϕ k.castSucc)
      · have hj2 : j.1 ∈ S' k := hsupp k.castSucc hj1
        simp [hj1, hj2, abs_sub_comm]
      · by_cases hj2 : j.1 ∈ S' k <;> simp [hj1, hj2, abs_nonneg]
    have hτk_nonneg : 0 ≤ τ_fn k :=
      mul_nonneg (hL0 k.castSucc) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    have hcoord := exponential_perturbation_coord ih k (fun i ↦ hL0 i.castSucc) (hg_lip k)
      (hg_supp k) (fun i ↦ hcard i.castSucc) hsum_le
      ((hlip k.castSucc).fixCoords (hL0 k.castSucc) J xJ₁.ofLp)
      ((coordSupport_fixCoords_subset J (ϕ k.castSucc) xJ₁.ofLp).trans
        (Finset.sdiff_subset.trans (hsupp k.castSucc))) hτk_nonneg hdiff_k
    dsimp only at hcoord; rwa [← hupd_eq] at hcoord
  let τ' : ℕ → ℝ := fun k ↦ if h : k < m + 1 then τ_fn ⟨k, h⟩ else 0
  have htel : ∀ t : ℕ, t ≤ m + 1 →
      I_seq t ≠ 0 ∧ I_seq 0 ≠ 0 ∧
        ∃ α : ℂ, I_seq t = Complex.exp α * I_seq 0 ∧
          ‖α‖ ≤ 2 * ∑ k ∈ Finset.range t, τ' k := by
    intro t; induction t with
    | zero =>
        intro _; have hI0 : I_seq 0 ≠ 0 := (hstep_seq ⟨0, Nat.zero_lt_succ m⟩).2.1
        exact ⟨hI0, hI0, 0, by simp, by simp⟩
    | succ t ih_t =>
        intro ht; obtain ⟨_, hI0, α₀, hα₀_eq, hα₀_le⟩ := ih_t (Nat.le_of_succ_le ht)
        obtain ⟨hIt1, _, α₁, hα₁_eq, hα₁_le⟩ := hstep_seq ⟨t, ht⟩
        refine ⟨hIt1, hI0, α₁ + α₀, by rw [Complex.exp_add, mul_assoc, ← hα₀_eq, ← hα₁_eq], ?_⟩
        rw [Finset.sum_range_succ, show τ' t =
          τ_fn ⟨t, ht⟩ by dsimp [τ']; split_ifs <;> [rfl; omega]]
        exact (norm_add_le α₁ α₀).trans (by linarith)
  obtain ⟨hIm1, hI0, α, hα_eq, hα_le⟩ := htel (m + 1) le_rfl
  have hIm1_eq : I_seq (m + 1) = Ψ xJ₁ := by
    dsimp only [I_seq, Ψ]; congr 1; ext y; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simp [g_seq, i.isLt]
  have hI0_eq : I_seq 0 = Ψ xJ₂ := by dsimp only [I_seq, Ψ]; congr 1
  have hτ_sum_le :
      (∑ k ∈ Finset.range (m + 1), τ' k) ≤
        (1 / (24 * √r) - L (Fin.last (m + 1))) * ‖xJ₁ - xJ₂‖ := by
    have hsum_eq : ∑ k ∈ Finset.range (m + 1), τ' k = ∑ k : Fin (m + 1), τ_fn k := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by
        dsimp [τ']; split_ifs with hk <;> [rfl; exact absurd k.isLt hk]
    rw [hsum_eq]
    calc ∑ k : Fin (m + 1), τ_fn k
        = ∑ k : Fin (m + 1), ∑ j : {j : Fin n // j ∈ J},
            (if j.1 ∈ S' k then L' k * |xJ₁ j - xJ₂ j| else 0) :=
          Finset.sum_congr rfl fun k _ ↦ by
            dsimp only [τ_fn]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      _ = ∑ j : {j : Fin n // j ∈ J}, ∑ k : Fin (m + 1),
            (if j.1 ∈ S' k then L' k * |xJ₁ j - xJ₂ j| else 0) := Finset.sum_comm
      _ = ∑ j : {j : Fin n // j ∈ J},
            (∑ k ∈ Finset.univ.filter fun k : Fin (m + 1) ↦ j.1 ∈ S' k, L' k) *
              |xJ₁ j - xJ₂ j| :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul, Finset.sum_filter]
      _ ≤ ∑ j : {j : Fin n // j ∈ J},
            (1 / (24 * √r) - L (Fin.last (m + 1))) * |xJ₁ j - xJ₂ j| :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hsum_J j) (abs_nonneg _)
      _ = (1 / (24 * √r) - L (Fin.last (m + 1))) * ‖xJ₁ - xJ₂‖ := by
          rw [← Finset.mul_sum, PiLp.norm_eq_of_L1]; congr 1
  have hα_final : ‖α‖ ≤ 2 * (1 / (24 * √r) - L (Fin.last (m + 1))) * ‖xJ₁ - xJ₂‖ :=
    hα_le.trans ((mul_le_mul_of_nonneg_left hτ_sum_le zero_le_two).trans_eq (by ring))
  rw [← hIm1_eq, ← hI0_eq]; exact ⟨hIm1, hI0, α, hα_eq, hα_final⟩

private lemma exponential_perturbation_step {n m : ℕ} {r : ℝ} (hr : 9 ≤ r)
    (ih : ExpPerturbStmt n m r)
    {S : Fin (m + 2) → Finset (Fin n)} {ϕ : Fin (m + 2) → (Fin n → ℝ) → ℂ}
    {L : Fin (m + 2) → ℝ} (hL0 : ∀ i : Fin (m + 2), 0 ≤ L i)
    (hlip : ∀ i : Fin (m + 2), IsL1Lipschitz (L i) (ϕ i))
    (hsupp : ∀ i : Fin (m + 2), coordSupport (ϕ i) ⊆ S i)
    (hcard : ∀ i : Fin (m + 2), ((S i).card : ℝ) ≤ r)
    (hsum : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin (m + 2) ↦ j ∈ S i, L i) ≤ 1 / (24 * √r))
    {ϕ_hat : (Fin n → ℝ) → ℂ} (hlip_hat : IsL1Lipschitz (L (Fin.last (m + 1))) ϕ_hat)
    (hsupp_hat : coordSupport ϕ_hat ⊆ S (Fin.last (m + 1)))
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hdiff : ∀ x : Fin n → ℝ, ‖ϕ (Fin.last (m + 1)) x - ϕ_hat x‖ ≤ τ) :
    let I_hat : ℂ :=
      ∫ x, Complex.exp (ϕ_hat x + ∑ i : Fin (m + 1), ϕ i.castSucc x)
        ∂stdExponentialPi n
    let I : ℂ :=
      ∫ x, Complex.exp (ϕ (Fin.last (m + 1)) x + ∑ i : Fin (m + 1), ϕ i.castSucc x)
        ∂stdExponentialPi n
    I_hat ≠ 0 ∧ I ≠ 0 ∧ ∃ α : ℂ, I_hat = Complex.exp α * I ∧ ‖α‖ ≤ 2 * τ := by
  let J : Finset (Fin n) := S (Fin.last (m + 1))
  have hsum_le : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin (m + 1) ↦ j ∈ S i.castSucc, L i.castSucc) ≤
        1 / (24 * √r) := fun j ↦ by
    have hsplit : (∑ i ∈ Finset.univ.filter fun i : Fin (m + 2) ↦ j ∈ S i, L i) =
        (∑ i ∈ Finset.univ.filter fun i : Fin (m + 1) ↦ j ∈ S i.castSucc, L i.castSucc) +
          (if j ∈ J then L (Fin.last (m + 1)) else 0) := by
      simp_rw [Finset.sum_filter, Fin.sum_univ_castSucc]; rfl
    have hnonneg : 0 ≤ (if j ∈ J then L (Fin.last (m + 1)) else 0) := by
      split_ifs <;> [exact hL0 _; exact le_rfl]
    linarith [hsum j]
  rcases J.eq_empty_or_nonempty with hJ_empty | hJ_ne
  · have hconst_of : ∀ g : (Fin n → ℝ) → ℂ, coordSupport g ⊆ J → ∀ x, g x = g 0 :=
      fun g hg x ↦ eq_of_eqOn_coordSupport g fun j hj ↦
        False.elim (by simpa [hJ_empty] using hg hj)
    have hlast_const := hconst_of _ (hsupp (Fin.last (m + 1)))
    have hhat_const := hconst_of _ hsupp_hat
    have hih := ih (fun i ↦ hL0 i.castSucc) (fun i ↦ hlip i.castSucc) (fun i ↦ hsupp i.castSucc)
      (fun i ↦ hcard i.castSucc) hsum_le (hlip (Fin.last m).castSucc) (hsupp (Fin.last m).castSucc)
      le_rfl (fun _ ↦ by simp)
    let I_base : ℂ := ∫ x, Complex.exp (∑ i : Fin (m + 1), ϕ i.castSucc x) ∂stdExponentialPi n
    have hI_base_ne : I_base ≠ 0 := by
      have hsum_eq : ∀ x : Fin n → ℝ,
          ϕ (Fin.last m).castSucc x + ∑ i : Fin m, ϕ i.castSucc.castSucc x =
            ∑ i : Fin (m + 1), ϕ i.castSucc x :=
        fun x ↦ (add_comm _ _).trans (Fin.sum_univ_castSucc (fun i ↦ ϕ i.castSucc x)).symm
      simpa [I_base, hsum_eq] using hih.1
    have hI_hat_eq :
        ∫ x, Complex.exp (ϕ_hat x + ∑ i : Fin (m + 1), ϕ i.castSucc x) ∂stdExponentialPi n =
          Complex.exp (ϕ_hat 0) * I_base := by
      rw [show (fun x ↦ Complex.exp (ϕ_hat x + ∑ i : Fin (m + 1), ϕ i.castSucc x)) =
          fun x ↦ Complex.exp (ϕ_hat 0) * Complex.exp (∑ i : Fin (m + 1), ϕ i.castSucc x) from
        funext fun x ↦ by rw [hhat_const x, Complex.exp_add], integral_const_mul]
    have hI_eq :
        ∫ x, Complex.exp (ϕ (Fin.last (m + 1)) x + ∑ i : Fin (m + 1), ϕ i.castSucc x)
          ∂stdExponentialPi n = Complex.exp (ϕ (Fin.last (m + 1)) 0) * I_base := by
      rw [show (fun x ↦ Complex.exp (ϕ (Fin.last (m + 1)) x + ∑ i : Fin (m + 1), ϕ i.castSucc x)) =
          fun x ↦ Complex.exp (ϕ (Fin.last (m + 1)) 0) *
            Complex.exp (∑ i : Fin (m + 1), ϕ i.castSucc x) from
        funext fun x ↦ by rw [hlast_const x, Complex.exp_add], integral_const_mul]
    dsimp only; rw [hI_hat_eq, hI_eq]
    refine ⟨mul_ne_zero (Complex.exp_ne_zero _) hI_base_ne,
      mul_ne_zero (Complex.exp_ne_zero _) hI_base_ne,
      ϕ_hat 0 - ϕ (Fin.last (m + 1)) 0,
      by rw [← mul_assoc, ← Complex.exp_add, sub_add_cancel],
      by rw [norm_sub_rev]; exact (hdiff 0).trans (by linarith)⟩
  · have hprob : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 1) :=
      TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
    obtain ⟨j₀, hj₀⟩ := hJ_ne
    let L_last : ℝ := L (Fin.last (m + 1))
    have hL_last_nonneg : 0 ≤ L_last := hL0 (Fin.last (m + 1))
    have hL_last_le : L_last ≤ 1 / (24 * √r) :=
      (Finset.single_le_sum (fun i _ ↦ hL0 i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩)).trans (hsum j₀)
    let K_real : ℝ := 2 * (1 / (24 * √r) - L_last)
    have hK_nonneg : 0 ≤ K_real := by dsimp [K_real]; linarith
    have hΨ_quad := exponential_perturbation_step_quad ih hL0 hlip hsupp hcard hsum hsum_le
    obtain ⟨ψ, hψ_lip, _, hψ_exp⟩ := Complex.exists_lipschitzWith_exp_eq
      (K := (⟨K_real, hK_nonneg⟩ : ℝ≥0)) (hΨ_quad 0 0).1 fun x y ↦ (hΨ_quad x y).2.2
    let ψ_ext : (Fin n → ℝ) → ℂ :=
      fun x ↦ ψ (WithLp.toLp 1 (fun j : {j : Fin n // j ∈ J} ↦ x j.1))
    have hψ_ext_supp : coordSupport ψ_ext ⊆ J :=
      coordSupport_subset_of_dependsOn ψ_ext J fun x y hxy ↦ by
        simp [ψ_ext, show (fun j : {j : Fin n // j ∈ J} ↦ x j.1) = fun j ↦ y j.1 from
          funext fun j ↦ hxy j.1 j.2]
    have hψ_ext_lip : IsL1Lipschitz K_real ψ_ext := fun x y ↦ by
      refine (hψ_lip.norm_sub_le _ _).trans ?_
      rw [PiLp.norm_eq_of_L1]
      refine mul_le_mul_of_nonneg_left ?_ hK_nonneg
      rw [l1Norm_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j ∈ J)]
      have h0 : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ∉ J), |(x - y) j| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ∈ J), |(x - y) j| =
          ∑ i : {j : Fin n // j ∈ J},
            ‖((WithLp.toLp 1 fun j : {j : Fin n // j ∈ J} ↦ x j.1) -
              WithLp.toLp 1 fun j : {j : Fin n // j ∈ J} ↦ y j.1).ofLp i‖ := by
        rw [Finset.filter_univ_mem J, ← Finset.sum_coe_sort J]; simp [Real.norm_eq_abs]
      linarith
    have hsqrt3 : (3 : ℝ) ≤ √r := three_le_sqrt hr
    have hLK_le : L_last + K_real ≤ 1 / (12 * √r) := by
      have h1 : L_last + K_real = 1 / (12 * √r) - L_last := by dsimp [K_real]; ring
      linarith
    have h72 : 1 / (24 * √r) ≤ 1 / 72 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h36 : 1 / (12 * √r) ≤ 1 / 36 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hfubini : ∀ (g : (Fin n → ℝ) → ℂ),
        IsL1Lipschitz L_last g → coordSupport g ⊆ J →
        ∫ x, Complex.exp (g x + ∑ i : Fin (m + 1), ϕ i.castSucc x) ∂stdExponentialPi n =
          ∫ x, Complex.exp (g x + ψ_ext x) ∂stdExponentialPi n := by
      intro g hg_lip hg_supp
      let ϕg : Fin (m + 2) → (Fin n → ℝ) → ℂ := Function.update ϕ (Fin.last (m + 1)) g
      have hsum_lip : IsL1Lipschitz (1 / (24 * √r))
          (fun x ↦ g x + ∑ i : Fin (m + 1), ϕ i.castSucc x) := by
        have hfn : (fun x : Fin n → ℝ ↦ g x + ∑ i : Fin (m + 1), ϕ i.castSucc x) =
            fun x ↦ ∑ i : Fin (m + 2), ϕg i x := funext fun x ↦ by
          rw [Fin.sum_univ_castSucc (fun i ↦ ϕg i x), add_comm]
          exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by simp [ϕg]) (by simp [ϕg])
        rw [hfn]
        refine isL1Lipschitz_sum_of_coordSupport hL0 (fun i ↦ ?_) (fun i ↦ ?_) hsum
        · rcases eq_or_ne i (Fin.last (m + 1)) with rfl | hi
          · simpa [ϕg] using hg_lip
          · simp [ϕg, Function.update_of_ne hi, hlip i]
        · rcases eq_or_ne i (Fin.last (m + 1)) with rfl | hi
          · simpa [ϕg, J] using hg_supp
          · simp [ϕg, Function.update_of_ne hi, hsupp i]
      have hint1 := integrable_exp_of_isL1Lipschitz (by linarith) hsum_lip
      have hint2 := integrable_exp_of_isL1Lipschitz (by linarith) (hg_lip.add hψ_ext_lip)
      rw [stdExponentialPi_def] at hint1 hint2 ⊢
      rw [integral_pi_fixCoords J (TauCeti.Probability.laplaceMeasure 0 1) hint1,
        integral_pi_fixCoords J (TauCeti.Probability.laplaceMeasure 0 1) hint2]
      refine integral_congr_ae (.of_forall fun xJ ↦ ?_)
      let xJ_ext : Fin n → ℝ := fun j ↦ if hj : j ∈ J then xJ ⟨j, hj⟩ else 0
      have hg_const : ∀ y : Fin n → ℝ,
          g (fun j ↦ if hj : j ∈ J then xJ ⟨j, hj⟩ else y j) = g xJ_ext := fun y ↦
        eq_of_eqOn_coordSupport g fun j hj ↦ by simp [xJ_ext, hg_supp hj]
      simp_rw [show ∀ y, fixCoords J (fun x ↦ Complex.exp (g x + ∑ i : Fin (m + 1),
            ϕ i.castSucc x)) xJ y = Complex.exp (g xJ_ext) *
          Complex.exp (∑ i : Fin (m + 1), fixCoords J (ϕ i.castSucc) xJ y) from fun y ↦ by
        simp only [fixCoords_def, hg_const y, Complex.exp_add],
        show ∀ y, fixCoords J (fun x ↦ Complex.exp (g x + ψ_ext x)) xJ y =
          Complex.exp (g xJ_ext + ψ (WithLp.toLp 1 xJ)) from fun y ↦ by
        have hsub' : (fun j : {j : Fin n // j ∈ J} ↦
            if hj : j.1 ∈ J then xJ ⟨j.1, hj⟩ else y j.1) = xJ := funext fun j ↦ by simp [j.2]
        simp only [fixCoords_def, hg_const y, ψ_ext, hsub']]
      rw [integral_const_mul, integral_const, probReal_univ, one_smul]
      exact (congrArg (Complex.exp (g xJ_ext) * ·)
        (hψ_exp (WithLp.toLp 1 xJ)).symm).trans (Complex.exp_add _ _).symm
    have hL_dom : 4 * L_last + K_real < 1 := by
      have h18 : 1 / (6 * √r) ≤ 1 / 18 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith [show 4 * L_last + K_real = 2 * L_last + 2 / (24 * √r) by dsimp [K_real]; ring,
        show 2 * (1 / (24 * √r)) + 2 / (24 * √r) = 1 / (6 * √r) by ring]
    have hhalf : ∀ s ∈ Icc (0 : ℝ) 1,
        let Φ : (Fin n → ℝ) → ℂ :=
          fun x ↦ ((1 - s : ℝ) : ℂ) * ϕ (Fin.last (m + 1)) x + (s : ℂ) * ϕ_hat x + ψ_ext x
        (1 / 2 : ℝ) * ∫ x, ‖Complex.exp (Φ x)‖ ∂stdExponentialPi n ≤
          ‖∫ x, Complex.exp (Φ x) ∂stdExponentialPi n‖ := fun s hs ↦ by
      let Φ : (Fin n → ℝ) → ℂ :=
        fun x ↦ ((1 - s : ℝ) : ℂ) * ϕ (Fin.last (m + 1)) x + (s : ℂ) * ϕ_hat x + ψ_ext x
      have hΦ_supp : coordSupport Φ ⊆ J := coordSupport_subset_of_dependsOn Φ J fun x y hxy ↦ by
        simp [Φ, eq_of_eqOn_coordSupport (ϕ (Fin.last (m + 1))) fun j hj ↦
            hxy j (hsupp (Fin.last (m + 1)) hj),
          eq_of_eqOn_coordSupport ϕ_hat fun j hj ↦ hxy j (hsupp_hat hj),
          eq_of_eqOn_coordSupport ψ_ext fun j hj ↦ hxy j (hψ_ext_supp hj)]
      have hΦ_lip : IsL1Lipschitz (L_last + K_real) Φ :=
        ((hlip (Fin.last (m + 1))).convexCombo hlip_hat hs.1 hs.2).add hψ_ext_lip
      exact exponential_norm_integral_exp_ge_half_of_coordSupport hr (by positivity) hLK_le
        (hcard (Fin.last (m + 1))) hΦ_supp hΦ_lip
    have hhom := exponential_homotopy_bound hL_last_nonneg hτ (hlip (Fin.last (m + 1))) hlip_hat
      hψ_ext_lip hdiff hL_dom hhalf
    dsimp only at hhom ⊢
    rw [hfubini ϕ_hat hlip_hat hsupp_hat, hfubini (ϕ (Fin.last (m + 1))) (hlip (Fin.last (m + 1)))
      (hsupp (Fin.last (m + 1)))]
    exact hhom

private lemma exponential_perturbation_aux_stmt {n : ℕ} {r : ℝ} (hr : 9 ≤ r) (m : ℕ) :
    ExpPerturbStmt n m r := by
  induction m with
  | zero =>
      intro S ϕ L hL0 hlip hsupp hcard hsum ϕ_hat hlip_hat hsupp_hat τ hτ hdiff
      rcases (S 0).eq_empty_or_nonempty with hS0 | hS0_ne
      · have h0_const : ∀ x : Fin n → ℝ, ϕ 0 x = ϕ 0 0 := fun x ↦
          eq_of_eqOn_coordSupport (ϕ 0) fun j hj ↦ False.elim (by simpa [hS0] using hsupp 0 hj)
        have hhat_const : ∀ x : Fin n → ℝ, ϕ_hat x = ϕ_hat 0 := fun x ↦
          eq_of_eqOn_coordSupport ϕ_hat fun j hj ↦ False.elim (by simpa [hS0] using hsupp_hat hj)
        dsimp only
        rw [show ∫ x, Complex.exp (ϕ_hat x + ∑ i : Fin 0, ϕ i.castSucc x)
            ∂stdExponentialPi n = Complex.exp (ϕ_hat 0) by simp [hhat_const],
          show ∫ x, Complex.exp (ϕ (Fin.last 0) x + ∑ i : Fin 0, ϕ i.castSucc x)
            ∂stdExponentialPi n = Complex.exp (ϕ 0 0) by simp [h0_const]]
        refine ⟨Complex.exp_ne_zero _, Complex.exp_ne_zero _, ϕ_hat 0 - ϕ 0 0,
          by rw [← Complex.exp_add, sub_add_cancel],
          by rw [norm_sub_rev]; exact (hdiff 0).trans (by linarith)⟩
      · obtain ⟨j₀, hj₀⟩ := hS0_ne
        have hL24 : L 0 ≤ 1 / (24 * √r) :=
          (Finset.single_le_sum (fun i _ ↦ hL0 i)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩)).trans (hsum j₀)
        have hL12 : L 0 ≤ 1 / (12 * √r) := by
          have hsqrt : 0 < √r := by linarith [three_le_sqrt hr]
          exact hL24.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
        simpa using exponential_perturbation_base hr (hL0 0) hL12 (hcard 0) (hlip 0)
          (hsupp 0) hlip_hat hsupp_hat hτ hdiff
  | succ m ih => exact exponential_perturbation_step hr ih

/-- Support-envelope inductive perturbation bound for sparse sums of `ℓ¹`-Lipschitz functions under
`stdExponentialPi n`. -/
theorem exponential_perturbation_aux {n m : ℕ} {r : ℝ} (hr : 9 ≤ r)
    {S : Fin (m + 1) → Finset (Fin n)} {ϕ : Fin (m + 1) → (Fin n → ℝ) → ℂ}
    {L : Fin (m + 1) → ℝ} (hL0 : ∀ i, 0 ≤ L i)
    (hlip : ∀ i : Fin (m + 1), IsL1Lipschitz (L i) (ϕ i))
    (hsupp : ∀ i : Fin (m + 1), coordSupport (ϕ i) ⊆ S i)
    (hcard : ∀ i : Fin (m + 1), ((S i).card : ℝ) ≤ r)
    (hsum : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin (m + 1) ↦ j ∈ S i, L i) ≤ 1 / (24 * √r))
    {ϕ_hat : (Fin n → ℝ) → ℂ} (hlip_hat : IsL1Lipschitz (L (Fin.last m)) ϕ_hat)
    (hsupp_hat : coordSupport ϕ_hat ⊆ S (Fin.last m))
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hdiff : ∀ x : Fin n → ℝ, ‖ϕ (Fin.last m) x - ϕ_hat x‖ ≤ τ) :
    let I_hat : ℂ := ∫ x, Complex.exp (ϕ_hat x + ∑ i : Fin m, ϕ i.castSucc x)
      ∂stdExponentialPi n
    let I : ℂ := ∫ x, Complex.exp (ϕ (Fin.last m) x + ∑ i : Fin m, ϕ i.castSucc x)
      ∂stdExponentialPi n
    I_hat ≠ 0 ∧ I ≠ 0 ∧ ∃ α : ℂ, I_hat = Complex.exp α * I ∧ ‖α‖ ≤ 2 * τ :=
  exponential_perturbation_aux_stmt hr m hL0 hlip hsupp hcard hsum hlip_hat hsupp_hat hτ hdiff

/-- Base case (`m = 1`) of the perturbation ratio bound under `stdExponentialPi n`. -/
theorem exponential_base_case {n : ℕ} {r L : ℝ} (hr : 9 ≤ r)
    (hL0 : 0 ≤ L) (hL : L ≤ 1 / (12 * √r))
    {ϕ : (Fin n → ℝ) → ℂ} (hlip : IsL1Lipschitz L ϕ)
    (hsupp : ((coordSupport ϕ).card : ℝ) ≤ r)
    {ϕ_hat : (Fin n → ℝ) → ℂ} (hlip_hat : IsL1Lipschitz L ϕ_hat)
    (hsupp_hat : coordSupport ϕ_hat ⊆ coordSupport ϕ)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hdiff : ∀ x : Fin n → ℝ, ‖ϕ x - ϕ_hat x‖ ≤ τ) :
    let I_hat : ℂ := ∫ x, Complex.exp (ϕ_hat x) ∂stdExponentialPi n
    let I : ℂ := ∫ x, Complex.exp (ϕ x) ∂stdExponentialPi n
    I_hat ≠ 0 ∧ I ≠ 0 ∧ ∃ α : ℂ, I_hat = Complex.exp α * I ∧ ‖α‖ ≤ 2 * τ :=
  exponential_perturbation_base hr hL0 hL hsupp hlip Subset.rfl hlip_hat hsupp_hat hτ hdiff

/-- Inductive step (`m + 1 ⟹ m + 2`) of the perturbation ratio bound under
`stdExponentialPi n`. -/
theorem exponential_inductive_step {n m : ℕ} {r : ℝ} (hr : 9 ≤ r)
    {ϕ : Fin (m + 2) → (Fin n → ℝ) → ℂ} {L : Fin (m + 2) → ℝ}
    (hL0 : ∀ i : Fin (m + 2), 0 ≤ L i)
    (hlip : ∀ i : Fin (m + 2), IsL1Lipschitz (L i) (ϕ i))
    (hsupp : ∀ i : Fin (m + 2), ((coordSupport (ϕ i)).card : ℝ) ≤ r)
    (hsum : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin (m + 2) ↦ j ∈ coordSupport (ϕ i), L i) ≤
        1 / (24 * √r))
    {ϕ_hat : (Fin n → ℝ) → ℂ} (hlip_hat : IsL1Lipschitz (L (Fin.last (m + 1))) ϕ_hat)
    (hsupp_hat : coordSupport ϕ_hat ⊆ coordSupport (ϕ (Fin.last (m + 1))))
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hdiff : ∀ x : Fin n → ℝ, ‖ϕ (Fin.last (m + 1)) x - ϕ_hat x‖ ≤ τ) :
    let I_hat : ℂ := ∫ x, Complex.exp (ϕ_hat x + ∑ i : Fin (m + 1), ϕ i.castSucc x)
      ∂stdExponentialPi n
    let I : ℂ := ∫ x,
      Complex.exp (ϕ (Fin.last (m + 1)) x + ∑ i : Fin (m + 1), ϕ i.castSucc x)
      ∂stdExponentialPi n
    I_hat ≠ 0 ∧ I ≠ 0 ∧ ∃ α : ℂ, I_hat = Complex.exp α * I ∧ ‖α‖ ≤ 2 * τ :=
  exponential_perturbation_step hr (exponential_perturbation_aux_stmt hr m)
    hL0 hlip (fun _ ↦ Subset.rfl) hsupp hsum hlip_hat hsupp_hat hτ hdiff

/-- Perturbation ratio bound for `m + 1` functions of bounded support and coordinate Lipschitz sum
under `stdExponentialPi n`. -/
theorem exponential_claim_6_3 {n m : ℕ} {r : ℝ} (hr : 9 ≤ r)
    {ϕ : Fin (m + 1) → (Fin n → ℝ) → ℂ} {L : Fin (m + 1) → ℝ}
    (hL0 : ∀ i : Fin (m + 1), 0 ≤ L i)
    (hlip : ∀ i : Fin (m + 1), IsL1Lipschitz (L i) (ϕ i))
    (hsupp : ∀ i : Fin (m + 1), ((coordSupport (ϕ i)).card : ℝ) ≤ r)
    (hsum : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin (m + 1) ↦ j ∈ coordSupport (ϕ i), L i) ≤
        1 / (24 * √r))
    {ϕ_hat : (Fin n → ℝ) → ℂ} (hlip_hat : IsL1Lipschitz (L (Fin.last m)) ϕ_hat)
    (hsupp_hat : coordSupport ϕ_hat ⊆ coordSupport (ϕ (Fin.last m)))
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hdiff : ∀ x : Fin n → ℝ, ‖ϕ (Fin.last m) x - ϕ_hat x‖ ≤ τ) :
    let I_hat : ℂ := ∫ x, Complex.exp (ϕ_hat x + ∑ i : Fin m, ϕ i.castSucc x)
      ∂stdExponentialPi n
    let I : ℂ := ∫ x, Complex.exp (ϕ (Fin.last m) x + ∑ i : Fin m, ϕ i.castSucc x)
      ∂stdExponentialPi n
    I_hat ≠ 0 ∧ I ≠ 0 ∧ ∃ α : ℂ, I_hat = Complex.exp α * I ∧ ‖α‖ ≤ 2 * τ :=
  exponential_perturbation_aux hr hL0 hlip (fun _ ↦ Subset.rfl) hsupp hsum hlip_hat
    hsupp_hat hτ hdiff

/-- Non-vanishing of exponential integrals of sparse `ℓ¹`-Lipschitz sums with respect to
`stdExponentialPi n` (Theorem 1.3): if each `ϕ i` is `L i`-Lipschitz in `ℓ¹` (`0 ≤ L i`),
depends on at most `r ≥ 9` coordinates, and for every coordinate `j` the sum of `L i` over
functions depending on `j` is at most `1 / (24 * √r)`, then
`∫ x, Complex.exp (∑ i : Fin m, ϕ i x) ∂stdExponentialPi n ≠ 0`. -/
theorem exponential_integral_ne_zero {n m : ℕ} {r : ℝ} (hr : 9 ≤ r)
    {ϕ : Fin m → (Fin n → ℝ) → ℂ} {L : Fin m → ℝ}
    (hL0 : ∀ i : Fin m, 0 ≤ L i)
    (hlip : ∀ i : Fin m, IsL1Lipschitz (L i) (ϕ i))
    (hsupp : ∀ i : Fin m, ((coordSupport (ϕ i)).card : ℝ) ≤ r)
    (hsum : ∀ j : Fin n,
      (∑ i ∈ Finset.univ.filter fun i : Fin m ↦ j ∈ coordSupport (ϕ i), L i) ≤
        1 / (24 * √r)) :
    ∫ x, Complex.exp (∑ i : Fin m, ϕ i x) ∂stdExponentialPi n ≠ 0 := by
  cases m with
  | zero => simp
  | succ m =>
      have hclaim := exponential_claim_6_3 hr hL0 hlip hsupp hsum (hlip (Fin.last m))
        Subset.rfl le_rfl (fun x ↦ by simp)
      dsimp only at hclaim
      simp_rw [fun x : Fin n → ℝ ↦
        (Fin.sum_univ_castSucc (fun i ↦ ϕ i x)).trans (add_comm _ _)]
      exact hclaim.1

end Papers.arxiv_2606_23556
