module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Buxin Su, Weijie Su, Chendi Wang, "A
   Sieve-Accelerated Quadrature Method for Exact Privacy Accounting in the 2020 U.S. Decennial
   Census", arXiv:2606.29835 (v1), https://arxiv.org/abs/2606.29835v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.DiscreteGaussianSubgaussian
public import TauCeti.Probability.Distributions.DiscreteGaussian.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.Variance

/-!
# Shevtsova's Cosine Inequality and Fourier Inversion Identities

This module formalizes the analytic root $\theta_0$, Shevtsova's cubic cosine inequality, and the
discrete and Edgeworth Fourier inversion identities from Section 6 and Appendix E of Su, Su, and
Wang (*A Sieve-Accelerated Quadrature Method for Exact Privacy Accounting in the 2020 U.S.
Decennial Census*, `arXiv:2606.29835v1`):

1. **Unique root $\theta_0 \in (0, 2\pi)$ (`eqn:theta_0`)**: `thetaEq`, `theta0`, and bounds
   `3.99 < theta0 < 4`.
2. **Shevtsova's cosine inequality (`lemma:cos`)**: `shevtsovaA`, `shevtsovaB`, and `lemma_cos`.
3. **Fourier inversion identities**: `stdScale`, `charFun_stdSum_eq`,
   `eqn_discrete_fourier_general` (`eqn:discrete_fourier_general`), and
   `eqn_edgeworth_fourier_general` (`eqn:edgeworth_fourier_general`).

Source: `arxiv_sections/06_theory.tex`, `arxiv_sections/08_appendix.tex`. Source discrepancies:
None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_29835

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators Topology

/-! ### Unique root $\theta_0 \in (0, 2\pi)$ of `eqn:theta_0` -/

section Theta0

/-- Defining function $\theta \mapsto \theta^2 + 2\theta \sin\theta + 6(\cos\theta - 1)$
for the root equation `eqn:theta_0`. -/
def thetaEq (θ : ℝ) : ℝ := θ ^ 2 + 2 * θ * Real.sin θ + 6 * (Real.cos θ - 1)

/-- Definitional unfolding of `thetaEq`. -/
lemma thetaEq_def :
    thetaEq = fun θ : ℝ ↦ θ ^ 2 + 2 * θ * Real.sin θ + 6 * (Real.cos θ - 1) := rfl

/-- Evaluation of `thetaEq`. -/
@[simp] lemma thetaEq_apply (θ : ℝ) :
    thetaEq θ = θ ^ 2 + 2 * θ * Real.sin θ + 6 * (Real.cos θ - 1) := rfl

private lemma continuous_thetaEq : Continuous thetaEq := by rw [thetaEq_def]; fun_prop

/-- Derivative formula for `thetaEq` factored around the half-angle $\theta / 2$. -/
theorem hasDerivAt_thetaEq (θ : ℝ) :
    HasDerivAt thetaEq
      (8 * Real.cos (θ / 2) * ((θ / 2) * Real.cos (θ / 2) - Real.sin (θ / 2))) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * θ) θ := by simpa using hasDerivAt_pow 2 θ
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t * Real.sin t)
      (2 * Real.sin θ + 2 * θ * Real.cos θ) θ :=
    (((hasDerivAt_id θ).const_mul 2).mul (Real.hasDerivAt_sin θ)).congr_deriv (by simp)
  have h3 : HasDerivAt (fun t : ℝ ↦ 6 * (Real.cos t - 1)) (-6 * Real.sin θ) θ :=
    (((Real.hasDerivAt_cos θ).sub_const 1).const_mul 6).congr_deriv (by ring)
  refine ((h1.add h2).add h3).congr_deriv ?_
  rw [show Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) by
      simpa [two_mul] using Real.sin_two_mul (θ / 2),
    show Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 by
      simpa [two_mul] using Real.cos_two_mul (θ / 2)]; ring

/-- On $(0, \pi]$, `thetaEq` is strictly negative. -/
theorem thetaEq_neg_of_mem_Ioc {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 Real.pi) : thetaEq θ < 0 := by
  have hanti : StrictAntiOn thetaEq (Set.Icc 0 Real.pi) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi) continuous_thetaEq.continuousOn
      fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hasDerivAt_thetaEq x).deriv]
        have hcos : 0 < Real.cos (x / 2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], by linarith [hx.2]⟩
        have htan := Real.lt_tan (half_pos hx.1) (by linarith [hx.2] : x / 2 < Real.pi / 2)
        rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at htan
        exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) hcos) (by linarith)
  have h0 : thetaEq 0 = 0 := by simp
  linarith [hanti ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2⟩ hθ.1]

/-- On $[\pi, 2\pi]$, `thetaEq` is strictly increasing. -/
theorem thetaEq_strictMonoOn : StrictMonoOn thetaEq (Set.Icc Real.pi (2 * Real.pi)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc Real.pi (2 * Real.pi))
    continuous_thetaEq.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [(hasDerivAt_thetaEq x).deriv]
  have hcos : Real.cos (x / 2) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hx.1]) (by linarith [Real.pi_pos, hx.2])
  have hsin : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hx.1]) (by linarith [hx.2])
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) hcos)
    (by linarith [mul_neg_of_pos_of_neg (by linarith [Real.pi_pos, hx.1] : 0 < x / 2) hcos])

/-- Existence and uniqueness of the root $\theta_0 \in (0, 2\pi)$ of `eqn:theta_0`. -/
theorem existsUnique_theta0 : ∃! θ ∈ Set.Ioo 0 (2 * Real.pi), thetaEq θ = 0 := by
  have hpi_neg : thetaEq Real.pi < 0 := by
    simp only [thetaEq_apply, Real.sin_pi, Real.cos_pi]; nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have h2pi_pos : 0 < thetaEq (2 * Real.pi) := by
    simp only [thetaEq_apply, Real.sin_two_pi, Real.cos_two_pi]; nlinarith [Real.pi_pos]
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := intermediate_value_Icc (by linarith [Real.pi_pos])
    continuous_thetaEq.continuousOn ⟨hpi_neg.le, h2pi_pos.le⟩
  have hθ_Ioo : θ ∈ Set.Ioo 0 (2 * Real.pi) := ⟨lt_of_lt_of_le Real.pi_pos hθ_mem.1,
    lt_of_le_of_ne hθ_mem.2 fun h ↦ by subst h; exact h2pi_pos.ne' hθ_eq⟩
  refine ⟨θ, ⟨hθ_Ioo, hθ_eq⟩, fun θ' ⟨hθ'_mem, hθ'_eq⟩ ↦ ?_⟩
  have hpi : Real.pi < θ :=
    by_contra fun hle ↦ (thetaEq_neg_of_mem_Ioc ⟨hθ_Ioo.1, not_lt.mp hle⟩).ne hθ_eq
  have hpi' : Real.pi < θ' :=
    by_contra fun hle ↦ (thetaEq_neg_of_mem_Ioc ⟨hθ'_mem.1, not_lt.mp hle⟩).ne hθ'_eq
  exact thetaEq_strictMonoOn.injOn ⟨hpi'.le, hθ'_mem.2.le⟩ ⟨hpi.le, hθ_Ioo.2.le⟩
    (hθ'_eq.trans hθ_eq.symm)

/-- The unique root $\theta_0 \in (0, 2\pi)$ of $\theta^2 + 2\theta\sin\theta + 6(\cos\theta - 1)
= 0$ (`eqn:theta_0`). -/
def theta0 : ℝ := Classical.choose existsUnique_theta0.exists

/-- `theta0` lies in the open interval $(0, 2\pi)$. -/
theorem theta0_mem_Ioo : theta0 ∈ Set.Ioo 0 (2 * Real.pi) :=
  (Classical.choose_spec existsUnique_theta0.exists).1

/-- `theta0` satisfies `thetaEq theta0 = 0`. -/
theorem thetaEq_theta0 : thetaEq theta0 = 0 :=
  (Classical.choose_spec existsUnique_theta0.exists).2

/-- Any root of `thetaEq` in $(0, 2\pi)$ equals `theta0`. -/
theorem theta0_eq {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) (heq : thetaEq θ = 0) :
    θ = theta0 :=
  existsUnique_theta0.unique ⟨hθ, heq⟩ ⟨theta0_mem_Ioo, thetaEq_theta0⟩

private lemma thetaEq_five_pi_div_four (x : ℝ) :
    thetaEq x = x ^ 2 - 6 - Real.sqrt 2 *
      ((x + 3) * Real.cos (x - 5 * Real.pi / 4) + (x - 3) * Real.sin (x - 5 * Real.pi / 4)) := by
  let δ := x - 5 * Real.pi / 4
  have hx : x = (Real.pi / 4 + δ) + Real.pi := by dsimp [δ]; ring
  rw [thetaEq_apply,
    show Real.sin x = -(Real.sqrt 2 / 2) * (Real.cos δ + Real.sin δ) by
      rw [hx, Real.sin_add_pi, Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring,
    show Real.cos x = -(Real.sqrt 2 / 2) * (Real.cos δ - Real.sin δ) by
      rw [hx, Real.cos_add_pi, Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring]
  ring

private lemma sin_cos_near_zero {δ a b : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ δ) (hb : δ ≤ b)
    (hb1 : b ≤ 8 / 100) :
    1 - b ^ 2 / 2 ≤ Real.cos δ ∧ Real.cos δ ≤ 1 - a ^ 2 / 2 + 1 / 100000 ∧
      a - 1 / 10000 ≤ Real.sin δ ∧ Real.sin δ ≤ b := by
  have hδ0 : 0 ≤ δ := ha0.trans ha; have hδ1 : δ ≤ 8 / 100 := hb.trans hb1
  have hcb := Real.cos_bound (by rw [abs_of_nonneg hδ0]; linarith : |δ| ≤ 1)
  have hsb := Real.sin_bound (by rw [abs_of_nonneg hδ0]; linarith : |δ| ≤ 1)
  rw [abs_of_nonneg hδ0] at hcb hsb
  have h2l := pow_le_pow_left₀ ha0 ha 2; have h2h := pow_le_pow_left₀ hδ0 hb 2
  have h3 := pow_le_pow_left₀ hδ0 hδ1 3; have h4 := pow_le_pow_left₀ hδ0 hδ1 4
  have h5 := pow_le_pow_left₀ hδ0 hδ1 5; norm_num at h3 h4 h5
  obtain ⟨hc1, _⟩ := abs_sub_le_iff.mp hcb; obtain ⟨_, hs2⟩ := abs_sub_le_iff.mp hsb
  exact ⟨by linarith [Real.one_sub_sq_div_two_le_cos (x := δ)], by linarith,
    by linarith, (Real.sin_le hδ0).trans hb⟩

private lemma pi_lt_theta0 : Real.pi < theta0 := by
  by_contra hle
  exact (thetaEq_neg_of_mem_Ioc ⟨theta0_mem_Ioo.1, not_lt.mp hle⟩).ne thetaEq_theta0

/-- Rigorous numerical lower bound $3.99 < \theta_0$. -/
theorem theta0_gt_399 : (3.99 : ℝ) < theta0 := by
  let δ : ℝ := 3.99 - 5 * Real.pi / 4
  have ⟨hcos, _, hsin, _⟩ := sin_cos_near_zero (δ := δ) (a := 0.063) (b := 0.063125)
    (by norm_num) (by dsimp [δ]; linarith [Real.pi_lt_d4])
    (by dsimp [δ]; linarith [Real.pi_gt_d4]) (by norm_num)
  have hs2 : (1.414 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h399 : thetaEq 3.99 < 0 := by
    rw [thetaEq_five_pi_div_four]
    have hmul := mul_le_mul hs2 (by norm_num; linarith :
      (6.99 : ℝ) * (1 - 0.063125 ^ 2 / 2) + 0.99 * (0.063 - 1 / 10000) ≤
        (3.99 + 3) * Real.cos δ + (3.99 - 3) * Real.sin δ) (by norm_num) (by positivity)
    dsimp only [δ] at hmul; norm_num at hmul ⊢; linarith
  exact (thetaEq_strictMonoOn.lt_iff_lt ⟨by linarith [Real.pi_lt_d4], by linarith [Real.pi_gt_d4]⟩
    ⟨pi_lt_theta0.le, theta0_mem_Ioo.2.le⟩).mp (by rw [thetaEq_theta0]; exact h399)

/-- Rigorous numerical upper bound $\theta_0 < 4$. -/
theorem theta0_lt_4 : theta0 < 4 := by
  let δ : ℝ := 4 - 5 * Real.pi / 4
  have ⟨_, hcos, _, hsin⟩ := sin_cos_near_zero (δ := δ) (a := 0.073) (b := 0.073125)
    (by norm_num) (by dsimp [δ]; linarith [Real.pi_lt_d4])
    (by dsimp [δ]; linarith [Real.pi_gt_d4]) (by norm_num)
  have hs2 : Real.sqrt 2 ≤ 1.4143 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h4 : 0 < thetaEq 4 := by
    rw [thetaEq_five_pi_div_four]
    have hmul := mul_le_mul hs2 (by norm_num; linarith :
      (4 + 3) * Real.cos δ + (4 - 3) * Real.sin δ ≤
        7 * (1 - 0.073 ^ 2 / 2 + 1 / 100000) + 0.073125) (by linarith) (by norm_num)
    dsimp only [δ] at hmul; norm_num at hmul ⊢; linarith
  exact (thetaEq_strictMonoOn.lt_iff_lt ⟨pi_lt_theta0.le, theta0_mem_Ioo.2.le⟩
    ⟨Real.pi_lt_four.le, by linarith [Real.pi_gt_d4]⟩).mp (by rw [thetaEq_theta0]; exact h4)

end Theta0

/-! ### Shevtsova's cosine inequality (`lemma:cos`) -/

section ShevtsovaCosine

/-- Quadratic coefficient $a(\theta) = \frac{3(1 - \cos\theta)}{\theta^2} -
\frac{\sin\theta}{\theta}$ in Shevtsova's cosine inequality (`lemma:cos`). -/
def shevtsovaA (θ : ℝ) : ℝ := 3 * (1 - Real.cos θ) / θ ^ 2 - Real.sin θ / θ

/-- Definitional unfolding of `shevtsovaA`. -/
lemma shevtsovaA_def :
    shevtsovaA = fun θ : ℝ ↦ 3 * (1 - Real.cos θ) / θ ^ 2 - Real.sin θ / θ := rfl

/-- Evaluation of `shevtsovaA`. -/
@[simp] lemma shevtsovaA_apply (θ : ℝ) :
    shevtsovaA θ = 3 * (1 - Real.cos θ) / θ ^ 2 - Real.sin θ / θ := rfl

/-- Cubic coefficient $b(\theta) = \frac{2(1 - \cos\theta)}{\theta^3} -
\frac{\sin\theta}{\theta^2}$ in Shevtsova's cosine inequality (`lemma:cos`). -/
def shevtsovaB (θ : ℝ) : ℝ := 2 * (1 - Real.cos θ) / θ ^ 3 - Real.sin θ / θ ^ 2

/-- Definitional unfolding of `shevtsovaB`. -/
lemma shevtsovaB_def :
    shevtsovaB = fun θ : ℝ ↦ 2 * (1 - Real.cos θ) / θ ^ 3 - Real.sin θ / θ ^ 2 := rfl

/-- Evaluation of `shevtsovaB`. -/
@[simp] lemma shevtsovaB_apply (θ : ℝ) :
    shevtsovaB θ = 2 * (1 - Real.cos θ) / θ ^ 3 - Real.sin θ / θ ^ 2 := rfl

private lemma one_sub_cos_eq_two_mul_sin_sq_half (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h
  linarith [Real.sin_sq_add_cos_sq (θ / 2)]

private lemma two_mul_one_sub_cos_sub_mul_sin_pos {θ : ℝ}
    (hθ : θ ∈ Set.Ioo Real.pi (2 * Real.pi)) :
    0 < 2 * (1 - Real.cos θ) - θ * Real.sin θ := by
  have hsin : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ.1]) (by linarith [hθ.2])
  have hcos : Real.cos (θ / 2) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hθ.1]) (by linarith [Real.pi_pos, hθ.2])
  rw [one_sub_cos_eq_two_mul_sin_sq_half, show Real.sin θ = 2 * Real.sin (θ / 2) *
    Real.cos (θ / 2) by simpa [two_mul] using Real.sin_two_mul (θ / 2)]
  have hmul : (θ / 2) * Real.cos (θ / 2) < 0 :=
    mul_neg_of_pos_of_neg (by linarith [Real.pi_pos, hθ.1]) hcos
  nlinarith [mul_pos hsin (by linarith : 0 < Real.sin (θ / 2) - (θ / 2) * Real.cos (θ / 2))]

/-- At $\theta = \theta_0$, $a(\theta_0) = 1 / 2$. -/
theorem shevtsovaA_theta0 : shevtsovaA theta0 = 1 / 2 := by
  have h0 : theta0 ≠ 0 := theta0_mem_Ioo.1.ne'
  have heq := thetaEq_theta0; rw [thetaEq_apply] at heq
  rw [shevtsovaA_apply]; field_simp; linarith

/-- At $\theta = \theta_0$, $b(\theta_0) = (\cos\theta_0 - 1 + \theta_0^2 / 2) / \theta_0^3$. -/
theorem shevtsovaB_theta0 :
    shevtsovaB theta0 = (Real.cos theta0 - 1 + theta0 ^ 2 / 2) / theta0 ^ 3 := by
  have h0 : theta0 ≠ 0 := theta0_mem_Ioo.1.ne'
  have heq := thetaEq_theta0; rw [thetaEq_apply] at heq
  rw [shevtsovaB_apply]; field_simp; linarith

/-- At $\theta = \theta_0$, $b(\theta_0) > 0$. -/
theorem shevtsovaB_theta0_pos : 0 < shevtsovaB theta0 := by
  have hnum := two_mul_one_sub_cos_sub_mul_sin_pos ⟨pi_lt_theta0, theta0_mem_Ioo.2⟩
  rw [shevtsovaB_apply, show 2 * (1 - Real.cos theta0) / theta0 ^ 3 -
      Real.sin theta0 / theta0 ^ 2 =
      (2 * (1 - Real.cos theta0) - theta0 * Real.sin theta0) / theta0 ^ 3 by field_simp]
  exact div_pos hnum (pow_pos theta0_mem_Ioo.1 3)

private lemma shevtsova_six_mul_b_bounds {θ : ℝ} (hθ : θ ∈ Set.Ioo theta0 (2 * Real.pi)) :
    0 < 6 * shevtsovaB θ ∧ 6 * shevtsovaB θ < 1 := by
  have hθ_gt : 3.99 < θ := theta0_gt_399.trans hθ.1
  have hθ_pos : 0 < θ := by linarith
  have h6b : 6 * shevtsovaB θ = (12 * (1 - Real.cos θ) - 6 * θ * Real.sin θ) / θ ^ 3 := by
    rw [shevtsovaB_apply]; field_simp; ring
  have hpos_num := two_mul_one_sub_cos_sub_mul_sin_pos ⟨pi_lt_theta0.trans hθ.1, hθ.2⟩
  refine ⟨by rw [h6b]; exact div_pos (by linarith) (pow_pos hθ_pos 3), ?_⟩
  rw [h6b, div_lt_one (pow_pos hθ_pos 3)]
  have hnum : 12 * (1 - Real.cos θ) - 6 * θ * Real.sin θ ≤ 24 + 6 * θ := by
    nlinarith [Real.neg_one_le_cos θ, Real.neg_one_le_sin θ]
  nlinarith [mul_pos (by linarith : 0 < θ - 3.99)
    (by nlinarith : 0 < θ ^ 2 + 3.99 * θ + 3.99 ^ 2 - 6)]

private lemma two_pi_mul_b_sub_a_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo theta0 (2 * Real.pi)) :
    0 < 2 * Real.pi * shevtsovaB θ - shevtsovaA θ := by
  have hθ_pos : 0 < θ := theta0_mem_Ioo.1.trans hθ.1
  let t : ℝ := Real.pi - θ / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith [hθ.2]
  have ht_pi : t < Real.pi / 2 := by dsimp [t]; linarith [pi_lt_theta0.trans hθ.1]
  have halg : θ ^ 3 * (2 * Real.pi * shevtsovaB θ - shevtsovaA θ) = 4 * Real.sin t *
      ((3 * t - Real.pi) * Real.sin t + 2 * t * (Real.pi - t) * Real.cos t) := by
    have hθ2 : θ / 2 = Real.pi - t := by dsimp [t]; ring
    have hsin : Real.sin θ = -2 * Real.sin t * Real.cos t := by
      rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul, hθ2, Real.sin_pi_sub,
        Real.cos_pi_sub]; ring
    rw [shevtsovaA_apply, shevtsovaB_apply, show θ ^ 3 * (2 * Real.pi *
          (2 * (1 - Real.cos θ) / θ ^ 3 - Real.sin θ / θ ^ 2) -
        (3 * (1 - Real.cos θ) / θ ^ 2 - Real.sin θ / θ)) =
        (4 * Real.pi - 3 * θ) * (1 - Real.cos θ) + θ * (θ - 2 * Real.pi) * Real.sin θ by
        field_simp; ring,
      one_sub_cos_eq_two_mul_sin_sq_half, hθ2, Real.sin_pi_sub, hsin,
      show θ = 2 * Real.pi - 2 * t by dsimp [t]; ring]; ring
  have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith)
  have hcos_t : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith, ht_pi⟩
  have hinner : 0 < (3 * t - Real.pi) * Real.sin t + 2 * t * (Real.pi - t) * Real.cos t := by
    rcases le_or_gt (Real.pi / 3) t with ht_ge | ht_lt_pi3
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hsin_t.le)
        (mul_pos (mul_pos (mul_pos two_pos ht_pos) (by linarith)) hcos_t)
    · have h1 := mul_le_mul_of_nonpos_left (Real.sin_le ht_pos.le)
        (by linarith : 3 * t - Real.pi ≤ 0)
      have h2 := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := t))
        (mul_nonneg (mul_nonneg two_pos.le ht_pos.le) (by linarith : 0 ≤ Real.pi - t))
      have hpoly : 0 < Real.pi + t - Real.pi * t ^ 2 + t ^ 3 := by
        rcases le_or_gt t 1 with ht1 | ht1
        · nlinarith [Real.pi_lt_d2, mul_nonneg Real.pi_pos.le (by nlinarith : 0 ≤ 1 - t ^ 2)]
        · nlinarith [Real.pi_lt_d2]
      have hfac : (3 * t - Real.pi) * t + 2 * t * (Real.pi - t) * (1 - t ^ 2 / 2) =
          t * (Real.pi + t - Real.pi * t ^ 2 + t ^ 3) := by ring
      linarith [mul_pos ht_pos hpoly]
  exact pos_of_mul_pos_right (by rw [halg]; exact mul_pos (mul_pos (by norm_num) hsin_t) hinner)
    (pow_pos hθ_pos 3).le

private lemma strictAntiOn_sin_Icc_half_pi_pi :
    StrictAntiOn Real.sin (Set.Icc (Real.pi / 2) Real.pi) := fun x hx y hy hxy ↦ by
  rw [← Real.sin_pi_sub x, ← Real.sin_pi_sub y]
  exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos, hy.2], by linarith [hy.1]⟩
    ⟨by linarith [Real.pi_pos, hx.2], by linarith [hx.1]⟩ (by linarith)

private lemma lemma_cos_interior {θ : ℝ} (hθ : θ ∈ Set.Ioo theta0 (2 * Real.pi))
    {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - shevtsovaA θ * x ^ 2 + shevtsovaB θ * x ^ 3 := by
  let a := shevtsovaA θ; let b := shevtsovaB θ
  have hθ_pos : 0 < θ := lt_trans theta0_mem_Ioo.1 hθ.1
  obtain ⟨hb_pos, hb_lt1⟩ := shevtsova_six_mul_b_bounds hθ
  have h2pb : 0 < 2 * Real.pi * b - a := two_pi_mul_b_sub_a_pos hθ
  rcases le_or_gt (2 * Real.pi) x with hx_ge | hx_lt
  · have hbx := mul_le_mul_of_nonneg_right hx_ge (by have : 0 < 6 * b := hb_pos; linarith : 0 ≤ b)
    exact (Real.cos_le_one x).trans (by nlinarith [sq_nonneg x])
  let g : ℝ → ℝ := fun t ↦ 1 - a * t ^ 2 + b * t ^ 3 - Real.cos t
  let g' : ℝ → ℝ := fun t ↦ -2 * a * t + 3 * b * t ^ 2 + Real.sin t
  let g'' : ℝ → ℝ := fun t ↦ -2 * a + 6 * b * t + Real.cos t
  let g''' : ℝ → ℝ := fun t ↦ 6 * b - Real.sin t
  have hg_d : ∀ t, HasDerivAt g (g' t) t := fun t ↦
    ((((hasDerivAt_pow 2 t).const_mul a).const_sub 1).add ((hasDerivAt_pow 3 t).const_mul b)
      |>.sub (Real.hasDerivAt_cos t)).congr_deriv (by simp [g']; ring)
  have hg'_d : ∀ t, HasDerivAt g' (g'' t) t := fun t ↦
    ((((hasDerivAt_id t).const_mul (-2 * a)).add ((hasDerivAt_pow 2 t).const_mul (3 * b)))
      |>.add (Real.hasDerivAt_sin t)).congr_deriv (by simp [g'']; ring)
  have hg''_d : ∀ t, HasDerivAt g'' (g''' t) t := fun t ↦
    ((((hasDerivAt_id t).const_mul (6 * b)).const_add (-2 * a)).add
      (Real.hasDerivAt_cos t)).congr_deriv (by simp [g''']; ring)
  have hg0 : g 0 = 0 := by simp [g]
  have hg'0 : g' 0 = 0 := by simp [g']
  have hgθ : g θ = 0 := by
    simp only [g, a, b, shevtsovaA_apply, shevtsovaB_apply]; field_simp; ring
  have hg'θ : g' θ = 0 := by
    simp only [g', a, b, shevtsovaA_apply, shevtsovaB_apply]; field_simp; ring
  have hg''0_pos : 0 < g'' 0 := by
    rw [show g'' 0 = thetaEq θ / θ ^ 2 by
      simp only [g'', mul_zero, add_zero, Real.cos_zero, a, shevtsovaA_apply, thetaEq_apply]
      field_simp; ring]
    refine div_pos ?_ (pow_pos hθ_pos 2)
    rw [← thetaEq_theta0]
    exact thetaEq_strictMonoOn ⟨pi_lt_theta0.le, theta0_mem_Ioo.2.le⟩
      ⟨(pi_lt_theta0.trans hθ.1).le, hθ.2.le⟩ hθ.1
  have hno3_g'' : ∀ y₁ y₂ y₃ : ℝ, 0 < y₁ → y₁ < y₂ → y₂ < y₃ → y₃ < 2 * Real.pi →
      g'' y₁ = 0 → g'' y₂ = 0 → g'' y₃ = 0 → False := by
    intro y₁ y₂ y₃ hy1 hy12 hy23 hy3 h1 h2 h3
    have hrol'' := fun {u v : ℝ} (huv : u < v) (hu : g'' u = 0) (hv : g'' v = 0) ↦
      exists_hasDerivAt_eq_zero huv (by fun_prop : Continuous g'').continuousOn
        (hu.trans hv.symm) fun t _ ↦ hg''_d t
    obtain ⟨z₁, hz1, hz1_eq⟩ := hrol'' hy12 h1 h2
    obtain ⟨z₂, hz2, hz2_eq⟩ := hrol'' hy23 h2 h3
    dsimp [g'''] at hz1_eq hz2_eq
    have hz2_lt_pi : z₂ < Real.pi := by_contra fun hpi ↦ by
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [not_lt.mp hpi])
        (by linarith [hz2.2] : z₂ - Real.pi ≤ Real.pi), Real.sin_sub_pi z₂]
    have hz1_lt : z₁ < Real.pi / 2 := by_contra fun hle ↦ by
      have h12 := hz1.2.trans hz2.1
      linarith [strictAntiOn_sin_Icc_half_pi_pi ⟨not_lt.mp hle, (h12.trans hz2_lt_pi).le⟩
        ⟨(not_lt.mp hle).trans h12.le, hz2_lt_pi.le⟩ h12]
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope g'' g''' hy1
      (by fun_prop : Continuous g'').continuousOn fun t _ ↦ hg''_d t
    have hsin_lt : Real.sin ξ < Real.sin z₁ := Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos, hξ.1], (hξ.2.trans (hz1.1.trans hz1_lt)).le⟩
      ⟨by linarith [Real.pi_pos, hy1, hz1.1], hz1_lt.le⟩ (hξ.2.trans hz1.1)
    dsimp [g'''] at hξ_eq; rw [sub_zero, eq_div_iff hy1.ne'] at hξ_eq; nlinarith
  have hno4_g' : ∀ r₁ r₂ r₃ r₄ : ℝ, 0 ≤ r₁ → r₁ < r₂ → r₂ < r₃ → r₃ < r₄ →
      r₄ ≤ 2 * Real.pi → g' r₁ = 0 → g' r₂ = 0 → g' r₃ = 0 → g' r₄ = 0 → False := by
    intro r₁ r₂ r₃ r₄ hr1 hr12 hr23 hr34 hr4 h1 h2 h3 h4
    have hrol := fun {u v : ℝ} (huv : u < v) (hu : g' u = 0) (hv : g' v = 0) ↦
      exists_hasDerivAt_eq_zero huv (by fun_prop : Continuous g').continuousOn
        (hu.trans hv.symm) fun t _ ↦ hg'_d t
    obtain ⟨y₁, hy1, hy1_eq⟩ := hrol hr12 h1 h2
    obtain ⟨y₂, hy2, hy2_eq⟩ := hrol hr23 h2 h3
    obtain ⟨y₃, hy3, hy3_eq⟩ := hrol hr34 h3 h4
    exact hno3_g'' y₁ y₂ y₃ (hr1.trans_lt hy1.1) (hy1.2.trans hy2.1) (hy2.2.trans hy3.1)
      (hy3.2.trans_le hr4) hy1_eq hy2_eq hy3_eq
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t⁻¹ * g' t := by
    simpa [hg'0, smul_eq_mul, sub_zero] using
      ((hg'_d 0).tendsto_slope_zero_right).eventually (Ioi_mem_nhds hg''0_pos)
  obtain ⟨ε, hε_pos, hε⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (Filter.eventually_iff.mp hev)
  have hmax_root : ∀ u : ℝ, 0 < u → g u ≤ 0 → ∃ c ∈ Set.Ioo 0 u, 0 < g c ∧ g' c = 0 := by
    intro u hu hgu
    let δ := min (ε / 2) (u / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (half_pos hu)
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope g g' hδ_pos
      (by fun_prop : Continuous g).continuousOn fun t _ ↦ hg_d t
    have hg'_pos : 0 < g' ξ := by
      have h1 := mul_pos hξ.1 (hε ⟨hξ.1,
        hξ.2.trans_le ((min_le_left _ _).trans (half_lt_self (mem_Ioi.mp hε_pos)).le)⟩)
      rwa [mul_inv_cancel_left₀ hξ.1.ne'] at h1
    rw [sub_zero, eq_div_iff hδ_pos.ne', hg0, sub_zero] at hξ_eq
    have hgδ_pos : 0 < g δ := by rw [← hξ_eq]; exact mul_pos hg'_pos hδ_pos
    obtain ⟨c, hc_mem, hc_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hu.le⟩
      (by fun_prop : Continuous g).continuousOn
    have hy_le : g δ ≤ g c :=
      hc_max ⟨hδ_pos.le, ((min_le_right _ _).trans_lt (half_lt_self hu)).le⟩
    have hc_Ioo : c ∈ Set.Ioo 0 u := ⟨lt_of_le_of_ne hc_mem.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hc_mem.2 (by rintro rfl; linarith)⟩
    exact ⟨c, hc_Ioo, by linarith,
      (hc_max.isLocalMax (Icc_mem_nhds hc_Ioo.1 hc_Ioo.2)).hasDerivAt_eq_zero (hg_d c)⟩
  have hmin_root : ∀ u v : ℝ, u < v → 0 ≤ g u → 0 ≤ g v → (∃ t ∈ Set.Ioo u v, g t < 0) →
      ∃ c ∈ Set.Ioo u v, g' c = 0 := by
    intro u v huv hgu hgv ⟨t, ht_mem, hgt⟩
    obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨t, ht_mem.1.le, ht_mem.2.le⟩ (by fun_prop : Continuous g).continuousOn
    have hgc : g c < 0 := lt_of_le_of_lt (hc_min ⟨ht_mem.1.le, ht_mem.2.le⟩) hgt
    have hc_Ioo : c ∈ Set.Ioo u v := ⟨lt_of_le_of_ne hc_mem.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hc_mem.2 (by rintro rfl; linarith)⟩
    exact ⟨c, hc_Ioo,
      (hc_min.isLocalMin (Icc_mem_nhds hc_Ioo.1 hc_Ioo.2)).hasDerivAt_eq_zero (hg_d c)⟩
  rcases le_or_gt x θ with hxθ | hxθ
  · by_contra! hneg; have hgx_lt : g x < 0 := by dsimp only [g, a, b]; linarith
    obtain ⟨c₁, hc1, hc1_pos, hc1_d⟩ :=
      hmax_root x (lt_of_le_of_ne hx (by rintro rfl; linarith)) hgx_lt.le
    have hx_ltθ : x < θ := lt_of_le_of_ne hxθ (by rintro rfl; linarith)
    obtain ⟨c₂, hc2, hc2_d⟩ := hmin_root c₁ θ (hc1.2.trans hx_ltθ) hc1_pos.le hgθ.symm.le
      ⟨x, ⟨hc1.2, hx_ltθ⟩, hgx_lt⟩
    exact hno4_g' 0 c₁ c₂ θ le_rfl hc1.1 hc2.1 hc2.2 hθ.2.le hg'0 hc1_d hc2_d hg'θ
  · obtain ⟨c₁, hc1, _, hc1_d⟩ := hmax_root θ hθ_pos hgθ.le
    have hg_2pi : 0 < g (2 * Real.pi) := by
      rw [show g (2 * Real.pi) = (2 * Real.pi) ^ 2 * (2 * Real.pi * b - a) by
        simp only [g, Real.cos_two_pi]; ring]
      exact mul_pos (sq_pos_of_ne_zero (by positivity)) h2pb
    by_contra! hneg; have hgx_lt : g x < 0 := by dsimp only [g, a, b]; linarith
    obtain ⟨c₂, hc2, hc2_d⟩ := hmin_root θ (2 * Real.pi) hθ.2 hgθ.symm.le hg_2pi.le
      ⟨x, ⟨hxθ, hx_lt⟩, hgx_lt⟩
    exact hno4_g' 0 c₁ θ c₂ le_rfl hc1.1 hc1.2 hc2.1 hc2.2.le hg'0 hc1_d hg'θ hc2_d

/-- **Shevtsova's cosine inequality (`lemma:cos`)**: for all $\theta \in [\theta_0, 2\pi]$ and all
$x \in \mathbb{R}$, $\cos x \le 1 - a(\theta) x^2 + b(\theta) |x|^3$. -/
theorem lemma_cos {θ : ℝ} (hθ : θ ∈ Set.Icc theta0 (2 * Real.pi)) (x : ℝ) :
    Real.cos x ≤ 1 - shevtsovaA θ * x ^ 2 + shevtsovaB θ * |x| ^ 3 := by
  suffices hnonneg : ∀ y : ℝ, 0 ≤ y →
      Real.cos y ≤ 1 - shevtsovaA θ * y ^ 2 + shevtsovaB θ * y ^ 3 by
    simpa only [Real.cos_abs, sq_abs] using hnonneg |x| (abs_nonneg x)
  intro y hy
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt_2pi
  · simp only [shevtsovaA_apply, Real.cos_two_pi, sub_self, mul_zero, zero_div, Real.sin_two_pi,
      shevtsovaB_apply, sub_zero, zero_mul, add_zero]; exact Real.cos_le_one y
  rcases eq_or_lt_of_le hθ.1 with rfl | hgt_theta0
  · let F : ℝ → ℝ := fun t ↦ 1 - shevtsovaA t * y ^ 2 + shevtsovaB t * y ^ 3
    have hcont : ContinuousAt F theta0 := by
      have h0 : 0 < theta0 := theta0_mem_Ioo.1
      dsimp only [F]; simp only [shevtsovaA_apply, shevtsovaB_apply]
      fun_prop (disch := positivity)
    exact ge_of_tendsto hcont.continuousWithinAt (Filter.eventually_of_mem
      (Ioo_mem_nhdsGT theta0_mem_Ioo.2) fun t ht ↦ lemma_cos_interior ht hy)
  · exact lemma_cos_interior ⟨hgt_theta0, hlt_2pi⟩ hy

end ShevtsovaCosine

/-! ### Discrete and Edgeworth Fourier inversion identities (`eqn:discrete_fourier_general`,
`eqn:edgeworth_fourier_general`) -/

section FourierInversion

/-- Standardization scale $B_m = \sqrt{m\,\mathrm{Var}(X_1)}$ for $m$ i.i.d.\ discrete Gaussian
random variables $X_i \sim \mathcal{N}_{\mathbb{Z}}(0, \sigma^2)$. -/
def stdScale (m : ℕ) (σ : ℝ) : ℝ :=
  Real.sqrt ((m : ℝ) * variance (Int.cast : ℤ → ℝ) (discreteGaussianMeasure 0 σ))

/-- Definitional unfolding of `stdScale`. -/
lemma stdScale_def : stdScale = fun (m : ℕ) (σ : ℝ) ↦
    Real.sqrt ((m : ℝ) * variance (Int.cast : ℤ → ℝ) (discreteGaussianMeasure 0 σ)) := rfl

/-- Evaluation of `stdScale`. -/
@[simp] lemma stdScale_apply (m : ℕ) (σ : ℝ) : stdScale m σ =
    Real.sqrt ((m : ℝ) * variance (Int.cast : ℤ → ℝ) (discreteGaussianMeasure 0 σ)) := rfl

/-- `stdScale m σ` is strictly positive whenever `1 ≤ m` and `0 < σ`. -/
theorem stdScale_pos {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) : 0 < stdScale m σ := by
  rw [stdScale_apply, Real.sqrt_pos]
  exact mul_pos (Nat.cast_pos.mpr hm) (variance_pos_discreteGaussianMeasure hσ)

/-- Under the $m$-fold product discrete Gaussian measure, $B_m$ equals the square root of the
variance of the sum $\sum_{i=1}^m X_i$. -/
theorem stdScale_eq_sqrt_variance_sum (m : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    stdScale m σ = Real.sqrt (variance (fun x : Fin m → ℤ ↦ ∑ i : Fin m, (x i : ℝ))
      (Measure.pi fun _ : Fin m ↦ discreteGaussianMeasure 0 σ)) := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  have hL2 : MemLp (Int.cast : ℤ → ℝ) 2 (discreteGaussianMeasure 0 σ) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      (integrable_pow_intCast_discreteGaussianMeasure 0 σ 2)
  have hsum := variance_sum_pi (ι := Fin m) (μ := fun _ : Fin m ↦ discreteGaussianMeasure 0 σ)
    (X := fun _ ↦ (Int.cast : ℤ → ℝ)) (fun _ ↦ hL2)
  rw [show (∑ i : Fin m, fun x : Fin m → ℤ ↦ (x i : ℝ)) =
      fun x : Fin m → ℤ ↦ ∑ i : Fin m, (x i : ℝ) by ext x; simp] at hsum
  rw [stdScale_apply, hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma charFun_sum_discreteGaussian (m : ℕ) {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    charFun ((Measure.pi fun _ : Fin m ↦ discreteGaussianMeasure 0 σ).map
        (fun x : Fin m → ℤ ↦ ∑ i : Fin m, (x i : ℝ))) u =
      discreteGaussianCharFun σ (u : ℂ) ^ m := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  let μ : Measure (Fin m → ℤ) := Measure.pi fun _ : Fin m ↦ discreteGaussianMeasure 0 σ
  let ν : Measure ℝ := (discreteGaussianMeasure 0 σ).map (Int.cast : ℤ → ℝ)
  have hmap : μ.map (fun x : Fin m → ℤ ↦ ∑ i : Fin m, (x i : ℝ)) =
      (Measure.pi fun _ : Fin m ↦ ν).map (fun p : Fin m → ℝ ↦ ∑ i : Fin m, p i) := by
    rw [← Measure.pi_map_pi (μ := fun _ : Fin m ↦ discreteGaussianMeasure 0 σ)
        (f := fun _ : Fin m ↦ (Int.cast : ℤ → ℝ)) fun _ ↦ by fun_prop,
      Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [hmap, charFun_map_sum_pi_eq_prod fun _ : Fin m ↦ ν]
  simp only [Finset.prod_apply, Finset.prod_const, Finset.card_fin]
  rw [discreteGaussianCharFun_real_eq_charFun hσ u]

/-- The characteristic function of the standardized sum
$S_m = \frac{1}{B_m} \sum_{i=1}^m X_i$ equals $f_X(t / B_m)^m$. -/
theorem charFun_stdSum_eq {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    charFun ((Measure.pi fun _ : Fin m ↦ discreteGaussianMeasure 0 σ).map
        (fun x : Fin m → ℤ ↦ (∑ i : Fin m, (x i : ℝ)) / stdScale m σ)) t =
      discreteGaussianCharFun σ ((t / stdScale m σ : ℝ) : ℂ) ^ m := by
  let μ : Measure (Fin m → ℤ) := Measure.pi fun _ : Fin m ↦ discreteGaussianMeasure 0 σ
  have hB : 0 < stdScale m σ := stdScale_pos hm hσ
  rw [show μ.map (fun x : Fin m → ℤ ↦ (∑ i : Fin m, (x i : ℝ)) / stdScale m σ) =
      (μ.map (fun x : Fin m → ℤ ↦ ∑ i : Fin m, (x i : ℝ))).map (fun s ↦ s / stdScale m σ) by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl,
    ← charFun_sum_discreteGaussian m hσ (t / stdScale m σ), charFun_apply_real,
    charFun_apply_real, integral_map (by fun_prop)
      (Continuous.cexp (by fun_prop)).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun s ↦ by dsimp only; congr 1; push_cast; ring)

private lemma intervalIntegral_cexp_int_mul (n : ℤ) :
    ∫ u in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (u : ℂ) * (n : ℂ)) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hn
  · subst hn; simp [two_mul]
  · have hIn : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    let F : ℝ → ℂ := fun u ↦
      (Complex.I * (n : ℂ))⁻¹ * Complex.exp (Complex.I * (u : ℂ) * (n : ℂ))
    have hF : ∀ u ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (u : ℂ) * (n : ℂ))) u := fun u _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ) * (n : ℂ))
          (Complex.I * (n : ℂ)) u :=
        (((hasDerivAt_id (u : ℂ)).const_mul Complex.I).mul_const
          (n : ℂ)).comp_ofReal.congr_deriv (by ring)
      exact (hlin.cexp.const_mul (Complex.I * (n : ℂ))⁻¹).congr_deriv (by field_simp [hIn])
    have hper : Complex.exp (Complex.I * (Real.pi : ℂ) * (n : ℂ)) =
        Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ) * (n : ℂ)) := by
      rw [show Complex.I * (Real.pi : ℂ) * (n : ℂ) = Complex.I * ((-Real.pi : ℝ) : ℂ) * (n : ℂ)
          + (n : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((Continuous.cexp (by fun_prop)).intervalIntegrable _ _)]
    dsimp [F]; rw [hper, sub_self]

/-- **Discrete Fourier inversion (`eqn:discrete_fourier_general`)**: for $m \ge 1$, $\sigma > 0$,
and any integer $k \in \mathbb{Z}$, with $y = k / B_m$,
$$\mathbb{P}(S_m = y) = \frac{1}{2\pi B_m} \int_{-\pi B_m}^{\pi B_m}
\mathrm{Re}\!\left(e^{-i\zeta y}\, f_X(\zeta / B_m)^m\right) d\zeta.$$ -/
theorem eqn_discrete_fourier_general {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ) (k : ℤ) :
    (Measure.pi fun _ : Fin m ↦ discreteGaussianMeasure 0 σ).real
        {x : Fin m → ℤ | (∑ i : Fin m, (x i : ℝ)) / stdScale m σ = (k : ℝ) / stdScale m σ} =
      (1 / (2 * Real.pi * stdScale m σ)) *
        ∫ ζ in (-Real.pi * stdScale m σ)..(Real.pi * stdScale m σ),
          (Complex.exp (-Complex.I * (ζ : ℂ) * (((k : ℝ) / stdScale m σ : ℝ) : ℂ)) *
            discreteGaussianCharFun σ ((ζ : ℂ) / (stdScale m σ : ℂ)) ^ m).re := by
  have := isProbabilityMeasure_discreteGaussianMeasure 0 hσ
  let μ : Measure (Fin m → ℤ) := Measure.pi fun _ : Fin m ↦ discreteGaussianMeasure 0 σ
  let B : ℝ := stdScale m σ
  have hB_ne : B ≠ 0 := (stdScale_pos hm hσ).ne'
  let cf : ℝ → ℂ := fun u ↦
    Complex.exp (-Complex.I * (u : ℂ) * (k : ℂ)) * discreteGaussianCharFun σ (u : ℂ) ^ m
  simp_rw [show ∀ ζ : ℝ, (Complex.exp (-Complex.I * (ζ : ℂ) *
      (((k : ℝ) / stdScale m σ : ℝ) : ℂ)) *
      discreteGaussianCharFun σ ((ζ : ℂ) / (stdScale m σ : ℂ)) ^ m).re = (cf (ζ / B)).re by
    intro ζ; dsimp only [cf, B]; simp only [Complex.ofReal_div]; congr 3; push_cast; ring]
  rw [intervalIntegral.integral_comp_div (fun u ↦ (cf u).re) hB_ne, smul_eq_mul,
    show (-Real.pi * B) / B = -Real.pi by field_simp,
    show (Real.pi * B) / B = Real.pi by field_simp,
    ← mul_assoc, show (1 / (2 * Real.pi * B)) * B = 1 / (2 * Real.pi) by field_simp]
  let G : (Fin m → ℤ) → C(ℝ, ℂ) := fun x ↦ ⟨fun u ↦ (μ.real {x} : ℂ) *
    Complex.exp (Complex.I * (u : ℂ) * (((∑ i : Fin m, x i) - k : ℤ) : ℂ)), by fun_prop⟩
  have hnorm_sum : Summable fun x : Fin m → ℤ ↦
      ‖(G x).restrict (⟨uIcc (-Real.pi) Real.pi, isCompact_uIcc⟩ :
        TopologicalSpace.Compacts ℝ)‖ := by
    have hμ_sum : Summable fun x : Fin m → ℤ ↦ μ.real {x} := by
      have hint := (integrable_const (1 : ℝ) (μ := μ))
      rw [← Measure.sum_smul_dirac μ] at hint
      simpa [measureReal_def] using hint.summable_of_dirac
    refine hμ_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun x ↦
      (ContinuousMap.norm_le _ measureReal_nonneg).mpr fun u ↦ ?_
    simp [G, Complex.norm_exp, abs_of_nonneg measureReal_nonneg]
  have hm_sum : Measurable (fun x : Fin m → ℤ ↦ ∑ i : Fin m, (x i : ℝ)) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_from_top.comp (measurable_pi_apply i)
  have hcf_tsum (u : ℝ) : cf u = ∑' x : Fin m → ℤ, G x u := by
    have hc_exp : Continuous fun s : ℝ ↦ Complex.exp ((u : ℂ) * (s : ℂ) * Complex.I) :=
      Continuous.cexp (by fun_prop)
    have hint_cf : Integrable (fun x : Fin m → ℤ ↦
        Complex.exp (↑u * ↑(∑ i : Fin m, (x i : ℝ)) * Complex.I)) μ :=
      Integrable.of_bound (hc_exp.measurable.comp hm_sum).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by rw [Complex.norm_exp]; simp)
    rw [show cf u = Complex.exp (-Complex.I * (u : ℂ) * (k : ℂ)) *
        discreteGaussianCharFun σ (u : ℂ) ^ m from rfl, ← charFun_sum_discreteGaussian m hσ u,
      charFun_apply_real, integral_map hm_sum.aemeasurable
        (Continuous.cexp (by fun_prop)).aestronglyMeasurable,
      integral_countable hint_cf, ← tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    simp only [G, ContinuousMap.coe_mk, Complex.real_smul]
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  have hG_int (x : Fin m → ℤ) : ∫ u in (-Real.pi)..Real.pi, G x u =
      if ∑ i : Fin m, x i = k then (μ.real {x} : ℂ) * (2 * Real.pi : ℂ) else 0 := by
    simp only [G, ContinuousMap.coe_mk, intervalIntegral.integral_const_mul,
      intervalIntegral_cexp_int_mul, sub_eq_zero]
    split_ifs <;> simp
  have hre_int : (∫ u in (-Real.pi)..Real.pi, (cf u).re) =
      (∫ u in (-Real.pi)..Real.pi, cf u).re := by
    have hci : IntervalIntegrable cf volume (-Real.pi) Real.pi := by
      refine Continuous.intervalIntegrable ?_ _ _
      exact (Continuous.cexp (by fun_prop)).mul
        (((differentiable_discreteGaussianCharFun hσ).continuous.comp
          Complex.continuous_ofReal).pow m)
    simpa only [Complex.reCLM_apply] using Complex.reCLM.intervalIntegral_comp_comm hci
  let s : Set (Fin m → ℤ) := {x : Fin m → ℤ | ∑ i : Fin m, x i = k}
  have hset_eq : {x : Fin m → ℤ | (∑ i : Fin m, (x i : ℝ)) / B = (k : ℝ) / B} = s := by
    ext x; simp only [s, Set.mem_ofPred_eq, div_left_inj₀ hB_ne]; exact_mod_cast Iff.rfl
  have hmeas_eq : μ.real s =
      ∑' x : Fin m → ℤ, if ∑ i : Fin m, x i = k then μ.real {x} else 0 := by
    have hs : MeasurableSet s := s.to_countable.measurableSet
    rw [show μ.real s = ∫ x, s.indicator (fun _ ↦ (1 : ℝ)) x ∂μ by
        rw [integral_indicator hs]; simp [smul_eq_mul],
      integral_countable ((integrable_const (1 : ℝ)).indicator hs)]
    exact tsum_congr fun x ↦ by dsimp only [s]; split_ifs with h <;> simp_all
  rw [hre_int]; simp_rw [hcf_tsum]
  rw [← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hnorm_sum]
  simp_rw [hG_int]
  rw [Complex.re_tsum ((intervalIntegral.hasSum_intervalIntegral_of_summable_norm
    hnorm_sum).summable.congr hG_int)]
  simp_rw [show ∀ x : Fin m → ℤ,
      (if ∑ i : Fin m, x i = k then (μ.real {x} : ℂ) * (2 * Real.pi : ℂ) else 0).re =
        (if ∑ i : Fin m, x i = k then μ.real {x} else 0) * (2 * Real.pi) by
    intro x; split_ifs <;> simp [Complex.mul_re], tsum_mul_right]
  rw [hset_eq, hmeas_eq]; field_simp [Real.pi_ne_zero]

private lemma integrable_abs_pow_mul_exp_neg_half_sq (n : ℕ) :
    Integrable fun x : ℝ ↦ |x| ^ n * Real.exp (-x ^ 2 / 2) := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ |x| ^ n * Real.exp (-x ^ 2 / 2)) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (-1 : ℝ) < (n : ℝ))).congr_fun
      (fun x hx ↦ by dsimp only; rw [Real.rpow_natCast, abs_of_pos hx]; ring_nf) measurableSet_Ioi
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hIoi⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def, neg_preimage, neg_Iio, neg_zero] using hIoi

private lemma integrable_pow_mul_cexp_fourier (n : ℕ) (y : ℝ) :
    Integrable fun ζ : ℝ ↦
      (ζ : ℂ) ^ n * Complex.exp (-Complex.I * (ζ : ℂ) * (y : ℂ) - (ζ : ℂ) ^ 2 / 2) := by
  refine (integrable_abs_pow_mul_exp_neg_half_sq n).mono' (by fun_prop)
    (Eventually.of_forall fun ζ ↦ ?_)
  rw [norm_mul, show -Complex.I * (ζ : ℂ) * (y : ℂ) - (ζ : ℂ) ^ 2 / 2 =
      ((-(ζ * y) : ℝ) : ℂ) * Complex.I + (((-ζ ^ 2 / 2 : ℝ) : ℂ)) by push_cast; ring,
    Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp,
    Complex.ofReal_re, norm_pow, Complex.norm_real, Real.norm_eq_abs]

private lemma integral_pow_mul_cexp_fourier_succ (n : ℕ) (y : ℝ) :
    (∫ ζ : ℝ, (ζ : ℂ) ^ (n + 1) *
        Complex.exp (-Complex.I * (ζ : ℂ) * (y : ℂ) - (ζ : ℂ) ^ 2 / 2)) =
      (n : ℂ) * (∫ ζ : ℝ, (ζ : ℂ) ^ (n - 1) *
          Complex.exp (-Complex.I * (ζ : ℂ) * (y : ℂ) - (ζ : ℂ) ^ 2 / 2)) -
        Complex.I * (y : ℂ) * (∫ ζ : ℝ, (ζ : ℂ) ^ n *
          Complex.exp (-Complex.I * (ζ : ℂ) * (y : ℂ) - (ζ : ℂ) ^ 2 / 2)) := by
  let v : ℝ → ℂ := fun ζ ↦ Complex.exp (-Complex.I * (ζ : ℂ) * (y : ℂ) - (ζ : ℂ) ^ 2 / 2)
  let v' : ℝ → ℂ := fun ζ ↦ (-Complex.I * (y : ℂ) - (ζ : ℂ)) * v ζ
  let u : ℝ → ℂ := fun ζ ↦ (ζ : ℂ) ^ n
  let u' : ℝ → ℂ := fun ζ ↦ (n : ℂ) * (ζ : ℂ) ^ (n - 1)
  have huv'_eq : u * v' = fun ζ : ℝ ↦
      -Complex.I * (y : ℂ) * ((ζ : ℂ) ^ n * v ζ) - (ζ : ℂ) ^ (n + 1) * v ζ := by
    ext ζ; dsimp [u, v', v]; rw [pow_succ]; ring
  have hu'v_eq : u' * v = fun ζ : ℝ ↦ (n : ℂ) * ((ζ : ℂ) ^ (n - 1) * v ζ) := by
    ext ζ; dsimp [u', v]; ring
  have hu : ∀ ζ ∈ tsupport v, HasDerivAt u (u' ζ) ζ := fun ζ _ ↦ by
    simpa [u, u'] using (hasDerivAt_pow n (ζ : ℂ)).comp_ofReal
  have hv : ∀ ζ ∈ tsupport u, HasDerivAt v (v' ζ) ζ := fun ζ _ ↦ by
    have hd : HasDerivAt (fun z : ℂ ↦ -Complex.I * z * (y : ℂ) - z ^ 2 / 2)
        (-Complex.I * (y : ℂ) - (ζ : ℂ)) (ζ : ℂ) :=
      ((((hasDerivAt_id (ζ : ℂ)).const_mul (-Complex.I)).mul_const (y : ℂ)).sub
        ((hasDerivAt_pow 2 (ζ : ℂ)).div_const 2)).congr_deriv (by ring)
    exact (hd.cexp.comp_ofReal).congr_deriv (by dsimp [v, v']; ring)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable hu hv
    (huv'_eq ▸ ((integrable_pow_mul_cexp_fourier n y).const_mul _).sub
      (integrable_pow_mul_cexp_fourier (n + 1) y))
    (hu'v_eq ▸ (integrable_pow_mul_cexp_fourier (n - 1) y).const_mul _)
    (integrable_pow_mul_cexp_fourier n y)
  change (∫ ζ : ℝ, (u * v') ζ) = -∫ ζ : ℝ, (u' * v) ζ at hibp
  rw [huv'_eq, hu'v_eq, integral_sub ((integrable_pow_mul_cexp_fourier n y).const_mul _)
    (integrable_pow_mul_cexp_fourier (n + 1) y), integral_const_mul, integral_const_mul] at hibp
  exact eq_sub_of_add_eq (by linear_combination -hibp)

/-- **Edgeworth Fourier inversion (`eqn:edgeworth_fourier_general`)**: for any $m \ge 1$,
$y \in \mathbb{R}$, and $\lambda_4 \in \mathbb{R}$,
$$\frac{e^{-y^2/2}}{\sqrt{2\pi}} \left(1 + \frac{\lambda_4}{24 m} (3 - 6y^2 + y^4)\right)
= \frac{1}{2\pi} \int_{-\infty}^{\infty} \mathrm{Re}\!\left(
e^{-i\zeta y} e^{-\zeta^2 / 2} \left(1 + \frac{\lambda_4 \zeta^4}{24 m}\right)\right) d\zeta.$$ -/
theorem eqn_edgeworth_fourier_general {m : ℕ} (hm : 1 ≤ m) (y lam4 : ℝ) :
    (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-y ^ 2 / 2) *
        (1 + lam4 / (24 * (m : ℝ)) * (3 - 6 * y ^ 2 + y ^ 4)) =
      (1 / (2 * Real.pi)) * ∫ ζ : ℝ,
        (Complex.exp (-Complex.I * (ζ : ℂ) * (y : ℂ)) *
          Complex.exp (-(ζ : ℂ) ^ 2 / 2) *
          (1 + (lam4 : ℂ) * (ζ : ℂ) ^ 4 / (24 * (m : ℂ)))).re := by
  let J : ℕ → ℂ := fun n ↦
    ∫ ζ : ℝ, (ζ : ℂ) ^ n * Complex.exp (-Complex.I * (ζ : ℂ) * (y : ℂ) - (ζ : ℂ) ^ 2 / 2)
  have hJ0 : J 0 = (Real.sqrt (2 * Real.pi) : ℂ) * Complex.exp (-(y : ℂ) ^ 2 / 2) := by
    have hg := _root_.fourierIntegral_gaussian (b := (1 / 2 : ℂ))
      (by norm_num : 0 < (1 / 2 : ℂ).re) (-(y : ℂ))
    rw [show ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) by
        rw [show (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
          show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_eq_rpow],
      show -(-(y : ℂ)) ^ 2 / (4 * (1 / 2 : ℂ)) = -(y : ℂ) ^ 2 / 2 by ring] at hg
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)) hg
    dsimp only; rw [pow_zero, one_mul, ← Complex.exp_add]; congr 1; ring
  have hJ1 : J 1 = -Complex.I * (y : ℂ) * J 0 := by
    simpa [J] using integral_pow_mul_cexp_fourier_succ 0 y
  have hJ2 : J 2 = (1 - (y : ℂ) ^ 2) * J 0 := by
    rw [show J 2 = (1 : ℂ) * J 0 - Complex.I * (y : ℂ) * J 1 by
        simpa [J] using integral_pow_mul_cexp_fourier_succ 1 y,
      hJ1, show Complex.I * (y : ℂ) * (-Complex.I * (y : ℂ) * J 0) =
        -(Complex.I ^ 2 * (y : ℂ) ^ 2 * J 0) by ring, Complex.I_sq]; ring
  have hJ3 : J 3 = Complex.I * ((y : ℂ) ^ 3 - 3 * (y : ℂ)) * J 0 := by
    rw [show J 3 = (2 : ℂ) * J 1 - Complex.I * (y : ℂ) * J 2 by
      simpa [J] using integral_pow_mul_cexp_fourier_succ 2 y, hJ1, hJ2]; ring
  have hJ4 : J 4 = (3 - 6 * (y : ℂ) ^ 2 + (y : ℂ) ^ 4) * J 0 := by
    rw [show J 4 = (3 : ℂ) * J 2 - Complex.I * (y : ℂ) * J 3 by
        simpa [J] using integral_pow_mul_cexp_fourier_succ 3 y, hJ2, hJ3,
      show Complex.I * (y : ℂ) * (Complex.I * ((y : ℂ) ^ 3 - 3 * (y : ℂ)) * J 0) =
        Complex.I ^ 2 * ((y : ℂ) ^ 4 - 3 * (y : ℂ) ^ 2) * J 0 by ring, Complex.I_sq]; ring
  let g : ℝ → ℂ := fun ζ ↦ Complex.exp (-Complex.I * (ζ : ℂ) * (y : ℂ)) *
    Complex.exp (-(ζ : ℂ) ^ 2 / 2) * (1 + (lam4 : ℂ) * (ζ : ℂ) ^ 4 / (24 * (m : ℂ)))
  have hrew (ζ : ℝ) : g ζ = (ζ : ℂ) ^ 0 *
      Complex.exp (-Complex.I * (ζ : ℂ) * (y : ℂ) - (ζ : ℂ) ^ 2 / 2) +
      ((lam4 : ℂ) / (24 * (m : ℂ))) * ((ζ : ℂ) ^ 4 *
        Complex.exp (-Complex.I * (ζ : ℂ) * (y : ℂ) - (ζ : ℂ) ^ 2 / 2)) := by
    dsimp only [g]; rw [pow_zero, one_mul, ← Complex.exp_add, sub_eq_add_neg, neg_div]; ring
  have hint_c : Integrable g :=
    ((integrable_pow_mul_cexp_fourier 0 y).add
      ((integrable_pow_mul_cexp_fourier 4 y).const_mul _)).congr
      (Eventually.of_forall fun ζ ↦ (hrew ζ).symm)
  have hc_val : (∫ ζ : ℝ, g ζ) = (((Real.sqrt (2 * Real.pi) * Real.exp (-y ^ 2 / 2) *
      (1 + lam4 / (24 * (m : ℝ)) * (3 - 6 * y ^ 2 + y ^ 4)) : ℝ) : ℂ)) := by
    rw [integral_congr_ae (Eventually.of_forall hrew),
      integral_add (integrable_pow_mul_cexp_fourier 0 y)
        ((integrable_pow_mul_cexp_fourier 4 y).const_mul _), integral_const_mul]
    change J 0 + ((lam4 : ℂ) / (24 * (m : ℂ))) * J 4 = _
    rw [hJ4, hJ0]; push_cast; ring
  change _ = (1 / (2 * Real.pi)) * ∫ ζ : ℝ, (g ζ).re
  rw [show (∫ ζ : ℝ, (g ζ).re) = (∫ ζ : ℝ, g ζ).re by
    simpa only [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_c,
    hc_val, Complex.ofReal_re]
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  field_simp [(Real.sqrt_pos.mpr hpi_pos).ne', (Nat.cast_ne_zero.mpr (by omega) : (m : ℝ) ≠ 0)]
  rw [Real.sq_sqrt hpi_pos.le]

end FourierInversion

end Papers.arxiv_2606_29835

end
